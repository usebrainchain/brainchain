// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {Sha512Prefix} from "./Sha512Prefix.sol";

// Local FIPS 205 verification experiment. No account authorization or recovery policy.
contract SlhDsaSha2192sPrefix {
    string public constant DIGEST_CONTEXT = "brainchain.slh-dsa-sha2-192s.local.v1";
    uint256 public constant SIGNATURE_BYTES = 16224;
    uint256 public constant MAX_MESSAGE_BYTES = 8192;

    struct HashState {
        bytes24 seed;
        bytes32[2] prefix;
    }

    struct Address {
        uint8 layer;
        uint64 tree;
        uint8 kind;
        uint32 keypair;
        uint32 first;
        uint32 second;
    }

    struct ForsTriple {
        Address firstAddress;
        Address secondAddress;
        Address thirdAddress;
        bytes24 first;
        bytes24 second;
        bytes24 third;
        uint32 firstIndex;
        uint32 secondIndex;
        uint32 thirdIndex;
        uint256 thirdDistance;
    }

    struct Transcript {
        bool shapeValid;
        bool valid;
        bytes digest;
        uint64 tree;
        uint16 leaf;
        bytes24 forsRoot;
        bytes24[7] roots;
        uint32 chainSteps;
    }

    function verifyPure(bytes calldata key, bytes calldata signature, bytes calldata message, bytes calldata context)
        external view returns (bool)
    {
        if (key.length != 48 || signature.length != SIGNATURE_BYTES || context.length > 255 || message.length > MAX_MESSAGE_BYTES) return false;
        return _run(key, signature, message, context).valid;
    }

    function verifyDigest(bytes calldata key, bytes calldata signature, bytes32 payload) external view returns (bool) {
        if (key.length != 48 || signature.length != SIGNATURE_BYTES) return false;
        return _run(key, signature, abi.encodePacked(payload), bytes(DIGEST_CONTEXT)).valid;
    }

    function transcript(bytes calldata key, bytes calldata signature, bytes calldata message, bytes calldata context)
        external view returns (Transcript memory)
    {
        if (key.length != 48 || signature.length != SIGNATURE_BYTES || context.length > 255 || message.length > MAX_MESSAGE_BYTES) {
            Transcript memory rejected;
            return rejected;
        }
        return _run(key, signature, message, context);
    }

    function _run(bytes calldata key, bytes calldata signature, bytes memory message, bytes memory context)
        private view returns (Transcript memory result)
    {
        if (key.length != 48 || signature.length != SIGNATURE_BYTES || context.length > 255 || message.length > MAX_MESSAGE_BYTES) return result;
        result.shapeValid = true;
        bytes24 seed = bytes24(key[:24]);
        bytes memory framed = abi.encodePacked(bytes1(0), uint8(context.length), context, message);
        (bytes32 high, bytes32 low) = Sha512Prefix.hash(abi.encodePacked(signature[:24], key, framed));
        (high, low) = Sha512Prefix.hash(abi.encodePacked(signature[:24], seed, high, low, bytes4(0)));
        result.digest = abi.encodePacked(high, bytes7(low));
        result.tree = uint64(_integer(result.digest, 30, 7) & ((1 << 54) - 1));
        result.leaf = uint16(_integer(result.digest, 37, 2) & 511);
        HashState memory hashes = HashState(seed, Sha512Prefix.seed(seed));
        result.forsRoot = _fors(signature, hashes, result.digest, Address(0, result.tree, 3, result.leaf, 0, 0));
        bytes24 root = result.forsRoot;
        uint64 tree = result.tree;
        uint16 leaf = result.leaf;
        for (uint8 layer; layer < 7; ++layer) {
            uint32 steps;
            (root, steps) = _xmss(signature, hashes, root, Address(layer, tree, 0, leaf, 0, 0), 6144 + uint256(layer) * 1440);
            result.roots[layer] = root;
            unchecked { result.chainSteps += steps; }
            leaf = uint16(tree & 511);
            tree >>= 9;
        }
        result.valid = root == bytes24(key[24:48]);
    }

    function _fors(bytes calldata signature, HashState memory hashes, bytes memory digest, Address memory adrs)
        private pure returns (bytes24)
    {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        bytes memory roots = new bytes(408);
        uint256 md = _integer(digest, 0, 30);
        for (uint32 i; i < 17; i += 3) {
            (bytes24 first, bytes24 second, bytes24 third) = _forsTriple(signature, hashes, md, i, adrs);
            _put(roots, uint256(i) * 24, first);
            _put(roots, uint256(i + 1) * 24, second);
            if (i < 15) _put(roots, uint256(i + 2) * 24, third);
        }
        adrs.kind = 4;
        adrs.first = 0;
        adrs.second = 0;
        bytes24 root = _t(hashes.prefix, adrs, roots);
        assembly { mstore(0x40, checkpoint) }
        return root;
    }

    function _forsTriple(bytes calldata signature, HashState memory hashes, uint256 md, uint32 tree, Address memory base)
        private pure returns (bytes24 first, bytes24 second, bytes24 third)
    {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        ForsTriple memory group;
        group.firstIndex = uint32((md >> (240 - 14 * (tree + 1))) & 16383) + (tree << 14);
        group.secondIndex = uint32((md >> (240 - 14 * (tree + 2))) & 16383) + ((tree + 1) << 14);
        // The last group duplicates tree 16 in lane three; only its two real roots are stored.
        group.thirdDistance = tree == 15 ? 360 : 720;
        group.thirdIndex = tree == 15 ? group.secondIndex
            : uint32((md >> (240 - 14 * (tree + 3))) & 16383) + ((tree + 2) << 14);
        group.firstAddress = Address(0, base.tree, 3, base.keypair, 0, group.firstIndex);
        group.secondAddress = Address(0, base.tree, 3, base.keypair, 0, group.secondIndex);
        group.thirdAddress = Address(0, base.tree, 3, base.keypair, 0, group.thirdIndex);
        uint256 offset = 24 + uint256(tree) * 360;
        group.first = _signatureNode(signature, offset);
        group.second = _signatureNode(signature, offset + 360);
        group.first = _f(hashes.seed, group.firstAddress, group.first);
        group.second = _f(hashes.seed, group.secondAddress, group.second);
        if (tree == 15) group.third = group.second;
        else {
            group.third = _signatureNode(signature, offset + 720);
            group.third = _f(hashes.seed, group.thirdAddress, group.third);
        }
        for (uint32 height; height < 14; ++height) {
            offset += 24;
            _forsTripleStep(signature, hashes.prefix, group, offset, height + 1);
        }
        first = group.first;
        second = group.second;
        third = group.third;
        assembly { mstore(0x40, checkpoint) }
    }

    function _forsTripleStep(bytes calldata signature, bytes32[2] memory prefix, ForsTriple memory group, uint256 offset, uint32 height)
        private pure
    {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        group.firstAddress.first = height;
        group.firstAddress.second = group.firstIndex >> 1;
        group.secondAddress.first = height;
        group.secondAddress.second = group.secondIndex >> 1;
        group.thirdAddress.first = height;
        group.thirdAddress.second = group.thirdIndex >> 1;
        bytes memory first;
        {
            bytes24 sibling = _signatureNode(signature, offset);
            first = group.firstIndex & 1 == 0
                ? _treeInput(group.firstAddress, group.first, sibling)
                : _treeInput(group.firstAddress, sibling, group.first);
        }
        bytes memory second;
        {
            bytes24 sibling = _signatureNode(signature, offset + 360);
            second = group.secondIndex & 1 == 0
                ? _treeInput(group.secondAddress, group.second, sibling)
                : _treeInput(group.secondAddress, sibling, group.second);
        }
        bytes memory third;
        {
            bytes24 sibling = _signatureNode(signature, offset + group.thirdDistance);
            third = group.thirdIndex & 1 == 0
                ? _treeInput(group.thirdAddress, group.third, sibling)
                : _treeInput(group.thirdAddress, sibling, group.third);
        }
        (group.first, group.second, group.third) = Sha512Prefix.finishTriple(prefix, first, second, third);
        group.firstIndex >>= 1;
        group.secondIndex >>= 1;
        group.thirdIndex >>= 1;
        assembly { mstore(0x40, checkpoint) }
    }

    function _treeInput(Address memory adrs, bytes24 left, bytes24 right) private pure returns (bytes memory input) {
        bytes32 packed = _packedAddress(adrs);
        input = new bytes(70);
        assembly {
            mstore(add(input, 32), packed)
            mstore(add(input, 54), left)
            mstore(add(input, 78), and(right, not(0xffffffffffffffff)))
        }
    }

    function _xmss(bytes calldata signature, HashState memory hashes, bytes24 message, Address memory base, uint256 offset)
        private view returns (bytes24 node, uint32 steps)
    {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        bytes memory endpoints = new bytes(1224);
        uint256 lengths = _lengths(message);
        for (uint32 chain; chain < 51; ++chain) {
            uint256 start = offset + uint256(chain) * 24;
            bytes24 value = _signatureNode(signature, start);
            base.first = chain;
            uint32 startStep = uint32((lengths >> (4 * (50 - chain))) & 15);
            value = _chain(hashes.seed, base, value, startStep);
            // At most 51 chains of 15 steps fit comfortably in uint32.
            unchecked { steps += 15 - startStep; }
            _put(endpoints, uint256(chain) * 24, value);
        }
        base.kind = 1;
        base.first = 0;
        base.second = 0;
        node = _t(hashes.prefix, base, endpoints);
        uint32 index = base.keypair;
        base.kind = 2;
        base.keypair = 0;
        for (uint32 height; height < 9; ++height) {
            uint256 start = offset + 1224 + uint256(height) * 24;
            bytes24 sibling = _signatureNode(signature, start);
            base.first = height + 1;
            base.second = index >> 1;
            node = index & 1 == 0 ? _h(hashes.prefix, base, node, sibling) : _h(hashes.prefix, base, sibling, node);
            index >>= 1;
        }
        assembly { mstore(0x40, checkpoint) }
    }

    function _lengths(bytes24 message) private pure returns (uint256 lengths) {
        assembly {
            let digits := shr(64, message)
            let sums := add(and(digits, 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f), and(shr(4, digits), 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f))
            sums := add(and(sums, 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff), and(shr(8, sums), 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff))
            sums := add(and(sums, 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff), and(shr(16, sums), 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff))
            sums := add(and(sums, 0x00000000ffffffff00000000ffffffff00000000ffffffff), and(shr(32, sums), 0x00000000ffffffff00000000ffffffff00000000ffffffff))
            let total := add(add(and(sums, 0xffffffffffffffff), and(shr(64, sums), 0xffffffffffffffff)), shr(128, sums))
            lengths := or(shl(12, digits), sub(720, total))
        }
    }

    function _packedAddress(Address memory adrs) private pure returns (bytes32 packed) {
        assembly {
            packed := or(shl(248, and(mload(adrs), 0xff)), shl(184, and(mload(add(adrs, 32)), 0xffffffffffffffff)))
            packed := or(packed, shl(176, and(mload(add(adrs, 64)), 0xff)))
            packed := or(packed, shl(144, and(mload(add(adrs, 96)), 0xffffffff)))
            packed := or(packed, shl(112, and(mload(add(adrs, 128)), 0xffffffff)))
            packed := or(packed, shl(80, and(mload(add(adrs, 160)), 0xffffffff)))
        }
    }

    // Inputs remain below the checkpoint; only scalar digests escape these buffers.
    function _f(bytes24 seed, Address memory adrs, bytes24 value) internal pure returns (bytes24) {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        bytes32 packed = _packedAddress(adrs);
        bytes memory input;
        assembly {
            input := checkpoint
            mstore(0x40, add(input, 160))
            mstore(input, 110)
            mstore(add(input, 32), seed)
            mstore(add(input, 56), 0)
            mstore(add(input, 88), 0)
            mstore(add(input, 96), packed)
            mstore(add(input, 118), and(value, not(0xffffffffffffffff)))
        }
        bytes24 digest = bytes24(sha256(input));
        assembly { mstore(0x40, checkpoint) }
        return digest;
    }

    function _chain(bytes24 seed, Address memory adrs, bytes24 value, uint32 start)
        private
        view
        returns (bytes24)
    {
        if (start == 15) return value;
        bytes32 packed = _packedAddress(adrs);
        assembly {
            let input := mload(0x40)
            mstore(input, seed)
            mstore(add(input, 24), 0)
            mstore(add(input, 56), 0)
            mstore(add(input, 64), and(packed, not(0xffffffffffffffffffffffffffff)))
            mstore(add(input, 86), value)
            for { let step := start } lt(step, 15) { step := add(step, 1) } {
                mstore8(add(input, 85), step)
                if iszero(staticcall(gas(), 2, input, 110, add(input, 86), 32)) { revert(0, 0) }
                if iszero(eq(returndatasize(), 32)) { revert(0, 0) }
            }
            value := and(mload(add(input, 86)), not(0xffffffffffffffff))
        }
        return value;
    }

    function _h(bytes32[2] memory prefix, Address memory adrs, bytes24 left, bytes24 right) internal pure returns (bytes24) {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        bytes32 packed = _packedAddress(adrs);
        bytes memory input = new bytes(70);
        assembly {
            mstore(add(input, 32), packed)
            mstore(add(input, 54), left)
            mstore(add(input, 78), and(right, not(0xffffffffffffffff)))
        }
        (bytes32 high,) = Sha512Prefix.finish(prefix, input);
        assembly { mstore(0x40, checkpoint) }
        return bytes24(high);
    }

    function _t(bytes32[2] memory prefix, Address memory adrs, bytes memory values) internal pure returns (bytes24) {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        bytes32 packed = _packedAddress(adrs);
        bytes memory input = new bytes(22 + values.length);
        assembly {
            mstore(add(input, 32), packed)
            mcopy(add(input, 54), add(values, 32), mload(values))
        }
        (bytes32 high,) = Sha512Prefix.finish(prefix, input);
        assembly { mstore(0x40, checkpoint) }
        return bytes24(high);
    }

    function _signatureNode(bytes calldata signature, uint256 offset) private pure returns (bytes24 value) {
        // The fixed FORS/XMSS geometry stays within the validated 16,224-byte signature.
        assembly { value := and(calldataload(add(signature.offset, offset)), not(0xffffffffffffffff)) }
    }

    function _integer(bytes memory input, uint256 offset, uint256 length) private pure returns (uint256 value) {
        for (uint256 i; i < length; ++i) value = (value << 8) | uint8(input[offset + i]);
    }

    function _put(bytes memory output, uint256 offset, bytes24 value) private pure {
        // Both callers allocate fixed multiples of 24; the last 32-byte store fits their padded allocation.
        assembly ("memory-safe") { mstore(add(add(output, 32), offset), value) }
    }
}
