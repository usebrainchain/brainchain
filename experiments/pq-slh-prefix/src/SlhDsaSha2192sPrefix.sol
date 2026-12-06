// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {Sha512Prefix} from "./Sha512Prefix.sol";

import {SCL_sha512} from "../vendor/scl/src/hash/SCL_sha512.sol";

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
        external pure returns (bool)
    {
        if (key.length != 48 || signature.length != SIGNATURE_BYTES || context.length > 255 || message.length > MAX_MESSAGE_BYTES) return false;
        return _run(key, signature, message, context).valid;
    }

    function verifyDigest(bytes calldata key, bytes calldata signature, bytes32 payload) external pure returns (bool) {
        if (key.length != 48 || signature.length != SIGNATURE_BYTES) return false;
        return _run(key, signature, abi.encodePacked(payload), bytes(DIGEST_CONTEXT)).valid;
    }

    function transcript(bytes calldata key, bytes calldata signature, bytes calldata message, bytes calldata context)
        external pure returns (Transcript memory)
    {
        if (key.length != 48 || signature.length != SIGNATURE_BYTES || context.length > 255 || message.length > MAX_MESSAGE_BYTES) {
            Transcript memory rejected;
            return rejected;
        }
        return _run(key, signature, message, context);
    }

    function _run(bytes calldata key, bytes calldata signature, bytes memory message, bytes memory context)
        private pure returns (Transcript memory result)
    {
        if (key.length != 48 || signature.length != SIGNATURE_BYTES || context.length > 255 || message.length > MAX_MESSAGE_BYTES) return result;
        result.shapeValid = true;
        bytes24 seed = bytes24(key[:24]);
        bytes memory framed = abi.encodePacked(bytes1(0), uint8(context.length), context, message);
        (bytes32 high, bytes32 low) = SCL_sha512.sha512(abi.encodePacked(signature[:24], key, framed));
        (high, low) = SCL_sha512.sha512(abi.encodePacked(signature[:24], seed, high, low, bytes4(0)));
        result.digest = abi.encodePacked(high, bytes7(low));
        result.tree = uint64(_integer(result.digest, 30, 7) & ((1 << 54) - 1));
        result.leaf = uint16(_integer(result.digest, 37, 2) & 511);
        HashState memory hashes = HashState(seed, Sha512Prefix.seed(seed));
        result.forsRoot = _fors(signature, hashes, result.digest, result.tree, result.leaf);
        bytes24 root = result.forsRoot;
        uint64 tree = result.tree;
        uint16 leaf = result.leaf;
        for (uint8 layer; layer < 7; ++layer) {
            uint32 steps;
            (root, steps) = _xmss(signature, hashes, root, Address(layer, tree, 0, leaf, 0, 0), 6144 + uint256(layer) * 1440);
            result.roots[layer] = root;
            result.chainSteps += steps;
            leaf = uint16(tree & 511);
            tree >>= 9;
        }
        result.valid = root == bytes24(key[24:48]);
    }

    function _fors(bytes calldata signature, HashState memory hashes, bytes memory digest, uint64 tree, uint16 leaf)
        private pure returns (bytes24)
    {
        bytes memory roots = new bytes(408);
        uint256 md = _integer(digest, 0, 30);
        for (uint32 i; i < 17; ++i) {
            uint32 index = uint32((md >> (240 - 14 * (i + 1))) & 16383) + (i << 14);
            uint256 offset = 24 + uint256(i) * 360;
            bytes24 node = _f(hashes.seed, Address(0, tree, 3, leaf, 0, index), bytes24(signature[offset:offset + 24]));
            for (uint32 height; height < 14; ++height) {
                offset += 24;
                bytes24 sibling = bytes24(signature[offset:offset + 24]);
                Address memory adrs = Address(0, tree, 3, leaf, height + 1, index >> 1);
                node = index & 1 == 0 ? _h(hashes.prefix, adrs, node, sibling) : _h(hashes.prefix, adrs, sibling, node);
                index >>= 1;
            }
            _put(roots, uint256(i) * 24, node);
        }
        return _t(hashes.prefix, Address(0, tree, 4, leaf, 0, 0), roots);
    }

    function _xmss(bytes calldata signature, HashState memory hashes, bytes24 message, Address memory base, uint256 offset)
        private pure returns (bytes24 node, uint32 steps)
    {
        bytes memory endpoints = new bytes(1224);
        uint8[51] memory lengths = _lengths(message);
        for (uint32 chain; chain < 51; ++chain) {
            uint256 start = offset + uint256(chain) * 24;
            bytes24 value = bytes24(signature[start:start + 24]);
            for (uint32 step = lengths[chain]; step < 15; ++step) {
                value = _f(hashes.seed, Address(base.layer, base.tree, 0, base.keypair, chain, step), value);
                ++steps;
            }
            _put(endpoints, uint256(chain) * 24, value);
        }
        node = _t(hashes.prefix, Address(base.layer, base.tree, 1, base.keypair, 0, 0), endpoints);
        uint32 index = base.keypair;
        for (uint32 height; height < 9; ++height) {
            uint256 start = offset + 1224 + uint256(height) * 24;
            bytes24 sibling = bytes24(signature[start:start + 24]);
            // TREE addresses clear the WOTS keypair field, unlike FORS_TREE addresses.
            Address memory adrs = Address(base.layer, base.tree, 2, 0, height + 1, index >> 1);
            node = index & 1 == 0 ? _h(hashes.prefix, adrs, node, sibling) : _h(hashes.prefix, adrs, sibling, node);
            index >>= 1;
        }
    }

    function _lengths(bytes24 message) private pure returns (uint8[51] memory lengths) {
        uint32 checksum;
        for (uint256 i; i < 24; ++i) {
            uint8 value = uint8(message[i]);
            lengths[2 * i] = value >> 4;
            lengths[2 * i + 1] = value & 15;
            checksum += 30 - lengths[2 * i] - lengths[2 * i + 1];
        }
        lengths[48] = uint8(checksum >> 8);
        lengths[49] = uint8((checksum >> 4) & 15);
        lengths[50] = uint8(checksum & 15);
    }

    function _address(Address memory adrs) private pure returns (bytes memory) {
        return abi.encodePacked(adrs.layer, adrs.tree, adrs.kind, adrs.keypair, adrs.first, adrs.second);
    }

    // Arguments and caller-owned results precede this checkpoint and remain live.
    function _f(bytes24 seed, Address memory adrs, bytes24 value) internal pure returns (bytes24) {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        bytes24 digest = bytes24(sha256(abi.encodePacked(seed, bytes32(0), bytes8(0), _address(adrs), value)));
        assembly { mstore(0x40, checkpoint) }
        return digest;
    }

    function _h(bytes32[2] memory prefix, Address memory adrs, bytes24 left, bytes24 right) internal pure returns (bytes24) {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        bytes24 digest = _t(prefix, adrs, abi.encodePacked(left, right));
        // The pair is allocated before _t starts, so only this outer scope reclaims it.
        assembly { mstore(0x40, checkpoint) }
        return digest;
    }

    function _t(bytes32[2] memory prefix, Address memory adrs, bytes memory values) internal pure returns (bytes24) {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        (bytes32 high,) = Sha512Prefix.finish(prefix, abi.encodePacked(_address(adrs), values));
        bytes24 digest = bytes24(high);
        assembly { mstore(0x40, checkpoint) }
        return digest;
    }

    function _integer(bytes memory input, uint256 offset, uint256 length) private pure returns (uint256 value) {
        for (uint256 i; i < length; ++i) value = (value << 8) | uint8(input[offset + i]);
    }

    function _put(bytes memory output, uint256 offset, bytes24 value) private pure {
        // Both callers allocate fixed multiples of 24; the last 32-byte store fits their padded allocation.
        assembly ("memory-safe") { mstore(add(add(output, 32), offset), value) }
    }
}
