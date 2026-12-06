// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {Sha512Prefix} from "./Sha512Prefix.sol";

import {SlhDsaSha2192sPrefix} from "./SlhDsaSha2192sPrefix.sol";

contract PrefixComposition is SlhDsaSha2192sPrefix {
    struct Result {
        bytes24 first;
        bytes24 pair;
        bytes24 chain;
        bytes24 zeroInput;
        bytes32 liveBefore;
        bytes32 liveAfter;
        bytes32 zeroHash;
        uint256 checkpoint;
        uint256 finalPointer;
    }

    function composition(bytes calldata input) external pure returns (Result memory result) {
        require(input.length <= 1224, "input limit");
        bytes memory values = input;
        bytes memory sentinel = abi.encode(input, uint256(0x123456789));
        bytes memory roots = new bytes(408);
        bytes memory endpoints = new bytes(1224);
        for (uint256 i; i < roots.length; ++i) roots[i] = 0xa7;
        for (uint256 i; i < endpoints.length; ++i) endpoints[i] = 0x3c;
        if (values.length % 32 != 0) {
            assembly { mstore8(add(add(values, 32), mload(values)), 0xa5) }
        }
        bytes24 seed = 0x0102030405060708090a0b0c0d0e0f101112131415161718;
        Address memory adrs = Address(3, 0x123456789abcd, 4, 511, 0, 0);
        bytes32[2] memory prefix = Sha512Prefix.seed(seed);
        bytes32 stateBefore = keccak256(abi.encode(prefix));
        result.liveBefore = keccak256(abi.encode(values, sentinel, roots, endpoints));
        result.checkpoint = _pointer();
        result.first = _t(prefix, adrs, values);
        assert(_pointer() == result.checkpoint && _zeroSlot() == 0);
        adrs.kind = 2; adrs.keypair = 0; adrs.first = 9; adrs.second = 1;
        result.pair = _h(prefix, adrs, result.first, seed);
        assert(_pointer() == result.checkpoint && _zeroSlot() == 0);
        adrs.kind = 0; adrs.keypair = 511; adrs.first = 50; adrs.second = 14;
        result.chain = _f(seed, adrs, result.pair);
        assert(_pointer() == result.checkpoint && _zeroSlot() == 0);
        bytes memory zeros = new bytes(64);
        result.zeroHash = keccak256(zeros);
        uint256 next = _pointer();
        adrs.kind = 4; adrs.first = 0; adrs.second = 0;
        result.zeroInput = _t(prefix, adrs, zeros);
        result.finalPointer = _pointer();
        assert(result.finalPointer == next && _zeroSlot() == 0);
        result.liveAfter = keccak256(abi.encode(values, sentinel, roots, endpoints));
        assert(result.liveBefore == result.liveAfter);
        assert(keccak256(abi.encode(prefix)) == stateBefore);
    }

    function _pointer() private pure returns (uint256 pointer) {
        assembly { pointer := mload(0x40) }
    }

    function _zeroSlot() private pure returns (uint256 value) {
        assembly { value := mload(0x60) }
    }
}
