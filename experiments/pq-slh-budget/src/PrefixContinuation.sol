// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {Sha512Prefix} from "./Sha512Prefix.sol";

contract PrefixContinuation {
    struct Result {
        bytes32[2] cache;
        bytes32[2] first;
        bytes32[2] repeated;
        bytes32[2] mutated;
        bytes32[2] zeros;
        bytes32 liveBefore;
        bytes32 liveAfter;
        bytes32 zeroHash;
        uint256 checkpoint;
        uint256 finalPointer;
    }

    function check(bytes24 seed, bytes calldata suffix) external pure returns (Result memory result) {
        require(suffix.length <= 8192, "suffix limit");
        bytes memory input = suffix;
        bytes memory sentinel = abi.encode(suffix, uint256(0x123456789));
        if (input.length % 32 != 0) {
            assembly { mstore8(add(add(input, 32), mload(input)), 0xa5) }
        }
        bytes32[2] memory cache = Sha512Prefix.seed(seed);
        bytes32[2] memory other = Sha512Prefix.seed(bytes24(uint192(seed) ^ 1));
        result.cache = cache;
        result.liveBefore = keccak256(abi.encode(input, sentinel, cache, other));
        result.checkpoint = _pointer();
        (result.first[0], result.first[1]) = Sha512Prefix.finish(cache, input);
        assert(_pointer() == result.checkpoint && _zeroSlot() == 0);
        (result.mutated[0], result.mutated[1]) = Sha512Prefix.finish(other, input);
        assert(_pointer() == result.checkpoint && _zeroSlot() == 0);
        bytes memory zeros = new bytes(64);
        result.zeroHash = keccak256(zeros);
        uint256 next = _pointer();
        (result.zeros[0], result.zeros[1]) = Sha512Prefix.finish(cache, zeros);
        assert(_pointer() == next && _zeroSlot() == 0);
        (result.repeated[0], result.repeated[1]) = Sha512Prefix.finish(cache, input);
        result.finalPointer = _pointer();
        assert(result.finalPointer == next && _zeroSlot() == 0);
        result.liveAfter = keccak256(abi.encode(input, sentinel, cache, other));
        assert(result.liveBefore == result.liveAfter);
    }

    function _pointer() private pure returns (uint256 pointer) {
        assembly { pointer := mload(0x40) }
    }

    function _zeroSlot() private pure returns (uint256 value) {
        assembly { value := mload(0x60) }
    }
}
