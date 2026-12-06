// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {Sha512Prefix} from "./Sha512Prefix.sol";

contract TripleComposition {
    struct Inputs {
        bytes first;
        bytes second;
        bytes third;
        bytes sentinel;
        bytes32[2] cache;
    }

    struct Result {
        bytes24[3] first;
        bytes24[3] reversed;
        bytes24[3] mutated;
        bytes32 liveBefore;
        bytes32 liveAfter;
        bytes32 zeroHash;
        uint256 checkpoint;
        uint256 finalPointer;
    }

    function check(bytes24 seed, bytes calldata first, bytes calldata second, bytes calldata third)
        external pure returns (Result memory result)
    {
        require(first.length == 70 && second.length == 70 && third.length == 70, "input length");
        Inputs memory input;
        input.first = first;
        input.second = second;
        input.third = third;
        input.sentinel = abi.encode(first, second, third, uint256(0x123456789));
        input.cache = Sha512Prefix.seed(seed);
        assembly {
            mstore8(add(mload(input), 102), 0xa5)
            mstore8(add(mload(add(input, 32)), 102), 0x5a)
            mstore8(add(mload(add(input, 64)), 102), 0xff)
        }
        result.liveBefore = keccak256(abi.encode(input));
        result.checkpoint = _pointer();
        (result.first[0], result.first[1], result.first[2]) = Sha512Prefix.finishTriple(
            input.cache, input.first, input.second, input.third
        );
        assert(_pointer() == result.checkpoint && _zeroSlot() == 0);
        (result.reversed[0], result.reversed[1], result.reversed[2]) = Sha512Prefix.finishTriple(
            input.cache, input.third, input.second, input.first
        );
        assert(_pointer() == result.checkpoint && _zeroSlot() == 0);
        input.first[0] ^= bytes1(0x01);
        (result.mutated[0], result.mutated[1], result.mutated[2]) = Sha512Prefix.finishTriple(
            input.cache, input.first, input.second, input.third
        );
        input.first[0] ^= bytes1(0x01);
        assert(_pointer() == result.checkpoint && _zeroSlot() == 0);
        bytes memory zeros = new bytes(64);
        result.zeroHash = keccak256(zeros);
        result.finalPointer = _pointer();
        assert(result.finalPointer == result.checkpoint + 96 && _zeroSlot() == 0);
        result.liveAfter = keccak256(abi.encode(input));
        assert(result.liveBefore == result.liveAfter);
    }

    function _pointer() private pure returns (uint256 pointer) {
        assembly { pointer := mload(0x40) }
    }

    function _zeroSlot() private pure returns (uint256 value) {
        assembly { value := mload(0x60) }
    }
}
