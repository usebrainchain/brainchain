// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {Sha512Prefix} from "./Sha512Prefix.sol";

contract FullHashComposition {
    struct Result {
        bytes32[2] first;
        bytes32[2] repeated;
        bytes32[2] zeros;
        bytes32 liveBefore;
        bytes32 liveAfter;
        bytes32 zeroHash;
        uint256 checkpoint;
        uint256 finalPointer;
    }

    function check(bytes calldata message) external pure returns (Result memory result) {
        require(message.length <= 8521, "input limit");
        bytes memory input = message;
        bytes memory sentinel = abi.encode(message, uint256(0x123456789));
        if (input.length % 32 != 0) {
            assembly { mstore8(add(add(input, 32), mload(input)), 0xa5) }
        }
        result.liveBefore = keccak256(abi.encode(input, sentinel));
        result.checkpoint = _pointer();
        (result.first[0], result.first[1]) = Sha512Prefix.hash(input);
        assert(_pointer() == result.checkpoint && _zeroSlot() == 0);
        bytes memory zeros = new bytes(64);
        result.zeroHash = keccak256(zeros);
        uint256 next = _pointer();
        (result.zeros[0], result.zeros[1]) = Sha512Prefix.hash(zeros);
        assert(_pointer() == next && _zeroSlot() == 0);
        (result.repeated[0], result.repeated[1]) = Sha512Prefix.hash(input);
        result.finalPointer = _pointer();
        assert(result.finalPointer == next && _zeroSlot() == 0);
        result.liveAfter = keccak256(abi.encode(input, sentinel));
        assert(result.liveBefore == result.liveAfter);
    }

    function _pointer() private pure returns (uint256 pointer) {
        assembly { pointer := mload(0x40) }
    }

    function _zeroSlot() private pure returns (uint256 value) {
        assembly { value := mload(0x60) }
    }
}
