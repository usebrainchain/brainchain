// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {SCL_sha512} from "../vendor/scl/src/hash/SCL_sha512.sol";
import {Keccak} from "../vendor/pq-mldsa/src/libraries/Keccak.sol";

contract Sha512Probe {
    function sha512(bytes memory input) external pure returns (bytes memory) {
        require(input.length <= 2048, "input limit");
        (bytes32 high, bytes32 low) = SCL_sha512.sha512(input);
        return abi.encodePacked(high, low);
    }
}

contract Sha512CompositionProbe {
    function composeSha512(bytes memory input) external pure returns (bytes memory first, bytes memory second, bytes32 inputHash, bytes32 sentinelHash) {
        require(input.length <= 2048, "input limit");
        bytes memory sentinel = abi.encode(input);
        if (input.length % 32 != 0) {
            assembly { mstore8(add(add(input, 32), mload(input)), 0xa5) }
        }
        bytes memory current = input;
        for (uint256 i = 0; i < 2; ++i) {
            (bytes32 high, bytes32 low) = SCL_sha512.sha512(current);
            current = abi.encodePacked(high, low);
            if (i == 0) first = current;
            else second = current;
        }
        inputHash = keccak256(input);
        sentinelHash = keccak256(sentinel);
    }
}

contract Shake256Probe {
    function shake256(bytes memory input, uint256 outputLength) external pure returns (bytes memory) {
        require(input.length <= 2048 && outputLength <= 273, "length limit");
        return Keccak.shake256(input, outputLength);
    }
}
