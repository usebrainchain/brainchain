// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {ZKNOX_dilithium65} from "ethdilithium/ZKNOX_dilithium65.sol";

contract PQVerifier is ZKNOX_dilithium65 {
    constructor(address helper) ZKNOX_dilithium65(helper) {}
}
