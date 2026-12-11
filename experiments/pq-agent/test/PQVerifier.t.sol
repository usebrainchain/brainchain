// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {Test} from "forge-std/Test.sol";
import {ISigVerifier} from "InterfaceVerifier/IVerifier.sol";
import {ZKNOX_dilithium65} from "ethdilithium/ZKNOX_dilithium65.sol";
import {BadPubKeyBlob} from "ethdilithium/ZKNOX_dilithium_core_packed.sol";
import {PQVerifier} from "../src/PQVerifier.sol";

contract PQVerifierTest is Test {
    bytes32 private constant HELPER_HASH = 0x4afb4435879cdf8e50474c7aab2bc3a679caed432550ad6dba64f509309a817b;
    PQVerifier private verifier;
    address private helper;
    bytes private key;
    bytes private message;
    bytes private signature;

    function setUp() public {
        bytes memory runtime = vm.parseBytes(string.concat("0x", vm.readFile("lib/ethdilithium/test/f1600_170.hex")));
        bytes memory init = abi.encodePacked(hex"61", uint16(runtime.length), hex"8061000b5f395ff3", runtime);
        address deployed;
        assembly ("memory-safe") {
            deployed := create(0, add(init, 32), mload(init))
        }
        helper = deployed;
        assertEq(helper.codehash, HELPER_HASH);
        verifier = new PQVerifier(helper);

        string memory kat = vm.readFile("lib/ethdilithium/test/KAT/mldsa65_kat0.json");
        key = vm.parseJsonBytes(kat, ".blob");
        message = vm.parseJsonBytes(kat, ".msg");
        signature = vm.parseJsonBytes(kat, ".sig");
    }

    function testNistKnownAnswer() public view {
        assertTrue(verifier.verify(key, message, signature, ""));
    }

    function testNistAndInteropVectors() public view {
        string memory fixture = vm.readFile("lib/ethdilithium/test/KAT/mldsa65_vectors.json");
        uint256 count = vm.parseJsonUint(fixture, ".count");
        assertEq(count, 28);
        for (uint256 i; i < count; ++i) {
            string memory path = string.concat(".vectors[", vm.toString(i), "]");
            bool accepted = verifier.verify(
                vm.parseJsonBytes(fixture, string.concat(path, ".blob")),
                vm.parseJsonBytes(fixture, string.concat(path, ".msg")),
                vm.parseJsonBytes(fixture, string.concat(path, ".sig")),
                vm.parseJsonBytes(fixture, string.concat(path, ".ctx"))
            );
            assertEq(accepted, vm.parseJsonBool(fixture, string.concat(path, ".valid")), path);
        }
    }

    function testHashInterface() public view {
        string memory fixture = vm.readFile("lib/ethdilithium/test/KAT/mldsa65_vectors.json");
        bytes32 digest = vm.parseJsonBytes32(fixture, ".hash32.hash");
        bytes memory sig = vm.parseJsonBytes(fixture, ".hash32.sig");
        assertEq(verifier.verify(key, digest, sig), ISigVerifier.verify.selector);
        assertEq(verifier.verify(key, bytes32(uint256(digest) ^ 1), sig), bytes4(0xffffffff));
    }

    function testRejectsTamperedSignature() public view {
        bytes memory sig = signature;
        sig[0] ^= 0x01;
        assertFalse(verifier.verify(key, message, sig, ""));
    }

    function testRejectsWrongMessageAndContext() public view {
        bytes memory changed = message;
        changed[0] ^= 0x01;
        assertFalse(verifier.verify(key, changed, signature, ""));
        assertFalse(verifier.verify(key, message, signature, "brainchain"));
    }

    function testRejectsChangedKey() public view {
        bytes memory changed = key;
        changed[changed.length - 1] ^= 0x01;
        assertFalse(verifier.verify(changed, message, signature, ""));
    }

    function testRejectsMalformedSignature() public {
        vm.expectRevert(ZKNOX_dilithium65.InvalidSignatureLength.selector);
        verifier.verify(key, message, new bytes(3308), "");
        assertEq(verifier.verify(key, bytes32(0), new bytes(3310)), bytes4(0xffffffff));
    }

    function testRejectsMalformedKey() public {
        vm.expectRevert(BadPubKeyBlob.selector);
        verifier.verify(new bytes(1952), message, signature, "");
        vm.expectRevert(BadPubKeyBlob.selector);
        verifier.verify(new bytes(38112), message, signature, "");
    }

    function testRejectsOversizedContext() public {
        vm.expectRevert(ZKNOX_dilithium65.ContextTooLong.selector);
        verifier.verify(key, message, signature, new bytes(256));
    }

    function testRejectsWrongHelperAtDeployment() public {
        vm.expectRevert(ZKNOX_dilithium65.BadHelper.selector);
        new PQVerifier(address(0xbeef));
    }

    function testRejectsHelperSubstitution() public {
        vm.etch(helper, hex"00");
        vm.expectRevert(ZKNOX_dilithium65.BadHelper.selector);
        verifier.verify(key, message, signature, "");
    }

    function testDeployedCodeFitsEvmLimit() public view {
        assertLe(address(verifier).code.length, 24576);
        assertEq(helper.code.length, 21622);
    }
}
