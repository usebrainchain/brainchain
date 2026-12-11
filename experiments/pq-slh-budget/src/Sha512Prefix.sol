// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

// SHA-512 compression derives from the pinned SCL source; see vendor/scl/LICENSE.
library Sha512Prefix {
    function seed(bytes24 value) internal pure returns (bytes32[2] memory) {
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        bytes32[2] memory initial = [
            bytes32(0x6a09e667f3bcc908bb67ae8584caa73b3c6ef372fe94f82ba54ff53a5f1d36f1),
            bytes32(0x510e527fade682d19b05688c2b3e6c1f1f83d9abfb41bd6b5be0cd19137e2179)
        ];
        (bytes32 high, bytes32 low) = _hash(abi.encodePacked(value, new bytes(104)), initial, 0);
        assembly { mstore(0x40, checkpoint) }
        return [high, low];
    }

    function finish(bytes32[2] memory state, bytes memory suffix) internal pure returns (bytes32, bytes32) {
        require(suffix.length <= 8192, "suffix limit");
        return _hash(suffix, state, 1);
    }

    // Mode 0 compresses an unpadded seed block; 1 and 2 finalize after 128 and 0 prior bytes.
    function _hash(bytes memory message, bytes32[2] memory state, uint256 mode)
        private pure returns (bytes32 high, bytes32 low)
    {
        assembly {
            high := mload(0x40) // base of the scratch area
            mstore(add(high, 0x0), 0x428a2f98d728ae22)
            mstore(add(high, 0x20), 0x7137449123ef65cd)
            mstore(add(high, 0x40), 0xb5c0fbcfec4d3b2f)
            mstore(add(high, 0x60), 0xe9b5dba58189dbbc)
            mstore(add(high, 0x80), 0x3956c25bf348b538)
            mstore(add(high, 0xa0), 0x59f111f1b605d019)
            mstore(add(high, 0xc0), 0x923f82a4af194f9b)
            mstore(add(high, 0xe0), 0xab1c5ed5da6d8118)
            mstore(add(high, 0x100), 0xd807aa98a3030242)
            mstore(add(high, 0x120), 0x12835b0145706fbe)
            mstore(add(high, 0x140), 0x243185be4ee4b28c)
            mstore(add(high, 0x160), 0x550c7dc3d5ffb4e2)
            mstore(add(high, 0x180), 0x72be5d74f27b896f)
            mstore(add(high, 0x1a0), 0x80deb1fe3b1696b1)
            mstore(add(high, 0x1c0), 0x9bdc06a725c71235)
            mstore(add(high, 0x1e0), 0xc19bf174cf692694)
            mstore(add(high, 0x200), 0xe49b69c19ef14ad2)
            mstore(add(high, 0x220), 0xefbe4786384f25e3)
            mstore(add(high, 0x240), 0xfc19dc68b8cd5b5)
            mstore(add(high, 0x260), 0x240ca1cc77ac9c65)
            mstore(add(high, 0x280), 0x2de92c6f592b0275)
            mstore(add(high, 0x2a0), 0x4a7484aa6ea6e483)
            mstore(add(high, 0x2c0), 0x5cb0a9dcbd41fbd4)
            mstore(add(high, 0x2e0), 0x76f988da831153b5)
            mstore(add(high, 0x300), 0x983e5152ee66dfab)
            mstore(add(high, 0x320), 0xa831c66d2db43210)
            mstore(add(high, 0x340), 0xb00327c898fb213f)
            mstore(add(high, 0x360), 0xbf597fc7beef0ee4)
            mstore(add(high, 0x380), 0xc6e00bf33da88fc2)
            mstore(add(high, 0x3a0), 0xd5a79147930aa725)
            mstore(add(high, 0x3c0), 0x6ca6351e003826f)
            mstore(add(high, 0x3e0), 0x142929670a0e6e70)
            mstore(add(high, 0x400), 0x27b70a8546d22ffc)
            mstore(add(high, 0x420), 0x2e1b21385c26c926)
            mstore(add(high, 0x440), 0x4d2c6dfc5ac42aed)
            mstore(add(high, 0x460), 0x53380d139d95b3df)
            mstore(add(high, 0x480), 0x650a73548baf63de)
            mstore(add(high, 0x4a0), 0x766a0abb3c77b2a8)
            mstore(add(high, 0x4c0), 0x81c2c92e47edaee6)
            mstore(add(high, 0x4e0), 0x92722c851482353b)
            mstore(add(high, 0x500), 0xa2bfe8a14cf10364)
            mstore(add(high, 0x520), 0xa81a664bbc423001)
            mstore(add(high, 0x540), 0xc24b8b70d0f89791)
            mstore(add(high, 0x560), 0xc76c51a30654be30)
            mstore(add(high, 0x580), 0xd192e819d6ef5218)
            mstore(add(high, 0x5a0), 0xd69906245565a910)
            mstore(add(high, 0x5c0), 0xf40e35855771202a)
            mstore(add(high, 0x5e0), 0x106aa07032bbd1b8)
            mstore(add(high, 0x600), 0x19a4c116b8d2d0c8)
            mstore(add(high, 0x620), 0x1e376c085141ab53)
            mstore(add(high, 0x640), 0x2748774cdf8eeb99)
            mstore(add(high, 0x660), 0x34b0bcb5e19b48a8)
            mstore(add(high, 0x680), 0x391c0cb3c5c95a63)
            mstore(add(high, 0x6a0), 0x4ed8aa4ae3418acb)
            mstore(add(high, 0x6c0), 0x5b9cca4f7763e373)
            mstore(add(high, 0x6e0), 0x682e6ff3d6b2b8a3)
            mstore(add(high, 0x700), 0x748f82ee5defb2fc)
            mstore(add(high, 0x720), 0x78a5636f43172f60)
            mstore(add(high, 0x740), 0x84c87814a1f0ab72)
            mstore(add(high, 0x760), 0x8cc702081a6439ec)
            mstore(add(high, 0x780), 0x90befffa23631e28)
            mstore(add(high, 0x7a0), 0xa4506cebde82bde9)
            mstore(add(high, 0x7c0), 0xbef9a3f7b2c67915)
            mstore(add(high, 0x7e0), 0xc67178f2e372532b)
            mstore(add(high, 0x800), 0xca273eceea26619c)
            mstore(add(high, 0x820), 0xd186b8c721c0c207)
            mstore(add(high, 0x840), 0xeada7dd6cde0eb1e)
            mstore(add(high, 0x860), 0xf57d4f7fee6ed178)
            mstore(add(high, 0x880), 0x6f067aa72176fba)
            mstore(add(high, 0x8a0), 0xa637dc5a2c898a6)
            mstore(add(high, 0x8c0), 0x113f9804bef90dae)
            mstore(add(high, 0x8e0), 0x1b710b35131c471b)
            mstore(add(high, 0x900), 0x28db77f523047d84)
            mstore(add(high, 0x920), 0x32caab7b40c72493)
            mstore(add(high, 0x940), 0x3c9ebe0a15c9bebc)
            mstore(add(high, 0x960), 0x431d67c49c100d4c)
            mstore(add(high, 0x980), 0x4cc5d4becb3e42b6)
            mstore(add(high, 0x9a0), 0x597f299cfc657e2a)
            mstore(add(high, 0x9c0), 0x5fcb6fab3ad6faec)
            mstore(add(high, 0x9e0), 0x6c44198c4a475817)
            {
                let len := mload(message)
                let buf := add(high, 0x1f00)
                let n := len
                if mode { n := shl(7, shr(7, add(len, 0x90))) }
                for { let i := 0 } lt(i, n) { i := add(i, 0x20) } { mstore(add(buf, i), 0) }
                for { let i := 0 } lt(i, len) { i := add(i, 0x20) } { mstore(add(buf, i), mload(add(message, add(0x20, i)))) }
                if and(len, 0x1f) {
                    let pt := add(buf, and(len, not(0x1f)))
                    mstore(pt, and(mload(pt), not(shr(shl(3, and(len, 0x1f)), not(0)))))
                }
                if mode {
                    mstore8(add(buf, len), 0x80)
                    let pt := add(buf, sub(n, 0x20))
                    mstore(pt, or(and(mload(pt), not(0xffffffffffffffffffffffffffffffff)), shl(3, add(len, mul(eq(mode, 1), 128)))))
                }
                message := buf // first block
                low := add(buf, n) // end of the padded message
            }
            let a := shr(192, mload(state))
            let b := and(shr(128, mload(state)), 0xffffffffffffffff)
            let c := and(shr(64, mload(state)), 0xffffffffffffffff)
            let d := and(mload(state), 0xffffffffffffffff)
            let e := shr(192, mload(add(state, 32)))
            let f := and(shr(128, mload(add(state, 32))), 0xffffffffffffffff)
            let g := and(shr(64, mload(add(state, 32))), 0xffffffffffffffff)
            let h := and(mload(add(state, 32)), 0xffffffffffffffff)
            for {} lt(message, low) { message := add(message, 0x80) } {
                schedule(high, message)
                // save the state for the feed-forward
                mstore(add(high, 0x1e00), a)
                mstore(add(high, 0x1e20), b)
                mstore(add(high, 0x1e40), c)
                mstore(add(high, 0x1e60), d)
                mstore(add(high, 0x1e80), e)
                mstore(add(high, 0x1ea0), f)
                mstore(add(high, 0x1ec0), g)
                mstore(add(high, 0x1ee0), h)
                // 80 rounds, 8 per iteration
                for { let kw := add(high, 0x1400) } lt(kw, add(high, 0x1e00)) { kw := add(kw, 0x100) } {
                    {
                        let x := or(e, shl(64, e))
                        h := add(add(h, xor(xor(shr(14, x), shr(18, x)), shr(41, x))), add(xor(g, and(e, xor(f, g))), mload(add(kw, 0x0))))
                        d := and(add(d, h), 0xffffffffffffffff)
                        x := or(a, shl(64, a))
                        h := and(add(h, add(xor(xor(shr(28, x), shr(34, x)), shr(39, x)), or(and(a, b), and(c, or(a, b))))), 0xffffffffffffffff)
                    }
                    {
                        let x := or(d, shl(64, d))
                        g := add(add(g, xor(xor(shr(14, x), shr(18, x)), shr(41, x))), add(xor(f, and(d, xor(e, f))), mload(add(kw, 0x20))))
                        c := and(add(c, g), 0xffffffffffffffff)
                        x := or(h, shl(64, h))
                        g := and(add(g, add(xor(xor(shr(28, x), shr(34, x)), shr(39, x)), or(and(h, a), and(b, or(h, a))))), 0xffffffffffffffff)
                    }
                    {
                        let x := or(c, shl(64, c))
                        f := add(add(f, xor(xor(shr(14, x), shr(18, x)), shr(41, x))), add(xor(e, and(c, xor(d, e))), mload(add(kw, 0x40))))
                        b := and(add(b, f), 0xffffffffffffffff)
                        x := or(g, shl(64, g))
                        f := and(add(f, add(xor(xor(shr(28, x), shr(34, x)), shr(39, x)), or(and(g, h), and(a, or(g, h))))), 0xffffffffffffffff)
                    }
                    {
                        let x := or(b, shl(64, b))
                        e := add(add(e, xor(xor(shr(14, x), shr(18, x)), shr(41, x))), add(xor(d, and(b, xor(c, d))), mload(add(kw, 0x60))))
                        a := and(add(a, e), 0xffffffffffffffff)
                        x := or(f, shl(64, f))
                        e := and(add(e, add(xor(xor(shr(28, x), shr(34, x)), shr(39, x)), or(and(f, g), and(h, or(f, g))))), 0xffffffffffffffff)
                    }
                    {
                        let x := or(a, shl(64, a))
                        d := add(add(d, xor(xor(shr(14, x), shr(18, x)), shr(41, x))), add(xor(c, and(a, xor(b, c))), mload(add(kw, 0x80))))
                        h := and(add(h, d), 0xffffffffffffffff)
                        x := or(e, shl(64, e))
                        d := and(add(d, add(xor(xor(shr(28, x), shr(34, x)), shr(39, x)), or(and(e, f), and(g, or(e, f))))), 0xffffffffffffffff)
                    }
                    {
                        let x := or(h, shl(64, h))
                        c := add(add(c, xor(xor(shr(14, x), shr(18, x)), shr(41, x))), add(xor(b, and(h, xor(a, b))), mload(add(kw, 0xa0))))
                        g := and(add(g, c), 0xffffffffffffffff)
                        x := or(d, shl(64, d))
                        c := and(add(c, add(xor(xor(shr(28, x), shr(34, x)), shr(39, x)), or(and(d, e), and(f, or(d, e))))), 0xffffffffffffffff)
                    }
                    {
                        let x := or(g, shl(64, g))
                        b := add(add(b, xor(xor(shr(14, x), shr(18, x)), shr(41, x))), add(xor(a, and(g, xor(h, a))), mload(add(kw, 0xc0))))
                        f := and(add(f, b), 0xffffffffffffffff)
                        x := or(c, shl(64, c))
                        b := and(add(b, add(xor(xor(shr(28, x), shr(34, x)), shr(39, x)), or(and(c, d), and(e, or(c, d))))), 0xffffffffffffffff)
                    }
                    {
                        let x := or(f, shl(64, f))
                        a := add(add(a, xor(xor(shr(14, x), shr(18, x)), shr(41, x))), add(xor(h, and(f, xor(g, h))), mload(add(kw, 0xe0))))
                        e := and(add(e, a), 0xffffffffffffffff)
                        x := or(b, shl(64, b))
                        a := and(add(a, add(xor(xor(shr(28, x), shr(34, x)), shr(39, x)), or(and(b, c), and(d, or(b, c))))), 0xffffffffffffffff)
                    }
                }
                a := and(add(a, mload(add(high, 0x1e00))), 0xffffffffffffffff)
                b := and(add(b, mload(add(high, 0x1e20))), 0xffffffffffffffff)
                c := and(add(c, mload(add(high, 0x1e40))), 0xffffffffffffffff)
                d := and(add(d, mload(add(high, 0x1e60))), 0xffffffffffffffff)
                e := and(add(e, mload(add(high, 0x1e80))), 0xffffffffffffffff)
                f := and(add(f, mload(add(high, 0x1ea0))), 0xffffffffffffffff)
                g := and(add(g, mload(add(high, 0x1ec0))), 0xffffffffffffffff)
                h := and(add(h, mload(add(high, 0x1ee0))), 0xffffffffffffffff)
            }
            high := or(or(shl(192, a), shl(128, b)), or(shl(64, c), d))
            low := or(or(shl(192, e), shl(128, f)), or(shl(64, g), h))
            // W[t] and W[t+1] depend only on earlier words and share one packed operation.
            function schedule(base, blockPtr) {
                for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                    let x := mload(add(blockPtr, shl(5, i)))
                    let word0 := shr(192, x)
                    let word1 := and(shr(128, x), 0xffffffffffffffff)
                    let word2 := and(shr(64, x), 0xffffffffffffffff)
                    let word3 := and(x, 0xffffffffffffffff)
                    let wp := add(add(base, 0xa00), shl(6, i))
                    mstore(wp, or(word0, shl(128, word1)))
                    mstore(add(wp, 32), or(word2, shl(128, word3)))
                    let kp := add(base, shl(7, i))
                    let kw := add(kp, 0x1400)
                    mstore(kw, add(word0, mload(kp)))
                    mstore(add(kw, 32), add(word1, mload(add(kp, 32))))
                    mstore(add(kw, 64), add(word2, mload(add(kp, 64))))
                    mstore(add(kw, 96), add(word3, mload(add(kp, 96))))
                }
                for { let t := add(base, 0xb00) } lt(t, add(base, 0xf00)) { t := add(t, 0x80) } {
                    {
                    let w := mload(sub(t, 0x20))
                    let x := or(w, shl(64, w))
                    w := add(and(xor(xor(shr(19, x), shr(61, x)), shr(6, w)), 0xffffffffffffffff0000000000000000ffffffffffffffff), or(shr(128, mload(sub(t, 0x80))), shl(128, mload(sub(t, 0x60)))))
                    x := or(shr(128, mload(sub(t, 0x100))), shl(128, mload(sub(t, 0xe0))))
                    w := add(w, add(and(xor(xor(shr(1, or(x, shl(64, x))), shr(8, or(x, shl(64, x)))), shr(7, x)), 0xffffffffffffffff0000000000000000ffffffffffffffff), mload(sub(t, 0x100))))
                    w := and(w, 0xffffffffffffffff0000000000000000ffffffffffffffff)
                    mstore(add(t, 0x0), w)
                    let kw := add(sub(shl(1, t), base), 0x0)
                    let kp := sub(kw, 0x1400)
                    mstore(kw, add(and(w, 0xffffffffffffffff), mload(kp)))
                    mstore(add(kw, 32), add(shr(128, w), mload(add(kp, 32))))
                    }
                    {
                    let w := mload(t)
                    let x := or(w, shl(64, w))
                    w := add(and(xor(xor(shr(19, x), shr(61, x)), shr(6, w)), 0xffffffffffffffff0000000000000000ffffffffffffffff), or(shr(128, mload(sub(t, 0x60))), shl(128, mload(sub(t, 0x40)))))
                    x := or(shr(128, mload(sub(t, 0xe0))), shl(128, mload(sub(t, 0xc0))))
                    w := add(w, add(and(xor(xor(shr(1, or(x, shl(64, x))), shr(8, or(x, shl(64, x)))), shr(7, x)), 0xffffffffffffffff0000000000000000ffffffffffffffff), mload(sub(t, 0xe0))))
                    w := and(w, 0xffffffffffffffff0000000000000000ffffffffffffffff)
                    mstore(add(t, 0x20), w)
                    let kw := add(sub(shl(1, t), base), 0x40)
                    let kp := sub(kw, 0x1400)
                    mstore(kw, add(and(w, 0xffffffffffffffff), mload(kp)))
                    mstore(add(kw, 32), add(shr(128, w), mload(add(kp, 32))))
                    }
                    {
                    let w := mload(add(t, 0x20))
                    let x := or(w, shl(64, w))
                    w := add(and(xor(xor(shr(19, x), shr(61, x)), shr(6, w)), 0xffffffffffffffff0000000000000000ffffffffffffffff), or(shr(128, mload(sub(t, 0x40))), shl(128, mload(sub(t, 0x20)))))
                    x := or(shr(128, mload(sub(t, 0xc0))), shl(128, mload(sub(t, 0xa0))))
                    w := add(w, add(and(xor(xor(shr(1, or(x, shl(64, x))), shr(8, or(x, shl(64, x)))), shr(7, x)), 0xffffffffffffffff0000000000000000ffffffffffffffff), mload(sub(t, 0xc0))))
                    w := and(w, 0xffffffffffffffff0000000000000000ffffffffffffffff)
                    mstore(add(t, 0x40), w)
                    let kw := add(sub(shl(1, t), base), 0x80)
                    let kp := sub(kw, 0x1400)
                    mstore(kw, add(and(w, 0xffffffffffffffff), mload(kp)))
                    mstore(add(kw, 32), add(shr(128, w), mload(add(kp, 32))))
                    }
                    {
                    let w := mload(add(t, 0x40))
                    let x := or(w, shl(64, w))
                    w := add(and(xor(xor(shr(19, x), shr(61, x)), shr(6, w)), 0xffffffffffffffff0000000000000000ffffffffffffffff), or(shr(128, mload(sub(t, 0x20))), shl(128, mload(t))))
                    x := or(shr(128, mload(sub(t, 0xa0))), shl(128, mload(sub(t, 0x80))))
                    w := add(w, add(and(xor(xor(shr(1, or(x, shl(64, x))), shr(8, or(x, shl(64, x)))), shr(7, x)), 0xffffffffffffffff0000000000000000ffffffffffffffff), mload(sub(t, 0xa0))))
                    w := and(w, 0xffffffffffffffff0000000000000000ffffffffffffffff)
                    mstore(add(t, 0x60), w)
                    let kw := add(sub(shl(1, t), base), 0xc0)
                    let kp := sub(kw, 0x1400)
                    mstore(kw, add(and(w, 0xffffffffffffffff), mload(kp)))
                    mstore(add(kw, 32), add(shr(128, w), mload(add(kp, 32))))
                    }
                }
            }
        }
    }
    function hash(bytes memory message) internal pure returns (bytes32 high, bytes32 low) {
        require(message.length <= 16384, "message limit");
        uint256 checkpoint;
        assembly { checkpoint := mload(0x40) }
        bytes32[2] memory initial = [
            bytes32(0x6a09e667f3bcc908bb67ae8584caa73b3c6ef372fe94f82ba54ff53a5f1d36f1),
            bytes32(0x510e527fade682d19b05688c2b3e6c1f1f83d9abfb41bd6b5be0cd19137e2179)
        ];
        (high, low) = _hash(message, initial, 2);
        assembly { mstore(0x40, checkpoint) }
    }

    // The 16-bit gaps absorb carries; rotate masks keep every lane independent.
    function finishTriple(bytes32[2] memory state, bytes memory first, bytes memory second, bytes memory third)
        internal pure returns (bytes24 firstDigest, bytes24 secondDigest, bytes24 thirdDigest)
    {
        require(first.length == 70 && second.length == 70 && third.length == 70, "triple length");
        bytes memory constants = hex"00000000428a2f98d728ae220000428a2f98d728ae220000428a2f98d728ae22000000007137449123ef65cd00007137449123ef65cd00007137449123ef65cd00000000b5c0fbcfec4d3b2f0000b5c0fbcfec4d3b2f0000b5c0fbcfec4d3b2f00000000e9b5dba58189dbbc0000e9b5dba58189dbbc0000e9b5dba58189dbbc000000003956c25bf348b53800003956c25bf348b53800003956c25bf348b5380000000059f111f1b605d019000059f111f1b605d019000059f111f1b605d01900000000923f82a4af194f9b0000923f82a4af194f9b0000923f82a4af194f9b00000000ab1c5ed5da6d81180000ab1c5ed5da6d81180000ab1c5ed5da6d811800000000d807aa98a30302420000d807aa98a30302420000d807aa98a30302420000000012835b0145706fbe000012835b0145706fbe000012835b0145706fbe00000000243185be4ee4b28c0000243185be4ee4b28c0000243185be4ee4b28c00000000550c7dc3d5ffb4e20000550c7dc3d5ffb4e20000550c7dc3d5ffb4e20000000072be5d74f27b896f000072be5d74f27b896f000072be5d74f27b896f0000000080deb1fe3b1696b1000080deb1fe3b1696b1000080deb1fe3b1696b1000000009bdc06a725c7123500009bdc06a725c7123500009bdc06a725c7123500000000c19bf174cf6926940000c19bf174cf6926940000c19bf174cf69269400000000e49b69c19ef14ad20000e49b69c19ef14ad20000e49b69c19ef14ad200000000efbe4786384f25e30000efbe4786384f25e30000efbe4786384f25e3000000000fc19dc68b8cd5b500000fc19dc68b8cd5b500000fc19dc68b8cd5b500000000240ca1cc77ac9c650000240ca1cc77ac9c650000240ca1cc77ac9c65000000002de92c6f592b027500002de92c6f592b027500002de92c6f592b0275000000004a7484aa6ea6e48300004a7484aa6ea6e48300004a7484aa6ea6e483000000005cb0a9dcbd41fbd400005cb0a9dcbd41fbd400005cb0a9dcbd41fbd40000000076f988da831153b5000076f988da831153b5000076f988da831153b500000000983e5152ee66dfab0000983e5152ee66dfab0000983e5152ee66dfab00000000a831c66d2db432100000a831c66d2db432100000a831c66d2db4321000000000b00327c898fb213f0000b00327c898fb213f0000b00327c898fb213f00000000bf597fc7beef0ee40000bf597fc7beef0ee40000bf597fc7beef0ee400000000c6e00bf33da88fc20000c6e00bf33da88fc20000c6e00bf33da88fc200000000d5a79147930aa7250000d5a79147930aa7250000d5a79147930aa7250000000006ca6351e003826f000006ca6351e003826f000006ca6351e003826f00000000142929670a0e6e700000142929670a0e6e700000142929670a0e6e700000000027b70a8546d22ffc000027b70a8546d22ffc000027b70a8546d22ffc000000002e1b21385c26c92600002e1b21385c26c92600002e1b21385c26c926000000004d2c6dfc5ac42aed00004d2c6dfc5ac42aed00004d2c6dfc5ac42aed0000000053380d139d95b3df000053380d139d95b3df000053380d139d95b3df00000000650a73548baf63de0000650a73548baf63de0000650a73548baf63de00000000766a0abb3c77b2a80000766a0abb3c77b2a80000766a0abb3c77b2a80000000081c2c92e47edaee6000081c2c92e47edaee6000081c2c92e47edaee60000000092722c851482353b000092722c851482353b000092722c851482353b00000000a2bfe8a14cf103640000a2bfe8a14cf103640000a2bfe8a14cf1036400000000a81a664bbc4230010000a81a664bbc4230010000a81a664bbc42300100000000c24b8b70d0f897910000c24b8b70d0f897910000c24b8b70d0f8979100000000c76c51a30654be300000c76c51a30654be300000c76c51a30654be3000000000d192e819d6ef52180000d192e819d6ef52180000d192e819d6ef521800000000d69906245565a9100000d69906245565a9100000d69906245565a91000000000f40e35855771202a0000f40e35855771202a0000f40e35855771202a00000000106aa07032bbd1b80000106aa07032bbd1b80000106aa07032bbd1b80000000019a4c116b8d2d0c8000019a4c116b8d2d0c8000019a4c116b8d2d0c8000000001e376c085141ab5300001e376c085141ab5300001e376c085141ab53000000002748774cdf8eeb9900002748774cdf8eeb9900002748774cdf8eeb990000000034b0bcb5e19b48a8000034b0bcb5e19b48a8000034b0bcb5e19b48a800000000391c0cb3c5c95a630000391c0cb3c5c95a630000391c0cb3c5c95a63000000004ed8aa4ae3418acb00004ed8aa4ae3418acb00004ed8aa4ae3418acb000000005b9cca4f7763e37300005b9cca4f7763e37300005b9cca4f7763e37300000000682e6ff3d6b2b8a30000682e6ff3d6b2b8a30000682e6ff3d6b2b8a300000000748f82ee5defb2fc0000748f82ee5defb2fc0000748f82ee5defb2fc0000000078a5636f43172f60000078a5636f43172f60000078a5636f43172f600000000084c87814a1f0ab72000084c87814a1f0ab72000084c87814a1f0ab72000000008cc702081a6439ec00008cc702081a6439ec00008cc702081a6439ec0000000090befffa23631e28000090befffa23631e28000090befffa23631e2800000000a4506cebde82bde90000a4506cebde82bde90000a4506cebde82bde900000000bef9a3f7b2c679150000bef9a3f7b2c679150000bef9a3f7b2c6791500000000c67178f2e372532b0000c67178f2e372532b0000c67178f2e372532b00000000ca273eceea26619c0000ca273eceea26619c0000ca273eceea26619c00000000d186b8c721c0c2070000d186b8c721c0c2070000d186b8c721c0c20700000000eada7dd6cde0eb1e0000eada7dd6cde0eb1e0000eada7dd6cde0eb1e00000000f57d4f7fee6ed1780000f57d4f7fee6ed1780000f57d4f7fee6ed1780000000006f067aa72176fba000006f067aa72176fba000006f067aa72176fba000000000a637dc5a2c898a600000a637dc5a2c898a600000a637dc5a2c898a600000000113f9804bef90dae0000113f9804bef90dae0000113f9804bef90dae000000001b710b35131c471b00001b710b35131c471b00001b710b35131c471b0000000028db77f523047d84000028db77f523047d84000028db77f523047d840000000032caab7b40c72493000032caab7b40c72493000032caab7b40c72493000000003c9ebe0a15c9bebc00003c9ebe0a15c9bebc00003c9ebe0a15c9bebc00000000431d67c49c100d4c0000431d67c49c100d4c0000431d67c49c100d4c000000004cc5d4becb3e42b600004cc5d4becb3e42b600004cc5d4becb3e42b600000000597f299cfc657e2a0000597f299cfc657e2a0000597f299cfc657e2a000000005fcb6fab3ad6faec00005fcb6fab3ad6faec00005fcb6fab3ad6faec000000006c44198c4a47581700006c44198c4a47581700006c44198c4a475817";
        assembly {
            let high := add(constants, 32)
            { let word := shr(192, mload(state)) mstore(add(high, 0x1e00), or(word, or(shl(80, word), shl(160, word)))) }
            { let word := and(shr(128, mload(state)), 0xffffffffffffffff) mstore(add(high, 0x1e20), or(word, or(shl(80, word), shl(160, word)))) }
            { let word := and(shr(64, mload(state)), 0xffffffffffffffff) mstore(add(high, 0x1e40), or(word, or(shl(80, word), shl(160, word)))) }
            { let word := and(mload(state), 0xffffffffffffffff) mstore(add(high, 0x1e60), or(word, or(shl(80, word), shl(160, word)))) }
            { let word := shr(192, mload(add(state, 32))) mstore(add(high, 0x1e80), or(word, or(shl(80, word), shl(160, word)))) }
            { let word := and(shr(128, mload(add(state, 32))), 0xffffffffffffffff) mstore(add(high, 0x1ea0), or(word, or(shl(80, word), shl(160, word)))) }
            { let word := and(shr(64, mload(add(state, 32))), 0xffffffffffffffff) mstore(add(high, 0x1ec0), or(word, or(shl(80, word), shl(160, word)))) }
            { let word := and(mload(add(state, 32)), 0xffffffffffffffff) mstore(add(high, 0x1ee0), or(word, or(shl(80, word), shl(160, word)))) }
            for { let i := 0 } lt(i, 8) { i := add(i, 1) } {
                let word := or(shr(192, mload(add(first, add(32, mul(i, 8))))), or(shl(80, shr(192, mload(add(second, add(32, mul(i, 8)))))), shl(160, shr(192, mload(add(third, add(32, mul(i, 8))))))))
                let offset := mul(i, 32)
                mstore(add(add(high, 0xa00), offset), word)
                mstore(add(add(high, 0x1400), offset), add(word, mload(add(high, offset))))
            }
            {
                let word := or(or(and(shr(192, mload(add(first, 96))), 0xffffffffffff0000), 0x8000), or(shl(80, or(and(shr(192, mload(add(second, 96))), 0xffffffffffff0000), 0x8000)), shl(160, or(and(shr(192, mload(add(third, 96))), 0xffffffffffff0000), 0x8000))))
                mstore(add(high, 0xb00), word)
                mstore(add(high, 0x1500), add(word, mload(add(high, 0x100))))
            }
            for { let offset := 0x120 } lt(offset, 0x1e0) { offset := add(offset, 32) } {
                mstore(add(add(high, 0xa00), offset), 0)
                mstore(add(add(high, 0x1400), offset), mload(add(high, offset)))
            }
            mstore(add(high, 0xbe0), 0x6300000000000000000063000000000000000000630)
            mstore(add(high, 0x15e0), add(0x6300000000000000000063000000000000000000630, mload(add(high, 0x1e0))))
            firstDigest, secondDigest, thirdDigest := compressTriple(high)
            // Only scalar outputs escape; the table and subsequent scratch are dead.
            mstore(0x40, sub(high, 32))
            function compressTriple(base) -> firstOut, secondOut, thirdOut {
                let a := mload(add(base, 0x1e00))
                let b := mload(add(base, 0x1e20))
                let c := mload(add(base, 0x1e40))
                let d := mload(add(base, 0x1e60))
                let e := mload(add(base, 0x1e80))
                let f := mload(add(base, 0x1ea0))
                let g := mload(add(base, 0x1ec0))
                let h := mload(add(base, 0x1ee0))
                for { let t := add(base, 0xc00) } lt(t, add(base, 0x1400)) { t := add(t, 0x80) } {
                    {
                    let w := mload(sub(t, 0x40))
                    let x := w
                    w := add(xor(xor(or(and(shr(19, w), 0x1fffffffffff000000001fffffffffff000000001fffffffffff), and(shl(45, w), 0xffffe000000000000000ffffe000000000000000ffffe00000000000)), or(and(shr(61, w), 0x70000000000000000000700000000000000000007), and(shl(3, w), 0xfffffffffffffff80000fffffffffffffff80000fffffffffffffff8))), and(shr(6, w), 0x3ffffffffffffff000003ffffffffffffff000003ffffffffffffff)), mload(sub(t, 0xe0)))
                    x := mload(sub(t, 0x1e0))
                    w := add(w, add(xor(xor(or(and(shr(1, x), 0x7fffffffffffffff00007fffffffffffffff00007fffffffffffffff), and(shl(63, x), 0x80000000000000000000800000000000000000008000000000000000)), or(and(shr(8, x), 0xffffffffffffff000000ffffffffffffff000000ffffffffffffff), and(shl(56, x), 0xff000000000000000000ff000000000000000000ff00000000000000))), and(shr(7, x), 0x1ffffffffffffff000001ffffffffffffff000001ffffffffffffff)), mload(sub(t, 0x200))))
                    w := and(w, 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    mstore(add(t, 0x0), w)
                    mstore(add(t, 0xa00), add(w, mload(sub(t, 0xa00))))
                    }
                    {
                    let w := mload(sub(t, 0x20))
                    let x := w
                    w := add(xor(xor(or(and(shr(19, w), 0x1fffffffffff000000001fffffffffff000000001fffffffffff), and(shl(45, w), 0xffffe000000000000000ffffe000000000000000ffffe00000000000)), or(and(shr(61, w), 0x70000000000000000000700000000000000000007), and(shl(3, w), 0xfffffffffffffff80000fffffffffffffff80000fffffffffffffff8))), and(shr(6, w), 0x3ffffffffffffff000003ffffffffffffff000003ffffffffffffff)), mload(sub(t, 0xc0)))
                    x := mload(sub(t, 0x1c0))
                    w := add(w, add(xor(xor(or(and(shr(1, x), 0x7fffffffffffffff00007fffffffffffffff00007fffffffffffffff), and(shl(63, x), 0x80000000000000000000800000000000000000008000000000000000)), or(and(shr(8, x), 0xffffffffffffff000000ffffffffffffff000000ffffffffffffff), and(shl(56, x), 0xff000000000000000000ff000000000000000000ff00000000000000))), and(shr(7, x), 0x1ffffffffffffff000001ffffffffffffff000001ffffffffffffff)), mload(sub(t, 0x1e0))))
                    w := and(w, 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    mstore(add(t, 0x20), w)
                    mstore(add(t, 0xa20), add(w, mload(sub(t, 0x9e0))))
                    }
                    {
                    let w := mload(t)
                    let x := w
                    w := add(xor(xor(or(and(shr(19, w), 0x1fffffffffff000000001fffffffffff000000001fffffffffff), and(shl(45, w), 0xffffe000000000000000ffffe000000000000000ffffe00000000000)), or(and(shr(61, w), 0x70000000000000000000700000000000000000007), and(shl(3, w), 0xfffffffffffffff80000fffffffffffffff80000fffffffffffffff8))), and(shr(6, w), 0x3ffffffffffffff000003ffffffffffffff000003ffffffffffffff)), mload(sub(t, 0xa0)))
                    x := mload(sub(t, 0x1a0))
                    w := add(w, add(xor(xor(or(and(shr(1, x), 0x7fffffffffffffff00007fffffffffffffff00007fffffffffffffff), and(shl(63, x), 0x80000000000000000000800000000000000000008000000000000000)), or(and(shr(8, x), 0xffffffffffffff000000ffffffffffffff000000ffffffffffffff), and(shl(56, x), 0xff000000000000000000ff000000000000000000ff00000000000000))), and(shr(7, x), 0x1ffffffffffffff000001ffffffffffffff000001ffffffffffffff)), mload(sub(t, 0x1c0))))
                    w := and(w, 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    mstore(add(t, 0x40), w)
                    mstore(add(t, 0xa40), add(w, mload(sub(t, 0x9c0))))
                    }
                    {
                    let w := mload(add(t, 0x20))
                    let x := w
                    w := add(xor(xor(or(and(shr(19, w), 0x1fffffffffff000000001fffffffffff000000001fffffffffff), and(shl(45, w), 0xffffe000000000000000ffffe000000000000000ffffe00000000000)), or(and(shr(61, w), 0x70000000000000000000700000000000000000007), and(shl(3, w), 0xfffffffffffffff80000fffffffffffffff80000fffffffffffffff8))), and(shr(6, w), 0x3ffffffffffffff000003ffffffffffffff000003ffffffffffffff)), mload(sub(t, 0x80)))
                    x := mload(sub(t, 0x180))
                    w := add(w, add(xor(xor(or(and(shr(1, x), 0x7fffffffffffffff00007fffffffffffffff00007fffffffffffffff), and(shl(63, x), 0x80000000000000000000800000000000000000008000000000000000)), or(and(shr(8, x), 0xffffffffffffff000000ffffffffffffff000000ffffffffffffff), and(shl(56, x), 0xff000000000000000000ff000000000000000000ff00000000000000))), and(shr(7, x), 0x1ffffffffffffff000001ffffffffffffff000001ffffffffffffff)), mload(sub(t, 0x1a0))))
                    w := and(w, 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    mstore(add(t, 0x60), w)
                    mstore(add(t, 0xa60), add(w, mload(sub(t, 0x9a0))))
                    }
                }
                // 80 rounds, 8 per iteration
                for { let kw := add(base, 0x1400) } lt(kw, add(base, 0x1e00)) { kw := add(kw, 0x100) } {
                    {
                        let x := e
                        h := add(add(h, xor(xor(or(and(shr(14, x), 0x3ffffffffffff00000003ffffffffffff00000003ffffffffffff), and(shl(50, x), 0xfffc0000000000000000fffc0000000000000000fffc000000000000)), or(and(shr(18, x), 0x3fffffffffff000000003fffffffffff000000003fffffffffff), and(shl(46, x), 0xffffc000000000000000ffffc000000000000000ffffc00000000000))), or(and(shr(41, x), 0x7fffff000000000000007fffff000000000000007fffff), and(shl(23, x), 0xffffffffff8000000000ffffffffff8000000000ffffffffff800000)))), add(xor(g, and(e, xor(f, g))), mload(add(kw, 0x0))))
                        d := and(add(d, h), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                        x := a
                        h := and(add(h, add(xor(xor(or(and(shr(28, x), 0xfffffffff00000000000fffffffff00000000000fffffffff), and(shl(36, x), 0xfffffff0000000000000fffffff0000000000000fffffff000000000)), or(and(shr(34, x), 0x3fffffff0000000000003fffffff0000000000003fffffff), and(shl(30, x), 0xffffffffc00000000000ffffffffc00000000000ffffffffc0000000))), or(and(shr(39, x), 0x1ffffff00000000000001ffffff00000000000001ffffff), and(shl(25, x), 0xfffffffffe0000000000fffffffffe0000000000fffffffffe000000))), or(and(a, b), and(c, or(a, b))))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    }
                    {
                        let x := d
                        g := add(add(g, xor(xor(or(and(shr(14, x), 0x3ffffffffffff00000003ffffffffffff00000003ffffffffffff), and(shl(50, x), 0xfffc0000000000000000fffc0000000000000000fffc000000000000)), or(and(shr(18, x), 0x3fffffffffff000000003fffffffffff000000003fffffffffff), and(shl(46, x), 0xffffc000000000000000ffffc000000000000000ffffc00000000000))), or(and(shr(41, x), 0x7fffff000000000000007fffff000000000000007fffff), and(shl(23, x), 0xffffffffff8000000000ffffffffff8000000000ffffffffff800000)))), add(xor(f, and(d, xor(e, f))), mload(add(kw, 0x20))))
                        c := and(add(c, g), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                        x := h
                        g := and(add(g, add(xor(xor(or(and(shr(28, x), 0xfffffffff00000000000fffffffff00000000000fffffffff), and(shl(36, x), 0xfffffff0000000000000fffffff0000000000000fffffff000000000)), or(and(shr(34, x), 0x3fffffff0000000000003fffffff0000000000003fffffff), and(shl(30, x), 0xffffffffc00000000000ffffffffc00000000000ffffffffc0000000))), or(and(shr(39, x), 0x1ffffff00000000000001ffffff00000000000001ffffff), and(shl(25, x), 0xfffffffffe0000000000fffffffffe0000000000fffffffffe000000))), or(and(h, a), and(b, or(h, a))))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    }
                    {
                        let x := c
                        f := add(add(f, xor(xor(or(and(shr(14, x), 0x3ffffffffffff00000003ffffffffffff00000003ffffffffffff), and(shl(50, x), 0xfffc0000000000000000fffc0000000000000000fffc000000000000)), or(and(shr(18, x), 0x3fffffffffff000000003fffffffffff000000003fffffffffff), and(shl(46, x), 0xffffc000000000000000ffffc000000000000000ffffc00000000000))), or(and(shr(41, x), 0x7fffff000000000000007fffff000000000000007fffff), and(shl(23, x), 0xffffffffff8000000000ffffffffff8000000000ffffffffff800000)))), add(xor(e, and(c, xor(d, e))), mload(add(kw, 0x40))))
                        b := and(add(b, f), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                        x := g
                        f := and(add(f, add(xor(xor(or(and(shr(28, x), 0xfffffffff00000000000fffffffff00000000000fffffffff), and(shl(36, x), 0xfffffff0000000000000fffffff0000000000000fffffff000000000)), or(and(shr(34, x), 0x3fffffff0000000000003fffffff0000000000003fffffff), and(shl(30, x), 0xffffffffc00000000000ffffffffc00000000000ffffffffc0000000))), or(and(shr(39, x), 0x1ffffff00000000000001ffffff00000000000001ffffff), and(shl(25, x), 0xfffffffffe0000000000fffffffffe0000000000fffffffffe000000))), or(and(g, h), and(a, or(g, h))))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    }
                    {
                        let x := b
                        e := add(add(e, xor(xor(or(and(shr(14, x), 0x3ffffffffffff00000003ffffffffffff00000003ffffffffffff), and(shl(50, x), 0xfffc0000000000000000fffc0000000000000000fffc000000000000)), or(and(shr(18, x), 0x3fffffffffff000000003fffffffffff000000003fffffffffff), and(shl(46, x), 0xffffc000000000000000ffffc000000000000000ffffc00000000000))), or(and(shr(41, x), 0x7fffff000000000000007fffff000000000000007fffff), and(shl(23, x), 0xffffffffff8000000000ffffffffff8000000000ffffffffff800000)))), add(xor(d, and(b, xor(c, d))), mload(add(kw, 0x60))))
                        a := and(add(a, e), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                        x := f
                        e := and(add(e, add(xor(xor(or(and(shr(28, x), 0xfffffffff00000000000fffffffff00000000000fffffffff), and(shl(36, x), 0xfffffff0000000000000fffffff0000000000000fffffff000000000)), or(and(shr(34, x), 0x3fffffff0000000000003fffffff0000000000003fffffff), and(shl(30, x), 0xffffffffc00000000000ffffffffc00000000000ffffffffc0000000))), or(and(shr(39, x), 0x1ffffff00000000000001ffffff00000000000001ffffff), and(shl(25, x), 0xfffffffffe0000000000fffffffffe0000000000fffffffffe000000))), or(and(f, g), and(h, or(f, g))))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    }
                    {
                        let x := a
                        d := add(add(d, xor(xor(or(and(shr(14, x), 0x3ffffffffffff00000003ffffffffffff00000003ffffffffffff), and(shl(50, x), 0xfffc0000000000000000fffc0000000000000000fffc000000000000)), or(and(shr(18, x), 0x3fffffffffff000000003fffffffffff000000003fffffffffff), and(shl(46, x), 0xffffc000000000000000ffffc000000000000000ffffc00000000000))), or(and(shr(41, x), 0x7fffff000000000000007fffff000000000000007fffff), and(shl(23, x), 0xffffffffff8000000000ffffffffff8000000000ffffffffff800000)))), add(xor(c, and(a, xor(b, c))), mload(add(kw, 0x80))))
                        h := and(add(h, d), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                        x := e
                        d := and(add(d, add(xor(xor(or(and(shr(28, x), 0xfffffffff00000000000fffffffff00000000000fffffffff), and(shl(36, x), 0xfffffff0000000000000fffffff0000000000000fffffff000000000)), or(and(shr(34, x), 0x3fffffff0000000000003fffffff0000000000003fffffff), and(shl(30, x), 0xffffffffc00000000000ffffffffc00000000000ffffffffc0000000))), or(and(shr(39, x), 0x1ffffff00000000000001ffffff00000000000001ffffff), and(shl(25, x), 0xfffffffffe0000000000fffffffffe0000000000fffffffffe000000))), or(and(e, f), and(g, or(e, f))))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    }
                    {
                        let x := h
                        c := add(add(c, xor(xor(or(and(shr(14, x), 0x3ffffffffffff00000003ffffffffffff00000003ffffffffffff), and(shl(50, x), 0xfffc0000000000000000fffc0000000000000000fffc000000000000)), or(and(shr(18, x), 0x3fffffffffff000000003fffffffffff000000003fffffffffff), and(shl(46, x), 0xffffc000000000000000ffffc000000000000000ffffc00000000000))), or(and(shr(41, x), 0x7fffff000000000000007fffff000000000000007fffff), and(shl(23, x), 0xffffffffff8000000000ffffffffff8000000000ffffffffff800000)))), add(xor(b, and(h, xor(a, b))), mload(add(kw, 0xa0))))
                        g := and(add(g, c), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                        x := d
                        c := and(add(c, add(xor(xor(or(and(shr(28, x), 0xfffffffff00000000000fffffffff00000000000fffffffff), and(shl(36, x), 0xfffffff0000000000000fffffff0000000000000fffffff000000000)), or(and(shr(34, x), 0x3fffffff0000000000003fffffff0000000000003fffffff), and(shl(30, x), 0xffffffffc00000000000ffffffffc00000000000ffffffffc0000000))), or(and(shr(39, x), 0x1ffffff00000000000001ffffff00000000000001ffffff), and(shl(25, x), 0xfffffffffe0000000000fffffffffe0000000000fffffffffe000000))), or(and(d, e), and(f, or(d, e))))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    }
                    {
                        let x := g
                        b := add(add(b, xor(xor(or(and(shr(14, x), 0x3ffffffffffff00000003ffffffffffff00000003ffffffffffff), and(shl(50, x), 0xfffc0000000000000000fffc0000000000000000fffc000000000000)), or(and(shr(18, x), 0x3fffffffffff000000003fffffffffff000000003fffffffffff), and(shl(46, x), 0xffffc000000000000000ffffc000000000000000ffffc00000000000))), or(and(shr(41, x), 0x7fffff000000000000007fffff000000000000007fffff), and(shl(23, x), 0xffffffffff8000000000ffffffffff8000000000ffffffffff800000)))), add(xor(a, and(g, xor(h, a))), mload(add(kw, 0xc0))))
                        f := and(add(f, b), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                        x := c
                        b := and(add(b, add(xor(xor(or(and(shr(28, x), 0xfffffffff00000000000fffffffff00000000000fffffffff), and(shl(36, x), 0xfffffff0000000000000fffffff0000000000000fffffff000000000)), or(and(shr(34, x), 0x3fffffff0000000000003fffffff0000000000003fffffff), and(shl(30, x), 0xffffffffc00000000000ffffffffc00000000000ffffffffc0000000))), or(and(shr(39, x), 0x1ffffff00000000000001ffffff00000000000001ffffff), and(shl(25, x), 0xfffffffffe0000000000fffffffffe0000000000fffffffffe000000))), or(and(c, d), and(e, or(c, d))))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    }
                    {
                        let x := f
                        a := add(add(a, xor(xor(or(and(shr(14, x), 0x3ffffffffffff00000003ffffffffffff00000003ffffffffffff), and(shl(50, x), 0xfffc0000000000000000fffc0000000000000000fffc000000000000)), or(and(shr(18, x), 0x3fffffffffff000000003fffffffffff000000003fffffffffff), and(shl(46, x), 0xffffc000000000000000ffffc000000000000000ffffc00000000000))), or(and(shr(41, x), 0x7fffff000000000000007fffff000000000000007fffff), and(shl(23, x), 0xffffffffff8000000000ffffffffff8000000000ffffffffff800000)))), add(xor(h, and(f, xor(g, h))), mload(add(kw, 0xe0))))
                        e := and(add(e, a), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                        x := b
                        a := and(add(a, add(xor(xor(or(and(shr(28, x), 0xfffffffff00000000000fffffffff00000000000fffffffff), and(shl(36, x), 0xfffffff0000000000000fffffff0000000000000fffffff000000000)), or(and(shr(34, x), 0x3fffffff0000000000003fffffff0000000000003fffffff), and(shl(30, x), 0xffffffffc00000000000ffffffffc00000000000ffffffffc0000000))), or(and(shr(39, x), 0x1ffffff00000000000001ffffff00000000000001ffffff), and(shl(25, x), 0xfffffffffe0000000000fffffffffe0000000000fffffffffe000000))), or(and(b, c), and(d, or(b, c))))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
                    }
                }
            a := and(add(a, mload(add(base, 0x1e00))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
            b := and(add(b, mload(add(base, 0x1e20))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
            c := and(add(c, mload(add(base, 0x1e40))), 0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff)
            firstOut := or(shl(192, shr(0, a)), or(shl(128, and(shr(0, b), 0xffffffffffffffff)), shl(64, and(shr(0, c), 0xffffffffffffffff))))
            thirdOut := or(shl(192, shr(160, a)), or(shl(128, shr(160, b)), shl(64, shr(160, c))))
            secondOut := or(shl(192, shr(80, a)), or(shl(128, and(shr(80, b), 0xffffffffffffffff)), shl(64, and(shr(80, c), 0xffffffffffffffff))))
            }
        }
    }
}
