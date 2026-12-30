//! `Lean.Name.hash`, the order `lean4export` writes recursors in.

const M: u64 = 0xc6a4_a793_5bd1_e995;
const SEED: u64 = 11;

pub const ANON: u64 = 1723;

/// The hash of `prefix.s`, from the hash of `prefix`.
#[must_use]
pub fn str(prefix: u64, s: &str) -> u64 {
    mix(prefix, murmur(s.as_bytes()))
}

/// The hash of `prefix.i`, from the hash of `prefix`.
#[must_use]
pub const fn num(prefix: u64, i: u64) -> u64 {
    mix(prefix, i)
}

/// `lean_uint64_mix_hash`
const fn mix(h: u64, k: u64) -> u64 {
    let k = k.wrapping_mul(M);
    (h ^ k ^ (k >> 47) ^ M).wrapping_mul(M)
}

/// `lean_string_hash`, which is `MurmurHash64A`.
fn murmur(bytes: &[u8]) -> u64 {
    let mut h = SEED ^ (bytes.len() as u64).wrapping_mul(M);
    let (words, tail) = bytes.as_chunks();
    for w in words {
        let k = u64::from_le_bytes(*w).wrapping_mul(M);
        h = (h ^ (k ^ (k >> 47)).wrapping_mul(M)).wrapping_mul(M);
    }
    if !tail.is_empty() {
        let mut w = [0; 8];
        w[..tail.len()].copy_from_slice(tail);
        h = (h ^ u64::from_le_bytes(w)).wrapping_mul(M);
    }
    h = (h ^ (h >> 47)).wrapping_mul(M);
    h ^ (h >> 47)
}

#[cfg(test)]
mod tests {
    use super::{num, str, ANON};

    /// Against `Name.hash` as Lean evaluates it.
    #[test]
    fn matches_lean() {
        let syntax = str(str(ANON, "Lean"), "Syntax");
        assert_eq!(str(syntax, "rec"), 11_116_300_275_290_099_468);
        assert_eq!(str(syntax, "rec_2"), 2_055_386_091_250_044_759);
        assert_eq!(str(ANON, ""), 2_433_114_807_351_286_261);
        assert_eq!(str(ANON, "abcdefgh"), 5_370_819_725_450_897_036);
        let long = str(str(ANON, "a"), "é long enough for blocks");
        assert_eq!(num(long, 7), 384_986_463_192_673_272);
    }
}
