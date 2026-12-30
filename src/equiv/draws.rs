//! What a statement assumes of the random numbers its two sides draw.
//!
//! `mp_rand_in_range32` draws from the generator until a number is in
//! range, and the port draws the same numbers in a loop of its own.
//! Nothing in either function bounds how many that takes, so the theorem
//! is about the calls that end: it assumes that the port's does.
//!
//! `mp_rand_seed` asks the system for random bytes where the seed is 0.
//! Where the system has none, the C mixes the addresses of the function
//! and of a local into the clock's value, which differ from one process to
//! the next: the model refuses them, and the port seeds from the clock
//! alone. The theorem assumes that the system has bytes to give, and so
//! does the theorem of a function that calls it with the seed 0
//! (`mp_mkostemps`), and of one that calls that (`mp_save_to_file`).

use super::{Arg, Param};
use crate::equiv::lean::Def;

/// The first lines of a loop that draws until a number is accepted.
const REDRAW: [&str; 2] = ["for _ in Fuel.mk fuel do", "for _ in Once.mk do"];

/// The call of the system for random bytes, and an address as an integer.
const RANDOM: &str = " ← Ext.av_random_bytes.call ";
const ADDRESS: &str = " ← Ptr.toNat ";

/// The call of the function that asks the system for them, with the seed 0,
/// and that of the one function of the selection that others call and that
/// makes it: each of their theorems assumes the same of the world it starts
/// from.
const SEEDED: [&str; 2] = [
    ".mp_rand_seed fuel (SInt.toU 64 (0 : I32))",
    ".mp_mkostemps fuel ",
];

/// What the statement says of the system's random bytes, and why.
const GIVES: &str = "∃ v h', inst.av_random_bytes h = .ok (some v, h')";
const HAS: &str = "the system has random bytes to give (where it has none, the C side mixes the \
                   addresses of the function and of a local into the clock's value, which no port \
                   can compute)";

/// The binders of the hypotheses of the C function `c` with the parameters
/// `params`, where the port's call is `call`, each in words.
pub(super) fn held(c: &Def, params: &[Param<'_>], call: &str) -> Vec<(String, String)> {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let redraws = lines.windows(3).any(|w| {
        w.first() == Some(&REDRAW[0])
            && w.get(1) == Some(&REDRAW[1])
            && w.get(2).is_some_and(|l| l.contains(".mp_rand_next fuel "))
    });
    let ends = redraws.then(|| {
        (
            format!("(h_ends : {call} ≠ .div)"),
            "the port's call ends: its loop, which draws random numbers until one is in range, \
             gets one after some number of draws"
                .to_owned(),
        )
    });
    let seeded = lines
        .iter()
        .any(|l| SEEDED.iter().any(|s| l.contains(s)))
        .then(|| (format!("(h_random : {GIVES})"), HAS.to_owned()));
    ends.into_iter()
        .chain(entropy(&lines, params))
        .chain(seeded)
        .collect()
}

/// The hypothesis that the system has random bytes to give where `lines`,
/// the C side's, ask for some, which they do where a seed is 0, and make
/// an integer of an address where they get none.
fn entropy(lines: &[&str], params: &[Param<'_>]) -> Option<(String, String)> {
    let asks = lines.iter().position(|l| l.contains(RANDOM))?;
    let (before, after) = lines.split_at(asks);
    after.iter().find(|l| l.contains(ADDRESS))?;
    let test = before.iter().rev().find(|l| l.starts_with("if "))?;
    let seed = params
        .iter()
        .filter(|p| matches!(p.arg, Arg::Scalar(_)))
        .find(|p| {
            before
                .iter()
                .filter_map(|l| l.strip_prefix("let ")?.split_once(" : "))
                .filter(|(_, l)| l.ends_with(&format!(" ← Mem.load {} {}_p", p.lean, p.name)))
                .any(|(t, _)| *test == format!("if ({t} == (SInt.toU 64 (0 : I32))) then"))
        })?;
    let n = seed.name;
    Some((
        format!("(h_random : {n}.toNat = 0 → {GIVES})"),
        format!("where `{n}` is 0, {HAS}"),
    ))
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn def(body: &str) -> Def {
        Def {
            name: "M.R.f".to_owned(),
            params: Vec::new(),
            ret: "M U32".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    fn scalar(name: &str) -> Param<'_> {
        Param {
            name,
            lean: "U64",
            ir: "int:u64",
            rust: "Std.U64",
            arg: Arg::Scalar(crate::equiv::shape::Conv::Fn("Equiv.u64")),
            backend: None,
        }
    }

    #[test]
    fn a_loop_that_draws_until_one_is_in_range_must_end() {
        let body = "do\n    for _ in Fuel.mk fuel do\n      for _ in Once.mk do\n        \
                    let t3 : U64 ← M.R.mp_rand_next fuel s_v\n      if c then break\n";
        let got = held(&def(body), &[scalar("min")], "(r.f v_s)");
        assert_eq!(got.len(), 1);
        let (binder, words) = got.first().unwrap();
        assert_eq!(binder, "(h_ends : (r.f v_s) ≠ .div)");
        assert!(words.contains("draws random numbers until one is in range"));
        // A draw outside a loop, or a loop that draws nothing, assumes nothing.
        for body in [
            "do\n    let t3 : U64 ← M.R.mp_rand_next fuel s_v\n",
            "do\n    for _ in Fuel.mk fuel do\n      for _ in Once.mk do\n        pure ()\n",
        ] {
            assert_eq!(held(&def(body), &[scalar("min")], "(r.f v_s)"), Vec::new());
        }
    }

    #[test]
    fn random_bytes_are_there_where_an_address_would_stand_in_for_them() {
        let asks = "do\n    Mem.store seed_p seed\n    \
                    let t1 : U64 ← Mem.load U64 seed_p\n    \
                    if (t1 == (SInt.toU 64 (0 : I32))) then\n      \
                    let t2 : I32 ← Ext.av_random_bytes.call ret_1 (32 : U64)\n";
        let address = "      let t6 : Nat ← Ptr.toNat (Ptr.fn \"f\")\n";
        let params = [scalar("n"), scalar("seed")];
        let got = held(&def(&format!("{asks}{address}")), &params, "(r.f n seed)");
        assert_eq!(
            got.first().map(|(b, _)| b.as_str()),
            Some("(h_random : seed.toNat = 0 → ∃ v h', inst.av_random_bytes h = .ok (some v, h'))")
        );
        assert!(got.iter().all(|(_, w)| w.contains("where `seed` is 0")));
        // Where no address is mixed in, the port can compute what the C does.
        assert_eq!(held(&def(asks), &params, "(r.f n seed)"), Vec::new());
    }

    #[test]
    fn a_function_that_seeds_with_0_assumes_the_random_bytes_too() {
        let call = |seed: &str| format!("do\n    let t10 : Agg ← M.R.mp_rand_seed fuel {seed}\n");
        let zero = call("(SInt.toU 64 (0 : I32))");
        let got = held(&def(&zero), &[], "(r.f h)");
        assert_eq!(
            got.first().map(|(b, _)| b.as_str()),
            Some("(h_random : ∃ v h', inst.av_random_bytes h = .ok (some v, h'))")
        );
        // Another seed makes the state without them.
        assert_eq!(held(&def(&call("seed")), &[], "(r.f h)"), Vec::new());
    }
}
