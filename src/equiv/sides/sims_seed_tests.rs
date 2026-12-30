#![expect(
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]

use super::{Case, Passed, edited, of, with};

const SEED: Case = Case {
    c_text: include_str!("../../../pilot/misc/Misc/Misc/Random_c.lean"),
    c: "Misc.Misc.Random_c.mp_rand_seed",
    rust: "rmpv_misc.random.mp_rand_seed",
    passed: &[("seed", Passed::Scalar)],
    callees: &[(
        "splitmix64",
        "(x : Achates.Ptr) (v_x : Aeneas.Std.U64) \
         (h_x : Equiv.FieldIs m x 0 Achates.U64 ⟨v_x.bv⟩)",
        "y.1 = (Equiv.u64 r)",
    )],
    statics: &[],
    texts: &[],
};

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&SEED);
    let end = "sim_seed m seed random h_random bytes contract_av_random_bytes next h_splitmix64 \
               port rmpv_misc.random.mp_rand_seed";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    assert!(s.contains("have h_splitmix64 "), "{s}");
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let cases = [
        // The first integer not stored.
        ("    Mem.store t11 t12\n", ""),
        // One integer more.
        ("(decide (i_2 < (4 : I32)))", "(decide (i_2 ≤ (4 : I32)))"),
        // The seed that asks for random bytes any but 0.
        ("if (t1 == (SInt", "if (t1 != (SInt"),
    ];
    for (from, to) in cases {
        assert_eq!(edited(&SEED, with(from, to), str::to_owned), None, "{from}");
    }
    // A callee more than the one that makes the next integer.
    let [next] = SEED.callees else {
        panic!("one callee");
    };
    let two: &'static [_] = Box::leak(Box::new([*next, *next]));
    let other = Case {
        callees: two,
        ..SEED
    };
    assert_eq!(edited(&other, str::to_owned, str::to_owned), None);
}
