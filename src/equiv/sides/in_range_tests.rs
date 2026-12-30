//! Tests of the template of a function that draws until a number is in
//! range.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;

/// The C side, as emitted.
const IN_RANGE: &str = "  let ret_3 ← Mem.alloca 4 4
  let result : U32 ← (do
    let mut s_v : Ptr := s
    let mut min_v : U32 := min
    let mut max_v : U32 := max
    let mut t1 : Unit := default
    if (decide (min_v < max_v)) then
      t1 := ()
    else
      Libc.«__assert_fail» Statics.str_143 Statics.str_144 (SInt.toU 32 (94 : I32)) Statics.str_145
      t1 := ()
    let mut range_1 : U32 := (max_v - min_v)
    let t2 : U32 ← Common.Common_c.mp_round_next_power_of_2 fuel range_1
    let mut mask_2 : U32 := (t2 - (SInt.toU 32 (1 : I32)))
    Mem.undefine ret_3 4
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        let t3 : U64 ← Misc.Random_c.mp_rand_next fuel s_v
        let t4 : U32 := (UInt.toU 32 (UInt.band t3 (UInt.toU 64 mask_2)))
        Mem.store ret_3 t4
      let t5 : U32 ← Mem.load U32 ret_3
      if !(decide (t5 ≥ range_1)) then break
    let t6 : U32 ← Mem.load U32 ret_3
    return (min_v + t6)
    : M U32)
  Mem.popFrame [ret_3]
  pure result
";

/// The port, as Aeneas writes it.
const TOP: &str = "  massert (min < max)
  let range ← max - min
  let i ← common.mp_round_next_power_of_2 range
  let mask ← lift (core.num.U32.wrapping_sub i 1#u32)
  let (i1, s1) ← random.mp_rand_next s
  let i2 ← lift (UScalar.cast .U32 i1)
  let ret ← lift (i2 &&& mask)
  let (s2, ret1) ← random.mp_rand_in_range32_loop s1 range mask ret
  let i3 ← lift (core.num.U32.wrapping_add min ret1)
  ok (i3, s2)
";

/// Its loop.
const LOOP: &str = "  if ret >= range
  then
    let (i, s1) ← random.mp_rand_next s
    let i1 ← lift (UScalar.cast .U32 i)
    let ret1 ← lift (i1 &&& mask)
    random.mp_rand_in_range32_loop s1 range mask ret1
  else ok (s, ret)
partial_fixpoint
";

/// The statement, as generated.
const STATEMENT: &str = "theorem mp_rand_in_range32 (m : Achates.Mem) (h_statics : \
    Equiv.StaticsReady M.Statics.init m) (s : Achates.Ptr) (v_s : R.random.MpRandState) (h_s : \
    Equiv.Gen.Rel_mp_rand_state m s v_s) (min : Achates.U32) (max : Achates.U32) (h_ends : \
    (R.random.mp_rand_in_range32 v_s (Equiv.u32 min) (Equiv.u32 max)) ≠ .div) :\n    \
    Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 32)] ∧ y.1 = (Equiv.u32 r) ∧ \
    Equiv.Gen.Rel_mp_rand_state m' s y.2)\n      \
    (fun fuel => M.Misc.Random_c.mp_rand_in_range32 fuel s min max) m\n      \
    (R.random.mp_rand_in_range32 v_s (Equiv.u32 min) (Equiv.u32 max)) := by\n  TACTIC\n";

fn def(name: &str, params: &[&str], body: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|n| ((*n).to_owned(), "Std.U32".to_owned()))
            .collect(),
        ret: "Result Std.U32".to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    }
}

fn callee(name: &str, rust: &str, args: &str) -> Summary {
    Summary::of(
        name,
        &format!(
            "theorem {name} {args} :\n    Equiv.Equal (fun r m' y => True) (fun fuel => M.f fuel) m \
             ({rust}) := by\n  TACTIC\n"
        ),
        "equiv_tier1 [M.f]".to_owned(),
        vec!["M.f".to_owned()],
        rust,
    )
    .expect("a summary")
}

fn statement(text: &str, passed: &[(&str, Passed)]) -> Statement {
    Statement {
        shape: String::new(),
        text: text.to_owned(),
        preconditions: Vec::new(),
        bstr_arg: false,
        cstr_arg: false,
        byte_arg: false,
        relations: Vec::new(),
        passed: passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect(),
        result_struct: None,
        back: vec![0],
    }
}

const PASSED: [(&str, Passed); 3] = [
    ("s", Passed::Struct),
    ("min", Passed::Scalar),
    ("max", Passed::Scalar),
];

fn script(c: &str, top: &str, looped: &str, passed: &[(&str, Passed)]) -> Result<String, String> {
    let holes = matched(c, C).ok_or("the C side does not match")?;
    let port = [
        def("R.random.mp_rand_in_range32", &["s", "min", "max"], top),
        def(
            "R.random.mp_rand_in_range32_loop",
            &["s", "range", "mask", "ret"],
            looped,
        ),
    ];
    Shape {
        c: &holes,
        rust: "R.random.mp_rand_in_range32",
        r_defs: &port.into_iter().map(|d| (d.name.clone(), d)).collect(),
        callees: &[
            "M.Common.Common_c.mp_round_next_power_of_2".to_owned(),
            "M.Misc.Random_c.mp_rand_next".to_owned(),
        ],
        summaries: &[
            callee(
                "mp_round_next_power_of_2",
                "R.common.mp_round_next_power_of_2",
                "(m : Achates.Mem) (v : Achates.U32)",
            ),
            callee(
                "mp_rand_next",
                "R.random.mp_rand_next",
                "(m : Achates.Mem) (s : Achates.Ptr) (h_s : Equiv.Gen.Rel m s)",
            ),
        ],
        statics: &["143", "144", "145"].map(|n| format!("M.Statics.str_{n}")),
    }
    .script(&statement(STATEMENT, passed))
}

#[test]
fn the_function_is_the_template_at_its_own_callees() {
    let got = script(IN_RANGE, TOP, LOOP, &PASSED).unwrap();
    let (haves, rule) = got.split_once("refine ").unwrap();
    // Both callees' theorems, each proved without what this one assumes.
    assert!(haves.starts_with("have h_mp_round_next_power_of_2 (m : Achates.Mem) "));
    assert!(haves.contains(" := by\n  clear h_ends h_s\n  equiv_tier1 [M.f]\n"));
    assert!(haves.ends_with(" := by\n  clear h_ends\n  equiv_tier1 [M.f]\n"));
    assert!(haves.contains("\nhave h_mp_rand_next (m : Achates.Mem) (s : Achates.Ptr) "));
    for part in [
        "Equiv.Reject.equal_in_range (p := s) (k := 32)",
        "(stop := Achates.Libc.«__assert_fail» M.Statics.str_143 M.Statics.str_144 \
         (Achates.SInt.toU 32 (94 : Achates.I32)) M.Statics.str_145)",
        "(cround := M.Common.Common_c.mp_round_next_power_of_2) \
         (rround := R.common.mp_round_next_power_of_2)",
        "(cnext := fun fuel => M.Misc.Random_c.mp_rand_next fuel s) \
         (rnext := R.random.mp_rand_next)",
        "(rloop := R.random.mp_rand_in_range32_loop) \
         (Rel := fun M w => Equiv.Gen.Rel_mp_rand_state M s w)",
        "(v := v_s) (min := min) (max := max)",
        "h_s h_ends\ncase stop =>",
        "case rel => rel_same [Equiv.Gen.Rel_mp_rand_state]",
        "case div => in_range_div R.random.mp_rand_in_range32_loop.fixpoint_induct",
    ] {
        assert!(rule.contains(part), "{part}\nin\n{rule}");
    }
}

#[test]
fn another_shape_is_no_match() {
    // The C side tests with `>`, or draws once more after the loop.
    for (from, to) in [
        ("(t5 ≥ range_1)", "(t5 > range_1)"),
        ("Mem.undefine ret_3 4", "Mem.store ret_3 min_v"),
        ("return (min_v + t6)", "return (max_v + t6)"),
    ] {
        assert!(matched(&IN_RANGE.replace(from, to), C).is_none(), "{from}");
    }
    // The port does something else, in the function or in its loop.
    let top = |from: &str, to: &str| script(IN_RANGE, &TOP.replace(from, to), LOOP, &PASSED);
    let looped = |from: &str, to: &str| script(IN_RANGE, TOP, &LOOP.replace(from, to), &PASSED);
    for got in [
        top("wrapping_add min ret1", "wrapping_add max ret1"),
        top("max - min", "min - max"),
        top("random.mp_rand_next s", "random.other s"),
        looped("ret >= range", "ret > range"),
        looped("i1 &&& mask", "i1 &&& range"),
        looped("ok (s, ret)", "ok (s, range)"),
    ] {
        assert!(got.unwrap_err().contains("does not draw a number"));
    }
}

#[test]
fn the_state_and_the_bounds_come_in_order() {
    let [s, min, max] = PASSED;
    assert!(script(IN_RANGE, TOP, LOOP, &[s, max, min]).is_err());
    assert!(script(IN_RANGE, TOP, LOOP, &[s, min]).is_err());
}
