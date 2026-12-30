//! Tests of the in-place loop's script template.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;

use super::*;
use crate::equiv::calls::Summary;

fn def(name: &str, params: &[(&str, &str)], ret: &str, body: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect(),
        ret: ret.to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    }
}

/// `bstr_lower` as emitted.
const LOWER: &str = "  let str_p ← Mem.alloca 16 8
  let result : Unit ← (do
    Mem.storeAgg str_p str 8
    let mut i_1 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add str_p 1 8
      let t2 : U64 ← Mem.load U64 t1
      if !(decide ((SInt.toU 64 i_1) < t2)) then break
      for _ in Once.mk do
        let t3 : Ptr ← Mem.load Ptr str_p
        let t4 : Ptr ← Ptr.add t3 1 (SInt.toInt i_1)
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : Ptr ← Ptr.add t5 1 (SInt.toInt i_1)
        let t7 : U8 ← Mem.load U8 t6
        let t8 : I8 ← Misc.Ctype_h.mp_tolower fuel (UInt.toS 8 t7)
        let t9 : U8 := (SInt.toU 8 t8)
        Mem.store t4 t9
      let t10 : I32 := i_1
      let t11 : I32 ← SInt.add t10 1
      i_1 := t11
    pure ()
    : M Unit)
  Mem.popFrame [str_p]
  pure result
";

/// The port's loop, as Aeneas writes it.
const LOOP: &str = "  let i1 ← lift (IScalar.hcast .Usize i)
  let i2 := Slice.len s
  if i1 < i2
  then
    let i3 ← lift (IScalar.hcast .Usize i)
    let i4 ← Slice.index_usize s i3
    let i5 ← ctype.mp_tolower i4
    let i6 ← lift (IScalar.hcast .Usize i)
    let s1 ← Slice.update s i6 i5
    let i7 ← i + 1#i32
    bstr.bstr_lower_loop s1 i7
  else ok s
partial_fixpoint
";

fn port(looped: &str, top: &str) -> BTreeMap<String, Def> {
    let slice = "Slice Std.U8";
    let ret = "Result (Slice Std.U8)";
    let f = def("R.bstr.bstr_lower", &[("s", slice)], ret, top);
    let l = def(
        "R.bstr.bstr_lower_loop",
        &[("s", slice), ("i", "Std.I32")],
        ret,
        looped,
    );
    BTreeMap::from([(f.name.clone(), f), (l.name.clone(), l)])
}

fn callee(rust: &str) -> Summary {
    Summary::of(
        "mp_tolower",
        "theorem mp_tolower (m : Achates.Mem) (c : Achates.I8) :\n    Equiv.Equal R c m r := by\n  TACTIC",
        "equiv_enum [f]".to_owned(),
        Vec::new(),
        rust,
    )
    .unwrap()
}

fn script_of(
    c: &str,
    looped: &str,
    passed: Passed,
    summaries: &[Summary],
) -> Result<String, String> {
    let c = def(
        "C.bstr_lower",
        &[("fuel", "Nat"), ("str", "Agg")],
        "M Unit",
        c,
    );
    let r = port(looped, "  bstr.bstr_lower_loop s 0#i32\n");
    let passed = [("str".to_owned(), passed)];
    script(&c, "R.bstr.bstr_lower", &passed, summaries, &r)
}

#[test]
fn a_loop_that_replaces_each_byte() {
    let h = [callee("R.ctype.mp_tolower")];
    let s = script_of(LOWER, LOOP, Passed::BstrBytes, &h).unwrap();
    assert!(s.starts_with("have h_mp_tolower (m : Achates.Mem) (c : Achates.I8) :"));
    assert!(s.contains("obtain rfl := Equiv.place_start_eq h_str_ptr h_str_start\n"));
    assert!(s.contains("R.bstr.bstr_lower_loop st.1 st.2)"));
    assert!(s.contains("(inv := Equiv.PlaceInv m str h_str_b h_str_o s_str.val.length)"));
    assert!(s.contains("case step => place_pass R.bstr.bstr_lower_loop.eq_1 h_str_reg\n"));
}

#[test]
fn another_shape_is_not_this_template() {
    let h = [callee("R.ctype.mp_tolower")];
    let e = script_of(LOWER, LOOP, Passed::Bstr, &h).unwrap_err();
    assert!(e.contains("whose bytes the C side writes"), "{e}");
    // The byte read is another than the one written.
    let other = LOWER.replace(
        "Ptr.add t5 1 (SInt.toInt i_1)",
        "Ptr.add t5 1 (SInt.toInt i_2)",
    );
    let e = script_of(&other, LOOP, Passed::BstrBytes, &h).unwrap_err();
    assert!(e.contains("the C side does not replace"), "{e}");
    let other = LOOP.replace("i + 1#i32", "i + 2#i32");
    let e = script_of(LOWER, &other, Passed::BstrBytes, &h).unwrap_err();
    assert!(e.contains("does not update each byte"), "{e}");
    // No theorem of the callee, or one with another function of the port.
    let e = script_of(LOWER, LOOP, Passed::BstrBytes, &[]).unwrap_err();
    assert!(e.contains("no theorem to use as a step"), "{e}");
    let e = script_of(
        LOWER,
        LOOP,
        Passed::BstrBytes,
        &[callee("R.ctype.mp_toupper")],
    )
    .unwrap_err();
    assert!(e.contains("no theorem to use as a step"), "{e}");
}
