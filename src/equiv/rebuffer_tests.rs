#![expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;

fn def(name: &str, body: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: Vec::new(),
        ret: "M Unit".to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    }
}

fn defs() -> BTreeMap<String, Def> {
    let resize = def("S.C.stream_resize_buffer", "  Talloc.ta_free t54\n");
    let drop = def(
        "S.C.stream_drop_buffers",
        "  let t9 : Bool ← S.C.stream_resize_buffer fuel s_v 0 0\n",
    );
    let tell = def("S.C.stream_tell", "  let t1 : I64 ← Mem.load I64 t0\n");
    [resize, drop, tell]
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
}

fn relation() -> Relation {
    Relation {
        name: "Rel_stream".to_owned(),
        apart: "Apart_stream".to_owned(),
        own: Some("Own_stream".to_owned()),
        text: "def Rel_stream (m : Achates.Mem) (p : Achates.Ptr) (v : T) : Prop :=\n  \
            Equiv.FieldIs m p 192 Achates.I32 ⟨v.requested_buffer_size.bv⟩ ∧\n  \
            Equiv.RingField m p 216 v.buffer.val v.buf_end.val v.buffer_mask.val\n"
            .to_owned(),
        maps: BTreeMap::new(),
        size: 224,
    }
}

fn statement(name: &str, args: &str) -> Statement {
    Statement {
        shape: "struct arguments, unit result".to_owned(),
        text: format!(
            "/-- doc -/\ntheorem {name} (m : Achates.Mem) (s : Achates.Ptr) \
             (v_s : T) (h_s : N.Rel_stream m s v_s){args} (h_s_own : N.Own_stream m s v_s) :\n    \
             Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 224)] ∧ \
             N.Rel_stream m' s y.2)\n      (fun fuel => S.C.{name} fuel s) m\n      \
             (f v_s) := by\n  TACTIC\n"
        ),
        preconditions: Vec::new(),
        bstr_arg: false,
        cstr_arg: false,
        byte_arg: false,
        relations: Vec::new(),
        passed: Vec::new(),
        result_struct: None,
        back: Vec::new(),
    }
}

#[test]
fn a_function_that_also_allocates_states_its_memory_by_rebuffered() {
    let defs = defs();
    let mut st = statement("stream_drop_buffers", "");
    st.text = st.text.replacen(
        "Equiv.UnchangedIn m m' [(s, 224)]",
        "Equiv.GrownIn m m' talloc_ctx [(s, 224)]",
        1,
    );
    rebuffer(
        &mut st,
        &defs["S.C.stream_drop_buffers"],
        &defs,
        &[relation()],
    );
    assert!(
        st.text.contains(
            "(fun r m' y => Equiv.Rebuffered m m' [(s, 216)] [(s, 224)] ∧ N.Rel_stream m' s y.2)"
        ),
        "{}",
        st.text
    );
}

#[test]
fn a_function_that_may_replace_the_ring_states_its_memory_by_rebuffered() {
    let defs = defs();
    let mut st = statement("stream_drop_buffers", "");
    rebuffer(
        &mut st,
        &defs["S.C.stream_drop_buffers"],
        &defs,
        &[relation()],
    );
    assert!(rebuffers(&st));
    assert!(
        st.text
            .contains("Equiv.Rebuffered m m' [(s, 216)] [(s, 224)] ∧"),
        "{}",
        st.text
    );
    assert!(
        st.text.contains(
            "(h_s_own : N.Own_stream m s v_s) \
             (h_s_ask : Equiv.RingAsk v_s.requested_buffer_size.val) :\n"
        ),
        "{}",
        st.text
    );
    assert_eq!(st.preconditions.len(), 1);
}

#[test]
fn each_int_argument_of_a_function_that_may_replace_the_ring_is_small() {
    let defs = defs();
    let mut st = statement(
        "stream_resize_buffer",
        " (keep : Achates.I32) (new : Achates.I32)",
    );
    rebuffer(
        &mut st,
        &defs["S.C.stream_resize_buffer"],
        &defs,
        &[relation()],
    );
    for n in ["keep", "new"] {
        let hyp = format!("(h_{n}_ask : (Equiv.i32 {n}).val ≤ Equiv.ringBound)");
        assert!(st.text.contains(&hyp), "{}", st.text);
    }
    assert_eq!(st.preconditions.len(), 3);
    assert!(st.preconditions.iter().all(|p| p.contains("64 MiB")));
}

#[test]
fn a_function_that_never_replaces_the_ring_keeps_its_frame() {
    let defs = defs();
    let mut st = statement("stream_tell", "");
    let before = st.text.clone();
    rebuffer(&mut st, &defs["S.C.stream_tell"], &defs, &[relation()]);
    assert_eq!(st.text, before);
    assert!(!rebuffers(&st));
    // A relation without a ring has no slot to name.
    let mut plain = relation();
    plain.text = plain.text.replace("Equiv.RingField", "Equiv.BytesField");
    let mut st = statement("stream_drop_buffers", "");
    rebuffer(&mut st, &defs["S.C.stream_drop_buffers"], &defs, &[plain]);
    assert_eq!(
        st.text,
        before.replace("stream_tell", "stream_drop_buffers")
    );
}

#[test]
fn the_ring_is_found_at_its_byte_in_the_relation() {
    assert_eq!(ring_byte(&relation().text), Some(216));
    assert_eq!(ring_byte("Equiv.BytesField m p 216 v.b.val"), None);
}
