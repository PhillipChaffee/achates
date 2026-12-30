#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;

use super::*;
use crate::equiv::shape::{BackendArg, StructArg};

fn def(name: &str, ret: &str, body: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: Vec::new(),
        ret: ret.to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    }
}

/// The port's `parse_slice_range`, its result and the returns that matter.
fn rust() -> Def {
    def(
        "r.stream_slice.parse_slice_range",
        "Result ((Std.I32 × Std.I64 × Std.I64) × H × stream_h.Stream)",
        "    then ok ((stream_h.STREAM_ERROR, 0#i64, 0#i64), h2, st1)\n    \
         else ok ((i1, 0#i64, 0#i64), h4, st1)\n    \
         else ok ((stream_h.STREAM_OK, slice_start, parsed), h3, st1)\n",
    )
}

fn relation(name: &str, text: &str, size: u64) -> Relation {
    Relation {
        name: name.to_owned(),
        apart: String::new(),
        own: None,
        text: text.to_owned(),
        maps: BTreeMap::new(),
        size,
    }
}

/// The relation of the backend's record, with the backend's predicate
/// after it, as the selection writes them.
fn relations() -> Vec<Relation> {
    vec![relation(
        "Rel_priv_stream_slice",
        "/-- doc -/\ndef Rel_priv_stream_slice (m : Achates.Mem) (p : Achates.Ptr) (v : P) : Prop :=\n  \
         Equiv.FieldIs m p 0 Achates.I64 ⟨v.slice_start.bv⟩ ∧\n  \
         Equiv.FieldIs m p 8 Achates.I64 ⟨v.slice_max_end.bv⟩\n\n\
         /-- doc -/\ndef Apart_priv_stream_slice (m : Achates.Mem) (p : Achates.Ptr) (v : P) \
         (q : Achates.Ptr) (k : Nat) : Prop :=\n  Equiv.ApartAt p 24 q k\n\n\
         /-- doc -/\ndef Backend_stream_slice (m : Achates.Mem) (p : Achates.Ptr) (v : T) : Prop :=\n  \
         ∃ q w, v.priv_ = r.backend.Priv.Slice w ∧ Equiv.FieldIs m p 80 Achates.Ptr q ∧ \
         N.Rel_priv_stream_slice m q w\n",
        24,
    )]
}

fn structs() -> StructArgs {
    let backend = BackendArg {
        pred: "N.Backend_stream_slice".to_owned(),
        rel: Some("N.Rel_priv_stream_slice".to_owned()),
        takes: None,
        field: "priv_".to_owned(),
        variant: "backend.Priv.Slice".to_owned(),
        matchers: Vec::new(),
    };
    let arg = StructArg {
        rel: "N.Rel_stream".to_owned(),
        rust: "r.stream_h.Stream".to_owned(),
        size: 224,
        apart: "N.Apart_stream".to_owned(),
        own: Some("N.Own_stream".to_owned()),
        backends: BTreeMap::from([("stream_slice".to_owned(), backend)]),
    };
    StructArgs {
        relations: BTreeMap::from([(("stream".to_owned(), "stream_h.Stream".to_owned()), Ok(arg))]),
        ..StructArgs::new()
    }
}

/// The template's statement of the status alone.
fn statement() -> Statement {
    Statement {
        shape: "struct arguments, scalar result".to_owned(),
        text: "theorem parse_slice_range (m : Achates.Mem) (stream : Achates.Ptr) (v_stream : T) \
               (h_stream : N.Rel_stream m stream v_stream) :\n    \
               Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(stream, 224)] ∧ \
               y.1 = (Equiv.i32 r) ∧ N.Rel_stream m' stream y.2.2)\n      \
               (fun fuel => C.parse_slice_range fuel stream) m\n      (f v_stream) := by\n  TACTIC\n"
            .to_owned(),
        preconditions: Vec::new(),
        bstr_arg: false,
        cstr_arg: false,
        byte_arg: false,
        relations: vec!["N.Rel_stream".to_owned()],
        passed: vec![("stream".to_owned(), Passed::Struct)],
        result_struct: None,
        back: vec![0],
    }
}

#[test]
fn a_status_with_values_is_cut_to_the_status() {
    let (cut, outs) = split(&rust()).expect("split");
    assert_eq!(cut.ret, "Result (Std.I32 × H × stream_h.Stream)");
    assert_eq!(outs, ["Std.I64", "Std.I64"]);
    assert!(split(&def("f", "Result (Std.I32 × H)", "")).is_none());
    assert!(split(&def("f", "Result ((Std.I64 × Std.I64) × H)", "")).is_none());
}

#[test]
fn the_values_are_the_members_of_the_backends_record_once_the_port_returns_its_status() {
    let mut st = statement();
    let c = def("S.Stream.Stream_slice_c.parse_slice_range", "M I32", "");
    let outs = ["Std.I64".to_owned(), "Std.I64".to_owned()];
    let rels = relations();
    outputs(&mut st, (&c, &rust()), &outs, (&structs(), &rels[..]), "r").expect("outputs");
    assert!(
        st.text.contains(
            "(h_stream : N.Rel_stream m stream v_stream) (stream_priv : Achates.Ptr) \
             (h_stream_priv : Equiv.FieldIs m stream 80 Achates.Ptr stream_priv) \
             (h_stream_priv_zero : Equiv.FieldIs m stream_priv 0 Achates.I64 ⟨0⟩ ∧ \
             Equiv.FieldIs m stream_priv 8 Achates.I64 ⟨0⟩) \
             (h_stream_priv_apart : N.Apart_stream m stream v_stream stream_priv 24) :\n"
        ),
        "{}",
        st.text
    );
    assert!(
        st.text.contains(
            "Equiv.UnchangedIn m m' [(stream, 224), (stream_priv, 24)] ∧ y.1.1 = (Equiv.i32 r) ∧ \
             (y.1.1 = r.stream_h.STREAM_OK → \
             Equiv.FieldIs m' stream_priv 0 Achates.I64 ⟨y.1.2.1.bv⟩ ∧ \
             Equiv.FieldIs m' stream_priv 8 Achates.I64 ⟨y.1.2.2.bv⟩) ∧ \
             N.Rel_stream m' stream y.2.2)"
        ),
        "{}",
        st.text
    );
    assert_eq!(st.preconditions.len(), 1);
}

#[test]
fn values_of_other_types_than_the_records_members_are_not_its() {
    let mut st = statement();
    let c = def("S.Stream.Stream_slice_c.parse_slice_range", "M I32", "");
    let outs = ["Std.I32".to_owned()];
    let rels = relations();
    let why = outputs(&mut st, (&c, &rust()), &outs, (&structs(), &rels[..]), "r").unwrap_err();
    assert!(why.contains("are not the members"), "{why}");
}

#[test]
fn a_function_of_a_file_with_no_backend_of_the_struct_has_none() {
    let mut st = statement();
    let c = def("S.Stream.Stream_file_c.parse", "M I32", "");
    let outs = ["Std.I64".to_owned(), "Std.I64".to_owned()];
    let rels = relations();
    let why = outputs(&mut st, (&c, &rust()), &outs, (&structs(), &rels[..]), "r").unwrap_err();
    assert!(why.contains("`stream_file.c`'s backend"), "{why}");
}

#[test]
fn the_status_of_success_leads_a_return_of_values_not_all_zero() {
    assert_eq!(success(&rust().body).as_deref(), Some("stream_h.STREAM_OK"));
    assert_eq!(
        success("ok ((stream_h.STREAM_ERROR, 0#i64, 0#i64), h)"),
        None
    );
    assert_eq!(part(1, 2), "y.1.2.1");
    assert_eq!(part(2, 2), "y.1.2.2");
    assert_eq!(part(1, 1), "y.1.2");
}
