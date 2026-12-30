#![expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;

const GROWN: &str = "∃ q', Equiv.TaBstr m' s q' y.val ∧ Equiv.TaFits m' q' y.val.length ∧ \
                     Equiv.TaFresh m q_s q') (fun fuel => C.f fuel s) m";

#[test]
fn a_buffer_that_grew_is_ended_as_it_was() {
    let want = "∃ q', Equiv.TaBstr m' s q' y.val ∧ Equiv.TaFits m' q' y.val.length ∧ \
                Equiv.TaFreshEnd m m' q_s v_s.val.length q' y.val.length) \
                (fun fuel => C.f fuel s) m";
    assert_eq!(ended(GROWN), want);
    // Said once, and of each theorem in the text.
    assert_eq!(ended(want), want);
    assert_eq!(
        ended(&format!("{GROWN}\n{GROWN}")),
        format!("{want}\n{want}")
    );
}

#[test]
fn a_buffer_with_room_but_no_bytes_written_says_nothing_of_a_nul() {
    let room = "Equiv.TaFits m' q' (b.length + n) ∧ Equiv.TaSpace m' q' (b.length + n) ∧ \
                Equiv.TaFresh m q_s q'";
    assert_eq!(ended(room), room);
    assert_eq!(ended("Equiv.TaFits m' q' y"), "Equiv.TaFits m' q' y");
}

#[test]
fn the_theorems_the_callee_s_proof_states_say_it_too() {
    let text =
        format!("theorem f (s : T) :\n    Equiv.Equal (fun r m' y => {GROWN} := by\n  TACTIC\n");
    let proof = format!("have h_g (s : T) : {GROWN} := by\n  p\nq h_g");
    let h = with_nul(Summary::of("f", &text, proof, vec![], "r.f").expect("a summary"));
    for t in [&h.statement, &h.tactic] {
        assert_eq!(t.matches("Equiv.TaFreshEnd ").count(), 1, "{t}");
        assert!(!t.contains("Equiv.TaFresh m"), "{t}");
    }
}

#[test]
fn the_theorem_of_a_function_that_reads_escapes_says_it_itself() {
    let with = |m: &str| stated(GROWN.to_owned(), &BTreeSet::from([m.to_owned()]));
    assert!(with(ESCAPES).contains("Equiv.TaFreshEnd m m' q_s"));
    assert_eq!(with("Equiv.SimEscape"), GROWN);
}
