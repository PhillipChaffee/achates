use super::*;

fn words(s: &str) -> Vec<String> {
    s.split_whitespace().map(str::to_owned).collect()
}

#[test]
fn takes_the_argument_or_the_callees_result_whatever_the_other_arguments() {
    let iconv = words(
        "Mem.alloca do let Mem.storeAgg let let if!= Mem.loadAgg return else Mem.loadAgg call return \
         Mem.popFrame pure",
    );
    let kinds = [Passed::Dropped, Passed::Bstr, Passed::CStr, Passed::Scalar];
    assert!(takes(&kinds, &iconv));
    let two = words(
        "Mem.alloca do Mem.storeAgg let if!= Mem.loadAgg return else Mem.loadAgg call return \
         Mem.popFrame pure",
    );
    assert!(takes(&[Passed::Bstr, Passed::Scalar], &two));
    // The argument's local is made where the argument comes.
    assert!(!takes(&[Passed::Scalar, Passed::Bstr], &two));
    // A talloc parent is not handed on, and two `bstr`s are not one.
    assert!(!takes(&[Passed::Bstr, Passed::Parent], &two));
    assert!(!takes(&[Passed::Bstr, Passed::Bstr], &two));
    // A second call, or none, is another function.
    let twice = words(
        "Mem.alloca do Mem.storeAgg let if!= Mem.loadAgg return else Mem.loadAgg call call return \
         Mem.popFrame pure",
    );
    assert!(!takes(&[Passed::Bstr, Passed::Scalar], &twice));
    let none = words("Mem.alloca do Mem.storeAgg let Mem.loadAgg return Mem.popFrame pure");
    assert!(!takes(&[Passed::Bstr, Passed::Scalar], &none));
}

#[test]
fn the_callees_theorem_says_where_an_allocated_result_lies() {
    let h = Summary {
        name: "f".to_owned(),
        binders: "(m : Achates.Mem)".to_owned(),
        statement: "Equiv.Equal (fun r m' y => Equiv.Grown m m' ctx ∧ Equiv.OrNull (· = s) \
                    (fun r v => Equiv.IsBstr m' r v.slice) r y) c m p"
            .to_owned(),
        tactic: "t".to_owned(),
        unfold: Vec::new(),
        rust: "p".to_owned(),
        imports: Vec::new(),
        merged: false,
        restated: None,
    };
    let fresh = with_fresh(h.clone());
    assert!(
        fresh
            .statement
            .contains("Equiv.IsBstr m' r v.slice ∧ Equiv.FreshBstr m r) r y)")
    );
    assert_eq!(fresh.tactic, "t");
    // Another selection's theorem does not say it: that selection's script
    // proves it.
    let mut theirs = h.clone();
    theirs.tactic = "apply G.f <;> assumption".to_owned();
    theirs.restated = Some("rw [e]\nt".to_owned());
    let fresh = with_fresh(theirs);
    assert_eq!(fresh.tactic, "rw [e]\nt");
    assert!(fresh.restated.is_none());
    // A statement of another result is left as it is.
    let mut other = h;
    other.statement = "Equiv.Equal (fun r m' y => Equiv.Unchanged m m') c m p".to_owned();
    assert_eq!(with_fresh(other.clone()), other);
}
