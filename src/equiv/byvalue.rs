//! A struct the C side returns by value (`mp_rand_seed`'s
//! `mp_rand_state`): the result is the struct's bytes (`Achates.Agg`), and
//! no object of the memory. Its relation to the port's struct is the
//! relation the struct has in memory (`Rel_<tag>`, `structs.rs`), member
//! by member at the same bytes of the value (`Equiv.ValueIs`,
//! `Equiv/ByValue.lean`). A struct whose members point to memory has none:
//! its relation in memory reads the memory, too.

use std::collections::BTreeMap;

use super::structs::Relation;

/// The module of `Equiv.ValueIs`, with the steps of the struct tier for a
/// struct loaded as a value, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.ByValue", "Equiv/ByValue.lean");

/// A member's fact in the relation of the struct in memory, and of the
/// value.
const FIELD: &str = "Equiv.FieldIs m p ";
const VALUE: &str = "Equiv.ValueIs a ";

/// Whether the text of a relation is of a struct by value.
pub(crate) fn named(text: &str) -> bool {
    text.contains(VALUE)
}

/// The tag of the struct the C function's result type `ir` returns by
/// value (`struct mp_rand_state`), if it is one: a `struct bstr` has a
/// relation of its own.
pub(crate) fn tag(ir: &str) -> Option<&str> {
    ir.strip_prefix("struct ")
        .filter(|t| *t != "bstr" && !t.contains(['<', '*']))
}

/// What the structs' map keeps the relation of the value of `struct tag`
/// under, next to the one of a pointer to it (`tag`).
pub(crate) fn key(tag: &str) -> String {
    format!("{tag} by value")
}

/// The relation of the value of a struct, from `rel`, its relation in
/// memory, or why there is none.
pub(crate) fn relation(rel: &Relation) -> Result<Relation, String> {
    let head = format!("def {} (m : Achates.Mem) (p : Achates.Ptr) (v : ", rel.name);
    let (ty, facts) = rel
        .text
        .split_once(&head)
        .and_then(|(_, t)| t.split_once(") : Prop :=\n"))
        .and_then(|(ty, t)| Some((ty, t.split_once("\n\n")?.0)))
        .ok_or_else(|| format!("no definition of `{}`", rel.name))?;
    if let Some(other) = facts.lines().map(str::trim).find(|l| !l.starts_with(FIELD)) {
        return Err(format!(
            "a member of the struct returned by value is no value of its own: `{other}`"
        ));
    }
    let name = rel.name.replacen("Rel_", "Val_", 1);
    let text = format!(
        "/-- The bytes `a` of a struct the C side returns by value and the Rust\n\
         value `v`: what `{}` says of the struct in memory, read in `a`. -/\n\
         def {name} (a : Achates.Agg) (v : {ty}) : Prop :=\n{}\n",
        rel.name,
        facts.replace(FIELD, VALUE)
    );
    Ok(Relation {
        name,
        apart: String::new(),
        own: None,
        text,
        maps: BTreeMap::new(),
        size: rel.size,
    })
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn rel(facts: &str) -> Relation {
        Relation {
            name: "Rel_st".to_owned(),
            apart: "Apart_st".to_owned(),
            own: None,
            text: format!(
                "/-- `struct st` at `p`. -/\n\
                 def Rel_st (m : Achates.Mem) (p : Achates.Ptr) (v : k.St) : Prop :=\n  {facts}\n\n\
                 /-- The `k` bytes at `q`. -/\ndef Apart_st : Prop :=\n  True\n"
            ),
            maps: BTreeMap::new(),
            size: 16,
        }
    }

    #[test]
    fn each_member_is_read_in_the_value() {
        let of = rel("Equiv.FieldIs m p 0 Achates.U64 ⟨v.a.bv⟩ ∧\n  \
                      Equiv.FieldIs m p 8 Achates.I32 ⟨v.b.bv⟩");
        let got = relation(&of).unwrap();
        assert_eq!(got.name, "Val_st");
        assert!(got.text.ends_with(
            "def Val_st (a : Achates.Agg) (v : k.St) : Prop :=\n  \
             Equiv.ValueIs a 0 Achates.U64 ⟨v.a.bv⟩ ∧\n  \
             Equiv.ValueIs a 8 Achates.I32 ⟨v.b.bv⟩\n"
        ));
        assert!(named(&got.text) && !named(&of.text));
    }

    #[test]
    fn a_member_that_points_to_memory_has_no_value() {
        let why = relation(&rel("Equiv.CStrField m p 0 v.name.val")).unwrap_err();
        assert!(why.contains("`Equiv.CStrField m p 0 v.name.val`"), "{why}");
    }

    #[test]
    fn a_struct_result_by_its_type() {
        assert_eq!(tag("struct mp_rand_state"), Some("mp_rand_state"));
        assert_eq!(tag("struct bstr"), None);
        assert_eq!(tag("ptr<struct mp_rand_state>"), None);
    }
}
