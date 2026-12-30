#![expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::tests::emit_fixture;

/// Emits `source` and returns the definition of `name`, with the doc
/// comment before it, and the module it is in.
fn definition(tag: &str, source: &str, name: &str) -> (String, String) {
    let (dir, summary) = emit_fixture(tag, source).expect("emission runs");
    let module =
        std::fs::read_to_string(dir.join("lean/Fix/Fidelity_c.lean")).expect("module written");
    let _ = std::fs::remove_dir_all(dir);
    assert!(summary.contains(&format!(" {name}: emitted")), "{summary}");
    let at = module.find(&format!("def {name} ")).expect("definition");
    let from = module.get(..at).and_then(|t| t.rfind("/--")).unwrap_or(at);
    let text = module.get(from..).unwrap_or_default();
    let end = text
        .get(1..)
        .and_then(|t| t.find("\n/--"))
        .map_or(text.len(), |i| i + 1);
    (text.get(..end).unwrap_or(text).to_owned(), module)
}

/// A talloc parent `struct owner` that holds a `struct priv` whose
/// destructor gives back a handle of the outside world, and `rest`.
fn owner(rest: &str) -> String {
    format!(
        "void *ta_zalloc_size(void *ta_parent, unsigned long size);\n\
         void ta_free(void *ptr);\n\
         void ta_set_destructor(void *ptr, void (*destructor)(void *));\n\
         void give_back(int *handle);\n\
         struct owner {{ void *priv; }};\n\
         struct priv {{ int *handle; }};\n\
         {rest}"
    )
}

const SETS: &str = "static void at_end(void *ptr) { struct priv *p = ptr; give_back(p->handle); }\n\
    void attach(struct owner *o) {\n\
      struct priv *p = (struct priv *)ta_zalloc_size(o, sizeof(struct priv));\n\
      ta_set_destructor(p, at_end);\n\
      o->priv = p;\n\
    }\n";

#[test]
fn a_freed_tree_that_may_hold_a_destructor_runs_it() {
    let src = owner(&format!(
        "{SETS}void drop(struct owner *o) {{ ta_free(o); }}\n"
    ));
    let (text, module) = definition("dtor_run", &src, "drop");
    assert!(
        module.starts_with("import Achates\nimport Achates.Destructor\n"),
        "{module}"
    );
    assert!(
        text.contains(
            "Talloc.ta_free_run (fun d p => match d with\n    \
             | Ptr.fn \"Fidelity_c.at_end\" => Fidelity_c.at_end fuel p\n    \
             | _ => unsupported \"a destructor that no function of the selection sets on such a \
             tree\") o_v"
        ),
        "{text}"
    );
    // What the destructor calls is a parameter of the function that frees,
    // and its doc comment says how the destructor runs.
    assert!(text.contains("def drop [Ext.give_back]"), "{text}");
    assert!(text.contains("Assumes talloc-destructor:"), "{text}");
    assert!(!text.contains("Assumes talloc-model:"), "{text}");
}

#[test]
fn an_allocation_freed_by_its_own_pointer_runs_its_destructor() {
    // The root of the tree has the destructor itself, set through a
    // pointer that is assigned after its declaration.
    let src = owner(
        "static void at_end(void *ptr) { struct priv *p = ptr; give_back(p->handle); }\n\
         int make(int fail) {\n\
           struct priv *p;\n\
           p = (struct priv *)ta_zalloc_size(0, sizeof(struct priv));\n\
           ta_set_destructor(p, at_end);\n\
           if (fail) ta_free(p);\n\
           return fail;\n\
         }\n",
    );
    let (text, _) = definition("dtor_root", &src, "make");
    assert!(text.contains("Talloc.ta_free_run (fun d p =>"), "{text}");
}

#[test]
fn a_tree_of_another_type_is_freed_as_before() {
    let src = owner(&format!("{SETS}void drop(char *s) {{ ta_free(s); }}\n"));
    let (text, module) = definition("dtor_other", &src, "drop");
    assert!(!module.contains("Achates.Destructor"), "{module}");
    assert!(text.contains("  Talloc.ta_free s_v"), "{text}");
    assert!(!text.contains("ta_free_run"), "{text}");
    assert!(text.contains("Assumes talloc-model:"), "{text}");
}
