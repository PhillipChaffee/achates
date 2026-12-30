#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::{Passed, Proto, statement};
use super::*;
use crate::equiv::lean;

const C_ARRAY: &str = "M.Statics.g_M_Words_c_words";

/// The port's side: the array and its struct.
const PORT: &str = "namespace k\n\n\
    structure words.Word where\n  short_s : Array Std.U8 3#usize\n  short_l : Std.U8\n  \
    long_s : Array Std.U8 3#usize\n  long_l : Std.U8\n\n\
    def words.WORDS : Array words.Word 5#usize :=\n  Array.make 5#usize []\n\n\
    def words.compare (key : Slice Std.U8) (index : Std.Usize) : Result Std.I32 := do\n  \
    let w ← Array.index_usize words.WORDS index\n  \
    let n ← lift (UScalar.cast .Usize w.long_l)\n  \
    let s ← core.array.Array.index w.long_s { «end» := n }\n  bstr.compare key s\n\n\
    end k\n";

fn def(name: &str) -> Def {
    let found = lean::parse(PORT).into_iter().find(|d| d.name == name);
    found.expect("the definition")
}

/// The C struct `word`, of `size` bytes.
fn word(size: u64) -> Record {
    Record {
        tag: "word".to_owned(),
        size,
        align: 1,
        members: vec![],
        owner: None,
    }
}

fn table() -> RowTable {
    RowTable::of(C_ARRAY, (&word(8), 5), &def("k.words.WORDS"), ("k", PORT)).expect("a table")
}

#[test]
fn the_type_of_an_array_of_structs() {
    assert_eq!(
        array_of_structs("array<const struct lang; 206>"),
        Some(("lang", 206))
    );
    assert_eq!(array_of_structs("array<struct lang; 2>"), Some(("lang", 2)));
    for other in [
        "array<const int:i32; 4>",
        "array<array<const struct lang; 4>; 2>",
        "array<struct (anonymous at a.c:1:1); 4>",
        "struct lang",
    ] {
        assert_eq!(array_of_structs(other), None, "{other}");
    }
}

#[test]
fn the_facts_lay_an_entry_out_as_the_ports_fields_in_order() {
    let t = table();
    let row = "(fun (a : k.words.Word) => \
               a.short_s.val ++ [a.short_l] ++ a.long_s.val ++ [a.long_l])";
    assert_eq!(
        t.have("M.Statics.init"),
        format!(
            "have h_rows (m : Achates.Mem) (h_statics : Equiv.StaticsReady M.Statics.init m) : \
             Equiv.IsRows m {C_ARRAY} 8 5 {row} k.words.WORDS.val := by\n  \
             static_rows h_statics\nspecialize h_rows m h_statics\n"
        )
    );
    let text = t
        .text_of(&def("k.words.compare").body)
        .expect("the string it reads");
    assert_eq!(
        t.have_text(text),
        format!(
            "have h_text : ∀ a ∈ k.words.WORDS.val, \
             Equiv.RowStr ({row} a) 4 7 a.long_s.val a.long_l := by\n  decide +kernel\n"
        )
    );
    assert_eq!(
        t.found(text, "s"),
        format!(
            "(Equiv.Found {C_ARRAY} 8 5 k.words.WORDS.val (fun a => a.long_s.val) \
             (fun a => a.long_l) s)"
        )
    );
}

#[test]
fn arrays_that_do_not_match_give_a_reason() {
    let made = |size, len, port: &str| {
        let r = lean::parse(port)
            .into_iter()
            .find(|d| d.name == "k.words.WORDS")
            .expect("the array");
        RowTable::of(C_ARRAY, (&word(size), len), &r, ("k", port)).unwrap_err()
    };
    let why = made(12, 5, PORT);
    assert!(why.contains("has 8 bytes, and `struct word` 12"), "{why}");
    let why = made(8, 6, PORT);
    assert!(why.contains("has 5#usize entries"), "{why}");
    let why = made(8, 5, &PORT.replace("long_l : Std.U8", "long_l : Std.U32"));
    assert!(why.contains("`words.Word.long_l` is `Std.U32`"), "{why}");
}

#[test]
fn a_body_that_reads_both_strings_reads_no_one_string() {
    let body = def("k.words.compare").body;
    let t = table();
    let both = body.replace("bstr.compare key s", "bstr.compare w.short_s s");
    assert_eq!(t.text_of(&both), None);
    let other = body.replace("words.WORDS index", "words.OTHER index");
    assert_eq!(t.text_of(&other), None);
}

#[test]
fn a_pointer_to_an_entry_and_a_key_state_the_theorem() {
    let c = Def {
        name: "M.Words_c.compare".to_owned(),
        params: [("fuel", "Nat"), ("key", "Ptr"), ("word", "Ptr")]
            .map(|(n, t)| (n.to_owned(), t.to_owned()))
            .to_vec(),
        ret: "M I32".to_owned(),
        ..def("k.words.compare")
    };
    let proto = Proto {
        params: vec![
            "ptr<const struct bstr>".into(),
            "ptr<const struct word>".into(),
        ],
        ret: "int:i32".into(),
    };
    let structs = StructArgs {
        tables: [("word".to_owned(), table())].into(),
        ..StructArgs::new()
    };
    let rust = def("k.words.compare");
    let st = statement(
        "t",
        &c,
        &proto,
        &rust,
        Some("M.Statics.init"),
        false,
        &structs,
    )
    .unwrap();
    for part in [
        "(h_statics : Equiv.StaticsReady M.Statics.init m) (key : Achates.Ptr)",
        "(h_key : Equiv.BstrIn m key s_key) (word : Achates.Ptr) (i_word : Aeneas.Std.Usize) \
         (h_word : Equiv.Entry M.Statics.g_M_Words_c_words 8 5 word i_word) :",
        "(k.words.compare s_key i_word)",
    ] {
        assert!(st.text.contains(part), "{part}: {}", st.text);
    }
    assert_eq!(
        st.passed,
        [
            ("key".to_owned(), Passed::BstrRead),
            ("word".to_owned(), Passed::Entry)
        ]
    );
    assert_eq!(
        st.preconditions[1..],
        [
            "`key` (`ptr<const struct bstr>`) points to a `struct bstr`, a view of `s_key` in \
             another block",
            "`word` (`ptr<const struct word>`) points to entry `i_word` of the static array \
             `g_M_Words_c_words`, 5 structs of 8 bytes"
        ]
    );
    // A struct no array holds.
    let why = statement("t", &c, &proto, &rust, None, false, &StructArgs::new()).unwrap_err();
    assert!(
        why.contains("`ptr<const struct word>` ↔ `Std.Usize`"),
        "{why}"
    );
}
