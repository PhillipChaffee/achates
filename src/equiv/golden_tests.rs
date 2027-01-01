//! What `equiv` reads of the C side besides the emitted bodies, as
//! committed in `tests/fixtures/golden/equiv-c-side`: see
//! [`crate::golden_tests`].

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use crate::golden_tests::{compare, entries};

#[test]
fn c_side() {
    let entries = entries((
        "equiv",
        &[("sides.c", "-std=c11 -O1"), ("sides_too.c", "-std=c11 -O1")],
    ));
    let (protos, records, trees, objects) =
        super::c_side(&entries.iter().collect::<Vec<_>>()).unwrap();
    let texts = [
        ("protos.txt", format!("{protos:#?}\n")),
        ("records.txt", format!("{records:#?}\n")),
        ("trees.txt", format!("{trees:#?}\n")),
        ("objects.txt", format!("{objects:#?}\n")),
    ];
    let now = texts.into_iter().map(|(file, text)| (file.into(), text));
    compare("equiv-c-side", now.collect());
}
