//! Comparing what a test wrote with the text committed in
//! `tests/fixtures/golden`. `make golden` writes that text again after a
//! change that is meant.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub(crate) fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// Every file under `dir`, by its path there.
pub(crate) fn texts(dir: &Path) -> BTreeMap<PathBuf, String> {
    let mut out = BTreeMap::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(at) = todo.pop() {
        for entry in std::fs::read_dir(at).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                todo.push(path);
            } else {
                let name = path.strip_prefix(dir).unwrap().to_path_buf();
                out.insert(name, std::fs::read_to_string(&path).unwrap());
            }
        }
    }
    out
}

/// Fails unless `now` is what `tests/fixtures/golden/<name>` holds, or
/// makes it so when `make golden` asks for that.
pub(crate) fn compare(name: &str, mut now: BTreeMap<PathBuf, String>) {
    // Where the repository is checked out is not part of the output.
    let here = root().display().to_string();
    for text in now.values_mut() {
        *text = text.replace(&here, "REPO");
    }
    let kept = root().join("tests/fixtures/golden").join(name);
    if std::env::var_os("ACHATES_GOLDEN").is_some_and(|v| v == "write") {
        let _ = std::fs::remove_dir_all(&kept);
        for (file, text) in &now {
            let path = kept.join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        return;
    }
    let want = texts(&kept);
    assert_eq!(
        now.keys().collect::<Vec<_>>(),
        want.keys().collect::<Vec<_>>(),
        "{name}: the files"
    );
    for ((file, now), want) in now.iter().zip(want.values()) {
        let differs = now
            .lines()
            .zip(want.lines())
            .find(|(now, want)| now != want);
        assert_eq!(differs, None, "{name}/{}", file.display());
        assert_eq!(now.len(), want.len(), "{name}/{}", file.display());
    }
}
