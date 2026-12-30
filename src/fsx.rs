//! File system calls whose errors name the path and what was being done.

use std::fs::{File, ReadDir};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};

pub(crate) fn create_dir_all(dir: &Path) -> Result<()> {
    std::fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))
}

pub(crate) fn create_file(path: &Path) -> Result<File> {
    File::create(path).with_context(|| format!("creating {}", path.display()))
}

pub(crate) fn write(path: &Path, contents: &[u8]) -> Result<()> {
    std::fs::write(path, contents).with_context(|| format!("writing {}", path.display()))
}

/// Writes `text` to `path`, creating the directories it is in.
pub(crate) fn put(path: &Path, text: &str) -> Result<()> {
    if let Some(dir) = path.parent() {
        create_dir_all(dir)?;
    }
    write(path, text.as_bytes())
}

pub(crate) fn read(path: &Path) -> Result<Vec<u8>> {
    std::fs::read(path).with_context(|| format!("reading {}", path.display()))
}

pub(crate) fn read_to_string(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

pub(crate) fn read_dir(dir: &Path) -> Result<ReadDir> {
    std::fs::read_dir(dir).with_context(|| format!("reading {}", dir.display()))
}

pub(crate) fn remove_dir_all(dir: &Path) -> Result<()> {
    std::fs::remove_dir_all(dir).with_context(|| format!("clearing {}", dir.display()))
}

pub(crate) fn absolute(path: &Path) -> Result<PathBuf> {
    std::path::absolute(path).with_context(|| format!("resolving {}", path.display()))
}

pub(crate) fn canonicalize(path: &Path) -> Result<PathBuf> {
    path.canonicalize()
        .with_context(|| format!("resolving {}", path.display()))
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn each_error_names_the_path_and_the_step() {
        let dir = std::env::temp_dir().join(format!("achates-fsx-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let file = dir.join("a/b.txt");
        put(&file, "x").unwrap();
        assert_eq!(read_to_string(&file).unwrap(), "x");
        assert_eq!(read(&file).unwrap(), b"x");
        assert_eq!(read_dir(&dir).unwrap().count(), 1);
        assert_eq!(canonicalize(&file).unwrap(), file.canonicalize().unwrap());
        drop(create_file(&dir.join("c")).unwrap());
        // Under a regular file nothing can be created or read as a directory.
        let under = file.join("d");
        let msg = |r: Result<()>| format!("{:#}", r.unwrap_err());
        let shown = under.display().to_string();
        assert!(msg(create_dir_all(&under)).starts_with(&format!("creating {shown}")));
        assert!(msg(put(&under.join("e"), "")).starts_with(&format!("creating {shown}")));
        assert!(msg(write(&under, b"")).starts_with(&format!("writing {shown}")));
        assert!(msg(create_file(&under).map(drop)).starts_with(&format!("creating {shown}")));
        assert!(msg(read(&under).map(drop)).starts_with(&format!("reading {shown}")));
        assert!(msg(read_to_string(&under).map(drop)).starts_with(&format!("reading {shown}")));
        assert!(msg(read_dir(&under).map(drop)).starts_with(&format!("reading {shown}")));
        assert!(msg(remove_dir_all(&under)).starts_with(&format!("clearing {shown}")));
        assert!(msg(canonicalize(&under).map(drop)).starts_with(&format!("resolving {shown}")));
        assert_eq!(
            absolute(Path::new("x")).unwrap(),
            std::env::current_dir().unwrap().join("x")
        );
        assert!(msg(absolute(Path::new("")).map(drop)).starts_with("resolving "));
        remove_dir_all(&dir).unwrap();
    }
}
