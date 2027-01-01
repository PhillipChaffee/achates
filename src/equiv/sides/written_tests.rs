//! The modules a run writes beside the theorems': a run over the files of
//! another leaves only its own.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::path::Path;

use crate::equiv::outputs::write_proved;
use crate::equiv::pilot_tests::{STREAM, open};
use crate::equiv::project::Project;

use super::write_parts;

/// The names of the files in `dir`, in order; none where there is no such
/// directory.
fn files(dir: &Path) -> Vec<String> {
    let entries = std::fs::read_dir(dir).into_iter().flatten();
    let mut names: Vec<String> = entries
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap()
}

fn named(names: &[&str], text: &str) -> Vec<(String, String)> {
    names
        .iter()
        .map(|n| ((*n).to_owned(), text.to_owned()))
        .collect()
}

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("achates-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn a_proof_is_kept_while_its_theorem_is_proved() {
    let dir = scratch("proved");
    let project = Project::sample(&dir);
    write_proved(&project, &named(&["f", "g"], "first")).unwrap();
    let proved = project.proved_dir();
    std::fs::write(proved.join("note.txt"), "no module").unwrap();
    write_proved(&project, &named(&["g", "h"], "second")).unwrap();
    assert_eq!(files(&proved), ["g.lean", "h.lean", "note.txt"]);
    assert_eq!(read(&proved.join("g.lean")), "second");
    let all = read(&project.proved_file());
    let imports = ["g", "h"].map(|n| format!("import {}\n", project.module(n)));
    assert!(all.starts_with(&imports.concat()), "{all}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_module_and_its_parts_go_together() {
    let dir = scratch("parts");
    let (file, parts) = (dir.join("Strings.lean"), dir.join("Strings"));
    write_parts(&file, ("main".to_owned(), named(&["Part0", "Part1"], "a"))).unwrap();
    assert_eq!(files(&parts), ["Part0.lean", "Part1.lean"]);
    write_parts(&file, ("again".to_owned(), named(&["Part0"], "b"))).unwrap();
    assert_eq!(files(&parts), ["Part0.lean"]);
    assert_eq!(read(&parts.join("Part0.lean")), "b");
    assert_eq!(read(&file), "again");
    for _ in 0..2 {
        write_parts(&file, (String::new(), Vec::new())).unwrap();
        assert!(files(&dir).is_empty());
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn contracts_and_closings_are_written_while_a_theorem_has_them() {
    let (dir, _, _, mut sides) = open(&STREAM);
    let stated = sides.project.stated_dir();
    let state = |names: &[&str]| {
        let modules = named(names, "contract").into_iter().collect();
        sides.stated_modules.replace(modules);
        sides.write_stated().unwrap();
        files(&stated)
    };
    assert_eq!(state(&["f", "g"]), ["f.lean", "g.lean"]);
    assert_eq!(state(&["g"]), ["g.lean"]);
    assert!(state(&[]).is_empty());
    assert!(!stated.exists());

    let closings = sides.project.closing_file();
    sides.write_closings().unwrap();
    let space = format!("\nnamespace {}\n", sides.project.namespace());
    assert!(read(&closings).contains(&space));
    sides.closings.clear();
    for _ in 0..2 {
        sides.write_closings().unwrap();
        assert!(!closings.exists());
    }
    std::fs::remove_dir_all(dir).unwrap();
}
