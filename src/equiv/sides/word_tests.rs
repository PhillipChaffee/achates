//! What a script rests on. A template takes a function for the shape of its
//! two definitions, and its script is a proof only of that shape: here each
//! word of both is changed in turn, and the definitions are kept in
//! `tests/fixtures/golden/equiv-words` with a mark on every word whose
//! change the search notices.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;

use serde_json::Value;

use super::Sides;
use crate::equiv::lean::Def;
use crate::equiv::pilot_tests::{MISC, Pilot, STREAM, open};
use crate::equiv::search;
use crate::golden_tests::compare;

/// What the search makes of a pair: the theorem and its script, if it has
/// them, or why it has no theorem.
type Found = Result<(String, Option<String>), String>;

fn found(sides: &Sides, entry: &Value) -> Found {
    let (row, goal) = sides.new_pair(entry);
    goal.map(|(g, _)| (g.text, g.script)).ok_or(row.status)
}

/// The words of `text` and what is between them, in order.
fn pieces(text: &str) -> Vec<&str> {
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let after = rest.trim_start_matches(|d| is_word(d) == is_word(c));
        out.push(rest.strip_suffix(after).unwrap());
        rest = after;
    }
    out
}

fn defs(sides: &mut Sides, of_c: bool) -> &mut BTreeMap<String, Def> {
    if of_c {
        &mut sides.c_defs
    } else {
        &mut sides.r_defs
    }
}

/// The definition `name` of one side with its words marked: `«w»` where the
/// theorem has no script once `w` is another word, `‹w›` where theorem or
/// script is another one, and `w(why)` where there is no theorem.
fn marked(sides: &mut Sides, entry: &Value, name: &str, of_c: bool) -> String {
    let whole = found(sides, entry);
    let def = defs(sides, of_c).get(name).unwrap().clone();
    let all = pieces(&def.body);
    let mut out = format!("{name}\n");
    for (i, w) in all.iter().enumerate() {
        if !w.starts_with(|c: char| c.is_alphanumeric() || c == '_') {
            out.push_str(w);
            continue;
        }
        let other = w
            .parse::<u64>()
            .map_or_else(|_| format!("{w}x"), |n| (n + 1).to_string());
        let mut words = all.clone();
        *words.get_mut(i).unwrap() = &other;
        defs(sides, of_c).get_mut(name).unwrap().body = words.concat();
        match (found(sides, entry), &whole) {
            (now, _) if now == whole => out.push_str(w),
            (Ok((_, None)), Ok((_, Some(_)))) => write!(out, "«{w}»").unwrap(),
            (Ok(_), _) => write!(out, "‹{w}›").unwrap(),
            (Err(why), _) => write!(out, "{w}({why})").unwrap(),
        }
    }
    defs(sides, of_c).insert(name.to_owned(), def);
    out
}

/// Marks the words of both definitions of each of `functions`, in
/// `equiv-words/<group>`.
fn words(group: &str, functions: &[&str]) {
    let (dir, _, status, mut sides) = open(&MISC);
    let now = functions.iter().map(|name| {
        let entry = status
            .iter()
            .find(|e| e.get("lean").and_then(Value::as_str) == Some(name))
            .unwrap();
        let rust = sides.pair(entry).0.rust.unwrap();
        let texts = [
            marked(&mut sides, entry, name, true),
            marked(&mut sides, entry, &rust, false),
        ];
        (format!("{name}.txt").into(), texts.join("\n"))
    });
    compare(&format!("equiv-words/{group}"), now.collect());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn of_loops_that_count() {
    words(
        "counts",
        &[
            "Misc.Misc.Bstr_c.bstr_lstrip",
            "Misc.Misc.Bstr_c.bstrcspn",
            "Misc.Misc.Bstr_c.bstr_strip",
            "Misc.Misc.Bstr_c.bstr_find",
        ],
    );
}

#[test]
fn of_loops_that_look_up() {
    words(
        "lookups",
        &[
            "Misc.Misc.Bstr_c.bstr_find_in_list0",
            "Misc.Misc.Charset_conv_c.ms_bom_guess",
            "Misc.Misc.Node_c.node_map_bget",
        ],
    );
}

#[test]
fn of_loops_that_append() {
    words("appends", &["Misc.Misc.Json_c.add_indent"]);
}

/// The tier the search starts at for a pair, and whether the pair has a
/// script; or why it has no theorem.
fn start(sides: &Sides, entry: &Value) -> String {
    let (row, goal) = sides.new_pair(entry);
    let Some((goal, reach)) = goal else {
        return row.status;
    };
    let tiers = search::tiers();
    let tier = tiers.get(search::predict(&reach)).unwrap();
    let script = if goal.script.is_some() {
        ", a script"
    } else {
        ""
    };
    format!("{}{script}", tier.label)
}

/// Where the search starts for each function of `pilot` if its C side takes
/// the layout's answers, which few scripts know.
fn starts(pilot: &Pilot, file: &str) {
    let (dir, _, mut status, sides) = open(pilot);
    let mut text = String::new();
    for entry in &mut status {
        let Some(name) = entry.get("lean").and_then(Value::as_str) else {
            continue;
        };
        write!(text, "{name}: ").unwrap();
        let fields = entry.as_object_mut().unwrap();
        fields.insert("adjacency".to_owned(), true.into());
        writeln!(text, "{}", start(&sides, entry)).unwrap();
    }
    compare(
        &format!("equiv-starts/{file}"),
        [("starts.txt".into(), text)].into(),
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn of_misc_by_layout_start_at_a_tier() {
    starts(&MISC, "misc");
}

#[test]
fn of_stream_by_layout_start_at_a_tier() {
    starts(&STREAM, "stream");
}

/// What changes for the pair of `entry` when the definition `name` of one
/// side has another type at each place of its signature in turn.
fn retyped(sides: &mut Sides, entry: &Value, name: &str, of_c: bool) -> String {
    let whole = found(sides, entry);
    let def = defs(sides, of_c).get(name).unwrap().clone();
    let mut out = format!("{name}\n");
    for i in 0..=def.params.len() {
        let mut other = def.clone();
        let (place, ty) = other
            .params
            .get_mut(i)
            .map_or(("result", &mut other.ret), |(n, t)| (n.as_str(), t));
        write!(out, "  {place} : {ty}: ").unwrap();
        ty.push('X');
        defs(sides, of_c).insert(name.to_owned(), other);
        let now = match found(sides, entry) {
            now if now == whole => "the same".to_owned(),
            Ok((_, script)) => script.map_or("no script", |_| "another theorem").to_owned(),
            Err(why) => why,
        };
        writeln!(out, "{now}").unwrap();
    }
    defs(sides, of_c).insert(name.to_owned(), def);
    out
}

#[test]
fn a_signature_of_a_function_on_trees_has_its_template() {
    let (dir, _, status, mut sides) = open(&MISC);
    let mut text = String::new();
    for entry in &status {
        let name = entry
            .get("lean")
            .and_then(Value::as_str)
            .unwrap_or_default();
        if !name.starts_with("Misc.Misc.Node_c.") {
            continue;
        }
        if let Some(rust) = sides.pair(entry).0.rust {
            text.push_str(&retyped(&mut sides, entry, name, true));
            text.push_str(&retyped(&mut sides, entry, &rust, false));
        }
    }
    compare("equiv-signatures", [("trees.txt".into(), text)].into());
    std::fs::remove_dir_all(dir).unwrap();
}
