#![expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;
use crate::equiv::ring;

fn def(name: &str, params: &[(&str, &str)], ret: &str, body: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect(),
        ret: ret.to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    }
}

const STREAM: (&str, &str) = ("s", "Ptr");
const BUF: (&str, &str) = ("buf", "Ptr");
const LEN: (&str, &str) = ("len", "I32");

/// The shape of a C function of these parameters with that body.
fn shape(params: &[(&str, &str)], ret: &str, body: &str, members: &[&str], fills: bool) -> Shape {
    Shape::of(
        &def("M.f", params, ret, body),
        &Around {
            ring: ring::of("stream", "buffer").expect("the stream's ring"),
            members,
            fills,
            backend: None,
        },
    )
}

fn backend(member: &str, wraps: bool) -> Backend {
    Backend {
        member: member.to_owned(),
        variant: "V".to_owned(),
        wraps,
    }
}

#[test]
fn the_shape_follows_what_the_c_function_does() {
    let one = [STREAM, LEN];
    let two = [STREAM, BUF, LEN];
    let looped = "x\nFuel.mk fuel\n";
    assert_eq!(
        shape(&two, "M I32", "Libc.memcpy a b\n", &[], false),
        Shape::Copy
    );
    assert_eq!(
        shape(&two, "M I32", looped, &["write_buffer"], false),
        Shape::Writes
    );
    assert_eq!(
        shape(&two, "M I32", "x\n", &["fill_buffer"], false),
        Shape::Fill
    );
    assert_eq!(
        shape(&one, "M Bool", "M.stream_resize_buffer fuel s\n", &[], true),
        Shape::Grow
    );
    assert_eq!(
        shape(&[STREAM], "M I32", "Mem.alloca 1 1\n", &[], false),
        Shape::Byte
    );
    assert_eq!(shape(&[STREAM], "M Unit", "x\n", &[], false), Shape::Steps);
    assert_eq!(
        shape(
            &two,
            "M Agg",
            "Fuel.mk fuel\nTalloc.ta_xrealloc_size p q n\n",
            &[],
            false
        ),
        Shape::Gathers
    );
    assert_eq!(
        shape(
            &[STREAM],
            "M I32",
            "Fuel.mk fuel\nMem.alloca 4 1\nPtr.add Statics.t\n",
            &[],
            false
        ),
        Shape::Looks
    );
    assert_eq!(
        shape(&one, "M Bool", "Fuel.mk fuel\nlen_v := x\n", &[], false),
        Shape::Skips
    );
    assert_eq!(shape(&one, "M I32", looped, &[], false), Shape::Fuller);
    assert_eq!(shape(&two, "M I32", looped, &[], false), Shape::Reads);
}

#[test]
fn a_backends_function_goes_by_whether_it_wraps_streams_and_loops() {
    let of = |b: &Backend, body: &str| {
        Shape::of(
            &def("M.f", &[STREAM, BUF, LEN], "M I32", body),
            &Around {
                ring: ring::of("stream", "buffer").expect("the stream's ring"),
                members: &[],
                fills: false,
                backend: Some(b),
            },
        )
    };
    let (read, seek) = ("fill_buffer", "seek");
    assert_eq!(of(&backend(read, true), "x"), Shape::Passes);
    assert_eq!(of(&backend(seek, true), "Fuel.mk fuel"), Shape::Finds);
    assert_eq!(of(&backend(read, true), "Fuel.mk fuel"), Shape::Strung);
    assert_eq!(of(&backend(read, false), "x"), Shape::Leaf);
    assert_eq!(of(&backend(read, false), "Fuel.mk fuel"), Shape::Retries);
}

#[test]
fn a_read_from_outside_hands_on_the_callers_buffer() {
    let params = [STREAM, BUF, LEN];
    let on = |body: &str| reads_outside(&def("M.f", &params, "M I32", body));
    assert!(on("let r ← Ext.read.call fd buf_v n\n"));
    assert!(!on("let r ← Ext.read.call fd other_v n\n"));
    assert!(!on("let r ← M.read fuel buf_v n\n"));
    let alone = def("M.f", &[STREAM], "M I32", "Ext.read.call buf_v n\n");
    assert!(!reads_outside(&alone), "it has no buffer");
}

#[test]
fn a_parameter_is_handed_on_as_it_is_or_not_at_all() {
    let of =
        |body: &str| handed(&def("M.f", &[STREAM, LEN], "M I32", body), "g").map(str::to_owned);
    assert_eq!(of("let r ← M.g fuel s_v len_v\n").as_deref(), Some("len"));
    assert_eq!(of("let r ← M.g fuel s_v (len_v + 1)\n"), None);
    assert_eq!(of("let r ← M.h fuel s_v len_v\n"), None);
    assert_eq!(
        of("let r ← M.g fuel s_v s_v\n"),
        None,
        "a pointer is no size"
    );
}

#[test]
fn a_port_that_takes_the_options_of_an_open_is_of_another_form() {
    let of = |t: &str| def("port.f", &[PORT, ("x", t)], "Result stream_h.Stream", "");
    assert!(takes_only_streams(&of("Slice Std.U8")));
    assert!(!takes_only_streams(&of("stream_h.StreamOpenArgs")));
}

/// A form over `c` and `r`, with what else a test says.
fn form<'a>(c: &'a Def, r: &'a Def, shape: Shape) -> Form<'a> {
    Form {
        thm: "f",
        c,
        r,
        shape,
        root: "port",
        init: "M.Statics.init".to_owned(),
        values: Vec::new(),
        ask: None,
        backend: None,
        seen: false,
    }
}

const PORT: (&str, &str) = ("s", "stream_h.Stream");

#[test]
fn a_parameter_of_the_ports_with_no_c_side_is_no_theorem() {
    let c = def("M.f", &[("fuel", "Nat"), STREAM], "M Unit", "x\n");
    let r = def(
        "port.f",
        &[PORT, ("k", "Std.U16")],
        "Result stream_h.Stream",
        "",
    );
    let why = form(&c, &r, Shape::Steps)
        .statement()
        .expect_err("`k` is of the port alone");
    assert!(why.contains("`k : Std.U16`"), "{why}");
}

#[test]
fn a_result_the_form_does_not_know_is_no_theorem() {
    let r = def("port.f", &[PORT], "Result stream_h.Stream", "");
    let c = def("M.f", &[("fuel", "Nat"), STREAM], "M Ptr", "x\n");
    let why = form(&c, &r, Shape::Steps)
        .statement()
        .expect_err("a pointer");
    assert!(why.contains("returns `M Ptr`"), "{why}");
}

#[test]
fn a_ring_asked_for_no_size_is_no_theorem() {
    let c = def("M.f", &[("fuel", "Nat"), STREAM], "M Bool", "x\n");
    let r = def("port.f", &[PORT], "Result (Bool × stream_h.Stream)", "");
    let why = form(&c, &r, Shape::Replace)
        .statement()
        .expect_err("no number");
    assert_eq!(why, "no size");
}

#[test]
fn a_statement_takes_the_stream_and_says_what_is_left_of_it() {
    let c = def(
        "M.f",
        &[("fuel", "Nat"), STREAM, ("pos", "I64")],
        "M Bool",
        "x\n",
    );
    let r = def(
        "port.f",
        &[
            ("inst", "host.Host H"),
            ("h", "H"),
            PORT,
            ("pos", "Std.I64"),
        ],
        "Result (Bool × H × stream_h.Stream)",
        "",
    );
    let mut f = form(&c, &r, Shape::Steps);
    f.values = vec![Value::Backend("seek".to_owned(), "SliceSeek".to_owned())];
    let text = f.statement().expect("a theorem");
    for part in [
        "(h_s : Tree wd K d m s v_s N)",
        "(h_seek : AllSeek M.Statics.init wd K d inst c_seek)",
        "@M.f ⟨c_seek .SliceSeek fuel⟩ fuel s pos",
        "port.f inst h v_s (Equiv.i64 pos)",
        "y.1 = r ∧ After wd K d m s N Nowhere m' y.2.2",
    ] {
        assert!(text.contains(part), "`{part}` is not in\n{text}");
    }
    assert!(f.contracts().iter().any(|c| c.contains("AllSeek")));
    let script = f.script();
    assert!(
        script.contains("obtain ⟨pos, rfl⟩ := Equiv.ex_i64 pos"),
        "{script}"
    );
    assert!(
        script.contains("unfold port.f\nrw [i64_imI64]\ntree_run"),
        "{script}"
    );
}

#[test]
fn a_backend_that_wraps_a_stream_is_one_deeper() {
    let c = def("M.f", &[("fuel", "Nat"), STREAM, BUF, LEN], "M I32", "x\n");
    let r = def(
        "port.f",
        &[PORT, ("buf", "Slice Std.U8"), ("len", "Std.I32")],
        "Result (Std.I32 × stream_h.Stream × (Slice Std.U8))",
        "",
    );
    let mut f = form(&c, &r, Shape::Passes);
    f.backend = Some(backend("fill_buffer", true));
    let text = f.statement().expect("a theorem");
    for part in [
        "(h_s : Bare wd K (d + 1) m s q v_s N) (h_fn : v_s.fill_buffer = .V)",
        "(h_buf_pos : 0 < SInt.toInt len)",
        "ReadOf wd K (d + 1) m s q N buf len s_buf.val r m' y.1 y.2.1 y.2.2.val",
    ] {
        assert!(text.contains(part), "`{part}` is not in\n{text}");
    }
    let asks = f.preconditions().join("\n");
    assert!(asks.contains("at most `d + 1` deep"), "{asks}");
    assert!(asks.contains("`len` is above 0"), "{asks}");
}

/// A stream's read into a caller's buffer, on both sides.
fn a_read() -> (Def, Def) {
    let c = def("M.f", &[("fuel", "Nat"), STREAM, BUF, LEN], "M I32", "x\n");
    let r = def(
        "port.f",
        &[
            ("inst", "host.Host H"),
            ("h", "H"),
            PORT,
            ("buf", "Slice Std.U8"),
            ("len", "Std.I32"),
        ],
        "Result (Std.I32 × H × stream_h.Stream × (Slice Std.U8))",
        "",
    );
    (c, r)
}

fn taken(contract: &str) -> Value {
    let text = format!("(contract_x : Equiv.Host.{contract} M.Ext.x.call inst.x)");
    Value::Taken("M.Ext.x".to_owned(), Some(text))
}

#[test]
fn a_statement_for_a_world_that_goes_on_relates_it_before_and_after() {
    let (c, r) = a_read();
    let mut f = form(&c, &r, Shape::Steps);
    f.values = vec![
        Value::Backend("fill_buffer".to_owned(), "FileFillBuffer".to_owned()),
        taken("cancelTest wd.names"),
    ];
    f.seen = true;
    let text = f.statement().expect("a theorem");
    for part in [
        "(h : H) (sees : Nat → H → Prop) (m : Achates.Mem) (h_sees : sees m.world h)",
        "(contract_x : Equiv.Host.Seen.cancelTest sees wd.names M.Ext.x.call inst.x)",
        "(h_fill : AllFillSeen sees M.Statics.init wd K d inst c_fill_buffer)",
        "y.2.2.2.val ∧ sees m'.world y.2.1) ∧ After wd K d m s N",
    ] {
        assert!(text.contains(part), "`{part}` is not in\n{text}");
    }
    f.backend = Some(backend("fill_buffer", false));
    let text = f.statement().expect("a theorem");
    assert!(
        text.contains("(fun r m' y => (ReadOf wd K d")
            && text.contains("y.2.2.1.priv_) ∧ sees m'.world y.2.1)\n"),
        "{text}"
    );
}

#[test]
fn the_world_goes_on_where_the_proof_and_every_contract_allow_it() {
    let (c, r) = a_read();
    let goes = |shape: Shape, v: Value| {
        let mut f = form(&c, &r, shape);
        f.values = vec![v];
        f.goes_on()
    };
    assert!(goes(Shape::Steps, taken("read")));
    assert!(goes(Shape::Retries, taken("read")));
    assert!(goes(Shape::Steps, taken("avioSeek")));
    assert!(!goes(Shape::Copy, taken("read")), "its proof has no marks");
    assert!(!goes(Shape::Steps, taken("open")), "no such contract");
    let seek = Value::Backend("seek".to_owned(), "V".to_owned());
    assert!(goes(Shape::Steps, seek));
    let alone = def("port.f", &[PORT], "Result stream_h.Stream", "");
    assert!(!form(&c, &alone, Shape::Steps).goes_on(), "it has no world");
}

#[test]
fn a_script_has_the_steps_of_its_own_theorem_only() {
    let (c, r) = a_read();
    let mut f = form(&c, &r, Shape::Retries);
    let own = f.script();
    f.seen = true;
    let seen = f.script();
    assert!(!own.contains("h_sees"), "{own}");
    assert!(seen.contains("Sim.scope_seen"), "{seen}");
    for s in [own, seen] {
        assert!(!s.contains(['⟪', '⟫']), "{s}");
    }
}

/// The part of a result that is a tuple itself is one part, so the state of
/// the world that comes after it is the second.
#[test]
fn a_tuple_in_a_result_is_one_part_of_it() {
    let named = |ret: &str| -> Vec<(String, String)> { parts(ret) };
    let pair = |ty: &str, y: &str| (ty.to_owned(), y.to_owned());
    assert_eq!(
        named("Result ((Std.I32 × Std.I64 × Std.I64) × H × stream_h.Stream)"),
        [
            pair("Std.I32 × Std.I64 × Std.I64", "y.1"),
            pair("H", "y.2.1"),
            pair("stream_h.Stream", "y.2.2"),
        ]
    );
    assert_eq!(
        named("Result (H × (Option (Std.I32 × Std.I64)))"),
        [pair("H", "y.1"), pair("Option (Std.I32 × Std.I64)", "y.2"),]
    );
    assert_eq!(named("Result H"), [pair("H", "y")]);
}
