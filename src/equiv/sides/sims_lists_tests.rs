use super::{Case, Passed, edited, of, with};

const STREAM_C: &str = include_str!("../../../pilot/stream/Stream/Stream/Stream_c.lean");
const LAVF_C: &str = include_str!("../../../pilot/stream/Stream/Stream/Stream_lavf_c.lean");

const SAFE: (&str, &str, &str) = (
    "get_safe_protocols",
    "(h_parents : Equiv.ParentsIn m)",
    "Equiv.NewNames 14 m m' r y.1.val",
);
const UNSAFE: (&str, &str, &str) = (
    "get_unsafe_protocols",
    "(h_parents : Equiv.ParentsIn m)",
    "Equiv.NewNames 16 m m' r y.1.val",
);

const KNOWN: Case = Case {
    c_text: LAVF_C,
    c: "Stream.Stream.Stream_lavf_c.get_safe_protocols",
    rust: "rmpv_stream.stream_lavf.get_safe_protocols",
    passed: &[],
    callees: &[],
    statics: &[],
    texts: &[],
};
const OTHER: Case = Case {
    c: "Stream.Stream.Stream_lavf_c.get_unsafe_protocols",
    rust: "rmpv_stream.stream_lavf.get_unsafe_protocols",
    callees: &[SAFE],
    ..KNOWN
};
const COLLECT: Case = Case {
    c_text: STREAM_C,
    c: "Stream.Stream.Stream_c.stream_get_proto_list",
    rust: "rmpv_stream.stream.stream_get_proto_list",
    passed: &[("safe_only", Passed::Scalar)],
    callees: &[SAFE, UNSAFE],
    statics: &[],
    texts: &[],
};
const FIND: Case = Case {
    c: "Stream.Stream.Stream_c.stream_has_proto",
    rust: "rmpv_stream.stream.stream_has_proto",
    passed: &[("proto", Passed::CStr)],
    ..COLLECT
};

const SHOW: Case = Case {
    c: "Stream.Stream.Stream_c.stream_print_proto_list",
    rust: "rmpv_stream.stream.stream_print_proto_list",
    passed: &[("log", Passed::Dropped)],
    callees: &[(
        "stream_get_proto_list",
        "(safe_only : Bool) (h_parents : Equiv.ParentsIn m)",
        "Equiv.NewNames 20 m m' r y.1.val",
    )],
    texts: &[
        "Stream.Statics.str_0",
        "Stream.Statics.str_1",
        "Stream.Statics.str_2",
    ],
    ..COLLECT
};

/// What both walks over the table of backends are called with, with the
/// functions of the port before its row's.
fn walk(port: &str, add: &str) -> String {
    let kind = "rmpv_stream.backend.GetProtocolsFn";
    let c = "Stream.Stream_lavf_c";
    format!(
        "calls [h_get_safe_protocols, h_get_unsafe_protocols, contract_protocols] static \
         Stream.Statics.g_Stream_Stream_c_stream_list size 14 at 32 24 kinds (fun f g => \
         (g = {kind}.Null ∧ f = Achates.Ptr.null) \
         ∨ (g = {kind}.LavfGetSafeProtocols ∧ f = Achates.Ptr.fn \"{c}.get_safe_protocols\") \
         ∨ (g = {kind}.LavfGetUnsafeProtocols ∧ f = Achates.Ptr.fn \"{c}.get_unsafe_protocols\")) \
         infos rmpv_stream.backend.stream_list row rmpv_stream.backend.stream_info \
         port rmpv_stream.stream.{port} loop rmpv_stream.stream.{port}_loop \
         add rmpv_stream.stream.{add} each rmpv_stream.stream.{add}_loop \
         info rmpv_stream.backend.info_protocols has rmpv_stream.backend.has_get_protocols \
         run rmpv_stream.backend.call_get_protocols clone rmpv_stream.backend.clone_protocols \
         copy rmpv_stream.backend.clone_protocols_loop"
    )
}

#[test]
fn the_list_templates_take_the_functions_they_were_written_for() {
    let lavf = "rmpv_stream.stream_lavf";
    let clib = "rmpv_stream.rmpv_misc.clib";
    let cases = [
        (
            &KNOWN,
            format!(
                "sim_known_names calls [contract_protocols] table {lavf}.safe_protos static \
                 Stream.Statics.g_Stream_Stream_lavf_c_safe_protos port {lavf}.get_safe_protocols \
                 loop {lavf}.get_safe_protocols_loop0 again {lavf}.get_safe_protocols_loop1 \
                 add {lavf}.append_safe rows {lavf}.append_safe_loop0 \
                 names {lavf}.append_safe_loop0_loop0 compare {clib}.strcmp"
            ),
        ),
        (
            &OTHER,
            format!(
                "sim_other_names calls [h_get_safe_protocols, contract_protocols] \
                 port {lavf}.get_unsafe_protocols loop {lavf}.get_unsafe_protocols_loop \
                 has {lavf}.in_list search {lavf}.in_list_loop own {lavf}.is_builtin \
                 compare {clib}.strcmp"
            ),
        ),
        (
            &COLLECT,
            format!(
                "sim_table_names {} byte {clib}.cstr_at origin 44 unless safe_only \
                 flag rmpv_stream.stream_h.STREAM_ORIGIN_UNSAFE bit 16 16#i32",
                walk("stream_get_proto_list", "proto_list_append")
            ),
        ),
        (
            &FIND,
            format!(
                "sim_table_find {} compare {clib}.strcmp text s_proto given h_proto",
                walk("stream_has_proto", "has_proto_in")
            ),
        ),
        (
            &SHOW,
            "sim_shown_names calls [h_stream_get_proto_list] log contract_mp_msg \
             texts h_str_0 h_str_1 h_str_2 port rmpv_stream.stream.stream_print_proto_list \
             walk rmpv_stream.stream.print_protos loop rmpv_stream.stream.print_protos_loop"
                .to_owned(),
        ),
    ];
    for (case, end) in cases {
        let s = of(case);
        assert!(s.ends_with(&end), "{s}");
    }
}

#[test]
fn a_walk_of_a_table_that_does_something_else_is_no_template_s() {
    let cases = [
        // The names of a row's own list freed with the others.
        (
            &FIND,
            "Talloc.ta_free get_protocols_4",
            "Mem.load Ptr protocols_5",
        ),
        // A name found where the strings differ.
        (&FIND, "if (t18 == (0 : I32))", "if (t18 != (0 : I32))"),
        (&COLLECT, "SInt.shl (4 : I32)", "SInt.add (4 : I32)"),
        (&KNOWN, "Ext.mp_get_lavf_demuxers.call", "Ext.mp_msg.call"),
        // The list kept.
        (&SHOW, "Talloc.ta_free list_2", "Mem.load Ptr list_2"),
    ];
    for (case, from, to) in cases {
        assert_eq!(edited(case, with(from, to), str::to_owned), None, "{from}");
    }
}

#[test]
fn a_port_that_calls_another_function_for_a_pointer_is_no_template_s() {
    let from = "stream_lavf.get_unsafe_protocols hostHostInst h\n    ok (some v, h1)";
    let to = "stream_lavf.get_safe_protocols hostHostInst h\n    ok (some v, h1)";
    assert_eq!(edited(&FIND, str::to_owned, with(from, to)), None);
}
