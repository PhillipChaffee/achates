//! Tests of the template of a function that asks with a larger and larger
//! buffer.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;
use crate::equiv::lean;
use crate::equiv::shape::Passed;

/// The C side, as emitted.
const GETCWD: &str = "  let pwd_st_2 ← Mem.alloca 144 8
  let dot_st_3 ← Mem.alloca 144 8
  let result : Ptr ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let t1 : Ptr ← Ext.getenv.call Statics.str_139
    let mut e_wd_1 : Ptr := t1
    Mem.undefine pwd_st_2 144
    Mem.undefine dot_st_3 144
    let mut t4 : Bool := false
    if (e_wd_1 != Ptr.null) then
      let t2 : Agg ← Misc.Bstr_h.bstr0 fuel e_wd_1
      let t3 : Bool ← Misc.Path_utils_c.mp_path_is_absolute fuel t2
      t4 := ((SInt.ofBool 32 t3) != 0)
    let mut t6 : Bool := false
    if t4 then
      let t5 : I32 ← Ext.stat.call e_wd_1 pwd_st_2
      t6 := (t5 == (0 : I32))
    let mut t8 : Bool := false
    if t6 then
      let t7 : I32 ← Ext.stat.call Statics.str_136 dot_st_3
      t8 := (t7 == (0 : I32))
    let mut t11 : Bool := false
    if t8 then
      let t9 : U64 ← Mem.load U64 pwd_st_2
      let t10 : U64 ← Mem.load U64 dot_st_3
      t11 := (t9 == t10)
    let mut t16 : Bool := false
    if t11 then
      let t12 : Ptr ← Ptr.add pwd_st_2 1 8
      let t13 : U64 ← Mem.load U64 t12
      let t14 : Ptr ← Ptr.add dot_st_3 1 8
      let t15 : U64 ← Mem.load U64 t14
      t16 := (t13 == t15)
    if t16 then
      let t17 : Ptr ← Talloc.ta_xstrdup talloc_ctx_v e_wd_1
      return t17
    let t18 : U64 ← Talloc.ta_calc_array_size (1 : U64) (SInt.toU 64 (20 : I32))
    let t19 : Ptr ← Talloc.ta_alloc_size talloc_ctx_v t18
    let t20 : Ptr ← Talloc.ta_dbg_set_loc t19 Statics.str_140
    let t21 : Ptr ← Ta.Ta_h.ta_oom_p fuel t20
    let mut wd_4 : Ptr := t21
    for _ in Fuel.mk fuel do
      let t22 : U64 ← Talloc.ta_get_size wd_4
      let t23 : Ptr ← Ext.getcwd.call wd_4 t22
      let t24 : Bool ← Ptr.isNull t23
      if !t24 then break
      let t25 : Ptr ← Ext.«__errno_location».call
      let t26 : I32 ← Mem.load I32 t25
      if (t26 != (34 : I32)) then
        Talloc.ta_free wd_4
        return Ptr.null
      let t27 : U64 ← Talloc.ta_get_size wd_4
      let t28 : U64 ← Talloc.ta_calc_array_size (1 : U64) (t27 * (SInt.toU 64 (2 : I32)))
      let t29 : Ptr ← Talloc.ta_xrealloc_size talloc_ctx_v wd_4 t28
      let t30 : Ptr ← Talloc.ta_dbg_set_loc t29 Statics.str_141
      wd_4 := t30
    return wd_4
    : M Ptr)
  Mem.popFrame [pwd_st_2, dot_st_3]
  pure result
";

/// The port, as Aeneas writes it: its loop functions, its comparison and
/// the function, in the namespace `R`.
const PORT_TEXT: &str = "namespace R

def path_utils.ERANGE : Std.I32 := 34#i32

def path_utils.DOT : Array Std.U8 1#usize := Array.make 1#usize [ 46#u8 ]

def bstr.bstrdup0 (s : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len s
  clib.strndup s i

def path_utils.mp_path_is_absolute (path : Slice Std.U8) : Result Bool := do
  ok true

def path_utils.same_file_as_dot (inst : host.Host H) (h : H) (path : Slice Std.U8) : \
    Result (Bool × H) := do
  let ((ok1, _, dev, ino), h1) ← inst.stat h path
  if ok1
  then
    let s ← lift (Array.to_slice path_utils.DOT)
    let ((dot_ok, _, dot_dev, dot_ino), h2) ← inst.stat h1 s
    if dot_ok
    then if dev = dot_dev
         then ok (ino = dot_ino, h2)
         else ok (false, h2)
    else ok (false, h2)
  else ok (false, h1)

LOOPS
def path_utils.mp_getcwd (inst : host.Host H) (h : H) : Result (Option V × H) := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 80#u8, 87#u8, 68#u8 ]))
  let (o, h1) ← inst.getenv h s
  match o with
  | none =>
    let (wd, h2) ← inst.getcwd h1 20#usize
    path_utils.mp_getcwd_loop0 inst h2 20#usize wd false
  | some e_wd =>
    let s1 := alloc.vec.Vec.deref e_wd
    let e_wd1 ← bstr.bstrdup0 s1
    let s2 := alloc.vec.Vec.deref e_wd1
    let b ← path_utils.mp_path_is_absolute s2
    if b
    then
      let s3 := alloc.vec.Vec.deref e_wd1
      let (b1, h2) ← path_utils.same_file_as_dot inst h1 s3
      if b1
      then ok (some e_wd1, h2)
      else
        let (wd, h3) ← inst.getcwd h2 20#usize
        path_utils.mp_getcwd_loop1 inst h3 20#usize wd false
    else
      let (wd, h2) ← inst.getcwd h1 20#usize
      path_utils.mp_getcwd_loop2 inst h2 20#usize wd false

end R
";

/// One of its loop functions, `K` its number.
const LOOP: &str = "def path_utils.mp_getcwd_loopK (inst : host.Host H) (h : H) \
    (size : Std.Usize) (wd : Option V) (failed : Bool) : Result ((Option V) × H) := do
  let b := core.option.Option.is_none wd
  if b
  then
    if failed
    then ok (wd, h)
    else
      let (i, h1) ← inst.errno h
      if i = path_utils.ERANGE
      then
        let size1 ← size * 2#usize
        let (wd1, h2) ← inst.getcwd h1 size1
        path_utils.mp_getcwd_loopK inst h2 size1 wd1 failed
      else path_utils.mp_getcwd_loopK inst h1 size wd true
  else ok (wd, h)
partial_fixpoint
";

/// The statement's binders that the script uses.
const TEXT: &str = "theorem mp_getcwd (H : Type) (inst : R.host.Host H) (h : H) (m : Achates.Mem) \
    (h_statics : Equiv.StaticsReady M.Statics.init m) (talloc_ctx : Achates.Ptr) \
    (h_talloc_ctx : Equiv.TallocParent m talloc_ctx) (h_parents : Equiv.ParentsIn m) \
    (p_errno : Achates.Ptr) (h_errno : Equiv.Host.Writable m p_errno 4 4) \
    (h_errno_static : Equiv.NotStatic M.Statics.init p_errno) \
    (h_errno_cwd : Equiv.Host.CwdFits inst.errno inst.getcwd Equiv.allocBound) \
    (h_getenv_small : Equiv.Host.EnvFits inst.getenv Equiv.allocBound) :\n";

fn port_text() -> String {
    let loops: String = ["0", "1", "2"]
        .map(|k| LOOP.replace('K', k) + "\n")
        .concat();
    PORT_TEXT.replace("LOOPS", &loops)
}

fn callee(name: &str, args: &str) -> Summary {
    Summary::of(
        name,
        &format!(
            "theorem {name} {args} :\n    Equiv.Equal (fun r m' y => True) (fun fuel => M.f fuel) m \
             (R.f) := by\n  TACTIC\n"
        ),
        "equiv_tier1 [M.f]".to_owned(),
        vec!["M.f".to_owned()],
        "R.f",
    )
    .expect("a summary")
}

fn script(c: &str, port: &str, text: &str, contracts: &[&str]) -> Result<String, String> {
    let holes = matched(c, C).ok_or("the C side does not match")?;
    let define = |n: &str| (n.to_owned(), def(n));
    let c_defs: BTreeMap<String, Def> = [
        "M.Misc.Bstr_h.bstr0",
        "M.Misc.Path_utils_c.mp_path_is_absolute",
        "M.Ta.Ta_h.ta_oom_p",
    ]
    .map(define)
    .into();
    let linked = Linked {
        host: contracts
            .iter()
            .map(|d| {
                let short = d.rsplit('.').next().unwrap_or_default();
                (format!("contract_{short}"), (*d).to_owned())
            })
            .collect(),
        ..Linked::default()
    };
    let st = Statement {
        shape: String::new(),
        text: text.to_owned(),
        preconditions: Vec::new(),
        bstr_arg: false,
        cstr_arg: false,
        byte_arg: false,
        relations: Vec::new(),
        passed: vec![("talloc_ctx".to_owned(), Passed::Parent)],
        result_struct: None,
        back: Vec::new(),
    };
    Shape {
        c: &holes,
        rust: "R.path_utils.mp_getcwd",
        c_defs: &c_defs,
        r_defs: &lean::parse(port)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect(),
        summaries: &[
            callee("bstr0", "(m : Achates.Mem) (s : Achates.Ptr)"),
            callee(
                "mp_path_is_absolute",
                "(m : Achates.Mem) (h_statics : Equiv.StaticsReady M.Statics.init m)",
            ),
        ],
        literals: &[
            ("M.Statics.str_136".to_owned(), b".".to_vec()),
            ("M.Statics.str_139".to_owned(), b"PWD".to_vec()),
            ("M.Statics.str_140".to_owned(), b"path_utils.c:182".to_vec()),
            ("M.Statics.str_141".to_owned(), b"path_utils.c:189".to_vec()),
        ],
    }
    .script(&st, &linked)
}

fn def(name: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: Vec::new(),
        ret: "M Ptr".to_owned(),
        body: String::new(),
        axiom: false,
        text: String::new(),
    }
}

#[test]
fn the_function_is_the_template_at_its_own_callees() {
    let got = script(GETCWD, &port_text(), TEXT, &CONTRACTS).unwrap();
    let (haves, rule) = got.split_once("\nexact (").unwrap();
    for part in [
        "have h_bstr0 (m : Achates.Mem) (s : Achates.Ptr) : ",
        "have h_mp_path_is_absolute (m : Achates.Mem) ",
        // The bytes of each literal, from the static objects of any memory.
        "have h_name (m : Achates.Mem) (h_statics : Equiv.StaticsReady M.Statics.init m) : \
         Equiv.IsCStr m M.Statics.str_139 (Aeneas.Std.Array.to_slice \
         (Aeneas.Std.Array.make 3#usize [ 80#u8, 87#u8, 68#u8 ])) := by\n",
        "Equiv.Region m M.Statics.str_139 (([80#u8, 87#u8, 68#u8] : List Aeneas.Std.U8) ++ [⟨0⟩])",
        "regrow_literal h_bytes [R.path_utils.DOT]\nhave h_dot_0 : ",
        // Each of the port's loop functions.
        "have h_loop2 : ∀ h size wd failed, R.path_utils.mp_getcwd_loop2 inst h size wd failed =",
        "regrow_eq R.path_utils.mp_getcwd_loop1.eq_def, R.path_utils.ERANGE",
    ] {
        assert!(haves.contains(part), "{part}\nin\n{haves}");
    }
    for part in [
        "Equiv.Regrow.equal_envOrCwd (nm := M.Statics.str_139) (dot := M.Statics.str_136)",
        "(loc1 := M.Statics.str_140) (loc2 := M.Statics.str_141)",
        "(toBstr := M.Misc.Bstr_h.bstr0) (isAbs := M.Misc.Path_utils_c.mp_path_is_absolute)",
        "(oom := M.Ta.Ta_h.ta_oom_p) (gabs := R.path_utils.mp_path_is_absolute)",
        "(loop2 := R.path_utils.mp_getcwd_loop2 inst)",
        "h_statics h_talloc_ctx h_parents h_errno h_errno_static h_errno_cwd h_getenv_small",
        "contract_errnoLocation contract_getcwd contract_getenv contract_stat",
    ] {
        assert!(rule.contains(part), "{part}\nin\n{rule}");
    }
}

#[test]
fn another_shape_is_no_match() {
    for (from, to) in [
        // Another error, another growth, a string kept instead of copied.
        ("(34 : I32)", "(22 : I32)"),
        ("(2 : I32)", "(3 : I32)"),
        ("← Talloc.ta_xstrdup talloc_ctx_v e_wd_1", "← pure e_wd_1"),
        ("Ptr.add dot_st_3 1 8", "Ptr.add pwd_st_2 1 8"),
    ] {
        assert!(matched(&GETCWD.replace(from, to), C).is_none(), "{from}");
    }
    let port = port_text();
    for (from, to) in [
        ("size * 2#usize", "size * 3#usize"),
        ("if dev = dot_dev", "if dev = ino"),
        ("then ok (some e_wd1, h2)", "then ok (some e_wd, h2)"),
        ("inst h1 size wd true", "inst h1 size wd false"),
        (
            "path_utils.mp_getcwd_loop1 inst h2",
            "path_utils.mp_getcwd_loop0 inst h2",
        ),
        (
            "let s ← lift (Array.to_slice (Array.make",
            "let s ← lift (Array.to_slice (other",
        ),
    ] {
        let changed = port.replace(from, to);
        assert_ne!(changed, port, "{from}");
        let why = script(GETCWD, &changed, TEXT, &CONTRACTS).unwrap_err();
        assert!(
            why.contains("is not what the template takes there"),
            "{from}: {why}"
        );
    }
}

#[test]
fn the_statement_has_what_the_theorem_takes() {
    let port = port_text();
    let without = TEXT.replace("(h_getenv_small : ", "(h_other : ");
    let why = script(GETCWD, &port, &without, &CONTRACTS).unwrap_err();
    assert_eq!(why, "the statement has no hypothesis `h_getenv_small`");
    let why = script(GETCWD, &port, TEXT, &CONTRACTS[..3]).unwrap_err();
    assert_eq!(
        why,
        "the statement has no contract `Equiv.Host.WithErrno.stat`"
    );
}
