//! The template for the two functions that read a value of a tagged tree
//! off a text (mpv's `json_parse` and `read_sub`, `misc/json.c`), a value
//! and a list of values. They call each other, so each one's theorem is
//! proved with the other's, at every depth: the steps of the two
//! (`Equiv/SimReadValue.lean`, `Equiv/SimReadSub.lean`) and the induction
//! (`Equiv.Read.ValueSpec.all`) go before it.
//!
//! The reader of a value calls `strtoll` and `strtod` with `errno` 0 and
//! reads `errno` after each. The port's models of the two return whether
//! the number was out of range, and the contracts
//! (`Equiv/NumberErrno.lean`) relate that to `errno`'s word.

use super::prove::STEP_BUDGET;
use super::tree::Tree;
use super::tree_read::{ERRNO, Names, STRING, VALUE, made};

/// The library modules of the two steps, and their files.
pub(crate) const MODULES: [(&str, &str); 4] = [
    ("Equiv.NumberErrno", "Equiv/NumberErrno.lean"),
    ("Equiv.ReadValue", "Equiv/ReadValue.lean"),
    ("Equiv.SimReadSub", "Equiv/SimReadSub.lean"),
    ("Equiv.SimReadValue", "Equiv/SimReadValue.lean"),
];

/// The steps of the reader of a list: its first byte, the two arrays'
/// growth, the key of a map's entry, the value, and the node's end.
pub(crate) const LIST: &str = "call | call Mem.alloca do let let let let call let let if call set!= let if return let \
    Talloc.ta_zalloc_size Talloc.ta_dbg_set_loc call let loop break-if!= call call if break \
    Mem.load let if> call set if return call call if break if Mem.undefine call let if< call \
    set< if return call call let if call set if return call loop once Mem.load let Ptr.add \
    Mem.load Talloc.ta_get_size UInt.div if≥ loop once Ptr.add Ptr.add Mem.load \
    Talloc.ta_calc_prealloc_elems Talloc.ta_calc_array_size Talloc.ta_xrealloc_size \
    Talloc.ta_dbg_set_loc Mem.store break-if!= break-if!= Ptr.add Mem.load Mem.load Ptr.add \
    Mem.load Mem.store loop once Mem.load let Ptr.add Mem.load Talloc.ta_get_size UInt.div if≥ \
    loop once Ptr.add Ptr.add Mem.load Talloc.ta_calc_prealloc_elems Talloc.ta_calc_array_size \
    Talloc.ta_xrealloc_size Talloc.ta_dbg_set_loc Mem.store break-if!= break-if!= Ptr.add \
    Mem.load Mem.load Ptr.add call if< return Mem.load SInt.add Mem.store Ptr.add let \
    Mem.store Mem.store return Mem.popFrame pure call";

/// The steps of the reader of a value: the three words, the string, the
/// list, and the two numbers.
pub(crate) const ONE: &str = "call | call Mem.alloca Mem.alloca do let let let let SInt.sub set if< return call Mem.load \
    Mem.load let if!= return let if== Mem.load Libc.strncmp set== if Mem.load Ptr.add \
    Mem.store Ptr.add let Mem.store return else let if== Mem.load Libc.strncmp set== if \
    Mem.load Ptr.add Mem.store Ptr.add let Mem.store let Mem.store return else let if== \
    Mem.load Libc.strncmp set== if Mem.load Ptr.add Mem.store Ptr.add let Mem.store let \
    Mem.store return else if== call return else if== call return else if== Mem.load Mem.store \
    Mem.load Mem.store Ext.«__errno_location».call let Mem.store Mem.load Ext.strtoll.call let \
    Ext.«__errno_location».call Mem.load if!= Mem.load Mem.store Ext.«__errno_location».call \
    let Mem.store Mem.load Ext.strtod.call let Ext.«__errno_location».call Mem.load if!= \
    Mem.load Mem.store Mem.load Mem.load Ptr.ge if Mem.load Mem.store Ptr.add let Mem.store \
    let Mem.store return Mem.load Mem.load Ptr.gt if!= Mem.load Mem.store Ptr.add let \
    Mem.store Mem.store return return return Mem.popFrame pure call";

/// A function on both sides, by full name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Two {
    pub(crate) c: String,
    pub(crate) rust: String,
}

/// What the scripts name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Values {
    /// The readers of a value and of a list, and whether the theorem is
    /// the list's.
    pub(crate) value: Two,
    pub(crate) list: Two,
    pub(crate) of_list: bool,
    /// The readers of a name and of a string.
    pub(crate) name: Two,
    pub(crate) string: Two,
    /// The functions that take a byte and that step over spaces.
    pub(crate) eat: String,
    pub(crate) space: String,
    /// The C function that stops where an allocation gave NULL.
    pub(crate) oom: String,
    /// The places the keys' and the values' arrays are allocated at.
    pub(crate) places: [String; 2],
    /// The theorems of the literals `null`, `true` and `false`.
    pub(crate) words: [String; 3],
    /// The instance binders of the C side, in brackets, and its library's
    /// root and the port's.
    pub(crate) classes: String,
    pub(crate) c_root: String,
    pub(crate) r_root: String,
    /// The initialiser of the C side's static objects, and the port's
    /// function that reads escapes.
    pub(crate) init: String,
    pub(crate) escapes: String,
}

fn short(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// The contracts of `errno`'s address, `strtoll` and `strtod`, about the
/// word at `e`.
fn contracts(c: &str, r: &str, e: &str) -> [String; 3] {
    let location = format!("{c}.Ext.«__errno_location».call");
    let number = |related: &str, of: &str, call: &str, port: &str| {
        format!(
            "Equiv.Contract.numberErrno ({related}) {r}.clib.{of}.consumed {r}.clib.{of}.erange \
             {e} (fun p ep => {c}.Ext.{call}) {location} {port}"
        )
    };
    [
        format!("Equiv.Contract.errnoWord {e} {location}"),
        number(
            "fun a y => y.value = ⟨a.bv⟩",
            "Strtoll",
            "strtoll.call p ep (0 : Achates.I32)",
            &format!("(fun s => {r}.clib.strtoll s 0#i32)"),
        ),
        number(
            "fun a y => a = Float.ofBits (UInt64.ofNat y.bits.val)",
            "Strtod",
            "strtod.call p ep",
            &format!("{r}.cfloat.strtod"),
        ),
    ]
}

/// The binders of the three contracts, after those of the reader of a
/// string (`strtoll`'s class among them).
pub(crate) fn binders(c: &str, r: &str) -> String {
    let [errno, int, float] = contracts(c, r, ERRNO);
    format!(
        "[{c}.Ext.«__errno_location»] (contract_errno : {errno}) \
         (contract_strtoll_errno : {int}) \
         [{c}.Ext.strtod] (contract_strtod_errno : {float})"
    )
}

/// The three contracts in words.
pub(crate) fn words() -> [String; 3] {
    let number = |f: &str, call: &str, port: &str| {
        format!(
            "`contract_{f}_errno` (libc's `{f}`, and `errno` after it): on a C string and 8 \
             writable bytes at `endptr`, with `errno` 0, `{call}` returns the number that the \
             port's `{port}` returns, leaves at `endptr` the string's pointer moved by the bytes \
             the number took and `errno` 0 exactly where the port says that the number is in \
             range, and writes nothing else; `errno`'s word is read by a call of \
             `__errno_location`, and has its value from then on"
        )
    };
    [
        "`contract_errno` (libc's `__errno_location`): returns the same address every time, and \
         writes nothing but the word at it"
            .to_owned(),
        number("strtoll", "strtoll (p, endptr, 0)", "clib::strtoll"),
        number("strtod", "strtod (p, endptr)", "cfloat::strtod"),
    ]
}

/// The steps before the theorem `@T@`.
const STEPS: &str = "\
/-- More fuel in the functions that the readers call. -/
theorem @T@.more@CLASSES@ :
    (∀ n a b c, Equiv.FuelLe (@CNAME@ n a b c) (@CNAME@ (n + 1) a b c)) ∧
    (∀ n a b c, Equiv.FuelLe (@CSTR@ n a b c) (@CSTR@ (n + 1) a b c)) ∧
    (∀ n a, Equiv.FuelLe (@CWS@ n a) (@CWS@ (n + 1) a)) ∧
    ∀ n a b, Equiv.FuelLe (@CEAT@ n a b) (@CEAT@ (n + 1) a b) :=
  ⟨fun n a b c => (by sim_fuel_mono : Equiv.FuelMono fun f => @CNAME@ f a b c) n,
    fun n a b c => (by sim_fuel_mono : Equiv.FuelMono fun f => @CSTR@ f a b c) n,
    fun n a => (by sim_fuel_mono : Equiv.FuelMono fun f => @CWS@ f a) n,
    fun n a b => (by sim_fuel_mono : Equiv.FuelMono fun f => @CEAT@ f a b) n⟩

EQUIV_STEP_BUDGET
/-- More fuel in the two readers. -/
theorem @T@.mono@CLASSES@ :
    (∀ a b c d, Equiv.FuelMono fun f => @CVALUE@ f a b c d) ∧
      ∀ a b c d, Equiv.FuelMono fun f => @CLIST@ f a b c d := by
  obtain ⟨h_name, h_str, h_ws, h_eat⟩ := @T@.more
  read_fuel_mono @CVALUE@ @CLIST@ by h_name h_str h_ws h_eat

EQUIV_STEP_BUDGET
/-- The step of the reader of a list. -/
theorem @T@.list@CLASSES@ (e : Achates.Ptr) (Esc : Nat → Prop) (d : Achates.I32)
    (hparse : Equiv.Read.ValueSpec @INIT@ e Esc
      @ANY@ @CVALUE@ @RVALUE@ d)
    (hid : Equiv.Read.KeySpec @INIT@ (fun _ => True)
      @STRING@ @CNAME@ @RNAME@)
    (hstr : Equiv.Read.KeySpec @INIT@ Esc
      @STRING@ @CSTR@ @RSTR@) :
    Equiv.Read.ValueSpec @INIT@ e Esc
      @ANY@ @CLIST@ @RLIST@ d := by
@HAVEEAT@@HAVEWS@  have eat := h_@EAT@
  have ws := h_@WS@
  have hmono := @T@.mono.1
  have hmid : ∀ a b c, Equiv.FuelMono fun f => @CNAME@ f a b c := fun a b c n => @T@.more.1 n a b c
  have hmstr : ∀ a b c, Equiv.FuelMono fun f => @CSTR@ f a b c := fun a b c n => @T@.more.2.1 n a b c
  sim_read_list @CLIST@ @RLIST@ @REL@ @INIT@ @OOM@ @KEYS@ @VALUES@

EQUIV_STEP_BUDGET
/-- The step of the reader of a value. -/
theorem @T@.value@CLASSES@ (e : Achates.Ptr) (Esc : Nat → Prop) (d : Achates.I32)
    (hloc : @LOC@)
    (hint : @INT@)
    (hflt : @FLT@)
    (hsub : ∀ d' : Achates.I32, 0 ≤ d'.toInt → d'.toInt = d.toInt - 1 →
      Equiv.Read.ValueSpec @INIT@ e Esc
        @ANY@ @CLIST@ @RLIST@ d')
    (hstr : Equiv.Read.KeySpec @INIT@ Esc
      @STRING@ @CSTR@ @RSTR@) :
    Equiv.Read.ValueSpec @INIT@ e Esc
      @ANY@ @CVALUE@ @RVALUE@ d := by
@HAVEWS@  have ws := h_@WS@
  have hmono := @T@.mono.2
  have hmstr : ∀ a b c, Equiv.FuelMono fun f => @CSTR@ f a b c := fun a b c n => @T@.more.2.1 n a b c
  sim_read_value @CVALUE@ @RVALUE@ @CLIST@ @RLIST@ @REL@ @INIT@ @NULL@ @TRUE@ @FALSE@
";

/// The theorem's own script.
const SCRIPT: &str = "\
have hid : Equiv.Read.KeySpec @INIT@ (fun _ => True)
    @STRING@ @CNAME@ @RNAME@ := by
  intro m ctx dst src v b o s pos hr _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hr
  apply h_@NAME@ <;> assumption
have hstr : Equiv.Read.KeySpec @INIT@ @ESC@
    @STRING@ @CSTR@ @RSTR@ := by
  intro m ctx dst src v b o s pos hr hesc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hr
  apply h_@STR@ <;> first | assumption | infer_instance
have h_@S@_room := Equiv.Read.escapeRoom h_@S@_small
exact (Equiv.Read.ValueSpec.all (fun d h => @T@.list _ _ d h hid hstr) (fun d h =>
  @T@.value _ _ d contract_errno contract_strtoll_errno contract_strtod_errno h hstr)).@HALF@
  @D@ m @P@ @N@ @S@ v_@N@ b_@S@ o_@S@ s_@S@ pos_@S@
  ⟨h_statics, h_@P@, h_@N@, h_@N@_heap, h_@S@_slot, h_@S@_heap, h_@S@, h_@S@_text, h_@S@_text_heap,
    h_@S@_str, h_@S@_pos, h_@S@_small, h_@S@_apart, h_@N@_@S@, h_@N@_text⟩
  ⟨h_p_errno, h_p_errno_heap, h_p_errno_@N@, h_p_errno_@S@, h_p_errno_text⟩ h_@S@_room
";

/// The placeholders of [`STEPS`] and [`SCRIPT`], for the theorem `thm`.
fn pairs(thm: &str, tree: &Tree, n: &Names, v: &Values) -> Vec<(&'static str, String)> {
    let [errno, int, float] = contracts(&v.c_root, &v.r_root, "e");
    let half = if v.of_list { "2" } else { "1" };
    let [keys, values] = v.places.clone();
    let [null, yes, no] = v.words.clone();
    vec![
        ("@T@", thm.to_owned()),
        ("@CLASSES@", format!(" {}", v.classes)),
        ("@CVALUE@", v.value.c.clone()),
        ("@RVALUE@", v.value.rust.clone()),
        ("@CLIST@", v.list.c.clone()),
        ("@RLIST@", v.list.rust.clone()),
        ("@CNAME@", v.name.c.clone()),
        ("@RNAME@", v.name.rust.clone()),
        ("@CSTR@", v.string.c.clone()),
        ("@RSTR@", v.string.rust.clone()),
        ("@NAME@", short(&v.name.c).to_owned()),
        ("@STR@", short(&v.string.c).to_owned()),
        ("@CWS@", v.space.clone()),
        ("@CEAT@", v.eat.clone()),
        ("@WS@", short(&v.space).to_owned()),
        ("@EAT@", short(&v.eat).to_owned()),
        ("@OOM@", v.oom.clone()),
        ("@KEYS@", keys),
        ("@VALUES@", values),
        ("@NULL@", null),
        ("@TRUE@", yes),
        ("@FALSE@", no),
        ("@INIT@", v.init.clone()),
        ("@ESC@", format!("(Equiv.Read.EscapeRoom {})", v.escapes)),
        ("@REL@", format!("{}.{}", n.ns, tree.rel())),
        ("@ANY@", format!("({})", made(tree, &n.ns, VALUE))),
        ("@STRING@", format!("({})", made(tree, &n.ns, STRING))),
        ("@LOC@", errno),
        ("@INT@", int),
        ("@FLT@", float),
        ("@HALF@", half.to_owned()),
        ("@P@", n.parent.clone()),
        ("@N@", n.dst.clone()),
        ("@S@", n.src.clone()),
    ]
}

fn fill(text: &str, pairs: &[(&'static str, String)]) -> String {
    pairs
        .iter()
        .fold(text.to_owned(), |t, (k, v)| t.replace(k, v))
}

/// The steps that go before the theorem `thm`: `eat` and `space` are the
/// theorems of the two that move the cursor, as `have`s of a script.
pub(crate) fn aux(
    thm: &str,
    tree: &Tree,
    n: &Names,
    v: &Values,
    (eat, space): (&str, &str),
) -> String {
    let under = |have: &str| {
        have.lines()
            .flat_map(|l| ["  ", l, "\n"])
            .collect::<String>()
    };
    let mut p = vec![("@HAVEEAT@", under(eat)), ("@HAVEWS@", under(space))];
    p.extend(pairs(thm, tree, n, v));
    format!("{STEP_BUDGET}{}", fill(STEPS, &p))
}

/// The script of the theorem `thm`, whose last C parameter is `depth`, with
/// the theorems of the readers of a name and of a string, `haves`, before
/// it.
pub(crate) fn script(
    thm: &str,
    tree: &Tree,
    n: &Names,
    v: &Values,
    depth: &str,
    haves: &str,
) -> String {
    let mut p = vec![("@D@", depth.to_owned())];
    p.extend(pairs(thm, tree, n, v));
    format!("{haves}{}", fill(SCRIPT, &p))
}

#[cfg(test)]
#[path = "tree_read_value_tests.rs"]
mod tests;
