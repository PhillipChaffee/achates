import Equiv.CookieText
import Equiv.LavfPort
import Equiv.SimDict

/-!
# The port of `mp_setup_av_network_options`, a step at a time

`stage0` to `stage10` are the port from each of its steps on, from the state
it has there: the outside world and the dictionary. The lemmas say what one
step does where C takes one way or the other.
-/

namespace Equiv.NetPort
open Achates hiding U8 I32 U64
open Aeneas.Std (Slice U8 I32 U64 Usize UScalar IScalar Result alloc.vec.Vec)
open rmpv_stream.av_common rmpv_stream.stream_lavf

abbrev Text := alloc.vec.Vec U8
abbrev Opts := rmpv_stream.network.MpNetworkOpts

/-! ## The literals -/

def kAgent : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 10#usize [117#u8, 115#u8, 101#u8, 114#u8, 95#u8, 97#u8, 103#u8, 101#u8, 110#u8, 116#u8])

def kCookies : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 7#usize [99#u8, 111#u8, 111#u8, 107#u8, 105#u8, 101#u8, 115#u8])

def kVerify : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 10#usize [116#u8, 108#u8, 115#u8, 95#u8, 118#u8, 101#u8, 114#u8, 105#u8, 102#u8, 121#u8])

def kOne : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [49#u8])

def kZero : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [48#u8])

def kCa : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 7#usize [99#u8, 97#u8, 95#u8, 102#u8, 105#u8, 108#u8, 101#u8])

def kCert : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 9#usize [99#u8, 101#u8, 114#u8, 116#u8, 95#u8, 102#u8, 105#u8, 108#u8, 101#u8])

def kKey : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 8#usize [107#u8, 101#u8, 121#u8, 95#u8, 102#u8, 105#u8, 108#u8, 101#u8])

def kReferer : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 9#usize [82#u8, 101#u8, 102#u8, 101#u8, 114#u8, 101#u8, 114#u8, 58#u8, 32#u8])

def kEnd : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [13#u8, 10#u8])

def kHeaders : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 7#usize [104#u8, 101#u8, 97#u8, 100#u8, 101#u8, 114#u8, 115#u8])

def kIcy : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize [105#u8, 99#u8, 121#u8])

def kRtsp : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [114#u8, 116#u8, 115#u8, 112#u8])

def kBroken : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 47#usize [66#u8, 114#u8, 111#u8, 107#u8, 101#u8, 110#u8, 32#u8, 70#u8, 70#u8, 109#u8, 112#u8, 101#u8, 103#u8, 32#u8, 82#u8, 84#u8, 83#u8, 80#u8, 32#u8, 65#u8, 80#u8, 73#u8, 32#u8, 61#u8, 62#u8, 32#u8, 110#u8, 111#u8, 116#u8, 32#u8, 115#u8, 101#u8, 116#u8, 116#u8, 105#u8, 110#u8, 103#u8, 32#u8, 116#u8, 105#u8, 109#u8, 101#u8, 111#u8, 117#u8, 116#u8, 46#u8, 10#u8])

def kTimeout : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 7#usize [116#u8, 105#u8, 109#u8, 101#u8, 111#u8, 117#u8, 116#u8])

def kProxy : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 10#usize [104#u8, 116#u8, 116#u8, 112#u8, 95#u8, 112#u8, 114#u8, 111#u8, 120#u8, 121#u8])

def fReferer : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 13#usize [82#u8, 101#u8, 102#u8, 101#u8, 114#u8, 101#u8, 114#u8, 58#u8, 32#u8, 37#u8, 115#u8, 13#u8, 10#u8])

def fLld : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [37#u8, 108#u8, 108#u8, 100#u8])
def fLine : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [37#u8, 115#u8, 13#u8, 10#u8])

/-- None has a NUL. -/
theorem lit_nz {n : Usize} (l : List U8) (h : l.length = n.val) (hz : ∀ x ∈ l, x ≠ 0#u8) :
    NulFree (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make n l h)).val := by
  rw [Cookies.lit_val]
  exact hz

theorem kAgent_nz : NulFree kAgent.val := lit_nz _ _ (by decide)
theorem kCookies_nz : NulFree kCookies.val := lit_nz _ _ (by decide)
theorem kVerify_nz : NulFree kVerify.val := lit_nz _ _ (by decide)
theorem kOne_nz : NulFree kOne.val := lit_nz _ _ (by decide)
theorem kZero_nz : NulFree kZero.val := lit_nz _ _ (by decide)
theorem kCa_nz : NulFree kCa.val := lit_nz _ _ (by decide)
theorem kCert_nz : NulFree kCert.val := lit_nz _ _ (by decide)
theorem kKey_nz : NulFree kKey.val := lit_nz _ _ (by decide)
theorem kHeaders_nz : NulFree kHeaders.val := lit_nz _ _ (by decide)
theorem kIcy_nz : NulFree kIcy.val := lit_nz _ _ (by decide)
theorem kTimeout_nz : NulFree kTimeout.val := lit_nz _ _ (by decide)
theorem kProxy_nz : NulFree kProxy.val := lit_nz _ _ (by decide)

section
variable {H : Type} (inst : rmpv_stream.host.Host H) (g : rmpv_stream.global.MpvGlobal)
  (log : rmpv_stream.msg.MpLog) (fmt : Option (Slice U8)) (o : Opts)

/-! ## The stages -/

def stage10 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (inst.get_stream_lavf_avopts h g) fun y =>
    Aeneas.Std.bind (mp_set_avdict d (alloc.vec.Vec.deref y.1)) fun d => .ok (y.2, d)

def proxied (d : Dict) : Option Text → Result Dict
  | none => .ok d
  | some s => if (Loop.cat s.val 0 != 0#u8) = true then av_dict_set d kProxy s.slice else .ok d

def stage9 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (proxied d o.http_proxy) fun d => stage10 inst g h d

def stage8 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (setup_timeout inst h d fmt o log) fun x => stage9 inst g o x.1 x.2

def stage7 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (av_dict_set d kIcy kOne) fun d => stage8 inst g log fmt o h d

def stage6 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (setup_headers d o) fun d => stage7 inst g log fmt o h d

def stage5 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (setup_file inst h d kKey o.tls_key_file g) fun x => stage6 inst g log fmt o x.1 x.2

def stage4 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (setup_file inst h d kCert o.tls_cert_file g) fun x => stage5 inst g log fmt o x.1 x.2

def stage3 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (setup_file inst h d kCa o.tls_ca_file g) fun x => stage4 inst g log fmt o x.1 x.2

def stage2 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (av_dict_set d kVerify (if o.tls_verify = true then kOne else kZero)) fun d =>
    stage3 inst g log fmt o h d

def stage1 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (setup_cookies inst h d o g log) fun x => stage2 inst g log fmt o x.1 x.2

def agent (d : Dict) : Option Text → Result Dict
  | none => .ok d
  | some s => av_dict_set d kAgent s.slice

def stage0 (h : H) (d : Dict) : Result (H × Dict) :=
  Aeneas.Std.bind (agent d o.useragent) fun d => stage1 inst g log fmt o h d

theorem eq_stages (h : H) (d : Dict) : mp_setup_av_network_options inst h d fmt g log =
    Aeneas.Std.bind (inst.get_network_opts h g) fun y => stage0 inst g log fmt y.1 y.2 d := by
  rw [mp_setup_av_network_options.eq_def]
  refine LavfPort.step_congr _ fun ⟨o, h1⟩ => ?_
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := o
  cases o3 <;> cases o6 <;> cases o11 <;>
    simp only [Aeneas.Std.uncurry_apply_pair, stage0, stage1, stage2, stage3, stage4, stage5, stage6, stage7, stage8, stage9, stage10, agent,
      proxied, Aeneas.Std.lift, Cookies.cstr_at_eq, vec_deref, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, Equiv.result_bind_ok, if_true, if_false,
      Bool.false_eq_true, kAgent, kCookies, kVerify, kOne, kZero, kCa, kCert, kKey, kIcy, kProxy] <;> rfl

/-! ## The ways of each stage -/

variable {inst g log fmt o} {h : H} {d : Dict} {s : Text}

theorem s0_none (e : o.useragent = none) : stage0 inst g log fmt o h d = stage1 inst g log fmt o h d := by
  unfold stage0 agent
  rw [e]
  exact Aeneas.Std.bind_ok _ _

theorem s0_some (e : o.useragent = some s) : stage0 inst g log fmt o h d =
    Aeneas.Std.bind (av_dict_set d kAgent s.slice) fun d => stage1 inst g log fmt o h d := by
  unfold stage0 agent
  rw [e]

theorem s1_off (e : o.cookies_enabled = false) : stage1 inst g log fmt o h d = stage2 inst g log fmt o h d := by
  unfold stage1 setup_cookies
  rw [e]
  exact Aeneas.Std.bind_ok _ _

variable (inst g log fmt o) in
/-- What the port does with the header `cookies_lavf` made. -/
def baked (d : Dict) (y : Text × H) : Result (H × Dict) :=
  if (Loop.cat y.1.val 0 != 0#u8) = true then
    Aeneas.Std.bind (av_dict_set d kCookies y.1.slice) fun d => stage2 inst g log fmt o y.2 d
  else stage2 inst g log fmt o y.2 d

variable (inst g log fmt o) in
/-- The port once it has the name of the cookies' file. -/
def filed (d : Dict) (y : Text × H) : Result (H × Dict) :=
  Aeneas.Std.bind (rmpv_stream.cookies.cookies_lavf inst y.2 g log y.1.slice) (baked inst g log fmt o d)

theorem s1_eq (e : o.cookies_enabled = true) : stage1 inst g log fmt o h d =
    Aeneas.Std.bind (match o.cookies_file with
      | none => .ok (h, alloc.vec.Vec.new U8)
      | some f => Aeneas.Std.bind (cookies_path inst h g f.slice) fun y => .ok (y.2, y.1)) fun y =>
        filed inst g log fmt o d (y.2, y.1) := by
  unfold stage1 setup_cookies
  rw [if_pos e]
  have key : ∀ (y : Text) (h2 : H), Aeneas.Std.bind (if (Loop.cat y.val 0 != 0#u8) = true then
      Aeneas.Std.bind (av_dict_set d kCookies y.slice) fun d1 => .ok (h2, d1) else .ok (h2, d))
      (fun x => stage2 inst g log fmt o x.1 x.2) = baked inst g log fmt o d (y, h2) := by
    intro y h2
    unfold baked
    dsimp only
    split
    · rw [Aeneas.Std.bind_assoc]
      exact LavfPort.step_congr _ fun d1 => Aeneas.Std.bind_ok _ _
    · exact Aeneas.Std.bind_ok _ _
  cases o.cookies_file
  · simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, vec_deref, Cookies.cstr_at_eq, Aeneas.Std.lift]
    exact LavfPort.step_congr _ fun ⟨y, h2⟩ => key y h2
  · simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, vec_deref, Cookies.cstr_at_eq, Aeneas.Std.lift]
    refine LavfPort.step_congr _ fun ⟨f, h1⟩ => ?_
    simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, vec_deref, Cookies.cstr_at_eq, Aeneas.Std.lift]
    exact LavfPort.step_congr _ fun ⟨y, h2⟩ => key y h2

theorem s1_none (e : o.cookies_enabled = true) (e1 : o.cookies_file = none) :
    stage1 inst g log fmt o h d = filed inst g log fmt o d (alloc.vec.Vec.new U8, h) := by
  rw [s1_eq e, e1]
  exact Aeneas.Std.bind_ok _ _

theorem s1_empty (e : o.cookies_enabled = true) (e1 : o.cookies_file = some s) (e2 : Loop.cat s.val 0 = 0#u8) :
    stage1 inst g log fmt o h d = filed inst g log fmt o d (alloc.vec.Vec.new U8, h) := by
  rw [s1_eq e, e1]
  dsimp only
  unfold cookies_path
  rw [Cookies.cstr_at_eq, Aeneas.Std.bind_ok]
  refine congrArg (fun x => Aeneas.Std.bind (Aeneas.Std.bind x _) _) (if_neg fun h => bne_iff_ne.mp h e2) |>.trans ?_
  rw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]

theorem s1_some (e : o.cookies_enabled = true) (e1 : o.cookies_file = some s) (e2 : Loop.cat s.val 0 ≠ 0#u8) :
    stage1 inst g log fmt o h d = Aeneas.Std.bind (inst.mp_get_user_path h g s.slice) (filed inst g log fmt o d) := by
  rw [s1_eq e, e1]
  dsimp only
  unfold cookies_path
  rw [Cookies.cstr_at_eq, Aeneas.Std.bind_ok]
  refine congrArg (fun x => Aeneas.Std.bind (Aeneas.Std.bind x _) _) (if_pos (bne_iff_ne.mpr e2)) |>.trans ?_
  rw [Aeneas.Std.bind_assoc]
  refine LavfPort.step_congr _ fun ⟨y, h1⟩ => ?_
  exact Aeneas.Std.bind_ok _ _

theorem file_none {k : Slice U8} {f : H × Dict → Result (H × Dict)} :
    Aeneas.Std.bind (setup_file inst h d k none g) f = f (h, d) := by
  unfold setup_file
  exact Aeneas.Std.bind_ok _ _

theorem file_some {k : Slice U8} {f : H × Dict → Result (H × Dict)} :
    Aeneas.Std.bind (setup_file inst h d k (some s) g) f =
      Aeneas.Std.bind (inst.mp_get_user_path h g s.slice) fun y =>
        Aeneas.Std.bind (av_dict_set d k y.1.slice) fun d => f (y.2, d) := by
  unfold setup_file
  simp only [Aeneas.Std.bind_assoc, vec_deref]
  refine LavfPort.step_congr _ fun ⟨y, h1⟩ => ?_
  simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]

/-- A text without a NUL whose first byte reads as one is empty. -/
theorem empty_of_cat {l : List U8} (hz : NulFree l) (h : Loop.cat l 0 = 0#u8) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd h (hz a (List.mem_cons_self ..))

theorem new_val : (alloc.vec.Vec.new U8).val = [] := by simp

/-! ## The headers -/

theorem cnt_whole {l : List U8} (h : NulFree l) : Loop.cnt l = l := by
  unfold Loop.cnt
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.takeWhile_cons, if_pos (bne_iff_ne.mpr (h a (List.mem_cons_self ..))),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- A line put to the text. -/
theorem append_ok {t arg : Slice U8} {v : Text} {pre post : Slice U8} (hz : NulFree arg.val)
    (hl : v.val.length + pre.val.length + arg.val.length + post.val.length < Mem.allocLimit) :
    ∃ w : Text, append_format v pre arg post = .ok w ∧ w.val = v.val ++ (pre.val ++ arg.val ++ post.val) := by
  obtain ⟨a, ha, h_av⟩ := Cookies.conv_s_all arg
  rw [cnt_whole hz] at h_av
  have hnil : (alloc.vec.Vec.new U8).val = [] := by simp
  obtain ⟨t1, q1, f1, v1⟩ := Cookies.put_piece (β := Text) { out := alloc.vec.Vec.new U8, fits := true } pre rfl (by
    simp only [hnil, List.length_nil]; omega)
  obtain ⟨t2, q2, f2, v2⟩ := Cookies.put_piece (β := Text) t1 a f1 (by
    simp only [v1, hnil, List.nil_append, h_av]; omega)
  obtain ⟨t3, q3, f3, v3⟩ := Cookies.put_piece (β := Text) t2 post f2 (by
    simp only [v2, v1, hnil, List.nil_append, h_av, List.length_append]; omega)
  have hlim : Mem.allocLimit < 4294967295 := by decide
  have ht : t3.out.val = pre.val ++ arg.val ++ post.val := by rw [v3, v2, v1, h_av, hnil, List.nil_append]
  have hb : v.val.length + (alloc.vec.Vec.deref t3.out).val.length ≤ 4294967295 := by
    rw [vec_deref]
    show _ + t3.out.val.length ≤ _
    rw [ht]
    simp only [List.length_append]
    omega
  refine ⟨alloc.vec.Vec.from (v.val ++ (alloc.vec.Vec.deref t3.out).val) (by
    have := usize_max_ge; rw [List.length_append]; omega), ?_, ?_⟩
  · unfold append_format rmpv_stream.printf.text_new
    rw [Aeneas.Std.bind_ok]
    refine (q1 _).trans ?_
    rw [ha, Aeneas.Std.bind_ok]
    refine (q2 _).trans ?_
    refine (q3 _).trans ?_
    unfold rmpv_stream.printf.done
    rw [if_pos f3, Aeneas.Std.bind_ok]
    dsimp only
    exact extend_from_slice_u8 _ _ hb
  · rw [alloc.vec.Vec.from_val, vec_deref]
    exact congrArg _ ht

/-- The first line of the headers. -/
def refLine : Option Text → List U8
  | none => []
  | some r => kReferer.val ++ r.val ++ kEnd.val

/-- The bytes of the lines of `l`. -/
def linesLen (l : List Text) : Nat := (l.map fun v => v.val.length + 2).sum

variable (inst g log fmt o) in
/-- The port once it has the text of the headers. -/
def headed (h : H) (d : Dict) (v : Text) : Result (H × Dict) :=
  if (v.val ≠ []) then Aeneas.Std.bind (av_dict_set d kHeaders v.slice) fun d => stage7 inst g log fmt o h d
  else stage7 inst g log fmt o h d

variable (inst g log fmt o) in
/-- The port at the first of the user's lines. -/
def lined (h : H) (d : Dict) (v : Text) : Result (H × Dict) :=
  Aeneas.Std.bind (setup_headers_loop o.http_header_fields v 0#usize) fun v =>
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strlen v.slice) fun i =>
      if (i != 0#usize) = true then
        Aeneas.Std.bind (av_dict_set d kHeaders v.slice) fun d => stage7 inst g log fmt o h d
      else stage7 inst g log fmt o h d

theorem headed_eq {v : Text} (hz : NulFree v.val) :
    (Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strlen v.slice) fun i =>
      if (i != 0#usize) = true then
        Aeneas.Std.bind (av_dict_set d kHeaders v.slice) fun d => stage7 inst g log fmt o h d
      else stage7 inst g log fmt o h d) = headed inst g log fmt o h d v := by
  rw [PrintPort.strlen_ok, Aeneas.Std.bind_ok]
  unfold headed
  have hc : (UScalar.ofNatCore (Loop.cnt v.slice.val).length (Loop.cnt_lt v.slice) : Usize) = 0#usize ↔ v.val = [] := by
    have h1 : Loop.cnt v.slice.val = v.val := cnt_whole hz
    rw [UScalar.eq_equiv, UScalar.ofNatCore_val_eq, h1]
    simp
  by_cases e : v.val = []
  · rw [if_neg fun h => bne_iff_ne.mp h (hc.mpr e), if_neg fun h => h e]
  · rw [if_pos (bne_iff_ne.mpr fun h => e (hc.mp h)), if_pos e]

theorem s6_eq : stage6 inst g log fmt o h d = Aeneas.Std.bind (match o.referrer with
      | none => .ok (alloc.vec.Vec.new U8)
      | some r => append_format (alloc.vec.Vec.new U8) kReferer r.slice kEnd) (lined inst g log fmt o h d) := by
  unfold stage6 setup_headers
  have key : ∀ v : Text, Aeneas.Std.bind (Aeneas.Std.bind (setup_headers_loop o.http_header_fields v 0#usize) fun v =>
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strlen v.slice) fun i =>
        if (i != 0#usize) = true then av_dict_set d kHeaders v.slice else .ok d)
      (fun d => stage7 inst g log fmt o h d) = lined inst g log fmt o h d v := by
    intro v
    unfold lined
    simp only [Aeneas.Std.bind_assoc]
    refine LavfPort.step_congr _ fun v => LavfPort.step_congr _ fun i => ?_
    split
    · rfl
    · exact Aeneas.Std.bind_ok _ _
  cases o.referrer
  · simp only [Aeneas.Std.bind_ok, vec_deref, Aeneas.Std.lift]
    exact key _
  · simp only [Aeneas.Std.bind_ok, vec_deref, Aeneas.Std.lift]
    rw [Aeneas.Std.bind_assoc]
    exact LavfPort.step_congr _ key

theorem s6_none (e : o.referrer = none) :
    stage6 inst g log fmt o h d = lined inst g log fmt o h d (alloc.vec.Vec.new U8) := by
  rw [s6_eq, e]
  exact Aeneas.Std.bind_ok _ _

theorem kReferer_val : kReferer.val = [82#u8, 101#u8, 102#u8, 101#u8, 114#u8, 101#u8, 114#u8, 58#u8, 32#u8] :=
  Cookies.lit_val _ _
theorem kEnd_val : kEnd.val = [13#u8, 10#u8] := Cookies.lit_val _ _

theorem s6_some (e : o.referrer = some s) (hz : NulFree s.val) (hl : (refLine o.referrer).length < Mem.allocLimit) :
    ∃ w : Text, w.val = refLine o.referrer ∧ stage6 inst g log fmt o h d = lined inst g log fmt o h d w := by
  rw [e] at hl ⊢
  have hnil : (alloc.vec.Vec.new U8).val = [] := by simp
  obtain ⟨w, h1, h2⟩ := append_ok (t := s.slice) (arg := s.slice) (v := alloc.vec.Vec.new U8) (pre := kReferer) (post := kEnd) hz (by
    unfold refLine at hl
    simp only [List.length_append] at hl
    rw [hnil]
    show _ + _ + s.val.length + _ < _
    simp only [List.length_nil]
    omega)
  refine ⟨w, by rw [h2, hnil]; rfl, ?_⟩
  rw [s6_eq, e]
  dsimp only
  rw [h1]
  exact Aeneas.Std.bind_ok _ _

theorem linesLen_drop {l : List Text} {n : Nat} (h : n < l.length) :
    linesLen (l.drop n) = l[n].val.length + 2 + linesLen (l.drop (n + 1)) := by
  unfold linesLen
  rw [List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons]

/-- The loop past the last line. -/
theorem lines_end {v : alloc.vec.Vec Text} {w : Text} {n : Usize} (hn : v.val.length ≤ n.val) :
    setup_headers_loop v w n = .ok w := by
  rw [setup_headers_loop.eq_def]
  exact if_neg fun h => by
    have h1 : n.val < (alloc.vec.Vec.len v).val := h
    rw [alloc.vec.Vec.len_val] at h1
    exact Nat.not_lt.mpr hn h1

/-- The loop at a line. -/
theorem lines_round {v : alloc.vec.Vec Text} {w : Text} {n : Usize} (hn : n.val < v.val.length)
    (hz : NulFree (v.val[n.val]).val)
    (hl : w.val.length + (v.val[n.val]).val.length + 2 < Mem.allocLimit) :
    ∃ (w' : Text) (n1 : Usize), n1.val = n.val + 1 ∧ w'.val = w.val ++ ((v.val[n.val]).val ++ [13#u8, 10#u8]) ∧
      setup_headers_loop v w n = setup_headers_loop v w' n1 := by
  have hem : (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty U8)).val = [] := by
    simp [Aeneas.Std.Array.to_slice, Aeneas.Std.Array.empty]
  have hk : (kEnd.val).length = 2 := by rw [kEnd_val]; rfl
  obtain ⟨w', h1, h2⟩ := append_ok (t := kEnd) (arg := (v.val[n.val]).slice) (v := w)
    (pre := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty U8)) (post := kEnd) hz (by
      rw [hem, hk]
      show _ + _ + (v.val[n.val]).val.length + _ < _
      simp only [List.length_nil]
      omega)
  have hvl : v.val.length ≤ Usize.max := v.property
  obtain ⟨n1, h3, h3v⟩ := spec_exists (Usize.add_spec (x := n) (y := 1#usize) (by
    have h1 : (1#usize : Usize).val = 1 := by simp
    rw [h1]
    exact Nat.le_trans hn hvl))
  refine ⟨w', n1, by rw [h3v]; simp, by rw [h2, hem, kEnd_val]; rfl, ?_⟩
  rw [setup_headers_loop.eq_def]
  refine (if_pos (show n.val < (alloc.vec.Vec.len v).val by rw [alloc.vec.Vec.len_val]; exact hn)).trans ?_
  have hix : alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice Text) v n = .ok v.val[n.val] := by
    rw [alloc.vec.Vec.index_slice_index]
    obtain ⟨z, hz, hzv⟩ := spec_exists (alloc.vec.Vec.index_usize_spec v n hn)
    rw [hz, hzv]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, hix, vec_deref]
  refine (congrArg (fun x => Aeneas.Std.bind x _) h1).trans ?_
  rw [Aeneas.Std.bind_ok, h3, Aeneas.Std.bind_ok]

/-! ## The timeout -/

theorem strcmp_same : @rmpv_stream.rmpv_misc.clib.strcmp = @rmpv_misc.clib.strcmp := by with_unfolding_all rfl

theorem verbose_eq : rmpv_stream.msg.MSGL_V = Equiv.i32 5 := by
  unfold rmpv_stream.msg.MSGL_V
  rfl

theorem s8_off {h' : H} (e : inst.double_gt_zero h o.timeout = .ok (false, h')) :
    stage8 inst g log fmt o h d = stage9 inst g o h' d := by
  unfold stage8 setup_timeout
  rw [e, Aeneas.Std.bind_ok]
  exact Aeneas.Std.bind_ok _ _

variable (inst g log o) in
/-- The port once it knows whether the format is `rtsp`. -/
def timed (h : H) (d : Dict) (b : Bool) : Result (H × Dict) :=
  if b = true then
    Aeneas.Std.bind (inst.mp_msg h log rmpv_stream.msg.MSGL_V kBroken
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty rmpv_stream.rmpv_misc.cprintf.CArg))) fun h => stage9 inst g o h d
  else Aeneas.Std.bind (inst.double_micros h o.timeout) fun x =>
    Aeneas.Std.bind (rmpv_stream.printf.conv_lld x.1) fun buf =>
      Aeneas.Std.bind (av_dict_set d kTimeout buf.slice) fun d => stage9 inst g o x.2 d

theorem s8_on {h' : H} (e : inst.double_gt_zero h o.timeout = .ok (true, h')) :
    stage8 inst g log fmt o h d = Aeneas.Std.bind (match fmt with
      | none => .ok false
      | some f => Aeneas.Std.bind (rmpv_misc.clib.strcmp f kRtsp) fun i => .ok (i = 0#i32)) (timed inst g log o h' d) := by
  have key : ∀ b : Bool, Aeneas.Std.bind (if b = true then
      Aeneas.Std.bind (inst.mp_msg h' log rmpv_stream.msg.MSGL_V kBroken
        (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty rmpv_stream.rmpv_misc.cprintf.CArg))) fun h => .ok (h, d)
      else Aeneas.Std.bind (inst.double_micros h' o.timeout) fun x =>
        Aeneas.Std.bind (rmpv_stream.printf.conv_lld x.1) fun buf =>
          Aeneas.Std.bind (av_dict_set d kTimeout buf.slice) fun d => .ok (x.2, d))
      (fun x => stage9 inst g o x.1 x.2) = timed inst g log o h' d b := by
    intro b
    unfold timed
    cases b
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
    · rw [if_pos rfl, if_pos rfl]
      simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  unfold stage8 setup_timeout
  rw [e, Aeneas.Std.bind_ok]
  cases fmt
  · simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_ok, vec_deref, Aeneas.Std.lift, if_true]
    exact key false
  · simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_ok, vec_deref, Aeneas.Std.lift, if_true, strcmp_same]
    rw [Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc]
    refine Eq.trans ?_ (Aeneas.Std.bind_assoc _ _ _).symm
    refine LavfPort.step_congr _ fun i => ?_
    rw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
    exact key _

/-! ## The proxy -/

theorem s9_none (e : o.http_proxy = none) : stage9 inst g o h d = stage10 inst g h d := by
  unfold stage9
  rw [e]
  exact Aeneas.Std.bind_ok _ _

theorem s9_empty (e : o.http_proxy = some s) (e1 : (Loop.cat s.val 0 != 0#u8) = false) :
    stage9 inst g o h d = stage10 inst g h d := by
  unfold stage9 proxied
  rw [e]
  dsimp only
  rw [if_neg (by rw [e1]; exact Bool.false_ne_true)]
  exact Aeneas.Std.bind_ok _ _

theorem s9_some (e : o.http_proxy = some s) (e1 : (Loop.cat s.val 0 != 0#u8) = true) :
    stage9 inst g o h d = Aeneas.Std.bind (av_dict_set d kProxy s.slice) fun d => stage10 inst g h d := by
  unfold stage9 proxied
  rw [e]
  dsimp only
  rw [if_pos e1]

end

end Equiv.NetPort
