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

def fLine : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [37#u8, 115#u8, 13#u8, 10#u8])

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
  sorry

end

end Equiv.NetPort
