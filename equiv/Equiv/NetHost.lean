import Equiv.AvDict

/-!
# What `mp_setup_av_network_options` asks of mpv and of libc

The network options and libavformat's (`mp_get_config_group`, as
`Equiv/Host.lean`'s contracts of it), a path the user gave
(`mp_get_user_path`), a number's digits (`snprintf`), and the port's two
questions about a `double`, which it asks its outside world
(`docs/research/contract-check/net_options_check.c` checks these).
-/

namespace Equiv
open Achates

/-- An object of the memory from block `lo` on. -/
def From (lo : Nat) (i : Nat) : Prop := lo ≤ i

/-- The `struct mp_network_opts` at `p` holds the port's options, with every
text in a block of `K`. A `double` is the number its bits say. -/
structure NetOptsAt (K : Nat → Prop) (m : Mem) (p : Ptr) (y : rmpv_stream.network.MpNetworkOpts) :
    Prop where
  cookies : FieldIs m p 0 Bool y.cookies_enabled
  cookies_file : ∃ q, FieldIs m p 8 Ptr q ∧ OptStrIn K m q y.cookies_file
  useragent : ∃ q, FieldIs m p 16 Ptr q ∧ OptStrIn K m q y.useragent
  referrer : ∃ q, FieldIs m p 24 Ptr q ∧ OptStrIn K m q y.referrer
  headers : ∃ q, FieldIs m p 32 Ptr q ∧ StrsIn K m q y.http_header_fields.val
  verify : FieldIs m p 40 Bool y.tls_verify
  ca_file : ∃ q, FieldIs m p 48 Ptr q ∧ OptStrIn K m q y.tls_ca_file
  cert_file : ∃ q, FieldIs m p 56 Ptr q ∧ OptStrIn K m q y.tls_cert_file
  key_file : ∃ q, FieldIs m p 64 Ptr q ∧ OptStrIn K m q y.tls_key_file
  timeout : FieldIs m p 72 F64 (Float.ofBits ⟨y.timeout.bv⟩)
  proxy : ∃ q, FieldIs m p 80 Ptr q ∧ OptStrIn K m q y.http_proxy

namespace Host

/-- `mp_get_config_group (tp, global, &mp_network_conf)` against the world's
`get_network_opts`, for a parent talloc accepts and the global both name:
the C callee keeps every block, and returns a new allocation under `tp`
(`NewTree`) that holds the world's options (`NetOptsAt`), whose texts are
allocations the call made, which end when it does. -/
def configNetwork {H : Type} (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (rmpv_stream.network.MpNetworkOpts × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal),
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => KeptBlocks m m' ∧ NewTree m m' tp r ∧
        NetOptsAt (From m.blocks.size) m' r y.1)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_get_config_group (tp, global, &stream_lavf_conf)` against the
world's `get_stream_lavf_avopts`: as `configNetwork`, with `avopts` (a
`char **` at byte 0) NULL or an array of the world's strings that ends in
NULL. They are keys and values in turn, so their number is even. -/
def configAvopts {H : Type} (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) :
    Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal),
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => KeptBlocks m m' ∧ NewTree m m' tp r ∧ y.1.val.length % 2 = 0 ∧
        ∃ q, FieldIs m' r 0 Ptr q ∧ StrsIn (From m.blocks.size) m' q y.1.val)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_get_user_path (tp, global, path)` against the world's, for a path
that is not NULL: the C callee keeps every block, and returns a new
allocation under `tp` that holds the world's path. -/
def userPath {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp p : Ptr) (gl : rmpv_stream.global.MpvGlobal)
    (s : Aeneas.Std.Slice Aeneas.Std.U8),
    TallocParent m tp → names gp gl.id → IsCStr m p s → NulFree s.val →
    Equal (fun r m' y => KeptBlocks m m' ∧ NewTree m m' tp r ∧
        StrIn (From m.blocks.size) m' r y.1.slice)
      (fun _ => f tp gp p) m (g h gl s)

end Host

namespace Contract

/-- `snprintf (buf, size, "%lld", v)` against the port's `conv_lld`, into a
buffer of at least the 21 bytes the longest `long long` and its NUL take: it
writes no byte but those of the buffer, which holds the digits the port has
and a NUL. -/
def snprintfLld (f : Ptr → U64 → Ptr → List VArg → M I32) : Prop :=
  ∀ (m : Mem) (b : Nat) (o : Int) (size : U64) (fmt : Ptr) (ty : String) (v : I64),
    21 ≤ size.toNat → AccessOk m b o size.toNat 1 true →
    Region m fmt [37#u8, 108#u8, 108#u8, 100#u8, 0#u8] →
    Equal (fun _ m' y => UnchangedIn m m' [(.obj b o, size.toNat)] ∧ IsCStr m' (.obj b o) y.slice ∧
        NulFree y.val)
      (fun _ => f (.obj b o) size fmt [.sint ty v]) m (rmpv_stream.printf.conv_lld ⟨v.bits⟩)

end Contract

/-- The port asks its outside world whether a `double` is above 0, and for a
million times it as a `long long`. The world answers as C does, for a
number whose million times a `long long` has. -/
def Doubles {H : Type} (inst : rmpv_stream.host.Host H) : Prop :=
  (∀ (h : H) (b : Aeneas.Std.U64) (z : F64), F64.ofS (0 : I32) = .ok z →
    ∃ h', inst.double_gt_zero h b = .ok (decide (Float.ofBits ⟨b.bv⟩ > z), h')) ∧
  ∀ (h : H) (b : Aeneas.Std.U64) (v : I64),
    F64.toS 64 (Float.ofBits ⟨b.bv⟩ * Float.ofBits 0x412e848000000000) = .ok v →
    ∃ h', inst.double_micros h b = .ok (⟨v.bits⟩, h')

end Equiv
