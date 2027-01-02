import Equiv.AvioOpen
import Equiv.FileHost
import Equiv.MadeHost
import Equiv.NetHost
import Equiv.QuietSeen
import Equiv.SimWorld

/-!
# What an open asks, in a world that goes on between calls

As `Equiv/HostSeen.lean`, for the contracts of the functions that open a
stream: the file's (`Equiv/FileHost.lean`), the client's callbacks
(`Equiv/OpenHost.lean`), the options and the log (`Equiv/MadeHost.lean`,
`Equiv/Host.lean`), the network's (`Equiv/NetHost.lean`) and FFmpeg's
(`Equiv/AvioOpen.lean`).

The port and the C code make a file's cancel object in another order: the
port before it asks for the file's size, the C code after. So the two calls
that make it must leave the world seen as it was, on either side
(`cancelNew`, `cancelSetParent`). The two calls that only the C side makes
for a client's object (`cancelChildParent`, `cancelChildCb`) must do so too.
-/

namespace Equiv
open Achates

namespace Host.Seen

variable {H : Type} (sees : Nat → H → Prop)

/-- `open`, and the `errno` it leaves (`Host.openPath`). -/
def openPath (loc : M Ptr) (f : Ptr → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.U32 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Aeneas.Std.I32) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (flags : I32) (mode : U32), sees m.world h →
    IsCStr m p s →
    Equal (fun r m' y => (WorldGrown m m' ∧ y.1.1 = i32 r ∧
        (SInt.toInt r < 0 → ∃ e, y.1.2 = i32 e ∧ ErrnoAfter loc m' e)) ∧ sees m'.world y.2)
      (fun _ => f p flags [.uint "int" mode]) m (g h s (i32 flags) ⟨mode.bv⟩)

/-- `mp_strerror_buf` (`Host.strerrorBuf`). -/
def strerrorBuf (f : Ptr → U64 → I32 → M Ptr)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (buf : Ptr) (e : I32), sees m.world h → Writable m buf 80 1 →
    Equal (fun r m' y => (UnchangedIn m m' [(buf, 80)] ∧ r = buf ∧
        IsCStr m' buf (Aeneas.Std.alloc.vec.Vec.deref y.1)) ∧ sees m'.world y.2)
      (fun _ => f buf (UInt.ofNat 64 80) e) m (g h (i32 e))

/-- `fcntl (fd, F_GETFD)` (`Host.fcntlGetfd`). -/
def fcntlGetfd (f : I32 → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32), sees m.world h →
    Equal (fun r m' y => (Unchanged m m' ∧ y.1 = i32 r) ∧ sees m'.world y.2) (fun _ => f fd 1 []) m (g h (i32 fd))

/-- `fcntl (fd, F_GETFL)` (`Host.fcntlGetfl`). -/
def fcntlGetfl (f : I32 → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32), sees m.world h →
    Equal (fun r m' y => (Unchanged m m' ∧ y.1 = i32 r) ∧ sees m'.world y.2) (fun _ => f fd 3 []) m (g h (i32 fd))

/-- `fcntl (fd, F_SETFL, val)` (`Host.fcntlSetfl`). -/
def fcntlSetfl (f : I32 → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (fd val : I32), sees m.world h →
    Equal (fun _ m' y => (Unchanged m m') ∧ sees m'.world y) (fun _ => f fd 4 [.sint "int" val]) m (g h (i32 fd) (i32 val))

/-- `lseek (fd, 0, SEEK_END)` (`Host.lseekEnd`). -/
def lseekEnd (f : I32 → I64 → I32 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32), sees m.world h →
    Equal (fun r m' y => (Unchanged m m' ∧ y.1 = i64 r) ∧ sees m'.world y.2) (fun _ => f fd 0 2) m (g h (i32 fd))

/-- The client's open function (`Host.OpensRo`). -/
def OpensRo (opn : Ptr → Ptr → Ptr → Ptr → M I32)
    (g : H → rmpv_stream.client.OpenRo → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × rmpv_stream.client.StreamCbInfo) × H))
    (cbs : Aeneas.Std.U64 → Callbacks) (q u : Ptr) (ro : rmpv_stream.client.OpenRo) : Prop :=
  ∀ (m : Mem) (h : H) (up ip : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8), sees m.world h → IsCStr m up s →
    CbInfoZero m ip → (∀ b o b' o', ip = .obj b o → up = .obj b' o' → b ≠ b') →
    Equal (fun r m' y => (UnchangedIn m m' [(ip, 48)] ∧ y.1.1 = i32 r ∧
        (0 ≤ SInt.toInt r → CbInfoAt cbs m' ip y.1.2)) ∧ sees m'.world y.2)
      (fun _ => opn q u up ip) m (g h ro s)

/-- `mp_streamcb_lookup` (`Host.streamCbLookup`). -/
def streamCbLookup (opn : Ptr → Ptr → Ptr → Ptr → M I32)
    (gopen : H → rmpv_stream.client.OpenRo → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × rmpv_stream.client.StreamCbInfo) × H))
    (cbs : Aeneas.Std.U64 → Callbacks) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → Ptr → M Bool)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option rmpv_stream.client.OpenRo × H)) : Prop :=
  ∀ (m : Mem) (h : H) (gp pp : Ptr) (gl : rmpv_stream.global.MpvGlobal)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (ub fb : Nat), sees m.world h → names gp gl.id → IsCStr m pp s →
    Writable m (.obj ub 0) 8 8 → Writable m (.obj fb 0) 8 8 → ub ≠ fb →
    (∀ b o, pp = .obj b o → b ≠ ub ∧ b ≠ fb) →
    Equal (fun r m' y => (UnchangedIn m m' [(.obj ub 0, 8), (.obj fb 0, 8)] ∧ r = y.1.isSome ∧
        ∀ ro, y.1 = some ro → ∃ u q, FieldIs m' (.obj ub 0) 0 Ptr u ∧ FieldIs m' (.obj fb 0) 0 Ptr q ∧
          q ≠ .null ∧ Foreign q ∧ OpensRo sees opn gopen cbs q u ro) ∧ sees m'.world y.2)
      (fun _ => f gp pp (.obj ub 0) (.obj fb 0)) m (g h gl s)

/-- `mp_cancel_new`, for a cancel object under a parent (`Host.cancelNewChild`). -/
def cancelNewChild (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Ptr)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.client.StreamCbInfo →
      Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp : Ptr) (c : rmpv_stream.cancel.Cancel)
    (info : rmpv_stream.client.StreamCbInfo), sees m.world h → TallocParent m tp →
    Equal (fun r m' y => (Unchanged m m' ∧ KeptPtr r ∧ Named names r y.1.ptr ∧ young r) ∧ sees m'.world y.2) (fun _ => f tp) m
      (g h c info)

/-- `mp_get_config_group (tp, global, &stream_conf)` (`Host.configMade`). -/
def configMade (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (rmpv_stream.stream_h.StreamOpts × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal), sees m.world h →
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => (OneUnder 16 [valC 0 (⟨y.1.buffer_size.bv⟩ : I64), valC 8 y.1.load_unsafe_playlists]
        tp m m' r) ∧ sees m'.world y.2)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_get_config_group (tp, global, &demux_conf)` (`Host.referencesMade`). -/
def referencesMade (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Result (Bool × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal), sees m.world h →
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => (OneUnder 73 [valC 72 y.1] tp m m' r) ∧ sees m'.world y.2)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_log_new` (`Host.logMade`). -/
def logMade (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (rmpv_stream.msg.MpLog × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp pl np : Ptr) (lg : rmpv_stream.msg.MpLog)
    (s : Aeneas.Std.Slice Aeneas.Std.U8), sees m.world h → TallocParent m tp → pl ≠ .null → IsCStr m np s →
    Equal (fun r m' y => (OneUnder 0 [] tp m m' r) ∧ sees m'.world y.2) (fun _ => f tp pl np) m (g h lg s)

/-- `mp_msg_set_max_level` (`Host.msgSetMaxLevel`). -/
def msgSetMaxLevel (f : Ptr → I32 → M Unit)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.I32 →
      Aeneas.Std.Result (H × rmpv_stream.msg.MpLog)) : Prop :=
  ∀ (m : Mem) (h : H) (log : Ptr) (lg : rmpv_stream.msg.MpLog) (lev : I32), sees m.world h →
    Equal (fun _ m' y => (Unchanged m m') ∧ sees m'.world y.1) (fun _ => f log lev) m (g h lg (i32 lev))

/-- `mp_get_config_group (tp, global, &mp_network_conf)` (`Host.configNetwork`). -/
def configNetwork (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (rmpv_stream.network.MpNetworkOpts × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal), sees m.world h →
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => (KeptBlocks m m' ∧ NewTree m m' tp r ∧
        NetOptsAt (From m.blocks.size) m' r y.1) ∧ sees m'.world y.2)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_get_config_group (tp, global, &stream_lavf_conf)` (`Host.configAvopts`). -/
def configAvopts (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal), sees m.world h →
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => (KeptBlocks m m' ∧ NewTree m m' tp r ∧ y.1.val.length % 2 = 0 ∧
        ∃ q, FieldIs m' r 0 Ptr q ∧ StrsIn (From m.blocks.size) m' q y.1.val) ∧ sees m'.world y.2)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_get_user_path` (`Host.userPath`). -/
def userPath (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp p : Ptr) (gl : rmpv_stream.global.MpvGlobal)
    (s : Aeneas.Std.Slice Aeneas.Std.U8), sees m.world h →
    TallocParent m tp → names gp gl.id → IsCStr m p s → NulFree s.val →
    Equal (fun r m' y => (KeptBlocks m m' ∧ NewTree m m' tp r ∧
        StrIn (From m.blocks.size) m' r y.1.slice) ∧ sees m'.world y.2)
      (fun _ => f tp gp p) m (g h gl s)

/-- `m_option_parse` of a number of bytes (`Host.optionParseByteSize`). -/
def optionParseByteSize (ty : Ptr) (f : Ptr → Ptr → Agg → Agg → Ptr → M I32)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I64 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Aeneas.Std.I64) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (log : Ptr) (lg : rmpv_stream.msg.MpLog) (opt : Ptr) (nm : Agg)
    (sn : Aeneas.Std.Slice Aeneas.Std.U8) (param : Agg) (sp : Aeneas.Std.Slice Aeneas.Std.U8)
    (dst : Ptr) (d : I64), sees m.world h →
    ByteSizeOption m opt ty → IsBstr m nm sn → IsBstr m param sp → FieldIs m dst 0 I64 d →
    Equal (fun r m' y => (UnchangedIn m m' [(dst, 8)] ∧ y.1.1 = i32 r ∧
        FieldIs m' dst 0 I64 ⟨y.1.2.bv⟩) ∧ sees m'.world y.2)
      (fun _ => f log opt nm param dst) m (g h lg sn sp (i64 d))

/-- `avio_open2` (`Host.avioOpen2`). -/
def avioOpen2 (dicts : Ptr → Dict → Prop) (icb : Ptr)
    (Live : H → rmpv_stream.avio.AvioContext → Bool → I32 → Prop)
    (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → Ptr → Ptr → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → rmpv_stream.cancel.Cancel → Dict →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Option rmpv_stream.avio.AvioContext) × H × Dict)) : Prop :=
  ∀ (m : Mem) (h : H) (pp url : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (flags : I32) (cb st c : Ptr)
    (vc : rmpv_stream.cancel.Cancel) (dp : Ptr) (d : Dict), sees m.world h → Writable m pp 8 8 → IsCStr m url s →
    FieldIs m cb 0 Ptr icb → FieldIs m cb 8 Ptr st → FieldIs m st 168 Ptr c → Named names c vc.ptr →
    DictAt dicts m dp d → OtherBlock pp dp →
    Equal (fun r m' y => (y.1.1 = i32 r ∧ WorldGrewIn m m' [(pp, 8), (dp, 8)] ∧ DictAt dicts m' dp y.2.2 ∧
        match y.1.2 with
        | none => SInt.toInt r < 0
        | some k => 0 ≤ SInt.toInt r ∧ ∃ i cls sk, m.blocks.size ≤ i ∧ FieldIs m' pp 0 Ptr (.obj i 0) ∧
            names (.obj i 0) k.id ∧ FieldIs m' (.obj i 0) 0 Ptr cls ∧ FieldIs m' (.obj i 0) 144 I32 sk ∧
            Live y.2.1 k (cls != .null) sk) ∧ sees m'.world y.2.1)
      (fun _ => f pp url flags cb dp) m (g h s (i32 flags) vc d)

/-- `__errno_location` (`Host.errnoReturns`). -/
def errnoReturns (loc : M Ptr)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.U32 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Aeneas.Std.I32) × H)) : Prop :=
  Host.errnoReturns loc g ∧ ∀ h, KeepsSeen (sees · h) loc

/-- `mp_cancel_set_parent`, which only the C side calls for a client's object (`Host.cancelChildParent`). -/
def cancelChildParent (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → M Unit)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.client.StreamCbInfo →
      Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) : Prop :=
  Host.cancelChildParent young names f g ∧ ∀ h a b, KeepsSeen (sees · h) (f a b)

/-- `mp_cancel_set_cb`, which only the C side calls (`Host.cancelChildCb`). -/
def cancelChildCb (young : Ptr → Prop) (cbs : Aeneas.Std.U64 → Callbacks) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Unit)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.client.StreamCbInfo →
      Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) : Prop :=
  Host.cancelChildCb young cbs names f g ∧ ∀ h a b c, KeepsSeen (sees · h) (f a b c)

/-- `mp_cancel_new`, which each side's world may not see (`Host.cancelNew`). -/
def cancelNew (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Ptr)
    (g : H → Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) : Prop :=
  ∀ h : H, ∃ c h', g h = .ok (c, h') ∧ (∀ n, sees n h → sees n h') ∧
    ∀ (m : Mem) (tp : Ptr), TallocParent m tp →
    ∃ r m', (f tp).run m = .ok (r, m') ∧ Unchanged m m' ∧ KeptPtr r ∧ Named names r c.ptr ∧ young r ∧
      ∀ h, sees m.world h → sees m'.world h

/-- `mp_cancel_set_parent`, which each side's world may not see (`Host.cancelSetParent`). -/
def cancelSetParent (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → M Unit)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.cancel.Cancel → Aeneas.Std.Result H) : Prop :=
  ∀ (h : H) (c p : rmpv_stream.cancel.Cancel), ∃ h', g h c p = .ok h' ∧ (∀ n, sees n h → sees n h') ∧
    ∀ (m : Mem) (cp pp : Ptr), young cp → Named names cp c.ptr → Named names pp p.ptr →
      ∃ m', (f cp pp).run m = .ok ((), m') ∧ Unchanged m m' ∧
        ∀ h, sees m.world h → sees m'.world h

/-! ## A world that never changes what it answers -/

theorem openPath_still (loc : M Ptr) (f : Ptr → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.U32 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Aeneas.Std.I32) × H)) :
    openPath Still loc f g ↔ Host.openPath loc f g := by contract_still openPath
theorem strerrorBuf_still (f : Ptr → U64 → I32 → M Ptr)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × H)) :
    strerrorBuf Still f g ↔ Host.strerrorBuf f g := by contract_still strerrorBuf
theorem fcntlGetfd_still (f : I32 → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) :
    fcntlGetfd Still f g ↔ Host.fcntlGetfd f g := by contract_still fcntlGetfd
theorem fcntlGetfl_still (f : I32 → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) :
    fcntlGetfl Still f g ↔ Host.fcntlGetfl f g := by contract_still fcntlGetfl
theorem fcntlSetfl_still (f : I32 → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.Result H) :
    fcntlSetfl Still f g ↔ Host.fcntlSetfl f g := by contract_still fcntlSetfl
theorem lseekEnd_still (f : I32 → I64 → I32 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I64 × H)) :
    lseekEnd Still f g ↔ Host.lseekEnd f g := by contract_still lseekEnd
theorem OpensRo_still (opn : Ptr → Ptr → Ptr → Ptr → M I32)
    (g : H → rmpv_stream.client.OpenRo → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × rmpv_stream.client.StreamCbInfo) × H))
    (cbs : Aeneas.Std.U64 → Callbacks) (q u : Ptr) (ro : rmpv_stream.client.OpenRo) :
    OpensRo Still opn g cbs q u ro ↔ Host.OpensRo opn g cbs q u ro := by contract_still OpensRo
theorem streamCbLookup_still (opn : Ptr → Ptr → Ptr → Ptr → M I32)
    (gopen : H → rmpv_stream.client.OpenRo → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × rmpv_stream.client.StreamCbInfo) × H))
    (cbs : Aeneas.Std.U64 → Callbacks) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → Ptr → M Bool)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option rmpv_stream.client.OpenRo × H)) :
    streamCbLookup Still opn gopen cbs names f g ↔ Host.streamCbLookup opn gopen cbs names f g := by (
    unfold streamCbLookup
    simp only [Still, and_true, true_implies, OpensRo_still]
    rfl)
theorem cancelNewChild_still (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Ptr)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.client.StreamCbInfo →
      Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) :
    cancelNewChild Still young names f g ↔ Host.cancelNewChild young names f g := by contract_still cancelNewChild
theorem configMade_still (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (rmpv_stream.stream_h.StreamOpts × H)) :
    configMade Still conf names f g ↔ Host.configMade conf names f g := by contract_still configMade
theorem referencesMade_still (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Result (Bool × H)) :
    referencesMade Still conf names f g ↔ Host.referencesMade conf names f g := by contract_still referencesMade
theorem logMade_still (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (rmpv_stream.msg.MpLog × H)) :
    logMade Still f g ↔ Host.logMade f g := by contract_still logMade
theorem msgSetMaxLevel_still (f : Ptr → I32 → M Unit)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.I32 →
      Aeneas.Std.Result (H × rmpv_stream.msg.MpLog)) :
    msgSetMaxLevel Still f g ↔ Host.msgSetMaxLevel f g := by contract_still msgSetMaxLevel
theorem configNetwork_still (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (rmpv_stream.network.MpNetworkOpts × H)) :
    configNetwork Still conf names f g ↔ Host.configNetwork conf names f g := by contract_still configNetwork
theorem configAvopts_still (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) :
    configAvopts Still conf names f g ↔ Host.configAvopts conf names f g := by contract_still configAvopts
theorem userPath_still (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × H)) :
    userPath Still names f g ↔ Host.userPath names f g := by contract_still userPath
theorem optionParseByteSize_still (ty : Ptr) (f : Ptr → Ptr → Agg → Agg → Ptr → M I32)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I64 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Aeneas.Std.I64) × H)) :
    optionParseByteSize Still ty f g ↔ Host.optionParseByteSize ty f g := by contract_still optionParseByteSize
theorem avioOpen2_still (dicts : Ptr → Dict → Prop) (icb : Ptr)
    (Live : H → rmpv_stream.avio.AvioContext → Bool → I32 → Prop)
    (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → Ptr → Ptr → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → rmpv_stream.cancel.Cancel → Dict →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Option rmpv_stream.avio.AvioContext) × H × Dict)) :
    avioOpen2 Still dicts icb Live names f g ↔ Host.avioOpen2 dicts icb Live names f g := by contract_still avioOpen2
theorem errnoReturns_still (loc : M Ptr)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.U32 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Aeneas.Std.I32) × H)) :
    errnoReturns Still loc g ↔ Host.errnoReturns loc g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ => trivial⟩⟩
theorem cancelChildParent_still (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → M Unit)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.client.StreamCbInfo →
      Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) :
    cancelChildParent Still young names f g ↔ Host.cancelChildParent young names f g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem cancelChildCb_still (young : Ptr → Prop) (cbs : Aeneas.Std.U64 → Callbacks) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Unit)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.client.StreamCbInfo →
      Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) :
    cancelChildCb Still young cbs names f g ↔ Host.cancelChildCb young cbs names f g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem cancelNew_still (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Ptr)
    (g : H → Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) :
    cancelNew Still young names f g ↔ Host.cancelNew young names f g := by
  unfold cancelNew
  simp only [Still, and_true, implies_true, true_and]
  rfl
theorem cancelSetParent_still (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → M Unit)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.cancel.Cancel → Aeneas.Std.Result H) :
    cancelSetParent Still young names f g ↔ Host.cancelSetParent young names f g := by
  unfold cancelSetParent
  simp only [Still, and_true, implies_true, true_and]
  rfl

end Host.Seen

end Equiv
