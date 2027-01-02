import Equiv.Aes
import Equiv.AsprintfAppend
import Equiv.AvioOpen
import Equiv.FileHost
import Equiv.HostSeenMore
import Equiv.NetHost

/-!
# Library functions that ask the world nothing, in a world that goes on

A function of libc or FFmpeg that works on its arguments alone has one
contract for every state of the world. In a world that goes on between calls
a proof needs one thing more of it: what the world was seen as before the
call, it is seen as after. Each contract here is the one of the same name
with that, as `Host.Seen.aesCrypt` is. In a world that answers by its
arguments alone they are the same (`_still`).
`docs/research/contract-check/quiet_calls_check.c` calls each function
between two reads of the world.
-/

namespace Equiv
open Achates

namespace Contract.Seen

variable {H : Type} (sees : Nat → H → Prop)

/-- `strncasecmp` (`Contract.strncasecmp`). -/
def strncasecmp (f : Ptr → Ptr → U64 → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize → Aeneas.Std.Result Aeneas.Std.I32) : Prop :=
  Contract.strncasecmp f g ∧ ∀ h a b c, KeepsSeen (sees · h) (f a b c)

/-- `strcasecmp` (`Contract.strcasecmp`). -/
def strcasecmp (f : Ptr → Ptr → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result Aeneas.Std.I32) : Prop :=
  Contract.strcasecmp f g ∧ ∀ h a b, KeepsSeen (sees · h) (f a b)

/-- `strstr` (`Contract.strstr`). -/
def strstr (f : Ptr → Ptr → M Ptr) : Prop :=
  Contract.strstr f ∧ ∀ h a b, KeepsSeen (sees · h) (f a b)

/-- `strtoll` (`Contract.strtoll`). -/
def strtoll {S : Type} (value : S → Aeneas.Std.I64) (consumed : S → Aeneas.Std.Usize)
    (f : Ptr → Ptr → I32 → M I64) (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.Result S) : Prop :=
  Contract.strtoll value consumed f g ∧ ∀ h a b c, KeepsSeen (sees · h) (f a b c)

/-- `av_log2` (`Contract.avLog2`). -/
def avLog2 (f : U32 → M I32) (g : Aeneas.Std.U32 → Aeneas.Std.Result Aeneas.Std.U32) : Prop :=
  Contract.avLog2 f g ∧ ∀ h a, KeepsSeen (sees · h) (f a)

/-- `memrchr` (`Contract.memrchr`). -/
def memrchr (f : Ptr → I32 → U64 → M Ptr)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.U8 → Aeneas.Std.Usize → Aeneas.Std.Result (Option Aeneas.Std.Usize)) : Prop :=
  Contract.memrchr f g ∧ ∀ h a b c, KeepsSeen (sees · h) (f a b c)

/-- `snprintf` of a `long long` (`Contract.snprintfLld`). -/
def snprintfLld (f : Ptr → U64 → Ptr → List VArg → M I32) : Prop :=
  Contract.snprintfLld f ∧ ∀ h a b c d, KeepsSeen (sees · h) (f a b c d)

/-- `ta_talloc_asprintf_append` (`Contract.taAppend`). -/
def taAppend (f : Ptr → Ptr → List VArg → M Ptr) : Prop :=
  Contract.taAppend f ∧ ∀ h a b c, KeepsSeen (sees · h) (f a b c)

/-- `ta_asprintf` (`Contract.taAsprintf`). -/
def taAsprintf (f : Ptr → Ptr → List VArg → M Ptr) : Prop :=
  Contract.taAsprintf f ∧ ∀ h a b c, KeepsSeen (sees · h) (f a b c)

/-- `av_dict_get` (`Contract.avDictGet`). -/
def avDictGet (dicts : Ptr → Dict → Prop) (ents : Ptr → Dict → Nat → Ptr → Prop)
    (f : Ptr → Ptr → Ptr → I32 → M Ptr) : Prop :=
  Contract.avDictGet dicts ents f ∧ ∀ h a b c d, KeepsSeen (sees · h) (f a b c d)

/-- `av_dict_set` (`Contract.avDictSet`). -/
def avDictSet (dicts : Ptr → Dict → Prop) (f : Ptr → Ptr → Ptr → I32 → M I32) : Prop :=
  Contract.avDictSet dicts f ∧ ∀ h a b c d, KeepsSeen (sees · h) (f a b c d)

/-- `av_dict_free` (`Contract.avDictFree`). -/
def avDictFree (dicts : Ptr → Dict → Prop) (f : Ptr → M Unit) : Prop :=
  Contract.avDictFree dicts f ∧ ∀ h a, KeepsSeen (sees · h) (f a)

theorem strncasecmp_still (f : Ptr → Ptr → U64 → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize → Aeneas.Std.Result Aeneas.Std.I32) :
    strncasecmp (H := H) Host.Seen.Still f g ↔ Contract.strncasecmp f g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem strcasecmp_still (f : Ptr → Ptr → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result Aeneas.Std.I32) :
    strcasecmp (H := H) Host.Seen.Still f g ↔ Contract.strcasecmp f g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem strstr_still (f : Ptr → Ptr → M Ptr) :
    strstr (H := H) Host.Seen.Still f ↔ Contract.strstr f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem strtoll_still {S : Type} (value : S → Aeneas.Std.I64) (consumed : S → Aeneas.Std.Usize)
    (f : Ptr → Ptr → I32 → M I64) (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.Result S) :
    strtoll (H := H) Host.Seen.Still value consumed f g ↔ Contract.strtoll value consumed f g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem avLog2_still (f : U32 → M I32) (g : Aeneas.Std.U32 → Aeneas.Std.Result Aeneas.Std.U32) :
    avLog2 (H := H) Host.Seen.Still f g ↔ Contract.avLog2 f g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ => trivial⟩⟩
theorem memrchr_still (f : Ptr → I32 → U64 → M Ptr)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.U8 → Aeneas.Std.Usize → Aeneas.Std.Result (Option Aeneas.Std.Usize)) :
    memrchr (H := H) Host.Seen.Still f g ↔ Contract.memrchr f g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem snprintfLld_still (f : Ptr → U64 → Ptr → List VArg → M I32) :
    snprintfLld (H := H) Host.Seen.Still f ↔ Contract.snprintfLld f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem taAppend_still (f : Ptr → Ptr → List VArg → M Ptr) :
    taAppend (H := H) Host.Seen.Still f ↔ Contract.taAppend f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem taAsprintf_still (f : Ptr → Ptr → List VArg → M Ptr) :
    taAsprintf (H := H) Host.Seen.Still f ↔ Contract.taAsprintf f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem avDictGet_still (dicts : Ptr → Dict → Prop) (ents : Ptr → Dict → Nat → Ptr → Prop)
    (f : Ptr → Ptr → Ptr → I32 → M Ptr) :
    avDictGet (H := H) Host.Seen.Still dicts ents f ↔ Contract.avDictGet dicts ents f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem avDictSet_still (dicts : Ptr → Dict → Prop) (f : Ptr → Ptr → Ptr → I32 → M I32) :
    avDictSet (H := H) Host.Seen.Still dicts f ↔ Contract.avDictSet dicts f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩
theorem avDictFree_still (dicts : Ptr → Dict → Prop) (f : Ptr → M Unit) :
    avDictFree (H := H) Host.Seen.Still dicts f ↔ Contract.avDictFree dicts f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ => trivial⟩⟩

end Contract.Seen

namespace Host.Seen

variable {H : Type} (sees : Nat → H → Prop)

/-- `av_free` of an object of FFmpeg's (`Host.avFree`). -/
def avFree (f : Ptr → M Unit) : Prop :=
  Host.avFree f ∧ ∀ h a, KeepsSeen (sees · h) (f a)

/-- `av_free` of a text (`Host.avFreeText`). -/
def avFreeText (f : Ptr → M Unit) : Prop :=
  Host.avFreeText f ∧ ∀ h a, KeepsSeen (sees · h) (f a)

/-- `av_free` of either (`Host.avFreeEither`). -/
def avFreeEither (f : Ptr → M Unit) : Prop :=
  Host.avFreeEither f ∧ ∀ h a, KeepsSeen (sees · h) (f a)

/-- `av_aes_alloc` (`Host.aesAlloc`). -/
def aesAlloc (blank : Ptr → Prop) (f : M Ptr) : Prop :=
  Host.aesAlloc blank f ∧ ∀ h, KeepsSeen (sees · h) f

/-- `av_aes_init` (`Host.aesInit`). -/
def aesInit {κ : Type} (blank : Ptr → Prop) (ciphers : Ptr → κ → Prop) (f : Ptr → Ptr → I32 → I32 → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.Result (Option κ)) : Prop :=
  Host.aesInit blank ciphers f g ∧ ∀ h a b c d, KeepsSeen (sees · h) (f a b c d)

theorem avFree_still (f : Ptr → M Unit) :
    avFree (H := H) Still f ↔ Host.avFree f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ => trivial⟩⟩
theorem avFreeText_still (f : Ptr → M Unit) :
    avFreeText (H := H) Still f ↔ Host.avFreeText f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ => trivial⟩⟩
theorem avFreeEither_still (f : Ptr → M Unit) :
    avFreeEither (H := H) Still f ↔ Host.avFreeEither f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ => trivial⟩⟩
theorem aesAlloc_still (blank : Ptr → Prop) (f : M Ptr) :
    aesAlloc (H := H) Still blank f ↔ Host.aesAlloc blank f :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ => trivial⟩⟩
theorem aesInit_still {κ : Type} (blank : Ptr → Prop) (ciphers : Ptr → κ → Prop) (f : Ptr → Ptr → I32 → I32 → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.Result (Option κ)) :
    aesInit (H := H) Still blank ciphers f g ↔ Host.aesInit blank ciphers f g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩

end Host.Seen

end Equiv
