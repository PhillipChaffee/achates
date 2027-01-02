import Equiv.HostSeenMore
import StreamEquiv.World

/-!
# Contracts of calls that make or free memory, for a world that goes on

`Equiv/HostSeenWorld.lean` and `HostSeenWorldMore.lean` have a world for the
contracts whose calls only answer. Those here make blocks or free them: the
functions of `World.lean` keep the contracts for every relation between the
number of the world and the port's state, for none of them asks the world or
changes its number.
-/

namespace Equiv.OneWorld
open Achates Equiv rmpv_stream Equiv.StreamGen Aeneas.Std

set_option linter.concreteInstances false

variable (sees : Nat → Unit → Prop)

theorem close_seen : Host.Seen.avioClose sees named cAvioClose host1.avio_close := by
  intro m h c k hw _ hc
  exact gives (a := 0) (m' := dropped m c) rfl rfl ⟨⟨dropped_freed hc, rfl⟩, hw⟩

theorem list_seen : Host.Seen.strList sees (adds nameList) host1.mp_get_lavf_protocols := by
  intro m h hw hp
  exact gives (a := .obj m.blocks.size 0) (m' := more m (nameList m.blocks.size)) rfl rfl ⟨names_made m hp, hw⟩

/-- `struct demux_opts` up to its `meta_cp`, which points to an empty text. -/
def demuxOpts (ctx : Ptr) (n : Nat) : List Block :=
  [heap (parentOf ctx) (zeros 152 ++ CVal.encode (Ptr.obj (n + 1) 0)), heap (some n) (([0#u8].map byte).toArray)]

theorem metaCp_seen (conf : Ptr) :
    Host.Seen.configMetaCp sees conf named (fun ctx _ _ => adds (demuxOpts ctx)) host1.get_meta_cp := by
  intro m h tp gp gl hw _ _
  have h8 := Loop.size_encode_ptr (.obj (m.blocks.size + 1) 0)
  have hq : FieldIs (more m (demuxOpts tp m.blocks.size)) (.obj m.blocks.size 0) (152 : Nat) Ptr (.obj (m.blocks.size + 1) 0) :=
    more_field (j := 0) rfl rfl (by simp [heap, zeros, Loop.size_encode_ptr]; decide) (.inr ⟨by decide, by dsimp only [heap]; decide⟩) (by
      have : (heap (parentOf tp) (zeros 152 ++ CVal.encode (Ptr.obj (m.blocks.size + 1) 0))).data.extract 152 (152 + CVal.size Ptr) =
          CVal.encode (Ptr.obj (m.blocks.size + 1) 0) := by
        show (zeros 152 ++ CVal.encode (Ptr.obj (m.blocks.size + 1) 0)).extract 152 160 = _
        rw [Array.extract_append]; simp [h8, zeros]
      rw [this]; exact Loop.decode_encode_obj _ _)
  exact gives (a := .obj m.blocks.size 0) (m' := more m (demuxOpts tp m.blocks.size)) rfl rfl
    ⟨⟨more_kept, more_tree ⟨rfl, rfl, rfl, rfl⟩ (by simp [heap]), _, ⟨_, _, rfl, by omega⟩, hq, more_text (j := 1) rfl rfl rfl⟩, hw⟩

end Equiv.OneWorld
