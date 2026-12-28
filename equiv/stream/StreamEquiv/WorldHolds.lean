import StreamEquiv.OpAll
import StreamEquiv.World

/-!
# The contracts hold together

`OpHost` and `IoHost` list what the closed theorems of `stream/` assume of libc, FFmpeg and mpv's host. This proves all of it of one
world, that of `World.lean`: one naming, one memory, one state. So no two of these assumptions contradict one another.

The world is small. No file is there, a network stream opens and gives the byte `x` for ever, no option is set. Four calls are
undefined in it (`snprintf`, `strtol`, `m_option_parse`, `av_aes_init`), and a contract holds of an undefined call, so of these four it says
nothing. `WorldRun.lean` shows runs that meet none of them.
-/

set_option maxRecDepth 8192

namespace Equiv.OneWorld
open Achates Equiv rmpv_stream Equiv.StreamGen
open Aeneas.Std (Result)

/-! ### All contracts at once -/

theorem ok_inj {α : Type} {a b : α} (h : (Result.ok a) = .ok b) : a = b := by simpa using h

/-- The names of the world. No key is set, since the cipher is left undefined. -/
def wd0 : StreamGen.World := ⟨named, fun _ => noCalls, fun _ _ => False⟩

theorem io_world : IoHost wd0 host1 where
  read_fn m h info buf s n hw _ := gives (a := neg1) rfl rfl
    ⟨rfl, by decide, by show (-1 : Int) ≤ _; omega, rfl, unchangedIn_refl _ _, region_nil hw, rfl⟩
  seek_fn _ _ _ _ := gives (a := neg1) rfl rfl ⟨unchanged_refl _, rfl⟩
  size_fn _ _ _ := gives (a := neg1) rfl rfl ⟨unchanged_refl _, rfl⟩
  fstat _ _ _ _ _ := gives (a := neg1) rfl rfl ⟨unchangedIn_refl _ _, by decide, nofun⟩
  mp_cancel_get_fd _ _ _ _ _ := gives (a := neg1) rfl rfl ⟨unchanged_refl _, rfl⟩
  mp_cancel_wait _ _ _ _ _ := gives (a := false) rfl rfl ⟨unchanged_refl _, rfl⟩
  mp_cancel_test _ _ _ _ _ := gives (a := false) rfl rfl ⟨unchanged_refl _, rfl⟩
  mp_msg _ _ _ _ _ _ _ _ _ _ _ := gives (a := ()) rfl rfl (unchanged_refl _)
  poll _ _ _ _ _ _ _ _ _ _ _ h := gives (a := 0) rfl rfl ⟨unchangedIn_refl _ _, 0, h, by decide⟩
  read m h fd buf s len hw h0 _ := gives (a := neg1) rfl rfl
    ⟨by rfl, by decide, by show (-1 : Int) ≤ _; omega, rfl, unchangedIn_refl _ _, region_nil hw, rfl⟩
  lseek _ _ _ _ := gives (a := neg1) rfl rfl ⟨unchanged_refl _, rfl⟩
  write _ _ _ _ _ _ _ h0 _ := gives (a := neg1) rfl rfl ⟨unchanged_refl _, by decide, by decide, by show (-1 : Int) ≤ _; omega⟩
  avio_read_partial := partial_ok
  avio_seek _ _ _ _ _ _ := gives (a := neg1) rfl rfl ⟨unchangedIn_refl _ _, rfl⟩
  avio_size _ _ _ _ _ := gives (a := neg1) rfl rfl ⟨unchanged_refl _, rfl⟩
  avio_write _ _ _ _ _ _ _ _ _ _ _ := gives (a := ()) rfl rfl (unchangedIn_refl _ _)
  avio_flush := flush_ok
  av_aes_crypt _ _ _ _ _ _ h := h.elim
  keyed _ := id

/-- One world in which every contract the closed theorems take holds. -/
theorem all_contracts : OpHost wd0 host1 IsDict IsEntry (fun p => p = cancelAt) (fun _ => True) (fun _ _ => False) live where
  io := io_world
  names_kept _ _ h := h.2
  null _ h := h.1 rfl
  ciphers_kept _ _ h := h
  no_opts := .inl ⟨rfl, rfl⟩
  global_log _ _ := ⟨_, rfl⟩
  null_log _ := ⟨_, rfl⟩
  free _ _ := ⟨_, rfl⟩
  ring _ _ _ h := by cases ok_inj h; decide
  getenv_small _ _ _ _ h := by cases ok_inj h
  doubles := ⟨fun _ _ _ h => ⟨(), by simp only [host1, gtZero, h]⟩, fun _ _ _ h => ⟨(), by simp only [host1, micros, h]⟩⟩
  lines _ _ _ _ h := by cases ok_inj h; decide
  path _ _ _ _ _ h := by cases ok_inj h; decide
  live := ⟨fun h => ⟨(), by rw [h.1]; rfl, h⟩, fun h => ⟨(), by rw [h.2]; rfl⟩, fun h _ => h, fun h _ => h⟩
  texts _ _ _ _ _ h := by cases ok_inj h
  c_mp_cancel_new_mp_cancel_new_child _ _ _ _ _ _ := gives (a := cancelAt) rfl rfl ⟨unchanged_refl _, decode_encode_fn _, ⟨nofun, decode_encode_fn _⟩, rfl⟩
  c_mp_cancel_set_cb m _ _ _ _ _ := ⟨m, rfl, unchanged_refl _⟩
  c_mp_cancel_set_parent_mp_cancel_new_child m _ _ _ _ _ _ _ := ⟨m, rfl, unchanged_refl _⟩
  c_mp_streamcb_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ := gives (a := false) rfl rfl ⟨unchangedIn_refl _ _, rfl, nofun⟩
  c_av_free := free_ok
  c_close _ _ _ := gives (a := 0) rfl rfl (unchanged_refl _)
  c_avio_close := close_ok
  c_mp_get_lavf_demuxers := list_ok
  c_mp_get_lavf_protocols := list_ok
  c_av_dict_free := dict_free
  c_av_dict_get := dict_get
  c_av_dict_set := dict_set
  c_av_opt_get _ _ _ _ _ _ _ _ _ _ := gives (a := neg1) rfl rfl ⟨by decide, unchangedIn_refl _ _⟩
  c_avio_open2 := open_ok
  c_mp_get_config_group_get_stream_opts := config_ok
  c_mp_get_config_group_get_access_references := refs_ok
  c_mp_get_config_group_get_network_opts := network_ok
  c_mp_get_config_group_get_stream_lavf_avopts := avopts_ok
  c_mp_get_user_path := path_ok
  c_mp_log_new := log_ok
  c_mp_msg_set_max_level _ _ _ _ _ := gives (a := ()) rfl rfl (unchanged_refl _)
  c_snprintf _ _ _ _ _ _ _ _ _ _ := undefined _ _ _
  c_strncasecmp := ncasecmp_ok
  c_ta_asprintf := asprintf_ok
  c_ta_talloc_asprintf_append := append_ok
  c_ta_talloc_asprintf_append_buffer := append_ok
  c_close_fn _ _ _ := gives (a := ()) rfl rfl (unchanged_refl _)
  c_m_option_parse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := undefined _ _ _
  c___errno_location m := ⟨_, rfl⟩
  c_strncasecmp_misc := ncasecmp_ok
  c_fcntl_fcntl_getfd _ _ _ := gives (a := neg1) rfl rfl ⟨unchanged_refl _, rfl⟩
  c_fcntl_fcntl_getfl _ _ _ := gives (a := neg1) rfl rfl ⟨unchanged_refl _, rfl⟩
  c_fcntl_fcntl_setfl _ _ _ _ := gives (a := neg1) rfl rfl (unchanged_refl _)
  c_fstatfs _ _ _ _ _ := gives (a := neg1) rfl rfl ⟨unchangedIn_refl _ _, by decide, nofun⟩
  c_lseek_lseek_end _ _ _ := gives (a := neg1) rfl rfl ⟨unchanged_refl _, rfl⟩
  c_mp_cancel_new_mp_cancel_new _ := ⟨aCancel, (), rfl, fun m _ _ => ⟨cancelAt, m, rfl, unchanged_refl _, decode_encode_fn _, ⟨nofun, decode_encode_fn _⟩, rfl⟩⟩
  c_mp_cancel_set_parent_mp_cancel_set_parent _ _ _ := ⟨(), rfl, fun m _ _ _ _ _ => ⟨m, rfl, unchanged_refl _⟩⟩
  c_mp_strerror_buf := strerror_ok
  c_open := openPath_ok
  c_strstr := strstr_ok
  c_strtol _ _ _ _ _ _ _ := undefined _ _ _
  c_av_aes_alloc m := ⟨_, m, rfl, unchanged_refl _, nofun, nofun, decode_encode_fn _, trivial⟩
  c_av_aes_init _ _ _ _ _ _ _ := undefined _ _ _
  c_getenv m _ _ _ _ _ := gives (a := .null) rfl rfl ⟨grew_refl m, rfl⟩

/-- info: 'Equiv.OneWorld.all_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_contracts

end Equiv.OneWorld
