import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Stream

/-- C function `Stream.Stream_aes_ctr_c.fill_buffer`. -/
class Ext.Stream_Stream_aes_ctr_c_fill_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Stream.Stream_aes_ctr_c.get_size`. -/
class Ext.Stream_Stream_aes_ctr_c_get_size where
  call : Ptr → M I64

/-- C function `Stream.Stream_aes_ctr_c.open2`. -/
class Ext.Stream_Stream_aes_ctr_c_open2 where
  call : Ptr → Ptr → M I32

/-- C function `Stream.Stream_aes_ctr_c.s_close`. -/
class Ext.Stream_Stream_aes_ctr_c_s_close where
  call : Ptr → M Unit

/-- C function `Stream.Stream_aes_ctr_c.seek`. -/
class Ext.Stream_Stream_aes_ctr_c_seek where
  call : Ptr → I64 → M I32

/-- C function `Stream.Stream_avdevice_c.open_f`. -/
class Ext.Stream_Stream_avdevice_c_open_f where
  call : Ptr → M I32

/-- C function `Stream.Stream_bstr_c.bs_fill_buffer`. -/
class Ext.Stream_Stream_bstr_c_bs_fill_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Stream.Stream_bstr_c.bs_get_size`. -/
class Ext.Stream_Stream_bstr_c_bs_get_size where
  call : Ptr → M I64

/-- C function `Stream.Stream_bstr_c.bs_seek`. -/
class Ext.Stream_Stream_bstr_c_bs_seek where
  call : Ptr → I64 → M I32

/-- C function `Stream.Stream_cb_c.fill_buffer`. -/
class Ext.Stream_Stream_cb_c_fill_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Stream.Stream_cb_c.get_size`. -/
class Ext.Stream_Stream_cb_c_get_size where
  call : Ptr → M I64

/-- C function `Stream.Stream_cb_c.open_cb`. -/
class Ext.Stream_Stream_cb_c_open_cb where
  call : Ptr → M I32

/-- C function `Stream.Stream_cb_c.s_close`. -/
class Ext.Stream_Stream_cb_c_s_close where
  call : Ptr → M Unit

/-- C function `Stream.Stream_cb_c.seek`. -/
class Ext.Stream_Stream_cb_c_seek where
  call : Ptr → I64 → M I32

/-- C function `Stream.Stream_concat_c.fill_buffer`. -/
class Ext.Stream_Stream_concat_c_fill_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Stream.Stream_concat_c.get_size`. -/
class Ext.Stream_Stream_concat_c_get_size where
  call : Ptr → M I64

/-- C function `Stream.Stream_concat_c.open2`. -/
class Ext.Stream_Stream_concat_c_open2 where
  call : Ptr → Ptr → M I32

/-- C function `Stream.Stream_concat_c.s_close`. -/
class Ext.Stream_Stream_concat_c_s_close where
  call : Ptr → M Unit

/-- C function `Stream.Stream_concat_c.seek`. -/
class Ext.Stream_Stream_concat_c_seek where
  call : Ptr → I64 → M I32

/-- C function `Stream.Stream_edl_c.s_open`. -/
class Ext.Stream_Stream_edl_c_s_open where
  call : Ptr → M I32

/-- C function `Stream.Stream_env_c.open2`. -/
class Ext.Stream_Stream_env_c_open2 where
  call : Ptr → Ptr → M I32

/-- C function `Stream.Stream_file_c.fill_buffer`. -/
class Ext.Stream_Stream_file_c_fill_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Stream.Stream_file_c.get_size`. -/
class Ext.Stream_Stream_file_c_get_size where
  call : Ptr → M I64

/-- C function `Stream.Stream_file_c.open_f`. -/
class Ext.Stream_Stream_file_c_open_f where
  call : Ptr → Ptr → M I32

/-- C function `Stream.Stream_file_c.s_close`. -/
class Ext.Stream_Stream_file_c_s_close where
  call : Ptr → M Unit

/-- C function `Stream.Stream_file_c.seek`. -/
class Ext.Stream_Stream_file_c_seek where
  call : Ptr → I64 → M I32

/-- C function `Stream.Stream_file_c.write_buffer`. -/
class Ext.Stream_Stream_file_c_write_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Stream.Stream_lavf_c.close_f`. -/
class Ext.Stream_Stream_lavf_c_close_f where
  call : Ptr → M Unit

/-- C function `Stream.Stream_lavf_c.control`. -/
class Ext.Stream_Stream_lavf_c_control where
  call : Ptr → I32 → Ptr → M I32

/-- C function `Stream.Stream_lavf_c.fill_buffer`. -/
class Ext.Stream_Stream_lavf_c_fill_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Stream.Stream_lavf_c.get_safe_protocols`. -/
class Ext.Stream_Stream_lavf_c_get_safe_protocols where
  call : M Ptr

/-- C function `Stream.Stream_lavf_c.get_size`. -/
class Ext.Stream_Stream_lavf_c_get_size where
  call : Ptr → M I64

/-- C function `Stream.Stream_lavf_c.get_unsafe_protocols`. -/
class Ext.Stream_Stream_lavf_c_get_unsafe_protocols where
  call : M Ptr

/-- C function `Stream.Stream_lavf_c.open_f`. -/
class Ext.Stream_Stream_lavf_c_open_f where
  call : Ptr → M I32

/-- C function `Stream.Stream_lavf_c.seek`. -/
class Ext.Stream_Stream_lavf_c_seek where
  call : Ptr → I64 → M I32

/-- C function `Stream.Stream_lavf_c.write_buffer`. -/
class Ext.Stream_Stream_lavf_c_write_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Stream.Stream_memory_c.open2`. -/
class Ext.Stream_Stream_memory_c_open2 where
  call : Ptr → Ptr → M I32

/-- C function `Stream.Stream_mf_c.mf_stream_open`. -/
class Ext.Stream_Stream_mf_c_mf_stream_open where
  call : Ptr → M I32

/-- C function `Stream.Stream_mpv_c.open_mpv`. -/
class Ext.Stream_Stream_mpv_c_open_mpv where
  call : Ptr → M I32

/-- C function `Stream.Stream_null_c.open_s`. -/
class Ext.Stream_Stream_null_c_open_s where
  call : Ptr → M I32

/-- C function `Stream.Stream_slice_c.fill_buffer`. -/
class Ext.Stream_Stream_slice_c_fill_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Stream.Stream_slice_c.get_size`. -/
class Ext.Stream_Stream_slice_c_get_size where
  call : Ptr → M I64

/-- C function `Stream.Stream_slice_c.open2`. -/
class Ext.Stream_Stream_slice_c_open2 where
  call : Ptr → Ptr → M I32

/-- C function `Stream.Stream_slice_c.s_close`. -/
class Ext.Stream_Stream_slice_c_s_close where
  call : Ptr → M Unit

/-- C function `Stream.Stream_slice_c.seek`. -/
class Ext.Stream_Stream_slice_c_seek where
  call : Ptr → I64 → M I32

/-- C function `__errno_location`. -/
class Ext.«__errno_location» where
  call : M Ptr

/-- C function `av_aes_alloc`. -/
class Ext.av_aes_alloc where
  call : M Ptr

/-- C function `av_aes_crypt`. -/
class Ext.av_aes_crypt where
  call : Ptr → Ptr → Ptr → I32 → Ptr → I32 → M Unit

/-- C function `av_aes_init`. -/
class Ext.av_aes_init where
  call : Ptr → Ptr → I32 → I32 → M I32

/-- C function `av_dict_free`. -/
class Ext.av_dict_free where
  call : Ptr → M Unit

/-- C function `av_dict_set`. -/
class Ext.av_dict_set where
  call : Ptr → Ptr → Ptr → I32 → M I32

/-- C function `av_free`. -/
class Ext.av_free where
  call : Ptr → M Unit

/-- C function `av_opt_get`. -/
class Ext.av_opt_get where
  call : Ptr → Ptr → I32 → Ptr → M I32

/-- C function `av_opt_set`. -/
class Ext.av_opt_set where
  call : Ptr → Ptr → Ptr → I32 → M I32

/-- C function `avio_close`. -/
class Ext.avio_close where
  call : Ptr → M I32

/-- C function `avio_flush`. -/
class Ext.avio_flush where
  call : Ptr → M Unit

/-- C function `avio_open2`. -/
class Ext.avio_open2 where
  call : Ptr → Ptr → I32 → Ptr → Ptr → M I32

/-- C function `avio_read_partial`. -/
class Ext.avio_read_partial where
  call : Ptr → Ptr → I32 → M I32

/-- C function `avio_seek`. -/
class Ext.avio_seek where
  call : Ptr → I64 → I32 → M I64

/-- C function `avio_seek_time`. -/
class Ext.avio_seek_time where
  call : Ptr → I32 → I64 → I32 → M I64

/-- C function `avio_size`. -/
class Ext.avio_size where
  call : Ptr → M I64

/-- C function `avio_write`. -/
class Ext.avio_write where
  call : Ptr → Ptr → I32 → M Unit

/-- C function `bstr_case_startswith`. -/
class Ext.bstr_case_startswith where
  call : Agg → Agg → M Bool

/-- C function `bstr_decode_hex`. -/
class Ext.bstr_decode_hex where
  call : Ptr → Agg → Ptr → M Bool

/-- C function `bstr_eatstart`. -/
class Ext.bstr_eatstart where
  call : Ptr → Agg → M Bool

/-- C function `bstr_find`. -/
class Ext.bstr_find where
  call : Agg → Agg → M I32

/-- C function `bstr_splice`. -/
class Ext.bstr_splice where
  call : Agg → I32 → I32 → M Agg

/-- C function `bstr_split_tok`. -/
class Ext.bstr_split_tok where
  call : Agg → Ptr → Ptr → Ptr → M Bool

/-- C function `bstr_splitchar`. -/
class Ext.bstr_splitchar where
  call : Agg → Ptr → I8 → M Agg

/-- C function `bstr_strip`. -/
class Ext.bstr_strip where
  call : Agg → M Agg

/-- C function `bstr_strip_linebreaks`. -/
class Ext.bstr_strip_linebreaks where
  call : Agg → M Agg

/-- C function `bstr_xappend`. -/
class Ext.bstr_xappend where
  call : Ptr → Ptr → Agg → M Unit

/-- C function `bstr_xappend_asprintf`. -/
class Ext.bstr_xappend_asprintf where
  call : Ptr → Ptr → Ptr → List VArg → M I32

/-- C function `bstrcasecmp`. -/
class Ext.bstrcasecmp where
  call : Agg → Agg → M I32

/-- C function `bstrcmp`. -/
class Ext.bstrcmp where
  call : Agg → Agg → M I32

/-- C function `bstrtoll`. -/
class Ext.bstrtoll where
  call : Agg → Ptr → I32 → M I64

/-- C function `close`. -/
class Ext.close where
  call : I32 → M I32

/-- C function `fcntl`. -/
class Ext.fcntl where
  call : I32 → I32 → List VArg → M I32

/-- C function `fstat`. -/
class Ext.fstat where
  call : I32 → Ptr → M I32

/-- C function `fstatfs`. -/
class Ext.fstatfs where
  call : I32 → Ptr → M I32

/-- C function `getenv`. -/
class Ext.getenv where
  call : Ptr → M Ptr

/-- C function `lseek`. -/
class Ext.lseek where
  call : I32 → I64 → I32 → M I64

/-- C function `m_option_parse`. -/
class Ext.m_option_parse where
  call : Ptr → Ptr → Agg → Agg → Ptr → M I32

/-- C function `mp_avdict_print_unset`. -/
class Ext.mp_avdict_print_unset where
  call : Ptr → I32 → Ptr → M Unit

/-- C function `mp_cancel_get_fd`. -/
class Ext.mp_cancel_get_fd where
  call : Ptr → M I32

/-- C function `mp_cancel_new`. -/
class Ext.mp_cancel_new where
  call : Ptr → M Ptr

/-- C function `mp_cancel_set_cb`. -/
class Ext.mp_cancel_set_cb where
  call : Ptr → Ptr → Ptr → M Unit

/-- C function `mp_cancel_set_parent`. -/
class Ext.mp_cancel_set_parent where
  call : Ptr → Ptr → M Unit

/-- C function `mp_cancel_test`. -/
class Ext.mp_cancel_test where
  call : Ptr → M Bool

/-- C function `mp_cancel_wait`. -/
class Ext.mp_cancel_wait where
  call : Ptr → F64 → M Bool

/-- C function `mp_charset_guess`. -/
class Ext.mp_charset_guess where
  call : Ptr → Ptr → Agg → Ptr → I32 → M Ptr

/-- C function `mp_charset_is_utf8`. -/
class Ext.mp_charset_is_utf8 where
  call : Ptr → M Bool

/-- C function `mp_get_config_group`. -/
class Ext.mp_get_config_group where
  call : Ptr → Ptr → Ptr → M Ptr

/-- C function `mp_get_lavf_demuxers`. -/
class Ext.mp_get_lavf_demuxers where
  call : M Ptr

/-- C function `mp_get_lavf_protocols`. -/
class Ext.mp_get_lavf_protocols where
  call : M Ptr

/-- C function `mp_get_user_path`. -/
class Ext.mp_get_user_path where
  call : Ptr → Ptr → Ptr → M Ptr

/-- C function `mp_iconv_to_utf8`. -/
class Ext.mp_iconv_to_utf8 where
  call : Ptr → Agg → Ptr → I32 → M Agg

/-- C function `mp_is_url`. -/
class Ext.mp_is_url where
  call : Agg → M Bool

/-- C function `mp_log_new`. -/
class Ext.mp_log_new where
  call : Ptr → Ptr → Ptr → M Ptr

/-- C function `mp_msg`. -/
class Ext.mp_msg where
  call : Ptr → I32 → Ptr → List VArg → M Unit

/-- C function `mp_msg_set_max_level`. -/
class Ext.mp_msg_set_max_level where
  call : Ptr → I32 → M Unit

/-- C function `mp_round_next_power_of_2`. -/
class Ext.mp_round_next_power_of_2 where
  call : U32 → M U32

/-- C function `mp_set_avdict`. -/
class Ext.mp_set_avdict where
  call : Ptr → Ptr → M Unit

/-- C function `mp_split_proto`. -/
class Ext.mp_split_proto where
  call : Agg → Ptr → M Agg

/-- C function `mp_streamcb_lookup`. -/
class Ext.mp_streamcb_lookup where
  call : Ptr → Ptr → Ptr → Ptr → M Bool

/-- C function `mp_strerror_buf`. -/
class Ext.mp_strerror_buf where
  call : Ptr → U64 → I32 → M Ptr

/-- C function `mp_tags_set_bstr`. -/
class Ext.mp_tags_set_bstr where
  call : Ptr → Agg → Agg → M Unit

/-- C function `open`. -/
class Ext.«open» where
  call : Ptr → I32 → List VArg → M I32

/-- C function `poll`. -/
class Ext.poll where
  call : Ptr → U64 → I32 → M I32

/-- C function `read`. -/
class Ext.read where
  call : I32 → Ptr → U64 → M I64

/-- C function `snprintf`. -/
class Ext.snprintf where
  call : Ptr → U64 → Ptr → List VArg → M I32

/-- C function `strncasecmp`. -/
class Ext.strncasecmp where
  call : Ptr → Ptr → U64 → M I32

/-- C function `strstr`. -/
class Ext.strstr where
  call : Ptr → Ptr → M Ptr

/-- C function `strtol`. -/
class Ext.strtol where
  call : Ptr → Ptr → I32 → M I64

/-- C function `ta_asprintf`. -/
class Ext.ta_asprintf where
  call : Ptr → Ptr → List VArg → M Ptr

/-- C function `ta_talloc_asprintf_append`. -/
class Ext.ta_talloc_asprintf_append where
  call : Ptr → Ptr → List VArg → M Ptr

/-- C function `ta_talloc_asprintf_append_buffer`. -/
class Ext.ta_talloc_asprintf_append_buffer where
  call : Ptr → Ptr → List VArg → M Ptr

/-- C function `write`. -/
class Ext.write where
  call : I32 → Ptr → U64 → M I64

end Stream
