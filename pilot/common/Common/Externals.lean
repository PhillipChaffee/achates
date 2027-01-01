import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Common

/-- C function `Common.Encode_lavc_c.encoder_destroy`. -/
class Ext.Common_Encode_lavc_c_encoder_destroy where
  call : Ptr → M Unit

/-- C function `Common.Stats_c.stats_ctx_destroy`. -/
class Ext.Common_Stats_c_stats_ctx_destroy where
  call : Ptr → M Unit

/-- C function `Common.Stats_c.stats_destroy`. -/
class Ext.Common_Stats_c_stats_destroy where
  call : Ptr → M Unit

/-- C function `Options.M_option_c.copy_str_list`. -/
class Ext.Options_M_option_c_copy_str_list where
  call : Ptr → Ptr → Ptr → M Unit

/-- C function `Options.M_option_c.free_str_list`. -/
class Ext.Options_M_option_c_free_str_list where
  call : Ptr → M Unit

/-- C function `__errno_location`. -/
class Ext.«__errno_location» where
  call : M Ptr

/-- C function `abs`. -/
class Ext.abs where
  call : I32 → M I32

/-- C function `av_codec_get_id`. -/
class Ext.av_codec_get_id where
  call : Ptr → U32 → M U32

/-- C function `av_codec_is_decoder`. -/
class Ext.av_codec_is_decoder where
  call : Ptr → M I32

/-- C function `av_codec_is_encoder`. -/
class Ext.av_codec_is_encoder where
  call : Ptr → M I32

/-- C function `av_codec_iterate`. -/
class Ext.av_codec_iterate where
  call : Ptr → M Ptr

/-- C function `av_cpu_count`. -/
class Ext.av_cpu_count where
  call : M I32

/-- C function `av_d2q`. -/
class Ext.av_d2q where
  call : F64 → I32 → M Agg

/-- C function `av_default_item_name`. -/
class Ext.av_default_item_name where
  call : Ptr → M Ptr

/-- C function `av_demuxer_iterate`. -/
class Ext.av_demuxer_iterate where
  call : Ptr → M Ptr

/-- C function `av_dict_free`. -/
class Ext.av_dict_free where
  call : Ptr → M Unit

/-- C function `av_dict_get`. -/
class Ext.av_dict_get where
  call : Ptr → Ptr → Ptr → I32 → M Ptr

/-- C function `av_dict_set`. -/
class Ext.av_dict_set where
  call : Ptr → Ptr → Ptr → I32 → M I32

/-- C function `av_free`. -/
class Ext.av_free where
  call : Ptr → M Unit

/-- C function `av_gcd`. -/
class Ext.av_gcd where
  call : I64 → I64 → M I64

/-- C function `av_get_profile_name`. -/
class Ext.av_get_profile_name where
  call : Ptr → I32 → M Ptr

/-- C function `av_guess_codec`. -/
class Ext.av_guess_codec where
  call : Ptr → Ptr → Ptr → Ptr → I32 → M U32

/-- C function `av_guess_format`. -/
class Ext.av_guess_format where
  call : Ptr → Ptr → Ptr → M Ptr

/-- C function `av_interleaved_write_frame`. -/
class Ext.av_interleaved_write_frame where
  call : Ptr → Ptr → M I32

/-- C function `av_log2`. -/
class Ext.av_log2 where
  call : U32 → M I32

/-- C function `av_log_set_callback`. -/
class Ext.av_log_set_callback where
  call : Ptr → M Unit

/-- C function `av_mallocz`. -/
class Ext.av_mallocz where
  call : U64 → M Ptr

/-- C function `av_muxer_iterate`. -/
class Ext.av_muxer_iterate where
  call : Ptr → M Ptr

/-- C function `av_opt_next`. -/
class Ext.av_opt_next where
  call : Ptr → Ptr → M Ptr

/-- C function `av_opt_set`. -/
class Ext.av_opt_set where
  call : Ptr → Ptr → Ptr → I32 → M I32

/-- C function `av_packet_alloc`. -/
class Ext.av_packet_alloc where
  call : M Ptr

/-- C function `av_packet_clone`. -/
class Ext.av_packet_clone where
  call : Ptr → M Ptr

/-- C function `av_packet_free`. -/
class Ext.av_packet_free where
  call : Ptr → M Unit

/-- C function `av_packet_rescale_ts`. -/
class Ext.av_packet_rescale_ts where
  call : Ptr → Agg → Agg → M Unit

/-- C function `av_packet_unref`. -/
class Ext.av_packet_unref where
  call : Ptr → M Unit

/-- C function `av_reduce`. -/
class Ext.av_reduce where
  call : Ptr → Ptr → I64 → I64 → I64 → M I32

/-- C function `av_strdup`. -/
class Ext.av_strdup where
  call : Ptr → M Ptr

/-- C function `av_strerror`. -/
class Ext.av_strerror where
  call : I32 → Ptr → U64 → M I32

/-- C function `av_version_info`. -/
class Ext.av_version_info where
  call : M Ptr

/-- C function `av_write_trailer`. -/
class Ext.av_write_trailer where
  call : Ptr → M I32

/-- C function `avcodec_alloc_context3`. -/
class Ext.avcodec_alloc_context3 where
  call : Ptr → M Ptr

/-- C function `avcodec_descriptor_get`. -/
class Ext.avcodec_descriptor_get where
  call : U32 → M Ptr

/-- C function `avcodec_descriptor_get_by_name`. -/
class Ext.avcodec_descriptor_get_by_name where
  call : Ptr → M Ptr

/-- C function `avcodec_find_decoder`. -/
class Ext.avcodec_find_decoder where
  call : U32 → M Ptr

/-- C function `avcodec_find_decoder_by_name`. -/
class Ext.avcodec_find_decoder_by_name where
  call : Ptr → M Ptr

/-- C function `avcodec_find_encoder`. -/
class Ext.avcodec_find_encoder where
  call : U32 → M Ptr

/-- C function `avcodec_find_encoder_by_name`. -/
class Ext.avcodec_find_encoder_by_name where
  call : Ptr → M Ptr

/-- C function `avcodec_free_context`. -/
class Ext.avcodec_free_context where
  call : Ptr → M Unit

/-- C function `avcodec_is_open`. -/
class Ext.avcodec_is_open where
  call : Ptr → M I32

/-- C function `avcodec_open2`. -/
class Ext.avcodec_open2 where
  call : Ptr → Ptr → Ptr → M I32

/-- C function `avcodec_parameters_alloc`. -/
class Ext.avcodec_parameters_alloc where
  call : M Ptr

/-- C function `avcodec_parameters_copy`. -/
class Ext.avcodec_parameters_copy where
  call : Ptr → Ptr → M I32

/-- C function `avcodec_parameters_free`. -/
class Ext.avcodec_parameters_free where
  call : Ptr → M Unit

/-- C function `avcodec_parameters_from_context`. -/
class Ext.avcodec_parameters_from_context where
  call : Ptr → Ptr → M I32

/-- C function `avcodec_parameters_to_context`. -/
class Ext.avcodec_parameters_to_context where
  call : Ptr → Ptr → M I32

/-- C function `avcodec_profile_name`. -/
class Ext.avcodec_profile_name where
  call : U32 → I32 → M Ptr

/-- C function `avcodec_receive_packet`. -/
class Ext.avcodec_receive_packet where
  call : Ptr → Ptr → M I32

/-- C function `avcodec_send_frame`. -/
class Ext.avcodec_send_frame where
  call : Ptr → Ptr → M I32

/-- C function `avcodec_version`. -/
class Ext.avcodec_version where
  call : M U32

/-- C function `avfilter_version`. -/
class Ext.avfilter_version where
  call : M U32

/-- C function `avformat_alloc_context`. -/
class Ext.avformat_alloc_context where
  call : M Ptr

/-- C function `avformat_free_context`. -/
class Ext.avformat_free_context where
  call : Ptr → M Unit

/-- C function `avformat_network_init`. -/
class Ext.avformat_network_init where
  call : M I32

/-- C function `avformat_new_stream`. -/
class Ext.avformat_new_stream where
  call : Ptr → Ptr → M Ptr

/-- C function `avformat_version`. -/
class Ext.avformat_version where
  call : M U32

/-- C function `avformat_write_header`. -/
class Ext.avformat_write_header where
  call : Ptr → Ptr → M I32

/-- C function `avio_closep`. -/
class Ext.avio_closep where
  call : Ptr → M I32

/-- C function `avio_enum_protocols`. -/
class Ext.avio_enum_protocols where
  call : Ptr → I32 → M Ptr

/-- C function `avio_open`. -/
class Ext.avio_open where
  call : Ptr → Ptr → I32 → M I32

/-- C function `avio_open2`. -/
class Ext.avio_open2 where
  call : Ptr → Ptr → I32 → Ptr → Ptr → M I32

/-- C function `avio_size`. -/
class Ext.avio_size where
  call : Ptr → M I64

/-- C function `avutil_version`. -/
class Ext.avutil_version where
  call : M U32

/-- C function `bstr_eatstart`. -/
class Ext.bstr_eatstart where
  call : Ptr → Agg → M Bool

/-- C function `bstr_split_tok`. -/
class Ext.bstr_split_tok where
  call : Agg → Ptr → Ptr → Ptr → M Bool

/-- C function `bstr_splitchar`. -/
class Ext.bstr_splitchar where
  call : Agg → Ptr → I8 → M Agg

/-- C function `bstrcasecmp`. -/
class Ext.bstrcasecmp where
  call : Agg → Agg → M I32

/-- C function `bstrcmp`. -/
class Ext.bstrcmp where
  call : Agg → Agg → M I32

/-- C function `bstrtoll`. -/
class Ext.bstrtoll where
  call : Agg → Ptr → I32 → M I64

/-- C function `clock_gettime`. -/
class Ext.clock_gettime where
  call : I32 → Ptr → M I32

/-- Calls through a pointer of C type `const_char*(*)(void*)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«const_char*(*)(void*)» where
  call : Ptr → Ptr → M Ptr

/-- C function `demux_copy_packet`. -/
class Ext.demux_copy_packet where
  call : Ptr → Ptr → M Ptr

/-- C function `demux_free`. -/
class Ext.demux_free where
  call : Ptr → M Unit

/-- C function `demux_open_url`. -/
class Ext.demux_open_url where
  call : Ptr → Ptr → Ptr → Ptr → M Ptr

/-- C function `demux_packet_pool_get`. -/
class Ext.demux_packet_pool_get where
  call : Ptr → M Ptr

/-- C function `exit`. -/
class Ext.exit where
  call : I32 → M Unit

/-- C function `fabs`. -/
class Ext.fabs where
  call : F64 → M F64

/-- C function `fclose`. -/
class Ext.fclose where
  call : Ptr → M I32

/-- C function `fflush`. -/
class Ext.fflush where
  call : Ptr → M I32

/-- C function `format_file_size`. -/
class Ext.format_file_size where
  call : I64 → M Ptr

/-- C function `fprintf`. -/
class Ext.fprintf where
  call : Ptr → Ptr → List VArg → M I32

/-- C function `free_stream`. -/
class Ext.free_stream where
  call : Ptr → M Unit

/-- C function `fwrite`. -/
class Ext.fwrite where
  call : Ptr → U64 → U64 → Ptr → M U64

/-- C function `getcwd`. -/
class Ext.getcwd where
  call : Ptr → U64 → M Ptr

/-- C function `getenv`. -/
class Ext.getenv where
  call : Ptr → M Ptr

/-- C function `isatty`. -/
class Ext.isatty where
  call : I32 → M I32

/-- C function `llrint`. -/
class Ext.llrint where
  call : F64 → M I64

/-- C function `lrint`. -/
class Ext.lrint where
  call : F64 → M I64

/-- C function `mp_chmap_to_av_layout`. -/
class Ext.mp_chmap_to_av_layout where
  call : Ptr → Ptr → M Unit

/-- C function `mp_file_url_to_filename`. -/
class Ext.mp_file_url_to_filename where
  call : Ptr → Agg → M Ptr

/-- C function `mp_fopen`. -/
class Ext.mp_fopen where
  call : Ptr → Ptr → M Ptr

/-- C function `mp_get_config_group`. -/
class Ext.mp_get_config_group where
  call : Ptr → Ptr → Ptr → M Ptr

/-- C function `mp_get_user_path`. -/
class Ext.mp_get_user_path where
  call : Ptr → Ptr → Ptr → M Ptr

/-- C function `mp_rand_seed`. -/
class Ext.mp_rand_seed where
  call : U64 → M Agg

/-- C function `mp_time_ns`. -/
class Ext.mp_time_ns where
  call : M I64

/-- C function `mp_time_sec`. -/
class Ext.mp_time_sec where
  call : M F64

/-- C function `open_output_stream`. -/
class Ext.open_output_stream where
  call : Ptr → Ptr → M Ptr

/-- C function `pthread_cond_broadcast`. -/
class Ext.pthread_cond_broadcast where
  call : Ptr → M I32

/-- C function `pthread_cond_destroy`. -/
class Ext.pthread_cond_destroy where
  call : Ptr → M I32

/-- C function `pthread_cond_init`. -/
class Ext.pthread_cond_init where
  call : Ptr → Ptr → M I32

/-- C function `pthread_cond_wait`. -/
class Ext.pthread_cond_wait where
  call : Ptr → Ptr → M I32

/-- C function `pthread_condattr_destroy`. -/
class Ext.pthread_condattr_destroy where
  call : Ptr → M I32

/-- C function `pthread_condattr_init`. -/
class Ext.pthread_condattr_init where
  call : Ptr → M I32

/-- C function `pthread_condattr_setclock`. -/
class Ext.pthread_condattr_setclock where
  call : Ptr → I32 → M I32

/-- C function `pthread_create`. -/
class Ext.pthread_create where
  call : Ptr → Ptr → Ptr → Ptr → M I32

/-- C function `pthread_getcpuclockid`. -/
class Ext.pthread_getcpuclockid where
  call : U64 → Ptr → M I32

/-- C function `pthread_join`. -/
class Ext.pthread_join where
  call : U64 → Ptr → M I32

/-- C function `pthread_mutex_destroy`. -/
class Ext.pthread_mutex_destroy where
  call : Ptr → M I32

/-- C function `pthread_mutex_init`. -/
class Ext.pthread_mutex_init where
  call : Ptr → Ptr → M I32

/-- C function `pthread_mutex_lock`. -/
class Ext.pthread_mutex_lock where
  call : Ptr → M I32

/-- C function `pthread_mutex_unlock`. -/
class Ext.pthread_mutex_unlock where
  call : Ptr → M I32

/-- C function `pthread_mutexattr_destroy`. -/
class Ext.pthread_mutexattr_destroy where
  call : Ptr → M I32

/-- C function `pthread_mutexattr_init`. -/
class Ext.pthread_mutexattr_init where
  call : Ptr → M I32

/-- C function `pthread_mutexattr_settype`. -/
class Ext.pthread_mutexattr_settype where
  call : Ptr → I32 → M I32

/-- C function `pthread_self`. -/
class Ext.pthread_self where
  call : M U64

/-- C function `pthread_setname_np`. -/
class Ext.pthread_setname_np where
  call : U64 → Ptr → M I32

/-- C function `qsort`. -/
class Ext.qsort where
  call : Ptr → U64 → U64 → Ptr → M Unit

/-- C function `realpath`. -/
class Ext.realpath where
  call : Ptr → Ptr → M Ptr

/-- C function `snprintf`. -/
class Ext.snprintf where
  call : Ptr → U64 → Ptr → List VArg → M I32

/-- C function `stat`. -/
class Ext.stat where
  call : Ptr → Ptr → M I32

/-- C function `strcasecmp`. -/
class Ext.strcasecmp where
  call : Ptr → Ptr → M I32

/-- C function `stream_create`. -/
class Ext.stream_create where
  call : Ptr → I32 → Ptr → Ptr → M Ptr

/-- C function `stream_read_complete`. -/
class Ext.stream_read_complete where
  call : Ptr → Ptr → I32 → M Agg

/-- C function `stream_type_name`. -/
class Ext.stream_type_name where
  call : U32 → M Ptr

/-- C function `stream_write_buffer`. -/
class Ext.stream_write_buffer where
  call : Ptr → Ptr → I32 → M I32

/-- C function `strncasecmp`. -/
class Ext.strncasecmp where
  call : Ptr → Ptr → U64 → M I32

/-- C function `strncpy`. -/
class Ext.strncpy where
  call : Ptr → Ptr → U64 → M Ptr

/-- C function `strnlen`. -/
class Ext.strnlen where
  call : Ptr → U64 → M U64

/-- C function `strtol`. -/
class Ext.strtol where
  call : Ptr → Ptr → I32 → M I64

/-- C function `swresample_version`. -/
class Ext.swresample_version where
  call : M U32

/-- C function `swscale_version`. -/
class Ext.swscale_version where
  call : M U32

/-- C function `ta_asprintf`. -/
class Ext.ta_asprintf where
  call : Ptr → Ptr → List VArg → M Ptr

/-- C function `ta_talloc_asprintf_append_buffer`. -/
class Ext.ta_talloc_asprintf_append_buffer where
  call : Ptr → Ptr → List VArg → M Ptr

/-- C function `ta_talloc_strdup_append`. -/
class Ext.ta_talloc_strdup_append where
  call : Ptr → Ptr → M Ptr

/-- C function `ta_talloc_strdup_append_buffer`. -/
class Ext.ta_talloc_strdup_append_buffer where
  call : Ptr → Ptr → M Ptr

/-- C function `ta_talloc_strndup_append_buffer`. -/
class Ext.ta_talloc_strndup_append_buffer where
  call : Ptr → Ptr → U64 → M Ptr

/-- C function `terminal_get_size`. -/
class Ext.terminal_get_size where
  call : Ptr → Ptr → M Unit

/-- C function `terminal_in_background`. -/
class Ext.terminal_in_background where
  call : M Bool

/-- C function `terminal_lock_output`. -/
class Ext.terminal_lock_output where
  call : M Unit

/-- C function `terminal_unlock_output`. -/
class Ext.terminal_unlock_output where
  call : M Unit

/-- C function `vfprintf`. -/
class Ext.vfprintf where
  call : Ptr → Ptr → Ptr → M I32

/-- Calls through a pointer of C type `void(*)(const_struct_m_option*,void*,const_void*)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«void(*)(const_struct_m_option*,void*,const_void*)» where
  call : Ptr → Ptr → Ptr → Ptr → M Unit

/-- Calls through a pointer of C type `void(*)(void*)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«void(*)(void*)» where
  call : Ptr → Ptr → M Unit

/-- C function `vsnprintf`. -/
class Ext.vsnprintf where
  call : Ptr → U64 → Ptr → Ptr → M I32

end Common
