import Achates

/-! Objects with static storage: string literals and file-scope variables.
Emitted by Achates from C; do not edit. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Statics

/-- C object `mp_network_conf`. -/
def g_mp_network_conf : Ptr := .obj 0 0
/-- C object `compound literal 1`. -/
def cl_1 : Ptr := .obj 1 0
def str_2 : Ptr := .obj 2 0
/-- C object `m_option_type_string_list`, defined outside the selection. -/
def x_m_option_type_string_list : Ptr := .obj 3 0
def str_4 : Ptr := .obj 4 0
/-- C object `m_option_type_string`, defined outside the selection. -/
def x_m_option_type_string : Ptr := .obj 5 0
def str_6 : Ptr := .obj 6 0
def str_7 : Ptr := .obj 7 0
/-- C object `m_option_type_bool`, defined outside the selection. -/
def x_m_option_type_bool : Ptr := .obj 8 0
def str_9 : Ptr := .obj 9 0
def str_10 : Ptr := .obj 10 0
def str_11 : Ptr := .obj 11 0
def str_12 : Ptr := .obj 12 0
def str_13 : Ptr := .obj 13 0
def str_14 : Ptr := .obj 14 0
/-- C object `m_option_type_double`, defined outside the selection. -/
def x_m_option_type_double : Ptr := .obj 15 0
def str_16 : Ptr := .obj 16 0
/-- C object `compound literal 17`. -/
def cl_17 : Ptr := .obj 17 0
def str_18 : Ptr := .obj 18 0
/-- C object `Stream.Stream_c.bom`. -/
def g_Stream_Stream_c_bom : Ptr := .obj 19 0
def str_20 : Ptr := .obj 20 0
def str_21 : Ptr := .obj 21 0
def str_22 : Ptr := .obj 22 0
/-- C object `Stream.Stream_c.hex_digits`. -/
def g_Stream_Stream_c_hex_digits : Ptr := .obj 23 0
/-- C object `stream_conf`. -/
def g_stream_conf : Ptr := .obj 24 0
/-- C object `compound literal 25`. -/
def cl_25 : Ptr := .obj 25 0
def str_26 : Ptr := .obj 26 0
/-- C object `m_option_type_byte_size`, defined outside the selection. -/
def x_m_option_type_byte_size : Ptr := .obj 27 0
def str_28 : Ptr := .obj 28 0
/-- C object `compound literal 29`. -/
def cl_29 : Ptr := .obj 29 0
/-- C object `Stream.Stream_c.stream_list`. -/
def g_Stream_Stream_c_stream_list : Ptr := .obj 30 0
/-- C object `stream_info_mpv`. -/
def g_stream_info_mpv : Ptr := .obj 31 0
/-- C object `stream_info_avdevice`. -/
def g_stream_info_avdevice : Ptr := .obj 32 0
/-- C object `stream_info_memory`. -/
def g_stream_info_memory : Ptr := .obj 33 0
/-- C object `stream_info_null`. -/
def g_stream_info_null : Ptr := .obj 34 0
/-- C object `stream_info_mf`. -/
def g_stream_info_mf : Ptr := .obj 35 0
/-- C object `stream_info_edl`. -/
def g_stream_info_edl : Ptr := .obj 36 0
/-- C object `stream_info_file`. -/
def g_stream_info_file : Ptr := .obj 37 0
/-- C object `stream_info_slice`. -/
def g_stream_info_slice : Ptr := .obj 38 0
/-- C object `stream_info_aes_ctr`. -/
def g_stream_info_aes_ctr : Ptr := .obj 39 0
/-- C object `stream_info_fd`. -/
def g_stream_info_fd : Ptr := .obj 40 0
/-- C object `stream_info_cb`. -/
def g_stream_info_cb : Ptr := .obj 41 0
/-- C object `stream_info_ffmpeg`. -/
def g_stream_info_ffmpeg : Ptr := .obj 42 0
/-- C object `stream_info_ffmpeg_unsafe`. -/
def g_stream_info_ffmpeg_unsafe : Ptr := .obj 43 0
/-- C object `stream_info_env`. -/
def g_stream_info_env : Ptr := .obj 44 0
/-- C object `Stream.Stream_c.url_default_ok`. -/
def g_Stream_Stream_c_url_default_ok : Ptr := .obj 45 0
def str_46 : Ptr := .obj 46 0
/-- C object `compound literal 47`. -/
def cl_47 : Ptr := .obj 47 0
def str_48 : Ptr := .obj 48 0
/-- C object `compound literal 49`. -/
def cl_49 : Ptr := .obj 49 0
def str_50 : Ptr := .obj 50 0
def str_51 : Ptr := .obj 51 0
/-- C object `Stream.Stream_concat_c.stream_info_concat`. -/
def g_Stream_Stream_concat_c_stream_info_concat : Ptr := .obj 52 0
def str_53 : Ptr := .obj 53 0
/-- C object `compound literal 54`. -/
def cl_54 : Ptr := .obj 54 0
def str_55 : Ptr := .obj 55 0
/-- C object `compound literal 56`. -/
def cl_56 : Ptr := .obj 56 0
def str_57 : Ptr := .obj 57 0
/-- C object `compound literal 58`. -/
def cl_58 : Ptr := .obj 58 0
def str_59 : Ptr := .obj 59 0
def str_60 : Ptr := .obj 60 0
/-- C object `compound literal 61`. -/
def cl_61 : Ptr := .obj 61 0
def str_62 : Ptr := .obj 62 0
def str_63 : Ptr := .obj 63 0
/-- C object `Stream.Stream_lavf_c.http_like`. -/
def g_Stream_Stream_lavf_c_http_like : Ptr := .obj 64 0
def str_65 : Ptr := .obj 65 0
def str_66 : Ptr := .obj 66 0
def str_67 : Ptr := .obj 67 0
def str_68 : Ptr := .obj 68 0
def str_69 : Ptr := .obj 69 0
/-- C object `Stream.Stream_lavf_c.prefix`. -/
def g_Stream_Stream_lavf_c_prefix : Ptr := .obj 70 0
def str_71 : Ptr := .obj 71 0
def str_72 : Ptr := .obj 72 0
/-- C object `Stream.Stream_lavf_c.safe_protos`. -/
def g_Stream_Stream_lavf_c_safe_protos : Ptr := .obj 73 0
/-- C object `compound literal 74`. -/
def cl_74 : Ptr := .obj 74 0
def str_75 : Ptr := .obj 75 0
/-- C object `compound literal 76`. -/
def cl_76 : Ptr := .obj 76 0
def str_77 : Ptr := .obj 77 0
/-- C object `compound literal 78`. -/
def cl_78 : Ptr := .obj 78 0
def str_79 : Ptr := .obj 79 0
/-- C object `compound literal 80`. -/
def cl_80 : Ptr := .obj 80 0
def str_81 : Ptr := .obj 81 0
def str_82 : Ptr := .obj 82 0
/-- C object `compound literal 83`. -/
def cl_83 : Ptr := .obj 83 0
def str_84 : Ptr := .obj 84 0
/-- C object `compound literal 85`. -/
def cl_85 : Ptr := .obj 85 0
def str_86 : Ptr := .obj 86 0
def str_87 : Ptr := .obj 87 0
/-- C object `compound literal 88`. -/
def cl_88 : Ptr := .obj 88 0
def str_89 : Ptr := .obj 89 0
/-- C object `compound literal 90`. -/
def cl_90 : Ptr := .obj 90 0
def str_91 : Ptr := .obj 91 0
/-- C object `compound literal 92`. -/
def cl_92 : Ptr := .obj 92 0
def str_93 : Ptr := .obj 93 0
/-- C object `compound literal 94`. -/
def cl_94 : Ptr := .obj 94 0
def str_95 : Ptr := .obj 95 0
/-- C object `compound literal 96`. -/
def cl_96 : Ptr := .obj 96 0
def str_97 : Ptr := .obj 97 0
/-- C object `compound literal 98`. -/
def cl_98 : Ptr := .obj 98 0
def str_99 : Ptr := .obj 99 0
/-- C object `compound literal 100`. -/
def cl_100 : Ptr := .obj 100 0
def str_101 : Ptr := .obj 101 0
/-- C object `compound literal 102`. -/
def cl_102 : Ptr := .obj 102 0
def str_103 : Ptr := .obj 103 0
/-- C object `compound literal 104`. -/
def cl_104 : Ptr := .obj 104 0
def str_105 : Ptr := .obj 105 0
/-- C object `compound literal 106`. -/
def cl_106 : Ptr := .obj 106 0
def str_107 : Ptr := .obj 107 0
/-- C object `compound literal 108`. -/
def cl_108 : Ptr := .obj 108 0
def str_109 : Ptr := .obj 109 0
/-- C object `compound literal 110`. -/
def cl_110 : Ptr := .obj 110 0
def str_111 : Ptr := .obj 111 0
/-- C object `compound literal 112`. -/
def cl_112 : Ptr := .obj 112 0
def str_113 : Ptr := .obj 113 0
/-- C object `compound literal 114`. -/
def cl_114 : Ptr := .obj 114 0
def str_115 : Ptr := .obj 115 0
def str_116 : Ptr := .obj 116 0
/-- C object `stream_lavf_conf`. -/
def g_stream_lavf_conf : Ptr := .obj 117 0
/-- C object `compound literal 118`. -/
def cl_118 : Ptr := .obj 118 0
def str_119 : Ptr := .obj 119 0
/-- C object `m_option_type_keyvalue_list`, defined outside the selection. -/
def x_m_option_type_keyvalue_list : Ptr := .obj 120 0
def str_121 : Ptr := .obj 121 0
/-- C object `compound literal 122`. -/
def cl_122 : Ptr := .obj 122 0
def str_123 : Ptr := .obj 123 0
def str_124 : Ptr := .obj 124 0
/-- C object `compound literal 125`. -/
def cl_125 : Ptr := .obj 125 0
def str_126 : Ptr := .obj 126 0
/-- C object `compound literal 127`. -/
def cl_127 : Ptr := .obj 127 0
def str_128 : Ptr := .obj 128 0
/-- C object `compound literal 129`. -/
def cl_129 : Ptr := .obj 129 0
def str_130 : Ptr := .obj 130 0
/-- C object `compound literal 131`. -/
def cl_131 : Ptr := .obj 131 0
def str_132 : Ptr := .obj 132 0
/-- C object `compound literal 133`. -/
def cl_133 : Ptr := .obj 133 0
def str_134 : Ptr := .obj 134 0
def str_135 : Ptr := .obj 135 0
def str_136 : Ptr := .obj 136 0
def str_137 : Ptr := .obj 137 0
def str_138 : Ptr := .obj 138 0
def str_139 : Ptr := .obj 139 0
def str_140 : Ptr := .obj 140 0
def str_141 : Ptr := .obj 141 0
def str_142 : Ptr := .obj 142 0
def str_143 : Ptr := .obj 143 0
def str_144 : Ptr := .obj 144 0
def str_145 : Ptr := .obj 145 0
def str_146 : Ptr := .obj 146 0
def str_147 : Ptr := .obj 147 0
def str_148 : Ptr := .obj 148 0
/-- C object `demux_conf`, defined outside the selection. -/
def x_demux_conf : Ptr := .obj 149 0
def str_150 : Ptr := .obj 150 0
def str_151 : Ptr := .obj 151 0
def str_152 : Ptr := .obj 152 0
def str_153 : Ptr := .obj 153 0
def str_154 : Ptr := .obj 154 0
def str_155 : Ptr := .obj 155 0
def str_156 : Ptr := .obj 156 0
def str_157 : Ptr := .obj 157 0
def str_158 : Ptr := .obj 158 0
def str_159 : Ptr := .obj 159 0
def str_160 : Ptr := .obj 160 0
def str_161 : Ptr := .obj 161 0
def str_162 : Ptr := .obj 162 0
def str_163 : Ptr := .obj 163 0
def str_164 : Ptr := .obj 164 0
def str_165 : Ptr := .obj 165 0
def str_166 : Ptr := .obj 166 0
def str_167 : Ptr := .obj 167 0
def str_168 : Ptr := .obj 168 0
/-- C object `mp_null_log`. -/
def g_mp_null_log : Ptr := .obj 169 0
def str_170 : Ptr := .obj 170 0
def str_171 : Ptr := .obj 171 0
def str_172 : Ptr := .obj 172 0
def str_173 : Ptr := .obj 173 0
def str_174 : Ptr := .obj 174 0
def str_175 : Ptr := .obj 175 0
def str_176 : Ptr := .obj 176 0
def str_177 : Ptr := .obj 177 0
def str_178 : Ptr := .obj 178 0
def str_179 : Ptr := .obj 179 0
def str_180 : Ptr := .obj 180 0
def str_181 : Ptr := .obj 181 0
def str_182 : Ptr := .obj 182 0
def str_183 : Ptr := .obj 183 0
def str_184 : Ptr := .obj 184 0
def str_185 : Ptr := .obj 185 0
def str_186 : Ptr := .obj 186 0
def str_187 : Ptr := .obj 187 0
def str_188 : Ptr := .obj 188 0
def str_189 : Ptr := .obj 189 0
def str_190 : Ptr := .obj 190 0
def str_191 : Ptr := .obj 191 0
def str_192 : Ptr := .obj 192 0
def str_193 : Ptr := .obj 193 0
def str_194 : Ptr := .obj 194 0
def str_195 : Ptr := .obj 195 0
def str_196 : Ptr := .obj 196 0
def str_197 : Ptr := .obj 197 0
def str_198 : Ptr := .obj 198 0
def str_199 : Ptr := .obj 199 0
def str_200 : Ptr := .obj 200 0
def str_201 : Ptr := .obj 201 0
def str_202 : Ptr := .obj 202 0
def str_203 : Ptr := .obj 203 0
def str_204 : Ptr := .obj 204 0
def str_205 : Ptr := .obj 205 0
def str_206 : Ptr := .obj 206 0
def str_207 : Ptr := .obj 207 0
def str_208 : Ptr := .obj 208 0
def str_209 : Ptr := .obj 209 0
def str_210 : Ptr := .obj 210 0
def str_211 : Ptr := .obj 211 0
def str_212 : Ptr := .obj 212 0
def str_213 : Ptr := .obj 213 0
def str_214 : Ptr := .obj 214 0
def str_215 : Ptr := .obj 215 0
def str_216 : Ptr := .obj 216 0
def str_217 : Ptr := .obj 217 0
def str_218 : Ptr := .obj 218 0
def str_219 : Ptr := .obj 219 0
def str_220 : Ptr := .obj 220 0
def str_221 : Ptr := .obj 221 0
def str_222 : Ptr := .obj 222 0
def str_223 : Ptr := .obj 223 0
def str_224 : Ptr := .obj 224 0
def str_225 : Ptr := .obj 225 0
def str_226 : Ptr := .obj 226 0
def str_227 : Ptr := .obj 227 0
def str_228 : Ptr := .obj 228 0
def str_229 : Ptr := .obj 229 0
def str_230 : Ptr := .obj 230 0
def str_231 : Ptr := .obj 231 0
def str_232 : Ptr := .obj 232 0
def str_233 : Ptr := .obj 233 0
def str_234 : Ptr := .obj 234 0
def str_235 : Ptr := .obj 235 0
def str_236 : Ptr := .obj 236 0
def str_237 : Ptr := .obj 237 0
def str_238 : Ptr := .obj 238 0
def str_239 : Ptr := .obj 239 0
def str_240 : Ptr := .obj 240 0
def str_241 : Ptr := .obj 241 0
/-- C object `Stream.Stream_lavf_c.control.has_read_seek`. -/
def s_Stream_Stream_lavf_c_control_has_read_seek : Ptr := .obj 242 0
def str_243 : Ptr := .obj 243 0
def str_244 : Ptr := .obj 244 0
def str_245 : Ptr := .obj 245 0
def str_246 : Ptr := .obj 246 0
def str_247 : Ptr := .obj 247 0
def str_248 : Ptr := .obj 248 0
def str_249 : Ptr := .obj 249 0
def str_250 : Ptr := .obj 250 0
def str_251 : Ptr := .obj 251 0
def str_252 : Ptr := .obj 252 0
def str_253 : Ptr := .obj 253 0
def str_254 : Ptr := .obj 254 0
def str_255 : Ptr := .obj 255 0
def str_256 : Ptr := .obj 256 0
def str_257 : Ptr := .obj 257 0
def str_258 : Ptr := .obj 258 0
def str_259 : Ptr := .obj 259 0
def str_260 : Ptr := .obj 260 0
def str_261 : Ptr := .obj 261 0
def str_262 : Ptr := .obj 262 0
def str_263 : Ptr := .obj 263 0
def str_264 : Ptr := .obj 264 0
def str_265 : Ptr := .obj 265 0
def str_266 : Ptr := .obj 266 0
def str_267 : Ptr := .obj 267 0
def str_268 : Ptr := .obj 268 0
def str_269 : Ptr := .obj 269 0
def str_270 : Ptr := .obj 270 0
def str_271 : Ptr := .obj 271 0
def str_272 : Ptr := .obj 272 0
def str_273 : Ptr := .obj 273 0
def str_274 : Ptr := .obj 274 0
def str_275 : Ptr := .obj 275 0
def str_276 : Ptr := .obj 276 0
def str_277 : Ptr := .obj 277 0
def str_278 : Ptr := .obj 278 0
def str_279 : Ptr := .obj 279 0
def str_280 : Ptr := .obj 280 0
def str_281 : Ptr := .obj 281 0
def str_282 : Ptr := .obj 282 0
def str_283 : Ptr := .obj 283 0
def str_284 : Ptr := .obj 284 0
def str_285 : Ptr := .obj 285 0
def str_286 : Ptr := .obj 286 0
def str_287 : Ptr := .obj 287 0
def str_288 : Ptr := .obj 288 0
def str_289 : Ptr := .obj 289 0
def str_290 : Ptr := .obj 290 0
def str_291 : Ptr := .obj 291 0
def str_292 : Ptr := .obj 292 0
def str_293 : Ptr := .obj 293 0
def str_294 : Ptr := .obj 294 0
def str_295 : Ptr := .obj 295 0
def str_296 : Ptr := .obj 296 0
def str_297 : Ptr := .obj 297 0
def str_298 : Ptr := .obj 298 0
def str_299 : Ptr := .obj 299 0
def str_300 : Ptr := .obj 300 0
def str_301 : Ptr := .obj 301 0
def str_302 : Ptr := .obj 302 0
def str_303 : Ptr := .obj 303 0
def str_304 : Ptr := .obj 304 0
def str_305 : Ptr := .obj 305 0
def str_306 : Ptr := .obj 306 0
def str_307 : Ptr := .obj 307 0
def str_308 : Ptr := .obj 308 0
def str_309 : Ptr := .obj 309 0
def str_310 : Ptr := .obj 310 0
def str_311 : Ptr := .obj 311 0
def str_312 : Ptr := .obj 312 0
/-- C object `Misc.Charset_conv_c.utf_bom`. -/
def g_Misc_Charset_conv_c_utf_bom : Ptr := .obj 313 0
/-- C object `Misc.Charset_conv_c.utf_enc`. -/
def g_Misc_Charset_conv_c_utf_enc : Ptr := .obj 314 0
def str_315 : Ptr := .obj 315 0
def str_316 : Ptr := .obj 316 0
def str_317 : Ptr := .obj 317 0
/-- C object `Common.Msg_c.null_log`. -/
def g_Common_Msg_c_null_log : Ptr := .obj 318 0
def str_319 : Ptr := .obj 319 0
def str_320 : Ptr := .obj 320 0
def str_321 : Ptr := .obj 321 0
def str_322 : Ptr := .obj 322 0
def str_323 : Ptr := .obj 323 0
def str_324 : Ptr := .obj 324 0
def str_325 : Ptr := .obj 325 0
def str_326 : Ptr := .obj 326 0
def str_327 : Ptr := .obj 327 0
def str_328 : Ptr := .obj 328 0
def str_329 : Ptr := .obj 329 0
def str_330 : Ptr := .obj 330 0
def str_331 : Ptr := .obj 331 0
def str_332 : Ptr := .obj 332 0
def str_333 : Ptr := .obj 333 0
def str_334 : Ptr := .obj 334 0
def str_335 : Ptr := .obj 335 0
def str_336 : Ptr := .obj 336 0

def alloc_0 : M Unit := do
  Mem.allocStatic 0 48 8
  Mem.allocStatic 1 1056 8
  Mem.allocString 2 [104, 116, 116, 112, 45, 104, 101, 97, 100, 101, 114, 45, 102, 105, 101, 108, 100, 115] 19
  Mem.allocOpaque 3 104 8
  Mem.allocString 4 [117, 115, 101, 114, 45, 97, 103, 101, 110, 116] 11
  Mem.allocOpaque 5 104 8
  Mem.allocString 6 [114, 101, 102, 101, 114, 114, 101, 114] 9
  Mem.allocString 7 [99, 111, 111, 107, 105, 101, 115] 8
  Mem.allocOpaque 8 104 8
  Mem.allocString 9 [99, 111, 111, 107, 105, 101, 115, 45, 102, 105, 108, 101] 13
  Mem.allocString 10 [116, 108, 115, 45, 118, 101, 114, 105, 102, 121] 11
  Mem.allocString 11 [116, 108, 115, 45, 99, 97, 45, 102, 105, 108, 101] 12
  Mem.allocString 12 [116, 108, 115, 45, 99, 101, 114, 116, 45, 102, 105, 108, 101] 14
  Mem.allocString 13 [116, 108, 115, 45, 107, 101, 121, 45, 102, 105, 108, 101] 13
  Mem.allocString 14 [110, 101, 116, 119, 111, 114, 107, 45, 116, 105, 109, 101, 111, 117, 116] 16
  Mem.allocOpaque 15 104 8
  Mem.allocString 16 [104, 116, 116, 112, 45, 112, 114, 111, 120, 121] 11
  Mem.allocStatic 17 88 8
  Mem.allocString 18 [108, 105, 98, 109, 112, 118] 7
  Mem.allocStatic 19 24 8
  Mem.allocString 20 [239, 187, 191] 4
  Mem.allocString 21 [255, 254] 3
  Mem.allocString 22 [254, 255] 3
  Mem.allocStatic 23 17 1
  Mem.allocStatic 24 48 8
  Mem.allocStatic 25 264 8
  Mem.allocString 26 [115, 116, 114, 101, 97, 109, 45, 98, 117, 102, 102, 101, 114, 45, 115, 105, 122, 101] 19
  Mem.allocOpaque 27 104 8
  Mem.allocString 28 [108, 111, 97, 100, 45, 117, 110, 115, 97, 102, 101, 45, 112, 108, 97, 121, 108, 105, 115, 116, 115] 22
  Mem.allocStatic 29 16 8
  Mem.allocStatic 30 112 8
  Mem.allocStatic 31 48 8
  Mem.allocStatic 32 48 8
  Mem.allocStatic 33 48 8
  Mem.allocStatic 34 48 8
  Mem.allocStatic 35 48 8
  Mem.allocStatic 36 48 8
  Mem.allocStatic 37 48 8
  Mem.allocStatic 38 48 8
  Mem.allocStatic 39 48 8
  Mem.allocStatic 40 48 8
  Mem.allocStatic 41 48 8
  Mem.allocStatic 42 48 8
  Mem.allocStatic 43 48 8
  Mem.allocStatic 44 48 8
  Mem.allocStatic 45 67 1
  Mem.allocString 46 [97, 101, 115, 45, 99, 116, 114] 8
  Mem.allocStatic 47 16 8
  Mem.allocString 48 [97, 118, 100, 101, 118, 105, 99, 101] 9
  Mem.allocStatic 49 24 8

def alloc_1 : M Unit := do
  Mem.allocString 50 [97, 118] 3
  Mem.allocString 51 [115, 116, 114, 101, 97, 109, 95, 99, 97, 108, 108, 98, 97, 99, 107] 16
  Mem.allocStatic 52 48 8
  Mem.allocString 53 [99, 111, 110, 99, 97, 116] 7
  Mem.allocStatic 54 16 8
  Mem.allocString 55 [101, 100, 108] 4
  Mem.allocStatic 56 16 8
  Mem.allocString 57 [102, 100] 3
  Mem.allocStatic 58 24 8
  Mem.allocString 59 [102, 100, 99, 108, 111, 115, 101] 8
  Mem.allocString 60 [102, 105, 108, 101] 5
  Mem.allocStatic 61 32 8
  Mem.allocString 62 [] 1
  Mem.allocString 63 [97, 112, 112, 101, 110, 100, 105, 110, 103] 10
  Mem.allocStatic 64 48 8
  Mem.allocString 65 [104, 116, 116, 112] 5
  Mem.allocString 66 [104, 116, 116, 112, 115] 6
  Mem.allocString 67 [109, 109, 115, 104] 5
  Mem.allocString 68 [109, 109, 115, 104, 116, 116, 112] 8
  Mem.allocString 69 [104, 116, 116, 112, 114, 111, 120, 121] 9
  Mem.allocStatic 70 16 8
  Mem.allocString 71 [108, 97, 118, 102, 58, 47, 47] 8
  Mem.allocString 72 [102, 102, 109, 112, 101, 103, 58, 47, 47] 10
  Mem.allocStatic 73 168 8
  Mem.allocStatic 74 16 8
  Mem.allocString 75 [100, 97, 116, 97] 5
  Mem.allocStatic 76 16 8
  Mem.allocString 77 [103, 111, 112, 104, 101, 114] 7
  Mem.allocStatic 78 16 8
  Mem.allocString 79 [103, 111, 112, 104, 101, 114, 115] 8
  Mem.allocStatic 80 32 8
  Mem.allocString 81 [100, 97, 118] 4
  Mem.allocString 82 [119, 101, 98, 100, 97, 118] 7
  Mem.allocStatic 83 16 8
  Mem.allocString 84 [104, 116, 116, 112, 112, 114, 111, 120, 121] 10
  Mem.allocStatic 85 32 8
  Mem.allocString 86 [100, 97, 118, 115] 5
  Mem.allocString 87 [119, 101, 98, 100, 97, 118, 115] 8
  Mem.allocStatic 88 16 8
  Mem.allocString 89 [105, 112, 102, 115] 5
  Mem.allocStatic 90 16 8
  Mem.allocString 91 [105, 112, 110, 115] 5
  Mem.allocStatic 92 32 8
  Mem.allocString 93 [109, 109, 115] 4
  Mem.allocStatic 94 16 8
  Mem.allocString 95 [109, 109, 115, 116] 5
  Mem.allocStatic 96 16 8
  Mem.allocString 97 [114, 105, 115, 116] 5
  Mem.allocStatic 98 16 8
  Mem.allocString 99 [114, 116, 109, 112] 5

def alloc_2 : M Unit := do
  Mem.allocStatic 100 16 8
  Mem.allocString 101 [114, 116, 109, 112, 101] 6
  Mem.allocStatic 102 16 8
  Mem.allocString 103 [114, 116, 109, 112, 115] 6
  Mem.allocStatic 104 16 8
  Mem.allocString 105 [114, 116, 109, 112, 116] 6
  Mem.allocStatic 106 16 8
  Mem.allocString 107 [114, 116, 109, 112, 116, 101] 7
  Mem.allocStatic 108 16 8
  Mem.allocString 109 [114, 116, 109, 112, 116, 115] 7
  Mem.allocStatic 110 16 8
  Mem.allocString 111 [114, 116, 112] 4
  Mem.allocStatic 112 16 8
  Mem.allocString 113 [115, 114, 116] 4
  Mem.allocStatic 114 16 8
  Mem.allocString 115 [115, 114, 116, 112] 5
  Mem.allocString 116 [102, 102, 109, 112, 101, 103] 7
  Mem.allocStatic 117 48 8
  Mem.allocStatic 118 176 8
  Mem.allocString 119 [115, 116, 114, 101, 97, 109, 45, 108, 97, 118, 102, 45, 111] 14
  Mem.allocOpaque 120 104 8
  Mem.allocString 121 [109, 101, 109, 111, 114, 121] 7
  Mem.allocStatic 122 24 8
  Mem.allocString 123 [104, 101, 120] 4
  Mem.allocString 124 [109, 102] 3
  Mem.allocStatic 125 16 8
  Mem.allocString 126 [109, 112, 118] 4
  Mem.allocStatic 127 16 8
  Mem.allocString 128 [110, 117, 108, 108] 5
  Mem.allocStatic 129 16 8
  Mem.allocString 130 [115, 108, 105, 99, 101] 6
  Mem.allocStatic 131 16 8
  Mem.allocString 132 [101, 110, 118] 4
  Mem.allocStatic 133 16 8
  Mem.allocString 134 [76, 111, 97, 100, 105, 110, 103, 32, 99, 111, 111, 107, 105, 101, 32, 102, 105, 108, 101, 58, 32, 37, 115, 10] 25
  Mem.allocString 135 [69, 114, 114, 111, 114, 32, 114, 101, 97, 100, 105, 110, 103, 10] 15
  Mem.allocString 136 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 99, 111, 111, 107, 105, 101, 115, 46, 99, 58, 49, 48, 48] 29
  Mem.allocString 137 [37, 115, 61, 37, 115, 59, 32, 112, 97, 116, 104, 61, 37, 115, 59, 32, 100, 111, 109, 97, 105, 110, 61, 37, 115, 59, 32, 37, 115, 10] 31
  Mem.allocString 138 [115, 101, 99, 117, 114, 101] 7
  Mem.allocString 139 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 110, 101, 116, 119, 111, 114, 107, 46, 99, 58, 55, 56] 28
  Mem.allocString 140 [58] 2
  Mem.allocString 141 [73, 99, 121, 45] 5
  Mem.allocString 142 [73, 99, 121, 45, 77, 101, 116, 97, 73, 110, 116] 12
  Mem.allocString 143 [37, 46, 42, 115, 58, 32, 37, 46, 42, 115, 10] 12
  Mem.allocString 144 [37, 115, 10] 4
  Mem.allocString 145 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 110, 101, 116, 119, 111, 114, 107, 46, 99, 58, 49, 56, 53] 29
  Mem.allocString 146 [58, 32] 3
  Mem.allocString 147 [83, 116, 114, 101, 97, 109, 84, 105, 116, 108, 101, 61, 39] 14
  Mem.allocString 148 [39, 59] 3
  Mem.allocOpaque 149 48 8

def alloc_3 : M Unit := do
  Mem.allocString 150 [105, 99, 121, 45, 116, 105, 116, 108, 101] 10
  Mem.allocString 151 [34] 2
  Mem.allocString 152 [102, 105, 108, 101, 110, 97, 109, 101, 42] 10
  Mem.allocString 153 [102, 105, 108, 101, 110, 97, 109, 101] 9
  Mem.allocString 154 [39] 2
  Mem.allocString 155 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 49, 57, 55] 28
  Mem.allocString 156 [58, 47, 47] 4
  Mem.allocString 157 [108, 101, 110, 32, 62, 61, 32, 48] 9
  Mem.allocString 158 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99] 24
  Mem.allocString 159 [105, 110, 116, 32, 114, 105, 110, 103, 95, 99, 111, 112, 121, 40, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 44, 32, 118, 111, 105, 100, 32, 42, 44, 32, 105, 110, 116, 44, 32, 105, 110, 116, 41] 49
  Mem.allocString 160 [107, 101, 101, 112, 32, 62, 61, 32, 115, 45, 62, 98, 117, 102, 95, 101, 110, 100, 32, 45, 32, 115, 45, 62, 98, 117, 102, 95, 99, 117, 114] 32
  Mem.allocString 161 [95, 66, 111, 111, 108, 32, 115, 116, 114, 101, 97, 109, 95, 114, 101, 115, 105, 122, 101, 95, 98, 117, 102, 102, 101, 114, 40, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 44, 32, 105, 110, 116, 44, 32, 105, 110, 116, 41] 54
  Mem.allocString 162 [107, 101, 101, 112, 32, 60, 61, 32, 110, 101, 119] 12
  Mem.allocString 163 [114, 101, 115, 105, 122, 101, 32, 115, 116, 114, 101, 97, 109, 32, 116, 111, 32, 37, 100, 32, 98, 121, 116, 101, 115, 44, 32, 100, 114, 111, 112, 32, 37, 100, 32, 98, 121, 116, 101, 115, 10] 42
  Mem.allocString 164 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 51, 49, 50] 28
  Mem.allocString 165 [110, 101, 119, 95, 108, 101, 110, 32, 61, 61, 32, 111, 108, 100, 95, 117, 115, 101, 100, 95, 108, 101, 110, 32, 45, 32, 115, 107, 105, 112] 31
  Mem.allocString 166 [111, 108, 100, 95, 112, 111, 115, 32, 62, 61, 32, 115, 107, 105, 112] 16
  Mem.allocString 167 [111, 108, 100, 95, 112, 111, 115, 32, 45, 32, 115, 107, 105, 112, 32, 60, 61, 32, 110, 101, 119, 95, 108, 101, 110] 26
  Mem.allocString 168 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 51, 54, 52] 28
  Mem.allocStatic 169 8 8
  Mem.allocString 170 [79, 112, 101, 110, 105, 110, 103, 32, 37, 115, 10] 12
  Mem.allocString 171 [85, 82, 76, 32, 116, 111, 111, 32, 108, 97, 114, 103, 101, 46, 10] 16
  Mem.allocString 172 [78, 111, 32, 119, 114, 105, 116, 101, 32, 97, 99, 99, 101, 115, 115, 32, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 46, 10] 30
  Mem.allocString 173 [115, 45, 62, 115, 101, 101, 107, 97, 98, 108, 101, 32, 61, 61, 32, 33, 33, 115, 45, 62, 115, 101, 101, 107] 25
  Mem.allocString 174 [105, 110, 116, 32, 115, 116, 114, 101, 97, 109, 95, 99, 114, 101, 97, 116, 101, 95, 105, 110, 115, 116, 97, 110, 99, 101, 40, 99, 111, 110, 115, 116, 32, 115, 116, 114, 101, 97, 109, 95, 105, 110, 102, 111, 95, 116, 32, 42, 44, 32, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 95, 111, 112, 101, 110, 95, 97, 114, 103, 115, 32, 42, 44, 32, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 42, 41] 95
  Mem.allocString 175 [77, 105, 109, 101, 45, 116, 121, 112, 101, 58, 32, 39, 37, 115, 39, 10] 17
  Mem.allocString 176 [83, 101, 114, 118, 101, 114, 32, 102, 105, 108, 101, 110, 97, 109, 101, 58, 32, 39, 37, 115, 39, 10] 23
  Mem.allocString 177 [83, 116, 114, 101, 97, 109, 32, 111, 112, 101, 110, 101, 100, 32, 115, 117, 99, 99, 101, 115, 115, 102, 117, 108, 108, 121, 46, 10] 29
  Mem.allocString 178 [97, 114, 103, 115, 45, 62, 117, 114, 108] 10
  Mem.allocString 179 [105, 110, 116, 32, 115, 116, 114, 101, 97, 109, 95, 99, 114, 101, 97, 116, 101, 95, 119, 105, 116, 104, 95, 97, 114, 103, 115, 40, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 95, 111, 112, 101, 110, 95, 97, 114, 103, 115, 32, 42, 44, 32, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 42, 41] 73
  Mem.allocString 180 [33, 115, 116, 114, 101, 97, 109] 8
  Mem.allocString 181 [10, 82, 101, 102, 117, 115, 105, 110, 103, 32, 116, 111, 32, 108, 111, 97, 100, 32, 112, 111, 116, 101, 110, 116, 105, 97, 108, 108, 121, 32, 117, 110, 115, 97, 102, 101, 32, 85, 82, 76, 32, 102, 114, 111, 109, 32, 97, 32, 112, 108, 97, 121, 108, 105, 115, 116, 46, 10, 85, 115, 101, 32, 116, 104, 101, 32, 45, 45, 108, 111, 97, 100, 45, 117, 110, 115, 97, 102, 101, 45, 112, 108, 97, 121, 108, 105, 115, 116, 115, 32, 111, 112, 116, 105, 111, 110, 32, 116, 111, 32, 108, 111, 97, 100, 32, 105, 116, 32, 97, 110, 121, 119, 97, 121, 46, 10, 10] 118
  Mem.allocString 182 [78, 111, 32, 112, 114, 111, 116, 111, 99, 111, 108, 32, 104, 97, 110, 100, 108, 101, 114, 32, 102, 111, 117, 110, 100, 32, 116, 111, 32, 111, 112, 101, 110, 32, 85, 82, 76, 32, 37, 115, 10] 42
  Mem.allocString 183 [84, 104, 101, 32, 112, 114, 111, 116, 111, 99, 111, 108, 32, 105, 115, 32, 101, 105, 116, 104, 101, 114, 32, 117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 44, 32, 111, 114, 32, 119, 97, 115, 32, 100, 105, 115, 97, 98, 108, 101, 100, 32, 97, 116, 32, 99, 111, 109, 112, 105, 108, 101, 45, 116, 105, 109, 101, 46, 10] 70
  Mem.allocString 184 [70, 97, 105, 108, 101, 100, 32, 116, 111, 32, 111, 112, 101, 110, 32, 37, 115, 46, 10] 20
  Mem.allocString 185 [105, 110, 116, 32, 115, 116, 114, 101, 97, 109, 95, 114, 101, 97, 100, 95, 117, 110, 98, 117, 102, 102, 101, 114, 101, 100, 40, 115, 116, 114, 101, 97, 109, 95, 116, 32, 42, 44, 32, 118, 111, 105, 100, 32, 42, 44, 32, 105, 110, 116, 41] 52
  Mem.allocString 186 [114, 101, 115, 32, 60, 61, 32, 108, 101, 110] 11
  Mem.allocString 187 [102, 111, 114, 119, 97, 114, 100, 32, 62, 61, 32, 48] 13
  Mem.allocString 188 [95, 66, 111, 111, 108, 32, 115, 116, 114, 101, 97, 109, 95, 114, 101, 97, 100, 95, 109, 111, 114, 101, 40, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 44, 32, 105, 110, 116, 41] 45
  Mem.allocString 189 [102, 111, 114, 119, 97, 114, 100, 95, 97, 118, 97, 105, 108, 32, 60, 32, 102, 111, 114, 119, 97, 114, 100] 24
  Mem.allocString 190 [115, 45, 62, 98, 117, 102, 95, 115, 116, 97, 114, 116, 32, 60, 61, 32, 115, 45, 62, 98, 117, 102, 95, 99, 117, 114] 27
  Mem.allocString 191 [115, 45, 62, 98, 117, 102, 95, 99, 117, 114, 32, 60, 61, 32, 115, 45, 62, 98, 117, 102, 95, 101, 110, 100] 25
  Mem.allocString 192 [115, 45, 62, 98, 117, 102, 95, 99, 117, 114, 32, 60, 32, 98, 117, 102, 95, 97, 108, 108, 111, 99, 32, 42, 32, 50] 27
  Mem.allocString 193 [115, 45, 62, 98, 117, 102, 95, 101, 110, 100, 32, 60, 32, 98, 117, 102, 95, 97, 108, 108, 111, 99, 32, 42, 32, 50] 27
  Mem.allocString 194 [115, 45, 62, 98, 117, 102, 95, 115, 116, 97, 114, 116, 32, 60, 32, 98, 117, 102, 95, 97, 108, 108, 111, 99] 25
  Mem.allocString 195 [115, 45, 62, 98, 117, 102, 95, 101, 110, 100, 32, 62, 61, 32, 98, 117, 102, 95, 97, 108, 108, 111, 99] 24
  Mem.allocString 196 [115, 45, 62, 98, 117, 102, 95, 99, 117, 114, 32, 45, 32, 115, 45, 62, 98, 117, 102, 95, 115, 116, 97, 114, 116, 32, 62, 61, 32, 98, 117, 102, 95, 111, 108, 100] 37
  Mem.allocString 197 [105, 110, 116, 32, 115, 116, 114, 101, 97, 109, 95, 114, 101, 97, 100, 95, 112, 97, 114, 116, 105, 97, 108, 40, 115, 116, 114, 101, 97, 109, 95, 116, 32, 42, 44, 32, 118, 111, 105, 100, 32, 42, 44, 32, 105, 110, 116, 41] 49
  Mem.allocString 198 [98, 117, 102, 95, 115, 105, 122, 101, 32, 62, 61, 32, 48] 14
  Mem.allocString 199 [115, 116, 114, 101, 97, 109, 32, 108, 101, 118, 101, 108, 32, 115, 101, 101, 107, 32, 102, 114, 111, 109, 32, 37, 108, 100, 32, 116, 111, 32, 37, 108, 100, 10] 35

def alloc_4 : M Unit := do
  Mem.allocString 200 [67, 97, 110, 110, 111, 116, 32, 115, 101, 101, 107, 32, 102, 111, 114, 119, 97, 114, 100, 32, 105, 110, 32, 116, 104, 105, 115, 32, 115, 116, 114, 101, 97, 109, 10] 36
  Mem.allocString 201 [67, 97, 110, 110, 111, 116, 32, 115, 101, 101, 107, 32, 98, 97, 99, 107, 119, 97, 114, 100, 32, 105, 110, 32, 108, 105, 110, 101, 97, 114, 32, 115, 116, 114, 101, 97, 109, 115, 33, 10] 41
  Mem.allocString 202 [83, 101, 101, 107, 32, 102, 97, 105, 108, 101, 100, 32, 40, 116, 111, 32, 37, 108, 108, 100, 44, 32, 115, 105, 122, 101, 32, 37, 108, 108, 100, 41, 10] 34
  Mem.allocString 203 [115, 101, 101, 107, 32, 114, 101, 113, 117, 101, 115, 116, 32, 102, 114, 111, 109, 32, 37, 108, 100, 32, 116, 111, 32, 37, 108, 100, 10] 30
  Mem.allocString 204 [73, 110, 118, 97, 108, 105, 100, 32, 115, 101, 101, 107, 32, 116, 111, 32, 110, 101, 103, 97, 116, 105, 118, 101, 32, 112, 111, 115, 105, 116, 105, 111, 110, 32, 37, 108, 108, 100, 33, 10] 41
  Mem.allocString 205 [115, 45, 62, 98, 117, 102, 95, 99, 117, 114, 32, 62, 61, 32, 115, 45, 62, 98, 117, 102, 95, 115, 116, 97, 114, 116] 27
  Mem.allocString 206 [95, 66, 111, 111, 108, 32, 115, 116, 114, 101, 97, 109, 95, 115, 101, 101, 107, 40, 115, 116, 114, 101, 97, 109, 95, 116, 32, 42, 44, 32, 105, 110, 116, 54, 52, 95, 116, 41] 39
  Mem.allocString 207 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 56, 55, 52] 28
  Mem.allocString 208 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 56, 56, 57] 28
  Mem.allocString 209 [70, 97, 105, 108, 101, 100, 32, 116, 111, 32, 111, 112, 101, 110, 32, 37, 115, 32, 40, 110, 111, 116, 32, 97, 32, 102, 105, 108, 101, 41, 46, 10] 33
  Mem.allocString 210 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 57, 51, 50] 28
  Mem.allocString 211 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 57, 51, 55] 28
  Mem.allocString 212 [80, 114, 111, 116, 111, 99, 111, 108, 115, 58, 10, 10] 13
  Mem.allocString 213 [32, 37, 115, 58, 47, 47, 10] 8
  Mem.allocString 214 [10, 84, 111, 116, 97, 108, 58, 32, 37, 100, 32, 112, 114, 111, 116, 111, 99, 111, 108, 115, 10] 22
  Mem.allocString 215 [64] 2
  Mem.allocString 216 [69, 120, 112, 101, 99, 116, 101, 100, 32, 97, 101, 115, 45, 99, 116, 114, 58, 47, 47, 107, 101, 121, 58, 105, 118, 64, 85, 82, 76, 58, 32, 39, 37, 115, 39, 10] 37
  Mem.allocString 217 [84, 104, 101, 32, 107, 101, 121, 32, 109, 117, 115, 116, 32, 104, 97, 118, 101, 32, 51, 50, 44, 32, 52, 56, 32, 111, 114, 32, 54, 52, 32, 104, 101, 120, 32, 100, 105, 103, 105, 116, 115, 58, 32, 39, 37, 115, 39, 10] 49
  Mem.allocString 218 [84, 104, 101, 32, 73, 86, 32, 109, 117, 115, 116, 32, 104, 97, 118, 101, 32, 51, 50, 32, 104, 101, 120, 32, 100, 105, 103, 105, 116, 115, 58, 32, 39, 37, 115, 39, 10] 38
  Mem.allocString 219 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 97, 101, 115, 95, 99, 116, 114, 46, 99, 58, 49, 52, 51] 36
  Mem.allocString 220 [73, 110, 110, 101, 114, 32, 115, 116, 114, 101, 97, 109, 32, 39, 37, 115, 39, 32, 105, 115, 32, 97, 32, 100, 105, 114, 101, 99, 116, 111, 114, 121, 10] 34
  Mem.allocString 221 [108, 97, 118, 102] 5
  Mem.allocString 222 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 99, 98, 46, 99, 58, 53, 54] 30
  Mem.allocString 223 [117, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32, 102, 114, 111, 109, 32, 117, 115, 101, 114, 32, 99, 97, 108, 108, 98, 97, 99, 107, 10] 34
  Mem.allocString 224 [114, 101, 113, 117, 105, 114, 101, 100, 32, 114, 101, 97, 100, 95, 102, 110, 32, 111, 114, 32, 99, 108, 111, 115, 101, 95, 102, 110, 32, 99, 97, 108, 108, 98, 97, 99, 107, 115, 32, 110, 111, 116, 32, 115, 101, 116, 46, 10] 49
  Mem.allocString 225 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 99, 111, 110, 99, 97, 116, 46, 99, 58, 49, 48, 52] 35
  Mem.allocString 226 [78, 111, 32, 115, 117, 98, 45, 115, 116, 114, 101, 97, 109, 115, 46, 10] 17
  Mem.allocString 227 [83, 117, 98, 32, 115, 116, 114, 101, 97, 109, 32, 37, 100, 32, 105, 115, 32, 97, 32, 100, 105, 114, 101, 99, 116, 111, 114, 121, 46, 10] 31
  Mem.allocString 228 [83, 117, 98, 32, 115, 116, 114, 101, 97, 109, 32, 37, 100, 32, 104, 97, 115, 32, 117, 110, 107, 110, 111, 119, 110, 32, 115, 105, 122, 101, 46, 10] 33
  Mem.allocString 229 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 99, 111, 110, 99, 97, 116, 46, 99, 58, 49, 52, 52] 35
  Mem.allocString 230 [99, 111, 110, 99, 97, 116, 58, 47, 47] 10
  Mem.allocString 231 [70, 105, 108, 101, 32, 105, 115, 32, 97, 112, 112, 97, 114, 101, 110, 116, 108, 121, 32, 98, 101, 105, 110, 103, 32, 97, 112, 112, 101, 110, 100, 101, 100, 32, 116, 111, 44, 32, 119, 105, 108, 108, 32, 107, 101, 101, 112, 32, 114, 101, 116, 114, 121, 105, 110, 103, 32, 119, 105, 116, 104, 32, 116, 105, 109, 101, 111, 117, 116, 115, 46, 10] 73
  Mem.allocString 232 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 102, 105, 108, 101, 46, 99, 58, 50, 55, 56] 33
  Mem.allocString 233 [102, 100, 99, 108, 111, 115, 101, 58, 47, 47] 11
  Mem.allocString 234 [102, 100, 58, 47, 47] 6
  Mem.allocString 235 [73, 110, 118, 97, 108, 105, 100, 32, 70, 68, 32, 110, 117, 109, 98, 101, 114, 58, 32, 37, 115, 10] 23
  Mem.allocString 236 [73, 110, 118, 97, 108, 105, 100, 32, 70, 68, 58, 32, 37, 100, 10] 16
  Mem.allocString 237 [45] 2
  Mem.allocString 238 [82, 101, 97, 100, 105, 110, 103, 32, 102, 114, 111, 109, 32, 115, 116, 100, 105, 110, 46, 46, 46, 10] 23
  Mem.allocString 239 [87, 114, 105, 116, 105, 110, 103, 32, 116, 111, 32, 115, 116, 100, 111, 117, 116, 46, 46, 46, 10] 22
  Mem.allocString 240 [97, 112, 112, 101, 110, 100, 105, 110, 103, 58, 47, 47] 13
  Mem.allocString 241 [67, 97, 110, 110, 111, 116, 32, 111, 112, 101, 110, 32, 102, 105, 108, 101, 32, 39, 37, 115, 39, 58, 32, 37, 115, 10] 27
  Mem.allocStatic 242 64 8
  Mem.allocString 243 [117, 115, 101, 114, 95, 97, 103, 101, 110, 116] 11
  Mem.allocString 244 [116, 108, 115, 95, 118, 101, 114, 105, 102, 121] 11
  Mem.allocString 245 [49] 2
  Mem.allocString 246 [48] 2
  Mem.allocString 247 [99, 97, 95, 102, 105, 108, 101] 8
  Mem.allocString 248 [99, 101, 114, 116, 95, 102, 105, 108, 101] 10
  Mem.allocString 249 [107, 101, 121, 95, 102, 105, 108, 101] 9

def alloc_5 : M Unit := do
  Mem.allocString 250 [82, 101, 102, 101, 114, 101, 114, 58, 32, 37, 115, 13, 10] 14
  Mem.allocString 251 [37, 115, 13, 10] 5
  Mem.allocString 252 [104, 101, 97, 100, 101, 114, 115] 8
  Mem.allocString 253 [105, 99, 121] 4
  Mem.allocString 254 [114, 116, 115, 112] 5
  Mem.allocString 255 [66, 114, 111, 107, 101, 110, 32, 70, 70, 109, 112, 101, 103, 32, 82, 84, 83, 80, 32, 65, 80, 73, 32, 61, 62, 32, 110, 111, 116, 32, 115, 101, 116, 116, 105, 110, 103, 32, 116, 105, 109, 101, 111, 117, 116, 46, 10] 48
  Mem.allocString 256 [37, 108, 108, 100] 5
  Mem.allocString 257 [116, 105, 109, 101, 111, 117, 116] 8
  Mem.allocString 258 [104, 116, 116, 112, 95, 112, 114, 111, 120, 121] 11
  Mem.allocString 259 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 50, 54, 49] 33
  Mem.allocString 260 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 50, 54, 57] 33
  Mem.allocString 261 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 50, 55, 48] 33
  Mem.allocString 262 [114, 116, 115, 112, 115] 6
  Mem.allocString 263 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 50, 55, 53] 33
  Mem.allocString 264 [98, 108, 117, 114, 97, 121] 7
  Mem.allocString 265 [100, 118, 100] 4
  Mem.allocString 266 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 51, 48, 51] 33
  Mem.allocString 267 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 51, 48, 54] 33
  Mem.allocString 268 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 51, 48, 55] 33
  Mem.allocString 269 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 51, 48, 57] 33
  Mem.allocString 270 [58, 47, 63, 35, 91, 93, 64, 33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61, 37] 20
  Mem.allocString 271 [78, 111, 32, 85, 82, 76, 10] 8
  Mem.allocString 272 [114, 116, 115, 112, 58] 6
  Mem.allocString 273 [114, 116, 115, 112, 115, 58] 7
  Mem.allocString 274 [114, 116, 112, 58] 5
  Mem.allocString 275 [109, 109, 115, 58, 47, 47] 7
  Mem.allocString 276 [109, 109, 115, 104, 116, 116, 112, 58, 47, 47] 11
  Mem.allocString 277 [109, 109, 115, 104, 58, 47, 47, 37, 46, 42, 115] 12
  Mem.allocString 278 [100, 97, 118, 58, 47, 47] 7
  Mem.allocString 279 [119, 101, 98, 100, 97, 118, 58, 47, 47] 10
  Mem.allocString 280 [104, 116, 116, 112, 58, 47, 47, 37, 46, 42, 115] 12
  Mem.allocString 281 [100, 97, 118, 115, 58, 47, 47] 8
  Mem.allocString 282 [119, 101, 98, 100, 97, 118, 115, 58, 47, 47] 11
  Mem.allocString 283 [104, 116, 116, 112, 115, 58, 47, 47, 37, 46, 42, 115] 13
  Mem.allocString 284 [114, 101, 99, 111, 110, 110, 101, 99, 116] 10
  Mem.allocString 285 [114, 101, 99, 111, 110, 110, 101, 99, 116, 95, 100, 101, 108, 97, 121, 95, 109, 97, 120] 20
  Mem.allocString 286 [55] 2
  Mem.allocString 287 [102, 108, 118] 4
  Mem.allocString 288 [80, 114, 111, 116, 111, 99, 111, 108, 32, 110, 111, 116, 32, 102, 111, 117, 110, 100, 46, 32, 77, 97, 107, 101, 32, 115, 117, 114, 101, 32, 70, 70, 109, 112, 101, 103, 32, 105, 115, 32, 99, 111, 109, 112, 105, 108, 101, 100, 32, 119, 105, 116, 104, 32, 110, 101, 116, 119, 111, 114, 107, 105, 110, 103, 32, 115, 117, 112, 112, 111, 114, 116, 46, 10] 75
  Mem.allocString 289 [109, 105, 109, 101, 95, 116, 121, 112, 101] 10
  Mem.allocString 290 [108, 111, 99, 97, 116, 105, 111, 110] 9
  Mem.allocString 291 [105, 99, 121, 95, 109, 101, 116, 97, 100, 97, 116, 97, 95, 104, 101, 97, 100, 101, 114, 115] 21
  Mem.allocString 292 [105, 99, 121, 95, 109, 101, 116, 97, 100, 97, 116, 97, 95, 112, 97, 99, 107, 101, 116] 20
  Mem.allocString 293 [104, 101, 120, 58, 47, 47] 7
  Mem.allocString 294 [109, 101, 109, 111, 114, 121, 58, 47, 47] 10
  Mem.allocString 295 [73, 110, 118, 97, 108, 105, 100, 32, 100, 97, 116, 97, 46, 10] 15
  Mem.allocString 296 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 109, 101, 109, 111, 114, 121, 46, 99] 31
  Mem.allocString 297 [115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 115, 116, 114, 101, 97, 109, 95, 109, 101, 109, 111, 114, 121, 95, 111, 112, 101, 110, 40, 115, 116, 114, 117, 99, 116, 32, 109, 112, 118, 95, 103, 108, 111, 98, 97, 108, 32, 42, 44, 32, 118, 111, 105, 100, 32, 42, 44, 32, 105, 110, 116, 41] 68
  Mem.allocString 298 [46, 46, 47, 46, 109, 112, 118, 47, 109, 105, 115, 99, 47, 98, 115, 116, 114, 46, 104, 58, 53, 53] 23
  Mem.allocString 299 [69, 120, 112, 101, 99, 116, 101, 100, 32, 115, 108, 105, 99, 101, 58, 47, 47, 115, 116, 97, 114, 116, 91, 45, 101, 110, 100, 93, 64, 85, 82, 76, 58, 32, 39, 37, 115, 39, 10] 40

def alloc_6 : M Unit := do
  Mem.allocString 300 [85, 82, 76, 32, 101, 120, 112, 101, 99, 116, 101, 100, 32, 116, 111, 32, 102, 111, 108, 108, 111, 119, 32, 39, 115, 108, 105, 99, 101, 58, 47, 47, 115, 116, 97, 114, 116, 91, 45, 101, 110, 100, 93, 64, 39, 58, 32, 39, 37, 115, 39, 46, 10] 54
  Mem.allocString 301 [84, 104, 101, 32, 98, 121, 116, 101, 32, 114, 97, 110, 103, 101, 32, 109, 117, 115, 116, 32, 104, 97, 118, 101, 32, 97, 32, 115, 116, 97, 114, 116, 44, 32, 97, 110, 100, 32, 105, 116, 32, 99, 97, 110, 39, 116, 32, 98, 101, 32, 110, 101, 103, 97, 116, 105, 118, 101, 58, 32, 39, 37, 115, 39, 10] 66
  Mem.allocString 302 [84, 104, 101, 32, 98, 121, 116, 101, 32, 114, 97, 110, 103, 101, 32, 101, 110, 100, 32, 99, 97, 110, 32, 98, 101, 32, 111, 109, 105, 116, 116, 101, 100, 44, 32, 98, 117, 116, 32, 105, 116, 32, 99, 97, 110, 39, 116, 32, 98, 101, 32, 101, 109, 112, 116, 121, 58, 32, 39, 37, 115, 39, 10] 64
  Mem.allocString 303 [115, 108, 105, 99, 101, 95, 115, 116, 97, 114, 116] 12
  Mem.allocString 304 [43] 2
  Mem.allocString 305 [115, 108, 105, 99, 101, 95, 109, 97, 120, 95, 101, 110, 100] 14
  Mem.allocString 306 [84, 104, 101, 32, 98, 121, 116, 101, 32, 114, 97, 110, 103, 101, 32, 101, 110, 100, 32, 111, 118, 101, 114, 102, 108, 111, 119, 115, 58, 32, 39, 37, 115, 39, 10] 36
  Mem.allocString 307 [84, 104, 101, 32, 98, 121, 116, 101, 32, 114, 97, 110, 103, 101, 32, 101, 110, 100, 32, 40, 37, 108, 100, 41, 32, 99, 97, 110, 39, 116, 32, 98, 101, 32, 115, 109, 97, 108, 108, 101, 114, 32, 116, 104, 97, 110, 32, 116, 104, 101, 32, 115, 116, 97, 114, 116, 32, 40, 37, 108, 100, 41, 58, 32, 39, 37, 115, 39, 10] 70
  Mem.allocString 308 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 115, 108, 105, 99, 101, 46, 99, 58, 49, 52, 55] 34
  Mem.allocString 309 [78, 111, 110, 45, 115, 101, 101, 107, 97, 98, 108, 101, 32, 115, 116, 114, 101, 97, 109, 32, 39, 37, 115, 39, 32, 99, 97, 110, 39, 116, 32, 98, 101, 32, 117, 115, 101, 100, 32, 119, 105, 116, 104, 32, 39, 115, 108, 105, 99, 101, 58, 47, 47, 39, 10] 56
  Mem.allocString 310 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 98, 115, 116, 114, 46, 99, 58, 53, 52] 32
  Mem.allocString 311 [101, 110, 118, 58, 47, 47] 7
  Mem.allocString 312 [67, 111, 117, 108, 100, 32, 110, 111, 116, 32, 114, 101, 97, 100, 32, 102, 114, 111, 109, 32, 101, 110, 118, 105, 114, 111, 110, 109, 101, 110, 116, 32, 118, 97, 114, 105, 97, 98, 108, 101, 32, 39, 37, 46, 42, 115, 39, 10] 49
  Mem.allocStatic 313 24 8
  Mem.allocStatic 314 24 8
  Mem.allocString 315 [117, 116, 102, 45, 56] 6
  Mem.allocString 316 [117, 116, 102, 45, 49, 54, 108, 101] 9
  Mem.allocString 317 [117, 116, 102, 45, 49, 54, 98, 101] 9
  Mem.allocStatic 318 192 8
  Mem.allocString 319 [13, 10] 3
  Mem.allocString 320 [10] 2
  Mem.allocString 321 [115, 45, 62, 108, 101, 110, 32, 60, 61, 32, 115, 105, 122, 101] 15
  Mem.allocString 322 [46, 46, 47, 46, 109, 112, 118, 47, 109, 105, 115, 99, 47, 98, 115, 116, 114, 46, 99] 20
  Mem.allocString 323 [118, 111, 105, 100, 32, 114, 101, 115, 105, 122, 101, 95, 97, 112, 112, 101, 110, 100, 40, 118, 111, 105, 100, 32, 42, 44, 32, 98, 115, 116, 114, 32, 42, 44, 32, 115, 105, 122, 101, 95, 116, 41] 43
  Mem.allocString 324 [46, 46, 47, 46, 109, 112, 118, 47, 109, 105, 115, 99, 47, 98, 115, 116, 114, 46, 99, 58, 51, 55, 48] 24
  Mem.allocString 325 [46, 46, 47, 46, 109, 112, 118, 47, 109, 105, 115, 99, 47, 98, 115, 116, 114, 46, 99, 58, 52, 52, 52] 24
  Mem.allocString 326 [117, 116, 102, 56] 5
  Mem.allocString 327 [70, 111, 114, 99, 105, 110, 103, 32, 99, 104, 97, 114, 115, 101, 116, 32, 39, 37, 115, 39, 46, 10] 23
  Mem.allocString 328 [68, 97, 116, 97, 32, 104, 97, 115, 32, 97, 32, 66, 79, 77, 44, 32, 97, 115, 115, 117, 109, 105, 110, 103, 32, 37, 115, 32, 97, 115, 32, 99, 104, 97, 114, 115, 101, 116, 46, 10] 41
  Mem.allocString 329 [97, 117, 116, 111] 5
  Mem.allocString 330 [68, 97, 116, 97, 32, 108, 111, 111, 107, 115, 32, 108, 105, 107, 101, 32, 85, 84, 70, 45, 56, 44, 32, 105, 103, 110, 111, 114, 105, 110, 103, 32, 117, 115, 101, 114, 45, 112, 114, 111, 118, 105, 100, 101, 100, 32, 99, 104, 97, 114, 115, 101, 116, 46, 10] 56
  Mem.allocString 331 [67, 104, 97, 114, 115, 101, 116, 32, 97, 117, 116, 111, 45, 100, 101, 116, 101, 99, 116, 105, 111, 110, 32, 102, 97, 105, 108, 101, 100, 46, 10] 32
  Mem.allocString 332 [85, 84, 70, 45, 56, 45, 66, 82, 79, 75, 69, 78] 13
  Mem.allocString 333 [85, 115, 105, 110, 103, 32, 99, 104, 97, 114, 115, 101, 116, 32, 39, 37, 115, 39, 46, 10] 21
  Mem.allocString 334 [46, 46, 47, 46, 109, 112, 118, 47, 99, 111, 109, 109, 111, 110, 47, 116, 97, 103, 115, 46, 99, 58, 52, 49] 25
  Mem.allocString 335 [46, 46, 47, 46, 109, 112, 118, 47, 99, 111, 109, 109, 111, 110, 47, 116, 97, 103, 115, 46, 99, 58, 52, 50] 25
  Mem.allocString 336 [67, 111, 117, 108, 100, 32, 110, 111, 116, 32, 115, 101, 116, 32, 65, 86, 79, 112, 116, 105, 111, 110, 32, 37, 115, 61, 39, 37, 115, 39, 10] 32

def init_0_0 : M Unit := do
  Mem.zero Statics.g_mp_network_conf 8
  Mem.store Statics.cl_1 Statics.str_2
  let t1 : Ptr ← Ptr.add Statics.cl_1 1 8
  Mem.store t1 Statics.x_m_option_type_string_list
  let t2 : Ptr ← Ptr.add Statics.cl_1 1 16
  Mem.zero t2 8
  let t3 : Ptr ← Ptr.add Statics.cl_1 1 24
  Mem.zero t3 1
  let t4 : Ptr ← Ptr.add Statics.cl_1 1 25
  Mem.zero t4 1
  let t5 : Ptr ← Ptr.add Statics.cl_1 1 28
  Mem.store t5 (UInt.toS 32 ((32 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t6 : Ptr ← Ptr.add Statics.cl_1 1 32
  Mem.zero t6 8
  let t7 : Ptr ← Ptr.add Statics.cl_1 1 40
  Mem.zero t7 8
  let t8 : Ptr ← Ptr.add Statics.cl_1 1 48
  Mem.zero t8 8
  let t9 : Ptr ← Ptr.add Statics.cl_1 1 56
  Mem.zero t9 8
  let t10 : Ptr ← Ptr.add Statics.cl_1 1 64
  Mem.zero t10 8
  let t11 : Ptr ← Ptr.add Statics.cl_1 1 72
  Mem.zero t11 8
  let t12 : Ptr ← Ptr.add Statics.cl_1 1 80
  Mem.zero t12 8
  let t13 : Ptr ← Ptr.add Statics.cl_1 1 88
  Mem.store t13 Statics.str_4
  let t14 : Ptr ← Ptr.add Statics.cl_1 1 96
  Mem.store t14 Statics.x_m_option_type_string
  let t15 : Ptr ← Ptr.add Statics.cl_1 1 104
  Mem.zero t15 8
  let t16 : Ptr ← Ptr.add Statics.cl_1 1 112
  Mem.zero t16 1
  let t17 : Ptr ← Ptr.add Statics.cl_1 1 113
  Mem.zero t17 1
  let t18 : Ptr ← Ptr.add Statics.cl_1 1 116
  Mem.store t18 (UInt.toS 32 ((16 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t19 : Ptr ← Ptr.add Statics.cl_1 1 120
  Mem.zero t19 8
  let t20 : Ptr ← Ptr.add Statics.cl_1 1 128
  Mem.zero t20 8
  let t21 : Ptr ← Ptr.add Statics.cl_1 1 136
  Mem.zero t21 8
  let t22 : Ptr ← Ptr.add Statics.cl_1 1 144
  Mem.zero t22 8
  let t23 : Ptr ← Ptr.add Statics.cl_1 1 152
  Mem.zero t23 8
  let t24 : Ptr ← Ptr.add Statics.cl_1 1 160
  Mem.zero t24 8
  let t25 : Ptr ← Ptr.add Statics.cl_1 1 168
  Mem.zero t25 8
  let t26 : Ptr ← Ptr.add Statics.cl_1 1 176
  Mem.store t26 Statics.str_6
  let t27 : Ptr ← Ptr.add Statics.cl_1 1 184
  Mem.store t27 Statics.x_m_option_type_string
  let t28 : Ptr ← Ptr.add Statics.cl_1 1 192
  Mem.zero t28 8
  let t29 : Ptr ← Ptr.add Statics.cl_1 1 200
  Mem.zero t29 1

def init_0_1 : M Unit := do
  let t30 : Ptr ← Ptr.add Statics.cl_1 1 201
  Mem.zero t30 1
  let t31 : Ptr ← Ptr.add Statics.cl_1 1 204
  Mem.store t31 (UInt.toS 32 ((24 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t32 : Ptr ← Ptr.add Statics.cl_1 1 208
  Mem.zero t32 8
  let t33 : Ptr ← Ptr.add Statics.cl_1 1 216
  Mem.zero t33 8
  let t34 : Ptr ← Ptr.add Statics.cl_1 1 224
  Mem.zero t34 8
  let t35 : Ptr ← Ptr.add Statics.cl_1 1 232
  Mem.zero t35 8
  let t36 : Ptr ← Ptr.add Statics.cl_1 1 240
  Mem.zero t36 8
  let t37 : Ptr ← Ptr.add Statics.cl_1 1 248
  Mem.zero t37 8
  let t38 : Ptr ← Ptr.add Statics.cl_1 1 256
  Mem.zero t38 8
  let t39 : Ptr ← Ptr.add Statics.cl_1 1 264
  Mem.store t39 Statics.str_7
  let t40 : Ptr ← Ptr.add Statics.cl_1 1 272
  Mem.store t40 Statics.x_m_option_type_bool
  let t41 : Ptr ← Ptr.add Statics.cl_1 1 280
  Mem.zero t41 8
  let t42 : Ptr ← Ptr.add Statics.cl_1 1 288
  Mem.zero t42 1
  let t43 : Ptr ← Ptr.add Statics.cl_1 1 289
  Mem.zero t43 1
  let t44 : Ptr ← Ptr.add Statics.cl_1 1 292
  Mem.store t44 (UInt.toS 32 ((0 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t45 : Ptr ← Ptr.add Statics.cl_1 1 296
  Mem.zero t45 8
  let t46 : Ptr ← Ptr.add Statics.cl_1 1 304
  Mem.zero t46 8
  let t47 : Ptr ← Ptr.add Statics.cl_1 1 312
  Mem.zero t47 8
  let t48 : Ptr ← Ptr.add Statics.cl_1 1 320
  Mem.zero t48 8
  let t49 : Ptr ← Ptr.add Statics.cl_1 1 328
  Mem.zero t49 8
  let t50 : Ptr ← Ptr.add Statics.cl_1 1 336
  Mem.zero t50 8
  let t51 : Ptr ← Ptr.add Statics.cl_1 1 344
  Mem.zero t51 8
  let t52 : Ptr ← Ptr.add Statics.cl_1 1 352
  Mem.store t52 Statics.str_9
  let t53 : Ptr ← Ptr.add Statics.cl_1 1 360
  Mem.store t53 Statics.x_m_option_type_string
  let t54 : U64 ← UInt.shl (1 : U64) (SInt.toInt (61 : I32))
  let t55 : Ptr ← Ptr.add Statics.cl_1 1 368
  Mem.store t55 t54
  let t56 : Ptr ← Ptr.add Statics.cl_1 1 376
  Mem.zero t56 1
  let t57 : Ptr ← Ptr.add Statics.cl_1 1 377
  Mem.zero t57 1
  let t58 : Ptr ← Ptr.add Statics.cl_1 1 380
  Mem.store t58 (UInt.toS 32 ((8 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t59 : Ptr ← Ptr.add Statics.cl_1 1 384
  Mem.zero t59 8
  let t60 : Ptr ← Ptr.add Statics.cl_1 1 392
  Mem.zero t60 8

def init_0_2 : M Unit := do
  let t61 : Ptr ← Ptr.add Statics.cl_1 1 400
  Mem.zero t61 8
  let t62 : Ptr ← Ptr.add Statics.cl_1 1 408
  Mem.zero t62 8
  let t63 : Ptr ← Ptr.add Statics.cl_1 1 416
  Mem.zero t63 8
  let t64 : Ptr ← Ptr.add Statics.cl_1 1 424
  Mem.zero t64 8
  let t65 : Ptr ← Ptr.add Statics.cl_1 1 432
  Mem.zero t65 8
  let t66 : Ptr ← Ptr.add Statics.cl_1 1 440
  Mem.store t66 Statics.str_10
  let t67 : Ptr ← Ptr.add Statics.cl_1 1 448
  Mem.store t67 Statics.x_m_option_type_bool
  let t68 : Ptr ← Ptr.add Statics.cl_1 1 456
  Mem.zero t68 8
  let t69 : Ptr ← Ptr.add Statics.cl_1 1 464
  Mem.zero t69 1
  let t70 : Ptr ← Ptr.add Statics.cl_1 1 465
  Mem.zero t70 1
  let t71 : Ptr ← Ptr.add Statics.cl_1 1 468
  Mem.store t71 (UInt.toS 32 ((40 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t72 : Ptr ← Ptr.add Statics.cl_1 1 472
  Mem.zero t72 8
  let t73 : Ptr ← Ptr.add Statics.cl_1 1 480
  Mem.zero t73 8
  let t74 : Ptr ← Ptr.add Statics.cl_1 1 488
  Mem.zero t74 8
  let t75 : Ptr ← Ptr.add Statics.cl_1 1 496
  Mem.zero t75 8
  let t76 : Ptr ← Ptr.add Statics.cl_1 1 504
  Mem.zero t76 8
  let t77 : Ptr ← Ptr.add Statics.cl_1 1 512
  Mem.zero t77 8
  let t78 : Ptr ← Ptr.add Statics.cl_1 1 520
  Mem.zero t78 8
  let t79 : Ptr ← Ptr.add Statics.cl_1 1 528
  Mem.store t79 Statics.str_11
  let t80 : Ptr ← Ptr.add Statics.cl_1 1 536
  Mem.store t80 Statics.x_m_option_type_string
  let t81 : U64 ← UInt.shl (1 : U64) (SInt.toInt (61 : I32))
  let t82 : Ptr ← Ptr.add Statics.cl_1 1 544
  Mem.store t82 t81
  let t83 : Ptr ← Ptr.add Statics.cl_1 1 552
  Mem.zero t83 1
  let t84 : Ptr ← Ptr.add Statics.cl_1 1 553
  Mem.zero t84 1
  let t85 : Ptr ← Ptr.add Statics.cl_1 1 556
  Mem.store t85 (UInt.toS 32 ((48 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t86 : Ptr ← Ptr.add Statics.cl_1 1 560
  Mem.zero t86 8
  let t87 : Ptr ← Ptr.add Statics.cl_1 1 568
  Mem.zero t87 8
  let t88 : Ptr ← Ptr.add Statics.cl_1 1 576
  Mem.zero t88 8
  let t89 : Ptr ← Ptr.add Statics.cl_1 1 584
  Mem.zero t89 8
  let t90 : Ptr ← Ptr.add Statics.cl_1 1 592
  Mem.zero t90 8
  let t91 : Ptr ← Ptr.add Statics.cl_1 1 600
  Mem.zero t91 8

def init_0_3 : M Unit := do
  let t92 : Ptr ← Ptr.add Statics.cl_1 1 608
  Mem.zero t92 8
  let t93 : Ptr ← Ptr.add Statics.cl_1 1 616
  Mem.store t93 Statics.str_12
  let t94 : Ptr ← Ptr.add Statics.cl_1 1 624
  Mem.store t94 Statics.x_m_option_type_string
  let t95 : U64 ← UInt.shl (1 : U64) (SInt.toInt (61 : I32))
  let t96 : Ptr ← Ptr.add Statics.cl_1 1 632
  Mem.store t96 t95
  let t97 : Ptr ← Ptr.add Statics.cl_1 1 640
  Mem.zero t97 1
  let t98 : Ptr ← Ptr.add Statics.cl_1 1 641
  Mem.zero t98 1
  let t99 : Ptr ← Ptr.add Statics.cl_1 1 644
  Mem.store t99 (UInt.toS 32 ((56 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t100 : Ptr ← Ptr.add Statics.cl_1 1 648
  Mem.zero t100 8
  let t101 : Ptr ← Ptr.add Statics.cl_1 1 656
  Mem.zero t101 8
  let t102 : Ptr ← Ptr.add Statics.cl_1 1 664
  Mem.zero t102 8
  let t103 : Ptr ← Ptr.add Statics.cl_1 1 672
  Mem.zero t103 8
  let t104 : Ptr ← Ptr.add Statics.cl_1 1 680
  Mem.zero t104 8
  let t105 : Ptr ← Ptr.add Statics.cl_1 1 688
  Mem.zero t105 8
  let t106 : Ptr ← Ptr.add Statics.cl_1 1 696
  Mem.zero t106 8
  let t107 : Ptr ← Ptr.add Statics.cl_1 1 704
  Mem.store t107 Statics.str_13
  let t108 : Ptr ← Ptr.add Statics.cl_1 1 712
  Mem.store t108 Statics.x_m_option_type_string
  let t109 : U64 ← UInt.shl (1 : U64) (SInt.toInt (61 : I32))
  let t110 : Ptr ← Ptr.add Statics.cl_1 1 720
  Mem.store t110 t109
  let t111 : Ptr ← Ptr.add Statics.cl_1 1 728
  Mem.zero t111 1
  let t112 : Ptr ← Ptr.add Statics.cl_1 1 729
  Mem.zero t112 1
  let t113 : Ptr ← Ptr.add Statics.cl_1 1 732
  Mem.store t113 (UInt.toS 32 ((64 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t114 : Ptr ← Ptr.add Statics.cl_1 1 736
  Mem.zero t114 8
  let t115 : Ptr ← Ptr.add Statics.cl_1 1 744
  Mem.zero t115 8
  let t116 : Ptr ← Ptr.add Statics.cl_1 1 752
  Mem.zero t116 8
  let t117 : Ptr ← Ptr.add Statics.cl_1 1 760
  Mem.zero t117 8
  let t118 : Ptr ← Ptr.add Statics.cl_1 1 768
  Mem.zero t118 8
  let t119 : Ptr ← Ptr.add Statics.cl_1 1 776
  Mem.zero t119 8
  let t120 : Ptr ← Ptr.add Statics.cl_1 1 784
  Mem.zero t120 8
  let t121 : Ptr ← Ptr.add Statics.cl_1 1 792
  Mem.store t121 Statics.str_14
  let t122 : Ptr ← Ptr.add Statics.cl_1 1 800
  Mem.store t122 Statics.x_m_option_type_double

def init_0_4 : M Unit := do
  let t123 : Ptr ← Ptr.add Statics.cl_1 1 808
  Mem.zero t123 8
  let t124 : Ptr ← Ptr.add Statics.cl_1 1 816
  Mem.zero t124 1
  let t125 : Ptr ← Ptr.add Statics.cl_1 1 817
  Mem.zero t125 1
  let t126 : Ptr ← Ptr.add Statics.cl_1 1 820
  Mem.store t126 (UInt.toS 32 ((72 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t127 : F64 ← F64.ofS (0 : I32)
  let t128 : Ptr ← Ptr.add Statics.cl_1 1 824
  Mem.store t128 t127
  let t129 : Ptr ← Ptr.add Statics.cl_1 1 832
  Mem.store t129 (Float.ofBits 0x7fefffffffffffff)
  let t130 : Ptr ← Ptr.add Statics.cl_1 1 840
  Mem.zero t130 8
  let t131 : Ptr ← Ptr.add Statics.cl_1 1 848
  Mem.zero t131 8
  let t132 : Ptr ← Ptr.add Statics.cl_1 1 856
  Mem.zero t132 8
  let t133 : Ptr ← Ptr.add Statics.cl_1 1 864
  Mem.zero t133 8
  let t134 : Ptr ← Ptr.add Statics.cl_1 1 872
  Mem.zero t134 8
  let t135 : Ptr ← Ptr.add Statics.cl_1 1 880
  Mem.store t135 Statics.str_16
  let t136 : Ptr ← Ptr.add Statics.cl_1 1 888
  Mem.store t136 Statics.x_m_option_type_string
  let t137 : Ptr ← Ptr.add Statics.cl_1 1 896
  Mem.zero t137 8
  let t138 : Ptr ← Ptr.add Statics.cl_1 1 904
  Mem.zero t138 1
  let t139 : Ptr ← Ptr.add Statics.cl_1 1 905
  Mem.zero t139 1
  let t140 : Ptr ← Ptr.add Statics.cl_1 1 908
  Mem.store t140 (UInt.toS 32 ((80 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t141 : Ptr ← Ptr.add Statics.cl_1 1 912
  Mem.zero t141 8
  let t142 : Ptr ← Ptr.add Statics.cl_1 1 920
  Mem.zero t142 8
  let t143 : Ptr ← Ptr.add Statics.cl_1 1 928
  Mem.zero t143 8
  let t144 : Ptr ← Ptr.add Statics.cl_1 1 936
  Mem.zero t144 8
  let t145 : Ptr ← Ptr.add Statics.cl_1 1 944
  Mem.zero t145 8
  let t146 : Ptr ← Ptr.add Statics.cl_1 1 952
  Mem.zero t146 8
  let t147 : Ptr ← Ptr.add Statics.cl_1 1 960
  Mem.zero t147 8
  let t148 : Ptr ← Ptr.add Statics.cl_1 1 968
  Mem.store t148 Ptr.null
  let t149 : Ptr ← Ptr.add Statics.cl_1 1 976
  Mem.zero t149 8
  let t150 : Ptr ← Ptr.add Statics.cl_1 1 984
  Mem.zero t150 8
  let t151 : Ptr ← Ptr.add Statics.cl_1 1 992
  Mem.zero t151 1
  let t152 : Ptr ← Ptr.add Statics.cl_1 1 993
  Mem.zero t152 1
  let t153 : Ptr ← Ptr.add Statics.cl_1 1 996
  Mem.zero t153 4

def init_0_5 : M Unit := do
  let t154 : Ptr ← Ptr.add Statics.cl_1 1 1000
  Mem.zero t154 8
  let t155 : Ptr ← Ptr.add Statics.cl_1 1 1008
  Mem.zero t155 8
  let t156 : Ptr ← Ptr.add Statics.cl_1 1 1016
  Mem.zero t156 8
  let t157 : Ptr ← Ptr.add Statics.cl_1 1 1024
  Mem.zero t157 8
  let t158 : Ptr ← Ptr.add Statics.cl_1 1 1032
  Mem.zero t158 8
  let t159 : Ptr ← Ptr.add Statics.cl_1 1 1040
  Mem.zero t159 8
  let t160 : Ptr ← Ptr.add Statics.cl_1 1 1048
  Mem.zero t160 8
  let t161 : Ptr ← Ptr.add Statics.g_mp_network_conf 1 8
  Mem.store t161 Statics.cl_1
  let t162 : Ptr ← Ptr.add Statics.g_mp_network_conf 1 16
  Mem.store t162 (88 : U64)
  Mem.zero Statics.cl_17 1
  let t163 : Ptr ← Ptr.add Statics.cl_17 1 8
  Mem.zero t163 8
  let t164 : Ptr ← Ptr.add Statics.cl_17 1 16
  Mem.store t164 Statics.str_18
  let t165 : Ptr ← Ptr.add Statics.cl_17 1 24
  Mem.zero t165 8
  let t166 : Ptr ← Ptr.add Statics.cl_17 1 32
  Mem.zero t166 8
  let t167 : Ptr ← Ptr.add Statics.cl_17 1 40
  Mem.zero t167 1
  let t168 : Ptr ← Ptr.add Statics.cl_17 1 48
  Mem.zero t168 8
  let t169 : Ptr ← Ptr.add Statics.cl_17 1 56
  Mem.zero t169 8
  let t170 : Ptr ← Ptr.add Statics.cl_17 1 64
  Mem.zero t170 8
  let t171 : F64 ← F64.ofS (60 : I32)
  let t172 : Ptr ← Ptr.add Statics.cl_17 1 72
  Mem.store t172 t171
  let t173 : Ptr ← Ptr.add Statics.cl_17 1 80
  Mem.zero t173 8
  let t174 : Ptr ← Ptr.add Statics.g_mp_network_conf 1 24
  Mem.store t174 Statics.cl_17
  let t175 : Ptr ← Ptr.add Statics.g_mp_network_conf 1 32
  Mem.zero t175 8
  let t176 : Ptr ← Ptr.add Statics.g_mp_network_conf 1 40
  Mem.zero t176 8

def init_19_0 : M Unit := do
  Mem.storeList Statics.g_Stream_Stream_c_bom [Statics.str_20, Statics.str_21, Statics.str_22]

def init_23_0 : M Unit := do
  Mem.zero Statics.g_Stream_Stream_c_hex_digits 17
  Mem.storeRaw Statics.g_Stream_Stream_c_hex_digits [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70]

def init_24_0 : M Unit := do
  Mem.zero Statics.g_stream_conf 8
  Mem.store Statics.cl_25 Statics.str_26
  let t1 : Ptr ← Ptr.add Statics.cl_25 1 8
  Mem.store t1 Statics.x_m_option_type_byte_size
  let t2 : Ptr ← Ptr.add Statics.cl_25 1 16
  Mem.zero t2 8
  let t3 : Ptr ← Ptr.add Statics.cl_25 1 24
  Mem.zero t3 1
  let t4 : Ptr ← Ptr.add Statics.cl_25 1 25
  Mem.zero t4 1
  let t5 : Ptr ← Ptr.add Statics.cl_25 1 28
  Mem.store t5 (UInt.toS 32 ((0 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t6 : I32 ← SInt.mul (2048 : I32) (2 : I32)
  let t7 : F64 ← F64.ofS t6
  let t8 : Ptr ← Ptr.add Statics.cl_25 1 32
  Mem.store t8 t7
  let t9 : I32 ← SInt.mul (512 : I32) (1024 : I32)
  let t10 : I32 ← SInt.mul t9 (1024 : I32)
  let t11 : F64 ← F64.ofS t10
  let t12 : Ptr ← Ptr.add Statics.cl_25 1 40
  Mem.store t12 t11
  let t13 : Ptr ← Ptr.add Statics.cl_25 1 48
  Mem.zero t13 8
  let t14 : Ptr ← Ptr.add Statics.cl_25 1 56
  Mem.zero t14 8
  let t15 : Ptr ← Ptr.add Statics.cl_25 1 64
  Mem.zero t15 8
  let t16 : Ptr ← Ptr.add Statics.cl_25 1 72
  Mem.zero t16 8
  let t17 : Ptr ← Ptr.add Statics.cl_25 1 80
  Mem.zero t17 8
  let t18 : Ptr ← Ptr.add Statics.cl_25 1 88
  Mem.store t18 Statics.str_28
  let t19 : Ptr ← Ptr.add Statics.cl_25 1 96
  Mem.store t19 Statics.x_m_option_type_bool
  let t20 : Ptr ← Ptr.add Statics.cl_25 1 104
  Mem.zero t20 8
  let t21 : Ptr ← Ptr.add Statics.cl_25 1 112
  Mem.zero t21 1
  let t22 : Ptr ← Ptr.add Statics.cl_25 1 113
  Mem.zero t22 1
  let t23 : Ptr ← Ptr.add Statics.cl_25 1 116
  Mem.store t23 (UInt.toS 32 ((8 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t24 : Ptr ← Ptr.add Statics.cl_25 1 120
  Mem.zero t24 8
  let t25 : Ptr ← Ptr.add Statics.cl_25 1 128
  Mem.zero t25 8
  let t26 : Ptr ← Ptr.add Statics.cl_25 1 136
  Mem.zero t26 8
  let t27 : Ptr ← Ptr.add Statics.cl_25 1 144
  Mem.zero t27 8
  let t28 : Ptr ← Ptr.add Statics.cl_25 1 152
  Mem.zero t28 8
  let t29 : Ptr ← Ptr.add Statics.cl_25 1 160
  Mem.zero t29 8
  let t30 : Ptr ← Ptr.add Statics.cl_25 1 168
  Mem.zero t30 8
  let t31 : Ptr ← Ptr.add Statics.cl_25 1 176
  Mem.store t31 Ptr.null
  let t32 : Ptr ← Ptr.add Statics.cl_25 1 184
  Mem.zero t32 8

def init_24_1 : M Unit := do
  let t33 : Ptr ← Ptr.add Statics.cl_25 1 192
  Mem.zero t33 8
  let t34 : Ptr ← Ptr.add Statics.cl_25 1 200
  Mem.zero t34 1
  let t35 : Ptr ← Ptr.add Statics.cl_25 1 201
  Mem.zero t35 1
  let t36 : Ptr ← Ptr.add Statics.cl_25 1 204
  Mem.zero t36 4
  let t37 : Ptr ← Ptr.add Statics.cl_25 1 208
  Mem.zero t37 8
  let t38 : Ptr ← Ptr.add Statics.cl_25 1 216
  Mem.zero t38 8
  let t39 : Ptr ← Ptr.add Statics.cl_25 1 224
  Mem.zero t39 8
  let t40 : Ptr ← Ptr.add Statics.cl_25 1 232
  Mem.zero t40 8
  let t41 : Ptr ← Ptr.add Statics.cl_25 1 240
  Mem.zero t41 8
  let t42 : Ptr ← Ptr.add Statics.cl_25 1 248
  Mem.zero t42 8
  let t43 : Ptr ← Ptr.add Statics.cl_25 1 256
  Mem.zero t43 8
  let t44 : Ptr ← Ptr.add Statics.g_stream_conf 1 8
  Mem.store t44 Statics.cl_25
  let t45 : Ptr ← Ptr.add Statics.g_stream_conf 1 16
  Mem.store t45 (16 : U64)
  let t46 : I32 ← SInt.mul (128 : I32) (1024 : I32)
  Mem.store Statics.cl_29 (SInt.toS 64 t46)
  let t47 : Ptr ← Ptr.add Statics.cl_29 1 8
  Mem.zero t47 1
  let t48 : Ptr ← Ptr.add Statics.g_stream_conf 1 24
  Mem.store t48 Statics.cl_29
  let t49 : Ptr ← Ptr.add Statics.g_stream_conf 1 32
  Mem.zero t49 8
  let t50 : Ptr ← Ptr.add Statics.g_stream_conf 1 40
  Mem.zero t50 8

def init_30_0 : M Unit := do
  Mem.storeList Statics.g_Stream_Stream_c_stream_list [Statics.g_stream_info_mpv, Statics.g_stream_info_avdevice, Statics.g_stream_info_memory, Statics.g_stream_info_null, Statics.g_stream_info_mf, Statics.g_stream_info_edl, Statics.g_stream_info_file, Statics.g_stream_info_slice, Statics.g_stream_info_aes_ctr, Statics.g_stream_info_fd, Statics.g_stream_info_cb, Statics.g_stream_info_ffmpeg, Statics.g_stream_info_ffmpeg_unsafe, Statics.g_stream_info_env]

def init_45_0 : M Unit := do
  Mem.zero Statics.g_Stream_Stream_c_url_default_ok 67
  Mem.storeRaw Statics.g_Stream_Stream_c_url_default_ok [97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 45, 46, 95, 126]

def init_39_0 : M Unit := do
  Mem.store Statics.g_stream_info_aes_ctr Statics.str_46
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_aes_ctr_c.open2")
  Mem.storeList Statics.cl_47 [Statics.str_46, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 24
  Mem.store t3 Statics.cl_47
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 40
  Mem.store t5 ((0 : I32) != 0)
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 44
  Mem.zero t7 4

def init_32_0 : M Unit := do
  Mem.store Statics.g_stream_info_avdevice Statics.str_48
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_avdevice_c.open_f")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_49 [Statics.str_48, Statics.str_50, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 24
  Mem.store t3 Statics.cl_49
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 44
  Mem.store t8 t7

def init_41_0 : M Unit := do
  Mem.store Statics.g_stream_info_cb Statics.str_51
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_cb 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_cb_c.open_cb")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_cb 1 16
  Mem.zero t2 8
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_cb 1 24
  Mem.zero t3 8
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_cb 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_cb 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_cb 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_cb 1 44
  Mem.store t8 t7

def init_52_0 : M Unit := do
  Mem.store Statics.g_Stream_Stream_concat_c_stream_info_concat Statics.str_53
  let t1 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_concat_c.open2")
  Mem.storeList Statics.cl_54 [Statics.str_53, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 24
  Mem.store t3 Statics.cl_54
  let t4 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 44
  Mem.zero t7 4

def init_36_0 : M Unit := do
  Mem.store Statics.g_stream_info_edl Statics.str_55
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_edl_c.s_open")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_56 [Statics.str_55, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 24
  Mem.store t3 Statics.cl_56
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 44
  Mem.store t8 t7

def init_40_0 : M Unit := do
  Mem.store Statics.g_stream_info_fd Statics.str_57
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_file_c.open_f")
  Mem.storeList Statics.cl_58 [Statics.str_57, Statics.str_59, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 24
  Mem.store t3 Statics.cl_58
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 40
  Mem.store t5 ((1 : I32) != 0)
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 44
  Mem.store t8 t7

def init_37_0 : M Unit := do
  Mem.store Statics.g_stream_info_file Statics.str_60
  let t9 : Ptr ← Ptr.add Statics.g_stream_info_file 1 8
  Mem.zero t9 8
  let t10 : Ptr ← Ptr.add Statics.g_stream_info_file 1 16
  Mem.store t10 (Ptr.fn "Stream.Stream_file_c.open_f")
  Mem.storeList Statics.cl_61 [Statics.str_60, Statics.str_62, Statics.str_63, Ptr.null]
  let t11 : Ptr ← Ptr.add Statics.g_stream_info_file 1 24
  Mem.store t11 Statics.cl_61
  let t12 : Ptr ← Ptr.add Statics.g_stream_info_file 1 32
  Mem.zero t12 8
  let t13 : Ptr ← Ptr.add Statics.g_stream_info_file 1 40
  Mem.store t13 ((1 : I32) != 0)
  let t14 : Ptr ← Ptr.add Statics.g_stream_info_file 1 41
  Mem.store t14 ((1 : I32) != 0)
  let t15 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
  let t16 : Ptr ← Ptr.add Statics.g_stream_info_file 1 44
  Mem.store t16 t15

def init_64_0 : M Unit := do
  Mem.storeList Statics.g_Stream_Stream_lavf_c_http_like [Statics.str_65, Statics.str_66, Statics.str_67, Statics.str_68, Statics.str_69, Ptr.null]

def init_70_0 : M Unit := do
  Mem.storeList Statics.g_Stream_Stream_lavf_c_prefix [Statics.str_71, Statics.str_72]

def init_73_0 : M Unit := do
  Mem.storeList Statics.cl_74 [Statics.str_75, Ptr.null]
  Mem.storeList Statics.g_Stream_Stream_lavf_c_safe_protos [Statics.cl_74]
  Mem.storeList Statics.cl_76 [Statics.str_77, Ptr.null]
  let t1 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 8
  Mem.storeList t1 [Statics.cl_76]
  Mem.storeList Statics.cl_78 [Statics.str_79, Ptr.null]
  let t2 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 16
  Mem.storeList t2 [Statics.cl_78]
  Mem.storeList Statics.cl_80 [Statics.str_65, Statics.str_81, Statics.str_82, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 24
  Mem.storeList t3 [Statics.cl_80]
  Mem.storeList Statics.cl_83 [Statics.str_84, Ptr.null]
  let t4 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 32
  Mem.storeList t4 [Statics.cl_83]
  Mem.storeList Statics.cl_85 [Statics.str_66, Statics.str_86, Statics.str_87, Ptr.null]
  let t5 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 40
  Mem.storeList t5 [Statics.cl_85]
  Mem.storeList Statics.cl_88 [Statics.str_89, Ptr.null]
  let t6 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 48
  Mem.storeList t6 [Statics.cl_88]
  Mem.storeList Statics.cl_90 [Statics.str_91, Ptr.null]
  let t7 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 56
  Mem.storeList t7 [Statics.cl_90]
  Mem.storeList Statics.cl_92 [Statics.str_67, Statics.str_93, Statics.str_68, Ptr.null]
  let t8 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 64
  Mem.storeList t8 [Statics.cl_92]
  Mem.storeList Statics.cl_94 [Statics.str_95, Ptr.null]
  let t9 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 72
  Mem.storeList t9 [Statics.cl_94]
  Mem.storeList Statics.cl_96 [Statics.str_97, Ptr.null]
  let t10 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 80
  Mem.storeList t10 [Statics.cl_96]
  Mem.storeList Statics.cl_98 [Statics.str_99, Ptr.null]
  let t11 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 88
  Mem.storeList t11 [Statics.cl_98]
  Mem.storeList Statics.cl_100 [Statics.str_101, Ptr.null]
  let t12 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 96
  Mem.storeList t12 [Statics.cl_100]
  Mem.storeList Statics.cl_102 [Statics.str_103, Ptr.null]
  let t13 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 104
  Mem.storeList t13 [Statics.cl_102]
  Mem.storeList Statics.cl_104 [Statics.str_105, Ptr.null]
  let t14 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 112
  Mem.storeList t14 [Statics.cl_104]
  Mem.storeList Statics.cl_106 [Statics.str_107, Ptr.null]
  let t15 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 120
  Mem.storeList t15 [Statics.cl_106]
  Mem.storeList Statics.cl_108 [Statics.str_109, Ptr.null]
  let t16 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 128
  Mem.storeList t16 [Statics.cl_108]
  Mem.storeList Statics.cl_110 [Statics.str_111, Ptr.null]
  let t17 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 136
  Mem.storeList t17 [Statics.cl_110]
  Mem.storeList Statics.cl_112 [Statics.str_113, Ptr.null]
  let t18 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 144
  Mem.storeList t18 [Statics.cl_112]
  Mem.storeList Statics.cl_114 [Statics.str_115, Ptr.null]
  let t19 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 152
  Mem.storeList t19 [Statics.cl_114, Ptr.null]

def init_42_0 : M Unit := do
  Mem.store Statics.g_stream_info_ffmpeg Statics.str_116
  let t20 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg 1 8
  Mem.store t20 (Ptr.fn "Stream.Stream_lavf_c.open_f")
  let t21 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg 1 16
  Mem.zero t21 8
  let t22 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg 1 24
  Mem.zero t22 8
  let t23 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg 1 32
  Mem.store t23 (Ptr.fn "Stream.Stream_lavf_c.get_safe_protocols")
  let t24 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg 1 40
  Mem.store t24 ((1 : I32) != 0)
  let t25 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg 1 41
  Mem.zero t25 1
  let t26 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
  let t27 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg 1 44
  Mem.store t27 t26

def init_43_0 : M Unit := do
  Mem.store Statics.g_stream_info_ffmpeg_unsafe Statics.str_116
  let t28 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg_unsafe 1 8
  Mem.store t28 (Ptr.fn "Stream.Stream_lavf_c.open_f")
  let t29 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg_unsafe 1 16
  Mem.zero t29 8
  let t30 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg_unsafe 1 24
  Mem.zero t30 8
  let t31 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg_unsafe 1 32
  Mem.store t31 (Ptr.fn "Stream.Stream_lavf_c.get_unsafe_protocols")
  let t32 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg_unsafe 1 40
  Mem.store t32 ((1 : I32) != 0)
  let t33 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg_unsafe 1 41
  Mem.zero t33 1
  let t34 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
  let t35 : Ptr ← Ptr.add Statics.g_stream_info_ffmpeg_unsafe 1 44
  Mem.store t35 t34

def init_117_0 : M Unit := do
  Mem.zero Statics.g_stream_lavf_conf 8
  Mem.store Statics.cl_118 Statics.str_119
  let t36 : Ptr ← Ptr.add Statics.cl_118 1 8
  Mem.store t36 Statics.x_m_option_type_keyvalue_list
  let t37 : Ptr ← Ptr.add Statics.cl_118 1 16
  Mem.zero t37 8
  let t38 : Ptr ← Ptr.add Statics.cl_118 1 24
  Mem.zero t38 1
  let t39 : Ptr ← Ptr.add Statics.cl_118 1 25
  Mem.zero t39 1
  let t40 : Ptr ← Ptr.add Statics.cl_118 1 28
  Mem.store t40 (UInt.toS 32 ((0 : U64) + (SInt.toU 64 (SInt.ofBool 32 false))))
  let t41 : Ptr ← Ptr.add Statics.cl_118 1 32
  Mem.zero t41 8
  let t42 : Ptr ← Ptr.add Statics.cl_118 1 40
  Mem.zero t42 8
  let t43 : Ptr ← Ptr.add Statics.cl_118 1 48
  Mem.zero t43 8
  let t44 : Ptr ← Ptr.add Statics.cl_118 1 56
  Mem.zero t44 8
  let t45 : Ptr ← Ptr.add Statics.cl_118 1 64
  Mem.zero t45 8
  let t46 : Ptr ← Ptr.add Statics.cl_118 1 72
  Mem.zero t46 8
  let t47 : Ptr ← Ptr.add Statics.cl_118 1 80
  Mem.zero t47 8
  let t48 : Ptr ← Ptr.add Statics.cl_118 1 88
  Mem.store t48 Ptr.null
  let t49 : Ptr ← Ptr.add Statics.cl_118 1 96
  Mem.zero t49 8
  let t50 : Ptr ← Ptr.add Statics.cl_118 1 104
  Mem.zero t50 8
  let t51 : Ptr ← Ptr.add Statics.cl_118 1 112
  Mem.zero t51 1
  let t52 : Ptr ← Ptr.add Statics.cl_118 1 113
  Mem.zero t52 1
  let t53 : Ptr ← Ptr.add Statics.cl_118 1 116
  Mem.zero t53 4
  let t54 : Ptr ← Ptr.add Statics.cl_118 1 120
  Mem.zero t54 8
  let t55 : Ptr ← Ptr.add Statics.cl_118 1 128
  Mem.zero t55 8
  let t56 : Ptr ← Ptr.add Statics.cl_118 1 136
  Mem.zero t56 8
  let t57 : Ptr ← Ptr.add Statics.cl_118 1 144
  Mem.zero t57 8
  let t58 : Ptr ← Ptr.add Statics.cl_118 1 152
  Mem.zero t58 8
  let t59 : Ptr ← Ptr.add Statics.cl_118 1 160
  Mem.zero t59 8
  let t60 : Ptr ← Ptr.add Statics.cl_118 1 168
  Mem.zero t60 8
  let t61 : Ptr ← Ptr.add Statics.g_stream_lavf_conf 1 8
  Mem.store t61 Statics.cl_118
  let t62 : Ptr ← Ptr.add Statics.g_stream_lavf_conf 1 16
  Mem.store t62 (8 : U64)
  let t63 : Ptr ← Ptr.add Statics.g_stream_lavf_conf 1 24
  Mem.zero t63 8
  let t64 : Ptr ← Ptr.add Statics.g_stream_lavf_conf 1 32
  Mem.zero t64 8

def init_117_1 : M Unit := do
  let t65 : Ptr ← Ptr.add Statics.g_stream_lavf_conf 1 40
  Mem.zero t65 8

def init_33_0 : M Unit := do
  Mem.store Statics.g_stream_info_memory Statics.str_121
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_memory_c.open2")
  Mem.storeList Statics.cl_122 [Statics.str_121, Statics.str_123, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 24
  Mem.store t3 Statics.cl_122
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 44
  Mem.zero t7 4

def init_35_0 : M Unit := do
  Mem.store Statics.g_stream_info_mf Statics.str_124
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_mf_c.mf_stream_open")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_125 [Statics.str_124, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 24
  Mem.store t3 Statics.cl_125
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 44
  Mem.store t8 t7

def init_31_0 : M Unit := do
  Mem.store Statics.g_stream_info_mpv Statics.str_126
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_mpv_c.open_mpv")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_127 [Statics.str_126, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 24
  Mem.store t3 Statics.cl_127
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 44
  Mem.store t8 t7

def init_34_0 : M Unit := do
  Mem.store Statics.g_stream_info_null Statics.str_128
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_null 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_null_c.open_s")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_null 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_129 [Statics.str_128, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_null 1 24
  Mem.store t3 Statics.cl_129
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_null 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_null 1 40
  Mem.store t5 ((1 : I32) != 0)
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_null 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_stream_info_null 1 44
  Mem.zero t7 4

def init_38_0 : M Unit := do
  Mem.store Statics.g_stream_info_slice Statics.str_130
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_slice_c.open2")
  Mem.storeList Statics.cl_131 [Statics.str_130, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 24
  Mem.store t3 Statics.cl_131
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 40
  Mem.store t5 ((0 : I32) != 0)
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 44
  Mem.zero t7 4

def init_44_0 : M Unit := do
  Mem.store Statics.g_stream_info_env Statics.str_132
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_env 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_env 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_env_c.open2")
  Mem.storeList Statics.cl_133 [Statics.str_132, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_env 1 24
  Mem.store t3 Statics.cl_133
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_env 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_env 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_env 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_env 1 44
  Mem.store t8 t7

def init_242_0 : M Unit := do
  Mem.storeList Statics.s_Stream_Stream_lavf_c_control_has_read_seek [Statics.str_99, Statics.str_105, Statics.str_101, Statics.str_107, Statics.str_103, Statics.str_109, Statics.str_67, Ptr.null]

def init_313_0 : M Unit := do
  Mem.storeList Statics.g_Misc_Charset_conv_c_utf_bom [Statics.str_20, Statics.str_21, Statics.str_22]

def init_314_0 : M Unit := do
  Mem.storeList Statics.g_Misc_Charset_conv_c_utf_enc [Statics.str_315, Statics.str_316, Statics.str_317]

def init_169_0 : M Unit := do
  Mem.store Statics.g_mp_null_log Statics.g_Common_Msg_c_null_log

def init_318_0 : M Unit := do
  Mem.store Statics.g_Common_Msg_c_null_log Ptr.null
  let t1 : Ptr ← Ptr.add Statics.g_Common_Msg_c_null_log 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_Common_Msg_c_null_log 1 16
  Mem.zero t2 8
  let t3 : Ptr ← Ptr.add Statics.g_Common_Msg_c_null_log 1 24
  Mem.zero t3 4
  let t4 : Ptr ← Ptr.add Statics.g_Common_Msg_c_null_log 1 28
  Mem.zero t4 4
  let t5 : Ptr ← Ptr.add Statics.g_Common_Msg_c_null_log 1 32
  Mem.zero t5 4
  let t6 : Ptr ← Ptr.add Statics.g_Common_Msg_c_null_log 1 40
  Mem.zero t6 8
  let t7 : Ptr ← Ptr.add Statics.g_Common_Msg_c_null_log 1 48
  Mem.zero t7 144

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  alloc_1
  alloc_2
  alloc_3
  alloc_4
  alloc_5
  alloc_6
  init_0_0
  init_0_1
  init_0_2
  init_0_3
  init_0_4
  init_0_5
  init_19_0
  init_23_0
  init_24_0
  init_24_1
  init_30_0
  init_45_0
  init_39_0
  init_32_0
  init_41_0
  init_52_0
  init_36_0
  init_40_0
  init_37_0
  init_64_0
  init_70_0
  init_73_0
  init_42_0
  init_43_0
  init_117_0
  init_117_1
  init_33_0
  init_35_0
  init_31_0
  init_34_0
  init_38_0
  init_44_0
  init_242_0
  init_313_0
  init_314_0
  init_169_0
  init_318_0
  Mem.setReadonly 0
  Mem.setReadonly 1
  Mem.setReadonly 3
  Mem.setReadonly 5
  Mem.setReadonly 8
  Mem.setReadonly 15
  Mem.setReadonly 17
  Mem.setReadonly 19
  Mem.setReadonly 23
  Mem.setReadonly 24
  Mem.setReadonly 25
  Mem.setReadonly 27
  Mem.setReadonly 29
  Mem.setReadonly 30
  Mem.setReadonly 31
  Mem.setReadonly 32
  Mem.setReadonly 33
  Mem.setReadonly 34
  Mem.setReadonly 35
  Mem.setReadonly 36
  Mem.setReadonly 37
  Mem.setReadonly 38
  Mem.setReadonly 39
  Mem.setReadonly 40
  Mem.setReadonly 41
  Mem.setReadonly 42
  Mem.setReadonly 43
  Mem.setReadonly 44
  Mem.setReadonly 45
  Mem.setReadonly 47
  Mem.setReadonly 49
  Mem.setReadonly 52
  Mem.setReadonly 54
  Mem.setReadonly 56
  Mem.setReadonly 58
  Mem.setReadonly 61
  Mem.setReadonly 64
  Mem.setReadonly 70
  Mem.setReadonly 117
  Mem.setReadonly 118
  Mem.setReadonly 120
  Mem.setReadonly 122
  Mem.setReadonly 125
  Mem.setReadonly 127
  Mem.setReadonly 129
  Mem.setReadonly 131
  Mem.setReadonly 133
  Mem.setReadonly 149
  Mem.setReadonly 169
  Mem.setReadonly 242
  Mem.setReadonly 313
  Mem.setReadonly 314
  Mem.setReadonly 318
  pure ()

end Stream.Statics
