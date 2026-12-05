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
def str_3 : Ptr := .obj 3 0
def str_4 : Ptr := .obj 4 0
def str_5 : Ptr := .obj 5 0
def str_6 : Ptr := .obj 6 0
def str_7 : Ptr := .obj 7 0
def str_8 : Ptr := .obj 8 0
def str_9 : Ptr := .obj 9 0
def str_10 : Ptr := .obj 10 0
def str_11 : Ptr := .obj 11 0
def str_12 : Ptr := .obj 12 0
/-- C object `compound literal 13`. -/
def cl_13 : Ptr := .obj 13 0
def str_14 : Ptr := .obj 14 0
/-- C object `Stream.Stream_c.bom`. -/
def g_Stream_Stream_c_bom : Ptr := .obj 15 0
def str_16 : Ptr := .obj 16 0
def str_17 : Ptr := .obj 17 0
def str_18 : Ptr := .obj 18 0
/-- C object `Stream.Stream_c.hex_digits`. -/
def g_Stream_Stream_c_hex_digits : Ptr := .obj 19 0
/-- C object `stream_conf`. -/
def g_stream_conf : Ptr := .obj 20 0
/-- C object `compound literal 21`. -/
def cl_21 : Ptr := .obj 21 0
def str_22 : Ptr := .obj 22 0
def str_23 : Ptr := .obj 23 0
/-- C object `compound literal 24`. -/
def cl_24 : Ptr := .obj 24 0
/-- C object `Stream.Stream_c.stream_list`. -/
def g_Stream_Stream_c_stream_list : Ptr := .obj 25 0
/-- C object `stream_info_mpv`. -/
def g_stream_info_mpv : Ptr := .obj 26 0
/-- C object `stream_info_avdevice`. -/
def g_stream_info_avdevice : Ptr := .obj 27 0
/-- C object `stream_info_memory`. -/
def g_stream_info_memory : Ptr := .obj 28 0
/-- C object `stream_info_null`. -/
def g_stream_info_null : Ptr := .obj 29 0
/-- C object `stream_info_mf`. -/
def g_stream_info_mf : Ptr := .obj 30 0
/-- C object `stream_info_edl`. -/
def g_stream_info_edl : Ptr := .obj 31 0
/-- C object `stream_info_file`. -/
def g_stream_info_file : Ptr := .obj 32 0
/-- C object `stream_info_slice`. -/
def g_stream_info_slice : Ptr := .obj 33 0
/-- C object `stream_info_aes_ctr`. -/
def g_stream_info_aes_ctr : Ptr := .obj 34 0
/-- C object `stream_info_fd`. -/
def g_stream_info_fd : Ptr := .obj 35 0
/-- C object `stream_info_cb`. -/
def g_stream_info_cb : Ptr := .obj 36 0
/-- C object `stream_info_ffmpeg`. -/
def g_stream_info_ffmpeg : Ptr := .obj 37 0
/-- C object `stream_info_ffmpeg_unsafe`. -/
def g_stream_info_ffmpeg_unsafe : Ptr := .obj 38 0
/-- C object `stream_info_env`. -/
def g_stream_info_env : Ptr := .obj 39 0
/-- C object `Stream.Stream_c.url_default_ok`. -/
def g_Stream_Stream_c_url_default_ok : Ptr := .obj 40 0
def str_41 : Ptr := .obj 41 0
/-- C object `compound literal 42`. -/
def cl_42 : Ptr := .obj 42 0
def str_43 : Ptr := .obj 43 0
/-- C object `compound literal 44`. -/
def cl_44 : Ptr := .obj 44 0
def str_45 : Ptr := .obj 45 0
def str_46 : Ptr := .obj 46 0
/-- C object `Stream.Stream_concat_c.stream_info_concat`. -/
def g_Stream_Stream_concat_c_stream_info_concat : Ptr := .obj 47 0
def str_48 : Ptr := .obj 48 0
/-- C object `compound literal 49`. -/
def cl_49 : Ptr := .obj 49 0
def str_50 : Ptr := .obj 50 0
/-- C object `compound literal 51`. -/
def cl_51 : Ptr := .obj 51 0
def str_52 : Ptr := .obj 52 0
/-- C object `compound literal 53`. -/
def cl_53 : Ptr := .obj 53 0
def str_54 : Ptr := .obj 54 0
def str_55 : Ptr := .obj 55 0
/-- C object `compound literal 56`. -/
def cl_56 : Ptr := .obj 56 0
def str_57 : Ptr := .obj 57 0
def str_58 : Ptr := .obj 58 0
/-- C object `Stream.Stream_lavf_c.http_like`. -/
def g_Stream_Stream_lavf_c_http_like : Ptr := .obj 59 0
def str_60 : Ptr := .obj 60 0
def str_61 : Ptr := .obj 61 0
def str_62 : Ptr := .obj 62 0
def str_63 : Ptr := .obj 63 0
def str_64 : Ptr := .obj 64 0
/-- C object `Stream.Stream_lavf_c.prefix`. -/
def g_Stream_Stream_lavf_c_prefix : Ptr := .obj 65 0
def str_66 : Ptr := .obj 66 0
def str_67 : Ptr := .obj 67 0
/-- C object `Stream.Stream_lavf_c.safe_protos`. -/
def g_Stream_Stream_lavf_c_safe_protos : Ptr := .obj 68 0
/-- C object `compound literal 69`. -/
def cl_69 : Ptr := .obj 69 0
def str_70 : Ptr := .obj 70 0
/-- C object `compound literal 71`. -/
def cl_71 : Ptr := .obj 71 0
def str_72 : Ptr := .obj 72 0
/-- C object `compound literal 73`. -/
def cl_73 : Ptr := .obj 73 0
def str_74 : Ptr := .obj 74 0
/-- C object `compound literal 75`. -/
def cl_75 : Ptr := .obj 75 0
def str_76 : Ptr := .obj 76 0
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
/-- C object `compound literal 87`. -/
def cl_87 : Ptr := .obj 87 0
def str_88 : Ptr := .obj 88 0
/-- C object `compound literal 89`. -/
def cl_89 : Ptr := .obj 89 0
def str_90 : Ptr := .obj 90 0
/-- C object `compound literal 91`. -/
def cl_91 : Ptr := .obj 91 0
def str_92 : Ptr := .obj 92 0
/-- C object `compound literal 93`. -/
def cl_93 : Ptr := .obj 93 0
def str_94 : Ptr := .obj 94 0
/-- C object `compound literal 95`. -/
def cl_95 : Ptr := .obj 95 0
def str_96 : Ptr := .obj 96 0
/-- C object `compound literal 97`. -/
def cl_97 : Ptr := .obj 97 0
def str_98 : Ptr := .obj 98 0
/-- C object `compound literal 99`. -/
def cl_99 : Ptr := .obj 99 0
def str_100 : Ptr := .obj 100 0
/-- C object `compound literal 101`. -/
def cl_101 : Ptr := .obj 101 0
def str_102 : Ptr := .obj 102 0
/-- C object `compound literal 103`. -/
def cl_103 : Ptr := .obj 103 0
def str_104 : Ptr := .obj 104 0
/-- C object `compound literal 105`. -/
def cl_105 : Ptr := .obj 105 0
def str_106 : Ptr := .obj 106 0
/-- C object `compound literal 107`. -/
def cl_107 : Ptr := .obj 107 0
def str_108 : Ptr := .obj 108 0
/-- C object `compound literal 109`. -/
def cl_109 : Ptr := .obj 109 0
def str_110 : Ptr := .obj 110 0
def str_111 : Ptr := .obj 111 0
/-- C object `stream_lavf_conf`. -/
def g_stream_lavf_conf : Ptr := .obj 112 0
/-- C object `compound literal 113`. -/
def cl_113 : Ptr := .obj 113 0
def str_114 : Ptr := .obj 114 0
def str_115 : Ptr := .obj 115 0
/-- C object `compound literal 116`. -/
def cl_116 : Ptr := .obj 116 0
def str_117 : Ptr := .obj 117 0
def str_118 : Ptr := .obj 118 0
/-- C object `compound literal 119`. -/
def cl_119 : Ptr := .obj 119 0
def str_120 : Ptr := .obj 120 0
/-- C object `compound literal 121`. -/
def cl_121 : Ptr := .obj 121 0
def str_122 : Ptr := .obj 122 0
/-- C object `compound literal 123`. -/
def cl_123 : Ptr := .obj 123 0
def str_124 : Ptr := .obj 124 0
/-- C object `compound literal 125`. -/
def cl_125 : Ptr := .obj 125 0
def str_126 : Ptr := .obj 126 0
/-- C object `compound literal 127`. -/
def cl_127 : Ptr := .obj 127 0
def str_128 : Ptr := .obj 128 0
def str_129 : Ptr := .obj 129 0
def str_130 : Ptr := .obj 130 0
def str_131 : Ptr := .obj 131 0
def str_132 : Ptr := .obj 132 0
def str_133 : Ptr := .obj 133 0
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
def str_149 : Ptr := .obj 149 0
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
def str_169 : Ptr := .obj 169 0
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
/-- C object `Stream.Stream_lavf_c.control.has_read_seek`. -/
def s_Stream_Stream_lavf_c_control_has_read_seek : Ptr := .obj 234 0
def str_235 : Ptr := .obj 235 0
def str_236 : Ptr := .obj 236 0
def str_237 : Ptr := .obj 237 0
def str_238 : Ptr := .obj 238 0
def str_239 : Ptr := .obj 239 0
def str_240 : Ptr := .obj 240 0
def str_241 : Ptr := .obj 241 0
def str_242 : Ptr := .obj 242 0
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

def alloc_0 : M Unit := do
  Mem.allocStatic 0 48 8
  Mem.allocStatic 1 1056 8
  Mem.allocString 2 [104, 116, 116, 112, 45, 104, 101, 97, 100, 101, 114, 45, 102, 105, 101, 108, 100, 115] 19
  Mem.allocString 3 [117, 115, 101, 114, 45, 97, 103, 101, 110, 116] 11
  Mem.allocString 4 [114, 101, 102, 101, 114, 114, 101, 114] 9
  Mem.allocString 5 [99, 111, 111, 107, 105, 101, 115] 8
  Mem.allocString 6 [99, 111, 111, 107, 105, 101, 115, 45, 102, 105, 108, 101] 13
  Mem.allocString 7 [116, 108, 115, 45, 118, 101, 114, 105, 102, 121] 11
  Mem.allocString 8 [116, 108, 115, 45, 99, 97, 45, 102, 105, 108, 101] 12
  Mem.allocString 9 [116, 108, 115, 45, 99, 101, 114, 116, 45, 102, 105, 108, 101] 14
  Mem.allocString 10 [116, 108, 115, 45, 107, 101, 121, 45, 102, 105, 108, 101] 13
  Mem.allocString 11 [110, 101, 116, 119, 111, 114, 107, 45, 116, 105, 109, 101, 111, 117, 116] 16
  Mem.allocString 12 [104, 116, 116, 112, 45, 112, 114, 111, 120, 121] 11
  Mem.allocStatic 13 88 8
  Mem.allocString 14 [108, 105, 98, 109, 112, 118] 7
  Mem.allocStatic 15 24 8
  Mem.allocString 16 [239, 187, 191] 4
  Mem.allocString 17 [255, 254] 3
  Mem.allocString 18 [254, 255] 3
  Mem.allocStatic 19 17 1
  Mem.allocStatic 20 48 8
  Mem.allocStatic 21 264 8
  Mem.allocString 22 [115, 116, 114, 101, 97, 109, 45, 98, 117, 102, 102, 101, 114, 45, 115, 105, 122, 101] 19
  Mem.allocString 23 [108, 111, 97, 100, 45, 117, 110, 115, 97, 102, 101, 45, 112, 108, 97, 121, 108, 105, 115, 116, 115] 22
  Mem.allocStatic 24 16 8
  Mem.allocStatic 25 112 8
  Mem.allocStatic 26 48 8
  Mem.allocStatic 27 48 8
  Mem.allocStatic 28 48 8
  Mem.allocStatic 29 48 8
  Mem.allocStatic 30 48 8
  Mem.allocStatic 31 48 8
  Mem.allocStatic 32 48 8
  Mem.allocStatic 33 48 8
  Mem.allocStatic 34 48 8
  Mem.allocStatic 35 48 8
  Mem.allocStatic 36 48 8
  Mem.allocStatic 37 48 8
  Mem.allocStatic 38 48 8
  Mem.allocStatic 39 48 8
  Mem.allocStatic 40 67 1
  Mem.allocString 41 [97, 101, 115, 45, 99, 116, 114] 8
  Mem.allocStatic 42 16 8
  Mem.allocString 43 [97, 118, 100, 101, 118, 105, 99, 101] 9
  Mem.allocStatic 44 24 8
  Mem.allocString 45 [97, 118] 3
  Mem.allocString 46 [115, 116, 114, 101, 97, 109, 95, 99, 97, 108, 108, 98, 97, 99, 107] 16
  Mem.allocStatic 47 48 8
  Mem.allocString 48 [99, 111, 110, 99, 97, 116] 7
  Mem.allocStatic 49 16 8

def alloc_1 : M Unit := do
  Mem.allocString 50 [101, 100, 108] 4
  Mem.allocStatic 51 16 8
  Mem.allocString 52 [102, 100] 3
  Mem.allocStatic 53 24 8
  Mem.allocString 54 [102, 100, 99, 108, 111, 115, 101] 8
  Mem.allocString 55 [102, 105, 108, 101] 5
  Mem.allocStatic 56 32 8
  Mem.allocString 57 [] 1
  Mem.allocString 58 [97, 112, 112, 101, 110, 100, 105, 110, 103] 10
  Mem.allocStatic 59 48 8
  Mem.allocString 60 [104, 116, 116, 112] 5
  Mem.allocString 61 [104, 116, 116, 112, 115] 6
  Mem.allocString 62 [109, 109, 115, 104] 5
  Mem.allocString 63 [109, 109, 115, 104, 116, 116, 112] 8
  Mem.allocString 64 [104, 116, 116, 112, 114, 111, 120, 121] 9
  Mem.allocStatic 65 16 8
  Mem.allocString 66 [108, 97, 118, 102, 58, 47, 47] 8
  Mem.allocString 67 [102, 102, 109, 112, 101, 103, 58, 47, 47] 10
  Mem.allocStatic 68 168 8
  Mem.allocStatic 69 16 8
  Mem.allocString 70 [100, 97, 116, 97] 5
  Mem.allocStatic 71 16 8
  Mem.allocString 72 [103, 111, 112, 104, 101, 114] 7
  Mem.allocStatic 73 16 8
  Mem.allocString 74 [103, 111, 112, 104, 101, 114, 115] 8
  Mem.allocStatic 75 32 8
  Mem.allocString 76 [100, 97, 118] 4
  Mem.allocString 77 [119, 101, 98, 100, 97, 118] 7
  Mem.allocStatic 78 16 8
  Mem.allocString 79 [104, 116, 116, 112, 112, 114, 111, 120, 121] 10
  Mem.allocStatic 80 32 8
  Mem.allocString 81 [100, 97, 118, 115] 5
  Mem.allocString 82 [119, 101, 98, 100, 97, 118, 115] 8
  Mem.allocStatic 83 16 8
  Mem.allocString 84 [105, 112, 102, 115] 5
  Mem.allocStatic 85 16 8
  Mem.allocString 86 [105, 112, 110, 115] 5
  Mem.allocStatic 87 32 8
  Mem.allocString 88 [109, 109, 115] 4
  Mem.allocStatic 89 16 8
  Mem.allocString 90 [109, 109, 115, 116] 5
  Mem.allocStatic 91 16 8
  Mem.allocString 92 [114, 105, 115, 116] 5
  Mem.allocStatic 93 16 8
  Mem.allocString 94 [114, 116, 109, 112] 5
  Mem.allocStatic 95 16 8
  Mem.allocString 96 [114, 116, 109, 112, 101] 6
  Mem.allocStatic 97 16 8
  Mem.allocString 98 [114, 116, 109, 112, 115] 6
  Mem.allocStatic 99 16 8

def alloc_2 : M Unit := do
  Mem.allocString 100 [114, 116, 109, 112, 116] 6
  Mem.allocStatic 101 16 8
  Mem.allocString 102 [114, 116, 109, 112, 116, 101] 7
  Mem.allocStatic 103 16 8
  Mem.allocString 104 [114, 116, 109, 112, 116, 115] 7
  Mem.allocStatic 105 16 8
  Mem.allocString 106 [114, 116, 112] 4
  Mem.allocStatic 107 16 8
  Mem.allocString 108 [115, 114, 116] 4
  Mem.allocStatic 109 16 8
  Mem.allocString 110 [115, 114, 116, 112] 5
  Mem.allocString 111 [102, 102, 109, 112, 101, 103] 7
  Mem.allocStatic 112 48 8
  Mem.allocStatic 113 176 8
  Mem.allocString 114 [115, 116, 114, 101, 97, 109, 45, 108, 97, 118, 102, 45, 111] 14
  Mem.allocString 115 [109, 101, 109, 111, 114, 121] 7
  Mem.allocStatic 116 24 8
  Mem.allocString 117 [104, 101, 120] 4
  Mem.allocString 118 [109, 102] 3
  Mem.allocStatic 119 16 8
  Mem.allocString 120 [109, 112, 118] 4
  Mem.allocStatic 121 16 8
  Mem.allocString 122 [110, 117, 108, 108] 5
  Mem.allocStatic 123 16 8
  Mem.allocString 124 [115, 108, 105, 99, 101] 6
  Mem.allocStatic 125 16 8
  Mem.allocString 126 [101, 110, 118] 4
  Mem.allocStatic 127 16 8
  Mem.allocString 128 [76, 111, 97, 100, 105, 110, 103, 32, 99, 111, 111, 107, 105, 101, 32, 102, 105, 108, 101, 58, 32, 37, 115, 10] 25
  Mem.allocString 129 [69, 114, 114, 111, 114, 32, 114, 101, 97, 100, 105, 110, 103, 10] 15
  Mem.allocString 130 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 99, 111, 111, 107, 105, 101, 115, 46, 99, 58, 49, 48, 48] 29
  Mem.allocString 131 [37, 115, 61, 37, 115, 59, 32, 112, 97, 116, 104, 61, 37, 115, 59, 32, 100, 111, 109, 97, 105, 110, 61, 37, 115, 59, 32, 37, 115, 10] 31
  Mem.allocString 132 [115, 101, 99, 117, 114, 101] 7
  Mem.allocString 133 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 110, 101, 116, 119, 111, 114, 107, 46, 99, 58, 55, 56] 28
  Mem.allocString 134 [58] 2
  Mem.allocString 135 [73, 99, 121, 45] 5
  Mem.allocString 136 [73, 99, 121, 45, 77, 101, 116, 97, 73, 110, 116] 12
  Mem.allocString 137 [37, 46, 42, 115, 58, 32, 37, 46, 42, 115, 10] 12
  Mem.allocString 138 [37, 115, 10] 4
  Mem.allocString 139 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 110, 101, 116, 119, 111, 114, 107, 46, 99, 58, 49, 56, 53] 29
  Mem.allocString 140 [58, 32] 3
  Mem.allocString 141 [83, 116, 114, 101, 97, 109, 84, 105, 116, 108, 101, 61, 39] 14
  Mem.allocString 142 [39, 59] 3
  Mem.allocString 143 [105, 99, 121, 45, 116, 105, 116, 108, 101] 10
  Mem.allocString 144 [34] 2
  Mem.allocString 145 [102, 105, 108, 101, 110, 97, 109, 101, 42] 10
  Mem.allocString 146 [102, 105, 108, 101, 110, 97, 109, 101] 9
  Mem.allocString 147 [39] 2
  Mem.allocString 148 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 49, 57, 55] 28
  Mem.allocString 149 [58, 47, 47] 4

def alloc_3 : M Unit := do
  Mem.allocString 150 [108, 101, 110, 32, 62, 61, 32, 48] 9
  Mem.allocString 151 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99] 24
  Mem.allocString 152 [105, 110, 116, 32, 114, 105, 110, 103, 95, 99, 111, 112, 121, 40, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 44, 32, 118, 111, 105, 100, 32, 42, 44, 32, 105, 110, 116, 44, 32, 105, 110, 116, 41] 49
  Mem.allocString 153 [107, 101, 101, 112, 32, 62, 61, 32, 115, 45, 62, 98, 117, 102, 95, 101, 110, 100, 32, 45, 32, 115, 45, 62, 98, 117, 102, 95, 99, 117, 114] 32
  Mem.allocString 154 [95, 66, 111, 111, 108, 32, 115, 116, 114, 101, 97, 109, 95, 114, 101, 115, 105, 122, 101, 95, 98, 117, 102, 102, 101, 114, 40, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 44, 32, 105, 110, 116, 44, 32, 105, 110, 116, 41] 54
  Mem.allocString 155 [107, 101, 101, 112, 32, 60, 61, 32, 110, 101, 119] 12
  Mem.allocString 156 [114, 101, 115, 105, 122, 101, 32, 115, 116, 114, 101, 97, 109, 32, 116, 111, 32, 37, 100, 32, 98, 121, 116, 101, 115, 44, 32, 100, 114, 111, 112, 32, 37, 100, 32, 98, 121, 116, 101, 115, 10] 42
  Mem.allocString 157 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 51, 49, 50] 28
  Mem.allocString 158 [110, 101, 119, 95, 108, 101, 110, 32, 61, 61, 32, 111, 108, 100, 95, 117, 115, 101, 100, 95, 108, 101, 110, 32, 45, 32, 115, 107, 105, 112] 31
  Mem.allocString 159 [111, 108, 100, 95, 112, 111, 115, 32, 62, 61, 32, 115, 107, 105, 112] 16
  Mem.allocString 160 [111, 108, 100, 95, 112, 111, 115, 32, 45, 32, 115, 107, 105, 112, 32, 60, 61, 32, 110, 101, 119, 95, 108, 101, 110] 26
  Mem.allocString 161 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 51, 54, 52] 28
  Mem.allocString 162 [79, 112, 101, 110, 105, 110, 103, 32, 37, 115, 10] 12
  Mem.allocString 163 [85, 82, 76, 32, 116, 111, 111, 32, 108, 97, 114, 103, 101, 46, 10] 16
  Mem.allocString 164 [78, 111, 32, 119, 114, 105, 116, 101, 32, 97, 99, 99, 101, 115, 115, 32, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 46, 10] 30
  Mem.allocString 165 [115, 45, 62, 115, 101, 101, 107, 97, 98, 108, 101, 32, 61, 61, 32, 33, 33, 115, 45, 62, 115, 101, 101, 107] 25
  Mem.allocString 166 [105, 110, 116, 32, 115, 116, 114, 101, 97, 109, 95, 99, 114, 101, 97, 116, 101, 95, 105, 110, 115, 116, 97, 110, 99, 101, 40, 99, 111, 110, 115, 116, 32, 115, 116, 114, 101, 97, 109, 95, 105, 110, 102, 111, 95, 116, 32, 42, 44, 32, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 95, 111, 112, 101, 110, 95, 97, 114, 103, 115, 32, 42, 44, 32, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 42, 41] 95
  Mem.allocString 167 [77, 105, 109, 101, 45, 116, 121, 112, 101, 58, 32, 39, 37, 115, 39, 10] 17
  Mem.allocString 168 [83, 101, 114, 118, 101, 114, 32, 102, 105, 108, 101, 110, 97, 109, 101, 58, 32, 39, 37, 115, 39, 10] 23
  Mem.allocString 169 [83, 116, 114, 101, 97, 109, 32, 111, 112, 101, 110, 101, 100, 32, 115, 117, 99, 99, 101, 115, 115, 102, 117, 108, 108, 121, 46, 10] 29
  Mem.allocString 170 [97, 114, 103, 115, 45, 62, 117, 114, 108] 10
  Mem.allocString 171 [105, 110, 116, 32, 115, 116, 114, 101, 97, 109, 95, 99, 114, 101, 97, 116, 101, 95, 119, 105, 116, 104, 95, 97, 114, 103, 115, 40, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 95, 111, 112, 101, 110, 95, 97, 114, 103, 115, 32, 42, 44, 32, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 42, 41] 73
  Mem.allocString 172 [33, 115, 116, 114, 101, 97, 109] 8
  Mem.allocString 173 [10, 82, 101, 102, 117, 115, 105, 110, 103, 32, 116, 111, 32, 108, 111, 97, 100, 32, 112, 111, 116, 101, 110, 116, 105, 97, 108, 108, 121, 32, 117, 110, 115, 97, 102, 101, 32, 85, 82, 76, 32, 102, 114, 111, 109, 32, 97, 32, 112, 108, 97, 121, 108, 105, 115, 116, 46, 10, 85, 115, 101, 32, 116, 104, 101, 32, 45, 45, 108, 111, 97, 100, 45, 117, 110, 115, 97, 102, 101, 45, 112, 108, 97, 121, 108, 105, 115, 116, 115, 32, 111, 112, 116, 105, 111, 110, 32, 116, 111, 32, 108, 111, 97, 100, 32, 105, 116, 32, 97, 110, 121, 119, 97, 121, 46, 10, 10] 118
  Mem.allocString 174 [78, 111, 32, 112, 114, 111, 116, 111, 99, 111, 108, 32, 104, 97, 110, 100, 108, 101, 114, 32, 102, 111, 117, 110, 100, 32, 116, 111, 32, 111, 112, 101, 110, 32, 85, 82, 76, 32, 37, 115, 10] 42
  Mem.allocString 175 [84, 104, 101, 32, 112, 114, 111, 116, 111, 99, 111, 108, 32, 105, 115, 32, 101, 105, 116, 104, 101, 114, 32, 117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 44, 32, 111, 114, 32, 119, 97, 115, 32, 100, 105, 115, 97, 98, 108, 101, 100, 32, 97, 116, 32, 99, 111, 109, 112, 105, 108, 101, 45, 116, 105, 109, 101, 46, 10] 70
  Mem.allocString 176 [70, 97, 105, 108, 101, 100, 32, 116, 111, 32, 111, 112, 101, 110, 32, 37, 115, 46, 10] 20
  Mem.allocString 177 [105, 110, 116, 32, 115, 116, 114, 101, 97, 109, 95, 114, 101, 97, 100, 95, 117, 110, 98, 117, 102, 102, 101, 114, 101, 100, 40, 115, 116, 114, 101, 97, 109, 95, 116, 32, 42, 44, 32, 118, 111, 105, 100, 32, 42, 44, 32, 105, 110, 116, 41] 52
  Mem.allocString 178 [114, 101, 115, 32, 60, 61, 32, 108, 101, 110] 11
  Mem.allocString 179 [102, 111, 114, 119, 97, 114, 100, 32, 62, 61, 32, 48] 13
  Mem.allocString 180 [95, 66, 111, 111, 108, 32, 115, 116, 114, 101, 97, 109, 95, 114, 101, 97, 100, 95, 109, 111, 114, 101, 40, 115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 44, 32, 105, 110, 116, 41] 45
  Mem.allocString 181 [102, 111, 114, 119, 97, 114, 100, 95, 97, 118, 97, 105, 108, 32, 60, 32, 102, 111, 114, 119, 97, 114, 100] 24
  Mem.allocString 182 [115, 45, 62, 98, 117, 102, 95, 115, 116, 97, 114, 116, 32, 60, 61, 32, 115, 45, 62, 98, 117, 102, 95, 99, 117, 114] 27
  Mem.allocString 183 [115, 45, 62, 98, 117, 102, 95, 99, 117, 114, 32, 60, 61, 32, 115, 45, 62, 98, 117, 102, 95, 101, 110, 100] 25
  Mem.allocString 184 [115, 45, 62, 98, 117, 102, 95, 99, 117, 114, 32, 60, 32, 98, 117, 102, 95, 97, 108, 108, 111, 99, 32, 42, 32, 50] 27
  Mem.allocString 185 [115, 45, 62, 98, 117, 102, 95, 101, 110, 100, 32, 60, 32, 98, 117, 102, 95, 97, 108, 108, 111, 99, 32, 42, 32, 50] 27
  Mem.allocString 186 [115, 45, 62, 98, 117, 102, 95, 115, 116, 97, 114, 116, 32, 60, 32, 98, 117, 102, 95, 97, 108, 108, 111, 99] 25
  Mem.allocString 187 [115, 45, 62, 98, 117, 102, 95, 101, 110, 100, 32, 62, 61, 32, 98, 117, 102, 95, 97, 108, 108, 111, 99] 24
  Mem.allocString 188 [115, 45, 62, 98, 117, 102, 95, 99, 117, 114, 32, 45, 32, 115, 45, 62, 98, 117, 102, 95, 115, 116, 97, 114, 116, 32, 62, 61, 32, 98, 117, 102, 95, 111, 108, 100] 37
  Mem.allocString 189 [105, 110, 116, 32, 115, 116, 114, 101, 97, 109, 95, 114, 101, 97, 100, 95, 112, 97, 114, 116, 105, 97, 108, 40, 115, 116, 114, 101, 97, 109, 95, 116, 32, 42, 44, 32, 118, 111, 105, 100, 32, 42, 44, 32, 105, 110, 116, 41] 49
  Mem.allocString 190 [98, 117, 102, 95, 115, 105, 122, 101, 32, 62, 61, 32, 48] 14
  Mem.allocString 191 [115, 116, 114, 101, 97, 109, 32, 108, 101, 118, 101, 108, 32, 115, 101, 101, 107, 32, 102, 114, 111, 109, 32, 37, 108, 100, 32, 116, 111, 32, 37, 108, 100, 10] 35
  Mem.allocString 192 [67, 97, 110, 110, 111, 116, 32, 115, 101, 101, 107, 32, 102, 111, 114, 119, 97, 114, 100, 32, 105, 110, 32, 116, 104, 105, 115, 32, 115, 116, 114, 101, 97, 109, 10] 36
  Mem.allocString 193 [67, 97, 110, 110, 111, 116, 32, 115, 101, 101, 107, 32, 98, 97, 99, 107, 119, 97, 114, 100, 32, 105, 110, 32, 108, 105, 110, 101, 97, 114, 32, 115, 116, 114, 101, 97, 109, 115, 33, 10] 41
  Mem.allocString 194 [83, 101, 101, 107, 32, 102, 97, 105, 108, 101, 100, 32, 40, 116, 111, 32, 37, 108, 108, 100, 44, 32, 115, 105, 122, 101, 32, 37, 108, 108, 100, 41, 10] 34
  Mem.allocString 195 [115, 101, 101, 107, 32, 114, 101, 113, 117, 101, 115, 116, 32, 102, 114, 111, 109, 32, 37, 108, 100, 32, 116, 111, 32, 37, 108, 100, 10] 30
  Mem.allocString 196 [73, 110, 118, 97, 108, 105, 100, 32, 115, 101, 101, 107, 32, 116, 111, 32, 110, 101, 103, 97, 116, 105, 118, 101, 32, 112, 111, 115, 105, 116, 105, 111, 110, 32, 37, 108, 108, 100, 33, 10] 41
  Mem.allocString 197 [115, 45, 62, 98, 117, 102, 95, 99, 117, 114, 32, 62, 61, 32, 115, 45, 62, 98, 117, 102, 95, 115, 116, 97, 114, 116] 27
  Mem.allocString 198 [95, 66, 111, 111, 108, 32, 115, 116, 114, 101, 97, 109, 95, 115, 101, 101, 107, 40, 115, 116, 114, 101, 97, 109, 95, 116, 32, 42, 44, 32, 105, 110, 116, 54, 52, 95, 116, 41] 39
  Mem.allocString 199 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 56, 55, 52] 28

def alloc_4 : M Unit := do
  Mem.allocString 200 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 56, 56, 57] 28
  Mem.allocString 201 [70, 97, 105, 108, 101, 100, 32, 116, 111, 32, 111, 112, 101, 110, 32, 37, 115, 32, 40, 110, 111, 116, 32, 97, 32, 102, 105, 108, 101, 41, 46, 10] 33
  Mem.allocString 202 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 57, 51, 50] 28
  Mem.allocString 203 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 46, 99, 58, 57, 51, 55] 28
  Mem.allocString 204 [80, 114, 111, 116, 111, 99, 111, 108, 115, 58, 10, 10] 13
  Mem.allocString 205 [32, 37, 115, 58, 47, 47, 10] 8
  Mem.allocString 206 [10, 84, 111, 116, 97, 108, 58, 32, 37, 100, 32, 112, 114, 111, 116, 111, 99, 111, 108, 115, 10] 22
  Mem.allocString 207 [64] 2
  Mem.allocString 208 [69, 120, 112, 101, 99, 116, 101, 100, 32, 97, 101, 115, 45, 99, 116, 114, 58, 47, 47, 107, 101, 121, 58, 105, 118, 64, 85, 82, 76, 58, 32, 39, 37, 115, 39, 10] 37
  Mem.allocString 209 [84, 104, 101, 32, 107, 101, 121, 32, 109, 117, 115, 116, 32, 104, 97, 118, 101, 32, 51, 50, 44, 32, 52, 56, 32, 111, 114, 32, 54, 52, 32, 104, 101, 120, 32, 100, 105, 103, 105, 116, 115, 58, 32, 39, 37, 115, 39, 10] 49
  Mem.allocString 210 [84, 104, 101, 32, 73, 86, 32, 109, 117, 115, 116, 32, 104, 97, 118, 101, 32, 51, 50, 32, 104, 101, 120, 32, 100, 105, 103, 105, 116, 115, 58, 32, 39, 37, 115, 39, 10] 38
  Mem.allocString 211 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 97, 101, 115, 95, 99, 116, 114, 46, 99, 58, 49, 52, 51] 36
  Mem.allocString 212 [73, 110, 110, 101, 114, 32, 115, 116, 114, 101, 97, 109, 32, 39, 37, 115, 39, 32, 105, 115, 32, 97, 32, 100, 105, 114, 101, 99, 116, 111, 114, 121, 10] 34
  Mem.allocString 213 [108, 97, 118, 102] 5
  Mem.allocString 214 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 99, 98, 46, 99, 58, 53, 54] 30
  Mem.allocString 215 [117, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32, 102, 114, 111, 109, 32, 117, 115, 101, 114, 32, 99, 97, 108, 108, 98, 97, 99, 107, 10] 34
  Mem.allocString 216 [114, 101, 113, 117, 105, 114, 101, 100, 32, 114, 101, 97, 100, 95, 102, 110, 32, 111, 114, 32, 99, 108, 111, 115, 101, 95, 102, 110, 32, 99, 97, 108, 108, 98, 97, 99, 107, 115, 32, 110, 111, 116, 32, 115, 101, 116, 46, 10] 49
  Mem.allocString 217 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 99, 111, 110, 99, 97, 116, 46, 99, 58, 49, 48, 52] 35
  Mem.allocString 218 [78, 111, 32, 115, 117, 98, 45, 115, 116, 114, 101, 97, 109, 115, 46, 10] 17
  Mem.allocString 219 [83, 117, 98, 32, 115, 116, 114, 101, 97, 109, 32, 37, 100, 32, 105, 115, 32, 97, 32, 100, 105, 114, 101, 99, 116, 111, 114, 121, 46, 10] 31
  Mem.allocString 220 [83, 117, 98, 32, 115, 116, 114, 101, 97, 109, 32, 37, 100, 32, 104, 97, 115, 32, 117, 110, 107, 110, 111, 119, 110, 32, 115, 105, 122, 101, 46, 10] 33
  Mem.allocString 221 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 99, 111, 110, 99, 97, 116, 46, 99, 58, 49, 52, 52] 35
  Mem.allocString 222 [99, 111, 110, 99, 97, 116, 58, 47, 47] 10
  Mem.allocString 223 [70, 105, 108, 101, 32, 105, 115, 32, 97, 112, 112, 97, 114, 101, 110, 116, 108, 121, 32, 98, 101, 105, 110, 103, 32, 97, 112, 112, 101, 110, 100, 101, 100, 32, 116, 111, 44, 32, 119, 105, 108, 108, 32, 107, 101, 101, 112, 32, 114, 101, 116, 114, 121, 105, 110, 103, 32, 119, 105, 116, 104, 32, 116, 105, 109, 101, 111, 117, 116, 115, 46, 10] 73
  Mem.allocString 224 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 102, 105, 108, 101, 46, 99, 58, 50, 55, 56] 33
  Mem.allocString 225 [102, 100, 99, 108, 111, 115, 101, 58, 47, 47] 11
  Mem.allocString 226 [102, 100, 58, 47, 47] 6
  Mem.allocString 227 [73, 110, 118, 97, 108, 105, 100, 32, 70, 68, 32, 110, 117, 109, 98, 101, 114, 58, 32, 37, 115, 10] 23
  Mem.allocString 228 [73, 110, 118, 97, 108, 105, 100, 32, 70, 68, 58, 32, 37, 100, 10] 16
  Mem.allocString 229 [45] 2
  Mem.allocString 230 [82, 101, 97, 100, 105, 110, 103, 32, 102, 114, 111, 109, 32, 115, 116, 100, 105, 110, 46, 46, 46, 10] 23
  Mem.allocString 231 [87, 114, 105, 116, 105, 110, 103, 32, 116, 111, 32, 115, 116, 100, 111, 117, 116, 46, 46, 46, 10] 22
  Mem.allocString 232 [97, 112, 112, 101, 110, 100, 105, 110, 103, 58, 47, 47] 13
  Mem.allocString 233 [67, 97, 110, 110, 111, 116, 32, 111, 112, 101, 110, 32, 102, 105, 108, 101, 32, 39, 37, 115, 39, 58, 32, 37, 115, 10] 27
  Mem.allocStatic 234 64 8
  Mem.allocString 235 [117, 115, 101, 114, 95, 97, 103, 101, 110, 116] 11
  Mem.allocString 236 [116, 108, 115, 95, 118, 101, 114, 105, 102, 121] 11
  Mem.allocString 237 [49] 2
  Mem.allocString 238 [48] 2
  Mem.allocString 239 [99, 97, 95, 102, 105, 108, 101] 8
  Mem.allocString 240 [99, 101, 114, 116, 95, 102, 105, 108, 101] 10
  Mem.allocString 241 [107, 101, 121, 95, 102, 105, 108, 101] 9
  Mem.allocString 242 [82, 101, 102, 101, 114, 101, 114, 58, 32, 37, 115, 13, 10] 14
  Mem.allocString 243 [37, 115, 13, 10] 5
  Mem.allocString 244 [104, 101, 97, 100, 101, 114, 115] 8
  Mem.allocString 245 [105, 99, 121] 4
  Mem.allocString 246 [114, 116, 115, 112] 5
  Mem.allocString 247 [66, 114, 111, 107, 101, 110, 32, 70, 70, 109, 112, 101, 103, 32, 82, 84, 83, 80, 32, 65, 80, 73, 32, 61, 62, 32, 110, 111, 116, 32, 115, 101, 116, 116, 105, 110, 103, 32, 116, 105, 109, 101, 111, 117, 116, 46, 10] 48
  Mem.allocString 248 [37, 108, 108, 100] 5
  Mem.allocString 249 [116, 105, 109, 101, 111, 117, 116] 8

def alloc_5 : M Unit := do
  Mem.allocString 250 [104, 116, 116, 112, 95, 112, 114, 111, 120, 121] 11
  Mem.allocString 251 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 50, 54, 49] 33
  Mem.allocString 252 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 50, 54, 57] 33
  Mem.allocString 253 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 50, 55, 48] 33
  Mem.allocString 254 [114, 116, 115, 112, 115] 6
  Mem.allocString 255 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 50, 55, 53] 33
  Mem.allocString 256 [98, 108, 117, 114, 97, 121] 7
  Mem.allocString 257 [100, 118, 100] 4
  Mem.allocString 258 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 51, 48, 51] 33
  Mem.allocString 259 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 51, 48, 54] 33
  Mem.allocString 260 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 51, 48, 55] 33
  Mem.allocString 261 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 108, 97, 118, 102, 46, 99, 58, 51, 48, 57] 33
  Mem.allocString 262 [58, 47, 63, 35, 91, 93, 64, 33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61, 37] 20
  Mem.allocString 263 [78, 111, 32, 85, 82, 76, 10] 8
  Mem.allocString 264 [114, 116, 115, 112, 58] 6
  Mem.allocString 265 [114, 116, 115, 112, 115, 58] 7
  Mem.allocString 266 [114, 116, 112, 58] 5
  Mem.allocString 267 [109, 109, 115, 58, 47, 47] 7
  Mem.allocString 268 [109, 109, 115, 104, 116, 116, 112, 58, 47, 47] 11
  Mem.allocString 269 [109, 109, 115, 104, 58, 47, 47, 37, 46, 42, 115] 12
  Mem.allocString 270 [100, 97, 118, 58, 47, 47] 7
  Mem.allocString 271 [119, 101, 98, 100, 97, 118, 58, 47, 47] 10
  Mem.allocString 272 [104, 116, 116, 112, 58, 47, 47, 37, 46, 42, 115] 12
  Mem.allocString 273 [100, 97, 118, 115, 58, 47, 47] 8
  Mem.allocString 274 [119, 101, 98, 100, 97, 118, 115, 58, 47, 47] 11
  Mem.allocString 275 [104, 116, 116, 112, 115, 58, 47, 47, 37, 46, 42, 115] 13
  Mem.allocString 276 [114, 101, 99, 111, 110, 110, 101, 99, 116] 10
  Mem.allocString 277 [114, 101, 99, 111, 110, 110, 101, 99, 116, 95, 100, 101, 108, 97, 121, 95, 109, 97, 120] 20
  Mem.allocString 278 [55] 2
  Mem.allocString 279 [102, 108, 118] 4
  Mem.allocString 280 [80, 114, 111, 116, 111, 99, 111, 108, 32, 110, 111, 116, 32, 102, 111, 117, 110, 100, 46, 32, 77, 97, 107, 101, 32, 115, 117, 114, 101, 32, 70, 70, 109, 112, 101, 103, 32, 105, 115, 32, 99, 111, 109, 112, 105, 108, 101, 100, 32, 119, 105, 116, 104, 32, 110, 101, 116, 119, 111, 114, 107, 105, 110, 103, 32, 115, 117, 112, 112, 111, 114, 116, 46, 10] 75
  Mem.allocString 281 [109, 105, 109, 101, 95, 116, 121, 112, 101] 10
  Mem.allocString 282 [108, 111, 99, 97, 116, 105, 111, 110] 9
  Mem.allocString 283 [105, 99, 121, 95, 109, 101, 116, 97, 100, 97, 116, 97, 95, 104, 101, 97, 100, 101, 114, 115] 21
  Mem.allocString 284 [105, 99, 121, 95, 109, 101, 116, 97, 100, 97, 116, 97, 95, 112, 97, 99, 107, 101, 116] 20
  Mem.allocString 285 [104, 101, 120, 58, 47, 47] 7
  Mem.allocString 286 [109, 101, 109, 111, 114, 121, 58, 47, 47] 10
  Mem.allocString 287 [73, 110, 118, 97, 108, 105, 100, 32, 100, 97, 116, 97, 46, 10] 15
  Mem.allocString 288 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 109, 101, 109, 111, 114, 121, 46, 99] 31
  Mem.allocString 289 [115, 116, 114, 117, 99, 116, 32, 115, 116, 114, 101, 97, 109, 32, 42, 115, 116, 114, 101, 97, 109, 95, 109, 101, 109, 111, 114, 121, 95, 111, 112, 101, 110, 40, 115, 116, 114, 117, 99, 116, 32, 109, 112, 118, 95, 103, 108, 111, 98, 97, 108, 32, 42, 44, 32, 118, 111, 105, 100, 32, 42, 44, 32, 105, 110, 116, 41] 68
  Mem.allocString 290 [46, 46, 47, 46, 109, 112, 118, 47, 109, 105, 115, 99, 47, 98, 115, 116, 114, 46, 104, 58, 53, 53] 23
  Mem.allocString 291 [69, 120, 112, 101, 99, 116, 101, 100, 32, 115, 108, 105, 99, 101, 58, 47, 47, 115, 116, 97, 114, 116, 91, 45, 101, 110, 100, 93, 64, 85, 82, 76, 58, 32, 39, 37, 115, 39, 10] 40
  Mem.allocString 292 [85, 82, 76, 32, 101, 120, 112, 101, 99, 116, 101, 100, 32, 116, 111, 32, 102, 111, 108, 108, 111, 119, 32, 39, 115, 108, 105, 99, 101, 58, 47, 47, 115, 116, 97, 114, 116, 91, 45, 101, 110, 100, 93, 64, 39, 58, 32, 39, 37, 115, 39, 46, 10] 54
  Mem.allocString 293 [84, 104, 101, 32, 98, 121, 116, 101, 32, 114, 97, 110, 103, 101, 32, 109, 117, 115, 116, 32, 104, 97, 118, 101, 32, 97, 32, 115, 116, 97, 114, 116, 44, 32, 97, 110, 100, 32, 105, 116, 32, 99, 97, 110, 39, 116, 32, 98, 101, 32, 110, 101, 103, 97, 116, 105, 118, 101, 58, 32, 39, 37, 115, 39, 10] 66
  Mem.allocString 294 [84, 104, 101, 32, 98, 121, 116, 101, 32, 114, 97, 110, 103, 101, 32, 101, 110, 100, 32, 99, 97, 110, 32, 98, 101, 32, 111, 109, 105, 116, 116, 101, 100, 44, 32, 98, 117, 116, 32, 105, 116, 32, 99, 97, 110, 39, 116, 32, 98, 101, 32, 101, 109, 112, 116, 121, 58, 32, 39, 37, 115, 39, 10] 64
  Mem.allocString 295 [115, 108, 105, 99, 101, 95, 115, 116, 97, 114, 116] 12
  Mem.allocString 296 [43] 2
  Mem.allocString 297 [115, 108, 105, 99, 101, 95, 109, 97, 120, 95, 101, 110, 100] 14
  Mem.allocString 298 [84, 104, 101, 32, 98, 121, 116, 101, 32, 114, 97, 110, 103, 101, 32, 101, 110, 100, 32, 111, 118, 101, 114, 102, 108, 111, 119, 115, 58, 32, 39, 37, 115, 39, 10] 36
  Mem.allocString 299 [84, 104, 101, 32, 98, 121, 116, 101, 32, 114, 97, 110, 103, 101, 32, 101, 110, 100, 32, 40, 37, 108, 100, 41, 32, 99, 97, 110, 39, 116, 32, 98, 101, 32, 115, 109, 97, 108, 108, 101, 114, 32, 116, 104, 97, 110, 32, 116, 104, 101, 32, 115, 116, 97, 114, 116, 32, 40, 37, 108, 100, 41, 58, 32, 39, 37, 115, 39, 10] 70

def alloc_6 : M Unit := do
  Mem.allocString 300 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 115, 108, 105, 99, 101, 46, 99, 58, 49, 52, 55] 34
  Mem.allocString 301 [78, 111, 110, 45, 115, 101, 101, 107, 97, 98, 108, 101, 32, 115, 116, 114, 101, 97, 109, 32, 39, 37, 115, 39, 32, 99, 97, 110, 39, 116, 32, 98, 101, 32, 117, 115, 101, 100, 32, 119, 105, 116, 104, 32, 39, 115, 108, 105, 99, 101, 58, 47, 47, 39, 10] 56
  Mem.allocString 302 [46, 46, 47, 46, 109, 112, 118, 47, 115, 116, 114, 101, 97, 109, 47, 115, 116, 114, 101, 97, 109, 95, 98, 115, 116, 114, 46, 99, 58, 53, 52] 32
  Mem.allocString 303 [101, 110, 118, 58, 47, 47] 7
  Mem.allocString 304 [67, 111, 117, 108, 100, 32, 110, 111, 116, 32, 114, 101, 97, 100, 32, 102, 114, 111, 109, 32, 101, 110, 118, 105, 114, 111, 110, 109, 101, 110, 116, 32, 118, 97, 114, 105, 97, 98, 108, 101, 32, 39, 37, 46, 42, 115, 39, 10] 49

def init_15_0 : M Unit := do
  Mem.storeList Statics.g_Stream_Stream_c_bom [Statics.str_16, Statics.str_17, Statics.str_18]

def init_19_0 : M Unit := do
  Mem.zero Statics.g_Stream_Stream_c_hex_digits 17
  Mem.storeRaw Statics.g_Stream_Stream_c_hex_digits [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70]

def init_25_0 : M Unit := do
  Mem.storeList Statics.g_Stream_Stream_c_stream_list [Statics.g_stream_info_mpv, Statics.g_stream_info_avdevice, Statics.g_stream_info_memory, Statics.g_stream_info_null, Statics.g_stream_info_mf, Statics.g_stream_info_edl, Statics.g_stream_info_file, Statics.g_stream_info_slice, Statics.g_stream_info_aes_ctr, Statics.g_stream_info_fd, Statics.g_stream_info_cb, Statics.g_stream_info_ffmpeg, Statics.g_stream_info_ffmpeg_unsafe, Statics.g_stream_info_env]

def init_40_0 : M Unit := do
  Mem.zero Statics.g_Stream_Stream_c_url_default_ok 67
  Mem.storeRaw Statics.g_Stream_Stream_c_url_default_ok [97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 45, 46, 95, 126]

def init_34_0 : M Unit := do
  Mem.store Statics.g_stream_info_aes_ctr Statics.str_41
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_aes_ctr_c.open2")
  Mem.storeList Statics.cl_42 [Statics.str_41, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 24
  Mem.store t3 Statics.cl_42
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 40
  Mem.store t5 ((0 : I32) != 0)
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_stream_info_aes_ctr 1 44
  Mem.zero t7 4

def init_27_0 : M Unit := do
  Mem.store Statics.g_stream_info_avdevice Statics.str_43
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_avdevice_c.open_f")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_44 [Statics.str_43, Statics.str_45, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 24
  Mem.store t3 Statics.cl_44
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_avdevice 1 44
  Mem.store t8 t7

def init_36_0 : M Unit := do
  Mem.store Statics.g_stream_info_cb Statics.str_46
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

def init_47_0 : M Unit := do
  Mem.store Statics.g_Stream_Stream_concat_c_stream_info_concat Statics.str_48
  let t1 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_concat_c.open2")
  Mem.storeList Statics.cl_49 [Statics.str_48, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 24
  Mem.store t3 Statics.cl_49
  let t4 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_Stream_Stream_concat_c_stream_info_concat 1 44
  Mem.zero t7 4

def init_31_0 : M Unit := do
  Mem.store Statics.g_stream_info_edl Statics.str_50
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_edl_c.s_open")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_51 [Statics.str_50, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 24
  Mem.store t3 Statics.cl_51
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_edl 1 44
  Mem.store t8 t7

def init_35_0 : M Unit := do
  Mem.store Statics.g_stream_info_fd Statics.str_52
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_file_c.open_f")
  Mem.storeList Statics.cl_53 [Statics.str_52, Statics.str_54, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 24
  Mem.store t3 Statics.cl_53
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 40
  Mem.store t5 ((1 : I32) != 0)
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_fd 1 44
  Mem.store t8 t7

def init_32_0 : M Unit := do
  Mem.store Statics.g_stream_info_file Statics.str_55
  let t9 : Ptr ← Ptr.add Statics.g_stream_info_file 1 8
  Mem.zero t9 8
  let t10 : Ptr ← Ptr.add Statics.g_stream_info_file 1 16
  Mem.store t10 (Ptr.fn "Stream.Stream_file_c.open_f")
  Mem.storeList Statics.cl_56 [Statics.str_55, Statics.str_57, Statics.str_58, Ptr.null]
  let t11 : Ptr ← Ptr.add Statics.g_stream_info_file 1 24
  Mem.store t11 Statics.cl_56
  let t12 : Ptr ← Ptr.add Statics.g_stream_info_file 1 32
  Mem.zero t12 8
  let t13 : Ptr ← Ptr.add Statics.g_stream_info_file 1 40
  Mem.store t13 ((1 : I32) != 0)
  let t14 : Ptr ← Ptr.add Statics.g_stream_info_file 1 41
  Mem.store t14 ((1 : I32) != 0)
  let t15 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
  let t16 : Ptr ← Ptr.add Statics.g_stream_info_file 1 44
  Mem.store t16 t15

def init_59_0 : M Unit := do
  Mem.storeList Statics.g_Stream_Stream_lavf_c_http_like [Statics.str_60, Statics.str_61, Statics.str_62, Statics.str_63, Statics.str_64, Ptr.null]

def init_65_0 : M Unit := do
  Mem.storeList Statics.g_Stream_Stream_lavf_c_prefix [Statics.str_66, Statics.str_67]

def init_68_0 : M Unit := do
  Mem.storeList Statics.cl_69 [Statics.str_70, Ptr.null]
  Mem.storeList Statics.g_Stream_Stream_lavf_c_safe_protos [Statics.cl_69]
  Mem.storeList Statics.cl_71 [Statics.str_72, Ptr.null]
  let t1 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 8
  Mem.storeList t1 [Statics.cl_71]
  Mem.storeList Statics.cl_73 [Statics.str_74, Ptr.null]
  let t2 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 16
  Mem.storeList t2 [Statics.cl_73]
  Mem.storeList Statics.cl_75 [Statics.str_60, Statics.str_76, Statics.str_77, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 24
  Mem.storeList t3 [Statics.cl_75]
  Mem.storeList Statics.cl_78 [Statics.str_79, Ptr.null]
  let t4 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 32
  Mem.storeList t4 [Statics.cl_78]
  Mem.storeList Statics.cl_80 [Statics.str_61, Statics.str_81, Statics.str_82, Ptr.null]
  let t5 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 40
  Mem.storeList t5 [Statics.cl_80]
  Mem.storeList Statics.cl_83 [Statics.str_84, Ptr.null]
  let t6 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 48
  Mem.storeList t6 [Statics.cl_83]
  Mem.storeList Statics.cl_85 [Statics.str_86, Ptr.null]
  let t7 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 56
  Mem.storeList t7 [Statics.cl_85]
  Mem.storeList Statics.cl_87 [Statics.str_62, Statics.str_88, Statics.str_63, Ptr.null]
  let t8 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 64
  Mem.storeList t8 [Statics.cl_87]
  Mem.storeList Statics.cl_89 [Statics.str_90, Ptr.null]
  let t9 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 72
  Mem.storeList t9 [Statics.cl_89]
  Mem.storeList Statics.cl_91 [Statics.str_92, Ptr.null]
  let t10 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 80
  Mem.storeList t10 [Statics.cl_91]
  Mem.storeList Statics.cl_93 [Statics.str_94, Ptr.null]
  let t11 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 88
  Mem.storeList t11 [Statics.cl_93]
  Mem.storeList Statics.cl_95 [Statics.str_96, Ptr.null]
  let t12 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 96
  Mem.storeList t12 [Statics.cl_95]
  Mem.storeList Statics.cl_97 [Statics.str_98, Ptr.null]
  let t13 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 104
  Mem.storeList t13 [Statics.cl_97]
  Mem.storeList Statics.cl_99 [Statics.str_100, Ptr.null]
  let t14 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 112
  Mem.storeList t14 [Statics.cl_99]
  Mem.storeList Statics.cl_101 [Statics.str_102, Ptr.null]
  let t15 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 120
  Mem.storeList t15 [Statics.cl_101]
  Mem.storeList Statics.cl_103 [Statics.str_104, Ptr.null]
  let t16 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 128
  Mem.storeList t16 [Statics.cl_103]
  Mem.storeList Statics.cl_105 [Statics.str_106, Ptr.null]
  let t17 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 136
  Mem.storeList t17 [Statics.cl_105]
  Mem.storeList Statics.cl_107 [Statics.str_108, Ptr.null]
  let t18 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 144
  Mem.storeList t18 [Statics.cl_107]
  Mem.storeList Statics.cl_109 [Statics.str_110, Ptr.null]
  let t19 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 1 152
  Mem.storeList t19 [Statics.cl_109, Ptr.null]

def init_37_0 : M Unit := do
  Mem.store Statics.g_stream_info_ffmpeg Statics.str_111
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

def init_38_0 : M Unit := do
  Mem.store Statics.g_stream_info_ffmpeg_unsafe Statics.str_111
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

def init_28_0 : M Unit := do
  Mem.store Statics.g_stream_info_memory Statics.str_115
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_memory_c.open2")
  Mem.storeList Statics.cl_116 [Statics.str_115, Statics.str_117, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 24
  Mem.store t3 Statics.cl_116
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_stream_info_memory 1 44
  Mem.zero t7 4

def init_30_0 : M Unit := do
  Mem.store Statics.g_stream_info_mf Statics.str_118
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_mf_c.mf_stream_open")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_119 [Statics.str_118, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 24
  Mem.store t3 Statics.cl_119
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_mf 1 44
  Mem.store t8 t7

def init_26_0 : M Unit := do
  Mem.store Statics.g_stream_info_mpv Statics.str_120
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_mpv_c.open_mpv")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_121 [Statics.str_120, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 24
  Mem.store t3 Statics.cl_121
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_mpv 1 44
  Mem.store t8 t7

def init_29_0 : M Unit := do
  Mem.store Statics.g_stream_info_null Statics.str_122
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_null 1 8
  Mem.store t1 (Ptr.fn "Stream.Stream_null_c.open_s")
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_null 1 16
  Mem.zero t2 8
  Mem.storeList Statics.cl_123 [Statics.str_122, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_null 1 24
  Mem.store t3 Statics.cl_123
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_null 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_null 1 40
  Mem.store t5 ((1 : I32) != 0)
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_null 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_stream_info_null 1 44
  Mem.zero t7 4

def init_33_0 : M Unit := do
  Mem.store Statics.g_stream_info_slice Statics.str_124
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_slice_c.open2")
  Mem.storeList Statics.cl_125 [Statics.str_124, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 24
  Mem.store t3 Statics.cl_125
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 40
  Mem.store t5 ((0 : I32) != 0)
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 41
  Mem.zero t6 1
  let t7 : Ptr ← Ptr.add Statics.g_stream_info_slice 1 44
  Mem.zero t7 4

def init_39_0 : M Unit := do
  Mem.store Statics.g_stream_info_env Statics.str_126
  let t1 : Ptr ← Ptr.add Statics.g_stream_info_env 1 8
  Mem.zero t1 8
  let t2 : Ptr ← Ptr.add Statics.g_stream_info_env 1 16
  Mem.store t2 (Ptr.fn "Stream.Stream_env_c.open2")
  Mem.storeList Statics.cl_127 [Statics.str_126, Ptr.null]
  let t3 : Ptr ← Ptr.add Statics.g_stream_info_env 1 24
  Mem.store t3 Statics.cl_127
  let t4 : Ptr ← Ptr.add Statics.g_stream_info_env 1 32
  Mem.zero t4 8
  let t5 : Ptr ← Ptr.add Statics.g_stream_info_env 1 40
  Mem.zero t5 1
  let t6 : Ptr ← Ptr.add Statics.g_stream_info_env 1 41
  Mem.zero t6 1
  let t7 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
  let t8 : Ptr ← Ptr.add Statics.g_stream_info_env 1 44
  Mem.store t8 t7

def init_234_0 : M Unit := do
  Mem.storeList Statics.s_Stream_Stream_lavf_c_control_has_read_seek [Statics.str_94, Statics.str_100, Statics.str_96, Statics.str_102, Statics.str_98, Statics.str_104, Statics.str_62, Ptr.null]

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  alloc_1
  alloc_2
  alloc_3
  alloc_4
  alloc_5
  alloc_6
  init_15_0
  init_19_0
  init_25_0
  init_40_0
  init_34_0
  init_27_0
  init_36_0
  init_47_0
  init_31_0
  init_35_0
  init_32_0
  init_59_0
  init_65_0
  init_68_0
  init_37_0
  init_38_0
  init_28_0
  init_30_0
  init_26_0
  init_29_0
  init_33_0
  init_39_0
  init_234_0
  Mem.setReadonly 0
  Mem.setReadonly 1
  Mem.setReadonly 13
  Mem.setReadonly 15
  Mem.setReadonly 19
  Mem.setReadonly 20
  Mem.setReadonly 21
  Mem.setReadonly 24
  Mem.setReadonly 25
  Mem.setReadonly 26
  Mem.setReadonly 27
  Mem.setReadonly 28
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
  Mem.setReadonly 42
  Mem.setReadonly 44
  Mem.setReadonly 47
  Mem.setReadonly 49
  Mem.setReadonly 51
  Mem.setReadonly 53
  Mem.setReadonly 56
  Mem.setReadonly 59
  Mem.setReadonly 65
  Mem.setReadonly 112
  Mem.setReadonly 113
  Mem.setReadonly 116
  Mem.setReadonly 119
  Mem.setReadonly 121
  Mem.setReadonly 123
  Mem.setReadonly 125
  Mem.setReadonly 127
  Mem.setReadonly 234
  pure ()

end Stream.Statics
