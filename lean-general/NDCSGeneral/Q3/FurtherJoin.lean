import NDCSGeneral.Q3.FurtherProof
import NDCSGeneral.Q3.FurtherPart0
import NDCSGeneral.Q3.FurtherPart1
import NDCSGeneral.Q3.FurtherPart2
import NDCSGeneral.Q3.FurtherPart3
import NDCSGeneral.Q3.FurtherPart4
import NDCSGeneral.Q3.FurtherPart5
import NDCSGeneral.Q3.FurtherPart6
import NDCSGeneral.Q3.FurtherPart7
import NDCSGeneral.Q3.FurtherPart8
import NDCSGeneral.Q3.FurtherPart9
import NDCSGeneral.Q3.FurtherPart10
import NDCSGeneral.Q3.FurtherPart11
import NDCSGeneral.Q3.FurtherPart12
import NDCSGeneral.Q3.FurtherPart13
import NDCSGeneral.Q3.FurtherPart14
import NDCSGeneral.Q3.FurtherPart15
import NDCSGeneral.Q3.FurtherPart16
import NDCSGeneral.Q3.FurtherPart17
import NDCSGeneral.Q3.FurtherPart18
import NDCSGeneral.Q3.FurtherPart19
import NDCSGeneral.Q3.FurtherPart20
import NDCSGeneral.Q3.FurtherPart21
import NDCSGeneral.Q3.FurtherPart22
import NDCSGeneral.Q3.FurtherPart23
import NDCSGeneral.Q3.FurtherPart24
import NDCSGeneral.Q3.FurtherPart25
import NDCSGeneral.Q3.FurtherPart26
import NDCSGeneral.Q3.FurtherPart27
import NDCSGeneral.Q3.FurtherPart28
import NDCSGeneral.Q3.FurtherPart29
import NDCSGeneral.Q3.FurtherPart30
import NDCSGeneral.Q3.FurtherPart31
import NDCSGeneral.Q3.FurtherPart32
import NDCSGeneral.Q3.FurtherPart33
import NDCSGeneral.Q3.FurtherPart34
import NDCSGeneral.Q3.FurtherPart35
import NDCSGeneral.Q3.FurtherPart36
import NDCSGeneral.Q3.FurtherPart37
import NDCSGeneral.Q3.FurtherPart38
import NDCSGeneral.Q3.FurtherPart39
import NDCSGeneral.Q3.FurtherPart40
import NDCSGeneral.Q3.FurtherPart41
import NDCSGeneral.Q3.FurtherPart42
import NDCSGeneral.Q3.FurtherPart43
import NDCSGeneral.Q3.FurtherPart44
import NDCSGeneral.Q3.FurtherPart45
import NDCSGeneral.Q3.FurtherPart46
import NDCSGeneral.Q3.FurtherPart47

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

theorem full_scan : walk (strip 262144 786432) Blocked.meter128 = bank383 := by
  have h0 : walk (strip 262144 0) Blocked.meter128 = Blocked.meter128 := rfl
  have h1 := extend 2048 (by decide) h0 step20_0
  have h2 := extend 2048 (by decide) h1 step20_1
  have h3 := extend 2048 (by decide) h2 step20_2
  have h4 := extend 2048 (by decide) h3 step20_3
  have h5 := extend 2048 (by decide) h4 step20_4
  have h6 := extend 2048 (by decide) h5 step20_5
  have h7 := extend 2048 (by decide) h6 step20_6
  have h8 := extend 2048 (by decide) h7 step20_7
  have h9 := extend 2048 (by decide) h8 step20_8
  have h10 := extend 2048 (by decide) h9 step20_9
  have h11 := extend 2048 (by decide) h10 step20_10
  have h12 := extend 2048 (by decide) h11 step20_11
  have h13 := extend 2048 (by decide) h12 step20_12
  have h14 := extend 2048 (by decide) h13 step20_13
  have h15 := extend 2048 (by decide) h14 step20_14
  have h16 := extend 2048 (by decide) h15 step20_15
  have h17 := extend 2048 (by decide) h16 step20_16
  have h18 := extend 2048 (by decide) h17 step20_17
  have h19 := extend 2048 (by decide) h18 step20_18
  have h20 := extend 2048 (by decide) h19 step20_19
  have h21 := extend 2048 (by decide) h20 step20_20
  have h22 := extend 2048 (by decide) h21 step20_21
  have h23 := extend 2048 (by decide) h22 step20_22
  have h24 := extend 2048 (by decide) h23 step20_23
  have h25 := extend 2048 (by decide) h24 step20_24
  have h26 := extend 2048 (by decide) h25 step20_25
  have h27 := extend 2048 (by decide) h26 step20_26
  have h28 := extend 2048 (by decide) h27 step20_27
  have h29 := extend 2048 (by decide) h28 step20_28
  have h30 := extend 2048 (by decide) h29 step20_29
  have h31 := extend 2048 (by decide) h30 step20_30
  have h32 := extend 2048 (by decide) h31 step20_31
  have h33 := extend 2048 (by decide) h32 step20_32
  have h34 := extend 2048 (by decide) h33 step20_33
  have h35 := extend 2048 (by decide) h34 step20_34
  have h36 := extend 2048 (by decide) h35 step20_35
  have h37 := extend 2048 (by decide) h36 step20_36
  have h38 := extend 2048 (by decide) h37 step20_37
  have h39 := extend 2048 (by decide) h38 step20_38
  have h40 := extend 2048 (by decide) h39 step20_39
  have h41 := extend 2048 (by decide) h40 step20_40
  have h42 := extend 2048 (by decide) h41 step20_41
  have h43 := extend 2048 (by decide) h42 step20_42
  have h44 := extend 2048 (by decide) h43 step20_43
  have h45 := extend 2048 (by decide) h44 step20_44
  have h46 := extend 2048 (by decide) h45 step20_45
  have h47 := extend 2048 (by decide) h46 step20_46
  have h48 := extend 2048 (by decide) h47 step20_47
  have h49 := extend 2048 (by decide) h48 step20_48
  have h50 := extend 2048 (by decide) h49 step20_49
  have h51 := extend 2048 (by decide) h50 step20_50
  have h52 := extend 2048 (by decide) h51 step20_51
  have h53 := extend 2048 (by decide) h52 step20_52
  have h54 := extend 2048 (by decide) h53 step20_53
  have h55 := extend 2048 (by decide) h54 step20_54
  have h56 := extend 2048 (by decide) h55 step20_55
  have h57 := extend 2048 (by decide) h56 step20_56
  have h58 := extend 2048 (by decide) h57 step20_57
  have h59 := extend 2048 (by decide) h58 step20_58
  have h60 := extend 2048 (by decide) h59 step20_59
  have h61 := extend 2048 (by decide) h60 step20_60
  have h62 := extend 2048 (by decide) h61 step20_61
  have h63 := extend 2048 (by decide) h62 step20_62
  have h64 := extend 2048 (by decide) h63 step20_63
  have h65 := extend 2048 (by decide) h64 step20_64
  have h66 := extend 2048 (by decide) h65 step20_65
  have h67 := extend 2048 (by decide) h66 step20_66
  have h68 := extend 2048 (by decide) h67 step20_67
  have h69 := extend 2048 (by decide) h68 step20_68
  have h70 := extend 2048 (by decide) h69 step20_69
  have h71 := extend 2048 (by decide) h70 step20_70
  have h72 := extend 2048 (by decide) h71 step20_71
  have h73 := extend 2048 (by decide) h72 step20_72
  have h74 := extend 2048 (by decide) h73 step20_73
  have h75 := extend 2048 (by decide) h74 step20_74
  have h76 := extend 2048 (by decide) h75 step20_75
  have h77 := extend 2048 (by decide) h76 step20_76
  have h78 := extend 2048 (by decide) h77 step20_77
  have h79 := extend 2048 (by decide) h78 step20_78
  have h80 := extend 2048 (by decide) h79 step20_79
  have h81 := extend 2048 (by decide) h80 step20_80
  have h82 := extend 2048 (by decide) h81 step20_81
  have h83 := extend 2048 (by decide) h82 step20_82
  have h84 := extend 2048 (by decide) h83 step20_83
  have h85 := extend 2048 (by decide) h84 step20_84
  have h86 := extend 2048 (by decide) h85 step20_85
  have h87 := extend 2048 (by decide) h86 step20_86
  have h88 := extend 2048 (by decide) h87 step20_87
  have h89 := extend 2048 (by decide) h88 step20_88
  have h90 := extend 2048 (by decide) h89 step20_89
  have h91 := extend 2048 (by decide) h90 step20_90
  have h92 := extend 2048 (by decide) h91 step20_91
  have h93 := extend 2048 (by decide) h92 step20_92
  have h94 := extend 2048 (by decide) h93 step20_93
  have h95 := extend 2048 (by decide) h94 step20_94
  have h96 := extend 2048 (by decide) h95 step20_95
  have h97 := extend 2048 (by decide) h96 step20_96
  have h98 := extend 2048 (by decide) h97 step20_97
  have h99 := extend 2048 (by decide) h98 step20_98
  have h100 := extend 2048 (by decide) h99 step20_99
  have h101 := extend 2048 (by decide) h100 step20_100
  have h102 := extend 2048 (by decide) h101 step20_101
  have h103 := extend 2048 (by decide) h102 step20_102
  have h104 := extend 2048 (by decide) h103 step20_103
  have h105 := extend 2048 (by decide) h104 step20_104
  have h106 := extend 2048 (by decide) h105 step20_105
  have h107 := extend 2048 (by decide) h106 step20_106
  have h108 := extend 2048 (by decide) h107 step20_107
  have h109 := extend 2048 (by decide) h108 step20_108
  have h110 := extend 2048 (by decide) h109 step20_109
  have h111 := extend 2048 (by decide) h110 step20_110
  have h112 := extend 2048 (by decide) h111 step20_111
  have h113 := extend 2048 (by decide) h112 step20_112
  have h114 := extend 2048 (by decide) h113 step20_113
  have h115 := extend 2048 (by decide) h114 step20_114
  have h116 := extend 2048 (by decide) h115 step20_115
  have h117 := extend 2048 (by decide) h116 step20_116
  have h118 := extend 2048 (by decide) h117 step20_117
  have h119 := extend 2048 (by decide) h118 step20_118
  have h120 := extend 2048 (by decide) h119 step20_119
  have h121 := extend 2048 (by decide) h120 step20_120
  have h122 := extend 2048 (by decide) h121 step20_121
  have h123 := extend 2048 (by decide) h122 step20_122
  have h124 := extend 2048 (by decide) h123 step20_123
  have h125 := extend 2048 (by decide) h124 step20_124
  have h126 := extend 2048 (by decide) h125 step20_125
  have h127 := extend 2048 (by decide) h126 step20_126
  have h128 := extend 2048 (by decide) h127 step20_127
  have h129 := extend 2048 (by decide) h128 step20_128
  have h130 := extend 2048 (by decide) h129 step20_129
  have h131 := extend 2048 (by decide) h130 step20_130
  have h132 := extend 2048 (by decide) h131 step20_131
  have h133 := extend 2048 (by decide) h132 step20_132
  have h134 := extend 2048 (by decide) h133 step20_133
  have h135 := extend 2048 (by decide) h134 step20_134
  have h136 := extend 2048 (by decide) h135 step20_135
  have h137 := extend 2048 (by decide) h136 step20_136
  have h138 := extend 2048 (by decide) h137 step20_137
  have h139 := extend 2048 (by decide) h138 step20_138
  have h140 := extend 2048 (by decide) h139 step20_139
  have h141 := extend 2048 (by decide) h140 step20_140
  have h142 := extend 2048 (by decide) h141 step20_141
  have h143 := extend 2048 (by decide) h142 step20_142
  have h144 := extend 2048 (by decide) h143 step20_143
  have h145 := extend 2048 (by decide) h144 step20_144
  have h146 := extend 2048 (by decide) h145 step20_145
  have h147 := extend 2048 (by decide) h146 step20_146
  have h148 := extend 2048 (by decide) h147 step20_147
  have h149 := extend 2048 (by decide) h148 step20_148
  have h150 := extend 2048 (by decide) h149 step20_149
  have h151 := extend 2048 (by decide) h150 step20_150
  have h152 := extend 2048 (by decide) h151 step20_151
  have h153 := extend 2048 (by decide) h152 step20_152
  have h154 := extend 2048 (by decide) h153 step20_153
  have h155 := extend 2048 (by decide) h154 step20_154
  have h156 := extend 2048 (by decide) h155 step20_155
  have h157 := extend 2048 (by decide) h156 step20_156
  have h158 := extend 2048 (by decide) h157 step20_157
  have h159 := extend 2048 (by decide) h158 step20_158
  have h160 := extend 2048 (by decide) h159 step20_159
  have h161 := extend 2048 (by decide) h160 step20_160
  have h162 := extend 2048 (by decide) h161 step20_161
  have h163 := extend 2048 (by decide) h162 step20_162
  have h164 := extend 2048 (by decide) h163 step20_163
  have h165 := extend 2048 (by decide) h164 step20_164
  have h166 := extend 2048 (by decide) h165 step20_165
  have h167 := extend 2048 (by decide) h166 step20_166
  have h168 := extend 2048 (by decide) h167 step20_167
  have h169 := extend 2048 (by decide) h168 step20_168
  have h170 := extend 2048 (by decide) h169 step20_169
  have h171 := extend 2048 (by decide) h170 step20_170
  have h172 := extend 2048 (by decide) h171 step20_171
  have h173 := extend 2048 (by decide) h172 step20_172
  have h174 := extend 2048 (by decide) h173 step20_173
  have h175 := extend 2048 (by decide) h174 step20_174
  have h176 := extend 2048 (by decide) h175 step20_175
  have h177 := extend 2048 (by decide) h176 step20_176
  have h178 := extend 2048 (by decide) h177 step20_177
  have h179 := extend 2048 (by decide) h178 step20_178
  have h180 := extend 2048 (by decide) h179 step20_179
  have h181 := extend 2048 (by decide) h180 step20_180
  have h182 := extend 2048 (by decide) h181 step20_181
  have h183 := extend 2048 (by decide) h182 step20_182
  have h184 := extend 2048 (by decide) h183 step20_183
  have h185 := extend 2048 (by decide) h184 step20_184
  have h186 := extend 2048 (by decide) h185 step20_185
  have h187 := extend 2048 (by decide) h186 step20_186
  have h188 := extend 2048 (by decide) h187 step20_187
  have h189 := extend 2048 (by decide) h188 step20_188
  have h190 := extend 2048 (by decide) h189 step20_189
  have h191 := extend 2048 (by decide) h190 step20_190
  have h192 := extend 2048 (by decide) h191 step20_191
  have h193 := extend 2048 (by decide) h192 step20_192
  have h194 := extend 2048 (by decide) h193 step20_193
  have h195 := extend 2048 (by decide) h194 step20_194
  have h196 := extend 2048 (by decide) h195 step20_195
  have h197 := extend 2048 (by decide) h196 step20_196
  have h198 := extend 2048 (by decide) h197 step20_197
  have h199 := extend 2048 (by decide) h198 step20_198
  have h200 := extend 2048 (by decide) h199 step20_199
  have h201 := extend 2048 (by decide) h200 step20_200
  have h202 := extend 2048 (by decide) h201 step20_201
  have h203 := extend 2048 (by decide) h202 step20_202
  have h204 := extend 2048 (by decide) h203 step20_203
  have h205 := extend 2048 (by decide) h204 step20_204
  have h206 := extend 2048 (by decide) h205 step20_205
  have h207 := extend 2048 (by decide) h206 step20_206
  have h208 := extend 2048 (by decide) h207 step20_207
  have h209 := extend 2048 (by decide) h208 step20_208
  have h210 := extend 2048 (by decide) h209 step20_209
  have h211 := extend 2048 (by decide) h210 step20_210
  have h212 := extend 2048 (by decide) h211 step20_211
  have h213 := extend 2048 (by decide) h212 step20_212
  have h214 := extend 2048 (by decide) h213 step20_213
  have h215 := extend 2048 (by decide) h214 step20_214
  have h216 := extend 2048 (by decide) h215 step20_215
  have h217 := extend 2048 (by decide) h216 step20_216
  have h218 := extend 2048 (by decide) h217 step20_217
  have h219 := extend 2048 (by decide) h218 step20_218
  have h220 := extend 2048 (by decide) h219 step20_219
  have h221 := extend 2048 (by decide) h220 step20_220
  have h222 := extend 2048 (by decide) h221 step20_221
  have h223 := extend 2048 (by decide) h222 step20_222
  have h224 := extend 2048 (by decide) h223 step20_223
  have h225 := extend 2048 (by decide) h224 step20_224
  have h226 := extend 2048 (by decide) h225 step20_225
  have h227 := extend 2048 (by decide) h226 step20_226
  have h228 := extend 2048 (by decide) h227 step20_227
  have h229 := extend 2048 (by decide) h228 step20_228
  have h230 := extend 2048 (by decide) h229 step20_229
  have h231 := extend 2048 (by decide) h230 step20_230
  have h232 := extend 2048 (by decide) h231 step20_231
  have h233 := extend 2048 (by decide) h232 step20_232
  have h234 := extend 2048 (by decide) h233 step20_233
  have h235 := extend 2048 (by decide) h234 step20_234
  have h236 := extend 2048 (by decide) h235 step20_235
  have h237 := extend 2048 (by decide) h236 step20_236
  have h238 := extend 2048 (by decide) h237 step20_237
  have h239 := extend 2048 (by decide) h238 step20_238
  have h240 := extend 2048 (by decide) h239 step20_239
  have h241 := extend 2048 (by decide) h240 step20_240
  have h242 := extend 2048 (by decide) h241 step20_241
  have h243 := extend 2048 (by decide) h242 step20_242
  have h244 := extend 2048 (by decide) h243 step20_243
  have h245 := extend 2048 (by decide) h244 step20_244
  have h246 := extend 2048 (by decide) h245 step20_245
  have h247 := extend 2048 (by decide) h246 step20_246
  have h248 := extend 2048 (by decide) h247 step20_247
  have h249 := extend 2048 (by decide) h248 step20_248
  have h250 := extend 2048 (by decide) h249 step20_249
  have h251 := extend 2048 (by decide) h250 step20_250
  have h252 := extend 2048 (by decide) h251 step20_251
  have h253 := extend 2048 (by decide) h252 step20_252
  have h254 := extend 2048 (by decide) h253 step20_253
  have h255 := extend 2048 (by decide) h254 step20_254
  have h256 := extend 2048 (by decide) h255 step20_255
  have h257 := extend 2048 (by decide) h256 step20_256
  have h258 := extend 2048 (by decide) h257 step20_257
  have h259 := extend 2048 (by decide) h258 step20_258
  have h260 := extend 2048 (by decide) h259 step20_259
  have h261 := extend 2048 (by decide) h260 step20_260
  have h262 := extend 2048 (by decide) h261 step20_261
  have h263 := extend 2048 (by decide) h262 step20_262
  have h264 := extend 2048 (by decide) h263 step20_263
  have h265 := extend 2048 (by decide) h264 step20_264
  have h266 := extend 2048 (by decide) h265 step20_265
  have h267 := extend 2048 (by decide) h266 step20_266
  have h268 := extend 2048 (by decide) h267 step20_267
  have h269 := extend 2048 (by decide) h268 step20_268
  have h270 := extend 2048 (by decide) h269 step20_269
  have h271 := extend 2048 (by decide) h270 step20_270
  have h272 := extend 2048 (by decide) h271 step20_271
  have h273 := extend 2048 (by decide) h272 step20_272
  have h274 := extend 2048 (by decide) h273 step20_273
  have h275 := extend 2048 (by decide) h274 step20_274
  have h276 := extend 2048 (by decide) h275 step20_275
  have h277 := extend 2048 (by decide) h276 step20_276
  have h278 := extend 2048 (by decide) h277 step20_277
  have h279 := extend 2048 (by decide) h278 step20_278
  have h280 := extend 2048 (by decide) h279 step20_279
  have h281 := extend 2048 (by decide) h280 step20_280
  have h282 := extend 2048 (by decide) h281 step20_281
  have h283 := extend 2048 (by decide) h282 step20_282
  have h284 := extend 2048 (by decide) h283 step20_283
  have h285 := extend 2048 (by decide) h284 step20_284
  have h286 := extend 2048 (by decide) h285 step20_285
  have h287 := extend 2048 (by decide) h286 step20_286
  have h288 := extend 2048 (by decide) h287 step20_287
  have h289 := extend 2048 (by decide) h288 step20_288
  have h290 := extend 2048 (by decide) h289 step20_289
  have h291 := extend 2048 (by decide) h290 step20_290
  have h292 := extend 2048 (by decide) h291 step20_291
  have h293 := extend 2048 (by decide) h292 step20_292
  have h294 := extend 2048 (by decide) h293 step20_293
  have h295 := extend 2048 (by decide) h294 step20_294
  have h296 := extend 2048 (by decide) h295 step20_295
  have h297 := extend 2048 (by decide) h296 step20_296
  have h298 := extend 2048 (by decide) h297 step20_297
  have h299 := extend 2048 (by decide) h298 step20_298
  have h300 := extend 2048 (by decide) h299 step20_299
  have h301 := extend 2048 (by decide) h300 step20_300
  have h302 := extend 2048 (by decide) h301 step20_301
  have h303 := extend 2048 (by decide) h302 step20_302
  have h304 := extend 2048 (by decide) h303 step20_303
  have h305 := extend 2048 (by decide) h304 step20_304
  have h306 := extend 2048 (by decide) h305 step20_305
  have h307 := extend 2048 (by decide) h306 step20_306
  have h308 := extend 2048 (by decide) h307 step20_307
  have h309 := extend 2048 (by decide) h308 step20_308
  have h310 := extend 2048 (by decide) h309 step20_309
  have h311 := extend 2048 (by decide) h310 step20_310
  have h312 := extend 2048 (by decide) h311 step20_311
  have h313 := extend 2048 (by decide) h312 step20_312
  have h314 := extend 2048 (by decide) h313 step20_313
  have h315 := extend 2048 (by decide) h314 step20_314
  have h316 := extend 2048 (by decide) h315 step20_315
  have h317 := extend 2048 (by decide) h316 step20_316
  have h318 := extend 2048 (by decide) h317 step20_317
  have h319 := extend 2048 (by decide) h318 step20_318
  have h320 := extend 2048 (by decide) h319 step20_319
  have h321 := extend 2048 (by decide) h320 step20_320
  have h322 := extend 2048 (by decide) h321 step20_321
  have h323 := extend 2048 (by decide) h322 step20_322
  have h324 := extend 2048 (by decide) h323 step20_323
  have h325 := extend 2048 (by decide) h324 step20_324
  have h326 := extend 2048 (by decide) h325 step20_325
  have h327 := extend 2048 (by decide) h326 step20_326
  have h328 := extend 2048 (by decide) h327 step20_327
  have h329 := extend 2048 (by decide) h328 step20_328
  have h330 := extend 2048 (by decide) h329 step20_329
  have h331 := extend 2048 (by decide) h330 step20_330
  have h332 := extend 2048 (by decide) h331 step20_331
  have h333 := extend 2048 (by decide) h332 step20_332
  have h334 := extend 2048 (by decide) h333 step20_333
  have h335 := extend 2048 (by decide) h334 step20_334
  have h336 := extend 2048 (by decide) h335 step20_335
  have h337 := extend 2048 (by decide) h336 step20_336
  have h338 := extend 2048 (by decide) h337 step20_337
  have h339 := extend 2048 (by decide) h338 step20_338
  have h340 := extend 2048 (by decide) h339 step20_339
  have h341 := extend 2048 (by decide) h340 step20_340
  have h342 := extend 2048 (by decide) h341 step20_341
  have h343 := extend 2048 (by decide) h342 step20_342
  have h344 := extend 2048 (by decide) h343 step20_343
  have h345 := extend 2048 (by decide) h344 step20_344
  have h346 := extend 2048 (by decide) h345 step20_345
  have h347 := extend 2048 (by decide) h346 step20_346
  have h348 := extend 2048 (by decide) h347 step20_347
  have h349 := extend 2048 (by decide) h348 step20_348
  have h350 := extend 2048 (by decide) h349 step20_349
  have h351 := extend 2048 (by decide) h350 step20_350
  have h352 := extend 2048 (by decide) h351 step20_351
  have h353 := extend 2048 (by decide) h352 step20_352
  have h354 := extend 2048 (by decide) h353 step20_353
  have h355 := extend 2048 (by decide) h354 step20_354
  have h356 := extend 2048 (by decide) h355 step20_355
  have h357 := extend 2048 (by decide) h356 step20_356
  have h358 := extend 2048 (by decide) h357 step20_357
  have h359 := extend 2048 (by decide) h358 step20_358
  have h360 := extend 2048 (by decide) h359 step20_359
  have h361 := extend 2048 (by decide) h360 step20_360
  have h362 := extend 2048 (by decide) h361 step20_361
  have h363 := extend 2048 (by decide) h362 step20_362
  have h364 := extend 2048 (by decide) h363 step20_363
  have h365 := extend 2048 (by decide) h364 step20_364
  have h366 := extend 2048 (by decide) h365 step20_365
  have h367 := extend 2048 (by decide) h366 step20_366
  have h368 := extend 2048 (by decide) h367 step20_367
  have h369 := extend 2048 (by decide) h368 step20_368
  have h370 := extend 2048 (by decide) h369 step20_369
  have h371 := extend 2048 (by decide) h370 step20_370
  have h372 := extend 2048 (by decide) h371 step20_371
  have h373 := extend 2048 (by decide) h372 step20_372
  have h374 := extend 2048 (by decide) h373 step20_373
  have h375 := extend 2048 (by decide) h374 step20_374
  have h376 := extend 2048 (by decide) h375 step20_375
  have h377 := extend 2048 (by decide) h376 step20_376
  have h378 := extend 2048 (by decide) h377 step20_377
  have h379 := extend 2048 (by decide) h378 step20_378
  have h380 := extend 2048 (by decide) h379 step20_379
  have h381 := extend 2048 (by decide) h380 step20_380
  have h382 := extend 2048 (by decide) h381 step20_381
  have h383 := extend 2048 (by decide) h382 step20_382
  have h384 := extend 2048 (by decide) h383 step20_383
  exact h384

end NDCSGeneral.Q3.Further
