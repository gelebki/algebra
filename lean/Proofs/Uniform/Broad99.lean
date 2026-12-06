import Proofs.Uniform.Cert.Slices0
import Proofs.Uniform.Cert.Slices1
import Proofs.Uniform.Cert.Slices2
import Proofs.Uniform.Cert.Slices3
import Proofs.Uniform.Cert.Slices4
import Proofs.Uniform.Cert.Slices5
import Proofs.Uniform.Cert.Slices6

/-!
# Broad band: at least 99% of `[50g³, 400g³)` for every dyadic `g ≥ 2^19`

350 disjoint slices `[a·g³, (a+1)·g³)`, `a = 50..399`, each certified at 99% by `slice99` (prime pool + second moment).
-/

namespace Tetrahedral
open Simplex Finset

lemma band_split (G : ℕ) (hG : 1 ≤ G) (m : ℕ) :
    ((Ico (50 * G) ((50 + m) * G)).filter (fun n => SumOfAtMost 3 7 n)).card =
      ∑ a ∈ range m, ((Icc ((50 + a) * G) ((50 + a + 1) * G - 1)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  induction m with
  | zero => rw [Nat.add_zero, Finset.Ico_self]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : 50 * G ≤ (50 + m) * G := Nat.mul_le_mul_right _ (by omega)
    have h2 : (50 + m) * G ≤ (50 + (m + 1)) * G := Nat.mul_le_mul_right _ (by omega)
    rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
    have hIcc : Icc ((50 + m) * G) ((50 + m + 1) * G - 1) = Ico ((50 + m) * G) ((50 + (m + 1)) * G) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]
      have : (50 + m + 1) * G = (50 + (m + 1)) * G := by ring
      have : (50 + m) * G + G = (50 + m + 1) * G := by ring
      omega
    rw [hIcc]

lemma slices_all (k : ℕ) (hk : 19 ≤ k) : ∀ a < 350, 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc ((50 + a) * (2 ^ k) ^ 3) ((50 + a + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  intro a ha
  interval_cases a
  · exact slice_50 k hk
  · exact slice_51 k hk
  · exact slice_52 k hk
  · exact slice_53 k hk
  · exact slice_54 k hk
  · exact slice_55 k hk
  · exact slice_56 k hk
  · exact slice_57 k hk
  · exact slice_58 k hk
  · exact slice_59 k hk
  · exact slice_60 k hk
  · exact slice_61 k hk
  · exact slice_62 k hk
  · exact slice_63 k hk
  · exact slice_64 k hk
  · exact slice_65 k hk
  · exact slice_66 k hk
  · exact slice_67 k hk
  · exact slice_68 k hk
  · exact slice_69 k hk
  · exact slice_70 k hk
  · exact slice_71 k hk
  · exact slice_72 k hk
  · exact slice_73 k hk
  · exact slice_74 k hk
  · exact slice_75 k hk
  · exact slice_76 k hk
  · exact slice_77 k hk
  · exact slice_78 k hk
  · exact slice_79 k hk
  · exact slice_80 k hk
  · exact slice_81 k hk
  · exact slice_82 k hk
  · exact slice_83 k hk
  · exact slice_84 k hk
  · exact slice_85 k hk
  · exact slice_86 k hk
  · exact slice_87 k hk
  · exact slice_88 k hk
  · exact slice_89 k hk
  · exact slice_90 k hk
  · exact slice_91 k hk
  · exact slice_92 k hk
  · exact slice_93 k hk
  · exact slice_94 k hk
  · exact slice_95 k hk
  · exact slice_96 k hk
  · exact slice_97 k hk
  · exact slice_98 k hk
  · exact slice_99 k hk
  · exact slice_100 k hk
  · exact slice_101 k hk
  · exact slice_102 k hk
  · exact slice_103 k hk
  · exact slice_104 k hk
  · exact slice_105 k hk
  · exact slice_106 k hk
  · exact slice_107 k hk
  · exact slice_108 k hk
  · exact slice_109 k hk
  · exact slice_110 k hk
  · exact slice_111 k hk
  · exact slice_112 k hk
  · exact slice_113 k hk
  · exact slice_114 k hk
  · exact slice_115 k hk
  · exact slice_116 k hk
  · exact slice_117 k hk
  · exact slice_118 k hk
  · exact slice_119 k hk
  · exact slice_120 k hk
  · exact slice_121 k hk
  · exact slice_122 k hk
  · exact slice_123 k hk
  · exact slice_124 k hk
  · exact slice_125 k hk
  · exact slice_126 k hk
  · exact slice_127 k hk
  · exact slice_128 k hk
  · exact slice_129 k hk
  · exact slice_130 k hk
  · exact slice_131 k hk
  · exact slice_132 k hk
  · exact slice_133 k hk
  · exact slice_134 k hk
  · exact slice_135 k hk
  · exact slice_136 k hk
  · exact slice_137 k hk
  · exact slice_138 k hk
  · exact slice_139 k hk
  · exact slice_140 k hk
  · exact slice_141 k hk
  · exact slice_142 k hk
  · exact slice_143 k hk
  · exact slice_144 k hk
  · exact slice_145 k hk
  · exact slice_146 k hk
  · exact slice_147 k hk
  · exact slice_148 k hk
  · exact slice_149 k hk
  · exact slice_150 k hk
  · exact slice_151 k hk
  · exact slice_152 k hk
  · exact slice_153 k hk
  · exact slice_154 k hk
  · exact slice_155 k hk
  · exact slice_156 k hk
  · exact slice_157 k hk
  · exact slice_158 k hk
  · exact slice_159 k hk
  · exact slice_160 k hk
  · exact slice_161 k hk
  · exact slice_162 k hk
  · exact slice_163 k hk
  · exact slice_164 k hk
  · exact slice_165 k hk
  · exact slice_166 k hk
  · exact slice_167 k hk
  · exact slice_168 k hk
  · exact slice_169 k hk
  · exact slice_170 k hk
  · exact slice_171 k hk
  · exact slice_172 k hk
  · exact slice_173 k hk
  · exact slice_174 k hk
  · exact slice_175 k hk
  · exact slice_176 k hk
  · exact slice_177 k hk
  · exact slice_178 k hk
  · exact slice_179 k hk
  · exact slice_180 k hk
  · exact slice_181 k hk
  · exact slice_182 k hk
  · exact slice_183 k hk
  · exact slice_184 k hk
  · exact slice_185 k hk
  · exact slice_186 k hk
  · exact slice_187 k hk
  · exact slice_188 k hk
  · exact slice_189 k hk
  · exact slice_190 k hk
  · exact slice_191 k hk
  · exact slice_192 k hk
  · exact slice_193 k hk
  · exact slice_194 k hk
  · exact slice_195 k hk
  · exact slice_196 k hk
  · exact slice_197 k hk
  · exact slice_198 k hk
  · exact slice_199 k hk
  · exact slice_200 k hk
  · exact slice_201 k hk
  · exact slice_202 k hk
  · exact slice_203 k hk
  · exact slice_204 k hk
  · exact slice_205 k hk
  · exact slice_206 k hk
  · exact slice_207 k hk
  · exact slice_208 k hk
  · exact slice_209 k hk
  · exact slice_210 k hk
  · exact slice_211 k hk
  · exact slice_212 k hk
  · exact slice_213 k hk
  · exact slice_214 k hk
  · exact slice_215 k hk
  · exact slice_216 k hk
  · exact slice_217 k hk
  · exact slice_218 k hk
  · exact slice_219 k hk
  · exact slice_220 k hk
  · exact slice_221 k hk
  · exact slice_222 k hk
  · exact slice_223 k hk
  · exact slice_224 k hk
  · exact slice_225 k hk
  · exact slice_226 k hk
  · exact slice_227 k hk
  · exact slice_228 k hk
  · exact slice_229 k hk
  · exact slice_230 k hk
  · exact slice_231 k hk
  · exact slice_232 k hk
  · exact slice_233 k hk
  · exact slice_234 k hk
  · exact slice_235 k hk
  · exact slice_236 k hk
  · exact slice_237 k hk
  · exact slice_238 k hk
  · exact slice_239 k hk
  · exact slice_240 k hk
  · exact slice_241 k hk
  · exact slice_242 k hk
  · exact slice_243 k hk
  · exact slice_244 k hk
  · exact slice_245 k hk
  · exact slice_246 k hk
  · exact slice_247 k hk
  · exact slice_248 k hk
  · exact slice_249 k hk
  · exact slice_250 k hk
  · exact slice_251 k hk
  · exact slice_252 k hk
  · exact slice_253 k hk
  · exact slice_254 k hk
  · exact slice_255 k hk
  · exact slice_256 k hk
  · exact slice_257 k hk
  · exact slice_258 k hk
  · exact slice_259 k hk
  · exact slice_260 k hk
  · exact slice_261 k hk
  · exact slice_262 k hk
  · exact slice_263 k hk
  · exact slice_264 k hk
  · exact slice_265 k hk
  · exact slice_266 k hk
  · exact slice_267 k hk
  · exact slice_268 k hk
  · exact slice_269 k hk
  · exact slice_270 k hk
  · exact slice_271 k hk
  · exact slice_272 k hk
  · exact slice_273 k hk
  · exact slice_274 k hk
  · exact slice_275 k hk
  · exact slice_276 k hk
  · exact slice_277 k hk
  · exact slice_278 k hk
  · exact slice_279 k hk
  · exact slice_280 k hk
  · exact slice_281 k hk
  · exact slice_282 k hk
  · exact slice_283 k hk
  · exact slice_284 k hk
  · exact slice_285 k hk
  · exact slice_286 k hk
  · exact slice_287 k hk
  · exact slice_288 k hk
  · exact slice_289 k hk
  · exact slice_290 k hk
  · exact slice_291 k hk
  · exact slice_292 k hk
  · exact slice_293 k hk
  · exact slice_294 k hk
  · exact slice_295 k hk
  · exact slice_296 k hk
  · exact slice_297 k hk
  · exact slice_298 k hk
  · exact slice_299 k hk
  · exact slice_300 k hk
  · exact slice_301 k hk
  · exact slice_302 k hk
  · exact slice_303 k hk
  · exact slice_304 k hk
  · exact slice_305 k hk
  · exact slice_306 k hk
  · exact slice_307 k hk
  · exact slice_308 k hk
  · exact slice_309 k hk
  · exact slice_310 k hk
  · exact slice_311 k hk
  · exact slice_312 k hk
  · exact slice_313 k hk
  · exact slice_314 k hk
  · exact slice_315 k hk
  · exact slice_316 k hk
  · exact slice_317 k hk
  · exact slice_318 k hk
  · exact slice_319 k hk
  · exact slice_320 k hk
  · exact slice_321 k hk
  · exact slice_322 k hk
  · exact slice_323 k hk
  · exact slice_324 k hk
  · exact slice_325 k hk
  · exact slice_326 k hk
  · exact slice_327 k hk
  · exact slice_328 k hk
  · exact slice_329 k hk
  · exact slice_330 k hk
  · exact slice_331 k hk
  · exact slice_332 k hk
  · exact slice_333 k hk
  · exact slice_334 k hk
  · exact slice_335 k hk
  · exact slice_336 k hk
  · exact slice_337 k hk
  · exact slice_338 k hk
  · exact slice_339 k hk
  · exact slice_340 k hk
  · exact slice_341 k hk
  · exact slice_342 k hk
  · exact slice_343 k hk
  · exact slice_344 k hk
  · exact slice_345 k hk
  · exact slice_346 k hk
  · exact slice_347 k hk
  · exact slice_348 k hk
  · exact slice_349 k hk
  · exact slice_350 k hk
  · exact slice_351 k hk
  · exact slice_352 k hk
  · exact slice_353 k hk
  · exact slice_354 k hk
  · exact slice_355 k hk
  · exact slice_356 k hk
  · exact slice_357 k hk
  · exact slice_358 k hk
  · exact slice_359 k hk
  · exact slice_360 k hk
  · exact slice_361 k hk
  · exact slice_362 k hk
  · exact slice_363 k hk
  · exact slice_364 k hk
  · exact slice_365 k hk
  · exact slice_366 k hk
  · exact slice_367 k hk
  · exact slice_368 k hk
  · exact slice_369 k hk
  · exact slice_370 k hk
  · exact slice_371 k hk
  · exact slice_372 k hk
  · exact slice_373 k hk
  · exact slice_374 k hk
  · exact slice_375 k hk
  · exact slice_376 k hk
  · exact slice_377 k hk
  · exact slice_378 k hk
  · exact slice_379 k hk
  · exact slice_380 k hk
  · exact slice_381 k hk
  · exact slice_382 k hk
  · exact slice_383 k hk
  · exact slice_384 k hk
  · exact slice_385 k hk
  · exact slice_386 k hk
  · exact slice_387 k hk
  · exact slice_388 k hk
  · exact slice_389 k hk
  · exact slice_390 k hk
  · exact slice_391 k hk
  · exact slice_392 k hk
  · exact slice_393 k hk
  · exact slice_394 k hk
  · exact slice_395 k hk
  · exact slice_396 k hk
  · exact slice_397 k hk
  · exact slice_398 k hk
  · exact slice_399 k hk

/-- **Broad-band theorem.** For every dyadic `g = 2^k ≥ 2^19`, at least 99% of the integers in `[50g³, 400g³)` are
sums of at most seven tetrahedral numbers. -/
theorem broad99 (k : ℕ) (hk : 19 ≤ k) :
    99 * (350 * (2 ^ k) ^ 3) ≤ 100 * ((Ico (50 * (2 ^ k) ^ 3) (400 * (2 ^ k) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  have hG : 1 ≤ (2 ^ k) ^ 3 := Nat.one_le_pow _ _ (by positivity)
  have h := band_split ((2 ^ k) ^ 3) hG 350
  rw [show (50 + 350) * (2 ^ k) ^ 3 = 400 * (2 ^ k) ^ 3 by ring] at h
  rw [h, Finset.mul_sum]
  calc 99 * (350 * (2 ^ k) ^ 3) = ∑ _a ∈ range 350, 99 * (2 ^ k) ^ 3 := by rw [Finset.sum_const, Finset.card_range]; ring
    _ ≤ _ := Finset.sum_le_sum (fun a ha => slices_all k hk a (Finset.mem_range.mp ha))

end Tetrahedral

#print axioms Tetrahedral.broad99
