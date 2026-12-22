import Anderson3D.AugSweepOk

/-!
# The augmented sweep, part 10: one slot of a tile, with the powers of `t`

The bounds of one record, for the slot of a first trial at a prestate which satisfies
`TilePrestateCondKI`. The constant is a power of `tileC`, which depends on the constants of the proof, the cascade cap
and the shapes only.

* `tile_record_norm`: maximum `t^(δ/5)`.
* `tile_record_sq`, `tile_record_sq_adj`: sum of squares over the pivot `t^(δ/4)`.
* `tile_record_mean`: sum of the means over the pivot, **`t^(a*)`** with `a* = aStarPar`. No power of the size of a
  cascade multiplies this term: such powers occur only with `t^(1/2 - 4a)`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

/-! ## Bookkeeping of powers -/

/-- `q ≤ c^i t^e`, `q ≥ 0`. -/
def Bd (c t q : ℝ) (i : ℕ) (e : ℝ) : Prop := 0 ≤ q ∧ q ≤ c ^ i * t ^ e

namespace Bd

variable {c t : ℝ}

lemma mul (hc : 2 ≤ c) (ht : 0 < t) {q q' : ℝ} {i i' : ℕ} {e e' : ℝ} (h : Bd c t q i e) (h' : Bd c t q' i' e') :
    Bd c t (q * q') (i + i') (e + e') := by
  have hc0 : 0 ≤ c := by linarith
  refine ⟨mul_nonneg h.1 h'.1, (mul_le_mul h.2 h'.2 h'.1 (by positivity)).trans_eq ?_⟩
  rw [pow_add, Real.rpow_add ht]; ring

lemma weaken (hc : 2 ≤ c) (ht : 0 < t) (ht1 : t ≤ 1) {q : ℝ} {i j : ℕ} {e f : ℝ} (h : Bd c t q i e) (hij : i ≤ j)
    (hef : f ≤ e) : Bd c t q j f := by
  refine ⟨h.1, h.2.trans (mul_le_mul (pow_le_pow_right₀ (by linarith) hij)
    (Real.rpow_le_rpow_of_exponent_ge ht ht1 hef) (Real.rpow_nonneg ht.le _) (by positivity))⟩

lemma add (hc : 2 ≤ c) {q q' : ℝ} {i : ℕ} {e : ℝ} (h : Bd c t q i e) (h' : Bd c t q' i e) :
    Bd c t (q + q') (i + 1) e := by
  have h0 : 0 ≤ c ^ i * t ^ e := h.1.trans h.2
  refine ⟨add_nonneg h.1 h'.1, (add_le_add h.2 h'.2).trans ?_⟩
  rw [pow_succ]
  nlinarith

lemma const {q : ℝ} (h0 : 0 ≤ q) (h : q ≤ c) : Bd c t q 1 0 := ⟨h0, by rw [pow_one, Real.rpow_zero, mul_one]; exact h⟩

lemma tpow (ht : 0 < t) (e : ℝ) : Bd c t (t ^ e) 0 e :=
  ⟨Real.rpow_nonneg ht.le _, by rw [pow_zero, one_mul]⟩

lemma sq (hc : 2 ≤ c) (ht : 0 < t) {q : ℝ} {i : ℕ} {e : ℝ} (h : Bd c t q i e) : Bd c t (q ^ 2) (i + i) (e + e) := by
  rw [pow_two]; exact mul hc ht h h

end Bd

/-! ## The constant -/

section Const

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The base constant: at least `2` and at least every constant of a slot. -/
def tileC (P : ScaleParams) (C_pre b : ℝ) (B_cap n₀ : ℕ) : ℝ :=
  2 + b + n₀ + kerK P C_pre + P.C_A + dispC P C_pre + dispK P C_pre + (5 * ((B_cap + 1) : ℝ)) ^ 3 +
    slotGammaMeanConst C_pre P.C_r P.c_A + slotGammaSecConst C_pre P.C_r P.c_A + (C_pre + 1)

end Const

section Tile

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {st0 : GlobalStageState H.L} {initSign : Torus3D H.L → Bool} {A_pass : ℝ} {k : ℕ} {hk : k < T.numSlots}
  {ω : TileOmega P H T} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {C_pre : ℝ} (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)
  (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω))
  (hsm : TileStepSmallParams P H T C_pre)
  (hden : 2 * (P.C_A ^ 2 * (kerK P C_pre ^ 2 * T.t)) ≤ 1)

/-- All sizes of a slot, in the form `c^i t^e`. -/
structure Sizes (T : TileConfig P H s l) (C_pre b : ℝ) (n₀ : ℕ) (c : ℝ) : Prop where
  c2 : 2 ≤ c
  t0 : 0 < T.t
  t1 : T.t ≤ 1
  N : Bd c T.t (((cascadeDispBall T ×ˢ cascadeDispBall T).card : ℕ) : ℝ) 2 (-(6 * Freedman.uPar))
  n : Bd c T.t ((n₀ * ballN T : ℕ) : ℝ) 2 (-(3 * Freedman.uPar))
  a : Bd c T.t (b * (kerK P C_pre * Real.sqrt T.t)) 2 (1 / 2)
  R : Bd c T.t (b ^ 4 * kerK P C_pre) 5 0
  V : Bd c T.t (b ^ 4 * (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar))) 5 (1 + Freedman.deltaPar)
  β : Bd c T.t (b ^ 3 * kerK P C_pre * T.t ^ (Freedman.deltaPar / 4)) 4 (Freedman.deltaPar / 4)
  O : Bd c T.t (b * (kerK P C_pre / Real.sqrt T.t)) 2 (-(1 / 2))
  κ₀ : Bd c T.t (P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ))) 2 (-(1 / 2))
  S : Bd c T.t (okS T C_pre) 12 0
  ϑ : Bd c T.t (2 * P.C_A ^ 2) 3 0
  E1 : Bd c T.t (P.C_A * slotGammaMeanConst C_pre P.C_r P.c_A * (C_pre + 1) * T.t ^ (1 / 2 + Freedman.aStarPar)) 3
    (1 / 2 + Freedman.aStarPar)
  E1' : Bd c T.t (P.C_A * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) 8
    (-(18 * Freedman.uPar) + (1 - 4 * Freedman.aPar))
  E2 : Bd c T.t (P.C_A ^ 2 * slotGammaSecConst C_pre P.C_r P.c_A * (C_pre + 1) * T.t ^ Freedman.aStarPar +
    pivE P C_pre * T.t) 8 Freedman.aStarPar
  E2' : Bd c T.t (2 * P.C_A ^ 2 * dispC P C_pre * dispK P C_pre * (ballN T : ℝ) ^ 6 *
    T.t ^ ((1 / 2 : ℝ) - 4 * Freedman.aPar)) 11 (-(18 * Freedman.uPar) + ((1 / 2 : ℝ) - 4 * Freedman.aPar))

include hpre in
theorem sizes {b : ℝ} (hb : 1 ≤ b) (n₀ : ℕ) : Sizes T C_pre b n₀ (tileC P C_pre b T.B_cap n₀) := by
  have ht0 := T.t_pos
  have ht1 := T.t_le_one
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCA : 0 ≤ P.C_A := P.hcA_pos.le.trans P.hcA_le
  have hdC : 0 < dispC P C_pre := dispC_pos
  have hdK : 0 < dispK P C_pre := dispK_pos hpre
  have hG1 : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := zero_le_two.trans (le_max_left _ _)
  have hG2 : 0 ≤ slotGammaSecConst C_pre P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 24).trans (le_max_left _ _)
  have hK : 1 ≤ kerK P C_pre := one_le_kerK hpre
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hBc : (0 : ℝ) ≤ (5 * ((T.B_cap + 1) : ℝ)) ^ 3 := by positivity
  set c := tileC P C_pre b T.B_cap n₀ with hc
  have hc2 : 2 ≤ c := by rw [hc]; unfold tileC; linarith
  have k2 : Bd c T.t 2 1 0 := Bd.const zero_le_two hc2
  have k1 : Bd c T.t 1 1 0 := Bd.const zero_le_one (by linarith)
  have kb : Bd c T.t b 1 0 := Bd.const (by linarith) (by rw [hc]; unfold tileC; linarith)
  have kn : Bd c T.t n₀ 1 0 := Bd.const hn0 (by rw [hc]; unfold tileC; linarith)
  have kK : Bd c T.t (kerK P C_pre) 1 0 := Bd.const (by linarith) (by rw [hc]; unfold tileC; linarith)
  have kA : Bd c T.t P.C_A 1 0 := Bd.const hCA (by rw [hc]; unfold tileC; linarith)
  have kdC : Bd c T.t (dispC P C_pre) 1 0 := Bd.const hdC.le (by rw [hc]; unfold tileC; linarith)
  have kdK : Bd c T.t (dispK P C_pre) 1 0 := Bd.const hdK.le (by rw [hc]; unfold tileC; linarith)
  have kG1 : Bd c T.t (slotGammaMeanConst C_pre P.C_r P.c_A) 1 0 := Bd.const hG1 (by rw [hc]; unfold tileC; linarith)
  have kG2 : Bd c T.t (slotGammaSecConst C_pre P.C_r P.c_A) 1 0 := Bd.const hG2 (by rw [hc]; unfold tileC; linarith)
  have kC : Bd c T.t (C_pre + 1) 1 0 := Bd.const (by linarith) (by rw [hc]; unfold tileC; linarith)
  have km : Bd c T.t (ballN T : ℝ) 1 (-(3 * Freedman.uPar)) := by
    refine ⟨Nat.cast_nonneg _, (m_ball_rpow_le T).trans ?_⟩
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (by rw [hc]; unfold tileC; linarith) (Real.rpow_nonneg ht0.le _)
  have M := fun {q q' : ℝ} {i i' : ℕ} {e e' : ℝ} (h : Bd c T.t q i e) (h' : Bd c T.t q' i' e') => Bd.mul hc2 ht0 h h'
  have W := fun {q : ℝ} {i j : ℕ} {e f : ℝ} (h : Bd c T.t q i e) (hij : i ≤ j) (hef : f ≤ e) =>
    Bd.weaken hc2 ht0 ht1 h hij hef
  have ks : Bd c T.t (Real.sqrt T.t) 0 (1 / 2) := by rw [Real.sqrt_eq_rpow]; exact Bd.tpow ht0 _
  have ks' : Bd c T.t (Real.sqrt T.t)⁻¹ 0 (-(1 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le]; exact Bd.tpow ht0 _
  have kt : Bd c T.t T.t 0 1 := by have := Bd.tpow (c := c) ht0 1; rwa [Real.rpow_one] at this
  have hb4 : Bd c T.t (b ^ 4) 4 0 := by
    have h := M (M kb kb) (M kb kb)
    rw [show b * b * (b * b) = b ^ 4 by ring] at h; exact W h le_rfl (by norm_num)
  have hb3 : Bd c T.t (b ^ 3) 3 0 := by
    have h := M (M kb kb) kb
    rw [show b * b * b = b ^ 3 by ring] at h; exact W h le_rfl (by norm_num)
  have hA2 : Bd c T.t (P.C_A ^ 2) 2 0 := W (Bd.sq hc2 ht0 kA) le_rfl (by norm_num)
  have hm6 : Bd c T.t ((ballN T : ℝ) ^ 6) 6 (-(18 * Freedman.uPar)) := by
    have h := M (M (M km km) (M km km)) (M km km)
    rw [show (ballN T : ℝ) * ballN T * (ballN T * ballN T) * (ballN T * ballN T) = (ballN T : ℝ) ^ 6 by ring] at h
    exact W h le_rfl (by linarith)
  have hu0 : 0 < Freedman.uPar := by unfold Freedman.uPar; norm_num
  have ha' : Freedman.aPar = 1 / 10000 := by unfold Freedman.aPar; norm_num
  have hu' : Freedman.uPar ≤ 1 / 10000 := by unfold Freedman.uPar; norm_num
  have hs1 : Freedman.aStarPar ≤ 1 := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have hs0 : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  refine ⟨hc2, ht0, ht1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ((cascadeDispBall T ×ˢ cascadeDispBall T).card : ℝ) ≤ (ballN T : ℝ) * ballN T := by
      rw [Finset.card_product, Nat.cast_mul]
      have h2 : ((cascadeDispBall T).card : ℝ) ≤ ballN T := by exact_mod_cast card_cascadeDispBall_le T
      exact mul_le_mul h2 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h3 := W (M km km) le_rfl (show -(6 * Freedman.uPar) ≤ _ by linarith)
    exact ⟨Nat.cast_nonneg _, h1.trans h3.2⟩
  · rw [Nat.cast_mul]; exact W (M kn km) le_rfl (by linarith)
  · exact W (M kb (M kK ks)) le_rfl (by linarith)
  · exact W (M hb4 kK) le_rfl (by linarith)
  · exact W (M hb4 (M kK (Bd.tpow ht0 _))) le_rfl (by linarith)
  · exact W (M (M hb3 kK) (Bd.tpow ht0 _)) le_rfl (by linarith)
  · rw [div_eq_mul_inv]; exact W (M kb (M kK ks')) le_rfl (by linarith)
  · exact W (M (M kA kdC) (Bd.tpow ht0 _)) le_rfl (by linarith)
  · unfold okS
    have h1 := W (M (M k2 k2) hA2) (show _ ≤ 10 by norm_num) (show (0 : ℝ) ≤ _ by norm_num)
    rw [show (2 : ℝ) * 2 = 4 by norm_num] at h1
    have h2 := Bd.add hc2 (W k1 (show _ ≤ 10 by norm_num) le_rfl) h1
    have h3 := W (M k2 (M (M (M hA2 kdK) hm6) (Bd.tpow ht0 (1 - 4 * Freedman.aPar)))) (show _ ≤ 11 by norm_num)
      (show (0 : ℝ) ≤ _ by rw [ha']; linarith)
    exact Bd.add hc2 h2 h3
  · exact W (M k2 hA2) le_rfl (by norm_num)
  · exact W (M (M (M kA kG1) kC) (Bd.tpow ht0 _)) le_rfl (by linarith)
  · exact W (M (M (M kA kdK) hm6) (Bd.tpow ht0 _)) le_rfl (by linarith)
  · unfold pivE
    have h1 := W (M (M (M hA2 kG2) kC) (Bd.tpow ht0 Freedman.aStarPar)) (show _ ≤ 7 by norm_num)
      (show Freedman.aStarPar ≤ _ by linarith)
    have h2 := M (M (M k2 (M hA2 hA2)) (M kK kK)) kt
    rw [show 2 * (P.C_A ^ 2 * P.C_A ^ 2) * (kerK P C_pre * kerK P C_pre) = 2 * P.C_A ^ 4 * kerK P C_pre ^ 2 by ring] at h2
    exact Bd.add hc2 h1 (W h2 (by norm_num) (by linarith))
  · exact W (M (M (M (M (M k2 hA2) kdC) kdK) hm6) (Bd.tpow ht0 _)) (by norm_num) (by linarith)

include hpre in
/-- Maximum: `t^(δ/5)`. -/
lemma maxBd_le {b : ℝ} (hb : 1 ≤ b) (n₀ : ℕ) :
    Bd (tileC P C_pre b T.B_cap n₀) T.t (StepData.maxBd (cascadeDispBall T ×ˢ cascadeDispBall T).card
      (b * (kerK P C_pre * Real.sqrt T.t)) (b ^ 4 * (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar)))
      (b ^ 3 * kerK P C_pre * T.t ^ (Freedman.deltaPar / 4)) (P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ)))
      (2 * P.C_A ^ 2)) 15 (Freedman.deltaPar / 5) := by
  have Z := sizes hpre hb n₀
  have M := fun {q q' : ℝ} {i i' : ℕ} {e e' : ℝ} (h : Bd (tileC P C_pre b T.B_cap n₀) T.t q i e)
    (h' : Bd (tileC P C_pre b T.B_cap n₀) T.t q' i' e') => Bd.mul Z.c2 Z.t0 h h'
  have W := fun {q : ℝ} {i j : ℕ} {e f : ℝ} (h : Bd (tileC P C_pre b T.B_cap n₀) T.t q i e) (hij : i ≤ j)
    (hef : f ≤ e) => Bd.weaken Z.c2 Z.t0 Z.t1 h hij hef
  have k2 : Bd (tileC P C_pre b T.B_cap n₀) T.t 2 1 0 := Bd.const zero_le_two Z.c2
  have hu' : Freedman.uPar ≤ 1 / 100000 := by unfold Freedman.uPar; norm_num
  have hd : Freedman.deltaPar = 1 / 100 := by unfold Freedman.deltaPar; norm_num
  unfold StepData.maxBd
  refine Bd.add Z.c2 ?_ ?_
  · exact W (M k2 (M Z.N (M Z.κ₀ (M Z.β Z.a)))) (by norm_num) (by rw [hd]; linarith)
  · have h1 := Bd.add Z.c2 (W (M Z.κ₀ Z.κ₀) le_rfl (show (-1 : ℝ) ≤ _ by norm_num))
      (W Z.ϑ (show _ ≤ 4 by norm_num) (show (-1 : ℝ) ≤ _ by norm_num))
    exact W (M Z.N (M Z.N (M h1 Z.V))) (by norm_num) (by rw [hd]; linarith)

variable {κ : ℂ →+* ℂ} (hκ : (∀ z, κ z = z) ∨ ∀ z, κ z = star z) {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ}
  (hU : Stack U b) {bit : Torus3D H.L → ι} (ix : Torus3D H.L → Fin (T.numSlots - k)) {n₀ : ℕ}
  (hbit : ∀ x, U (bit x) x ≠ 0) (hrow : ∀ i, (Finset.univ.filter fun z => U i z ≠ 0).card ≤ n₀)
  (hcol : ∀ z, (Finset.univ.filter fun i => U i z ≠ 0).card ≤ n₀)

include hκ in
omit [PassFam] in
lemma kap : (∀ z, ‖κ z‖ = ‖z‖) ∧ (∀ z, κ (κ z) = z) ∧ ∀ r : ℝ, κ (r : ℂ) = r := by
  rcases hκ with h | h
  · exact ⟨fun z => by rw [h], fun z => by rw [h, h], fun r => h _⟩
  · exact ⟨fun z => by rw [h, norm_star], fun z => by rw [h, h, star_star], fun r => by
      rw [h]; exact Complex.conj_ofReal _⟩

/-- The record of the slot with pivot `x` and outcome `q`. -/
abbrev tileRec (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι)
    (ix : Torus3D H.L → Fin (T.numSlots - k)) (x : Torus3D H.L) (q : Bool × Rest T st0 initSign A_pass k hk ω) :
    Matrix ι ι ℂ :=
  (tileData T st0 initSign A_pass k hk ω κ U bit ix).record κ (U * rawH T (slotSt T st0 initSign A_pass k ω))
    (U * rawH T (slotSt T st0 initSign A_pass k ω) * Uᵀ) x q

include hns hpre hsm hden hκ hU hbit hrow hcol

/-- **(4.4) at a tile state.** -/
theorem tile_record_norm {x : Torus3D H.L}
    (hx : x ∈ (tileData T st0 initSign A_pass k hk ω κ U bit ix).X) (q : Bool × Rest T st0 initSign A_pass k hk ω) :
    OpNormLe (tileRec κ U bit ix x q) (tileC P C_pre b T.B_cap n₀ ^ 15 * T.t ^ (Freedman.deltaPar / 5)) := by
  obtain ⟨iso, inv, real⟩ := kap hκ
  exact Traces.opNormLe_mono (StepData.record_norm (tile_caps hpre hU iso inv real)
    (tile_ok (hk := hk) hns hpre hsm hden hκ ix hbit hrow hcol) hx q) (maxBd_le hpre hU.one_le n₀).2

omit [DecidableEq ι] hns hsm hden hκ hbit hrow hcol in
/-- The constant of the square sum. -/
lemma sqBd_le : 2 * StepData.sqBd (cascadeDispBall T ×ˢ cascadeDispBall T).card (b ^ 4 * kerK P C_pre)
      (b ^ 4 * (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar))) (b ^ 3 * kerK P C_pre * T.t ^ (Freedman.deltaPar / 4))
      (P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ))) (okS T C_pre) (2 * P.C_A ^ 2) +
    2 * (StepData.maxBd (cascadeDispBall T ×ˢ cascadeDispBall T).card (b * (kerK P C_pre * Real.sqrt T.t))
      (b ^ 4 * (kerK P C_pre * T.t ^ (1 + Freedman.deltaPar))) (b ^ 3 * kerK P C_pre * T.t ^ (Freedman.deltaPar / 4))
      (P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ))) (2 * P.C_A ^ 2) ^ 2 * (n₀ * ballN T : ℕ)) ≤
    tileC P C_pre b T.B_cap n₀ ^ 50 * T.t ^ (Freedman.deltaPar / 4) := by
  have Z := sizes hpre hU.one_le n₀
  have hmax := maxBd_le hpre hU.one_le n₀
  have M := fun {q q' : ℝ} {i i' : ℕ} {e e' : ℝ} (h : Bd (tileC P C_pre b T.B_cap n₀) T.t q i e)
    (h' : Bd (tileC P C_pre b T.B_cap n₀) T.t q' i' e') => Bd.mul Z.c2 Z.t0 h h'
  have W := fun {q : ℝ} {i j : ℕ} {e f : ℝ} (h : Bd (tileC P C_pre b T.B_cap n₀) T.t q i e) (hij : i ≤ j)
    (hef : f ≤ e) => Bd.weaken Z.c2 Z.t0 Z.t1 h hij hef
  have k2 : Bd (tileC P C_pre b T.B_cap n₀) T.t 2 1 0 := Bd.const zero_le_two Z.c2
  have k8 : Bd (tileC P C_pre b T.B_cap n₀) T.t 8 3 0 := by
    have h := M (M k2 k2) k2
    rw [show (2 : ℝ) * 2 * 2 = 8 by norm_num] at h; exact W h le_rfl (by norm_num)
  have hu' : Freedman.uPar ≤ 1 / 100000 := by unfold Freedman.uPar; norm_num
  have hd : Freedman.deltaPar = 1 / 100 := by unfold Freedman.deltaPar; norm_num
  have S := fun {q : ℝ} {i : ℕ} {e : ℝ} (h : Bd (tileC P C_pre b T.B_cap n₀) T.t q i e) => Bd.sq Z.c2 Z.t0 h
  refine (Bd.add (i := 49) Z.c2 ?_ ?_).2
  · unfold StepData.sqBd
    have h1 := W (M k8 (M Z.N (M Z.N (M Z.S (M (S Z.β) Z.R))))) (show _ ≤ 47 by norm_num)
      (show Freedman.deltaPar / 4 ≤ _ by rw [hd]; linarith)
    have h2 := Bd.add Z.c2 (W (M (M k2 (S Z.κ₀)) Z.S) le_rfl (show (-1 : ℝ) ≤ _ by norm_num))
      (W (M k2 (S Z.ϑ)) (show _ ≤ 17 by norm_num) (show (-1 : ℝ) ≤ _ by norm_num))
    have h3 := W (M k2 (M Z.N (M Z.N (M Z.N (M Z.N (M h2 (M Z.V (S Z.R)))))))) (show _ ≤ 47 by norm_num)
      (show Freedman.deltaPar / 4 ≤ _ by rw [hd]; linarith)
    exact W (M k2 (Bd.add Z.c2 h1 h3)) (by norm_num) (by linarith)
  · exact W (M k2 (M (S hmax) Z.n)) (by norm_num) (by rw [hd]; linarith)

/-- **(4.9) at a tile state**: the sum over the pivot. -/
theorem tile_record_sq (f : ι → ℂ) :
    ∑ x ∈ (tileData T st0 initSign A_pass k hk ω κ U bit ix).X, ∑ q, outW T st0 initSign A_pass k hk ω q *
      vecNormSq (tileRec κ U bit ix x q *ᵥ f) ≤
      tileC P C_pre b T.B_cap n₀ ^ 50 * T.t ^ (Freedman.deltaPar / 4) * vecNormSq f := by
  obtain ⟨iso, inv, real⟩ := kap hκ
  exact (StepData.record_sq (tile_caps hpre hU iso inv real) (tile_ok (hk := hk) hns hpre hsm hden hκ ix hbit hrow hcol) f).trans
    (mul_le_mul_of_nonneg_right (sqBd_le hpre hU) (Traces.vecNormSq_nonneg _))

/-- **(4.9) for the adjoint.** -/
theorem tile_record_sq_adj (f : ι → ℂ) :
    ∑ x ∈ (tileData T st0 initSign A_pass k hk ω κ U bit ix).X, ∑ q, outW T st0 initSign A_pass k hk ω q *
      vecNormSq ((tileRec κ U bit ix x q)ᴴ *ᵥ f) ≤
      tileC P C_pre b T.B_cap n₀ ^ 50 * T.t ^ (Freedman.deltaPar / 4) * vecNormSq f := by
  obtain ⟨iso, inv, real⟩ := kap hκ
  exact (StepData.record_sq_adj (tile_caps hpre hU iso inv real) (tile_ok (hk := hk) hns hpre hsm hden hκ ix hbit hrow hcol) f).trans
    (mul_le_mul_of_nonneg_right (sqBd_le hpre hU) (Traces.vecNormSq_nonneg _))

/-- **(4.10) at a tile state**: the sum of the means over the pivot is at most `C t^(a*)`. With the weight
`1/(n-k)` of each pivot, the sum over the slots of a tile is at most `C t^(a*) ∑_k 1/(n-k)`. -/
theorem tile_record_mean :
    OpNormLe (∑ x ∈ (tileData T st0 initSign A_pass k hk ω κ U bit ix).X,
        ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) • tileRec κ U bit ix x q)
      (tileC P C_pre b T.B_cap n₀ ^ 50 * T.t ^ Freedman.aStarPar) := by
  obtain ⟨iso, inv, real⟩ := kap hκ
  have Z := sizes hpre hU.one_le n₀
  have M := fun {q q' : ℝ} {i i' : ℕ} {e e' : ℝ} (h : Bd (tileC P C_pre b T.B_cap n₀) T.t q i e)
    (h' : Bd (tileC P C_pre b T.B_cap n₀) T.t q' i' e') => Bd.mul Z.c2 Z.t0 h h'
  have W := fun {q : ℝ} {i j : ℕ} {e f : ℝ} (h : Bd (tileC P C_pre b T.B_cap n₀) T.t q i e) (hij : i ≤ j)
    (hef : f ≤ e) => Bd.weaken Z.c2 Z.t0 Z.t1 h hij hef
  have k2 : Bd (tileC P C_pre b T.B_cap n₀) T.t 2 1 0 := Bd.const zero_le_two Z.c2
  have hu' : Freedman.uPar ≤ 1 / 100000 := by unfold Freedman.uPar; norm_num
  have ha' : Freedman.aPar = 1 / 10000 := by unfold Freedman.aPar; norm_num
  have hs1 : Freedman.aStarPar ≤ 1 / 10000 := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have S := fun {q : ℝ} {i : ℕ} {e : ℝ} (h : Bd (tileC P C_pre b T.B_cap n₀) T.t q i e) => Bd.sq Z.c2 Z.t0 h
  set Q := cascadeDispBall T ×ˢ cascadeDispBall T with hQ
  set A₁ := P.C_A * slotGammaMeanConst C_pre P.C_r P.c_A * (C_pre + 1) * T.t ^ (1 / 2 + Freedman.aStarPar) with hA₁
  set B₁ := P.C_A * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar) with hB₁
  set A₂ := P.C_A ^ 2 * slotGammaSecConst C_pre P.C_r P.c_A * (C_pre + 1) * T.t ^ Freedman.aStarPar +
    pivE P C_pre * T.t with hA₂
  set B₂ := 2 * P.C_A ^ 2 * dispC P C_pre * dispK P C_pre * (ballN T : ℝ) ^ 6 *
    T.t ^ ((1 / 2 : ℝ) - 4 * Freedman.aPar) with hB₂
  have hE1 : ∑ p ∈ Q, okE1 T C_pre p ≤ A₁ + Q.card * B₁ := by
    unfold okE1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
    refine add_le_add ?_ le_rfl
    split_ifs
    · exact le_rfl
    · exact Z.E1.1
  have hE2 : ∑ p ∈ Q, ∑ r ∈ Q, okE2 T C_pre p r ≤ A₂ + Q.card * (Q.card * B₂) := by
    unfold okE2
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add ?_ le_rfl
    have h1 : ∀ p r : Torus3D H.L × Torus3D H.L, (if p = 0 ∧ r = 0 then A₂ else 0) =
        if p = 0 then (if r = 0 then A₂ else 0) else 0 := fun p r => by
      by_cases hp : p = 0 <;> by_cases hr : r = 0 <;> simp [hp, hr]
    simp_rw [← hA₂, h1]
    calc _ = ∑ p ∈ Q, if p = 0 then ∑ r ∈ Q, (if r = 0 then A₂ else 0) else 0 :=
          Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      _ ≤ _ := by
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact Z.E2.1
  have hmain := StepData.record_mean (tile_caps hpre hU iso inv real)
    (tile_ok (hk := hk) hns hpre hsm hden hκ ix hbit hrow hcol) hE1 hE2
  refine Traces.opNormLe_mono hmain ?_
  have b1 := Bd.add Z.c2 (W Z.E1 (show _ ≤ 10 by norm_num) (show 1 / 2 + Freedman.aStarPar ≤ _ by linarith))
    (W (M Z.N Z.E1') (show _ ≤ 10 by norm_num) (show 1 / 2 + Freedman.aStarPar ≤ _ by rw [ha']; linarith))
  have b2 := Bd.add Z.c2 (W Z.E2 (show _ ≤ 15 by norm_num) (show Freedman.aStarPar ≤ _ by linarith))
    (W (M Z.N (M Z.N Z.E2')) (show _ ≤ 15 by norm_num) (show Freedman.aStarPar ≤ _ by rw [ha']; linarith))
  have c1 := W (M (M Z.O b1) Z.R) (show _ ≤ 30 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
  have c2 := W (M Z.N (M Z.S (M (M k2 Z.n) (M Z.a Z.R)))) (show _ ≤ 30 by norm_num)
    (show Freedman.aStarPar ≤ _ by linarith)
  have c3 := W (M b2 (S Z.R)) (show _ ≤ 47 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
  have c4 := W (M Z.N (M Z.N (M (Bd.add Z.c2 Z.S (W Z.ϑ (by norm_num) le_rfl)) (M (M k2 Z.n) (M (S Z.a) Z.R)))))
    (show _ ≤ 47 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
  have c5 := W (M k2 (Bd.add Z.c2 c1 c2)) (show _ ≤ 48 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
  exact (W (Bd.add Z.c2 c5 (Bd.add Z.c2 c3 c4)) (show _ ≤ 50 by norm_num) le_rfl).2

end Tile

end

end Anderson3D.AugSweep
