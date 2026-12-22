import Anderson3D.MsdTileRun
import Anderson3D.AugSweepLink

/-!
# The size of the drift of a slot

Moment proof, step 9: the constants of the slot are small powers of the clock.

* `Big P C_pre B_cap X`: `X` is at least every constant of a tile.
* **`drift_num`**: `0 ≤ driftT ≤ X ^ 100 * t ^ (s / 100)`, if the constants `C`, `K₀`, `K₂`, `κP` of the weight are at most `X`.
* **`tileSm`**: the conditions `TileSm`, if `X ^ 12 * t ^ (s / 100) ≤ 1`.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open scoped BigOperators

noncomputable section

set_option linter.unusedSectionVars false

lemma kerK_ge (P : ScaleParams) {C_pre : ℝ} (hC : 1 ≤ C_pre) : 1 ≤ kerK P C_pre := by
  have hcA := P.hcA_pos
  have hcr := P.hcr_pos
  have hCr : 0 < P.C_r := hcr.trans_le P.hcr_le
  have hCA : 0 < P.C_A := hcA.trans_le P.hcA_le
  have hC0 : 0 < C_pre := by linarith
  have h1 : 0 ≤ (C_pre + P.C_r) / P.c_A + 2 * (physColConst C_pre P.c_r P.C_r P.c_A P.C_A ^ 2 + P.C_r ^ 2) / P.c_A ^ 2 +
      (C_pre + (C_pre + P.C_r) ^ 4) / P.c_A ^ 4 + (physOpConst C_pre P.c_r P.C_r P.C_A + P.C_r) / P.c_A := by
    unfold physOpConst; positivity
  unfold kerK; linarith

lemma dispK_ge (P : ScaleParams) {C_pre : ℝ} (hC : 1 ≤ C_pre) : 0 < dispK P C_pre := by
  have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  have hC0 : 0 < C_pre := by linarith
  have h1 : 0 < dispC P C_pre := dispC_pos
  unfold dispK; positivity

/-- `X` is at least every constant of a tile. -/
structure Big (P : ScaleParams) (C_pre : ℝ) (B_cap : ℕ) (X : ℝ) : Prop where
  C1 : 1 ≤ C_pre
  two : 2 ≤ X
  kK : kerK P C_pre ≤ X
  kA : P.C_A ≤ X
  kdC : dispC P C_pre ≤ X
  kdK : dispK P C_pre ≤ X
  kB : (5 * ((B_cap + 1) : ℝ)) ^ 3 ≤ X
  kG1 : slotGammaMeanConst C_pre P.C_r P.c_A ≤ X
  kG2 : slotGammaSecConst C_pre P.C_r P.c_A ≤ X
  kC : C_pre + 1 ≤ X
  kpv : pvK P ≤ X
  kg : gainK P C_pre B_cap ≤ X

lemma sum_zero_le {V : Type*} [DecidableEq V] (Q : Finset V) (o : V) {a b : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ Q, ((if p = o then a else 0) + b) ≤ a + Q.card * b := by
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
  gcongr
  split_ifs
  · exact le_rfl
  · exact ha

lemma sum_zero2_le {V : Type*} [DecidableEq V] (Q : Finset V) (o : V) {a b : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ Q, ∑ r ∈ Q, ((if p = o ∧ r = o then a else 0) + b) ≤ a + Q.card * (Q.card * b) := by
  have h1 : ∀ p ∈ Q, ∑ r ∈ Q, ((if p = o ∧ r = o then a else 0) + b) ≤ (if p = o then a else 0) + Q.card * b := by
    intro p _
    by_cases hp : p = o
    · simp only [hp, true_and, ite_true]
      exact sum_zero_le Q o ha
    · simp only [hp, false_and, ite_false, zero_add]
      rw [sum_const, nsmul_eq_mul]
  exact (sum_le_sum h1).trans (sum_zero_le Q o ha)

namespace Bdt

lemma sqrt {c t q : ℝ} (hc : 0 ≤ c) (ht : 0 < t) {i : ℕ} {e : ℝ} (h : Bd c t q (i + i) (e + e)) : Bd c t (Real.sqrt q) i e := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨mul_nonneg (pow_nonneg hc _) (Real.rpow_nonneg ht.le _), h.2.trans_eq ?_⟩⟩
  rw [pow_add, Real.rpow_add ht]; ring

lemma mono {c t q q' : ℝ} {i : ℕ} {e : ℝ} (h0 : 0 ≤ q) (h : q ≤ q') (h' : Bd c t q' i e) : Bd c t q i e := ⟨h0, h.trans h'.2⟩

end Bdt

section Num

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {C_pre X : ℝ} {B_cap : ℕ} (hX : Big P C_pre B_cap X)
include hX

lemma eps_bd (T : TileConfig P H s l) :
    Bd X T.t (gainK P C_pre B_cap * T.t ^ (Freedman.betaPar * Freedman.uPar)) 1 (Freedman.betaPar * Freedman.uPar) := by
  have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  have hCA : 0 < P.C_A := hcA.trans_le P.hcA_le
  have h1 := stepGainConst_pos B_cap hX.C1 hCr hcA
  have h2 : 0 ≤ slotGammaMaxConst P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have h3 : 0 ≤ gainK P C_pre B_cap := by unfold gainK; positivity
  refine ⟨mul_nonneg h3 (Real.rpow_nonneg T.t_pos.le _), ?_⟩
  rw [pow_one]; exact mul_le_mul_of_nonneg_right hX.kg (Real.rpow_nonneg T.t_pos.le _)

lemma del_bd (T : TileConfig P H s l) : Bd X T.t (pivD P C_pre * T.t ^ Freedman.aPar) 8 Freedman.aPar := by
  have hcA := P.hcA_pos
  have hCA : 0 < P.C_A := hcA.trans_le P.hcA_le
  have ht0 := T.t_pos
  have h2 : 0 ≤ slotGammaMaxConst P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hpv0 : 0 ≤ pvK P := by unfold pvK; positivity
  have hK := kerK_ge P hX.C1
  have M := fun {q q' : ℝ} {i i' : ℕ} {e e' : ℝ} (h : Bd X T.t q i e) (h' : Bd X T.t q' i' e') => Bd.mul hX.two ht0 h h'
  have W := fun {q : ℝ} {i j : ℕ} {e f : ℝ} (h : Bd X T.t q i e) (hij : i ≤ j) (hef : f ≤ e) =>
    Bd.weaken hX.two ht0 T.t_le_one h hij hef
  have k2 : Bd X T.t 2 1 0 := Bd.const zero_le_two hX.two
  have kK : Bd X T.t (kerK P C_pre) 1 0 := Bd.const (by linarith) hX.kK
  have kA : Bd X T.t P.C_A 1 0 := Bd.const hCA.le hX.kA
  have kp : Bd X T.t (pvK P) 1 0 := Bd.const hpv0 hX.kpv
  have h : Bd X T.t (pivD P C_pre) 8 0 := by
    unfold pivD
    refine W (Bd.add hX.two (i := 6) (e := 0) (Bd.add hX.two (i := 5) (e := 0) (W (M k2 (M kp kK)) (by norm_num) (by norm_num))
      (W (Bd.sq hX.two ht0 (M kp kK)) (by norm_num) (by norm_num)))
      (W (M (M k2 (Bd.sq hX.two ht0 kA)) (Bd.sq hX.two ht0 kK)) (by norm_num) (by norm_num))) (by norm_num) le_rfl
  exact W (M h (Bd.tpow ht0 _)) le_rfl (by linarith)

variable {T : TileConfig P H s l} (hcap : T.B_cap ≤ B_cap)
include hcap

/-- **The drift of a slot is a small power of the clock.** -/
theorem drift_num {η lo up bm C K₀ K₂ : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ X) (hK₀0 : 0 ≤ K₀) (hK₀ : K₀ ≤ X) (hK₂0 : 0 ≤ K₂) (hK₂ : K₂ ≤ X)
    (hκ0 : 0 ≤ (tileC T C_pre B_cap η lo up bm).κP) (hκ : (tileC T C_pre B_cap η lo up bm).κP ≤ X) :
    Bd X T.t (driftT T C_pre B_cap η lo up bm C K₀ K₂) 100 Freedman.aStarPar := by
  have ht0 := T.t_pos
  have ht1 := T.t_le_one
  have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  have hCA : 0 < P.C_A := hcA.trans_le P.hcA_le
  have hX2 := hX.two
  have hC1 := hX.C1
  have hCp0 : 0 < C_pre := by linarith
  have hdC : 0 < dispC P C_pre := dispC_pos
  have hdK : 0 < dispK P C_pre := dispK_ge P hX.C1
  have hG1 : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := zero_le_two.trans (le_max_left _ _)
  have hG2 : 0 ≤ slotGammaSecConst C_pre P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 24).trans (le_max_left _ _)
  have hK := kerK_ge P hX.C1
  -- the exponents
  have ha' : Freedman.aPar = 1 / 10000 := by unfold Freedman.aPar; norm_num
  have hu0 : 0 < Freedman.uPar := by unfold Freedman.uPar; norm_num
  have hu' : Freedman.uPar ≤ 1 / 100000 := by unfold Freedman.uPar; norm_num
  have hd : Freedman.deltaPar = 1 / 100 := by unfold Freedman.deltaPar; norm_num
  have hs0 : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have hs1 : Freedman.aStarPar ≤ 1 / 10000 := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have hsb : Freedman.aStarPar ≤ Freedman.betaPar * Freedman.uPar := by
    unfold Freedman.aStarPar Freedman.sPar Freedman.betaPar Freedman.uPar; norm_num
  have M := fun {q q' : ℝ} {i i' : ℕ} {e e' : ℝ} (h : Bd X T.t q i e) (h' : Bd X T.t q' i' e') => Bd.mul hX2 ht0 h h'
  have W := fun {q : ℝ} {i j : ℕ} {e f : ℝ} (h : Bd X T.t q i e) (hij : i ≤ j) (hef : f ≤ e) =>
    Bd.weaken hX2 ht0 ht1 h hij hef
  have A := fun {q q' : ℝ} {i : ℕ} {e : ℝ} (h : Bd X T.t q i e) (h' : Bd X T.t q' i e) => Bd.add hX2 h h'
  -- the constants
  have k2 : Bd X T.t 2 1 0 := Bd.const zero_le_two hX2
  have k4 : Bd X T.t 4 2 0 := by have h := W (M k2 k2) le_rfl (show (0 : ℝ) ≤ _ by norm_num); norm_num at h; exact h
  have k16 : Bd X T.t 16 4 0 := by have h := W (M k4 k4) le_rfl (show (0 : ℝ) ≤ _ by norm_num); norm_num at h; exact h
  have k3 : Bd X T.t 3 2 0 := Bdt.mono (by norm_num) (by norm_num) k4
  have k6 : Bd X T.t 6 4 0 := Bdt.mono (by norm_num) (by norm_num) k16
  have k7 : Bd X T.t 7 4 0 := Bdt.mono (by norm_num) (by norm_num) k16
  have k10 : Bd X T.t 10 4 0 := Bdt.mono (by norm_num) (by norm_num) k16
  have kK : Bd X T.t (kerK P C_pre) 1 0 := Bd.const (by linarith) hX.kK
  have kA : Bd X T.t P.C_A 1 0 := Bd.const hCA.le hX.kA
  have kdC : Bd X T.t (dispC P C_pre) 1 0 := Bd.const hdC.le hX.kdC
  have kdK : Bd X T.t (dispK P C_pre) 1 0 := Bd.const hdK.le hX.kdK
  have kG1 : Bd X T.t (slotGammaMeanConst C_pre P.C_r P.c_A) 1 0 := Bd.const hG1 hX.kG1
  have kG2 : Bd X T.t (slotGammaSecConst C_pre P.C_r P.c_A) 1 0 := Bd.const hG2 hX.kG2
  have kCp : Bd X T.t (C_pre + 1) 1 0 := Bd.const (by linarith) hX.kC
  have kC : Bd X T.t C 1 0 := Bd.const hC0 hC
  have kK₀ : Bd X T.t K₀ 1 0 := Bd.const hK₀0 hK₀
  have kK₂ : Bd X T.t K₂ 1 0 := Bd.const hK₂0 hK₂
  have kκ := Bd.const (t := T.t) hκ0 hκ
  have kA2 : Bd X T.t (P.C_A ^ 2) 2 0 := W (Bd.sq hX2 ht0 kA) le_rfl (by norm_num)
  have kC2 : Bd X T.t (C ^ 2) 2 0 := W (Bd.sq hX2 ht0 kC) le_rfl (by norm_num)
  have kC4 : Bd X T.t (C ^ 4) 4 0 := by
    have h := W (Bd.sq hX2 ht0 kC2) le_rfl (show (0 : ℝ) ≤ _ by norm_num); rw [← pow_mul] at h; exact h
  have kC8 : Bd X T.t (C ^ 8) 8 0 := by
    have h := W (Bd.sq hX2 ht0 kC4) le_rfl (show (0 : ℝ) ≤ _ by norm_num); rw [← pow_mul] at h; exact h
  have km : Bd X T.t (ballN T : ℝ) 1 (-(3 * Freedman.uPar)) := by
    refine ⟨Nat.cast_nonneg _, (m_ball_rpow_le T).trans ?_⟩
    rw [pow_one]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hX.kB) (Real.rpow_nonneg ht0.le _)
    have : (T.B_cap : ℝ) ≤ B_cap := by exact_mod_cast hcap
    gcongr
  have hm6 : Bd X T.t ((ballN T : ℝ) ^ 6) 6 (-(18 * Freedman.uPar)) := by
    have h := M (M (M km km) (M km km)) (M km km)
    rw [show (ballN T : ℝ) * ballN T * (ballN T * ballN T) * (ballN T * ballN T) = (ballN T : ℝ) ^ 6 by ring] at h
    exact W h le_rfl (by linarith)
  have kG : Bd X T.t ((cascadeDispBall T).card : ℝ) 1 (-(3 * Freedman.uPar)) :=
    Bdt.mono (Nat.cast_nonneg _) (by exact_mod_cast card_cascadeDispBall_le T) km
  have kN : Bd X T.t (((cascadeDispBall T ×ˢ cascadeDispBall T).card : ℕ) : ℝ) 2 (-(6 * Freedman.uPar)) := by
    rw [card_product, Nat.cast_mul]; exact W (M kG kG) le_rfl (by linarith)
  have ks : Bd X T.t (Real.sqrt T.t) 0 (1 / 2) := by rw [Real.sqrt_eq_rpow]; exact Bd.tpow ht0 _
  have ks' : Bd X T.t (Real.sqrt T.t)⁻¹ 0 (-(1 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le]; exact Bd.tpow ht0 _
  have kt : Bd X T.t T.t 0 1 := by have := Bd.tpow (c := X) ht0 1; rwa [Real.rpow_one] at this
  -- the numbers of the slot
  have ka : Bd X T.t (kerK P C_pre * Real.sqrt T.t) 1 (1 / 2) := W (M kK ks) le_rfl (by linarith)
  have kO : Bd X T.t (kerK P C_pre / Real.sqrt T.t) 1 (-(1 / 2)) := by
    rw [div_eq_mul_inv]; exact W (M kK ks') le_rfl (by linarith)
  have kR : Bd X T.t (Real.sqrt (kerK P C_pre)) 1 0 := Bdt.sqrt (by linarith) ht0 (W kK (by norm_num) (by norm_num))
  have kε := eps_bd hX T
  have kδ := del_bd hX T
  have krem : Bd X T.t (remP T) 1 (1 - 2 * Freedman.aPar) := by
    unfold remP; exact W (M k2 (Bd.tpow ht0 _)) le_rfl (by linarith)
  have kcmx : Bd X T.t (cmx T C_pre) 2 (-(1 / 2)) := by
    unfold cmx; exact W (M (M kA kdC) (Bd.tpow ht0 _)) le_rfl (by linarith)
  -- a rest of a second moment
  have kr0 : Bd X T.t (P.C_A ^ 2 * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) 9 (9 / 10) :=
    W (M (M (M kA2 kdK) hm6) (Bd.tpow ht0 _)) le_rfl (by rw [ha']; linarith)
  have kL : Bd X T.t (tileL T C_pre) 6 (4 / 10) := by
    unfold tileL
    exact W (M k2 (Bdt.sqrt (i := 5) (e := 9 / 20) (by linarith) ht0 (W kr0 (by norm_num) (by norm_num)))) le_rfl (by norm_num)
  have kg : Bd X T.t (tileG T C_pre) 7 0 := by
    unfold tileG
    exact W (M k2 (Bdt.sqrt (i := 6) (e := 0) (by linarith) ht0 (W (A (i := 10) (e := 0) (W (M k4 kA2) (by norm_num) (by norm_num))
      (W (M k2 kr0) (by norm_num) (by norm_num))) (by norm_num) (by norm_num)))) (by norm_num) (by norm_num)
  have kβ : Bd X T.t (tileC T C_pre B_cap η lo up bm).β 1 (1 / 400) := by
    unfold SlotC.β tileC
    dsimp only
    refine Bdt.sqrt (by linarith) ht0 (Bdt.sqrt (i := 2) (by linarith) ht0
      (W (M (M kK (Bd.tpow ht0 _)) (M (Bd.sq hX2 ht0 kO) kK)) (by norm_num) ?_))
    rw [hd]; norm_num
  -- the class of the products
  have kY : Bd X T.t (twoC C K₀ K₂) 8 0 := by
    unfold twoC
    exact W (M (M (M k2 kC) kK₀) (A (i := 4) (e := 0) (W kK₂ (by norm_num) le_rfl) (W (M (M (M k2 kC) kK₂) kK₂) le_rfl (by norm_num))))
      le_rfl (by norm_num)
  have kYY : Bd X T.t (twoC C K₀ K₂ * twoC C K₀ K₂) 16 0 := W (M kY kY) le_rfl (by norm_num)
  -- the first-order part
  have f1 : Bd X T.t (∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, kerK P C_pre / Real.sqrt T.t * okE1 T C_pre p) 12
      Freedman.aStarPar := by
    have kE1 : Bd X T.t (P.C_A * slotGammaMeanConst C_pre P.C_r P.c_A * (C_pre + 1) * T.t ^ (1 / 2 + Freedman.aStarPar)) 3
        (1 / 2 + Freedman.aStarPar) := W (M (M (M kA kG1) kCp) (Bd.tpow ht0 _)) le_rfl (by linarith)
    have kE1' : Bd X T.t (P.C_A * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) 8 (9 / 10) :=
      W (M (M (M kA kdK) hm6) (Bd.tpow ht0 _)) le_rfl (by rw [ha']; linarith)
    have h0 : ∀ p, 0 ≤ okE1 T C_pre p := fun p => by
      unfold okE1; refine add_nonneg ?_ kE1'.1; split_ifs; exacts [kE1.1, le_rfl]
    have h1 : ∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, okE1 T C_pre p ≤ _ :=
      sum_zero_le _ (0 : Torus3D H.L × Torus3D H.L) kE1.1
    rw [← mul_sum]
    refine W (M kO (Bdt.mono (sum_nonneg fun p _ => h0 p) h1 (A (i := 10) (e := 1 / 2 + Freedman.aStarPar)
      (W kE1 (by norm_num) le_rfl) (W (M kN kE1') le_rfl (by linarith))))) le_rfl (by linarith)
  have f2 : Bd X T.t (∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, ∑ r ∈ cascadeDispBall T ×ˢ cascadeDispBall T, okE2 T C_pre p r)
      16 Freedman.aStarPar := by
    have kE2 : Bd X T.t (P.C_A ^ 2 * slotGammaSecConst C_pre P.C_r P.c_A * (C_pre + 1) * T.t ^ Freedman.aStarPar +
        pivE P C_pre * T.t) 8 Freedman.aStarPar := by
      unfold pivE
      have h1 := W (M (M (M kA2 kG2) kCp) (Bd.tpow ht0 Freedman.aStarPar)) (show _ ≤ 7 by norm_num)
        (show Freedman.aStarPar ≤ _ by linarith)
      have h2 := M (M (M k2 (M kA2 kA2)) (M kK kK)) kt
      rw [show 2 * (P.C_A ^ 2 * P.C_A ^ 2) * (kerK P C_pre * kerK P C_pre) = 2 * P.C_A ^ 4 * kerK P C_pre ^ 2 by ring] at h2
      exact A h1 (W h2 (by norm_num) (by linarith))
    have kE2' : Bd X T.t (2 * P.C_A ^ 2 * dispC P C_pre * dispK P C_pre * (ballN T : ℝ) ^ 6 *
        T.t ^ ((1 / 2 : ℝ) - 4 * Freedman.aPar)) 11 (4 / 10) :=
      W (M (M (M (M (M k2 kA2) kdC) kdK) hm6) (Bd.tpow ht0 _)) (by norm_num) (by rw [ha']; linarith)
    have h0 : ∀ p r, 0 ≤ okE2 T C_pre p r := fun p r => by
      unfold okE2; refine add_nonneg ?_ kE2'.1; split_ifs; exacts [kE2.1, le_rfl]
    have h1 : ∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, ∑ r ∈ cascadeDispBall T ×ˢ cascadeDispBall T, okE2 T C_pre p r ≤ _ :=
      sum_zero2_le _ (0 : Torus3D H.L × Torus3D H.L) kE2.1
    exact Bdt.mono (sum_nonneg fun p _ => sum_nonneg fun r _ => h0 p r) h1 (A (i := 15) (W kE2 (by norm_num) le_rfl)
      (W (M kN (M kN kE2')) le_rfl (by linarith)))
  have f3 : Bd X T.t ((cascadeDispBall T).card * (2 * (kerK P C_pre * Real.sqrt T.t) *
      ∑ _p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, cmx T C_pre * remP T +
      (kerK P C_pre * Real.sqrt T.t) ^ 2 * ∑ _p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, ∑ _r ∈ cascadeDispBall T ×ˢ cascadeDispBall T,
        (cmx T C_pre ^ 2 + 2 * P.C_A ^ 2) * remP T)) 15 (1 / 2) := by
    simp only [sum_const, nsmul_eq_mul]
    have h1 := W (M (M k2 ka) (M kN (M kcmx krem))) (show _ ≤ 13 by norm_num) (show (6 / 10 : ℝ) ≤ _ by rw [ha']; linarith)
    have h2 := A (i := 4) (e := -1) (W (Bd.sq hX2 ht0 kcmx) le_rfl (by norm_num)) (W (M k2 kA2) (by norm_num) (by norm_num))
    have h3 := W (M (Bd.sq hX2 ht0 ka) (M kN (M kN (M h2 krem)))) (show _ ≤ 13 by norm_num)
      (show (6 / 10 : ℝ) ≤ _ by rw [ha']; linarith)
    exact W (M kG (A h1 h3)) le_rfl (by linarith)
  have d1 : Bd X T.t (drift₁ (dispD T) (cascadeDispBall T) (tileC T C_pre B_cap η lo up bm) C K₀ K₂
      (fun p => kerK P C_pre / Real.sqrt T.t * okE1 T C_pre p) (okE2 T C_pre) (fun _ => cmx T C_pre * remP T)
      (fun _ _ => (cmx T C_pre ^ 2 + 2 * P.C_A ^ 2) * remP T)) 90 Freedman.aStarPar := by
    unfold drift₁ tileC dispD
    dsimp only
    have p1 := W (M (M (M k10 kC8) (M (Bd.sq hX2 ht0 kK₀) kK₂)) f1) (show _ ≤ 50 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
    have p2 := W (M (M (M k7 kA2) (Bd.tpow ht0 0)) kδ) (show _ ≤ 16 by norm_num) (show Freedman.aStarPar ≤ _ by rw [ha']; linarith)
    rw [Real.rpow_zero, mul_one] at p2
    have p3 := W (M (M (M k3 kC4) kYY) (A f2 p2)) (show _ ≤ 50 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
    have p4 := W (M (M (M k6 kC4) (M kK₀ kY)) f3) (show _ ≤ 51 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
    exact W (A (A p1 p3) p4) (show 51 + 1 ≤ 90 by norm_num) le_rfl
  -- the second-order part
  have kδ0 : Bd X T.t (pivD P C_pre * T.t ^ Freedman.aPar) 8 0 := W kδ le_rfl (by rw [ha']; norm_num)
  have g1 : Bd X T.t (∑ _p ∈ (cascadeDispBall T ×ˢ cascadeDispBall T).erase 0, tileL T C_pre) 8 (1 / 10) := by
    rw [sum_const, nsmul_eq_mul]
    refine Bdt.mono (mul_nonneg (Nat.cast_nonneg _) kL.1) (mul_le_mul_of_nonneg_right ?_ kL.1) (W (M kN kL) le_rfl (by linarith))
    exact_mod_cast card_le_card (erase_subset _ _)
  have g2 : Bd X T.t (∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, ∑ r ∈ cascadeDispBall T ×ˢ cascadeDispBall T,
      Real.sqrt (kerK P C_pre) * (gainK P C_pre B_cap * T.t ^ (Freedman.betaPar * Freedman.uPar) *
        gAll (tileG T C_pre) (fun _ => tileL T C_pre) (sel p r))) 13 Freedman.aStarPar := by
    have h1 : ∀ p r : Torus3D H.L × Torus3D H.L, gAll (tileG T C_pre) (fun _ => tileL T C_pre) (sel p r) ≤
        (if p = 0 ∧ r = 0 then tileG T C_pre else 0) + tileL T C_pre := by
      intro p r
      unfold gAll sel
      by_cases hp : p = 0 <;> by_cases hr : r = 0 <;> simp [hp, hr, kL.1]
    have h0 : ∀ p r : Torus3D H.L × Torus3D H.L, 0 ≤ gAll (tileG T C_pre) (fun _ => tileL T C_pre) (sel p r) := fun p r => by
      unfold gAll; split_ifs; exacts [kg.1, kL.1]
    simp_rw [← mul_sum]
    refine W (M kR (M kε (Bdt.mono (sum_nonneg fun p _ => sum_nonneg fun r _ => h0 p r)
      ((sum_le_sum fun p _ => sum_le_sum fun r _ => h1 p r).trans (sum_zero2_le _ 0 kg.1))
      (A (i := 10) (e := 0) (W kg (by norm_num) le_rfl) (W (M kN (M kN kL)) le_rfl (by linarith)))))) (by norm_num) (by linarith)
  have kr : Bd X T.t (restS (dispD T) (tileC T C_pre B_cap η lo up bm) (tileG T C_pre) (fun _ => tileL T C_pre)) 20
      Freedman.aStarPar := by
    unfold restS tileC dispD
    dsimp only
    have p0 := A (W k2 (show 1 ≤ 12 by norm_num) le_rfl) (W (M k7 kδ0) (show _ ≤ 12 by norm_num) (show (0 : ℝ) ≤ _ by norm_num))
    have p1 := W (M kR (M (M kA2 ka) p0)) (show _ ≤ 18 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
    exact A (A p1 (W g1 (by norm_num) (by linarith))) (W g2 (by norm_num) le_rfl)
  have d2 : Bd X T.t (drift₂ (dispD T) (tileC T C_pre B_cap η lo up bm) C K₀ K₂ (tileG T C_pre) (fun _ => tileL T C_pre)) 90
      Freedman.aStarPar := by
    unfold drift₂
    have p1 := W (M (M (Bd.sq hX2 ht0 kg) (M (M kβ (M kC kK₀)) kR)) (M (M k2 kC) kY)) (show _ ≤ 70 by norm_num)
      (show Freedman.aStarPar ≤ _ by linarith)
    have p2 := A (W (M (M k2 kg) kr) (show _ ≤ 40 by norm_num) (show Freedman.aStarPar ≤ _ by linarith))
      (W (Bd.sq hX2 ht0 kr) le_rfl (show Freedman.aStarPar ≤ _ by linarith))
    have p3 := W (M p2 (M (M k3 kC4) kYY)) (show _ ≤ 70 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
    exact W (M (M k2 kκ) (A p1 p3)) (by norm_num) (by linarith)
  unfold driftT
  exact W (A d1 d2) (by norm_num) le_rfl

/-- **The conditions on a tile.** -/
theorem tileSm (hsm : TileStepSmallParams P H T C_pre) (hden : 2 * (P.C_A ^ 2 * (kerK P C_pre ^ 2 * T.t)) ≤ 1)
    {β ζ lo up bm : ℝ} (hβ0 : 0 < β) (hβq : β ≤ P.q) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ β / 8) (hξ : xiT T C_pre ≤ β / 8)
    (hlo0 : 0 < lo) (hlo1 : lo ≤ min 1 (P.c_r / P.C_A ^ 2)) (hup : max 1 (P.C_r / P.c_A ^ 2) ≤ up) (hbm : (2 * P.C_A) ^ 2 ≤ bm)
    (hκ0 : 0 ≤ (tileC T C_pre B_cap (β / 4) lo up bm).κP) (hκ : (tileC T C_pre B_cap (β / 4) lo up bm).κP ≤ X)
    (ht : X ^ 12 * T.t ^ Freedman.aStarPar ≤ 1) : TileSm T C_pre B_cap β ζ (β / 4) lo up bm := by
  have ht0 := T.t_pos
  have hcA := P.hcA_pos
  have hCA : 0 < P.C_A := hcA.trans_le P.hcA_le
  have hCr : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  have hX2 := hX.two
  have hβ1 : β ≤ 1 := hβq.trans P.hq_lt1.le
  have hξ0 : 0 ≤ xiT T C_pre := by
    have h1 : 0 ≤ C_pre := by linarith [hX.C1]
    have h2 := P.hcr_pos
    unfold xiT; positivity
  have ha' : Freedman.aPar = 1 / 10000 := by unfold Freedman.aPar; norm_num
  have hs0 : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have hs1 : Freedman.aStarPar ≤ 1 / 10000 := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have hsb : Freedman.aStarPar ≤ Freedman.betaPar * Freedman.uPar := by
    unfold Freedman.aStarPar Freedman.sPar Freedman.betaPar Freedman.uPar; norm_num
  have M := fun {q q' : ℝ} {i i' : ℕ} {e e' : ℝ} (h : Bd X T.t q i e) (h' : Bd X T.t q' i' e') => Bd.mul hX2 ht0 h h'
  have W := fun {q : ℝ} {i j : ℕ} {e f : ℝ} (h : Bd X T.t q i e) (hij : i ≤ j) (hef : f ≤ e) =>
    Bd.weaken hX2 ht0 T.t_le_one h hij hef
  have A := fun {q q' : ℝ} {i : ℕ} {e : ℝ} (h : Bd X T.t q i e) (h' : Bd X T.t q' i e) => Bd.add hX2 h h'
  have k2 : Bd X T.t 2 1 0 := Bd.const zero_le_two hX2
  have k8 : Bd X T.t 8 3 0 := by have h := W (M k2 (M k2 k2)) le_rfl (show (0 : ℝ) ≤ _ by norm_num); norm_num at h; exact h
  have k6 : Bd X T.t 6 3 0 := Bdt.mono (by norm_num) (by norm_num) k8
  have hK := kerK_ge P hX.C1
  have kK : Bd X T.t (kerK P C_pre) 1 0 := Bd.const (by linarith) hX.kK
  have kA : Bd X T.t P.C_A 1 0 := Bd.const hCA.le hX.kA
  have ks : Bd X T.t (Real.sqrt T.t) 0 (1 / 2) := by rw [Real.sqrt_eq_rpow]; exact Bd.tpow ht0 _
  have kε := eps_bd hX T
  have kδ := del_bd hX T
  -- a bound with a positive power is at most `1 / 2`
  have fin : ∀ {q : ℝ}, Bd X T.t q 11 Freedman.aStarPar → q ≤ 1 / 2 := fun {q} h => by
    have h1 : 0 ≤ X ^ 11 * T.t ^ Freedman.aStarPar := by positivity
    have h2 : 2 * (X ^ 11 * T.t ^ Freedman.aStarPar) ≤ X ^ 12 * T.t ^ Freedman.aStarPar := by
      rw [pow_succ X 11]; nlinarith
    linarith [h.2]
  refine ⟨hsm, hden, hcap, hβ0.le, hβq, hζ0, by linarith, by linarith, ?_, hlo0, hlo1, hup, ?_,
    fin (W kδ (by norm_num) (by rw [ha']; linarith)), ?_⟩
  · have h1 : (1 + ζ) ^ 2 ≤ (1 + β / 8) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (1 + ζ) ^ 2 * (1 - β) * (1 + xiT T C_pre) ≤ (1 + β / 8) ^ 2 * (1 - β) * (1 + β / 8) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (by linarith)) (by linarith) (by linarith) (mul_nonneg (sq_nonneg _) (by linarith))
    refine h2.trans ?_
    have h3 : (1 + β / 8) ^ 2 * (1 - β) * (1 + β / 8) = 1 - β * (5 / 8) - β ^ 2 * (21 / 64) - β ^ 3 * (23 / 512) - β ^ 4 / 512 := by ring
    rw [h3]
    have : 0 ≤ β ^ 2 := by positivity
    have : 0 ≤ β ^ 3 := by positivity
    have : 0 ≤ β ^ 4 := by positivity
    linarith
  · refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hCA.le) 2).trans hbm
    linarith
  · have kJ : Bd X T.t (tileC T C_pre B_cap (β / 4) lo up bm).εJ 9 Freedman.aStarPar := by
      unfold SlotC.εJ tileC
      dsimp only
      refine W (M kK (A (i := 7) (e := Freedman.aStarPar) (A (i := 6) (e := Freedman.aStarPar) (W (M k2 kε) (by norm_num) (by linarith))
        (W (Bd.sq hX2 ht0 kε) (by norm_num) (by linarith))) (W (M (M k6 (Bd.sq hX2 ht0 kA)) (Bd.sq hX2 ht0 (M kK ks))) (by norm_num)
        (by linarith)))) (by norm_num) (by linarith)
    have h := W (M (M k2 (Bd.const (t := T.t) hκ0 hκ)) kJ) (show _ ≤ 11 by norm_num) (show Freedman.aStarPar ≤ _ by linarith)
    exact (fin h).trans (by norm_num)

end Num

end

end Anderson3D.Msd
