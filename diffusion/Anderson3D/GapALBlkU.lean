import Anderson3D.GapAJoinBlock
import Anderson3D.GapAUniformFld

/-!
# The deleted block at a good prefix, with thresholds before `σ`

`blk_of_prestate` takes `X` and `t₀` after `P`, hence after `σ`. Here they depend on `fld P` only.
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapTrans
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAUniform
open AndersonTools

noncomputable section

/-- `blk_of_prestate` with `X` and `t₀` chosen from the six numbers of the parameters. -/
theorem blk_of_numbers (A_pass C_pre : ℝ) (B_cap : ℕ) {cA cr CA Cr q w : ℝ} (hcA : 0 < cA) (hcr : 0 < cr)
    (hCA : 0 < CA) (hCr : 0 < Cr) (hq : 0 < q) (hw : 0 < w) :
    ∃ X t₀ : ℝ, 2 ≤ X ∧ 0 < t₀ ∧ ∀ (P : ScaleParams), P.c_A = cA → P.c_r = cr → P.C_A = CA → P.C_r = Cr →
      P.q = q → P.w = w → ∀ (H : HorizonConfig P) (s l : ℕ) (T : TileConfig P H s l)
      (st : TileExecState P H T), T.B_cap ≤ B_cap → T.t ≤ t₀ → PreFacts T A_pass C_pre st →
      ∀ V : Finset (PortIdx T), DelP T st V → BlkOK T X st V := by
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = cr / CA ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = 2 + 4 / κ + q⁻¹ + w⁻¹ + cr⁻¹ := ⟨_, rfl⟩
  have i1 : 0 < 4 / κ := by positivity
  have i2 : 0 < q⁻¹ := inv_pos.2 hq
  have i3 : 0 < w⁻¹ := inv_pos.2 hw
  have i4 : 0 < cr⁻¹ := inv_pos.2 hcr
  have hX2 : 2 ≤ X := by linarith
  have inv_le : ∀ {a : ℝ}, 0 < a → a⁻¹ ≤ X → X⁻¹ ≤ a := fun {a} ha h => by
    have := inv_anti₀ (inv_pos.2 ha) h
    rwa [inv_inv] at this
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = max C_pre 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨g, hg⟩ : ∃ x : ℝ, x = 2 * A_pass := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ x : ℝ, x = 216 * ((B_cap : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have hB30 : 0 ≤ B3 := by rw [hB3]; positivity
  obtain ⟨t1, p1, q1⟩ := exists_small_pow (8 * C) (a := 1) (ε := 1) (by positivity) one_pos one_pos
  obtain ⟨t2, p2, q2⟩ := exists_small_pow (12 * ((B_cap : ℝ) + 1)) (a := 5 - Freedman.uPar) (ε := 1)
    (by positivity) (by unfold Freedman.uPar; norm_num) one_pos
  obtain ⟨t3, p3, q3⟩ := exists_small_pow (C / cA) (a := Freedman.aStarPar) (ε := κ / 4)
    (by positivity) (by unfold Freedman.aStarPar Freedman.sPar; norm_num) (by positivity)
  obtain ⟨t4, p4, q4⟩ := exists_small_pow (Cr * tailC C) (a := 1) (ε := κ / 4)
    (by unfold tailC; positivity) one_pos (by positivity)
  obtain ⟨t5, p5, q5⟩ := exists_small_pow (B3 * (Cr * g ^ 2)) (a := 1 / 2) (ε := κ / 4)
    (by positivity) (by norm_num) (by positivity)
  obtain ⟨t6, p6, q6⟩ := exists_small_pow (4 * (B3 * (CA * g + Cr) ^ 2)) (a := 1 / 2) (ε := 1)
    (by positivity) (by norm_num) one_pos
  refine ⟨X, min t1 (min t2 (min t3 (min t4 (min t5 t6)))), hX2, by positivity, ?_⟩
  intro P e1 e2 e3 e4 e5 e6 H s l T st hB ht h V hV
  subst e1 e2 e3 e4 e5 e6
  subst hB3 hg
  simp only [le_min_iff] at ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
  have t0 := T.t_pos
  have eC : C = C_pre := hC.trans (max_eq_left h.C_ge)
  have r1 := q1 _ t0 h1
  have r2 := q2 _ t0 h2
  have r3 := q3 _ t0 h3
  have r4 := q4 _ t0 h4
  have r5 := q5 _ t0 h5
  have r6 := q6 _ t0 h6
  rw [Real.rpow_one] at r1 r4
  rw [eC] at r1 r3 r4
  have hC1 := h.C_ge
  have ht1 : T.t ≤ 1 := by nlinarith
  have hcas : 12 * ((T.B_cap : ℝ) + 1) * T.t ^ (5 - Freedman.uPar) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg t0.le _)) r2
    have : (T.B_cap : ℝ) ≤ B_cap := by exact_mod_cast hB
    linarith
  have hF := stF_of_preFacts h r1 hcas
  have hN := casN_le T ht1 hB
  have hL3 : 3 ≤ H.L := le_trans (by norm_num) H.hL_ge8
  refine blk_of_state (N := casN T) hX2 hF hL3 (inv_le hq (by linarith)) (inv_le hw (by linarith))
    (inv_le hcr (by linarith)) ⟨le_rfl, ?_, ?_⟩ hV
  · have e1 : X⁻¹ ≤ κ / 4 := inv_le (by positivity) (by rw [inv_div]; linarith)
    have e2 : C_pre * T.t ^ Freedman.aStarPar / P.c_A ≤ κ / 4 := by
      refine le_trans (le_of_eq ?_) r3; ring
    have e3 : casN T * (T.t * P.C_r * (2 * A_pass) ^ 2) ≤ κ / 4 := by
      have := mul_le_mul_of_nonneg_right hN (show 0 ≤ P.C_r * (2 * A_pass) ^ 2 by positivity)
      linarith
    have e4 : P.C_r * (tailC C_pre * T.t) ≤ κ / 4 := by linarith
    linarith
  · have := mul_le_mul_of_nonneg_right hN (sq_nonneg (P.C_A * (2 * A_pass) + P.C_r))
    linarith

/-- **`blk_of_prestate` uniform in `σ`.** -/
theorem blk_of_prestate_unif (P₀ : ScaleParams) (A_pass C_pre : ℝ) (B_cap : ℕ) :
    ∃ X t₀ : ℝ, 2 ≤ X ∧ 0 < t₀ ∧ ∀ P : ScaleParams, fld P = fld P₀ → ∀ (H : HorizonConfig P) (s l : ℕ)
      (T : TileConfig P H s l) (st : TileExecState P H T), T.B_cap ≤ B_cap → T.t ≤ t₀ →
      PreFacts T A_pass C_pre st → ∀ V : Finset (PortIdx T), DelP T st V → BlkOK T X st V := by
  obtain ⟨X, t₀, h1, h2, h⟩ := blk_of_numbers A_pass C_pre B_cap P₀.hcA_pos P₀.hcr_pos
    (P₀.hcA_pos.trans_le P₀.hcA_le) (P₀.hcr_pos.trans_le P₀.hcr_le) P₀.hq0 P₀.hw_pos
  refine ⟨X, t₀, h1, h2, fun P hP => ?_⟩
  have hq : P.q = P₀.q := congrArg Fld.q hP
  exact h P (congrArg Fld.c_A hP) (congrArg Fld.c_r hP) (congrArg Fld.C_A hP) (congrArg Fld.C_r hP) hq
    (by unfold ScaleParams.w; rw [hq])

end

end Anderson3D.GapAJoin
