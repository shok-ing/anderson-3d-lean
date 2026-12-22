import Anderson3D.GapTransRec
import Anderson3D.GapTransInit
import Anderson3D.GapASchedConfig
import Anderson3D.GapAUniformFld

/-!
# Transfer stored → exact: the size conditions and the fixed data of a scheduled tile

With `X = t⁻¹`, `t` the clock of the stage.

* `exists_sizeC` : `GapTrans.SizeC` for every tile, below a threshold which depends on `fld P₀` only.
* `exists_fixOK` : `GapTrans.FixOK` for a scheduled tile, below a threshold which depends on the cascade
  cap only.
* `scale_eq`, `scale_inv_le`, `scale_fails` : the product `X^4900 · 4 t^5000` for `X = t^-a`.  For the
  real `X = t⁻¹` it is `4 t^100`; it is at least `4` as soon as `4900 a ≥ 5000`.
-/

namespace Anderson3D.GapLoc

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapTrans
open Anderson3D.GapA.Sched Anderson3D.GapAUniform
open AndersonTools

noncomputable section

/-! ## 1. The margin of the powers -/

lemma scale_eq (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (t ^ (-a)) ^ (4900 : ℕ) * (4 * t ^ (5000 : ℕ)) = 4 * t ^ (5000 - 4900 * a) := by
  rw [← Real.rpow_natCast (t ^ (-a)) 4900, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 5000, mul_left_comm,
    ← Real.rpow_add ht]
  congr 2
  push_cast; ring

/-- **The margin for `X = t⁻¹`**: the product is `4 t^100`. -/
lemma scale_inv_le {t : ℝ} (ht : 0 < t) (h : t ≤ 1 / 5) :
    (t⁻¹) ^ (4900 : ℕ) * (4 * t ^ (5000 : ℕ)) = 4 * t ^ (100 : ℕ) ∧
      (t⁻¹) ^ (4900 : ℕ) * (4 * t ^ (5000 : ℕ)) ≤ 1 := by
  have h1 : (t⁻¹) ^ (4900 : ℕ) * (4 * t ^ (5000 : ℕ)) = 4 * t ^ (100 : ℕ) := by
    have h2 := scale_eq 1 ht
    rw [Real.rpow_neg_one] at h2
    rw [h2, ← Real.rpow_natCast t 100]
    norm_num
  refine ⟨h1, h1.trans_le ?_⟩
  have h3 : t ^ (100 : ℕ) ≤ t := by
    simpa using pow_le_pow_of_le_one ht.le (by linarith) (show 1 ≤ 100 by norm_num)
  linarith

/-- For `X = t^-a` with `4900 a ≥ 5000` the product is at least `4` at every clock. -/
lemma scale_fails {a t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (ha : 5000 ≤ 4900 * a) :
    4 ≤ (t ^ (-a)) ^ (4900 : ℕ) * (4 * t ^ (5000 : ℕ)) := by
  rw [scale_eq a ht]
  have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith : 5000 - 4900 * a ≤ 0)
  linarith

/-! ## 2. The size conditions -/

/-- **Size conditions of a tile.** The threshold depends on `fld P₀` only. -/
theorem exists_sizeC (P₀ : ScaleParams) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧
    ∀ P : ScaleParams, fld P = fld P₀ → ∀ (H : HorizonConfig P) (s l : ℕ) (T : TileConfig P H s l) (η : ℝ),
      H.clock s ≤ t₀ → 0 ≤ η → H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 →
      SizeC T (H.clock s)⁻¹ η := by
  have hcr := P₀.hcr_pos
  have hCr := P₀.hcr_pos.trans_le P₀.hcr_le
  have hcA := P₀.hcA_pos
  have hCA := P₀.hcA_pos.trans_le P₀.hcA_le
  have hw : 0 < P₀.w := P₀.hw_pos
  have hq := P₀.hq0
  refine ⟨min (1 / 5) (min P₀.C_r⁻¹ (min P₀.c_r (min P₀.C_A⁻¹ (min P₀.c_A (min P₀.w (min P₀.q
    (1 / (2 * (P₀.C_r + 1) * P₀.C_r ^ 2)))))))), by positivity, min_le_left _ _, ?_⟩
  intro P hP H s l T η htt hη hl hl4
  have q1 : P.c_r = P₀.c_r := congrArg Fld.c_r hP
  have q2 : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have q3 : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  have q4 : P.C_A = P₀.C_A := congrArg Fld.C_A hP
  have q5 : P.q = P₀.q := congrArg Fld.q hP
  have q6 : P.w = P₀.w := by unfold ScaleParams.w; rw [q5]
  have ht := H.clock_pos s
  simp only [le_min_iff] at htt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := htt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hη, hl, ?_⟩
  · rw [le_inv_comm₀ (by norm_num) ht]; linarith
  · rw [q2, le_inv_comm₀ hCr ht]; exact h2
  · rw [inv_inv, q1]; exact h3
  · rw [q4, le_inv_comm₀ hCA ht]; exact h4
  · rw [inv_inv, q3]; exact h5
  · rw [inv_inv, q6]; exact h6
  · rw [inv_inv, q5]; exact h7
  · change 2 * H.lam * P.C_r + H.clock s * P.C_r ^ 2 ≤ 1 / 2
    rw [q2] at hl4 ⊢
    have a1 : 2 * H.lam * P₀.C_r ≤ 1 / 2 * (P₀.C_r / (P₀.C_r + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    have a2 : H.clock s * P₀.C_r ^ 2 ≤ 1 / 2 * (1 / (P₀.C_r + 1)) := by
      refine (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)).trans (le_of_eq ?_)
      field_simp
    have a3 : P₀.C_r / (P₀.C_r + 1) + 1 / (P₀.C_r + 1) = 1 := by field_simp
    linarith

/-! ## 3. The fixed data of a scheduled tile -/

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The weight of two sites at distance at most `D`. -/
lemma weight_le_of_linf {L : ℕ} [NeZero L] {i j : Torus3D L} {D : ℝ}
    (h : (ResetGeom.torusLinfDist L i j : ℝ) ≤ D) : |torusSpatialWeight L i j| ≤ 1 + D := by
  have h0 : (0 : ℝ) ≤ ResetGeom.torusLinfDist L i j := Nat.cast_nonneg _
  have hb : Freedman.betaPar ≤ 1 := by unfold Freedman.betaPar; norm_num
  rw [abs_of_nonneg (torusSpatialWeight_pos L i j).le]
  change (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ Freedman.betaPar ≤ _
  calc _ ≤ (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hb
    _ ≤ _ := by rw [Real.rpow_one]; linarith

/-- Clock threshold of the fixed data; it depends on the cascade cap only. -/
def fixT (B : ℕ) : ℝ := 1 / (4 * (B : ℝ) + 14)

lemma fixT_pos (B : ℕ) : 0 < fixT B := by unfold fixT; positivity

/-- **Fixed data of a scheduled tile.** -/
theorem fixOK_cfg (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    (ht : H.clock s.val ≤ fixT I.B) : FixOK (I.cfg s k aux) (H.clock s.val)⁻¹ := by
  have ht0 := H.clock_pos s.val
  have hB : (0 : ℝ) ≤ I.B := Nat.cast_nonneg _
  have hX : 4 * (I.B : ℝ) + 14 ≤ (H.clock s.val)⁻¹ := by
    have := inv_anti₀ ht0 ht
    unfold fixT at this
    rwa [one_div, inv_inv] at this
  have hX1 : 1 ≤ (H.clock s.val)⁻¹ := by linarith
  have h6 : H.clock s.val ^ (-6 : ℝ) = (H.clock s.val)⁻¹ ^ 6 := by
    rw [Real.rpow_neg ht0.le, inv_pow]; congr 1; exact_mod_cast Real.rpow_natCast _ 6
  have hT : ∀ i ∈ (I.cfg s k aux).Q_test, ∀ j ∈ (I.cfg s k aux).Q_test,
      |torusSpatialWeight H.L i j| ≤ (H.clock s.val)⁻¹ ^ 50 := by
    intro i hi j hj
    have h1 : ResetGeom.torusLinfDist H.L i j ≤ 2 * side H s.val + 2 * testR H s.val I.B :=
      (I.grid s).enl_diam hi hj
    have h2 := side_le H s.val
    have h3 := (testR_le H s.val I.B).trans (mul_le_mul_of_nonneg_left
      (clock_rpow_le H s.val (show (5 : ℝ) ≤ 6 by norm_num)) (by positivity))
    rw [h6] at h2 h3
    have h4 : (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ (4 * (I.B : ℝ) + 12) * (H.clock s.val)⁻¹ ^ 6 := by
      have : (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ 2 * side H s.val + 2 * testR H s.val I.B := by
        exact_mod_cast h1
      linarith
    refine (weight_le_of_linf h4).trans ?_
    generalize (H.clock s.val)⁻¹ = X at hX hX1 ⊢
    have h5 : 1 ≤ X ^ 6 := one_le_pow₀ hX1
    calc 1 + (4 * (I.B : ℝ) + 12) * X ^ 6 ≤ (4 * (I.B : ℝ) + 14) * X ^ 6 := by linarith
      _ ≤ X * X ^ 6 := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ 7 := by ring
      _ ≤ X ^ 50 := pow_le_pow_right₀ hX1 (by norm_num)
  refine ⟨hT, fun i hi j hj => hT i (I.K0_sub_test s k aux hi) j (I.K0_sub_test s k aux hj), ?_⟩
  refine Traces.opNormLe_mono (tile_local_energy_coercive (I.cfg s k aux)).2.1 ?_
  calc (2 : ℝ) ≤ (H.clock s.val)⁻¹ := by linarith
    _ ≤ (H.clock s.val)⁻¹ ^ 100 := le_self_pow₀ hX1 (by norm_num)

/-- **Fixed data, with the threshold in front.** -/
theorem exists_fixOK (B : ℕ) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P)
    (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool), I.B = B →
      H.clock s.val ≤ t₀ → FixOK (I.cfg s k aux) (H.clock s.val)⁻¹ :=
  ⟨fixT B, fixT_pos B, fun _ _ I s k aux hB ht => fixOK_cfg I s k aux (hB ▸ ht)⟩

end

end Anderson3D.GapLoc
