/-
# Local Matrix Channel `L` Variance Building Blocks

Proves single-slot and cascade pointwise variance bounds (`singleSlotLWeight_vecNormSq_le`,
`step_L_var_single_le`, `step_L_var_casc_pt_lin`, `step_L_var_casc_pt_quad`,
`step_L_var_casc_pt_sch`) for Channel 6 (`recL`).
-/
import Anderson3D.TileMatrixMomentsLDrift

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

section ChannelLVarianceHelpers

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Pointwise single-slot `L` vector-norm-squared split into diagonal Ward, two off-diagonal linear,
and one quadratic term. -/
lemma singleSlotLWeight_vecNormSq_le {C_pre A_pass : ℝ}
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (p : PortIdx T) (c : ℂ) (D_xx : ℝ) (b : PortIdx T → ℂ) :
    let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    let f := rieszInvSqrt M_inf hM *ᵥ b
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let T0c := T0.map (starRingEnd ℂ)
    let S_p : Finset (PortIdx T) := Finset.univ.filter fun u => 0 < tilePortMass2 T st u ∧ u ≠ p
    let D_L := Traces.vecNormSq (fun a => if a ∈ S_p then
      (P0 a : ℂ) * T0 a p * (∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j) * f a else 0)
    let O1_L := Traces.vecNormSq (fun a => if a ∈ S_p then
      (P0 a : ℂ) * (T0 a p * (T0 *ᵥ (fun j => (P0 j : ℂ) * star (T0 a j) * f j)) p -
        T0 a p * T0 p p * ((P0 p : ℂ) * star (T0 a p) * f p)) else 0)
    let O2_L := Traces.vecNormSq (fun a => if a ∈ S_p then
      (P0 a : ℂ) * (T0c a p * (T0c *ᵥ (fun j => (P0 j : ℂ) * T0 a j * f j)) p -
        T0c a p * T0c p p * ((P0 p : ℂ) * T0 a p * f p)) else 0)
    let Q_L := Traces.vecNormSq (fun a => if a ∈ S_p then
      ∑ j ∈ S_p, ((P0 a * P0 j * F0 a p * F0 p j : ℝ) : ℂ) * (f a - f j) else 0)
    Traces.vecNormSq (rieszLMat T (singleSlotLWeight T st p c D_xx) *ᵥ b) ≤
      64 * ‖c‖ ^ 2 * (D_L + O1_L + O2_L) + 16 * (‖c‖ ^ 2 - P0 p ^ 2 / D_xx) ^ 2 * Q_L := by
  intro M_inf hM f T0 F0 P0 T0c S_p D_L O1_L O2_L Q_L
  have hrb := (rieszInvSqrt_vec_bounds T b).2.2 (singleSlotLWeight T st p c D_xx)
  refine hrb.trans ?_
  have hzero_mass : ∀ j : PortIdx T, ¬(0 < tilePortMass2 T st j) → T0 p j = 0 := fun j hj =>
    tilePortT_eq_zero_of_mass_zero (Or.inr (le_antisymm (not_lt.mp hj) (tilePrestate_portP_bounds hpre j).1))
  have hW_eq : ∀ a : PortIdx T, ∑ j ∈ S_p, (P0 j : ℂ) * star (T0 a j) * T0 p j =
      ∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j := fun a => by
    refine Finset.sum_subset (fun j hj => by simp [Finset.mem_sdiff, (Finset.mem_filter.mp hj).2.2]) fun j hj hnot => ?_
    have hne : j ≠ p := by simpa [Finset.mem_sdiff] using hj
    have hnm : ¬(0 < tilePortMass2 T st j) := fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hne⟩)
    rw [hzero_mass j hnm, mul_zero]
  have hmv1 : ∀ a : PortIdx T,
      (T0 *ᵥ (fun j => (P0 j : ℂ) * star (T0 a j) * f j)) p - T0 p p * ((P0 p : ℂ) * star (T0 a p) * f p) =
      ∑ j ∈ S_p, T0 p j * ((P0 j : ℂ) * star (T0 a j) * f j) := fun a => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), add_sub_cancel_left]
    symm; refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.2, Finset.mem_univ _⟩) fun j hj hnot => ?_
    have hnm : ¬(0 < tilePortMass2 T st j) := fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, (Finset.mem_erase.mp hj).1⟩)
    rw [hzero_mass j hnm, zero_mul]
  have hmv2 : ∀ a : PortIdx T,
      (T0c *ᵥ (fun j => (P0 j : ℂ) * T0 a j * f j)) p - T0c p p * ((P0 p : ℂ) * T0 a p * f p) =
      ∑ j ∈ S_p, star (T0 p j) * ((P0 j : ℂ) * T0 a j * f j) := fun a => by
    simp only [Matrix.mulVec, dotProduct, T0c, Matrix.map_apply, ← Complex.star_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), add_sub_cancel_left]
    symm; refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.2, Finset.mem_univ _⟩) fun j hj hnot => ?_
    have hnm : ¬(0 < tilePortMass2 T st j) := fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, (Finset.mem_erase.mp hj).1⟩)
    rw [hzero_mass j hnm, star_zero, zero_mul]
  have hre2 : ∀ z : ℂ, ((-2 * z.re : ℝ) : ℂ) = -(z + star z) := fun z => by
    have h := Complex.add_conj z; rw [← Complex.star_def] at h
    push_cast at h ⊢; linear_combination h
  have hpt : ∀ a : PortIdx T,
      ‖∑ j : PortIdx T, (singleSlotLWeight T st p c D_xx a j : ℂ) * (f a - f j)‖ ^ 2 ≤
      16 * ‖c‖ ^ 2 * ((if a ∈ S_p then ‖(P0 a : ℂ) * T0 a p * (∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j) * f a‖ ^ 2 else 0) +
        (if a ∈ S_p then ‖(P0 a : ℂ) * (T0 a p * (T0 *ᵥ (fun j => (P0 j : ℂ) * star (T0 a j) * f j)) p - T0 a p * T0 p p * ((P0 p : ℂ) * star (T0 a p) * f p))‖ ^ 2 else 0) +
        (if a ∈ S_p then ‖(P0 a : ℂ) * (T0c a p * (T0c *ᵥ (fun j => (P0 j : ℂ) * T0 a j * f j)) p - T0c a p * T0c p p * ((P0 p : ℂ) * T0 a p * f p))‖ ^ 2 else 0)) +
      4 * (‖c‖ ^ 2 - P0 p ^ 2 / D_xx) ^ 2 * (if a ∈ S_p then ‖∑ j ∈ S_p, ((P0 a * P0 j * F0 a p * F0 p j : ℝ) : ℂ) * (f a - f j)‖ ^ 2 else 0) := fun a => by
    by_cases ha : a ∈ S_p
    · have ha' := (Finset.mem_filter.mp ha).2
      simp only [ha, ↓reduceIte]
      have hsum_Sp : ∑ j : PortIdx T, (singleSlotLWeight T st p c D_xx a j : ℂ) * (f a - f j) =
          ∑ j ∈ S_p, ((P0 a * P0 j * (-2 * (c * star (T0 a j) * T0 a p * T0 p j).re +
            (‖c‖ ^ 2 - P0 p ^ 2 / D_xx) * F0 a p * F0 p j) : ℝ) : ℂ) * (f a - f j) := by
        rw [← Finset.sum_subset (Finset.subset_univ S_p) (fun j _ hj => by
          have hnot : ¬(0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p) :=
            fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.2⟩)
          simp [singleSlotLWeight, hnot])]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        simp [singleSlotLWeight, ha'.1, hj'.1, ha'.2, hj'.2, T0, F0, P0]
      set W_ap : ℂ := ∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j
      set A_a : ℂ := ((P0 a * (-2 * (c * T0 a p * W_ap).re) : ℝ) : ℂ) * f a
      set o1_a : ℂ := (P0 a : ℂ) * (T0 a p * (T0 *ᵥ (fun j => (P0 j : ℂ) * star (T0 a j) * f j)) p - T0 a p * T0 p p * ((P0 p : ℂ) * star (T0 a p) * f p))
      set o2_a : ℂ := (P0 a : ℂ) * (T0c a p * (T0c *ᵥ (fun j => (P0 j : ℂ) * T0 a j * f j)) p - T0c a p * T0c p p * ((P0 p : ℂ) * T0 a p * f p))
      set q_a : ℂ := ∑ j ∈ S_p, ((P0 a * P0 j * F0 a p * F0 p j : ℝ) : ℂ) * (f a - f j)
      have hdecomp : ∑ j ∈ S_p, ((P0 a * P0 j * (-2 * (c * star (T0 a j) * T0 a p * T0 p j).re +
            (‖c‖ ^ 2 - P0 p ^ 2 / D_xx) * F0 a p * F0 p j) : ℝ) : ℂ) * (f a - f j) =
          A_a + c * o1_a + star c * o2_a + ((‖c‖ ^ 2 - P0 p ^ 2 / D_xx : ℝ) : ℂ) * q_a := by
        have hA_eq : A_a = ∑ j ∈ S_p, (P0 a : ℂ) * (P0 j : ℂ) * ((-2 * (c * star (T0 a j) * T0 a p * T0 p j).re : ℝ) : ℂ) * f a := by
          dsimp only [A_a, W_ap]; rw [← hW_eq a, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : (c * T0 a p * ((P0 j : ℂ) * star (T0 a j) * T0 p j)).re = P0 j * (c * star (T0 a j) * T0 a p * T0 p j).re := by
            rw [show c * T0 a p * ((P0 j : ℂ) * star (T0 a j) * T0 p j) = (P0 j : ℂ) * (c * star (T0 a j) * T0 a p * T0 p j) by ring, Complex.re_ofReal_mul]
          rw [h1]; push_cast; ring
        have hB1_eq : c * o1_a = ∑ j ∈ S_p, (P0 a : ℂ) * (P0 j : ℂ) * (c * star (T0 a j) * T0 a p * T0 p j) * f j := by
          dsimp only [o1_a]; rw [mul_assoc (T0 a p), ← mul_sub, hmv1 a, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        have hB2_eq : star c * o2_a = ∑ j ∈ S_p, (P0 a : ℂ) * (P0 j : ℂ) * star (c * star (T0 a j) * T0 a p * T0 p j) * f j := by
          dsimp only [o2_a]; rw [mul_assoc (T0c a p), ← mul_sub, hmv2 a, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [T0c, Matrix.map_apply, ← Complex.star_def, star_mul, star_star]; ring
        have hQ_eq : ((‖c‖ ^ 2 - P0 p ^ 2 / D_xx : ℝ) : ℂ) * q_a =
            ∑ j ∈ S_p, (P0 a : ℂ) * (P0 j : ℂ) * ((‖c‖ ^ 2 - P0 p ^ 2 / D_xx : ℝ) : ℂ) * (F0 a p : ℂ) * (F0 p j : ℂ) * (f a - f j) := by
          dsimp only [q_a]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [hA_eq, hB1_eq, hB2_eq, hQ_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h2r := hre2 (c * star (T0 a j) * T0 a p * T0 p j)
        push_cast at h2r ⊢
        rw [show ((P0 a : ℂ) * (P0 j : ℂ) * (-2 * ((c * star (T0 a j) * T0 a p * T0 p j).re : ℂ) +
            ((‖c‖ ^ 2 : ℂ) - (P0 p : ℂ) ^ 2 / (D_xx : ℂ)) * (F0 a p : ℂ) * (F0 p j : ℂ))) * (f a - f j) =
          (P0 a : ℂ) * (P0 j : ℂ) * (-2 * ((c * star (T0 a j) * T0 a p * T0 p j).re : ℂ)) * f a -
          (P0 a : ℂ) * (P0 j : ℂ) * (-2 * ((c * star (T0 a j) * T0 a p * T0 p j).re : ℂ)) * f j +
          (P0 a : ℂ) * (P0 j : ℂ) * ((‖c‖ ^ 2 : ℂ) - (P0 p : ℂ) ^ 2 / (D_xx : ℂ)) * (F0 a p : ℂ) * (F0 p j : ℂ) * (f a - f j) by ring]
        linear_combination -(P0 a : ℂ) * (P0 j : ℂ) * f j * h2r
      rw [hsum_Sp, hdecomp]
      have hA_le : ‖A_a‖ ≤ 2 * ‖c‖ * ‖(P0 a : ℂ) * T0 a p * W_ap * f a‖ := by
        dsimp only [A_a]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hre_le := Complex.abs_re_le_norm (c * T0 a p * W_ap)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hre_le ⊢
        calc |P0 a| * (2 * |(c * T0 a p * W_ap).re|) * ‖f a‖
            ≤ |P0 a| * (2 * (‖c‖ * ‖T0 a p‖ * ‖W_ap‖)) * ‖f a‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre_le (by norm_num)) (abs_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
      have htri : ‖A_a + c * o1_a + star c * o2_a + ((‖c‖ ^ 2 - P0 p ^ 2 / D_xx : ℝ) : ℂ) * q_a‖ ≤
          2 * ‖c‖ * ‖(P0 a : ℂ) * T0 a p * W_ap * f a‖ + ‖c‖ * ‖o1_a‖ + ‖c‖ * ‖o2_a‖ + |‖c‖ ^ 2 - P0 p ^ 2 / D_xx| * ‖q_a‖ := by
        have h1 := norm_add_le (A_a + c * o1_a + star c * o2_a) (((‖c‖ ^ 2 - P0 p ^ 2 / D_xx : ℝ) : ℂ) * q_a)
        have h2 := norm_add_le (A_a + c * o1_a) (star c * o2_a)
        have h3 := norm_add_le A_a (c * o1_a)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [norm_mul, norm_star] at h2
        rw [norm_mul c o1_a] at h3
        linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h4 : ∀ x1 x2 x3 x4 : ℝ, (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := fun x1 x2 x3 x4 => by
        nlinarith only [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]
      have h5 := hsq.trans (h4 _ _ _ _)
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs] at h5
      nlinarith only [h5, mul_nonneg (sq_nonneg ‖c‖) (sq_nonneg ‖o1_a‖), mul_nonneg (sq_nonneg ‖c‖) (sq_nonneg ‖o2_a‖)]
    · simp only [ha, ↓reduceIte, add_zero, mul_zero]
      have h0 : ∑ j : PortIdx T, (singleSlotLWeight T st p c D_xx a j : ℂ) * (f a - f j) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hnot : ¬(0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p) :=
            fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.2.1⟩)
          simp [singleSlotLWeight, hnot]
      rw [h0, norm_zero, zero_pow two_ne_zero]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
  have hrhs : ∑ a : PortIdx T, (16 * ‖c‖ ^ 2 * ((if a ∈ S_p then ‖(P0 a : ℂ) * T0 a p * (∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j) * f a‖ ^ 2 else 0) +
        (if a ∈ S_p then ‖(P0 a : ℂ) * (T0 a p * (T0 *ᵥ (fun j => (P0 j : ℂ) * star (T0 a j) * f j)) p - T0 a p * T0 p p * ((P0 p : ℂ) * star (T0 a p) * f p))‖ ^ 2 else 0) +
        (if a ∈ S_p then ‖(P0 a : ℂ) * (T0c a p * (T0c *ᵥ (fun j => (P0 j : ℂ) * T0 a j * f j)) p - T0c a p * T0c p p * ((P0 p : ℂ) * T0 a p * f p))‖ ^ 2 else 0)) +
      4 * (‖c‖ ^ 2 - P0 p ^ 2 / D_xx) ^ 2 * (if a ∈ S_p then ‖∑ j ∈ S_p, ((P0 a * P0 j * F0 a p * F0 p j : ℝ) : ℂ) * (f a - f j)‖ ^ 2 else 0)) =
      16 * ‖c‖ ^ 2 * (D_L + O1_L + O2_L) + 4 * (‖c‖ ^ 2 - P0 p ^ 2 / D_xx) ^ 2 * Q_L := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    dsimp only [D_L, O1_L, O2_L, Q_L, Traces.vecNormSq]
    congr 2
    · congr 1
      · congr 1 <;> exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      · exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    · exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [hrhs] at hsum; unfold Traces.vecNormSq; linarith

/-- Summed single-slot `L` variance bound over any port subset `I` satisfying local Ward. -/
lemma step_L_var_single_le {C_pre A_pass C_8 C_cross W1 W2 : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (hgram : ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st)
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (I : Finset (PortIdx T))
    (hI_ward : ∀ p ∈ I, 0 < tilePortMass2 T st p ∧ ∀ u : PortIdx T,
      ‖∑ j ∈ Finset.univ \ {p}, (tilePortP T st j : ℂ) * star (tilePortT T st u j) * tilePortT T st p j‖ ≤
        C_cross * (‖st.fullG (portSite T u) (portSite T p)‖ + 2 * T.t))
    (b : PortIdx T → ℂ) :
    let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    let f := rieszInvSqrt M_inf hM *ᵥ b
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let T0c := T0.map (starRingEnd ℂ)
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_G := (C_pre + P.C_r) / P.c_A
    let C_GF := 2 * C_pre ^ 2 * C_G ^ 2 + 2 * C_pre / P.c_A ^ 2
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let S_p : PortIdx T → Finset (PortIdx T) := fun p => Finset.univ.filter fun u => 0 < tilePortMass2 T st u ∧ u ≠ p
    let D_L : PortIdx T → ℝ := fun p => Traces.vecNormSq (fun a => if a ∈ S_p p then
      (P0 a : ℂ) * T0 a p * (∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j) * f a else 0)
    let O1_L : PortIdx T → ℝ := fun p => Traces.vecNormSq (fun a => if a ∈ S_p p then
      (P0 a : ℂ) * (T0 a p * (T0 *ᵥ (fun j => (P0 j : ℂ) * star (T0 a j) * f j)) p -
        T0 a p * T0 p p * ((P0 p : ℂ) * star (T0 a p) * f p)) else 0)
    let O2_L : PortIdx T → ℝ := fun p => Traces.vecNormSq (fun a => if a ∈ S_p p then
      (P0 a : ℂ) * (T0c a p * (T0c *ᵥ (fun j => (P0 j : ℂ) * T0 a j * f j)) p -
        T0c a p * T0c p p * ((P0 p : ℂ) * T0 a p * f p)) else 0)
    let Q_L : PortIdx T → ℝ := fun p => Traces.vecNormSq (fun a => if a ∈ S_p p then
      ∑ j ∈ S_p p, ((P0 a * P0 j * F0 a p * F0 p j : ℝ) : ℂ) * (f a - f j) else 0)
    ∑ p ∈ I, (W1 * (D_L p + O1_L p + O2_L p) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_L p) ≤
      (8 * W1 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) +
       16 * W1 * P_max ^ 4 * (C_8 ^ 2 + C_pre ^ 4) * C_row +
       4 * W2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * C_pre / P_min ^ 2) *
      T.t ^ Freedman.sPar * Traces.vecNormSq b := by
  intro M_inf hM f T0 F0 P0 T0c P_max P_min C_G C_GF C_row C_H S_p D_L O1_L O2_L Q_L
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have hCG_pos : 0 < C_G := div_pos (by linarith) P.hcA_pos
  have hCGF_pos : 0 < C_GF := by have := P.hcA_pos; positivity
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCH_pos : 0 < C_H := by positivity
  have hT_sym_m : T0ᵀ = T0 := tilePortT_transpose hpre.hGsym
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun hT_sym_m a) j
  have hFsym : ∀ a j, F0 j a = F0 a j := fun a j => by unfold F0 TrialUpdates.entryF; rw [hTsym a j]
  have hF_nn : ∀ u v, 0 ≤ F0 u v := fun _ _ => sq_nonneg _
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hT_op := (tilePrestate_portT_opNormLe hpre ht1).2
  have hG_bd := tilePrestate_G_norm_le hpre ht1
  have hrb := rieszInvSqrt_vec_bounds T b
  have hvb_nn : 0 ≤ Traces.vecNormSq b := Traces.vecNormSq_nonneg b
  have hP_le : ∀ u : PortIdx T, |P0 u| ≤ P_max := fun u => by
    rw [abs_of_nonneg (tilePrestate_portP_bounds hpre u).2.2.1]; exact (tilePrestate_portP_bounds hpre u).2.2.2.1
  have hP_sq : ∀ u : PortIdx T, P0 u ^ 2 ≤ P_max ^ 2 := fun u => by
    rw [← sq_abs (P0 u)]; exact pow_le_pow_left₀ (abs_nonneg _) (hP_le u) 2
  have hD_sum : ∑ p ∈ I, D_L p ≤ 8 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    have hpt : ∀ p ∈ I, ∀ a : PortIdx T,
        (if a ∈ S_p p then ‖(P0 a : ℂ) * T0 a p * (∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j) * f a‖ ^ 2 else 0) ≤
        if 0 < tilePortMass2 T st a then
          2 * P_max ^ 2 * C_cross ^ 2 * (F0 a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 + 4 * T.t ^ 2 * F0 a p) * ‖f a‖ ^ 2 else 0 := fun p hp a => by
      by_cases ha : a ∈ S_p p
      · have ham := (Finset.mem_filter.mp ha).2.1
        rw [ite_eq_left ha, ite_eq_left ham]
        have hw := (hI_ward p hp).2 a
        have hw2 : ‖∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j‖ ^ 2 ≤
            2 * C_cross ^ 2 * (‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 + 4 * T.t ^ 2) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hw 2
          rw [mul_pow] at h1
          have h2 : (‖st.fullG (portSite T a) (portSite T p)‖ + 2 * T.t) ^ 2 ≤ 2 * (‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 + 4 * T.t ^ 2) := by
            nlinarith only [sq_nonneg (‖st.fullG (portSite T a) (portSite T p)‖ - 2 * T.t)]
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring))
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        calc P0 a ^ 2 * F0 a p * ‖∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j‖ ^ 2 * ‖f a‖ ^ 2
            ≤ P_max ^ 2 * F0 a p * (2 * C_cross ^ 2 * (‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 + 4 * T.t ^ 2)) * ‖f a‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (hP_sq a) (hF_nn a p)) hw2 (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hF_nn a p))) (sq_nonneg _)
          _ = _ := by ring
      · rw [ite_eq_right ha]; by_cases ham : 0 < tilePortMass2 T st a
        · rw [ite_eq_left ham]; have := hF_nn a p; positivity
        · rw [ite_eq_right ham]
    have ht_2d : T.t ^ 2 ≤ T.t ^ Freedman.deltaPar := by
      rw [← Real.rpow_natCast T.t 2]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar; norm_num)
    have ht_ds : T.t ^ Freedman.deltaPar ≤ T.t ^ Freedman.sPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.sPar; norm_num)
    calc ∑ p ∈ I, D_L p
        = ∑ p ∈ I, ∑ a : PortIdx T, if a ∈ S_p p then
            ‖(P0 a : ℂ) * T0 a p * (∑ j ∈ Finset.univ \ {p}, (P0 j : ℂ) * star (T0 a j) * T0 p j) * f a‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun p _ => by
            dsimp only [D_L, Traces.vecNormSq]
            exact Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S_p p <;> simp [ha]
      _ ≤ ∑ p ∈ I, ∑ a : PortIdx T, if 0 < tilePortMass2 T st a then
            2 * P_max ^ 2 * C_cross ^ 2 * (F0 a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 + 4 * T.t ^ 2 * F0 a p) * ‖f a‖ ^ 2 else 0 :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun a _ => hpt p hp a
      _ = ∑ a : PortIdx T, if 0 < tilePortMass2 T st a then
            2 * P_max ^ 2 * C_cross ^ 2 * ((∑ p ∈ I, F0 a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2) + 4 * T.t ^ 2 * ∑ p ∈ I, F0 a p) * ‖f a‖ ^ 2 else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ham : 0 < tilePortMass2 T st a
          · simp only [ham, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
          · simp [ham]
      _ ≤ ∑ a : PortIdx T, 2 * P_max ^ 2 * C_cross ^ 2 * ((C_GF + 4 * C_row) * T.t ^ Freedman.deltaPar) * ‖f a‖ ^ 2 := Finset.sum_le_sum fun a _ => by
          by_cases ham : 0 < tilePortMass2 T st a
          · rw [ite_eq_left ham]
            have h1 : ∑ p ∈ I, F0 a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 ≤ C_GF * T.t ^ Freedman.deltaPar := by
              have hsub : ∑ p ∈ I, F0 a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 =
                  ∑ p ∈ I, if 0 < tilePortMass2 T st p then F0 a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 else 0 :=
                Finset.sum_congr rfl fun p hp => by rw [ite_eq_left (hI_ward p hp).1]
              rw [hsub]
              exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun p _ _ => by
                split_ifs; exact mul_nonneg (hF_nn a p) (sq_nonneg _); exact le_rfl).trans (hG_bd.2.2 a ham)
            have h2 : 4 * T.t ^ 2 * ∑ p ∈ I, F0 a p ≤ 4 * C_row * T.t ^ Freedman.deltaPar := by
              have h2a : ∑ p ∈ I, F0 a p ≤ C_row := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => sq_nonneg _).trans (her.2.2.1 a)
              exact (mul_le_mul (mul_le_mul_of_nonneg_left ht_2d (by norm_num)) h2a (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (sq_nonneg _)
          · rw [ite_eq_right ham]; positivity
      _ = 2 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) * T.t ^ Freedman.deltaPar * Traces.vecNormSq f := by
          rw [← Finset.mul_sum]; unfold Traces.vecNormSq; ring
      _ ≤ 8 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
          have h1 := mul_le_mul ht_ds hrb.2.1 (Traces.vecNormSq_nonneg _) (Real.rpow_nonneg ht_pos.le _)
          calc 2 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) * T.t ^ Freedman.deltaPar * Traces.vecNormSq f
              = 2 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) * (T.t ^ Freedman.deltaPar * Traces.vecNormSq f) := by ring
            _ ≤ 2 * P_max ^ 2 * C_cross ^ 2 * (C_GF + 4 * C_row) * (T.t ^ Freedman.sPar * (4 * Traces.vecNormSq b)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
  have hO_helper : ∀ (T1 : Matrix (PortIdx T) (PortIdx T) ℂ), T1ᵀ = T1 →
      (∀ p, Traces.OpNormLe (Matrix.diagonal (fun i => T1 i p) * T1) (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) →
      Traces.OpNormLe T1 (2 * (P.C_A / (P.q * P.c_r) + P.C_r) / Real.sqrt T.t) →
      (∀ u v, ‖T1 u v‖ ^ 2 = F0 u v) →
      ∀ (v : PortIdx T → PortIdx T → ℂ), (∀ a j, ‖v a j‖ ^ 2 = P0 j ^ 2 * F0 a j * ‖f j‖ ^ 2) →
      ∑ p : PortIdx T, Traces.vecNormSq (fun a => if a ∈ S_p p then (P0 a : ℂ) * (T1 a p * (T1 *ᵥ v a) p - T1 a p * T1 p p * v a p) else 0) ≤
        8 * P_max ^ 4 * (C_8 ^ 2 + C_pre ^ 4) * C_row * T.t ^ Freedman.sPar * Traces.vecNormSq b := fun T1 hT1sym hT1g hT1op hT1F v hv => by
    have hv_sum : ∑ a : PortIdx T, Traces.vecNormSq (v a) ≤ 4 * P_max ^ 2 * C_row * Traces.vecNormSq b := by
      calc ∑ a, ∑ j, ‖v a j‖ ^ 2 = ∑ j, P0 j ^ 2 * (∑ a, F0 j a) * ‖f j‖ ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [hv a j, hFsym a j]
        _ ≤ ∑ j, P_max ^ 2 * C_row * ‖f j‖ ^ 2 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (mul_le_mul (hP_sq j) (her.2.2.1 j) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
        _ = P_max ^ 2 * C_row * Traces.vecNormSq f := by rw [← Finset.mul_sum]; rfl
        _ ≤ 4 * P_max ^ 2 * C_row * Traces.vecNormSq b := (mul_le_mul_of_nonneg_left hrb.2.1 (by positivity)).trans_eq (by ring)
    have hCT_nn : 0 ≤ 2 * (P.C_A / (P.q * P.c_r) + P.C_r) / Real.sqrt T.t := by have := P.hq0; have := P.hcr_pos; positivity
    have hmls := TrialUpdates.main_linear_squared_sums T1 hT1sym v
      (C₈ := C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))
      (C_T := 2 * (P.C_A / (P.q * P.c_r) + P.C_r) / Real.sqrt T.t) (C_col := C_row)
      (C_max := C_pre ^ 2 * T.t) (C_v := 4 * P_max ^ 2 * C_row * Traces.vecNormSq b)
      (by positivity) hCT_nn hCrow_pos.le (by positivity)
      hT1g hT1op (fun p => by simpa [hT1F, hFsym] using her.2.2.1 p) (fun u w => by rw [hT1F]; exact her.1 u w) hv_sum
    have h1 : (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ^ 2 ≤ C_8 ^ 2 * T.t ^ Freedman.sPar := by
      rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]
      have heq : (Freedman.deltaPar / 2 + Freedman.etaPar) / 2 * (2 : ℕ) = Freedman.deltaPar / 2 + Freedman.etaPar := by push_cast; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.etaPar Freedman.sPar; norm_num)) (sq_nonneg _)
    have h2 : (C_pre ^ 2 * T.t) ^ 2 ≤ C_pre ^ 4 * T.t ^ Freedman.sPar := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast T.t 2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.sPar; norm_num)) (by positivity)
    calc ∑ p : PortIdx T, Traces.vecNormSq (fun a => if a ∈ S_p p then (P0 a : ℂ) * (T1 a p * (T1 *ᵥ v a) p - T1 a p * T1 p p * v a p) else 0)
        ≤ ∑ p : PortIdx T, 2 * P_max ^ 2 * (Traces.vecNormSq (fun a => T1 a p * (T1 *ᵥ v a) p) + Traces.vecNormSq (fun a => T1 a p * T1 p p * v a p)) :=
          Finset.sum_le_sum fun p _ => by
            dsimp only [Traces.vecNormSq]; rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
            by_cases ha : a ∈ S_p p
            · rw [ite_eq_left ha, norm_mul (P0 a : ℂ), Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
              have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (T1 a p * (T1 *ᵥ v a) p) (T1 a p * T1 p p * v a p)) 2
              have h2ab : (‖T1 a p * (T1 *ᵥ v a) p‖ + ‖T1 a p * T1 p p * v a p‖) ^ 2 ≤ 2 * (‖T1 a p * (T1 *ᵥ v a) p‖ ^ 2 + ‖T1 a p * T1 p p * v a p‖ ^ 2) := by
                nlinarith only [sq_nonneg (‖T1 a p * (T1 *ᵥ v a) p‖ - ‖T1 a p * T1 p p * v a p‖)]
              exact (mul_le_mul (hP_sq a) (hs.trans h2ab) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
            · rw [ite_eq_right ha, norm_zero, zero_pow two_ne_zero]; positivity
      _ = 2 * P_max ^ 2 * ((∑ p, Traces.vecNormSq (fun a => T1 a p * (T1 *ᵥ v a) p)) + ∑ p, Traces.vecNormSq (fun a => T1 a p * T1 p p * v a p)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * P_max ^ 2 * ((C_8 ^ 2 + C_pre ^ 4) * T.t ^ Freedman.sPar * (4 * P_max ^ 2 * C_row * Traces.vecNormSq b)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hadd := add_le_add hmls.1 hmls.2.2.1
          have hcoef : (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ^ 2 + (C_pre ^ 2 * T.t) ^ 2 ≤ (C_8 ^ 2 + C_pre ^ 4) * T.t ^ Freedman.sPar := by linarith
          exact hadd.trans ((mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ 4 * P_max ^ 2 * C_row * Traces.vecNormSq b)).trans_eq' (by ring))
      _ = _ := by ring
  have hO1_sum : ∑ p ∈ I, O1_L p ≤ 8 * P_max ^ 4 * (C_8 ^ 2 + C_pre ^ 4) * C_row * T.t ^ Freedman.sPar * Traces.vecNormSq b :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => Traces.vecNormSq_nonneg _).trans
      (hO_helper T0 hT_sym_m hgram hT_op (fun _ _ => rfl) (fun a j => (P0 j : ℂ) * star (T0 a j) * f j)
        (fun a j => by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, sq_abs]; rfl))
  have hO2_sum : ∑ p ∈ I, O2_L p ≤ 8 * P_max ^ 4 * (C_8 ^ 2 + C_pre ^ 4) * C_row * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    have hT0c_sym : T0cᵀ = T0c := by ext a j; simp [T0c, Matrix.transpose_apply, hTsym]
    have hT0c_g : ∀ p, Traces.OpNormLe (Matrix.diagonal (fun i => T0c i p) * T0c) (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) := fun p => by
      have heq : Matrix.diagonal (fun i => T0c i p) * T0c = (Matrix.diagonal (fun i => T0 i p) * T0).map (starRingEnd ℂ) := by
        ext a j; simp [T0c, Matrix.diagonal_mul]
      rw [heq]; exact opNormLe_map_star _ (hgram p)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => Traces.vecNormSq_nonneg _).trans
      (hO_helper T0c hT0c_sym hT0c_g (opNormLe_map_star _ hT_op)
        (fun u v => by simp [T0c, F0, TrialUpdates.entryF]) (fun a j => (P0 j : ℂ) * T0 a j * f j)
        (fun a j => by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; rfl))
  have hQ_sum : ∑ p ∈ I, Q_L p ≤ 4 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * C_pre / P_min ^ 2 * T.t * Traces.vecNormSq b := by
    have hQp : ∀ p : PortIdx T, Q_L p ≤ 2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * T.t * TrialUpdates.localEdgeEnergy F0 f p := fun p => by
      have hmq := TrialUpdates.main_quadratic_L_output_and_norms F0 hF_nn P0 f (S_p p) p
        (P_max := P_max) (C_row := C_row) (H_bd := C_H * T.t ^ (1 + Freedman.deltaPar)) (F_sup := C_pre ^ 2 * T.t)
        hPmax_pos.le hCrow_pos.le (by positivity) (by positivity) hP_le
        (by simpa [hFsym] using her.2.2.1 p) (by simpa [hFsym, TileConfig.Hscale] using her.2.2.2 p) (fun i _ => her.1 i p)
      have hsqCr : Real.sqrt C_row ≤ C_row + 1 := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith only [hCrow_pos])
      have hE_nn : 0 ≤ TrialUpdates.localEdgeEnergy F0 f p := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hpt : ∀ a ∈ S_p p, ‖∑ j ∈ S_p p, ((P0 a * P0 j * F0 a p * F0 p j : ℝ) : ℂ) * (f a - f j)‖ ^ 2 ≤
          P_max ^ 4 * (C_row + 1) ^ 2 * (F0 a p * (‖f a - f p‖ + Real.sqrt (TrialUpdates.localEdgeEnergy F0 f p))) ^ 2 := fun a _ => by
        have hrew : ∑ j ∈ S_p p, ((P0 a * P0 j * F0 a p * F0 p j : ℝ) : ℂ) * (f a - f j) =
            ∑ j ∈ S_p p, ((P0 a * P0 j * F0 a p * F0 j p : ℝ) : ℂ) * (f a - f j) := Finset.sum_congr rfl fun j _ => by rw [hFsym j p]
        rw [hrew]
        have h1 : ‖∑ j ∈ S_p p, ((P0 a * P0 j * F0 a p * F0 j p : ℝ) : ℂ) * (f a - f j)‖ ≤
            P_max ^ 2 * (C_row + 1) * (F0 a p * (‖f a - f p‖ + Real.sqrt (TrialUpdates.localEdgeEnergy F0 f p))) :=
          (hmq.1 a).trans (by
            have hlin : C_row * ‖f a - f p‖ + Real.sqrt C_row * Real.sqrt (TrialUpdates.localEdgeEnergy F0 f p) ≤
                (C_row + 1) * (‖f a - f p‖ + Real.sqrt (TrialUpdates.localEdgeEnergy F0 f p)) := by
              nlinarith only [hsqCr, norm_nonneg (f a - f p), Real.sqrt_nonneg (TrialUpdates.localEdgeEnergy F0 f p)]
            exact (mul_le_mul_of_nonneg_left hlin (mul_nonneg (sq_nonneg P_max) (hF_nn a p))).trans_eq (by ring))
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
      have ht_1d : T.t ^ (1 + Freedman.deltaPar) ≤ T.t := by
        conv_rhs => rw [← Real.rpow_one T.t]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar; norm_num)
      calc Q_L p = ∑ a ∈ S_p p, ‖∑ j ∈ S_p p, ((P0 a * P0 j * F0 a p * F0 p j : ℝ) : ℂ) * (f a - f j)‖ ^ 2 := by
              dsimp only [Q_L, Traces.vecNormSq]
              rw [← Finset.sum_subset (Finset.subset_univ (S_p p)) (fun a _ ha => by simp [ha])]
              exact Finset.sum_congr rfl fun a ha => by simp [ha]
        _ ≤ P_max ^ 4 * (C_row + 1) ^ 2 * ∑ a ∈ S_p p, (F0 a p * (‖f a - f p‖ + Real.sqrt (TrialUpdates.localEdgeEnergy F0 f p))) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a ha => hpt a ha
        _ ≤ P_max ^ 4 * (C_row + 1) ^ 2 * (2 * (C_pre ^ 2 * T.t + C_H * T.t ^ (1 + Freedman.deltaPar)) * TrialUpdates.localEdgeEnergy F0 f p) :=
            mul_le_mul_of_nonneg_left hmq.2.2 (by positivity)
        _ ≤ 2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * T.t * TrialUpdates.localEdgeEnergy F0 f p := by
            have hsc : C_pre ^ 2 * T.t + C_H * T.t ^ (1 + Freedman.deltaPar) ≤ (C_pre ^ 2 + C_H) * T.t := by
              nlinarith only [mul_le_mul_of_nonneg_left ht_1d hCH_pos.le]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (by norm_num)) hE_nn) (by positivity)).trans_eq (by ring)
    have hE_tot : ∑ p : PortIdx T, TrialUpdates.localEdgeEnergy F0 f p ≤ (2 * C_pre / P_min ^ 2) * Traces.vecNormSq b := by
      rw [← hrb.1]; unfold TrialUpdates.localEdgeEnergy; rw [Finset.sum_comm]
      exact (tilePrestate_portP_pos_of_T_ne hpre).2.2.2 f
    calc ∑ p ∈ I, Q_L p ≤ ∑ p : PortIdx T, Q_L p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => Traces.vecNormSq_nonneg _
      _ ≤ 2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * T.t * ∑ p : PortIdx T, TrialUpdates.localEdgeEnergy F0 f p := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ => hQp p
      _ ≤ 2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * T.t * ((2 * C_pre / P_min ^ 2) * Traces.vecNormSq b) :=
          mul_le_mul_of_nonneg_left hE_tot (by positivity)
      _ = _ := by ring
  have ht_2a : T.t ^ (2 * Freedman.aPar - 1) * T.t ≤ T.t ^ Freedman.sPar := by
    conv_lhs => rhs; rw [← Real.rpow_one T.t]
    rw [← Real.rpow_add ht_pos, show 2 * Freedman.aPar - 1 + 1 = 2 * Freedman.aPar by ring]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.sPar; norm_num)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hL_tot := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hD_sum hO1_sum) hO2_sum) hW1
  have hQ_tot : W2 * T.t ^ (2 * Freedman.aPar - 1) * ∑ p ∈ I, Q_L p ≤
      (4 * W2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * C_pre / P_min ^ 2) * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    calc _ ≤ W2 * T.t ^ (2 * Freedman.aPar - 1) * (4 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * C_pre / P_min ^ 2 * T.t * Traces.vecNormSq b) :=
          mul_le_mul_of_nonneg_left hQ_sum (mul_nonneg hW2 (Real.rpow_nonneg ht_pos.le _))
      _ = (4 * W2 * P_max ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * C_pre / P_min ^ 2) * (T.t ^ (2 * Freedman.aPar - 1) * T.t) * Traces.vecNormSq b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_2a (by positivity)) hvb_nn
  linarith

/-- Pointwise cascade linear `w_lin` variance bound (`E_1 \ E_2` marked singleton and universal `E_2`). -/
lemma step_L_var_casc_pt_lin {C_pre A_pass C_8 C_cross C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam_nn : 0 ≤ H.lam)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)} {V_Z S : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hmk_sub : mk ⊆ Z) (hmk_card : (mk.card : ℝ) ≤ C_B)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_x : rep x = bitPortOf T x hx_Q0) (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hS_iff : ∀ u : PortIdx T, u ∈ S ↔ 0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)
    (hVZ_iff : ∀ u : PortIdx T, u ∈ V_Z ↔ portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    (hdist : ∀ z ∈ mk, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i)
    (hward_Z : ∀ z ∈ Z, ∀ u : PortIdx T,
      ‖∑ q ∈ Finset.univ \ V_Z, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st (rep z) q‖ ≤
        C_cross * (‖st.fullG (portSite T u) z‖ + ((V_Z.card : ℝ) + 1) * T.t))
    (hgram_Z : ∀ z ∈ Z, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i (rep z)) * (tilePortT T st).map (starRingEnd ℂ))
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (f : PortIdx T → ℂ) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let P_max := P.C_r / P.c_A; let C_G := (C_pre + P.C_r) / P.c_A
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    let Sb_f := ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2
    let S_c : PortIdx T → PortIdx T → ℂ := fun a j =>
      ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) j
    let w_lin : PortIdx T → PortIdx T → ℝ := fun a j =>
      if a ∈ S ∧ j ∈ S then P0 a * P0 j * (-2 * (star (T0 a j) * S_c a j).re) else 0
    let V_lin := Traces.vecNormSq (fun a => ∑ j : PortIdx T, (w_lin a j : ℂ) * (f a - f j))
    let Base := 8 * P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (H.lam ^ 2 / T.t) * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) * Sb_f +
      16 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * T.t ^ (-9 * Freedman.uPar) * Sb_f
    (mk = {x} → V_lin ≤ Base + 16 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2 * (H.lam ^ 2 / T.t) * T.t ^ Freedman.sPar * ∑ a, F0 p_bit a * ‖f a‖ ^ 2) ∧
    (V_lin ≤ Base + 16 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * (H.lam ^ 2 / T.t) * Sb_f) := by
  intro p_bit T0 F0 P0 P_max C_G B_x Sb_f S_c w_lin V_lin Base
  classical
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hCc_pos : 0 < C_casc := by linarith
  have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le; have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCG_pos : 0 < C_G := div_pos (by linarith) P.hcA_pos
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) j
  have hFsym : ∀ a j, F0 j a = F0 a j := fun a j => by unfold F0 TrialUpdates.entryF; rw [hTsym a j]
  have hF_nn : ∀ u v, 0 ≤ F0 u v := fun _ _ => sq_nonneg _
  have hP_sq : ∀ u : PortIdx T, P0 u ^ 2 ≤ P_max ^ 2 := fun u => by
    rw [← sq_abs (P0 u), abs_of_nonneg (tilePrestate_portP_bounds hpre u).2.2.1]
    exact pow_le_pow_left₀ (tilePrestate_portP_bounds hpre u).2.2.1 (tilePrestate_portP_bounds hpre u).2.2.2.1 2
  have hG_bd := tilePrestate_G_norm_le hpre ht1
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun a b h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [(hrep_VZ a.1 a.2).1, (hrep_VZ b.1 b.2).1] at hs)
  have hrep_sum : ∀ g : PortIdx T → ℝ, (∀ p, 0 ≤ g p) → ∑ z : {z // z ∈ Z}, g (rep z.1) ≤ ∑ p ∈ B_x, g p := fun g hg => by
    rw [← Finset.sum_image (g := fun z : {z // z ∈ Z} => rep z.1) (fun a _ b _ h => hrep_inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hg p)
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hrep_VZ z.1 z.2).1]; exact hZ_ball z.1 z.2⟩
  have hSb_nn : 0 ≤ Sb_f := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hVZ_t : ((V_Z.card : ℝ) + 1) * T.t ≤ 3 * C_B * T.t ^ (1 - 3 * Freedman.uPar) := by
    have hge : (1 : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) :=
      one_le_mul_of_one_le_of_one_le hCB (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num))
    calc ((V_Z.card : ℝ) + 1) * T.t ≤ (3 * C_B * T.t ^ (-3 * Freedman.uPar)) * T.t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      _ = 3 * C_B * T.t ^ (1 - 3 * Freedman.uPar) := by
          rw [mul_assoc]; congr 1; conv_lhs => rhs; rw [← Real.rpow_one T.t]
          rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hVZ_t1 : ((V_Z.card : ℝ) + 1) * T.t ≤ 3 * C_B :=
    hVZ_t.trans (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.uPar; norm_num)))
  have hW_S_eq : ∀ z : {z // z ∈ Z}, ∀ a : PortIdx T,
      ∑ j ∈ S, (P0 j : ℂ) * star (T0 a j) * T0 (rep z.1) j =
      ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep z.1) j := fun z a => by
    refine Finset.sum_subset (fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hv =>
      (Finset.mem_sdiff.mp ((hS_iff j).mp hj).2).2 ((hVZ_iff j).mp hv).1⟩) fun j hj hnot => ?_
    have hj_nv : j ∉ V_Z := (Finset.mem_sdiff.mp hj).2
    have hnm : ¬(0 < tilePortMass2 T st j) := fun hm => by
      have hact : portSite T j ∈ st.curSt.activeSet := ((tilePrestate_portP_bounds hpre j).2.2.2.2 hm).2
      have hnz : portSite T j ∉ Z := fun hz => hj_nv ((hVZ_iff j).mpr ⟨hz, hm⟩)
      exact hnot ((hS_iff j).mpr ⟨hm, Finset.mem_sdiff.mpr ⟨hact, hnz⟩⟩)
    have hT0 : T0 (rep z.1) j = 0 :=
      tilePortT_eq_zero_of_mass_zero (Or.inr (le_antisymm (not_lt.mp hnm) (tilePrestate_portP_bounds hpre j).1))
    rw [hT0, mul_zero]
  set U_mk : Finset ({z // z ∈ Z} × {z // z ∈ Z}) := Finset.univ.filter fun p => p.1.1 ∈ mk ∧ p.2.1 ∈ mk
  set U_unm : Finset ({z // z ∈ Z} × {z // z ∈ Z}) := Finset.univ.filter fun p => ¬(p.1.1 ∈ mk ∧ p.2.1 ∈ mk)
  let d_unm : PortIdx T → ℂ := fun a => if a ∈ S then
    ∑ p ∈ U_unm, ((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
      ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re) : ℝ) : ℂ) * f a else 0
  let d_mk : PortIdx T → ℂ := fun a => if a ∈ S then
    ∑ p ∈ U_mk, ((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
      ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re) : ℝ) : ℂ) * f a else 0
  let off1 : PortIdx T → ℂ := fun a => if a ∈ S then
    ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, (C_port p.1 p.2) * (P0 a : ℂ) *
      ((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0.map (starRingEnd ℂ)) *ᵥ
        (fun j => if j ∈ S then T0 (rep p.2.1) j * (P0 j : ℂ) * f j else 0)) a else 0
  let off2 : PortIdx T → ℂ := fun a => if a ∈ S then
    ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, star (C_port p.1 p.2) * (P0 a : ℂ) *
      (((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0.map (starRingEnd ℂ)).map (starRingEnd ℂ)) *ᵥ
        (fun j => if j ∈ S then star (T0 (rep p.2.1) j) * (P0 j : ℂ) * f j else 0)) a else 0
  have hsplit : V_lin ≤ 4 * (Traces.vecNormSq off1 + Traces.vecNormSq off2 + Traces.vecNormSq d_unm + Traces.vecNormSq d_mk) := by
    have hre2 : ∀ z : ℂ, ((-2 * z.re : ℝ) : ℂ) = -(z + star z) := fun z => by
      have h := Complex.add_conj z; rw [← Complex.star_def] at h; push_cast at h ⊢; linear_combination h
    have heq : ∀ a : PortIdx T, ∑ j : PortIdx T, (w_lin a j : ℂ) * (f a - f j) = d_unm a + d_mk a + off1 a + off2 a := fun a => by
      by_cases ha : a ∈ S
      · simp only [d_unm, d_mk, off1, off2, ha, ↓reduceIte]
        have hS_sum : ∑ j : PortIdx T, (w_lin a j : ℂ) * (f a - f j) =
            ∑ j ∈ S, (P0 a : ℂ) * (P0 j : ℂ) * ((-2 * (star (T0 a j) * S_c a j).re : ℝ) : ℂ) * (f a - f j) := by
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
            dsimp only [w_lin]; rw [ite_eq_right (fun h => hj h.2), Complex.ofReal_zero, zero_mul])]
          refine Finset.sum_congr rfl fun j hj => by dsimp only [w_lin]; rw [ite_eq_left ⟨ha, hj⟩]; push_cast; ring
        have hdiag_eq : (∑ p ∈ U_unm, ((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
              ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re) : ℝ) : ℂ) * f a) +
            (∑ p ∈ U_mk, ((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
              ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re) : ℝ) : ℂ) * f a) =
            ∑ j ∈ S, (P0 a : ℂ) * (P0 j : ℂ) * ((-2 * (star (T0 a j) * S_c a j).re : ℝ) : ℂ) * f a := by
          rw [add_comm, Finset.sum_filter_add_sum_filter_not]
          have hterm : ∀ p : {z // z ∈ Z} × {z // z ∈ Z},
              ((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
                ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re) : ℝ) : ℂ) * f a =
              ∑ j ∈ S, ((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
                ((P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j)).re) : ℝ) : ℂ) * f a := fun p => by
            rw [← hW_S_eq p.2 a, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
          rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [S_c]; rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z' _ => ?_
          have h1 : (C_port z z' * T0 a (rep z.1) * ((P0 j : ℂ) * star (T0 a j) * T0 (rep z'.1) j)).re =
              P0 j * (star (T0 a j) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) j)).re := by
            rw [show C_port z z' * T0 a (rep z.1) * ((P0 j : ℂ) * star (T0 a j) * T0 (rep z'.1) j) =
              (P0 j : ℂ) * (star (T0 a j) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) j)) by ring, Complex.re_ofReal_mul]
          rw [h1]; push_cast; ring
        have hoff1_eq : ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, (C_port p.1 p.2) * (P0 a : ℂ) *
              ((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0.map (starRingEnd ℂ)) *ᵥ
                (fun j => if j ∈ S then T0 (rep p.2.1) j * (P0 j : ℂ) * f j else 0)) a =
            ∑ j ∈ S, (P0 a : ℂ) * (P0 j : ℂ) * (star (T0 a j) * S_c a j) * f j := by
          have hmv : ∀ p : {z // z ∈ Z} × {z // z ∈ Z},
              ((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0.map (starRingEnd ℂ)) *ᵥ
                (fun j => if j ∈ S then T0 (rep p.2.1) j * (P0 j : ℂ) * f j else 0)) a =
              ∑ j ∈ S, T0 a (rep p.1.1) * star (T0 a j) * (T0 (rep p.2.1) j * (P0 j : ℂ) * f j) := fun p => by
            simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.map_apply, ← Complex.star_def, mul_ite, mul_zero, ← Finset.sum_filter]
            exact Finset.sum_congr (by ext j; simp) fun j _ => rfl
          simp_rw [hmv, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [S_c]; rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
        have hoff2_eq : ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, star (C_port p.1 p.2) * (P0 a : ℂ) *
              (((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0.map (starRingEnd ℂ)).map (starRingEnd ℂ)) *ᵥ
                (fun j => if j ∈ S then star (T0 (rep p.2.1) j) * (P0 j : ℂ) * f j else 0)) a =
            ∑ j ∈ S, (P0 a : ℂ) * (P0 j : ℂ) * star (star (T0 a j) * S_c a j) * f j := by
          have hmv : ∀ p : {z // z ∈ Z} × {z // z ∈ Z},
              (((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0.map (starRingEnd ℂ)).map (starRingEnd ℂ)) *ᵥ
                (fun j => if j ∈ S then star (T0 (rep p.2.1) j) * (P0 j : ℂ) * f j else 0)) a =
              ∑ j ∈ S, star (T0 a (rep p.1.1)) * T0 a j * (star (T0 (rep p.2.1) j) * (P0 j : ℂ) * f j) := fun p => by
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_mul, ← Complex.star_def, star_mul, star_star, mul_ite, mul_zero, ← Finset.sum_filter]
            exact Finset.sum_congr (by ext j; simp) fun j _ => by ring
          simp_rw [hmv, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [S_c]
          rw [Fintype.sum_prod_type, star_mul, star_star, star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z' _ => by rw [star_mul, star_mul]; ring
        rw [hS_sum, hdiag_eq, hoff1_eq, hoff2_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h2r := hre2 (star (T0 a j) * S_c a j)
        linear_combination -(P0 a : ℂ) * (P0 j : ℂ) * f j * h2r
      · simp only [d_unm, d_mk, off1, off2, ha, ↓reduceIte, add_zero]
        exact Finset.sum_eq_zero fun j _ => by dsimp only [w_lin]; rw [ite_eq_right (fun h => ha h.1), Complex.ofReal_zero, zero_mul]
    unfold V_lin Traces.vecNormSq; simp_rw [heq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have htri : ‖d_unm a + d_mk a + off1 a + off2 a‖ ≤ ‖off1 a‖ + ‖off2 a‖ + ‖d_unm a‖ + ‖d_mk a‖ := by
      have h1 := norm_add_le (d_unm a + d_mk a + off1 a) (off2 a)
      have h2 := norm_add_le (d_unm a + d_mk a) (off1 a)
      have h3 := norm_add_le (d_unm a) (d_mk a); linarith
    have h4 : ∀ x1 x2 x3 x4 : ℝ, (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := fun x1 x2 x3 x4 => by
      nlinarith only [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (h4 _ _ _ _)
  have hoff_bd : ∀ (M_op : {z // z ∈ Z} → Matrix (PortIdx T) (PortIdx T) ℂ) (coeff : {z // z ∈ Z} → {z // z ∈ Z} → ℂ)
      (g_vec : {z // z ∈ Z} → PortIdx T → ℂ),
      (∀ z, Traces.OpNormLe (M_op z) (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) →
      (∀ z z', ‖coeff z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t)) →
      (∀ z' j, ‖g_vec z' j‖ ^ 2 ≤ P_max ^ 2 * F0 (rep z'.1) j * ‖f j‖ ^ 2) →
      Traces.vecNormSq (fun a => if a ∈ S then ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, coeff p.1 p.2 * (P0 a : ℂ) * (M_op p.1 *ᵥ g_vec p.2) a else 0) ≤
        P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (H.lam ^ 2 / T.t) * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) * Sb_f := fun M_op coeff g_vec hMop hcf hg => by
    have hdrop : Traces.vecNormSq (fun a => if a ∈ S then ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, coeff p.1 p.2 * (P0 a : ℂ) * (M_op p.1 *ᵥ g_vec p.2) a else 0) ≤
        Traces.vecNormSq (fun a => ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, coeff p.1 p.2 * (P0 a : ℂ) * (M_op p.1 *ᵥ g_vec p.2) a) :=
      Finset.sum_le_sum fun a _ => by by_cases ha : a ∈ S; simp [ha]; simp [ha]
    refine hdrop.trans ((vecNormSq_sum_le_card_mul_sum (ι := {z // z ∈ Z} × {z // z ∈ Z}) (Port := PortIdx T)
      (fun p a => coeff p.1 p.2 * (P0 a : ℂ) * (M_op p.1 *ᵥ g_vec p.2) a)).trans ?_)
    have hcard : (Fintype.card ({z // z ∈ Z} × {z // z ∈ Z}) : ℝ) ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
      rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, ← sq]
      calc (Z.card : ℝ) ^ 2 ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2
        _ = C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
            rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
    have hterm : ∀ p : {z // z ∈ Z} × {z // z ∈ Z},
        Traces.vecNormSq (fun a => coeff p.1 p.2 * (P0 a : ℂ) * (M_op p.1 *ᵥ g_vec p.2) a) ≤
        (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * P_max ^ 4 * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar)) *
          ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 := fun p => by
      have hcf2 : ‖coeff p.1 p.2‖ ^ 2 ≤ C_casc ^ 2 * (H.lam ^ 2 / T.t) := by
        calc ‖coeff p.1 p.2‖ ^ 2 ≤ (C_casc * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hcf p.1 p.2) 2
          _ = C_casc ^ 2 * (H.lam ^ 2 / T.t) := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
      have hM2 : Traces.vecNormSq (M_op p.1 *ᵥ g_vec p.2) ≤
          (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar)) * (P_max ^ 2 * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2) := by
        have h1 := (Traces.opNormLe_iff_sq _ (by positivity)).mp (hMop p.1) (g_vec p.2)
        have h2 : (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ^ 2 = C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar) := by
          rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
        rw [h2] at h1
        have h3 : Traces.vecNormSq (g_vec p.2) ≤ P_max ^ 2 * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hg p.2 j).trans_eq (by ring)
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      calc Traces.vecNormSq (fun a => coeff p.1 p.2 * (P0 a : ℂ) * (M_op p.1 *ᵥ g_vec p.2) a)
          ≤ ‖coeff p.1 p.2‖ ^ 2 * P_max ^ 2 * Traces.vecNormSq (M_op p.1 *ᵥ g_vec p.2) := by
            unfold Traces.vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP_sq a) (sq_nonneg _)) (sq_nonneg _)
        _ ≤ (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * P_max ^ 2 * ((C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar)) * (P_max ^ 2 * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcf2 (sq_nonneg _)) hM2 (Traces.vecNormSq_nonneg _) (by positivity)
        _ = _ := by ring
    have hsum_p : ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, Traces.vecNormSq (fun a => coeff p.1 p.2 * (P0 a : ℂ) * (M_op p.1 *ᵥ g_vec p.2) a) ≤
        (C_B * T.t ^ (-3 * Freedman.uPar)) * ((C_casc ^ 2 * (H.lam ^ 2 / T.t)) * P_max ^ 4 * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar))) * Sb_f := by
      calc _ ≤ ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, ((C_casc ^ 2 * (H.lam ^ 2 / T.t)) * P_max ^ 4 * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar))) * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 :=
            Finset.sum_le_sum fun p _ => hterm p
        _ = (Z.card : ℝ) * ((C_casc ^ 2 * (H.lam ^ 2 / T.t)) * P_max ^ 4 * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar))) * ∑ z' : {z // z ∈ Z}, ∑ j, F0 (rep z'.1) j * ‖f j‖ ^ 2 := by
            rw [Fintype.sum_prod_type]; dsimp only
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hZ_card (by positivity))
            (hrep_sum (fun p => ∑ j, F0 p j * ‖f j‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
    calc _ ≤ (C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * ((C_B * T.t ^ (-3 * Freedman.uPar)) * ((C_casc ^ 2 * (H.lam ^ 2 / T.t)) * P_max ^ 4 * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar))) * Sb_f) :=
          mul_le_mul hcard hsum_p (Finset.sum_nonneg fun _ _ => Traces.vecNormSq_nonneg _) (by positivity)
      _ = P_max ^ 4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * (H.lam ^ 2 / T.t) *
          (T.t ^ (-6 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar)) * Sb_f := by ring
      _ = _ := by rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 3; ring
  have hoff1_le := hoff_bd (fun z => Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) C_port
    (fun z' j => if j ∈ S then T0 (rep z'.1) j * (P0 j : ℂ) * f j else 0) (fun z => hgram_Z z.1 z.2) hC_any
    (fun z' j => by
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP_sq j) (hF_nn (rep z'.1) j)) (sq_nonneg _)).trans_eq (by ring)
      · simp only [hj, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; have := hF_nn (rep z'.1) j; positivity)
  have hoff2_le := hoff_bd (fun z => (Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)).map (starRingEnd ℂ))
    (fun z z' => star (C_port z z')) (fun z' j => if j ∈ S then star (T0 (rep z'.1) j) * (P0 j : ℂ) * f j else 0)
    (fun z => opNormLe_map_star _ (hgram_Z z.1 z.2)) (fun z z' => by rw [norm_star]; exact hC_any z z')
    (fun z' j => by
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP_sq j) (hF_nn (rep z'.1) j)) (sq_nonneg _)).trans_eq (by ring)
      · simp only [hj, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; have := hF_nn (rep z'.1) j; positivity)
  have hdiag_set : ∀ (U : Finset ({z // z ∈ Z} × {z // z ∈ Z})) (M_c N_2 : ℝ), 0 ≤ M_c → 0 ≤ N_2 →
      (∀ p ∈ U, ‖C_port p.1 p.2‖ ≤ M_c) →
      (∀ z : {z // z ∈ Z}, ((U.filter fun p => p.1 = z).card : ℝ) ≤ N_2) →
      Traces.vecNormSq (fun a => if a ∈ S then ∑ p ∈ U, ((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
        ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re) : ℝ) : ℂ) * f a else 0) ≤
      4 * P_max ^ 2 * (U.card : ℝ) * N_2 * M_c ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * Sb_f := fun U M_c N_2 hMc hN2 hC_U hN2_bd => by
    have hpt : ∀ a ∈ S, ‖∑ p ∈ U, ((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
          ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re) : ℝ) : ℂ) * f a‖ ^ 2 ≤
        (U.card : ℝ) * ∑ p ∈ U, 4 * P_max ^ 2 * M_c ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * F0 (rep p.1.1) a * ‖f a‖ ^ 2 := fun a ha => by
      have ha_act := (Finset.mem_sdiff.mp ((hS_iff a).mp ha).2).1
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun p => ‖((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
        ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re) : ℝ) : ℂ) * f a‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (Nat.cast_nonneg _))
      have hz2_act : p.2.1 ∈ st.curSt.activeSet := by
        have hrv := (hrep_VZ p.2.1 p.2.2).2; have h1 := (hVZ_iff _).mp hrv
        have h2 := ((tilePrestate_portP_bounds hpre (rep p.2.1)).2.2.2.2 h1.2).2
        rwa [(hrep_VZ p.2.1 p.2.2).1] at h2
      have hW_le : ‖∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j‖ ≤ C_cross * (C_G + 3 * C_B) :=
        (hward_Z p.2.1 p.2.2 a).trans (mul_le_mul_of_nonneg_left (add_le_add (hG_bd.1 _ ha_act _ hz2_act) hVZ_t1) hCcr.le)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, mul_pow, mul_pow, sq_abs]
      have hre := Complex.abs_re_le_norm (C_port p.1 p.2 * T0 a (rep p.1.1) * ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j)
      rw [norm_mul, norm_mul] at hre
      have hre2 : |(C_port p.1 p.2 * T0 a (rep p.1.1) * ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re| ^ 2 ≤
          M_c ^ 2 * F0 (rep p.1.1) a * (C_cross ^ 2 * (C_G + 3 * C_B) ^ 2) := by
        have hF_eq : ‖T0 a (rep p.1.1)‖ ^ 2 = F0 (rep p.1.1) a := by rw [hFsym a (rep p.1.1)]; rfl
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hre 2
        rw [mul_pow, mul_pow, hF_eq] at h1
        have hW2 : ‖∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j‖ ^ 2 ≤ C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hW_le 2).trans_eq (mul_pow _ _ 2)
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC_U p hp) 2) (hF_nn _ _)) hW2 (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hF_nn _ _)))
      calc P0 a ^ 2 * (2 ^ 2 * |(C_port p.1 p.2 * T0 a (rep p.1.1) * ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re| ^ 2) * ‖f a‖ ^ 2
          ≤ P_max ^ 2 * (2 ^ 2 * (M_c ^ 2 * F0 (rep p.1.1) a * (C_cross ^ 2 * (C_G + 3 * C_B) ^ 2))) * ‖f a‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hP_sq a) (mul_le_mul_of_nonneg_left hre2 (by norm_num)) (by positivity) (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by ring
    calc Traces.vecNormSq (fun a => if a ∈ S then ∑ p ∈ U, ((P0 a * (-2 * (C_port p.1 p.2 * T0 a (rep p.1.1) *
            ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 (rep p.2.1) j).re) : ℝ) : ℂ) * f a else 0)
        ≤ ∑ a : PortIdx T, (U.card : ℝ) * ∑ p ∈ U, 4 * P_max ^ 2 * M_c ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * F0 (rep p.1.1) a * ‖f a‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => by
            by_cases ha : a ∈ S
            · simp only [ha, ↓reduceIte]; exact hpt a ha
            · simp only [ha, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
              exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (by positivity) (hF_nn _ _)) (sq_nonneg _))
      _ = 4 * P_max ^ 2 * (U.card : ℝ) * M_c ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * ∑ p ∈ U, ∑ a, F0 (rep p.1.1) a * ‖f a‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ 4 * P_max ^ 2 * (U.card : ℝ) * M_c ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * (N_2 * ∑ z : {z // z ∈ Z}, ∑ a, F0 (rep z.1) a * ‖f a‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hN2_bd z) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hrep_sum (fun p => ∑ a, F0 p a * ‖f a‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) hN2) (by positivity)).trans_eq (by ring)
  have hd_unm_le : Traces.vecNormSq d_unm ≤ 4 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * T.t ^ (-9 * Freedman.uPar) * Sb_f := by
    have hU_c : (U_unm.card : ℝ) ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
      have h1 : (U_unm.card : ℝ) ≤ (Z.card : ℝ) ^ 2 := by
        have hnat : U_unm.card ≤ Fintype.card ({z // z ∈ Z} × {z // z ∈ Z}) := Finset.card_le_univ _
        have h2 : (U_unm.card : ℝ) ≤ (Fintype.card ({z // z ∈ Z} × {z // z ∈ Z}) : ℝ) := Nat.cast_le.mpr hnat
        rwa [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, ← sq] at h2
      exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2).trans_eq (by rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring))
    have hN_c : ∀ z : {z // z ∈ Z}, ((U_unm.filter fun p => p.1 = z).card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) := fun z => by
      have hsub : (U_unm.filter fun p => p.1 = z).card ≤ (Finset.univ.image (fun z' : {z // z ∈ Z} => (z, z'))).card :=
        Finset.card_le_card fun p hp => Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp hp).2.symm rfl⟩
      have hle : ((U_unm.filter fun p => p.1 = z).card : ℝ) ≤ (Z.card : ℝ) := by
        exact_mod_cast hsub.trans (Finset.card_image_le.trans (by simp))
      exact hle.trans hZ_card
    refine (hdiag_set U_unm C_casc (C_B * T.t ^ (-3 * Freedman.uPar)) hCc_pos.le (by positivity)
      (fun p hp => hC_unm p.1 p.2 (by have h := (Finset.mem_filter.mp hp).2; tauto)) hN_c).trans ?_
    have hprod : (U_unm.card : ℝ) * (C_B * T.t ^ (-3 * Freedman.uPar)) ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
      calc _ ≤ (C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * (C_B * T.t ^ (-3 * Freedman.uPar)) := mul_le_mul_of_nonneg_right hU_c (by positivity)
        _ = C_B ^ 3 * (T.t ^ (-6 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar)) := by ring
        _ = C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by rw [← Real.rpow_add ht_pos]; congr 2; ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 4 * P_max ^ 2))
      (by positivity : 0 ≤ C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2)) hSb_nn).trans_eq' (by ring) |>.trans_eq (by ring)
  constructor
  · intro hmk_eq
    have hxZ : x ∈ Z := hmk_sub (by rw [hmk_eq]; exact Finset.mem_singleton_self x)
    have hUmk_eq : U_mk = {(⟨x, hxZ⟩, ⟨x, hxZ⟩)} := by
      ext ⟨z, z'⟩; simp [U_mk, hmk_eq, Subtype.ext_iff]
    have hd_mk_e1 : Traces.vecNormSq d_mk ≤
        4 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2 * (H.lam ^ 2 / T.t) * T.t ^ Freedman.sPar * ∑ a, F0 p_bit a * ‖f a‖ ^ 2 := by
      have ht_bu : T.t ^ (Freedman.betaPar * Freedman.uPar) ≤ T.t ^ (Freedman.sPar / 2) :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)
      have ht_3u : T.t ^ (1 - 3 * Freedman.uPar) ≤ T.t ^ (Freedman.sPar / 2) :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.uPar Freedman.sPar; norm_num)
      have hsq_s : (T.t ^ (Freedman.sPar / 2)) ^ 2 = T.t ^ Freedman.sPar := by
        rw [← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
      have hx_act : x ∈ st.curSt.activeSet := by
        have h1 := (hVZ_iff _).mp (hrep_VZ x hxZ).2
        have h2 := ((tilePrestate_portP_bounds hpre (rep x)).2.2.2.2 h1.2).2; rwa [(hrep_VZ x hxZ).1] at h2
      calc Traces.vecNormSq d_mk
          ≤ ∑ a : PortIdx T, (4 * P_max ^ 2 * C_casc ^ 2 * C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2 * (H.lam ^ 2 / T.t) * T.t ^ Freedman.sPar) * (F0 p_bit a * ‖f a‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => by
              dsimp only [d_mk]; by_cases ha : a ∈ S
              · simp only [ha, ↓reduceIte, hUmk_eq, Finset.sum_singleton, hrep_x]
                have ha_actZ := ((hS_iff a).mp ha).2; have ha_act := (Finset.mem_sdiff.mp ha_actZ).1
                have hgt : T.R0 < ResetGeom.torusLinfDist H.L (portSite T a) x := by
                  have hsym_d : ResetGeom.torusLinfDist H.L (portSite T a) x = ResetGeom.torusLinfDist H.L x (portSite T a) := by
                    unfold ResetGeom.torusLinfDist
                    rw [ResetGeom.zmodDist_comm (portSite T a 0), ResetGeom.zmodDist_comm (portSite T a 1), ResetGeom.zmodDist_comm (portSite T a 2)]
                  rw [hsym_d]; exact hdist x (by rw [hmk_eq]; exact Finset.mem_singleton_self x) (portSite T a) ha_actZ
                have hW_far : ‖∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 p_bit j‖ ≤
                    C_cross * (C_pre / P.c_A + 3 * C_B) * T.t ^ (Freedman.sPar / 2) := by
                  dsimp only [p_bit]; rw [← hrep_x]
                  refine (hward_Z x hxZ a).trans ?_
                  have hG1 := (hG_bd.2.1 _ ha_act _ hx_act hgt).trans (mul_le_mul_of_nonneg_left ht_bu (div_nonneg hC_pos.le P.hcA_pos.le))
                  have hV1 := hVZ_t.trans (mul_le_mul_of_nonneg_left ht_3u (by positivity))
                  have hsum_bd : ‖st.fullG (portSite T a) x‖ + ((V_Z.card : ℝ) + 1) * T.t ≤ (C_pre / P.c_A + 3 * C_B) * T.t ^ (Freedman.sPar / 2) := by linarith
                  exact (mul_le_mul_of_nonneg_left hsum_bd hCcr.le).trans_eq (by ring)
                have hcf2 : ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩‖ ^ 2 ≤ C_casc ^ 2 * (H.lam ^ 2 / T.t) := by
                  calc _ ≤ (C_casc * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC_any _ _) 2
                    _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, mul_pow, mul_pow, sq_abs]
                have hre := Complex.abs_re_le_norm (C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ * T0 a p_bit * ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 p_bit j)
                rw [norm_mul, norm_mul] at hre
                have hre2 : |(C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ * T0 a p_bit * ∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 p_bit j).re| ^ 2 ≤
                    (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * F0 p_bit a * (C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2 * T.t ^ Freedman.sPar) := by
                  have hF_eq : ‖T0 a p_bit‖ ^ 2 = F0 p_bit a := by rw [hFsym a p_bit]; rfl
                  have h1 := pow_le_pow_left₀ (abs_nonneg _) hre 2
                  rw [mul_pow, mul_pow, hF_eq] at h1
                  have hW2 : ‖∑ j ∈ Finset.univ \ V_Z, (P0 j : ℂ) * star (T0 a j) * T0 p_bit j‖ ^ 2 ≤ C_cross ^ 2 * (C_pre / P.c_A + 3 * C_B) ^ 2 * T.t ^ Freedman.sPar :=
                    (pow_le_pow_left₀ (norm_nonneg _) hW_far 2).trans_eq (by rw [mul_pow, mul_pow, hsq_s])
                  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hcf2 (hF_nn _ _)) hW2 (sq_nonneg _) (mul_nonneg (by positivity) (hF_nn _ _)))
                exact (mul_le_mul_of_nonneg_right (mul_le_mul (hP_sq a) (mul_le_mul_of_nonneg_left hre2 (by norm_num)) (by positivity) (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
              · simp only [ha, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
                have := hF_nn p_bit a; have := P.hcA_pos; positivity
        _ = _ := by rw [← Finset.mul_sum]
    dsimp only [Base]; linarith [hsplit, hoff1_le, hoff2_le, hd_unm_le, hd_mk_e1]
  · have hd_mk_e2 : Traces.vecNormSq d_mk ≤
        4 * P_max ^ 2 * C_B ^ 3 * C_casc ^ 2 * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2 * (H.lam ^ 2 / T.t) * Sb_f := by
      have hU_c : (U_mk.card : ℝ) ≤ C_B ^ 2 := by
        have hsub : U_mk.card ≤ (mk ×ˢ mk).card := Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1))
          (fun p hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2)
          (fun p1 _ p2 _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
        rw [Finset.card_product] at hsub
        have hle : (U_mk.card : ℝ) ≤ (mk.card : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hsub
        exact hle.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hmk_card 2)
      have hN_c : ∀ z : {z // z ∈ Z}, ((U_mk.filter fun p => p.1 = z).card : ℝ) ≤ C_B := fun z => by
        have hsub : (U_mk.filter fun p => p.1 = z).card ≤ mk.card := Finset.card_le_card_of_injOn (fun p => p.2.1)
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2)
          (fun p1 h1 p2 h2 h => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) (Subtype.ext h))
        exact ((Nat.cast_le (α := ℝ)).mpr hsub).trans hmk_card
      refine (hdiag_set U_mk (C_casc * (H.lam / Real.sqrt T.t)) C_B (by positivity) hCB_pos.le (fun p _ => hC_any p.1 p.2) hN_c).trans ?_
      have hcsq : (C_casc * (H.lam / Real.sqrt T.t)) ^ 2 = C_casc ^ 2 * (H.lam ^ 2 / T.t) := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
      rw [hcsq]
      have hm := mul_le_mul_of_nonneg_right hU_c hCB_pos.le
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * P_max ^ 2))
        (by positivity : 0 ≤ C_casc ^ 2 * (H.lam ^ 2 / T.t) * C_cross ^ 2 * (C_G + 3 * C_B) ^ 2)) hSb_nn).trans_eq' (by ring) |>.trans_eq (by ring)
    dsimp only [Base]; linarith [hsplit, hoff1_le, hoff2_le, hd_unm_le, hd_mk_e2]

/-- Reusable 4-index quadratic weight variance helper for `w_unm`, `w_cross`, and `w_mk (E_2)`. -/
private lemma step_L_var_casc_quad_block {C_pre A_pass : ℝ}
    (hC_pre : 1 ≤ C_pre) {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    {x : Torus3D H.L} {Z : Finset (Torus3D H.L)} {S : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T}
    (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hrep_site : ∀ z ∈ Z, portSite T (rep z) = z)
    (U1 U2 : Finset ({z // z ∈ Z} × {z // z ∈ Z}))
    (A B : {z // z ∈ Z} × {z // z ∈ Z} → ℂ) {M_A M_B N_1 : ℝ}
    (hMA : 0 ≤ M_A) (hMB : 0 ≤ M_B) (hN1 : 0 ≤ N_1)
    (hA : ∀ p ∈ U1, ‖A p‖ ≤ M_A) (hB : ∀ q ∈ U2, ‖B q‖ ≤ M_B)
    (hN1_fst : ∀ z : {z // z ∈ Z}, ((U1.filter fun p => p.1 = z).card : ℝ) ≤ N_1)
    (hN1_snd : ∀ z : {z // z ∈ Z}, ((U1.filter fun p => p.2 = z).card : ℝ) ≤ N_1)
    (f : PortIdx T → ℂ) :
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let P_max := P.C_r / P.c_A
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    let Sb_f := ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2
    let w : PortIdx T → PortIdx T → ℝ := fun a j =>
      if a ∈ S ∧ j ∈ S then
        P0 a * P0 j * (∑ p ∈ U1, ∑ q ∈ U2, A p * star (B q) *
          (T0 a (rep p.1.1) * star (T0 a (rep q.1.1))) * (T0 (rep p.2.1) j * star (T0 (rep q.2.1) j))).re
      else 0
    Traces.vecNormSq (fun a => ∑ j : PortIdx T, (w a j : ℂ) * (f a - f j)) ≤
      4 * P_max ^ 4 * M_A ^ 2 * M_B ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t *
        ((U1.card : ℝ) * (U2.card : ℝ) ^ 2 * N_1) * Sb_f := by
  intro T0 F0 P0 P_max C_row B_x Sb_f w
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) j
  have hFsym : ∀ a j, F0 j a = F0 a j := fun a j => by unfold F0 TrialUpdates.entryF; rw [hTsym a j]
  have hF_nn : ∀ u v, 0 ≤ F0 u v := fun _ _ => sq_nonneg _
  have hT_pt : ∀ u v, ‖T0 u v‖ ≤ C_pre * Real.sqrt T.t := fun u v => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 u v))]
    exact (Real.sqrt_le_sqrt (her.1 u v)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hP_le : ∀ u, |P0 u| ≤ P_max := fun u => by
    rw [abs_of_nonneg (tilePrestate_portP_bounds hpre u).2.2.1]; exact (tilePrestate_portP_bounds hpre u).2.2.2.1
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun a b h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [hrep_site a.1 a.2, hrep_site b.1 b.2] at hs)
  have hrep_sum : ∀ g : PortIdx T → ℝ, (∀ p, 0 ≤ g p) → ∑ z : {z // z ∈ Z}, g (rep z.1) ≤ ∑ p ∈ B_x, g p := fun g hg => by
    rw [← Finset.sum_image (g := fun z : {z // z ∈ Z} => rep z.1) (fun a _ b _ h => hrep_inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hg p)
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrep_site z.1 z.2]; exact hZ_ball z.1 z.2⟩
  have hcs_TT : ∀ u v : PortIdx T, ∑ j : PortIdx T, ‖T0 u j‖ * ‖T0 v j‖ ≤ C_row := fun u v => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖T0 u j‖) (fun j => ‖T0 v j‖)
    exact le_of_sq_le_sq (hcs.trans (by rw [sq]; exact mul_le_mul (her.2.2.1 u) (her.2.2.1 v) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCrow_pos.le)) hCrow_pos.le
  have hcs_TTf : ∀ u v : PortIdx T, (∑ j : PortIdx T, ‖T0 u j‖ * ‖T0 v j‖ * ‖f j‖) ^ 2 ≤ C_row * ∑ j, F0 u j * ‖f j‖ ^ 2 := fun u v => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖T0 v j‖) (fun j => ‖T0 u j‖ * ‖f j‖)
    have hl : ∑ j : PortIdx T, ‖T0 v j‖ * (‖T0 u j‖ * ‖f j‖) = ∑ j, ‖T0 u j‖ * ‖T0 v j‖ * ‖f j‖ := Finset.sum_congr rfl fun _ _ => by ring
    rw [hl] at hcs
    have hr : ∑ j : PortIdx T, (‖T0 u j‖ * ‖f j‖) ^ 2 = ∑ j, F0 u j * ‖f j‖ ^ 2 := Finset.sum_congr rfl fun _ _ => mul_pow _ _ 2
    rw [hr] at hcs; exact hcs.trans (mul_le_mul_of_nonneg_right (her.2.2.1 v) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  set K_mab : ℝ := P_max ^ 2 * M_A * M_B
  have hKmab_nn : 0 ≤ K_mab := by positivity
  have hw_abs : ∀ a j : PortIdx T, |w a j| ≤
      K_mab * ∑ p ∈ U1, ∑ q ∈ U2, ‖T0 a (rep p.1.1)‖ * ‖T0 a (rep q.1.1)‖ * (‖T0 (rep p.2.1) j‖ * ‖T0 (rep q.2.1) j‖) := fun a j => by
    dsimp only [w, K_mab]; split_ifs
    · rw [abs_mul, abs_mul]
      have hPP : |P0 a| * |P0 j| ≤ P_max ^ 2 := by rw [sq]; exact mul_le_mul (hP_le a) (hP_le j) (abs_nonneg _) hPmax_pos.le
      have hs : |(∑ p ∈ U1, ∑ q ∈ U2, A p * star (B q) * (T0 a (rep p.1.1) * star (T0 a (rep q.1.1))) * (T0 (rep p.2.1) j * star (T0 (rep q.2.1) j))).re| ≤
          M_A * M_B * ∑ p ∈ U1, ∑ q ∈ U2, ‖T0 a (rep p.1.1)‖ * ‖T0 a (rep q.1.1)‖ * (‖T0 (rep p.2.1) j‖ * ‖T0 (rep q.2.1) j‖) := by
        refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
        simp only [norm_mul, norm_star]
        have hAB : ‖A p‖ * ‖B q‖ ≤ M_A * M_B := mul_le_mul (hA p hp) (hB q hq) (norm_nonneg _) hMA
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
      exact (mul_le_mul hPP hs (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    · rw [abs_zero]; positivity
  have hdiag : ∑ a : PortIdx T, (∑ j : PortIdx T, |w a j|) ^ 2 * ‖f a‖ ^ 2 ≤
      P_max ^ 4 * M_A ^ 2 * M_B ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t * ((U1.card : ℝ) * (U2.card : ℝ) ^ 2 * N_1) * Sb_f := by
    have hrow : ∀ a : PortIdx T, ∑ j : PortIdx T, |w a j| ≤
        K_mab * C_pre * C_row * Real.sqrt T.t * ∑ p ∈ U1, ∑ _q ∈ U2, ‖T0 a (rep p.1.1)‖ := fun a => by
      calc ∑ j, |w a j| ≤ ∑ j, K_mab * ∑ p ∈ U1, ∑ q ∈ U2, ‖T0 a (rep p.1.1)‖ * ‖T0 a (rep q.1.1)‖ * (‖T0 (rep p.2.1) j‖ * ‖T0 (rep q.2.1) j‖) :=
            Finset.sum_le_sum fun j _ => hw_abs a j
        _ = K_mab * ∑ p ∈ U1, ∑ q ∈ U2, ‖T0 a (rep p.1.1)‖ * ‖T0 a (rep q.1.1)‖ * ∑ j, ‖T0 (rep p.2.1) j‖ * ‖T0 (rep q.2.1) j‖ := by
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
        _ ≤ K_mab * ∑ p ∈ U1, ∑ _q ∈ U2, ‖T0 a (rep p.1.1)‖ * (C_pre * Real.sqrt T.t) * C_row :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
              mul_le_mul (mul_le_mul_of_nonneg_left (hT_pt a (rep q.1.1)) (norm_nonneg _)) (hcs_TT _ _) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)) hKmab_nn
        _ = _ := by simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hrow2 : ∀ a : PortIdx T, (∑ j, |w a j|) ^ 2 ≤
        P_max ^ 4 * M_A ^ 2 * M_B ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t * ((U1.card : ℝ) * (U2.card : ℝ) ^ 2) * ∑ p ∈ U1, F0 (rep p.1.1) a := fun a => by
      have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hrow a) 2
      have hsq : (∑ p ∈ U1, ∑ _q ∈ U2, ‖T0 a (rep p.1.1)‖) ^ 2 ≤ ((U1.card : ℝ) * (U2.card : ℝ) ^ 2) * ∑ p ∈ U1, F0 (rep p.1.1) a := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_pow]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq U1 (fun _ => (1 : ℝ)) (fun p => ‖T0 a (rep p.1.1)‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hr : ∑ p ∈ U1, ‖T0 a (rep p.1.1)‖ ^ 2 = ∑ p ∈ U1, F0 (rep p.1.1) a :=
          Finset.sum_congr rfl fun p _ => by dsimp only [F0, TrialUpdates.entryF]; rw [hTsym a (rep p.1.1)]
        rw [hr] at hcs; exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by ring)
      exact h1.trans (by
        dsimp only [K_mab]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht_pos.le]
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
    calc ∑ a, (∑ j, |w a j|) ^ 2 * ‖f a‖ ^ 2
        ≤ P_max ^ 4 * M_A ^ 2 * M_B ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t * ((U1.card : ℝ) * (U2.card : ℝ) ^ 2) * ∑ p ∈ U1, ∑ a, F0 (rep p.1.1) a * ‖f a‖ ^ 2 := by
          calc _ ≤ ∑ a, (P_max ^ 4 * M_A ^ 2 * M_B ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t * ((U1.card : ℝ) * (U2.card : ℝ) ^ 2) * ∑ p ∈ U1, F0 (rep p.1.1) a) * ‖f a‖ ^ 2 :=
                Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hrow2 a) (sq_nonneg _)
            _ = _ := by simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ ≤ P_max ^ 4 * M_A ^ 2 * M_B ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t * ((U1.card : ℝ) * (U2.card : ℝ) ^ 2) * (N_1 * Sb_f) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          calc _ ≤ ∑ z : {z // z ∈ Z}, N_1 * ∑ a, F0 (rep z.1) a * ‖f a‖ ^ 2 := Finset.sum_le_sum fun z _ => by
                rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (hN1_fst z) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
            _ = N_1 * ∑ z : {z // z ∈ Z}, ∑ a, F0 (rep z.1) a * ‖f a‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ N_1 * Sb_f := mul_le_mul_of_nonneg_left (hrep_sum (fun p => ∑ a, F0 p a * ‖f a‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) hN1
      _ = _ := by ring
  have hoff : ∑ a : PortIdx T, (∑ j : PortIdx T, |w a j| * ‖f j‖) ^ 2 ≤
      P_max ^ 4 * M_A ^ 2 * M_B ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t * ((U1.card : ℝ) * (U2.card : ℝ) ^ 2 * N_1) * Sb_f := by
    have hpt : ∀ a : PortIdx T, (∑ j : PortIdx T, |w a j| * ‖f j‖) ^ 2 ≤
        K_mab ^ 2 * ((U1.card : ℝ) * (U2.card : ℝ)) * C_row *
          ∑ p ∈ U1, ∑ q ∈ U2, (F0 a (rep p.1.1) * F0 a (rep q.1.1)) * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 := fun a => by
      have h1 : ∑ j, |w a j| * ‖f j‖ ≤ K_mab * ∑ p ∈ U1, ∑ q ∈ U2,
          (‖T0 a (rep p.1.1)‖ * ‖T0 a (rep q.1.1)‖) * ∑ j, ‖T0 (rep p.2.1) j‖ * ‖T0 (rep q.2.1) j‖ * ‖f j‖ := by
        calc _ ≤ ∑ j, K_mab * ((∑ p ∈ U1, ∑ q ∈ U2, ‖T0 a (rep p.1.1)‖ * ‖T0 a (rep q.1.1)‖ * (‖T0 (rep p.2.1) j‖ * ‖T0 (rep q.2.1) j‖)) * ‖f j‖) :=
              Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (hw_abs a j) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
          _ = K_mab * ∑ p ∈ U1, ∑ q ∈ U2, (‖T0 a (rep p.1.1)‖ * ‖T0 a (rep q.1.1)‖) * ∑ j, ‖T0 (rep p.2.1) j‖ * ‖T0 (rep q.2.1) j‖ * ‖f j‖ := by
              rw [← Finset.mul_sum]; congr 1
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) h1 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (U1 ×ˢ U2) (fun _ => (1 : ℝ)) (fun pq =>
        (‖T0 a (rep pq.1.1.1)‖ * ‖T0 a (rep pq.2.1.1)‖) * ∑ j, ‖T0 (rep pq.1.2.1) j‖ * ‖T0 (rep pq.2.2.1) j‖ * ‖f j‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul, Finset.sum_product] at hcs
      have hinner : ∑ p ∈ U1, ∑ q ∈ U2, ((‖T0 a (rep p.1.1)‖ * ‖T0 a (rep q.1.1)‖) * ∑ j, ‖T0 (rep p.2.1) j‖ * ‖T0 (rep q.2.1) j‖ * ‖f j‖) ^ 2 ≤
          C_row * ∑ p ∈ U1, ∑ q ∈ U2, (F0 a (rep p.1.1) * F0 a (rep q.1.1)) * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ => ?_
        rw [mul_pow, mul_pow]
        exact (mul_le_mul_of_nonneg_left (hcs_TTf (rep p.2.1) (rep q.2.1)) (mul_nonneg (hF_nn _ _) (hF_nn _ _))).trans_eq (by ring)
      rw [mul_pow] at h2
      exact h2.trans ((mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hinner (by positivity))) (sq_nonneg _)).trans_eq (by ring))
    have hK2 : K_mab ^ 2 = P_max ^ 4 * M_A ^ 2 * M_B ^ 2 := by dsimp only [K_mab]; ring
    calc ∑ a, (∑ j, |w a j| * ‖f j‖) ^ 2
        ≤ K_mab ^ 2 * ((U1.card : ℝ) * (U2.card : ℝ)) * C_row *
          ∑ p ∈ U1, ∑ q ∈ U2, (∑ a, F0 a (rep p.1.1) * F0 a (rep q.1.1)) * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 := by
          calc _ ≤ ∑ a, K_mab ^ 2 * ((U1.card : ℝ) * (U2.card : ℝ)) * C_row *
                ∑ p ∈ U1, ∑ q ∈ U2, (F0 a (rep p.1.1) * F0 a (rep q.1.1)) * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 := Finset.sum_le_sum fun a _ => hpt a
            _ = _ := by
                rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
      _ ≤ K_mab ^ 2 * ((U1.card : ℝ) * (U2.card : ℝ)) * C_row *
          ∑ p ∈ U1, ∑ _q ∈ U2, (C_pre ^ 2 * C_row * T.t) * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
          calc ∑ a, F0 a (rep p.1.1) * F0 a (rep q.1.1) ≤ ∑ a, (C_pre ^ 2 * T.t) * F0 (rep p.1.1) a :=
                Finset.sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (her.1 a (rep q.1.1)) (hF_nn a (rep p.1.1))).trans_eq (by rw [hFsym a (rep p.1.1)]; ring)
            _ = (C_pre ^ 2 * T.t) * ∑ a, F0 (rep p.1.1) a := (Finset.mul_sum _ _ _).symm
            _ ≤ C_pre ^ 2 * C_row * T.t := (mul_le_mul_of_nonneg_left (her.2.2.1 _) (by positivity)).trans_eq (by ring)
      _ ≤ P_max ^ 4 * M_A ^ 2 * M_B ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t * ((U1.card : ℝ) * (U2.card : ℝ) ^ 2) * (N_1 * Sb_f) := by
          have hrw : K_mab ^ 2 * ((U1.card : ℝ) * (U2.card : ℝ)) * C_row *
              ∑ p ∈ U1, ∑ _q ∈ U2, (C_pre ^ 2 * C_row * T.t) * ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 =
            P_max ^ 4 * M_A ^ 2 * M_B ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t * ((U1.card : ℝ) * (U2.card : ℝ) ^ 2) * ∑ p ∈ U1, ∑ j, F0 (rep p.2.1) j * ‖f j‖ ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hK2]; ring
          rw [hrw]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          calc _ ≤ ∑ z : {z // z ∈ Z}, N_1 * ∑ j, F0 (rep z.1) j * ‖f j‖ ^ 2 := Finset.sum_le_sum fun z _ => by
                rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (hN1_snd z) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
            _ = N_1 * ∑ z : {z // z ∈ Z}, ∑ j, F0 (rep z.1) j * ‖f j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ N_1 * Sb_f := mul_le_mul_of_nonneg_left (hrep_sum (fun p => ∑ j, F0 p j * ‖f j‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) hN1
      _ = _ := by ring
  have hsplit : Traces.vecNormSq (fun a => ∑ j : PortIdx T, (w a j : ℂ) * (f a - f j)) ≤
      2 * (∑ a, (∑ j, |w a j|) ^ 2 * ‖f a‖ ^ 2) + 2 * (∑ a, (∑ j, |w a j| * ‖f j‖) ^ 2) := by
    unfold Traces.vecNormSq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have htri : ‖∑ j : PortIdx T, (w a j : ℂ) * (f a - f j)‖ ≤ (∑ j, |w a j|) * ‖f a‖ + ∑ j, |w a j| * ‖f j‖ := by
      calc _ ≤ ∑ j, |w a j| * (‖f a‖ + ‖f j‖) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _))
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [← mul_pow]
    nlinarith only [hsq, sq_nonneg ((∑ j, |w a j|) * ‖f a‖ - ∑ j, |w a j| * ‖f j‖)]
  linarith

/-- Pointwise cascade `w_quad` variance bound (`E_1 \ E_2` marked singleton and universal `E_2`). -/
lemma step_L_var_casc_pt_quad {C_pre A_pass C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam_nn : 0 ≤ H.lam)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)} {S : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hmk_sub : mk ⊆ Z) (hmk_card : (mk.card : ℝ) ≤ C_B)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_x : rep x = bitPortOf T x hx_Q0) (hrep_site : ∀ z ∈ Z, portSite T (rep z) = z)
    (hS_actZ : ∀ u ∈ S, portSite T u ∈ st.curSt.activeSet \ Z)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    (hmkT : ∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ mk,
      ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar))
    (f : PortIdx T → ℂ) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let P_max := P.C_r / P.c_A
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    let Sb_f := ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2
    let S_c : PortIdx T → PortIdx T → ℂ := fun a j =>
      ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) j
    let w_quad : PortIdx T → PortIdx T → ℝ := fun a j => if a ∈ S ∧ j ∈ S then P0 a * P0 j * ‖S_c a j‖ ^ 2 else 0
    let V_quad := Traces.vecNormSq (fun a => ∑ j : PortIdx T, (w_quad a j : ℂ) * (f a - f j))
    let Q_base := (12 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * T.t ^ (1 - 21 * Freedman.uPar) +
      48 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * H.lam ^ 2 * T.t ^ (-12 * Freedman.uPar)) * Sb_f
    (mk = {x} → V_quad ≤ Q_base + 6 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) *
      (H.lam ^ 4 / T.t ^ 2) * T.t ^ (1 + Freedman.sPar) * TrialUpdates.localEdgeEnergy F0 f p_bit) ∧
    (V_quad ≤ Q_base + 12 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * (H.lam ^ 4 / T.t) * Sb_f) := by
  intro p_bit T0 F0 P0 P_max C_row C_H B_x Sb_f S_c w_quad V_quad Q_base
  classical
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hCc_pos : 0 < C_casc := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCH_pos : 0 < C_H := by positivity
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) j
  have hFsym : ∀ a j, F0 j a = F0 a j := fun a j => by unfold F0 TrialUpdates.entryF; rw [hTsym a j]
  have hF_nn : ∀ u v, 0 ≤ F0 u v := fun _ _ => sq_nonneg _
  have hP_le : ∀ u, |P0 u| ≤ P_max := fun u => by
    rw [abs_of_nonneg (tilePrestate_portP_bounds hpre u).2.2.1]; exact (tilePrestate_portP_bounds hpre u).2.2.2.1
  have hSb_nn : 0 ≤ Sb_f := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  set U_mk : Finset ({z // z ∈ Z} × {z // z ∈ Z}) := Finset.univ.filter fun p => p.1.1 ∈ mk ∧ p.2.1 ∈ mk
  set U_unm : Finset ({z // z ∈ Z} × {z // z ∈ Z}) := Finset.univ.filter fun p => ¬(p.1.1 ∈ mk ∧ p.2.1 ∈ mk)
  have hUunm_c : (U_unm.card : ℝ) ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
    have h1 : (U_unm.card : ℝ) ≤ (Z.card : ℝ) ^ 2 := by
      have hnat : U_unm.card ≤ Fintype.card ({z // z ∈ Z} × {z // z ∈ Z}) := Finset.card_le_univ _
      have h2 : (U_unm.card : ℝ) ≤ (Fintype.card ({z // z ∈ Z} × {z // z ∈ Z}) : ℝ) := Nat.cast_le.mpr hnat
      rwa [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, ← sq] at h2
    exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2).trans_eq (by rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring))
  have hUmk_c : (U_mk.card : ℝ) ≤ C_B ^ 2 := by
    have hsub : U_mk.card ≤ (mk ×ˢ mk).card := Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1))
      (fun p hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2)
      (fun p1 _ p2 _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    rw [Finset.card_product] at hsub
    have hle : (U_mk.card : ℝ) ≤ (mk.card : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hsub
    exact hle.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hmk_card 2)
  have hNunm_fst : ∀ z : {z // z ∈ Z}, ((U_unm.filter fun p => p.1 = z).card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) := fun z => by
    have hsub : (U_unm.filter fun p => p.1 = z).card ≤ (Finset.univ.image (fun z' : {z // z ∈ Z} => (z, z'))).card :=
      Finset.card_le_card fun p hp => Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp hp).2.symm rfl⟩
    exact ((Nat.cast_le (α := ℝ)).mpr (hsub.trans (Finset.card_image_le.trans (by simp)))).trans hZ_card
  have hNunm_snd : ∀ z : {z // z ∈ Z}, ((U_unm.filter fun p => p.2 = z).card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) := fun z => by
    have hsub : (U_unm.filter fun p => p.2 = z).card ≤ (Finset.univ.image (fun z' : {z // z ∈ Z} => (z', z))).card :=
      Finset.card_le_card fun p hp => Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2.symm⟩
    exact ((Nat.cast_le (α := ℝ)).mpr (hsub.trans (Finset.card_image_le.trans (by simp)))).trans hZ_card
  have hNmk_fst : ∀ z : {z // z ∈ Z}, ((U_mk.filter fun p => p.1 = z).card : ℝ) ≤ C_B := fun z => by
    have hsub : (U_mk.filter fun p => p.1 = z).card ≤ mk.card := Finset.card_le_card_of_injOn (fun p => p.2.1)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2)
      (fun p1 h1 p2 h2 h => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) (Subtype.ext h))
    exact ((Nat.cast_le (α := ℝ)).mpr hsub).trans hmk_card
  have hNmk_snd : ∀ z : {z // z ∈ Z}, ((U_mk.filter fun p => p.2 = z).card : ℝ) ≤ C_B := fun z => by
    have hsub : (U_mk.filter fun p => p.2 = z).card ≤ mk.card := Finset.card_le_card_of_injOn (fun p => p.1.1)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1)
      (fun p1 h1 p2 h2 h => Prod.ext (Subtype.ext h) ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
    exact ((Nat.cast_le (α := ℝ)).mpr hsub).trans hmk_card
  let w_mk : PortIdx T → PortIdx T → ℝ := fun a j => if a ∈ S ∧ j ∈ S then
    P0 a * P0 j * (∑ p ∈ U_mk, ∑ q ∈ U_mk, C_port p.1 p.2 * star (C_port q.1 q.2) *
      (T0 a (rep p.1.1) * star (T0 a (rep q.1.1))) * (T0 (rep p.2.1) j * star (T0 (rep q.2.1) j))).re else 0
  let w_cr : PortIdx T → PortIdx T → ℝ := fun a j => if a ∈ S ∧ j ∈ S then
    P0 a * P0 j * (∑ p ∈ U_mk, ∑ q ∈ U_unm, C_port p.1 p.2 * star (C_port q.1 q.2) *
      (T0 a (rep p.1.1) * star (T0 a (rep q.1.1))) * (T0 (rep p.2.1) j * star (T0 (rep q.2.1) j))).re else 0
  let w_un : PortIdx T → PortIdx T → ℝ := fun a j => if a ∈ S ∧ j ∈ S then
    P0 a * P0 j * (∑ p ∈ U_unm, ∑ q ∈ U_unm, C_port p.1 p.2 * star (C_port q.1 q.2) *
      (T0 a (rep p.1.1) * star (T0 a (rep q.1.1))) * (T0 (rep p.2.1) j * star (T0 (rep q.2.1) j))).re else 0
  have hwq_eq : ∀ a j, w_quad a j = w_mk a j + 2 * w_cr a j + w_un a j := fun a j => by
    dsimp only [w_quad, w_mk, w_cr, w_un]; split_ifs
    · set s1 : ℂ := ∑ p ∈ U_mk, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) j
      set s2 : ℂ := ∑ p ∈ U_unm, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) j
      have hSc : S_c a j = s1 + s2 := by
        dsimp only [S_c, s1, s2, U_mk, U_unm]
        rw [Finset.sum_filter_add_sum_filter_not, Fintype.sum_prod_type]
      have hmul_ex : ∀ (U V : Finset ({z // z ∈ Z} × {z // z ∈ Z})),
          (∑ p ∈ U, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) j) *
          star (∑ q ∈ V, C_port q.1 q.2 * T0 a (rep q.1.1) * T0 (rep q.2.1) j) =
          ∑ p ∈ U, ∑ q ∈ V, C_port p.1 p.2 * star (C_port q.1 q.2) *
            (T0 a (rep p.1.1) * star (T0 a (rep q.1.1))) * (T0 (rep p.2.1) j * star (T0 (rep q.2.1) j)) := fun U V => by
        rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by simp only [star_mul]; ring
      have hn : ‖s1 + s2‖ ^ 2 = (s1 * star s1).re + 2 * (s1 * star s2).re + (s2 * star s2).re := by
        have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [h1 (s1 + s2), star_add, mul_add, add_mul, add_mul, Complex.add_re, Complex.add_re, Complex.add_re]
        have hcj : (s2 * star s1).re = (s1 * star s2).re := by
          rw [← Complex.conj_re (s2 * star s1), ← Complex.star_def, star_mul, star_star, mul_comm]
        linarith
      rw [hSc, hn, hmul_ex U_mk U_mk, hmul_ex U_mk U_unm, hmul_ex U_unm U_unm]; ring
    · ring
  have hVq_split : V_quad ≤ 3 * Traces.vecNormSq (fun a => ∑ j, (w_mk a j : ℂ) * (f a - f j)) +
      12 * Traces.vecNormSq (fun a => ∑ j, (w_cr a j : ℂ) * (f a - f j)) +
      3 * Traces.vecNormSq (fun a => ∑ j, (w_un a j : ℂ) * (f a - f j)) := by
    unfold V_quad Traces.vecNormSq
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have heq : ∑ j, (w_quad a j : ℂ) * (f a - f j) =
        (∑ j, (w_mk a j : ℂ) * (f a - f j)) + (2 : ℂ) * (∑ j, (w_cr a j : ℂ) * (f a - f j)) + ∑ j, (w_un a j : ℂ) * (f a - f j) := by
      simp_rw [hwq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [heq]
    have htri : ‖(∑ j, (w_mk a j : ℂ) * (f a - f j)) + (2 : ℂ) * (∑ j, (w_cr a j : ℂ) * (f a - f j)) + ∑ j, (w_un a j : ℂ) * (f a - f j)‖ ≤
        ‖∑ j, (w_mk a j : ℂ) * (f a - f j)‖ + 2 * ‖∑ j, (w_cr a j : ℂ) * (f a - f j)‖ + ‖∑ j, (w_un a j : ℂ) * (f a - f j)‖ := by
      have h1 := norm_add_le ((∑ j, (w_mk a j : ℂ) * (f a - f j)) + (2 : ℂ) * (∑ j, (w_cr a j : ℂ) * (f a - f j))) (∑ j, (w_un a j : ℂ) * (f a - f j))
      have h2 := norm_add_le (∑ j, (w_mk a j : ℂ) * (f a - f j)) ((2 : ℂ) * (∑ j, (w_cr a j : ℂ) * (f a - f j)))
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h2; linarith
    have h3 : ∀ x1 x2 x3 : ℝ, (x1 + 2 * x2 + x3) ^ 2 ≤ 3 * x1 ^ 2 + 12 * x2 ^ 2 + 3 * x3 ^ 2 := fun x1 x2 x3 => by
      nlinarith only [sq_nonneg (x1 - 2 * x2), sq_nonneg (2 * x2 - x3), sq_nonneg (x1 - x3)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (h3 _ _ _)
  have hVun : Traces.vecNormSq (fun a => ∑ j, (w_un a j : ℂ) * (f a - f j)) ≤
      4 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * T.t ^ (1 - 21 * Freedman.uPar) * Sb_f := by
    refine (step_L_var_casc_quad_block hC_pre hpre ht1 hZ_ball hrep_site U_unm U_unm
      (fun p => C_port p.1 p.2) (fun q => C_port q.1 q.2) hCc_pos.le hCc_pos.le (by positivity)
      (fun p hp => hC_unm p.1 p.2 (by have h := (Finset.mem_filter.mp hp).2; tauto))
      (fun q hq => hC_unm q.1 q.2 (by have h := (Finset.mem_filter.mp hq).2; tauto)) hNunm_fst hNunm_snd f).trans ?_
    have hc_le : (U_unm.card : ℝ) * (U_unm.card : ℝ) ^ 2 * (C_B * T.t ^ (-3 * Freedman.uPar)) ≤ C_B ^ 7 * T.t ^ (-21 * Freedman.uPar) := by
      have h2 : (U_unm.card : ℝ) ^ 2 ≤ C_B ^ 4 * T.t ^ (-12 * Freedman.uPar) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hUunm_c 2).trans_eq (by rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring)
      calc _ ≤ (C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * (C_B ^ 4 * T.t ^ (-12 * Freedman.uPar)) * (C_B * T.t ^ (-3 * Freedman.uPar)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hUunm_c h2 (sq_nonneg _) (by positivity)) (by positivity)
        _ = C_B ^ 7 * (T.t ^ (-6 * Freedman.uPar) * T.t ^ (-12 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar)) := by ring
        _ = C_B ^ 7 * T.t ^ (-21 * Freedman.uPar) := by rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 2; ring
    have hteq : T.t * T.t ^ (-21 * Freedman.uPar) = T.t ^ (1 - 21 * Freedman.uPar) := by
      conv_lhs => lhs; rw [← Real.rpow_one T.t]
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ 4 * P_max ^ 4 * C_casc ^ 2 * C_casc ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t)) hSb_nn).trans_eq (by rw [← hteq]; ring)
  have hVcr : Traces.vecNormSq (fun a => ∑ j, (w_cr a j : ℂ) * (f a - f j)) ≤
      4 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * H.lam ^ 2 * T.t ^ (-12 * Freedman.uPar) * Sb_f := by
    refine (step_L_var_casc_quad_block hC_pre hpre ht1 hZ_ball hrep_site U_mk U_unm
      (fun p => C_port p.1 p.2) (fun q => C_port q.1 q.2) (by positivity) hCc_pos.le hCB_pos.le
      (fun p _ => hC_any p.1 p.2) (fun q hq => hC_unm q.1 q.2 (by have h := (Finset.mem_filter.mp hq).2; tauto)) hNmk_fst hNmk_snd f).trans ?_
    have hc_le : (U_mk.card : ℝ) * (U_unm.card : ℝ) ^ 2 * C_B ≤ C_B ^ 7 * T.t ^ (-12 * Freedman.uPar) := by
      have h2 : (U_unm.card : ℝ) ^ 2 ≤ C_B ^ 4 * T.t ^ (-12 * Freedman.uPar) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hUunm_c 2).trans_eq (by rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hUmk_c h2 (sq_nonneg _) (by positivity)) hCB_pos.le).trans_eq (by ring)
    have hcsq : (C_casc * (H.lam / Real.sqrt T.t)) ^ 2 = C_casc ^ 2 * (H.lam ^ 2 / T.t) := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
    rw [hcsq]
    have hct : (H.lam ^ 2 / T.t) * T.t = H.lam ^ 2 := div_mul_cancel₀ _ ht_pos.ne'
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ 4 * P_max ^ 4 * (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * C_casc ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t)) hSb_nn).trans_eq (by
      calc 4 * P_max ^ 4 * (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * C_casc ^ 2 * C_pre ^ 2 * C_row ^ 2 * T.t * (C_B ^ 7 * T.t ^ (-12 * Freedman.uPar)) * Sb_f
          = 4 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * ((H.lam ^ 2 / T.t) * T.t) * T.t ^ (-12 * Freedman.uPar) * Sb_f := by ring
        _ = _ := by rw [hct])
  constructor
  · intro hmk_eq
    have hxZ : x ∈ Z := hmk_sub (by rw [hmk_eq]; exact Finset.mem_singleton_self x)
    have hUmk_eq : U_mk = {(⟨x, hxZ⟩, ⟨x, hxZ⟩)} := by
      ext ⟨z, z'⟩; simp [U_mk, hmk_eq, Subtype.ext_iff]
    have hVmk_e1 : Traces.vecNormSq (fun a => ∑ j, (w_mk a j : ℂ) * (f a - f j)) ≤
        2 * P_max ^ 4 * C_casc ^ 4 * (C_row + 1) ^ 2 * (C_pre ^ 2 + C_H) * (H.lam ^ 4 / T.t ^ 2) * T.t ^ (1 + Freedman.sPar) * TrialUpdates.localEdgeEnergy F0 f p_bit := by
      have hwmk_eq : ∀ a j, w_mk a j = if a ∈ S ∧ j ∈ S then ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩‖ ^ 2 * (P0 a * P0 j * F0 a p_bit * F0 j p_bit) else 0 := fun a j => by
        dsimp only [w_mk]; split_ifs
        · rw [hUmk_eq, Finset.sum_singleton, Finset.sum_singleton, hrep_x]
          have h1 : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h1, h1, h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
            show ‖T0 p_bit j‖ ^ 2 = F0 j p_bit by dsimp only [F0, TrialUpdates.entryF]; rw [hTsym p_bit j]]
          unfold F0 TrialUpdates.entryF; ring
        · rfl
      have hC4 : ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩‖ ^ 4 ≤ C_casc ^ 4 * (H.lam ^ 4 / T.t ^ 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC_any ⟨x, hxZ⟩ ⟨x, hxZ⟩) 4
        have hsq : (Real.sqrt T.t) ^ 4 = T.t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht_pos.le]
        exact h1.trans_eq (by rw [mul_pow, div_pow, hsq])
      have hFsup : ∀ i ∈ S, F0 i p_bit ≤ C_pre ^ 2 * T.t ^ (1 + 2 * Freedman.betaPar * Freedman.uPar) := fun i hi => by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hmkT i (hS_actZ i hi) x (by rw [hmk_eq]; exact Finset.mem_singleton_self x)) 2
        rw [hrep_x] at h1
        exact h1.trans_eq (by
          rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le, mul_assoc]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one T.t]
          rw [← Real.rpow_add ht_pos]; congr 1; push_cast; ring)
      have hmq := TrialUpdates.main_quadratic_L_output_and_norms F0 hF_nn P0 f S p_bit
        (P_max := P_max) (C_row := C_row) (H_bd := C_H * T.t ^ (1 + Freedman.deltaPar))
        (F_sup := C_pre ^ 2 * T.t ^ (1 + 2 * Freedman.betaPar * Freedman.uPar))
        hPmax_pos.le hCrow_pos.le (by positivity) (by positivity) hP_le
        (by rw [show (∑ j, F0 j p_bit) = ∑ v, F0 p_bit v from Finset.sum_congr rfl fun j _ => hFsym p_bit j]; exact her.2.2.1 p_bit)
        (by rw [show (∑ i, F0 i p_bit ^ 2) = ∑ v, F0 p_bit v ^ 2 from Finset.sum_congr rfl fun i _ => by rw [hFsym p_bit i]]; exact her.2.2.2 p_bit) hFsup
      have hsqCr : Real.sqrt C_row ≤ C_row + 1 := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith only [hCrow_pos])
      have hE_nn : 0 ≤ TrialUpdates.localEdgeEnergy F0 f p_bit := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have htb : T.t ^ (1 + 2 * Freedman.betaPar * Freedman.uPar) ≤ T.t ^ (1 + Freedman.sPar) :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)
      have htd : T.t ^ (1 + Freedman.deltaPar) ≤ T.t ^ (1 + Freedman.sPar) :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.sPar; norm_num)
      calc Traces.vecNormSq (fun a => ∑ j, (w_mk a j : ℂ) * (f a - f j))
          = ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩‖ ^ 4 * ∑ a ∈ S, ‖∑ j ∈ S, ((P0 a * P0 j * F0 a p_bit * F0 j p_bit : ℝ) : ℂ) * (f a - f j)‖ ^ 2 := by
            dsimp only [Traces.vecNormSq]; rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by
              have h0 : ∑ j, (w_mk a j : ℂ) * (f a - f j) = 0 := Finset.sum_eq_zero fun j _ => by rw [hwmk_eq, ite_eq_right (fun h => ha h.1), Complex.ofReal_zero, zero_mul]
              rw [h0, norm_zero, zero_pow two_ne_zero])]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hs : ∑ j : PortIdx T, (w_mk a j : ℂ) * (f a - f j) =
                ((‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩‖ ^ 2 : ℝ) : ℂ) * ∑ j ∈ S, ((P0 a * P0 j * F0 a p_bit * F0 j p_bit : ℝ) : ℂ) * (f a - f j) := by
              rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by rw [hwmk_eq, ite_eq_right (fun h => hj h.2), Complex.ofReal_zero, zero_mul]), Finset.mul_sum]
              exact Finset.sum_congr rfl fun j hj => by rw [hwmk_eq, ite_eq_left ⟨ha, hj⟩]; push_cast; ring
            rw [hs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← pow_mul]
        _ ≤ (C_casc ^ 4 * (H.lam ^ 4 / T.t ^ 2)) * (P_max ^ 4 * (C_row + 1) ^ 2 * ∑ a ∈ S, (F0 a p_bit * (‖f a - f p_bit‖ + Real.sqrt (TrialUpdates.localEdgeEnergy F0 f p_bit))) ^ 2) := by
            refine mul_le_mul hC4 ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
            have h1 : ‖∑ j ∈ S, ((P0 a * P0 j * F0 a p_bit * F0 j p_bit : ℝ) : ℂ) * (f a - f j)‖ ≤
                P_max ^ 2 * (C_row + 1) * (F0 a p_bit * (‖f a - f p_bit‖ + Real.sqrt (TrialUpdates.localEdgeEnergy F0 f p_bit))) := by
              have hlin : C_row * ‖f a - f p_bit‖ + Real.sqrt C_row * Real.sqrt (TrialUpdates.localEdgeEnergy F0 f p_bit) ≤
                  (C_row + 1) * (‖f a - f p_bit‖ + Real.sqrt (TrialUpdates.localEdgeEnergy F0 f p_bit)) := by
                nlinarith only [hsqCr, norm_nonneg (f a - f p_bit), Real.sqrt_nonneg (TrialUpdates.localEdgeEnergy F0 f p_bit)]
              exact (hmq.1 a).trans ((mul_le_mul_of_nonneg_left hlin (mul_nonneg (sq_nonneg P_max) (hF_nn a p_bit))).trans_eq (by ring))
            exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
        _ ≤ (C_casc ^ 4 * (H.lam ^ 4 / T.t ^ 2)) * (P_max ^ 4 * (C_row + 1) ^ 2 * (2 * ((C_pre ^ 2 + C_H) * T.t ^ (1 + Freedman.sPar)) * TrialUpdates.localEdgeEnergy F0 f p_bit)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmq.2.2.trans ?_) (by positivity)) (by positivity)
            have hsc : C_pre ^ 2 * T.t ^ (1 + 2 * Freedman.betaPar * Freedman.uPar) + C_H * T.t ^ (1 + Freedman.deltaPar) ≤ (C_pre ^ 2 + C_H) * T.t ^ (1 + Freedman.sPar) := by
              nlinarith only [mul_le_mul_of_nonneg_left htb (sq_nonneg C_pre), mul_le_mul_of_nonneg_left htd hCH_pos.le]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (by norm_num)) hE_nn
        _ = _ := by ring
    dsimp only [Q_base]; linarith [hVq_split, hVun, hVcr, hVmk_e1]
  · have hVmk_e2 : Traces.vecNormSq (fun a => ∑ j, (w_mk a j : ℂ) * (f a - f j)) ≤
        4 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * (H.lam ^ 4 / T.t) * Sb_f := by
      refine (step_L_var_casc_quad_block hC_pre hpre ht1 hZ_ball hrep_site U_mk U_mk
        (fun p => C_port p.1 p.2) (fun q => C_port q.1 q.2) (by positivity) (by positivity) hCB_pos.le
        (fun p _ => hC_any p.1 p.2) (fun q _ => hC_any q.1 q.2) hNmk_fst hNmk_snd f).trans ?_
      have hc_le : (U_mk.card : ℝ) * (U_mk.card : ℝ) ^ 2 * C_B ≤ C_B ^ 7 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul hUmk_c (pow_le_pow_left₀ (Nat.cast_nonneg _) hUmk_c 2) (sq_nonneg _) (by positivity)) hCB_pos.le).trans_eq (by ring)
      have hcsq : (C_casc * (H.lam / Real.sqrt T.t)) ^ 2 = C_casc ^ 2 * (H.lam ^ 2 / T.t) := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
      rw [hcsq]
      have hct : (H.lam ^ 2 / T.t) * (H.lam ^ 2 / T.t) * T.t = H.lam ^ 4 / T.t := by field_simp [ht_pos.ne']
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ 4 * P_max ^ 4 * (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * C_pre ^ 2 * C_row ^ 2 * T.t)) hSb_nn).trans_eq (by
        calc 4 * P_max ^ 4 * (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * C_pre ^ 2 * C_row ^ 2 * T.t * C_B ^ 7 * Sb_f
            = 4 * P_max ^ 4 * C_casc ^ 4 * C_pre ^ 2 * C_row ^ 2 * C_B ^ 7 * ((H.lam ^ 2 / T.t) * (H.lam ^ 2 / T.t) * T.t) * Sb_f := by ring
          _ = _ := by rw [hct])
    dsimp only [Q_base]; linarith [hVq_split, hVun, hVcr, hVmk_e2]

/-- Pointwise cascade Schur-complement `w_sch` variance bound. -/
lemma step_L_var_casc_pt_sch {C_pre A_pass C_B : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    {x : Torus3D H.L} {Z : Finset (Torus3D H.L)} {V_Z S : Finset (PortIdx T)}
    (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_ball : ∀ v ∈ V_Z, portSite T v ∈ Z)
    (hD_inv :
      let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)
    (f : PortIdx T → ℂ) :
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    let Sb_f := ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖f j‖ ^ 2
    let w0 : PortIdx T → PortIdx T → ℝ := fun a b => P0 a * P0 b * F0 a b
    let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
    let w_sch : PortIdx T → PortIdx T → ℝ := fun a j =>
      if a ∈ S ∧ j ∈ S then -∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 j else 0
    Traces.vecNormSq (fun a => ∑ j : PortIdx T, (w_sch a j : ℂ) * (f a - f j)) ≤
      512 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * T.t ^ (1 - 9 * Freedman.uPar) * Sb_f := by
  intro T0 F0 P0 P_max P_min C_row B_x Sb_f w0 MD w_sch
  classical
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) j
  have hFsym : ∀ a j, F0 j a = F0 a j := fun a j => by unfold F0 TrialUpdates.entryF; rw [hTsym a j]
  have hF_nn : ∀ u v, 0 ≤ F0 u v := fun _ _ => sq_nonneg _
  have hP_le : ∀ u, |P0 u| ≤ P_max := fun u => by
    rw [abs_of_nonneg (tilePrestate_portP_bounds hpre u).2.2.1]; exact (tilePrestate_portP_bounds hpre u).2.2.2.1
  have hVZ_sub : ∀ g : PortIdx T → ℝ, (∀ p, 0 ≤ g p) → ∑ u : {v // v ∈ V_Z}, g u.1 ≤ ∑ p ∈ B_x, g p := fun g hg => by
    rw [← Finset.sum_image (g := fun u : {v // v ∈ V_Z} => u.1) (fun _ _ _ _ h => Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hg p)
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_ball _ (hVZ_ball u.1 u.2)⟩
  set K_sch : ℝ := 4 * P_max ^ 4 / P_min ^ 2
  have hKsch_nn : 0 ≤ K_sch := by positivity
  have hw_le : ∀ a j : PortIdx T, |w_sch a j| ≤ K_sch * ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, F0 a u.1 * F0 v.1 j := fun a j => by
    dsimp only [w_sch, K_sch]; split_ifs
    · rw [abs_neg, Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      dsimp only [w0]; rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hF_nn a u.1), abs_of_nonneg (hF_nn v.1 j)]
      have hP4 : |P0 a| * |P0 u.1| * (|P0 v.1| * |P0 j|) ≤ P_max ^ 4 := by
        have h1 : |P0 a| * |P0 u.1| ≤ P_max ^ 2 := by rw [sq]; exact mul_le_mul (hP_le _) (hP_le _) (abs_nonneg _) hPmax_pos.le
        have h2 : |P0 v.1| * |P0 j| ≤ P_max ^ 2 := by rw [sq]; exact mul_le_mul (hP_le _) (hP_le _) (abs_nonneg _) hPmax_pos.le
        exact (mul_le_mul h1 h2 (by positivity) (sq_nonneg _)).trans_eq (by ring)
      have hm := mul_le_mul hP4 (hD_inv u v) (abs_nonneg _) (pow_nonneg hPmax_pos.le 4)
      exact (mul_le_mul_of_nonneg_right hm (mul_nonneg (hF_nn a u.1) (hF_nn v.1 j))).trans_eq' (by ring) |>.trans_eq (by ring)
    · rw [abs_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hF_nn a u.1) (hF_nn v.1 j))
  have hVZ3 : (V_Z.card : ℝ) ^ 3 ≤ 8 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
    calc (V_Z.card : ℝ) ^ 3 ≤ (2 * C_B * T.t ^ (-3 * Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVZ_card 3
      _ = 8 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (T.t ^ _) 3, ← Real.rpow_mul ht_pos.le]; congr 2; ring; push_cast; ring
  have hK2_eq : K_sch ^ 2 = 16 * (P_max ^ 8 / P_min ^ 4) := by dsimp only [K_sch]; ring
  have hdiag : ∑ a : PortIdx T, (∑ j : PortIdx T, |w_sch a j|) ^ 2 * ‖f a‖ ^ 2 ≤
      128 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * T.t ^ (1 - 9 * Freedman.uPar) * Sb_f := by
    have hrow : ∀ a : PortIdx T, ∑ j : PortIdx T, |w_sch a j| ≤
        K_sch * C_row * (V_Z.card : ℝ) * ∑ u : {v // v ∈ V_Z}, F0 a u.1 := fun a => by
      calc ∑ j, |w_sch a j| ≤ K_sch * ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, F0 a u.1 * ∑ j, F0 v.1 j := by
            refine (Finset.sum_le_sum fun j _ => hw_le a j).trans_eq ?_
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
        _ ≤ K_sch * ∑ u : {v // v ∈ V_Z}, ∑ _v : {v // v ∈ V_Z}, F0 a u.1 * C_row :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (her.2.2.1 v.1) (hF_nn a u.1)) hKsch_nn
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hrow2 : ∀ a : PortIdx T, (∑ j, |w_sch a j|) ^ 2 ≤
        16 * (P_max ^ 8 / P_min ^ 4) * C_row ^ 2 * (V_Z.card : ℝ) ^ 3 * (C_pre ^ 2 * T.t) * ∑ u : {v // v ∈ V_Z}, F0 u.1 a := fun a => by
      have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hrow a) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {v // v ∈ V_Z}) (fun _ => (1 : ℝ)) (fun u => F0 a u.1)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one] at hcs
      have hF2 : ∑ u : {v // v ∈ V_Z}, F0 a u.1 ^ 2 ≤ (C_pre ^ 2 * T.t) * ∑ u : {v // v ∈ V_Z}, F0 u.1 a := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
        rw [sq, ← hFsym a u.1]; exact mul_le_mul_of_nonneg_right (her.1 u.1 a) (hF_nn u.1 a)
      rw [mul_pow, mul_pow, mul_pow, hK2_eq] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hF2 (Nat.cast_nonneg _))) (by positivity)).trans_eq (by ring))
    calc ∑ a, (∑ j, |w_sch a j|) ^ 2 * ‖f a‖ ^ 2
        ≤ 16 * (P_max ^ 8 / P_min ^ 4) * C_row ^ 2 * (V_Z.card : ℝ) ^ 3 * (C_pre ^ 2 * T.t) * ∑ u : {v // v ∈ V_Z}, ∑ a, F0 u.1 a * ‖f a‖ ^ 2 := by
          calc _ ≤ ∑ a, (16 * (P_max ^ 8 / P_min ^ 4) * C_row ^ 2 * (V_Z.card : ℝ) ^ 3 * (C_pre ^ 2 * T.t) * ∑ u : {v // v ∈ V_Z}, F0 u.1 a) * ‖f a‖ ^ 2 :=
                Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hrow2 a) (sq_nonneg _)
            _ = _ := by simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ ≤ 16 * (P_max ^ 8 / P_min ^ 4) * C_row ^ 2 * (8 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) * (C_pre ^ 2 * T.t) * Sb_f :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVZ3 (by positivity)) (by positivity))
            (hVZ_sub (fun p => ∑ a, F0 p a * ‖f a‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
      _ = _ := by
          have hteq : T.t ^ (-9 * Freedman.uPar) * T.t = T.t ^ (1 - 9 * Freedman.uPar) := by
            conv_lhs => rhs; rw [← Real.rpow_one T.t]
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          rw [← hteq]; ring
  have hoff : ∑ a : PortIdx T, (∑ j : PortIdx T, |w_sch a j| * ‖f j‖) ^ 2 ≤
      128 * (P_max ^ 8 / P_min ^ 4) * C_B ^ 3 * C_pre ^ 2 * C_row ^ 2 * T.t ^ (1 - 9 * Freedman.uPar) * Sb_f := by
    have hcs_f : ∀ v : {v // v ∈ V_Z}, (∑ j : PortIdx T, F0 v.1 j * ‖f j‖) ^ 2 ≤ C_row * ∑ j, F0 v.1 j * ‖f j‖ ^ 2 := fun v => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (F0 v.1 j)) (fun j => Real.sqrt (F0 v.1 j) * ‖f j‖)
      have hl : ∑ j, Real.sqrt (F0 v.1 j) * (Real.sqrt (F0 v.1 j) * ‖f j‖) = ∑ j, F0 v.1 j * ‖f j‖ :=
        Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hF_nn v.1 j)]
      have hr1 : ∑ j, Real.sqrt (F0 v.1 j) ^ 2 ≤ C_row := by
        have heq : ∑ j, Real.sqrt (F0 v.1 j) ^ 2 = ∑ j, F0 v.1 j := Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hF_nn v.1 j)
        rw [heq]; exact her.2.2.1 v.1
      have hr2 : ∑ j, (Real.sqrt (F0 v.1 j) * ‖f j‖) ^ 2 = ∑ j, F0 v.1 j * ‖f j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hF_nn v.1 j)]
      rw [hl, hr2] at hcs; exact hcs.trans (mul_le_mul_of_nonneg_right hr1 (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hpt : ∀ a : PortIdx T, (∑ j, |w_sch a j| * ‖f j‖) ^ 2 ≤
        16 * (P_max ^ 8 / P_min ^ 4) * (V_Z.card : ℝ) ^ 2 * C_row * ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, F0 a u.1 ^ 2 * ∑ j, F0 v.1 j * ‖f j‖ ^ 2 := fun a => by
      have h1 : ∑ j, |w_sch a j| * ‖f j‖ ≤ K_sch * ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, F0 a u.1 * ∑ j, F0 v.1 j * ‖f j‖ := by
        calc _ ≤ ∑ j, K_sch * ((∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, F0 a u.1 * F0 v.1 j) * ‖f j‖) :=
              Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (hw_le a j) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
          _ = K_sch * ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, F0 a u.1 * ∑ j, F0 v.1 j * ‖f j‖ := by
              rw [← Finset.mul_sum]; congr 1
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) h1 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ({v // v ∈ V_Z} × {v // v ∈ V_Z}))
        (fun _ => (1 : ℝ)) (fun uv => F0 a uv.1.1 * ∑ j, F0 uv.2.1 j * ‖f j‖)
      have hcard_eq : (∑ _x : {v // v ∈ V_Z} × {v // v ∈ V_Z}, (1 : ℝ) ^ 2) = (V_Z.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, nsmul_eq_mul, one_pow, mul_one, Nat.cast_mul, ← sq]
      rw [hcard_eq] at hcs
      simp only [one_mul, Fintype.sum_prod_type] at hcs
      have hinner : ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, (F0 a u.1 * ∑ j, F0 v.1 j * ‖f j‖) ^ 2 ≤
          C_row * ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, F0 a u.1 ^ 2 * ∑ j, F0 v.1 j * ‖f j‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
        rw [mul_pow]; exact (mul_le_mul_of_nonneg_left (hcs_f v) (sq_nonneg _)).trans_eq (by ring)
      rw [mul_pow, hK2_eq] at h2
      exact h2.trans ((mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hinner (sq_nonneg _))) (by positivity)).trans_eq (by ring))
    calc ∑ a, (∑ j, |w_sch a j| * ‖f j‖) ^ 2
        ≤ 16 * (P_max ^ 8 / P_min ^ 4) * (V_Z.card : ℝ) ^ 2 * C_row *
            ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, (∑ a, F0 a u.1 ^ 2) * ∑ j, F0 v.1 j * ‖f j‖ ^ 2 := by
          calc _ ≤ ∑ a, 16 * (P_max ^ 8 / P_min ^ 4) * (V_Z.card : ℝ) ^ 2 * C_row *
                ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, F0 a u.1 ^ 2 * ∑ j, F0 v.1 j * ‖f j‖ ^ 2 := Finset.sum_le_sum fun a _ => hpt a
            _ = _ := by
                rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
      _ ≤ 16 * (P_max ^ 8 / P_min ^ 4) * (V_Z.card : ℝ) ^ 2 * C_row *
            ∑ _u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, (C_pre ^ 2 * C_row * T.t) * ∑ j, F0 v.1 j * ‖f j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
          calc ∑ a, F0 a u.1 ^ 2 ≤ ∑ a, (C_pre ^ 2 * T.t) * F0 u.1 a :=
                Finset.sum_le_sum fun a _ => by rw [sq, ← hFsym a u.1]; exact mul_le_mul_of_nonneg_right (her.1 u.1 a) (hF_nn u.1 a)
            _ = (C_pre ^ 2 * T.t) * ∑ a, F0 u.1 a := (Finset.mul_sum _ _ _).symm
            _ ≤ C_pre ^ 2 * C_row * T.t := (mul_le_mul_of_nonneg_left (her.2.2.1 u.1) (by positivity)).trans_eq (by ring)
      _ = 16 * (P_max ^ 8 / P_min ^ 4) * C_row ^ 2 * (V_Z.card : ℝ) ^ 3 * (C_pre ^ 2 * T.t) * ∑ v : {v // v ∈ V_Z}, ∑ j, F0 v.1 j * ‖f j‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ 16 * (P_max ^ 8 / P_min ^ 4) * C_row ^ 2 * (8 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) * (C_pre ^ 2 * T.t) * Sb_f :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVZ3 (by positivity)) (by positivity))
            (hVZ_sub (fun p => ∑ j, F0 p j * ‖f j‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
      _ = _ := by
          have hteq : T.t ^ (-9 * Freedman.uPar) * T.t = T.t ^ (1 - 9 * Freedman.uPar) := by
            conv_lhs => rhs; rw [← Real.rpow_one T.t]
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          rw [← hteq]; ring
  have hsplit : Traces.vecNormSq (fun a => ∑ j : PortIdx T, (w_sch a j : ℂ) * (f a - f j)) ≤
      2 * (∑ a, (∑ j, |w_sch a j|) ^ 2 * ‖f a‖ ^ 2) + 2 * (∑ a, (∑ j, |w_sch a j| * ‖f j‖) ^ 2) := by
    unfold Traces.vecNormSq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have htri : ‖∑ j : PortIdx T, (w_sch a j : ℂ) * (f a - f j)‖ ≤ (∑ j, |w_sch a j|) * ‖f a‖ + ∑ j, |w_sch a j| * ‖f j‖ := by
      calc _ ≤ ∑ j, |w_sch a j| * (‖f a‖ + ‖f j‖) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _))
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [← mul_pow]; nlinarith only [hsq, sq_nonneg ((∑ j, |w_sch a j|) * ‖f a‖ - ∑ j, |w_sch a j| * ‖f j‖)]
  linarith

end ChannelLVarianceHelpers

end

end Anderson3D.OrdinaryTile
