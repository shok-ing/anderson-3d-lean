import Anderson3D.MomAvgRank
import Anderson3D.MsdEnergy

/-!
# Step 23: the masked resolvent on the final active set

At one energy `e` off the exceptional sets, `U` is the inverse of the final operator `H - e - t w` (absorption on the
active set `D`), `P ⊆ D` is the complement of the common mask, and `Y = t P_D (H - e - i t P)⁻¹ P_D`. The mask is a union
of clusters, with cores `Co κ` and disjoint neighbourhoods `Bb κ`; `m` is a size function, constant on every `Bb κ`.

* `removal_vec`: a weighted bound on the active sites of a cluster by the values on `P`.
* `hs_weight`: `Σ m_i ^ s |Y_il|² ≤ K t Σ m_i ^ (2 s + 12)`.
* `op_small`: the part of `Y` on `{m ≤ h}` has norm at most `K h ^ 3`.
* `exists_trunc_mask`: a truncation of `Y` at norm `M`, with the rank of the change bounded by moments of `m`.

All constants depend only on the bounds `c`, `C` of the endpoint and on `h₀`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The final operator at one energy, with its inverse `U`; `t * w` is the absorption on the active set `D`. -/
structure EndPt (H : Matrix n n ℂ) (P D : Finset n) (t e c C : ℝ) (w : n → ℂ) (U : Matrix n n ℂ) : Prop where
  herm : H.IsHermitian
  symm : Hᵀ = H
  inv1 : (H - (e : ℂ) • 1 - diagonal fun i => (t : ℂ) * w i) * U = 1
  inv2 : U * (H - (e : ℂ) • 1 - diagonal fun i => (t : ℂ) * w i) = 1
  sub : P ⊆ D
  w_off : ∀ i, i ∉ D → w i = 0
  w_norm : ∀ i, ‖w i‖ ≤ C
  w_im : ∀ i ∈ D, c ≤ (w i).im
  ent : ∀ i ∈ D, ∀ j ∈ D, ‖U i j‖ ≤ C
  det : (mz H P t (e : ℂ)).det ≠ 0

/-- Clusters of the mask `Pᶜ`, with neighbourhoods and a size function. -/
structure Clus (H : Matrix n n ℂ) (P : Finset n) (m : n → ℝ) (h₀ : ℝ) {ι : Type*} (Co Th Bb : ι → Finset n) : Prop where
  disj : ∀ κ κ', κ ≠ κ' → Disjoint (Bb κ) (Bb κ')
  cov : ∀ i ∉ P, ∃ κ, i ∈ Co κ
  sub1 : ∀ κ, Co κ ⊆ Th κ
  sub2 : ∀ κ, Th κ ⊆ Bb κ
  out : ∀ κ, ∀ i ∈ Bb κ, i ∉ Co κ → i ∈ P
  edge : ∀ κ a b, a ∈ Th κ → b ∉ Th κ → H a b ≠ 0 → a ∈ P ∧ b ∈ P ∧ b ∈ Bb κ
  one_le : ∀ i, 1 ≤ m i
  const : ∀ κ, ∀ i ∈ Bb κ, ∀ j ∈ Bb κ, m i = m j
  card : ∀ κ, ∀ i ∈ Bb κ, ((Bb κ).card : ℝ) ≤ m i
  row : ∀ a, ∑ b, (if b ≠ a then ‖H b a‖ else 0) ≤ h₀

variable {H : Matrix n n ℂ} {P D : Finset n} {t e c C h₀ : ℝ} {w : n → ℂ} {U : Matrix n n ℂ} {m : n → ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Co Th Bb : ι → Finset n}

/-- The sources of a vector cut off to a cluster. -/
lemma cut_source (hE : EndPt H P D t e c C w U) (hC : Clus H P m h₀ Co Th Bb) (ht : 0 < t) (hC1 : 1 ≤ C)
    {v f : n → ℂ} (hv : mz H P t (e : ℂ) *ᵥ v = f) (hf : ∀ i ∉ D, f i = 0) (κ : ι) (b : n) :
    ‖((H - (e : ℂ) • 1 - diagonal fun i => (t : ℂ) * w i) *ᵥ fun a => if a ∈ Th κ then v a else 0) b‖ ≤
      if b ∈ Bb κ ∩ D then ‖f b‖ + ∑ a ∈ Bb κ ∩ P, (if a ≠ b then ‖H b a‖ else 0) * ‖v a‖ + 2 * C * t * ‖v b‖ else 0 := by
  have hb := congrFun hv b
  -- the value of the source
  have e1 : ((H - (e : ℂ) • 1 - diagonal fun i => (t : ℂ) * w i) *ᵥ fun a => if a ∈ Th κ then v a else 0) b =
      (if b ∈ Th κ then f b else 0) + ∑ a, H b a * ((if a ∈ Th κ then v a else 0) - if b ∈ Th κ then v a else 0) +
        (if b ∈ Th κ then ((Complex.I * t) * (if b ∈ P then 1 else 0) - t * w b) * v b else 0) := by
    simp only [mz, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      projMat, Matrix.mulVec_diagonal] at hb ⊢
    simp only [Matrix.mulVec, dotProduct, mul_sub, sum_sub_distrib] at hb ⊢
    split_ifs with h1 h2
    · rw [← hb, ite_eq_left h2]; ring
    · rw [← hb, ite_eq_right h2]; ring
    · simp
  -- commutator terms
  have e2 : ∀ a, ‖H b a * ((if a ∈ Th κ then v a else 0) - if b ∈ Th κ then v a else 0)‖ ≤
      if a ∈ Bb κ ∩ P ∧ b ∈ Bb κ ∩ P then (if a ≠ b then ‖H b a‖ else 0) * ‖v a‖ else 0 := by
    intro a
    have hsym : ‖H a b‖ = ‖H b a‖ := by rw [← congrFun (congrFun hE.herm a) b, Matrix.conjTranspose_apply, norm_star]
    by_cases h0 : H b a = 0
    · rw [h0, zero_mul, norm_zero]; split_ifs <;> positivity
    by_cases ha : a ∈ Th κ <;> by_cases hb' : b ∈ Th κ
    · simp only [ha, hb', ↓reduceIte, sub_self, mul_zero, norm_zero]; split_ifs <;> positivity
    · have h1 : H a b ≠ 0 := fun h => h0 (by rw [← norm_eq_zero, ← hsym, h, norm_zero])
      obtain ⟨g1, g2, g3⟩ := hC.edge κ a b ha hb' h1
      have g4 : a ≠ b := fun h => hb' (h ▸ ha)
      refine le_trans (le_of_eq ?_) (le_of_eq (ite_eq_left (show a ∈ Bb κ ∩ P ∧ b ∈ Bb κ ∩ P from
        ⟨mem_inter.2 ⟨hC.sub2 κ ha, g1⟩, mem_inter.2 ⟨g3, g2⟩⟩)).symm)
      simp [ha, hb', g4]
    · obtain ⟨g1, g2, g3⟩ := hC.edge κ b a hb' ha h0
      have g4 : a ≠ b := fun h => ha (h ▸ hb')
      refine le_trans (le_of_eq ?_) (le_of_eq (ite_eq_left (show a ∈ Bb κ ∩ P ∧ b ∈ Bb κ ∩ P from
        ⟨mem_inter.2 ⟨g3, g2⟩, mem_inter.2 ⟨hC.sub2 κ hb', g1⟩⟩)).symm)
      simp [ha, hb', g4]
    · simp only [ha, hb', ↓reduceIte, sub_self, mul_zero, norm_zero]; split_ifs <;> positivity
  have e3 : ‖∑ a, H b a * ((if a ∈ Th κ then v a else 0) - if b ∈ Th κ then v a else 0)‖ ≤
      if b ∈ Bb κ ∩ P then ∑ a ∈ Bb κ ∩ P, (if a ≠ b then ‖H b a‖ else 0) * ‖v a‖ else 0 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => e2 a).trans ?_)
    split_ifs with h
    · simp only [h, and_true]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    · simp [h]
  have hS0 : 0 ≤ ∑ a ∈ Bb κ ∩ P, (if a ≠ b then ‖H b a‖ else 0) * ‖v a‖ :=
    sum_nonneg fun a _ => mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)
  have hC0 : 0 ≤ C := by linarith
  rw [e1]
  by_cases hbD : b ∈ Bb κ ∩ D
  · rw [ite_eq_left hbD]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ (e3.trans ?_))) ?_)
    · split_ifs
      · exact le_rfl
      · rw [norm_zero]; positivity
    · split_ifs
      · exact le_rfl
      · exact hS0
    · split_ifs with h1 h2
      · rw [norm_mul, mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
        nlinarith [hE.w_norm b]
      · rw [norm_mul, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        nlinarith [hE.w_norm b]
      · rw [norm_zero]; positivity
  · rw [ite_eq_right hbD]
    have h2 : b ∉ Bb κ ∩ P := fun h => hbD (mem_inter.2 ⟨(mem_inter.1 h).1, hE.sub (mem_inter.1 h).2⟩)
    rw [ite_eq_right h2] at e3
    have h3 : ∑ a, H b a * ((if a ∈ Th κ then v a else 0) - if b ∈ Th κ then v a else 0) = 0 :=
      norm_eq_zero.1 (le_antisymm e3 (norm_nonneg _))
    rw [h3]
    by_cases hb' : b ∈ Th κ
    · have hbD' : b ∉ D := fun h => hbD (mem_inter.2 ⟨hC.sub2 κ hb', h⟩)
      have hbP : b ∉ P := fun h => hbD' (hE.sub h)
      simp [hb', hf b hbD', hbP, hE.w_off b hbD']
    · simp [hb']

/-- Bound on the active sites of the core of one cluster. -/
lemma core_bound (hE : EndPt H P D t e c C w U) (hC : Clus H P m h₀ Co Th Bb) (ht : 0 < t) (ht1 : t ≤ 1) (hC1 : 1 ≤ C)
    (hh : 0 ≤ h₀) {v f : n → ℂ} (hv : mz H P t (e : ℂ) *ᵥ v = f) (hf : ∀ i ∉ D, f i = 0) (κ : ι) {μ : ℝ}
    (hμ1 : 1 ≤ μ) (hcard : ((Bb κ).card : ℝ) ≤ μ) (hsm : 4 * C ^ 2 * (t * μ) ≤ 1) :
    ∑ i ∈ Co κ ∩ D, ‖v i‖ ^ 2 ≤
      8 * C ^ 2 * (h₀ + 2 * C + 1) ^ 2 * μ ^ 3 * ∑ i ∈ Bb κ, (‖f i‖ ^ 2 + if i ∈ P then ‖v i‖ ^ 2 else 0) := by
  have hC0 : 0 < C := by linarith
  set F := ∑ i ∈ Bb κ, ‖f i‖ with hF
  set V := ∑ i ∈ Bb κ ∩ P, ‖v i‖ with hV
  set Z := ∑ i ∈ Co κ ∩ D, ‖v i‖ with hZ
  have hF0 : 0 ≤ F := sum_nonneg fun _ _ => norm_nonneg _
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ => norm_nonneg _
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ => norm_nonneg _
  have hpt : ∀ i ∈ Co κ ∩ D, ‖v i‖ ≤ C * (F + h₀ * V + 2 * C * t * (V + Z)) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_inter.1 hi
    set u : n → ℂ := fun a => if a ∈ Th κ then v a else 0 with hu
    set T := H - (e : ℂ) • 1 - diagonal fun i => (t : ℂ) * w i with hT
    have h1 : v i = ∑ b, U i b * (T *ᵥ u) b := by
      have h2 : U *ᵥ (T *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, hE.inv2, Matrix.one_mulVec]
      have h3 := congrFun h2 i
      rw [show u i = v i from ite_eq_left (hC.sub1 κ hi1)] at h3
      exact h3.symm
    have h2 : ‖v i‖ ≤ ∑ b ∈ Bb κ ∩ D, C * (‖f b‖ + ∑ a ∈ Bb κ ∩ P, (if a ≠ b then ‖H b a‖ else 0) * ‖v a‖ + 2 * C * t * ‖v b‖) := by
      rw [h1]
      refine (norm_sum_le _ _).trans ?_
      rw [← univ_inter (Bb κ ∩ D), ← filter_mem_eq_inter, sum_filter]
      refine sum_le_sum fun b _ => ?_
      have h4 := cut_source hE hC ht hC1 hv hf κ b
      rw [norm_mul]
      by_cases hb : b ∈ Bb κ ∩ D
      · rw [ite_eq_left hb] at h4 ⊢
        exact mul_le_mul (hE.ent i hi2 b (mem_inter.1 hb).2) h4 (norm_nonneg _) hC0.le
      · rw [ite_eq_right hb] at h4 ⊢
        rw [le_antisymm h4 (norm_nonneg _), mul_zero]
    refine h2.trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hC0.le
    · exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => norm_nonneg _
    · rw [sum_comm, hV, mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hC.row a)) (norm_nonneg _)
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => by split_ifs <;> positivity).trans (le_of_eq ?_)
      exact sum_congr rfl fun b _ => by simp only [ne_comm]
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ i ∈ Bb κ ∩ D, ‖v i‖ ≤ ∑ i ∈ (Bb κ ∩ P) ∪ (Co κ ∩ D), ‖v i‖ :=
            sum_le_sum_of_subset_of_nonneg (fun b hb => by
              obtain ⟨g1, g2⟩ := mem_inter.1 hb
              by_cases h : b ∈ Co κ
              · exact mem_union_right _ (mem_inter.2 ⟨h, g2⟩)
              · exact mem_union_left _ (mem_inter.2 ⟨g1, hC.out κ b g1 h⟩)) fun _ _ _ => norm_nonneg _
        _ ≤ _ := by
            have := sum_union_inter (s₁ := Bb κ ∩ P) (s₂ := Co κ ∩ D) (f := fun i => ‖v i‖)
            have h0 : 0 ≤ ∑ i ∈ (Bb κ ∩ P) ∩ (Co κ ∩ D), ‖v i‖ := sum_nonneg fun _ _ => norm_nonneg _
            linarith
  have hcc : ((Co κ ∩ D).card : ℝ) ≤ μ := by
    refine le_trans ?_ hcard
    exact_mod_cast card_le_card (inter_subset_left.trans ((hC.sub1 κ).trans (hC.sub2 κ)))
  have hZb : Z ≤ 2 * μ * C * ((h₀ + 2 * C + 1) * (F + V)) := by
    set q := C * (F + h₀ * V + 2 * C * t * (V + Z)) with hq
    have hq0 : 0 ≤ q := by positivity
    have h1 : Z ≤ μ * q := by
      refine (sum_le_sum hpt).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcc hq0
    have h2 : μ * q = μ * C * (F + (h₀ + 2 * C * t) * V) + (4 * C ^ 2 * (t * μ)) / 2 * Z := by rw [hq]; ring
    have h3 : (4 * C ^ 2 * (t * μ)) / 2 * Z ≤ 1 / 2 * Z := mul_le_mul_of_nonneg_right (by linarith) hZ0
    have h4 : F + (h₀ + 2 * C * t) * V ≤ (h₀ + 2 * C + 1) * (F + V) := by
      have a1 : 2 * C * t ≤ 2 * C := by nlinarith
      nlinarith [mul_nonneg hh hF0, mul_nonneg hC0.le hF0, mul_le_mul_of_nonneg_right a1 hV0]
    have h5 : μ * C * (F + (h₀ + 2 * C * t) * V) ≤ μ * C * ((h₀ + 2 * C + 1) * (F + V)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hFs : F ^ 2 ≤ μ * ∑ i ∈ Bb κ, ‖f i‖ ^ 2 := (sq_sum_le_card_mul_sum_sq).trans
    (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _))
  have hVs : V ^ 2 ≤ μ * ∑ i ∈ Bb κ ∩ P, ‖v i‖ ^ 2 := (sq_sum_le_card_mul_sum_sq).trans
    (mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast card_le_card inter_subset_left) hcard)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hsum : ∑ i ∈ Bb κ, (‖f i‖ ^ 2 + if i ∈ P then ‖v i‖ ^ 2 else 0) = ∑ i ∈ Bb κ, ‖f i‖ ^ 2 + ∑ i ∈ Bb κ ∩ P, ‖v i‖ ^ 2 := by
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter]
  have h6 : ∑ i ∈ Co κ ∩ D, ‖v i‖ ^ 2 ≤ Z ^ 2 := by
    rw [hZ]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg (v i)
  have h7 : (F + V) ^ 2 ≤ 2 * (F ^ 2 + V ^ 2) := by nlinarith [sq_nonneg (F - V)]
  rw [hsum]
  calc _ ≤ Z ^ 2 := h6
    _ ≤ (2 * μ * C * ((h₀ + 2 * C + 1) * (F + V))) ^ 2 := pow_le_pow_left₀ hZ0 hZb 2
    _ = 4 * μ ^ 2 * C ^ 2 * (h₀ + 2 * C + 1) ^ 2 * (F + V) ^ 2 := by ring
    _ ≤ 4 * μ ^ 2 * C ^ 2 * (h₀ + 2 * C + 1) ^ 2 * (2 * (μ * ∑ i ∈ Bb κ, ‖f i‖ ^ 2 + μ * ∑ i ∈ Bb κ ∩ P, ‖v i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h7.trans (by linarith)) (by positivity)
    _ = _ := by ring

/-- Constant of `removal_vec`. -/
def kR (C h₀ : ℝ) : ℝ := 8 * C ^ 2 * (h₀ + 2 * C + 1) ^ 2 + 1

lemma kR_one (C : ℝ) (h₀ : ℝ) : 1 ≤ kR C h₀ := by unfold kR; nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (h₀ + 2 * C + 1))]

/-- **Weighted removal of the clusters.** `φ` is a weight, constant on the neighbourhood of every cluster. -/
theorem removal_vec (hE : EndPt H P D t e c C w U) (hC : Clus H P m h₀ Co Th Bb) (ht : 0 < t) (ht1 : t ≤ 1) (hC1 : 1 ≤ C)
    (hh : 0 ≤ h₀) (hsm : ∀ i, 4 * C ^ 2 * (t * m i) ≤ 1) {φ : n → ℝ} (hφ : ∀ i, 0 ≤ φ i)
    (hφc : ∀ κ, ∀ i ∈ Bb κ, ∀ j ∈ Bb κ, φ i = φ j)
    {v f : n → ℂ} (hv : mz H P t (e : ℂ) *ᵥ v = f) (hf : ∀ i ∉ D, f i = 0) :
    ∑ i ∈ D, φ i * ‖v i‖ ^ 2 ≤
      kR C h₀ * ∑ i, φ i * m i ^ 3 * (‖f i‖ ^ 2 + if i ∈ P then ‖v i‖ ^ 2 else 0) := by
  set K := 8 * C ^ 2 * (h₀ + 2 * C + 1) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set g : n → ℝ := fun i => φ i * m i ^ 3 * (‖f i‖ ^ 2 + if i ∈ P then ‖v i‖ ^ 2 else 0) with hg
  have hm0 : ∀ i, 0 ≤ m i := fun i => zero_le_one.trans (hC.one_le i)
  have hg0 : ∀ i, 0 ≤ g i := fun i => mul_nonneg (mul_nonneg (hφ i) (pow_nonneg (hm0 i) 3))
    (add_nonneg (sq_nonneg _) (by split_ifs <;> positivity))
  have h1 : ∀ κ, ∑ i ∈ Co κ ∩ D, φ i * ‖v i‖ ^ 2 ≤ K * ∑ i ∈ Bb κ, g i := by
    intro κ
    rcases (Bb κ).eq_empty_or_nonempty with h0 | ⟨i₀, hi₀⟩
    · have : Co κ ∩ D = ∅ := subset_empty.1 (h0 ▸ inter_subset_left.trans ((hC.sub1 κ).trans (hC.sub2 κ)))
      rw [this, h0]; simp
    · have h2 := core_bound hE hC ht ht1 hC1 hh hv hf κ (hC.one_le i₀) (hC.card κ i₀ hi₀) (hsm i₀)
      calc _ = φ i₀ * ∑ i ∈ Co κ ∩ D, ‖v i‖ ^ 2 := by
            rw [mul_sum]
            exact sum_congr rfl fun i hi => by
              rw [hφc κ i (hC.sub2 κ (hC.sub1 κ (mem_inter.1 hi).1)) i₀ hi₀]
        _ ≤ φ i₀ * (K * m i₀ ^ 3 * ∑ i ∈ Bb κ, (‖f i‖ ^ 2 + if i ∈ P then ‖v i‖ ^ 2 else 0)) :=
            mul_le_mul_of_nonneg_left h2 (hφ i₀)
        _ = K * ∑ i ∈ Bb κ, φ i₀ * m i₀ ^ 3 * (‖f i‖ ^ 2 + if i ∈ P then ‖v i‖ ^ 2 else 0) := by rw [← mul_sum]; ring
        _ = _ := by
            congr 1
            exact sum_congr rfl fun i hi => by simp only [hg]; rw [hφc κ i hi i₀ hi₀, hC.const κ i hi i₀ hi₀]
  have h2 : ∑ κ, ∑ i ∈ Bb κ, g i ≤ ∑ i, g i := by
    rw [← sum_biUnion fun κ _ κ' _ h => hC.disj κ κ' h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg0 i
  have h3 : ∀ i ∈ D, φ i * ‖v i‖ ^ 2 ≤ (if i ∈ P then φ i * ‖v i‖ ^ 2 else 0) +
      ∑ κ, if i ∈ Co κ then φ i * ‖v i‖ ^ 2 else 0 := by
    intro i _
    have hnn : 0 ≤ φ i * ‖v i‖ ^ 2 := mul_nonneg (hφ i) (sq_nonneg _)
    by_cases hi : i ∈ P
    · rw [ite_eq_left hi]
      exact le_add_of_nonneg_right (sum_nonneg fun κ _ => by split_ifs <;> [exact hnn; exact le_rfl])
    · obtain ⟨κ, hκ⟩ := hC.cov i hi
      rw [ite_eq_right hi, zero_add]
      have := single_le_sum (f := fun κ => if i ∈ Co κ then φ i * ‖v i‖ ^ 2 else 0)
        (fun κ _ => by split_ifs <;> [exact hnn; exact le_rfl]) (mem_univ κ)
      simpa [hκ] using this
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib, sum_comm]
  have h4 : ∑ i ∈ D, (if i ∈ P then φ i * ‖v i‖ ^ 2 else 0) ≤ ∑ i, g i := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
      split_ifs <;> [exact mul_nonneg (hφ i) (sq_nonneg _); exact le_rfl]).trans (sum_le_sum fun i _ => ?_)
    split_ifs with hi
    · simp only [hg, ite_eq_left hi]
      have a1 : 1 ≤ m i ^ 3 := one_le_pow₀ (hC.one_le i)
      have a2 : φ i ≤ φ i * m i ^ 3 := le_mul_of_one_le_right (hφ i) a1
      exact mul_le_mul a2 (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _) ((hφ i).trans a2)
    · exact hg0 i
  have h5 : ∑ κ, ∑ i ∈ D, (if i ∈ Co κ then φ i * ‖v i‖ ^ 2 else 0) ≤ K * ∑ i, g i := by
    calc _ = ∑ κ, ∑ i ∈ Co κ ∩ D, φ i * ‖v i‖ ^ 2 := sum_congr rfl fun κ _ => by
          rw [← sum_filter, filter_mem_eq_inter, inter_comm]
      _ ≤ ∑ κ, K * ∑ i ∈ Bb κ, g i := sum_le_sum fun κ _ => h1 κ
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h2 hK0
  have : kR C h₀ = K + 1 := rfl
  rw [this]; linarith

end

end Anderson3D.Msd
