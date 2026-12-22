import Anderson3D.Defs
import Anderson3D.GoldenThompson
import AndersonTools.Replay
import AndersonTools.Traces
import AndersonTools.Freedman
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Anderson3D Trial Concentration: Row/Column 4th-Moment Drift, Gronwall Weighted Defect,
# Passive Divisor Bounds & Matrix Freedman Concentration

Formalization of the row and column estimates and of the concentration bounds of a trial
(Section 7 of the spectral paper):

* **Section 1**: Physical off-diagonal / diagonal-augmented kernels,
  exact cubic expansion `((F^+)^3)_{ii} = ((F^∘)^3)_{ii} + 3 d H_i + d^3`, physical cubic return
  bound, and exponent absorption.
* **Section 2**: Principal filled increments, summed
  conditional drift (`ℓ²`, `ℓ^∞`, diagonal, and `diag(h_i)`-weighted), quadratic/weighted/fourth
  moment majorants, rank-correction combination, and spatial-weight submultiplicativity.
* **Section 3**: Exact weighted-defect step decomposition
  `S'_i - S_i = 2 Re ⟨h_i U, Z_i⟩ + ‖Z_i‖₂²`, `w`-uniform drift + variance bounds, discrete
  Gronwall iteration `M_n ≤ A exp(α ∑ 1/j_l)`, and exact 4th-moment (`H_i`) drift/variance/jump
  decomposition.
* **Section 4**: Passive Ward `ℓ²` and radius-split `ℓ⁴`
  bounds, weighted Neumann passive divisor bound, far-reversal spatial-gain bound, and exact
  1D/3D discrete cube Poincaré + cutoff extension energy inequality.
* **Section 5**: Unconditional Matrix Freedman with drift,
  Hermitian-dilation complex Matrix Freedman, real/complex scalar Freedman (all directly via
  `Anderson3D.Tools.matrix_freedman_unconditional`), and stretched-exponential
  tail bounds.
* **Section 6**: Exact Woodbury submatrix identity, passive
  divisor operator-norm bound, one-shot inverse perturbation transfer between stored and exact
  data, and all-auxiliary retry existence.
-/

namespace Anderson3D.TrialConc

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder InnerProductSpace
open scoped Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D Anderson3D.Tools
open AndersonTools.Freedman
open AndersonTools.Replay

/-!
================================================================================
## Section 1: Physical Cubic Return & Diagonal Kernel Expansion
================================================================================
-/

section PhysicalCubicReturn

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Off-diagonal physical kernel `F^∘_{ij} = |h_{ij}|^2 1_{i ≠ j}`. -/
def offDiagKernel (h : Matrix Ω Ω ℂ) (i j : Ω) : ℝ :=
  if i = j then 0 else ‖h i j‖ ^ 2

/-- Diagonal-augmented physical kernel `F^+ = F^∘ + d I`. -/
def diagAugmentedKernel (F : Ω → Ω → ℝ) (d : ℝ) (i j : Ω) : ℝ :=
  F i j + if i = j then d else 0

/-- Row weighted defect observable `S_i = ∑_{j ≠ i} F_{ij} |U_j|^2`. -/
def rowWeightedDefect (F : Ω → Ω → ℝ) (U : Ω → ℂ) (i : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, F i j * ‖U j‖ ^ 2

/-- Row fourth-sum observable `H_i = ∑_{j ≠ i} F_{ij}^2`. -/
def rowFourthSum (F : Ω → Ω → ℝ) (i : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (F i j) ^ 2

omit [Fintype Ω] in
lemma offDiagKernel_nonneg (h : Matrix Ω Ω ℂ) (i j : Ω) : 0 ≤ offDiagKernel h i j := by
  unfold offDiagKernel; split_ifs <;> positivity

omit [Fintype Ω] in
lemma offDiagKernel_diag (h : Matrix Ω Ω ℂ) (i : Ω) : offDiagKernel h i i = 0 := by
  simp [offDiagKernel]

omit [Fintype Ω] in
lemma offDiagKernel_symm {h : Matrix Ω Ω ℂ} (hsym : hᵀ = h) (i j : Ω) :
    offDiagKernel h i j = offDiagKernel h j i := by
  unfold offDiagKernel
  by_cases hij : i = j
  · subst hij; simp
  · have heq : h j i = h i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hsym i) j
    simp [ite_eq_right hij, ite_eq_right (Ne.symm hij), heq]

omit [Fintype Ω] in
lemma diagAugmentedKernel_nonneg {F : Ω → Ω → ℝ} {d : ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hd : 0 ≤ d) (i j : Ω) :
    0 ≤ diagAugmentedKernel F d i j := by
  unfold diagAugmentedKernel; split_ifs <;> linarith [hF i j]

omit [Fintype Ω] in
lemma diagAugmentedKernel_symm {F : Ω → Ω → ℝ} (hsym : ∀ i j, F i j = F j i) (d : ℝ) (i j : Ω) :
    diagAugmentedKernel F d i j = diagAugmentedKernel F d j i := by
  unfold diagAugmentedKernel; rw [hsym i j]
  by_cases hij : i = j
  · subst hij; simp
  · simp [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

lemma rowWeightedDefect_nonneg {F : Ω → Ω → ℝ} (hF : ∀ i j, 0 ≤ F i j) (U : Ω → ℂ) (i : Ω) :
    0 ≤ rowWeightedDefect F U i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hF i j) (sq_nonneg _)

lemma rowFourthSum_nonneg (F : Ω → Ω → ℝ) (i : Ω) : 0 ≤ rowFourthSum F i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma rowWeightedDefect_eq_sum_of_diag_zero {F : Ω → Ω → ℝ} (hdiag : ∀ i, F i i = 0)
    (U : Ω → ℂ) (i : Ω) :
    rowWeightedDefect F U i = ∑ j : Ω, F i j * ‖U j‖ ^ 2 := by
  unfold rowWeightedDefect
  rw [← Finset.add_sum_erase Finset.univ (fun j => F i j * ‖U j‖ ^ 2) (Finset.mem_univ i)]
  simp [hdiag i]

lemma rowFourthSum_eq_sum_of_diag_zero {F : Ω → Ω → ℝ} (hdiag : ∀ i, F i i = 0) (i : Ω) :
    rowFourthSum F i = ∑ j : Ω, (F i j) ^ 2 := by
  unfold rowFourthSum
  rw [← Finset.add_sum_erase Finset.univ (fun j => (F i j) ^ 2) (Finset.mem_univ i)]
  simp [hdiag i]

/-- Exact diagonal cubic expansion for `F^+ = F^∘ + d I`:
`((F^+)^3)_{ii} = ((F)^3)_{ii} + 3 d H_i + d^3` for symmetric zero-diagonal `F`. -/
theorem diagAugmented_cube_diag_eq (F : Ω → Ω → ℝ) (hsym : ∀ i j, F i j = F j i)
    (hdiag : ∀ i, F i i = 0) (d : ℝ) (i : Ω) :
    ∑ j : Ω, ∑ k : Ω, diagAugmentedKernel F d i j * diagAugmentedKernel F d j k *
        diagAugmentedKernel F d k i =
      (∑ j : Ω, ∑ k : Ω, F i j * F j k * F k i) + 3 * d * rowFourthSum F i + d ^ 3 := by
  let δ : Ω → Ω → ℝ := fun a b => if a = b then d else 0
  have hterm : ∀ j k : Ω,
      diagAugmentedKernel F d i j * diagAugmentedKernel F d j k * diagAugmentedKernel F d k i =
        F i j * F j k * F k i +
        (δ i j * F j k * F k i + F i j * δ j k * F k i + F i j * F j k * δ k i) +
        (δ i j * δ j k * F k i + δ i j * F j k * δ k i + F i j * δ j k * δ k i) +
        δ i j * δ j k * δ k i := fun j k => by unfold diagAugmentedKernel; dsimp only [δ]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ j : Ω, ∑ k : Ω, δ i j * F j k * F k i = d * rowFourthSum F i := by
    rw [rowFourthSum_eq_sum_of_diag_zero hdiag i, Finset.sum_eq_single i]
    · simp only [δ, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hsym k i]; ring
    · intro j _ hji; simp [δ, ite_eq_right (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : ∑ j : Ω, ∑ k : Ω, F i j * δ j k * F k i = d * rowFourthSum F i := by
    rw [rowFourthSum_eq_sum_of_diag_zero hdiag i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [δ, ite_true]; rw [hsym j i]; ring
    · intro k _ hkj; simp [δ, ite_eq_right (Ne.symm hkj)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h3 : ∑ j : Ω, ∑ k : Ω, F i j * F j k * δ k i = d * rowFourthSum F i := by
    rw [rowFourthSum_eq_sum_of_diag_zero hdiag i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [δ, ite_true]; rw [hsym j i]; ring
    · intro k _ hki; simp [δ, ite_eq_right hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h4 : ∑ j : Ω, ∑ k : Ω, δ i j * δ j k * F k i = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
      by_cases hij : i = j
      · subst hij; by_cases hjk : i = k
        · subst hjk; simp [hdiag _]
        · simp [δ, ite_eq_right hjk]
      · simp [δ, ite_eq_right hij]
  have h5 : ∑ j : Ω, ∑ k : Ω, δ i j * F j k * δ k i = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
      by_cases hij : i = j
      · subst hij; by_cases hki : k = i
        · subst hki; simp [hdiag _]
        · simp [δ, ite_eq_right hki]
      · simp [δ, ite_eq_right hij]
  have h6 : ∑ j : Ω, ∑ k : Ω, F i j * δ j k * δ k i = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
      by_cases hki : k = i
      · subst hki; by_cases hjk : j = k
        · subst hjk; simp [hdiag _]
        · simp [δ, ite_eq_right hjk]
      · simp [δ, ite_eq_right hki]
  have h7 : ∑ j : Ω, ∑ k : Ω, δ i j * δ j k * δ k i = d ^ 3 := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp only [δ, ite_true]; ring
      · intro k _ hki; simp [δ, ite_eq_right hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hji; simp [δ, ite_eq_right (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2, h3, h4, h5, h6, h7]; ring

/-- **Physical Cubic Return Bound**:
chains `Replay.cubic_return_extraction`, `Replay.quadForm_eq_cube_diag`,
`Replay.reserve_port_cubic_transfer`, and `diagAugmented_cube_diag_eq`. -/
theorem physical_cubic_return_bound
    (F_phys : Ω → Ω → ℝ) (F_port : Ω ⊕ Ω → Ω ⊕ Ω → ℝ) (P : Ω ⊕ Ω → ℝ)
    {q d ε E_lat : ℝ} (hq : 0 < q) (hε : 0 ≤ ε)
    (hF_sym : ∀ j k, F_phys j k = F_phys k j)
    (hF_diag : ∀ j, F_phys j j = 0)
    (hFp_nn : ∀ a b, 0 ≤ F_port a b)
    (hFp_sym : ∀ a b, F_port a b = F_port b a)
    (hres : ∀ j k, F_port (Sum.inr j) (Sum.inr k) = q * F_phys j k)
    (hP_pos : ∀ a, 0 < P a)
    (i : Ω) {X_z : ℝ}
    (hMtot : ∑ a : Ω ⊕ Ω, rowMass (fun u v => P u * F_port u v * P v) a ≠ 0)
    (hdual_lb :
      let A := fun u v => P u * F_port u v * P v
      let M := rowMass A
      let f := fun a => F_port (Sum.inr i) a / P a
      let fbar := (∑ a, M a * f a) / (∑ a, M a)
      2 * (∑ a, M a * (f a - fbar) * (f a - fbar)) - dirichletForm A (fun a => f a - fbar) ≤ X_z)
    (hdual_ub :
      let A := fun u v => P u * F_port u v * P v
      let M := rowMass A
      let f := fun a => F_port (Sum.inr i) a / P a
      let fbar := (∑ a, M a * f a) / (∑ a, M a)
      X_z ≤ (1 + ε) * diagForm M (fun a => f a - fbar) + E_lat) :
    let A := fun u v => P u * F_port u v * P v
    let M := rowMass A
    let f := fun a => F_port (Sum.inr i) a / P a
    let Mtot := ∑ a, M a
    let fbar := (∑ a, M a * f a) / Mtot
    ∑ j : Ω, ∑ k : Ω,
        diagAugmentedKernel F_phys d i j * diagAugmentedKernel F_phys d j k *
          diagAugmentedKernel F_phys d k i ≤
      q ^ (-3 : ℤ) * (ε * diagForm M f + E_lat + Mtot * fbar ^ 2) +
        3 * d * rowFourthSum F_phys i + d ^ 3 := by
  intro A M f Mtot fbar
  have hA_sym : ∀ u v, A u v = A v u := fun u v => by dsimp only [A]; rw [hFp_sym u v]; ring
  have hM_nn : ∀ a, 0 ≤ M a := fun a =>
    Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hP_pos a).le (hFp_nn a b)) (hP_pos b).le
  have hport_cube :
      ∑ a : Ω ⊕ Ω, ∑ b : Ω ⊕ Ω, F_port (Sum.inr i) a * F_port a b * F_port b (Sum.inr i) ≤
        ε * diagForm M f + E_lat + Mtot * fbar ^ 2 := by
    have hq := quadForm_eq_cube_diag F_port hFp_sym P (fun a => (hP_pos a).ne') (Sum.inr i)
    linarith [cubic_return_extraction A hA_sym hM_nn hMtot f hε hdual_lb hdual_ub]
  have hphys_cube :
      ∑ j : Ω, ∑ k : Ω, F_phys i j * F_phys j k * F_phys k i ≤
        q ^ (-3 : ℤ) * (ε * diagForm M f + E_lat + Mtot * fbar ^ 2) :=
    le_trans (reserve_port_cubic_transfer F_phys F_port hq hFp_nn hres i)
      (mul_le_mul_of_nonneg_left hport_cube (zpow_nonneg hq.le _))
  rw [diagAugmented_cube_diag_eq F_phys hF_sym hF_diag d i]; linarith

/-- cubic-return exponent absorption:
for `0 < t ≤ 1`, `H = t^{1+δ}`, every error `t H^{1/3}, t H, t^3, t^{1.3}, H^2/t ≤ t^k H`. -/
theorem cubic_return_exponent_absorption {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let H := t ^ (1 + deltaPar)
    t * H ^ ((1 : ℝ) / 3) ≤ t ^ kPar * H ∧
    t * H ≤ t ^ kPar * H ∧
    t ^ (3 : ℝ) ≤ t ^ kPar * H ∧
    t ^ ((13 : ℝ) / 10) ≤ t ^ kPar * H ∧
    H ^ 2 / t ≤ t ^ kPar * H := by
  intro H
  have hrhs_eq : t ^ kPar * H = t ^ (kPar + (1 + deltaPar)) := (Real.rpow_add ht0 _ _).symm
  have h1 : t * H ^ ((1 : ℝ) / 3) = t ^ (1 + (1 + deltaPar) / 3) := by
    dsimp only [H]
    rw [← Real.rpow_mul ht0.le, ← Real.rpow_one_add' ht0.le (by unfold deltaPar; norm_num)]
    congr 1; ring
  have h2 : t * H = t ^ (1 + (1 + deltaPar)) := by
    dsimp only [H]; rw [← Real.rpow_one_add' ht0.le (by unfold deltaPar; norm_num)]
  have h5 : H ^ 2 / t = t ^ (2 * (1 + deltaPar) - 1) := by
    dsimp only [H]
    rw [← Real.rpow_natCast (t ^ (1 + deltaPar)) 2, ← Real.rpow_mul ht0.le,
      div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
    congr 1; push_cast; ring
  rw [hrhs_eq, h1, h2, h5]
  refine ⟨Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_,
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_,
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_,
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_,
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_⟩
  all_goals (unfold kPar aStarPar sPar deltaPar; norm_num)

end PhysicalCubicReturn

/-!
================================================================================
## Section 2: Filled Increments, Single-Site Drift & Variance Majorants
================================================================================
-/

section FilledIncrements

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Principal single-site filled row increment `d^0_{ij}(x) = -γ_x h_{ix} h_{xj} / √t`. -/
def principalRowInc (h : Matrix Ω Ω ℂ) (γ : Ω → ℂ) (t : ℝ) (x i j : Ω) : ℂ :=
  -(γ x) * h i x * h x j / (Real.sqrt t : ℂ)

/-- Principal single-site filled diagonal defect increment `b^0_j(x) = -γ_x h_{jx}^2 / t`. -/
def principalDiagInc (h : Matrix Ω Ω ℂ) (γ : Ω → ℂ) (t : ℝ) (x j : Ω) : ℂ :=
  -(γ x) * (h j x) ^ 2 / (t : ℂ)

/-- Summed conditional mean `Σ d^0_{ij}` over available roots `R ⊆ Ω`. -/
def sumPrincipalRowMean (h : Matrix Ω Ω ℂ) (Eγ : Ω → ℂ) (t : ℝ) (R : Finset Ω) (i j : Ω) : ℂ :=
  ∑ x ∈ R, principalRowInc h Eγ t x i j

/-- Summed conditional mean `Σ b^0_i` over available roots `R ⊆ Ω`. -/
def sumPrincipalDiagMean (h : Matrix Ω Ω ℂ) (Eγ : Ω → ℂ) (t : ℝ) (R : Finset Ω) (i : Ω) : ℂ :=
  ∑ x ∈ R, principalDiagInc h Eγ t x i

omit [Fintype Ω] [DecidableEq Ω] in
lemma principalDiagInc_eq_div_sqrt {h : Matrix Ω Ω ℂ} (hsym : hᵀ = h) (γ : Ω → ℂ)
    {t : ℝ} (ht : 0 ≤ t) (x i : Ω) :
    principalDiagInc h γ t x i = principalRowInc h γ t x i i / (Real.sqrt t : ℂ) := by
  unfold principalDiagInc principalRowInc
  have hxi : h x i = h i x := by simpa [Matrix.transpose_apply] using congrFun (congrFun hsym i) x
  rw [hxi, div_div, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]; ring

omit [Fintype Ω] [DecidableEq Ω] in
lemma sumPrincipalDiagMean_eq_div_sqrt {h : Matrix Ω Ω ℂ} (hsym : hᵀ = h) (Eγ : Ω → ℂ)
    {t : ℝ} (ht : 0 ≤ t) (R : Finset Ω) (i : Ω) :
    sumPrincipalDiagMean h Eγ t R i = sumPrincipalRowMean h Eγ t R i i / (Real.sqrt t : ℂ) := by
  unfold sumPrincipalDiagMean sumPrincipalRowMean
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => principalDiagInc_eq_div_sqrt hsym Eγ ht x i

omit [Fintype Ω] [DecidableEq Ω] in
private lemma coeff_row_l2_sq_le (h : Matrix Ω Ω ℂ) (Eγ U : Ω → ℂ) (R : Finset Ω) (i : Ω)
    {C₁ w t : ℝ} (ht : 0 < t)
    (hEγ : ∀ x ∈ R, ‖Eγ x‖ ≤ C₁ * w * t * (‖U x‖ + Real.sqrt t)) :
    ∑ x ∈ R, ‖Eγ x * h i x‖ ^ 2 ≤
      2 * C₁ ^ 2 * w ^ 2 * t ^ 2 * ∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h1 : ‖Eγ x‖ ^ 2 ≤ (C₁ * w * t * (‖U x‖ + Real.sqrt t)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hEγ x hx) 2
  have h2 : (‖U x‖ + Real.sqrt t) ^ 2 ≤ 2 * (‖U x‖ ^ 2 + t) := by
    nlinarith [sq_nonneg (‖U x‖ - Real.sqrt t), Real.sq_sqrt ht.le]
  rw [norm_mul, mul_pow]
  have h3 : ‖Eγ x‖ ^ 2 ≤ 2 * C₁ ^ 2 * w ^ 2 * t ^ 2 * (‖U x‖ ^ 2 + t) := by
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (C₁ * w * t))
    linarith [show (C₁ * w * t * (‖U x‖ + Real.sqrt t)) ^ 2 = (C₁ * w * t) ^ 2 * (‖U x‖ + Real.sqrt t) ^ 2 by ring,
      show (C₁ * w * t) ^ 2 * (2 * (‖U x‖ ^ 2 + t)) = 2 * C₁ ^ 2 * w ^ 2 * t ^ 2 * (‖U x‖ ^ 2 + t) by ring]
  have := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖h i x‖); linarith

/-- **Principal Row Mean `ℓ²` Bound**:
`‖Σ d^0_i‖₂ ≤ √2 C_h C₁ w √(∑_{x ∈ R} |h_{ix}|² (|U_x|² + t))`. -/
theorem principal_row_mean_l2_le (h : Matrix Ω Ω ℂ) (Eγ U : Ω → ℂ) (R : Finset Ω) (i : Ω)
    {C_h C₁ w t : ℝ} (hCh : 0 ≤ C_h) (hC₁ : 0 ≤ C₁) (hw : 0 ≤ w) (ht : 0 < t)
    (hop : ∀ v : Ω → ℂ, ∑ j : Ω, ‖∑ x : Ω, v x * h x j‖ ^ 2 ≤
      (C_h ^ 2 / t) * ∑ x : Ω, ‖v x‖ ^ 2)
    (hEγ : ∀ x ∈ R, ‖Eγ x‖ ≤ C₁ * w * t * (‖U x‖ + Real.sqrt t)) :
    Real.sqrt (∑ j : Ω, ‖sumPrincipalRowMean h Eγ t R i j‖ ^ 2) ≤
      Real.sqrt 2 * C_h * C₁ * w * Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) := by
  let v : Ω → ℂ := fun x => if x ∈ R then -(Eγ x) * h i x else 0
  have hrow_eq : ∀ j : Ω, sumPrincipalRowMean h Eγ t R i j = (∑ x : Ω, v x * h x j) / (Real.sqrt t : ℂ) := by
    intro j; unfold sumPrincipalRowMean principalRowInc; rw [← Finset.sum_div]; congr 1
    simp only [v, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hv_norm : ∑ x : Ω, ‖v x‖ ^ 2 = ∑ x ∈ R, ‖Eγ x * h i x‖ ^ 2 := by
    have h1 : ∀ x : Ω, ‖v x‖ ^ 2 = if x ∈ R then ‖Eγ x * h i x‖ ^ 2 else 0 := fun x => by
      dsimp only [v]; split_ifs <;> simp
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_nn : 0 ≤ ∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)
  have hsq : ∑ j : Ω, ‖sumPrincipalRowMean h Eγ t R i j‖ ^ 2 ≤
      (Real.sqrt 2 * C_h * C₁ * w * Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t))) ^ 2 := by
    have hstep1 : ∑ j : Ω, ‖sumPrincipalRowMean h Eγ t R i j‖ ^ 2 =
        (∑ j : Ω, ‖∑ x : Ω, v x * h x j‖ ^ 2) / t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrow_eq j, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg t), div_pow, Real.sq_sqrt ht.le]
    rw [hstep1]
    calc (∑ j : Ω, ‖∑ x : Ω, v x * h x j‖ ^ 2) / t
        ≤ ((C_h ^ 2 / t) * ∑ x : Ω, ‖v x‖ ^ 2) / t := div_le_div_of_nonneg_right (hop v) ht.le
      _ = (C_h ^ 2 / t ^ 2) * ∑ x ∈ R, ‖Eγ x * h i x‖ ^ 2 := by rw [hv_norm]; ring
      _ ≤ (C_h ^ 2 / t ^ 2) *
            (2 * C₁ ^ 2 * w ^ 2 * t ^ 2 * ∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) :=
          mul_le_mul_of_nonneg_left (coeff_row_l2_sq_le h Eγ U R i ht hEγ) (by positivity)
      _ = (Real.sqrt 2 * C_h * C₁ * w * Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt hsum_nn]; field_simp [ht.ne']
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 2 * C_h * C₁ * w *
      Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) by positivity)]
  exact Real.sqrt_le_sqrt hsq

omit [DecidableEq Ω] in
/-- **Principal Row Mean `ℓ^∞` & Diagonal Mean Bound**. -/
theorem principal_row_mean_linf_and_diag_le {h : Matrix Ω Ω ℂ} (hsym : hᵀ = h)
    (Eγ U : Ω → ℂ) (R : Finset Ω) (i : Ω)
    {C_col C₁ w t : ℝ} (hCcol : 0 ≤ C_col) (hC₁ : 0 ≤ C₁) (hw : 0 ≤ w) (ht : 0 < t)
    (hcol : ∀ j : Ω, ∑ x : Ω, ‖h x j‖ ^ 2 ≤ C_col ^ 2)
    (hEγ : ∀ x ∈ R, ‖Eγ x‖ ≤ C₁ * w * t * (‖U x‖ + Real.sqrt t)) :
    (∀ j : Ω, ‖sumPrincipalRowMean h Eγ t R i j‖ ≤
      Real.sqrt 2 * C_col * C₁ * w * Real.sqrt t *
        Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t))) ∧
    ‖sumPrincipalDiagMean h Eγ t R i‖ ≤
      Real.sqrt 2 * C_col * C₁ * w * Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) := by
  have hsum_nn : 0 ≤ ∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)
  have hlinf : ∀ j : Ω, ‖sumPrincipalRowMean h Eγ t R i j‖ ≤
      Real.sqrt 2 * C_col * C₁ * w * Real.sqrt t *
        Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) := by
    intro j
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq R (fun x => ‖Eγ x * h i x‖) (fun x => ‖h x j‖)
    have hcolR : ∑ x ∈ R, ‖h x j‖ ^ 2 ≤ C_col ^ 2 :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (hcol j)
    have hnum_sq : (∑ x ∈ R, ‖Eγ x * h i x‖ * ‖h x j‖) ^ 2 ≤
        (Real.sqrt 2 * C_col * C₁ * w * t *
          Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t))) ^ 2 := by
      calc (∑ x ∈ R, ‖Eγ x * h i x‖ * ‖h x j‖) ^ 2
          ≤ (∑ x ∈ R, ‖Eγ x * h i x‖ ^ 2) * C_col ^ 2 :=
            le_trans hcs_sq (mul_le_mul_of_nonneg_left hcolR (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ ≤ (2 * C₁ ^ 2 * w ^ 2 * t ^ 2 * ∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) * C_col ^ 2 :=
            mul_le_mul_of_nonneg_right (coeff_row_l2_sq_le h Eγ U R i ht hEγ) (sq_nonneg _)
        _ = _ := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hsum_nn]; ring
    have hnum : ∑ x ∈ R, ‖Eγ x * h i x‖ * ‖h x j‖ ≤
        Real.sqrt 2 * C_col * C₁ * w * t * Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ← Real.sqrt_sq (show 0 ≤ Real.sqrt 2 * C_col * C₁ * w * t *
          Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) by positivity)]
      exact Real.sqrt_le_sqrt hnum_sq
    have hnorm_le : ‖sumPrincipalRowMean h Eγ t R i j‖ ≤ (∑ x ∈ R, ‖Eγ x * h i x‖ * ‖h x j‖) / Real.sqrt t := by
      unfold sumPrincipalRowMean principalRowInc
      rw [← Finset.sum_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg t)
      calc ‖∑ x ∈ R, -(Eγ x) * h i x * h x j‖
          ≤ ∑ x ∈ R, ‖-(Eγ x) * h i x * h x j‖ := norm_sum_le _ _
        _ = ∑ x ∈ R, ‖Eγ x * h i x‖ * ‖h x j‖ :=
            Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_mul, norm_neg, norm_mul]
    calc ‖sumPrincipalRowMean h Eγ t R i j‖
        ≤ (Real.sqrt 2 * C_col * C₁ * w * t *
            Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t))) / Real.sqrt t :=
          le_trans hnorm_le (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg t))
      _ = Real.sqrt 2 * C_col * C₁ * w * Real.sqrt t *
            Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) := by
          field_simp [(Real.sqrt_pos.mpr ht).ne']; rw [Real.sq_sqrt ht.le]; ring
  refine ⟨hlinf, ?_⟩
  rw [sumPrincipalDiagMean_eq_div_sqrt hsym Eγ ht.le R i, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t), div_le_iff₀ (Real.sqrt_pos.mpr ht)]
  linarith [hlinf i]

/-- **Principal `diag(h_i)`-Weighted Row Mean Bound**. -/
theorem principal_diag_h_mean_l2_le (h : Matrix Ω Ω ℂ) (Eγ U : Ω → ℂ) (R : Finset Ω) (i : Ω)
    {C₈ C₁ w t δ : ℝ} (hC₈ : 0 ≤ C₈) (hC₁ : 0 ≤ C₁) (hw : 0 ≤ w) (ht : 0 < t)
    (hdiag_op : ∀ v : Ω → ℂ, ∑ j : Ω, ‖h i j * ∑ x : Ω, v x * h x j‖ ^ 2 ≤
      C₈ ^ 2 * t ^ (δ / 2) * ∑ x : Ω, ‖v x‖ ^ 2)
    (hEγ : ∀ x ∈ R, ‖Eγ x‖ ≤ C₁ * w * t * (‖U x‖ + Real.sqrt t)) :
    Real.sqrt (∑ j : Ω, ‖h i j * sumPrincipalRowMean h Eγ t R i j‖ ^ 2) ≤
      Real.sqrt 2 * C₈ * C₁ * w * Real.sqrt t * t ^ (δ / 4) *
        Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) := by
  let v : Ω → ℂ := fun x => if x ∈ R then -(Eγ x) * h i x else 0
  have hv_norm : ∑ x : Ω, ‖v x‖ ^ 2 = ∑ x ∈ R, ‖Eγ x * h i x‖ ^ 2 := by
    have h1 : ∀ x : Ω, ‖v x‖ ^ 2 = if x ∈ R then ‖Eγ x * h i x‖ ^ 2 else 0 := fun x => by
      dsimp only [v]; split_ifs <;> simp
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hrow_eq : ∀ j : Ω, h i j * sumPrincipalRowMean h Eγ t R i j =
      (h i j * ∑ x : Ω, v x * h x j) / (Real.sqrt t : ℂ) := by
    intro j; unfold sumPrincipalRowMean principalRowInc; rw [← Finset.sum_div, mul_div_assoc]; congr 2
    simp only [v, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_nn : 0 ≤ ∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)
  have hsq : ∑ j : Ω, ‖h i j * sumPrincipalRowMean h Eγ t R i j‖ ^ 2 ≤
      (Real.sqrt 2 * C₈ * C₁ * w * Real.sqrt t * t ^ (δ / 4) *
        Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t))) ^ 2 := by
    have hstep1 : ∑ j : Ω, ‖h i j * sumPrincipalRowMean h Eγ t R i j‖ ^ 2 =
        (∑ j : Ω, ‖h i j * ∑ x : Ω, v x * h x j‖ ^ 2) / t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrow_eq j, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg t), div_pow, Real.sq_sqrt ht.le]
    have hpow_eq : (t ^ (δ / 4)) ^ 2 = t ^ (δ / 2) := by
      rw [← Real.rpow_natCast (t ^ (δ / 4)) 2, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
    rw [hstep1]
    calc (∑ j : Ω, ‖h i j * ∑ x : Ω, v x * h x j‖ ^ 2) / t
        ≤ (C₈ ^ 2 * t ^ (δ / 2) * ∑ x : Ω, ‖v x‖ ^ 2) / t := div_le_div_of_nonneg_right (hdiag_op v) ht.le
      _ = (C₈ ^ 2 * t ^ (δ / 2) / t) * ∑ x ∈ R, ‖Eγ x * h i x‖ ^ 2 := by rw [hv_norm]; ring
      _ ≤ (C₈ ^ 2 * t ^ (δ / 2) / t) *
            (2 * C₁ ^ 2 * w ^ 2 * t ^ 2 * ∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t)) :=
          mul_le_mul_of_nonneg_left (coeff_row_l2_sq_le h Eγ U R i ht hEγ)
            (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _)) ht.le)
      _ = (Real.sqrt 2 * C₈ * C₁ * w * Real.sqrt t * t ^ (δ / 4) *
            Real.sqrt (∑ x ∈ R, ‖h i x‖ ^ 2 * (‖U x‖ ^ 2 + t))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt ht.le, hpow_eq,
            Real.sq_sqrt hsum_nn]; field_simp [ht.ne']
  rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg 2) hC₈) hC₁) hw) (Real.sqrt_nonneg t))
    (Real.rpow_nonneg ht.le _)) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

omit [DecidableEq Ω] in
/-- **Principal Second-Moment, Weighted, Cross-Product & Fourth-Moment Majorants
**. -/
theorem principal_moment_majorants (h : Matrix Ω Ω ℂ) (Fplus : Ω → Ω → ℝ) (U : Ω → ℂ)
    (Eγ2 Eγ4 : Ω → ℝ) (R : Finset Ω) (i : Ω)
    {C₂ C₄ w t C_row C_max H_max : ℝ}
    (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄) (hw : 0 ≤ w) (ht : 0 < t)
    (hFplus_nn : ∀ a b, 0 ≤ Fplus a b)
    (hh_le : ∀ a b, ‖h a b‖ ^ 2 ≤ Fplus a b)
    (hEγ2_nn : ∀ x ∈ R, 0 ≤ Eγ2 x) (hEγ2_le : ∀ x ∈ R, Eγ2 x ≤ C₂ * w * t)
    (hEγ4_le : ∀ x ∈ R, Eγ4 x ≤ C₄ * t)
    (hrow_sum : ∀ a, ∑ b : Ω, Fplus a b ≤ C_row)
    (hmax_entry : ∀ a b, Fplus a b ≤ C_max * t)
    (hH_max : ∀ a, ∑ b : Ω, (Fplus a b) ^ 2 ≤ H_max) :
    (∀ j : Ω, ∑ x ∈ R, Eγ2 x * ‖h i x * h x j‖ ^ 2 / t ≤
        C₂ * w * ∑ x : Ω, Fplus i x * Fplus x j) ∧
    (∑ x ∈ R, Eγ2 x * ‖h i x‖ ^ 4 / t ^ 2 ≤ C₂ * w * H_max / t) ∧
    (∑ x ∈ R, ∑ j : Ω, (Eγ2 x * ‖h i x * h x j‖ ^ 2 / t) * ‖U j‖ ^ 2 ≤
        C₂ * w * ∑ x : Ω, Fplus i x * (∑ j : Ω, Fplus x j * ‖U j‖ ^ 2)) ∧
    (∑ j : Ω, ‖h i j‖ ^ 2 * (∑ x ∈ R, Eγ2 x * ‖h j x‖ ^ 4 / t ^ 2) +
        ∑ x ∈ R, ∑ j : Ω, Eγ4 x * ‖h i x‖ ^ 2 * ‖h x j‖ ^ 6 / t ^ 3 ≤
        (C₂ * w + C₄ * C_max) * C_row * H_max / t) ∧
    (∑ x ∈ R, ∑ j : Ω, Eγ4 x * ‖h i x * h x j‖ ^ 4 / t ^ 2 ≤ C₄ * H_max ^ 2 / t) := by
  have hH_nn : 0 ≤ H_max := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hH_max i)
  have hCmax_nn : 0 ≤ C_max := nonneg_of_mul_nonneg_left (le_trans (hFplus_nn i i) (hmax_entry i i)) ht
  have h4_le : ∀ a b : Ω, ‖h a b‖ ^ 4 ≤ (Fplus a b) ^ 2 := fun a b => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (hh_le a b) 2
  have h1 : ∀ j : Ω, ∑ x ∈ R, Eγ2 x * ‖h i x * h x j‖ ^ 2 / t ≤
      C₂ * w * ∑ x : Ω, Fplus i x * Fplus x j := fun j =>
    calc ∑ x ∈ R, Eγ2 x * ‖h i x * h x j‖ ^ 2 / t
        ≤ ∑ x ∈ R, C₂ * w * (Fplus i x * Fplus x j) := Finset.sum_le_sum fun x hx => by
          rw [norm_mul, mul_pow]
          have hnum := mul_le_mul (hEγ2_le x hx)
            (mul_le_mul (hh_le i x) (hh_le x j) (sq_nonneg _) (hFplus_nn i x)) (by positivity) (by positivity)
          exact le_trans (div_le_div_of_nonneg_right hnum ht.le) (by field_simp [ht.ne']; rfl)
      _ = C₂ * w * ∑ x ∈ R, Fplus i x * Fplus x j := (Finset.mul_sum _ _ _).symm
      _ ≤ C₂ * w * ∑ x : Ω, Fplus i x * Fplus x j := mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hFplus_nn i x) (hFplus_nn x j)) (mul_nonneg hC₂ hw)
  have h2_any : ∀ a : Ω, ∑ x ∈ R, Eγ2 x * ‖h a x‖ ^ 4 / t ^ 2 ≤ C₂ * w * H_max / t := fun a =>
    calc ∑ x ∈ R, Eγ2 x * ‖h a x‖ ^ 4 / t ^ 2
        ≤ ∑ x ∈ R, (C₂ * w / t) * (Fplus a x) ^ 2 := Finset.sum_le_sum fun x hx =>
          le_trans (div_le_div_of_nonneg_right
            (mul_le_mul (hEγ2_le x hx) (h4_le a x) (by positivity) (by positivity)) (sq_nonneg t))
            (by field_simp [ht.ne']; rfl)
      _ = (C₂ * w / t) * ∑ x ∈ R, (Fplus a x) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (C₂ * w / t) * H_max := mul_le_mul_of_nonneg_left
          (le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (hH_max a)) (by positivity)
      _ = C₂ * w * H_max / t := by ring
  have h3 : ∑ x ∈ R, ∑ j : Ω, (Eγ2 x * ‖h i x * h x j‖ ^ 2 / t) * ‖U j‖ ^ 2 ≤
      C₂ * w * ∑ x : Ω, Fplus i x * (∑ j : Ω, Fplus x j * ‖U j‖ ^ 2) :=
    calc ∑ x ∈ R, ∑ j : Ω, (Eγ2 x * ‖h i x * h x j‖ ^ 2 / t) * ‖U j‖ ^ 2
        = ∑ j : Ω, (∑ x ∈ R, Eγ2 x * ‖h i x * h x j‖ ^ 2 / t) * ‖U j‖ ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j : Ω, (C₂ * w * ∑ x : Ω, Fplus i x * Fplus x j) * ‖U j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h1 j) (sq_nonneg _)
      _ = C₂ * w * ∑ x : Ω, Fplus i x * (∑ j : Ω, Fplus x j * ‖U j‖ ^ 2) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h4a : ∑ j : Ω, ‖h i j‖ ^ 2 * (∑ x ∈ R, Eγ2 x * ‖h j x‖ ^ 4 / t ^ 2) ≤
      C₂ * w * C_row * H_max / t :=
    calc ∑ j : Ω, ‖h i j‖ ^ 2 * (∑ x ∈ R, Eγ2 x * ‖h j x‖ ^ 4 / t ^ 2)
        ≤ ∑ j : Ω, Fplus i j * (C₂ * w * H_max / t) := Finset.sum_le_sum fun j _ =>
          mul_le_mul (hh_le i j) (h2_any j)
            (Finset.sum_nonneg fun x hx => div_nonneg (mul_nonneg (hEγ2_nn x hx) (by positivity)) (sq_nonneg _))
            (hFplus_nn i j)
      _ = (∑ j : Ω, Fplus i j) * (C₂ * w * H_max / t) := (Finset.sum_mul _ _ _).symm
      _ ≤ C_row * (C₂ * w * H_max / t) := mul_le_mul_of_nonneg_right (hrow_sum i) (by positivity)
      _ = C₂ * w * C_row * H_max / t := by ring
  have h4b : ∑ x ∈ R, ∑ j : Ω, Eγ4 x * ‖h i x‖ ^ 2 * ‖h x j‖ ^ 6 / t ^ 3 ≤
      C₄ * C_max * C_row * H_max / t := by
    have hinner : ∀ x ∈ R, ∑ j : Ω, Eγ4 x * ‖h i x‖ ^ 2 * ‖h x j‖ ^ 6 / t ^ 3 ≤
        (C₄ * C_max * H_max / t) * Fplus i x := fun x hx =>
      calc ∑ j : Ω, Eγ4 x * ‖h i x‖ ^ 2 * ‖h x j‖ ^ 6 / t ^ 3
          ≤ ∑ j : Ω, (C₄ * C_max / t) * Fplus i x * (Fplus x j) ^ 2 := Finset.sum_le_sum fun j _ => by
            have hcube : ‖h x j‖ ^ 6 ≤ C_max * t * (Fplus x j) ^ 2 := by
              rw [show ‖h x j‖ ^ 6 = ‖h x j‖ ^ 2 * ‖h x j‖ ^ 4 by ring]
              exact mul_le_mul (le_trans (hh_le x j) (hmax_entry x j)) (h4_le x j) (by positivity) (by positivity)
            have hnum := mul_le_mul (mul_le_mul (hEγ4_le x hx) (hh_le i x) (sq_nonneg _) (by positivity))
              hcube (by positivity) (mul_nonneg (by positivity) (hFplus_nn i x))
            exact le_trans (div_le_div_of_nonneg_right hnum (pow_nonneg ht.le 3)) (by field_simp [ht.ne']; rfl)
        _ = (C₄ * C_max / t) * Fplus i x * ∑ j : Ω, (Fplus x j) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (C₄ * C_max / t) * Fplus i x * H_max :=
            mul_le_mul_of_nonneg_left (hH_max x) (mul_nonneg (by positivity) (hFplus_nn i x))
        _ = (C₄ * C_max * H_max / t) * Fplus i x := by ring
    calc ∑ x ∈ R, ∑ j : Ω, Eγ4 x * ‖h i x‖ ^ 2 * ‖h x j‖ ^ 6 / t ^ 3
        ≤ (C₄ * C_max * H_max / t) * ∑ x ∈ R, Fplus i x := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hinner
      _ ≤ (C₄ * C_max * H_max / t) * C_row := mul_le_mul_of_nonneg_left
          (le_trans (Finset.sum_le_univ_sum_of_nonneg fun x => hFplus_nn i x) (hrow_sum i)) (by positivity)
      _ = C₄ * C_max * C_row * H_max / t := by ring
  have h5 : ∑ x ∈ R, ∑ j : Ω, Eγ4 x * ‖h i x * h x j‖ ^ 4 / t ^ 2 ≤ C₄ * H_max ^ 2 / t := by
    have hinner : ∀ x ∈ R, ∑ j : Ω, Eγ4 x * ‖h i x * h x j‖ ^ 4 / t ^ 2 ≤
        (C₄ * H_max / t) * (Fplus i x) ^ 2 := fun x hx =>
      calc ∑ j : Ω, Eγ4 x * ‖h i x * h x j‖ ^ 4 / t ^ 2
          ≤ ∑ j : Ω, (C₄ / t) * (Fplus i x) ^ 2 * (Fplus x j) ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [norm_mul, mul_pow]
            have hnum := mul_le_mul (hEγ4_le x hx)
              (mul_le_mul (h4_le i x) (h4_le x j) (by positivity) (sq_nonneg _)) (by positivity) (by positivity)
            exact le_trans (div_le_div_of_nonneg_right hnum (sq_nonneg t)) (by field_simp [ht.ne']; rfl)
        _ = (C₄ / t) * (Fplus i x) ^ 2 * ∑ j : Ω, (Fplus x j) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (C₄ / t) * (Fplus i x) ^ 2 * H_max :=
            mul_le_mul_of_nonneg_left (hH_max x) (mul_nonneg (by positivity) (sq_nonneg _))
        _ = (C₄ * H_max / t) * (Fplus i x) ^ 2 := by ring
    calc ∑ x ∈ R, ∑ j : Ω, Eγ4 x * ‖h i x * h x j‖ ^ 4 / t ^ 2
        ≤ (C₄ * H_max / t) * ∑ x ∈ R, (Fplus i x) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hinner
      _ ≤ (C₄ * H_max / t) * H_max := mul_le_mul_of_nonneg_left
          (le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (hH_max i)) (by positivity)
      _ = C₄ * H_max ^ 2 / t := by ring
  exact ⟨h1, h2_any i, h3, by linarith [h4a, h4b, show (C₂ * w + C₄ * C_max) * C_row * H_max / t =
    C₂ * w * C_row * H_max / t + C₄ * C_max * C_row * H_max / t by ring], h5⟩

/-- Combining principal term and rank-correction error in `ℓ²` and `ℓ⁴`. -/
lemma norm_add_sq_and_pow_four_le (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 ∧
    ‖a + b‖ ^ 4 ≤ 8 * ‖a‖ ^ 4 + 8 * ‖b‖ ^ 4 := by
  have h2 : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  refine ⟨h2, ?_⟩
  have h4 : ‖a + b‖ ^ 4 ≤ (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) h2 2
  nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2)]

/-- Spatial weight `w_{ij} = (1 + dist(i, j))^β`. -/
def spatialWeight (β : ℝ) (dist : Ω → Ω → ℝ) (i j : Ω) : ℝ :=
  (1 + dist i j) ^ β

omit [Fintype Ω] [DecidableEq Ω] in
lemma spatialWeight_pos {β : ℝ} {dist : Ω → Ω → ℝ} (hnn : ∀ a b, 0 ≤ dist a b) (i j : Ω) :
    0 < spatialWeight β dist i j :=
  Real.rpow_pos_of_pos (by linarith [hnn i j]) β

omit [Fintype Ω] [DecidableEq Ω] in
lemma spatialWeight_self {β : ℝ} {dist : Ω → Ω → ℝ} (hself : ∀ a, dist a a = 0) (i : Ω) :
    spatialWeight β dist i i = 1 := by
  simp [spatialWeight, hself i]

omit [Fintype Ω] [DecidableEq Ω] in
/-- Submultiplicativity `w_{ij} ≤ w_{ix} w_{xj}` for `β ≥ 0`. -/
theorem spatialWeight_submul {β : ℝ} (hβ : 0 ≤ β) {dist : Ω → Ω → ℝ}
    (hnn : ∀ a b, 0 ≤ dist a b) (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (i x j : Ω) :
    spatialWeight β dist i j ≤ spatialWeight β dist i x * spatialWeight β dist x j := by
  unfold spatialWeight
  rw [← Real.mul_rpow (by linarith [hnn i x]) (by linarith [hnn x j])]
  refine Real.rpow_le_rpow (by linarith [hnn i j]) ?_ hβ
  nlinarith [htri i x j, mul_nonneg (hnn i x) (hnn x j)]

omit [Fintype Ω] [DecidableEq Ω] in
/-- Three-step spatial-weight inequality `w_{ij} ≤ 3^β max(w_{iz}, w_{zz'}, w_{z'j})`.
-/
theorem spatialWeight_three_step_le {β : ℝ} (hβ : 0 ≤ β) {dist : Ω → Ω → ℝ}
    (hnn : ∀ a b, 0 ≤ dist a b) (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (i z z' j : Ω) :
    spatialWeight β dist i j ≤
      3 ^ β * max (spatialWeight β dist i z)
        (max (spatialWeight β dist z z') (spatialWeight β dist z' j)) := by
  have hstep : 1 + dist i j ≤ 3 * max (1 + dist i z) (max (1 + dist z z') (1 + dist z' j)) := by
    have := htri i z j; have := htri z z' j
    have := le_max_left (1 + dist i z) (max (1 + dist z z') (1 + dist z' j))
    have := le_trans (le_max_left (1 + dist z z') (1 + dist z' j)) (le_max_right (1 + dist i z) _)
    have := le_trans (le_max_right (1 + dist z z') (1 + dist z' j)) (le_max_right (1 + dist i z) _)
    linarith
  have hm_nn : 0 ≤ max (1 + dist i z) (max (1 + dist z z') (1 + dist z' j)) :=
    le_trans (by linarith [hnn i z]) (le_max_left _ _)
  have hrpow_max : (max (1 + dist i z) (max (1 + dist z z') (1 + dist z' j))) ^ β ≤
      max (spatialWeight β dist i z) (max (spatialWeight β dist z z') (spatialWeight β dist z' j)) := by
    unfold spatialWeight
    rcases le_total (1 + dist i z) (max (1 + dist z z') (1 + dist z' j)) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total (1 + dist z z') (1 + dist z' j) with h2 | h2
      · rw [max_eq_right h2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · rw [max_eq_left h2]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [max_eq_left h1]; exact le_max_left _ _
  calc spatialWeight β dist i j
      ≤ (3 * max (1 + dist i z) (max (1 + dist z z') (1 + dist z' j))) ^ β :=
        Real.rpow_le_rpow (by linarith [hnn i j]) hstep hβ
    _ = 3 ^ β * (max (1 + dist i z) (max (1 + dist z z') (1 + dist z' j))) ^ β :=
        Real.mul_rpow (by norm_num) hm_nn
    _ ≤ 3 ^ β * max (spatialWeight β dist i z)
          (max (spatialWeight β dist z z') (spatialWeight β dist z' j)) :=
        mul_le_mul_of_nonneg_left hrpow_max (Real.rpow_nonneg (by norm_num) β)

end FilledIncrements

/-!
================================================================================
## Section 3: Weighted Defect Drift/Variance, Discrete Gronwall & 4th-Moment Step

================================================================================
-/

section WeightedDefectAndFourthMoment

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Composite filled vector increment `Z_{ij} = d_{ij} U_j + h_{ij} b_j + d_{ij} b_j`. -/
def defectVecInc (h_i d_i U b : Ω → ℂ) (j : Ω) : ℂ :=
  d_i j * U j + h_i j * b j + d_i j * b j

/-- Exact algebraic decomposition of the weighted defect increment `S'_i - S_i`. -/
theorem weightedDefectStep_eq (h_i d_i U b : Ω → ℂ) (i : Ω) :
    (∑ j ∈ Finset.univ.erase i, ‖(h_i j + d_i j) * (U j + b j)‖ ^ 2) -
      (∑ j ∈ Finset.univ.erase i, ‖h_i j * U j‖ ^ 2) =
      2 * (∑ j ∈ Finset.univ.erase i, (star (h_i j * U j) * defectVecInc h_i d_i U b j).re) +
        ∑ j ∈ Finset.univ.erase i, ‖defectVecInc h_i d_i U b j‖ ^ 2 := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hprod : (h_i j + d_i j) * (U j + b j) = h_i j * U j + defectVecInc h_i d_i U b j := by
    unfold defectVecInc; ring
  rw [hprod]
  have hns : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hns _, hns _, hns _]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

/-- **Principal Linear Pairing Variance Bound for `S_i`**:
`∑_x |h_{ix}|² |∑_{j ≠ i} conj(h_{ij}) h_{xj} |U_j|²|² ≤ C₈² t^{δ/2 + η} U_max² S_i`. -/
theorem weightedDefect_principal_var_le (h : Matrix Ω Ω ℂ) (U : Ω → ℂ) (i : Ω)
    {C₈ t δ η U_max : ℝ} (ht : 0 < t) (hU_max : ∀ j : Ω, ‖U j‖ ≤ U_max)
    (hdiag_op : ∀ v : Ω → ℂ, ∑ x : Ω, ‖h i x * ∑ j : Ω, h x j * v j‖ ^ 2 ≤
      C₈ ^ 2 * t ^ (δ / 2 + η) * ∑ j : Ω, ‖v j‖ ^ 2) :
    ∑ x : Ω, ‖h i x‖ ^ 2 *
        ‖∑ j ∈ Finset.univ.erase i, star (h i j) * h x j * (‖U j‖ ^ 2 : ℂ)‖ ^ 2 ≤
      C₈ ^ 2 * t ^ (δ / 2 + η) * U_max ^ 2 * rowWeightedDefect (offDiagKernel h) U i := by
  let v : Ω → ℂ := fun j => if j = i then 0 else star (h i j) * (‖U j‖ ^ 2 : ℂ)
  have hlhs_eq : ∑ x : Ω, ‖h i x‖ ^ 2 *
      ‖∑ j ∈ Finset.univ.erase i, star (h i j) * h x j * (‖U j‖ ^ 2 : ℂ)‖ ^ 2 =
      ∑ x : Ω, ‖h i x * ∑ j : Ω, h x j * v j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, mul_pow]; congr 1
    apply congrArg (fun c : ℂ => ‖c‖ ^ 2)
    rw [← Finset.add_sum_erase Finset.univ (fun j => h x j * v j) (Finset.mem_univ i)]
    simp only [v, ite_true, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]; ring
  have hv_le : ∑ j : Ω, ‖v j‖ ^ 2 ≤ U_max ^ 2 * rowWeightedDefect (offDiagKernel h) U i := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => ‖v j‖ ^ 2) (Finset.mem_univ i)]
    simp only [v, ite_true, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    unfold rowWeightedDefect offDiagKernel; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [ite_eq_right hji, ite_eq_right (Ne.symm hji), norm_mul, norm_star, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
    have hU2 : ‖U j‖ ^ 2 ≤ U_max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hU_max j) 2
    have := mul_le_mul_of_nonneg_left hU2 (mul_nonneg (sq_nonneg ‖h i j‖) (sq_nonneg ‖U j‖)); linarith
  rw [hlhs_eq]
  have := mul_le_mul_of_nonneg_left hv_le (mul_nonneg (sq_nonneg C₈) (Real.rpow_nonneg ht.le (δ / 2 + η)))
  linarith [hdiag_op v]

/-- **`w`-Uniform Weighted Defect Drift Bound**:
`Σ Y_i ≤ C_w * w * M_l + C_err * t^δ` with `C_w` independent of small `w`. -/
theorem weightedDefect_drift_le
    {S_i M_l w t t_d t_e drift_dU drift_hb drift_db var_Z C₁ C₂ C₃ C₄ C₅ : ℝ}
    (hSi_nn : 0 ≤ S_i) (hSi_le : S_i ≤ M_l) (hMl_nn : 0 ≤ M_l) (hMl_le1 : M_l ≤ 1)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (ht_d : 0 ≤ t_d) (ht_e : 0 ≤ t_e)
    (ht_le : t ≤ t_d) (hte_le : t_e ≤ t_d)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    (hdU : drift_dU ≤ C₁ * Real.sqrt S_i * (w * Real.sqrt (S_i + t) + t_e))
    (hhb : drift_hb ≤ C₂ * Real.sqrt S_i * (w * Real.sqrt (C₃ * M_l + C₃ * t) + t_e))
    (hdb : drift_db ≤ C₄ * Real.sqrt (C₅ * w * M_l + t_e) * Real.sqrt t_d)
    (hZ : var_Z ≤ C₅ * w * M_l + C₄ * t_d) :
    2 * (drift_dU + drift_hb + drift_db) + var_Z ≤
      (2 * C₁ + C₂ * (1 + C₃) + C₄ * C₅ + C₅) * w * M_l +
        (C₁ * (w + 2) + C₂ * (w * C₃ + 2) + C₄ * 3) * t_d := by
  have hsqrtS_le1 : Real.sqrt S_i ≤ 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (le_trans hSi_le hMl_le1)
  have h1 : Real.sqrt S_i * Real.sqrt (S_i + t) ≤ S_i + t / 2 := by
    nlinarith [sq_nonneg (Real.sqrt S_i - Real.sqrt (S_i + t)),
      Real.sq_sqrt hSi_nn, Real.sq_sqrt (add_nonneg hSi_nn ht)]
  have h2 : Real.sqrt S_i * Real.sqrt (C₃ * M_l + C₃ * t) ≤ (S_i + C₃ * M_l + C₃ * t) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt S_i - Real.sqrt (C₃ * M_l + C₃ * t)),
      Real.sq_sqrt hSi_nn, Real.sq_sqrt (add_nonneg (mul_nonneg hC₃ hMl_nn) (mul_nonneg hC₃ ht))]
  have h3 : Real.sqrt (C₅ * w * M_l + t_e) * Real.sqrt t_d ≤ (C₅ * w * M_l + t_e + t_d) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (C₅ * w * M_l + t_e) - Real.sqrt t_d),
      Real.sq_sqrt (add_nonneg (mul_nonneg (mul_nonneg hC₅ hw) hMl_nn) ht_e), Real.sq_sqrt ht_d]
  have hb_te : Real.sqrt S_i * t_e ≤ t_d := by
    have := mul_le_mul_of_nonneg_right hsqrtS_le1 ht_e; linarith
  have hdU' : drift_dU ≤ C₁ * w * M_l + C₁ * (w / 2 + 1) * t_d := by
    have ha := mul_le_mul_of_nonneg_left (show Real.sqrt S_i * Real.sqrt (S_i + t) ≤ M_l + t_d / 2 by linarith) hw
    have hc := mul_le_mul_of_nonneg_left (add_le_add ha hb_te) hC₁
    linarith
  have hhb' : drift_hb ≤ C₂ * (1 + C₃) / 2 * w * M_l + C₂ * (w * C₃ / 2 + 1) * t_d := by
    have ha := mul_le_mul_of_nonneg_left
      (show Real.sqrt S_i * Real.sqrt (C₃ * M_l + C₃ * t) ≤ ((1 + C₃) * M_l + C₃ * t_d) / 2 by nlinarith) hw
    have hc := mul_le_mul_of_nonneg_left (add_le_add ha hb_te) hC₂
    linarith
  have hdb' : drift_db ≤ C₄ * C₅ / 2 * w * M_l + C₄ * t_d := by
    have hc := mul_le_mul_of_nonneg_left (show Real.sqrt (C₅ * w * M_l + t_e) * Real.sqrt t_d ≤
      (C₅ * w * M_l + 2 * t_d) / 2 by linarith) hC₄
    linarith
  linarith

/-- Elementary harmonic-sum upper bound `∑_{l < n} 1 / (J - l) ≤ 1 + log J`. -/
theorem harmonic_sum_le_one_add_log {J n : ℕ} (hJ : 1 ≤ J) (hn : n ≤ J) :
    ∑ l ∈ Finset.range n, (1 : ℝ) / ((J - l : ℕ) : ℝ) ≤ 1 + Real.log (J : ℝ) := by
  have hfull : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        rw [Finset.sum_range_succ]
        have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hr1_pos hr_pos)
        rw [Real.log_div hr1_pos.ne' hr_pos.ne'] at hinv
        have hsimp : 1 - (((r + 1 : ℕ) : ℝ) / (r : ℝ))⁻¹ = (1 : ℝ) / ((r + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hr_pos.ne', (by positivity : (r : ℝ) + 1 ≠ 0)]; ring
        linarith [ih hr1]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (fun l _ _ => by positivity : ∀ l ∈ Finset.range J, l ∉ Finset.range n → (0 : ℝ) ≤ 1 / ((J - l : ℕ) : ℝ))
  have hrev : ∑ l ∈ Finset.range J, (1 : ℝ) / ((J - l : ℕ) : ℝ) =
      ∑ k ∈ Finset.range J, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) J]
    exact Finset.sum_congr rfl fun l hl => by congr 2; have := Finset.mem_range.mp hl; omega
  exact le_trans hsub (hrev ▸ hfull J hJ)

/-- **Discrete Gronwall Inequality**:
`M_n ≤ A + α ∑_{l < n} M_l / j_l` implies `M_n ≤ A ∏_{l < n} (1 + α/j_l) ≤ A exp(α ∑_{l < n} 1/j_l)`. -/
theorem discrete_gronwall_prod {M j : ℕ → ℝ} {A α : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hα : 0 ≤ α) (hj : ∀ l < N, 0 < j l)
    (hrec : ∀ n ≤ N, M n ≤ A + α * ∑ l ∈ Finset.range n, M l / j l) :
    ∀ n ≤ N,
      M n ≤ A * ∏ l ∈ Finset.range n, (1 + α / j l) ∧
      M n ≤ A * Real.exp (α * ∑ l ∈ Finset.range n, 1 / j l) := by
  have hstrong : ∀ n ≤ N,
      A + α * ∑ l ∈ Finset.range n, M l / j l ≤ A * ∏ l ∈ Finset.range n, (1 + α / j l) := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hn
      have hih := ih hkN.le
      have hMk := le_trans (hrec k hkN.le) hih
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hterm := mul_le_mul_of_nonneg_left hMk (div_nonneg hα (hj k hkN).le)
      linarith [show α * (M k / j k) = (α / j k) * M k by ring,
        show A * ((∏ l ∈ Finset.range k, (1 + α / j l)) * (1 + α / j k)) =
          A * ∏ l ∈ Finset.range k, (1 + α / j l) + (α / j k) * (A * ∏ l ∈ Finset.range k, (1 + α / j l)) by ring]
  have hexp_prod : ∀ m ≤ N, ∏ l ∈ Finset.range m, (1 + α / j l) ≤
      Real.exp (α * ∑ l ∈ Finset.range m, 1 / j l) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hm
      rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_add α, Real.exp_add]
      have hstep : 1 + α / j k ≤ Real.exp (α * (1 / j k)) := by
        rw [show α * (1 / j k) = α / j k by ring, add_comm]; exact Real.add_one_le_exp _
      exact mul_le_mul (ih hkN.le) hstep (by have := div_nonneg hα (hj k hkN).le; linarith) (Real.exp_pos _).le
  intro n hn
  have hprod_le := le_trans (hrec n hn) (hstrong n hn)
  exact ⟨hprod_le, le_trans hprod_le (mul_le_mul_of_nonneg_left (hexp_prod n hn) hA)⟩

/-- **Gronwall Weighted-Defect Margin Closing**:
if `C' w < d / 4`, then for sufficiently small `t > 0`,
`C₀ * t^r * exp(C' * w * log(2 / t)) < t^{r - d / 2}`. -/
theorem gronwall_weighted_defect_slack {C₀ C' w r d : ℝ}
    (hC₀ : 0 < C₀) (hd : 0 < d) (hCw : C' * w < d / 4) :
    ∃ t_star : ℝ, 0 < t_star ∧ ∀ t : ℝ, 0 < t → t ≤ t_star →
      C₀ * t ^ r * Real.exp (C' * w * Real.log (2 / t)) < t ^ (r - d / 2) := by
  let K : ℝ := C₀ * (2 : ℝ) ^ (C' * w)
  have hK_pos : 0 < K := mul_pos hC₀ (Real.rpow_pos_of_pos (by norm_num) _)
  let t_star : ℝ := min (1 / 2) ((2 * K) ^ (-(4 / d)))
  refine ⟨t_star, lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _), fun t ht0 ht_le => ?_⟩
  have hexp_eq : Real.exp (C' * w * Real.log (2 / t)) = (2 : ℝ) ^ (C' * w) * t ^ (-(C' * w)) := by
    rw [mul_comm (C' * w), ← Real.rpow_def_of_pos (div_pos (by norm_num) ht0),
      Real.div_rpow (by norm_num) ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
  have hlhs_eq : C₀ * t ^ r * Real.exp (C' * w * Real.log (2 / t)) = K * t ^ (r - C' * w) := by
    rw [hexp_eq, show C₀ * t ^ r * ((2 : ℝ) ^ (C' * w) * t ^ (-(C' * w))) =
      K * (t ^ r * t ^ (-(C' * w))) by dsimp only [K]; ring, ← Real.rpow_add ht0, sub_eq_add_neg]
  have hpow_le : t ^ (d / 4) ≤ (2 * K)⁻¹ := by
    calc t ^ (d / 4) ≤ ((2 * K) ^ (-(4 / d))) ^ (d / 4) :=
          Real.rpow_le_rpow ht0.le (le_trans ht_le (min_le_right _ _)) (by linarith)
      _ = (2 * K) ^ (-1 : ℝ) := by rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp [hd.ne']
      _ = (2 * K)⁻¹ := Real.rpow_neg_one (2 * K)
  have hK_mul : K * t ^ (d / 4) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hpow_le hK_pos.le
    exact le_trans this (by field_simp [hK_pos.ne']; rfl)
  have ht_le1 : t ≤ 1 := le_trans ht_le (le_trans (min_le_left _ _) (by norm_num))
  have htd := Real.rpow_le_rpow_of_exponent_ge ht0 ht_le1 (show d / 4 ≤ d / 2 - C' * w by linarith)
  rw [hlhs_eq, show r - C' * w = (r - d / 2) + (d / 2 - C' * w) by ring, Real.rpow_add ht0]
  have htr_pos : 0 < t ^ (r - d / 2) := Real.rpow_pos_of_pos ht0 _
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htd hK_pos.le) htr_pos.le
  have h2 := mul_le_mul_of_nonneg_right hK_mul htr_pos.le
  linarith [show K * (t ^ (r - d / 2) * t ^ (d / 2 - C' * w)) =
    K * t ^ (d / 2 - C' * w) * t ^ (r - d / 2) by ring]

/-- Exact complex algebraic 4th-power decomposition:
`|a + δ|^4 - |a|^4 = 4 |a|^2 Re(conj(a) δ) + q` with `|q| ≤ 8 |a|^2 |δ|^2 + 3 |δ|^4`. -/
theorem norm_add_pow_four_decomp (a δ : ℂ) :
    |‖a + δ‖ ^ 4 - ‖a‖ ^ 4 - 4 * ‖a‖ ^ 2 * (star a * δ).re| ≤
      8 * ‖a‖ ^ 2 * ‖δ‖ ^ 2 + 3 * ‖δ‖ ^ 4 := by
  have hns : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  set r : ℝ := (star a * δ).re
  have hsq : ‖a + δ‖ ^ 2 = ‖a‖ ^ 2 + 2 * r + ‖δ‖ ^ 2 := by
    rw [hns (a + δ), hns a, hns δ]; dsimp only [r]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  have hexpand : ‖a + δ‖ ^ 4 - ‖a‖ ^ 4 - 4 * ‖a‖ ^ 2 * r =
      (2 * ‖a‖ ^ 2 * ‖δ‖ ^ 2 + 4 * r ^ 2 + ‖δ‖ ^ 4) + 4 * r * ‖δ‖ ^ 2 := by
    rw [show ‖a + δ‖ ^ 4 = (‖a + δ‖ ^ 2) ^ 2 by ring, hsq]; ring
  have hr_abs : |r| ≤ ‖a‖ * ‖δ‖ := by
    dsimp only [r]; exact le_trans (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_star])
  have hr_sq : r ^ 2 ≤ ‖a‖ ^ 2 * ‖δ‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg r) hr_abs 2; rwa [sq_abs, mul_pow] at this
  have hr_cub : |r| * ‖δ‖ ^ 2 ≤ (‖a‖ ^ 2 * ‖δ‖ ^ 2 + ‖δ‖ ^ 4) / 2 := by
    have := mul_le_mul_of_nonneg_right hr_abs (sq_nonneg ‖δ‖)
    nlinarith [sq_nonneg (‖a‖ - ‖δ‖), sq_nonneg ‖δ‖]
  rw [hexpand]
  have hpos : 0 ≤ 2 * ‖a‖ ^ 2 * ‖δ‖ ^ 2 + 4 * r ^ 2 + ‖δ‖ ^ 4 := by positivity
  have htri : |(2 * ‖a‖ ^ 2 * ‖δ‖ ^ 2 + 4 * r ^ 2 + ‖δ‖ ^ 4) + 4 * r * ‖δ‖ ^ 2| ≤
      (2 * ‖a‖ ^ 2 * ‖δ‖ ^ 2 + 4 * r ^ 2 + ‖δ‖ ^ 4) + 4 * |r| * ‖δ‖ ^ 2 :=
    le_trans (abs_add_le _ _) (by
      rw [abs_of_nonneg hpos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (sq_nonneg ‖δ‖)])
  linarith

/-- **4th-Moment Step Decomposition**. -/
theorem fourthSum_step_decomp (h_i d_i : Ω → ℂ) (i : Ω) :
    let L_i := 4 * ∑ j ∈ Finset.univ.erase i, ‖h_i j‖ ^ 2 * (star (h_i j) * d_i j).re
    let Q_i := (∑ j ∈ Finset.univ.erase i, ‖h_i j + d_i j‖ ^ 4) -
      (∑ j ∈ Finset.univ.erase i, ‖h_i j‖ ^ 4) - L_i
    (∑ j ∈ Finset.univ.erase i, ‖h_i j + d_i j‖ ^ 4) -
      (∑ j ∈ Finset.univ.erase i, ‖h_i j‖ ^ 4) = L_i + Q_i ∧
    |Q_i| ≤ 8 * (∑ j ∈ Finset.univ.erase i, ‖h_i j‖ ^ 2 * ‖d_i j‖ ^ 2) +
      3 * (∑ j ∈ Finset.univ.erase i, ‖d_i j‖ ^ 4) := by
  intro L_i Q_i
  refine ⟨by dsimp only [Q_i]; ring, ?_⟩
  have hQ_eq : Q_i = ∑ j ∈ Finset.univ.erase i,
      (‖h_i j + d_i j‖ ^ 4 - ‖h_i j‖ ^ 4 - 4 * ‖h_i j‖ ^ 2 * (star (h_i j) * d_i j).re) := by
    dsimp only [Q_i, L_i]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hQ_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => by
    simpa [mul_assoc] using norm_add_pow_four_decomp (h_i j) (d_i j))

/-- **4th-Moment Linear Drift, Variance & Single-Jump Bounds**. -/
theorem fourthSum_linear_and_jump_bounds (h_i d_i : Ω → ℂ) (i : Ω) :
    let S := Finset.univ.erase i
    let H_i := ∑ j ∈ S, ‖h_i j‖ ^ 4
    let L_i := 4 * ∑ j ∈ S, ‖h_i j‖ ^ 2 * (star (h_i j) * d_i j).re
    |L_i| ≤ 4 * Real.sqrt H_i * Real.sqrt (∑ j ∈ S, ‖h_i j * d_i j‖ ^ 2) ∧
    L_i ^ 2 ≤ 16 * H_i * (∑ j ∈ S, ‖h_i j‖ ^ 2 * ‖d_i j‖ ^ 2) ∧
    |L_i| ≤ 4 * H_i ^ ((3 : ℝ) / 4) * (∑ j ∈ S, ‖d_i j‖ ^ 4) ^ ((1 : ℝ) / 4) ∧
    ∑ j ∈ S, ‖h_i j‖ ^ 2 * ‖d_i j‖ ^ 2 ≤ Real.sqrt H_i * Real.sqrt (∑ j ∈ S, ‖d_i j‖ ^ 4) := by
  intro S H_i L_i
  have hHi_nn : 0 ≤ H_i := Finset.sum_nonneg fun _ _ => by positivity
  have hhd_nn : 0 ≤ ∑ j ∈ S, ‖h_i j‖ ^ 2 * ‖d_i j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hd4_nn : 0 ≤ ∑ j ∈ S, ‖d_i j‖ ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  have hsum_hd_eq : ∑ j ∈ S, ‖h_i j * d_i j‖ ^ 2 = ∑ j ∈ S, ‖h_i j‖ ^ 2 * ‖d_i j‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow]
  have h4a : ∑ j ∈ S, (‖h_i j‖ ^ 2) ^ 2 = H_i := Finset.sum_congr rfl fun _ _ => by ring
  have hL_sq : L_i ^ 2 ≤ 16 * H_i * (∑ j ∈ S, ‖h_i j‖ ^ 2 * ‖d_i j‖ ^ 2) := by
    have habs : |∑ j ∈ S, ‖h_i j‖ ^ 2 * (star (h_i j) * d_i j).re| ≤
        ∑ j ∈ S, ‖h_i j‖ ^ 2 * ‖h_i j * d_i j‖ :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), norm_mul]
        exact mul_le_mul_of_nonneg_left
          (le_trans (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_star])) (sq_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => ‖h_i j‖ ^ 2) (fun j => ‖h_i j * d_i j‖)
    rw [h4a, hsum_hd_eq] at hcs
    have hsq1 : (∑ j ∈ S, ‖h_i j‖ ^ 2 * (star (h_i j) * d_i j).re) ^ 2 ≤
        H_i * ∑ j ∈ S, ‖h_i j‖ ^ 2 * ‖d_i j‖ ^ 2 := by
      rw [← sq_abs]; exact le_trans (pow_le_pow_left₀ (abs_nonneg _) habs 2) hcs
    dsimp only [L_i]; nlinarith
  have hL_abs : |L_i| ≤ 4 * Real.sqrt H_i * Real.sqrt (∑ j ∈ S, ‖h_i j * d_i j‖ ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg L_i), sq_abs,
      ← Real.sqrt_sq (show 0 ≤ 4 * Real.sqrt H_i * Real.sqrt (∑ j ∈ S, ‖h_i j * d_i j‖ ^ 2) by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hR : (4 * Real.sqrt H_i * Real.sqrt (∑ j ∈ S, ‖h_i j * d_i j‖ ^ 2)) ^ 2 =
        16 * H_i * ∑ j ∈ S, ‖h_i j‖ ^ 2 * ‖d_i j‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hHi_nn, hsum_hd_eq, Real.sq_sqrt hhd_nn]; ring
    rw [hR]; exact hL_sq
  have hcs_hd : ∑ j ∈ S, ‖h_i j‖ ^ 2 * ‖d_i j‖ ^ 2 ≤ Real.sqrt H_i * Real.sqrt (∑ j ∈ S, ‖d_i j‖ ^ 4) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => ‖h_i j‖ ^ 2) (fun j => ‖d_i j‖ ^ 2)
    have h4b : ∑ j ∈ S, (‖d_i j‖ ^ 2) ^ 2 = ∑ j ∈ S, ‖d_i j‖ ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
    rw [h4a, h4b] at hcs
    rw [← Real.sqrt_sq hhd_nn, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt H_i * Real.sqrt (∑ j ∈ S, ‖d_i j‖ ^ 4))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hHi_nn, Real.sq_sqrt hd4_nn]; exact hcs
  have hL_holder : |L_i| ≤ 4 * H_i ^ ((3 : ℝ) / 4) * (∑ j ∈ S, ‖d_i j‖ ^ 4) ^ ((1 : ℝ) / 4) := by
    calc |L_i| ≤ 4 * Real.sqrt H_i * Real.sqrt (Real.sqrt H_i * Real.sqrt (∑ j ∈ S, ‖d_i j‖ ^ 4)) := by
            rw [hsum_hd_eq] at hL_abs
            exact le_trans hL_abs (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcs_hd) (by positivity))
      _ = 4 * H_i ^ ((3 : ℝ) / 4) * (∑ j ∈ S, ‖d_i j‖ ^ 4) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_mul (Real.sqrt_nonneg H_i)]; simp_rw [Real.sqrt_eq_rpow]
            rw [← Real.rpow_mul hHi_nn, ← Real.rpow_mul hd4_nn,
              mul_assoc, ← mul_assoc (H_i ^ (1 / 2 : ℝ)), ← Real.rpow_add' hHi_nn (by norm_num)]
            norm_num; ring
  exact ⟨hL_abs, hL_sq, hL_holder, hcs_hd⟩

end WeightedDefectAndFourthMoment

/-!
================================================================================
## Section 4: Local Passive Rows/Columns, Weighted Neumann Divisor & Cube Poincaré

================================================================================
-/

section PassiveAndPoincare

/-- Finite-dimensional invertibility from trivial kernel: `M *ᵥ v = 0 → v = 0` implies
`M * M⁻¹ = 1 ∧ M⁻¹ * M = 1`. -/
private lemma matrix_inv_of_ker_trivial {Z : Type*} [Fintype Z] [DecidableEq Z]
    {M : Matrix Z Z ℂ} (hker : ∀ v : Z → ℂ, M *ᵥ v = 0 → v = 0) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  have hinj : Function.Injective (Matrix.toLin' M) := fun u v huv =>
    sub_eq_zero.mp (hker (u - v) (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr huv))
  let e : (Z → ℂ) ≃ₗ[ℂ] (Z → ℂ) :=
    LinearEquiv.ofBijective (Matrix.toLin' M) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Minv : Matrix Z Z ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hR : M * Minv = 1 := Matrix.toLin'.injective (by
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => e.apply_symm_apply v)
  have hL : Minv * M = 1 := Matrix.toLin'.injective (by
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => e.symm_apply_apply v)
  rw [Matrix.inv_eq_right_inv hR]; exact ⟨hR, hL⟩

/-- **Passive Ward `ℓ²` and Radius-Split `ℓ⁴` Bounds**. -/
theorem passive_ward_l2_and_fourth_split {Ω : Type*} [DecidableEq Ω]
    (G : Matrix Ω Ω ℂ) (A_act K₀ : Finset Ω) (dist : Ω → Ω → ℝ) (γ : Ω → ℝ) (i : Ω)
    {c_damp A_bd t R β : ℝ} {N_near : ℕ}
    (hc : 0 < c_damp) (ht : 0 < t) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hward : ∑ x ∈ A_act, γ x * ‖G i x‖ ^ 2 ≤ (G i i).im)
    (hγ : ∀ x ∈ A_act, c_damp * t ≤ γ x)
    (him : (G i i).im ≤ 2 * A_bd)
    (hunw : ∀ x ∈ K₀ ∩ A_act, ‖G i x‖ ≤ 2 * A_bd)
    (hwtd : ∀ x ∈ K₀ ∩ A_act, spatialWeight β dist i x * ‖G i x‖ ≤ 2 * A_bd)
    (hnear : ((K₀ ∩ A_act).filter (fun x => dist i x ≤ R)).card ≤ N_near) :
    t * ∑ x ∈ A_act, ‖G i x‖ ^ 2 ≤ 2 * A_bd / c_damp ∧
    t * ∑ x ∈ K₀ ∩ A_act, ‖G i x‖ ^ 4 ≤
      t * (N_near : ℝ) * (2 * A_bd) ^ 4 +
        (2 * A_bd) ^ 2 * (1 + R) ^ (-(2 * β)) * (2 * A_bd / c_damp) := by
  have hl2 : t * ∑ x ∈ A_act, ‖G i x‖ ^ 2 ≤ 2 * A_bd / c_damp := by
    refine (le_div_iff₀' hc).mpr ?_
    calc c_damp * (t * ∑ x ∈ A_act, ‖G i x‖ ^ 2)
        = ∑ x ∈ A_act, (c_damp * t) * ‖G i x‖ ^ 2 := by rw [← mul_assoc, Finset.mul_sum]
      _ ≤ ∑ x ∈ A_act, γ x * ‖G i x‖ ^ 2 :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hγ x hx) (sq_nonneg _)
      _ ≤ 2 * A_bd := le_trans hward him
  refine ⟨hl2, ?_⟩
  let S_all := K₀ ∩ A_act
  have hsplit := (Finset.sum_filter_add_sum_filter_not S_all (fun x => dist i x ≤ R) (fun x => ‖G i x‖ ^ 4)).symm
  have hnear_bd : t * ∑ x ∈ S_all.filter (fun x => dist i x ≤ R), ‖G i x‖ ^ 4 ≤
      t * (N_near : ℝ) * (2 * A_bd) ^ 4 := by
    have hsum : ∑ x ∈ S_all.filter (fun x => dist i x ≤ R), ‖G i x‖ ^ 4 ≤ (N_near : ℝ) * (2 * A_bd) ^ 4 :=
      calc ∑ x ∈ S_all.filter (fun x => dist i x ≤ R), ‖G i x‖ ^ 4
          ≤ ∑ _x ∈ S_all.filter (fun x => dist i x ≤ R), (2 * A_bd) ^ 4 :=
            Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hunw x (Finset.mem_filter.mp hx).1) 4
        _ ≤ (N_near : ℝ) * (2 * A_bd) ^ 4 := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnear) (by positivity)
    have := mul_le_mul_of_nonneg_left hsum ht.le; linarith
  have hfar_bd : t * ∑ x ∈ S_all.filter (fun x => ¬dist i x ≤ R), ‖G i x‖ ^ 4 ≤
      (2 * A_bd) ^ 2 * (1 + R) ^ (-(2 * β)) * (2 * A_bd / c_damp) := by
    have h1R_pos : 0 < 1 + R := by linarith
    have hpt : ∀ x ∈ S_all.filter (fun x => ¬dist i x ≤ R),
        ‖G i x‖ ^ 4 ≤ (2 * A_bd) ^ 2 * (1 + R) ^ (-(2 * β)) * ‖G i x‖ ^ 2 := by
      intro x hx
      have hgt : R < dist i x := lt_of_not_ge (Finset.mem_filter.mp hx).2
      have hG_le : ‖G i x‖ ≤ (2 * A_bd) * (1 + R) ^ (-β) := by
        rw [Real.rpow_neg h1R_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1R_pos β)]
        calc ‖G i x‖ * (1 + R) ^ β = (1 + R) ^ β * ‖G i x‖ := mul_comm _ _
          _ ≤ spatialWeight β dist i x * ‖G i x‖ :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1R_pos.le (by linarith) hβ) (norm_nonneg _)
          _ ≤ 2 * A_bd := hwtd x (Finset.mem_filter.mp hx).1
      have hG2 : ‖G i x‖ ^ 2 ≤ (2 * A_bd) ^ 2 * (1 + R) ^ (-(2 * β)) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hG_le 2
        rw [mul_pow, ← Real.rpow_natCast ((1 + R) ^ (-β)) 2, ← Real.rpow_mul h1R_pos.le] at hsq
        convert hsq using 2; push_cast; ring
      rw [show ‖G i x‖ ^ 4 = ‖G i x‖ ^ 2 * ‖G i x‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hG2 (sq_nonneg _)
    have hsub : S_all.filter (fun x => ¬dist i x ≤ R) ⊆ A_act :=
      fun x hx => (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
    calc t * ∑ x ∈ S_all.filter (fun x => ¬dist i x ≤ R), ‖G i x‖ ^ 4
        ≤ (2 * A_bd) ^ 2 * (1 + R) ^ (-(2 * β)) *
            (t * ∑ x ∈ S_all.filter (fun x => ¬dist i x ≤ R), ‖G i x‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) ht.le
          rw [← Finset.mul_sum] at this; linarith
      _ ≤ (2 * A_bd) ^ 2 * (1 + R) ^ (-(2 * β)) * (2 * A_bd / c_damp) :=
          mul_le_mul_of_nonneg_left
            (le_trans (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) ht.le) hl2)
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h1R_pos.le _))
  rw [hsplit, mul_add]; exact add_le_add hnear_bd hfar_bd

/-- **Weighted Neumann Passive Divisor Bound**:
if `w_{ab} |G_{ab}| ≤ 2 A`, `w ≥ 1`, `w_{aa} = 1`, `w` submultiplicative, and `2 A ∑ |d_z| < 1`,
then `M = 1 + G diag(d)` is invertible and `B = diag(d) M⁻¹` satisfies
`∑_{z, z'} w_{z z'} |B_{z z'}| ≤ (∑ |d_z|) / (1 - 2 A ∑ |d_z|)`. -/
theorem weighted_neumann_divisor_bound {Z : Type*} [Fintype Z] [DecidableEq Z]
    (G : Matrix Z Z ℂ) (d : Z → ℂ) (w : Z → Z → ℝ) {A_bd : ℝ} (hA : 0 ≤ A_bd)
    (hw_ge1 : ∀ a b, 1 ≤ w a b) (hw_self : ∀ a, w a a = 1)
    (hw_submul : ∀ a b c, w a c ≤ w a b * w b c)
    (hG : ∀ a b, w a b * ‖G a b‖ ≤ 2 * A_bd)
    (hsmall : 2 * A_bd * ∑ z : Z, ‖d z‖ < 1) :
    let M : Matrix Z Z ℂ := 1 + G * Matrix.diagonal d
    let B : Matrix Z Z ℂ := Matrix.diagonal d * M⁻¹
    (M * M⁻¹ = 1 ∧ M⁻¹ * M = 1) ∧
    ∑ z : Z, ∑ z' : Z, w z z' * ‖B z z'‖ ≤
      (∑ z : Z, ‖d z‖) / (1 - 2 * A_bd * ∑ z : Z, ‖d z‖) := by
  intro M B
  have hG_unw : ∀ a b, ‖G a b‖ ≤ 2 * A_bd := fun a b =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right (hw_ge1 a b) (norm_nonneg (G a b))) (hG a b)
  have hker : ∀ v : Z → ℂ, M *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_cases hne : (Finset.univ : Finset Z).Nonempty
    · obtain ⟨z₀, _, hz₀⟩ := Finset.exists_max_image Finset.univ (fun z => ‖v z‖) hne
      have hv_exp : v + (G * Matrix.diagonal d) *ᵥ v = 0 := by
        rwa [show M *ᵥ v = v + (G * Matrix.diagonal d) *ᵥ v by
          dsimp only [M]; rw [Matrix.add_mulVec, Matrix.one_mulVec]] at hv
      have hrow : v z₀ = -(∑ z : Z, G z₀ z * d z * v z) := by
        have h0 := congrFun hv_exp z₀
        simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.mul_diagonal] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hbound : ‖v z₀‖ ≤ (2 * A_bd * ∑ z : Z, ‖d z‖) * ‖v z₀‖ := by
        conv_lhs => rw [hrow, norm_neg]
        calc ‖∑ z : Z, G z₀ z * d z * v z‖
            ≤ ∑ z : Z, ‖G z₀ z * d z * v z‖ := norm_sum_le _ _
          _ ≤ ∑ z : Z, (2 * A_bd) * ‖d z‖ * ‖v z₀‖ := Finset.sum_le_sum fun z _ => by
              rw [norm_mul, norm_mul]
              exact mul_le_mul (mul_le_mul_of_nonneg_right (hG_unw z₀ z) (norm_nonneg _))
                (hz₀ z (Finset.mem_univ z)) (norm_nonneg _) (by positivity)
          _ = (2 * A_bd * ∑ z : Z, ‖d z‖) * ‖v z₀‖ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hv0 : ‖v z₀‖ = 0 := by nlinarith [norm_nonneg (v z₀)]
      funext z; exact norm_eq_zero.mp (le_antisymm (hv0 ▸ hz₀ z (Finset.mem_univ z)) (norm_nonneg _))
    · funext z; exact absurd ⟨z, Finset.mem_univ z⟩ hne
  have hinv := matrix_inv_of_ker_trivial hker
  refine ⟨hinv, ?_⟩
  have hB_eq : B = Matrix.diagonal d - B * G * Matrix.diagonal d := by
    have hBM : B * M = Matrix.diagonal d := by dsimp only [B]; rw [Matrix.mul_assoc, hinv.2, Matrix.mul_one]
    have hexp : B * M = B + B * G * Matrix.diagonal d := by
      dsimp only [M]; rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    exact eq_sub_of_add_eq (hexp.symm.trans hBM)
  let N_B : ℝ := ∑ z : Z, ∑ z' : Z, w z z' * ‖B z z'‖
  have hN_diag : ∑ z : Z, ∑ z' : Z, w z z' * ‖Matrix.diagonal d z z'‖ = ∑ z : Z, ‖d z‖ :=
    Finset.sum_congr rfl fun z _ => by
      rw [Finset.sum_eq_single z]
      · simp [hw_self z]
      · intro z' _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
      · intro hz; exact absurd (Finset.mem_univ z) hz
  have hN_prod : ∑ z : Z, ∑ z' : Z, w z z' * ‖(B * G * Matrix.diagonal d) z z'‖ ≤
      N_B * (2 * A_bd * ∑ z' : Z, ‖d z'‖) := by
    have hentry : ∀ z z' : Z, (B * G * Matrix.diagonal d) z z' = ∑ k : Z, B z k * G k z' * d z' := fun z z' => by
      rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    calc ∑ z : Z, ∑ z' : Z, w z z' * ‖(B * G * Matrix.diagonal d) z z'‖
        ≤ ∑ z : Z, ∑ z' : Z, ∑ k : Z, w z k * ‖B z k‖ * (2 * A_bd) * ‖d z'‖ :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => by
            rw [hentry z z']
            have hw_nn : 0 ≤ w z z' := le_trans zero_le_one (hw_ge1 z z')
            calc w z z' * ‖∑ k : Z, B z k * G k z' * d z'‖
                ≤ ∑ k : Z, w z z' * (‖B z k‖ * ‖G k z'‖ * ‖d z'‖) := by
                  rw [← Finset.mul_sum]
                  exact mul_le_mul_of_nonneg_left
                    (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => by rw [norm_mul, norm_mul])) hw_nn
              _ ≤ ∑ k : Z, w z k * ‖B z k‖ * (w k z' * ‖G k z'‖) * ‖d z'‖ := Finset.sum_le_sum fun k _ => by
                  have := mul_le_mul_of_nonneg_right (hw_submul z k z') (show 0 ≤ ‖B z k‖ * ‖G k z'‖ * ‖d z'‖ by positivity)
                  linarith
              _ ≤ ∑ k : Z, w z k * ‖B z k‖ * (2 * A_bd) * ‖d z'‖ := Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG k z')
                    (mul_nonneg (le_trans zero_le_one (hw_ge1 z k)) (norm_nonneg _))) (norm_nonneg _)
      _ = N_B * (2 * A_bd * ∑ z' : Z, ‖d z'‖) := by
          have hreord : ∀ z : Z, ∑ z' : Z, ∑ k : Z, w z k * ‖B z k‖ * (2 * A_bd) * ‖d z'‖ =
              (∑ k : Z, w z k * ‖B z k‖) * (2 * A_bd * ∑ z' : Z, ‖d z'‖) := fun z => by
            rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [hreord, ← Finset.sum_mul]; rfl
  have htri : N_B ≤ (∑ z : Z, ∑ z' : Z, w z z' * ‖Matrix.diagonal d z z'‖) +
      ∑ z : Z, ∑ z' : Z, w z z' * ‖(B * G * Matrix.diagonal d) z z'‖ := by
    dsimp only [N_B]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z' _ => ?_
    have hpt : B z z' = Matrix.diagonal d z z' - (B * G * Matrix.diagonal d) z z' :=
      congrFun (congrFun hB_eq z) z'
    rw [hpt, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (le_trans zero_le_one (hw_ge1 z z'))
  exact (le_div_iff₀ (sub_pos.mpr hsmall)).mpr (by linarith [htri, hN_diag, hN_prod])

/-- **Far-Reversal Passive Jump Bound**. -/
theorem passive_far_reversal_jump_le {Ω : Type*} (G B : Ω → Ω → ℂ) (Z : Finset Ω)
    (dist : Ω → Ω → ℝ) (i j : Ω) {β A_bd R_min : ℝ}
    (hβ : 0 ≤ β) (hA : 0 ≤ A_bd) (hR : 0 ≤ R_min)
    (hdist_nn : ∀ a b, 0 ≤ dist a b) (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hG : ∀ a b, spatialWeight β dist a b * ‖G a b‖ ≤ 2 * A_bd)
    (hfar_i : ∀ z ∈ Z, R_min ≤ dist i z) (hfar_j : ∀ z' ∈ Z, R_min ≤ dist z' j) :
    spatialWeight β dist i j * ‖∑ z ∈ Z, ∑ z' ∈ Z, G i z * B z z' * G z' j‖ ≤
      3 ^ β * (2 * A_bd) ^ 2 * (1 + R_min) ^ (-β) *
        ∑ z ∈ Z, ∑ z' ∈ Z, spatialWeight β dist z z' * ‖B z z'‖ := by
  have h1R_pos : 0 < 1 + R_min := by linarith
  have hw_ge1 : ∀ a b, 1 ≤ spatialWeight β dist a b := fun a b =>
    Real.one_le_rpow (by linarith [hdist_nn a b]) hβ
  have hG_unw : ∀ a b, ‖G a b‖ ≤ 2 * A_bd := fun a b =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right (hw_ge1 a b) (norm_nonneg (G a b))) (hG a b)
  have hG_far : ∀ a b, R_min ≤ dist a b → ‖G a b‖ ≤ 2 * A_bd * (1 + R_min) ^ (-β) := fun a b hab => by
    rw [Real.rpow_neg h1R_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1R_pos β)]
    calc ‖G a b‖ * (1 + R_min) ^ β = (1 + R_min) ^ β * ‖G a b‖ := mul_comm _ _
      _ ≤ spatialWeight β dist a b * ‖G a b‖ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1R_pos.le (by linarith) hβ) (norm_nonneg _)
      _ ≤ 2 * A_bd := hG a b
  have hterm : ∀ z ∈ Z, ∀ z' ∈ Z,
      spatialWeight β dist i j * ‖G i z * B z z' * G z' j‖ ≤
        3 ^ β * (2 * A_bd) ^ 2 * (1 + R_min) ^ (-β) * (spatialWeight β dist z z' * ‖B z z'‖) := by
    intro z hz z' hz'
    rw [norm_mul, norm_mul]
    have h3 := spatialWeight_three_step_le hβ hdist_nn hdist_tri i z z' j
    have hGi_far := hG_far i z (hfar_i z hz)
    have hGj_far := hG_far z' j (hfar_j z' hz')
    have hM_bound : max (spatialWeight β dist i z)
        (max (spatialWeight β dist z z') (spatialWeight β dist z' j)) * (‖G i z‖ * ‖B z z'‖ * ‖G z' j‖) ≤
        (2 * A_bd) ^ 2 * (1 + R_min) ^ (-β) * (spatialWeight β dist z z' * ‖B z z'‖) := by
      have h1R_nn : 0 ≤ (1 + R_min) ^ (-β) := Real.rpow_nonneg h1R_pos.le _
      have hwB : ‖B z z'‖ ≤ spatialWeight β dist z z' * ‖B z z'‖ := by
        simpa using mul_le_mul_of_nonneg_right (hw_ge1 z z') (norm_nonneg (B z z'))
      rcases le_total (spatialWeight β dist i z) (max (spatialWeight β dist z z') (spatialWeight β dist z' j)) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total (spatialWeight β dist z z') (spatialWeight β dist z' j) with h2 | h2
        · rw [max_eq_right h2]
          have := mul_le_mul (mul_le_mul hGi_far (hG z' j) (mul_nonneg (spatialWeight_pos hdist_nn _ _).le (norm_nonneg _)) (by positivity))
            hwB (norm_nonneg _) (by positivity); linarith
        · rw [max_eq_left h2]
          have := mul_le_mul_of_nonneg_right (mul_le_mul hGi_far (hG_unw z' j) (norm_nonneg _) (by positivity))
            (mul_nonneg (spatialWeight_pos (β := β) hdist_nn z z').le (norm_nonneg (B z z'))); linarith
      · rw [max_eq_left h1]
        have := mul_le_mul (mul_le_mul (hG i z) hGj_far (norm_nonneg _) (by positivity))
          hwB (norm_nonneg _) (by positivity); linarith
    have := mul_le_mul_of_nonneg_left hM_bound (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) β)
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ‖G i z‖ * ‖B z z'‖ * ‖G z' j‖ by positivity)
    linarith
  calc spatialWeight β dist i j * ‖∑ z ∈ Z, ∑ z' ∈ Z, G i z * B z z' * G z' j‖
      ≤ ∑ z ∈ Z, ∑ z' ∈ Z, spatialWeight β dist i j * ‖G i z * B z z' * G z' j‖ := by
        simp_rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
          (spatialWeight_pos hdist_nn i j).le
    _ ≤ ∑ z ∈ Z, ∑ z' ∈ Z, 3 ^ β * (2 * A_bd) ^ 2 * (1 + R_min) ^ (-β) *
          (spatialWeight β dist z z' * ‖B z z'‖) :=
        Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => hterm z hz z' hz'
    _ = _ := by simp_rw [← Finset.mul_sum]

/-- 1D finite-line telescoping squared bound on `Fin L`. -/
private lemma fin_line_diff_sq_le {L : ℕ} (u : Fin L → ℂ) (a b : Fin L) :
    ‖u a - u b‖ ^ 2 ≤ (L : ℝ) * ∑ k : Fin (L - 1), ‖u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩‖ ^ 2 := by
  have hmono : ∀ x y : Fin L, x.1 ≤ y.1 →
      ‖u y - u x‖ ≤ ∑ k : Fin (L - 1), ‖u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩‖ := by
    intro x y hxy
    have htele : ∀ d : ℕ, ∀ (hd : x.1 + d < L),
        ‖u ⟨x.1 + d, hd⟩ - u x‖ ≤
          ∑ k ∈ (Finset.univ : Finset (Fin (L - 1))).filter (fun k => x.1 ≤ k.1 ∧ k.1 < x.1 + d),
            ‖u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩‖ := by
      intro d; induction d with
      | zero => intro _; simp; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      | succ m ih =>
        intro hd
        let idx : Fin (L - 1) := ⟨x.1 + m, by omega⟩
        have hstep : u ⟨x.1 + (m + 1), hd⟩ - u x =
            (u ⟨x.1 + m, by omega⟩ - u x) + (u ⟨idx.1 + 1, by omega⟩ - u ⟨idx.1, by omega⟩) := by
          simp only [idx]; ring
        have hfilt : (Finset.univ : Finset (Fin (L - 1))).filter (fun k => x.1 ≤ k.1 ∧ k.1 < x.1 + (m + 1)) =
            insert idx ((Finset.univ : Finset (Fin (L - 1))).filter (fun k => x.1 ≤ k.1 ∧ k.1 < x.1 + m)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]; omega
        rw [hfilt, Finset.sum_insert (by simp [idx]), hstep]
        exact le_trans (norm_add_le _ _) (by linarith [ih (by omega)])
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxy
    rw [show y = ⟨x.1 + d, by omega⟩ from Fin.ext (by omega)]
    exact le_trans (htele d (by omega)) (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _)
  have hdiff : ‖u a - u b‖ ≤ ∑ k : Fin (L - 1), ‖u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩‖ := by
    rcases le_total a.1 b.1 with hab | hba
    · rw [norm_sub_rev]; exact hmono a b hab
    · exact hmono b a hba
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (L - 1)))
    (fun _ => (1 : ℝ)) (fun k => ‖u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  exact le_trans (le_trans (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) hcs)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L 1) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Average-contraction inequality in `ℓ²`: `‖(∑_i a_i)/L‖² ≤ (1/L) ∑_i ‖a_i‖²`. -/
private lemma norm_avg_sq_le {L : ℕ} (hL : 1 ≤ L) (a : Fin L → ℂ) :
    ‖(∑ i : Fin L, a i) / (L : ℂ)‖ ^ 2 ≤ (∑ i : Fin L, ‖a i‖ ^ 2) / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [norm_div, Complex.norm_natCast, div_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L)) (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hnum := le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ a) 2) hcs
  exact le_trans (div_le_div_of_nonneg_right hnum (sq_nonneg _)) (by field_simp [hL_pos.ne']; rfl)

/-- **1D Discrete Poincaré Inequality on `Fin L`**. -/
theorem poincare_1d_fin {L : ℕ} (hL : 1 ≤ L) (u : Fin L → ℂ) :
    let m : ℂ := (∑ x : Fin L, u x) / (L : ℂ)
    ∑ x : Fin L, ‖u x - m‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ k : Fin (L - 1), ‖u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩‖ ^ 2 := by
  intro m
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have hpt : ∀ x : Fin L, ‖u x - m‖ ^ 2 ≤
      (L : ℝ) * ∑ k : Fin (L - 1), ‖u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩‖ ^ 2 := fun x => by
    have hsub : u x - m = (∑ y : Fin L, (u x - u y)) / (L : ℂ) := by
      dsimp only [m]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hLc]
    rw [hsub]
    calc ‖(∑ y : Fin L, (u x - u y)) / (L : ℂ)‖ ^ 2
        ≤ (∑ y : Fin L, ‖u x - u y‖ ^ 2) / (L : ℝ) := norm_avg_sq_le hL _
      _ ≤ ((L : ℝ) * ((L : ℝ) * ∑ k : Fin (L - 1), ‖u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩‖ ^ 2)) / (L : ℝ) :=
          div_le_div_of_nonneg_right (by
            simpa using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => fin_line_diff_sq_le u x y) hL_pos.le
      _ = _ := by field_simp [hL_pos.ne']
  calc ∑ x : Fin L, ‖u x - m‖ ^ 2
      ≤ ∑ _x : Fin L, (L : ℝ) * ∑ k : Fin (L - 1), ‖u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = _ := by simp [sq, mul_assoc]

/-- Mean of a function on the 3D discrete cube `Fin L × Fin L × Fin L`. -/
def cubeMean {L : ℕ} (v : Fin L × Fin L × Fin L → ℂ) : ℂ :=
  (∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, v (x, y, z)) / ((L : ℂ) ^ 3)

/-- Discrete gradient Dirichlet energy `∑_{e ⊂ Q} |∇_e v|²` on `Fin L × Fin L × Fin L`. -/
def cubeGradEnergy {L : ℕ} (v : Fin L × Fin L × Fin L → ℂ) : ℝ :=
  (∑ y : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
      ‖v (⟨k.1 + 1, by omega⟩, y, z) - v (⟨k.1, by omega⟩, y, z)‖ ^ 2) +
  (∑ x : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
      ‖v (x, ⟨k.1 + 1, by omega⟩, z) - v (x, ⟨k.1, by omega⟩, z)‖ ^ 2) +
  (∑ x : Fin L, ∑ y : Fin L, ∑ k : Fin (L - 1),
      ‖v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩)‖ ^ 2)

/-- **3D Discrete Cube Poincaré Inequality**:
`∑_{p ∈ Q} |v(p) - cubeMean v|² ≤ 3 L² · cubeGradEnergy v`. -/
theorem poincare_3d_cube {L : ℕ} (hL : 1 ≤ L) (v : Fin L × Fin L × Fin L → ℂ) :
    ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - cubeMean v‖ ^ 2 ≤
      3 * (L : ℝ) ^ 2 * cubeGradEnergy v := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let m1 : Fin L → Fin L → ℂ := fun y z => (∑ x : Fin L, v (x, y, z)) / (L : ℂ)
  let m12 : Fin L → ℂ := fun z => (∑ y : Fin L, m1 y z) / (L : ℂ)
  let m : ℂ := (∑ z : Fin L, m12 z) / (L : ℂ)
  have hm_eq : m = cubeMean v := by
    dsimp only [m, m12, m1, cubeMean]; simp_rw [← Finset.sum_div, div_div]
    have hc : ∑ z : Fin L, ∑ y : Fin L, ∑ x : Fin L, v (x, y, z) =
        ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, v (x, y, z) := by
      calc ∑ z : Fin L, ∑ y : Fin L, ∑ x : Fin L, v (x, y, z)
          = ∑ z : Fin L, ∑ x : Fin L, ∑ y : Fin L, v (x, y, z) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : Fin L, ∑ z : Fin L, ∑ y : Fin L, v (x, y, z) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hc]; ring
  have h3sq : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := fun a b c => by
    have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_add_le (a + b) c, norm_add_le a b]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
  have hdecomp : ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - cubeMean v‖ ^ 2 ≤
      3 * ((∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - m1 y z‖ ^ 2) +
           (∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖m1 y z - m12 z‖ ^ 2) +
           (∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖m12 z - m‖ ^ 2)) := by
    rw [← hm_eq, mul_add, mul_add]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    rw [show v (x, y, z) - m = (v (x, y, z) - m1 y z) + (m1 y z - m12 z) + (m12 z - m) by ring]
    linarith [h3sq (v (x, y, z) - m1 y z) (m1 y z - m12 z) (m12 z - m)]
  have hT1 : ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - m1 y z‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ y : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
        ‖v (⟨k.1 + 1, by omega⟩, y, z) - v (⟨k.1, by omega⟩, y, z)‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => poincare_1d_fin hL (fun x => v (x, y, z))
  have hT2 : ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖m1 y z - m12 z‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ x : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
        ‖v (x, ⟨k.1 + 1, by omega⟩, z) - v (x, ⟨k.1, by omega⟩, z)‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm]
    have hs1 : ∑ z : Fin L, ∑ y : Fin L, ‖m1 y z - m12 z‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ z : Fin L, ∑ k : Fin (L - 1),
        (∑ x : Fin L, ‖v (x, ⟨k.1 + 1, by omega⟩, z) - v (x, ⟨k.1, by omega⟩, z)‖ ^ 2) / (L : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => le_trans (poincare_1d_fin hL (fun y => m1 y z))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => by
          rw [show m1 ⟨k.1 + 1, by omega⟩ z - m1 ⟨k.1, by omega⟩ z =
            (∑ x : Fin L, (v (x, ⟨k.1 + 1, by omega⟩, z) - v (x, ⟨k.1, by omega⟩, z))) / (L : ℂ) by
              dsimp only [m1]; rw [← sub_div, Finset.sum_sub_distrib]]
          exact norm_avg_sq_le hL _) (sq_nonneg _))
    have hreord : ∑ z : Fin L, ∑ k : Fin (L - 1), ∑ x : Fin L,
        ‖v (x, ⟨k.1 + 1, by omega⟩, z) - v (x, ⟨k.1, by omega⟩, z)‖ ^ 2 =
        ∑ x : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
          ‖v (x, ⟨k.1 + 1, by omega⟩, z) - v (x, ⟨k.1, by omega⟩, z)‖ ^ 2 := by
      calc _ = ∑ z : Fin L, ∑ x : Fin L, ∑ k : Fin (L - 1), _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have := mul_le_mul_of_nonneg_left hs1 hL_pos.le
    simp_rw [← Finset.sum_div] at this
    rw [hreord] at this
    have hcancel : (L : ℝ) * ((L : ℝ) ^ 2 * ((∑ x : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
        ‖v (x, ⟨k.1 + 1, by omega⟩, z) - v (x, ⟨k.1, by omega⟩, z)‖ ^ 2) / (L : ℝ))) =
        (L : ℝ) ^ 2 * ∑ x : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
          ‖v (x, ⟨k.1 + 1, by omega⟩, z) - v (x, ⟨k.1, by omega⟩, z)‖ ^ 2 := by field_simp [hL_pos.ne']
    linarith
  have hT3 : ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖m12 z - m‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ x : Fin L, ∑ y : Fin L, ∑ k : Fin (L - 1),
        ‖v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩)‖ ^ 2 := by
    have hconst : ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖m12 z - m‖ ^ 2 = (L : ℝ) ^ 2 * ∑ z : Fin L, ‖m12 z - m‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hconst]
    have hs1 : ∑ z : Fin L, ‖m12 z - m‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ k : Fin (L - 1),
        (∑ x : Fin L, ∑ y : Fin L, ‖v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩)‖ ^ 2) / (L : ℝ) ^ 2 := by
      refine le_trans (poincare_1d_fin hL m12) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (sq_nonneg _))
      have h1 : ‖m12 ⟨k.1 + 1, by omega⟩ - m12 ⟨k.1, by omega⟩‖ ^ 2 ≤
          (∑ y : Fin L, ‖m1 y ⟨k.1 + 1, by omega⟩ - m1 y ⟨k.1, by omega⟩‖ ^ 2) / (L : ℝ) := by
        rw [show m12 ⟨k.1 + 1, by omega⟩ - m12 ⟨k.1, by omega⟩ =
          (∑ y : Fin L, (m1 y ⟨k.1 + 1, by omega⟩ - m1 y ⟨k.1, by omega⟩)) / (L : ℂ) by
            dsimp only [m12]; rw [← sub_div, Finset.sum_sub_distrib]]
        exact norm_avg_sq_le hL _
      have h2 : (∑ y : Fin L, ‖m1 y ⟨k.1 + 1, by omega⟩ - m1 y ⟨k.1, by omega⟩‖ ^ 2) / (L : ℝ) ≤
          (∑ y : Fin L, (∑ x : Fin L, ‖v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩)‖ ^ 2) / (L : ℝ)) / (L : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => by
          rw [show m1 y ⟨k.1 + 1, by omega⟩ - m1 y ⟨k.1, by omega⟩ =
            (∑ x : Fin L, (v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩))) / (L : ℂ) by
              dsimp only [m1]; rw [← sub_div, Finset.sum_sub_distrib]]
          exact norm_avg_sq_le hL _) hL_pos.le
      refine le_trans h1 (le_trans h2 ?_)
      rw [← Finset.sum_div, div_div, sq, Finset.sum_comm]
    have hreord : ∑ k : Fin (L - 1), ∑ x : Fin L, ∑ y : Fin L,
        ‖v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩)‖ ^ 2 =
        ∑ x : Fin L, ∑ y : Fin L, ∑ k : Fin (L - 1),
          ‖v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩)‖ ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have := mul_le_mul_of_nonneg_left hs1 (sq_nonneg (L : ℝ))
    rw [← Finset.sum_div, hreord] at this
    have hcancel : (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * ((∑ x : Fin L, ∑ y : Fin L, ∑ k : Fin (L - 1),
        ‖v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩)‖ ^ 2) / (L : ℝ) ^ 2)) =
        (L : ℝ) ^ 2 * ∑ x : Fin L, ∑ y : Fin L, ∑ k : Fin (L - 1),
          ‖v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩)‖ ^ 2 := by field_simp [hL_pos.ne']
    linarith
  unfold cubeGradEnergy; linarith

/-- **Cutoff Extension Energy Bound**:
multiplying `v - cubeMean v` by a Lipschitz cutoff `χ` (`|χ| ≤ 1`, edge oscillation `≤ C_χ / L`)
multiplies `cubeGradEnergy` by at most `2 + 18 C_χ²`. -/
theorem local_cutoff_extension_energy_le {L : ℕ} (hL : 1 ≤ L)
    (v : Fin L × Fin L × Fin L → ℂ) (χ : Fin L × Fin L × Fin L → ℝ) {C_χ : ℝ}
    (hχ_bd : ∀ p, |χ p| ≤ 1)
    (hχ_x : ∀ y z (k : Fin (L - 1)), |χ (⟨k.1 + 1, by omega⟩, y, z) - χ (⟨k.1, by omega⟩, y, z)| ≤ C_χ / (L : ℝ))
    (hχ_y : ∀ x z (k : Fin (L - 1)), |χ (x, ⟨k.1 + 1, by omega⟩, z) - χ (x, ⟨k.1, by omega⟩, z)| ≤ C_χ / (L : ℝ))
    (hχ_z : ∀ x y (k : Fin (L - 1)), |χ (x, y, ⟨k.1 + 1, by omega⟩) - χ (x, y, ⟨k.1, by omega⟩)| ≤ C_χ / (L : ℝ)) :
    cubeGradEnergy (fun p => (χ p : ℂ) * (v p - cubeMean v)) ≤
      (2 + 18 * C_χ ^ 2) * cubeGradEnergy v := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let w : Fin L × Fin L × Fin L → ℂ := fun p => (χ p : ℂ) * (v p - cubeMean v)
  have hedge : ∀ p q, |χ p - χ q| ≤ C_χ / (L : ℝ) →
      ‖w p - w q‖ ^ 2 ≤ 2 * ‖v p - v q‖ ^ 2 + 2 * (C_χ / (L : ℝ)) ^ 2 * ‖v q - cubeMean v‖ ^ 2 := by
    intro p q hlip
    rw [show w p - w q = (χ p : ℂ) * (v p - v q) + ((χ p - χ q : ℝ) : ℂ) * (v q - cubeMean v) by
      dsimp only [w]; push_cast; ring]
    have h2 := (norm_add_sq_and_pow_four_le ((χ p : ℂ) * (v p - v q))
      (((χ p - χ q : ℝ) : ℂ) * (v q - cubeMean v))).1
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow] at h2
    have h1 : |χ p| ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hχ_bd p) 2
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hlip 2, sq_nonneg ‖v p - v q‖, sq_nonneg ‖v q - cubeMean v‖]
  have hsub_sum : ∀ f : Fin L → ℝ, (∀ x, 0 ≤ f x) → ∑ k : Fin (L - 1), f ⟨k.1, by omega⟩ ≤ ∑ x : Fin L, f x := by
    intro f hf
    let emb : Fin (L - 1) ↪ Fin L := ⟨fun k => ⟨k.1, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
    rw [show ∑ k : Fin (L - 1), f ⟨k.1, by omega⟩ = ∑ x ∈ Finset.univ.map emb, f x by rw [Finset.sum_map]; rfl]
    exact Finset.sum_le_univ_sum_of_nonneg hf
  have hS1 : ∑ y : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
      ‖w (⟨k.1 + 1, by omega⟩, y, z) - w (⟨k.1, by omega⟩, y, z)‖ ^ 2 ≤
      2 * (∑ y : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
            ‖v (⟨k.1 + 1, by omega⟩, y, z) - v (⟨k.1, by omega⟩, y, z)‖ ^ 2) +
      2 * (C_χ / (L : ℝ)) ^ 2 * ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - cubeMean v‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hedge _ _ (hχ_x y z k)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have htail : ∑ y : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1), ‖v (⟨k.1, by omega⟩, y, z) - cubeMean v‖ ^ 2 ≤
        ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - cubeMean v‖ ^ 2 := by
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun y _ => by
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun z _ => hsub_sum (fun x => ‖v (x, y, z) - cubeMean v‖ ^ 2) (fun _ => sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * (C_χ / (L : ℝ)) ^ 2 by positivity)]
  have hS2 : ∑ x : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
      ‖w (x, ⟨k.1 + 1, by omega⟩, z) - w (x, ⟨k.1, by omega⟩, z)‖ ^ 2 ≤
      2 * (∑ x : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1),
            ‖v (x, ⟨k.1 + 1, by omega⟩, z) - v (x, ⟨k.1, by omega⟩, z)‖ ^ 2) +
      2 * (C_χ / (L : ℝ)) ^ 2 * ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - cubeMean v‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hedge _ _ (hχ_y x z k)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have htail : ∑ x : Fin L, ∑ z : Fin L, ∑ k : Fin (L - 1), ‖v (x, ⟨k.1, by omega⟩, z) - cubeMean v‖ ^ 2 ≤
        ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - cubeMean v‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => by
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun z _ => hsub_sum (fun y => ‖v (x, y, z) - cubeMean v‖ ^ 2) (fun _ => sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * (C_χ / (L : ℝ)) ^ 2 by positivity)]
  have hS3 : ∑ x : Fin L, ∑ y : Fin L, ∑ k : Fin (L - 1),
      ‖w (x, y, ⟨k.1 + 1, by omega⟩) - w (x, y, ⟨k.1, by omega⟩)‖ ^ 2 ≤
      2 * (∑ x : Fin L, ∑ y : Fin L, ∑ k : Fin (L - 1),
            ‖v (x, y, ⟨k.1 + 1, by omega⟩) - v (x, y, ⟨k.1, by omega⟩)‖ ^ 2) +
      2 * (C_χ / (L : ℝ)) ^ 2 * ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - cubeMean v‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hedge _ _ (hχ_z x y k)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have htail : ∑ x : Fin L, ∑ y : Fin L, ∑ k : Fin (L - 1), ‖v (x, y, ⟨k.1, by omega⟩) - cubeMean v‖ ^ 2 ≤
        ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - cubeMean v‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        hsub_sum (fun z => ‖v (x, y, z) - cubeMean v‖ ^ 2) (fun _ => sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * (C_χ / (L : ℝ)) ^ 2 by positivity)]
  have hsum : cubeGradEnergy w ≤ 2 * cubeGradEnergy v +
      6 * (C_χ / (L : ℝ)) ^ 2 * ∑ x : Fin L, ∑ y : Fin L, ∑ z : Fin L, ‖v (x, y, z) - cubeMean v‖ ^ 2 := by
    unfold cubeGradEnergy; linarith
  have hmul_poinc := mul_le_mul_of_nonneg_left (poincare_3d_cube hL v) (show 0 ≤ 6 * (C_χ / (L : ℝ)) ^ 2 by positivity)
  have hcancel : 6 * (C_χ / (L : ℝ)) ^ 2 * (3 * (L : ℝ) ^ 2 * cubeGradEnergy v) =
      18 * C_χ ^ 2 * cubeGradEnergy v := by field_simp [hL_pos.ne']; ring
  linarith

end PassiveAndPoincare

/-!
================================================================================
## Section 5: Matrix, Dilation, Scalar & Complex Freedman with Drift
## + Stretched-Exponential Tail Bounds
================================================================================
-/

section ZeroHypTrialFreedman

/-- Continuous ℝ-bilinear matrix multiplication `(A, B) ↦ A * B`. -/
private def matMulBilinCLM (D : ℕ) :
    Matrix (Fin D) (Fin D) ℂ →L[ℝ] Matrix (Fin D) (Fin D) ℂ →L[ℝ] Matrix (Fin D) (Fin D) ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun A =>
        { toFun := fun B => A * B
          map_add' := fun B₁ B₂ => Matrix.mul_add A B₁ B₂
          map_smul' := fun r B => Matrix.mul_smul A (r : ℂ) B }
      map_add' := fun A₁ A₂ => LinearMap.ext fun B => Matrix.add_mul A₁ A₂ B
      map_smul' := fun r A => LinearMap.ext fun B => Matrix.smul_mul (r : ℂ) A B }
    1 (fun A B => by simpa [one_mul] using norm_mul_le A B)

/-- Commutation of conditional expectation with any continuous ℝ-linear map `L : E →L[ℝ] F`. -/
private lemma condExp_comp_clm {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ℱ : MeasurableSpace Ω} (_hℱ : ℱ ≤ mΩ) (L : E →L[ℝ] F) {f : Ω → E} (hf : Integrable f μ) :
    μ[fun ω => L (f ω) | ℱ] =ᵐ[μ] fun ω => L (μ[f | ℱ] ω) := by
  let B : ℝ →L[ℝ] E →L[ℝ] F :=
    LinearMap.mkContinuous₂
      { toFun := fun r => r • L.toLinearMap
        map_add' := fun r₁ r₂ => LinearMap.ext fun x => add_smul r₁ r₂ (L x)
        map_smul' := fun c r => LinearMap.ext fun x => (smul_smul c r (L x)).symm }
      ‖L‖ (fun r x => by
        change ‖r • L x‖ ≤ ‖L‖ * ‖r‖ * ‖x‖
        rw [norm_smul, mul_comm ‖L‖ ‖r‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg r))
  have hLf : Integrable (fun ω => B (1 : ℝ) (f ω)) μ := by simpa [B] using L.integrable_comp hf
  simpa [B] using condExp_bilin_of_stronglyMeasurable_left (m := ℱ) B
    (stronglyMeasurable_const (b := (1 : ℝ))) hLf hf

/-- **Centering Subtracts a Positive Operator**:
`μ[(X - μ_X)² | ℱ] =ᵐ μ[X² | ℱ] - μ_X²`, so `v I - μ[X² | ℱ] ≽ 0 ⇒ v I - μ[(X - μ_X)² | ℱ] ≽ 0`. -/
theorem centering_subtracts_psd {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : MeasurableSpace Ω) (hℱ : ℱ ≤ mΩ) {D : ℕ}
    {X μ_X : Ω → Matrix (Fin D) (Fin D) ℂ} {v : Ω → ℝ} {b₀ m₀ : ℝ}
    (hb₀ : 0 ≤ b₀) (hm₀ : 0 ≤ m₀)
    (hX_meas : StronglyMeasurable[mΩ] X) (hμ_meas : StronglyMeasurable[ℱ] μ_X)
    (hμ_herm : ∀ ω, (μ_X ω).IsHermitian)
    (hX_bd : ∀ ω, ‖X ω‖ ≤ b₀) (hμ_bd : ∀ ω, ‖μ_X ω‖ ≤ m₀)
    (hmean : μ[X | ℱ] =ᵐ[μ] μ_X)
    (hvar : ∀ᵐ ω ∂μ, (((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
      μ[fun ω => X ω * X ω | ℱ] ω).PosSemidef) :
    ∀ᵐ ω ∂μ, (((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
      μ[fun ω => (X ω - μ_X ω) * (X ω - μ_X ω) | ℱ] ω).PosSemidef := by
  have hμ_m : StronglyMeasurable[mΩ] μ_X := hμ_meas.mono hℱ
  have hX_int : Integrable X μ := Integrable.of_bound hX_meas.aestronglyMeasurable b₀ (Eventually.of_forall hX_bd)
  have hXX_int : Integrable (fun ω => X ω * X ω) μ :=
    Integrable.of_bound (hX_meas.mul hX_meas).aestronglyMeasurable (b₀ * b₀)
      (Eventually.of_forall fun ω => le_trans (norm_mul_le _ _) (mul_le_mul (hX_bd ω) (hX_bd ω) (norm_nonneg _) hb₀))
  have hμX_int : Integrable (fun ω => μ_X ω * X ω) μ :=
    Integrable.of_bound (hμ_m.mul hX_meas).aestronglyMeasurable (m₀ * b₀)
      (Eventually.of_forall fun ω => le_trans (norm_mul_le _ _) (mul_le_mul (hμ_bd ω) (hX_bd ω) (norm_nonneg _) hm₀))
  have hXμ_int : Integrable (fun ω => X ω * μ_X ω) μ :=
    Integrable.of_bound (hX_meas.mul hμ_m).aestronglyMeasurable (b₀ * m₀)
      (Eventually.of_forall fun ω => le_trans (norm_mul_le _ _) (mul_le_mul (hX_bd ω) (hμ_bd ω) (norm_nonneg _) hb₀))
  have hμμ_int : Integrable (fun ω => μ_X ω * μ_X ω) μ :=
    Integrable.of_bound (hμ_m.mul hμ_m).aestronglyMeasurable (m₀ * m₀)
      (Eventually.of_forall fun ω => le_trans (norm_mul_le _ _) (mul_le_mul (hμ_bd ω) (hμ_bd ω) (norm_nonneg _) hm₀))
  have hpullL := condExp_bilin_of_stronglyMeasurable_left (m := ℱ) (matMulBilinCLM D) hμ_meas hμX_int hX_int
  have hpullR := condExp_bilin_of_stronglyMeasurable_right (m := ℱ) (matMulBilinCLM D) hμ_meas hXμ_int hX_int
  have hμμ_eq : μ[fun ω => μ_X ω * μ_X ω | ℱ] = fun ω => μ_X ω * μ_X ω :=
    condExp_of_stronglyMeasurable hℱ (hμ_meas.mul hμ_meas) hμμ_int
  have hexp : (fun ω => (X ω - μ_X ω) * (X ω - μ_X ω)) =
      ((fun ω => X ω * X ω) - (fun ω => μ_X ω * X ω)) - ((fun ω => X ω * μ_X ω) - (fun ω => μ_X ω * μ_X ω)) := by
    funext ω; simp only [Pi.sub_apply]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
  have hce1 := condExp_sub (hXX_int.sub hμX_int) (hXμ_int.sub hμμ_int) ℱ (μ := μ)
  have hce2 := condExp_sub hXX_int hμX_int ℱ (μ := μ)
  have hce3 := condExp_sub hXμ_int hμμ_int ℱ (μ := μ)
  filter_upwards [hvar, hmean, hpullL, hpullR, hce1, hce2, hce3] with ω hVω hMω hLω hRω h1 h2 h3
  have hce_sq : μ[fun ω => (X ω - μ_X ω) * (X ω - μ_X ω) | ℱ] ω =
      μ[fun ω => X ω * X ω | ℱ] ω - μ_X ω * μ_X ω := by
    rw [hexp, h1, Pi.sub_apply, h2, h3, Pi.sub_apply, Pi.sub_apply, hμμ_eq]
    have hL' : μ[fun ω => μ_X ω * X ω | ℱ] ω = μ_X ω * μ_X ω := by
      change μ[fun ω => (matMulBilinCLM D) (μ_X ω) (X ω) | ℱ] ω = _; rw [hLω, hMω]; rfl
    have hR' : μ[fun ω => X ω * μ_X ω | ℱ] ω = μ_X ω * μ_X ω := by
      change μ[fun ω => (matMulBilinCLM D) (X ω) (μ_X ω) | ℱ] ω = _; rw [hRω, hMω]; rfl
    rw [hL', hR']; abel
  rw [hce_sq, show ((v ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) - (μ[fun ω => X ω * X ω | ℱ] ω - μ_X ω * μ_X ω) =
    (((v ω : ℂ) • 1) - μ[fun ω => X ω * X ω | ℱ] ω) + (μ_X ω)ᴴ * μ_X ω by rw [(hμ_herm ω).eq]; abel]
  exact hVω.add (Matrix.posSemidef_conjTranspose_mul_self (μ_X ω))

/-- Unified Freedman exponential rate constant `c_FT = min(1/(4(e - 2)), 1/2) > 0`. -/
def freedmanRateConst : ℝ := min (1 / (4 * (Real.exp 1 - 2))) (1 / 2)

lemma freedmanRateConst_pos : 0 < freedmanRateConst := by
  unfold freedmanRateConst
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  exact lt_min (by positivity) (by norm_num)

/-- **Unconditional Matrix Freedman Inequality with Predictable Drift**. -/
theorem matrix_freedman_with_drift_unconditional {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D : ℕ} (N : ℕ)
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ) (hℱ_mono : Monotone ℱ)
    (A μ_inc : ℕ → Ω → Matrix (Fin D) (Fin D) ℂ) (v m_bd : ℕ → Ω → ℝ)
    {V b b₀ m₀ M_drift x : ℝ}
    (hV : 0 < V) (hb : 0 < b) (hb₀ : 0 ≤ b₀) (hm₀ : 0 ≤ m₀) (hMx : M_drift < x)
    (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_herm : ∀ k ≤ N, ∀ ω, (A k ω).IsHermitian)
    (hA_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k))
    (hμ_herm : ∀ k < N, ∀ ω, (μ_inc k ω).IsHermitian)
    (hμ_meas : ∀ k < N, StronglyMeasurable[ℱ k] (μ_inc k))
    (hμ_bd0 : ∀ k < N, ∀ ω, ‖μ_inc k ω‖ ≤ m₀)
    (hμ_m : ∀ k < N, ∀ ω, ‖μ_inc k ω‖ ≤ m_bd k ω)
    (hm_nonneg : ∀ k < N, ∀ ω, 0 ≤ m_bd k ω)
    (hm_sum : ∀ ω, ∑ k ∈ Finset.range N, m_bd k ω ≤ M_drift)
    (hX_bd0 : ∀ k < N, ∀ ω, ‖A (k + 1) ω - A k ω‖ ≤ b₀)
    (hcentered_bd : ∀ k < N, ∀ ω, ‖(A (k + 1) ω - A k ω) - μ_inc k ω‖ ≤ b)
    (hmean : ∀ k < N, μ[fun ω => A (k + 1) ω - A k ω | ℱ k] =ᵐ[μ] μ_inc k)
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hvar : ∀ k < N, ∀ᵐ ω ∂μ,
      (((v k ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
        μ[fun ω => (A (k + 1) ω - A k ω) * (A (k + 1) ω - A k ω) | ℱ k] ω).PosSemidef) :
    μ {ω | ∃ k ≤ N, x ≤ ‖A k ω‖} ≤
      ENNReal.ofReal (2 * (D : ℝ) *
        Real.exp (-freedmanRateConst * min ((x - M_drift) ^ 2 / V) ((x - M_drift) / b))) := by
  let S : ℕ → Ω → Matrix (Fin D) (Fin D) ℂ := fun k ω => A k ω - ∑ j ∈ Finset.range k, μ_inc j ω
  have hS_step : ∀ k ω, S (k + 1) ω - S k ω = (A (k + 1) ω - A k ω) - μ_inc k ω := fun k ω => by
    dsimp only [S]; rw [Finset.sum_range_succ]; abel
  have hS_herm : ∀ k ≤ N, ∀ ω, (S k ω).IsHermitian := fun k hk ω => by
    change (A k ω - ∑ j ∈ Finset.range k, μ_inc j ω)ᴴ = _
    rw [Matrix.conjTranspose_sub, (hA_herm k hk ω).eq, Matrix.conjTranspose_sum]
    congr 1; exact Finset.sum_congr rfl fun j hj => (hμ_herm j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) ω).eq
  have hS_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (S k) := fun k hk => by
    have hsum : StronglyMeasurable[ℱ k] (fun ω => ∑ j ∈ Finset.range k, μ_inc j ω) := by
      convert Finset.stronglyMeasurable_sum (Finset.range k) fun j hj =>
        (hμ_meas j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).mono (hℱ_mono (Finset.mem_range.mp hj).le) using 1
      funext ω; simp
    exact (hA_meas k hk).sub hsum
  have hS_mart : ∀ k < N, μ[fun ω => S (k + 1) ω - S k ω | ℱ k] =ᵐ[μ] 0 := by
    intro k hk
    have hfun : (fun ω => S (k + 1) ω - S k ω) = (fun ω => A (k + 1) ω - A k ω) - μ_inc k := by
      funext ω; exact hS_step k ω
    rw [hfun]
    have hX_int : Integrable (fun ω => A (k + 1) ω - A k ω) μ :=
      Integrable.of_bound (((hA_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub
        ((hA_meas k hk.le).mono (hℱ_le k hk.le))).aestronglyMeasurable b₀ (Eventually.of_forall (hX_bd0 k hk))
    have hμ_int : Integrable (μ_inc k) μ :=
      Integrable.of_bound ((hμ_meas k hk).mono (hℱ_le k hk.le)).aestronglyMeasurable m₀ (Eventually.of_forall (hμ_bd0 k hk))
    have hsub := condExp_sub hX_int hμ_int (ℱ k) (μ := μ)
    have hself := condExp_of_stronglyMeasurable (hℱ_le k hk.le) (hμ_meas k hk) hμ_int
    filter_upwards [hsub, hmean k hk] with ω h1 h2
    rw [h1, Pi.sub_apply, h2, hself, sub_self]; rfl
  have hS_var : ∀ k < N, ∀ᵐ ω ∂μ,
      (((v k ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
        μ[fun ω => (S (k + 1) ω - S k ω) * (S (k + 1) ω - S k ω) | ℱ k] ω).PosSemidef := fun k hk => by
    simp_rw [hS_step k]
    exact centering_subtracts_psd (ℱ k) (hℱ_le k hk.le) hb₀ hm₀
      (((hA_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub ((hA_meas k hk.le).mono (hℱ_le k hk.le)))
      (hμ_meas k hk) (hμ_herm k hk) (hX_bd0 k hk) (hμ_bd0 k hk) (hmean k hk) (hvar k hk)
  have hsub_ev : {ω | ∃ k ≤ N, x ≤ ‖A k ω‖} ⊆ {ω | ∃ k ≤ N, x - M_drift ≤ ‖S k ω‖} := by
    rintro ω ⟨k, hk, hkx⟩
    refine ⟨k, hk, ?_⟩
    have hdrift : ‖∑ j ∈ Finset.range k, μ_inc j ω‖ ≤ M_drift :=
      le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun j hj =>
        hμ_m j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) ω)
        (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          fun j hj _ => hm_nonneg j (Finset.mem_range.mp hj) ω) (hm_sum ω)))
    have htri : ‖A k ω‖ ≤ ‖S k ω‖ + ‖∑ j ∈ Finset.range k, μ_inc j ω‖ := by
      rw [show A k ω = S k ω + ∑ j ∈ Finset.range k, μ_inc j ω by dsimp only [S]; abel]
      exact norm_add_le _ _
    linarith
  exact le_trans (measure_mono hsub_ev) (matrix_freedman_unconditional μ N ℱ hℱ_le hℱ_mono S v
    hV hb (sub_pos.mpr hMx) (fun ω => by simp [S, hA_zero ω]) hS_herm hS_meas hv_meas hv_nonneg hv_sum
    (fun k hk ω => by rw [hS_step k ω]; exact hcentered_bd k hk ω) hS_mart hS_var)

/-- Hermitian dilation `[[0, A], [Aᴴ, 0]]` reindexed onto `Fin (D + D)`. -/
def hermDilation {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin (D + D)) (Fin (D + D)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 A Aᴴ 0)

lemma hermDilation_isHermitian {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) : (hermDilation A).IsHermitian := by
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 A Aᴴ 0))ᴴ = _
  rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose]; simp [hermDilation]

lemma hermDilation_zero (D : ℕ) : hermDilation (0 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
  unfold hermDilation; ext i j; simp [Matrix.reindex_apply]

lemma hermDilation_add {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    hermDilation (A + B) = hermDilation A + hermDilation B := by
  unfold hermDilation; ext i j
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
    simp [Matrix.reindex_apply, hi, hj]

lemma hermDilation_sub {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    hermDilation (A - B) = hermDilation A - hermDilation B := by
  unfold hermDilation; ext i j
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
    simp [Matrix.reindex_apply, hi, hj]

lemma hermDilation_sq {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    hermDilation A * hermDilation A =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A)) := by
  unfold hermDilation
  rw [show Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (0 : Matrix (Fin D) (Fin D) ℂ) A Aᴴ 0) =
    Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks 0 A Aᴴ 0) from rfl,
    ← map_mul, Matrix.fromBlocks_multiply, Matrix.coe_reindexAlgEquiv]; simp

/-- Exact L2 operator-norm isometry of Hermitian dilation: `‖hermDilation A‖ = ‖A‖`. -/
theorem norm_hermDilation_eq {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) : ‖hermDilation A‖ = ‖A‖ := by
  let splitL : EuclideanSpace ℂ (Fin (D + D)) → EuclideanSpace ℂ (Fin D) :=
    fun z => WithLp.toLp 2 (fun i => z (finSumFinEquiv (Sum.inl i)))
  let splitR : EuclideanSpace ℂ (Fin (D + D)) → EuclideanSpace ℂ (Fin D) :=
    fun z => WithLp.toLp 2 (fun i => z (finSumFinEquiv (Sum.inr i)))
  have hnorm_split : ∀ z : EuclideanSpace ℂ (Fin (D + D)), ‖z‖ ^ 2 = ‖splitL z‖ ^ 2 + ‖splitR z‖ ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have hmul_eq : ∀ z : EuclideanSpace ℂ (Fin (D + D)),
      ‖Matrix.toEuclideanLin (hermDilation A) z‖ ^ 2 =
        ‖Matrix.toEuclideanLin A (splitR z)‖ ^ 2 + ‖Matrix.toEuclideanLin Aᴴ (splitL z)‖ ^ 2 := fun z => by
    rw [hnorm_split]
    have hL : splitL (Matrix.toEuclideanLin (hermDilation A) z) = Matrix.toEuclideanLin A (splitR z) := by
      ext i; simp only [splitL, splitR, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hermDilation,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    have hR : splitR (Matrix.toEuclideanLin (hermDilation A) z) = Matrix.toEuclideanLin Aᴴ (splitL z) := by
      ext i; simp only [splitL, splitR, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hermDilation,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hL, hR]
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z =>
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg z))).mp ?_
    change ‖Matrix.toEuclideanLin (hermDilation A) z‖ ^ 2 ≤ _
    rw [hmul_eq z, mul_pow, hnorm_split z]
    have h1 : ‖Matrix.toEuclideanLin A (splitR z)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖splitR z‖ ^ 2 := by
      simpa [Matrix.toLpLin_apply, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A (splitR z)) 2
    have h2 : ‖Matrix.toEuclideanLin Aᴴ (splitL z)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖splitL z‖ ^ 2 := by
      simpa [Matrix.toLpLin_apply, Matrix.l2_opNorm_conjTranspose, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec Aᴴ (splitL z)) 2
    linarith
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (hermDilation A)) fun v => ?_
    let z : EuclideanSpace ℂ (Fin (D + D)) := WithLp.toLp 2 (fun k =>
      match finSumFinEquiv.symm k with | Sum.inl _ => 0 | Sum.inr j => v j)
    have hzL : splitL z = 0 := by ext i; dsimp only [splitL, z]; rw [Equiv.symm_apply_apply]; rfl
    have hzR : splitR z = v := by ext i; dsimp only [splitR, z]; rw [Equiv.symm_apply_apply]
    have hz_norm : ‖z‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg v)).mp (by rw [hnorm_split z, hzL, hzR]; simp)
    have hmul_v : ‖Matrix.toEuclideanLin (hermDilation A) z‖ = ‖Matrix.toEuclideanLin A v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hmul_eq z, hzL, hzR]; simp)
    calc ‖Matrix.toEuclideanLin A v‖ = ‖Matrix.toEuclideanLin (hermDilation A) z‖ := hmul_v.symm
      _ ≤ ‖hermDilation A‖ * ‖v‖ := by rw [← hz_norm]; exact Matrix.l2_opNorm_mulVec _ z

private def hermDilationCLM (D : ℕ) :
    Matrix (Fin D) (Fin D) ℂ →L[ℝ] Matrix (Fin (D + D)) (Fin (D + D)) ℂ :=
  LinearMap.mkContinuous
    { toFun := hermDilation
      map_add' := hermDilation_add
      map_smul' := fun r A => by
        unfold hermDilation; ext i j
        rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
          simp [Matrix.reindex_apply, hi, hj] }
    1 (fun A => by change ‖hermDilation A‖ ≤ 1 * ‖A‖; rw [one_mul, norm_hermDilation_eq])

private def blockDiagReindexCLM (D : ℕ) :
    (Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ) →L[ℝ]
      Matrix (Fin (D + D)) (Fin (D + D)) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun PQ => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks PQ.1 0 0 PQ.2)
      map_add' := fun PQ₁ PQ₂ => by
        ext i j
        rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
          simp [Matrix.reindex_apply, hi, hj]
      map_smul' := fun r PQ => by
        ext i j
        rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
          simp [Matrix.reindex_apply, hi, hj] }

private lemma blockDiag_reindex_posSemidef {D : ℕ} {P Q : Matrix (Fin D) (Fin D) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P 0 0 Q)).PosSemidef := by
  have hH : (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P 0 0 Q)).IsHermitian := by
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P 0 0 Q))ᴴ = _
    rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose, hP.isHermitian.eq, hQ.isHermitian.eq]
    simp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  let u : Fin D → ℂ := fun i => x (finSumFinEquiv (Sum.inl i))
  let v : Fin D → ℂ := fun i => x (finSumFinEquiv (Sum.inr i))
  have hquad : star x ⬝ᵥ (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P 0 0 Q) *ᵥ x) =
      star u ⬝ᵥ (P *ᵥ u) + star v ⬝ᵥ (Q *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; congr 1
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, u]
    · refine Finset.sum_congr rfl fun i _ => ?_; congr 1
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, v]
  rw [hquad]
  exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 u)
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 v)

/-- **Unconditional Non-Hermitian Complex Matrix Freedman with Drift**. -/
theorem complex_matrix_freedman_unconditional {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D : ℕ} (N : ℕ)
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ) (hℱ_mono : Monotone ℱ)
    (A μ_inc : ℕ → Ω → Matrix (Fin D) (Fin D) ℂ) (v m_bd : ℕ → Ω → ℝ)
    {V b b₀ m₀ M_drift x : ℝ}
    (hV : 0 < V) (hb : 0 < b) (hb₀ : 0 ≤ b₀) (hm₀ : 0 ≤ m₀) (hMx : M_drift < x)
    (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k))
    (hμ_meas : ∀ k < N, StronglyMeasurable[ℱ k] (μ_inc k))
    (hμ_bd0 : ∀ k < N, ∀ ω, ‖μ_inc k ω‖ ≤ m₀)
    (hμ_m : ∀ k < N, ∀ ω, ‖μ_inc k ω‖ ≤ m_bd k ω)
    (hm_nonneg : ∀ k < N, ∀ ω, 0 ≤ m_bd k ω)
    (hm_sum : ∀ ω, ∑ k ∈ Finset.range N, m_bd k ω ≤ M_drift)
    (hX_bd0 : ∀ k < N, ∀ ω, ‖A (k + 1) ω - A k ω‖ ≤ b₀)
    (hcentered_bd : ∀ k < N, ∀ ω, ‖(A (k + 1) ω - A k ω) - μ_inc k ω‖ ≤ b)
    (hmean : ∀ k < N, μ[fun ω => A (k + 1) ω - A k ω | ℱ k] =ᵐ[μ] μ_inc k)
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hvarL : ∀ k < N, ∀ᵐ ω ∂μ,
      (((v k ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
        μ[fun ω => (A (k + 1) ω - A k ω) * (A (k + 1) ω - A k ω)ᴴ | ℱ k] ω).PosSemidef)
    (hvarR : ∀ k < N, ∀ᵐ ω ∂μ,
      (((v k ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
        μ[fun ω => (A (k + 1) ω - A k ω)ᴴ * (A (k + 1) ω - A k ω) | ℱ k] ω).PosSemidef) :
    μ {ω | ∃ k ≤ N, x ≤ ‖A k ω‖} ≤
      ENNReal.ofReal (4 * (D : ℝ) *
        Real.exp (-freedmanRateConst * min ((x - M_drift) ^ 2 / V) ((x - M_drift) / b))) := by
  let AD : ℕ → Ω → Matrix (Fin (D + D)) (Fin (D + D)) ℂ := fun k ω => hermDilation (A k ω)
  let μD : ℕ → Ω → Matrix (Fin (D + D)) (Fin (D + D)) ℂ := fun k ω => hermDilation (μ_inc k ω)
  have hAD_mean : ∀ k < N, μ[fun ω => AD (k + 1) ω - AD k ω | ℱ k] =ᵐ[μ] μD k := by
    intro k hk
    have hX_int : Integrable (fun ω => A (k + 1) ω - A k ω) μ :=
      Integrable.of_bound (((hA_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub
        ((hA_meas k hk.le).mono (hℱ_le k hk.le))).aestronglyMeasurable b₀ (Eventually.of_forall (hX_bd0 k hk))
    have hfun : (fun ω => AD (k + 1) ω - AD k ω) = fun ω => (hermDilationCLM D) (A (k + 1) ω - A k ω) :=
      funext fun ω => (hermDilation_sub _ _).symm
    rw [hfun]
    filter_upwards [condExp_comp_clm (hℱ_le k hk.le) (hermDilationCLM D) hX_int, hmean k hk] with ω h1 h2
    rw [h1, h2]; rfl
  have hAD_var : ∀ k < N, ∀ᵐ ω ∂μ,
      (((v k ω : ℂ) • (1 : Matrix (Fin (D + D)) (Fin (D + D)) ℂ)) -
        μ[fun ω => (AD (k + 1) ω - AD k ω) * (AD (k + 1) ω - AD k ω) | ℱ k] ω).PosSemidef := by
    intro k hk
    let X : Ω → Matrix (Fin D) (Fin D) ℂ := fun ω => A (k + 1) ω - A k ω
    have hX_m : StronglyMeasurable X :=
      ((hA_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub ((hA_meas k hk.le).mono (hℱ_le k hk.le))
    have hconj_cont : Continuous (fun M : Matrix (Fin D) (Fin D) ℂ => Mᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
    have hXh_m : StronglyMeasurable (fun ω => (X ω)ᴴ) := hconj_cont.comp_stronglyMeasurable hX_m
    have hL_int : Integrable (fun ω => X ω * (X ω)ᴴ) μ :=
      Integrable.of_bound (hX_m.mul hXh_m).aestronglyMeasurable (b₀ * b₀)
        (Eventually.of_forall fun ω => le_trans (norm_mul_le _ _)
          (by rw [Matrix.l2_opNorm_conjTranspose]; exact mul_le_mul (hX_bd0 k hk ω) (hX_bd0 k hk ω) (norm_nonneg _) hb₀))
    have hR_int : Integrable (fun ω => (X ω)ᴴ * X ω) μ :=
      Integrable.of_bound (hXh_m.mul hX_m).aestronglyMeasurable (b₀ * b₀)
        (Eventually.of_forall fun ω => le_trans (norm_mul_le _ _)
          (by rw [Matrix.l2_opNorm_conjTranspose]; exact mul_le_mul (hX_bd0 k hk ω) (hX_bd0 k hk ω) (norm_nonneg _) hb₀))
    have hpair_int := hL_int.prodMk hR_int
    have hsq_eq : (fun ω => (AD (k + 1) ω - AD k ω) * (AD (k + 1) ω - AD k ω)) =
        fun ω => (blockDiagReindexCLM D) (X ω * (X ω)ᴴ, (X ω)ᴴ * X ω) :=
      funext fun ω => by dsimp only [AD, X]; rw [← hermDilation_sub, hermDilation_sq]; rfl
    rw [hsq_eq]
    filter_upwards [condExp_comp_clm (hℱ_le k hk.le) (blockDiagReindexCLM D) hpair_int,
      condExp_comp_clm (hℱ_le k hk.le) (ContinuousLinearMap.fst ℝ _ _) hpair_int,
      condExp_comp_clm (hℱ_le k hk.le) (ContinuousLinearMap.snd ℝ _ _) hpair_int,
      hvarL k hk, hvarR k hk] with ω hblk hp1 hp2 hVL hVR
    rw [hblk]
    have hsub_blk : ((v k ω : ℂ) • (1 : Matrix (Fin (D + D)) (Fin (D + D)) ℂ)) -
        (blockDiagReindexCLM D) (μ[fun ω => (X ω * (X ω)ᴴ, (X ω)ᴴ * X ω) | ℱ k] ω) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (((v k ω : ℂ) • 1) - μ[fun ω => X ω * (X ω)ᴴ | ℱ k] ω) 0 0
            (((v k ω : ℂ) • 1) - μ[fun ω => (X ω)ᴴ * X ω | ℱ k] ω)) := by
      have hfst : (μ[fun ω => (X ω * (X ω)ᴴ, (X ω)ᴴ * X ω) | ℱ k] ω).1 = μ[fun ω => X ω * (X ω)ᴴ | ℱ k] ω := hp1.symm
      have hsnd : (μ[fun ω => (X ω * (X ω)ᴴ, (X ω)ᴴ * X ω) | ℱ k] ω).2 = μ[fun ω => (X ω)ᴴ * X ω | ℱ k] ω := hp2.symm
      ext i j
      rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂
      · have hij : i = j ↔ i₁ = j₁ := ⟨fun h => by subst h; rw [hi] at hj; exact Sum.inl.inj hj,
          fun h => by subst h; exact finSumFinEquiv.symm.injective (by rw [hi, hj])⟩
        by_cases h : i₁ = j₁
        · have hij' : i = j := hij.mpr h
          subst h; subst hij'
          simp [blockDiagReindexCLM, Matrix.reindex_apply, hi, hfst]
        · have hij' : i ≠ j := mt hij.mp h
          simp [blockDiagReindexCLM, Matrix.reindex_apply, hi, hj, h, hij', hfst]
      · have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
        simp [blockDiagReindexCLM, Matrix.reindex_apply, hi, hj, hij]
      · have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; cases hj
        simp [blockDiagReindexCLM, Matrix.reindex_apply, hi, hj, hij]
      · have hij : i = j ↔ i₂ = j₂ := ⟨fun h => by subst h; rw [hi] at hj; exact Sum.inr.inj hj,
          fun h => by subst h; exact finSumFinEquiv.symm.injective (by rw [hi, hj])⟩
        by_cases h : i₂ = j₂
        · have hij' : i = j := hij.mpr h
          subst h; subst hij'
          simp [blockDiagReindexCLM, Matrix.reindex_apply, hi, hsnd]
        · have hij' : i ≠ j := mt hij.mp h
          simp [blockDiagReindexCLM, Matrix.reindex_apply, hi, hj, h, hij', hsnd]
    rw [hsub_blk]; exact blockDiag_reindex_posSemidef hVL hVR
  have hev : {ω | ∃ k ≤ N, x ≤ ‖A k ω‖} = {ω | ∃ k ≤ N, x ≤ ‖AD k ω‖} := by
    ext ω; simp only [Set.mem_ofPred_eq, AD, norm_hermDilation_eq]
  rw [hev]
  have hmain := matrix_freedman_with_drift_unconditional μ N ℱ hℱ_le hℱ_mono AD μD v m_bd
    hV hb hb₀ hm₀ hMx (fun ω => by simp [AD, hA_zero ω, hermDilation_zero])
    (fun k _ ω => hermDilation_isHermitian (A k ω))
    (fun k hk => (hermDilationCLM D).continuous.comp_stronglyMeasurable (hA_meas k hk))
    (fun k _ ω => hermDilation_isHermitian (μ_inc k ω))
    (fun k hk => (hermDilationCLM D).continuous.comp_stronglyMeasurable (hμ_meas k hk))
    (fun k hk ω => by rw [norm_hermDilation_eq]; exact hμ_bd0 k hk ω)
    (fun k hk ω => by rw [norm_hermDilation_eq]; exact hμ_m k hk ω) hm_nonneg hm_sum
    (fun k hk ω => by dsimp only [AD]; rw [← hermDilation_sub, norm_hermDilation_eq]; exact hX_bd0 k hk ω)
    (fun k hk ω => by dsimp only [AD, μD]; rw [← hermDilation_sub, ← hermDilation_sub, norm_hermDilation_eq]; exact hcentered_bd k hk ω)
    hAD_mean hv_meas hv_nonneg hv_sum hAD_var
  have hdim : 2 * ((D + D : ℕ) : ℝ) = 4 * (D : ℝ) := by push_cast; ring
  rwa [hdim] at hmain

private def realToMat1 (r : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ : Fin 1 => (r : ℂ))

private lemma realToMat1_norm (r : ℝ) : ‖realToMat1 r‖ = |r| := by
  unfold realToMat1; rw [Matrix.l2_opNorm_diagonal]; simp [Pi.norm_def]

private lemma realToMat1_isHermitian (r : ℝ) : (realToMat1 r).IsHermitian := by
  change (realToMat1 r)ᴴ = realToMat1 r; ext i j; fin_cases i; fin_cases j; simp [realToMat1]

private def realToMat1CLM : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
  LinearMap.mkContinuous
    { toFun := realToMat1
      map_add' := fun a b => by ext i j; fin_cases i; fin_cases j; simp [realToMat1]
      map_smul' := fun c a => by ext i j; fin_cases i; fin_cases j; simp [realToMat1] }
    1 (fun r => by change ‖realToMat1 r‖ ≤ 1 * ‖r‖; rw [one_mul, realToMat1_norm, Real.norm_eq_abs])

/-- **Unconditional Real Scalar Freedman with Drift**. -/
theorem scalar_freedman_unconditional {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ) (hℱ_mono : Monotone ℱ)
    (A μ_inc v m_bd : ℕ → Ω → ℝ)
    {V b b₀ m₀ M_drift x : ℝ}
    (hV : 0 < V) (hb : 0 < b) (hb₀ : 0 ≤ b₀) (hm₀ : 0 ≤ m₀) (hMx : M_drift < x)
    (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k))
    (hμ_meas : ∀ k < N, StronglyMeasurable[ℱ k] (μ_inc k))
    (hμ_bd0 : ∀ k < N, ∀ ω, |μ_inc k ω| ≤ m₀)
    (hμ_m : ∀ k < N, ∀ ω, |μ_inc k ω| ≤ m_bd k ω)
    (hm_nonneg : ∀ k < N, ∀ ω, 0 ≤ m_bd k ω)
    (hm_sum : ∀ ω, ∑ k ∈ Finset.range N, m_bd k ω ≤ M_drift)
    (hX_bd0 : ∀ k < N, ∀ ω, |A (k + 1) ω - A k ω| ≤ b₀)
    (hcentered_bd : ∀ k < N, ∀ ω, |(A (k + 1) ω - A k ω) - μ_inc k ω| ≤ b)
    (hmean : ∀ k < N, μ[fun ω => A (k + 1) ω - A k ω | ℱ k] =ᵐ[μ] μ_inc k)
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hvar : ∀ k < N, ∀ᵐ ω ∂μ, μ[fun ω => (A (k + 1) ω - A k ω) ^ 2 | ℱ k] ω ≤ v k ω) :
    μ {ω | ∃ k ≤ N, x ≤ |A k ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-freedmanRateConst * min ((x - M_drift) ^ 2 / V) ((x - M_drift) / b))) := by
  let AM : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℂ := fun k ω => realToMat1 (A k ω)
  let μM : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℂ := fun k ω => realToMat1 (μ_inc k ω)
  have hsub : ∀ a b : ℝ, realToMat1 a - realToMat1 b = realToMat1 (a - b) := fun a b => by
    ext i j; fin_cases i; fin_cases j; simp [realToMat1]
  have hsq : ∀ a : ℝ, realToMat1 a * realToMat1 a = realToMat1 (a ^ 2) := fun a => by
    ext i j; fin_cases i; fin_cases j; simp [realToMat1, sq]
  have hAM_mean : ∀ k < N, μ[fun ω => AM (k + 1) ω - AM k ω | ℱ k] =ᵐ[μ] μM k := by
    intro k hk
    have hX_int : Integrable (fun ω => A (k + 1) ω - A k ω) μ :=
      Integrable.of_bound (((hA_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub
        ((hA_meas k hk.le).mono (hℱ_le k hk.le))).aestronglyMeasurable b₀
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hX_bd0 k hk ω)
    rw [show (fun ω => AM (k + 1) ω - AM k ω) = fun ω => realToMat1CLM (A (k + 1) ω - A k ω) from
      funext fun ω => hsub _ _]
    filter_upwards [condExp_comp_clm (hℱ_le k hk.le) realToMat1CLM hX_int, hmean k hk] with ω h1 h2
    rw [h1, h2]; rfl
  have hAM_var : ∀ k < N, ∀ᵐ ω ∂μ,
      (((v k ω : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) -
        μ[fun ω => (AM (k + 1) ω - AM k ω) * (AM (k + 1) ω - AM k ω) | ℱ k] ω).PosSemidef := by
    intro k hk
    have hX2_int : Integrable (fun ω => (A (k + 1) ω - A k ω) ^ 2) μ :=
      Integrable.of_bound ((((hA_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub
        ((hA_meas k hk.le).mono (hℱ_le k hk.le))).pow 2).aestronglyMeasurable (b₀ ^ 2)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hX_bd0 k hk ω) 2)
    rw [show (fun ω => (AM (k + 1) ω - AM k ω) * (AM (k + 1) ω - AM k ω)) =
        fun ω => realToMat1CLM ((A (k + 1) ω - A k ω) ^ 2) from
      funext fun ω => by dsimp only [AM]; rw [hsub, hsq]; rfl]
    filter_upwards [condExp_comp_clm (hℱ_le k hk.le) realToMat1CLM hX2_int, hvar k hk] with ω h1 h2
    rw [h1]
    have hdiag : ((v k ω : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) -
        realToMat1CLM (μ[fun ω => (A (k + 1) ω - A k ω) ^ 2 | ℱ k] ω) =
        Matrix.diagonal (fun _ : Fin 1 => ((v k ω - μ[fun ω => (A (k + 1) ω - A k ω) ^ 2 | ℱ k] ω : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [realToMat1CLM, realToMat1]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]; intro _; exact Complex.zero_le_real.mpr (sub_nonneg.mpr h2)
  have hev : {ω | ∃ k ≤ N, x ≤ |A k ω|} = {ω | ∃ k ≤ N, x ≤ ‖AM k ω‖} := by
    ext ω; simp only [Set.mem_ofPred_eq, AM, realToMat1_norm]
  rw [hev]
  have hmain := matrix_freedman_with_drift_unconditional μ N ℱ hℱ_le hℱ_mono AM μM v m_bd
    hV hb hb₀ hm₀ hMx (fun ω => by ext i j; fin_cases i; fin_cases j; simp [AM, realToMat1, hA_zero ω])
    (fun k _ ω => realToMat1_isHermitian (A k ω))
    (fun k hk => realToMat1CLM.continuous.comp_stronglyMeasurable (hA_meas k hk))
    (fun k _ ω => realToMat1_isHermitian (μ_inc k ω))
    (fun k hk => realToMat1CLM.continuous.comp_stronglyMeasurable (hμ_meas k hk))
    (fun k hk ω => by rw [realToMat1_norm]; exact hμ_bd0 k hk ω)
    (fun k hk ω => by rw [realToMat1_norm]; exact hμ_m k hk ω) hm_nonneg hm_sum
    (fun k hk ω => by dsimp only [AM]; rw [hsub, realToMat1_norm]; exact hX_bd0 k hk ω)
    (fun k hk ω => by dsimp only [AM, μM]; rw [hsub, hsub, realToMat1_norm]; exact hcentered_bd k hk ω)
    hAM_mean hv_meas hv_nonneg hv_sum hAM_var
  rwa [show 2 * ((1 : ℕ) : ℝ) = 2 by norm_num] at hmain

/-- **Unconditional Complex Scalar Freedman with Drift**. -/
theorem complex_scalar_freedman_unconditional {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_le : ∀ k ≤ N, ℱ k ≤ mΩ) (hℱ_mono : Monotone ℱ)
    (Z μ_inc : ℕ → Ω → ℂ) (v m_bd : ℕ → Ω → ℝ)
    {V b b₀ m₀ M_drift x : ℝ}
    (hV : 0 < V) (hb : 0 < b) (hb₀ : 0 ≤ b₀) (hm₀ : 0 ≤ m₀) (hMx : M_drift < x / Real.sqrt 2)
    (hZ_zero : ∀ ω, Z 0 ω = 0)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hμ_meas : ∀ k < N, StronglyMeasurable[ℱ k] (μ_inc k))
    (hμ_bd0 : ∀ k < N, ∀ ω, ‖μ_inc k ω‖ ≤ m₀)
    (hμ_m : ∀ k < N, ∀ ω, ‖μ_inc k ω‖ ≤ m_bd k ω)
    (hm_nonneg : ∀ k < N, ∀ ω, 0 ≤ m_bd k ω)
    (hm_sum : ∀ ω, ∑ k ∈ Finset.range N, m_bd k ω ≤ M_drift)
    (hX_bd0 : ∀ k < N, ∀ ω, ‖Z (k + 1) ω - Z k ω‖ ≤ b₀)
    (hcentered_bd : ∀ k < N, ∀ ω, ‖(Z (k + 1) ω - Z k ω) - μ_inc k ω‖ ≤ b)
    (hmean : ∀ k < N, μ[fun ω => Z (k + 1) ω - Z k ω | ℱ k] =ᵐ[μ] μ_inc k)
    (hv_meas : ∀ k < N, StronglyMeasurable[ℱ k] (v k))
    (hv_nonneg : ∀ k < N, ∀ ω, 0 ≤ v k ω)
    (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ V)
    (hvar : ∀ k < N, ∀ᵐ ω ∂μ, μ[fun ω => ‖Z (k + 1) ω - Z k ω‖ ^ 2 | ℱ k] ω ≤ v k ω) :
    μ {ω | ∃ k ≤ N, x ≤ ‖Z k ω‖} ≤
      ENNReal.ofReal (4 * Real.exp (-freedmanRateConst *
        min ((x / Real.sqrt 2 - M_drift) ^ 2 / V) ((x / Real.sqrt 2 - M_drift) / b))) := by
  have hpart : ∀ (proj : ℂ →L[ℝ] ℝ), (∀ z : ℂ, |proj z| ≤ ‖z‖) →
      μ {ω | ∃ k ≤ N, x / Real.sqrt 2 ≤ |proj (Z k ω)|} ≤
        ENNReal.ofReal (2 * Real.exp (-freedmanRateConst *
          min ((x / Real.sqrt 2 - M_drift) ^ 2 / V) ((x / Real.sqrt 2 - M_drift) / b))) := by
    intro proj hproj
    refine scalar_freedman_unconditional μ N ℱ hℱ_le hℱ_mono
      (fun k ω => proj (Z k ω)) (fun k ω => proj (μ_inc k ω)) v m_bd hV hb hb₀ hm₀ hMx
      (fun ω => by simp [hZ_zero ω])
      (fun k hk => proj.continuous.comp_stronglyMeasurable (hZ_meas k hk))
      (fun k hk => proj.continuous.comp_stronglyMeasurable (hμ_meas k hk))
      (fun k hk ω => le_trans (hproj _) (hμ_bd0 k hk ω))
      (fun k hk ω => le_trans (hproj _) (hμ_m k hk ω)) hm_nonneg hm_sum
      (fun k hk ω => by rw [← map_sub]; exact le_trans (hproj _) (hX_bd0 k hk ω))
      (fun k hk ω => by rw [← map_sub, ← map_sub]; exact le_trans (hproj _) (hcentered_bd k hk ω))
      (fun k hk => by
        have hX_int : Integrable (fun ω => Z (k + 1) ω - Z k ω) μ :=
          Integrable.of_bound (((hZ_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub
            ((hZ_meas k hk.le).mono (hℱ_le k hk.le))).aestronglyMeasurable b₀ (Eventually.of_forall (hX_bd0 k hk))
        rw [show (fun ω => proj (Z (k + 1) ω) - proj (Z k ω)) = fun ω => proj (Z (k + 1) ω - Z k ω) from
          funext fun ω => (map_sub proj _ _).symm]
        filter_upwards [condExp_comp_clm (hℱ_le k hk.le) proj hX_int, hmean k hk] with ω h1 h2
        rw [h1, h2])
      hv_meas hv_nonneg hv_sum
      (fun k hk => by
        have hX_m := ((hZ_meas (k + 1) hk).mono (hℱ_le (k + 1) hk)).sub ((hZ_meas k hk.le).mono (hℱ_le k hk.le))
        have hfun : (fun ω => (proj (Z (k + 1) ω) - proj (Z k ω)) ^ 2) = fun ω => (proj (Z (k + 1) ω - Z k ω)) ^ 2 :=
          funext fun ω => by rw [map_sub]
        rw [hfun]
        have hsq1_int : Integrable (fun ω => (proj (Z (k + 1) ω - Z k ω)) ^ 2) μ :=
          Integrable.of_bound ((proj.continuous.comp_stronglyMeasurable hX_m).pow 2).aestronglyMeasurable (b₀ ^ 2)
            (Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (hproj _) (hX_bd0 k hk ω)) 2)
        have hsq2_int : Integrable (fun ω => ‖Z (k + 1) ω - Z k ω‖ ^ 2) μ :=
          Integrable.of_bound (hX_m.norm.pow 2).aestronglyMeasurable (b₀ ^ 2)
            (Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _) (hX_bd0 k hk ω) 2)
        have hmono := condExp_mono (m := ℱ k) hsq1_int hsq2_int (Eventually.of_forall fun ω => by
          dsimp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hproj _) 2)
        filter_upwards [hmono, hvar k hk] with ω h1 h2; exact le_trans h1 h2)
  have hsub : {ω | ∃ k ≤ N, x ≤ ‖Z k ω‖} ⊆
      {ω | ∃ k ≤ N, x / Real.sqrt 2 ≤ |Complex.reCLM (Z k ω)|} ∪
      {ω | ∃ k ≤ N, x / Real.sqrt 2 ≤ |Complex.imCLM (Z k ω)|} := by
    rintro ω ⟨k, hk, hkx⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
    have h1 := hnot.1 k hk; have h2 := hnot.2 k hk
    have hsq2 : ‖Z k ω‖ ^ 2 = (Z k ω).re ^ 2 + (Z k ω).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre2 : (Z k ω).re ^ 2 < (x / Real.sqrt 2) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
    have him2 : (Z k ω).im ^ 2 < (x / Real.sqrt 2) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) (by norm_num)
    have hx_nn : 0 ≤ x := by
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h0 : 0 ≤ x / Real.sqrt 2 := le_trans (abs_nonneg _) h1.le
      exact (div_nonneg_iff.mp h0).elim (fun h => h.1) (fun h => absurd hs (not_lt.mpr h.2))
    have hdiv2 : (x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [pow_le_pow_left₀ hx_nn hkx 2]
  calc μ {ω | ∃ k ≤ N, x ≤ ‖Z k ω‖}
      ≤ μ {ω | ∃ k ≤ N, x / Real.sqrt 2 ≤ |Complex.reCLM (Z k ω)|} +
        μ {ω | ∃ k ≤ N, x / Real.sqrt 2 ≤ |Complex.imCLM (Z k ω)|} :=
          le_trans (measure_mono hsub) (measure_union_le _ _)
    _ ≤ _ := add_le_add (hpart Complex.reCLM Complex.abs_re_le_norm) (hpart Complex.imCLM Complex.abs_im_le_norm)
    _ = ENNReal.ofReal (4 * Real.exp (-freedmanRateConst *
          min ((x / Real.sqrt 2 - M_drift) ^ 2 / V) ((x / Real.sqrt 2 - M_drift) / b))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Elementary log-to-power inequality `log x ≤ x^α / α` for `x > 0, α > 0`. -/
lemma real_log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  exact (le_div_iff₀' hα).mpr (by linarith)

/-- **Stretched-Exponential Tail Absorption**:
for any `C_pre ≥ 1`, `p ≥ 0`, `c_rate > 0`, `0 < γ₂ < γ₁`, there exists `t_star > 0` such that
for all `0 < t ≤ t_star`, `C_pre t^{-p} exp(-c_rate t^{-γ₁} / log(2/t)) ≤ exp(-t^{-γ₂})`. -/
theorem stretched_exp_tail_absorb {C_pre p c_rate γ₁ γ₂ : ℝ}
    (hC : 1 ≤ C_pre) (hp : 0 ≤ p) (hc : 0 < c_rate) (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) :
    ∃ t_star : ℝ, 0 < t_star ∧ ∀ t : ℝ, 0 < t → t ≤ t_star →
      C_pre * t ^ (-p) * Real.exp (-c_rate * t ^ (-γ₁) / Real.log (2 / t)) ≤
        Real.exp (-(t ^ (-γ₂))) := by
  let α : ℝ := min ((γ₁ - γ₂) / 3) (γ₂ / 2)
  have hα_pos : 0 < α := lt_min (by linarith) (by linarith)
  let δ : ℝ := (γ₁ - α) - γ₂
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [min_le_left ((γ₁ - γ₂) / 3) (γ₂ / 2)]
  let c' : ℝ := c_rate * α / (2 : ℝ) ^ α
  have hc'_pos : 0 < c' := by positivity
  let K : ℝ := 1 + Real.log C_pre + p / α
  have hK_pos : 0 < K := by have := Real.log_nonneg hC; dsimp only [K]; positivity
  let t_star : ℝ := min (1 / 2) ((c' / K) ^ (1 / δ))
  refine ⟨t_star, lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hc'_pos hK_pos) _), fun t ht0 ht_le => ?_⟩
  have ht_half : t ≤ 1 / 2 := le_trans ht_le (min_le_left _ _)
  have ht_le1 : t ≤ 1 := by linarith
  have h2t_pos : 0 < 2 / t := div_pos (by norm_num) ht0
  have hlog2t_pos : 0 < Real.log (2 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith)
  have hlog2t_le : Real.log (2 / t) ≤ (2 : ℝ) ^ α * t ^ (-α) / α := by
    have h := real_log_le_rpow_div h2t_pos hα_pos
    rwa [Real.div_rpow (by norm_num) ht0.le, div_eq_mul_inv ((2 : ℝ) ^ α), ← Real.rpow_neg ht0.le] at h
  have hrate_ge : c' * t ^ (-(γ₁ - α)) ≤ c_rate * t ^ (-γ₁) / Real.log (2 / t) := by
    rw [le_div_iff₀ hlog2t_pos]
    calc c' * t ^ (-(γ₁ - α)) * Real.log (2 / t)
        ≤ c' * t ^ (-(γ₁ - α)) * ((2 : ℝ) ^ α * t ^ (-α) / α) :=
          mul_le_mul_of_nonneg_left hlog2t_le (mul_nonneg hc'_pos.le (Real.rpow_nonneg ht0.le _))
      _ = (c' * (2 : ℝ) ^ α / α) * (t ^ (-(γ₁ - α)) * t ^ (-α)) := by ring
      _ = c_rate * t ^ (-γ₁) := by
          have hc_eq : c' * (2 : ℝ) ^ α / α = c_rate := by
            dsimp only [c']; field_simp [hα_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
          rw [hc_eq, ← Real.rpow_add ht0]; congr 2; ring
  have hlog_pre : Real.log (C_pre * t ^ (-p)) ≤ K * t ^ (-γ₂) - t ^ (-γ₂) := by
    have hlog_t : Real.log (t ^ (-p)) ≤ (p / α) * t ^ (-α) := by
      rw [Real.log_rpow ht0, show -p * Real.log t = p * Real.log t⁻¹ by rw [Real.log_inv]; ring]
      calc p * Real.log t⁻¹ ≤ p * ((t⁻¹) ^ α / α) :=
            mul_le_mul_of_nonneg_left (real_log_le_rpow_div (inv_pos.mpr ht0) hα_pos) hp
        _ = (p / α) * t ^ (-α) := by rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]; ring
    have h1_le_tγ : 1 ≤ t ^ (-γ₂) := by
      rw [Real.rpow_neg ht0.le, one_le_inv₀ (Real.rpow_pos_of_pos ht0 γ₂)]
      exact Real.rpow_le_one ht0.le ht_le1 hγ₂.le
    have hα_le_γ : t ^ (-α) ≤ t ^ (-γ₂) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht_le1 (by linarith [min_le_right ((γ₁ - γ₂) / 3) (γ₂ / 2)])
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos ht0 _).ne']
    have hlogC_nn : 0 ≤ Real.log C_pre := Real.log_nonneg hC
    dsimp only [K]; nlinarith [div_nonneg hp hα_pos.le]
  have hdom : K * t ^ (-γ₂) ≤ c' * t ^ (-(γ₁ - α)) := by
    have ht_pow : t ^ δ ≤ c' / K := by
      calc t ^ δ ≤ ((c' / K) ^ (1 / δ)) ^ δ := Real.rpow_le_rpow ht0.le (le_trans ht_le (min_le_right _ _)) hδ_pos.le
        _ = c' / K := by rw [← Real.rpow_mul (div_pos hc'_pos hK_pos).le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
    have hK_mul : K * t ^ δ ≤ c' := by have := (le_div_iff₀' hK_pos).mp ht_pow; linarith
    have hsplit : t ^ (-(γ₁ - α)) = t ^ (-γ₂) * (t ^ δ)⁻¹ := by
      rw [show -(γ₁ - α) = (-γ₂) + (-δ) by dsimp only [δ]; ring, Real.rpow_add ht0, Real.rpow_neg ht0.le δ]
    rw [hsplit]
    have htδ_pos : 0 < t ^ δ := Real.rpow_pos_of_pos ht0 δ
    have htr_pos : 0 < t ^ (-γ₂) := Real.rpow_pos_of_pos ht0 (-γ₂)
    calc K * t ^ (-γ₂) = (K * t ^ δ) * (t ^ (-γ₂) * (t ^ δ)⁻¹) := by field_simp [htδ_pos.ne']
      _ ≤ c' * (t ^ (-γ₂) * (t ^ δ)⁻¹) := mul_le_mul_of_nonneg_right hK_mul (by positivity)
  have hpre_pos : 0 < C_pre * t ^ (-p) := mul_pos (by linarith) (Real.rpow_pos_of_pos ht0 _)
  calc C_pre * t ^ (-p) * Real.exp (-c_rate * t ^ (-γ₁) / Real.log (2 / t))
      = Real.exp (Real.log (C_pre * t ^ (-p)) + (-c_rate * t ^ (-γ₁) / Real.log (2 / t))) := by
        rw [Real.exp_add, Real.exp_log hpre_pos]
    _ ≤ Real.exp (-(t ^ (-γ₂))) := Real.exp_le_exp.mpr (by
        linarith [show -c_rate * t ^ (-γ₁) / Real.log (2 / t) = -(c_rate * t ^ (-γ₁) / Real.log (2 / t)) by ring])

/-- Shared power-law Freedman tail specialization: given polynomial prefactor `C_pre t^{-p}`,
level `c_x t^{e_x}`, drift `C_m t^{e_m} log(2/t)` (`e_m > e_x`), variance `C_v t^{e_v} log(2/t)`,
and jump `C_b t^{e_b}` with `min(e_v - 2 e_x, e_b - e_x) > γ_out > 0`, the Freedman tail is
`≤ exp(-t^{-γ_out})` for all sufficiently small `t > 0`. -/
private lemma freedman_rpow_tail_core
    {C_pre p c_x C_m C_v C_b e_x e_m e_v e_b γ_out : ℝ}
    (hCpre : 1 ≤ C_pre) (hp : 0 ≤ p) (hcx : 0 < c_x) (hCm : 0 < C_m) (hCv : 0 < C_v) (hCb : 0 < C_b)
    (hem : e_x < e_m) (hγ_pos : 0 < γ_out)
    (hγ_v : γ_out < e_v - 2 * e_x) (hγ_b : γ_out < e_b - e_x) :
    ∃ t_star : ℝ, 0 < t_star ∧ ∀ t : ℝ, 0 < t → t ≤ t_star →
      C_m * t ^ e_m * Real.log (2 / t) < c_x * t ^ e_x ∧
      0 < C_v * t ^ e_v * Real.log (2 / t) ∧
      0 < C_b * t ^ e_b ∧
      C_pre * t ^ (-p) * Real.exp (-freedmanRateConst *
        min ((c_x * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) ^ 2 / (C_v * t ^ e_v * Real.log (2 / t)))
            ((c_x * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) / (C_b * t ^ e_b))) ≤
        Real.exp (-(t ^ (-γ_out))) := by
  let γ₁ : ℝ := min (e_v - 2 * e_x) (e_b - e_x)
  have hγ_lt : γ_out < γ₁ := lt_min hγ_v hγ_b
  let c_rate : ℝ := freedmanRateConst * min (c_x ^ 2 / (4 * C_v)) (c_x / (2 * C_b))
  have hc_rate_pos : 0 < c_rate := mul_pos freedmanRateConst_pos (lt_min (by positivity) (by positivity))
  obtain ⟨t₁, ht₁_pos, ht₁⟩ := stretched_exp_tail_absorb hCpre hp hc_rate_pos hγ_pos hγ_lt
  let α_d : ℝ := (e_m - e_x) / 2
  have hαd_pos : 0 < α_d := by dsimp only [α_d]; linarith
  let K_d : ℝ := 2 * C_m * (2 : ℝ) ^ α_d / α_d
  have hKd_pos : 0 < K_d := by positivity
  let t₂ : ℝ := min (1 / 2) ((c_x / K_d) ^ (1 / α_d))
  refine ⟨min t₁ (min t₂ (1 / 4)),
    lt_min ht₁_pos (lt_min (lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hcx hKd_pos) _)) (by norm_num)),
    fun t ht0 ht_le => ?_⟩
  have ht_le1 : t ≤ t₁ := le_trans ht_le (min_le_left _ _)
  have ht_le2 : t ≤ t₂ := le_trans ht_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_qtr : t ≤ 1 / 4 := le_trans ht_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have h2t_pos : 0 < 2 / t := div_pos (by norm_num) ht0
  have hlog2t_gt1 : 1 ≤ Real.log (2 / t) := by
    have he : Real.exp 1 < 3 := exp_one_bounds.2
    have h4 : Real.exp 1 ≤ 2 / t := (le_div_iff₀ ht0).mpr (by nlinarith)
    exact le_trans (Real.log_exp 1).symm.le (Real.log_le_log (Real.exp_pos 1) h4)
  have hlog2t_pos : 0 < Real.log (2 / t) := lt_of_lt_of_le zero_lt_one hlog2t_gt1
  have hV_pos : 0 < C_v * t ^ e_v * Real.log (2 / t) := mul_pos (mul_pos hCv (Real.rpow_pos_of_pos ht0 _)) hlog2t_pos
  have hb_pos : 0 < C_b * t ^ e_b := mul_pos hCb (Real.rpow_pos_of_pos ht0 _)
  have hdrift_half : C_m * t ^ e_m * Real.log (2 / t) ≤ c_x * t ^ e_x / 2 := by
    have hlog_le : Real.log (2 / t) ≤ (2 : ℝ) ^ α_d * t ^ (-α_d) / α_d := by
      have h := real_log_le_rpow_div h2t_pos hαd_pos
      rwa [Real.div_rpow (by norm_num) ht0.le, div_eq_mul_inv ((2 : ℝ) ^ α_d), ← Real.rpow_neg ht0.le] at h
    have ht_pow : t ^ α_d ≤ c_x / K_d := by
      calc t ^ α_d ≤ ((c_x / K_d) ^ (1 / α_d)) ^ α_d :=
            Real.rpow_le_rpow ht0.le (le_trans ht_le2 (min_le_right _ _)) hαd_pos.le
        _ = c_x / K_d := by rw [← Real.rpow_mul (div_pos hcx hKd_pos).le, one_div_mul_cancel hαd_pos.ne', Real.rpow_one]
    have hK_mul : (C_m * (2 : ℝ) ^ α_d / α_d) * t ^ α_d ≤ c_x / 2 := by
      have h1 := (le_div_iff₀ hKd_pos).mp ht_pow
      linarith [show (C_m * (2 : ℝ) ^ α_d / α_d) * t ^ α_d = (t ^ α_d * K_d) / 2 by dsimp only [K_d]; ring]
    have hexp_eq : t ^ e_m * t ^ (-α_d) = t ^ e_x * t ^ α_d := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; dsimp only [α_d]; ring
    calc C_m * t ^ e_m * Real.log (2 / t)
        ≤ C_m * t ^ e_m * ((2 : ℝ) ^ α_d * t ^ (-α_d) / α_d) :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hCm.le (Real.rpow_nonneg ht0.le _))
      _ = ((C_m * (2 : ℝ) ^ α_d / α_d) * t ^ α_d) * t ^ e_x := by
          have := hexp_eq
          calc C_m * t ^ e_m * ((2 : ℝ) ^ α_d * t ^ (-α_d) / α_d)
              = (C_m * (2 : ℝ) ^ α_d / α_d) * (t ^ e_m * t ^ (-α_d)) := by ring
            _ = _ := by rw [this]; ring
      _ ≤ (c_x / 2) * t ^ e_x := mul_le_mul_of_nonneg_right hK_mul (Real.rpow_nonneg ht0.le _)
      _ = c_x * t ^ e_x / 2 := by ring
  have hcx_pos : 0 < c_x * t ^ e_x := mul_pos hcx (Real.rpow_pos_of_pos ht0 _)
  refine ⟨by linarith, hV_pos, hb_pos, ?_⟩
  have hxm : c_x * t ^ e_x / 2 ≤ c_x * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t) := by linarith
  have hmin_ge : min (c_x ^ 2 / (4 * C_v)) (c_x / (2 * C_b)) * (t ^ (-γ₁) / Real.log (2 / t)) ≤
      min ((c_x * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) ^ 2 / (C_v * t ^ e_v * Real.log (2 / t)))
          ((c_x * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) / (C_b * t ^ e_b)) := by
    refine le_min ?_ ?_
    · have hpow_le : t ^ (-γ₁) ≤ t ^ (2 * e_x - e_v) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith) (by linarith [min_le_left (e_v - 2 * e_x) (e_b - e_x)])
      have hsq_eq : (t ^ e_x) ^ 2 / t ^ e_v = t ^ (2 * e_x - e_v) := by
        rw [← Real.rpow_natCast (t ^ e_x) 2, ← Real.rpow_mul ht0.le, ← Real.rpow_sub ht0]; congr 1; push_cast; ring
      calc min (c_x ^ 2 / (4 * C_v)) (c_x / (2 * C_b)) * (t ^ (-γ₁) / Real.log (2 / t))
          ≤ (c_x ^ 2 / (4 * C_v)) * (t ^ (2 * e_x - e_v) / Real.log (2 / t)) :=
            mul_le_mul (min_le_left _ _) (div_le_div_of_nonneg_right hpow_le hlog2t_pos.le)
              (div_nonneg (Real.rpow_nonneg ht0.le _) hlog2t_pos.le) (by positivity)
        _ = (c_x * t ^ e_x / 2) ^ 2 / (C_v * t ^ e_v * Real.log (2 / t)) := by
            rw [← hsq_eq]; field_simp [hCv.ne', (Real.rpow_pos_of_pos ht0 e_v).ne', hlog2t_pos.ne']; ring
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxm 2) hV_pos.le
    · have hpow_le : t ^ (-γ₁) ≤ t ^ (e_x - e_b) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith) (by linarith [min_le_right (e_v - 2 * e_x) (e_b - e_x)])
      have hdiv_eq : t ^ e_x / t ^ e_b = t ^ (e_x - e_b) := (Real.rpow_sub ht0 _ _).symm
      calc min (c_x ^ 2 / (4 * C_v)) (c_x / (2 * C_b)) * (t ^ (-γ₁) / Real.log (2 / t))
          ≤ (c_x / (2 * C_b)) * (t ^ (-γ₁) / 1) :=
            mul_le_mul (min_le_right _ _)
              (div_le_div_of_nonneg_left (Real.rpow_nonneg ht0.le _) zero_lt_one hlog2t_gt1)
              (div_nonneg (Real.rpow_nonneg ht0.le _) hlog2t_pos.le) (by positivity)
        _ ≤ (c_x / (2 * C_b)) * t ^ (e_x - e_b) := by rw [div_one]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (c_x * t ^ e_x / 2) / (C_b * t ^ e_b) := by
            rw [← hdiv_eq]; field_simp [hCb.ne', (Real.rpow_pos_of_pos ht0 e_b).ne']
        _ ≤ _ := div_le_div_of_nonneg_right hxm hb_pos.le
  have hexp_le : -freedmanRateConst *
      min ((c_x * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) ^ 2 / (C_v * t ^ e_v * Real.log (2 / t)))
          ((c_x * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) / (C_b * t ^ e_b)) ≤
      -c_rate * t ^ (-γ₁) / Real.log (2 / t) := by
    have hmul := mul_le_mul_of_nonneg_left hmin_ge freedmanRateConst_pos.le
    dsimp only [c_rate]
    linarith [show -(freedmanRateConst * min (c_x ^ 2 / (4 * C_v)) (c_x / (2 * C_b))) * t ^ (-γ₁) / Real.log (2 / t) =
      -(freedmanRateConst * (min (c_x ^ 2 / (4 * C_v)) (c_x / (2 * C_b)) * (t ^ (-γ₁) / Real.log (2 / t)))) by ring]
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)) (ht₁ t ht0 ht_le1)

/-- **Local Matrix Concentration Tail**:
applies `complex_matrix_freedman_unconditional` directly with `D ≤ C_D t^{-40}`,
level `t^{a_*/2} / 8`, drift `≤ C_m t^{a_*} log(2/t)`, variance `≤ C_v t^s log(2/t)`, jump `≤ C_b t^s`
→ tail `≤ ENNReal.ofReal (Real.exp (-t ^ (-(kPar / 10))))`. -/
theorem trial_local_matrix_tail_bound
    {C_D C_m C_v C_b : ℝ} (hCD : 1 ≤ C_D) (hCm : 0 < C_m) (hCv : 0 < C_v) (hCb : 0 < C_b) :
    ∃ t_star : ℝ, 0 < t_star ∧ ∀ t : ℝ, 0 < t → t ≤ t_star →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
        {D N : ℕ}, (D : ℝ) ≤ C_D * t ^ (-40 : ℝ) →
        ∀ (ℱ : ℕ → MeasurableSpace Ω), (∀ k ≤ N, ℱ k ≤ mΩ) → Monotone ℱ →
        ∀ (A μ_inc : ℕ → Ω → Matrix (Fin D) (Fin D) ℂ) (v m_bd : ℕ → Ω → ℝ)
          {b₀ m₀ : ℝ}, 0 ≤ b₀ → 0 ≤ m₀ →
        (∀ ω, A 0 ω = 0) → (∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) →
        (∀ k < N, StronglyMeasurable[ℱ k] (μ_inc k)) →
        (∀ k < N, ∀ ω, ‖μ_inc k ω‖ ≤ m₀) → (∀ k < N, ∀ ω, ‖μ_inc k ω‖ ≤ m_bd k ω) →
        (∀ k < N, ∀ ω, 0 ≤ m_bd k ω) →
        (∀ ω, ∑ k ∈ Finset.range N, m_bd k ω ≤ C_m * t ^ aStarPar * Real.log (2 / t)) →
        (∀ k < N, ∀ ω, ‖A (k + 1) ω - A k ω‖ ≤ b₀) →
        (∀ k < N, ∀ ω, ‖(A (k + 1) ω - A k ω) - μ_inc k ω‖ ≤ C_b * t ^ sPar) →
        (∀ k < N, μ[fun ω => A (k + 1) ω - A k ω | ℱ k] =ᵐ[μ] μ_inc k) →
        (∀ k < N, StronglyMeasurable[ℱ k] (v k)) → (∀ k < N, ∀ ω, 0 ≤ v k ω) →
        (∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ C_v * t ^ sPar * Real.log (2 / t)) →
        (∀ k < N, ∀ᵐ ω ∂μ, (((v k ω : ℂ) • 1) -
          μ[fun ω => (A (k + 1) ω - A k ω) * (A (k + 1) ω - A k ω)ᴴ | ℱ k] ω).PosSemidef) →
        (∀ k < N, ∀ᵐ ω ∂μ, (((v k ω : ℂ) • 1) -
          μ[fun ω => (A (k + 1) ω - A k ω)ᴴ * (A (k + 1) ω - A k ω) | ℱ k] ω).PosSemidef) →
        μ {ω | ∃ k ≤ N, (1 / 8 : ℝ) * t ^ (aStarPar / 2) ≤ ‖A k ω‖} ≤
          ENNReal.ofReal (Real.exp (-(t ^ (-(kPar / 10))))) := by
  obtain ⟨t_star, hts, hcore⟩ := freedman_rpow_tail_core
    (C_pre := 4 * C_D) (p := 40) (c_x := 1 / 8) (C_m := C_m) (C_v := C_v) (C_b := C_b)
    (e_x := aStarPar / 2) (e_m := aStarPar) (e_v := sPar) (e_b := sPar) (γ_out := kPar / 10)
    (by linarith) (by norm_num) (by norm_num) hCm hCv hCb
    (by unfold aStarPar sPar; norm_num) (by unfold kPar aStarPar sPar; norm_num)
    (by unfold kPar aStarPar sPar; norm_num) (by unfold kPar aStarPar sPar; norm_num)
  refine ⟨t_star, hts, fun t ht0 ht_le Ω mΩ μ _ D N hD ℱ hℱ_le hℱ_mono A μ_inc v m_bd b₀ m₀ hb₀ hm₀
    hA0 hAm hμm hμb0 hμm_bd hmnn hmsum hXb0 hcb hmean hvm hvnn hvsum hvarL hvarR => ?_⟩
  obtain ⟨hMx, hV, hb, htail⟩ := hcore t ht0 ht_le
  have hraw := complex_matrix_freedman_unconditional μ N ℱ hℱ_le hℱ_mono A μ_inc v m_bd
    hV hb hb₀ hm₀ hMx hA0 hAm hμm hμb0 hμm_bd hmnn hmsum hXb0 hcb hmean hvm hvnn hvsum hvarL hvarR
  refine le_trans hraw (ENNReal.ofReal_le_ofReal (le_trans ?_ htail))
  calc 4 * (D : ℝ) * _
      ≤ (4 * (C_D * t ^ (-40 : ℝ))) * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 4)) (Real.exp_pos _).le
    _ = _ := by ring

/-- **Fourth-Sum Concentration Tail**:
applies `scalar_freedman_unconditional` directly at level `c₀ H t^{k/4}` (`H = t^{1+δ}`),
drift `≤ C_m t^k H log(2/t)`, variance `≤ C_v t^k H² log(2/t)`, jump `≤ C_b t^{100 s} H`
→ tail `≤ ENNReal.ofReal (Real.exp (-t ^ (-(kPar / 3))))`. -/
theorem trial_fourth_sum_tail_bound
    {c₀ C_m C_v C_b : ℝ} (hc₀ : 0 < c₀) (hCm : 0 < C_m) (hCv : 0 < C_v) (hCb : 0 < C_b) :
    ∃ t_star : ℝ, 0 < t_star ∧ ∀ t : ℝ, 0 < t → t ≤ t_star →
      let H := t ^ (1 + deltaPar)
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
        (ℱ : ℕ → MeasurableSpace Ω), (∀ k ≤ N, ℱ k ≤ mΩ) → Monotone ℱ →
        ∀ (A μ_inc v m_bd : ℕ → Ω → ℝ) {b₀ m₀ : ℝ}, 0 ≤ b₀ → 0 ≤ m₀ →
        (∀ ω, A 0 ω = 0) → (∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) →
        (∀ k < N, StronglyMeasurable[ℱ k] (μ_inc k)) →
        (∀ k < N, ∀ ω, |μ_inc k ω| ≤ m₀) → (∀ k < N, ∀ ω, |μ_inc k ω| ≤ m_bd k ω) →
        (∀ k < N, ∀ ω, 0 ≤ m_bd k ω) →
        (∀ ω, ∑ k ∈ Finset.range N, m_bd k ω ≤ C_m * t ^ kPar * H * Real.log (2 / t)) →
        (∀ k < N, ∀ ω, |A (k + 1) ω - A k ω| ≤ b₀) →
        (∀ k < N, ∀ ω, |(A (k + 1) ω - A k ω) - μ_inc k ω| ≤ C_b * t ^ (100 * sPar) * H) →
        (∀ k < N, μ[fun ω => A (k + 1) ω - A k ω | ℱ k] =ᵐ[μ] μ_inc k) →
        (∀ k < N, StronglyMeasurable[ℱ k] (v k)) → (∀ k < N, ∀ ω, 0 ≤ v k ω) →
        (∀ ω, ∑ k ∈ Finset.range N, v k ω ≤ C_v * t ^ kPar * H ^ 2 * Real.log (2 / t)) →
        (∀ k < N, ∀ᵐ ω ∂μ, μ[fun ω => (A (k + 1) ω - A k ω) ^ 2 | ℱ k] ω ≤ v k ω) →
        μ {ω | ∃ k ≤ N, c₀ * H * t ^ (kPar / 4) ≤ |A k ω|} ≤
          ENNReal.ofReal (Real.exp (-(t ^ (-(kPar / 3))))) := by
  obtain ⟨t_star, hts, hcore⟩ := freedman_rpow_tail_core
    (C_pre := 2) (p := 0) (c_x := c₀) (C_m := C_m) (C_v := C_v) (C_b := C_b)
    (e_x := (1 + deltaPar) + kPar / 4) (e_m := (1 + deltaPar) + kPar)
    (e_v := 2 * (1 + deltaPar) + kPar) (e_b := (1 + deltaPar) + 100 * sPar) (γ_out := kPar / 3)
    (by norm_num) (by norm_num) hc₀ hCm hCv hCb
    (by unfold kPar aStarPar sPar; linarith) (by unfold kPar aStarPar sPar; linarith)
    (by unfold kPar aStarPar sPar; linarith) (by unfold kPar aStarPar sPar; linarith)
  refine ⟨t_star, hts, ?_⟩
  intro t ht0 ht_le H Ω mΩ μ _ N ℱ hℱ_le hℱ_mono A μ_inc v m_bd b₀ m₀ hb₀ hm₀
    hA0 hAm hμm hμb0 hμm_bd hmnn hmsum hXb0 hcb hmean hvm hvnn hvsum hvar
  obtain ⟨hMx, hV, hb, htail⟩ := hcore t ht0 ht_le
  have hx_eq : c₀ * H * t ^ (kPar / 4) = c₀ * t ^ ((1 + deltaPar) + kPar / 4) := by
    dsimp only [H]; rw [Real.rpow_add ht0 (1 + deltaPar) (kPar / 4)]; ring
  have hm_eq : C_m * t ^ kPar * H * Real.log (2 / t) = C_m * t ^ ((1 + deltaPar) + kPar) * Real.log (2 / t) := by
    dsimp only [H]; rw [Real.rpow_add ht0 (1 + deltaPar) kPar]; ring
  have hv_eq : C_v * t ^ kPar * H ^ 2 * Real.log (2 / t) =
      C_v * t ^ (2 * (1 + deltaPar) + kPar) * Real.log (2 / t) := by
    dsimp only [H]
    rw [Real.rpow_add ht0 (2 * (1 + deltaPar)) kPar,
      show 2 * (1 + deltaPar) = (1 + deltaPar) * (2 : ℕ) by push_cast; ring,
      Real.rpow_mul ht0.le, Real.rpow_natCast]; ring
  have hb_eq : C_b * t ^ (100 * sPar) * H = C_b * t ^ ((1 + deltaPar) + 100 * sPar) := by
    dsimp only [H]; rw [Real.rpow_add ht0 (1 + deltaPar) (100 * sPar)]; ring
  rw [hx_eq]; rw [hm_eq] at hmsum; rw [hv_eq] at hvsum; rw [hb_eq] at hcb
  have hraw := scalar_freedman_unconditional μ N ℱ hℱ_le hℱ_mono A μ_inc v m_bd
    hV hb hb₀ hm₀ hMx hA0 hAm hμm hμb0 hμm_bd hmnn hmsum hXb0 hcb hmean hvm hvnn hvsum hvar
  refine le_trans hraw (ENNReal.ofReal_le_ofReal ?_)
  simpa only [neg_zero, Real.rpow_zero, mul_one] using htail

/-- **Passive-Pair & Entry Union Concentration Tail**:
applies `complex_scalar_freedman_unconditional` across `I_pairs` (`|I_pairs| ≤ C_I t^{-80}`) with
power-law tolerance `c_x t^{e_x}`, drift `C_m t^{e_m} log(2/t)` (`e_m > e_x`), variance
`C_v t^{e_v} log(2/t)`, and jump `C_b t^{e_b}` where `min(e_v - 2 e_x, e_b - e_x) > kPar / 10`. -/
theorem trial_complex_pair_union_tail_bound
    {C_I c_x C_m C_v C_b e_x e_m e_v e_b : ℝ}
    (hCI : 1 ≤ C_I) (hcx : 0 < c_x) (hCm : 0 < C_m) (hCv : 0 < C_v) (hCb : 0 < C_b)
    (hem : e_x < e_m) (hγ_v : kPar / 10 < e_v - 2 * e_x) (hγ_b : kPar / 10 < e_b - e_x) :
    ∃ t_star : ℝ, 0 < t_star ∧ ∀ t : ℝ, 0 < t → t ≤ t_star →
      ∀ {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
        (I_pairs : Finset ι), (I_pairs.card : ℝ) ≤ C_I * t ^ (-80 : ℝ) →
        ∀ (N : ℕ) (ℱ : ℕ → MeasurableSpace Ω), (∀ k ≤ N, ℱ k ≤ mΩ) → Monotone ℱ →
        ∀ (Z μ_inc : ι → ℕ → Ω → ℂ) (v m_bd : ι → ℕ → Ω → ℝ)
          {b₀ m₀ : ℝ}, 0 ≤ b₀ → 0 ≤ m₀ →
        (∀ idx ∈ I_pairs,
          (∀ ω, Z idx 0 ω = 0) ∧ (∀ k ≤ N, StronglyMeasurable[ℱ k] (Z idx k)) ∧
          (∀ k < N, StronglyMeasurable[ℱ k] (μ_inc idx k)) ∧
          (∀ k < N, ∀ ω, ‖μ_inc idx k ω‖ ≤ m₀) ∧ (∀ k < N, ∀ ω, ‖μ_inc idx k ω‖ ≤ m_bd idx k ω) ∧
          (∀ k < N, ∀ ω, 0 ≤ m_bd idx k ω) ∧
          (∀ ω, ∑ k ∈ Finset.range N, m_bd idx k ω ≤ C_m * t ^ e_m * Real.log (2 / t)) ∧
          (∀ k < N, ∀ ω, ‖Z idx (k + 1) ω - Z idx k ω‖ ≤ b₀) ∧
          (∀ k < N, ∀ ω, ‖(Z idx (k + 1) ω - Z idx k ω) - μ_inc idx k ω‖ ≤ C_b * t ^ e_b) ∧
          (∀ k < N, μ[fun ω => Z idx (k + 1) ω - Z idx k ω | ℱ k] =ᵐ[μ] μ_inc idx k) ∧
          (∀ k < N, StronglyMeasurable[ℱ k] (v idx k)) ∧ (∀ k < N, ∀ ω, 0 ≤ v idx k ω) ∧
          (∀ ω, ∑ k ∈ Finset.range N, v idx k ω ≤ C_v * t ^ e_v * Real.log (2 / t)) ∧
          (∀ k < N, ∀ᵐ ω ∂μ, μ[fun ω => ‖Z idx (k + 1) ω - Z idx k ω‖ ^ 2 | ℱ k] ω ≤ v idx k ω)) →
        μ {ω | ∃ idx ∈ I_pairs, ∃ k ≤ N, c_x * t ^ e_x ≤ ‖Z idx k ω‖} ≤
          ENNReal.ofReal (Real.exp (-(t ^ (-(kPar / 10))))) := by
  obtain ⟨t_star, hts, hcore⟩ := freedman_rpow_tail_core
    (C_pre := 4 * C_I) (p := 80) (c_x := c_x / Real.sqrt 2) (C_m := C_m) (C_v := C_v) (C_b := C_b)
    (e_x := e_x) (e_m := e_m) (e_v := e_v) (e_b := e_b) (γ_out := kPar / 10)
    (by linarith) (by norm_num) (div_pos hcx (Real.sqrt_pos.mpr (by norm_num))) hCm hCv hCb
    hem (by unfold kPar aStarPar sPar; norm_num) hγ_v hγ_b
  refine ⟨t_star, hts, fun t ht0 ht_le Ω ι mΩ μ _ I_pairs hI N ℱ hℱ_le hℱ_mono Z μ_inc v m_bd b₀ m₀
    hb₀ hm₀ hall => ?_⟩
  obtain ⟨hMx, hV, hb, htail⟩ := hcore t ht0 ht_le
  have hMx' : C_m * t ^ e_m * Real.log (2 / t) < (c_x * t ^ e_x) / Real.sqrt 2 := by
    rwa [mul_div_right_comm]
  have hunion : {ω | ∃ idx ∈ I_pairs, ∃ k ≤ N, c_x * t ^ e_x ≤ ‖Z idx k ω‖} =
      ⋃ idx ∈ I_pairs, {ω | ∃ k ≤ N, c_x * t ^ e_x ≤ ‖Z idx k ω‖} := by ext ω; simp
  rw [hunion]
  have heach : ∀ idx ∈ I_pairs,
      μ {ω | ∃ k ≤ N, c_x * t ^ e_x ≤ ‖Z idx k ω‖} ≤
        ENNReal.ofReal (4 * Real.exp (-freedmanRateConst *
          min ((c_x / Real.sqrt 2 * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) ^ 2 / (C_v * t ^ e_v * Real.log (2 / t)))
              ((c_x / Real.sqrt 2 * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) / (C_b * t ^ e_b)))) := by
    intro idx hidx
    rcases hall idx hidx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    simpa only [mul_div_right_comm] using complex_scalar_freedman_unconditional μ N ℱ hℱ_le hℱ_mono
      (Z idx) (μ_inc idx) (v idx) (m_bd idx) hV hb hb₀ hm₀ hMx' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  calc μ (⋃ idx ∈ I_pairs, {ω | ∃ k ≤ N, c_x * t ^ e_x ≤ ‖Z idx k ω‖})
      ≤ ∑ idx ∈ I_pairs, μ {ω | ∃ k ≤ N, c_x * t ^ e_x ≤ ‖Z idx k ω‖} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _idx ∈ I_pairs, ENNReal.ofReal (4 * Real.exp (-freedmanRateConst *
          min ((c_x / Real.sqrt 2 * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) ^ 2 / (C_v * t ^ e_v * Real.log (2 / t)))
              ((c_x / Real.sqrt 2 * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) / (C_b * t ^ e_b)))) :=
        Finset.sum_le_sum heach
    _ = ENNReal.ofReal ((I_pairs.card : ℝ) * (4 * Real.exp (-freedmanRateConst *
          min ((c_x / Real.sqrt 2 * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) ^ 2 / (C_v * t ^ e_v * Real.log (2 / t)))
              ((c_x / Real.sqrt 2 * t ^ e_x - C_m * t ^ e_m * Real.log (2 / t)) / (C_b * t ^ e_b))))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ (-(kPar / 10))))) := ENNReal.ofReal_le_ofReal (le_trans (by
        calc (I_pairs.card : ℝ) * (4 * _)
            ≤ (C_I * t ^ (-80 : ℝ)) * (4 * _) :=
              mul_le_mul_of_nonneg_right hI (mul_nonneg (by norm_num) (Real.exp_pos _).le)
          _ = _ := by ring) htail)

end ZeroHypTrialFreedman

/-!
================================================================================
## Section 6: Local Numerical Tests, Woodbury Transfer & Retry Existence

================================================================================
-/

section WoodburyTransferAndRetry

/-- **Exact Woodbury Submatrix Restriction Identity**:
if `v` is supported on `S` and `(1 + G0 * diag v) * Gnow = G0`, then
`(1 + G0_{SS} V_S)⁻¹ = 1 - Gnow_{SS} V_S` and
`Gnow_{Q₁, Q₁} = G0_{Q₁, Q₁} - G0_{Q₁, S} V_S (1 + G0_{SS} V_S)⁻¹ G0_{S, Q₁}`. -/
theorem woodbury_submatrix_identity {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S Q₁ : Finset Ω) (G0 Gnow : Matrix Ω Ω ℂ) (v : Ω → ℂ)
    (hsupp : ∀ x, x ∉ S → v x = 0)
    (hres : (1 + G0 * Matrix.diagonal v) * Gnow = G0) :
    let G0_SS : Matrix {x // x ∈ S} {x // x ∈ S} ℂ := fun a b => G0 a.1 b.1
    let Gnow_SS : Matrix {x // x ∈ S} {x // x ∈ S} ℂ := fun a b => Gnow a.1 b.1
    let V_S : Matrix {x // x ∈ S} {x // x ∈ S} ℂ := Matrix.diagonal (fun a => v a.1)
    let G0_QS : Matrix {x // x ∈ Q₁} {x // x ∈ S} ℂ := fun a b => G0 a.1 b.1
    let G0_SQ : Matrix {x // x ∈ S} {x // x ∈ Q₁} ℂ := fun a b => G0 a.1 b.1
    let G0_QQ : Matrix {x // x ∈ Q₁} {x // x ∈ Q₁} ℂ := fun a b => G0 a.1 b.1
    let Gnow_QQ : Matrix {x // x ∈ Q₁} {x // x ∈ Q₁} ℂ := fun a b => Gnow a.1 b.1
    (1 + G0_SS * V_S) * (1 - Gnow_SS * V_S) = 1 ∧
    (1 + G0_SS * V_S)⁻¹ = 1 - Gnow_SS * V_S ∧
    Gnow_QQ = G0_QQ - G0_QS * V_S * (1 + G0_SS * V_S)⁻¹ * G0_SQ := by
  intro G0_SS Gnow_SS V_S G0_QS G0_SQ G0_QQ Gnow_QQ
  rw [Matrix.add_mul, Matrix.one_mul] at hres
  have hentry : ∀ i j : Ω, Gnow i j + ∑ s : {x // x ∈ S}, G0 i s.1 * v s.1 * Gnow s.1 j = G0 i j := by
    intro i j
    have h0 := congrFun (congrFun hres i) j
    rw [Matrix.add_apply, Matrix.mul_apply] at h0
    simp_rw [Matrix.mul_diagonal] at h0
    have hsum : ∑ k : Ω, G0 i k * v k * Gnow k j = ∑ s : {x // x ∈ S}, G0 i s.1 * v s.1 * Gnow s.1 j := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact (Finset.sum_attach S (fun k => G0 i k * v k * Gnow k j)).symm
      · intro k _ hkS; simp [hsupp k hkS]
    rwa [hsum] at h0
  have hres_SS : (1 + G0_SS * V_S) * Gnow_SS = G0_SS := by
    rw [Matrix.add_mul, Matrix.one_mul]; ext a b
    dsimp only [V_S]; rw [Matrix.add_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    exact hentry a.1 b.1
  have hwood : (1 + G0_SS * V_S) * (1 - Gnow_SS * V_S) = 1 :=
    woodbury_resolvent_mul_right G0_SS Gnow_SS V_S hres_SS
  have hinv : (1 + G0_SS * V_S)⁻¹ = 1 - Gnow_SS * V_S := Matrix.inv_eq_right_inv hwood
  refine ⟨hwood, hinv, ?_⟩
  let Gnow_SQ : Matrix {x // x ∈ S} {x // x ∈ Q₁} ℂ := fun a b => Gnow a.1 b.1
  have hres_SQ : (1 + G0_SS * V_S) * Gnow_SQ = G0_SQ := by
    rw [Matrix.add_mul, Matrix.one_mul]; ext a b
    dsimp only [V_S]; rw [Matrix.add_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    exact hentry a.1 b.1
  have hleft : (1 - Gnow_SS * V_S) * (1 + G0_SS * V_S) = 1 := by
    rw [← hinv]
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hwood)
  have hGnow_SQ : (1 - Gnow_SS * V_S) * G0_SQ = Gnow_SQ := by
    rw [← hres_SQ, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
  rw [hinv, Matrix.mul_assoc (G0_QS * V_S), hGnow_SQ]
  ext a b
  dsimp only [V_S]; rw [Matrix.sub_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
  exact eq_sub_of_add_eq (hentry a.1 b.1)

/-- Operator norm bounded by `D` times the maximum entry modulus on `Matrix (Fin D) (Fin D) ℂ`. -/
lemma l2_opNorm_le_dim_mul_entry {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) : ‖M‖ ≤ (D : ℝ) * B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg D) hB) fun x =>
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : Fin D, ‖(Matrix.toEuclideanLin M x) i‖ ^ 2 ≤ (D : ℝ) * B ^ 2 * ‖x‖ ^ 2 := fun i => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) (fun j => ‖M i j‖) (fun j => ‖x j‖)
    have htri : ‖(Matrix.toEuclideanLin M x) i‖ ≤ ∑ j : Fin D, ‖M i j‖ * ‖x j‖ := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => by rw [norm_mul])
    have hM2 : ∑ j : Fin D, ‖M i j‖ ^ 2 ≤ (D : ℝ) * B ^ 2 :=
      le_trans (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2) (by simp)
    calc ‖(Matrix.toEuclideanLin M x) i‖ ^ 2 ≤ (∑ j : Fin D, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
      _ ≤ (D : ℝ) * B ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
  calc ∑ i : Fin D, ‖(Matrix.toEuclideanLin M x) i‖ ^ 2
      ≤ ∑ _i : Fin D, (D : ℝ) * B ^ 2 * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = ((D : ℝ) * B * ‖x‖) ^ 2 := by simp [sq]; ring

/-- **Passive Divisor Operator-Norm Bound**:
under `|G_{ss'}| ≤ 2 A` on `D` edited sites and `‖V_S‖ ≤ C_V`, `‖1 - G_SS V_S‖ ≤ 1 + 2 A C_V D`. -/
theorem passive_divisor_norm_le_of_entry_bound {D : ℕ} (G_SS V_S : Matrix (Fin D) (Fin D) ℂ)
    {A_bd C_V : ℝ} (hA : 0 ≤ A_bd) (hG : ∀ i j, ‖G_SS i j‖ ≤ 2 * A_bd) (hV : ‖V_S‖ ≤ C_V) :
    ‖(1 : Matrix (Fin D) (Fin D) ℂ) - G_SS * V_S‖ ≤ 1 + (D : ℝ) * (2 * A_bd) * C_V := by
  have h1 : ‖(1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ 1 := by
    by_cases hD : D = 0
    · subst hD; rw [show (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 from Subsingleton.elim _ _, norm_zero]; norm_num
    · rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; simp
  have hGop := l2_opNorm_le_dim_mul_entry G_SS (by linarith) hG
  calc ‖(1 : Matrix (Fin D) (Fin D) ℂ) - G_SS * V_S‖
      ≤ 1 + ‖G_SS‖ * ‖V_S‖ := le_trans (norm_sub_le _ _) (add_le_add h1 (norm_mul_le _ _))
    _ ≤ 1 + (D : ℝ) * (2 * A_bd) * C_V := by
        have := mul_le_mul hGop hV (norm_nonneg _) (by positivity); linarith

/-- **One-Shot Matrix Inverse Perturbation Transfer**:
if `A` is invertible with `‖A⁻¹‖ ≤ M` and `M * ‖B - A‖ ≤ 1/2`, then `B` is invertible with
`‖B⁻¹‖ ≤ 2 M` and `‖B⁻¹ - A⁻¹‖ ≤ 2 M² ‖B - A‖`. -/
theorem matrix_inv_perturbation_transfer {D : ℕ} {A Ainv B : Matrix (Fin D) (Fin D) ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hAR : A * Ainv = 1) (hAL : Ainv * A = 1)
    (hAinv : ‖Ainv‖ ≤ M) (hpert : M * ‖B - A‖ ≤ 1 / 2) :
    B * B⁻¹ = 1 ∧ B⁻¹ * B = 1 ∧ ‖B⁻¹‖ ≤ 2 * M ∧ ‖B⁻¹ - Ainv‖ ≤ 2 * M ^ 2 * ‖B - A‖ := by
  have hker : ∀ v : Fin D → ℂ, B *ᵥ v = 0 → v = 0 := by
    intro v hv
    let x : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 v
    have hx_eq : x = Matrix.toEuclideanLin (Ainv * (A - B)) x := by
      ext i
      have h1 : (Ainv * (A - B)) *ᵥ v = v := by
        rw [Matrix.mul_sub, Matrix.sub_mulVec, hAL, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv,
          Matrix.mulVec_zero, sub_zero]
      exact (congrFun h1 i).symm
    have hnorm : ‖x‖ ≤ (1 / 2) * ‖x‖ := by
      calc ‖x‖ = ‖Matrix.toEuclideanLin (Ainv * (A - B)) x‖ := by rw [← hx_eq]
        _ ≤ (‖Ainv‖ * ‖B - A‖) * ‖x‖ := by
            rw [norm_sub_rev]
            exact le_trans (Matrix.l2_opNorm_mulVec _ x)
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg x))
        _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right
            (le_trans (mul_le_mul_of_nonneg_right hAinv (norm_nonneg _)) hpert) (norm_nonneg x)
    have hx_zero : x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x])
    funext i; exact congrFun (congrArg WithLp.ofLp hx_zero) i
  have hBinv := matrix_inv_of_ker_trivial hker
  have hdiff : B⁻¹ - Ainv = -(B⁻¹ * (B - A) * Ainv) := by
    calc B⁻¹ - Ainv = B⁻¹ * (A * Ainv) - (B⁻¹ * B) * Ainv := by rw [hAR, hBinv.2, Matrix.mul_one, Matrix.one_mul]
      _ = -(B⁻¹ * (B - A) * Ainv) := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]; abel
  have hdiff_le : ‖B⁻¹ - Ainv‖ ≤ ‖B⁻¹‖ * (M * ‖B - A‖) := by
    rw [hdiff, norm_neg]
    have h1 : ‖B⁻¹ * (B - A) * Ainv‖ ≤ ‖B⁻¹‖ * ‖B - A‖ * M :=
      le_trans (norm_mul_le (B⁻¹ * (B - A)) Ainv)
        (mul_le_mul (norm_mul_le B⁻¹ (B - A)) hAinv (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    linarith
  have hB_le : ‖B⁻¹‖ ≤ 2 * M := by
    have htri : ‖B⁻¹‖ ≤ ‖Ainv‖ + ‖B⁻¹ - Ainv‖ := by
      conv_lhs => rw [show B⁻¹ = Ainv + (B⁻¹ - Ainv) by abel]
      exact norm_add_le _ _
    have hhalf : ‖B⁻¹ - Ainv‖ ≤ (1 / 2) * ‖B⁻¹‖ :=
      le_trans hdiff_le (by linarith [mul_le_mul_of_nonneg_left hpert (norm_nonneg B⁻¹)])
    linarith
  have hdiff_final : ‖B⁻¹ - Ainv‖ ≤ 2 * M ^ 2 * ‖B - A‖ := by
    have := le_trans hdiff_le (mul_le_mul_of_nonneg_right hB_le (mul_nonneg hM (norm_nonneg _))); linarith
  exact ⟨hBinv.1, hBinv.2, hB_le, hdiff_final⟩

/-- **One-Shot Stored vs. Exact Woodbury Transfer**:
bidirectional divisor transfer (`≤ 2 M_inv`) and single-step restriction error bound (zero compounding). -/
theorem woodbury_stored_exact_transfer {D : ℕ}
    (G0 Gh V Vh : Matrix (Fin D) (Fin D) ℂ)
    {C_G C_V M_inv ε_G ε_V : ℝ}
    (hCG : 0 ≤ C_G) (hCV : 0 ≤ C_V) (hM : 0 ≤ M_inv) (hεG : 0 ≤ ε_G) (hεV : 0 ≤ ε_V)
    (hG0_bd : ‖G0‖ ≤ C_G) (hGh_bd : ‖Gh‖ ≤ C_G) (hV_bd : ‖V‖ ≤ C_V) (hVh_bd : ‖Vh‖ ≤ C_V)
    (hG_diff : ‖Gh - G0‖ ≤ ε_G) (hV_diff : ‖Vh - V‖ ≤ ε_V)
    (hD_invR : (1 + G0 * V) * (1 + G0 * V)⁻¹ = 1)
    (hD_invL : (1 + G0 * V)⁻¹ * (1 + G0 * V) = 1)
    (hD_bd : ‖(1 + G0 * V)⁻¹‖ ≤ M_inv)
    (hsmall : M_inv * (ε_G * C_V + C_G * ε_V) ≤ 1 / 2) :
    let D1 := (1 : Matrix (Fin D) (Fin D) ℂ) + G0 * V
    let D2 := (1 : Matrix (Fin D) (Fin D) ℂ) + Gh * Vh
    let Gnow := G0 - G0 * V * D1⁻¹ * G0
    let Ghnow := Gh - Gh * Vh * D2⁻¹ * Gh
    D2 * D2⁻¹ = 1 ∧ ‖D2⁻¹‖ ≤ 2 * M_inv ∧
    ‖Ghnow - Gnow‖ ≤
      ε_G + C_G * C_V * (2 * M_inv) * ε_G + C_G ^ 2 * (2 * M_inv) * ε_V +
        C_G ^ 2 * C_V * (2 * M_inv ^ 2 * (ε_G * C_V + C_G * ε_V)) + ε_G * C_V * M_inv * C_G := by
  intro D1 D2 Gnow Ghnow
  have hΔ : ‖D2 - D1‖ ≤ ε_G * C_V + C_G * ε_V := by
    rw [show D2 - D1 = (Gh - G0) * Vh + G0 * (Vh - V) by dsimp only [D1, D2]; rw [Matrix.sub_mul, Matrix.mul_sub]; abel]
    exact le_trans (norm_add_le _ _) (add_le_add
      (le_trans (norm_mul_le _ _) (mul_le_mul hG_diff hVh_bd (norm_nonneg _) hεG))
      (le_trans (norm_mul_le _ _) (mul_le_mul hG0_bd hV_diff (norm_nonneg _) hCG)))
  have htr := matrix_inv_perturbation_transfer hM hD_invR hD_invL hD_bd
    (le_trans (mul_le_mul_of_nonneg_left hΔ hM) hsmall)
  refine ⟨htr.1, htr.2.2.1, ?_⟩
  have hmul4 : ∀ (A B C E : Matrix (Fin D) (Fin D) ℂ) (a b c e : ℝ),
      0 ≤ a → 0 ≤ b → 0 ≤ c → ‖A‖ ≤ a → ‖B‖ ≤ b → ‖C‖ ≤ c → ‖E‖ ≤ e →
      ‖A * B * C * E‖ ≤ a * b * c * e := fun A B C E a b c e ha hb hc hA hB hC hE =>
    le_trans (norm_mul_le _ _) (mul_le_mul
      (le_trans (norm_mul_le _ _) (mul_le_mul (le_trans (norm_mul_le _ _) (mul_le_mul hA hB (norm_nonneg _) ha))
        hC (norm_nonneg _) (mul_nonneg ha hb))) hE (norm_nonneg _) (mul_nonneg (mul_nonneg ha hb) hc))
  have h1 := hmul4 Gh Vh D2⁻¹ (Gh - G0) C_G C_V (2 * M_inv) ε_G hCG hCV (by positivity) hGh_bd hVh_bd htr.2.2.1 hG_diff
  have h2 : ‖Gh * (Vh - V) * D2⁻¹ * G0‖ ≤ C_G ^ 2 * (2 * M_inv) * ε_V := by
    have := hmul4 Gh (Vh - V) D2⁻¹ G0 C_G ε_V (2 * M_inv) C_G hCG hεV (by positivity) hGh_bd hV_diff htr.2.2.1 hG0_bd
    linarith
  have h3 : ‖Gh * V * (D2⁻¹ - D1⁻¹) * G0‖ ≤ C_G ^ 2 * C_V * (2 * M_inv ^ 2 * (ε_G * C_V + C_G * ε_V)) := by
    have hD_diff := le_trans htr.2.2.2 (mul_le_mul_of_nonneg_left hΔ (by positivity))
    have := hmul4 Gh V (D2⁻¹ - D1⁻¹) G0 C_G C_V (2 * M_inv ^ 2 * (ε_G * C_V + C_G * ε_V)) C_G
      hCG hCV (by positivity) hGh_bd hV_bd hD_diff hG0_bd
    linarith
  have h4 := hmul4 (Gh - G0) V D1⁻¹ G0 ε_G C_V M_inv C_G hεG hCV hM hG_diff hV_bd hD_bd hG0_bd
  rw [show Ghnow - Gnow = (Gh - G0) -
      (Gh * Vh * D2⁻¹ * (Gh - G0) + Gh * (Vh - V) * D2⁻¹ * G0 +
       Gh * V * (D2⁻¹ - D1⁻¹) * G0 + (Gh - G0) * V * D1⁻¹ * G0) by
    dsimp only [Gnow, Ghnow]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel]
  linarith [norm_sub_le (Gh - G0) (Gh * Vh * D2⁻¹ * (Gh - G0) + Gh * (Vh - V) * D2⁻¹ * G0 +
      Gh * V * (D2⁻¹ - D1⁻¹) * G0 + (Gh - G0) * V * D1⁻¹ * G0),
    norm_add_le (Gh * Vh * D2⁻¹ * (Gh - G0) + Gh * (Vh - V) * D2⁻¹ * G0 +
      Gh * V * (D2⁻¹ - D1⁻¹) * G0) ((Gh - G0) * V * D1⁻¹ * G0),
    norm_add_le (Gh * Vh * D2⁻¹ * (Gh - G0) + Gh * (Vh - V) * D2⁻¹ * G0) (Gh * V * (D2⁻¹ - D1⁻¹) * G0),
    norm_add_le (Gh * Vh * D2⁻¹ * (Gh - G0)) (Gh * (Vh - V) * D2⁻¹ * G0)]

/-- **All-Auxiliary Retry Existence**:
on any probability space, `μ fail < 1` guarantees a deterministic successful outcome `ω ∉ fail`. -/
theorem all_auxiliary_retry_exists {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {fail : Set Ω} (hfail : μ fail < 1) : ∃ ω : Ω, ω ∉ fail := by
  by_contra hall; push Not at hall
  rw [Set.eq_univ_iff_forall.mpr hall, measure_univ] at hfail; exact lt_irrefl 1 hfail

/-- Stretched-exponential specialization of `all_auxiliary_retry_exists`. -/
theorem all_auxiliary_retry_exists_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {fail : Set Ω} {t γ : ℝ} (ht : 0 < t)
    (hfail : μ fail ≤ ENNReal.ofReal (Real.exp (-(t ^ (-γ))))) : ∃ ω : Ω, ω ∉ fail := by
  refine all_auxiliary_retry_exists μ (lt_of_le_of_lt hfail ?_)
  have hexp_lt1 : Real.exp (-(t ^ (-γ))) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos ht _))
  simpa [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hexp_lt1

end WoodburyTransferAndRetry

end
end Anderson3D.TrialConc
