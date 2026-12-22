/-
# Local Matrix Channel `L` One-Step Moments & Combined Matrix Channels Bridge

Proves Channel 6 (`recL` one-step drift, centered jump, and PSD conditional variance bounds)
directly from `TilePrestateCond` and combines `step_J_moments` (`TileMatrixMoments.lean`)
with `step_L_moments` into `tile_matrix_channels_of_prestate`.
-/
import Anderson3D.TileMatrixMoments

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

section ChannelLAndCombinedBridge

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-! ### 1. Shared Riesz-Laplacian Algebra, Active `G` Bounds & Cascade Decomposition -/

/-- Riesz-pulled-back graph Laplacian `M_∞^{-1/2} L_raw(w) M_∞^{-1/2}` on `PortIdx T`. -/
def rieszLMat (T : TileConfig P H s l) (w : PortIdx T → PortIdx T → ℝ) :
    Matrix (PortIdx T) (PortIdx T) ℂ :=
  let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
  let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
  rieszInvSqrt M_inf hM *
    (Matrix.of fun a b => ((TrialUpdates.graphLaplacian w a b : ℝ) : ℂ)) *
    rieszInvSqrt M_inf hM

lemma rieszLMat_isHermitian (T : TileConfig P H s l) (w : PortIdx T → PortIdx T → ℝ)
    (hsym : ∀ a b, w b a = w a b) : (rieszLMat T w).IsHermitian := by
  let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
  let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
  have hL_H : (Matrix.of fun a b => ((TrialUpdates.graphLaplacian w a b : ℝ) : ℂ)).IsHermitian := by
    change (Matrix.of fun a b => ((TrialUpdates.graphLaplacian w a b : ℝ) : ℂ))ᴴ = _
    ext a b; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    congr 1; unfold TrialUpdates.graphLaplacian
    by_cases h : b = a
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hsym a b]
  unfold rieszLMat; dsimp only
  change (rieszInvSqrt M_inf hM * (Matrix.of fun a b => ((TrialUpdates.graphLaplacian w a b : ℝ) : ℂ)) * rieszInvSqrt M_inf hM)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (rieszInvSqrt_isHermitian M_inf hM).eq, hL_H.eq, ← Matrix.mul_assoc]

lemma rieszLMat_zero (T : TileConfig P H s l) : rieszLMat T (fun _ _ => 0) = 0 := by
  unfold rieszLMat; dsimp only
  have h0 : (Matrix.of fun a b => ((TrialUpdates.graphLaplacian (fun _ _ : PortIdx T => (0 : ℝ)) a b : ℝ) : ℂ)) = 0 := by
    ext a b; simp [TrialUpdates.graphLaplacian]
  rw [h0, Matrix.mul_zero, Matrix.zero_mul]

lemma rieszLMat_add (T : TileConfig P H s l) (w1 w2 : PortIdx T → PortIdx T → ℝ) :
    rieszLMat T (fun a b => w1 a b + w2 a b) = rieszLMat T w1 + rieszLMat T w2 := by
  unfold rieszLMat; dsimp only
  have hadd : (Matrix.of fun a b => ((TrialUpdates.graphLaplacian (fun i j => w1 i j + w2 i j) a b : ℝ) : ℂ)) =
      (Matrix.of fun a b => ((TrialUpdates.graphLaplacian w1 a b : ℝ) : ℂ)) +
      (Matrix.of fun a b => ((TrialUpdates.graphLaplacian w2 a b : ℝ) : ℂ)) := by
    ext a b; simp only [Matrix.of_apply, Matrix.add_apply, ← Complex.ofReal_add]
    congr 1; unfold TrialUpdates.graphLaplacian
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; ring
  rw [hadd, Matrix.mul_add, Matrix.add_mul]

lemma rieszLMat_smul (T : TileConfig P H s l) (c : ℝ) (w : PortIdx T → PortIdx T → ℝ) :
    rieszLMat T (fun a b => c * w a b) = c • rieszLMat T w := by
  unfold rieszLMat; dsimp only
  have hsm : (Matrix.of fun a b => ((TrialUpdates.graphLaplacian (fun i j => c * w i j) a b : ℝ) : ℂ)) =
      c • (Matrix.of fun a b => ((TrialUpdates.graphLaplacian w a b : ℝ) : ℂ)) := by
    ext a b; simp only [Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1; unfold TrialUpdates.graphLaplacian
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    · rw [ite_eq_right h, ite_eq_right h]; ring
  rw [hsm, Matrix.mul_smul, Matrix.smul_mul]

lemma rieszLMat_sub (T : TileConfig P H s l) (w1 w2 : PortIdx T → PortIdx T → ℝ) :
    rieszLMat T (fun a b => w1 a b - w2 a b) = rieszLMat T w1 - rieszLMat T w2 := by
  have h1 : (fun a b => w1 a b - w2 a b) = fun a b => w1 a b + (-1 : ℝ) * w2 a b := by ext a b; ring
  rw [h1, rieszLMat_add, rieszLMat_smul, neg_one_smul, sub_eq_add_neg]

lemma rieszLMat_sum {ι : Type*} (T : TileConfig P H s l) (S : Finset ι)
    (w : ι → PortIdx T → PortIdx T → ℝ) :
    rieszLMat T (fun a b => ∑ i ∈ S, w i a b) = ∑ i ∈ S, rieszLMat T (w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rieszLMat_zero T
  | @insert x S hx ih =>
    have h1 : (fun a b => ∑ i ∈ insert x S, w i a b) = fun a b => w x a b + ∑ i ∈ S, w i a b := by
      ext a b; exact Finset.sum_insert hx
    rw [h1, rieszLMat_add, ih, Finset.sum_insert hx]

lemma graphLaplacian_mulVec_eq {Port : Type*} [Fintype Port] [DecidableEq Port]
    (w : Port → Port → ℝ) (f : Port → ℂ) (a : Port) :
    ((Matrix.of fun i j => ((TrialUpdates.graphLaplacian w i j : ℝ) : ℂ)) *ᵥ f) a =
      ∑ b : Port, (w a b : ℂ) * (f a - f b) := by
  unfold Matrix.mulVec dotProduct TrialUpdates.graphLaplacian
  simp only [Matrix.of_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase Finset.univ (fun b => (w a b : ℂ) * (f a - f b)) (Finset.mem_univ a)]
  simp only [sub_self, mul_zero, zero_add, ↓reduceIte, Complex.ofReal_sum, Finset.sum_mul]
  rw [← Finset.add_sum_erase Finset.univ (fun i => ((if i = a then (0 : ℝ) else w a i : ℝ) : ℂ) * f a) (Finset.mem_univ a)]
  simp only [↓reduceIte, Complex.ofReal_zero, zero_mul, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hne : b ≠ a := (Finset.mem_erase.mp hb).1
  rw [ite_eq_right hne, ite_eq_right (Ne.symm hne), Complex.ofReal_neg]; ring

lemma rieszInvSqrt_vec_bounds (T : TileConfig P H s l) (b : PortIdx T → ℂ) :
    let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    let f := rieszInvSqrt M_inf hM *ᵥ b
    (Traces.cInner f (M_inf *ᵥ f)).re = Traces.vecNormSq b ∧
    Traces.vecNormSq f ≤ 4 * Traces.vecNormSq b ∧
    ∀ w : PortIdx T → PortIdx T → ℝ,
      Traces.vecNormSq (rieszLMat T w *ᵥ b) ≤ 4 * Traces.vecNormSq (fun a => ∑ j : PortIdx T, (w a j : ℂ) * (f a - f j)) := by
  intro M_inf hM f
  have hE : (Traces.cInner f (M_inf *ᵥ f)).re = Traces.vecNormSq b := by
    have h := congrArg Complex.re ((riesz_quadForm_and_bound M_inf (0 : Matrix (PortIdx T) (PortIdx T) ℂ) hM (C := 0) le_rfl).1 b)
    simpa [f] using h
  have hcoerc := tile_local_energy_coercive T
  refine ⟨hE, hE ▸ hcoerc.1 f, fun w => ?_⟩
  have hmv : rieszLMat T w *ᵥ b = rieszInvSqrt M_inf hM *ᵥ
      ((Matrix.of fun a j => ((TrialUpdates.graphLaplacian w a j : ℝ) : ℂ)) *ᵥ f) := by
    unfold rieszLMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 := (Traces.opNormLe_iff_sq _ (by norm_num)).mp hcoerc.2.1
    ((Matrix.of fun a j => ((TrialUpdates.graphLaplacian w a j : ℝ) : ℂ)) *ᵥ f)
  rw [hmv]; refine h1.trans_eq ?_
  have heq : ((Matrix.of fun a j => ((TrialUpdates.graphLaplacian w a j : ℝ) : ℂ)) *ᵥ f) =
      fun a => ∑ j : PortIdx T, (w a j : ℂ) * (f a - f j) := funext fun a => graphLaplacian_mulVec_eq w f a
  rw [heq]; norm_num

lemma graphLaplacian_quadForm_split {Port : Type*} [Fintype Port]
    (w : Port → Port → ℝ) (hsym : ∀ a b, w b a = w a b) (f : Port → ℝ) :
    (1 / 2 : ℝ) * ∑ a : Port, ∑ b : Port, w a b * (f a - f b) ^ 2 =
      (∑ a : Port, f a ^ 2 * ∑ b : Port, w a b) - ∑ a : Port, ∑ b : Port, w a b * f a * f b := by
  have hexp : ∑ a : Port, ∑ b : Port, w a b * (f a - f b) ^ 2 =
      (∑ a : Port, ∑ b : Port, w a b * f a ^ 2) + (∑ a : Port, ∑ b : Port, w a b * f b ^ 2) -
      2 * ∑ a : Port, ∑ b : Port, w a b * f a * f b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hswap : ∑ a : Port, ∑ b : Port, w a b * f b ^ 2 = ∑ a : Port, ∑ b : Port, w a b * f a ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsym a b]
  have hfact : ∑ a : Port, ∑ b : Port, w a b * f a ^ 2 = ∑ a : Port, f a ^ 2 * ∑ b : Port, w a b :=
    Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [hexp, hswap, hfact]; ring

lemma graphLaplacian_quadForm_le_of_rowSum (T : TileConfig P H s l)
    (w : PortIdx T → PortIdx T → ℝ) (hsym : ∀ a b, w b a = w a b) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ a : PortIdx T, ∑ b : PortIdx T, |w a b| ≤ R) (f : PortIdx T → ℝ) :
    |(1 / 2 : ℝ) * ∑ a : PortIdx T, ∑ b : PortIdx T, w a b * (f a - f b) ^ 2| ≤
      8 * R * (Traces.cInner (fun i => (f i : ℂ)) (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ (fun i => (f i : ℂ)))).re := by
  have htri : |(1 / 2 : ℝ) * ∑ a, ∑ b, w a b * (f a - f b) ^ 2| ≤
      (1 / 2 : ℝ) * ∑ a, ∑ b, |w a b| * (2 * f a ^ 2 + 2 * f b ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))) (by norm_num)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (f a - f b))]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f a + f b)]) (abs_nonneg _)
  have heq : (1 / 2 : ℝ) * ∑ a, ∑ b, |w a b| * (2 * f a ^ 2 + 2 * f b ^ 2) =
      2 * ∑ a, f a ^ 2 * ∑ b, |w a b| := by
    have h1 : ∑ a, ∑ b, |w a b| * (2 * f a ^ 2 + 2 * f b ^ 2) =
        2 * (∑ a, ∑ b, |w a b| * f a ^ 2) + 2 * (∑ a, ∑ b, |w a b| * f b ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hswap : ∑ a, ∑ b, |w a b| * f b ^ 2 = ∑ a, ∑ b, |w a b| * f a ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsym a b]
    have hfact : ∑ a, ∑ b, |w a b| * f a ^ 2 = ∑ a, f a ^ 2 * ∑ b, |w a b| :=
      Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1, hswap, hfact]; ring
  have hfn : ∑ a : PortIdx T, f a ^ 2 = Traces.vecNormSq (fun i => (f i : ℂ)) := by
    unfold Traces.vecNormSq; exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcoerc := (tile_local_energy_coercive T).1 (fun i => (f i : ℂ))
  calc |(1 / 2 : ℝ) * ∑ a, ∑ b, w a b * (f a - f b) ^ 2|
      ≤ 2 * ∑ a, f a ^ 2 * ∑ b, |w a b| := htri.trans_eq heq
    _ ≤ 2 * ∑ a, f a ^ 2 * R := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (sq_nonneg _)) (by norm_num)
    _ = 2 * R * Traces.vecNormSq (fun i => (f i : ℂ)) := by rw [← Finset.sum_mul, hfn]; ring
    _ ≤ 2 * R * (4 * (Traces.cInner (fun i => (f i : ℂ)) (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ (fun i => (f i : ℂ)))).re) :=
        mul_le_mul_of_nonneg_left hcoerc (mul_nonneg (by norm_num) hR)
    _ = _ := by ring

lemma rieszLMat_opNormLe_of_rowSum (T : TileConfig P H s l)
    (w : PortIdx T → PortIdx T → ℝ) (hsym : ∀ a b, w b a = w a b) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ a : PortIdx T, ∑ b : PortIdx T, |w a b| ≤ R) :
    ‖rieszLMat T w‖ ≤ 8 * R :=
  riesz_opNormLe_of_real_graphLaplacian_quadForm T w (fun a b => (hsym a b).symm)
    (mul_nonneg (by norm_num) hR) (graphLaplacian_quadForm_le_of_rowSum T w hsym hR hrow)

lemma opNormLe_map_star {Port : Type*} [Fintype Port] (M : Matrix Port Port ℂ) {B : ℝ}
    (hM : Traces.OpNormLe M B) : Traces.OpNormLe (M.map (starRingEnd ℂ)) B := by
  refine ⟨hM.1, fun x => ?_⟩
  have h1 : ∀ i, ((M.map (starRingEnd ℂ)) *ᵥ x) i = star ((M *ᵥ (fun j => star (x j))) i) := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul, star_star, starRingEnd_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hn1 : Traces.vecNorm ((M.map (starRingEnd ℂ)) *ᵥ x) = Traces.vecNorm (M *ᵥ (fun j => star (x j))) := by
    unfold Traces.vecNorm Traces.vecNormSq; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [h1 i, norm_star]
  have hn2 : Traces.vecNorm (fun j => star (x j)) = Traces.vecNorm x := by
    unfold Traces.vecNorm Traces.vecNormSq; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [norm_star]
  rw [hn1, ← hn2]; exact hM.2 _

lemma tile_ball_Q0_half_buffer {B_cap : ℕ} {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    {st : TileExecState P H T} (hpre : TilePrestateCond P H T A_pass C_pre st)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1)
    (ht_q0 : T.t ≤ (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar)))
    {x z : Torus3D H.L} (hx_tile : x ∈ T.Q_tile)
    (hdist : ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) :
    ∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L z y : ℝ) := by
  intro y hy
  have ht_pos := T.t_pos
  have hu_pos : 0 < 5 - Freedman.uPar := by unfold Freedman.uPar; norm_num
  have hB1 : (0 : ℝ) < (B_cap : ℝ) + 1 := by positivity
  have h12 : (12 * ((B_cap : ℝ) + 1)) * T.t ^ (5 - Freedman.uPar) ≤ 1 := by
    have hpow := Real.rpow_le_rpow ht_pos.le ht_q0 hu_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hu_pos.ne', Real.rpow_one] at hpow
    have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 12 * ((B_cap : ℝ) + 1))
    rwa [mul_one_div_cancel (by positivity)] at this
  have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
  have hR0 : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le (-Freedman.uPar))
    unfold TileConfig.R0; linarith
  have hL1_le : (ResetGeom.torusL1Dist H.L x z : ℝ) ≤ 3 * (ResetGeom.torusLinfDist H.L x z : ℝ) := by
    have hnat : ResetGeom.torusL1Dist H.L x z ≤ 3 * ResetGeom.torusLinfDist H.L x z := by
      unfold ResetGeom.torusL1Dist ResetGeom.torusLinfDist
      simp only [Fin.sum_univ_three]
      have h0 : ResetGeom.zmodDist (x 0) (z 0) ≤ max (ResetGeom.zmodDist (x 0) (z 0)) (max (ResetGeom.zmodDist (x 1) (z 1)) (ResetGeom.zmodDist (x 2) (z 2))) := le_max_left _ _
      have h1 : ResetGeom.zmodDist (x 1) (z 1) ≤ max (ResetGeom.zmodDist (x 0) (z 0)) (max (ResetGeom.zmodDist (x 1) (z 1)) (ResetGeom.zmodDist (x 2) (z 2))) := le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : ResetGeom.zmodDist (x 2) (z 2) ≤ max (ResetGeom.zmodDist (x 0) (z 0)) (max (ResetGeom.zmodDist (x 1) (z 1)) (ResetGeom.zmodDist (x 2) (z 2))) := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    exact_mod_cast hnat
  have hB_r : (T.B_cap : ℝ) + 1 ≤ (B_cap : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hB_le 1
  have hxz : (ResetGeom.torusL1Dist H.L x z : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) := by
    have h1 : (ResetGeom.torusLinfDist H.L x z : ℝ) ≤ ((T.B_cap : ℝ) + 1) * (T.R0 : ℝ) := by exact_mod_cast hdist
    have h2 : (ResetGeom.torusL1Dist H.L x z : ℝ) ≤ 6 * ((B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar) := by
      have hm1 := mul_le_mul hB_r hR0 (Nat.cast_nonneg _) (by linarith)
      linarith
    have h3 : 6 * ((B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar) ≤ (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg ht_pos.le (-5 : ℝ))
      have hrp : T.t ^ (5 - Freedman.uPar) * T.t ^ (-5 : ℝ) = T.t ^ (-Freedman.uPar) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      linarith [show (12 * ((B_cap : ℝ) + 1)) * T.t ^ (5 - Freedman.uPar) * T.t ^ (-5 : ℝ) =
        12 * ((B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar) by rw [mul_assoc, hrp]]
    exact h2.trans h3
  have htri : (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (ResetGeom.torusL1Dist H.L x z : ℝ) + (ResetGeom.torusL1Dist H.L z y : ℝ) := by
    exact_mod_cast ResetGeom.torusL1Dist_triangle H.L x z y
  linarith [hpre.hQ0_buffer x hx_tile y hy]

/-- Uniform active `G` norm bound, far-distance `t^{βu}` decay, and `∑_p F_{ap} ‖G_{ap}‖^2 ≤ C t^δ`. -/
lemma tilePrestate_G_norm_le {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) :
    (∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, ‖st.fullG i j‖ ≤ (C_pre + P.C_r) / P.c_A) ∧
    (∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, T.R0 < ResetGeom.torusLinfDist H.L i j →
      ‖st.fullG i j‖ ≤ (C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar)) ∧
    (∀ a : PortIdx T, 0 < tilePortMass2 T st a →
      ∑ p : PortIdx T, (if 0 < tilePortMass2 T st p then
        TrialUpdates.entryF (tilePortT T st) a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 else 0) ≤
        (2 * C_pre ^ 2 * ((C_pre + P.C_r) / P.c_A) ^ 2 + 2 * C_pre / P.c_A ^ 2) * T.t ^ Freedman.deltaPar) := by
  have ht_pos := T.t_pos; have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hsqA_lb : ∀ i ∈ st.curSt.activeSet, Real.sqrt P.c_A ≤ ‖st.sqrtA i‖ := fun i hi => by
    have hsq : ‖st.sqrtA i‖ ^ 2 = ‖tileSiteA T st i‖ := by
      have := congrArg norm (hpre.hsqA i hi); rwa [norm_mul, ← sq] at this
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq ▸ (hpre.hA_bounds i hi).1⟩
  have hsqA_prod : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, P.c_A ≤ ‖st.sqrtA i‖ * ‖st.sqrtA j‖ := fun i hi j hj => by
    calc P.c_A = Real.sqrt P.c_A * Real.sqrt P.c_A := (Real.mul_self_sqrt P.hcA_pos.le).symm
      _ ≤ ‖st.sqrtA i‖ * ‖st.sqrtA j‖ := mul_le_mul (hsqA_lb i hi) (hsqA_lb j hj) (Real.sqrt_nonneg _) (norm_nonneg _)
  have hW_ne : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, i ≠ j →
      ‖st.fullG i j‖ ≤ ‖tilePhysW T st i j‖ / P.c_A := fun i hi j hj hne => by
    have heq : tilePhysW T st i j = st.sqrtA i * st.fullG i j * st.sqrtA j := by
      unfold tilePhysW TrialUpdates.physW; simp [hne]
    rw [le_div_iff₀ P.hcA_pos]
    calc ‖st.fullG i j‖ * P.c_A ≤ ‖st.fullG i j‖ * (‖st.sqrtA i‖ * ‖st.sqrtA j‖) :=
          mul_le_mul_of_nonneg_left (hsqA_prod i hi j hj) (norm_nonneg _)
      _ = ‖tilePhysW T st i j‖ := by rw [heq, norm_mul, norm_mul]; ring
  have hG_unif : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, ‖st.fullG i j‖ ≤ (C_pre + P.C_r) / P.c_A := fun i hi j hj => by
    have hw1 : (1 : ℝ) ≤ torusSpatialWeight H.L i j :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i j)]) (by unfold Freedman.betaPar; norm_num)
    have hWle : ‖tilePhysW T st i j‖ ≤ C_pre := by
      have h1 := hpre.hW_decay i hi j hj
      exact (le_mul_of_one_le_left (norm_nonneg _) hw1).trans h1
    have hprod_le : ‖st.sqrtA i * st.fullG i j * st.sqrtA j‖ ≤ C_pre + P.C_r := by
      unfold tilePhysW TrialUpdates.physW at hWle
      by_cases hc : i = j ∧ decide ((st.curSt.site i).kind = .coupled) = true
      · rw [ite_eq_left hc] at hWle
        have htri := norm_add_le (st.sqrtA i * st.fullG i j * st.sqrtA j - (st.curSt.site i).rExact) (st.curSt.site i).rExact
        rw [sub_add_cancel] at htri; linarith [(hpre.hr_bounds i hi).2]
      · rw [ite_eq_right hc, sub_zero] at hWle; linarith
    rw [le_div_iff₀ P.hcA_pos]
    calc ‖st.fullG i j‖ * P.c_A ≤ ‖st.fullG i j‖ * (‖st.sqrtA i‖ * ‖st.sqrtA j‖) :=
          mul_le_mul_of_nonneg_left (hsqA_prod i hi j hj) (norm_nonneg _)
      _ = ‖st.sqrtA i * st.fullG i j * st.sqrtA j‖ := by rw [norm_mul, norm_mul]; ring
      _ ≤ C_pre + P.C_r := hprod_le
  have hG_far : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, T.R0 < ResetGeom.torusLinfDist H.L i j →
      ‖st.fullG i j‖ ≤ (C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar) := fun i hi j hj hgt => by
    have hne : i ≠ j := by
      rintro rfl; have h0 : ResetGeom.torusLinfDist H.L i i = 0 := by
        unfold ResetGeom.torusLinfDist ResetGeom.zmodDist; simp
      omega
    have hR0_le : T.t ^ (-Freedman.uPar) ≤ (T.R0 : ℝ) := Nat.le_ceil _
    have hdist_gt : T.t ^ (-Freedman.uPar) ≤ 1 + (ResetGeom.torusLinfDist H.L i j : ℝ) := by
      have : (T.R0 : ℝ) < (ResetGeom.torusLinfDist H.L i j : ℝ) := by exact_mod_cast hgt
      linarith
    have hw_ge : T.t ^ (-Freedman.betaPar * Freedman.uPar) ≤ torusSpatialWeight H.L i j := by
      unfold torusSpatialWeight TrialConc.spatialWeight
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) hdist_gt (by unfold Freedman.betaPar; norm_num : (0 : ℝ) ≤ Freedman.betaPar)
      rw [← Real.rpow_mul ht_pos.le] at h1
      simpa only [show -Freedman.uPar * Freedman.betaPar = -Freedman.betaPar * Freedman.uPar by ring] using h1
    have hW_far : ‖tilePhysW T st i j‖ ≤ C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
      have h1 := (mul_le_mul_of_nonneg_right hw_ge (norm_nonneg (tilePhysW T st i j))).trans (hpre.hW_decay i hi j hj)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht_pos.le (Freedman.betaPar * Freedman.uPar))
      rw [← mul_assoc, ← Real.rpow_add ht_pos, show Freedman.betaPar * Freedman.uPar + -Freedman.betaPar * Freedman.uPar = 0 by ring,
        Real.rpow_zero, one_mul] at h2
      exact h2.trans_eq (by ring)
    exact (hW_ne i hi j hj hne).trans ((div_le_div_of_nonneg_right hW_far P.hcA_pos.le).trans_eq (by ring))
  refine ⟨hG_unif, hG_far, fun a ha_pos => ?_⟩
  have ha_act : portSite T a ∈ st.curSt.activeSet := (tilePrestate_portP_bounds hpre a).2.2.2.2 ha_pos |>.2
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have ht_le_d : T.t ≤ T.t ^ Freedman.deltaPar := by
    conv_lhs => rw [← Real.rpow_one T.t]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar; norm_num)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : PortIdx T => portSite T p = portSite T a)]
  have hsame : ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => portSite T p = portSite T a),
      (if 0 < tilePortMass2 T st p then TrialUpdates.entryF (tilePortT T st) a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 else 0) ≤
      2 * C_pre ^ 2 * ((C_pre + P.C_r) / P.c_A) ^ 2 * T.t ^ Freedman.deltaPar := by
    calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : PortIdx T => portSite T p = portSite T a),
          (C_pre ^ 2 * T.t) * ((C_pre + P.C_r) / P.c_A) ^ 2 := Finset.sum_le_sum fun p _ => by
          split_ifs with hp
          · have hp_act := (tilePrestate_portP_bounds hpre p).2.2.2.2 hp |>.2
            exact mul_le_mul (her.1 a p) (pow_le_pow_left₀ (norm_nonneg _) (hG_unif _ ha_act _ hp_act) 2) (sq_nonneg _) (mul_nonneg (sq_nonneg _) ht_pos.le)
          · exact mul_nonneg (mul_nonneg (sq_nonneg _) ht_pos.le) (sq_nonneg _)
      _ = ((Finset.univ.filter (fun p : PortIdx T => portSite T p = portSite T a)).card : ℝ) * ((C_pre ^ 2 * T.t) * ((C_pre + P.C_r) / P.c_A) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((C_pre ^ 2 * T.t) * ((C_pre + P.C_r) / P.c_A) ^ 2) := by
          have hc : ((Finset.univ.filter (fun p : PortIdx T => portSite T p = portSite T a)).card : ℝ) ≤ 2 := by
            exact_mod_cast portSite_fiber_card_le_two T (portSite T a)
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg (sq_nonneg _) ht_pos.le) (sq_nonneg _))
      _ ≤ _ := by
          have hm := mul_le_mul_of_nonneg_left ht_le_d (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg C_pre)) (sq_nonneg ((C_pre + P.C_r) / P.c_A)))
          linarith
  have hdiff : ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ¬ portSite T p = portSite T a),
      (if 0 < tilePortMass2 T st p then TrialUpdates.entryF (tilePortT T st) a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 else 0) ≤
      (2 * C_pre / P.c_A ^ 2) * T.t ^ Freedman.deltaPar := by
    have hent : ∀ p : PortIdx T, portSite T p ≠ portSite T a →
        (if 0 < tilePortMass2 T st p then TrialUpdates.entryF (tilePortT T st) a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 else 0) ≤
        (1 / (T.t * P.c_A ^ 2)) * TrialUpdates.offDiagF (tilePhysH T st) (portSite T a) (portSite T p) ^ 2 := fun p hne => by
      split_ifs with hp
      · have hp_act := (tilePrestate_portP_bounds hpre p).2.2.2.2 hp |>.2
        have hF_le : TrialUpdates.entryF (tilePortT T st) a p ≤ ‖tilePhysH T st (portSite T a) (portSite T p)‖ ^ 2 := by
          unfold TrialUpdates.entryF tilePortT TrialUpdates.portT TrialUpdates.qrt
          rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
            mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
          have hm1 : Real.sqrt (tilePortMass2 T st a) * Real.sqrt (tilePortMass2 T st p) ≤ 1 :=
            (mul_le_mul (Real.sqrt_le_one.mpr (tilePrestate_portP_bounds hpre a).2.1)
              (Real.sqrt_le_one.mpr (tilePrestate_portP_bounds hpre p).2.1) (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
          calc Real.sqrt (tilePortMass2 T st a) * Real.sqrt (tilePortMass2 T st p) * ‖tilePhysH T st (portSite T a) (portSite T p)‖ ^ 2
              ≤ 1 * ‖tilePhysH T st (portSite T a) (portSite T p)‖ ^ 2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
            _ = _ := one_mul _
        have hG_sq : ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 ≤ ‖tilePhysH T st (portSite T a) (portSite T p)‖ ^ 2 / (T.t * P.c_A ^ 2) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hW_ne _ ha_act _ hp_act (Ne.symm hne)) 2
          rw [div_pow] at h1
          have hHsq : ‖tilePhysH T st (portSite T a) (portSite T p)‖ ^ 2 = T.t * ‖tilePhysW T st (portSite T a) (portSite T p)‖ ^ 2 := by
            unfold tilePhysH; rw [ite_eq_left ⟨ha_act, hp_act⟩, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht_pos.le]
          rw [hHsq, mul_div_mul_left _ _ ht_pos.ne']; exact h1
        have hoff : TrialUpdates.offDiagF (tilePhysH T st) (portSite T a) (portSite T p) = ‖tilePhysH T st (portSite T a) (portSite T p)‖ ^ 2 := by
          unfold TrialUpdates.offDiagF; exact ite_eq_right (Ne.symm hne)
        have hm := mul_le_mul hF_le hG_sq (sq_nonneg _) (sq_nonneg _)
        rw [hoff]; exact hm.trans_eq (by ring)
      · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg ht_pos.le (sq_nonneg _))) (sq_nonneg _)
    calc _ ≤ ∑ p : PortIdx T, (1 / (T.t * P.c_A ^ 2)) * TrialUpdates.offDiagF (tilePhysH T st) (portSite T a) (portSite T p) ^ 2 :=
          (Finset.sum_le_sum fun p hp => hent p (Finset.mem_filter.mp hp).2).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (div_nonneg zero_le_one (mul_nonneg ht_pos.le (sq_nonneg _))) (sq_nonneg _))
      _ = (1 / (T.t * P.c_A ^ 2)) * ∑ p : PortIdx T, TrialUpdates.offDiagF (tilePhysH T st) (portSite T a) (portSite T p) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (1 / (T.t * P.c_A ^ 2)) * (2 * ∑ j ∈ T.Q_0, TrialUpdates.offDiagF (tilePhysH T st) (portSite T a) j ^ 2) := by
          congr 1; rw [portSite_sum_eq_sum_res_add_bit T (fun p => TrialUpdates.offDiagF (tilePhysH T st) (portSite T a) (portSite T p) ^ 2)]
          simp only [portSite_resPortOf, portSite_bitPortOf, ← two_mul]
          rw [Finset.sum_coe_sort T.Q_0 (fun j => 2 * TrialUpdates.offDiagF (tilePhysH T st) (portSite T a) j ^ 2), ← Finset.mul_sum]
      _ ≤ (1 / (T.t * P.c_A ^ 2)) * (2 * (C_pre * T.t ^ (1 + Freedman.deltaPar))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (div_nonneg zero_le_one (mul_nonneg ht_pos.le (sq_nonneg _)))
          have hsub : ∑ j ∈ T.Q_0, TrialUpdates.offDiagF (tilePhysH T st) (portSite T a) j ^ 2 ≤ TrialUpdates.rowFourthSumH (tilePhysH T st) (portSite T a) := by
            unfold TrialUpdates.rowFourthSumH
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
          exact hsub.trans (by simpa only [TileConfig.Hscale] using hpre.hH_cap (portSite T a) ha_act)
      _ = (2 * C_pre / P.c_A ^ 2) * T.t ^ Freedman.deltaPar := by
          rw [Real.rpow_add ht_pos, Real.rpow_one]; field_simp [ht_pos.ne', P.hcA_pos.ne']
  linarith

/-- Exact edge-weight decomposition `wDiff = w_lin + w_quad + w_sch` for a non-aborted cascade `localLIncrement`. -/
lemma localLIncrement_cascade_wDiff_eq {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    {Z : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hG : st.fullGᵀ = st.fullG) (hCsym : ∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')
    (hP_eq : ∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u)
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (hD_inv :
      let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      MD * MD⁻¹ = 1) :
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let w0 : PortIdx T → PortIdx T → ℝ := fun a b => P0 a * P0 b * F0 a b
    let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
    let S_c : PortIdx T → PortIdx T → ℂ := fun a b =>
      ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b
    let wDiff : PortIdx T → PortIdx T → ℝ := fun a b =>
      if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z then
        P0 a * P0 b * (-2 * (star (T0 a b) * S_c a b).re + ‖S_c a b‖ ^ 2) -
        ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b
      else 0
    localLIncrement T st preNext V_Z = rieszLMat T wDiff ∧ (∀ a b, wDiff b a = wDiff a b) := by
  intro T0 F0 P0 w0 MD S_c wDiff
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hG) a) b
  have hFsym : ∀ a b, F0 b a = F0 a b := fun a b => by unfold F0 TrialUpdates.entryF; rw [hTsym a b]
  have hw0sym : ∀ a b, w0 b a = w0 a b := fun a b => by dsimp only [w0]; rw [hFsym a b]; ring
  have hSsym : ∀ a b, S_c b a = S_c a b := fun a b => by
    dsimp only [S_c]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [hCsym z z', hTsym (rep z.1) a, hTsym b (rep z'.1)]; ring
  have hMDT : MDᵀ = MD := by
    ext u v; rw [Matrix.transpose_apply]
    change TrialUpdates.graphLaplacian w0 v.1 u.1 = TrialUpdates.graphLaplacian w0 u.1 v.1
    unfold TrialUpdates.graphLaplacian
    by_cases h : u.1 = v.1
    · rw [h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, hw0sym u.1 v.1]
  have hMDinvT : MD⁻¹ᵀ = MD⁻¹ := by
    have hD_inv' : MD * MD⁻¹ = 1 := hD_inv
    have ht : (MD⁻¹ * MD)ᵀ = (1 : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ)ᵀ :=
      congrArg Matrix.transpose (Matrix.nonsing_inv_mul MD (Matrix.isUnit_det_of_right_inverse hD_inv'))
    rw [Matrix.transpose_mul, Matrix.transpose_one, hMDT] at ht; exact (Matrix.inv_eq_right_inv ht).symm
  have hnorm_sub : ∀ u v : ℂ, ‖u - v‖ ^ 2 - ‖u‖ ^ 2 = -2 * (star u * v).re + ‖v‖ ^ 2 := fun u v => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  have hw_eq : (fun a b =>
      if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z then
        (if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z then
          tilePortP T preNext a * tilePortP T preNext b * TrialUpdates.entryF (tilePortT T preNext) a b else 0) -
        w0 a b - ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b
      else 0) = wDiff := by
    ext a b; dsimp only [wDiff]
    by_cases hc : 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, hP_eq a hc.1 hc.2.2.1, hP_eq b hc.2.1 hc.2.2.2]
      have hTd : tilePortT T preNext a b = T0 a b - S_c a b := sub_eq_iff_eq_add.mp (hT_eq a b hc.1 hc.2.1 hc.2.2.1 hc.2.2.2) |>.trans (by ring)
      have hFd : TrialUpdates.entryF (tilePortT T preNext) a b - F0 a b = -2 * (star (T0 a b) * S_c a b).re + ‖S_c a b‖ ^ 2 := by
        unfold F0 TrialUpdates.entryF; rw [hTd]; exact hnorm_sub _ _
      change P0 a * P0 b * TrialUpdates.entryF (tilePortT T preNext) a b - P0 a * P0 b * F0 a b - _ = _
      have hmul : P0 a * P0 b * TrialUpdates.entryF (tilePortT T preNext) a b - P0 a * P0 b * F0 a b =
          P0 a * P0 b * (TrialUpdates.entryF (tilePortT T preNext) a b - F0 a b) := by ring
      rw [hmul, hFd]
    · rw [ite_eq_right hc, ite_eq_right hc]
  refine ⟨by unfold localLIncrement rieszLMat; dsimp only; rw [hw_eq], fun a b => ?_⟩
  dsimp only [wDiff]
  by_cases hc : 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z
  · have hc' : 0 < tilePortMass2 T preNext b ∧ 0 < tilePortMass2 T preNext a ∧ b ∉ V_Z ∧ a ∉ V_Z := ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
    rw [ite_eq_left hc', ite_eq_left hc, hTsym a b, hSsym a b]
    have hsch : ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 b u.1 * MD⁻¹ u v * w0 v.1 a =
        ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hvu : MD⁻¹ v u = MD⁻¹ u v := by simpa [Matrix.transpose_apply] using congrFun (congrFun hMDinvT u) v
      rw [hvu, hw0sym u.1 a, hw0sym b v.1]; ring
    rw [hsch]; ring
  · have hc' : ¬(0 < tilePortMass2 T preNext b ∧ 0 < tilePortMass2 T preNext a ∧ b ∉ V_Z ∧ a ∉ V_Z) :=
      fun h => hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [ite_eq_right hc', ite_eq_right hc]

/-! ### 2. Pointwise `L` Jump & Hermiticity -/

/-- Single-slot edge-weight kernel for `localLIncrement`. -/
def singleSlotLWeight (T : TileConfig P H s l) (st : TileExecState P H T) (p : PortIdx T)
    (c : ℂ) (D_xx : ℝ) : PortIdx T → PortIdx T → ℝ :=
  let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
  fun a b =>
    if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
      P0 a * P0 b * (-2 * (c * star (T0 a b) * T0 a p * T0 p b).re +
        (‖c‖ ^ 2 - P0 p ^ 2 / D_xx) * F0 a p * F0 p b)
    else 0

lemma singleSlotLWeight_symm {T : TileConfig P H s l} {st : TileExecState P H T}
    (hG : st.fullGᵀ = st.fullG) (p : PortIdx T) (c : ℂ) (D_xx : ℝ) (a b : PortIdx T) :
    singleSlotLWeight T st p c D_xx b a = singleSlotLWeight T st p c D_xx a b := by
  have hT : ∀ u v, tilePortT T st v u = tilePortT T st u v := fun u v => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hG) u) v
  unfold singleSlotLWeight
  by_cases hc : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p
  · have hc' : 0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p ∧ a ≠ p := ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
    rw [ite_eq_left hc', ite_eq_left hc]
    have hF1 : TrialUpdates.entryF (tilePortT T st) b p = TrialUpdates.entryF (tilePortT T st) p b := by
      unfold TrialUpdates.entryF; rw [hT p b]
    have hF2 : TrialUpdates.entryF (tilePortT T st) p a = TrialUpdates.entryF (tilePortT T st) a p := by
      unfold TrialUpdates.entryF; rw [hT a p]
    have hmul : c * star (tilePortT T st b a) * tilePortT T st b p * tilePortT T st p a =
        c * star (tilePortT T st a b) * tilePortT T st a p * tilePortT T st p b := by
      rw [hT a b, hT p b, hT a p]; ring
    rw [hF1, hF2, hmul]; ring
  · have hc' : ¬(0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p ∧ a ≠ p) :=
      fun h => hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [ite_eq_right hc', ite_eq_right hc]

/-- Thin `rieszLMat` wrapper around `step_single_slot_J_L_bridge.2` to avoid unfolding `rieszInvSqrt`. -/
lemma step_single_slot_L_riesz {C_pre A_pass : ℝ} {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hnd : st.remSlots.Nodup)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet) (hx_Q0 : x ∈ T.Q_0)
    (hK_ne : 1 - TrialUpdates.entryK (tilePortT T st) (bitPortOf T x hx_Q0) (bitPortOf T x hx_Q0) ≠ 0)
    (hD_ne : (∑ q ∈ Finset.univ.erase (bitPortOf T x hx_Q0),
      tilePortP T st (bitPortOf T x hx_Q0) * tilePortP T st q * TrialUpdates.entryF (tilePortT T st) (bitPortOf T x hx_Q0) q) ≠ 0)
    {c : ℂ}
    (hbranch :
      (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
        ∃ ξ : Bool,
          let upd := auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)
          let dZ : Torus3D H.L → ℂ := fun z => if z = x then upd.2.1 else 0
          c = upd.2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ) ∧
          1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
            ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖ ∧
          preNext.remSlots = st.remSlots.erase x ∧
          preNext.curSt = { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i } ∧
          preNext.portMass = (fun i => if i = x then P.q else st.portMass i) ∧
          preNext.sqrtA = st.sqrtA ∧
          preNext.fullG = woodburyUpdateRes st.fullG {x} dZ) ∨
      ((st.curSt.site x).kind = .coupled ∧
        ∃ f_next : Bool,
          let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next
          let dZ : Torus3D H.L → ℂ := fun z => if z = x then upd.2.1 else 0
          c = ((upd.2.2.1 : ℂ) / (1 + (upd.2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ) ∧
          1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
          1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖ ∧
          preNext.remSlots = st.remSlots.erase x ∧
          preNext.curSt = { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i } ∧
          preNext.portMass = (fun i => if i = x then P.q else st.portMass i) ∧
          preNext.sqrtA = (fun i => if i = x then st.sqrtA x / (1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact) else st.sqrtA i) ∧
          preNext.fullG = woodburyUpdateRes st.fullG {x} dZ)) :
    localLIncrement T st preNext {bitPortOf T x hx_Q0} =
      rieszLMat T (singleSlotLWeight T st (bitPortOf T x hx_Q0) c
        (∑ q ∈ Finset.univ.erase (bitPortOf T x hx_Q0),
          tilePortP T st (bitPortOf T x hx_Q0) * tilePortP T st q *
            TrialUpdates.entryF (tilePortT T st) (bitPortOf T x hx_Q0) q)) :=
  (step_single_slot_J_L_bridge hpre hnd hx_rem hx_act hx_Q0 hK_ne hD_ne hbranch).2

/-- Pointwise operator norm bound for a single-slot `L` increment (`w_lin` + `w_quad`). -/
private lemma step_L_single_pt {C_pre A_pass C_8 C_cross M_c : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hMc : 1 ≤ M_c)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (p : PortIdx T) (hp_pos : 0 < tilePortMass2 T st p)
    (hward_p : ∀ (u : PortIdx T) (V_del : Finset (PortIdx T)),
      ‖∑ q ∈ Finset.univ \ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ ≤
        C_cross * (‖st.fullG (portSite T u) (portSite T p)‖ + ((V_del.card : ℝ) + 1) * T.t))
    (hgram_p : Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * (tilePortT T st).map (starRingEnd ℂ))
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (c : ℂ) (D_xx : ℝ)
    (hc_bd : ‖c‖ ≤ M_c * T.t ^ (Freedman.aPar - 1 / 2))
    (hD_bd : |tilePortP T st p ^ 2 / D_xx| ≤ 2) :
    let P_max := P.C_r / P.c_A
    let C_G := (C_pre + P.C_r) / P.c_A
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    ‖rieszLMat T (singleSlotLWeight T st p c D_xx)‖ ≤
      (8 * P_max * M_c * C_pre * C_cross * (C_G + 2) +
        8 * P_max ^ 2 * M_c * C_8 * C_pre +
        8 * P_max ^ 2 * (M_c ^ 2 + 2) * C_pre ^ 2 * C_row) * T.t ^ Freedman.sPar := by
  intro P_max C_G C_row
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCG_pos : 0 < C_G := div_pos (by linarith) P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  set T0 := tilePortT T st; set F0 := TrialUpdates.entryF T0; set P0 := tilePortP T st
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hT_pt : ∀ a b, ‖T0 a b‖ ≤ C_pre * Real.sqrt T.t := fun a b => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 a b))]
    exact (Real.sqrt_le_sqrt (her.1 a b)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hG_bd := (tilePrestate_G_norm_le hpre ht1).1
  have hp_act : portSite T p ∈ st.curSt.activeSet := (tilePrestate_portP_bounds hpre p).2.2.2.2 hp_pos |>.2
  have hc_sqt : ‖c‖ * Real.sqrt T.t ≤ M_c * T.t ^ Freedman.aPar := by
    have hmul := mul_le_mul_of_nonneg_right hc_bd hsqt.le
    refine hmul.trans_eq ?_
    rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]; congr 2; ring
  let w_lin : PortIdx T → PortIdx T → ℝ := fun a b =>
    if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
      P0 a * P0 b * (-2 * (c * star (T0 a b) * T0 a p * T0 p b).re) else 0
  let w_quad : PortIdx T → PortIdx T → ℝ := fun a b =>
    if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
      P0 a * P0 b * ((‖c‖ ^ 2 - P0 p ^ 2 / D_xx) * F0 a p * F0 p b) else 0
  have hw_split : singleSlotLWeight T st p c D_xx = fun a b => w_lin a b + w_quad a b := by
    ext a b; dsimp only [singleSlotLWeight, w_lin, w_quad]; split_ifs <;> ring
  have hw_lin_sym : ∀ a b, w_lin b a = w_lin a b := fun a b => by
    dsimp only [w_lin]; by_cases hc : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p
    · have hc' : 0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p ∧ a ≠ p := ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
      rw [ite_eq_left hc', ite_eq_left hc, show c * star (T0 b a) * T0 b p * T0 p a = c * star (T0 a b) * T0 a p * T0 p b by rw [hTsym a b, hTsym p b, hTsym a p]; ring]; ring
    · have hc' : ¬(0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p ∧ a ≠ p) := fun h => hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
      rw [ite_eq_right hc', ite_eq_right hc]
  have hw_quad_sym : ∀ a b, w_quad b a = w_quad a b := fun a b => by
    dsimp only [w_quad]; by_cases hc : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p
    · have hc' : 0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p ∧ a ≠ p := ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
      rw [ite_eq_left hc', ite_eq_left hc]; unfold F0 TrialUpdates.entryF; rw [hTsym p b, hTsym a p]; ring
    · have hc' : ¬(0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p ∧ a ≠ p) := fun h => hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
      rw [ite_eq_right hc', ite_eq_right hc]
  have hlin_op : ‖rieszLMat T w_lin‖ ≤ (8 * P_max * M_c * C_pre * C_cross * (C_G + 2) + 8 * P_max ^ 2 * M_c * C_8 * C_pre) * T.t ^ Freedman.sPar := by
    refine riesz_opNormLe_of_real_graphLaplacian_quadForm T w_lin (fun a b => (hw_lin_sym a b).symm)
      (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hPmax_pos.le) (by linarith)) hC_pos.le) hCcr.le) (by linarith))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg _)) (by linarith)) hC8.le) hC_pos.le)) (Real.rpow_nonneg ht_pos.le _)) fun f => ?_
    rw [graphLaplacian_quadForm_split w_lin hw_lin_sym f]
    have hdiag : |∑ a, f a ^ 2 * ∑ b, w_lin a b| ≤ (8 * P_max * M_c * C_pre * C_cross * (C_G + 2) * T.t ^ Freedman.sPar) *
        (Traces.cInner (fun i => (f i : ℂ)) (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ (fun i => (f i : ℂ)))).re := by
      have hrow : ∀ a, |∑ b, w_lin a b| ≤ 2 * P_max * M_c * C_pre * C_cross * (C_G + 2) * T.t ^ Freedman.sPar := fun a => by
        by_cases ha : 0 < tilePortMass2 T st a ∧ a ≠ p
        · have ha_act := (tilePrestate_portP_bounds hpre a).2.2.2.2 ha.1 |>.2
          have hsum_eq : ∑ b, w_lin a b = (-2 * P0 a) *
              (c * T0 a p * ∑ b ∈ Finset.univ \ ({p} : Finset (PortIdx T)), (P0 b : ℂ) * star (T0 a b) * T0 p b).re := by
            rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ ({p} : Finset (PortIdx T))))]
            · refine Finset.sum_congr rfl fun b hb => ?_
              have hbp : b ≠ p := by simpa using hb
              dsimp only [w_lin]; by_cases hb0 : 0 < tilePortMass2 T st b
              · rw [ite_eq_left ⟨ha.1, hb0, ha.2, hbp⟩]
                have hre : (c * T0 a p * ((P0 b : ℂ) * star (T0 a b) * T0 p b)).re = P0 b * (c * star (T0 a b) * T0 a p * T0 p b).re := by
                  rw [show c * T0 a p * ((P0 b : ℂ) * star (T0 a b) * T0 p b) = (P0 b : ℂ) * (c * star (T0 a b) * T0 a p * T0 p b) by ring,
                    Complex.re_ofReal_mul]
                rw [hre]; ring
              · rw [ite_eq_right (fun h => hb0 h.2.1)]
                have hb_eq : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1
                dsimp only [T0]; rw [tilePortT_eq_zero_of_mass_zero (Or.inr hb_eq)]; simp
            · intro b _ hb; have hbp : b = p := by simpa using hb
              dsimp only [w_lin]; rw [ite_eq_right (fun h => h.2.2.2 hbp)]
          rw [hsum_eq, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1]
          have hw := hward_p a {p}
          have hw' : ‖∑ b ∈ Finset.univ \ ({p} : Finset (PortIdx T)), (P0 b : ℂ) * star (T0 a b) * T0 p b‖ ≤ C_cross * (C_G + 2) := by
            refine hw.trans (mul_le_mul_of_nonneg_left ?_ hCcr.le)
            simp only [Finset.card_singleton, Nat.cast_one]
            linarith [hG_bd _ ha_act _ hp_act]
          have hta : T.t ^ Freedman.aPar ≤ T.t ^ Freedman.sPar :=
            Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.sPar; norm_num)
          have hre_le : |(c * T0 a p * ∑ b ∈ Finset.univ \ ({p} : Finset (PortIdx T)), (P0 b : ℂ) * star (T0 a b) * T0 p b).re| ≤
              (M_c * T.t ^ Freedman.sPar) * C_pre * (C_cross * (C_G + 2)) := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_mul]
            have h1 : ‖c‖ * ‖T0 a p‖ ≤ M_c * C_pre * T.t ^ Freedman.sPar := by
              calc ‖c‖ * ‖T0 a p‖ ≤ ‖c‖ * (C_pre * Real.sqrt T.t) := mul_le_mul_of_nonneg_left (hT_pt a p) (norm_nonneg _)
                _ = C_pre * (‖c‖ * Real.sqrt T.t) := by ring
                _ ≤ C_pre * (M_c * T.t ^ Freedman.aPar) := mul_le_mul_of_nonneg_left hc_sqt hC_pos.le
                _ ≤ C_pre * (M_c * T.t ^ Freedman.sPar) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hta (by linarith)) hC_pos.le
                _ = _ := by ring
            exact (mul_le_mul h1 hw' (norm_nonneg _) (mul_nonneg (mul_nonneg (by linarith) hC_pos.le) (Real.rpow_nonneg ht_pos.le _))).trans_eq (by ring)
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (tilePrestate_portP_bounds hpre a).2.2.2.1 (by norm_num : (0 : ℝ) ≤ 2))
            hre_le (abs_nonneg _) (mul_nonneg (by norm_num) hPmax_pos.le)
          exact h1.trans_eq (by ring)
        · have h0 : ∑ b, w_lin a b = 0 := Finset.sum_eq_zero fun b _ => by dsimp only [w_lin]; exact ite_eq_right fun h => ha ⟨h.1, h.2.2.1⟩
          rw [h0, abs_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPmax_pos.le) (by linarith)) hC_pos.le) hCcr.le) (by linarith)) (Real.rpow_nonneg ht_pos.le _)
      have hfn : ∑ a : PortIdx T, f a ^ 2 = Traces.vecNormSq (fun i => (f i : ℂ)) := by
        unfold Traces.vecNormSq; exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc |∑ a, f a ^ 2 * ∑ b, w_lin a b|
          ≤ ∑ a, f a ^ 2 * |∑ b, w_lin a b| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)])
        _ ≤ ∑ a, f a ^ 2 * (2 * P_max * M_c * C_pre * C_cross * (C_G + 2) * T.t ^ Freedman.sPar) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (sq_nonneg _)
        _ = (2 * P_max * M_c * C_pre * C_cross * (C_G + 2) * T.t ^ Freedman.sPar) * Traces.vecNormSq (fun i => (f i : ℂ)) := by rw [← Finset.sum_mul, hfn]; ring
        _ ≤ _ := by
            have hcoeff_nn : 0 ≤ 2 * P_max * M_c * C_pre * C_cross * (C_G + 2) * T.t ^ Freedman.sPar :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hPmax_pos.le) (by linarith)) hC_pos.le) hCcr.le) (by linarith)) (Real.rpow_nonneg ht_pos.le _)
            have hm := mul_le_mul_of_nonneg_left ((tile_local_energy_coercive T).1 (fun i => (f i : ℂ))) hcoeff_nn
            exact hm.trans_eq (by ring)
    have hcross : |∑ a, ∑ b, w_lin a b * f a * f b| ≤ (8 * P_max ^ 2 * M_c * C_8 * C_pre * T.t ^ Freedman.sPar) *
        (Traces.cInner (fun i => (f i : ℂ)) (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ (fun i => (f i : ℂ)))).re := by
      let u : PortIdx T → ℂ := fun a => if 0 < tilePortMass2 T st a ∧ a ≠ p then ((P0 a * f a : ℝ) : ℂ) else 0
      let v : PortIdx T → ℂ := fun b => if 0 < tilePortMass2 T st b ∧ b ≠ p then T0 p b * ((P0 b * f b : ℝ) : ℂ) else 0
      have hcr_eq : ∑ a, ∑ b, w_lin a b * f a * f b =
          (-2 * (c * Traces.cInner u ((Matrix.diagonal (fun i => T0 i p) * T0.map (starRingEnd ℂ)) *ᵥ v)).re) := by
        have h1 : Traces.cInner u ((Matrix.diagonal (fun i => T0 i p) * T0.map (starRingEnd ℂ)) *ᵥ v) =
            ∑ a, ∑ b, star (u a) * T0 a p * star (T0 a b) * v b := by
          unfold Traces.cInner
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.map_apply, starRingEnd_apply]; ring
        rw [h1, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [w_lin, u, v]
        by_cases ha : 0 < tilePortMass2 T st a ∧ a ≠ p
        · by_cases hb : 0 < tilePortMass2 T st b ∧ b ≠ p
          · rw [ite_eq_left ⟨ha.1, hb.1, ha.2, hb.2⟩, ite_eq_left ha, ite_eq_left hb,
              show star ((P0 a * f a : ℝ) : ℂ) = ((P0 a * f a : ℝ) : ℂ) from Complex.conj_ofReal _]
            have hre : (c * (↑(P0 a * f a) * T0 a p * star (T0 a b) * (T0 p b * ↑(P0 b * f b)))).re =
                (P0 a * f a * (P0 b * f b)) * (c * star (T0 a b) * T0 a p * T0 p b).re := by
              rw [show c * (↑(P0 a * f a) * T0 a p * star (T0 a b) * (T0 p b * ↑(P0 b * f b))) =
                ((P0 a * f a * (P0 b * f b) : ℝ) : ℂ) * (c * star (T0 a b) * T0 a p * T0 p b) by push_cast; ring, Complex.re_ofReal_mul]
            rw [hre]; ring
          · rw [ite_eq_right (fun h => hb ⟨h.2.1, h.2.2.2⟩), ite_eq_right hb]; simp
        · rw [ite_eq_right (fun h => ha ⟨h.1, h.2.2.1⟩), ite_eq_right ha]; simp
      rw [hcr_eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hcs : ‖Traces.cInner u ((Matrix.diagonal (fun i => T0 i p) * T0.map (starRingEnd ℂ)) *ᵥ v)‖ ≤
          Traces.vecNorm u * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm v) := by
        have h1 : ‖Traces.cInner u ((Matrix.diagonal (fun i => T0 i p) * T0.map (starRingEnd ℂ)) *ᵥ v)‖ ≤
            Traces.vecNorm u * Traces.vecNorm ((Matrix.diagonal (fun i => T0 i p) * T0.map (starRingEnd ℂ)) *ᵥ v) := by
          unfold Traces.cInner Traces.vecNorm Traces.vecNormSq
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          refine Real.le_sqrt_of_sq_le ?_
          have htri := pow_le_pow_left₀ (norm_nonneg _)
            (norm_sum_le Finset.univ (fun i => star (u i) * ((Matrix.diagonal (fun i => T0 i p) * T0.map (starRingEnd ℂ)) *ᵥ v) i)) 2
          have hl : ∑ i, ‖star (u i) * ((Matrix.diagonal (fun i => T0 i p) * T0.map (starRingEnd ℂ)) *ᵥ v) i‖ =
              ∑ i, ‖u i‖ * ‖((Matrix.diagonal (fun i => T0 i p) * T0.map (starRingEnd ℂ)) *ᵥ v) i‖ :=
            Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_star]
          rw [hl] at htri
          exact htri.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
        exact h1.trans (mul_le_mul_of_nonneg_left (hgram_p.2 v) (Traces.vecNorm_nonneg _))
      have hu_n : Traces.vecNorm u ≤ P_max * Traces.vecNorm (fun i => (f i : ℂ)) := by
        unfold Traces.vecNorm; rw [← Real.sqrt_sq hPmax_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_; dsimp only [u]; split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg (P0 a)) (by rw [abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1]; exact (tilePrestate_portP_bounds hpre a).2.2.2.1) 2) (sq_nonneg _)
        · rw [norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hv_n : Traces.vecNorm v ≤ (C_pre * Real.sqrt T.t * P_max) * Traces.vecNorm (fun i => (f i : ℂ)) := by
        unfold Traces.vecNorm; rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg hC_pos.le hsqt.le) hPmax_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_; dsimp only [v]; split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          have h1 : ‖T0 p b‖ ^ 2 ≤ (C_pre * Real.sqrt T.t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hT_pt p b) 2
          have h2 : |P0 b| ^ 2 ≤ P_max ^ 2 := pow_le_pow_left₀ (abs_nonneg (P0 b)) (by rw [abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1]; exact (tilePrestate_portP_bounds hpre b).2.2.2.1) 2
          calc ‖T0 p b‖ ^ 2 * (|P0 b| ^ 2 * |f b| ^ 2)
              = (‖T0 p b‖ ^ 2 * |P0 b| ^ 2) * |f b| ^ 2 := by ring
            _ ≤ ((C_pre * Real.sqrt T.t) ^ 2 * P_max ^ 2) * |f b| ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
            _ = (C_pre * Real.sqrt T.t * P_max) ^ 2 * |f b| ^ 2 := by ring
        · rw [norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hexp : T.t ^ Freedman.aPar * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) ≤ T.t ^ Freedman.sPar := by
        rw [← Real.rpow_add ht_pos]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.deltaPar Freedman.etaPar Freedman.sPar; norm_num)
      have hre : |(c * Traces.cInner u ((Matrix.diagonal (fun i => T0 i p) * T0.map (starRingEnd ℂ)) *ᵥ v)).re| ≤
          ‖c‖ * (Traces.vecNorm u * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm v)) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hcs (norm_nonneg c)
      have huv : Traces.vecNorm u * Traces.vecNorm v ≤ (C_pre * Real.sqrt T.t * P_max ^ 2) * Traces.vecNormSq (fun i => (f i : ℂ)) := by
        have hm := mul_le_mul hu_n hv_n (Traces.vecNorm_nonneg _) (mul_nonneg hPmax_pos.le (Traces.vecNorm_nonneg _))
        rw [← Traces.vecNorm_sq]; exact hm.trans_eq (by ring)
      have hprod : ‖c‖ * (Traces.vecNorm u * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm v)) ≤
          P_max ^ 2 * M_c * C_8 * C_pre * T.t ^ Freedman.sPar * Traces.vecNormSq (fun i => (f i : ℂ)) := by
        have h1 : ‖c‖ * (Traces.vecNorm u * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm v)) =
            (‖c‖ * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) * (Traces.vecNorm u * Traces.vecNorm v) := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left huv (mul_nonneg (norm_nonneg c) (mul_nonneg hC8.le (Real.rpow_nonneg ht_pos.le ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))))
        have h3 : (‖c‖ * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) * (C_pre * Real.sqrt T.t * P_max ^ 2) ≤
            P_max ^ 2 * M_c * C_8 * C_pre * T.t ^ Freedman.sPar := by
          have h3a := mul_le_mul_of_nonneg_right hc_sqt (mul_nonneg (mul_nonneg (mul_nonneg hC8.le (Real.rpow_nonneg ht_pos.le ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) hC_pos.le) (sq_nonneg P_max))
          have h3b := mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg P_max) (by linarith : 0 ≤ M_c)) hC8.le) hC_pos.le)
          linarith [show (‖c‖ * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) * (C_pre * Real.sqrt T.t * P_max ^ 2) =
            (‖c‖ * Real.sqrt T.t) * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * C_pre * P_max ^ 2) by ring,
            show M_c * T.t ^ Freedman.aPar * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * C_pre * P_max ^ 2) =
            P_max ^ 2 * M_c * C_8 * C_pre * (T.t ^ Freedman.aPar * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) by ring]
        exact h2.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (Traces.vecNormSq_nonneg _))
      have hcoeff2_nn : 0 ≤ 2 * P_max ^ 2 * M_c * C_8 * C_pre * T.t ^ Freedman.sPar :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg P_max)) (by linarith)) hC8.le) hC_pos.le) (Real.rpow_nonneg ht_pos.le _)
      have hco := mul_le_mul_of_nonneg_left ((tile_local_energy_coercive T).1 (fun i => (f i : ℂ))) hcoeff2_nn
      linarith [mul_le_mul_of_nonneg_left (hre.trans hprod) (by norm_num : (0 : ℝ) ≤ 2)]
    exact (abs_sub _ _).trans (by linarith)
  have hquad_op : ‖rieszLMat T w_quad‖ ≤ (8 * P_max ^ 2 * (M_c ^ 2 + 2) * C_pre ^ 2 * C_row) * T.t ^ Freedman.sPar := by
    have hcoeff : |‖c‖ ^ 2 - P0 p ^ 2 / D_xx| * T.t ≤ (M_c ^ 2 + 2) * T.t ^ Freedman.sPar := by
      have hc2 : ‖c‖ ^ 2 ≤ M_c ^ 2 * T.t ^ (2 * Freedman.aPar - 1) := by
        calc ‖c‖ ^ 2 ≤ (M_c * T.t ^ (Freedman.aPar - 1 / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc_bd 2
          _ = M_c ^ 2 * T.t ^ (2 * Freedman.aPar - 1) := by
              rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
      have h1 : |‖c‖ ^ 2 - P0 p ^ 2 / D_xx| ≤ M_c ^ 2 * T.t ^ (2 * Freedman.aPar - 1) + 2 :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
      have hmul : T.t ^ (2 * Freedman.aPar - 1) * T.t = T.t ^ (2 * Freedman.aPar) := by
        conv_lhs => rhs; rw [← Real.rpow_one T.t]
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have he1 : T.t ^ (2 * Freedman.aPar) ≤ T.t ^ Freedman.sPar :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.sPar; norm_num)
      have he2 : T.t ≤ T.t ^ Freedman.sPar := by
        conv_lhs => rw [← Real.rpow_one T.t]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.sPar; norm_num)
      have h2' : |‖c‖ ^ 2 - P0 p ^ 2 / D_xx| * T.t ≤ M_c ^ 2 * T.t ^ (2 * Freedman.aPar) + 2 * T.t :=
        h2.trans_eq (by rw [add_mul, mul_assoc, hmul])
      linarith [h2', he2, mul_le_mul_of_nonneg_left he1 (sq_nonneg M_c)]
    have hrow : ∀ a, ∑ b, |w_quad a b| ≤ (P_max ^ 2 * (M_c ^ 2 + 2) * C_pre ^ 2 * C_row) * T.t ^ Freedman.sPar := fun a => by
      calc ∑ b, |w_quad a b|
          ≤ ∑ b, P_max ^ 2 * (|‖c‖ ^ 2 - P0 p ^ 2 / D_xx| * (C_pre ^ 2 * T.t)) * F0 p b := Finset.sum_le_sum fun b _ => by
            dsimp only [w_quad]; split_ifs
            · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1,
                abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1,
                abs_of_nonneg (show 0 ≤ F0 a p from sq_nonneg _), abs_of_nonneg (show 0 ≤ F0 p b from sq_nonneg _)]
              have hPP : P0 a * P0 b ≤ P_max ^ 2 := by
                have h := mul_le_mul (tilePrestate_portP_bounds hpre a).2.2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1
                  (tilePrestate_portP_bounds hpre b).2.2.1 hPmax_pos.le
                rwa [← sq] at h
              calc P0 a * P0 b * (|‖c‖ ^ 2 - P0 p ^ 2 / D_xx| * F0 a p * F0 p b)
                  = (P0 a * P0 b) * (|‖c‖ ^ 2 - P0 p ^ 2 / D_xx| * F0 a p) * F0 p b := by ring
                _ ≤ P_max ^ 2 * (|‖c‖ ^ 2 - P0 p ^ 2 / D_xx| * (C_pre ^ 2 * T.t)) * F0 p b :=
                    mul_le_mul_of_nonneg_right (mul_le_mul hPP (mul_le_mul_of_nonneg_left (her.1 a p) (abs_nonneg _))
                      (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
            · rw [abs_zero]
              exact mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg (sq_nonneg _) ht_pos.le))) (sq_nonneg _)
        _ = P_max ^ 2 * (|‖c‖ ^ 2 - P0 p ^ 2 / D_xx| * T.t) * C_pre ^ 2 * ∑ b, F0 p b := by rw [← Finset.mul_sum]; ring
        _ ≤ P_max ^ 2 * ((M_c ^ 2 + 2) * T.t ^ Freedman.sPar) * C_pre ^ 2 * C_row :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)) (sq_nonneg _))
              (her.2.2.1 p) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (Real.rpow_nonneg ht_pos.le _))) (sq_nonneg _))
        _ = _ := by ring
    exact (rieszLMat_opNormLe_of_rowSum T w_quad hw_quad_sym
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (by norm_num))) (sq_nonneg _)) hCrow_pos.le) (Real.rpow_nonneg ht_pos.le _))
      hrow).trans_eq (by ring)
  rw [hw_split, rieszLMat_add]
  exact (norm_add_le _ _).trans (by linarith)

/-- Pointwise operator norm bound for the linear part `w_lin` of a non-aborted cascade `L` increment. -/
private lemma step_L_cascade_pt_lin {C_pre A_pass C_8 C_cross C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    {Z mk : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hmk_card : (mk.card : ℝ) ≤ C_B)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hVZ_iff : ∀ u : PortIdx T, u ∈ V_Z ↔ portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u)
    (hsurv_iff : ∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z))
    (hCsym : ∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    (hmk_T : ∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ mk,
      ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar))
    (hward_Z : ∀ z ∈ Z, ∀ u : PortIdx T,
      ‖∑ q ∈ Finset.univ \ V_Z, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st (rep z) q‖ ≤
        C_cross * (‖st.fullG (portSite T u) z‖ + ((V_Z.card : ℝ) + 1) * T.t))
    (hgram_Z : ∀ z ∈ Z, Traces.OpNormLe
      (Matrix.diagonal (fun i => tilePortT T st i (rep z)) * (tilePortT T st).map (starRingEnd ℂ))
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) :
    let T0 := tilePortT T st; let P0 := tilePortP T st
    let S_c : PortIdx T → PortIdx T → ℂ := fun a b =>
      ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b
    let isS : PortIdx T → Prop := fun a => 0 < tilePortMass2 T preNext a ∧ a ∉ V_Z
    let w_lin : PortIdx T → PortIdx T → ℝ := fun a b =>
      if isS a ∧ isS b then P0 a * P0 b * (-2 * (star (T0 a b) * S_c a b).re) else 0
    let P_max := P.C_r / P.c_A; let C_G := (C_pre + P.C_r) / P.c_A
    ‖rieszLMat T w_lin‖ ≤
      (16 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) +
        8 * P_max ^ 2 * C_B ^ 2 * C_casc * C_8 * C_pre) * T.t ^ Freedman.sPar := by
  intro T0 P0 S_c isS w_lin P_max C_G
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCG_pos : 0 < C_G := div_pos (by linarith) P.hcA_pos
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hT_pt : ∀ a b, ‖T0 a b‖ ≤ C_pre * Real.sqrt T.t := fun a b => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 a b))]
    exact (Real.sqrt_le_sqrt (her.1 a b)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hG_bd := (tilePrestate_G_norm_le hpre ht1).1
  have hSsym : ∀ a b, S_c b a = S_c a b := fun a b => by
    dsimp only [S_c]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [hCsym z z', hTsym (rep z.1) a, hTsym b (rep z'.1)]; ring
  have hw_lin_sym : ∀ a b, w_lin b a = w_lin a b := fun a b => by
    dsimp only [w_lin]; by_cases hc : isS a ∧ isS b
    · rw [ite_eq_left ⟨hc.2, hc.1⟩, ite_eq_left hc, hTsym a b, hSsym a b]; ring
    · rw [ite_eq_right (fun h => hc ⟨h.2, h.1⟩), ite_eq_right hc]
  have hZ2 : (Z.card : ℝ) ^ 2 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
    calc (Z.card : ℝ) ^ 2 ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
  have hge1_u : (1 : ℝ) ≤ T.t ^ (-3 * Freedman.uPar) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
  have hVZ_t : ((V_Z.card : ℝ) + 1) * T.t ≤ 3 * C_B := by
    have h1 : (V_Z.card : ℝ) + 1 ≤ 3 * C_B * T.t ^ (-3 * Freedman.uPar) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
    have h3 : T.t ^ (-3 * Freedman.uPar) * T.t ≤ 1 := by
      conv_lhs => rhs; rw [← Real.rpow_one T.t]
      rw [← Real.rpow_add ht_pos]; exact Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.uPar; norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (by linarith : 0 ≤ C_B))]
  -- 1. `w_lin` operator norm bound via real quadratic-form split (diagonal Ward + cross weighted Gram)
  have hlin_op : ‖rieszLMat T w_lin‖ ≤ (16 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) +
      8 * P_max ^ 2 * C_B ^ 2 * C_casc * C_8 * C_pre) * T.t ^ Freedman.sPar := by
    have hB_nn : 0 ≤ (16 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) +
        8 * P_max ^ 2 * C_B ^ 2 * C_casc * C_8 * C_pre) * T.t ^ Freedman.sPar :=
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPmax_pos.le) (sq_nonneg _)) (by linarith)) hC_pos.le) hCcr.le) (by linarith))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (by linarith)) hC8.le) hC_pos.le)) (Real.rpow_nonneg ht_pos.le _)
    refine riesz_opNormLe_of_real_graphLaplacian_quadForm T w_lin (fun a b => (hw_lin_sym a b).symm) hB_nn fun f => ?_
    rw [graphLaplacian_quadForm_split w_lin hw_lin_sym f]
    have hdiag : |∑ a, f a ^ 2 * ∑ b, w_lin a b| ≤
        (16 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) * T.t ^ Freedman.sPar) *
        (Traces.cInner (fun i => (f i : ℂ)) (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ (fun i => (f i : ℂ)))).re := by
      have hrow_nn : 0 ≤ 4 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) * T.t ^ Freedman.sPar :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hPmax_pos.le) (sq_nonneg _)) (by linarith)) hC_pos.le) hCcr.le) (by linarith)) (Real.rpow_nonneg ht_pos.le _)
      have hrow : ∀ a, |∑ b, w_lin a b| ≤ 4 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) * T.t ^ Freedman.sPar := fun a => by
        by_cases ha : isS a
        · have ha_s := (hsurv_iff a).mp ha
          have ha_act : portSite T a ∈ st.curSt.activeSet := (Finset.mem_sdiff.mp ha_s.2).1
          have hsum_eq : ∑ b, w_lin a b = (-2 * P0 a) * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
              (C_port z z' * T0 a (rep z.1) * ∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b).re := by
            have hrhs : (-2 * P0 a) * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
                (C_port z z' * T0 a (rep z.1) * ∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b).re =
                ∑ b ∈ Finset.univ \ V_Z, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
                  (-2 * P0 a) * (C_port z z' * T0 a (rep z.1) * ((P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b)).re := by
              rw [Finset.mul_sum]
              have h1 : ∀ z : {z // z ∈ Z}, (-2 * P0 a) * ∑ z' : {z // z ∈ Z},
                  (C_port z z' * T0 a (rep z.1) * ∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b).re =
                  ∑ b ∈ Finset.univ \ V_Z, ∑ z' : {z // z ∈ Z},
                    (-2 * P0 a) * (C_port z z' * T0 a (rep z.1) * ((P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b)).re := fun z => by
                rw [Finset.mul_sum]
                calc ∑ z' : {z // z ∈ Z}, (-2 * P0 a) * (C_port z z' * T0 a (rep z.1) * ∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b).re
                    = ∑ z' : {z // z ∈ Z}, ∑ b ∈ Finset.univ \ V_Z, (-2 * P0 a) * (C_port z z' * T0 a (rep z.1) * ((P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b)).re :=
                      Finset.sum_congr rfl fun z' _ => by rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
                  _ = _ := Finset.sum_comm
              calc ∑ z : {z // z ∈ Z}, (-2 * P0 a) * ∑ z' : {z // z ∈ Z}, (C_port z z' * T0 a (rep z.1) * ∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b).re
                  = ∑ z : {z // z ∈ Z}, ∑ b ∈ Finset.univ \ V_Z, ∑ z' : {z // z ∈ Z}, (-2 * P0 a) * (C_port z z' * T0 a (rep z.1) * ((P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b)).re :=
                    Finset.sum_congr rfl fun z _ => h1 z
                _ = _ := Finset.sum_comm
            rw [hrhs, ← Finset.sum_subset (Finset.subset_univ (Finset.univ \ V_Z))]
            · refine Finset.sum_congr rfl fun b hb => ?_
              have hbV : b ∉ V_Z := (Finset.mem_sdiff.mp hb).2
              dsimp only [w_lin]; by_cases hb0 : 0 < tilePortMass2 T st b
              · have hbS : isS b := (hsurv_iff b).mpr ⟨hb0, Finset.mem_sdiff.mpr ⟨(tilePrestate_portP_bounds hpre b).2.2.2.2 hb0 |>.2,
                  fun hZ => hbV ((hVZ_iff b).mpr ⟨hZ, hb0⟩)⟩⟩
                rw [ite_eq_left ⟨ha, hbS⟩]; dsimp only [S_c]
                rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z' _ => ?_
                have hre : (C_port z z' * T0 a (rep z.1) * ((P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b)).re =
                    P0 b * (star (T0 a b) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)).re := by
                  rw [show C_port z z' * T0 a (rep z.1) * ((P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b) =
                    (P0 b : ℂ) * (star (T0 a b) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)) by ring, Complex.re_ofReal_mul]
                rw [hre]; ring
              · have hbS : ¬ isS b := fun h => hb0 ((hsurv_iff b).mp h).1
                rw [ite_eq_right (fun h => hbS h.2)]
                have hb_eq : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1
                dsimp only [T0]; simp only [tilePortT_eq_zero_of_mass_zero (Or.inr hb_eq), mul_zero, Complex.zero_re, Finset.sum_const_zero]
            · intro b _ hb; have hbV : b ∈ V_Z := by simpa using hb
              dsimp only [w_lin]; rw [ite_eq_right (fun h => h.2.2 hbV)]
          have hw_le : ∀ z' : {z // z ∈ Z}, ‖∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b‖ ≤ C_cross * (C_G + 3 * C_B) := fun z' => by
            have hz'_act : z'.1 ∈ st.curSt.activeSet := by
              have h1 := ((hVZ_iff (rep z'.1)).mp (hrep_VZ z'.1 z'.2).2).2
              simpa [(hrep_VZ z'.1 z'.2).1] using (tilePrestate_portP_bounds hpre (rep z'.1)).2.2.2.2 h1 |>.2
            exact (hward_Z z'.1 z'.2 a).trans (mul_le_mul_of_nonneg_left (by linarith [hG_bd _ ha_act _ hz'_act]) hCcr.le)
          have hterm : ∀ z z' : {z // z ∈ Z},
              |(C_port z z' * T0 a (rep z.1) * ∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b).re| ≤
              (if z.1 ∈ mk ∧ z'.1 ∈ mk then C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar)
                else C_casc * C_pre * Real.sqrt T.t) * (C_cross * (C_G + 3 * C_B)) := fun z z' => by
            refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_mul]
            refine mul_le_mul ?_ (hw_le z') (norm_nonneg _) (by split_ifs <;> exact mul_nonneg (mul_nonneg (by linarith) hC_pos.le) (by first | exact Real.rpow_nonneg ht_pos.le _ | exact hsqt.le))
            by_cases hmk : z.1 ∈ mk ∧ z'.1 ∈ mk
            · rw [ite_eq_left hmk]
              have h1' : ‖C_port z z'‖ ≤ C_casc / Real.sqrt T.t :=
                (hC_any z z').trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlam1 hsqt.le) (by linarith)).trans_eq (by ring))
              have h2 := hmk_T a ha_s.2 z.1 hmk.1
              calc ‖C_port z z'‖ * ‖T0 a (rep z.1)‖
                  ≤ (C_casc / Real.sqrt T.t) * (C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) :=
                    mul_le_mul h1' h2 (norm_nonneg _) (div_nonneg (by linarith) hsqt.le)
                _ = C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) := by field_simp [hsqt.ne']
            · rw [ite_eq_right hmk]
              have hor : z.1 ∉ mk ∨ z'.1 ∉ mk := by tauto
              exact (mul_le_mul (hC_unm z z' hor) (hT_pt a (rep z.1)) (norm_nonneg _) (by linarith)).trans_eq (by ring)
          have hsum_bd : ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
              |(C_port z z' * T0 a (rep z.1) * ∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b).re| ≤
              2 * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) * T.t ^ Freedman.sPar := by
            have hle1 : ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
                (if z.1 ∈ mk ∧ z'.1 ∈ mk then C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) else C_casc * C_pre * Real.sqrt T.t) ≤
                2 * C_B ^ 2 * C_casc * C_pre * T.t ^ Freedman.sPar := by
              have hsplit_if : ∀ z z' : {z // z ∈ Z},
                  (if z.1 ∈ mk ∧ z'.1 ∈ mk then C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) else C_casc * C_pre * Real.sqrt T.t) ≤
                  (if z.1 ∈ mk ∧ z'.1 ∈ mk then C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) else 0) + C_casc * C_pre * Real.sqrt T.t := fun z z' => by
                split_ifs <;> linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ C_casc) hC_pos.le) hsqt.le,
                  mul_nonneg (mul_nonneg (by linarith : 0 ≤ C_casc) hC_pos.le) (Real.rpow_nonneg ht_pos.le (Freedman.betaPar * Freedman.uPar))]
              refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => hsplit_if z z').trans ?_
              simp_rw [Finset.sum_add_distrib]
              have hmk_sum : ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
                  (if z.1 ∈ mk ∧ z'.1 ∈ mk then C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) else 0) ≤
                  C_B ^ 2 * C_casc * C_pre * T.t ^ Freedman.sPar := by
                have hcard_mk : (Finset.univ.filter fun p : {z // z ∈ Z} × {z // z ∈ Z} => p.1.1 ∈ mk ∧ p.2.1 ∈ mk).card ≤ mk.card * mk.card := by
                  have hsub : (Finset.univ.filter fun p : {z // z ∈ Z} × {z // z ∈ Z} => p.1.1 ∈ mk ∧ p.2.1 ∈ mk).image (fun p => (p.1.1, p.2.1)) ⊆ mk ×ˢ mk := by
                    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
                    exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
                  have hinj : Function.Injective (fun p : {z // z ∈ Z} × {z // z ∈ Z} => (p.1.1, p.2.1)) := fun a b h =>
                    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
                  rw [← Finset.card_image_of_injective _ hinj]; exact (Finset.card_le_card hsub).trans_eq (Finset.card_product mk mk)
                have hfl : ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
                    (if z.1 ∈ mk ∧ z'.1 ∈ mk then C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) else 0) =
                    ((Finset.univ.filter fun p : {z // z ∈ Z} × {z // z ∈ Z} => p.1.1 ∈ mk ∧ p.2.1 ∈ mk).card : ℝ) *
                      (C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar)) := by
                  rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
                rw [hfl]
                have hc2 : ((Finset.univ.filter fun p : {z // z ∈ Z} × {z // z ∈ Z} => p.1.1 ∈ mk ∧ p.2.1 ∈ mk).card : ℝ) ≤ C_B ^ 2 := by
                  have h1 : ((Finset.univ.filter fun p : {z // z ∈ Z} × {z // z ∈ Z} => p.1.1 ∈ mk ∧ p.2.1 ∈ mk).card : ℝ) ≤ (mk.card : ℝ) ^ 2 := by
                    rw [sq]; exact_mod_cast hcard_mk
                  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hmk_card 2)
                have hbu : T.t ^ (Freedman.betaPar * Freedman.uPar) ≤ T.t ^ Freedman.sPar :=
                  Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)
                exact (mul_le_mul hc2 (mul_le_mul_of_nonneg_left hbu (mul_nonneg (by linarith) hC_pos.le))
                  (mul_nonneg (mul_nonneg (by linarith) hC_pos.le) (Real.rpow_nonneg ht_pos.le _)) (sq_nonneg _)).trans_eq (by ring)
              have hunm_sum : ∑ _z : {z // z ∈ Z}, ∑ _z' : {z // z ∈ Z}, C_casc * C_pre * Real.sqrt T.t ≤
                  C_B ^ 2 * C_casc * C_pre * T.t ^ Freedman.sPar := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
                have heq : (Z.card : ℝ) * ((Z.card : ℝ) * (C_casc * C_pre * Real.sqrt T.t)) =
                    (Z.card : ℝ) ^ 2 * (C_casc * C_pre * Real.sqrt T.t) := by ring
                rw [heq]
                have h1 := mul_le_mul_of_nonneg_right hZ2 (mul_nonneg (mul_nonneg (by linarith : 0 ≤ C_casc) hC_pos.le) hsqt.le)
                have h2 : T.t ^ (-6 * Freedman.uPar) * Real.sqrt T.t ≤ T.t ^ Freedman.sPar := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]
                  exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.uPar Freedman.sPar; norm_num)
                have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (sq_nonneg C_B) (by linarith : 0 ≤ C_casc)) hC_pos.le)
                linarith [show C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * (C_casc * C_pre * Real.sqrt T.t) =
                  C_B ^ 2 * C_casc * C_pre * (T.t ^ (-6 * Freedman.uPar) * Real.sqrt T.t) by ring]
              linarith
            calc _ ≤ (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
                    (if z.1 ∈ mk ∧ z'.1 ∈ mk then C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) else C_casc * C_pre * Real.sqrt T.t)) *
                  (C_cross * (C_G + 3 * C_B)) := by
                  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun z _ => ?_; rw [Finset.sum_mul]
                  exact Finset.sum_le_sum fun z' _ => hterm z z'
              _ ≤ (2 * C_B ^ 2 * C_casc * C_pre * T.t ^ Freedman.sPar) * (C_cross * (C_G + 3 * C_B)) :=
                  mul_le_mul_of_nonneg_right hle1 (mul_nonneg hCcr.le (by linarith))
              _ = _ := by ring
          rw [hsum_eq, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1]
          have htri : |∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
                (C_port z z' * T0 a (rep z.1) * ∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b).re| ≤
              ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
                |(C_port z z' * T0 a (rep z.1) * ∑ b ∈ Finset.univ \ V_Z, (P0 b : ℂ) * star (T0 a b) * T0 (rep z'.1) b).re| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (tilePrestate_portP_bounds hpre a).2.2.2.1 (by norm_num : (0 : ℝ) ≤ 2))
            (htri.trans hsum_bd) (abs_nonneg _) (mul_nonneg (by norm_num) hPmax_pos.le)).trans_eq (by ring)
        · have h0 : ∑ b, w_lin a b = 0 := Finset.sum_eq_zero fun b _ => by dsimp only [w_lin]; exact ite_eq_right fun h => ha h.1
          rw [h0, abs_zero]; exact hrow_nn
      have hfn : ∑ a : PortIdx T, f a ^ 2 = Traces.vecNormSq (fun i => (f i : ℂ)) := by
        unfold Traces.vecNormSq; exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc |∑ a, f a ^ 2 * ∑ b, w_lin a b|
          ≤ ∑ a, f a ^ 2 * |∑ b, w_lin a b| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)])
        _ ≤ ∑ a, f a ^ 2 * (4 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) * T.t ^ Freedman.sPar) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (sq_nonneg _)
        _ = (4 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) * T.t ^ Freedman.sPar) * Traces.vecNormSq (fun i => (f i : ℂ)) := by
            rw [← Finset.sum_mul, hfn]; ring
        _ ≤ _ := by
            have hm := mul_le_mul_of_nonneg_left ((tile_local_energy_coercive T).1 (fun i => (f i : ℂ))) hrow_nn
            exact hm.trans_eq (by ring)
    have hcross : |∑ a, ∑ b, w_lin a b * f a * f b| ≤
        (8 * P_max ^ 2 * C_B ^ 2 * C_casc * C_8 * C_pre * T.t ^ Freedman.sPar) *
        (Traces.cInner (fun i => (f i : ℂ)) (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ (fun i => (f i : ℂ)))).re := by
      let u : PortIdx T → ℂ := fun a => if isS a then ((P0 a * f a : ℝ) : ℂ) else 0
      let v : {z // z ∈ Z} → PortIdx T → ℂ := fun z' b => if isS b then T0 (rep z'.1) b * ((P0 b * f b : ℝ) : ℂ) else 0
      have hcr_eq : ∑ a, ∑ b, w_lin a b * f a * f b =
          -2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
            (C_port z z' * Traces.cInner u ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z')).re := by
        have h1 : ∀ z z' : {z // z ∈ Z},
            (C_port z z' * Traces.cInner u ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z')).re =
            ∑ a, ∑ b, if isS a ∧ isS b then P0 a * P0 b * (star (T0 a b) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)).re * f a * f b else 0 := fun z z' => by
          have hi : Traces.cInner u ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z') =
              ∑ a, ∑ b, star (u a) * T0 a (rep z.1) * star (T0 a b) * v z' b := by
            unfold Traces.cInner
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Matrix.map_apply, starRingEnd_apply]; ring
          rw [hi, Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun b _ => ?_; dsimp only [u, v]
          by_cases ha : isS a <;> by_cases hb : isS b
          · simp only [ha, hb, and_self, ↓reduceIte]
            rw [show star ((P0 a * f a : ℝ) : ℂ) = ((P0 a * f a : ℝ) : ℂ) from Complex.conj_ofReal _]
            have hre : (C_port z z' * (↑(P0 a * f a) * T0 a (rep z.1) * star (T0 a b) * (T0 (rep z'.1) b * ↑(P0 b * f b)))).re =
                (P0 a * f a * (P0 b * f b)) * (star (T0 a b) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)).re := by
              rw [show C_port z z' * (↑(P0 a * f a) * T0 a (rep z.1) * star (T0 a b) * (T0 (rep z'.1) b * ↑(P0 b * f b))) =
                ((P0 a * f a * (P0 b * f b) : ℝ) : ℂ) * (star (T0 a b) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)) by push_cast; ring,
                Complex.re_ofReal_mul]
            rw [hre]; ring
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
        simp_rw [h1]
        have hsw : ∀ g : {z // z ∈ Z} → {z // z ∈ Z} → PortIdx T → PortIdx T → ℝ,
            (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ a : PortIdx T, ∑ b : PortIdx T, g z z' a b) =
            ∑ a : PortIdx T, ∑ b : PortIdx T, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, g z z' a b := fun g => by
          calc ∑ z, ∑ z', ∑ a, ∑ b, g z z' a b
              = ∑ z, ∑ a, ∑ z', ∑ b, g z z' a b := Finset.sum_congr rfl fun z _ => Finset.sum_comm
            _ = ∑ a, ∑ z, ∑ z', ∑ b, g z z' a b := Finset.sum_comm
            _ = ∑ a, ∑ z, ∑ b, ∑ z', g z z' a b := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ z, ∑ z', g z z' a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [hsw (fun z z' a b => if isS a ∧ isS b then P0 a * P0 b * (star (T0 a b) * (C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)).re * f a * f b else 0),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [w_lin, S_c]; by_cases hc : isS a ∧ isS b
        · simp only [ite_eq_left hc, Finset.mul_sum, Complex.re_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · simp only [ite_eq_right hc, Finset.sum_const_zero, mul_zero, zero_mul]
      have hu_n : Traces.vecNorm u ≤ P_max * Traces.vecNorm (fun i => (f i : ℂ)) := by
        unfold Traces.vecNorm; rw [← Real.sqrt_sq hPmax_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_; dsimp only [u]; split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg (P0 a)) (by rw [abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1]; exact (tilePrestate_portP_bounds hpre a).2.2.2.1) 2) (sq_nonneg _)
        · rw [norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hv_n : ∀ z' : {z // z ∈ Z}, Traces.vecNorm (v z') ≤ (C_pre * Real.sqrt T.t * P_max) * Traces.vecNorm (fun i => (f i : ℂ)) := fun z' => by
        unfold Traces.vecNorm; rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg hC_pos.le hsqt.le) hPmax_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_; dsimp only [v]; split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          have h1 : ‖T0 (rep z'.1) b‖ ^ 2 ≤ (C_pre * Real.sqrt T.t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hT_pt (rep z'.1) b) 2
          have h2 : |P0 b| ^ 2 ≤ P_max ^ 2 := pow_le_pow_left₀ (abs_nonneg (P0 b)) (by rw [abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1]; exact (tilePrestate_portP_bounds hpre b).2.2.2.1) 2
          calc ‖T0 (rep z'.1) b‖ ^ 2 * (|P0 b| ^ 2 * |f b| ^ 2)
              = (‖T0 (rep z'.1) b‖ ^ 2 * |P0 b| ^ 2) * |f b| ^ 2 := by ring
            _ ≤ ((C_pre * Real.sqrt T.t) ^ 2 * P_max ^ 2) * |f b| ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
            _ = (C_pre * Real.sqrt T.t * P_max) ^ 2 * |f b| ^ 2 := by ring
        · rw [norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hterm : ∀ z z' : {z // z ∈ Z},
          |(C_port z z' * Traces.cInner u ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z')).re| ≤
          P_max ^ 2 * C_casc * C_8 * C_pre * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNormSq (fun i => (f i : ℂ)) := fun z z' => by
        refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul]
        have hcs : ‖Traces.cInner u ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z')‖ ≤
            Traces.vecNorm u * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm (v z')) := by
          have h1 : ‖Traces.cInner u ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z')‖ ≤
              Traces.vecNorm u * Traces.vecNorm ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z') := by
            unfold Traces.cInner Traces.vecNorm Traces.vecNormSq
            rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            refine Real.le_sqrt_of_sq_le ?_
            have htri := pow_le_pow_left₀ (norm_nonneg _)
              (norm_sum_le Finset.univ (fun i => star (u i) * ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z') i)) 2
            have hl : ∑ i, ‖star (u i) * ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z') i‖ =
                ∑ i, ‖u i‖ * ‖((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z') i‖ :=
              Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_star]
            rw [hl] at htri; exact htri.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
          exact h1.trans (mul_le_mul_of_nonneg_left ((hgram_Z z.1 z.2).2 (v z')) (Traces.vecNorm_nonneg _))
        have hC_le : ‖C_port z z'‖ ≤ C_casc / Real.sqrt T.t :=
          (hC_any z z').trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlam1 hsqt.le) (by linarith)).trans_eq (by ring))
        have huv : Traces.vecNorm u * Traces.vecNorm (v z') ≤ (C_pre * Real.sqrt T.t * P_max ^ 2) * Traces.vecNormSq (fun i => (f i : ℂ)) := by
          have hm := mul_le_mul hu_n (hv_n z') (Traces.vecNorm_nonneg _) (mul_nonneg hPmax_pos.le (Traces.vecNorm_nonneg _))
          rw [← Traces.vecNorm_sq]; exact hm.trans_eq (by ring)
        calc ‖C_port z z'‖ * ‖Traces.cInner u ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z')‖
            ≤ (C_casc / Real.sqrt T.t) * (Traces.vecNorm u * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm (v z'))) :=
              mul_le_mul hC_le hcs (norm_nonneg _) (div_nonneg (by linarith) hsqt.le)
          _ = ((C_casc / Real.sqrt T.t) * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) * (Traces.vecNorm u * Traces.vecNorm (v z')) := by ring
          _ ≤ ((C_casc / Real.sqrt T.t) * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) * ((C_pre * Real.sqrt T.t * P_max ^ 2) * Traces.vecNormSq (fun i => (f i : ℂ))) :=
              mul_le_mul_of_nonneg_left huv (mul_nonneg (div_nonneg (by linarith) hsqt.le) (mul_nonneg hC8.le (Real.rpow_nonneg ht_pos.le _)))
          _ = _ := by field_simp [hsqt.ne']
      rw [hcr_eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hsum_le : |∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_port z z' * Traces.cInner u ((Matrix.diagonal (fun i => T0 i (rep z.1)) * T0.map (starRingEnd ℂ)) *ᵥ v z')).re| ≤
          (Z.card : ℝ) ^ 2 * (P_max ^ 2 * C_casc * C_8 * C_pre * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNormSq (fun i => (f i : ℂ))) := by
        refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hterm _ _))).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      have hexp : T.t ^ (-6 * Freedman.uPar) * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) ≤ T.t ^ Freedman.sPar := by
        rw [← Real.rpow_add ht_pos]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.etaPar Freedman.uPar Freedman.sPar; norm_num)
      have htot_nn : 0 ≤ P_max ^ 2 * C_casc * C_8 * C_pre * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNormSq (fun i => (f i : ℂ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hC8.le) hC_pos.le) (Real.rpow_nonneg ht_pos.le _)) (Traces.vecNormSq_nonneg _)
      have h1 := hsum_le.trans (mul_le_mul_of_nonneg_right hZ2 htot_nn)
      have h2 := mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg C_B) (sq_nonneg P_max)) (by linarith : 0 ≤ C_casc)) hC8.le) hC_pos.le)
      have h3 := mul_le_mul_of_nonneg_right h2 (Traces.vecNormSq_nonneg (fun i => (f i : ℂ)))
      have hcoeff_c_nn : 0 ≤ 2 * P_max ^ 2 * C_B ^ 2 * C_casc * C_8 * C_pre * T.t ^ Freedman.sPar :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg P_max)) (sq_nonneg C_B)) (by linarith : 0 ≤ C_casc)) hC8.le) hC_pos.le) (Real.rpow_nonneg ht_pos.le _)
      have h4 := mul_le_mul_of_nonneg_left ((tile_local_energy_coercive T).1 (fun i => (f i : ℂ))) hcoeff_c_nn
      have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * (P_max ^ 2 * C_casc * C_8 * C_pre * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNormSq (fun i => (f i : ℂ))) =
        C_B ^ 2 * P_max ^ 2 * C_casc * C_8 * C_pre * (T.t ^ (-6 * Freedman.uPar) * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) * Traces.vecNormSq (fun i => (f i : ℂ)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  exact hlin_op

/-- Pointwise operator norm bound for `w_quad` and `w_sch` of a non-aborted cascade `L` increment. -/
private lemma step_L_cascade_pt_quad_sch {C_pre A_pass C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    {Z mk : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hmk_card : (mk.card : ℝ) ≤ C_B)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hsurv_iff : ∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z))
    (hP_eq : ∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u)
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (hCsym : ∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    (hmk_T : ∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ mk,
      ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar))
    (hD_inv :
      let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2) :
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let w0 : PortIdx T → PortIdx T → ℝ := fun a b => P0 a * P0 b * F0 a b
    let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
    let S_c : PortIdx T → PortIdx T → ℂ := fun a b =>
      ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b
    let isS : PortIdx T → Prop := fun a => 0 < tilePortMass2 T preNext a ∧ a ∉ V_Z
    let w_quad : PortIdx T → PortIdx T → ℝ := fun a b => if isS a ∧ isS b then P0 a * P0 b * ‖S_c a b‖ ^ 2 else 0
    let w_sch : PortIdx T → PortIdx T → ℝ := fun a b =>
      if isS a ∧ isS b then -∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b else 0
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    ‖rieszLMat T w_quad‖ ≤ (32 * P_max ^ 2 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row) * T.t ^ Freedman.sPar ∧
    ‖rieszLMat T w_sch‖ ≤ (128 * C_B ^ 2 * P_max ^ 4 * C_pre ^ 2 * C_row / P_min ^ 2) * T.t ^ Freedman.sPar := by
  intro T0 F0 P0 w0 MD S_c isS w_quad w_sch P_max P_min C_row
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hSsym : ∀ a b, S_c b a = S_c a b := fun a b => by
    dsimp only [S_c]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [hCsym z z', hTsym (rep z.1) a, hTsym b (rep z'.1)]; ring
  have hloc := localLIncrement_cascade_wDiff_eq hpre.hGsym hCsym hP_eq hT_eq hD_inv.1
  let w_lin : PortIdx T → PortIdx T → ℝ := fun a b =>
    if isS a ∧ isS b then P0 a * P0 b * (-2 * (star (T0 a b) * S_c a b).re) else 0
  have hw_lin_sym : ∀ a b, w_lin b a = w_lin a b := fun a b => by
    dsimp only [w_lin]; by_cases hc : isS a ∧ isS b
    · rw [ite_eq_left ⟨hc.2, hc.1⟩, ite_eq_left hc, hTsym a b, hSsym a b]; ring
    · rw [ite_eq_right (fun h => hc ⟨h.2, h.1⟩), ite_eq_right hc]
  have hw_quad_sym : ∀ a b, w_quad b a = w_quad a b := fun a b => by
    dsimp only [w_quad]; by_cases hc : isS a ∧ isS b
    · rw [ite_eq_left ⟨hc.2, hc.1⟩, ite_eq_left hc, hSsym a b]; ring
    · rw [ite_eq_right (fun h => hc ⟨h.2, h.1⟩), ite_eq_right hc]
  have hw_sch_sym : ∀ a b, w_sch b a = w_sch a b := fun a b => by
    have h1 := hloc.2 a b
    have h2 := hw_lin_sym a b; have h3 := hw_quad_sym a b
    dsimp only [w_lin, w_quad, w_sch, isS] at h1 h2 h3 ⊢
    change (if 0 < tilePortMass2 T preNext b ∧ 0 < tilePortMass2 T preNext a ∧ b ∉ V_Z ∧ a ∉ V_Z then
        P0 b * P0 a * (-2 * (star (T0 b a) * S_c b a).re + ‖S_c b a‖ ^ 2) -
        ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 b u.1 * MD⁻¹ u v * w0 v.1 a else 0) =
      (if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z then
        P0 a * P0 b * (-2 * (star (T0 a b) * S_c a b).re + ‖S_c a b‖ ^ 2) -
        ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b else 0) at h1
    by_cases hc : (0 < tilePortMass2 T preNext a ∧ a ∉ V_Z) ∧ (0 < tilePortMass2 T preNext b ∧ b ∉ V_Z)
    · have hca : 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z := ⟨hc.1.1, hc.2.1, hc.1.2, hc.2.2⟩
      have hcb : 0 < tilePortMass2 T preNext b ∧ 0 < tilePortMass2 T preNext a ∧ b ∉ V_Z ∧ a ∉ V_Z := ⟨hc.2.1, hc.1.1, hc.2.2, hc.1.2⟩
      have hc' : (0 < tilePortMass2 T preNext b ∧ b ∉ V_Z) ∧ (0 < tilePortMass2 T preNext a ∧ a ∉ V_Z) := ⟨hc.2, hc.1⟩
      rw [ite_eq_left hcb, ite_eq_left hca] at h1
      rw [ite_eq_left hc', ite_eq_left hc] at h2 h3 ⊢
      linarith
    · rw [ite_eq_right (fun h => hc ⟨h.2, h.1⟩), ite_eq_right hc]
  have hZ2 : (Z.card : ℝ) ^ 2 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
    calc (Z.card : ℝ) ^ 2 ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
  have hVZ2 : (V_Z.card : ℝ) ^ 2 ≤ 4 * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
    calc (V_Z.card : ℝ) ^ 2 ≤ (2 * C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVZ_card 2
      _ = _ := by rw [mul_pow, mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; norm_num; push_cast; ring
  -- 2. `w_quad` operator norm bound via marked/unmarked split and row sum
  have hquad_op : ‖rieszLMat T w_quad‖ ≤ (32 * P_max ^ 2 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row) * T.t ^ Freedman.sPar := by
    have hcs_fin : ∀ {ι : Type} (I : Finset ι) (g : ι → ℂ), ‖∑ p ∈ I, g p‖ ^ 2 ≤ (I.card : ℝ) * ∑ p ∈ I, ‖g p‖ ^ 2 := fun I g => by
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I g) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun p => ‖g p‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      exact htri.trans hcs
    have hrow : ∀ a, ∑ b, |w_quad a b| ≤ (4 * P_max ^ 2 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row) * T.t ^ Freedman.sPar := fun a => by
      by_cases ha : isS a
      · have ha_s := (hsurv_iff a).mp ha
        let I_mk := Finset.univ.filter fun p : {z // z ∈ Z} × {z // z ∈ Z} => p.1.1 ∈ mk ∧ p.2.1 ∈ mk
        let I_unm := Finset.univ.filter fun p : {z // z ∈ Z} × {z // z ∈ Z} => ¬(p.1.1 ∈ mk ∧ p.2.1 ∈ mk)
        have hImk_card : (I_mk.card : ℝ) ≤ C_B ^ 2 := by
          have hsub : I_mk.image (fun p => (p.1.1, p.2.1)) ⊆ mk ×ˢ mk := fun q hq => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
          have hinj : Function.Injective (fun p : {z // z ∈ Z} × {z // z ∈ Z} => (p.1.1, p.2.1)) := fun x y h =>
            Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
          have hc : I_mk.card ≤ mk.card * mk.card := by rw [← Finset.card_image_of_injective _ hinj]; exact (Finset.card_le_card hsub).trans_eq (Finset.card_product mk mk)
          have hcr : (I_mk.card : ℝ) ≤ (mk.card : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hc
          exact hcr.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hmk_card 2)
        have hIunm_card : (I_unm.card : ℝ) ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
          have hc : I_unm.card ≤ Z.card * Z.card := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_prod])
          have hcr : (I_unm.card : ℝ) ≤ (Z.card : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hc
          exact hcr.trans hZ2
        have hS_sq : ∀ b, ‖S_c a b‖ ^ 2 ≤
            2 * (I_mk.card : ℝ) * ∑ p ∈ I_mk, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 +
            2 * (I_unm.card : ℝ) * ∑ p ∈ I_unm, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 := fun b => by
          have hsp : S_c a b = (∑ p ∈ I_mk, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b) +
              (∑ p ∈ I_unm, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b) := by
            dsimp only [S_c]; rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : {z // z ∈ Z} × {z // z ∈ Z} => p.1.1 ∈ mk ∧ p.2.1 ∈ mk)]
          rw [hsp]
          have htri := pow_le_pow_left₀ (norm_nonneg _)
            (norm_add_le (∑ p ∈ I_mk, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b)
              (∑ p ∈ I_unm, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b)) 2
          have h2ab : (‖∑ p ∈ I_mk, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ +
              ‖∑ p ∈ I_unm, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖) ^ 2 ≤
              2 * ‖∑ p ∈ I_mk, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 +
              2 * ‖∑ p ∈ I_unm, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 := by
            nlinarith [sq_nonneg (‖∑ p ∈ I_mk, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ -
              ‖∑ p ∈ I_unm, C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖)]
          have hc1 := mul_le_mul_of_nonneg_left (hcs_fin I_mk (fun p => C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b)) (by norm_num : (0 : ℝ) ≤ 2)
          have hc2 := mul_le_mul_of_nonneg_left (hcs_fin I_unm (fun p => C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b)) (by norm_num : (0 : ℝ) ≤ 2)
          rw [← mul_assoc] at hc1 hc2; linarith
        have hmk_b : ∑ p ∈ I_mk, ∑ b, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 ≤
            C_B ^ 2 * C_casc ^ 2 * C_pre ^ 2 * C_row * T.t ^ (2 * Freedman.betaPar * Freedman.uPar) := by
          have hpt : ∀ p ∈ I_mk, ∑ b, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 ≤
              C_casc ^ 2 * C_pre ^ 2 * C_row * T.t ^ (2 * Freedman.betaPar * Freedman.uPar) := fun p hp => by
            have hpm := (Finset.mem_filter.mp hp).2
            have hC_le : ‖C_port p.1 p.2‖ ≤ C_casc / Real.sqrt T.t :=
              (hC_any p.1 p.2).trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlam1 hsqt.le) (by linarith)).trans_eq (by ring))
            have hCT : ‖C_port p.1 p.2‖ * ‖T0 a (rep p.1.1)‖ ≤ C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
              calc _ ≤ (C_casc / Real.sqrt T.t) * (C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) :=
                    mul_le_mul hC_le (hmk_T a ha_s.2 p.1.1 hpm.1) (norm_nonneg _) (div_nonneg (by linarith) hsqt.le)
                _ = _ := by field_simp [hsqt.ne']
            have hCT2 : (‖C_port p.1 p.2‖ * ‖T0 a (rep p.1.1)‖) ^ 2 ≤ C_casc ^ 2 * C_pre ^ 2 * T.t ^ (2 * Freedman.betaPar * Freedman.uPar) := by
              calc _ ≤ (C_casc * C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar)) ^ 2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hCT 2
                _ = _ := by rw [mul_pow, mul_pow, ← Real.rpow_natCast (T.t ^ _) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
            have hrew : ∑ b, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 =
                (‖C_port p.1 p.2‖ * ‖T0 a (rep p.1.1)‖) ^ 2 * ∑ b, F0 (rep p.2.1) b := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [norm_mul, norm_mul, mul_pow]; rfl
            rw [hrew]
            exact (mul_le_mul hCT2 (her.2.2.1 (rep p.2.1)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))).trans_eq (by ring)
          calc _ ≤ (I_mk.card : ℝ) * (C_casc ^ 2 * C_pre ^ 2 * C_row * T.t ^ (2 * Freedman.betaPar * Freedman.uPar)) :=
                (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
            _ ≤ C_B ^ 2 * (C_casc ^ 2 * C_pre ^ 2 * C_row * T.t ^ (2 * Freedman.betaPar * Freedman.uPar)) :=
                mul_le_mul_of_nonneg_right hImk_card (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hCrow_pos.le) (Real.rpow_nonneg ht_pos.le _))
            _ = _ := by ring
        have hunm_b : ∑ p ∈ I_unm, ∑ b, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 ≤
            C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * (C_casc ^ 2 * C_pre ^ 2 * T.t * C_row) := by
          have hpt : ∀ p ∈ I_unm, ∑ b, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 ≤
              C_casc ^ 2 * C_pre ^ 2 * T.t * C_row := fun p hp => by
            have hor : p.1.1 ∉ mk ∨ p.2.1 ∉ mk := by have := (Finset.mem_filter.mp hp).2; tauto
            have hrew : ∑ b, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 =
                ‖C_port p.1 p.2‖ ^ 2 * F0 a (rep p.1.1) * ∑ b, F0 (rep p.2.1) b := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [norm_mul, norm_mul, mul_pow, mul_pow]; rfl
            rw [hrew]
            exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC_unm p.1 p.2 hor) 2) (her.1 a (rep p.1.1)) (sq_nonneg _) (sq_nonneg _))
              (her.2.2.1 (rep p.2.1)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ht_pos.le)) |>.trans_eq (by ring)
          calc _ ≤ (I_unm.card : ℝ) * (C_casc ^ 2 * C_pre ^ 2 * T.t * C_row) :=
                (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
            _ ≤ _ := mul_le_mul_of_nonneg_right hIunm_card (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ht_pos.le) hCrow_pos.le)
        have htot_S : ∑ b, ‖S_c a b‖ ^ 2 ≤ 4 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row * T.t ^ Freedman.sPar := by
          have h1 : ∑ b, ‖S_c a b‖ ^ 2 ≤
              2 * (I_mk.card : ℝ) * ∑ p ∈ I_mk, ∑ b, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 +
              2 * (I_unm.card : ℝ) * ∑ p ∈ I_unm, ∑ b, ‖C_port p.1 p.2 * T0 a (rep p.1.1) * T0 (rep p.2.1) b‖ ^ 2 := by
            refine (Finset.sum_le_sum fun b _ => hS_sq b).trans_eq ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
          have he1 : T.t ^ (2 * Freedman.betaPar * Freedman.uPar) ≤ T.t ^ Freedman.sPar :=
            Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)
          have he2 : T.t ^ (-6 * Freedman.uPar) * T.t ^ (-6 * Freedman.uPar) * T.t ≤ T.t ^ Freedman.sPar := by
            conv_lhs => rhs; rw [← Real.rpow_one T.t]
            rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
            exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.uPar Freedman.sPar; norm_num)
          have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hImk_card (by norm_num : (0 : ℝ) ≤ 2)) hmk_b
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
          have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hIunm_card (by norm_num : (0 : ℝ) ≤ 2)) hunm_b
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht_pos.le _)))
          have hm1' := mul_le_mul_of_nonneg_left he1 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg (by linarith : 0 ≤ C_B) 4)) (sq_nonneg C_casc)) (sq_nonneg C_pre)) hCrow_pos.le)
          have hm2' := mul_le_mul_of_nonneg_left he2 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg (by linarith : 0 ≤ C_B) 4)) (sq_nonneg C_casc)) (sq_nonneg C_pre)) hCrow_pos.le)
          linarith [show 2 * C_B ^ 2 * (C_B ^ 2 * C_casc ^ 2 * C_pre ^ 2 * C_row * T.t ^ (2 * Freedman.betaPar * Freedman.uPar)) =
            2 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row * T.t ^ (2 * Freedman.betaPar * Freedman.uPar) by ring,
            show 2 * (C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * (C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * (C_casc ^ 2 * C_pre ^ 2 * T.t * C_row)) =
            2 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row * (T.t ^ (-6 * Freedman.uPar) * T.t ^ (-6 * Freedman.uPar) * T.t) by ring]
        calc ∑ b, |w_quad a b| ≤ ∑ b, P_max ^ 2 * ‖S_c a b‖ ^ 2 := Finset.sum_le_sum fun b _ => by
              dsimp only [w_quad]; split_ifs
              · rw [abs_mul, abs_mul, abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1,
                  abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1, abs_of_nonneg (sq_nonneg _)]
                have hPP := mul_le_mul (tilePrestate_portP_bounds hpre a).2.2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1
                  (tilePrestate_portP_bounds hpre b).2.2.1 hPmax_pos.le
                rw [← sq] at hPP; exact mul_le_mul_of_nonneg_right hPP (sq_nonneg _)
              · rw [abs_zero]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
          _ = P_max ^ 2 * ∑ b, ‖S_c a b‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ _ := (mul_le_mul_of_nonneg_left htot_S (sq_nonneg _)).trans_eq (by ring)
      · have h0 : ∑ b, |w_quad a b| = 0 := Finset.sum_eq_zero fun b _ => by dsimp only [w_quad]; rw [ite_eq_right (fun h => ha h.1), abs_zero]
        rw [h0]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith) 4)) (sq_nonneg _)) (sq_nonneg _)) hCrow_pos.le) (Real.rpow_nonneg ht_pos.le _)
    exact (rieszLMat_opNormLe_of_rowSum T w_quad hw_quad_sym
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith) 4)) (sq_nonneg _)) (sq_nonneg _)) hCrow_pos.le) (Real.rpow_nonneg ht_pos.le _))
      hrow).trans_eq (by ring)
  -- 3. `w_sch` operator norm bound via `|MD⁻¹| ≤ 4 / P_min^2` and row sum
  have hsch_op : ‖rieszLMat T w_sch‖ ≤ (128 * C_B ^ 2 * P_max ^ 4 * C_pre ^ 2 * C_row / P_min ^ 2) * T.t ^ Freedman.sPar := by
    have hrow : ∀ a, ∑ b, |w_sch a b| ≤ (16 * C_B ^ 2 * P_max ^ 4 * C_pre ^ 2 * C_row / P_min ^ 2) * T.t ^ Freedman.sPar := fun a => by
      have hent : ∀ b, |w_sch a b| ≤ ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z},
          (P_max ^ 2 * (C_pre ^ 2 * T.t)) * (4 / P_min ^ 2) * (P_max ^ 2 * F0 v.1 b) := fun b => by
        dsimp only [w_sch]; split_ifs
        · rw [abs_neg]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_))
          dsimp only [w0]; rw [abs_mul, abs_mul]
          have hw1 : |P0 a * P0 u.1 * F0 a u.1| ≤ P_max ^ 2 * (C_pre ^ 2 * T.t) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (tilePrestate_portP_bounds hpre a).2.2.1,
              abs_of_nonneg (tilePrestate_portP_bounds hpre u.1).2.2.1, abs_of_nonneg (sq_nonneg _)]
            have hPP := mul_le_mul (tilePrestate_portP_bounds hpre a).2.2.2.1 (tilePrestate_portP_bounds hpre u.1).2.2.2.1
              (tilePrestate_portP_bounds hpre u.1).2.2.1 hPmax_pos.le
            rw [← sq] at hPP; exact mul_le_mul hPP (her.1 a u.1) (sq_nonneg _) (sq_nonneg _)
          have hw2 : |P0 v.1 * P0 b * F0 v.1 b| ≤ P_max ^ 2 * F0 v.1 b := by
            rw [abs_mul, abs_mul, abs_of_nonneg (tilePrestate_portP_bounds hpre v.1).2.2.1,
              abs_of_nonneg (tilePrestate_portP_bounds hpre b).2.2.1, abs_of_nonneg (sq_nonneg _)]
            have hPP := mul_le_mul (tilePrestate_portP_bounds hpre v.1).2.2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1
              (tilePrestate_portP_bounds hpre b).2.2.1 hPmax_pos.le
            rw [← sq] at hPP; exact mul_le_mul_of_nonneg_right hPP (sq_nonneg _)
          exact mul_le_mul (mul_le_mul hw1 (hD_inv.2 u v) (abs_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ht_pos.le)))
            hw2 (abs_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ht_pos.le)) (div_nonneg (by norm_num) (sq_nonneg _)))
        · rw [abs_zero]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ht_pos.le)) (div_nonneg (by norm_num) (sq_nonneg _))) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have he : T.t ^ (-6 * Freedman.uPar) * T.t ≤ T.t ^ Freedman.sPar := by
        conv_lhs => rhs; rw [← Real.rpow_one T.t]
        rw [← Real.rpow_add ht_pos]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.uPar Freedman.sPar; norm_num)
      calc ∑ b, |w_sch a b|
          ≤ ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, (P_max ^ 2 * (C_pre ^ 2 * T.t)) * (4 / P_min ^ 2) * (P_max ^ 2 * ∑ b, F0 v.1 b) := by
            refine (Finset.sum_le_sum fun b _ => hent b).trans_eq ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => by simp_rw [← Finset.mul_sum]
        _ ≤ (V_Z.card : ℝ) ^ 2 * ((P_max ^ 2 * (C_pre ^ 2 * T.t)) * (4 / P_min ^ 2) * (P_max ^ 2 * C_row)) := by
            refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (her.2.2.1 v.1) (sq_nonneg _))
                (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ht_pos.le)) (div_nonneg (by norm_num) (sq_nonneg _)))).trans_eq ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
        _ ≤ (4 * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * ((P_max ^ 2 * (C_pre ^ 2 * T.t)) * (4 / P_min ^ 2) * (P_max ^ 2 * C_row)) :=
            mul_le_mul_of_nonneg_right hVZ2 (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ht_pos.le)) (div_nonneg (by norm_num) (sq_nonneg _))) (mul_nonneg (sq_nonneg _) hCrow_pos.le))
        _ = (16 * C_B ^ 2 * P_max ^ 4 * C_pre ^ 2 * C_row / P_min ^ 2) * (T.t ^ (-6 * Freedman.uPar) * T.t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hPmax_pos.le 4)) (sq_nonneg _)) hCrow_pos.le) (sq_nonneg _))
    exact (rieszLMat_opNormLe_of_rowSum T w_sch hw_sch_sym
      (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hPmax_pos.le 4)) (sq_nonneg _)) hCrow_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))
      hrow).trans_eq (by ring)
  exact ⟨hquad_op, hsch_op⟩

/-- Pointwise operator norm bound for a non-aborted cascade `L` increment (`w_lin + w_quad + w_sch`). -/
private lemma step_L_cascade_pt {C_pre A_pass C_8 C_cross C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    {Z mk : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (_hmk_sub : mk ⊆ Z) (hmk_card : (mk.card : ℝ) ≤ C_B)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hVZ_iff : ∀ u : PortIdx T, u ∈ V_Z ↔ portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u)
    (hsurv_iff : ∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z))
    (hP_eq : ∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u)
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (hCsym : ∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    (hmk_T : ∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ mk,
      ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar))
    (hD_inv :
      let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)
    (hward_Z : ∀ z ∈ Z, ∀ u : PortIdx T,
      ‖∑ q ∈ Finset.univ \ V_Z, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st (rep z) q‖ ≤
        C_cross * (‖st.fullG (portSite T u) z‖ + ((V_Z.card : ℝ) + 1) * T.t))
    (hgram_Z : ∀ z ∈ Z, Traces.OpNormLe
      (Matrix.diagonal (fun i => tilePortT T st i (rep z)) * (tilePortT T st).map (starRingEnd ℂ))
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))) :
    let P_max := P.C_r / P.c_A
    let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_G := (C_pre + P.C_r) / P.c_A
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    ‖localLIncrement T st preNext V_Z‖ ≤
      (16 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) +
        8 * P_max ^ 2 * C_B ^ 2 * C_casc * C_8 * C_pre +
        32 * P_max ^ 2 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row +
        128 * C_B ^ 2 * P_max ^ 4 * C_pre ^ 2 * C_row / P_min ^ 2) * T.t ^ Freedman.sPar := by
  classical
  let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
  let w0 : PortIdx T → PortIdx T → ℝ := fun a b => P0 a * P0 b * F0 a b
  let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
  let S_c : PortIdx T → PortIdx T → ℂ := fun a b =>
    ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b
  let isS : PortIdx T → Prop := fun a => 0 < tilePortMass2 T preNext a ∧ a ∉ V_Z
  let w_lin : PortIdx T → PortIdx T → ℝ := fun a b => if isS a ∧ isS b then P0 a * P0 b * (-2 * (star (T0 a b) * S_c a b).re) else 0
  let w_quad : PortIdx T → PortIdx T → ℝ := fun a b => if isS a ∧ isS b then P0 a * P0 b * ‖S_c a b‖ ^ 2 else 0
  let w_sch : PortIdx T → PortIdx T → ℝ := fun a b =>
    if isS a ∧ isS b then -∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b else 0
  have hloc := localLIncrement_cascade_wDiff_eq hpre.hGsym hCsym hP_eq hT_eq hD_inv.1
  have hdecomp : localLIncrement T st preNext V_Z = rieszLMat T w_lin + rieszLMat T w_quad + rieszLMat T w_sch := by
    rw [hloc.1, ← rieszLMat_add, ← rieszLMat_add]; congr 1; ext a b
    dsimp only [w_lin, w_quad, w_sch, isS]
    change (if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z then
        P0 a * P0 b * (-2 * (star (T0 a b) * S_c a b).re + ‖S_c a b‖ ^ 2) -
        ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 b else 0) = _
    by_cases h : (0 < tilePortMass2 T preNext a ∧ a ∉ V_Z) ∧ (0 < tilePortMass2 T preNext b ∧ b ∉ V_Z)
    · have h' : 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z := ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩
      simp only [ite_eq_left h', ite_eq_left h]; ring
    · have h' : ¬(0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z) :=
        fun k => h ⟨⟨k.1, k.2.2.1⟩, ⟨k.2.1, k.2.2.2⟩⟩
      simp only [ite_eq_right h', ite_eq_right h]; ring
  have hlin := step_L_cascade_pt_lin hC_pre hC8 hCcr hCB hCc hpre ht1 hlam1 hmk_card hZ_card hVZ_card hrep_VZ hVZ_iff hsurv_iff hCsym hC_any hC_unm hmk_T hward_Z hgram_Z
  have hqs := step_L_cascade_pt_quad_sch hC_pre hCB hCc hpre ht1 hlam1 hmk_card hZ_card hVZ_card hsurv_iff hP_eq hT_eq hCsym hC_any hC_unm hmk_T hD_inv
  rw [hdecomp]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith [hlin, hqs.1, hqs.2])

/-- Pointwise Hermiticity `ΔLᴴ = ΔL` and operator norm bound `‖ΔL‖ ≤ (C_bL / 2) * t^s` across ALL branches. -/
lemma step_L_pt_herm_all {B_cap : ℕ} {C_pre A_pass C_8 C_cross C_cmax C_B0 C_casc0 C_B C_casc M_c : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_geB : (B_cap : ℝ) ≤ C_B)
    (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc) (hMc1 : 1 ≤ M_c) (hMc2 : 2 ≤ M_c) (hMc_ge : C_cmax ≤ M_c)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1)
    (ht_q0 : T.t ≤ (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar)))
    (hlam1 : H.lam ≤ 1)
    (hpre_all : ∀ k < T.numSlots, ∀ ω : TileOmega P H T,
      (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hward_all : ∀ {st : TileExecState P H T}, TilePrestateCond P H T A_pass C_pre st →
      ∀ p : PortIdx T, 0 < tilePortMass2 T st p →
        (∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) →
        ∀ (u : PortIdx T) (V_del : Finset (PortIdx T)),
          ‖∑ q ∈ Finset.univ \ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ ≤
            C_cross * (‖st.fullG (portSite T u) (portSite T p)‖ + ((V_del.card : ℝ) + 1) * T.t))
    (hgram_all : ∀ {st : TileExecState P H T}, TilePrestateCond P H T A_pass C_pre st →
      ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * (tilePortT T st).map (starRingEnd ℂ))
        (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (hcm_all : ∀ {st : TileExecState P H T}, TilePrestateCond P H T A_pass C_pre st →
      ∀ {x : Torus3D H.L}, x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → ∀ (hx_Q0 : x ∈ T.Q_0),
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let D_xx : ℝ := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
      (1 - K0 p_bit p_bit ≠ 0) ∧ D_xx ≠ 0 ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2 ∧
      (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) → ∀ ξ : Bool,
        1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖ ∧
        ‖(auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ C_cmax) ∧
      (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
        let c_id : Bool → ℂ := fun fl =>
          (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        (∀ fl : Bool,
          let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
          1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
          1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
        ‖c_id false‖ ≤ 2 ∧ (¬(T.isLate = true ∧ 1 ≤ s) → ∀ fl : Bool, ‖c_id fl‖ ≤ C_cmax * T.t ^ (Freedman.aPar - 1 / 2))))
    (hcp_all : ∀ {st : TileExecState P H T}, TilePrestateCond P H T A_pass C_pre st →
      T.isLate = true → 1 ≤ s → T.allAux = false →
      ∀ {x : Torus3D H.L} {ω' : TileOmega P H T},
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → (st.curSt.site x).kind = .coupled →
      x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
      let elig := st.curSt.activeSet \ st.curSt.pendingSet
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
      let Z := cs.queried
      let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      let siteNew : Torus3D H.L → SiteData := fun i =>
        if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
      let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
      (∀ z ∈ cs.marked, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i) →
      cs.aborted = false →
      ∀ (preNext : TileExecState P H T),
        preNext.curSt = { st.curSt with site := siteNew } →
        preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
        preNext.sqrtA = st.sqrtA →
        preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
        (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
      ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
        (cs.marked ⊆ Z ∧ cs.marked.card ≤ B_cap ∧ (Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        (∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
        ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
          (∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u) ∧
          (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
            tilePortT T preNext a b - tilePortT T st a b =
              -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
          preNext.fullGᵀ = preNext.fullG ∧ (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
        ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
          (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc0)) ∧
        ((∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ cs.marked,
            ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) ∧
          (let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
           let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
           let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
           MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)))
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T) :
    let P_max := P.C_r / P.c_A; let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let C_G := (C_pre + P.C_r) / P.c_A
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let B_single : ℝ := 8 * P_max * M_c * C_pre * C_cross * (C_G + 2) + 8 * P_max ^ 2 * M_c * C_8 * C_pre + 8 * P_max ^ 2 * (M_c ^ 2 + 2) * C_pre ^ 2 * C_row
    let B_casc : ℝ := 16 * P_max * C_B ^ 2 * C_casc * C_pre * C_cross * (C_G + 3 * C_B) + 8 * P_max ^ 2 * C_B ^ 2 * C_casc * C_8 * C_pre +
      32 * P_max ^ 2 * C_B ^ 4 * C_casc ^ 2 * C_pre ^ 2 * C_row + 128 * C_B ^ 2 * P_max ^ 4 * C_pre ^ 2 * C_row / P_min ^ 2
    let Δ := fun ω' => (runTilePrefix T st0 initSign A_pass (k + 1) ω').recL - (runTilePrefix T st0 initSign A_pass k ω').recL
    (Δ ω).IsHermitian ∧ ‖Δ ω‖ ≤ max B_single B_casc * T.t ^ Freedman.sPar := by
  intro P_max P_min C_G C_row B_single B_casc Δ
  have ht_pos := T.t_pos; have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hBs_nn : 0 ≤ B_single := by
    have hCG : 0 < C_G := div_pos (by linarith) P.hcA_pos
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPmax_pos.le) (by linarith)) hC_pos.le) hCcr.le) (by linarith))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)) hC8.le) hC_pos.le))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (by norm_num))) (sq_nonneg _)) hCrow_pos.le)
  have hmax_nn : 0 ≤ max B_single B_casc * T.t ^ Freedman.sPar := mul_nonneg (hBs_nn.trans (le_max_left _ _)) (Real.rpow_nonneg ht_pos.le _)
  have hge1_a : (1 : ℝ) ≤ T.t ^ (Freedman.aPar - 1 / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
  have hzero_ok : Δ ω = 0 → (Δ ω).IsHermitian ∧ ‖Δ ω‖ ≤ max B_single B_casc * T.t ^ Freedman.sPar := fun h0 => by
    rw [h0]; exact ⟨Matrix.isHermitian_zero, by simpa using hmax_nn⟩
  cases hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped
  · have hpre := hpre_all k hk ω hstop
    set st := runTilePrefix T st0 initSign A_pass k ω
    have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
    let idx := omegaLehmer T ω ⟨k, hk⟩
    let ξ := omegaAuxBit T ω ⟨k, hk⟩
    let u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 := fun c => ω c.1
    have hov : stepOverride T st0 initSign A_pass k hk ω idx ξ u = ω := by
      funext c; unfold stepOverride
      by_cases h1 : c = TileCoord.slot ⟨k, hk⟩
      · rw [dite_eq_left h1]; subst h1
        exact (lehmerDecodeEquiv ⟨k, hk⟩).symm_apply_apply _
      · rw [dite_eq_right h1]
        by_cases h2 : c ∈ stepRestCoords T st0 initSign A_pass k hk ω
        · exact dite_eq_left h2
        · exact dite_eq_right h2
    have hcase := (tile_step_increment_cases T st0 initSign A_pass k hk ω).2 hstop idx ξ u
    simp only [hov] at hcase
    obtain ⟨⟨hx_rem, hx_tile, hx_Q0⟩, hterm, haux_br, hcoup_br, hrev_br⟩ := hcase
    set x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hstop hk.le]; exact idx.isLt)
    by_cases hkt : (st.curSt.site x).kind = .terminal
    · exact hzero_ok (hterm hkt).2
    · have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
      have hcm := hcm_all hpre hx_rem hx_act hx_tile hx_Q0
      set p_bit := bitPortOf T x hx_Q0
      have hp_pos : 0 < tilePortMass2 T st p_bit := by
        unfold tilePortMass2
        rw [portSite_bitPortOf, portIsBit_bitPortOf, ite_eq_right (not_not.mpr hx_act), ite_eq_left hx_rem, ite_eq_left rfl]
        exact P.hw_pos
      have hbuf_p : ∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T p_bit) y : ℝ) := fun y hy => by
        rw [portSite_bitPortOf]; linarith [hpre.hQ0_buffer x hx_tile y hy, Real.rpow_nonneg ht_pos.le (-5 : ℝ)]
      have hsingle_ok : ∀ (c : ℂ) (D_xx : ℝ),
          Δ ω = rieszLMat T (singleSlotLWeight T st p_bit c D_xx) →
          ‖c‖ ≤ M_c * T.t ^ (Freedman.aPar - 1 / 2) → |tilePortP T st p_bit ^ 2 / D_xx| ≤ 2 →
          (Δ ω).IsHermitian ∧ ‖Δ ω‖ ≤ max B_single B_casc * T.t ^ Freedman.sPar := fun c D_xx hΔ hc_bd hD_bd => by
        rw [hΔ]
        refine ⟨rieszLMat_isHermitian T _ (singleSlotLWeight_symm hpre.hGsym p_bit c D_xx), ?_⟩
        exact (step_L_single_pt hC_pre hC8 hCcr hMc1 hpre ht1 p_bit hp_pos
          (hward_all hpre p_bit hp_pos hbuf_p) (hgram_all hpre p_bit) c D_xx hc_bd hD_bd).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _))
      by_cases hka : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
      · have hbr := haux_br hx_Q0 hkt hka
        have hcm_a := hcm.2.2.2.1 hka ξ
        have hL_eq : Δ ω = rieszLMat T (singleSlotLWeight T st p_bit
            ((auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))
            (∑ q ∈ Finset.univ.erase p_bit, tilePortP T st p_bit * tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p_bit q)) := by
          dsimp only [Δ]; rw [hbr.2]
          refine step_single_slot_L_riesz hpre hnd hx_rem hx_act hx_Q0 hcm.1 hcm.2.1 ?_
          exact Or.inl ⟨hka, ξ, rfl, hcm_a.1, rfl, rfl, rfl, rfl, rfl⟩
        exact hsingle_ok _ _ hL_eq
          ((hcm_a.2.trans hMc_ge).trans (le_mul_of_one_le_right (by linarith) hge1_a)) hcm.2.2.1
      · have hkc : (st.curSt.site x).kind = .coupled := by
          cases hk_x : (st.curSt.site x).kind with
          | terminal => exact absurd hk_x hkt
          | auxiliary => exact absurd (Or.inl hk_x) hka
          | coupled => rfl
        have ha_f : T.allAux = false := Bool.eq_false_iff.mpr fun h => hka (Or.inr h)
        have hcm_c := hcm.2.2.2.2 ⟨hkc, ha_f⟩
        by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
        · have hrb := hrev_br hkc ha_f hrev.1 hrev.2.1 hrev.2.2
          set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) x
          cases hab : cs.aborted
          · obtain ⟨preNext, h1, h2, h3, h4, h5, _, hLeq⟩ := hrb.2 hab
            have hdist := bfsCascade_marked_dist_survivor T st0 initSign A_pass k ω x hx_rem hkc _ hab
            obtain ⟨rep, C_port, ⟨hmk_s, hmk_c, hZc, hVZc⟩, hrepV, ⟨hsurv, hPeq, hTeq, hG's, hCsym⟩, ⟨hCany, hCunm⟩, ⟨hmkT, hDinv⟩⟩ :=
              hcp_all hpre hrev.1 hrev.2.1 ha_f hx_rem hx_act hkc hx_tile hx_Q0 hdist hab preNext h1 h2 h3 h4 h5
            have hbi := bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) x
            have hward_Z : ∀ z ∈ cs.queried, ∀ u : PortIdx T,
                ‖∑ q ∈ Finset.univ \ (Finset.univ.filter fun p : PortIdx T => portSite T p ∈ cs.queried ∧ 0 < tilePortMass2 T st p),
                  (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st (rep z) q‖ ≤
                  C_cross * (‖st.fullG (portSite T u) z‖ + (((Finset.univ.filter fun p : PortIdx T => portSite T p ∈ cs.queried ∧ 0 < tilePortMass2 T st p).card : ℝ) + 1) * T.t) := fun z hz u => by
              have hrz := hrepV z hz
              have hp_pos' : 0 < tilePortMass2 T st (rep z) := (Finset.mem_filter.mp hrz.2).2.2
              have hbuf_z : ∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T (rep z)) y : ℝ) := fun y hy => by
                rw [hrz.1]; exact tile_ball_Q0_half_buffer hpre hB_le ht1 ht_q0 hx_tile (hbi.2.1 z hz) y hy
              simpa [hrz.1] using hward_all hpre (rep z) hp_pos' hbuf_z u _
            have hLeq' : Δ ω = localLIncrement T st preNext (Finset.univ.filter fun p : PortIdx T => portSite T p ∈ cs.queried ∧ 0 < tilePortMass2 T st p) := hLeq
            rw [hLeq']
            refine ⟨localLIncrement_isHermitian hpre.hGsym hG's _ hDinv.1, ?_⟩
            refine (step_L_cascade_pt hC_pre hC8 hCcr hCB1 hCc1' hpre ht1 hlam1 hmk_s ((Nat.cast_le.mpr hmk_c).trans hCB_geB)
              (hZc.trans (mul_le_mul_of_nonneg_right hCB_ge0 (Real.rpow_nonneg ht_pos.le _)))
              (hVZc.trans (by nlinarith [Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar)]))
              hrepV (fun u => by simp) hsurv hPeq hTeq hCsym
              (fun z z' => (hCany z z').trans (mul_le_mul_of_nonneg_right hCc_ge0 (div_nonneg (lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hrev.1)).le (Real.sqrt_nonneg _))))
              (fun z z' hor => (hCunm z z' hor).trans hCc_ge0) hmkT hDinv hward_Z (fun z _ => hgram_all hpre (rep z))).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _))
          · exact hzero_ok (hrb.1 hab).2
        · have hbr := hcoup_br hx_Q0 hkc ha_f hrev
          set fl := omegaNextFlip T ω x
          have hL_eq : Δ ω = rieszLMat T (singleSlotLWeight T st p_bit
              ((((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
                (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))
              (∑ q ∈ Finset.univ.erase p_bit, tilePortP T st p_bit * tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p_bit q)) := by
            dsimp only [Δ]; rw [hbr.2]
            refine step_single_slot_L_riesz hpre hnd hx_rem hx_act hx_Q0 hcm.1 hcm.2.1 ?_
            exact Or.inr ⟨hkc, fl, rfl, (hcm_c.1 fl).1, (hcm_c.1 fl).2, rfl, rfl, rfl, rfl, rfl⟩
          have hc_bd : ‖(((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤
              M_c * T.t ^ (Freedman.aPar - 1 / 2) := by
            by_cases hnl : ¬(T.isLate = true ∧ 1 ≤ s)
            · exact (hcm_c.2.2 hnl fl).trans (mul_le_mul_of_nonneg_right hMc_ge (Real.rpow_nonneg ht_pos.le _))
            · push Not at hnl
              have hfl : fl = false := Bool.eq_false_iff.mpr fun ht => hrev ⟨hnl.1, hnl.2, ht⟩
              rw [hfl]; exact (hcm_c.2.1.trans hMc2).trans (le_mul_of_one_le_right (by linarith) hge1_a)
          exact hsingle_ok _ _ hL_eq hc_bd hcm.2.2.1
  · exact hzero_ok ((tile_step_increment_cases T st0 initSign A_pass k hk ω).1 hstop).2


end ChannelLAndCombinedBridge

end
end Anderson3D.OrdinaryTile
