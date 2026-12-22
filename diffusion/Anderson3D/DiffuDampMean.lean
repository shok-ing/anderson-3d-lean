import Anderson3D.DiffuDampRes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Anderson3D.DiffuDampDef
import Anderson3D.DiffuDetLim
import Anderson3D.DensPoint

/-!
# Removal of the damping: bounds in first mean

The energy integral of the local density at any scale is at most `π`. This gives, in first mean and in units of `T L³`:
* `cnt_mean`, `tail_mean`, `Rm_mean` : eigenvalues within `a T`, the tail beyond `a T`, the resolvent at height `T`;
* `out_left`, `out_right` : the part of that resolvent on sites without good directed paths;
* `sys` : the damped resolvent `Bn` satisfies `Damp.Sys`; `Bn_tight`, `Bn_left`, `Bn_right` : its approximate ranks.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

/-- Mass of the Cauchy kernel. -/
lemma cauchy_mass (lam : ℝ) {η : ℝ} (hη : 0 < η) : ∫⁻ E, ENNReal.ofReal (η / ((lam - E) ^ 2 + η ^ 2)) ≤ ENNReal.ofReal Real.pi := by
  set g : ℝ → ℝ := fun x => (1 + x ^ 2)⁻¹ with hg
  have e : (fun E => η / ((lam - E) ^ 2 + η ^ 2)) = fun E => η⁻¹ * g ((E - lam) / η) := by
    funext E; rw [hg]; field_simp; ring
  have h1 : Integrable fun E => g (E / η) := integrable_inv_one_add_sq.comp_div hη.ne'
  have h2 : Integrable fun E => η⁻¹ * g ((E - lam) / η) := (h1.comp_sub_right lam).const_mul _
  simp_rw [congrFun e]
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun E => by simp only [hg, Pi.zero_apply]; positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_const_mul, integral_sub_right_eq_self (fun E => g (E / η)) lam, Measure.integral_comp_div g η, hg, integral_univ_inv_one_add_sq,
    abs_of_pos hη, smul_eq_mul, inv_mul_cancel_left₀ hη.ne']

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v}

lemma hN (n : ℕ) (ω : R.Ω) : (R.Hn n ω).IsHermitian := Dens.torusHam_herm (R.L n) σ (R.sgn n ω)

lemma T0 (hB : R.Basic) (n : ℕ) : 0 < R.T n := hB.t_pos n _
lemma L0 (n : ℕ) : 0 < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
lemma TL0 (hB : R.Basic) (n : ℕ) : 0 < R.T n * (R.L n : ℝ) ^ 3 := mul_pos (T0 hB n) (L0 n)

lemma hsT_nn (hB : R.Basic) (n : ℕ) (X : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) : 0 ≤ R.hsT n X :=
  mul_nonneg (inv_nonneg.2 (TL0 hB n).le) (hsNormSq_nonneg X)

lemma rho_meas_E {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (η : ℝ) (x : n) :
    Measurable fun E : ℝ => Damp.rho hH η E x := by
  unfold Damp.rho
  exact Finset.measurable_sum _ fun k _ => by fun_prop

/-- The density as a function of the signs and the energy. -/
def rhoS (L : ℕ) [NeZero L] (σ η : ℝ) (x : Torus3D L) (p : (Torus3D L → Bool) × ℝ) : ℝ := Damp.rho (Dens.torusHam_herm L σ p.1) η p.2 x

omit R in
lemma rhoS_meas (L : ℕ) [NeZero L] (σ η : ℝ) (x : Torus3D L) : Measurable (rhoS L σ η x) := by
  refine measurable_from_prod_countable_right fun s => ?_
  exact rho_meas_E (Dens.torusHam_herm L σ s) η x

lemma rho_meas (hB : R.Basic) (n : ℕ) (η : ℝ) (x : Torus3D (R.L n)) : Measurable fun z : R.Ω × ℝ => Damp.rho (hN (R := R) n z.1) η z.2 x := by
  have h2 : Measurable fun z : R.Ω × ℝ => (R.sgn n z.1, z.2) := ((hB.sgn_meas n).comp measurable_fst).prodMk measurable_snd
  have h3 := (rhoS_meas (R.L n) σ η x).comp h2
  have e : (fun z : R.Ω × ℝ => Damp.rho (hN (R := R) n z.1) η z.2 x) = rhoS (R.L n) σ η x ∘ fun z : R.Ω × ℝ => (R.sgn n z.1, z.2) := by
    funext z
    rw [Function.comp_apply, rhoS]
    simp only [Hn]
  rw [e]; exact h3

/-- Integral of the density on a random set of sites not depending on the energy. -/
lemma rho_mean (hB : R.Basic) (n : ℕ) {η : ℝ} (hη : 0 < η) {S : R.Ω → Finset (Torus3D (R.L n))} (hS : ∀ x, MeasurableSet {ω | x ∈ S ω})
    {b : ℝ} (h : ∫⁻ ω, ENNReal.ofReal ((S ω).card / (R.L n : ℝ) ^ 3) ∂R.P ≤ ENNReal.ofReal b) :
    R.MeanLe n (fun ω E => ((R.L n : ℝ) ^ 3)⁻¹ * ∑ x ∈ S ω, Damp.rho (hN n ω) η E x) (Real.pi * b) := by
  have := hB.prob
  have hL := L0 (R := R) n
  have e : ∀ z : R.Ω × ℝ, ((R.L n : ℝ) ^ 3)⁻¹ * ∑ x ∈ S z.1, Damp.rho (hN n z.1) η z.2 x =
      ((R.L n : ℝ) ^ 3)⁻¹ * ∑ x, {z : R.Ω × ℝ | x ∈ S z.1}.indicator (fun z => Damp.rho (hN n z.1) η z.2 x) z := fun z => by
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ S z.1), Finset.filter_univ_mem]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => ¬x ∈ S z.1) fun x hx => indicator_of_notMem (by simpa using hx) _, add_zero]
    exact Finset.sum_congr rfl fun x hx => (indicator_of_mem (by exact hx) _).symm
  have hm : Measurable fun z : R.Ω × ℝ => ((R.L n : ℝ) ^ 3)⁻¹ * ∑ x ∈ S z.1, Damp.rho (hN n z.1) η z.2 x := by
    simp_rw [e]
    exact measurable_const.mul (Finset.measurable_sum _ fun x _ => (rho_meas hB n η x).indicator (measurable_fst (hS x)))
  refine ⟨_, hm, fun z => mul_nonneg (inv_nonneg.2 hL.le) (Finset.sum_nonneg fun x _ => Damp.rho_nonneg _ hη.le _ _), fun _ _ => le_rfl, ?_⟩
  rw [Q, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have h1 : ∀ ω, ∫⁻ E in Ioo u v, ENNReal.ofReal (((R.L n : ℝ) ^ 3)⁻¹ * ∑ x ∈ S ω, Damp.rho (hN n ω) η E x) ≤
      ENNReal.ofReal Real.pi * ENNReal.ofReal ((S ω).card / (R.L n : ℝ) ^ 3) := fun ω => by
    have h2 : ∀ x, ∫⁻ E in Ioo u v, ENNReal.ofReal (Damp.rho (hN n ω) η E x) ≤ ENNReal.ofReal Real.pi := fun x => by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      have e1 : ∀ E, ENNReal.ofReal (Damp.rho (hN n ω) η E x) = ∑ k, ENNReal.ofReal (‖Damp.Um (hN n ω) x k‖ ^ 2) *
          ENNReal.ofReal (η / (((hN n ω).eigenvalues k - E) ^ 2 + η ^ 2)) := fun E => by
        rw [Damp.rho, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
        exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (sq_nonneg _)
      simp_rw [e1]
      rw [lintegral_finsetSum _ fun k _ => by fun_prop]
      have e2 : ∑ k, ENNReal.ofReal (‖Damp.Um (hN n ω) x k‖ ^ 2) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
        have h := congrArg Complex.re (congrFun (congrFun (Damp.Um1 (hN n ω)) x) x)
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at h
        rw [← ENNReal.ofReal_one, ← h]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      calc _ ≤ ∑ k, ENNReal.ofReal (‖Damp.Um (hN n ω) x k‖ ^ 2) * ENNReal.ofReal Real.pi := Finset.sum_le_sum fun k _ => by
            rw [lintegral_const_mul _ (by fun_prop)]
            gcongr; exact cauchy_mass _ hη
        _ = _ := by rw [← Finset.sum_mul, e2, one_mul]
    have e3 : ∀ E, ENNReal.ofReal (((R.L n : ℝ) ^ 3)⁻¹ * ∑ x ∈ S ω, Damp.rho (hN n ω) η E x) =
        ENNReal.ofReal ((R.L n : ℝ) ^ 3)⁻¹ * ∑ x ∈ S ω, ENNReal.ofReal (Damp.rho (hN n ω) η E x) := fun E => by
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hL.le), ENNReal.ofReal_sum_of_nonneg fun x _ => Damp.rho_nonneg _ hη.le _ _]
    have hm2 : ∀ x, Measurable fun E => ENNReal.ofReal (Damp.rho (hN n ω) η E x) := fun x =>
      ((rho_meas hB n η x).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    simp_rw [e3]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => hm2 x), lintegral_finsetSum _ fun x _ => hm2 x]
    calc _ ≤ ENNReal.ofReal ((R.L n : ℝ) ^ 3)⁻¹ * ∑ _x ∈ S ω, ENNReal.ofReal Real.pi := by gcongr with x _; exact h2 x
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul Real.pi_pos.le]
        congr 1; ring
  refine (lintegral_mono h1).trans ?_
  have hc : Measurable fun ω => ENNReal.ofReal ((S ω).card / (R.L n : ℝ) ^ 3) := by
    have : (fun ω => ((S ω).card : ℝ)) = fun ω => ∑ x, {ω | x ∈ S ω}.indicator (fun _ => (1 : ℝ)) ω := by
      funext ω
      simp [indicator_apply]
    refine ((?_ : Measurable fun ω => ((S ω).card : ℝ)).div_const _).ennreal_ofReal
    rw [this]
    exact Finset.measurable_sum _ fun x _ => measurable_const.indicator (hS x)
  rw [lintegral_const_mul _ hc, ENNReal.ofReal_mul Real.pi_pos.le]
  gcongr

/-- The density on the whole torus. -/
lemma rho_univ (hB : R.Basic) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    R.MeanLe n (fun ω E => ((R.L n : ℝ) ^ 3)⁻¹ * ∑ x, Damp.rho (hN n ω) η E x) Real.pi := by
  have := hB.prob
  have hL := L0 (R := R) n
  have h := rho_mean hB n hη (S := fun _ => Finset.univ) (fun x => by simp) (b := 1) (by
    rw [Finset.card_univ, card_torus3D, lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    rw [div_self hL.ne'])
  rwa [mul_one] at h

lemma cnt_mean (hB : R.Basic) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    R.MeanLe n (fun ω E => (R.T n * (R.L n : ℝ) ^ 3)⁻¹ * (Damp.cnt (hN (R := R) n ω) (a * R.T n) E : ℝ)) (2 * a * Real.pi) := by
  have hT := T0 hB n
  have hL := L0 (R := R) n
  refine ((rho_univ hB n (η := a * R.T n) (by positivity)).smul (c := 2 * a) (by positivity)).mono (fun z _ => ?_) le_rfl
  refine (mul_le_mul_of_nonneg_left (Damp.cnt_le (hN n z.1) (a := a * R.T n) (by positivity) z.2) (inv_nonneg.2 (TL0 hB n).le)).trans (le_of_eq ?_)
  field_simp

lemma tail_mean (hB : R.Basic) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    R.MeanLe n (fun ω E => R.hsT n (Damp.fn (hN n ω) (Damp.ta (a * R.T n) E (R.T n)))) (2 / a * Real.pi) := by
  have hT := T0 hB n
  have hL := L0 (R := R) n
  refine ((rho_univ hB n (η := a * R.T n) (by positivity)).smul (c := 2 / a) (by positivity)).mono (fun z _ => ?_) le_rfl
  refine (mul_le_mul_of_nonneg_left (Damp.tail_hs (hN n z.1) (a := a * R.T n) (T := R.T n) (by positivity) z.2) (inv_nonneg.2 (TL0 hB n).le)).trans (le_of_eq ?_)
  field_simp

/-- Resolvent at height `T`. -/
def Rn (n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ := Damp.Rm (hN n ω) E (R.T n)

lemma projMat_univ {n : Type*} [Fintype n] [DecidableEq n] : projMat (Finset.univ : Finset n) = (1 : Matrix n n ℂ) := by simp [projMat]

lemma projMat_compl {n : Type*} [Fintype n] [DecidableEq n] (S : Finset n) : (1 : Matrix n n ℂ) - projMat S = projMat Sᶜ := by
  rw [projMat, projMat, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1; funext i
  by_cases h : i ∈ S <;> simp [h]

lemma Rm_mean (hB : R.Basic) (n : ℕ) : R.MeanLe n (fun ω E => R.hsT n (Rn n ω E)) Real.pi := by
  have hT := T0 hB n
  have hL := L0 (R := R) n
  refine (rho_univ hB n hT).mono (fun z _ => le_of_eq ?_) le_rfl
  have h := Damp.Rm_hs_left (hN n z.1) (R.T n) z.2 Finset.univ
  rw [projMat_univ, one_mul] at h
  rw [hsT, Rn, h]; field_simp

section Out

variable {C : ℝ} {pr : ℕ → ℝ}

private lemma out_aux (hB : R.Basic) (hE : R.Endpoint C pr) : R.Van fun r n ω E =>
    ((R.L n : ℝ) ^ 3)⁻¹ * ∑ x ∈ (torusGoodSet (R.L n) (R.fin n ω E).D r)ᶜ, Damp.rho (hN n ω) (R.T n) E x := fun ε hε => by
  have h1 : Tendsto (fun r => Real.pi * pr r) atTop (𝓝 0) := by have := hE.pr_lim.const_mul Real.pi; rwa [mul_zero] at this
  filter_upwards [h1.eventually (ge_mem_nhds hε)] with r hr
  filter_upwards [hE.U_small r] with n hn
  have hT := T0 hB n
  refine (rho_mean hB n hT (hB.U_meas n r) hn).mono (fun z hz => ?_) hr
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => Damp.rho_nonneg _ hT.le _ _) (inv_nonneg.2 (L0 n).le)
  by_contra h0
  exact Finset.mem_compl.1 hx (hE.paths n r z hz x h0)

/-- Rows without good paths. -/
theorem out_left (hB : R.Basic) (hE : R.Endpoint C pr) : R.Van fun r n ω E => R.hsT n ((1 - R.YJ r n ω E) * Rn n ω E) :=
  (out_aux hB hE).mono (Eventually.of_forall fun r => Eventually.of_forall fun n z _ => le_of_eq (by
    have hT := T0 hB n
    have hL := L0 (R := R) n
    rw [hsT, YJ, projMat_compl, Rn, Damp.Rm_hs_left]; field_simp))

/-- Columns without good paths. -/
theorem out_right (hB : R.Basic) (hE : R.Endpoint C pr) : R.Van fun r n ω E => R.hsT n (Rn n ω E * (1 - R.YJ r n ω E)) :=
  (out_aux hB hE).mono (Eventually.of_forall fun r => Eventually.of_forall fun n z _ => le_of_eq (by
    have hT := T0 hB n
    have hL := L0 (R := R) n
    rw [hsT, YJ, projMat_compl, Rn, Damp.Rm_hs_right]; field_simp))

end Out

/-! ### The damped resolvent -/

/-- `T (H - E - T W)⁻¹`. -/
def Bn (n : ℕ) (ω : R.Ω) (E : ℝ) : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ :=
  (R.T n : ℂ) • (R.Hn n ω - Matrix.diagonal fun x => (E : ℂ) + R.T n * R.W n ω E x)⁻¹

section Sys

variable {c C θ : ℝ} {e δ pr : ℕ → ℝ}

theorem sys (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) :
    Damp.Sys (hN n z.1) z.2 (R.T n) (R.fin n z.1 z.2).D (R.W n z.1 z.2) c C (Bn n z.1 z.2) ∧
      R.PD n z.1 z.2 * Bn n z.1 z.2 * R.PD n z.1 z.2 = (R.T n : ℂ) • R.gf n z.1 z.2 := by
  obtain ⟨G, hG, hg⟩ := hE.inverse n z hz
  set M := R.Hn n z.1 - Matrix.diagonal (fun x => (z.2 : ℂ) + R.T n * R.W n z.1 z.2 x) with hM
  have hG' : M * G = 1 := hG
  have hB : Bn n z.1 z.2 = (R.T n : ℂ) • G := by rw [Bn, ← hM, Matrix.inv_eq_right_inv hG']
  have hG2 : G * M = 1 := mul_eq_one_comm.1 hG'
  have eM : R.Hn n z.1 - (z.2 : ℂ) • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) = M + (R.T n : ℂ) • Matrix.diagonal (R.W n z.1 z.2) := by
    have : (Matrix.diagonal fun x => (z.2 : ℂ) + R.T n * R.W n z.1 z.2 x) = (z.2 : ℂ) • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) +
        (R.T n : ℂ) • Matrix.diagonal (R.W n z.1 z.2) := by
      rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_smul, Matrix.diagonal_add]; rfl
    rw [hM, this]; abel
  refine ⟨⟨T0 h.bs n, h.c0, h.C0.le, hE.W_supp n z hz, fun x hx => ?_, hE.W_le n z hz, ?_, ?_⟩, ?_⟩
  · rw [hE.W_im n z hz]; exact (h.rc.bounds n _ le_rfl z hz x hx).2.2.1
  · rw [hB, eM, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, hG', Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  · rw [hB, eM, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, hG2, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  · rw [hB, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    funext x y
    rw [PD, projMat, Matrix.mul_diagonal, Matrix.diagonal_mul, gf, hg x y]
    by_cases hx : x ∈ (R.fin n z.1 z.2).D <;> by_cases hy : y ∈ (R.fin n z.1 z.2).D <;> simp [hx, hy]

lemma rkT_nonneg (hB : R.Basic) (ε : ℝ) (n : ℕ) (X : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) : 0 ≤ R.rkT ε n X :=
  mul_nonneg (inv_nonneg.2 (TL0 hB n).le) (Nat.cast_nonneg _)

/-- From ranks to normalized ranks. -/
lemma rkT_le (hB : R.Basic) {n : ℕ} {ε ε₁ : ℝ} {X X₁ : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ} (h : Damp.rk ε X ≤ Damp.rk ε₁ X₁) :
    R.rkT ε n X ≤ R.rkT ε₁ n X₁ :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast h) (inv_nonneg.2 (TL0 hB n).le)

lemma rkT_le₂ (hB : R.Basic) {n : ℕ} {ε ε₁ ε₂ : ℝ} {X X₁ X₂ : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ}
    (h : Damp.rk ε X ≤ Damp.rk ε₁ X₁ + Damp.rk ε₂ X₂) : R.rkT ε n X ≤ R.rkT ε₁ n X₁ + R.rkT ε₂ n X₂ := by
  rw [rkT, rkT, rkT, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (inv_nonneg.2 (TL0 hB n).le)

lemma rkT_hs (hB : R.Basic) {n : ℕ} {ε : ℝ} (hε : 0 < ε) (X : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) : R.rkT ε n X ≤ (ε ^ 2)⁻¹ * R.hsT n X := by
  rw [rkT, hsT, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (TL0 hB n).le)
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact Damp.rk_hs hε X

/-- **(23)** in first mean. -/
theorem Bn_tight (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, R.MeanLe n (fun ω E => R.rkT K n (Bn n ω E)) η := by
  have hc := h.c0
  have hpi := Real.pi_pos
  set a := η / (2 * Real.pi) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨2 / a + C ^ 2 / (c * a ^ 2), by positivity, fun n => (cnt_mean h.bs n ha0).mono (fun z hz => ?_) (le_of_eq (by rw [ha]; field_simp))⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (sys h hE hz).1.rk_B ha0) (inv_nonneg.2 (TL0 h.bs n).le)

/-- **(24)**, left. -/
theorem Bn_left (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) {ε : ℝ} (hε : 0 < ε) :
    R.Van fun r n ω E => R.rkT ε n ((1 - R.YJ r n ω E) * Bn n ω E) := fun η hη => by
  have hC := h.C0
  obtain ⟨K, hK, h1⟩ := Bn_tight h hE (half_pos hη)
  set ε' := ε / (1 + (C + 1) * K) with he
  have he0 : 0 < ε' := by positivity
  filter_upwards [((out_left h.bs hE).smul (c := (ε' ^ 2)⁻¹) (by positivity)) (η / 2) (half_pos hη)] with r hr
  filter_upwards [hr] with n hn
  refine (hn.add (h1 n) (by positivity) (by positivity)).mono (fun z hz => ?_) (by linarith)
  have h2 := (sys h hE hz).1.rk_left (1 - R.YJ r n z.1 z.2) he0.le hK.le
  rw [show ε' * (1 + (C + 1) * K) = ε by rw [he]; field_simp] at h2
  exact (rkT_le₂ h.bs h2).trans (add_le_add (rkT_hs h.bs he0 _) le_rfl)

/-- **(24)**, right. -/
theorem Bn_right (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) {ε : ℝ} (hε : 0 < ε) :
    R.Van fun r n ω E => R.rkT ε n (Bn n ω E * (1 - R.YJ r n ω E)) := fun η hη => by
  have hC := h.C0
  obtain ⟨K, hK, h1⟩ := Bn_tight h hE (half_pos hη)
  set ε' := ε / (1 + K * (C + 1)) with he
  have he0 : 0 < ε' := by positivity
  filter_upwards [((out_right h.bs hE).smul (c := (ε' ^ 2)⁻¹) (by positivity)) (η / 2) (half_pos hη)] with r hr
  filter_upwards [hr] with n hn
  refine (hn.add (h1 n) (by positivity) (by positivity)).mono (fun z hz => ?_) (by linarith)
  have h2 := (sys h hE hz).1.rk_right (1 - R.YJ r n z.1 z.2) he0.le hK.le
  rw [show (1 + K * (C + 1)) * ε' = ε by rw [he]; field_simp] at h2
  exact (rkT_le₂ h.bs h2).trans (add_le_add (rkT_hs h.bs he0 _) le_rfl)

end Sys

end RunData

end

end Anderson3D.Diffu
