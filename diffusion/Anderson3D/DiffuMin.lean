import Anderson3D.DiffuFrozen

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: asymptotic minimum of the frozen functional

`Jf` is the functional `t⁻¹ ½ avg ∑_{u ∈ F} c_u(X) |v(· + u) - v|² + avg |ψ b(X) - p(X) v|²`, `Jmin` its asymptotic
minimum `E|b|² - |E[p b]|² / (E p² + k^T H k)`. `frozen_trial`: the explicit field `trial` reaches `Jmin` up to `ε`;
`frozen_lower`: no bounded field with gradient `O(√t)` does better.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

variable {Env : Type*} [TopologicalSpace Env] [CompactSpace Env] [T2Space Env] [SecondCountableTopology Env]
  [MeasurableSpace Env] [BorelSpace Env] [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env]
  {μ : Measure Env} [IsFiniteMeasure μ]
  {𝒰 : Ultrafilter ℕ} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {X : ∀ n, Torus3D (L n) → Env} {t : ℕ → ℝ}

section

variable (hX : EnvSeq μ 𝒰 L X)
include hX

lemma WLim.norm_le {y : ∀ n, Torus3D (L n) → ℂ} {a : Lp ℂ 2 μ} (h : WLim μ 𝒰 X y a) {K : ℝ} (hK : 0 ≤ K)
    (hy : ∀ᶠ n in 𝒰, avg (L n) (fun x => ‖y n x‖ ^ 2) ≤ K ^ 2) : ‖a‖ ≤ K := by
  obtain ⟨a', h1, h2⟩ := exists_wlim hX hK hy
  rw [h.unique h2]; exact h1

omit hX in
lemma WLim.rmul {y : ∀ n, Torus3D (L n) → ℂ} {a : Lp ℂ 2 μ} (h : WLim μ 𝒰 X y a) (w : C(Env, ℝ)) :
    WLim μ 𝒰 X (fun n x => (w (X n x) : ℂ) * y n x) (mulL μ w a) := fun G => by
  rw [mulL_adj, mulL_tL]
  refine (h (Diffu.rmul w G)).congr fun n => ?_
  congr 1; funext x
  simp only [Diffu.rmul, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal]; ring

end

/-- Asymptotic plane wave of rescaled frequency `k`. -/
structure Phase (𝒰 : Ultrafilter ℕ) (L : ℕ → ℕ) [∀ n, NeZero (L n)] (t : ℕ → ℝ) (k : Fin 3 → ℝ)
    (ψ : ∀ n, Torus3D (L n) → ℂ) (e : ℕ → Site3D → ℂ) : Prop where
  norm_one : ∀ n x, ‖ψ n x‖ = 1
  shift : ∀ n x u, ψ n (x + projTorus (L n) u) = e n u * ψ n x
  lim : ∀ u, Tendsto (fun n => (((√(t n))⁻¹ : ℝ) : ℂ) * (e n u - 1)) 𝒰 (𝓝 (Complex.I * dotp k u))

section

variable {k : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (L n) → ℂ} {e : ℕ → Site3D → ℂ}

lemma Phase.lim_one (hψ : Phase 𝒰 L t k ψ e) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) (u : Site3D) :
    Tendsto (fun n => e n u) 𝒰 (𝓝 1) := by
  have h1 : Tendsto (fun n => ((√(t n) : ℝ) : ℂ)) 𝒰 (𝓝 0) := by
    have := (Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp ht0
    simpa [Function.comp_def] using this
  have h2 := (h1.mul (hψ.lim u)).add_const 1
  rw [zero_mul, zero_add] at h2
  refine h2.congr fun n => ?_
  have : ((√(t n) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (ht n)).ne'
  push_cast
  field_simp; ring

variable (t) in
/-- The functional. -/
def Jf (L : ℕ) [NeZero L] (t : ℝ) (X : Torus3D L → Env) (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (p : C(Env, ℝ))
    (b : C(Env, ℂ)) (ψ v : Torus3D L → ℂ) : ℝ :=
  ∑ u ∈ F, avg L (fun x => ‖(wt c u (X x) : ℂ) * ((((√t)⁻¹ : ℝ) : ℂ) * (v (x + projTorus L u) - v x))‖ ^ 2) +
    avg L fun x => ‖ψ x * b (X x) - p (X x) * v x‖ ^ 2

/-- Optimal amplitude. -/
def amp (hμ : ErgodicLaw μ) (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (p : C(Env, ℝ)) (b : C(Env, ℂ))
    (k : Fin 3 → ℝ) : ℂ := (∫ x, (p x : ℂ) * b x ∂μ) / ((∫ x, p x ^ 2 ∂μ) + kap hμ F c k : ℝ)

/-- Asymptotic minimum. -/
def Jmin (hμ : ErgodicLaw μ) (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (p : C(Env, ℝ)) (b : C(Env, ℂ))
    (k : Fin 3 → ℝ) : ℝ :=
  ∫ x, ‖b x‖ ^ 2 ∂μ - ‖∫ x, (p x : ℂ) * b x ∂μ‖ ^ 2 / ((∫ x, p x ^ 2 ∂μ) + kap hμ F c k)

/-- Trial field `ψ c₀ (1 + i √t φ(X))`. -/
def trial (t : ℝ) {L : ℕ} (X : Torus3D L → Env) (ψ : Torus3D L → ℂ) (c₀ : ℂ) (φ : C(Env, ℂ)) (x : Torus3D L) : ℂ :=
  ψ x * (c₀ * (1 + Complex.I * (√t : ℝ) * φ (X x)))

lemma integ (G : C(Env, ℂ)) : Integrable G μ := G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integ' {f : Env → ℂ} (hf : Continuous f) : Integrable f μ := integ ⟨f, hf⟩

/-- Phase-free increment of the trial field, multiplied by the weight. -/
def trF (c : Site3D → C(Env, ℝ)) (φ : C(Env, ℂ)) (u : Site3D) (z e : ℂ) : C(Env, ℂ) :=
  z • rmul (wt c u) (ContinuousMap.const Env 1) + (Complex.I * e) • rmul (wt c u) (shC u φ) -
    Complex.I • rmul (wt c u) φ

variable (hX : EnvSeq μ 𝒰 L X) (hψ : Phase 𝒰 L t k ψ e) (F : Finset Site3D) (c : Site3D → C(Env, ℝ))

lemma trF_lim (φ : C(Env, ℂ)) (u : Site3D) : trF c φ u (Complex.I * dotp k u) 1 = Complex.I • rmul (wt c u) (qC k φ u) := by
  ext x
  simp only [trF, rmul, qC, ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, ContinuousMap.const_apply, smul_eq_mul]
  ring

include hX hψ

lemma trial_inc (ht : ∀ n, 0 < t n) (c₀ : ℂ) (φ : C(Env, ℂ)) (u : Site3D) (n : ℕ) (x : Torus3D (L n)) :
    conj (ψ n x) * ((wt c u (X n x) : ℂ) * ((((√(t n))⁻¹ : ℝ) : ℂ) * (trial (t n) (X n) (ψ n) c₀ φ (x + projTorus (L n) u) -
      trial (t n) (X n) (ψ n) c₀ φ x))) = c₀ * trF c φ u ((((√(t n))⁻¹ : ℝ) : ℂ) * (e n u - 1)) (e n u) (X n x) := by
  have h1 : conj (ψ n x) * ψ n x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ.norm_one]; simp
  have h2 : (((√(t n))⁻¹ : ℝ) : ℂ) * ((√(t n) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 (ht n)).ne', Complex.ofReal_one]
  simp only [trial, hψ.shift, hX.equivar, trF, rmul, shC, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply, smul_eq_mul]
  linear_combination ((wt c u (X n x) : ℂ) * (((√(t n))⁻¹ : ℝ) : ℂ) * (e n u * (c₀ * (1 + Complex.I * (√(t n) : ℝ) * φ (u +ᵥ X n x))) -
    c₀ * (1 + Complex.I * (√(t n) : ℝ) * φ (X n x)))) * h1 +
    c₀ * (wt c u (X n x) : ℂ) * Complex.I * (e n u * φ (u +ᵥ X n x) - φ (X n x)) * h2

/-- Pairing of a weakly convergent field with the trial increments. -/
lemma pair_trF (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) {z : ∀ n, Torus3D (L n) → ℂ} {Z : Lp ℂ 2 μ}
    (hz : WLim μ 𝒰 X z Z) (φ : C(Env, ℂ)) (u : Site3D) :
    Tendsto (fun n => cavg (L n) fun x => conj (z n x) * trF c φ u ((((√(t n))⁻¹ : ℝ) : ℂ) * (e n u - 1)) (e n u) (X n x))
      𝒰 (𝓝 (Complex.I * ⟪Z, tL μ (rmul (wt c u) (qC k φ u))⟫_ℂ)) := by
  have h1 := (((hψ.lim u).mul (hz (rmul (wt c u) (ContinuousMap.const Env 1)))).add
    (((hψ.lim_one ht ht0 u).const_mul Complex.I).mul (hz (rmul (wt c u) (shC u φ))))).sub
    ((hz (rmul (wt c u) φ)).const_mul Complex.I)
  have h2 : Complex.I * ⟪Z, tL μ (rmul (wt c u) (qC k φ u))⟫_ℂ = Complex.I * dotp k u * ⟪Z, tL μ (rmul (wt c u) (ContinuousMap.const Env 1))⟫_ℂ +
      Complex.I * 1 * ⟪Z, tL μ (rmul (wt c u) (shC u φ))⟫_ℂ - Complex.I * ⟪Z, tL μ (rmul (wt c u) φ)⟫_ℂ := by
    rw [← inner_smul_right, ← map_smul, ← trF_lim, trF]
    rw [map_sub, map_add, map_smul, map_smul, map_smul, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right]
  rw [h2]
  refine h1.congr fun n => ?_
  rw [← cavg_smul, ← cavg_smul, ← cavg_smul, ← cavg_add, ← cavg_sub]
  congr 1; funext x
  simp only [trF, ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

lemma wlim_trF (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) (φ : C(Env, ℂ)) (u : Site3D) :
    WLim μ 𝒰 X (fun n x => trF c φ u ((((√(t n))⁻¹ : ℝ) : ℂ) * (e n u - 1)) (e n u) (X n x))
      (tL μ (Complex.I • rmul (wt c u) (qC k φ u))) := by
  have h1 := (((wlim_env hX (rmul (wt c u) (ContinuousMap.const Env 1))).smul (hψ.lim u)).add
    ((wlim_env hX (rmul (wt c u) (shC u φ))).smul ((hψ.lim_one ht ht0 u).const_mul Complex.I))).sub
    ((wlim_env hX (rmul (wt c u) φ)).smul (tendsto_const_nhds (x := Complex.I)))
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_sub, mul_one] at h1
  have h2 := trF_lim (k := k) c φ u
  rw [trF, mul_one] at h2
  rw [h2] at h1
  exact h1

/-- Defect of the approximate corrector. -/
def defc (hμ : ErgodicLaw μ) (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (k : Fin 3 → ℝ) (φ : C(Env, ℂ)) : ESp μ F :=
  Kv μ F c k + gF hμ F c (tL μ φ) - rv hμ F c k

omit hX hψ in
lemma defc_mem (hμ : ErgodicLaw μ) (φ : C(Env, ℂ)) : defc hμ F c k φ ∈ GF hμ F c := by
  have h1 := Kv_sub_rv hμ F c k
  have h2 : gF hμ F c (tL μ φ) ∈ GF hμ F c := Submodule.le_topologicalClosure _ ⟨_, rfl⟩
  have : defc hμ F c k φ = (Kv μ F c k - rv hμ F c k) + gF hμ F c (tL μ φ) := by rw [defc]; abel
  rw [this]; exact (GF hμ F c).add_mem h1 h2

omit hX hψ in
lemma field_norm_sq (hμ : ErgodicLaw μ) (φ : C(Env, ℂ)) :
    ‖Kv μ F c k + gF hμ F c (tL μ φ)‖ ^ 2 = kap hμ F c k + ‖defc hμ F c k φ‖ ^ 2 := by
  have e : Kv μ F c k + gF hμ F c (tL μ φ) = defc hμ F c k φ + rv hμ F c k := by rw [defc]; abel
  have := norm_add_sq (𝕜 := ℂ) (defc hμ F c k φ) (rv hμ F c k)
  rw [rv_ortho hμ F c k (defc_mem F c hμ φ)] at this
  rw [e, this, kap]; simp; ring

omit hX hψ in
lemma field_norm_sum (hμ : ErgodicLaw μ) (φ : C(Env, ℂ)) :
    ‖Kv μ F c k + gF hμ F c (tL μ φ)‖ ^ 2 = ∑ u ∈ F, ‖tL μ (rmul (wt c u) (qC k φ u))‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [field_apply]

omit hX hψ in
lemma norm_conj_mul {a : ℂ} (h : ‖a‖ = 1) (z : ℂ) : ‖conj a * z‖ = ‖z‖ := by
  rw [norm_mul, RCLike.norm_conj, h, one_mul]

omit hX hψ in
lemma cavg_self {L : ℕ} [NeZero L] (f : Torus3D L → ℂ) : cavg L (fun x => conj (f x) * f x) = (avg L fun x => ‖f x‖ ^ 2 : ℝ) := by
  rw [← cavg_ofReal]; congr 1; funext x
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Limit of the gradient energy of the trial field. -/
lemma trF_energy (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) (φ : C(Env, ℂ)) (u : Site3D) :
    Tendsto (fun n => avg (L n) fun x => ‖trF c φ u ((((√(t n))⁻¹ : ℝ) : ℂ) * (e n u - 1)) (e n u) (X n x)‖ ^ 2) 𝒰
      (𝓝 (‖tL μ (rmul (wt c u) (qC k φ u))‖ ^ 2)) := by
  have h1 := pair_trF hX hψ c ht ht0 (wlim_trF hX hψ c ht ht0 φ u) φ u
  have h2 : Complex.I * ⟪tL μ (Complex.I • rmul (wt c u) (qC k φ u)), tL μ (rmul (wt c u) (qC k φ u))⟫_ℂ =
      ((‖tL μ (rmul (wt c u) (qC k φ u))‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_smul, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_I, ← mul_assoc]; simp
  rw [h2] at h1
  have h3 := (Complex.continuous_re.tendsto _).comp h1
  rw [Complex.ofReal_re] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_def]
  rw [cavg_self, Complex.ofReal_re]

omit hψ in
/-- Averages with a small second term. -/
lemma mass_lim (ht0 : Tendsto t 𝒰 (𝓝 0)) (G H : C(Env, ℂ)) :
    Tendsto (fun n => avg (L n) fun x => ‖G (X n x) - (√(t n) : ℝ) * H (X n x)‖ ^ 2) 𝒰 (𝓝 (∫ x, ‖G x‖ ^ 2 ∂μ)) := by
  have hs : Tendsto (fun n => √(t n)) 𝒰 (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp ht0
    rwa [Real.sqrt_zero] at this
  have h1 := hX.emp (nsqC G)
  have h2 := hX.emp ⟨fun x => (conj (G x) * H x).re, by fun_prop⟩
  have h3 := hX.emp (nsqC H)
  have h4 := (h1.sub ((hs.mul h2).const_mul 2)).add ((hs.pow 2).mul h3)
  simp only [zero_mul, mul_zero, sub_zero, zero_pow two_ne_zero, add_zero] at h4
  refine h4.congr fun n => ?_
  rw [← avg_smul, ← avg_smul, ← avg_smul]
  simp only [avg]
  rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  change ‖G (X n x)‖ ^ 2 - 2 * (√(t n) * (conj (G (X n x)) * H (X n x)).re) + √(t n) ^ 2 * ‖H (X n x)‖ ^ 2 = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

variable (p : C(Env, ℝ)) (b : C(Env, ℂ))

/-- `b - c₀ p`. -/
def m0C (p : C(Env, ℝ)) (b : C(Env, ℂ)) (c₀ : ℂ) : C(Env, ℂ) := b - c₀ • rmul p (ContinuousMap.const Env 1)

omit hX hψ in
lemma int_pm0 (c₀ : ℂ) : ∫ x, (p x : ℂ) * m0C p b c₀ x ∂μ = ∫ x, (p x : ℂ) * b x ∂μ - c₀ * (∫ x, p x ^ 2 ∂μ : ℝ) := by
  rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub (integ' (f := fun x => (p x : ℂ) * b x) (by fun_prop))
    ((integ' (f := fun x => ((p x ^ 2 : ℝ) : ℂ)) (by fun_prop)).const_mul c₀)]
  congr 1; funext x
  simp only [m0C, rmul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply, smul_eq_mul]
  push_cast; ring

omit hX hψ in
lemma int_bm0 (c₀ : ℂ) : ∫ x, conj (b x) * m0C p b c₀ x ∂μ =
    (∫ x, ‖b x‖ ^ 2 ∂μ : ℝ) - c₀ * conj (∫ x, (p x : ℂ) * b x ∂μ) := by
  rw [← integral_conj, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_sub (integ' (f := fun x => ((‖b x‖ ^ 2 : ℝ) : ℂ)) (by fun_prop))
      ((integ' (f := fun x => conj ((p x : ℂ) * b x)) (by fun_prop)).const_mul c₀)]
  congr 1; funext x
  simp only [m0C, rmul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply, smul_eq_mul]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_mul, Complex.conj_ofReal]; ring

omit hX hψ in
lemma int_m0sq (c₀ : ℂ) : ((∫ x, ‖m0C p b c₀ x‖ ^ 2 ∂μ : ℝ) : ℂ) =
    ∫ x, conj (b x) * m0C p b c₀ x ∂μ - conj c₀ * ∫ x, (p x : ℂ) * m0C p b c₀ x ∂μ := by
  rw [← integral_complex_ofReal, ← integral_const_mul,
    ← integral_sub (integ' (f := fun x => conj (b x) * m0C p b c₀ x) (by fun_prop))
      ((integ' (f := fun x => (p x : ℂ) * m0C p b c₀ x) (by fun_prop)).const_mul _)]
  congr 1; funext x
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have : conj (m0C p b c₀ x) = conj (b x) - conj c₀ * (p x : ℂ) := by
    simp only [m0C, rmul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
      smul_eq_mul, map_sub, map_mul, Complex.conj_ofReal, mul_one]
  rw [this]; ring

omit hX hψ in
lemma amp_eq (hμ : ErgodicLaw μ) (hp : 0 < ∫ x, p x ^ 2 ∂μ) :
    ∫ x, (p x : ℂ) * m0C p b (amp hμ F c p b k) x ∂μ = amp hμ F c p b k * (kap hμ F c k : ℂ) := by
  have h : ((∫ x, p x ^ 2 ∂μ) + kap hμ F c k : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hp (kap_nonneg hμ F c k)).ne'
  have h2 : amp hμ F c p b k * ((∫ x, p x ^ 2 ∂μ) + kap hμ F c k : ℝ) = ∫ x, (p x : ℂ) * b x ∂μ :=
    div_mul_cancel₀ _ (by exact_mod_cast h)
  rw [int_pm0, ← h2]; push_cast; ring

omit hX hψ in
lemma Jmin_eq (hμ : ErgodicLaw μ) : ∫ x, conj (b x) * m0C p b (amp hμ F c p b k) x ∂μ = (Jmin hμ F c p b k : ℂ) := by
  rw [int_bm0, Jmin, amp, ← Complex.normSq_eq_norm_sq (∫ x, (p x : ℂ) * b x ∂μ)]
  push_cast
  rw [← Complex.mul_conj]; ring

omit hX hψ in
lemma mass_eq (hμ : ErgodicLaw μ) (hp : 0 < ∫ x, p x ^ 2 ∂μ) :
    ∫ x, ‖m0C p b (amp hμ F c p b k) x‖ ^ 2 ∂μ = Jmin hμ F c p b k - ‖amp hμ F c p b k‖ ^ 2 * kap hμ F c k := by
  have h := int_m0sq (μ := μ) p b (amp hμ F c p b k)
  rw [Jmin_eq, amp_eq F c p b hμ hp, ← mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

omit hX in
lemma trial_mass (c₀ : ℂ) (φ : C(Env, ℂ)) (n : ℕ) (x : Torus3D (L n)) :
    conj (ψ n x) * (ψ n x * b (X n x) - p (X n x) * trial (t n) (X n) (ψ n) c₀ φ x) =
      m0C p b c₀ (X n x) - (√(t n) : ℝ) * ((c₀ * Complex.I) • rmul p φ) (X n x) := by
  have h1 : conj (ψ n x) * ψ n x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ.norm_one]; simp
  simp only [trial, m0C, rmul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply, smul_eq_mul]
  linear_combination (b (X n x) - p (X n x) * (c₀ * (1 + Complex.I * (√(t n) : ℝ) * φ (X n x)))) * h1

/-- Value of the functional at the trial field. -/
theorem trial_limit (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) (hp : 0 < ∫ x, p x ^ 2 ∂μ) (φ : C(Env, ℂ)) :
    Tendsto (fun n => Jf (L n) (t n) (X n) F c p b (ψ n) (trial (t n) (X n) (ψ n) (amp hX.law F c p b k) φ)) 𝒰
      (𝓝 (Jmin hX.law F c p b k + ‖amp hX.law F c p b k‖ ^ 2 * ‖defc hX.law F c k φ‖ ^ 2)) := by
  have h1 : Tendsto (fun n => ∑ u ∈ F, ‖amp hX.law F c p b k‖ ^ 2 *
      avg (L n) fun x => ‖trF c φ u ((((√(t n))⁻¹ : ℝ) : ℂ) * (e n u - 1)) (e n u) (X n x)‖ ^ 2) 𝒰
      (𝓝 (∑ u ∈ F, ‖amp hX.law F c p b k‖ ^ 2 * ‖tL μ (rmul (wt c u) (qC k φ u))‖ ^ 2)) :=
    tendsto_finsetSum _ fun u _ => (trF_energy hX hψ c ht ht0 φ u).const_mul _
  rw [← Finset.mul_sum, ← field_norm_sum F c hX.law, field_norm_sq] at h1
  have h2 := h1.add (mass_lim hX ht0 (m0C p b (amp hX.law F c p b k)) ((amp hX.law F c p b k * Complex.I) • rmul p φ))
  rw [mass_eq F c p b hX.law hp] at h2
  refine (h2.congr fun n => ?_).trans (le_of_eq ?_)
  · rw [Jf]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← avg_smul]
      congr 1; funext x
      rw [← norm_conj_mul (hψ.norm_one n x) ((wt c u (X n x) : ℂ) * _), trial_inc hX hψ c ht, norm_mul, mul_pow]
    · congr 1; funext x
      rw [← trial_mass hψ, norm_conj_mul (hψ.norm_one n x)]
  · congr 1; ring

/-- **The explicit field is asymptotically optimal up to `ε`.** -/
theorem frozen_trial (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) (hp : 0 < ∫ x, p x ^ 2 ∂μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C(Env, ℂ), ∀ᶠ n in 𝒰, Jf (L n) (t n) (X n) F c p b (ψ n) (trial (t n) (X n) (ψ n) (amp hX.law F c p b k) φ) ≤
      Jmin hX.law F c p b k + ε := by
  obtain ⟨φ, hφ⟩ := exists_corrector hX.law F c k (ε := √ε / (‖amp hX.law F c p b k‖ + 1)) (by positivity)
  refine ⟨φ, ?_⟩
  refine ((trial_limit hX hψ F c p b ht ht0 hp φ).eventually (gt_mem_nhds ?_)).mono fun n h => h.le
  have h1 : ‖amp hX.law F c p b k‖ * ‖defc hX.law F c k φ‖ < √ε := by
    rw [lt_div_iff₀ (by positivity)] at hφ
    refine lt_of_le_of_lt ?_ hφ
    rw [defc]; nlinarith [norm_nonneg (Kv μ F c k + gF hX.law F c (tL μ φ) - rv hX.law F c k), norm_nonneg (amp hX.law F c p b k)]
  have h2 : (‖amp hX.law F c p b k‖ * ‖defc hX.law F c k φ‖) ^ 2 < ε := by
    calc _ < √ε ^ 2 := by gcongr
      _ = ε := Real.sq_sqrt hε.le
  rw [mul_pow] at h2; linarith

omit hX hψ in
lemma two_re_le (a b : ℂ) : 2 * (conj a * b).re - ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  have h := sq_nonneg ‖a - b‖
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h ⊢
  nlinarith

omit hX hψ in
lemma re_cavg {L : ℕ} [NeZero L] (f : Torus3D L → ℂ) : (cavg L f).re = avg L fun x => (f x).re := by
  rw [cavg, avg, Complex.re_ofReal_mul, Complex.re_sum]

omit hX hψ in
lemma avg_two_re_le {L : ℕ} [NeZero L] (f g : Torus3D L → ℂ) :
    2 * (cavg L fun x => conj (f x) * g x).re - avg L (fun x => ‖g x‖ ^ 2) ≤ avg L fun x => ‖f x‖ ^ 2 := by
  have h : 2 * (cavg L fun x => conj (f x) * g x).re = avg L (fun x => ‖g x‖ ^ 2) +
      avg L (fun x => 2 * (conj (f x) * g x).re - ‖g x‖ ^ 2) := by
    rw [re_cavg, ← avg_smul, ← avg_add]; congr 1; funext x; ring
  have h2 := avg_mono (L := L) fun x => two_re_le (f x) (g x)
  linarith

/-- Phase-free weighted increments. -/
def zf (c : Site3D → C(Env, ℝ)) (t : ℝ) {L : ℕ} (X : Torus3D L → Env) (ψ v : Torus3D L → ℂ) (u : Site3D) (x : Torus3D L) : ℂ :=
  conj (ψ x) * ((wt c u (X x) : ℂ) * ((((√t)⁻¹ : ℝ) : ℂ) * (v (x + projTorus L u) - v x)))

/-- Polar form of the functional with the trial field. -/
def Bf (L : ℕ) [NeZero L] (t : ℝ) (X : Torus3D L → Env) (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (p : C(Env, ℝ))
    (b : C(Env, ℂ)) (ψ v w : Torus3D L → ℂ) : ℂ :=
  ∑ u ∈ F, cavg L (fun x => conj (zf c t X ψ v u x) * zf c t X ψ w u x) +
    cavg L fun x => conj (conj (ψ x) * (ψ x * b (X x) - p (X x) * v x)) * (conj (ψ x) * (ψ x * b (X x) - p (X x) * w x))

omit hX in
lemma Jf_ge (n : ℕ) (v w : Torus3D (L n) → ℂ) :
    2 * (Bf (L n) (t n) (X n) F c p b (ψ n) v w).re - Jf (L n) (t n) (X n) F c p b (ψ n) w ≤ Jf (L n) (t n) (X n) F c p b (ψ n) v := by
  have h1 : ∀ v, Jf (L n) (t n) (X n) F c p b (ψ n) v = ∑ u ∈ F, avg (L n) (fun x => ‖zf c (t n) (X n) (ψ n) v u x‖ ^ 2) +
      avg (L n) fun x => ‖conj (ψ n x) * (ψ n x * b (X n x) - p (X n x) * v x)‖ ^ 2 := fun v => by
    simp only [Jf, zf, norm_conj_mul (hψ.norm_one n _)]
  rw [h1, h1, Bf, Complex.add_re, Complex.re_sum]
  have h2 := Finset.sum_le_sum fun u (_ : u ∈ F) => avg_two_re_le (zf c (t n) (X n) (ψ n) v u) (zf c (t n) (X n) (ψ n) w u)
  have h3 := avg_two_re_le (fun x => conj (ψ n x) * (ψ n x * b (X n x) - p (X n x) * v x))
    (fun x => conj (ψ n x) * (ψ n x * b (X n x) - p (X n x) * w x))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  linarith

/-- Limit of the mass part of the polar form. -/
lemma mass_pair (ht0 : Tendsto t 𝒰 (𝓝 0)) {v : ∀ n, Torus3D (L n) → ℂ} {l : ℂ}
    (hl : WLim μ 𝒰 X (fun n x => conj (ψ n x) * v n x) (tL μ (ContinuousMap.const Env l))) (c₀ : ℂ) (φ : C(Env, ℂ)) :
    Tendsto (fun n => cavg (L n) fun x => conj (conj (ψ n x) * (ψ n x * b (X n x) - p (X n x) * v n x)) *
      (conj (ψ n x) * (ψ n x * b (X n x) - p (X n x) * trial (t n) (X n) (ψ n) c₀ φ x))) 𝒰
      (𝓝 (∫ x, conj (b x) * m0C p b c₀ x ∂μ - conj l * ∫ x, (p x : ℂ) * m0C p b c₀ x ∂μ)) := by
  have hs : Tendsto (fun n => ((√(t n) : ℝ) : ℂ)) 𝒰 (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto 0).comp ht0)
    rwa [Real.sqrt_zero, Complex.ofReal_zero] at this
  set G := m0C p b c₀ with hG
  set H : C(Env, ℂ) := (c₀ * Complex.I) • rmul p φ with hH
  have h1 := hX.empC ⟨fun x => conj (b x) * G x, by fun_prop⟩
  have h2 := hl (rmul p G)
  have h3 := hX.empC ⟨fun x => conj (b x) * H x, by fun_prop⟩
  have h4 := hl (rmul p H)
  have h5 := (h1.sub h2).sub (hs.mul (h3.sub h4))
  rw [zero_mul, sub_zero, inner_tL] at h5
  have e : ∫ x, rmul p G x * conj ((ContinuousMap.const Env l) x) ∂μ = conj l * ∫ x, (p x : ℂ) * G x ∂μ := by
    rw [← integral_const_mul]; congr 1; funext x; simp only [rmul, ContinuousMap.coe_mk, ContinuousMap.const_apply]; ring
  rw [e] at h5
  refine h5.congr fun n => ?_
  rw [← cavg_sub, ← cavg_sub, ← cavg_smul, ← cavg_sub]
  congr 1; funext x
  have h6 : conj (ψ n x) * ψ n x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ.norm_one]; simp
  rw [trial_mass hψ, show conj (ψ n x) * (ψ n x * b (X n x) - p (X n x) * v n x) = b (X n x) - p (X n x) * (conj (ψ n x) * v n x) by
    linear_combination b (X n x) * h6, map_sub, map_mul (starRingEnd ℂ) (p (X n x) : ℂ), Complex.conj_ofReal]
  change conj (b (X n x)) * G (X n x) - conj (conj (ψ n x) * v n x) * ((p (X n x) : ℂ) * G (X n x)) -
    (√(t n) : ℝ) * (conj (b (X n x)) * H (X n x) - conj (conj (ψ n x) * v n x) * ((p (X n x) : ℂ) * H (X n x))) = _
  ring

/-- Structure of the weak limits of a bounded field with small gradient, with the plane wave removed. -/
lemma theta_lim (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) {v : ∀ n, Torus3D (L n) → ℂ} {R M : ℝ} (hR : 0 ≤ R)
    (hv : ∀ᶠ n in 𝒰, ∀ x, ‖v n x‖ ≤ R)
    (hg : ∀ j, ∀ᶠ n in 𝒰, avg (L n) (fun x => ‖v n (x + projTorus (L n) (bv j)) - v n x‖ ^ 2) ≤ M ^ 2 * t n) :
    ∃ (l : ℂ) (Ξ : ESp μ F), Ξ ∈ GF hX.law F c ∧
      WLim μ 𝒰 X (fun n x => conj (ψ n x) * v n x) (tL μ (ContinuousMap.const Env l)) ∧
      ∀ u : F, WLim μ 𝒰 X (fun n => zf c (t n) (X n) (ψ n) (v n) u) ((Ξ + (Complex.I * l) • Kv μ F c k) u) := by
  have he : ∀ n u, ‖e n u‖ = 1 := fun n u => by
    have h := hψ.norm_one n (0 + projTorus (L n) u)
    rwa [hψ.shift, norm_mul, hψ.norm_one, mul_one] at h
  set B : ℝ := 1 + ∑ j, ‖Complex.I * (dotp k (bv j) : ℂ)‖ with hB
  have hB0 : 0 ≤ B := by positivity
  have hz : ∀ j, ∀ᶠ n in 𝒰, ‖(((√(t n))⁻¹ : ℝ) : ℂ) * (e n (bv j) - 1)‖ ≤ B := fun j => by
    refine ((hψ.lim (bv j)).norm.eventually (gt_mem_nhds ?_)).mono fun n h => h.le
    have := Finset.single_le_sum (f := fun j => ‖Complex.I * (dotp k (bv j) : ℂ)‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    rw [hB]; linarith
  obtain ⟨l, Ξ, ξ, h1, h2, h3, h4⟩ := wlim_structure hX ht ht0 F c (y := fun n x => conj (ψ n x) * v n x)
    (R := R) (M := √(2 * M ^ 2 + 2 * (B ^ 2 * R ^ 2))) hR (Real.sqrt_nonneg _)
    (by
      filter_upwards [hv] with n hn
      exact avg_le_of fun x => by rw [norm_conj_mul (hψ.norm_one n x)]; exact pow_le_pow_left₀ (norm_nonneg _) (hn x) 2)
    (fun j => by
      filter_upwards [hv, hg j, hz j] with n h1 h2 h3
      have hst : 0 < √(t n) := Real.sqrt_pos.2 (ht n)
      rw [Real.sq_sqrt (by positivity)]
      have h4 : ‖e n (bv j) - 1‖ ^ 2 ≤ B ^ 2 * t n := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hst.le), inv_mul_le_iff₀ hst] at h3
        calc _ ≤ (√(t n) * B) ^ 2 := by gcongr
          _ = _ := by rw [mul_pow, Real.sq_sqrt (ht n).le]; ring
      have h5 : ∀ x, ‖conj (ψ n (x + projTorus (L n) (bv j))) * v n (x + projTorus (L n) (bv j)) - conj (ψ n x) * v n x‖ ^ 2 ≤
          2 * ‖v n (x + projTorus (L n) (bv j)) - v n x‖ ^ 2 + 2 * (B ^ 2 * R ^ 2 * t n) := fun x => by
        have e1 : conj (ψ n (x + projTorus (L n) (bv j))) * v n (x + projTorus (L n) (bv j)) - conj (ψ n x) * v n x =
            conj (ψ n x) * (conj (e n (bv j)) * (v n (x + projTorus (L n) (bv j)) - v n x) + conj (e n (bv j) - 1) * v n x) := by
          rw [hψ.shift, map_mul, map_sub, map_one]; ring
        rw [e1, norm_conj_mul (hψ.norm_one n x)]
        have e2 : ‖conj (e n (bv j)) * (v n (x + projTorus (L n) (bv j)) - v n x)‖ = ‖v n (x + projTorus (L n) (bv j)) - v n x‖ :=
          norm_conj_mul (he n _) _
        have e3 : ‖conj (e n (bv j) - 1) * v n x‖ ^ 2 ≤ B ^ 2 * R ^ 2 * t n := by
          rw [norm_mul, RCLike.norm_conj, mul_pow]
          calc _ ≤ (B ^ 2 * t n) * R ^ 2 := mul_le_mul h4 (pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2) (sq_nonneg _) (by have := ht n; positivity)
            _ = _ := by ring
        have e4 := norm_add_le (conj (e n (bv j)) * (v n (x + projTorus (L n) (bv j)) - v n x)) (conj (e n (bv j) - 1) * v n x)
        rw [e2] at e4
        nlinarith [norm_nonneg (conj (e n (bv j)) * (v n (x + projTorus (L n) (bv j)) - v n x) + conj (e n (bv j) - 1) * v n x),
          sq_nonneg (‖v n (x + projTorus (L n) (bv j)) - v n x‖ - ‖conj (e n (bv j) - 1) * v n x‖),
          norm_nonneg (v n (x + projTorus (L n) (bv j)) - v n x), norm_nonneg (conj (e n (bv j) - 1) * v n x)]
      refine (avg_mono h5).trans ?_
      rw [avg_add, avg_smul, avg_const]
      nlinarith)
  refine ⟨l, Ξ, h2, h1, fun u => ?_⟩
  have h5 := (((h4 u).smul (hψ.lim_one ht ht0 u)).add (h1.smul (hψ.lim u))).rmul (wt c u)
  have e1 : mulL μ (wt c u) ((1 : ℂ) • ξ u + (Complex.I * dotp k u) • tL μ (ContinuousMap.const Env l)) =
      (Ξ + (Complex.I * l) • Kv μ F c k) u := by
    rw [PiLp.add_apply, PiLp.smul_apply, h3, one_smul, map_add, ← map_smul, mulL_tL]
    change _ = _ + (Complex.I * l) • tL μ (rmul (wt c u) (ContinuousMap.const Env (dotp k u : ℂ)))
    rw [← map_smul]
    congr 2; ext x
    simp only [rmul, ContinuousMap.coe_mk, ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul]; ring
  rw [e1] at h5
  have e2 : (fun n => zf c (t n) (X n) (ψ n) (v n) u) = fun n x => (wt c u (X n x) : ℂ) * (e n u * inc t u (fun n x => conj (ψ n x) * v n x) n x +
      (((√(t n))⁻¹ : ℝ) : ℂ) * (e n u - 1) * (conj (ψ n x) * v n x)) := by
    funext n x
    have h6 : e n u * conj (e n u) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
    simp only [zf, inc, hψ.shift, map_mul]
    linear_combination -((wt c u (X n x) : ℂ) * (((√(t n))⁻¹ : ℝ) : ℂ) * conj (ψ n x) * v n (x + projTorus (L n) u)) * h6
  rw [e2]; exact h5

omit hX hψ in
lemma fin_arith {J r a T d ε : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hd : 0 ≤ d)
    (h : 2 * (J + r) - (J + a ^ 2 * d ^ 2) ≤ J - ε) (hr : |r| ≤ a * (T * d)) (h1 : d < 1)
    (h2 : d < ε / (2 * a * T + a ^ 2 + 1)) : False := by
  have h3 := (abs_le.1 hr).1
  rw [lt_div_iff₀ (by positivity)] at h2
  have h4 : a ^ 2 * d ^ 2 ≤ a ^ 2 * d := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  nlinarith

/-- **No bounded field with gradient `O(√t)` beats the asymptotic minimum.** -/
theorem frozen_lower (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) (hp : 0 < ∫ x, p x ^ 2 ∂μ) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (hR : 0 ≤ R) (M : ℝ) : ∀ᶠ n in 𝒰, ∀ v : Torus3D (L n) → ℂ, (∀ x, ‖v x‖ ≤ R) →
      (∀ j, avg (L n) (fun x => ‖v (x + projTorus (L n) (bv j)) - v x‖ ^ 2) ≤ M ^ 2 * t n) →
      Jmin hX.law F c p b k - ε ≤ Jf (L n) (t n) (X n) F c p b (ψ n) v := by
  by_contra hcon
  rw [Filter.not_eventually, Ultrafilter.frequently_iff_eventually] at hcon
  -- a family that violates the bound
  let P : ∀ n, (Torus3D (L n) → ℂ) → Prop := fun n v => (∀ x, ‖v x‖ ≤ R) ∧
    (∀ j, avg (L n) (fun x => ‖v (x + projTorus (L n) (bv j)) - v x‖ ^ 2) ≤ M ^ 2 * t n) ∧
    Jf (L n) (t n) (X n) F c p b (ψ n) v < Jmin hX.law F c p b k - ε
  have hP : ∀ᶠ n in 𝒰, ∃ v, P n v := hcon.mono fun n h => by
    push Not at h
    exact h
  classical
  let v : ∀ n, Torus3D (L n) → ℂ := fun n => if h : ∃ v, P n v then h.choose else 0
  have hv : ∀ᶠ n in 𝒰, P n (v n) := hP.mono fun n h => by
    simp only [v, dite_eq_left h]; exact h.choose_spec
  obtain ⟨l, Ξ, hΞ, hl, hz⟩ := theta_lim hX hψ F c ht ht0 hR (hv.mono fun n h => h.1) (M := M) fun j => hv.mono fun n h => h.2.1 j
  set c₀ := amp hX.law F c p b k with hc₀
  set Θ : ESp μ F := Ξ + (Complex.I * l) • Kv μ F c k with hΘ
  -- bound of the weak limits
  set J₀ := Jmin hX.law F c p b k with hJ₀
  have hJb : ∀ᶠ n in 𝒰, ∀ u ∈ F, avg (L n) (fun x => ‖zf c (t n) (X n) (ψ n) (v n) u x‖ ^ 2) ≤ |J₀| := by
    filter_upwards [hv] with n h u hu
    have h1 := h.2.2
    rw [Jf] at h1
    have h2 := Finset.single_le_sum (f := fun u => avg (L n) (fun x => ‖(wt c u (X n x) : ℂ) * ((((√(t n))⁻¹ : ℝ) : ℂ) *
      (v n (x + projTorus (L n) u) - v n x))‖ ^ 2)) (fun u _ => avg_nonneg fun x => sq_nonneg _) hu
    have h3 : 0 ≤ avg (L n) fun x => ‖ψ n x * b (X n x) - p (X n x) * v n x‖ ^ 2 := avg_nonneg fun x => sq_nonneg _
    simp only [zf, norm_conj_mul (hψ.norm_one n _)]
    linarith [le_abs_self J₀]
  have hΘb : ‖Θ‖ ≤ √(F.card * |J₀|) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_card_nsmul _ _ |J₀| fun u _ => ?_).trans (by simp)
    have h1 := (hz u).norm_le hX (Real.sqrt_nonneg |J₀|) (hJb.mono fun n h => by
      rw [Real.sq_sqrt (abs_nonneg _)]; exact h u u.2)
    calc _ ≤ √|J₀| ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (abs_nonneg _)
  -- a good corrector
  set N : ℝ := 2 * ‖c₀‖ * √(F.card * |J₀|) + ‖c₀‖ ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  obtain ⟨φ, hφ⟩ := exists_corrector hX.law F c k (ε := min 1 (ε / (N + 1))) (by positivity)
  have hδ : ‖defc hX.law F c k φ‖ < min 1 (ε / (N + 1)) := hφ
  have hδ1 := (lt_min_iff.1 hδ).1
  have hδ2 := (lt_min_iff.1 hδ).2
  -- limit of the polar form
  have hT : ∀ n u x, zf c (t n) (X n) (ψ n) (trial (t n) (X n) (ψ n) c₀ φ) u x =
      c₀ * trF c φ u ((((√(t n))⁻¹ : ℝ) : ℂ) * (e n u - 1)) (e n u) (X n x) := fun n u x => trial_inc hX hψ c ht c₀ φ u n x
  have hB : Tendsto (fun n => Bf (L n) (t n) (X n) F c p b (ψ n) (v n) (trial (t n) (X n) (ψ n) c₀ φ)) 𝒰
      (𝓝 (c₀ * (Complex.I * ⟪Θ, Kv μ F c k + gF hX.law F c (tL μ φ)⟫_ℂ) + ((J₀ : ℂ) - conj l * (c₀ * kap hX.law F c k)))) := by
    have h1 := mass_pair hX hψ p b ht0 hl c₀ φ
    rw [hc₀, Jmin_eq, amp_eq F c p b hX.law hp] at h1
    refine Tendsto.add ?_ h1
    have h2 : c₀ * (Complex.I * ⟪Θ, Kv μ F c k + gF hX.law F c (tL μ φ)⟫_ℂ) =
        ∑ u : F, c₀ * (Complex.I * ⟪Θ u, tL μ (rmul (wt c u) (qC k φ u))⟫_ℂ) := by
      rw [PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [field_apply]
    rw [h2]
    have h3 := tendsto_finsetSum (Finset.univ : Finset F) fun u _ => (pair_trF hX hψ c ht ht0 (hz u) φ u).const_mul c₀
    refine h3.congr fun n => ?_
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← cavg_smul]
    congr 1; funext x
    rw [hT]; ring
  have hin : c₀ * (Complex.I * ⟪Θ, Kv μ F c k + gF hX.law F c (tL μ φ)⟫_ℂ) + ((J₀ : ℂ) - conj l * (c₀ * kap hX.law F c k)) =
      J₀ + c₀ * Complex.I * ⟪Θ, defc hX.law F c k φ⟫_ℂ := by
    have e1 : Kv μ F c k + gF hX.law F c (tL μ φ) = rv hX.law F c k + defc hX.law F c k φ := by rw [defc]; abel
    have e2 : ⟪Θ, rv hX.law F c k⟫_ℂ = -Complex.I * conj l * kap hX.law F c k := by
      rw [hΘ, inner_add_left, rv_ortho hX.law F c k hΞ, inner_smul_left, inner_Kv_rv, map_mul, Complex.conj_I]; ring
    rw [e1, inner_add_right, e2]
    linear_combination -(c₀ * conj l * kap hX.law F c k) * Complex.I_mul_I
  rw [hin] at hB
  have hlow := (((Complex.continuous_re.tendsto _).comp hB).const_mul 2).sub (trial_limit hX hψ F c p b ht ht0 hp φ)
  have hup := le_of_tendsto_of_tendsto hlow tendsto_const_nhds (g := fun _ => J₀ - ε) (by
    filter_upwards [hv] with n h
    exact (Jf_ge hψ F c p b n (v n) _).trans h.2.2.le)
  rw [Complex.add_re, Complex.ofReal_re, ← hc₀, ← hJ₀] at hup
  have h1 : |(c₀ * Complex.I * ⟪Θ, defc hX.law F c k φ⟫_ℂ).re| ≤ ‖c₀‖ * (√(F.card * |J₀|) * ‖defc hX.law F c k φ‖) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
    gcongr
    exact (norm_inner_le_norm _ _).trans (by gcongr)
  exact fin_arith (norm_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) hup h1 hδ1 hδ2

end

end

end Anderson3D.Diffu
