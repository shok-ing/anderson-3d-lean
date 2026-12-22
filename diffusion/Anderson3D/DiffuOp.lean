import Anderson3D.SpectralProjection
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Diffusion, analytic part: functions of `ham3D` as operator families

* `evol σ ω s = exp(-i s H)`; `phase p`: multiplication by `exp(i p·x)`.
* `norm_cfcC_sq`: `‖g(H) ψ‖² = ∫ |g|² dμ_ψ`.
* `continuous_cfcC_apply`: `g_y(H_ω) ψ` is jointly continuous in `(y, ω, ψ)`.
* `shift_cfcC`: covariance under lattice translations; `measurePreserving_shiftC`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral
open scoped InnerProductSpace

noncomputable section

/-- `p · x`. -/
def dotp (p : Fin 3 → ℝ) (x : Site3D) : ℝ := ∑ i, p i * (x i : ℝ)

lemma dotp_add (p : Fin 3 → ℝ) (x y : Site3D) : dotp p (x + y) = dotp p x + dotp p y := by
  simp only [dotp, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

lemma dotp_smul (c : ℝ) (p : Fin 3 → ℝ) (x : Site3D) : dotp (c • p) x = c * dotp p x := by
  simp only [dotp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `exp(i p·x)`. -/
def pw (p : Fin 3 → ℝ) (x : Site3D) : ℂ := Complex.exp ((dotp p x : ℝ) * Complex.I)

lemma norm_pw (p : Fin 3 → ℝ) (x : Site3D) : ‖pw p x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma pw_add (p : Fin 3 → ℝ) (x y : Site3D) : pw p (x + y) = pw p x * pw p y := by
  rw [pw, pw, pw, dotp_add, ← Complex.exp_add]; push_cast; ring_nf

/-- Multiplication by `exp(i p·x)`. -/
def phase (p : Fin 3 → ℝ) : Op3D := diagOp3D (pw p) 1 zero_le_one (fun x => (norm_pw p x).le)

@[simp] lemma phase_apply (p : Fin 3 → ℝ) (ψ : Hilb3D) (x : Site3D) : phase p ψ x = pw p x * ψ x := rfl

lemma norm_sq_eq_tsum (ψ : Hilb3D) : ‖ψ‖ ^ 2 = ∑' x, ‖ψ x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
  simpa using h

lemma summable_norm_sq (ψ : Hilb3D) : Summable fun x => ‖ψ x‖ ^ 2 := by
  have h := (lp.memℓp ψ).summable (by norm_num)
  simpa using h

lemma norm_phase_apply (p : Fin 3 → ℝ) (ψ : Hilb3D) : ‖phase p ψ‖ = ‖ψ‖ := by
  have : ‖phase p ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact tsum_congr fun x => by rw [phase_apply, norm_mul, norm_pw, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- `⟪ψ, U_p ψ⟫ = ∑ exp(i p·x) |ψ_x|²`. -/
lemma inner_phase (p : Fin 3 → ℝ) (ψ : Hilb3D) :
    ⟪ψ, phase p ψ⟫_ℂ = ∑' x, pw p x * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [phase_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable {σ : ℝ}

/-- `exp(-i s H)`. -/
def evol (σ : ℝ) (ω : Config3D) (s : ℝ) : Op3D :=
  cfcC (fun l : ℝ => Complex.exp (-(Complex.I * (s : ℂ) * (l : ℂ)))) (ham3D σ ω)

lemma cont_ev (s : ℝ) : Continuous fun l : ℝ => Complex.exp (-(Complex.I * (s : ℂ) * (l : ℂ))) := by fun_prop

lemma norm_ev (s l : ℝ) : ‖Complex.exp (-(Complex.I * (s : ℂ) * (l : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (s : ℂ) * (l : ℂ)) = ((-(s * l) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `‖g(H) ψ‖² = ∫ |g|² dμ_ψ`. -/
theorem norm_cfcC_sq (ω : Config3D) {g : ℝ → ℂ} (hg : Continuous g) (ψ : Hilb3D) :
    ‖cfcC g (ham3D σ ω) ψ‖ ^ 2 = ∫ l, ‖g l‖ ^ 2 ∂(vectorMeasure σ ω ψ) := by
  have h1 : ⟪cfcC g (ham3D σ ω) ψ, cfcC g (ham3D σ ω) ψ⟫_ℂ =
      ⟪ψ, cfcC (fun l => star (g l) * g l) (ham3D σ ω) ψ⟫_ℂ := by
    have h := cfcC_mul (T := ham3D σ ω) (g₁ := fun l => star (g l)) (g₂ := g) hg.star.continuousOn hg.continuousOn
    rw [cfcC_star] at h
    refine Eq.trans ?_ (congrArg (fun A : Op3D => ⟪ψ, A ψ⟫_ℂ) h.symm)
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  replace h1 := h1.trans (integral_vectorMeasure_complex σ ω ψ (g := fun l => star (g l) * g l) (hg.star.mul hg)).symm
  have h2 : (fun l => star (g l) * g l) = fun l => ((‖g l‖ ^ 2 : ℝ) : ℂ) := by
    funext l
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h3 : ∫ l, star (g l) * g l ∂(vectorMeasure σ ω ψ) =
      ((∫ l, ‖g l‖ ^ 2 ∂(vectorMeasure σ ω ψ) : ℝ) : ℂ) := by
    rw [show (∫ l, star (g l) * g l ∂(vectorMeasure σ ω ψ)) = ∫ l, ((‖g l‖ ^ 2 : ℝ) : ℂ) ∂(vectorMeasure σ ω ψ)
      from congrArg (fun f => ∫ l, f l ∂(vectorMeasure σ ω ψ)) h2]
    exact integral_ofReal
  rw [h3] at h1
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h1)

lemma norm_evol_apply (ω : Config3D) (s : ℝ) (ψ : Hilb3D) : ‖evol σ ω s ψ‖ = ‖ψ‖ := by
  have h := norm_cfcC_sq (σ := σ) ω (cont_ev s) ψ
  simp only [norm_ev, one_pow, integral_const, smul_eq_mul, mul_one] at h
  rw [measureReal_def, vectorMeasure_univ, ENNReal.toReal_ofReal (by positivity)] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma cfcC_comm (ω : Config3D) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    cfcC f (ham3D σ ω) * cfcC g (ham3D σ ω) = cfcC g (ham3D σ ω) * cfcC f (ham3D σ ω) := by
  rw [← cfcC_mul hf.continuousOn hg.continuousOn, ← cfcC_mul hg.continuousOn hf.continuousOn]
  exact congrArg (fun h => cfcC h _) (funext fun _ => mul_comm _ _)

lemma evol_add (ω : Config3D) (s r : ℝ) : evol σ ω (s + r) = evol σ ω s * evol σ ω r := by
  rw [evol, evol, evol, ← cfcC_mul (cont_ev s).continuousOn (cont_ev r).continuousOn]
  refine congrArg (fun h => cfcC h _) (funext fun l => ?_)
  rw [← Complex.exp_add]; push_cast; ring_nf

lemma evol_zero (ω : Config3D) : evol σ ω 0 = 1 := by
  have h : (fun l : ℝ => Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (l : ℂ)))) = fun _ => (1 : ℂ) := by
    funext l; simp
  rw [evol, h, cfcC_const 1 (isSelfAdjoint_ham3D σ ω), one_smul]

lemma star_evol (ω : Config3D) (s : ℝ) : star (evol σ ω s) = evol σ ω (-s) := by
  rw [evol, evol, ← cfcC_star]
  refine congrArg (fun h => cfcC h _) (funext fun l => ?_)
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring_nf

/-! ### Strong continuity -/

lemma hasSum_site (ψ : Hilb3D) : HasSum (fun x => ψ x • siteBasis x) ψ := by
  have h := lp.hasSum_single (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤) ψ
  have e : (fun x => ψ x • siteBasis x) = fun x => lp.single 2 x (ψ x) := by
    funext x
    rw [siteBasis, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [e]; exact h

/-- A bounded family of operators that is continuous on site vectors is jointly strongly continuous. -/
lemma continuous_apply_of_sites {Y : Type*} [TopologicalSpace Y] {A : Y → Op3D} {C : ℝ} (hC : ∀ y, ‖A y‖ ≤ C)
    (h : ∀ x, Continuous fun y => A y (siteBasis x)) : Continuous fun p : Y × Hilb3D => A p.1 p.2 := by
  have h1 : ∀ ψ : Hilb3D, Continuous fun y => A y ψ := by
    intro ψ
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
    have hC0 : 0 < |C| + 1 := by positivity
    have ht := (hasSum_site ψ).eventually (Metric.ball_mem_nhds ψ (div_pos hε hC0))
    obtain ⟨F, hF⟩ := ht.exists
    refine ⟨fun y => A y (∑ x ∈ F, ψ x • siteBasis x), ?_, fun y => hu ?_⟩
    · simp only [map_sum, map_smul]
      exact continuous_finsetSum _ fun x _ => Continuous.congr ((h x).const_smul (ψ x)) fun _ => rfl
    · rw [dist_eq_norm, ← map_sub]
      refine ((A y).le_opNorm _).trans_lt ?_
      replace hF : dist (∑ x ∈ F, ψ x • siteBasis x) ψ < ε / (|C| + 1) := hF
      rw [dist_comm, dist_eq_norm, lt_div_iff₀ hC0] at hF
      calc ‖A y‖ * ‖ψ - ∑ x ∈ F, ψ x • siteBasis x‖
          ≤ (|C| + 1) * ‖ψ - ∑ x ∈ F, ψ x • siteBasis x‖ :=
            mul_le_mul_of_nonneg_right (((hC y).trans (le_abs_self C)).trans (by linarith)) (norm_nonneg _)
        _ < ε := by rw [mul_comm]; exact hF
  rw [continuous_iff_continuousAt]
  rintro ⟨y, ψ⟩
  have h2 : Tendsto (fun p : Y × Hilb3D => A p.1 (p.2 - ψ)) (𝓝 (y, ψ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun p : Y × Hilb3D => |C| * ‖p.2 - ψ‖) (𝓝 (y, ψ)) (𝓝 0) := by
      have : Continuous fun p : Y × Hilb3D => |C| * ‖p.2 - ψ‖ := by fun_prop
      simpa using this.tendsto (y, ψ)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ((A p.1).le_opNorm _).trans ?_) h3
    exact mul_le_mul_of_nonneg_right ((hC p.1).trans (le_abs_self C)) (norm_nonneg _)
  have h4 := h2.add ((h1 ψ).comp continuous_fst |>.tendsto (y, ψ))
  simp only [Function.comp_def, zero_add] at h4
  refine h4.congr fun p => ?_
  rw [map_sub, sub_add_cancel]

lemma continuous_ham (σ : ℝ) : Continuous fun p : Config3D × Hilb3D => ham3D σ p.1 p.2 := by
  refine continuous_apply_of_sites (norm_ham3D_le σ) fun x => ?_
  have e : (fun ω : Config3D => ham3D σ ω (siteBasis x)) =
      fun ω => -(adj3D (siteBasis x)) + ((σ : ℂ) * (signVal (ω x) : ℂ)) • siteBasis x := by
    funext ω
    have h : ham3D σ ω (siteBasis x) = -(adj3D (siteBasis x)) + (σ : ℂ) • (pot3D ω (siteBasis x)) := rfl
    rw [h, mul_smul]
    congr 2
    ext y
    change (signVal (ω y) : ℂ) * siteBasis x y = (signVal (ω x) : ℂ) * siteBasis x y
    rw [siteBasis_apply]
    split_ifs with hy
    · rw [hy]
    · simp
  rw [e]
  have h1 : Continuous fun ω : Config3D => (signVal (ω x) : ℂ) :=
    (continuous_of_discreteTopology (f := fun b : Bool => (signVal b : ℂ))).comp (continuous_apply x)
  fun_prop

lemma continuous_poly (σ : ℝ) (P : Polynomial ℝ) :
    Continuous fun p : Config3D × Hilb3D => Polynomial.aeval (ham3D σ p.1) P p.2 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => exact (hP.add hQ).congr fun p => by rw [map_add]; rfl
  | monomial n a =>
    have h : Continuous fun p : Config3D × Hilb3D => ((ham3D σ p.1) ^ n) p.2 := by
      induction n with
      | zero => simpa using continuous_snd
      | succ n ih =>
        have h2 := (continuous_ham σ).comp (continuous_fst.prodMk ih)
        refine h2.congr fun p => ?_
        rw [pow_succ']; rfl
    refine (h.const_smul a).congr fun p => ?_
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]; rfl

lemma norm_cfc_sub_poly_le (σ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (P : Polynomial ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t ∈ Icc (-(6 + |σ|)) (6 + |σ|), |P.eval t - f t| < ε) (ω : Config3D) (ψ : Hilb3D) :
    ‖cfc f (ham3D σ ω) ψ - Polynomial.aeval (ham3D σ ω) P ψ‖ ≤ ε * ‖ψ‖ := by
  have hs := isSelfAdjoint_ham3D σ ω
  have e : cfc f (ham3D σ ω) - Polynomial.aeval (ham3D σ ω) P = cfc (fun t => f t - P.eval t) (ham3D σ ω) := by
    rw [cfc_sub f P.eval (ham3D σ ω) hf.continuousOn P.continuous.continuousOn, cfc_polynomial P (ham3D σ ω) hs]
  have h1 : ‖cfc f (ham3D σ ω) - Polynomial.aeval (ham3D σ ω) P‖ ≤ ε := by
    rw [e]
    exact norm_cfc_op3D_le hε fun t ht => by
      rw [abs_sub_comm]; exact (h t (spectrum_ham3D_subset σ ω ht)).le
  exact (ContinuousLinearMap.le_opNorm (cfc f (ham3D σ ω) - Polynomial.aeval (ham3D σ ω) P) ψ).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

lemma continuous_of_approx {Y E : Type*} [TopologicalSpace Y] [SeminormedAddCommGroup E] {A : Y → E}
    (h : ∀ ε > 0, ∃ B : Y → E, Continuous B ∧ ∀ y, ‖A y - B y‖ < ε) : Continuous A := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨B, hB, h⟩ := h ε hε
  exact ⟨B, hB, fun y => hu (by rw [dist_eq_norm]; exact h y)⟩

lemma continuous_poly₀ (σ : ℝ) (P : Polynomial ℝ) (ψ : Hilb3D) :
    Continuous fun ω : Config3D => Polynomial.aeval (ham3D σ ω) P ψ := by
  have h1 : Continuous fun ω : Config3D => (ω, ψ) := Continuous.prodMk_left ψ
  have h2 := Continuous.comp (continuous_poly σ P) h1
  simp only [Function.comp_def] at h2
  exact h2

lemma continuous_cfc_apply (σ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (ψ : Hilb3D) :
    Continuous fun ω : Config3D => cfc f (ham3D σ ω) ψ := by
  refine continuous_of_approx fun ε hε => ?_
  have hd : 0 < ε / (‖ψ‖ + 1) := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-(6 + |σ|)) (6 + |σ|) f hf.continuousOn _ hd
  refine ⟨fun ω => Polynomial.aeval (ham3D σ ω) P ψ, continuous_poly₀ σ P ψ, fun ω => ?_⟩
  refine (norm_cfc_sub_poly_le σ hf P hd.le hP ω ψ).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg ψ]

lemma continuous_cfcC_apply₀ (σ : ℝ) {g : ℝ → ℂ} (hg : Continuous g) (ψ : Hilb3D) :
    Continuous fun ω : Config3D => cfcC g (ham3D σ ω) ψ :=
  (continuous_cfc_apply σ (Complex.continuous_re.comp hg) ψ).add
    ((continuous_cfc_apply σ (Complex.continuous_im.comp hg) ψ).const_smul Complex.I)

/-- Joint continuity of `g_y(H_ω) ψ`. -/
theorem continuous_cfcC_apply (σ : ℝ) {Y : Type*} [TopologicalSpace Y] {g : Y → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous fun p : Y × Config3D × Hilb3D => cfcC (g p.1) (ham3D σ p.2.1) p.2.2 := by
  have hgy : ∀ y, Continuous (g y) := fun y => hg.comp (continuous_const.prodMk continuous_id)
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, ω₀, ψ₀⟩
  -- the sup norm of `g y - g y₀` on the spectral interval is small near `y₀`
  have hsup : ∀ ε > 0, ∀ᶠ y in 𝓝 y₀, ∀ t ∈ Icc (-(6 + |σ|)) (6 + |σ|), ‖g y t - g y₀ t‖ ≤ ε := by
    intro ε hε
    have hc : Continuous fun p : Y × ℝ => ‖g p.1 p.2 - g y₀ p.2‖ :=
      (hg.sub (hg.comp (continuous_const.prodMk continuous_snd))).norm
    have := (isCompact_Icc (a := -(6 + |σ|)) (b := 6 + |σ|)).eventually_forall_of_forall_eventually
      (x₀ := y₀) (P := fun y t => ‖g y t - g y₀ t‖ ≤ ε) fun t _ => by
        have h0 : ‖g y₀ t - g y₀ t‖ < ε := by simpa using hε
        exact (hc.tendsto (y₀, t)).eventually (gt_mem_nhds h0) |>.mono fun _ h => h.le
    exact this
  have h1 : Tendsto (fun p : Y × Config3D × Hilb3D =>
      cfcC (g p.1) (ham3D σ p.2.1) p.2.2 - cfcC (g y₀) (ham3D σ p.2.1) p.2.2) (𝓝 (y₀, ω₀, ψ₀)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd : 0 < ε / (‖ψ₀‖ + 2) := by positivity
    have e1 : ∀ᶠ p : Y × Config3D × Hilb3D in 𝓝 (y₀, ω₀, ψ₀), ‖p.2.2‖ < ‖ψ₀‖ + 1 := by
      have : Continuous fun p : Y × Config3D × Hilb3D => ‖p.2.2‖ := by fun_prop
      exact (this.tendsto (y₀, ω₀, ψ₀)).eventually (gt_mem_nhds (lt_add_one _))
    have e2 := (continuous_fst (X := Y) (Y := Config3D × Hilb3D)).tendsto (y₀, ω₀, ψ₀) |>.eventually (hsup _ hd)
    filter_upwards [e1, e2] with p h1 h2
    have e : cfcC (g p.1) (ham3D σ p.2.1) p.2.2 - cfcC (g y₀) (ham3D σ p.2.1) p.2.2 =
        cfcC (fun t => g p.1 t - g y₀ t) (ham3D σ p.2.1) p.2.2 := by
      rw [cfcC_sub (hgy _).continuousOn (hgy _).continuousOn]; rfl
    rw [dist_zero_right, e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans_lt ?_
    have h3 := norm_cfcC_le (T := ham3D σ p.2.1) ((hgy p.1).sub (hgy y₀)).continuousOn hd.le
      fun t ht => h2 t (spectrum_ham3D_subset σ _ ht)
    calc _ ≤ ε / (‖ψ₀‖ + 2) * ‖p.2.2‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        exact mul_lt_mul_of_pos_left (by linarith) hε
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(6 + |σ|)) (b := 6 + |σ|)).exists_bound_of_continuousOn
    (hgy y₀).continuousOn
  have h2 : Continuous fun q : Config3D × Hilb3D => cfcC (g y₀) (ham3D σ q.1) q.2 :=
    continuous_apply_of_sites (C := |C|) (fun ω => norm_cfcC_le (hgy y₀).continuousOn (abs_nonneg _)
      fun t ht => (hC t (spectrum_ham3D_subset σ ω ht)).trans (le_abs_self C))
      fun x => continuous_cfcC_apply₀ σ (hgy y₀) _
  have h4 := h1.add ((h2.comp continuous_snd).tendsto (y₀, ω₀, ψ₀))
  simp only [Function.comp_def, zero_add] at h4
  exact h4.congr fun p => sub_add_cancel _ _

lemma continuous_evol_apply (σ : ℝ) :
    Continuous fun p : ℝ × Config3D × Hilb3D => evol σ p.2.1 p.1 p.2.2 :=
  continuous_cfcC_apply σ (Y := ℝ) (g := fun s l => Complex.exp (-(Complex.I * (s : ℂ) * (l : ℂ))))
    (by unfold Function.uncurry; fun_prop)

/-! ### Relabelling of sites -/

lemma memℓp_relab (e : Site3D ≃ Site3D) (ψ : Hilb3D) : Memℓp (fun x => ψ (e.symm x)) 2 := by
  refine memℓp_gen ?_
  have h := (lp.memℓp ψ).summable (by norm_num)
  exact (e.symm.summable_iff (f := fun x => ‖ψ x‖ ^ (2 : ENNReal).toReal)).2 h

/-- `(relab e ψ)(x) = ψ(e⁻¹ x)`. -/
def relab (e : Site3D ≃ Site3D) : Hilb3D →ₗᵢ[ℂ] Hilb3D where
  toFun ψ := ⟨fun x => ψ (e.symm x), memℓp_relab e ψ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact e.symm.tsum_eq fun x => ‖ψ x‖ ^ 2

@[simp] lemma relab_apply (e : Site3D ≃ Site3D) (ψ : Hilb3D) (x : Site3D) : relab e ψ x = ψ (e.symm x) := rfl

lemma relab_site (e : Site3D ≃ Site3D) (x : Site3D) : relab e (siteBasis x) = siteBasis (e x) := by
  ext y
  rw [relab_apply, siteBasis_apply, siteBasis_apply]
  exact if_congr (by rw [Equiv.symm_apply_eq]) rfl rfl

/-- `e` respects the hopping. -/
def Hop (e : Site3D ≃ Site3D) : Prop :=
  ∀ (f : Site3D → ℂ) (x : Site3D), ∑ k : Fin 6, f (e.symm (x - unitStep3D k)) = ∑ k : Fin 6, f (e.symm x - unitStep3D k)

/-- Relabelled potential. -/
def relabC (e : Site3D ≃ Site3D) (ω : Config3D) : Config3D := fun x => ω (e.symm x)

lemma relab_ham {e : Site3D ≃ Site3D} (he : Hop e) (ω : Config3D) (ψ : Hilb3D) :
    relab e (ham3D σ ω ψ) = ham3D σ (relabC e ω) (relab e ψ) := by
  ext x
  rw [relab_apply, ham3D_apply, ham3D_apply]
  simp only [relab_apply]
  rw [he ψ x]; rfl

lemma relab_poly {e : Site3D ≃ Site3D} (he : Hop e) (ω : Config3D) (P : Polynomial ℝ) (ψ : Hilb3D) :
    relab e (Polynomial.aeval (ham3D σ ω) P ψ) = Polynomial.aeval (ham3D σ (relabC e ω)) P (relab e ψ) := by
  induction P using Polynomial.induction_on' generalizing ψ with
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact (map_add (relab e) _ _).trans (congrArg₂ _ (hP ψ) (hQ ψ))
  | monomial n a =>
    have h : ∀ ψ, relab e (((ham3D σ ω) ^ n) ψ) = ((ham3D σ (relabC e ω)) ^ n) (relab e ψ) := by
      induction n with
      | zero => intro ψ; rfl
      | succ n ih =>
        intro ψ
        rw [pow_succ', pow_succ']
        exact (relab_ham he ω _).trans (congrArg _ (ih ψ))
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def]
    have h2 : ∀ (A : Op3D) (φ : Hilb3D), (a • A) φ = (a : ℂ) • A φ := fun A φ => by
      change a • A φ = _
      exact (Complex.coe_smul a _).symm
    rw [h2, h2, map_smul, h ψ]

lemma relab_cfc {e : Site3D ≃ Site3D} (he : Hop e) (ω : Config3D) {f : ℝ → ℝ} (hf : Continuous f) (ψ : Hilb3D) :
    relab e (cfc f (ham3D σ ω) ψ) = cfc f (ham3D σ (relabC e ω)) (relab e ψ) := by
  refine eq_of_forall_le (C := 2 * ‖ψ‖) (by positivity) fun ε hε => ?_
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-(6 + |σ|)) (6 + |σ|) f hf.continuousOn _ hε
  have h1 := norm_cfc_sub_poly_le σ hf P hε.le hP ω ψ
  have h2 := norm_cfc_sub_poly_le σ hf P hε.le hP (relabC e ω) (relab e ψ)
  rw [← relab_poly he ω P ψ, LinearIsometry.norm_map] at h2
  rw [← LinearIsometry.norm_map (relab e), map_sub] at h1
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (relab e (Polynomial.aeval (ham3D σ ω) P ψ)) _
    _ ≤ ε * ‖ψ‖ + ε * ‖ψ‖ := add_le_add h1 (by rw [norm_sub_rev]; exact h2)
    _ = _ := by ring

theorem relab_cfcC {e : Site3D ≃ Site3D} (he : Hop e) (ω : Config3D) {g : ℝ → ℂ} (hg : Continuous g) (ψ : Hilb3D) :
    relab e (cfcC g (ham3D σ ω) ψ) = cfcC g (ham3D σ (relabC e ω)) (relab e ψ) := by
  have h1 := relab_cfc (σ := σ) he ω (Complex.continuous_re.comp hg) ψ
  have h2 := relab_cfc (σ := σ) he ω (Complex.continuous_im.comp hg) ψ
  have h3 := map_add (relab e) (cfc (fun t => (g t).re) (ham3D σ ω) ψ)
    (Complex.I • cfc (fun t => (g t).im) (ham3D σ ω) ψ)
  rw [map_smul] at h3
  exact h3.trans (congrArg₂ _ h1 (congrArg _ h2))

lemma measurePreserving_relabC (e : Site3D ≃ Site3D) :
    MeasurePreserving (relabC e) bernoulliMeasure3D bernoulliMeasure3D := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : Site3D => Bool)
    (μ := fun _ : Site3D => bernoulliHalf) e
  have e1 : (relabC e) = MeasurableEquiv.piCongrLeft (fun _ : Site3D => Bool) e := by
    funext ω x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [relabC, Equiv.symm_apply_apply]
    exact (Equiv.piCongrLeft_apply_apply (P := fun _ : Site3D => Bool) e ω y).symm
  refine ⟨measurable_pi_iff.2 fun x => measurable_pi_apply (e.symm x), ?_⟩
  rw [e1]; exact h

lemma hop_add (v : Site3D) : Hop (Equiv.addRight v) := by
  intro f x
  refine Finset.sum_congr rfl fun k _ => congrArg f ?_
  simp only [Equiv.addRight_symm, Equiv.coe_addRight]; abel

end

end Anderson3D.Diffu
