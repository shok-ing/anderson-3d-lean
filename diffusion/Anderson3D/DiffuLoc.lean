import Anderson3D.DiffuTop

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: local fields

`Loc β`: the field `β` is bounded on retained pairs and close in first mean to functions of the energy and the environment,
measurable, and continuous in the environment.
The class contains the coordinate `p`, the final mask, the damping and the true signs, and is closed under sums, products,
conjugation and shifts. `top_loc`: response of the final kernel to `ψ β`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section


/-- Interpolation: a bounded field that is small in mean is small in square mean. -/
lemma nrm_le_sqrt {L : ℕ} [NeZero L] {f : Torus3D L → ℂ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) : nrm L f ≤ √(B * avg L fun x => ‖f x‖) := by
  rw [nrm_torus, ← avg_smul]
  exact Real.sqrt_le_sqrt (avg_mono fun x => by rw [sq]; exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _))

lemma avg_le_nrm {L : ℕ} [NeZero L] (f : Torus3D L → ℂ) : avg L (fun x => ‖f x‖) ≤ nrm L f := by
  have h := norm_cavg_mul_le (L := L) (fun _ => 1) (fun x => ((‖f x‖ : ℝ) : ℂ))
  simp only [one_mul, norm_one, one_pow, avg_const, Real.sqrt_one, Complex.norm_real, norm_norm] at h
  rw [cavg_ofReal, Complex.norm_real] at h
  exact (le_abs_self _).trans h

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

/-- Local fields. -/
def Loc (R : RunData σ u v) (β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ) : Prop :=
  ∃ B, 0 ≤ B ∧ (∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ‖β n z.1 z.2 x‖ ≤ B) ∧ ∃ b : ℕ → ℝ → C(R.Env, ℂ),
    (∀ s, Measurable fun q : ℝ × R.Env => b s q.1 q.2) ∧ (∀ s E y, ‖b s E y‖ ≤ B) ∧
    R.Van fun s n ω E => nrm (R.L n) fun x => β n ω E x - b s E (R.X n ω E x)

/-- Coordinatewise truncation of a continuous function. -/
def clampC {Env : Type*} [TopologicalSpace Env] (B : ℝ) (b : C(Env, ℂ)) : C(Env, ℂ) :=
  ⟨fun y => ((max (-B) (min B (b y).re) : ℝ) : ℂ) + ((max (-B) (min B (b y).im) : ℝ) : ℂ) * Complex.I, by fun_prop⟩

lemma clampC_apply {Env : Type*} [TopologicalSpace Env] (B : ℝ) (b : C(Env, ℂ)) (y : Env) : clampC B b y = clamp B (b y) := by
  apply Complex.ext <;> simp [clampC, clamp]

lemma measurable_clamp (B : ℝ) : Measurable (clamp B) := by
  have e : clamp B = fun z => ((max (-B) (min B z.re) : ℝ) : ℂ) + ((max (-B) (min B z.im) : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [clamp]
  rw [e]; fun_prop

/-- The approximants may be truncated. -/
lemma Loc.of {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ‖β n z.1 z.2 x‖ ≤ B)
    {b : ℕ → ℝ → C(R.Env, ℂ)} (hbm : ∀ s, Measurable fun q : ℝ × R.Env => b s q.1 q.2)
    (h : R.Van fun s n ω E => nrm (R.L n) fun x => β n ω E x - b s E (R.X n ω E x)) : R.Loc β := by
  refine ⟨2 * B, by positivity, hβ.mono fun n hβ z hz x => (hβ z hz x).trans (by linarith), fun s E => clampC B (b s E), fun s => ?_, fun s E y => ?_, h.mono ?_⟩
  · simp only [clampC_apply]; exact (measurable_clamp B).comp (hbm s)
  · rw [clampC_apply]
    obtain ⟨h1, h2⟩ := clamp_mem hB (b s E y)
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  · refine Eventually.of_forall fun s => hβ.mono fun n hβ z hz => nrm_mono fun x => ?_
    rw [clampC_apply]
    have h1 := norm_clamp_sub B (β n z.1 z.2 x) (b s z.2 (R.X n z.1 z.2 x))
    rw [clamp_of_mem ((Complex.abs_re_le_norm _).trans (hβ z hz x)) ((Complex.abs_im_le_norm _).trans (hβ z hz x))] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

lemma Loc.congr {β γ : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (h : R.Loc β) (hg : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, γ n z.1 z.2 x = β n z.1 z.2 x) : R.Loc γ := by
  obtain ⟨B, h1, h2, b, hm, h3, h4⟩ := h
  refine ⟨B, h1, ?_, b, hm, h3, h4.mono ?_⟩
  · filter_upwards [h2, hg] with n h2 hg z hz x
    rw [hg z hz]; exact h2 z hz x
  · exact Eventually.of_forall fun s => hg.mono fun n hg z hz => le_of_eq (by simp only [hg z hz])

lemma Loc.env (hB : R.Basic) (b : C(R.Env, ℂ)) : R.Loc fun n ω E x => b (R.X n ω E x) := by
  refine ⟨‖b‖, norm_nonneg _, Eventually.of_forall fun n z _ x => b.norm_coe_le_norm _, fun _ _ => b, fun _ => b.continuous.measurable.comp measurable_snd, fun _ _ y => b.norm_coe_le_norm y, ?_⟩
  refine (Van.det hB (a := fun _ => 0) tendsto_const_nhds).mono (Eventually.of_forall fun s => Eventually.of_forall fun n z hz => ?_)
  simp only [sub_self]; exact nrm_zero.le

lemma Loc.const (hB : R.Basic) (a : ℂ) : R.Loc fun _ _ _ _ => a := (Loc.env hB (ContinuousMap.const _ a))

/-- Bounded measurable functions of the energy. -/
lemma Loc.ofE (hB : R.Basic) {Y : ℝ → ℂ} (hY : Measurable Y) {B : ℝ} (hYB : ∀ E, ‖Y E‖ ≤ B) : R.Loc fun _ _ E _ => Y E := by
  refine ⟨B, (norm_nonneg _).trans (hYB 0), Eventually.of_forall fun n z _ x => hYB _, fun _ E => ContinuousMap.const _ (Y E), fun _ => hY.comp measurable_fst,
    fun _ E y => hYB E, ?_⟩
  refine (Van.det hB (a := fun _ => 0) tendsto_const_nhds).mono (Eventually.of_forall fun s => Eventually.of_forall fun n z hz => ?_)
  simp only [ContinuousMap.const_apply, sub_self]; exact nrm_zero.le

lemma Loc.add {β γ : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (h : R.Loc β) (k : R.Loc γ) : R.Loc fun n ω E x => β n ω E x + γ n ω E x := by
  obtain ⟨B, h1, h2, b, hm, h3, h4⟩ := h
  obtain ⟨B', k1, k2, b', km, k3, k4⟩ := k
  refine ⟨B + B', by positivity, (h2.and k2).mono fun n hk z hz x => (norm_add_le _ _).trans (add_le_add (hk.1 z hz x) (hk.2 z hz x)), fun s E => b s E + b' s E,
    fun s => (hm s).add (km s), fun s E y => (norm_add_le _ _).trans (add_le_add (h3 s E y) (k3 s E y)), (h4.add k4).mono ?_⟩
  refine Eventually.of_forall fun s => Eventually.of_forall fun n z hz => le_trans (le_of_eq ?_) (nrm_add _ _)
  congr 1; funext x; simp only [Pi.add_apply, ContinuousMap.add_apply]; ring

lemma nrm_mul_diff {L : ℕ} [NeZero L] {f g f' g' : Torus3D L → ℂ} {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hf : ∀ x, ‖f x‖ ≤ B) (hg : ∀ x, ‖g' x‖ ≤ B') :
    nrm L (fun x => f x * g x - f' x * g' x) ≤ B * nrm L (fun x => g x - g' x) + B' * nrm L (fun x => f x - f' x) := by
  have e : (fun x => f x * g x - f' x * g' x) = (fun x => f x * (g x - g' x)) + fun x => g' x * (f x - f' x) := by funext x; simp only [Pi.add_apply]; ring
  rw [e]
  refine (nrm_add _ _).trans (add_le_add ?_ ?_)
  · exact nrm_mul_le hB fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)
  · exact nrm_mul_le hB' fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)

lemma Loc.mul {β γ : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (h : R.Loc β) (k : R.Loc γ) : R.Loc fun n ω E x => β n ω E x * γ n ω E x := by
  obtain ⟨B, h1, h2, b, hm, h3, h4⟩ := h
  obtain ⟨B', k1, k2, b', km, k3, k4⟩ := k
  refine ⟨B * B', by positivity, (h2.and k2).mono fun n hk z hz x => by rw [norm_mul]; exact mul_le_mul (hk.1 z hz x) (hk.2 z hz x) (norm_nonneg _) h1, fun s E => b s E * b' s E,
    fun s => (hm s).mul (km s), fun s E y => by rw [ContinuousMap.mul_apply, norm_mul]; exact mul_le_mul (h3 s E y) (k3 s E y) (norm_nonneg _) h1, ((k4.smul h1).add (h4.smul k1)).mono ?_⟩
  exact Eventually.of_forall fun s => h2.mono fun n h2 z hz => nrm_mul_diff h1 k1 (h2 z hz) fun x => k3 s _ _

lemma Loc.conj {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (h : R.Loc β) : R.Loc fun n ω E x => conj (β n ω E x) := by
  obtain ⟨B, h1, h2, b, hm, h3, h4⟩ := h
  refine ⟨B, h1, h2.mono fun n h2 z hz x => by rw [RCLike.norm_conj]; exact h2 z hz x, fun s E => ⟨fun y => conj (b s E y), by fun_prop⟩,
    fun s => Complex.continuous_conj.measurable.comp (hm s), fun s E y => by change ‖conj (b s E y)‖ ≤ B; rw [RCLike.norm_conj]; exact h3 s E y, h4.mono ?_⟩
  refine Eventually.of_forall fun s => Eventually.of_forall fun n z hz => nrm_mono fun x => ?_
  change ‖conj (β n z.1 z.2 x) - conj (b s _ _)‖ ≤ _
  rw [← map_sub, RCLike.norm_conj]

lemma Loc.smul (hB : R.Basic) {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (h : R.Loc β) (a : ℂ) : R.Loc fun n ω E x => a * β n ω E x := (Loc.const hB a).mul h

lemma Loc.sub (hB : R.Basic) {β γ : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (h : R.Loc β) (k : R.Loc γ) : R.Loc fun n ω E x => β n ω E x - γ n ω E x :=
  (h.add (k.smul hB (-1))).congr (Eventually.of_forall fun n z _ x => by ring)

lemma Loc.sum (hB : R.Basic) {ι : Type*} (t : Finset ι) {β : ι → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (h : ∀ i ∈ t, R.Loc (β i)) :
    R.Loc fun n ω E x => ∑ i ∈ t, β i n ω E x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Loc.const hB 0
  | insert a t ha ih =>
    have := (h a (Finset.mem_insert_self a t)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using this

lemma nrm_shift {L : ℕ} [NeZero L] (f : Torus3D L → ℂ) (w : Torus3D L) : nrm L (fun x => f (x + w)) = nrm L f := by
  rw [nrm, nrm]
  congr 2
  exact Equiv.sum_comp (Equiv.addRight w) fun x => ‖f x‖ ^ 2

lemma Loc.shift (hP : R.Prefix δ) {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (h : R.Loc β) (w : Site3D) :
    R.Loc fun n ω E x => β n ω E (x + projTorus (R.L n) w) := by
  obtain ⟨B, h1, h2, b, hm, h3, h4⟩ := h
  refine ⟨B, h1, h2.mono fun n h2 z hz x => h2 z hz _, fun s E => shC w (b s E),
    fun s => (hm s).comp (measurable_fst.prodMk ((continuous_const_vadd w).measurable.comp measurable_snd)), fun s E y => h3 s E _, h4.mono ?_⟩
  refine Eventually.of_forall fun s => Eventually.of_forall fun n z hz => le_of_eq ?_
  rw [← nrm_shift (fun x => β n z.1 z.2 x - b s z.2 (R.X n z.1 z.2 x)) (projTorus (R.L n) w)]
  congr 1; funext x
  rw [hP.equivar]; rfl

/-- From a bound in mean to `Loc`. -/
lemma Loc.of_avg (hBs : R.Basic) {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ‖β n z.1 z.2 x‖ ≤ B)
    {b : ℕ → ℝ → C(R.Env, ℂ)} (hbm : ∀ s, Measurable fun q : ℝ × R.Env => b s q.1 q.2)
    (h : R.Van fun s n ω E => avg (R.L n) fun x => ‖β n ω E x - b s E (R.X n ω E x)‖) : R.Loc β := by
  refine Loc.of hB hβ (b := fun s E => clampC B (b s E)) (fun s => by simp only [clampC_apply]; exact (measurable_clamp B).comp (hbm s)) ?_
  refine ((h.smul (show 0 ≤ 3 * B by positivity)).sqrt hBs).mono (Eventually.of_forall fun s => hβ.mono fun n hβ z hz => ?_)
  have h0 : ∀ x, ‖β n z.1 z.2 x - clampC B (b s z.2) (R.X n z.1 z.2 x)‖ ≤ ‖β n z.1 z.2 x - b s z.2 (R.X n z.1 z.2 x)‖ := fun x => by
    rw [clampC_apply]
    have h1 := norm_clamp_sub B (β n z.1 z.2 x) (b s z.2 (R.X n z.1 z.2 x))
    rw [clamp_of_mem ((Complex.abs_re_le_norm _).trans (hβ z hz x)) ((Complex.abs_im_le_norm _).trans (hβ z hz x))] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  refine (nrm_le_sqrt (B := 3 * B) fun x => ?_).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (avg_mono h0) (by positivity)))
  rw [clampC_apply]
  obtain ⟨h1, h2⟩ := clamp_mem hB (b s z.2 (R.X n z.1 z.2 x))
  refine (norm_sub_le _ _).trans ?_
  have := (Complex.norm_le_abs_re_add_abs_im (clamp B (b s z.2 (R.X n z.1 z.2 x)))).trans (add_le_add h1 h2)
  linarith [hβ z hz x]

/-- `Loc` from approximation by local fields. -/
lemma Loc.of_van {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ‖β n z.1 z.2 x‖ ≤ B)
    {γ : ℕ → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hγ : ∀ᶠ s in atTop, R.Loc (γ s))
    (h : R.Van fun s n ω E => nrm (R.L n) fun x => β n ω E x - γ s n ω E x) : R.Loc β := by
  have key : ∀ ε > 0, ∃ b : ℝ → C(R.Env, ℂ), (Measurable fun q : ℝ × R.Env => b q.1 q.2) ∧ ∀ᶠ n in atTop, R.MeanLe n (fun ω E => nrm (R.L n) fun x => β n ω E x - b E (R.X n ω E x)) ε := fun ε hε => by
    obtain ⟨s, h1, h2⟩ := ((h (ε / 2) (by positivity)).and hγ).exists
    obtain ⟨-, -, -, b, hm, -, h3⟩ := h2
    obtain ⟨s', h4⟩ := (h3 (ε / 2) (by positivity)).exists
    refine ⟨b s', hm s', ?_⟩
    filter_upwards [h1, h4] with n h5 h6
    refine (h5.add h6 (by positivity) (by positivity)).mono (fun z _ => ?_) (by linarith)
    exact nrm_sub_le (β n z.1 z.2) (γ s n z.1 z.2) fun x => b s' z.2 (R.X n z.1 z.2 x)
  choose! b hbm hb using key
  refine Loc.of hB hβ (b := fun s => b (1 / ((s : ℝ) + 1))) (fun s => hbm _ (by positivity)) fun ε hε => ?_
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)] with s hs
  filter_upwards [hb (1 / ((s : ℝ) + 1)) (by positivity)] with n hn
  exact hn.mono (fun _ _ => le_rfl) hs.le

/-- `Loc` from uniform approximation by local fields. -/
lemma Loc.of_unif (hBs : R.Basic) {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ‖β n z.1 z.2 x‖ ≤ B)
    (h : ∀ ε > 0, ∃ γ, R.Loc γ ∧ ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ‖β n z.1 z.2 x - γ n z.1 z.2 x‖ ≤ ε) : R.Loc β := by
  choose! γ h1 h2 using h
  refine Loc.of_van hB hβ (γ := fun s => γ (1 / ((s : ℝ) + 1))) (Eventually.of_forall fun s => h1 _ (by positivity)) ?_
  refine (Van.det hBs (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mono (Eventually.of_forall fun s => ?_)
  filter_upwards [h2 (1 / ((s : ℝ) + 1)) (by positivity)] with n hn z hz
  exact nrm_torus_le (by positivity) (hn z hz)

/-- The mark of `p` is close to the final `p`. -/
lemma pS_van (h : R.Ctx c C θ e δ) : R.Van fun s n ω E => avg (R.L n) fun x => |R.pS h.c0 s (R.X n ω E x) - (R.fin n ω E).p x| := by
  have hP : 0 ≤ C / c := (div_pos h.C0 h.c0).le
  refine (((Van.det h.bs (tl_lim (e := e))).add (rem_van h)).smul hP).mono (Eventually.of_forall fun s => ?_)
  filter_upwards [h.pr.marks s, h.bs.M_lim.eventually_ge_atTop s] with n h1 h2 z hz
  have hM := mark_rec h.rc h.pr n h2 hz (h1 z hz)
  have h3 : ∀ x, |R.pS h.c0 s (R.X n z.1 z.2 x) - (R.fin n z.1 z.2).p x| ≤ C / c * (tl e s +
      if x ∈ (R.st n s z.1 z.2).D ∧ x ∉ (R.fin n z.1 z.2).D then 1 else 0) := fun x => by
    have e1 : R.pS h.c0 s (R.X n z.1 z.2 x) = (R.st n s z.1 z.2).p x := hM.pM_eq h.c0 x
    rw [e1]; exact p_change h.rc h.c0 h.e0 h.es h2 hz x
  refine (avg_mono h3).trans (le_of_eq ?_)
  rw [avg_smul, avg_add, avg_const]; rfl

/-- `p` is local. -/
lemma Loc.p (h : R.Ctx c C θ e δ) : R.Loc fun n ω E x => ((R.fin n ω E).p x : ℂ) := by
  refine Loc.of_avg h.bs (B := C / c) (div_pos h.C0 h.c0).le (Eventually.of_forall fun n z hz x => ?_) (b := fun s _ => ⟨fun y => (R.pS h.c0 s y : ℂ), by fun_prop⟩)
    (fun s => Complex.measurable_ofReal.comp ((R.pS h.c0 s).continuous.measurable.comp measurable_snd))
    ((pS_van h).mono (Eventually.of_forall fun s => Eventually.of_forall fun n z hz => le_of_eq ?_))
  · rw [Complex.norm_real, Real.norm_of_nonneg (h.pf hz x).1]; exact (h.pf hz x).2
  · congr 1; funext x
    change ‖(((R.fin n z.1 z.2).p x : ℝ) : ℂ) - ((R.pS h.c0 s (R.X n z.1 z.2 x) : ℝ) : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

/-- The final mask is local. -/
lemma Loc.mask (h : R.Ctx c C θ e δ) : R.Loc fun n ω E x => if x ∈ (R.fin n ω E).D then 1 else 0 := by
  refine Loc.of_avg h.bs (B := 1) zero_le_one (Eventually.of_forall fun n z _ x => by split_ifs <;> simp) (b := fun s _ => ⟨fun y => (R.mD s y : ℂ), by fun_prop⟩)
    (fun s => Complex.measurable_ofReal.comp ((R.mD s).continuous.measurable.comp measurable_snd))
    ((rem_van h).mono (Eventually.of_forall fun s => ?_))
  filter_upwards [h.pr.marks s, h.bs.M_lim.eventually_ge_atTop s] with n h1 h2 z hz
  refine avg_mono fun x => ?_
  change ‖(if x ∈ (R.fin n z.1 z.2).D then (1 : ℂ) else 0) - ((R.mD s (R.X n z.1 z.2 x) : ℝ) : ℂ)‖ ≤ _
  rw [(h1 z hz x).1]
  have h3 : x ∈ (R.fin n z.1 z.2).D → x ∈ (R.st n s z.1 z.2).D := fun hx => D_anti h.rc h2 le_rfl hz hx
  by_cases a1 : x ∈ (R.fin n z.1 z.2).D
  · simp [a1, h3 a1]
  · by_cases a2 : x ∈ (R.st n s z.1 z.2).D <;> simp [a1, a2]

lemma δ_van (h : R.Ctx c C θ e δ) {f : ℕ → ℕ → R.Ω → ℝ → ℝ} (hf : ∀ s, ∀ᶠ n in atTop, R.MeanLe n (f s n) (δ s)) : R.Van f := fun ε hε => by
  filter_upwards [h.pr.δ_lim.eventually (gt_mem_nhds hε)] with s hs
  filter_upwards [hf s] with n hn
  exact hn.mono (fun _ _ => le_rfl) hs.le

/-- The final damping is local. -/
lemma Loc.W (h : R.Ctx c C θ e δ) {pr : ℕ → ℝ} (hE : R.Endpoint C pr) : R.Loc fun n ω E x => R.W n ω E x :=
  Loc.of_avg h.bs h.C0.le (Eventually.of_forall hE.W_le) (b := fun s _ => R.mW s)
    (fun s => (R.mW s).continuous.measurable.comp measurable_snd) (δ_van h h.pr.W_approx)

/-- The true signs are local. -/
lemma Loc.V (h : R.Ctx c C θ e δ) : R.Loc fun n ω _ x => (signVal (R.sgn n ω x) : ℂ) := by
  refine Loc.of_avg h.bs (B := 1) zero_le_one (Eventually.of_forall fun n z _ x => ?_) (b := fun s _ => ⟨fun y => (R.mV s y : ℂ), by fun_prop⟩)
    (fun s => Complex.measurable_ofReal.comp ((R.mV s).continuous.measurable.comp measurable_snd))
    ((δ_van h h.pr.V_approx).mono (Eventually.of_forall fun s => Eventually.of_forall fun n z hz => le_of_eq ?_))
  · cases R.sgn n z.1 x <;> simp [signVal]
  · congr 1; funext x
    change ‖((signVal (R.sgn n z.1 x) : ℝ) : ℂ) - ((R.mV s (R.X n z.1 z.2 x) : ℝ) : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

variable {k : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (R.L n) → ℂ} {ep : ℕ → Site3D → ℂ}

/-- Inverse of the denominator at stage `s`. -/
def aS (R : RunData σ u v) (C θ : ℝ) (hc : 0 < c) (k : Fin 3 → ℝ) (s : ℕ) (E : ℝ) : ℝ := (R.muE C hc s E + R.kE C θ s k E)⁻¹

lemma aS_mem (h : R.Ctx c C θ e δ) (s : ℕ) (E : ℝ) : 0 < R.aS C θ h.c0 k s E ∧ R.aS C θ h.c0 k s E ≤ (m0 c C)⁻¹ := by
  have h1 : m0 c C ≤ R.muE C h.c0 s E + R.kE C θ s k E := by
    have := muE_pos h s E; have := kE_nonneg (R := R) (C := C) (θ := θ) s k E; linarith
  exact ⟨inv_pos.2 (h.m0_pos.trans_le h1), inv_anti₀ h.m0_pos h1⟩

lemma aS_meas (h : R.Ctx c C θ e δ) (s : ℕ) : Measurable (R.aS C θ h.c0 k s) := ((muE_meas h s).add (kE_meas h s k)).inv

/-- **Response to a local profile, amplitude of stage `s`.** -/
theorem top_loc (h : R.Ctx c C θ e δ) (hψ : R.PhaseT k ψ ep) {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hβ : R.Loc β) :
    R.Van fun s n ω E => nrm (R.L n) fun x => rapp ((R.fin n ω E).F (R.T n)) (fun y => ψ n y * β n ω E y) x -
      (R.aS C θ h.c0 k s E * cavg (R.L n) fun y => ((R.fin n ω E).p y : ℂ) * β n ω E y) * (ψ n x * (R.fin n ω E).p x) := by
  obtain ⟨B, h1, h2, b, hm', h3, h4⟩ := hβ
  have hP : 0 ≤ C / c := (div_pos h.C0 h.c0).le
  have hm := h.m0_pos
  have hK : 0 ≤ (m0 c C)⁻¹ * (C / c) := by positivity
  refine (((top_mean h hψ h1 hm' h3).add (h4.smul zero_le_two)).add ((((pS_van h).smul h1).add (h4.smul hP)).smul hK)).mono
    (Eventually.of_forall fun s => Eventually.of_forall fun n z hz => ?_)
  obtain ⟨ha0, ha1⟩ := aS_mem (k := k) h s z.2
  set ν := cavg (R.L n) (fun y => (R.pS h.c0 s (R.X n z.1 z.2 y) : ℂ) * b s z.2 (R.X n z.1 z.2 y)) with hν
  set ν' := cavg (R.L n) (fun y => ((R.fin n z.1 z.2).p y : ℂ) * β n z.1 z.2 y) with hν'
  have e1 : (fun x => rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * β n z.1 z.2 y) x -
      (R.aS C θ h.c0 k s z.2 * ν') * (ψ n x * (R.fin n z.1 z.2).p x)) =
      (R.topErr C θ h.c0 k ψ (b s) s n (z.1, z.2) + fun x => rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * (β n z.1 z.2 y - b s z.2 (R.X n z.1 z.2 y))) x) +
        fun x => (R.aS C θ h.c0 k s z.2 * (ν - ν')) * (ψ n x * (R.fin n z.1 z.2).p x) := by
    funext x
    have e2 : rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * (β n z.1 z.2 y - b s z.2 (R.X n z.1 z.2 y))) x =
        rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * β n z.1 z.2 y) x - rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * b s z.2 (R.X n z.1 z.2 y)) x := by
      simp only [rapp, mul_sub, Finset.sum_sub_distrib]
    simp only [Pi.add_apply, topErr, e2, ← hν]
    rw [aS]; push_cast; ring
  rw [e1]
  refine (nrm_add _ _).trans (add_le_add ((nrm_add _ _).trans (add_le_add le_rfl ?_)) ?_)
  · refine (nrm_F h hz _).trans (mul_le_mul_of_nonneg_left (nrm_mono fun x => ?_) zero_le_two)
    rw [norm_mul, hψ.norm_one, one_mul]
  · have h5 : ‖ν - ν'‖ ≤ B * avg (R.L n) (fun x => |R.pS h.c0 s (R.X n z.1 z.2 x) - (R.fin n z.1 z.2).p x|) +
        C / c * nrm (R.L n) (fun x => β n z.1 z.2 x - b s z.2 (R.X n z.1 z.2 x)) := by
      have e3 : ν - ν' = cavg (R.L n) (fun y => ((R.pS h.c0 s (R.X n z.1 z.2 y) - (R.fin n z.1 z.2).p y : ℝ) : ℂ) * b s z.2 (R.X n z.1 z.2 y)) -
          cavg (R.L n) (fun y => ((R.fin n z.1 z.2).p y : ℂ) * (β n z.1 z.2 y - b s z.2 (R.X n z.1 z.2 y))) := by
        rw [hν, hν', ← cavg_sub, ← cavg_sub]; congr 1; funext y; push_cast; ring
      rw [e3]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_cavg_le _).trans ?_
        rw [← avg_smul]
        refine avg_mono fun x => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (h3 s _ _) (abs_nonneg _)
      · refine norm_cavg_le_nrm hP fun x => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (h.pf hz x).1]; exact (h.pf hz x).2
    refine nrm_torus_le (mul_nonneg hK ((norm_nonneg _).trans h5)) fun x => ?_
    rw [norm_mul, norm_mul, norm_mul, hψ.norm_one, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg (h.pf hz x).1]
    calc _ ≤ (m0 c C)⁻¹ * (B * avg (R.L n) (fun x => |R.pS h.c0 s (R.X n z.1 z.2 x) - (R.fin n z.1 z.2).p x|) +
          C / c * nrm (R.L n) (fun x => β n z.1 z.2 x - b s z.2 (R.X n z.1 z.2 x))) * (C / c) :=
          mul_le_mul (mul_le_mul ha1 h5 (norm_nonneg _) (by positivity)) (h.pf hz x).2 (h.pf hz x).1 (mul_nonneg (by positivity) ((norm_nonneg _).trans h5))
      _ = _ := by ring

end RunData

end

end Anderson3D.Diffu
