import Anderson3D.DiffuLoc

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: homogenization theorem

`homogenization`: there are a deterministic mass `μ(E)` and a deterministic symmetric matrix `A(E)`, measurable in the
energy, with `|k|² / (8 θ C) ≤ k·A k ≤ |k|² / (c θ)` for almost every energy, such that for every slow plane wave `ψ` of
rescaled frequency `k` and every local field `β`
`F (ψ β) = ψ p · ⟨p β⟩ / (μ + k·A k) + o(1)` in first mean.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal InnerProductSpace

noncomputable section

lemma abs_avg_le {L : ℕ} [NeZero L] (f : Torus3D L → ℝ) : |avg L f| ≤ avg L fun x => |f x| := by
  rw [avg, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Quadratic form of a matrix. -/
def qf (M : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, k i * k j * M i j

/-- Basis frequencies. -/
def eb (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

lemma sum_eb (k : Fin 3 → ℝ) : k = ∑ i, k i • eb i := by
  funext j; simp [eb, Finset.sum_apply, Pi.single_apply]

section

variable {Env : Type*} [TopologicalSpace Env] [CompactSpace Env] [T2Space Env] [SecondCountableTopology Env] [MeasurableSpace Env] [BorelSpace Env]
  [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env] {μ : Measure Env} [IsFiniteMeasure μ]

/-- The frozen coefficient is a quadratic form. -/
lemma kap_quad (hμ : ErgodicLaw μ) (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (k : Fin 3 → ℝ) :
    kap hμ F c k = qf (fun i j => (kap hμ F c (eb i + eb j) - kap hμ F c (eb i) - kap hμ F c (eb j)) / 2) k := by
  have h1 : ∀ i j, (kap hμ F c (eb i + eb j) - kap hμ F c (eb i) - kap hμ F c (eb j)) / 2 = (⟪rv hμ F c (eb i), rv hμ F c (eb j)⟫_ℂ).re := fun i j => by
    have h := norm_add_sq (𝕜 := ℂ) (rv hμ F c (eb i)) (rv hμ F c (eb j))
    rw [kap, kap, kap, rv_add, h]
    simp only [RCLike.re_to_complex]
    ring
  have h2 : rv hμ F c k = ∑ i, ((k i : ℝ) : ℂ) • rv hμ F c (eb i) := by
    conv_lhs => rw [sum_eb k, Fin.sum_univ_three, rv_add, rv_add, rv_smul, rv_smul, rv_smul]
    rw [Fin.sum_univ_three]
  have h3 : ((kap hμ F c k : ℝ) : ℂ) = ∑ i, ∑ j, ((k i * k j : ℝ) : ℂ) * ⟪rv hμ F c (eb i), rv hμ F c (eb j)⟫_ℂ := by
    have : ((kap hμ F c k : ℝ) : ℂ) = ⟪rv hμ F c k, rv hμ F c k⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K, kap]; push_cast; rfl
    rw [this, h2, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
  have h4 := congrArg Complex.re h3
  rw [Complex.ofReal_re, Complex.re_sum] at h4
  rw [h4]; unfold qf
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul, ← h1]

end

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

lemma kE_quad (h : R.Ctx c C θ e δ) (s : ℕ) (k : Fin 3 → ℝ) (E : ℝ) :
    R.kE C θ s k E = qf (fun i j => (R.kE C θ s (eb i + eb j) E - R.kE C θ s (eb i) E - R.kE C θ s (eb j) E) / 2) k := by
  have := h.pr.markov
  by_cases hE : E ∈ Ioo u v
  · have hμ := h.pr.ergodic E hE
    have e1 : ∀ k, R.kE C θ s k E = kap hμ (R.Fs C θ s) (R.cS s) k := fun k => kapE_eq h.pr hE hμ _ _ _
    simp only [e1]; exact kap_quad hμ _ _ k
  · have e1 : ∀ k, R.kE C θ s k E = 0 := fun k => by rw [kE, kapE, dite_eq_right fun h => hE h.1]
    simp [e1, qf]

/-! ### Null sequences of functions of the energy -/

/-- `∫ f_s → 0` over the window. -/
def Dz (R : RunData σ u v) (f : ℕ → ℝ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ s in atTop, R.win (f s) ≤ ENNReal.ofReal ε

lemma win_mono_ae {f g : ℝ → ℝ} (h : ∀ᵐ E ∂(volume.restrict (Ioo u v)), f E ≤ g E) : R.win f ≤ R.win g :=
  lintegral_mono_ae (h.mono fun _ h => ENNReal.ofReal_le_ofReal h)

lemma Dz.mono {f g : ℕ → ℝ → ℝ} (h : R.Dz f) (hg : ∀ s, ∀ᵐ E ∂(volume.restrict (Ioo u v)), g s E ≤ f s E) : R.Dz g := fun ε hε => by
  filter_upwards [h ε hε] with s hs
  exact (win_mono_ae (hg s)).trans hs

lemma Dz.add {f g : ℕ → ℝ → ℝ} (h : R.Dz f) (k : R.Dz g) (hf : ∀ s, Measurable (f s)) (h0 : ∀ s E, 0 ≤ f s E) (k0 : ∀ s E, 0 ≤ g s E) :
    R.Dz fun s E => f s E + g s E := fun ε hε => by
  filter_upwards [h (ε / 2) (by positivity), k (ε / 2) (by positivity)] with s h1 h2
  rw [win_add (hf s) (h0 s) (k0 s)]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

lemma Dz.smul {f : ℕ → ℝ → ℝ} (h : R.Dz f) (hf : ∀ s, Measurable (f s)) {a : ℝ} (ha : 0 ≤ a) : R.Dz fun s E => a * f s E := fun ε hε => by
  filter_upwards [h (ε / (a + 1)) (by positivity)] with s hs
  have e1 : R.win (fun E => a * f s E) = ENNReal.ofReal a * R.win (f s) := by
    simp only [win, ENNReal.ofReal_mul ha]
    exact lintegral_const_mul _ (hf s).ennreal_ofReal
  rw [e1]
  refine (mul_le_mul_right hs _).trans ?_
  rw [← ENNReal.ofReal_mul ha]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

lemma Dz.sum {ι : Type*} (t : Finset ι) {f : ι → ℕ → ℝ → ℝ} (h : ∀ i, R.Dz (f i)) (hf : ∀ i s, Measurable (f i s)) (h0 : ∀ i s E, 0 ≤ f i s E) :
    R.Dz fun s E => ∑ i ∈ t, f i s E := by
  classical
  induction t using Finset.induction_on with
  | empty => intro ε _; exact Eventually.of_forall fun s => by simp [win]
  | insert a t ha ih =>
    have := (h a).add ih (hf a) (h0 a) fun s E => Finset.sum_nonneg fun i _ => h0 i s E
    simpa only [Finset.sum_insert ha] using this

/-- A nonnegative function below a null sequence vanishes. -/
lemma Dz.ae_zero {f : ℕ → ℝ → ℝ} (h : R.Dz f) {g : ℝ → ℝ} (hg : Measurable g) (hfg : ∀ s, ∀ᵐ E ∂(volume.restrict (Ioo u v)), g E ≤ f s E) :
    ∀ᵐ E ∂(volume.restrict (Ioo u v)), g E ≤ 0 := by
  have h1 : R.win g = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    obtain ⟨s, hs⟩ := (h ε (by exact_mod_cast hε)).exists
    rw [ENNReal.ofReal_coe_nnreal] at hs
    exact (win_mono_ae (hfg s)).trans hs
  rw [win, lintegral_eq_zero_iff hg.ennreal_ofReal] at h1
  filter_upwards [h1] with E hE
  exact ENNReal.ofReal_eq_zero.1 hE

lemma Dz.van (hB : R.Basic) {f : ℕ → ℝ → ℝ} (h : R.Dz f) (hf : ∀ s, Measurable (f s)) (h0 : ∀ s E, 0 ≤ f s E) : R.Van fun s _ _ E => f s E := fun ε hε => by
  filter_upwards [h ε hε] with s hs
  exact Eventually.of_forall fun n => meanLe_det hB n (hf s) (h0 s) hs

/-! ### Mass -/

/-- Deviations are null in first mean. -/
lemma dev_neg0 (hB : R.Basic) (hP : R.Prefix δ) (G : C(R.Env, ℝ)) : R.Neg0 fun n ω E => R.dev n G (ω, E) := fun ε hε => by
  have := hP.markov
  filter_upwards [(hP.conv G).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hn
  exact meanLe_of_lintegral (dev_meas hB n G) (dev_nonneg n G) (hB.S_meas n) hn

/-- Final mass. -/
def Mn (R : RunData σ u v) (n : ℕ) (ω : R.Ω) (E : ℝ) : ℝ := avg (R.L n) fun x => (R.fin n ω E).p x ^ 2

lemma Mn_mem (h : R.Ctx c C θ e δ) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) : m0 c C ≤ R.Mn n z.1 z.2 ∧ R.Mn n z.1 z.2 ≤ (C / c) ^ 2 := by
  have hc := h.c0
  have hC := h.C0
  refine ⟨?_, avg_le_of fun x => pow_le_pow_left₀ (h.pf hz x).1 (h.pf hz x).2 2⟩
  have hN : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
  have h4 : (R.fin n z.1 z.2).D.card • (c / C) ^ 2 ≤ ∑ x, (R.fin n z.1 z.2).p x ^ 2 := by
    refine (Finset.card_nsmul_le_sum _ (fun x => (R.fin n z.1 z.2).p x ^ 2) _ fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) ((h.krec hz).fin.p_bounds hx).1 2
  have h5 := h.rc.dense n z hz
  rw [nsmul_eq_mul] at h4
  rw [Mn, avg, le_inv_mul_iff₀ hN]
  calc _ = (c * (R.L n : ℝ) ^ 3) * (c / C) ^ 2 := by rw [m0]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h5 (sq_nonneg _)).trans h4

lemma mass_van (h : R.Ctx c C θ e δ) : R.Van fun s n ω E => |R.Mn n ω E - R.muE C h.c0 s E| := by
  have hP : 0 ≤ C / c := (div_pos h.C0 h.c0).le
  have h1 : R.Van fun s n ω E => R.dev n ⟨fun y => R.pS h.c0 s y ^ 2, by fun_prop⟩ (ω, E) := fun ε hε =>
    Eventually.of_forall fun s => dev_neg0 h.bs h.pr _ ε hε
  refine (h1.add ((pS_van h).smul (show 0 ≤ 2 * (C / c) by positivity))).mono (Eventually.of_forall fun s => ?_)
  filter_upwards [h.pr.marks s, h.bs.M_lim.eventually_ge_atTop s] with n h1 h2 z hz
  have hM := mark_rec h.rc h.pr n h2 hz (h1 z hz)
  obtain ⟨m1, m2⟩ := Mn_mem h hz
  have e1 : R.Mn n z.1 z.2 = clip (m0 c C) ((C / c) ^ 2) (R.Mn n z.1 z.2) := (clip_id m1 m2).symm
  rw [e1, muE]
  refine (clip_lip _ _ _ _).trans ?_
  have h3 : |R.Mn n z.1 z.2 - avg (R.L n) (fun x => R.pS h.c0 s (R.X n z.1 z.2 x) ^ 2)| ≤
      2 * (C / c) * avg (R.L n) fun x => |R.pS h.c0 s (R.X n z.1 z.2 x) - (R.fin n z.1 z.2).p x| := by
    have e2 : R.Mn n z.1 z.2 - avg (R.L n) (fun x => R.pS h.c0 s (R.X n z.1 z.2 x) ^ 2) =
        avg (R.L n) fun x => (R.fin n z.1 z.2).p x ^ 2 - R.pS h.c0 s (R.X n z.1 z.2 x) ^ 2 := by
      rw [Mn]; simp only [avg, Finset.sum_sub_distrib, mul_sub]
    rw [e2, ← avg_smul]
    refine (abs_avg_le _).trans (avg_mono fun x => ?_)
    have e3 : R.pS h.c0 s (R.X n z.1 z.2 x) = (R.st n s z.1 z.2).p x := hM.pM_eq h.c0 x
    rw [e3]
    obtain ⟨a1, a2⟩ := h.pf hz x
    obtain ⟨b1, b2⟩ := p_mem h.rc h.c0 h2 hz x
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  refine (abs_sub_le _ (avg (R.L n) (fun x => R.pS h.c0 s (R.X n z.1 z.2 x) ^ 2)) _).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl h3

lemma muE_le (hc : 0 < c) (s : ℕ) (E : ℝ) : R.muE C hc s E ≤ max (m0 c C) ((C / c) ^ 2) := max_le_max le_rfl (min_le_left _ _)

/-- Limit mass. -/
lemma exists_mass (h : R.Ctx c C θ e δ) : ∃ μ : ℝ → ℝ, Measurable μ ∧ (∀ E, m0 c C ≤ μ E ∧ μ E ≤ max (m0 c C) ((C / c) ^ 2)) ∧
    (R.Neg0 fun n ω E => |R.Mn n ω E - μ E|) ∧ R.Dz fun s E => |R.muE C h.c0 s E - μ E| := by
  have hm := h.m0_pos
  obtain ⟨Y, h1, -, h3, h4⟩ := exists_det h.bs (y := fun s => R.muE C h.c0 s) (muE_meas h) (B := max (m0 c C) ((C / c) ^ 2))
    (fun s E => by rw [abs_of_nonneg (hm.le.trans (muE_pos h s E))]; exact muE_le h.c0 s E) (mass_van h)
  refine ⟨fun E => clip (m0 c C) ((C / c) ^ 2) (Y E), measurable_const.max (measurable_const.min h1),
    fun E => ⟨le_max_left _ _, max_le_max le_rfl (min_le_left _ _)⟩, fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [h3 ε hε] with n hn
    refine hn.mono (fun z hz => ?_) le_rfl
    obtain ⟨m1, m2⟩ := Mn_mem h hz
    rw [← clip_id m1 m2]
    exact (clip_lip _ _ _ _).trans (by rw [clip_id m1 m2])
  · filter_upwards [h4 ε hε] with s hs
    refine (win_mono fun E => ?_).trans hs
    have e1 : R.muE C h.c0 s E = clip (m0 c C) ((C / c) ^ 2) (R.muE C h.c0 s E) := by
      rw [muE, clip, clip]
      rcases le_total (m0 c C) ((C / c) ^ 2) with q | q
      · exact (clip_id (clip_mem q _).1 (clip_mem q _).2).symm
      · rw [max_eq_left ((min_le_left _ _).trans q), min_eq_left q, max_eq_left q]
    conv_lhs => rw [e1]
    exact clip_lip _ _ _ _

/-! ### Coefficient -/

lemma sumsq_nonneg (k : Fin 3 → ℝ) : 0 ≤ ∑ j, k j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Bounds of the frozen coefficients at almost every energy. -/
lemma kE_ae (h : R.Ctx c C θ e δ) (s : ℕ) (k : Fin 3 → ℝ) :
    ∀ᵐ E ∂(volume.restrict (Ioo u v)), c * θ * R.kE C θ s k E ≤ ∑ j, k j ^ 2 ∧ ∑ j, k j ^ 2 ≤ 8 * θ * C * R.kE C θ s k E := by
  have := h.pr.markov
  refine ae_of_ultra h.bs h.pr (A := {E | c * θ * R.kE C θ s k E ≤ ∑ j, k j ^ 2 ∧ ∑ j, k j ^ 2 ≤ 8 * θ * C * R.kE C θ s k E}) ?_ ?_
  · exact (measurableSet_le ((kE_meas h s k).const_mul _) measurable_const).inter (measurableSet_le measurable_const ((kE_meas h s k).const_mul _))
  · intro z hz 𝒰 h𝒰 hzS hX
    have hψ := (exists_phase h.bs k).ultra h𝒰
    have e1 : R.kE C θ s k z.2 = kap hX.law (R.Fs C θ s) (R.cS s) k := kapE_eq h.pr hz hX.law _ _ _
    have hε1 : 1 / ((s : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith)
    rw [mem_ofPred_eq, e1]
    exact ⟨kap_upper h𝒰 hzS h hX hψ s _, kap_lower h𝒰 hzS h hX hψ hε1 (h.Fs_spec s)⟩

/-- Random version of the inverse denominator. -/
def rhoN (R : RunData σ u v) (k : Fin 3 → ℝ) (n : ℕ) (ω : R.Ω) (E : ℝ) : ℝ :=
  (cavg (R.L n) fun x => conj (gw (R.L n) (R.T n) k x * (R.fin n ω E).p x) *
    rapp ((R.fin n ω E).F (R.T n)) (fun y => gw (R.L n) (R.T n) k y * (R.fin n ω E).p y) x).re / R.Mn n ω E ^ 2

lemma rho_van (h : R.Ctx c C θ e δ) (k : Fin 3 → ℝ) : R.Van fun s n ω E => |R.rhoN k n ω E - R.aS C θ h.c0 k s E| := by
  have hP : 0 ≤ C / c := (div_pos h.C0 h.c0).le
  have hm := h.m0_pos
  have hψ := exists_phase h.bs k
  refine ((top_loc h hψ (Loc.p h)).smul (show 0 ≤ C / c / m0 c C ^ 2 by positivity)).mono (Eventually.of_forall fun s => Eventually.of_forall fun n z hz => ?_)
  obtain ⟨m1, m2⟩ := Mn_mem h hz
  have hM : 0 < R.Mn n z.1 z.2 := hm.trans_le m1
  set p := (R.fin n z.1 z.2).p
  set ψ := gw (R.L n) (R.T n) k
  set a := R.aS C θ h.c0 k s z.2
  have e1 : (cavg (R.L n) fun y => (p y : ℂ) * (p y : ℂ)) = (R.Mn n z.1 z.2 : ℂ) := by
    rw [Mn, ← cavg_ofReal]; congr 1; funext y; push_cast; ring
  set G : Torus3D (R.L n) → ℂ := fun x => rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ y * p y) x -
      (a * cavg (R.L n) fun y => (p y : ℂ) * (p y : ℂ)) * (ψ x * p x) with hG
  have e2 : (cavg (R.L n) fun x => conj (ψ x * p x) * G x) = (cavg (R.L n) fun x => conj (ψ x * p x) *
      rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ y * p y) x) - (a * R.Mn n z.1 z.2 ^ 2 : ℝ) := by
    have e3 : ∀ x, conj (ψ x * p x) * G x = conj (ψ x * p x) * rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ y * p y) x -
        (a * R.Mn n z.1 z.2 : ℂ) * ((p x : ℂ) * (p x : ℂ)) := fun x => by
      have h1 : conj (ψ x) * ψ x = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ.norm_one n x]; simp
      rw [hG]; dsimp only; rw [e1, map_mul, Complex.conj_ofReal]
      linear_combination (-(a * R.Mn n z.1 z.2 : ℂ) * (p x : ℂ) * (p x : ℂ)) * h1
    simp only [e3]
    rw [cavg_sub, cavg_smul, e1]; push_cast; ring
  have h3 : ‖cavg (R.L n) fun x => conj (ψ x * p x) * G x‖ ≤ C / c * nrm (R.L n) G := norm_cavg_le_nrm hP fun x => by
    rw [RCLike.norm_conj, norm_mul, hψ.norm_one n x, one_mul, Complex.norm_real, Real.norm_of_nonneg (h.pf hz x).1]; exact (h.pf hz x).2
  have h4 := (Complex.abs_re_le_norm _).trans h3
  rw [e2, Complex.sub_re, Complex.ofReal_re] at h4
  have e5 : R.rhoN k n z.1 z.2 - a = ((cavg (R.L n) fun x => conj (ψ x * p x) *
      rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ y * p y) x).re - a * R.Mn n z.1 z.2 ^ 2) / R.Mn n z.1 z.2 ^ 2 := by
    rw [rhoN, sub_div, mul_div_assoc, div_self (by positivity : R.Mn n z.1 z.2 ^ 2 ≠ 0), mul_one]
  rw [e5, abs_div, abs_of_pos (by positivity : 0 < R.Mn n z.1 z.2 ^ 2)]
  calc _ ≤ C / c * nrm (R.L n) G / m0 c C ^ 2 := div_le_div₀ (mul_nonneg hP (nrm_nonneg _)) h4 (by positivity) (pow_le_pow_left₀ hm.le m1 2)
    _ = _ := by ring

omit R in
lemma inv_max_lip {a x y : ℝ} (ha : 0 < a) : |(max a x)⁻¹ - (max a y)⁻¹| ≤ (a ^ 2)⁻¹ * |x - y| := by
  have h1 : a ≤ max a x := le_max_left _ _
  have h2 : a ≤ max a y := le_max_left _ _
  have h3 : 0 < max a x := ha.trans_le h1
  have h4 : 0 < max a y := ha.trans_le h2
  have e : (max a x)⁻¹ - (max a y)⁻¹ = (max a y - max a x) / (max a x * max a y) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos h3 h4), abs_sub_comm, div_eq_inv_mul]
  refine mul_le_mul (inv_anti₀ (by positivity) (by nlinarith)) ((abs_max_sub_max_le_max a x a y).trans (by simp)) (abs_nonneg _) (by positivity)

/-- Limit of the frozen coefficients for one frequency. -/
lemma exists_kap (h : R.Ctx c C θ e δ) (k : Fin 3 → ℝ) : ∃ κ : ℝ → ℝ, Measurable κ ∧ R.Dz fun s E => |R.kE C θ s k E - κ E| := by
  have hm := h.m0_pos
  have hcθ := mul_pos h.c0 h.θ0
  set M1 := max (m0 c C) ((C / c) ^ 2)
  have hM1 : 0 < M1 := hm.trans_le (le_max_left _ _)
  have hk := sumsq_nonneg k
  set a0 := (M1 + (∑ j, k j ^ 2) / (c * θ))⁻¹ with ha0
  have ha : 0 < a0 := by positivity
  obtain ⟨κ, h1, -, -, h4⟩ := exists_det h.bs (y := fun s E => (max a0 (R.aS C θ h.c0 k s E))⁻¹ - R.muE C h.c0 s E)
    (fun s => ((measurable_const.max (aS_meas h s)).inv).sub (muE_meas h s)) (B := a0⁻¹ + M1)
    (fun s E => by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_pos (inv_pos.2 (ha.trans_le (le_max_left _ _)))]; exact inv_anti₀ ha (le_max_left _ _)
      · rw [abs_of_nonneg (hm.le.trans (muE_pos h s E))]; exact muE_le h.c0 s E)
    (r := fun n ω E => (max a0 (R.rhoN k n ω E))⁻¹ - R.Mn n ω E)
    ((((rho_van h k).smul (show 0 ≤ (a0 ^ 2)⁻¹ by positivity)).add (mass_van h)).mono (Eventually.of_forall fun s => Eventually.of_forall fun n z hz => by
      have e : ((max a0 (R.rhoN k n z.1 z.2))⁻¹ - R.Mn n z.1 z.2) - ((max a0 (R.aS C θ h.c0 k s z.2))⁻¹ - R.muE C h.c0 s z.2) =
        ((max a0 (R.rhoN k n z.1 z.2))⁻¹ - (max a0 (R.aS C θ h.c0 k s z.2))⁻¹) - (R.Mn n z.1 z.2 - R.muE C h.c0 s z.2) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add (inv_max_lip ha) le_rfl)))
  refine ⟨κ, h1, Dz.mono (f := fun s E => |(max a0 (R.aS C θ h.c0 k s E))⁻¹ - R.muE C h.c0 s E - κ E|) h4 fun s => ?_⟩
  filter_upwards [kE_ae h s k] with E hE
  have h5 : a0 ≤ R.aS C θ h.c0 k s E := by
    refine inv_anti₀ (add_pos_of_pos_of_nonneg (hm.trans_le (muE_pos h s E)) (kE_nonneg _ _ _)) (add_le_add (muE_le h.c0 s E) ?_)
    rw [le_div_iff₀ hcθ]; linarith [hE.1]
  rw [max_eq_right h5, aS, inv_inv, add_sub_cancel_left]

/-- **Homogenization theorem.** -/
theorem homogenization (h : R.Ctx c C θ e δ) : ∃ (μ : ℝ → ℝ) (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ), Measurable μ ∧ (∀ i j, Measurable fun E => A E i j) ∧
    (∀ E i j, A E i j = A E j i) ∧ (∀ E, m0 c C ≤ μ E ∧ μ E ≤ max (m0 c C) ((C / c) ^ 2)) ∧
    (∀ E k, 0 ≤ qf (A E) k ∧ c * θ * qf (A E) k ≤ ∑ j, k j ^ 2) ∧
    (∀ᵐ E ∂(volume.restrict (Ioo u v)), ∀ k : Fin 3 → ℝ, ∑ j, k j ^ 2 ≤ 8 * θ * C * qf (A E) k) ∧
    (R.Neg0 fun n ω E => |R.Mn n ω E - μ E|) ∧
    ∀ (k : Fin 3 → ℝ) (ψ : ∀ n, Torus3D (R.L n) → ℂ) (ep : ℕ → Site3D → ℂ), R.PhaseT k ψ ep →
      ∀ β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ, R.Loc β → R.Neg0 fun n ω E => nrm (R.L n) fun x =>
        rapp ((R.fin n ω E).F (R.T n)) (fun y => ψ n y * β n ω E y) x -
          (((μ E + qf (A E) k)⁻¹ : ℝ) * cavg (R.L n) fun y => ((R.fin n ω E).p y : ℂ) * β n ω E y) * (ψ n x * (R.fin n ω E).p x) := by
  classical
  have hm := h.m0_pos
  have hcθ := mul_pos h.c0 h.θ0
  have hθC : 0 < 8 * θ * C := by have := h.θ0; have := h.C0; positivity
  obtain ⟨μ, m1, m2, m3, m4⟩ := exists_mass h
  choose κ k1 k2 using exists_kap h
  set A0 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun E i j => (κ (eb i + eb j) E - κ (eb i) E - κ (eb j) E) / 2 with hA0
  have hA0m : ∀ i j, Measurable fun E => A0 E i j := fun i j => (((k1 _).sub (k1 _)).sub (k1 _)).div_const _
  have hqm : ∀ {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}, (∀ i j, Measurable fun E => A E i j) → ∀ k, Measurable fun E => qf (A E) k := fun hA k =>
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hA i j).const_mul _
  have hdm : ∀ k s, Measurable fun E => |R.kE C θ s k E - κ k E| := fun k s => ((kE_meas h s k).sub (k1 k)).abs
  -- the limit is a quadratic form
  have hlim : ∀ k, R.Dz fun s E => |R.kE C θ s k E - qf (A0 E) k| := fun k => by
    have h1 : R.Dz fun s E => ∑ i, ∑ j, |k i * k j| * ((|R.kE C θ s (eb i + eb j) E - κ (eb i + eb j) E| + |R.kE C θ s (eb i) E - κ (eb i) E|) +
        |R.kE C θ s (eb j) E - κ (eb j) E|) := by
      refine Dz.sum _ (fun i => Dz.sum _ (fun j => Dz.smul (((k2 _).add (k2 _) (hdm _) ?_ ?_).add (k2 _) ?_ ?_ ?_) ?_ (abs_nonneg _)) ?_ ?_) ?_ ?_
      all_goals intros
      all_goals first | positivity | skip
      · exact (hdm _ _).add (hdm _ _)
      · exact ((hdm _ _).add (hdm _ _)).add (hdm _ _)
      · exact (((hdm _ _).add (hdm _ _)).add (hdm _ _)).const_mul _
      · exact Finset.measurable_sum _ fun j _ => (((hdm _ _).add (hdm _ _)).add (hdm _ _)).const_mul _
    refine h1.mono fun s => Eventually.of_forall fun E => ?_
    rw [kE_quad h s k E]
    unfold qf
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [hA0]
    set x := R.kE C θ s (eb i + eb j) E - κ (eb i + eb j) E
    set y := R.kE C θ s (eb i) E - κ (eb i) E
    set w := R.kE C θ s (eb j) E - κ (eb j) E
    have e1 : (R.kE C θ s (eb i + eb j) E - R.kE C θ s (eb i) E - R.kE C θ s (eb j) E) / 2 - (κ (eb i + eb j) E - κ (eb i) E - κ (eb j) E) / 2 =
        (x - y - w) / 2 := by ring
    dsimp only
    rw [e1, abs_le]
    have := abs_nonneg x; have := abs_nonneg y; have := abs_nonneg w
    have := le_abs_self x; have := le_abs_self y; have := le_abs_self w
    have := neg_abs_le x; have := neg_abs_le y; have := neg_abs_le w
    constructor <;> linarith
  -- bounds at almost every energy
  have hbd : ∀ k : Fin 3 → ℝ, ∀ᵐ E ∂(volume.restrict (Ioo u v)), c * θ * qf (A0 E) k ≤ ∑ j, k j ^ 2 ∧ ∑ j, k j ^ 2 ≤ 8 * θ * C * qf (A0 E) k := fun k => by
    have hd : ∀ s, Measurable fun E => |R.kE C θ s k E - qf (A0 E) k| := fun s => ((kE_meas h s k).sub (hqm hA0m k)).abs
    have h1 := ((hlim k).smul hd hcθ.le).ae_zero (g := fun E => c * θ * qf (A0 E) k - ∑ j, k j ^ 2) (((hqm hA0m k).const_mul _).sub_const _) fun s => by
      filter_upwards [kE_ae h s k] with E hE
      have := mul_le_mul_of_nonneg_left (neg_abs_le (R.kE C θ s k E - qf (A0 E) k)) hcθ.le
      linarith [hE.1]
    have h2 := ((hlim k).smul hd hθC.le).ae_zero (g := fun E => ∑ j, k j ^ 2 - 8 * θ * C * qf (A0 E) k) (measurable_const.sub ((hqm hA0m k).const_mul _)) fun s => by
      filter_upwards [kE_ae h s k] with E hE
      have := mul_le_mul_of_nonneg_left (le_abs_self (R.kE C θ s k E - qf (A0 E) k)) hθC.le
      linarith [hE.2]
    filter_upwards [h1, h2] with E a b
    exact ⟨by linarith, by linarith⟩
  set G : Set ℝ := {E | ∀ i : ℕ, c * θ * qf (A0 E) (TopologicalSpace.denseSeq (Fin 3 → ℝ) i) ≤ ∑ j, (TopologicalSpace.denseSeq (Fin 3 → ℝ) i) j ^ 2 ∧
    ∑ j, (TopologicalSpace.denseSeq (Fin 3 → ℝ) i) j ^ 2 ≤ 8 * θ * C * qf (A0 E) (TopologicalSpace.denseSeq (Fin 3 → ℝ) i)} with hG
  have hGm : MeasurableSet G := by
    rw [hG, ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_le ((hqm hA0m _).const_mul _) measurable_const).inter
      (measurableSet_le measurable_const ((hqm hA0m _).const_mul _))
  have hGae : ∀ᵐ E ∂(volume.restrict (Ioo u v)), E ∈ G := ae_all_iff.2 fun i => hbd _
  have hGall : ∀ E ∈ G, ∀ k : Fin 3 → ℝ, c * θ * qf (A0 E) k ≤ ∑ j, k j ^ 2 ∧ ∑ j, k j ^ 2 ≤ 8 * θ * C * qf (A0 E) k := fun E hE k => by
    have hcq : Continuous fun k => qf (A0 E) k := by unfold qf; fun_prop
    have hcs : Continuous fun k : Fin 3 → ℝ => ∑ j, k j ^ 2 := by fun_prop
    have hcl : IsClosed {k : Fin 3 → ℝ | c * θ * qf (A0 E) k ≤ ∑ j, k j ^ 2 ∧ ∑ j, k j ^ 2 ≤ 8 * θ * C * qf (A0 E) k} :=
      (isClosed_le (hcq.const_mul _) hcs).inter (isClosed_le hcs (hcq.const_mul _))
    exact (TopologicalSpace.denseRange_denseSeq (Fin 3 → ℝ)).induction_on (p := fun k => c * θ * qf (A0 E) k ≤ ∑ j, k j ^ 2 ∧
      ∑ j, k j ^ 2 ≤ 8 * θ * C * qf (A0 E) k) k hcl hE
  set A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun E => if E ∈ G then A0 E else 0 with hA
  have hAm : ∀ i j, Measurable fun E => A E i j := fun i j => by
    have : (fun E => A E i j) = fun E => if E ∈ G then A0 E i j else 0 := by funext E; rw [hA]; dsimp only; split_ifs <;> rfl
    rw [this]; exact Measurable.ite hGm (hA0m i j) measurable_const
  have hAG : ∀ E ∈ G, A E = A0 E := fun E hE => ite_eq_left hE
  have hAn : ∀ E, E ∉ G → A E = 0 := fun E hE => ite_eq_right hE
  have hq0 : ∀ E k, 0 ≤ qf (A E) k ∧ c * θ * qf (A E) k ≤ ∑ j, k j ^ 2 := fun E k => by
    by_cases hE : E ∈ G
    · rw [hAG E hE]
      obtain ⟨b1, b2⟩ := hGall E hE k
      exact ⟨by have := sumsq_nonneg k; by_contra hcon; nlinarith [mul_neg_of_pos_of_neg hθC (not_le.1 hcon)], b1⟩
    · rw [hAn E hE]; simp [qf, sumsq_nonneg k]
  refine ⟨μ, A, m1, hAm, fun E i j => ?_, m2, hq0, ?_, m3, fun k ψ ep hψ β hβ => ?_⟩
  · rw [hA]; dsimp only
    split_ifs
    · rw [hA0]; dsimp only; rw [add_comm (eb i)]; ring
    · rfl
  · filter_upwards [hGae] with E hE k
    rw [hAG E hE]; exact (hGall E hE k).2
  · -- the response
    have hP : 0 ≤ C / c := (div_pos h.C0 h.c0).le
    obtain ⟨B, hB0, hB1, -⟩ := id hβ
    set a : ℝ → ℝ := fun E => (μ E + qf (A E) k)⁻¹ with ha
    have ham : Measurable a := (m1.add (hqm hAm k)).inv
    have hD1 : R.Dz fun s E => |R.aS C θ h.c0 k s E - a E| := by
      have h1 : R.Dz fun s E => (m0 c C ^ 2)⁻¹ * (|R.muE C h.c0 s E - μ E| + |R.kE C θ s k E - qf (A0 E) k|) :=
        (m4.add (hlim k) (fun s => ((muE_meas h s).sub m1).abs) (fun _ _ => abs_nonneg _) fun _ _ => abs_nonneg _).smul
          (fun s => (((muE_meas h s).sub m1).abs).add ((kE_meas h s k).sub (hqm hA0m k)).abs) (by positivity)
      refine h1.mono fun s => ?_
      filter_upwards [hGae] with E hE
      rw [aS, ha]; dsimp only; rw [hAG E hE]
      have q1 : m0 c C ≤ R.muE C h.c0 s E + R.kE C θ s k E := by have := muE_pos h s E; have := kE_nonneg (R := R) (C := C) (θ := θ) s k E; linarith
      have q2 : m0 c C ≤ μ E + qf (A0 E) k := by have := (m2 E).1; have := (hq0 E k).1; rw [hAG E hE] at this; linarith
      have q3 := inv_max_lip (x := R.muE C h.c0 s E + R.kE C θ s k E) (y := μ E + qf (A0 E) k) hm
      rw [max_eq_right q1, max_eq_right q2] at q3
      refine q3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have e1 : R.muE C h.c0 s E + R.kE C θ s k E - (μ E + qf (A0 E) k) = (R.muE C h.c0 s E - μ E) + (R.kE C θ s k E - qf (A0 E) k) := by ring
      rw [e1]; exact abs_add_le _ _
    refine Van.neg0 (((top_loc h hψ hβ).add ((hD1.van h.bs (fun s => ((aS_meas h s).sub ham).abs) fun _ _ => abs_nonneg _).smul
      (show 0 ≤ C / c * B * (C / c) by positivity)))) (Eventually.of_forall fun s => hB1.mono fun n hB1 z hz => ?_)
    set ν := cavg (R.L n) fun y => ((R.fin n z.1 z.2).p y : ℂ) * β n z.1 z.2 y with hν
    have hν1 : ‖ν‖ ≤ C / c * B := (norm_cavg_le _).trans (avg_le_of fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.pf hz y).1]
      exact mul_le_mul (h.pf hz y).2 (hB1 z hz y) (norm_nonneg _) hP)
    have e1 : (fun x => rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * β n z.1 z.2 y) x - (((a z.2 : ℝ) : ℂ) * ν) * (ψ n x * (R.fin n z.1 z.2).p x)) =
        (fun x => rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * β n z.1 z.2 y) x -
          (((R.aS C θ h.c0 k s z.2 : ℝ) : ℂ) * ν) * (ψ n x * (R.fin n z.1 z.2).p x)) +
        fun x => (((R.aS C θ h.c0 k s z.2 - a z.2 : ℝ) : ℂ) * ν) * (ψ n x * (R.fin n z.1 z.2).p x) := by
      funext x; simp only [Pi.add_apply]; push_cast; ring
    change nrm (R.L n) (fun x => rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * β n z.1 z.2 y) x - (((a z.2 : ℝ) : ℂ) * ν) * (ψ n x * (R.fin n z.1 z.2).p x)) ≤ _
    rw [e1]
    refine (nrm_add _ _).trans (add_le_add le_rfl (nrm_torus_le (by positivity) fun x => ?_))
    rw [norm_mul, norm_mul, norm_mul, hψ.norm_one, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (h.pf hz x).1]
    calc _ ≤ |R.aS C θ h.c0 k s z.2 - a z.2| * (C / c * B) * (C / c) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hν1 (abs_nonneg _)) (h.pf hz x).2 (h.pf hz x).1 (by positivity)
      _ = _ := by ring

end RunData

end

end Anderson3D.Diffu
