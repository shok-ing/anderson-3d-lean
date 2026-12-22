import Anderson3D.DiffuCtx
import Anderson3D.DiffuKer

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: response of the final kernel in first mean

`top_mean`: for local profiles `b_s(X)` the final kernel applied to a slow plane wave is `ψ p` times an explicit
amplitude, with an error that vanishes in first mean as `n → ∞` and then `s → ∞`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

lemma Ctx.krec (h : R.Ctx c C θ e δ) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) : KRec (R.fin n z.1 z.2) (R.T n) c C (e (R.M n)) where
  fin := fin_rec h.bs h.rc h.en h.c0 h.θ0 h.e0 h.e4 hz
  suppg := fun x hx => (h.rc.supp n _ le_rfl z hz x hx).2.2

lemma Ctx.pf (h : R.Ctx c C θ e δ) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) (x : Torus3D (R.L n)) :
    0 ≤ (R.fin n z.1 z.2).p x ∧ (R.fin n z.1 z.2).p x ≤ C / c := p_mem h.rc h.c0 (le_refl (R.M n)) hz x

open Classical in
/-- The displacements kept at stage `s`. -/
def Fs (R : RunData σ u v) (C θ : ℝ) (s : ℕ) : Finset Site3D :=
  if h : ∃ F, R.Trunc C θ s (1 / ((s : ℝ) + 4)) F then h.choose else ∅

lemma Ctx.Fs_spec (h : R.Ctx c C θ e δ) (s : ℕ) : R.Trunc C θ s (1 / ((s : ℝ) + 4)) (R.Fs C θ s) := by
  have := exists_trunc h.bs h.pr h.θ0 h.C0 s (show 0 < 1 / ((s : ℝ) + 4) by positivity)
  rw [Fs, dite_eq_left this]; exact this.choose_spec

/-- Frozen coefficient of stage `s`. -/
def kE (R : RunData σ u v) (C θ : ℝ) (s : ℕ) (k : Fin 3 → ℝ) (E : ℝ) : ℝ := R.kapE (R.Fs C θ s) (R.cS s) k E

/-- Lower and upper bounds of the mass. -/
def m0 (c C : ℝ) : ℝ := (c / C) ^ 2 * c

/-- Truncation to an interval. -/
def clip (a b x : ℝ) : ℝ := max a (min b x)

omit R in
lemma clip_lip (a b x y : ℝ) : |clip a b x - clip a b y| ≤ |x - y| :=
  ((abs_max_sub_max_le_max a (min b x) a (min b y)).trans (by simp)).trans
    ((abs_min_sub_min_le_max b x b y).trans (by simp) : |min b x - min b y| ≤ |x - y|)

omit R in
lemma clip_id {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : clip a b x = x := by rw [clip, min_eq_right h2, max_eq_right h1]

omit R in
lemma clip_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : a ≤ clip a b x ∧ clip a b x ≤ b := ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- Mass of stage `s`. -/
def muE (R : RunData σ u v) (C : ℝ) (hc : 0 < c) (s : ℕ) (E : ℝ) : ℝ := clip (m0 c C) ((C / c) ^ 2) (∫ y, R.pS hc s y ^ 2 ∂(R.law E))

lemma Ctx.m0_pos (h : R.Ctx c C θ e δ) : 0 < m0 c C := by have := h.c0; have := h.C0; unfold m0; positivity

lemma Ctx.good_ne (h : R.Ctx c C θ e δ) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) : c ≤ C ∧ c ≤ 1 := by
  obtain ⟨-, x, hx⟩ := C_pos h.rc h.c0 hz
  obtain ⟨h1, h2, -, -⟩ := h.rc.bounds n _ le_rfl z hz x hx
  refine ⟨h1.trans h2, ?_⟩
  have h3 := h.rc.dense n z hz
  have h4 : ((R.fin n z.1 z.2).D.card : ℝ) ≤ (R.L n : ℝ) ^ 3 := by
    have := Finset.card_le_univ (R.fin n z.1 z.2).D
    have e : Fintype.card (Torus3D (R.L n)) = R.L n ^ 3 := by simp [Torus3D, ZMod.card]
    rw [e] at this; exact_mod_cast this
  have hN : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
  nlinarith

lemma kE_meas (h : R.Ctx c C θ e δ) (s : ℕ) (k : Fin 3 → ℝ) : Measurable (R.kE C θ s k) := kapE_meas h.pr _ _ _

lemma kE_nonneg (s : ℕ) (k : Fin 3 → ℝ) (E : ℝ) : 0 ≤ R.kE C θ s k E := kapE_nonneg _ _ _ _

lemma muE_meas (h : R.Ctx c C θ e δ) (s : ℕ) : Measurable (R.muE C h.c0 s) := by
  have := h.pr.markov
  exact measurable_const.max (measurable_const.min
    ((((R.pS h.c0 s) ^ 2).continuous.measurable.stronglyMeasurable.integral_kernel).measurable))

lemma muE_pos (h : R.Ctx c C θ e δ) (s : ℕ) (E : ℝ) : m0 c C ≤ R.muE C h.c0 s E := le_max_left _ _

/-- Values of a real kernel are measurable. -/
lemma rapp_meas {n : ℕ} {M : R.Ω × ℝ → Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℝ} (hM : ∀ x y, Measurable fun z => M z x y)
    {f : R.Ω × ℝ → Torus3D (R.L n) → ℂ} (hf : ∀ x, Measurable fun z => f z x) (x : Torus3D (R.L n)) : Measurable fun z => rapp (M z) (f z) x := by
  unfold rapp
  exact Finset.measurable_sum _ fun y _ => (Complex.measurable_ofReal.comp (hM x y)).mul (hf y)

lemma F_meas (hB : R.Basic) (n j : ℕ) (T : ℝ) (x y : Torus3D (R.L n)) : Measurable fun z : R.Ω × ℝ => (R.st n j z.1 z.2).F T x y := by
  unfold StageRec.F
  exact (((hB.a_meas n j x).const_mul T).mul ((hB.g_meas n j x y).norm.pow_const 2)).mul (hB.a_meas n j y)

lemma p_meas (hB : R.Basic) (n j : ℕ) (x : Torus3D (R.L n)) : Measurable fun z : R.Ω × ℝ => (R.st n j z.1 z.2).p x :=
  (hB.d_meas n j x).div (hB.a_meas n j x)

lemma env_meas (hB : R.Basic) (n : ℕ) (b : C(R.Env, ℂ)) (x : Torus3D (R.L n)) : Measurable fun z : R.Ω × ℝ => b (R.X n z.1 z.2 x) :=
  b.continuous.measurable.comp (hB.X_meas n x)

lemma cavg_meas {n : ℕ} {f : R.Ω × ℝ → Torus3D (R.L n) → ℂ} (h : ∀ x, Measurable fun z => f z x) : Measurable fun z => cavg (R.L n) (f z) := by
  unfold cavg; exact (Finset.measurable_sum _ fun x _ => h x).const_mul _

/-- Error of the response with the amplitude of stage `s`. -/
def topErr (R : RunData σ u v) (C θ : ℝ) (hc : 0 < c) (k : Fin 3 → ℝ) (ψ : ∀ n, Torus3D (R.L n) → ℂ) (b : ℝ → C(R.Env, ℂ)) (s n : ℕ) (z : R.Ω × ℝ)
    (x : Torus3D (R.L n)) : ℂ :=
  rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * b z.2 (R.X n z.1 z.2 y)) x -
    (R.fin n z.1 z.2).p x * (ψ n x * (cavg (R.L n) (fun y => (R.pS hc s (R.X n z.1 z.2 y) : ℂ) * b z.2 (R.X n z.1 z.2 y)) /
      ((R.muE C hc s z.2 + R.kE C θ s k z.2 : ℝ) : ℂ)))

lemma topErr_meas (h : R.Ctx c C θ e δ) (k : Fin 3 → ℝ) (ψ : ∀ n, Torus3D (R.L n) → ℂ) {b : ℝ → C(R.Env, ℂ)}
    (hbm : Measurable fun q : ℝ × R.Env => b q.1 q.2) (s n : ℕ) (x : Torus3D (R.L n)) :
    Measurable fun z => R.topErr C θ h.c0 k ψ b s n z x := by
  unfold topErr
  refine (rapp_meas (fun x y => F_meas h.bs n _ _ x y) (fun y => (hbm.comp (measurable_snd.prodMk (h.bs.X_meas n y))).const_mul _) x).sub ?_
  refine (Complex.measurable_ofReal.comp (p_meas h.bs n _ x)).mul (Measurable.const_mul (Measurable.div ?_ ?_) _)
  · exact cavg_meas fun y => (Complex.measurable_ofReal.comp ((R.pS h.c0 s).continuous.measurable.comp (h.bs.X_meas n y))).mul
      (hbm.comp (measurable_snd.prodMk (h.bs.X_meas n y)))
  · exact Complex.measurable_ofReal.comp (((muE_meas h s).comp measurable_snd).add ((kE_meas h s k).comp measurable_snd))

/-- Constant of `top_mean`. -/
def Kt (c C B : ℝ) : ℝ := 2 * |Kr c C B|

variable {k : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (R.L n) → ℂ} {ep : ℕ → Site3D → ℂ}

/-- Along an ultrafilter. -/
lemma top_ultra (h : R.Ctx c C θ e δ) (hψ : R.PhaseT k ψ ep) {b : ℝ → C(R.Env, ℂ)} {B : ℝ} (hBp : 0 ≤ B) {s : ℕ}
    (hs : 16 * tl e s ≤ 1) {z : R.Ω × ℝ} (hb : ∀ y, ‖b z.2 y‖ ≤ B) (hzw : z.2 ∈ Ioo u v) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hzS : ∀ᶠ n in 𝒰, z ∈ R.S n)
    (hX : EnvSeq (R.law z.2) 𝒰 R.L (fun n => R.X n z.1 z.2)) :
    ∀ᶠ n in 𝒰, avg (R.L n) (fun x => ‖R.topErr C θ h.c0 k ψ b s n z x‖ ^ 2) - Kt c C B * rem (R.st n s z.1 z.2) (R.fin n z.1 z.2) ≤
      Kt c C B * (tl e s + 1 / ((s : ℝ) + 4)) + 1 / ((s : ℝ) + 4) := by
  have := h.pr.markov
  have hC := h.C0
  have hc := h.c0
  have hF := h.Fs_spec s
  have hε : (0 : ℝ) < 1 / ((s : ℝ) + 4) := by positivity
  have hε1 : 1 / ((s : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith)
  have h1 := response h.bs h.rc h.en h.pr hc h.θ0 h.e0 h.e4 h.es h𝒰 hzS hX (hψ.ultra h𝒰) hBp hb hs hε hε1 hF
  set a := amp hX.law (R.Fs C θ s) (R.cS s) (R.pS hc s) (b z.2) k with ha
  -- the mass is not changed by the truncation
  have hm1 := mass_low h.bs h.rc h.pr hc h𝒰 hzS hX s
  have hm2 : ∫ y, R.pS hc s y ^ 2 ∂(R.law z.2) ≤ (C / c) ^ 2 := by
    refine le_of_tendsto (hX.emp ⟨fun y => R.pS hc s y ^ 2, by fun_prop⟩) ?_
    filter_upwards [ev_marks h.bs h.rc h.pr hc h𝒰 hzS s] with n ⟨a1, a2, a3⟩
    refine avg_le_of fun x => ?_
    change pM c hc (R.mA s) (R.md s) (R.X n z.1 z.2 x) ^ 2 ≤ _
    rw [a3.pM_eq hc]
    obtain ⟨q1, q2⟩ := p_mem h.rc hc a2 a1 x
    exact pow_le_pow_left₀ q1 q2 2
  have hmE : R.muE C hc s z.2 = ∫ y, R.pS hc s y ^ 2 ∂(R.law z.2) := clip_id hm1 hm2
  have hkE : R.kE C θ s k z.2 = kap hX.law (R.Fs C θ s) (R.cS s) k := kapE_eq h.pr hzw hX.law _ _ _
  have hden : 0 < R.muE C hc s z.2 + R.kE C θ s k z.2 := add_pos_of_pos_of_nonneg (h.m0_pos.trans_le (muE_pos h s _)) (kE_nonneg _ _ _)
  have h2 : Tendsto (fun n => cavg (R.L n) (fun y => (R.pS hc s (R.X n z.1 z.2 y) : ℂ) * b z.2 (R.X n z.1 z.2 y)) /
      ((R.muE C hc s z.2 + R.kE C θ s k z.2 : ℝ) : ℂ)) 𝒰 (𝓝 a) := by
    rw [ha, amp, ← hmE, ← hkE]
    exact (hX.empC (rmul (R.pS hc s) (b z.2))).div_const _
  have h3 : Tendsto (fun n => 2 * (C / c) ^ 2 * ‖a - cavg (R.L n) (fun y => (R.pS hc s (R.X n z.1 z.2 y) : ℂ) * b z.2 (R.X n z.1 z.2 y)) /
      ((R.muE C hc s z.2 + R.kE C θ s k z.2 : ℝ) : ℂ)‖ ^ 2) 𝒰 (𝓝 0) := by
    have := ((h2.const_sub a).norm.pow 2).const_mul (2 * (C / c) ^ 2)
    simpa using this
  filter_upwards [h1, h3.eventually (ge_mem_nhds hε), hzS] with n h4 h5 hz
  set ν := cavg (R.L n) (fun y => (R.pS hc s (R.X n z.1 z.2 y) : ℂ) * b z.2 (R.X n z.1 z.2 y)) / ((R.muE C hc s z.2 + R.kE C θ s k z.2 : ℝ) : ℂ) with hν
  have h6 : ∀ x, ‖R.topErr C θ hc k ψ b s n z x‖ ^ 2 ≤ 2 * ‖rapp ((R.fin n z.1 z.2).F (R.T n)) (fun x => ψ n x * b z.2 (R.X n z.1 z.2 x)) x -
      (R.fin n z.1 z.2).p x * (ψ n x * a)‖ ^ 2 + 2 * (C / c) ^ 2 * ‖a - ν‖ ^ 2 := fun x => by
    have e1 : R.topErr C θ hc k ψ b s n z x = (rapp ((R.fin n z.1 z.2).F (R.T n)) (fun x => ψ n x * b z.2 (R.X n z.1 z.2 x)) x -
        (R.fin n z.1 z.2).p x * (ψ n x * a)) + (R.fin n z.1 z.2).p x * (ψ n x * (a - ν)) := by rw [topErr, ← hν]; ring
    rw [e1]
    refine (norm_sq_two _ _).trans (add_le_add_right ?_ _)
    obtain ⟨q1, q2⟩ := h.pf hz x
    have q3 : ‖((R.fin n z.1 z.2).p x : ℂ) * (ψ n x * (a - ν))‖ ≤ C / c * ‖a - ν‖ := by
      rw [norm_mul, norm_mul, hψ.norm_one, one_mul, Complex.norm_real, Real.norm_of_nonneg q1]
      exact mul_le_mul_of_nonneg_right q2 (norm_nonneg _)
    have := pow_le_pow_left₀ (norm_nonneg _) q3 2
    rw [mul_pow] at this
    linarith
  have h7 := avg_mono (L := R.L n) h6
  rw [avg_add, avg_smul, avg_const] at h7
  have hr := rem_nonneg (R.st n s z.1 z.2) (R.fin n z.1 z.2)
  have htl : 0 ≤ tl e s := tsum_nonneg fun i => h.e0 _
  have h8 : Kr c C B * (tl e s + rem (R.st n s z.1 z.2) (R.fin n z.1 z.2) + 1 / ((s : ℝ) + 4)) ≤
      |Kr c C B| * (tl e s + rem (R.st n s z.1 z.2) (R.fin n z.1 z.2) + 1 / ((s : ℝ) + 4)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h9 := h4.trans h8
  rw [Kt]
  linarith

lemma tl_lim : Tendsto (tl e) atTop (𝓝 0) := tendsto_sum_nat_add e

lemma eps_lim : Tendsto (fun s : ℕ => 1 / ((s : ℝ) + 4)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma rem_van (h : R.Ctx c C θ e δ) : R.Van fun s n ω E => rem (R.st n s ω E) (R.fin n ω E) := fun ε hε => by
  filter_upwards [h.pr.δ_lim.eventually (gt_mem_nhds hε)] with s hs
  filter_upwards [h.pr.removal s] with n hn
  exact hn.mono (fun _ _ => le_rfl) hs.le

lemma nrm_F (h : R.Ctx c C θ e δ) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) (f : Torus3D (R.L n) → ℂ) :
    nrm (R.L n) (fun x => rapp ((R.fin n z.1 z.2).F (R.T n)) f x) ≤ 2 * nrm (R.L n) f := by
  refine ((h.krec hz).opF.2 f).trans (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg _))
  have := h.e4 (R.M n); linarith

lemma norm_cavg_le_nrm {L : ℕ} [NeZero L] {f g : Torus3D L → ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) : ‖cavg L fun x => f x * g x‖ ≤ B * nrm L g := by
  refine (norm_cavg_mul_le f g).trans (mul_le_mul ?_ (le_of_eq (nrm_torus g).symm) (Real.sqrt_nonneg _) hB)
  exact Real.sqrt_le_iff.2 ⟨hB, avg_le_of fun x => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2⟩

/-- **Response in first mean.** -/
theorem top_mean (h : R.Ctx c C θ e δ) (hψ : R.PhaseT k ψ ep) {b : ℕ → ℝ → C(R.Env, ℂ)} {B : ℝ} (hBp : 0 ≤ B)
    (hbm : ∀ s, Measurable fun q : ℝ × R.Env => b s q.1 q.2) (hb : ∀ s E y, ‖b s E y‖ ≤ B) :
    R.Van fun s n ω E => nrm (R.L n) (R.topErr C θ h.c0 k ψ (b s) s n (ω, E)) := by
  simp only [nrm_torus]
  refine Van.sqrt h.bs ?_
  have hc := h.c0
  have hC := h.C0
  have hKt : 0 ≤ Kt c C B := by unfold Kt; positivity
  set a : ℕ → ℝ := fun s => Kt c C B * (tl e s + 1 / ((s : ℝ) + 4)) + 1 / ((s : ℝ) + 4) with ha
  have ha0 : ∀ s, 0 ≤ a s := fun s => by have : 0 ≤ tl e s := tsum_nonneg fun i => h.e0 _; positivity
  have hal : Tendsto a atTop (𝓝 0) := by
    have := (((tl_lim (e := e)).add eps_lim).const_mul (Kt c C B)).add eps_lim
    rwa [add_zero, add_zero, mul_zero] at this
  have h1 : R.Van fun s n ω E => max (avg (R.L n) (fun x => ‖R.topErr C θ hc k ψ (b s) s n (ω, E) x‖ ^ 2) - Kt c C B * rem (R.st n s ω E) (R.fin n ω E)) 0 := by
    intro ε hε
    have e1 : Tendsto (fun s => a s * R.ℓ) atTop (𝓝 0) := by have := hal.mul_const R.ℓ; rwa [zero_mul] at this
    filter_upwards [e1.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)),
      ((tl_lim (e := e)).const_mul 16).eventually (gt_mem_nhds (show (16 : ℝ) * 0 < 1 by norm_num))] with s hs1 hs2
    set Bs := (2 * B + C / c * (‖R.pS hc s‖ * B / m0 c C)) ^ 2 with hBs
    refine (mean_of_ultra h.bs h.pr (h := fun n z => max (avg (R.L n) (fun x => ‖R.topErr C θ hc k ψ (b s) s n z x‖ ^ 2) -
      Kt c C B * rem (R.st n s z.1 z.2) (R.fin n z.1 z.2)) 0) (B := Bs) (a := a s) (fun n => ?_) (ha0 s) (fun n z hz => ?_)
      (fun z hzw 𝒰 h𝒰 hzS hX => ?_) (show 0 < ε / 2 by positivity)).mono fun n hn => hn.mono (fun _ _ => le_rfl) (by linarith)
    · refine Measurable.max (Measurable.sub (avg_meas fun x => (topErr_meas h k ψ (hbm s) s n x).norm.pow_const 2) ?_) measurable_const
      refine (avg_meas (f := fun z x => if x ∈ (R.st n s z.1 z.2).D ∧ x ∉ (R.fin n z.1 z.2).D then (1 : ℝ) else 0) fun x => ?_).const_mul _
      exact Measurable.ite ((h.bs.D_meas n s x).inter (h.bs.D_meas n _ x).compl) measurable_const measurable_const
    · refine max_le ?_ (sq_nonneg _)
      have hr := mul_nonneg hKt (rem_nonneg (R.st n s z.1 z.2) (R.fin n z.1 z.2))
      refine (sub_le_self _ hr).trans ?_
      have e2 : avg (R.L n) (fun x => ‖R.topErr C θ hc k ψ (b s) s n z x‖ ^ 2) = nrm (R.L n) (R.topErr C θ hc k ψ (b s) s n z) ^ 2 := by
        rw [nrm_torus, Real.sq_sqrt (avg_nonneg fun x => sq_nonneg _)]
      rw [e2]
      refine pow_le_pow_left₀ (nrm_nonneg _) ?_ 2
      refine (nrm_sub (fun x => rapp ((R.fin n z.1 z.2).F (R.T n)) (fun y => ψ n y * b s z.2 (R.X n z.1 z.2 y)) x) _).trans (add_le_add ?_ ?_)
      · refine (nrm_F h hz _).trans (mul_le_mul_of_nonneg_left (nrm_torus_le hBp fun x => ?_) zero_le_two)
        rw [norm_mul, hψ.norm_one, one_mul]; exact hb s _ _
      · refine nrm_torus_le (by have := h.m0_pos; positivity) fun x => ?_
        obtain ⟨q1, q2⟩ := h.pf hz x
        rw [norm_mul, norm_mul, hψ.norm_one, one_mul, Complex.norm_real, Real.norm_of_nonneg q1, norm_div, Complex.norm_real]
        have q3 : m0 c C ≤ R.muE C hc s z.2 + R.kE C θ s k z.2 := by have := muE_pos h s z.2; have := kE_nonneg (R := R) (C := C) (θ := θ) s k z.2; linarith
        rw [Real.norm_of_nonneg (h.m0_pos.le.trans q3)]
        refine mul_le_mul q2 (div_le_div₀ (by positivity) ?_ h.m0_pos q3) (div_nonneg (norm_nonneg _) (h.m0_pos.le.trans q3)) (by positivity)
        refine (norm_cavg_le _).trans (avg_le_of fun y => ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul ((R.pS hc s).norm_coe_le_norm _) (hb s _ _) (norm_nonneg _) (norm_nonneg _)
    · filter_upwards [top_ultra h hψ hBp hs2.le (hb s _) hzw h𝒰 hzS hX] with n hn
      exact max_le hn (ha0 s)
  refine (h1.add ((rem_van h).smul hKt)).mono (Eventually.of_forall fun s => Eventually.of_forall fun n z _ => ?_)
  have := le_max_left (avg (R.L n) (fun x => ‖R.topErr C θ hc k ψ (b s) s n (z.1, z.2) x‖ ^ 2) - Kt c C B * rem (R.st n s z.1 z.2) (R.fin n z.1 z.2)) 0
  linarith

end RunData

end

end Anderson3D.Diffu
