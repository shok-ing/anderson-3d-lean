import Anderson3D.DiffuLoc
import Anderson3D.DiffuChain

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: the kernel recursion of a run

The abstract chains of `DiffuChain` for the stages of a run, from the fields `Records` and `Rows`.
`exists_chain`: majorants of the one-stage errors on retained pairs. `ce_van`: their sum vanishes in first mean.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

lemma SemiLe.widen {L : ℕ} [NeZero L] {α β : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℂ} {a b : ℝ} (h : SemiLe L M a) (hab : a ≤ b) : SemiLe L M b := h.mono hab

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

lemma Ctx.krecs (h : R.Ctx c C θ e δ) {n j : ℕ} (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) :
    KRec (R.st n j z.1 z.2) (R.t n j) c C (e j) where
  fin :=
    { c0 := h.c0
      C0 := h.C0
      cl0 := h.c0
      T0 := h.bs.t_pos n _
      e0 := h.e0 _
      e1 := (h.e4 _).trans (by norm_num)
      supp := fun x hx => ⟨(h.rc.supp n _ hj z hz x hx).1, (h.rc.supp n _ hj z hz x hx).2.1⟩
      bounds := h.rc.bounds n _ hj z hz
      symm := h.rc.symm n _ hj z hz
      ward := fun x => by
        have h1 := congrFun (congrFun (h.rc.ward n _ hj z hz) x) x
        rw [Matrix.smul_apply, Matrix.mul_apply] at h1
        have h2 : (Traces.matIm (R.st n j z.1 z.2).g x x).re = ((R.st n j z.1 z.2).g x x).im := by
          rw [Traces.matIm, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
          generalize (R.st n j z.1 z.2).g x x = w
          have : w - star w = 2 * Complex.I * (w.im : ℂ) := by
            apply Complex.ext
            · simp
            · simp; ring
          rw [this, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul, Complex.ofReal_re]
        rw [← h2, h1, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_right_comm, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
      reset := fun x => h.rc.reset n _ hj z hz x
      bdd := fun f hf => inv_bdd h.bs h.rc h.en h.c0 h.θ0 hj hz hf
      low := fun f hf => inv_low h.bs h.en h.c0 h.θ0 hj hz hf }
  suppg := fun x hx => (h.rc.supp n _ hj z hz x hx).2.2

/-- Bound of the exponent in the chains. -/
def Ych (e : ℕ → ℝ) : ℝ := 4 * ∑' j, e j

/-- One-stage error majorants: integrable, with mean `O(e j)`. -/
def Maj (R : RunData σ u v) (e : ℕ → ℝ) (C₀ : ℝ) (ε : ℕ → R.Ω × ℝ → ℝ) : Prop :=
  ∀ j, Measurable (ε j) ∧ (∀ z, 0 ≤ ε j z) ∧ ∫⁻ z, ENNReal.ofReal (ε j z) ∂R.Q ≤ ENNReal.ofReal (C₀ * e j)

lemma Maj.add {C₀ C₁ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (he : ∀ j, 0 ≤ e j) {ε ε' : ℕ → R.Ω × ℝ → ℝ} (h : R.Maj e C₀ ε) (h' : R.Maj e C₁ ε') :
    R.Maj e (C₀ + C₁) fun j z => ε j z + ε' j z := fun j => by
  obtain ⟨a1, a2, a3⟩ := h j
  obtain ⟨b1, b2, b3⟩ := h' j
  refine ⟨a1.add b1, fun z => add_nonneg (a2 z) (b2 z), ?_⟩
  have : ∀ z, ENNReal.ofReal (ε j z + ε' j z) = ENNReal.ofReal (ε j z) + ENNReal.ofReal (ε' j z) := fun z => ENNReal.ofReal_add (a2 z) (b2 z)
  simp only [this]
  rw [lintegral_add_left a1.ennreal_ofReal, add_mul, ENNReal.ofReal_add (mul_nonneg h0 (he j)) (mul_nonneg h1 (he j))]
  exact add_le_add a3 b3

lemma exists_maj {C₀ : ℝ} {n : ℕ} {α β : ℕ → Type} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)]
    {N : ∀ j, R.Ω → ℝ → Matrix (α j) (β j) ℂ} (h : ∀ j, j < R.M n → R.SemiMean n (N j) (C₀ * e j)) :
    ∃ ε : ℕ → R.Ω × ℝ → ℝ, R.Maj e C₀ ε ∧ ∀ j, j < R.M n → ∀ z ∈ R.S n, SemiLe (R.L n) (N j z.1 z.2) (ε j z) := by
  classical
  have key : ∀ j, ∃ F : R.Ω × ℝ → ℝ, (Measurable F ∧ (∀ z, 0 ≤ F z) ∧ ∫⁻ z, ENNReal.ofReal (F z) ∂R.Q ≤ ENNReal.ofReal (C₀ * e j)) ∧
      (j < R.M n → ∀ z ∈ R.S n, SemiLe (R.L n) (N j z.1 z.2) (F z)) := fun j => by
    by_cases hj : j < R.M n
    · obtain ⟨F, a1, a2, a3, a4⟩ := h j hj
      exact ⟨F, ⟨a1, a2, a4⟩, fun _ => a3⟩
    · exact ⟨fun _ => 0, ⟨measurable_const, fun _ => le_rfl, by simp⟩, fun h => absurd h hj⟩
  choose ε h1 h2 using key
  exact ⟨ε, h1, h2⟩

variable {k : ℕ}

lemma step_dec (hB : R.Basic) (n j : ℕ) : 3 / 4 ≤ R.t n (j + 1) / R.t n j ∧ R.t n (j + 1) / R.t n j ≤ 1 ∧ R.t n (j + 1) ≤ R.t n j :=
  ⟨by obtain ⟨_, _, _, _, hq⟩ := hB.q_bounds; exact (hq n j).1, by obtain ⟨_, _, _, hw, hq⟩ := hB.q_bounds; exact (hq n j).2.trans (by linarith),
    t_anti hB n (Nat.le_succ j)⟩

/-- **Chains of a run.** -/
theorem exists_chain (h : R.Ctx c C θ e δ) (hr : R.Rows e) (sh : Fin k → Shape) : ∃ C₀, 0 ≤ C₀ ∧ ∀ n, ∃ ε : ℕ → R.Ω × ℝ → ℝ, R.Maj e C₀ ε ∧
    ∀ z ∈ R.S n, ∀ s, s ≤ R.M n → Chain (fun j => R.st n j z.1 z.2) (R.t n) c C e (fun j => ε j z) sh s (R.M n) (Ych e) := by
  obtain ⟨C₁, hC, hm⟩ := hr.main k sh
  refine ⟨C₁ + C₁ + C₁ + C₁ + C₁, by positivity, fun n => ?_⟩
  obtain ⟨ε1, a1, b1⟩ := exists_maj fun j hj => (hm n j hj).1
  obtain ⟨ε2, a2, b2⟩ := exists_maj fun j hj => (hm n j hj).2.1
  obtain ⟨ε3, a3, b3⟩ := exists_maj fun j hj => (hm n j hj).2.2.1
  obtain ⟨ε4, a4, b4⟩ := exists_maj fun j hj => (hm n j hj).2.2.2.1
  obtain ⟨ε5, a5, b5⟩ := exists_maj fun j hj => (hm n j hj).2.2.2.2
  have hM := (((a1.add hC hC h.e0 a2).add (by positivity) hC h.e0 a3).add (by positivity) hC h.e0 a4).add (by positivity) hC h.e0 a5
  refine ⟨_, hM, fun z hz s hs => ⟨hs, h.bs.t_pos n, fun j => (step_dec h.bs n j).2.2, fun j _ hj => ?_, h.krecs hs hz, h.krecs le_rfl hz, h.e0, fun j => (hM j).2.1 z, h.e4, ?_⟩⟩
  · have p1 := (a1 j).2.1 z; have p2 := (a2 j).2.1 z; have p3 := (a3 j).2.1 z; have p4 := (a4 j).2.1 z; have p5 := (a5 j).2.1 z
    exact ⟨h.krecs hj.le hz, h.krecs hj hz, h.e4 _, h.e4 _, (step_dec h.bs n j).1, (step_dec h.bs n j).2.1, h.rc.anti n j hj z hz, h.rc.p_step n j hj z hz,
      (b1 j hj z hz).mono (by linarith), (b2 j hj z hz).mono (by linarith), (b3 j hj z hz).mono (by linarith), (b4 j hj z hz).mono (by linarith),
      (b5 j hj z hz).mono (by linarith)⟩
  · exact mul_le_mul_of_nonneg_left (h.es.sum_le_tsum _ fun i _ => h.e0 i) (by norm_num)

/-- **Chains of the squares without conjugation.** -/
theorem exists_sq (h : R.Ctx c C θ e δ) (hr : R.Rows e) (sh : Fin k → Shape) (hsh : ∀ i, (sh i).2 = false) : ∃ C₀, 0 ≤ C₀ ∧ ∀ n, ∃ ε : ℕ → R.Ω × ℝ → ℝ, R.Maj e C₀ ε ∧
    ∀ z ∈ R.S n, ∃ V : ℕ → Torus3D (R.L n) → ℂ, ∀ j, j < R.M n →
      SqStep (R.st n j z.1 z.2) (R.st n (j + 1) z.1 z.2) (R.t n j) (R.t n (j + 1)) (R.t n (j + 1) / R.t n j) (ε j z) sh (V j) := by
  obtain ⟨C₁, hC, hm⟩ := hr.square k sh hsh
  refine ⟨C₁ + C₁, by positivity, fun n => ?_⟩
  choose! V hm' using hm n
  obtain ⟨ε1, a1, b1⟩ := exists_maj fun j hj => (hm' j hj).2.1
  obtain ⟨ε3, a3, b3⟩ := exists_maj fun j hj => (hm' j hj).2.2.2
  refine ⟨_, a1.add hC hC h.e0 a3, fun z hz => ⟨fun j => V j z.1 z.2, fun j hj => ?_⟩⟩
  have p1 := (a1 j).2.1 z; have p3 := (a3 j).2.1 z
  exact ⟨(hm' j hj).1 _ _, (b1 j hj z hz).mono (by linarith), (b3 j hj z hz).mono (by linarith)⟩

/-- Total error of the stages from `s` on. -/
def ce (R : RunData σ u v) (ε : ℕ → ℕ → R.Ω × ℝ → ℝ) (s n : ℕ) (ω : R.Ω) (E : ℝ) : ℝ := ∑ j ∈ Finset.Ico s (R.M n), ε n j (ω, E)

lemma ce_van (h : R.Ctx c C θ e δ) {C₀ : ℝ} (h0 : 0 ≤ C₀) {ε : ℕ → ℕ → R.Ω × ℝ → ℝ} (hε : ∀ n, R.Maj e C₀ (ε n)) : R.Van (R.ce ε) := fun η hη => by
  have h1 := (tl_lim (e := e)).const_mul C₀
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hη)] with s hs
  refine Eventually.of_forall fun n => ⟨fun z => ∑ j ∈ Finset.Ico s (R.M n), ε n j z, Finset.measurable_sum _ fun j _ => (hε n j).1,
    fun z => Finset.sum_nonneg fun j _ => (hε n j).2.1 z, fun z _ => le_rfl, ?_⟩
  have h2 : ∀ z, ENNReal.ofReal (∑ j ∈ Finset.Ico s (R.M n), ε n j z) = ∑ j ∈ Finset.Ico s (R.M n), ENNReal.ofReal (ε n j z) := fun z =>
    ENNReal.ofReal_sum_of_nonneg fun j _ => (hε n j).2.1 z
  simp only [h2]
  rw [lintegral_finsetSum _ fun j _ => (hε n j).1.ennreal_ofReal]
  refine (Finset.sum_le_sum fun j _ => (hε n j).2.2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg h0 (h.e0 j), ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ?_ h0).trans hs.le)
  rw [Finset.sum_Ico_eq_sum_range]
  have hs' : Summable fun i => e (i + s) := (summable_nat_add_iff s).2 h.es
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [add_comm])) (hs'.sum_le_tsum _ fun i _ => h.e0 _)

/-- `T n / t n s → 0`. -/
lemma ratio_lim (hB : R.Basic) (s : ℕ) : Tendsto (fun n => R.T n / R.t n s) atTop (𝓝 0) := by
  have := hB.T_lim.div (hB.t_lim s) (hB.τ_pos s).ne'
  rwa [zero_div] at this

lemma Van.of_det (hB : R.Basic) {a : ℕ → ℕ → ℝ} (ha : ∀ s, Tendsto (a s) atTop (𝓝 0)) : R.Van fun s n _ _ => a s n :=
  fun ε hε => Eventually.of_forall fun s => Neg0.det hB (ha s) ε hε

lemma Van.of_neg0 {f : ℕ → ℕ → R.Ω → ℝ → ℝ} (h : ∀ s, R.Neg0 (f s)) : R.Van f := fun ε hε => Eventually.of_forall fun s => h s ε hε

lemma eM_lim (h : R.Ctx c C θ e δ) : Tendsto (fun n => e (R.M n)) atTop (𝓝 0) := h.es.tendsto_atTop_zero.comp h.bs.M_lim

end RunData

end

end Anderson3D.Diffu
