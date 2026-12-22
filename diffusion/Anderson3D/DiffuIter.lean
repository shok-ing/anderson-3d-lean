import Anderson3D.DiffuFinal
import Anderson3D.DiffuIface

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: iteration of the affine recursion for the inverse forms

`affine_iter`: from stage `s` to stage `j` the inverse form is `α X_s + (1-α) diag(p_j⁻²)`, `α = t_j / t_s`, up to a
factor `1 ± 8 ∑_{i ≥ s} e_i`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D AndersonTools Anderson3D.Operator
open scoped BigOperators

noncomputable section

lemma exp_le_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg h0])
  have := (abs_le.1 h).2
  nlinarith

lemma invLap_nn {L : ℕ} [NeZero L] (g : Torus3D L → ℂ) : 0 ≤ TrialUpdates.torusInvLap L g :=
  Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (by unfold TrialUpdates.torusLapSymbol; positivity)

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e : ℕ → ℝ}

/-- Mass term of the inverse form. -/
def Sp (R : RunData σ u v) (n j : ℕ) (z : R.Ω × ℝ) (f : Torus3D (R.L n) → ℂ) : ℝ := ∑ x, ‖f x‖ ^ 2 / (R.st n j z.1 z.2).p x ^ 2

lemma Sp_nonneg (n j : ℕ) (z : R.Ω × ℝ) (f : Torus3D (R.L n) → ℂ) : 0 ≤ R.Sp n j z f := Finset.sum_nonneg fun _ _ => by positivity

section

variable (hB : R.Basic) (hR : R.Records c C e) (hc : 0 < c)
include hB

lemma t_anti (n : ℕ) : Antitone (R.t n) := by
  obtain ⟨q₀, w₀, -, hw, hq⟩ := hB.q_bounds
  refine antitone_nat_of_succ_le fun j => ?_
  have h1 := (hq n j).2
  have h2 := hB.t_pos n j
  rw [RunData.q, div_le_iff₀ h2] at h1
  nlinarith

include hR hc in
omit hB in
lemma p_pos {n j : ℕ} (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) {x : Torus3D (R.L n)} (hx : x ∈ (R.st n j z.1 z.2).D) :
    0 < (R.st n j z.1 z.2).p x := by
  obtain ⟨h1, -, h3, -⟩ := hR.bounds n j hj z hz x hx
  exact div_pos (hc.trans_le h3) (hc.trans_le h1)

include hR in
omit hB in
lemma D_anti {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) :
    (R.st n j z.1 z.2).D ⊆ (R.st n i z.1 z.2).D := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih => exact (hR.anti n j (by omega) z hz).trans (ih (by omega))

omit hB in
include hR in
lemma neutral_anti {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) {f : Torus3D (R.L n) → ℂ}
    (hf : (R.st n j z.1 z.2).Neutral f) : (R.st n i z.1 z.2).Neutral f :=
  ⟨fun x hx => hf.1 x fun h => hx (D_anti hR hij hj hz h), hf.2⟩

omit hB in
include hR hc in
/-- Comparison of the mass terms of consecutive stages. -/
lemma Sp_step (he : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1 / 4) {n j : ℕ} (hj : j < R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n)
    {f : Torus3D (R.L n) → ℂ} (hf : (R.st n (j + 1) z.1 z.2).Neutral f) :
    (1 - e j) ^ 2 * R.Sp n (j + 1) z f ≤ R.Sp n j z f ∧ R.Sp n j z f ≤ (1 + e j) ^ 2 * R.Sp n (j + 1) z f := by
  have key : ∀ x, (1 - e j) ^ 2 * (‖f x‖ ^ 2 / (R.st n (j + 1) z.1 z.2).p x ^ 2) ≤ ‖f x‖ ^ 2 / (R.st n j z.1 z.2).p x ^ 2 ∧
      ‖f x‖ ^ 2 / (R.st n j z.1 z.2).p x ^ 2 ≤ (1 + e j) ^ 2 * (‖f x‖ ^ 2 / (R.st n (j + 1) z.1 z.2).p x ^ 2) := fun x => by
    by_cases hx : x ∈ (R.st n (j + 1) z.1 z.2).D
    · have h1 := p_pos hR hc hj hz hx
      have h0 := p_pos hR hc hj.le hz (hR.anti n j hj z hz hx)
      have h2 := abs_le.1 (hR.p_step n j hj z hz x hx)
      set p := (R.st n j z.1 z.2).p x
      set p' := (R.st n (j + 1) z.1 z.2).p x
      have h3 := he j
      have h4 := he1 j
      have h5 : (1 - e j) * p ≤ p' := by linarith [h2.1]
      have h6 : p' ≤ (1 + e j) * p := by linarith [h2.2]
      have h7 : ((1 - e j) * p) ^ 2 ≤ p' ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) h0.le) h5 2
      have h8 : p' ^ 2 ≤ ((1 + e j) * p) ^ 2 := pow_le_pow_left₀ h1.le h6 2
      rw [mul_pow] at h7 h8
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      constructor
      · calc _ = ‖f x‖ ^ 2 * ((1 - e j) ^ 2 * p ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
      · calc _ ≤ ‖f x‖ ^ 2 * ((1 + e j) ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
          _ = _ := by ring
    · rw [hf.1 x hx]; simp
  rw [Sp, Sp, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun x _ => (key x).1, Finset.sum_le_sum fun x _ => (key x).2⟩

omit hB in
lemma step_low {e ε q X X' X0 A S S' : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 4) (hε : 0 ≤ ε) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hX0 : 0 ≤ X0) (hS : 0 ≤ S')
    (h1 : (1 - e) * (q * X + (1 - q) * S) ≤ X') (h2 : (1 - ε) * (A * X0 + (1 - A) * S) ≤ X) (h3 : (1 - e) ^ 2 * S' ≤ S)
    (hX' : 0 ≤ X') : (1 - (ε + 3 * e)) * (q * A * X0 + (1 - q * A) * S') ≤ X' := by
  have hS0 : 0 ≤ S := le_trans (by positivity) h3
  have hqA : 0 ≤ q * A := mul_nonneg hq hA
  have hqA1 : q * A ≤ 1 := (mul_le_mul hq1 hA1 hA zero_le_one).trans (one_mul 1).le
  have hY : 0 ≤ q * A * X0 + (1 - q * A) * S' := add_nonneg (by positivity) (mul_nonneg (by linarith) hS)
  rcases le_or_gt 1 ε with h | h
  · have : (1 - (ε + 3 * e)) * (q * A * X0 + (1 - q * A) * S') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hY
    linarith
  have a1 : (1 - ε) * (q * A * X0 + (1 - q * A) * S) ≤ q * X + (1 - q) * S := by
    have b1 := mul_le_mul_of_nonneg_left h2 hq
    have b2 : 0 ≤ ε * ((1 - q) * S) := by have : 0 ≤ 1 - q := by linarith
                                          positivity
    nlinarith
  have a2 : (1 - e) ^ 2 * (q * A * X0 + (1 - q * A) * S') ≤ q * A * X0 + (1 - q * A) * S := by
    have b1 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - q * A by linarith)
    have b2 : (1 - e) ^ 2 ≤ 1 := by nlinarith
    have b3 : 0 ≤ q * A * X0 := by positivity
    nlinarith
  have a3 : (1 - e) * ((1 - ε) * ((1 - e) ^ 2 * (q * A * X0 + (1 - q * A) * S'))) ≤ X' := by
    refine le_trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left a2 (by linarith)).trans a1) (by linarith)) h1
  have a4 : 1 - (ε + 3 * e) ≤ (1 - e) * ((1 - ε) * (1 - e) ^ 2) := by
    have b1 : 1 - 3 * e ≤ (1 - e) ^ 3 := by nlinarith [sq_nonneg e, mul_nonneg he he]
    have b2 : (1 - e) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have b3 : (1 - ε) * (1 - 3 * e) ≤ (1 - ε) * (1 - e) ^ 3 := mul_le_mul_of_nonneg_left b1 (by linarith)
    nlinarith [mul_nonneg hε he]
  calc _ ≤ (1 - e) * ((1 - ε) * (1 - e) ^ 2) * (q * A * X0 + (1 - q * A) * S') := mul_le_mul_of_nonneg_right a4 hY
    _ = _ := by ring
    _ ≤ X' := a3

omit hB in
lemma step_up {e U q X X' X0 A S S' : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 4) (hU : 1 ≤ U) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hX0 : 0 ≤ X0) (hS0 : 0 ≤ S) (hS : 0 ≤ S')
    (h1 : X' ≤ (1 + e) * (q * X + (1 - q) * S)) (h2 : X ≤ U * (A * X0 + (1 - A) * S)) (h3 : S ≤ (1 + e) ^ 2 * S') :
    X' ≤ U * (1 + 4 * e) * (q * A * X0 + (1 - q * A) * S') := by
  have hqA : 0 ≤ q * A := mul_nonneg hq hA
  have hqA1 : q * A ≤ 1 := (mul_le_mul hq1 hA1 hA zero_le_one).trans (one_mul 1).le
  have hY : 0 ≤ q * A * X0 + (1 - q * A) * S' := add_nonneg (by positivity) (mul_nonneg (by linarith) hS)
  have a1 : q * X + (1 - q) * S ≤ U * (q * A * X0 + (1 - q * A) * S) := by
    have b1 := mul_le_mul_of_nonneg_left h2 hq
    have b2 : 0 ≤ (U - 1) * ((1 - q) * S) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hS0)
    nlinarith
  have a2 : q * A * X0 + (1 - q * A) * S ≤ (1 + e) ^ 2 * (q * A * X0 + (1 - q * A) * S') := by
    have b1 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - q * A by linarith)
    have b2 : 1 ≤ (1 + e) ^ 2 := by nlinarith
    have b3 : 0 ≤ q * A * X0 := by positivity
    nlinarith
  have a4 : (1 + e) * (1 + e) ^ 2 ≤ 1 + 4 * e := by nlinarith [mul_nonneg he he, mul_nonneg he (mul_nonneg he he)]
  calc X' ≤ (1 + e) * (U * ((1 + e) ^ 2 * (q * A * X0 + (1 - q * A) * S'))) :=
        h1.trans (mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_left a2 (by linarith))) (by linarith))
    _ = U * ((1 + e) * (1 + e) ^ 2) * (q * A * X0 + (1 - q * A) * S') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a4 (by linarith)) hY

include hR hc in
/-- **Iterated affine recursion.** -/
theorem affine_iter (hc' : 0 ≤ θ) (hE : R.Energy c C θ e) (he : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1 / 4) (hs : Summable e)
    {n s j : ℕ} (hsj : s ≤ j) (hj : j ≤ R.M n) {z : R.Ω × ℝ} (hz : z ∈ R.S n) (hsm : 4 * ∑' i, e (i + s) ≤ 1)
    {f : Torus3D (R.L n) → ℂ} (hf : (R.st n j z.1 z.2).Neutral f) :
    (1 - 8 * ∑' i, e (i + s)) * (R.t n j / R.t n s * (R.st n s z.1 z.2).inv (R.t n s) f + (1 - R.t n j / R.t n s) * R.Sp n j z f) ≤
        (R.st n j z.1 z.2).inv (R.t n j) f ∧
      (R.st n j z.1 z.2).inv (R.t n j) f ≤
        (1 + 8 * ∑' i, e (i + s)) * (R.t n j / R.t n s * (R.st n s z.1 z.2).inv (R.t n s) f + (1 - R.t n j / R.t n s) * R.Sp n j z f) := by
  have hinv : ∀ i, i ≤ R.M n → ∀ g, (R.st n i z.1 z.2).Neutral g → 0 ≤ (R.st n i z.1 z.2).inv (R.t n i) g := fun i hi g hg => by
    refine le_trans (mul_nonneg hc.le (add_nonneg ?_ (mul_nonneg (mul_nonneg hc' (hB.t_pos n i).le) ?_))) (hE.broad n i hi z hz g hg).1
    · unfold Traces.vecNormSq; positivity
    · exact invLap_nn _
  obtain ⟨q₀, w₀, -, hw, hq⟩ := hB.q_bounds
  have key : ∀ j, s ≤ j → j ≤ R.M n → ∀ f, (R.st n j z.1 z.2).Neutral f →
      (1 - 3 * ∑ i ∈ Finset.Ico s j, e i) * (R.t n j / R.t n s * (R.st n s z.1 z.2).inv (R.t n s) f + (1 - R.t n j / R.t n s) * R.Sp n j z f) ≤
        (R.st n j z.1 z.2).inv (R.t n j) f ∧
      (R.st n j z.1 z.2).inv (R.t n j) f ≤
        Real.exp (4 * ∑ i ∈ Finset.Ico s j, e i) * (R.t n j / R.t n s * (R.st n s z.1 z.2).inv (R.t n s) f + (1 - R.t n j / R.t n s) * R.Sp n j z f) := by
    intro j hsj
    induction j, hsj using Nat.le_induction with
    | base =>
      intro _ f _
      simp [div_self (hB.t_pos n s).ne']
    | succ j hsj ih =>
      intro hj f hf
      have hjl : j < R.M n := by omega
      have hf' := neutral_anti hR (Nat.le_succ j) hj hz hf
      obtain ⟨i1, i2⟩ := ih hjl.le f hf'
      obtain ⟨a1, a2⟩ := hE.affine n j hjl z hz f hf
      obtain ⟨s1, s2⟩ := Sp_step hR hc he he1 hjl hz hf
      have ht := hB.t_pos n s
      have htj := hB.t_pos n j
      have hA : 0 ≤ R.t n j / R.t n s := by positivity
      have hA1 : R.t n j / R.t n s ≤ 1 := (div_le_one ht).2 (t_anti hB n hsj)
      have hq0 : 0 ≤ R.q n j := by linarith [(hq n j).1]
      have hq1 : R.q n j ≤ 1 := by linarith [(hq n j).2]
      have hqA : R.t n (j + 1) / R.t n s = R.q n j * (R.t n j / R.t n s) := by rw [RunData.q]; field_simp
      have hσ : 0 ≤ ∑ i ∈ Finset.Ico s j, e i := Finset.sum_nonneg fun i _ => he i
      rw [Finset.sum_Ico_succ_top hsj, hqA]
      constructor
      · have := step_low (he j) (he1 j) (mul_nonneg zero_le_three hσ) hq0 hq1 hA hA1
          (hinv s (hsj.trans hjl.le) f (neutral_anti hR hsj hjl.le hz hf')) (Sp_nonneg n (j + 1) z f) a1 i1 s1 (hinv (j + 1) hj f hf)
        rw [mul_add (3 : ℝ)]; exact this
      · have h1 := step_up (he j) (he1 j) (Real.one_le_exp (by positivity)) hq0 hq1 hA hA1
          (hinv s (hsj.trans hjl.le) f (neutral_anti hR hsj hjl.le hz hf')) (Sp_nonneg n j z f) (Sp_nonneg n (j + 1) z f) a2 i2 s2
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ ?_)
        · rw [mul_add (4 : ℝ), Real.exp_add]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4 * e j)]) (Real.exp_pos _).le
        · refine add_nonneg (mul_nonneg (by positivity) (hinv s (hsj.trans hjl.le) f (neutral_anti hR hsj hjl.le hz hf')))
            (mul_nonneg ?_ (Sp_nonneg n (j + 1) z f))
          have := (mul_le_mul hq1 hA1 hA zero_le_one).trans (one_mul 1).le; linarith
  obtain ⟨k1, k2⟩ := key j hsj hj f hf
  have hsum : ∑ i ∈ Finset.Ico s j, e i ≤ ∑' i, e (i + s) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hs' : Summable fun i => e (i + s) := (summable_nat_add_iff s).2 hs
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [add_comm])) (hs'.sum_le_tsum (Finset.range (j - s)) fun i _ => he _)
  have hσ : 0 ≤ ∑ i ∈ Finset.Ico s j, e i := Finset.sum_nonneg fun i _ => he i
  have hY : 0 ≤ R.t n j / R.t n s * (R.st n s z.1 z.2).inv (R.t n s) f + (1 - R.t n j / R.t n s) * R.Sp n j z f := by
    refine add_nonneg (mul_nonneg (div_nonneg (hB.t_pos n j).le (hB.t_pos n s).le) (hinv s (hsj.trans hj) f (neutral_anti hR hsj hj hz hf)))
      (mul_nonneg ?_ (Sp_nonneg n j z f))
    have := (div_le_one (hB.t_pos n s)).2 (t_anti hB n hsj); linarith
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith) hY).trans k1
  · refine k2.trans (mul_le_mul_of_nonneg_right ?_ hY)
    refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum (by norm_num))).trans ?_
    have := exp_le_two (x := 4 * ∑' i, e (i + s)) (by linarith) hsm
    linarith

end

end RunData

end

end Anderson3D.Diffu
