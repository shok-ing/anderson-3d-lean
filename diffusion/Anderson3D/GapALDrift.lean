import Anderson3D.GapALSlot

/-!
# Part A, channel `L` in the potential norm: drift of the single slots

The averaged weight of the single slots is `∑ p, slotW T0 P0 p (m1 p) (m2 p)` with small means `m1`,
`m2`. Its form is bounded by the edge sum `∑ F_{ab} |f_a - f_b|²`, hence by the broad comparison.
-/

namespace Anderson3D.GapAL

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

section Abstract

variable {D : ℕ} {T0 : Matrix (Fin D) (Fin D) ℂ} {P0 : Fin D → ℝ} {Pm A R : ℝ}

/-- The averaged weight of the single slots. -/
def idealW (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (m1 : Fin D → ℂ) (m2 : Fin D → ℝ) :
    Fin D → Fin D → ℝ := fun a b => ∑ p, slotW T0 P0 p (m1 p) (m2 p) a b

/-- Edge sum. -/
def edgeSum (T0 : Matrix (Fin D) (Fin D) ℂ) (f : Fin D → ℂ) : ℝ :=
  ∑ a, ∑ b, ‖T0 a b‖ ^ 2 * ‖f a - f b‖ ^ 2

lemma edgeSum_nonneg (T0 : Matrix (Fin D) (Fin D) ℂ) (f : Fin D → ℂ) : 0 ≤ edgeSum T0 f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Pointwise splitting of the averaged weight. -/
private lemma idealW_split (h : PortBd T0 P0 Pm A R) (m1 : Fin D → ℂ) (m2 : Fin D → ℝ)
    {μ1 μ2 : ℝ} (hμ1 : 0 ≤ μ1) (hm1 : ∀ p, ‖m1 p‖ ≤ μ1) (hm2 : ∀ p, |m2 p| ≤ μ2) (a b : Fin D) :
    |idealW T0 P0 m1 m2 a b -
        P0 a * P0 b * (-2 * (star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b).re)| ≤
      4 * Pm ^ 2 * μ1 * Real.sqrt A * ‖T0 a b‖ ^ 2 +
        Pm ^ 2 * μ2 * ∑ p, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 := by
  classical
  have hPm := h.Pm_nn
  have hμ2 : ∀ p : Fin D, 0 ≤ μ2 := fun p => (abs_nonneg _).trans (hm2 p)
  have hPP : P0 a * P0 b ≤ Pm ^ 2 := by
    rw [sq]; exact mul_le_mul (h.P_le a) (h.P_le b) (h.P_nn b) hPm
  have hPP0 : 0 ≤ P0 a * P0 b := mul_nonneg (h.P_nn a) (h.P_nn b)
  have hs : ∀ x y, ‖T0 x y‖ ≤ Real.sqrt A := fun x y => Real.le_sqrt_of_sq_le (h.ent x y)
  have hTMT : (T0 * Matrix.diagonal m1 * T0) a b = ∑ p, m1 p * T0 a p * T0 p b := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_diagonal]; ring
  let U : ℝ := 2 * Pm ^ 2 * μ1 * Real.sqrt A * ‖T0 a b‖ ^ 2
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hcub : ∀ p, p = a ∨ p = b →
      |P0 a * P0 b * (2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re)| ≤ U := fun p hp => by
    rw [abs_mul, abs_mul (2 : ℝ), abs_of_nonneg hPP0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |(m1 p * star (T0 a b) * T0 a p * T0 p b).re| ≤ μ1 * Real.sqrt A * ‖T0 a b‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_star]
      have h2 : ‖T0 a p‖ * ‖T0 p b‖ ≤ Real.sqrt A * ‖T0 a b‖ := by
        rcases hp with hp | hp
        · rw [hp]; exact mul_le_mul_of_nonneg_right (hs a a) (norm_nonneg _)
        · rw [hp, mul_comm]; exact mul_le_mul_of_nonneg_right (hs b b) (norm_nonneg _)
      calc ‖m1 p‖ * ‖T0 a b‖ * ‖T0 a p‖ * ‖T0 p b‖
          = ‖m1 p‖ * (‖T0 a b‖ * (‖T0 a p‖ * ‖T0 p b‖)) := by ring
        _ ≤ μ1 * (‖T0 a b‖ * (Real.sqrt A * ‖T0 a b‖)) :=
            mul_le_mul (hm1 p) (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity) hμ1
        _ = _ := by ring
    calc P0 a * P0 b * (2 * |(m1 p * star (T0 a b) * T0 a p * T0 p b).re|)
        ≤ Pm ^ 2 * (2 * (μ1 * Real.sqrt A * ‖T0 a b‖ ^ 2)) :=
          mul_le_mul hPP (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity) (sq_nonneg _)
      _ = U := by dsimp only [U]; ring
  have hterm : ∀ p, |slotW T0 P0 p (m1 p) (m2 p) a b -
        P0 a * P0 b * (-2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re)| ≤
      (if p = a then U else 0) + (if p = b then U else 0) +
        Pm ^ 2 * μ2 * (‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2) := fun p => by
    have hq0 : 0 ≤ Pm ^ 2 * μ2 * (‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2) := by have := hμ2 p; positivity
    have hi : ∀ c : Prop, [Decidable c] → 0 ≤ if c then U else 0 := fun c _ => by
      split_ifs <;> first | exact hU | exact le_rfl
    unfold slotW
    by_cases hp : p = a ∨ p = b
    · have hne : ¬ (a ≠ p ∧ b ≠ p) := by
        rcases hp with hp | hp
        · exact fun h' => h'.1 hp.symm
        · exact fun h' => h'.2 hp.symm
      rw [ite_eq_right hne, show (0 : ℝ) -
        P0 a * P0 b * (-2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re) =
        P0 a * P0 b * (2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re) by ring]
      have h1 := hcub p hp
      rcases hp with hp' | hp'
      · rw [ite_eq_left hp']; linarith [hi (p = b)]
      · rw [ite_eq_left (c := p = b) hp']; linarith [hi (p = a)]
    · push Not at hp
      rw [ite_eq_left ⟨hp.1.symm, hp.2.symm⟩, ite_eq_right hp.1, ite_eq_right hp.2,
        show P0 a * P0 b * (-2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re +
            m2 p * ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2) -
          P0 a * P0 b * (-2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re) =
          (P0 a * P0 b * m2 p) * (‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hPP0,
        abs_of_nonneg (by positivity : 0 ≤ ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2)]
      have := mul_le_mul_of_nonneg_right (mul_le_mul hPP (hm2 p) (abs_nonneg _) (sq_nonneg _))
        (by positivity : 0 ≤ ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2)
      linarith
  have hfull : P0 a * P0 b * (-2 * (star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b).re) =
      ∑ p, P0 a * P0 b * (-2 * (m1 p * star (T0 a b) * T0 a p * T0 p b).re) := by
    rw [hTMT, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show star (T0 a b) * (m1 p * T0 a p * T0 p b) = m1 p * star (T0 a b) * T0 a p * T0 p b by ring]
  unfold idealW
  rw [hfull, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hterm p)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ← Finset.mul_sum]
  simp only [Finset.mem_univ, ite_true]
  dsimp only [U]; ring

/-- Constant of the averaged form. -/
def cIdeal (Pm R sA CT μ1 μ2 : ℝ) : ℝ := 4 * Pm ^ 2 * CT * μ1 + 4 * Pm ^ 2 * μ1 * sA + 4 * Pm ^ 2 * μ2 * R

private lemma ideal_form_real_le (h : PortBd T0 P0 Pm A R) {CT μ1 μ2 : ℝ} (hCT : 0 ≤ CT)
    (hop : Traces.OpNormLe T0 CT) (m1 : Fin D → ℂ) (m2 : Fin D → ℝ) (hμ1 : 0 ≤ μ1) (hμ2 : 0 ≤ μ2)
    (hm1 : ∀ p, ‖m1 p‖ ≤ μ1) (hm2 : ∀ p, |m2 p| ≤ μ2) (f : Fin D → ℝ) :
    |∑ a, ∑ b, idealW T0 P0 m1 m2 a b * (f a - f b) ^ 2| ≤
      cIdeal Pm R (Real.sqrt A) CT μ1 μ2 * ∑ a, ∑ b, ‖T0 a b‖ ^ 2 * (f a - f b) ^ 2 := by
  classical
  have hPm := h.Pm_nn
  set B := ∑ a, ∑ b, ‖T0 a b‖ ^ 2 * (f a - f b) ^ 2 with hBdef
  let W : Fin D → Fin D → ℝ := fun a b =>
    P0 a * P0 b * (-2 * (star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b).re)
  -- full linear form
  have h1 : |∑ a, ∑ b, W a b * (f a - f b) ^ 2| ≤ 4 * Pm ^ 2 * CT * μ1 * B := by
    have hre : ∑ a, ∑ b, W a b * (f a - f b) ^ 2 =
        -2 * (∑ a, ∑ b, ((P0 a * P0 b : ℝ) : ℂ) * star (T0 a b) *
          (T0 * Matrix.diagonal m1 * T0) a b * ((f a - f b : ℝ) : ℂ) ^ 2).re := by
      rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [show ((P0 a * P0 b : ℝ) : ℂ) * star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b *
          ((f a - f b : ℝ) : ℂ) ^ 2 = ((P0 a * P0 b * (f a - f b) ^ 2 : ℝ) : ℂ) *
          (star (T0 a b) * (T0 * Matrix.diagonal m1 * T0) a b) by push_cast; ring,
        Complex.re_ofReal_mul]
      dsimp only [W]; ring
    have hhs : Traces.hsNormSq (TrialUpdates.matComm (Matrix.diagonal fun i => (f i : ℂ)) T0) = B := by
      rw [hBdef]; unfold Traces.hsNormSq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [TrialUpdates.matComm_diag_apply, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      ring
    have hid := TrialUpdates.idealized_L_linear_mean_form_le T0 P0 m1 f hPm hCT hμ1
      (fun i => by rw [abs_of_nonneg (h.P_nn i)]; exact h.P_le i) hop hm1
    dsimp only at hid
    rw [hhs] at hid
    rw [hre, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have := (Complex.abs_re_le_norm _).trans hid
    linarith
  -- the remainder
  have h2 : ∑ a, ∑ b, |idealW T0 P0 m1 m2 a b - W a b| * (f a - f b) ^ 2 ≤
      4 * Pm ^ 2 * μ1 * Real.sqrt A * B +
        Pm ^ 2 * μ2 * ∑ a, ∑ b, ∑ p, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * (f a - f b) ^ 2 := by
    rw [hBdef]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have := mul_le_mul_of_nonneg_right (idealW_split h m1 m2 hμ1 hm1 hm2 a b) (sq_nonneg (f a - f b))
    refine this.trans_eq ?_
    rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun p _ => by ring)
  have h3 : ∑ a, ∑ b, ∑ p, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * (f a - f b) ^ 2 ≤ 4 * R * B := by
    have hBc : ∑ p, ∑ b, ‖T0 p b‖ ^ 2 * (f b - f p) ^ 2 = B :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => by ring
    have hBr : ∑ p, ∑ a, ‖T0 a p‖ ^ 2 * (f a - f p) ^ 2 = B := by
      rw [hBdef]; exact Finset.sum_comm
    calc ∑ a, ∑ b, ∑ p, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * (f a - f b) ^ 2
        ≤ ∑ a, ∑ b, ∑ p, (‖T0 p b‖ ^ 2 * (2 * (‖T0 a p‖ ^ 2 * (f a - f p) ^ 2)) +
            ‖T0 a p‖ ^ 2 * (2 * (‖T0 p b‖ ^ 2 * (f b - f p) ^ 2))) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun p _ => ?_
          have h4 : (f a - f b) ^ 2 ≤ 2 * (f a - f p) ^ 2 + 2 * (f b - f p) ^ 2 := by
            nlinarith [sq_nonneg ((f a - f p) + (f b - f p))]
          have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2)
          linarith
      _ = ∑ p, ((∑ b, ‖T0 p b‖ ^ 2) * (2 * ∑ a, ‖T0 a p‖ ^ 2 * (f a - f p) ^ 2) +
            (∑ a, ‖T0 a p‖ ^ 2) * (2 * ∑ b, ‖T0 p b‖ ^ 2 * (f b - f p) ^ 2)) := by
          rw [show (∑ a, ∑ b, ∑ p, (‖T0 p b‖ ^ 2 * (2 * (‖T0 a p‖ ^ 2 * (f a - f p) ^ 2)) +
              ‖T0 a p‖ ^ 2 * (2 * (‖T0 p b‖ ^ 2 * (f b - f p) ^ 2)))) =
            ∑ a, ∑ p, ∑ b, (‖T0 p b‖ ^ 2 * (2 * (‖T0 a p‖ ^ 2 * (f a - f p) ^ 2)) +
              ‖T0 a p‖ ^ 2 * (2 * (‖T0 p b‖ ^ 2 * (f b - f p) ^ 2))) from
            Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          exact congrArg₂ _ rfl Finset.sum_comm
      _ ≤ ∑ p, (R * (2 * ∑ a, ‖T0 a p‖ ^ 2 * (f a - f p) ^ 2) +
            R * (2 * ∑ b, ‖T0 p b‖ ^ 2 * (f b - f p) ^ 2)) := by
          refine Finset.sum_le_sum fun p _ => add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right (h.row p) (mul_nonneg (by norm_num)
              (Finset.sum_nonneg fun _ _ => by positivity))
          · exact mul_le_mul_of_nonneg_right (h.col p) (mul_nonneg (by norm_num)
              (Finset.sum_nonneg fun _ _ => by positivity))
      _ = 4 * R * B := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, hBc, hBr]; ring
  have h5 : |∑ a, ∑ b, idealW T0 P0 m1 m2 a b * (f a - f b) ^ 2| ≤
      |∑ a, ∑ b, W a b * (f a - f b) ^ 2| +
        ∑ a, ∑ b, |idealW T0 P0 m1 m2 a b - W a b| * (f a - f b) ^ 2 := by
    have h6 : ∑ a, ∑ b, idealW T0 P0 m1 m2 a b * (f a - f b) ^ 2 =
        ∑ a, ∑ b, W a b * (f a - f b) ^ 2 +
          ∑ a, ∑ b, (idealW T0 P0 m1 m2 a b - W a b) * (f a - f b) ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [h6]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (f a - f b))]
  have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Pm ^ 2 * μ2)
  unfold cIdeal
  linarith

/-- Splitting of a complex form into real and imaginary parts. -/
lemma form_re_im (w : Fin D → Fin D → ℝ) (f : Fin D → ℂ) :
    ∑ a, ∑ b, w a b * ‖f a - f b‖ ^ 2 =
      ∑ a, ∑ b, w a b * ((f a).re - (f b).re) ^ 2 + ∑ a, ∑ b, w a b * ((f a).im - (f b).im) ^ 2 := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

/-- **Averaged form of the single slots** against the edge sum. -/
theorem ideal_form_le (h : PortBd T0 P0 Pm A R) {CT μ1 μ2 : ℝ} (hCT : 0 ≤ CT)
    (hop : Traces.OpNormLe T0 CT) (m1 : Fin D → ℂ) (m2 : Fin D → ℝ) (hμ1 : 0 ≤ μ1) (hμ2 : 0 ≤ μ2)
    (hm1 : ∀ p, ‖m1 p‖ ≤ μ1) (hm2 : ∀ p, |m2 p| ≤ μ2) (f : Fin D → ℂ) :
    |∑ a, ∑ b, idealW T0 P0 m1 m2 a b * ‖f a - f b‖ ^ 2| ≤
      cIdeal Pm R (Real.sqrt A) CT μ1 μ2 * edgeSum T0 f := by
  have h1 := ideal_form_real_le h hCT hop m1 m2 hμ1 hμ2 hm1 hm2 fun a => (f a).re
  have h2 := ideal_form_real_le h hCT hop m1 m2 hμ1 hμ2 hm1 hm2 fun a => (f a).im
  unfold edgeSum
  rw [form_re_im, form_re_im (fun a b => ‖T0 a b‖ ^ 2), mul_add]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma idealW_symm (hsym : ∀ a b, T0 b a = T0 a b) (m1 : Fin D → ℂ) (m2 : Fin D → ℝ) (a b : Fin D) :
    idealW T0 P0 m1 m2 b a = idealW T0 P0 m1 m2 a b :=
  Finset.sum_congr rfl fun p _ => slotW_symm hsym p (m1 p) (m2 p) a b

end Abstract

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Drift constant of the single slots, against the edge sum. -/
def cDr (P : ScaleParams) (C_pre M1 M2 : ℝ) : ℝ :=
  4 * cPm P ^ 2 * cT P * M1 + 4 * cPm P ^ 2 * M1 * C_pre + 4 * cPm P ^ 2 * M2 * cRow P C_pre

lemma cT_pos (P : ScaleParams) : 0 < cT P := by
  have := P.hq0
  have := P.hcr_pos
  have := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have := lt_of_lt_of_le P.hcr_pos P.hcr_le
  unfold cT; positivity

/-- Averaged form of the single slots at a prestate, against the edge sum. -/
theorem ideal_tile_form_le {T : TileConfig P H s l} {A_pass C_pre M1 M2 : ℝ}
    {st : TileExecState P H T} (hpre : TilePrestateCondP P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (m1 : PortIdx T → ℂ) (m2 : PortIdx T → ℝ)
    (hm1 : ∀ p, ‖m1 p‖ ≤ M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar)
    (hm2 : ∀ p, |m2 p| ≤ M2 * T.t ^ Freedman.aStarPar) (f : PortIdx T → ℂ) :
    |∑ a, ∑ b, idealW (tilePortT T st) (tilePortP T st) m1 m2 a b * ‖f a - f b‖ ^ 2| ≤
      cDr P C_pre M1 M2 * T.t ^ Freedman.aStarPar * edgeSum (tilePortT T st) f := by
  have ht_pos := T.t_pos
  have hsq := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := lt_of_lt_of_le one_pos hpre.hC_ge1
  have hy : 0 < T.t ^ Freedman.aStarPar := Real.rpow_pos_of_pos ht_pos _
  have hop := (GapACond.tilePrestate_portT_opNormLe hpre ht1).2
  have h := ideal_form_le (portBd_of_pre hpre ht1) (div_nonneg (cT_pos P).le hsq.le) hop m1 m2
    (by positivity) (by positivity) hm1 hm2 f
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (edgeSum_nonneg _ _))
  set y := T.t ^ Freedman.aStarPar
  have e1 : cT P / Real.sqrt T.t * (M1 * Real.sqrt T.t * y) = cT P * M1 * y := by
    field_simp
  have e2 : Real.sqrt (C_pre ^ 2 * T.t) = C_pre * Real.sqrt T.t := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le]
  have e3 : M1 * Real.sqrt T.t * y * (C_pre * Real.sqrt T.t) ≤ M1 * C_pre * y := by
    calc M1 * Real.sqrt T.t * y * (C_pre * Real.sqrt T.t)
        = M1 * C_pre * y * (Real.sqrt T.t * Real.sqrt T.t) := by ring
      _ = M1 * C_pre * y * T.t := by rw [Real.mul_self_sqrt ht_pos.le]
      _ ≤ M1 * C_pre * y * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = _ := mul_one _
  have e4 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ 4 * cPm P ^ 2)
  unfold cIdeal cDr
  rw [e2]
  calc _ = 4 * cPm P ^ 2 * (cT P / Real.sqrt T.t * (M1 * Real.sqrt T.t * y)) +
        4 * cPm P ^ 2 * (M1 * Real.sqrt T.t * y * (C_pre * Real.sqrt T.t)) +
        4 * cPm P ^ 2 * (M2 * y) * cRow P C_pre := by ring
    _ ≤ _ := by rw [e1]; linarith

/-- **Drift of the single slots** in the new Riesz basis. -/
theorem rieszN_ideal_opNorm_le {T : TileConfig P H s l} {A_pass C_pre M1 M2 : ℝ}
    {st : TileExecState P H T} (hpre : TilePrestateCondP P H T A_pass C_pre st)
    (hbr : BroadN T C_pre st) (ht1 : T.t ≤ 1)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (m1 : PortIdx T → ℂ) (m2 : PortIdx T → ℝ)
    (hm1 : ∀ p, ‖m1 p‖ ≤ M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar)
    (hm2 : ∀ p, |m2 p| ≤ M2 * T.t ^ Freedman.aStarPar) :
    ‖rieszN T (idealW (tilePortT T st) (tilePortP T st) m1 m2)‖ ≤
      cDr P C_pre M1 M2 * cKB P C_pre * T.t ^ Freedman.aStarPar := by
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := lt_of_lt_of_le one_pos hpre.hC_ge1
  have hR := cRow_pos P hC_pos
  have hKB := cKB_pos P hC_pos
  have hcT := cT_pos P
  have hPm := cPm_pos P
  have hcd : 0 ≤ cDr P C_pre M1 M2 := by unfold cDr; positivity
  refine rieszN_opNorm_le_of_form T (idealW_symm (portBd_of_pre hpre ht1).sym m1 m2)
    (by positivity) fun f v => ?_
  have h1 := ideal_tile_form_le hpre ht1 hM1 hM2 m1 m2 hm1 hm2 f
  have h2 : edgeSum (tilePortT T st) f ≤ cKB P C_pre * tEnergy T f v := broadN_edge_sum hpre hbr f v
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ cDr P C_pre M1 M2 * T.t ^ Freedman.aStarPar)
  have hE : 0 ≤ tEnergy T f v := splitEnergy_nonneg (portSite T) (tb_pos T) f v
  have h4 : 0 ≤ cDr P C_pre M1 M2 * T.t ^ Freedman.aStarPar * (cKB P C_pre * tEnergy T f v) := by
    positivity
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

end

end Anderson3D.GapAL
