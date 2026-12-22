import Anderson3D.GapALRec

/-!
# Part A, channel `L` in the potential norm: sums over ports

Bounds for the weights of one deleted port `p`, for an abstract symmetric matrix `T0` with bounded
entries and rows. Only differences `f a - f b` occur, so nothing depends on the constant in the
splitting `f = α + v ∘ π`.
-/

namespace Anderson3D.GapAL

open scoped BigOperators Matrix ComplexOrder
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

variable {D : ℕ}

/-- Entry and row bounds for a symmetric port matrix with weights. -/
structure PortBd (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (Pm A R : ℝ) : Prop where
  sym : ∀ a b, T0 b a = T0 a b
  P_nn : ∀ a, 0 ≤ P0 a
  P_le : ∀ a, P0 a ≤ Pm
  ent : ∀ a b, ‖T0 a b‖ ^ 2 ≤ A
  row : ∀ a, ∑ b, ‖T0 a b‖ ^ 2 ≤ R
  Pm_nn : 0 ≤ Pm
  A_nn : 0 ≤ A
  R_nn : 0 ≤ R

/-- Edge energy at `p`. -/
def edgeE (T0 : Matrix (Fin D) (Fin D) ℂ) (f : Fin D → ℂ) (p : Fin D) : ℝ :=
  ∑ i, ‖T0 i p‖ ^ 2 * ‖f i - f p‖ ^ 2

lemma edgeE_nonneg (T0 : Matrix (Fin D) (Fin D) ℂ) (f : Fin D → ℂ) (p : Fin D) :
    0 ≤ edgeE T0 f p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

variable {T0 : Matrix (Fin D) (Fin D) ℂ} {P0 : Fin D → ℝ} {Pm A R : ℝ}

lemma PortBd.col (h : PortBd T0 P0 Pm A R) (p : Fin D) : ∑ a, ‖T0 a p‖ ^ 2 ≤ R := by
  have h1 : ∑ a, ‖T0 a p‖ ^ 2 = ∑ a, ‖T0 p a‖ ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [h.sym p a]
  rw [h1]; exact h.row p

/-- Two-step sum with a splitting: `∑ F_{ap} F_{pb} |f_a - f_b|²`. -/
lemma quad_sum_le (h : PortBd T0 P0 Pm A R) (p : Fin D) (f α : Fin D → ℂ) {Ω : ℝ}
    (hf : ∀ a b, ‖f a - f b‖ ^ 2 ≤ 3 * (‖α a‖ ^ 2 + ‖α b‖ ^ 2 + Ω)) (hΩ : 0 ≤ Ω) :
    ∑ a, ∑ b, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * ‖f a - f b‖ ^ 2 ≤
      6 * A * R * Traces.vecNormSq α + 3 * R ^ 2 * Ω := by
  have hs1 : ∑ a, ‖T0 a p‖ ^ 2 * ‖α a‖ ^ 2 ≤ A * Traces.vecNormSq α := by
    unfold Traces.vecNormSq; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.ent a p) (sq_nonneg _)
  have hs2 : ∑ b, ‖T0 p b‖ ^ 2 * ‖α b‖ ^ 2 ≤ A * Traces.vecNormSq α := by
    unfold Traces.vecNormSq; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.ent p a) (sq_nonneg _)
  have hc := h.col p
  have hr := h.row p
  have hr0 : 0 ≤ ∑ b, ‖T0 p b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hα := Traces.vecNormSq_nonneg α
  calc ∑ a, ∑ b, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * ‖f a - f b‖ ^ 2
      ≤ ∑ a, ∑ b, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * (3 * (‖α a‖ ^ 2 + ‖α b‖ ^ 2 + Ω)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hf a b) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = 3 * ((∑ a, ‖T0 a p‖ ^ 2 * ‖α a‖ ^ 2) * (∑ b, ‖T0 p b‖ ^ 2) +
          (∑ a, ‖T0 a p‖ ^ 2) * (∑ b, ‖T0 p b‖ ^ 2 * ‖α b‖ ^ 2) +
          (∑ a, ‖T0 a p‖ ^ 2) * (∑ b, ‖T0 p b‖ ^ 2) * Ω) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ 3 * ((A * Traces.vecNormSq α) * R + R * (A * Traces.vecNormSq α) + R * R * Ω) := by
        have h1 := mul_le_mul hs1 hr hr0 (mul_nonneg h.A_nn hα)
        have h2 := mul_le_mul hc hs2
          (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) h.R_nn
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul hc hr hr0 h.R_nn) hΩ
        linarith
    _ = _ := by ring

/-- Triangle sum: `(∑ |T_{ab}| |T_{ap}| |T_{pb}| |f_a - f_b|²)²` by Cauchy-Schwarz. -/
lemma tri_sum_sq_le (p : Fin D) (f : Fin D → ℂ) {B Q : ℝ}
    (hB : ∑ a, ∑ b, ‖T0 a b‖ ^ 2 * ‖f a - f b‖ ^ 2 ≤ B)
    (hQ : ∑ a, ∑ b, ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2 * ‖f a - f b‖ ^ 2 ≤ Q) :
    (∑ a, ∑ b, ‖T0 a b‖ * ‖T0 a p‖ * ‖T0 p b‖ * ‖f a - f b‖ ^ 2) ^ 2 ≤ B * Q := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D × Fin D))
    (fun x => ‖T0 x.1 x.2‖ * ‖f x.1 - f x.2‖)
    (fun x => ‖T0 x.1 p‖ * ‖T0 p x.2‖ * ‖f x.1 - f x.2‖)
  simp only [Fintype.sum_prod_type, mul_pow] at hcs
  have h1 : ∑ a, ∑ b, ‖T0 a b‖ * ‖T0 a p‖ * ‖T0 p b‖ * ‖f a - f b‖ ^ 2 =
      ∑ a, ∑ b, ‖T0 a b‖ * ‖f a - f b‖ * (‖T0 a p‖ * ‖T0 p b‖ * ‖f a - f b‖) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  exact hcs.trans (mul_le_mul hB hQ
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    (le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hB))

/-- `∑_b F_{pb} |f_a - f_b|` through the port `p`. -/
lemma q_sq_le (h : PortBd T0 P0 Pm A R) (p : Fin D) (f : Fin D → ℂ) (a : Fin D) :
    (∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖) ^ 2 ≤ 2 * R ^ 2 * ‖f a - f p‖ ^ 2 + 2 * R * edgeE T0 f p := by
  have hr := h.row p
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
    (fun b => ‖T0 p b‖) (fun b => ‖T0 p b‖ * ‖f a - f b‖)
  have h2 : ∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖ = ∑ b, ‖T0 p b‖ * (‖T0 p b‖ * ‖f a - f b‖) :=
    Finset.sum_congr rfl fun b _ => by ring
  have h3 : ∑ b, (‖T0 p b‖ * ‖f a - f b‖) ^ 2 ≤ 2 * R * ‖f a - f p‖ ^ 2 + 2 * edgeE T0 f p := by
    calc ∑ b, (‖T0 p b‖ * ‖f a - f b‖) ^ 2
        ≤ ∑ b, (‖T0 p b‖ ^ 2 * (2 * ‖f a - f p‖ ^ 2) + 2 * (‖T0 b p‖ ^ 2 * ‖f b - f p‖ ^ 2)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have h4 : ‖f a - f b‖ ≤ ‖f a - f p‖ + ‖f b - f p‖ := by
            have h5 : f a - f b = (f a - f p) - (f b - f p) := by ring
            rw [h5]; exact norm_sub_le _ _
          have h6 : ‖f a - f b‖ ^ 2 ≤ 2 * ‖f a - f p‖ ^ 2 + 2 * ‖f b - f p‖ ^ 2 := by
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) h4 2, sq_nonneg (‖f a - f p‖ - ‖f b - f p‖)]
          rw [mul_pow, h.sym p b]
          nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖T0 p b‖)]
      _ = (∑ b, ‖T0 p b‖ ^ 2) * (2 * ‖f a - f p‖ ^ 2) + 2 * edgeE T0 f p := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2 * ‖f a - f p‖ ^ 2)
          linarith
  rw [h2]
  calc _ ≤ (∑ b, ‖T0 p b‖ ^ 2) * ∑ b, (‖T0 p b‖ * ‖f a - f b‖) ^ 2 := h1
    _ ≤ R * (2 * R * ‖f a - f p‖ ^ 2 + 2 * edgeE T0 f p) :=
        mul_le_mul hr h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) h.R_nn
    _ = _ := by ring

/-- `∑_a F_{ap} (∑_b F_{pb} |f_a - f_b|)² ≤ 4 R² e_p`. -/
lemma sum_q_sq_le (h : PortBd T0 P0 Pm A R) (p : Fin D) (f : Fin D → ℂ) :
    ∑ a, ‖T0 a p‖ ^ 2 * (∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖) ^ 2 ≤ 4 * R ^ 2 * edgeE T0 f p := by
  have he := edgeE_nonneg T0 f p
  calc _ ≤ ∑ a, (2 * R ^ 2 * (‖T0 a p‖ ^ 2 * ‖f a - f p‖ ^ 2) +
          ‖T0 a p‖ ^ 2 * (2 * R * edgeE T0 f p)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        nlinarith [mul_le_mul_of_nonneg_left (q_sq_le h p f a) (sq_nonneg ‖T0 a p‖)]
    _ = 2 * R ^ 2 * edgeE T0 f p + (∑ a, ‖T0 a p‖ ^ 2) * (2 * R * edgeE T0 f p) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
    _ ≤ 2 * R ^ 2 * edgeE T0 f p + R * (2 * R * edgeE T0 f p) := by
        have := mul_le_mul_of_nonneg_right (h.col p)
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.R_nn) he)
        linarith
    _ = _ := by ring

/-- The vector `v^a_j = P_j conj(T_{aj}) (f_a - f_j)`. -/
def vA (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (f : Fin D → ℂ) (a : Fin D) : Fin D → ℂ :=
  fun j => (P0 j : ℂ) * star (T0 a j) * (f a - f j)

/-- The vector `P_j T_{aj} (f_a - f_j)`. -/
def vB (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (f : Fin D → ℂ) (a : Fin D) : Fin D → ℂ :=
  fun j => (P0 j : ℂ) * T0 a j * (f a - f j)

/-- `|(T v^a)_p|² + |(T̄ v̄^a)_p|²`. -/
def linY (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (f : Fin D → ℂ) (p a : Fin D) : ℝ :=
  ‖(T0 *ᵥ vA T0 P0 f a) p‖ ^ 2 + ‖(T0.map (starRingEnd ℂ) *ᵥ vB T0 P0 f a) p‖ ^ 2

lemma linY_nonneg (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (f : Fin D → ℂ) (p a : Fin D) :
    0 ≤ linY T0 P0 f p a := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The weight of one deleted port, without the mass conditions. -/
def slotW (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (p : Fin D) (c : ℂ) (d : ℝ) :
    Fin D → Fin D → ℝ := fun a b =>
  if a ≠ p ∧ b ≠ p then
    P0 a * P0 b * (-2 * (c * star (T0 a b) * T0 a p * T0 p b).re + d * ‖T0 a p‖ ^ 2 * ‖T0 p b‖ ^ 2)
  else 0

/-- The output charge of `slotW`. -/
def slotG (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (p : Fin D) (c : ℂ) (d : ℝ)
    (f : Fin D → ℂ) (a : Fin D) : ℂ := ∑ b, (slotW T0 P0 p c d a b : ℂ) * (f a - f b)

/-- The size of the linear part at port `a`. -/
def linU (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (Pm : ℝ) (f : Fin D → ℂ) (p a : Fin D) : ℝ :=
  ‖(T0 *ᵥ vA T0 P0 f a) p‖ + ‖(T0.map (starRingEnd ℂ) *ᵥ vB T0 P0 f a) p‖ +
    2 * Pm * (‖T0 p p‖ * ‖T0 a p‖ * ‖f a - f p‖)

lemma linU_nonneg (hPm : 0 ≤ Pm) (f : Fin D → ℂ) (p a : Fin D) : 0 ≤ linU T0 P0 Pm f p a := by
  unfold linU; positivity

/-- Pointwise bound for the output charge. -/
lemma slotG_norm_le (h : PortBd T0 P0 Pm A R) (p : Fin D) (c : ℂ) (d : ℝ) (f : Fin D → ℂ)
    (a : Fin D) :
    ‖slotG T0 P0 p c d f a‖ ≤ ‖T0 a p‖ * (Pm * ‖c‖ * linU T0 P0 Pm f p a +
      |d| * Pm ^ 2 * (‖T0 a p‖ * ∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖)) := by
  classical
  have hPm := h.Pm_nn
  have hU := linU_nonneg (T0 := T0) (P0 := P0) hPm f p a
  have hq0 : 0 ≤ ∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖ := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hap : a = p
  · have h0 : slotG T0 P0 p c d f a = 0 := by
      unfold slotG slotW
      exact Finset.sum_eq_zero fun b _ => by simp [hap]
    rw [h0, norm_zero]; positivity
  let S1 : ℂ := ∑ b ∈ Finset.univ.erase p, T0 p b * vA T0 P0 f a b
  let S2 : ℂ := ∑ b ∈ Finset.univ.erase p, star (T0 p b) * vB T0 P0 f a b
  let S3 : ℂ := ∑ b ∈ Finset.univ.erase p, ((P0 b * ‖T0 p b‖ ^ 2 : ℝ) : ℂ) * (f a - f b)
  have hsplit : slotG T0 P0 p c d f a =
      -((P0 a : ℂ) * c * T0 a p * S1) - (P0 a : ℂ) * star c * star (T0 a p) * S2 +
        ((d * P0 a * ‖T0 a p‖ ^ 2 : ℝ) : ℂ) * S3 := by
    unfold slotG
    rw [← Finset.sum_erase Finset.univ (a := p)
      (f := fun b => (slotW T0 P0 p c d a b : ℂ) * (f a - f b)) (by simp [slotW])]
    dsimp only [S1, S2, S3]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbp := (Finset.mem_erase.mp hb).1
    have hre : (((c * star (T0 a b) * T0 a p * T0 p b).re : ℝ) : ℂ) =
        (c * star (T0 a b) * T0 a p * T0 p b +
          star c * T0 a b * star (T0 a p) * star (T0 p b)) / 2 := by
      rw [Complex.re_eq_add_conj]
      simp only [map_mul, Complex.star_def, Complex.conj_conj]
    unfold slotW vA vB
    rw [ite_eq_left ⟨hap, hbp⟩]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [hre]; ring
  have hS1 : ‖S1‖ ≤ ‖(T0 *ᵥ vA T0 P0 f a) p‖ + Pm * (‖T0 p p‖ * ‖T0 a p‖ * ‖f a - f p‖) := by
    have h1 : S1 = (T0 *ᵥ vA T0 P0 f a) p - T0 p p * vA T0 P0 f a p := by
      dsimp only [S1]
      rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ p)]; rfl
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    unfold vA
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.P_nn p),
      norm_star]
    have := mul_le_mul_of_nonneg_right (h.P_le p)
      (by positivity : 0 ≤ ‖T0 p p‖ * ‖T0 a p‖ * ‖f a - f p‖)
    linarith
  have hS2 : ‖S2‖ ≤ ‖(T0.map (starRingEnd ℂ) *ᵥ vB T0 P0 f a) p‖ +
      Pm * (‖T0 p p‖ * ‖T0 a p‖ * ‖f a - f p‖) := by
    have h1 : S2 = (T0.map (starRingEnd ℂ) *ᵥ vB T0 P0 f a) p -
        star (T0 p p) * vB T0 P0 f a p := by
      dsimp only [S2]
      rw [eq_sub_iff_add_eq, Finset.sum_erase_add Finset.univ
        (fun b => star (T0 p b) * vB T0 P0 f a b) (Finset.mem_univ p)]; rfl
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    unfold vB
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.P_nn p),
      norm_star]
    have := mul_le_mul_of_nonneg_right (h.P_le p)
      (by positivity : 0 ≤ ‖T0 p p‖ * ‖T0 a p‖ * ‖f a - f p‖)
    linarith
  have hS3 : ‖S3‖ ≤ Pm * ∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun b _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Finset.univ)
        fun _ _ _ => by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (h.P_nn b) (sq_nonneg _)), mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.P_le b) (by positivity)
  have hn1 : ‖(P0 a : ℂ) * c * T0 a p * S1‖ ≤ Pm * ‖c‖ * ‖T0 a p‖ * ‖S1‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.P_nn a)]
    have := mul_le_mul_of_nonneg_right (h.P_le a) (by positivity : 0 ≤ ‖c‖ * ‖T0 a p‖ * ‖S1‖)
    linarith
  have hn2 : ‖(P0 a : ℂ) * star c * star (T0 a p) * S2‖ ≤ Pm * ‖c‖ * ‖T0 a p‖ * ‖S2‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h.P_nn a)]
    have := mul_le_mul_of_nonneg_right (h.P_le a) (by positivity : 0 ≤ ‖c‖ * ‖T0 a p‖ * ‖S2‖)
    linarith
  have hn3 : ‖((d * P0 a * ‖T0 a p‖ ^ 2 : ℝ) : ℂ) * S3‖ ≤ |d| * Pm * ‖T0 a p‖ ^ 2 * ‖S3‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (h.P_nn a),
      abs_of_nonneg (sq_nonneg ‖T0 a p‖)]
    have := mul_le_mul_of_nonneg_right (h.P_le a) (by positivity : 0 ≤ |d| * ‖T0 a p‖ ^ 2 * ‖S3‖)
    linarith
  rw [hsplit]
  have htri : ‖-((P0 a : ℂ) * c * T0 a p * S1) - (P0 a : ℂ) * star c * star (T0 a p) * S2 +
        ((d * P0 a * ‖T0 a p‖ ^ 2 : ℝ) : ℂ) * S3‖ ≤
      ‖(P0 a : ℂ) * c * T0 a p * S1‖ + ‖(P0 a : ℂ) * star c * star (T0 a p) * S2‖ +
        ‖((d * P0 a * ‖T0 a p‖ ^ 2 : ℝ) : ℂ) * S3‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
    rw [norm_neg]
  refine htri.trans ?_
  have e1 := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ Pm * ‖c‖ * ‖T0 a p‖)
  have e2 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ Pm * ‖c‖ * ‖T0 a p‖)
  have e3 := mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ |d| * Pm * ‖T0 a p‖ ^ 2)
  unfold linU
  linarith

lemma linU_sq_le (h : PortBd T0 P0 Pm A R) (f : Fin D → ℂ) (p a : Fin D) :
    linU T0 P0 Pm f p a ^ 2 ≤
      3 * linY T0 P0 f p a + 12 * Pm ^ 2 * A * (‖T0 a p‖ ^ 2 * ‖f a - f p‖ ^ 2) := by
  have h1 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2) + 3 * z ^ 2 := fun x y z => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  refine (h1 _ _ _).trans (add_le_add le_rfl ?_)
  have h2 := mul_le_mul_of_nonneg_right (h.ent p p)
    (by have := h.Pm_nn; positivity : 0 ≤ 12 * Pm ^ 2 * (‖T0 a p‖ ^ 2 * ‖f a - f p‖ ^ 2))
  linarith

private lemma add_sq_two (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- **Two-norm of the output charge.** -/
lemma slotG_two_le (h : PortBd T0 P0 Pm A R) (p : Fin D) (c : ℂ) (d : ℝ) (f : Fin D → ℂ) :
    Traces.vecNormSq (slotG T0 P0 p c d f) ≤
      6 * Pm ^ 2 * ‖c‖ ^ 2 * (∑ a, ‖T0 a p‖ ^ 2 * linY T0 P0 f p a) +
      24 * Pm ^ 4 * A ^ 2 * ‖c‖ ^ 2 * edgeE T0 f p + 8 * Pm ^ 4 * A * R ^ 2 * d ^ 2 * edgeE T0 f p := by
  have hPm := h.Pm_nn
  have hA := h.A_nn
  have hpt : ∀ a, ‖slotG T0 P0 p c d f a‖ ^ 2 ≤
      6 * Pm ^ 2 * ‖c‖ ^ 2 * (‖T0 a p‖ ^ 2 * linY T0 P0 f p a) +
      24 * Pm ^ 4 * A ^ 2 * ‖c‖ ^ 2 * (‖T0 a p‖ ^ 2 * ‖f a - f p‖ ^ 2) +
      2 * Pm ^ 4 * A * d ^ 2 * (‖T0 a p‖ ^ 2 * (∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖) ^ 2) := fun a => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (slotG_norm_le h p c d f a) 2
    set q := ∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖
    have h2 : (‖T0 a p‖ * (Pm * ‖c‖ * linU T0 P0 Pm f p a + |d| * Pm ^ 2 * (‖T0 a p‖ * q))) ^ 2 ≤
        2 * Pm ^ 2 * ‖c‖ ^ 2 * ‖T0 a p‖ ^ 2 * linU T0 P0 Pm f p a ^ 2 +
          2 * Pm ^ 4 * d ^ 2 * ‖T0 a p‖ ^ 2 * (‖T0 a p‖ ^ 2 * q ^ 2) := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left (add_sq_two _ _) (sq_nonneg _)).trans_eq ?_
      rw [show (|d| * Pm ^ 2 * (‖T0 a p‖ * q)) ^ 2 = |d| ^ 2 * Pm ^ 4 * (‖T0 a p‖ ^ 2 * q ^ 2) by ring,
        sq_abs]
      ring
    have h4 := mul_le_mul_of_nonneg_left (linU_sq_le h f p a)
      (by positivity : 0 ≤ 2 * Pm ^ 2 * ‖c‖ ^ 2 * ‖T0 a p‖ ^ 2)
    have h5 := mul_le_mul_of_nonneg_right (h.ent a p)
      (by positivity : 0 ≤ 24 * Pm ^ 4 * A * ‖c‖ ^ 2 * (‖T0 a p‖ ^ 2 * ‖f a - f p‖ ^ 2))
    have h6 := mul_le_mul_of_nonneg_right (h.ent a p)
      (by positivity : 0 ≤ 2 * Pm ^ 4 * d ^ 2 * (‖T0 a p‖ ^ 2 * q ^ 2))
    linarith
  have hq := mul_le_mul_of_nonneg_left (sum_q_sq_le h p f)
    (by positivity : 0 ≤ 2 * Pm ^ 4 * A * d ^ 2)
  calc Traces.vecNormSq (slotG T0 P0 p c d f) ≤ _ := Finset.sum_le_sum fun a _ => hpt a
    _ = 6 * Pm ^ 2 * ‖c‖ ^ 2 * (∑ a, ‖T0 a p‖ ^ 2 * linY T0 P0 f p a) +
        24 * Pm ^ 4 * A ^ 2 * ‖c‖ ^ 2 * edgeE T0 f p +
        2 * Pm ^ 4 * A * d ^ 2 * ∑ a, ‖T0 a p‖ ^ 2 * (∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]; rfl
    _ ≤ _ := by linarith

/-- **One-norm of the output charge.** -/
lemma slotG_one_le (h : PortBd T0 P0 Pm A R) (p : Fin D) (c : ℂ) (d : ℝ) (f : Fin D → ℂ) :
    (TrialUpdates.vecL1Norm (slotG T0 P0 p c d f)) ^ 2 ≤
      6 * Pm ^ 2 * R * ‖c‖ ^ 2 * (∑ a, linY T0 P0 f p a) +
      24 * Pm ^ 4 * A * R * ‖c‖ ^ 2 * edgeE T0 f p + 8 * Pm ^ 4 * R ^ 3 * d ^ 2 * edgeE T0 f p := by
  have hPm := h.Pm_nn
  have hA := h.A_nn
  have hR := h.R_nn
  let Z : Fin D → ℝ := fun a => Pm * ‖c‖ * linU T0 P0 Pm f p a +
      |d| * Pm ^ 2 * (‖T0 a p‖ * ∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖)
  have hZ : ∀ a, Z a ^ 2 ≤ 6 * Pm ^ 2 * ‖c‖ ^ 2 * linY T0 P0 f p a +
      24 * Pm ^ 4 * A * ‖c‖ ^ 2 * (‖T0 a p‖ ^ 2 * ‖f a - f p‖ ^ 2) +
      2 * Pm ^ 4 * d ^ 2 * (‖T0 a p‖ ^ 2 * (∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖) ^ 2) := fun a => by
    dsimp only [Z]
    set q := ∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖
    refine (add_sq_two _ _).trans ?_
    rw [show (|d| * Pm ^ 2 * (‖T0 a p‖ * q)) ^ 2 = |d| ^ 2 * Pm ^ 4 * (‖T0 a p‖ ^ 2 * q ^ 2) by ring,
      sq_abs]
    have h4 := mul_le_mul_of_nonneg_left (linU_sq_le h f p a)
      (by positivity : 0 ≤ 2 * Pm ^ 2 * ‖c‖ ^ 2)
    linarith
  have hsum : ∑ a, Z a ^ 2 ≤ 6 * Pm ^ 2 * ‖c‖ ^ 2 * (∑ a, linY T0 P0 f p a) +
      24 * Pm ^ 4 * A * ‖c‖ ^ 2 * edgeE T0 f p + 8 * Pm ^ 4 * R ^ 2 * d ^ 2 * edgeE T0 f p := by
    have hq := mul_le_mul_of_nonneg_left (sum_q_sq_le h p f)
      (by positivity : 0 ≤ 2 * Pm ^ 4 * d ^ 2)
    calc _ ≤ _ := Finset.sum_le_sum fun a _ => hZ a
      _ = 6 * Pm ^ 2 * ‖c‖ ^ 2 * (∑ a, linY T0 P0 f p a) +
          24 * Pm ^ 4 * A * ‖c‖ ^ 2 * edgeE T0 f p +
          2 * Pm ^ 4 * d ^ 2 * ∑ a, ‖T0 a p‖ ^ 2 * (∑ b, ‖T0 p b‖ ^ 2 * ‖f a - f b‖) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]; rfl
      _ ≤ _ := by linarith
  have h1 : TrialUpdates.vecL1Norm (slotG T0 P0 p c d f) ≤ ∑ a, ‖T0 a p‖ * Z a :=
    Finset.sum_le_sum fun a _ => slotG_norm_le h p c d f a
  have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) h1 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) (fun a => ‖T0 a p‖) Z
  calc _ ≤ _ := h2
    _ ≤ _ := h3
    _ ≤ R * (6 * Pm ^ 2 * ‖c‖ ^ 2 * (∑ a, linY T0 P0 f p a) +
      24 * Pm ^ 4 * A * ‖c‖ ^ 2 * edgeE T0 f p + 8 * Pm ^ 4 * R ^ 2 * d ^ 2 * edgeE T0 f p) :=
        mul_le_mul (h.col p) hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) hR
    _ = _ := by ring

/-! ### Sums over the deleted port -/

lemma sum_vA_le (h : PortBd T0 P0 Pm A R) (f : Fin D → ℂ) :
    ∑ a, Traces.vecNormSq (vA T0 P0 f a) ≤
      Pm ^ 2 * ∑ a, ∑ b, ‖T0 a b‖ ^ 2 * ‖f a - f b‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold Traces.vecNormSq vA; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.P_nn b),
    mul_pow, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.P_nn b) (h.P_le b) 2) (by positivity)

lemma sum_vB_le (h : PortBd T0 P0 Pm A R) (f : Fin D → ℂ) :
    ∑ a, Traces.vecNormSq (vB T0 P0 f a) ≤
      Pm ^ 2 * ∑ a, ∑ b, ‖T0 a b‖ ^ 2 * ‖f a - f b‖ ^ 2 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) (sum_vA_le h f)
  unfold Traces.vecNormSq vB vA
  exact Finset.sum_congr rfl fun b _ => by rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star]

private lemma opNormLe_sq {M : Matrix (Fin D) (Fin D) ℂ} {C : ℝ} (hM : Traces.OpNormLe M C)
    (x : Fin D → ℂ) : Traces.vecNormSq (M *ᵥ x) ≤ C ^ 2 * Traces.vecNormSq x :=
  (Traces.opNormLe_iff_sq _ hM.1).mp hM x

/-- One-norm weight: `∑_p ∑_a |(T v^a)_p|²`. -/
lemma sum_linY_le (h : PortBd T0 P0 Pm A R) (f : Fin D → ℂ) {CT B : ℝ}
    (hT : Traces.OpNormLe T0 CT) (hB : ∑ a, ∑ b, ‖T0 a b‖ ^ 2 * ‖f a - f b‖ ^ 2 ≤ B) :
    ∑ p, ∑ a, linY T0 P0 f p a ≤ 2 * CT ^ 2 * Pm ^ 2 * B := by
  have hTc := opNormLe_map_star T0 hT
  rw [Finset.sum_comm]
  have h1 : ∀ a, ∑ p, linY T0 P0 f p a ≤
      CT ^ 2 * Traces.vecNormSq (vA T0 P0 f a) + CT ^ 2 * Traces.vecNormSq (vB T0 P0 f a) := fun a => by
    unfold linY; rw [Finset.sum_add_distrib]
    exact add_le_add (opNormLe_sq hT _) (opNormLe_sq hTc _)
  calc _ ≤ _ := Finset.sum_le_sum fun a _ => h1 a
    _ = CT ^ 2 * (∑ a, Traces.vecNormSq (vA T0 P0 f a) + ∑ a, Traces.vecNormSq (vB T0 P0 f a)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ CT ^ 2 * (Pm ^ 2 * B + Pm ^ 2 * B) := by
        have hm := mul_le_mul_of_nonneg_left hB (sq_nonneg Pm)
        exact mul_le_mul_of_nonneg_left
          (add_le_add ((sum_vA_le h f).trans hm) ((sum_vB_le h f).trans hm)) (sq_nonneg _)
    _ = _ := by ring

/-- Two-norm weight: `∑_p ∑_a |T_{ap}|² |(T v^a)_p|²`, by the weighted Gram bound. -/
lemma sum_linY_weighted_le (h : PortBd T0 P0 Pm A R) (f : Fin D → ℂ) {G B : ℝ}
    (hG : ∀ a, Traces.OpNormLe (Matrix.diagonal (fun i => T0 i a) * T0) G)
    (hGc : ∀ a, Traces.OpNormLe (Matrix.diagonal (fun i => T0 i a) * T0.map (starRingEnd ℂ)) G)
    (hB : ∑ a, ∑ b, ‖T0 a b‖ ^ 2 * ‖f a - f b‖ ^ 2 ≤ B) :
    ∑ p, ∑ a, ‖T0 a p‖ ^ 2 * linY T0 P0 f p a ≤ 2 * G ^ 2 * Pm ^ 2 * B := by
  rw [Finset.sum_comm]
  have hw : ∀ (M : Matrix (Fin D) (Fin D) ℂ) (x : Fin D → ℂ) (a : Fin D),
      ∑ p, ‖T0 a p‖ ^ 2 * ‖(M *ᵥ x) p‖ ^ 2 =
        Traces.vecNormSq ((Matrix.diagonal (fun i => T0 i a) * M) *ᵥ x) := fun M x a => by
    unfold Traces.vecNormSq
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, norm_mul, mul_pow, h.sym a p]
  have h1 : ∀ a, ∑ p, ‖T0 a p‖ ^ 2 * linY T0 P0 f p a ≤
      G ^ 2 * Traces.vecNormSq (vA T0 P0 f a) + G ^ 2 * Traces.vecNormSq (vB T0 P0 f a) := fun a => by
    unfold linY
    simp only [mul_add]
    rw [Finset.sum_add_distrib, hw, hw]
    exact add_le_add (opNormLe_sq (hG a) _) (opNormLe_sq (hGc a) _)
  calc _ ≤ _ := Finset.sum_le_sum fun a _ => h1 a
    _ = G ^ 2 * (∑ a, Traces.vecNormSq (vA T0 P0 f a) + ∑ a, Traces.vecNormSq (vB T0 P0 f a)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ G ^ 2 * (Pm ^ 2 * B + Pm ^ 2 * B) := by
        have hm := mul_le_mul_of_nonneg_left hB (sq_nonneg Pm)
        exact mul_le_mul_of_nonneg_left
          (add_le_add ((sum_vA_le h f).trans hm) ((sum_vB_le h f).trans hm)) (sq_nonneg _)
    _ = _ := by ring

lemma sum_edgeE_eq (T0 : Matrix (Fin D) (Fin D) ℂ) (f : Fin D → ℂ) :
    ∑ p, edgeE T0 f p = ∑ a, ∑ b, ‖T0 a b‖ ^ 2 * ‖f a - f b‖ ^ 2 := by
  unfold edgeE; exact Finset.sum_comm

end

end Anderson3D.GapAL
