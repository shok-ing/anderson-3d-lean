import Anderson3D.GapALegalFormLoc

/-!
# Part A, O1: tile ports and global ports in the energy form

A site which is not a slot carries two global ports and one tile port.  `ℓ` sends a global port of the
box to its tile port, `γ` is its share of the weight.  `fib_dirE`: a form whose weights factor through
`ℓ` is the tile form of the averaged function plus a variance term.
-/

namespace Anderson3D.GapALegalForm

open AndersonTools

noncomputable section

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']

/-- Average over the fibre of a tile port. -/
def fibAvg (l : Ω → Ω') (γ : Ω → ℝ) (f : Ω → ℂ) (a : Ω') : ℂ :=
  ∑ p, if l p = a then (γ p : ℂ) * f p else 0

/-- Variance over the fibre of a tile port. -/
def fibVar (l : Ω → Ω') (γ : Ω → ℝ) (f : Ω → ℂ) (a : Ω') : ℝ :=
  ∑ p, if l p = a then γ p * ‖f p - fibAvg l γ f a‖ ^ 2 else 0

/-- Total weight of the fibre. -/
def fibSum (l : Ω → Ω') (γ : Ω → ℝ) (a : Ω') : ℝ := ∑ p, if l p = a then γ p else 0

/-- Pulled back weights. -/
def pullW (l : Ω → Ω') (γ : Ω → ℝ) (W : Ω' → Ω' → ℝ) (p p' : Ω) : ℝ := γ p * γ p' * W (l p) (l p')

omit [Fintype Ω'] in
lemma fibVar_nonneg {l : Ω → Ω'} {γ : Ω → ℝ} (hγ : ∀ p, 0 ≤ γ p) (f : Ω → ℂ) (a : Ω') :
    0 ≤ fibVar l γ f a :=
  Finset.sum_nonneg fun p _ => by
    split_ifs
    · exact mul_nonneg (hγ p) (sq_nonneg _)
    · exact le_rfl

omit [Fintype Ω'] in
lemma fib_shift {l : Ω → Ω'} {γ : Ω → ℝ} {a : Ω'} (h : fibSum l γ a = 1) (f : Ω → ℂ) (z : ℂ) :
    ∑ p, (if l p = a then γ p * ‖f p - z‖ ^ 2 else 0) =
      fibVar l γ f a + ‖fibAvg l γ f a - z‖ ^ 2 := by
  set m := fibAvg l γ f a with hm
  have hre : m.re = ∑ p, if l p = a then γ p * (f p).re else 0 := by
    rw [hm]; unfold fibAvg; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have him : m.im = ∑ p, if l p = a then γ p * (f p).im else 0 := by
    rw [hm]; unfold fibAvg; rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have key : ∀ p, (if l p = a then γ p * ‖f p - z‖ ^ 2 else 0) =
      (if l p = a then γ p * ‖f p - m‖ ^ 2 else 0) +
        ((m.re ^ 2 * (-1) + z.re ^ 2 + (m.im ^ 2 * (-1) + z.im ^ 2)) * (if l p = a then γ p else 0) +
          (2 * (m.re - z.re) * (if l p = a then γ p * (f p).re else 0) +
            2 * (m.im - z.im) * (if l p = a then γ p * (f p).im else 0))) := fun p => by
    split_ifs
    · rw [norm_sq_re_im, norm_sq_re_im, Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im]
      ring
    · ring
  rw [Finset.sum_congr rfl fun p _ => key p]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hre, ← him, show ∑ p, (if l p = a then γ p else 0) = 1 from h, norm_sq_re_im (m - z),
    Complex.sub_re, Complex.sub_im]
  change fibVar l γ f a + _ = _
  ring

/-- Every fibre has weight one, or the weights vanish at its tile port. -/
def FibOK (l : Ω → Ω') (γ : Ω → ℝ) (W : Ω' → Ω' → ℝ) : Prop :=
  ∀ a, fibSum l γ a = 1 ∨ ((∀ b, W a b = 0) ∧ ∀ b, W b a = 0)

/-- **Form with pulled back weights.** -/
theorem fib_dirE {l : Ω → Ω'} {γ : Ω → ℝ} {W : Ω' → Ω' → ℝ} (hW : ∀ a b, W b a = W a b)
    (h : FibOK l γ W) (f : Ω → ℂ) :
    dirE (pullW l γ W) f = dirE W (fibAvg l γ f) + ∑ a, fibVar l γ f a * ∑ b, W a b := by
  have hpair : ∀ a b, W a b * ∑ p, ∑ p', (if l p = a then (if l p' = b then
      γ p * (γ p' * ‖f p - f p'‖ ^ 2) else 0) else 0) =
        W a b * (‖fibAvg l γ f a - fibAvg l γ f b‖ ^ 2 + fibVar l γ f a + fibVar l γ f b) := by
    intro a b
    rcases h a with ha | ha
    swap
    · rw [ha.1 b, zero_mul, zero_mul]
    rcases h b with hb | hb
    swap
    · rw [hb.2 a, zero_mul, zero_mul]
    congr 1
    have h1 : ∀ p, ∑ p', (if l p = a then (if l p' = b then γ p * (γ p' * ‖f p - f p'‖ ^ 2) else 0)
        else 0) = (if l p = a then γ p * ‖f p - fibAvg l γ f b‖ ^ 2 else 0) +
          fibVar l γ f b * (if l p = a then γ p else 0) := fun p => by
      split_ifs with hp
      · have h2 := fib_shift hb f (f p)
        have h3 : ∑ p', (if l p' = b then γ p * (γ p' * ‖f p - f p'‖ ^ 2) else 0) =
            γ p * ∑ p', (if l p' = b then γ p' * ‖f p' - f p‖ ^ 2 else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p' _ => by
            split_ifs
            · rw [norm_sub_rev]
            · ring
        rw [h3, h2, norm_sub_rev]; ring
      · simp
    rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, ← Finset.mul_sum,
      fib_shift ha f, show ∑ p, (if l p = a then γ p else 0) = 1 from ha]
    ring
  have hL : ∑ p, ∑ p', pullW l γ W p p' * ‖f p - f p'‖ ^ 2 = ∑ a, ∑ b, W a b *
      ∑ p, ∑ p', (if l p = a then (if l p' = b then γ p * (γ p' * ‖f p - f p'‖ ^ 2) else 0) else 0) := by
    have h1 : ∀ p p', pullW l γ W p p' * ‖f p - f p'‖ ^ 2 = ∑ a, ∑ b, W a b *
        (if l p = a then (if l p' = b then γ p * (γ p' * ‖f p - f p'‖ ^ 2) else 0) else 0) := by
      intro p p'
      rw [Finset.sum_eq_single (l p), Finset.sum_eq_single (l p')]
      · simp only [↓reduceIte]; unfold pullW; ring
      · intro b _ hb; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hb), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right (Ne.symm ha), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  unfold dirE
  rw [hL, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpair a b]
  simp only [mul_add, Finset.sum_add_distrib]
  have h2 : ∑ a, ∑ b, W a b * fibVar l γ f b = ∑ a, ∑ b, W a b * fibVar l γ f a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hW]
  have h3 : ∑ a, fibVar l γ f a * ∑ b, W a b = ∑ a, ∑ b, W a b * fibVar l γ f a :=
    Finset.sum_congr rfl fun a _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [h2, h3]; ring

/-! ### The trace on the box from the tile Schur complement -/

section Elim

variable [DecidableEq Ω]

/-- Schur weights of the eliminated tile ports `V`. -/
def tileSchur (V : Finset Ω') (W : Ω' → Ω' → ℝ) (a b : Ω') : ℝ :=
  ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, W a u.1 *
    (Matrix.of fun (u v : {v // v ∈ V}) => TrialUpdates.graphLaplacian W u.1 v.1)⁻¹ u v * W v.1 b

/-- Weights of the trace: survivors, plus the Schur weights. -/
def redW (V : Finset Ω') (W : Ω' → Ω' → ℝ) (a b : Ω') : ℝ :=
  if a ∉ V ∧ b ∉ V then W a b + tileSchur V W a b else 0

/-- **Elimination of tile ports**: the reduced form is the minimum over the values on `V`, attained at
the harmonic extension.  The input is that the eliminated block is invertible. -/
def ElimAt (V : Finset Ω') (W : Ω' → Ω' → ℝ) : Prop :=
  (∀ g : Ω' → ℂ, dirE (redW V W) g ≤ dirE W g) ∧
    (∀ g : Ω' → ℂ, ∃ g' : Ω' → ℂ, (∀ a ∉ V, g' a = g a) ∧ dirE W g' ≤ dirE (redW V W) g) ∧
      (∀ a b, redW V W b a = redW V W a b) ∧ ∀ a ∉ V, ∑ b, redW V W a b = ∑ b, W a b

end Elim

end

end Anderson3D.GapALegalForm
