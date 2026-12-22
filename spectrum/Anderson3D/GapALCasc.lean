import Anderson3D.TrialUpdates

/-!
# Part A, channel `L`: two-norm and one-norm of the cascade outputs

For a real weight `w` the Laplacian output is
`lapOut w f a = ∑ j, w a j (f a - f j)`. The bounds are by the local energy `B_N(f)`
(`TrialUpdates.localEnergyB`), which sees only differences of `f`; they can therefore be used with
tests `f = α + v` where `v` is only bounded up to a constant.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D AndersonTools

noncomputable section

section Generic

variable {Port : Type*} [Fintype Port]

/-- Output of the graph Laplacian with weight `w`. -/
def lapOut (w : Port → Port → ℝ) (f : Port → ℂ) (a : Port) : ℂ :=
  ∑ j : Port, (w a j : ℂ) * (f a - f j)

lemma edge_nonneg {F : Matrix Port Port ℝ} (hF : ∀ i j, 0 ≤ F i j) (f : Port → ℂ) (z : Port) :
    0 ≤ TrialUpdates.localEdgeEnergy F f z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hF _ _) (sq_nonneg _)

lemma localEnergyB_mono {F : Matrix Port Port ℝ} (hF : ∀ i j, 0 ≤ F i j) {N N' : Finset Port}
    (h : N ⊆ N') (f : Port → ℂ) :
    TrialUpdates.localEnergyB F N f ≤ TrialUpdates.localEnergyB F N' f := by
  unfold TrialUpdates.localEnergyB
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg h fun z _ _ => edge_nonneg hF f z) ?_
  exact (Finset.sum_le_sum fun z _ => Finset.sum_le_sum_of_subset_of_nonneg h
    fun _ _ _ => sq_nonneg _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `∑_j F j z ‖f j - f z‖ ≤ √C √E_z`. -/
lemma sum_F_diff_le {F : Matrix Port Port ℝ} (hF : ∀ i j, 0 ≤ F i j) {C_row : ℝ} (hC : 0 ≤ C_row)
    (hcol : ∀ z, ∑ i, F i z ≤ C_row) (f : Port → ℂ) (z : Port) :
    ∑ j, F j z * ‖f j - f z‖ ≤
      Real.sqrt C_row * Real.sqrt (TrialUpdates.localEdgeEnergy F f z) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (F j z))
    (fun j => Real.sqrt (F j z) * ‖f j - f z‖)
  have hl : ∑ j, Real.sqrt (F j z) * (Real.sqrt (F j z) * ‖f j - f z‖) = ∑ j, F j z * ‖f j - f z‖ :=
    Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hF j z)]
  have h1 : ∑ j, Real.sqrt (F j z) ^ 2 ≤ C_row := by simpa [Real.sq_sqrt (hF _ z)] using hcol z
  have h2 : ∑ j, (Real.sqrt (F j z) * ‖f j - f z‖) ^ 2 = TrialUpdates.localEdgeEnergy F f z :=
    Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hF j z)]
  rw [hl, h2] at hcs
  rw [← Real.sqrt_mul hC]
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_right h1 (edge_nonneg hF f z)))

omit [Fintype Port] in
/-- Cauchy–Schwarz on a finite set of pairs. -/
lemma sq_sum_pairs_le (N : Finset Port) (X : Port → Port → ℝ) :
    (∑ z ∈ N, ∑ z' ∈ N, X z z') ^ 2 ≤ (N.card : ℝ) ^ 2 * ∑ z ∈ N, ∑ z' ∈ N, X z z' ^ 2 := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  have h := Finset.sum_mul_sq_le_sq_mul_sq (N ×ˢ N) (fun _ => (1 : ℝ)) (fun p => X p.1 p.2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product] at h
  refine h.trans_eq ?_
  push_cast; ring

/-- Pointwise output of a weight with a bridge majorant. -/
lemma bridge_out_pt {F : Matrix Port Port ℝ} (hF : ∀ i j, 0 ≤ F i j) {C_row K : ℝ}
    (hC : 0 ≤ C_row) (hK : 0 ≤ K) (hcol : ∀ z, ∑ i, F i z ≤ C_row) (N : Finset Port)
    (w : Port → Port → ℝ) (hw : ∀ a j, |w a j| ≤ K * ∑ z ∈ N, ∑ z' ∈ N, F a z * F j z')
    (f : Port → ℂ) (a : Port) :
    ‖lapOut w f a‖ ≤ K * ∑ z ∈ N, ∑ z' ∈ N, F a z * (C_row * ‖f a - f z‖ + C_row * ‖f z - f z'‖ +
      Real.sqrt C_row * Real.sqrt (TrialUpdates.localEdgeEnergy F f z')) := by
  have h1 : ∀ j, ‖(w a j : ℂ) * (f a - f j)‖ ≤ K * ∑ z ∈ N, ∑ z' ∈ N,
      F a z * (F j z' * ‖f a - f z‖ + F j z' * ‖f z - f z'‖ + F j z' * ‖f j - f z'‖) := fun j => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (hw a j) (norm_nonneg _)).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hK
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z' _ => ?_
    have htri : ‖f a - f j‖ ≤ ‖f a - f z‖ + ‖f z - f z'‖ + ‖f j - f z'‖ := by
      have h := norm_add₃_le (a := f a - f z) (b := f z - f z') (c := f z' - f j)
      rw [show f a - f z + (f z - f z') + (f z' - f j) = f a - f j by ring,
        norm_sub_rev (f z') (f j)] at h
      exact h
    have := mul_le_mul_of_nonneg_left htri (mul_nonneg (hF a z) (hF j z'))
    linarith
  unfold lapOut
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hK
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z' _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hF a z)
  have h2 := mul_le_mul_of_nonneg_right (hcol z') (norm_nonneg (f a - f z))
  have h3 := mul_le_mul_of_nonneg_right (hcol z') (norm_nonneg (f z - f z'))
  have h4 := sum_F_diff_le hF hC hcol f z'
  linarith

/-- **Bridge and quadratic outputs**: if `|w a j| ≤ K ∑_{z,z' ∈ N} F a z F j z'`,
`w` vanishes for outputs off `S`, and `F a z ≤ Fs` for `a ∈ S`, `z ∈ N`, then the output has
one-norm squared `≤ M` and two-norm squared `≤ Fs M`, `M = 6 K² |N|³ C⁴ B_N(f)`. -/
theorem bridge_out_norms {F : Matrix Port Port ℝ} (hF : ∀ i j, 0 ≤ F i j) {C_row K Fs : ℝ}
    (hC : 1 ≤ C_row) (hK : 0 ≤ K) (hFs : 0 ≤ Fs) (hcol : ∀ z, ∑ i, F i z ≤ C_row)
    (N S : Finset Port) (hsup : ∀ a ∈ S, ∀ z ∈ N, F a z ≤ Fs) (w : Port → Port → ℝ)
    (hw0 : ∀ a, a ∉ S → ∀ j, w a j = 0)
    (hw : ∀ a j, |w a j| ≤ K * ∑ z ∈ N, ∑ z' ∈ N, F a z * F j z') (f : Port → ℂ) :
    TrialUpdates.vecL1Norm (lapOut w f) ^ 2 ≤
        6 * K ^ 2 * (N.card : ℝ) ^ 3 * C_row ^ 4 * TrialUpdates.localEnergyB F N f ∧
      Traces.vecNormSq (lapOut w f) ≤
        Fs * (6 * K ^ 2 * (N.card : ℝ) ^ 3 * C_row ^ 4 * TrialUpdates.localEnergyB F N f) := by
  have hC0 : 0 ≤ C_row := by linarith
  set E : Port → ℝ := TrialUpdates.localEdgeEnergy F f with hE
  have hEn : ∀ z, 0 ≤ E z := edge_nonneg hF f
  set n : ℝ := (N.card : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set DD : ℝ := ∑ z ∈ N, ∑ z' ∈ N, ‖f z - f z'‖ ^ 2 with hDDdef
  have hDD : 0 ≤ DD := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set SE : ℝ := ∑ z ∈ N, E z with hSEdef
  have hSE : 0 ≤ SE := Finset.sum_nonneg fun z _ => hEn z
  have hB : TrialUpdates.localEnergyB F N f = SE + DD := rfl
  have hnD : DD ≤ n * DD := by
    rcases N.eq_empty_or_nonempty with h | h
    · have : DD = 0 := by rw [hDDdef, h]; simp
      rw [this]; simp
    · have h1 : (1 : ℝ) ≤ n := by exact Nat.one_le_cast.mpr h.card_pos
      nlinarith
  have hc34 : C_row ^ 3 ≤ C_row ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  have hc24 : C_row ^ 2 ≤ C_row ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  -- sums over pairs of the three kinds of terms
  have hpair : ∀ c1 c2 c3 : ℝ, ∑ z ∈ N, ∑ z' ∈ N, (c1 * E z + c2 * ‖f z - f z'‖ ^ 2 + c3 * E z') =
      c1 * (n * SE) + c2 * DD + c3 * (n * SE) := fun c1 c2 c3 => by
    have e1 : ∑ z ∈ N, ∑ _z' ∈ N, c1 * E z = c1 * (n * SE) := by
      rw [hSEdef, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have e2 : ∑ z ∈ N, ∑ z' ∈ N, c2 * ‖f z - f z'‖ ^ 2 = c2 * DD := by
      simp only [hDDdef, Finset.mul_sum]
    have e3 : ∑ _z ∈ N, ∑ z' ∈ N, c3 * E z' = c3 * (n * SE) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    simp only [Finset.sum_add_distrib]
    rw [e1, e2, e3]
  have hpt := bridge_out_pt hF hC0 hK hcol N w hw f
  have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  constructor
  · have h1 : TrialUpdates.vecL1Norm (lapOut w f) ≤ K * ∑ z ∈ N, ∑ z' ∈ N,
        (C_row * (Real.sqrt C_row * Real.sqrt (E z)) + C_row * (C_row * ‖f z - f z'‖) +
          C_row * (Real.sqrt C_row * Real.sqrt (E z'))) := by
      unfold TrialUpdates.vecL1Norm
      refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hK
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z' _ => ?_
      have e : ∀ a, F a z * (C_row * ‖f a - f z‖ + C_row * ‖f z - f z'‖ +
          Real.sqrt C_row * Real.sqrt (E z')) = C_row * (F a z * ‖f a - f z‖) +
          F a z * (C_row * ‖f z - f z'‖) + F a z * (Real.sqrt C_row * Real.sqrt (E z')) :=
        fun a => by ring
      rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sum_F_diff_le hF hC0 hcol f z) hC0)
        (mul_le_mul_of_nonneg_right (hcol z) (by positivity)))
        (mul_le_mul_of_nonneg_right (hcol z) (by positivity))
    have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => norm_nonneg _) h1 2
    refine h2.trans ?_
    rw [mul_pow]
    have h4 : ∑ z ∈ N, ∑ z' ∈ N, (C_row * (Real.sqrt C_row * Real.sqrt (E z)) +
        C_row * (C_row * ‖f z - f z'‖) + C_row * (Real.sqrt C_row * Real.sqrt (E z'))) ^ 2 ≤
        3 * C_row ^ 3 * (n * SE) + 3 * C_row ^ 4 * DD + 3 * C_row ^ 3 * (n * SE) := by
      rw [← hpair]
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => (h3sq _ _ _).trans_eq ?_
      simp only [mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt (hEn _)]; ring
    have h5 := (sq_sum_pairs_le N _).trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg n))
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg K)).trans ?_
    rw [hB]
    have h6 : 3 * C_row ^ 3 * (n * SE) + 3 * C_row ^ 4 * DD + 3 * C_row ^ 3 * (n * SE) ≤
        6 * (n * (C_row ^ 4 * (SE + DD))) := by
      have a1 := mul_le_mul_of_nonneg_right hc34 (mul_nonneg hn0 hSE)
      have a2 := mul_le_mul_of_nonneg_left hnD (pow_nonneg hC0 4)
      have a3 := mul_nonneg (pow_nonneg hC0 4) (mul_nonneg hn0 hDD)
      linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (sq_nonneg n))
      (sq_nonneg K)).trans_eq ?_
    ring
  · have h1 : ∀ a, ‖lapOut w f a‖ ^ 2 ≤ K ^ 2 * (n ^ 2 * ∑ z ∈ N, ∑ z' ∈ N, Fs * (F a z *
        (3 * (C_row ^ 2 * ‖f a - f z‖ ^ 2 + C_row ^ 2 * ‖f z - f z'‖ ^ 2 + C_row * E z')))) :=
      fun a => by
        by_cases ha : a ∈ S
        · refine (pow_le_pow_left₀ (norm_nonneg _) (hpt a) 2).trans ?_
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ((sq_sum_pairs_le N _).trans
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => Finset.sum_le_sum
              fun z' _ => ?_) (sq_nonneg n))) (sq_nonneg K)
          have h2 := h3sq (C_row * ‖f a - f z‖) (C_row * ‖f z - f z'‖)
            (Real.sqrt C_row * Real.sqrt (E z'))
          simp only [mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt (hEn _)] at h2
          rw [mul_pow]
          have h3 : F a z ^ 2 ≤ Fs * F a z := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hsup a ha z hz) (hF a z)
          refine (mul_le_mul h3 h2 (sq_nonneg _) (mul_nonneg hFs (hF a z))).trans_eq ?_
          ring
        · have h0 : lapOut w f a = 0 := by
            unfold lapOut; exact Finset.sum_eq_zero fun j _ => by rw [hw0 a ha j]; simp
          rw [h0, norm_zero]
          have : 0 ≤ ∑ z ∈ N, ∑ z' ∈ N, Fs * (F a z * (3 * (C_row ^ 2 * ‖f a - f z‖ ^ 2 +
              C_row ^ 2 * ‖f z - f z'‖ ^ 2 + C_row * E z'))) :=
            Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => by
              have := hF a z; have := hEn z'; positivity
          simpa using mul_nonneg (sq_nonneg K) (mul_nonneg (sq_nonneg n) this)
    unfold Traces.vecNormSq
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have h4 : ∑ z ∈ N, ∑ a, ∑ z' ∈ N, Fs * (F a z * (3 * (C_row ^ 2 * ‖f a - f z‖ ^ 2 +
        C_row ^ 2 * ‖f z - f z'‖ ^ 2 + C_row * E z'))) ≤
        Fs * (3 * C_row ^ 2) * (n * SE) + Fs * (3 * C_row ^ 3) * DD +
          Fs * (3 * C_row ^ 2) * (n * SE) := by
      rw [← hpair]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z' _ => ?_
      rw [← Finset.mul_sum]
      have e2 : ∀ a, F a z * (3 * (C_row ^ 2 * ‖f a - f z‖ ^ 2 + C_row ^ 2 * ‖f z - f z'‖ ^ 2 +
          C_row * E z')) = 3 * C_row ^ 2 * (F a z * ‖f a - f z‖ ^ 2) +
          F a z * (3 * (C_row ^ 2 * ‖f z - f z'‖ ^ 2 + C_row * E z')) := fun a => by ring
      rw [Finset.sum_congr rfl fun a _ => e2 a, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      have h5 := mul_le_mul_of_nonneg_right (hcol z) (show 0 ≤ 3 * (C_row ^ 2 * ‖f z - f z'‖ ^ 2 +
        C_row * E z') by have := hEn z'; positivity)
      have h6 : ∑ a, F a z * ‖f a - f z‖ ^ 2 = E z := rfl
      rw [h6]
      refine (mul_le_mul_of_nonneg_left (add_le_add_right h5 (3 * C_row ^ 2 * E z)) hFs).trans_eq ?_
      ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (sq_nonneg n))
      (sq_nonneg K)).trans ?_
    rw [hB]
    have h6 : 3 * C_row ^ 2 * (n * SE) + 3 * C_row ^ 3 * DD + 3 * C_row ^ 2 * (n * SE) ≤
        6 * (n * (C_row ^ 4 * (SE + DD))) := by
      have a1 := mul_le_mul_of_nonneg_right hc24 (mul_nonneg hn0 hSE)
      have a2 := mul_le_mul_of_nonneg_left hnD (pow_nonneg hC0 4)
      have a3 := mul_nonneg (pow_nonneg hC0 4) (mul_nonneg hn0 hDD)
      have a4 := mul_le_mul_of_nonneg_right hc34 hDD
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6
      (mul_nonneg hFs (mul_nonneg (sq_nonneg K) (sq_nonneg n)))
    linarith

/-! ### The linear rank term -/

variable [DecidableEq Port]

/-- One center pair of the linear term, `T_{az} ∑_{j ∈ S} P_j conj(T_{aj}) T_{z'j} (f_a - f_j)`. -/
def linPair (T : Matrix Port Port ℂ) (P : Port → ℝ) (S : Finset Port) (f : Port → ℂ) (z z' : Port)
    (a : Port) : ℂ :=
  if a ∈ S then T a z * ∑ j ∈ S, (P j : ℂ) * star (T a j) * T z' j * (f a - f j) else 0

/-- Two-norm and one-norm of one center pair: the `f_j` part uses the
Gram bound `C₈` and `‖T‖`, the `f_a` part the row bound `ρ` (Ward) and `‖T‖`. -/
lemma linPair_norms (T : Matrix Port Port ℂ) (hT : ∀ a b, T b a = T a b) {P : Port → ℝ}
    {Pm C_row C₈ CT ρ : ℝ} (hP : ∀ j, |P j| ≤ Pm) (hC : 0 ≤ C_row) (hC₈ : 0 ≤ C₈) (hCT : 0 ≤ CT)
    (hcol : ∀ z, ∑ i, TrialUpdates.entryF T i z ≤ C_row) (S : Finset Port) (f : Port → ℂ)
    (z z' : Port)
    (hgram : Traces.OpNormLe (Matrix.diagonal (fun i => T i z) * T.map (starRingEnd ℂ)) C₈)
    (hop : Traces.OpNormLe (T.map (starRingEnd ℂ)) CT)
    (hrow : ∀ a ∈ S, ‖∑ j ∈ S, (P j : ℂ) * star (T a j) * T z' j‖ ≤ ρ) :
    let E := TrialUpdates.localEdgeEnergy (TrialUpdates.entryF T) f
    Traces.vecNormSq (linPair T P S f z z') ≤ 2 * (C₈ ^ 2 * Pm ^ 2 * E z') +
        4 * ρ ^ 2 * (E z + C_row * ‖f z - f z'‖ ^ 2) ∧
      TrialUpdates.vecL1Norm (linPair T P S f z z') ^ 2 ≤
        2 * (C_row * CT ^ 2 * Pm ^ 2) * (E z' + 2 * (E z + C_row * ‖f z - f z'‖ ^ 2)) := by
  intro E
  have hF : ∀ i j, 0 ≤ TrialUpdates.entryF T i j := fun _ _ => sq_nonneg _
  have hEn : ∀ z, 0 ≤ E z := edge_nonneg hF f
  set u : Port → ℂ := fun j => if j ∈ S then (P j : ℂ) * T z' j * (f j - f z') else 0 with hu
  set r : Port → ℂ := fun j => if j ∈ S then (P j : ℂ) * T z' j else 0 with hr
  have hPsq : ∀ j, P j ^ 2 ≤ Pm ^ 2 := fun j => sq_le_sq' (by linarith [abs_le.mp (hP j)])
    (abs_le.mp (hP j)).2
  have hu2 : Traces.vecNormSq u ≤ Pm ^ 2 * E z' := by
    unfold Traces.vecNormSq E TrialUpdates.localEdgeEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [hu]
    split_ifs
    · rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hT j z',
        mul_assoc]
      exact mul_le_mul_of_nonneg_right (hPsq j) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · rw [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hF j z') (sq_nonneg _))
  have hr2 : Traces.vecNormSq r ≤ Pm ^ 2 * C_row := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcol z') (sq_nonneg Pm))
    unfold Traces.vecNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [hr]
    split_ifs
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hT j z']
      exact mul_le_mul_of_nonneg_right (hPsq j) (sq_nonneg _)
    · rw [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (hF j z')
  set Tb : Matrix Port Port ℂ := T.map (starRingEnd ℂ) with hTb
  have hTbr : ∀ a, (Tb *ᵥ r) a = ∑ j ∈ S, (P j : ℂ) * star (T a j) * T z' j := fun a => by
    simp only [Matrix.mulVec, dotProduct, hTb, hr, Matrix.map_apply, mul_ite, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def]; ring
  have hTbu : ∀ a, (Tb *ᵥ u) a = ∑ j ∈ S, (P j : ℂ) * star (T a j) * T z' j * (f j - f z') :=
    fun a => by
      simp only [Matrix.mulVec, dotProduct, hTb, hu, Matrix.map_apply, mul_ite, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def]; ring
  have hsplit : ∀ a ∈ S, linPair T P S f z z' a =
      T a z * (Tb *ᵥ r) a * (f a - f z') - T a z * (Tb *ᵥ u) a := fun a ha => by
    unfold linPair
    rw [ite_eq_left ha, hTbr, hTbu, mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  have hout : ∀ a, a ∉ S → linPair T P S f z z' a = 0 := fun a ha => by
    unfold linPair; rw [ite_eq_right ha]
  have hrowb : ∀ a ∈ S, ‖(Tb *ᵥ r) a‖ ≤ ρ := fun a ha => by rw [hTbr]; exact hrow a ha
  -- the weighted differences `∑ F_{az} ‖f_a - f_{z'}‖²`
  set X : ℝ := E z + C_row * ‖f z - f z'‖ ^ 2 with hX
  have hX0 : 0 ≤ X := by have := hEn z; positivity
  have hXsum : ∑ a, ‖T a z‖ ^ 2 * ‖f a - f z'‖ ^ 2 ≤ 2 * X := by
    calc ∑ a, ‖T a z‖ ^ 2 * ‖f a - f z'‖ ^ 2
        ≤ ∑ a, (2 * (TrialUpdates.entryF T a z * ‖f a - f z‖ ^ 2) +
            TrialUpdates.entryF T a z * (2 * ‖f z - f z'‖ ^ 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 : ‖f a - f z'‖ ≤ ‖f a - f z‖ + ‖f z - f z'‖ := by
            have := norm_add_le (f a - f z) (f z - f z'); rwa [sub_add_sub_cancel] at this
          have h2 : ‖f a - f z'‖ ^ 2 ≤ 2 * ‖f a - f z‖ ^ 2 + 2 * ‖f z - f z'‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [sq_nonneg (‖f a - f z‖ - ‖f z - f z'‖)]
          have := mul_le_mul_of_nonneg_left h2 (hF a z)
          unfold TrialUpdates.entryF at this ⊢
          linarith
      _ ≤ 2 * X := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          have h3 := mul_le_mul_of_nonneg_right (hcol z)
            (show 0 ≤ 2 * ‖f z - f z'‖ ^ 2 by positivity)
          have h4 : ∑ a, TrialUpdates.entryF T a z * ‖f a - f z‖ ^ 2 = E z := rfl
          rw [h4, hX]; linarith
  have hgu : Traces.vecNormSq ((Matrix.diagonal (fun i => T i z) * Tb) *ᵥ u) ≤
      C₈ ^ 2 * (Pm ^ 2 * E z') :=
    ((Traces.opNormLe_iff_sq _ hC₈).mp hgram u).trans (mul_le_mul_of_nonneg_left hu2 (sq_nonneg _))
  have hgu' : ∀ a, ((Matrix.diagonal (fun i => T i z) * Tb) *ᵥ u) a = T a z * (Tb *ᵥ u) a :=
    fun a => by rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  constructor
  · have hpt : ∀ a, ‖linPair T P S f z z' a‖ ^ 2 ≤ 2 * ρ ^ 2 * (‖T a z‖ ^ 2 * ‖f a - f z'‖ ^ 2) +
        2 * ‖((Matrix.diagonal (fun i => T i z) * Tb) *ᵥ u) a‖ ^ 2 := fun a => by
      by_cases ha : a ∈ S
      · rw [hsplit a ha, hgu']
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le (T a z * (Tb *ᵥ r) a * (f a - f z')) (T a z * (Tb *ᵥ u) a)) 2
        have h2 : ‖T a z * (Tb *ᵥ r) a * (f a - f z')‖ ^ 2 ≤
            ρ ^ 2 * (‖T a z‖ ^ 2 * ‖f a - f z'‖ ^ 2) := by
          rw [norm_mul, norm_mul, mul_pow, mul_pow]
          have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hrowb a ha) 2)
            (mul_nonneg (sq_nonneg ‖T a z‖) (sq_nonneg ‖f a - f z'‖))
          linarith
        nlinarith [sq_nonneg (‖T a z * (Tb *ᵥ r) a * (f a - f z')‖ - ‖T a z * (Tb *ᵥ u) a‖)]
      · rw [hout a ha, norm_zero, zero_pow two_ne_zero]; positivity
    unfold Traces.vecNormSq at hgu ⊢
    refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hXsum (show 0 ≤ 2 * ρ ^ 2 by positivity)
    linarith
  · have hTbr2 : ∑ a, ‖(Tb *ᵥ r) a‖ ^ 2 ≤ CT ^ 2 * (Pm ^ 2 * C_row) :=
      ((Traces.opNormLe_iff_sq _ hCT).mp hop r).trans (mul_le_mul_of_nonneg_left hr2 (sq_nonneg _))
    have hTbu2 : ∑ a, ‖(Tb *ᵥ u) a‖ ^ 2 ≤ CT ^ 2 * (Pm ^ 2 * E z') :=
      ((Traces.opNormLe_iff_sq _ hCT).mp hop u).trans (mul_le_mul_of_nonneg_left hu2 (sq_nonneg _))
    have hs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖(Tb *ᵥ r) a‖)
      (fun a => ‖T a z‖ * ‖f a - f z'‖)
    have hs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖T a z‖)
      (fun a => ‖(Tb *ᵥ u) a‖)
    simp only [mul_pow] at hs1
    have hsz : ∑ a, ‖T a z‖ ^ 2 ≤ C_row := hcol z
    have hs1' := hs1.trans (mul_le_mul hTbr2 hXsum (Finset.sum_nonneg fun _ _ => by positivity)
      (by positivity))
    have hs2' := hs2.trans (mul_le_mul hsz hTbu2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hC)
    have hl : TrialUpdates.vecL1Norm (linPair T P S f z z') ≤
        ∑ a, ‖(Tb *ᵥ r) a‖ * (‖T a z‖ * ‖f a - f z'‖) + ∑ a, ‖T a z‖ * ‖(Tb *ᵥ u) a‖ := by
      unfold TrialUpdates.vecL1Norm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a ∈ S
      · rw [hsplit a ha]
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_mul]; ring
      · rw [hout a ha, norm_zero]; positivity
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => norm_nonneg _) hl 2
    refine h1.trans ?_
    have h2 : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := fun p q => by
      nlinarith [sq_nonneg (p - q)]
    refine (h2 _ _).trans ?_
    linarith

end Generic

end

end Anderson3D.GapALCasc
