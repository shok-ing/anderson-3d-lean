import Anderson3D.GapALCasc

/-!
# Part A, channel `L`: the linear cascade output

The weight of the linear part of a cascade is
`-2 P_a P_j Re(conj(T_{aj}) S_{aj})` with `S_{aj} = ∑_{z,z'} c_{zz'} T_{az} T_{z'j}`.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D AndersonTools

noncomputable section

section Linear

variable {Port : Type*} [Fintype Port] [DecidableEq Port]

/-- Real weight of the linear term with coefficients `c` and centers `rep`. -/
def linWeight {ι : Type*} [Fintype ι] (T : Matrix Port Port ℂ) (P : Port → ℝ) (S : Finset Port)
    (rep : ι → Port) (c : ι → ι → ℂ) (a j : Port) : ℝ :=
  if a ∈ S ∧ j ∈ S then P a * P j * (-2 * (star (T a j) *
    ∑ z : ι, ∑ z' : ι, c z z' * T a (rep z) * T (rep z') j).re) else 0

omit [DecidableEq Port] in
lemma localEdgeEnergy_star (F : Matrix Port Port ℝ) (f : Port → ℂ) (z : Port) :
    TrialUpdates.localEdgeEnergy F (fun a => star (f a)) z = TrialUpdates.localEdgeEnergy F f z := by
  unfold TrialUpdates.localEdgeEnergy
  exact Finset.sum_congr rfl fun i _ => by rw [← star_sub, norm_star]

lemma linWeight_out_pt {ι : Type*} [Fintype ι] (T : Matrix Port Port ℂ) {P : Port → ℝ} {Pm : ℝ}
    (hP : ∀ j, |P j| ≤ Pm) (S : Finset Port) (rep : ι → Port) (c : ι → ι → ℂ) (f : Port → ℂ)
    (a : Port) :
    ‖lapOut (linWeight T P S rep c) f a‖ ≤ Pm * ∑ z : ι, ∑ z' : ι, ‖c z z'‖ *
      (‖linPair T P S f (rep z) (rep z') a‖ +
        ‖linPair T P S (fun a => star (f a)) (rep z) (rep z') a‖) := by
  have hPm : 0 ≤ Pm := (abs_nonneg _).trans (hP a)
  by_cases ha : a ∈ S
  · have key : lapOut (linWeight T P S rep c) f a = -(P a : ℂ) * ∑ z : ι, ∑ z' : ι,
        (c z z' * linPair T P S f (rep z) (rep z') a +
          star (c z z' * linPair T P S (fun a => star (f a)) (rep z) (rep z') a)) := by
      have h1 : ∀ j, ((linWeight T P S rep c a j : ℝ) : ℂ) * (f a - f j) =
          if j ∈ S then -(P a : ℂ) * ∑ z : ι, ∑ z' : ι,
            (c z z' * (T a (rep z) * ((P j : ℂ) * star (T a j) * T (rep z') j * (f a - f j))) +
            star (c z z' * (T a (rep z) * ((P j : ℂ) * star (T a j) * T (rep z') j *
              (star (f a) - star (f j)))))) else 0 := fun j => by
        unfold linWeight
        by_cases hj : j ∈ S
        · rw [ite_eq_left ⟨ha, hj⟩, ite_eq_left hj]
          set X : ℂ := star (T a j) * ∑ z : ι, ∑ z' : ι, c z z' * T a (rep z) * T (rep z') j with hX
          have h2 : ((-2 * X.re : ℝ) : ℂ) = -(X + star X) := by
            rw [Complex.star_def, Complex.add_conj]; push_cast; ring
          have h3 : (P j : ℂ) * (f a - f j) * X = ∑ z : ι, ∑ z' : ι,
              c z z' * (T a (rep z) * ((P j : ℂ) * star (T a j) * T (rep z') j * (f a - f j))) := by
            rw [hX]; simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
          have h4 : (P j : ℂ) * (f a - f j) * star X = ∑ z : ι, ∑ z' : ι,
              star (c z z' * (T a (rep z) * ((P j : ℂ) * star (T a j) * T (rep z') j *
                (star (f a) - star (f j))))) := by
            rw [hX]; simp only [star_mul, star_sum, star_star, star_sub, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
            rw [show star (P j : ℂ) = (P j : ℂ) from Complex.conj_ofReal _]; ring
          have h5 : ((P a * P j * (-2 * X.re) : ℝ) : ℂ) * (f a - f j) = -(P a : ℂ) *
              ((P j : ℂ) * (f a - f j) * X + (P j : ℂ) * (f a - f j) * star X) := by
            rw [Complex.ofReal_mul, h2, Complex.ofReal_mul]; ring
          rw [h5, h3, h4]
          simp only [Finset.sum_add_distrib]
        · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj]; simp
      unfold lapOut
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_ite_mem, Finset.univ_inter,
        ← Finset.mul_sum, Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z' _ => ?_
      unfold linPair
      rw [Finset.sum_add_distrib, ite_eq_left ha, ite_eq_left ha, ← star_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [key, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hP a) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun z' _ => ?_))) (norm_nonneg _) hPm
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_star, norm_mul, norm_mul]; ring
  · have h0 : lapOut (linWeight T P S rep c) f a = 0 := by
      unfold lapOut linWeight
      exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (fun h => ha h.1)]; simp
    rw [h0, norm_zero]
    exact mul_nonneg hPm (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => by positivity)

/-- **Linear outputs**. `Λ` bounds the squared coefficients, `Γ` the
squared products of coefficient and Ward row. The two-norm keeps the gains `C₈` and `Γ`; the
one-norm costs `‖T‖² ≤ CT²`. -/
theorem linear_out_norms {ι : Type*} [Fintype ι] (T : Matrix Port Port ℂ)
    (hT : ∀ a b, T b a = T a b) {P : Port → ℝ} {Pm C_row C₈ CT Λ Γ : ℝ} (hP : ∀ j, |P j| ≤ Pm)
    (hC : 1 ≤ C_row) (hC₈ : 0 ≤ C₈) (hCT : 0 ≤ CT) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hcol : ∀ z, ∑ i, TrialUpdates.entryF T i z ≤ C_row) (S : Finset Port) (rep : ι → Port)
    (hinj : Function.Injective rep) (N : Finset Port) (hN : ∀ i, rep i ∈ N) (c : ι → ι → ℂ)
    (hgram : ∀ i, Traces.OpNormLe
      (Matrix.diagonal (fun a => T a (rep i)) * T.map (starRingEnd ℂ)) C₈)
    (hop : Traces.OpNormLe (T.map (starRingEnd ℂ)) CT)
    (hcL : ∀ z z', ‖c z z'‖ ^ 2 ≤ Λ) (ρ : ι → ι → ℝ)
    (hrow : ∀ z z', ∀ a ∈ S, ‖∑ j ∈ S, (P j : ℂ) * star (T a j) * T (rep z') j‖ ≤ ρ z z')
    (hcρ : ∀ z z', ‖c z z'‖ ^ 2 * ρ z z' ^ 2 ≤ Γ) (f : Port → ℂ) :
    let n : ℝ := Fintype.card ι
    let B := TrialUpdates.localEnergyB (TrialUpdates.entryF T) N f
    Traces.vecNormSq (lapOut (linWeight T P S rep c) f) ≤
        16 * n ^ 3 * Pm ^ 2 * C_row * (C₈ ^ 2 * Pm ^ 2 * Λ + Γ) * B ∧
      TrialUpdates.vecL1Norm (lapOut (linWeight T P S rep c) f) ^ 2 ≤
        24 * n ^ 3 * Pm ^ 4 * C_row ^ 2 * CT ^ 2 * Λ * B := by
  classical
  intro n B
  have hF : ∀ i j, 0 ≤ TrialUpdates.entryF T i j := fun _ _ => sq_nonneg _
  have hC0 : 0 ≤ C_row := by linarith
  set E : Port → ℝ := TrialUpdates.localEdgeEnergy (TrialUpdates.entryF T) f with hE
  have hEn : ∀ z, 0 ≤ E z := edge_nonneg hF f
  set SE : ℝ := ∑ z : ι, E (rep z) with hSEd
  set DD : ℝ := ∑ z : ι, ∑ z' : ι, ‖f (rep z) - f (rep z')‖ ^ 2 with hDDd
  have hSE : 0 ≤ SE := Finset.sum_nonneg fun z _ => hEn _
  have hDD : 0 ≤ DD := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : SE + DD ≤ B := by
    have h1 : TrialUpdates.localEnergyB (TrialUpdates.entryF T) (Finset.univ.image rep) f =
        SE + DD := by
      unfold TrialUpdates.localEnergyB
      rw [Finset.sum_image fun _ _ _ _ h => hinj h, Finset.sum_image fun _ _ _ _ h => hinj h]
      refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
      rw [Finset.sum_image fun _ _ _ _ h => hinj h]
    rw [← h1]
    exact localEnergyB_mono hF (Finset.image_subset_iff.mpr fun i _ => hN i) f
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hnD : DD ≤ n * DD := by
    rcases isEmpty_or_nonempty ι with h | h
    · have : DD = 0 := by rw [hDDd]; simp
      rw [this]; simp
    · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
      nlinarith
  have hpair : ∀ c1 c2 c3 : ℝ, ∑ z : ι, ∑ z' : ι, (c1 * E (rep z) +
      c2 * ‖f (rep z) - f (rep z')‖ ^ 2 + c3 * E (rep z')) =
      c1 * (n * SE) + c2 * DD + c3 * (n * SE) := fun c1 c2 c3 => by
    have e1 : ∑ z : ι, ∑ _z' : ι, c1 * E (rep z) = c1 * (n * SE) := by
      rw [hSEd, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
    have e2 : ∑ z : ι, ∑ z' : ι, c2 * ‖f (rep z) - f (rep z')‖ ^ 2 = c2 * DD := by
      simp only [hDDd, Finset.mul_sum]
    have e3 : ∑ _z : ι, ∑ z' : ι, c3 * E (rep z') = c3 * (n * SE) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.card_univ]; ring
    simp only [Finset.sum_add_distrib]
    rw [e1, e2, e3]
  have hcs : ∀ Y : ι → ι → ℝ, (∑ z : ι, ∑ z' : ι, Y z z') ^ 2 ≤
      n ^ 2 * ∑ z : ι, ∑ z' : ι, Y z z' ^ 2 := fun Y => by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' (f := fun z z' => Y z z' ^ 2)]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι)) (fun _ => (1 : ℝ))
      (fun p => Y p.1 p.2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_prod] at h
    refine h.trans_eq ?_
    push_cast; ring
  have hsq2 : ∀ x y k : ℝ, (k * (x + y)) ^ 2 ≤ 2 * (k ^ 2 * x ^ 2 + k ^ 2 * y ^ 2) :=
    fun x y k => by nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (x - y))]
  set fs : Port → ℂ := fun a => star (f a) with hfs
  have hEs : ∀ z, TrialUpdates.localEdgeEnergy (TrialUpdates.entryF T) fs z = E z :=
    localEdgeEnergy_star _ f
  have hds : ∀ z z', ‖fs z - fs z'‖ = ‖f z - f z'‖ := fun z z' => by
    simp only [hfs]; rw [← star_sub, norm_star]
  have hN1 := fun z z' => linPair_norms T hT hP hC0 hC₈ hCT hcol S f (rep z) (rep z') (hgram z)
    hop (hrow z z')
  have hN2 := fun z z' => linPair_norms T hT hP hC0 hC₈ hCT hcol S fs (rep z) (rep z') (hgram z)
    hop (hrow z z')
  simp only [hEs, hds] at hN2
  have hpt := linWeight_out_pt T hP S rep c f
  constructor
  · have h1 : Traces.vecNormSq (lapOut (linWeight T P S rep c) f) ≤ Pm ^ 2 * (n ^ 2 *
        ∑ z : ι, ∑ z' : ι, 2 * (‖c z z'‖ ^ 2 * Traces.vecNormSq (linPair T P S f (rep z) (rep z')) +
          ‖c z z'‖ ^ 2 * Traces.vecNormSq (linPair T P S fs (rep z) (rep z')))) := by
      have h2 : ∀ a, ‖lapOut (linWeight T P S rep c) f a‖ ^ 2 ≤ Pm ^ 2 * (n ^ 2 *
          ∑ z : ι, ∑ z' : ι, 2 * (‖c z z'‖ ^ 2 * ‖linPair T P S f (rep z) (rep z') a‖ ^ 2 +
            ‖c z z'‖ ^ 2 * ‖linPair T P S fs (rep z) (rep z') a‖ ^ 2)) := fun a => by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hpt a) 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left ((hcs _).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => hsq2 _ _ _) (sq_nonneg n)))
          (sq_nonneg Pm)
      refine (Finset.sum_le_sum fun a _ => h2 a).trans_eq ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun z _ => ?_))
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z' _ => ?_
      unfold Traces.vecNormSq
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine h1.trans ?_
    have hk : 0 ≤ C₈ ^ 2 * Pm ^ 2 * Λ := by positivity
    have h3 : ∑ z : ι, ∑ z' : ι, 2 * (‖c z z'‖ ^ 2 *
          Traces.vecNormSq (linPair T P S f (rep z) (rep z')) +
        ‖c z z'‖ ^ 2 * Traces.vecNormSq (linPair T P S fs (rep z) (rep z'))) ≤
        16 * Γ * (n * SE) + 16 * Γ * C_row * DD + 8 * (C₈ ^ 2 * Pm ^ 2 * Λ) * (n * SE) := by
      rw [← hpair]
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_
      have a1 := mul_le_mul_of_nonneg_left (hN1 z z').1 (sq_nonneg ‖c z z'‖)
      have a2 := mul_le_mul_of_nonneg_left (hN2 z z').1 (sq_nonneg ‖c z z'‖)
      have a3 := mul_le_mul_of_nonneg_right (hcL z z')
        (show 0 ≤ C₈ ^ 2 * Pm ^ 2 * E (rep z') by have := hEn (rep z'); positivity)
      have a4 := mul_le_mul_of_nonneg_right (hcρ z z')
        (show 0 ≤ E (rep z) + C_row * ‖f (rep z) - f (rep z')‖ ^ 2 by
          have := hEn (rep z); positivity)
      linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg n))
      (sq_nonneg Pm)).trans ?_
    have b1 : 16 * Γ * (n * SE) + 16 * Γ * C_row * DD + 8 * (C₈ ^ 2 * Pm ^ 2 * Λ) * (n * SE) ≤
        16 * n * (C_row * (C₈ ^ 2 * Pm ^ 2 * Λ + Γ)) * (SE + DD) := by
      have c1 := mul_le_mul_of_nonneg_right hC (mul_nonneg hΓ (mul_nonneg hn0 hSE))
      have c2 := mul_le_mul_of_nonneg_left hnD (mul_nonneg hΓ hC0)
      have c3 := mul_le_mul_of_nonneg_right hC (mul_nonneg hk (mul_nonneg hn0 hSE))
      have c4 := mul_nonneg (mul_nonneg hC0 hk) (mul_nonneg hn0 hDD)
      have c5 := mul_nonneg hk (mul_nonneg hn0 hSE)
      linarith
    have b2 := b1.trans (mul_le_mul_of_nonneg_left hB (show 0 ≤ 16 * n * (C_row *
      (C₈ ^ 2 * Pm ^ 2 * Λ + Γ)) by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 (sq_nonneg n))
      (sq_nonneg Pm)).trans_eq ?_
    ring
  · have h1 : TrialUpdates.vecL1Norm (lapOut (linWeight T P S rep c) f) ≤ Pm * ∑ z : ι, ∑ z' : ι,
        ‖c z z'‖ * (TrialUpdates.vecL1Norm (linPair T P S f (rep z) (rep z')) +
          TrialUpdates.vecL1Norm (linPair T P S fs (rep z) (rep z'))) := by
      refine (Finset.sum_le_sum fun a _ => hpt a).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z' _ => ?_
      unfold TrialUpdates.vecL1Norm
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => norm_nonneg _) h1 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (hcs _) (sq_nonneg Pm)).trans ?_
    set R : ℝ := C_row * CT ^ 2 * Pm ^ 2 with hR
    have hR0 : 0 ≤ R := by positivity
    have hk : 0 ≤ Λ * R := mul_nonneg hΛ hR0
    have h3 : ∑ z : ι, ∑ z' : ι, (‖c z z'‖ *
        (TrialUpdates.vecL1Norm (linPair T P S f (rep z) (rep z')) +
          TrialUpdates.vecL1Norm (linPair T P S fs (rep z) (rep z')))) ^ 2 ≤
        16 * Λ * R * (n * SE) + 16 * Λ * R * C_row * DD + 8 * Λ * R * (n * SE) := by
      rw [← hpair]
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => (hsq2 _ _ _).trans ?_
      have hx : 0 ≤ 2 * R * (E (rep z') + 2 * (E (rep z) +
          C_row * ‖f (rep z) - f (rep z')‖ ^ 2)) := by
        have := hEn (rep z); have := hEn (rep z'); positivity
      have a1 := (mul_le_mul_of_nonneg_left (hN1 z z').2 (sq_nonneg ‖c z z'‖)).trans
        (mul_le_mul_of_nonneg_right (hcL z z') hx)
      have a2 := (mul_le_mul_of_nonneg_left (hN2 z z').2 (sq_nonneg ‖c z z'‖)).trans
        (mul_le_mul_of_nonneg_right (hcL z z') hx)
      linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg n))
      (sq_nonneg Pm)).trans ?_
    have b1 : 16 * Λ * R * (n * SE) + 16 * Λ * R * C_row * DD + 8 * Λ * R * (n * SE) ≤
        24 * n * (C_row * (Λ * R)) * (SE + DD) := by
      have c1 := mul_le_mul_of_nonneg_right hC (mul_nonneg hk (mul_nonneg hn0 hSE))
      have c2 := mul_le_mul_of_nonneg_left hnD (mul_nonneg hk hC0)
      have c4 := mul_nonneg (mul_nonneg hC0 hk) (mul_nonneg hn0 hDD)
      linarith
    have b2 := b1.trans (mul_le_mul_of_nonneg_left hB (show 0 ≤ 24 * n * (C_row * (Λ * R)) by
      positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 (sq_nonneg n))
      (sq_nonneg Pm)).trans_eq ?_
    rw [hR]; ring

end Linear

end

end Anderson3D.GapALCasc
