import Anderson3D.DensWeak

/-!
# Site densities: from active sites to certified sites

`qT_rec` : one step of the row recurrence, for `q_i = Im R_ii`. `qT_prop` : a site with a certificate of length `n` has
`q_x ≤ K₁^n (t + Σ_p q_{x+p})`, the sum over at most `7^n` displacements with `x + p` active.
-/

namespace Anderson3D.Dens

open scoped BigOperators Matrix ContDiff
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator
open AndersonTools AndersonTools.Traces

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Sums of at most `k` directed steps. -/
def reach (L : ℕ) [NeZero L] : ℕ → Finset (Torus3D L)
  | 0 => {0}
  | k + 1 => reach L k ∪ Finset.univ.biUnion fun s : Fin 6 => (reach L k).image fun p => torusDirectedStep L s + p

lemma zero_mem_reach : ∀ k, (0 : Torus3D L) ∈ reach L k
  | 0 => Finset.mem_singleton_self _
  | k + 1 => Finset.mem_union_left _ (zero_mem_reach k)

lemma step_mem_reach {k : ℕ} (s : Fin 6) {p : Torus3D L} (hp : p ∈ reach L k) :
    torusDirectedStep L s + p ∈ reach L (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩)

lemma card_reach_le : ∀ k, (reach L k).card ≤ 7 ^ k
  | 0 => le_of_eq (Finset.card_singleton _)
  | k + 1 => by
    have h1 := card_reach_le k
    have h2 : (Finset.univ.biUnion fun s : Fin 6 => (reach L k).image fun p => torusDirectedStep L s + p).card ≤
        6 * 7 ^ k := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun s _ => Finset.card_image_le.trans h1).trans (le_of_eq ?_)
      simp
    refine (Finset.card_union_le _ _).trans ?_
    rw [pow_succ]; omega

/-- Constant of one step. -/
def cM (σ e : ℝ) : ℝ := |σ| + e + 6

lemma qT_rec (σ : ℝ) (η : Torus3D L → Bool) {t E e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hE : |E| ≤ e) (i : Torus3D L) :
    qT L σ t η i E ≤ 2 * cM σ e ^ 2 * ∑ s : Fin 6, qT L σ t η (i + torusDirectedStep L s) E + 2 * t := by
  set H := torusHam3DOf L σ η
  have hH : H.IsHermitian := torusHam_herm L σ η
  obtain ⟨h1, h2⟩ := R_inv hH E ht
  set R := dres H (fun _ => Complex.I * (t : ℂ)) E
  have hq : ∀ j, qT L σ t η j E = t * ∑ x, ‖R j x‖ ^ 2 := fun j => by
    rw [← qR_eq_qT]
    unfold qR
    rw [(im_diag_eq_sum_dissipative hH E h1 h2 j).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp [R, H]
  have he : 0 ≤ e := (abs_nonneg E).trans hE
  have hrec : ∀ x, ‖R i x‖ ^ 2 ≤ 2 * cM σ e ^ 2 * ∑ s : Fin 6, ‖R (i + torusDirectedStep L s) x‖ ^ 2 +
      2 * if i + torusDirectedStep L 0 = x then 1 else 0 := fun x => by
    have h := torus_column_satisfiesRecurrence L σ (extendTorus L η) E ∅ (fun _ => Complex.I * (t : ℂ)) zero_le_one
      (fun _ => by simpa [abs_of_pos ht] using ht1) R (by rw [← torusHam3DOf_eq_torusHam3D]; exact h1) x i
      (Finset.notMem_empty i)
    set mx := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖R (i + torusDirectedStep L s) x‖)
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩
      (fun s : Fin 6 => ‖R (i + torusDirectedStep L s) x‖)
    have hs' : mx = ‖R (i + torusDirectedStep L s) x‖ := hs
    have hm0 : 0 ≤ mx := by rw [hs']; exact norm_nonneg _
    have hmS : mx ^ 2 ≤ ∑ s : Fin 6, ‖R (i + torusDirectedStep L s) x‖ ^ 2 := by
      rw [hs']
      exact Finset.single_le_sum (f := fun s : Fin 6 => ‖R (i + torusDirectedStep L s) x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
    have hM : |σ| + |E| + 1 + 5 ≤ cM σ e := by unfold cM; linarith
    set d : ℝ := if i + torusDirectedStep L 0 = x then 1 else 0 with hd
    have hd2 : d ^ 2 = d := by rw [hd]; split_ifs <;> norm_num
    have h3 : ‖R i x‖ ≤ cM σ e * mx + d := h.trans (add_le_add (mul_le_mul_of_nonneg_right hM hm0) le_rfl)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 : (cM σ e * mx + d) ^ 2 ≤ 2 * cM σ e ^ 2 * mx ^ 2 + 2 * d ^ 2 := by
      nlinarith [sq_nonneg (cM σ e * mx - d)]
    have h6 := mul_le_mul_of_nonneg_left hmS (show 0 ≤ 2 * cM σ e ^ 2 by positivity)
    rw [hd2] at h5
    linarith
  simp_rw [hq]
  have h3 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hrec x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ _)] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 ht.le
  refine h4.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; ring

/-- Growth constant of the row propagation. -/
def cK (σ e : ℝ) : ℝ := 12 * cM σ e ^ 2 + 2

lemma cK_ge (σ e : ℝ) : 2 ≤ cK σ e := by unfold cK; have := sq_nonneg (cM σ e); linarith

theorem qT_prop (σ : ℝ) (η : Torus3D L → Bool) {t E e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hE : |E| ≤ e)
    (A : Finset (Torus3D L)) : ∀ (k : ℕ) (x : Torus3D L), x ∈ torusGoodSet L A k →
      qT L σ t η x E ≤ cK σ e ^ k * (t + ∑ p ∈ reach L k, if x + p ∈ A then qT L σ t η (x + p) E else 0) := by
  have hq0 : ∀ i, 0 ≤ qT L σ t η i E := fun i => qT_nonneg L σ ht η i E
  have hterm : ∀ y : Torus3D L, 0 ≤ if y ∈ A then qT L σ t η y E else 0 := fun y => by
    split_ifs
    · exact hq0 y
    · exact le_rfl
  have hK := cK_ge σ e
  -- an active site
  have hact : ∀ k x, x ∈ A →
      qT L σ t η x E ≤ cK σ e ^ k * (t + ∑ p ∈ reach L k, if x + p ∈ A then qT L σ t η (x + p) E else 0) :=
    fun k x hx => by
    have h1 := Finset.single_le_sum (f := fun p => if x + p ∈ A then qT L σ t η (x + p) E else 0)
      (fun p _ => hterm (x + p)) (zero_mem_reach (L := L) k)
    simp only [add_zero, hx, ↓reduceIte] at h1
    have h2 : 1 ≤ cK σ e ^ k := one_le_pow₀ (by linarith)
    have h3 : 0 ≤ t + ∑ p ∈ reach L k, if x + p ∈ A then qT L σ t η (x + p) E else 0 :=
      add_nonneg ht.le (Finset.sum_nonneg fun p _ => hterm _)
    calc qT L σ t η x E ≤ t + ∑ p ∈ reach L k, (if x + p ∈ A then qT L σ t η (x + p) E else 0) := by linarith
      _ ≤ _ := le_mul_of_one_le_left h3 h2
  intro k
  induction k with
  | zero => exact fun x hx => hact 0 x (by unfold torusGoodSet at hx; rwa [goodSet_zero] at hx)
  | succ k ih =>
    intro x hx
    by_cases hxA : x ∈ A
    · exact hact _ x hxA
    · have hstep := ((mem_goodSet_iff _ A (k + 1) x).mp hx).resolve_left hxA
      set S := ∑ p ∈ reach L (k + 1), if x + p ∈ A then qT L σ t η (x + p) E else 0
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => hterm _
      have h1 : ∀ s : Fin 6, qT L σ t η (x + torusDirectedStep L s) E ≤ cK σ e ^ k * (t + S) := fun s => by
        refine (ih _ ((mem_goodSet_iff _ A k _).mpr (hstep s))).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
        calc ∑ p ∈ reach L k, (if x + torusDirectedStep L s + p ∈ A then
              qT L σ t η (x + torusDirectedStep L s + p) E else 0)
            = ∑ p ∈ (reach L k).image (fun p => torusDirectedStep L s + p),
                if x + p ∈ A then qT L σ t η (x + p) E else 0 := by
              rw [Finset.sum_image fun p _ q _ h => add_left_cancel h]
              exact Finset.sum_congr rfl fun p _ => by rw [add_assoc]
          _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
              exact step_mem_reach s hq) fun p _ _ => hterm _
      have h2 := qT_rec σ η ht ht1 hE x
      have h3 : ∑ s : Fin 6, qT L σ t η (x + torusDirectedStep L s) E ≤ 6 * (cK σ e ^ k * (t + S)) := by
        refine (Finset.sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
        simp
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * cM σ e ^ 2 by positivity)
      have h5 : t ≤ cK σ e ^ k * (t + S) := by
        have : 1 ≤ cK σ e ^ k := one_le_pow₀ (by linarith)
        nlinarith
      calc qT L σ t η x E ≤ 2 * cM σ e ^ 2 * (6 * (cK σ e ^ k * (t + S))) + 2 * (cK σ e ^ k * (t + S)) := by linarith
        _ = cK σ e ^ (k + 1) * (t + S) := by unfold cK; ring

namespace Horizon

variable {Rh : Horizon L} {σ t u v c_W C_W C_U : ℝ}

/-- **(3.a)** At a site off the mask of length `n`, the smeared density is bounded by the errors of the weak
identification at nearby sites. -/
theorem smear_le (ht : 0 < t) (ht1 : t ≤ 1) (hCU : 0 ≤ C_U)
    {e : ℝ} (he : ∀ E ∈ Ioo u v, |E| ≤ e) {n : ℕ} (hE : Rh.Endpoint σ t u v c_W C_U) (hCe : Rh.Certified u v n)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo u v) (hφ0 : ∀ E, 0 ≤ φ E)
    (η : Torus3D L → Bool) (a : Rh.Aux) {x : Torus3D L} (hx : x ∉ Rh.mask n η a)
    (hInt : ∀ i, Integrable (fun E => (φ E : ℂ) * Rh.wdiff σ t η a id E i) volume) :
    ∫ E, φ E * qT L σ t η x E ≤ cK σ e ^ n * (t * (∫ E, φ E) + ((reach L n).card : ℝ) * (C_U * ∫ E, φ E) +
      ∑ p ∈ reach L n, ‖∫ E, (φ E : ℂ) * Rh.wdiff σ t η a id E (x + p)‖) := by
  have hφi : Integrable φ volume := hφ.integrable_of_hasCompactSupport hφc
  have hφz : ∀ E, E ∉ Ioo u v → φ E = 0 := fun E h => image_eq_zero_of_notMem_tsupport fun h2 => h (hφs h2)
  have hre : ∀ i, Integrable (fun E => φ E * (Rh.wdiff σ t η a id E i).im) volume := fun i =>
    (hInt i).im.congr (ae_of_all _ fun E => by simp)
  -- pointwise bound on the energies
  have hpt : ∀ᵐ E ∂volume, φ E * qT L σ t η x E ≤ cK σ e ^ n * (t * φ E + ∑ p ∈ reach L n,
      (C_U * φ E - φ E * (Rh.wdiff σ t η a id E (x + p)).im)) := by
    have h0 := hE η a
    have h1 := hCe η a
    rw [ae_restrict_iff' measurableSet_Ioo] at h0 h1
    filter_upwards [h0, h1] with E h0 h1
    by_cases hEI : E ∈ Ioo u v
    · have hG : x ∈ torusGoodSet L (Rh.A η a E) n := by
        by_contra h
        exact hx (h1 hEI (Finset.mem_compl.mpr h))
      have h2 := qT_prop σ η ht ht1 (he E hEI) (Rh.A η a E) n x hG
      have h3 : ∀ i, (if i ∈ Rh.A η a E then qT L σ t η i E else 0) ≤ C_U - (Rh.wdiff σ t η a id E i).im := fun i => by
        unfold wdiff
        by_cases hi : i ∈ Rh.A η a E
        · obtain ⟨U, e1, -, e3⟩ := (h0 hEI).2 ⟨i, hi⟩
          have eU : (Rh.endOp σ t η a E)⁻¹ = U := Matrix.inv_eq_right_inv e1
          simp only [id, hi, and_self, ↓reduceIte]
          rw [eU, Complex.sub_im]
          have := e3 i hi
          unfold qT; linarith
        · simp only [hi, false_and, ↓reduceIte, Complex.zero_im, sub_zero]; exact hCU
      have h4 : qT L σ t η x E ≤ cK σ e ^ n * (t + ∑ p ∈ reach L n, (C_U - (Rh.wdiff σ t η a id E (x + p)).im)) :=
        h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun p _ => h3 _))
          (pow_nonneg (by linarith [cK_ge σ e]) n))
      refine (mul_le_mul_of_nonneg_left h4 (hφ0 E)).trans (le_of_eq ?_)
      have : ∑ p ∈ reach L n, (C_U * φ E - φ E * (Rh.wdiff σ t η a id E (x + p)).im) =
          φ E * ∑ p ∈ reach L n, (C_U - (Rh.wdiff σ t η a id E (x + p)).im) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      rw [this]; ring
    · simp [hφz E hEI]
  have hI1 : Integrable (fun E => φ E * qT L σ t η x E) volume :=
    (hφ.mul (qT_continuous L σ ht η x)).integrable_of_hasCompactSupport hφc.mul_right
  have hI2 : ∀ p, Integrable (fun E => C_U * φ E - φ E * (Rh.wdiff σ t η a id E (x + p)).im) volume := fun p =>
    (hφi.const_mul C_U).sub (hre _)
  refine (integral_mono_ae hI1 (((hφi.const_mul t).add (integrable_finsetSum _ fun p _ => hI2 p)).const_mul _) hpt).trans ?_
  have e0 : ∫ E, (t * φ E + ∑ p ∈ reach L n, (C_U * φ E - φ E * (Rh.wdiff σ t η a id E (x + p)).im)) =
      (∫ E, t * φ E) + ∫ E, ∑ p ∈ reach L n, (C_U * φ E - φ E * (Rh.wdiff σ t η a id E (x + p)).im) :=
    integral_add (hφi.const_mul t) (integrable_finsetSum _ fun p _ => hI2 p)
  have e3 : ∫ E, cK σ e ^ n * (t * φ E + ∑ p ∈ reach L n, (C_U * φ E - φ E * (Rh.wdiff σ t η a id E (x + p)).im)) =
      cK σ e ^ n * ((∫ E, t * φ E) + ∫ E, ∑ p ∈ reach L n, (C_U * φ E - φ E * (Rh.wdiff σ t η a id E (x + p)).im)) := by
    rw [integral_const_mul, e0]
  refine (le_of_eq e3).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith [cK_ge σ e]) n))
  rw [integral_const_mul, integral_finsetSum _ fun p _ => hI2 p, add_assoc]
  refine add_le_add le_rfl ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have e1 : ∫ E, (C_U * φ E - φ E * (Rh.wdiff σ t η a id E (x + p)).im) =
      C_U * (∫ E, φ E) - ∫ E, φ E * (Rh.wdiff σ t η a id E (x + p)).im := by
    rw [← integral_const_mul]; exact integral_sub (hφi.const_mul C_U) (hre _)
  have e2 : ∫ E, φ E * (Rh.wdiff σ t η a id E (x + p)).im =
      (∫ E, (φ E : ℂ) * Rh.wdiff σ t η a id E (x + p)).im := by
    have h := integral_im (hInt (x + p))
    simp only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h
    exact h
  rw [e1, e2]
  have := (abs_le.mp (Complex.abs_im_le_norm (∫ E, (φ E : ℂ) * Rh.wdiff σ t η a id E (x + p)))).1
  linarith

end Horizon

end

end Anderson3D.Dens
