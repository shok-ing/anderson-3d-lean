import Anderson3D.DensIface
import Anderson3D.DensEnd

/-!
# Site densities: matrix comparisons

`H` is Hermitian and symmetric, `R` is its resolvent with damping `i t`, `q_i = Im R_ii`. All sums run over the
entries `(x, π x)` of an injective map `π`, so densities (`π = id`) and matrix entries at a fixed displacement are
treated together.

* `sum_inj_le_traceNorm` : a partial diagonal sum is bounded by the trace norm.
* `sum_dres_sub_le` : (2.b), change of the damping in the uniformly damped resolvent.
* `sub_onG_le` : 2.1, damping `ε t` added on the good set only.
-/

namespace Anderson3D.Dens

open scoped BigOperators Matrix
open AndersonTools.Traces

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Damping `t (w + i ε)` at every site. -/
def dV (t ε : ℝ) (w : ι → ℂ) (i : ι) : ℂ := (t : ℂ) * w i + Complex.I * (ε * t : ℂ)

/-- Damping `t w`, with `i ε t` added on `G`. -/
def dZ (t ε : ℝ) (G : Finset ι) (w : ι → ℂ) (i : ι) : ℂ := (t : ℂ) * w i + if i ∈ G then Complex.I * (ε * t : ℂ) else 0

omit [Fintype ι] [DecidableEq ι] in
lemma dV_im (t ε : ℝ) (w : ι → ℂ) (i : ι) : (dV t ε w i).im = t * (w i).im + ε * t := by
  simp [dV, Complex.add_im, Complex.mul_im]

omit [Fintype ι] in
lemma dZ_im (t ε : ℝ) (G : Finset ι) (w : ι → ℂ) (i : ι) :
    (dZ t ε G w i).im = t * (w i).im + if i ∈ G then ε * t else 0 := by
  unfold dZ; split_ifs <;> simp [Complex.add_im, Complex.mul_im]

lemma dres_mul {H : Matrix ι ι ℂ} {d : ι → ℂ} {E : ℝ} {U : Matrix ι ι ℂ}
    (h : (H - (E : ℂ) • 1 - Matrix.diagonal d) * U = 1) : dres H d E = U :=
  Matrix.inv_eq_right_inv h

/-- The damped resolvent is a two-sided inverse if the damping is positive. -/
lemma dres_inv {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ) {d : ι → ℂ} (hd : ∀ i, 0 < (d i).im) :
    (H - (E : ℂ) • 1 - Matrix.diagonal d) * dres H d E = 1 ∧
      dres H d E * (H - (E : ℂ) • 1 - Matrix.diagonal d) = 1 := by
  obtain ⟨U, h1, h2⟩ := exists_inv_pos hH E hd
  rw [dres_mul h1]; exact ⟨h1, h2⟩

lemma dres_symm {H : Matrix ι ι ℂ} (hS : Hᵀ = H) (d : ι → ℂ) (E : ℝ) (i j : ι) : dres H d E i j = dres H d E j i := by
  have h : (dres H d E)ᵀ = dres H d E := by
    unfold dres
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_sub, hS, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.diagonal_transpose]
  exact congrFun (congrFun h j) i

/-- Difference of two inverses with diagonal dampings. -/
lemma inv_sub {H : Matrix ι ι ℂ} {E : ℝ} {d₁ d₂ : ι → ℂ} {U₁ U₂ : Matrix ι ι ℂ}
    (h1 : U₁ * (H - (E : ℂ) • 1 - Matrix.diagonal d₁) = 1) (h2 : (H - (E : ℂ) • 1 - Matrix.diagonal d₂) * U₂ = 1)
    (x y : ι) : (U₁ - U₂) x y = ∑ i, U₁ x i * (d₁ i - d₂ i) * U₂ i y := by
  have e : U₁ - U₂ = U₁ * Matrix.diagonal (fun i => d₁ i - d₂ i) * U₂ := by
    have h3 : Matrix.diagonal (fun i => d₁ i - d₂ i) =
        (H - (E : ℂ) • 1 - Matrix.diagonal d₂) - (H - (E : ℂ) • 1 - Matrix.diagonal d₁) := by
      rw [← Matrix.diagonal_sub]; abel
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [e, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal]

/-- **A partial diagonal sum is bounded by the trace norm.** -/
lemma sum_inj_le_traceNorm (K : Matrix ι ι ℂ) (S : Finset ι) (f : ι → ι) (hf : Set.InjOn f S) :
    ∑ x ∈ S, ‖K x (f x)‖ ≤ traceNorm K := by
  let ph : ι → ℂ := fun x => if K x (f x) = 0 then 0 else star (K x (f x)) / (‖K x (f x)‖ : ℂ)
  have hph : ∀ x, ‖ph x‖ ≤ 1 := fun x => by
    dsimp only [ph]; split_ifs with h
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]
  have hph2 : ∀ x, ph x * K x (f x) = (‖K x (f x)‖ : ℂ) := fun x => by
    dsimp only [ph]; split_ifs with h
    · simp [h]
    · have h1 : (‖K x (f x)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', div_eq_iff h1, sq]
  let W : Matrix ι ι ℂ := Matrix.of fun y x => if x ∈ S ∧ f x = y then ph x else 0
  have hW : OpNormLe Wᴴ 1 := by
    rw [opNormLe_iff_sq _ zero_le_one]; intro u
    have e : ∀ x, (Wᴴ *ᵥ u) x = if x ∈ S then star (ph x) * u (f x) else 0 := fun x => by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, W, Matrix.of_apply]
      by_cases hx : x ∈ S
      · simp only [hx, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (f x)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hx]
    unfold vecNormSq
    calc ∑ x, ‖(Wᴴ *ᵥ u) x‖ ^ 2 = ∑ x ∈ S, ‖star (ph x) * u (f x)‖ ^ 2 := by
          simp_rw [e]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
          rw [Finset.sum_congr rfl fun x hx => by rw [ite_eq_left (Finset.mem_filter.mp hx).2]]
          rw [Finset.sum_congr (s₁ := Finset.univ.filter fun x => ¬ x ∈ S) rfl fun x hx => by
            rw [ite_eq_right (Finset.mem_filter.mp hx).2]]
          simp
      _ ≤ ∑ x ∈ S, ‖u (f x)‖ ^ 2 := Finset.sum_le_sum fun x _ => by
          rw [norm_mul, norm_star, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hph x))
      _ = ∑ y ∈ S.image f, ‖u y‖ ^ 2 := (Finset.sum_image (f := fun y => ‖u y‖ ^ 2) hf).symm
      _ ≤ ∑ y, ‖u y‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ = 1 ^ 2 * ∑ y, ‖u y‖ ^ 2 := by ring
  have hW' : OpNormLe W 1 := by simpa using opNormLe_conjTranspose hW
  have ht : Matrix.trace (W * K) = ((∑ x ∈ S, ‖K x (f x)‖ : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, W, Matrix.of_apply]
    rw [Finset.sum_comm]
    push_cast
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_eq_single (f x)]
      · simp only [hx, true_and, ↓reduceIte]; exact hph2 x
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx]
  have h := norm_trace_mul_le_traceNorm W K hW'
  rw [ht, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
  exact h

lemma sum_mul_sqrt_le {α : Type*} (s : Finset α) (f g : α → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∑ i ∈ s, f i ^ 2 ≤ a ^ 2) (h2 : ∑ i ∈ s, g i ^ 2 ≤ b ^ 2) : ∑ i ∈ s, f i * g i ≤ a * b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f g
  refine le_of_sq_le_sq ?_ (mul_nonneg ha hb)
  rw [mul_pow]
  exact h.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

section Damped

variable {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hS : Hᵀ = H) (E : ℝ) {t ε C : ℝ} (ht : 0 < t) (hε : 0 < ε)
  (hε1 : ε ≤ 1) (hC : 0 ≤ C)

/-- `q_i = Im R_ii` for the damping `i t`. -/
def qR (H : Matrix ι ι ℂ) (t E : ℝ) (i : ι) : ℝ := (dres H (fun _ => Complex.I * (t : ℂ)) E i i).im

include hH ht in
lemma R_inv : (H - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) *
      dres H (fun _ => Complex.I * (t : ℂ)) E = 1 ∧
    dres H (fun _ => Complex.I * (t : ℂ)) E *
      (H - (E : ℂ) • 1 - Matrix.diagonal (fun _ => Complex.I * (t : ℂ))) = 1 :=
  dres_inv hH E fun _ => by simpa using ht

include hH ht in
lemma qR_nonneg (i : ι) : 0 ≤ qR H t E i := by
  obtain ⟨h1, h2⟩ := R_inv hH E ht
  unfold qR
  rw [(im_diag_eq_sum_dissipative hH E h1 h2 i).1]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by simpa using ht.le) (sq_nonneg _)

variable {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ C) (hwi : ∀ i, 0 ≤ (w i).im)

include hH ht hε hwi in
lemma V_inv : (H - (E : ℂ) • 1 - Matrix.diagonal (dV t ε w)) * dres H (dV t ε w) E = 1 ∧
    dres H (dV t ε w) E * (H - (E : ℂ) • 1 - Matrix.diagonal (dV t ε w)) = 1 :=
  dres_inv hH E fun i => by
    rw [dV_im]; have := mul_nonneg ht.le (hwi i); have := mul_pos hε ht; linarith

include hH ht hε hε1 hC hw hwi in
/-- Column mass of the uniformly damped resolvent. -/
lemma V_col (i : ι) : ∑ k, ‖dres H (dV t ε w) E k i‖ ^ 2 ≤ ((C + 2) * ε⁻¹) ^ 2 * (qR H t E i / t) := by
  obtain ⟨h1, h2⟩ := R_inv hH E ht
  obtain ⟨h3, h4⟩ := V_inv hH E ht hε hwi
  have h : vecNorm (dres H (dV t ε w) E *ᵥ Pi.single i 1) ≤ (C + 2) * ε⁻¹ * Real.sqrt (qR H t E i / t) :=
    (pointwise_resolvent_comparisons hH E ht hε hε1 hC hw hwi h1 h2 h3 h4).1 i
  have h5 := pow_le_pow_left₀ (vecNorm_nonneg _) h 2
  rw [vecNorm_sq, mul_pow, Real.sq_sqrt (div_nonneg (qR_nonneg hH E ht i) ht.le)] at h5
  simpa [vecNormSq, Matrix.mulVec_single_one] using h5

include hH ht hε hε1 hC hw hwi in
/-- Pointwise comparison of the uniformly damped resolvent with the true one. -/
lemma V_sub_R (x y : ι) : ‖dres H (dV t ε w) E x y - dres H (fun _ => Complex.I * (t : ℂ)) E x y‖ ≤
    (C + 2) * (C + 1) * ε⁻¹ * ((qR H t E x + qR H t E y) / 2) := by
  obtain ⟨h1, h2⟩ := R_inv hH E ht
  obtain ⟨h3, h4⟩ := V_inv hH E ht hε hwi
  have h : ‖(dres H (dV t ε w) E - dres H (fun _ => Complex.I * (t : ℂ)) E) x y‖ ≤
      (C + 2) * (C + 1) * ε⁻¹ * Real.sqrt (qR H t E x * qR H t E y) :=
    (pointwise_resolvent_comparisons hH E ht hε hε1 hC hw hwi h1 h2 h3 h4).2.1 x y
  have hx := qR_nonneg hH E ht x
  have hy := qR_nonneg hH E ht y
  rw [Matrix.sub_apply] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (qR H t E x - qR H t E y)]

include hH hS ht hε hε1 hC hw hwi in
/-- **(2.b)** Change of the damping, summed over the entries `(x, π x)`. -/
theorem sum_dres_sub_le {w' : ι → ℂ} (hw' : ∀ i, ‖w' i‖ ≤ C) (hwi' : ∀ i, 0 ≤ (w' i).im) {π : ι → ι}
    (hπ : Function.Injective π) :
    ∑ x, ‖dres H (dV t ε w) E x (π x) - dres H (dV t ε w') E x (π x)‖ ≤
      ((C + 2) * ε⁻¹) ^ 2 * ∑ i, ‖w i - w' i‖ * qR H t E i := by
  obtain ⟨-, h2⟩ := V_inv hH E ht hε hwi
  obtain ⟨h3, -⟩ := V_inv hH E ht hε hwi'
  have hd : ∀ i, ‖dV t ε w i - dV t ε w' i‖ = t * ‖w i - w' i‖ := fun i => by
    have : dV t ε w i - dV t ε w' i = (t : ℂ) * (w i - w' i) := by unfold dV; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hC4 : 0 ≤ (C + 2) * ε⁻¹ := by positivity
  calc ∑ x, ‖dres H (dV t ε w) E x (π x) - dres H (dV t ε w') E x (π x)‖
      ≤ ∑ x, ∑ i, t * ‖w i - w' i‖ * (‖dres H (dV t ε w) E x i‖ * ‖dres H (dV t ε w') E i (π x)‖) :=
        Finset.sum_le_sum fun x _ => by
          rw [← Matrix.sub_apply, inv_sub h2 h3]
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          rw [norm_mul, norm_mul, hd]; ring
    _ = ∑ i, t * ‖w i - w' i‖ * ∑ x, ‖dres H (dV t ε w) E x i‖ * ‖dres H (dV t ε w') E i (π x)‖ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, t * ‖w i - w' i‖ * (((C + 2) * ε⁻¹) ^ 2 * (qR H t E i / t)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht.le (norm_nonneg _))
        have hq := div_nonneg (qR_nonneg hH E ht i) ht.le
        have g1 := V_col hH E ht hε hε1 hC hw hwi i
        have g2 : ∑ x, ‖dres H (dV t ε w') E i (π x)‖ ^ 2 ≤ ((C + 2) * ε⁻¹) ^ 2 * (qR H t E i / t) := by
          refine le_trans ?_ (V_col hH E ht hε hε1 hC hw' hwi' i)
          calc ∑ x, ‖dres H (dV t ε w') E i (π x)‖ ^ 2
              = ∑ y ∈ Finset.univ.image π, ‖dres H (dV t ε w') E i y‖ ^ 2 :=
                (Finset.sum_image (f := fun y => ‖dres H (dV t ε w') E i y‖ ^ 2) fun x _ y _ h => hπ h).symm
            _ ≤ ∑ y, ‖dres H (dV t ε w') E i y‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
            _ = _ := Finset.sum_congr rfl fun y _ => by rw [dres_symm hS]
        have e : ((C + 2) * ε⁻¹) ^ 2 * (qR H t E i / t) = ((C + 2) * ε⁻¹ * Real.sqrt (qR H t E i / t)) ^ 2 := by
          rw [mul_pow ((C + 2) * ε⁻¹), Real.sq_sqrt hq]
        rw [e] at g1 g2
        have h0 := mul_nonneg hC4 (Real.sqrt_nonneg (qR H t E i / t))
        rw [e, sq]
        exact sum_mul_sqrt_le _ _ _ h0 h0 g1 g2
    _ = ((C + 2) * ε⁻¹) ^ 2 * ∑ i, ‖w i - w' i‖ * qR H t E i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp

include hH hS ht hε hwi in
/-- **2.1.** Damping `i ε t` added on `G`: small change of the entries at sites whose columns have mass at most
`Q / t` on `G`. -/
theorem sub_onG_le {G : Finset ι} {U Z : Matrix ι ι ℂ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hU1 : (H - (E : ℂ) • 1 - Matrix.diagonal fun i => (t : ℂ) * w i) * U = 1)
    (hU2 : U * (H - (E : ℂ) • 1 - Matrix.diagonal fun i => (t : ℂ) * w i) = 1)
    (hZ1 : (H - (E : ℂ) • 1 - Matrix.diagonal (dZ t ε G w)) * Z = 1)
    (hZ2 : Z * (H - (E : ℂ) • 1 - Matrix.diagonal (dZ t ε G w)) = 1) {x y : ι}
    (hx : ∑ i ∈ G, ‖U i x‖ ^ 2 ≤ Q / t) (hy : ∑ i ∈ G, ‖U i y‖ ^ 2 ≤ Q / t) :
    ‖U x y - Z x y‖ ≤ 2 * ε * Q := by
  have hεt := mul_pos hε ht
  have hUs : ∀ i j, U i j = U j i := fun i j => by rw [← dres_mul hU1]; exact dres_symm hS _ _ _ _
  have hdiff : ∀ i, dZ t ε G w i - (t : ℂ) * w i = if i ∈ G then Complex.I * (ε * t : ℂ) else 0 := fun i => by
    unfold dZ; ring
  have hsumG : ∀ g : ι → ℂ, ∑ i, g i * (if i ∈ G then Complex.I * (ε * t : ℂ) else 0) =
      ∑ i ∈ G, g i * (Complex.I * (ε * t : ℂ)) := fun g => by
    simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  have hnI : ‖Complex.I * (ε * t : ℂ)‖ = ε * t := by
    rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hεt.le]
  have hQt : Q / t = Real.sqrt (Q / t) ^ 2 := (Real.sq_sqrt (div_nonneg hQ ht.le)).symm
  have hop : OpNormLe (submat Z G G) (ε * t)⁻¹ := by
    have h := opNormLe_submat_of_dissipative hH E (d := dZ t ε G w) (fun i => by
      rw [dZ_im]; have := mul_nonneg ht.le (hwi i); split_ifs <;> linarith) hZ1 hZ2 G G hεt hεt
      (fun i hi => by rw [dZ_im, ite_eq_left hi]; linarith [mul_nonneg ht.le (hwi i)])
      (fun i hi => by rw [dZ_im, ite_eq_left hi]; linarith [mul_nonneg ht.le (hwi i)])
    rwa [Real.sqrt_mul_self hεt.le] at h
  -- mass of the column `y` of `Z` on `G`
  let vU : {i // i ∈ G} → ℂ := fun i => U i.1 y
  let vZ : {i // i ∈ G} → ℂ := fun i => Z i.1 y
  have hvU : vecNorm vU ≤ Real.sqrt (Q / t) := by
    refine Real.sqrt_le_sqrt ?_
    have : vecNormSq vU = ∑ i ∈ G, ‖U i y‖ ^ 2 := Finset.sum_coe_sort G (fun i => ‖U i y‖ ^ 2)
    rw [this]; exact hy
  have hvZ : vecNorm vZ ≤ 2 * Real.sqrt (Q / t) := by
    have e : vZ = vU + (Complex.I * (ε * t : ℂ)) • (submat Z G G *ᵥ vU) := by
      funext g
      have h1 := inv_sub hZ2 hU1 g.1 y
      simp only [hdiff] at h1
      have h2 : ∑ i, Z g.1 i * (if i ∈ G then Complex.I * (ε * t : ℂ) else 0) * U i y =
          (Complex.I * (ε * t : ℂ)) * ∑ i ∈ G, Z g.1 i * U i y := by
        have h3 := hsumG fun i => Z g.1 i * U i y
        rw [Finset.mul_sum]
        calc _ = ∑ i, Z g.1 i * U i y * (if i ∈ G then Complex.I * (ε * t : ℂ) else 0) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = _ := h3
          _ = _ := Finset.sum_congr rfl fun i _ => by ring
      rw [h2, Matrix.sub_apply] at h1
      have h4 : (submat Z G G *ᵥ vU) g = ∑ i ∈ G, Z g.1 i * U i y :=
        Finset.sum_coe_sort G (fun i => Z g.1 i * U i y)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h4, vZ, vU]
      linear_combination h1
    rw [e]
    refine (vecNorm_add_le _ _).trans ?_
    rw [vecNorm_smul, hnI]
    have h5 := mul_le_mul_of_nonneg_left (hop.2 vU) hεt.le
    rw [← mul_assoc, mul_inv_cancel₀ hεt.ne', one_mul] at h5
    linarith
  have hvZ2 : ∑ i ∈ G, ‖Z i y‖ ^ 2 ≤ (2 * Real.sqrt (Q / t)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (vecNorm_nonneg _) hvZ 2
    rw [vecNorm_sq] at h1
    have : vecNormSq vZ = ∑ i ∈ G, ‖Z i y‖ ^ 2 := Finset.sum_coe_sort G (fun i => ‖Z i y‖ ^ 2)
    rwa [this] at h1
  have hx2 : ∑ i ∈ G, ‖U x i‖ ^ 2 ≤ Real.sqrt (Q / t) ^ 2 := by
    rw [← hQt]; simpa only [hUs x] using hx
  have h6 := sum_mul_sqrt_le G (fun i => ‖U x i‖) (fun i => ‖Z i y‖) (Real.sqrt_nonneg _)
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hx2 hvZ2
  rw [← Matrix.sub_apply, inv_sub hU2 hZ1]
  have h7 : ∀ i, (t : ℂ) * w i - dZ t ε G w i = -(if i ∈ G then Complex.I * (ε * t : ℂ) else 0) := fun i => by
    rw [← hdiff]; ring
  calc ‖∑ i, U x i * ((t : ℂ) * w i - dZ t ε G w i) * Z i y‖
      = ‖∑ i ∈ G, U x i * Z i y * (Complex.I * (ε * t : ℂ))‖ := by
        rw [← hsumG fun i => U x i * Z i y, ← norm_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [h7]; ring
    _ ≤ ∑ i ∈ G, (ε * t) * (‖U x i‖ * ‖Z i y‖) := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [norm_mul, norm_mul, hnI]; ring
    _ = (ε * t) * ∑ i ∈ G, ‖U x i‖ * ‖Z i y‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ (ε * t) * (Real.sqrt (Q / t) * (2 * Real.sqrt (Q / t))) := mul_le_mul_of_nonneg_left h6 hεt.le
    _ = 2 * ε * t * Real.sqrt (Q / t) ^ 2 := by ring
    _ = 2 * ε * Q := by rw [← hQt]; field_simp

end Damped

end

end Anderson3D.Dens
