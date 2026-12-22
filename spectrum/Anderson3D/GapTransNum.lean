import Anderson3D.GapLocStep

/-!
# Transfer stored → exact, 1: comparison calculus

`Nr X δ n a b`: `a` and `b` are bounded by `X^n` and differ by at most `X^n δ`.  With `X = t⁻¹` every
polynomial loss of the transfer is a finite power of `X`; `δ` is the entering error.
`RowNr` is the same for whole rows in `ℓ²` (no volume factor).
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open AndersonTools

noncomputable section

/-- `a, b` bounded by `X^n`, difference at most `X^n δ`. -/
def Nr {E : Type*} [SeminormedAddCommGroup E] (X δ : ℝ) (n : ℕ) (a b : E) : Prop :=
  ‖a‖ ≤ X ^ n ∧ ‖b‖ ≤ X ^ n ∧ ‖a - b‖ ≤ X ^ n * δ

section Basic
variable {E : Type*} [SeminormedAddCommGroup E] {X δ : ℝ} {n m : ℕ} {a b c d : E}

lemma pow_le_pow_X (hX : 2 ≤ X) (h : n ≤ m) : X ^ n ≤ X ^ m := pow_le_pow_right₀ (by linarith) h

lemma two_mul_pow_le (hX : 2 ≤ X) (n : ℕ) : 2 * X ^ n ≤ X ^ (n + 1) := by
  rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ X) n]

lemma one_le_pow_X (hX : 2 ≤ X) (n : ℕ) : 1 ≤ X ^ n := one_le_pow₀ (by linarith)

lemma Nr.mono (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : Nr X δ n a b) (hnm : n ≤ m) : Nr X δ m a b :=
  ⟨h.1.trans (pow_le_pow_X hX hnm), h.2.1.trans (pow_le_pow_X hX hnm),
    h.2.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_X hX hnm) hδ)⟩

lemma Nr.symm (h : Nr X δ n a b) : Nr X δ n b a := ⟨h.2.1, h.1, by rw [norm_sub_rev]; exact h.2.2⟩

lemma Nr.refl (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : ‖a‖ ≤ X ^ n) : Nr X δ n a a :=
  ⟨h, h, by rw [sub_self, norm_zero]; have := one_le_pow_X hX n; positivity⟩

lemma Nr.zero (hX : 2 ≤ X) (hδ : 0 ≤ δ) (n : ℕ) : Nr X δ n (0 : E) 0 :=
  Nr.refl hX hδ (by rw [norm_zero]; linarith [one_le_pow_X hX n])

lemma Nr.neg (h : Nr X δ n a b) : Nr X δ n (-a) (-b) :=
  ⟨by rw [norm_neg]; exact h.1, by rw [norm_neg]; exact h.2.1, by
    rw [show -a - -b = -(a - b) by abel, norm_neg]; exact h.2.2⟩

lemma Nr.add (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : Nr X δ n a b) (h' : Nr X δ n c d) :
    Nr X δ (n + 1) (a + c) (b + d) := by
  have h2 := two_mul_pow_le hX n
  refine ⟨(norm_add_le _ _).trans (by linarith [h.1, h'.1]), (norm_add_le _ _).trans (by linarith [h.2.1, h'.2.1]), ?_⟩
  rw [show a + c - (b + d) = (a - b) + (c - d) by abel]
  refine (norm_add_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_right h2 hδ
  linarith [h.2.2, h'.2.2]

lemma Nr.sub (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : Nr X δ n a b) (h' : Nr X δ n c d) :
    Nr X δ (n + 1) (a - c) (b - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add hX hδ h'.neg

lemma Nr.sum {ι : Type*} (S : Finset ι) {f g : ι → E} {c : ℕ} (hX : 2 ≤ X) (hδ : 0 ≤ δ)
    (hc : (S.card : ℝ) ≤ X ^ c) (h : ∀ i ∈ S, Nr X δ n (f i) (g i)) :
    Nr X δ (c + n) (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  have hXn : 0 ≤ X ^ n := by linarith [one_le_pow_X hX n]
  have key : ∀ (φ : ι → E) (B : ℝ), 0 ≤ B → (∀ i ∈ S, ‖φ i‖ ≤ B) → ‖∑ i ∈ S, φ i‖ ≤ X ^ c * B := by
    intro φ B hB hφ
    refine (norm_sum_le_of_le S hφ).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hB
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_add]; exact key _ _ hXn fun i hi => (h i hi).1
  · rw [pow_add]; exact key _ _ hXn fun i hi => (h i hi).2.1
  · rw [← Finset.sum_sub_distrib, pow_add, mul_assoc]
    exact key _ _ (mul_nonneg hXn hδ) fun i hi => (h i hi).2.2

lemma Nr.ite {p : Prop} [Decidable p] (h : p → Nr X δ n a b) (h' : ¬ p → Nr X δ n c d) :
    Nr X δ n (if p then a else c) (if p then b else d) := by
  split_ifs with hp
  · exact h hp
  · exact h' hp

lemma Nr.norm (h : Nr X δ n a b) : Nr X δ n ‖a‖ ‖b‖ :=
  ⟨by rw [norm_norm]; exact h.1, by rw [norm_norm]; exact h.2.1,
    (abs_norm_sub_norm_le a b).trans h.2.2⟩

end Basic

section Ring
variable {E : Type*} [NormedField E] {X δ : ℝ} {n m : ℕ} {a b c d : E}

lemma Nr.mul (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : Nr X δ n a b) (h' : Nr X δ m c d) :
    Nr X δ (n + m + 1) (a * c) (b * d) := by
  have hX0 : 0 ≤ X := by linarith
  have h1 : ∀ {x y : E}, ‖x‖ ≤ X ^ n → ‖y‖ ≤ X ^ m → ‖x * y‖ ≤ X ^ (n + m + 1) := fun hx hy => by
    rw [norm_mul]
    refine (mul_le_mul hx hy (norm_nonneg _) (pow_nonneg hX0 _)).trans ?_
    rw [← pow_add]; exact pow_le_pow_X hX (by omega)
  refine ⟨h1 h.1 h'.1, h1 h.2.1 h'.2.1, ?_⟩
  rw [show a * c - b * d = a * (c - d) + (a - b) * d by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have e1 : ‖a‖ * ‖c - d‖ ≤ X ^ n * (X ^ m * δ) := mul_le_mul h.1 h'.2.2 (norm_nonneg _) (pow_nonneg hX0 _)
  have e2 : ‖a - b‖ * ‖d‖ ≤ (X ^ n * δ) * X ^ m :=
    mul_le_mul h.2.2 h'.2.1 (norm_nonneg _) (mul_nonneg (pow_nonneg hX0 _) hδ)
  have e3 := mul_le_mul_of_nonneg_right (two_mul_pow_le hX (n + m)) hδ
  rw [pow_add X n m] at e3
  linarith [mul_comm (X ^ n) (X ^ m)]

lemma Nr.sq (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : Nr X δ n a b) : Nr X δ (n + n + 1) (a ^ 2) (b ^ 2) := by
  rw [pow_two, pow_two]; exact h.mul hX hδ h

lemma Nr.inv (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : Nr X δ n a b) {k : ℕ} (ha : (X ^ k)⁻¹ ≤ ‖a‖)
    (hb : (X ^ k)⁻¹ ≤ ‖b‖) : Nr X δ (n + 2 * k) a⁻¹ b⁻¹ := by
  have hXk : 0 < X ^ k := pow_pos (by linarith) k
  have hXn : 0 < X ^ n := pow_pos (by linarith) n
  have ha0 : 0 < ‖a‖ := lt_of_lt_of_le (inv_pos.mpr hXk) ha
  have hb0 : 0 < ‖b‖ := lt_of_lt_of_le (inv_pos.mpr hXk) hb
  have ha' : ‖a‖⁻¹ ≤ X ^ k := inv_le_of_inv_le₀ hXk ha
  have hb' : ‖b‖⁻¹ ≤ X ^ k := inv_le_of_inv_le₀ hXk hb
  refine ⟨by rw [norm_inv]; exact ha'.trans (pow_le_pow_X hX (by omega)),
    by rw [norm_inv]; exact hb'.trans (pow_le_pow_X hX (by omega)), ?_⟩
  rw [inv_sub_inv (norm_pos_iff.mp ha0) (norm_pos_iff.mp hb0), norm_div, norm_mul, norm_sub_rev, div_eq_mul_inv, mul_inv]
  calc ‖a - b‖ * (‖a‖⁻¹ * ‖b‖⁻¹) ≤ (X ^ n * δ) * (X ^ k * X ^ k) :=
        mul_le_mul h.2.2 (mul_le_mul ha' hb' (inv_nonneg.mpr hb0.le) hXk.le) (by positivity) (by positivity)
    _ = X ^ (n + 2 * k) * δ := by rw [pow_add, two_mul, pow_add]; ring

end Ring

lemma Nr.ofReal {X δ : ℝ} {n : ℕ} {a b : ℝ} (h : Nr X δ n a b) : Nr X δ n (a : ℂ) (b : ℂ) :=
  ⟨by rw [Complex.norm_real]; exact h.1, by rw [Complex.norm_real]; exact h.2.1, by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact h.2.2⟩

lemma Nr.im {X δ : ℝ} {n : ℕ} {a b : ℂ} (h : Nr X δ n a b) : Nr X δ n a.im b.im :=
  ⟨(Complex.abs_im_le_norm a).trans h.1, (Complex.abs_im_le_norm b).trans h.2.1, by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans h.2.2⟩

/-! ## Rows -/

section Rows
variable {Ω : Type*} [Fintype Ω] {X δ : ℝ} {n m : ℕ}

/-- Rows `x, y` bounded by `X^n` in `ℓ²`, difference at most `X^n δ` in `ℓ²`. -/
def RowNr (X δ : ℝ) (n : ℕ) (x y : Ω → ℂ) : Prop :=
  Traces.vecNorm x ≤ X ^ n ∧ Traces.vecNorm y ≤ X ^ n ∧ Traces.vecNorm (x - y) ≤ X ^ n * δ

lemma vecNorm_eq (x : Ω → ℂ) : Traces.vecNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma rowNr_iff (x y : Ω → ℂ) : RowNr X δ n x y ↔
    Nr X δ n (WithLp.toLp 2 x : EuclideanSpace ℂ Ω) (WithLp.toLp 2 y) := by
  unfold RowNr Nr; rw [vecNorm_eq, vecNorm_eq, vecNorm_eq]; rfl

lemma norm_le_vecNorm (x : Ω → ℂ) (j : Ω) : ‖x j‖ ≤ Traces.vecNorm x := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)

lemma vecNorm_le_of_le {x : Ω → ℂ} {y : Ω → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, ‖x j‖ ≤ c * ‖y j‖) :
    Traces.vecNorm x ≤ c * Traces.vecNorm y := by
  unfold Traces.vecNorm
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.sqrt_le_sqrt ?_
  unfold Traces.vecNormSq; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2

lemma RowNr.entry {x y : Ω → ℂ} (h : RowNr X δ n x y) (j : Ω) : Nr X δ n (x j) (y j) :=
  ⟨(norm_le_vecNorm x j).trans h.1, (norm_le_vecNorm y j).trans h.2.1,
    (norm_le_vecNorm (x - y) j).trans h.2.2⟩

lemma RowNr.symm {x y : Ω → ℂ} (h : RowNr X δ n x y) : RowNr X δ n y x := by
  rw [rowNr_iff] at h ⊢; exact h.symm

lemma RowNr.mono {x y : Ω → ℂ} (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : RowNr X δ n x y) (hnm : n ≤ m) :
    RowNr X δ m x y := by
  rw [rowNr_iff] at h ⊢; exact h.mono hX hδ hnm

lemma RowNr.sub {x y x' y' : Ω → ℂ} (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : RowNr X δ n x y)
    (h' : RowNr X δ n x' y') : RowNr X δ (n + 1) (x - x') (y - y') := by
  rw [rowNr_iff] at h h' ⊢; exact h.sub hX hδ h'

lemma RowNr.sum {ι : Type*} (S : Finset ι) {x y : ι → Ω → ℂ} {c : ℕ} (hX : 2 ≤ X) (hδ : 0 ≤ δ)
    (hc : (S.card : ℝ) ≤ X ^ c) (h : ∀ i ∈ S, RowNr X δ n (x i) (y i)) :
    RowNr X δ (c + n) (∑ i ∈ S, x i) (∑ i ∈ S, y i) := by
  rw [rowNr_iff]
  have := Nr.sum S (f := fun i => (WithLp.toLp 2 (x i) : EuclideanSpace ℂ Ω))
    (g := fun i => (WithLp.toLp 2 (y i) : EuclideanSpace ℂ Ω)) hX hδ hc fun i hi => (rowNr_iff _ _).1 (h i hi)
  simpa only [← WithLp.toLp_sum] using this

/-- Multipliers bounded by `X^a`, close where the second row does not vanish. -/
lemma RowNr.mulw {x y s s' : Ω → ℂ} {a : ℕ} (hX : 2 ≤ X) (hδ : 0 ≤ δ) (h : RowNr X δ n x y)
    (h1 : ∀ j, ‖s j‖ ≤ X ^ a) (h2 : ∀ j, y j ≠ 0 → ‖s' j‖ ≤ X ^ a)
    (h3 : ∀ j, y j ≠ 0 → ‖s j - s' j‖ ≤ X ^ a * δ) :
    RowNr X δ (n + a + 1) (fun j => x j * s j) (fun j => y j * s' j) := by
  have hXa : 0 ≤ X ^ a := by linarith [one_le_pow_X hX a]
  have hbig : X ^ a * X ^ n ≤ X ^ (n + a + 1) := by rw [← pow_add]; exact pow_le_pow_X hX (by omega)
  have b1 : Traces.vecNorm (fun j => x j * s j) ≤ X ^ a * Traces.vecNorm x := vecNorm_le_of_le hXa fun j => by
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h1 j) (norm_nonneg _)
  have b2 : Traces.vecNorm (fun j => y j * s' j) ≤ X ^ a * Traces.vecNorm y := vecNorm_le_of_le hXa fun j => by
    by_cases hy : y j = 0
    · simp [hy]
    · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h2 j hy) (norm_nonneg _)
  have b3 : Traces.vecNorm (fun j => (x - y) j * s j) ≤ X ^ a * Traces.vecNorm (x - y) := vecNorm_le_of_le hXa fun j => by
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h1 j) (norm_nonneg _)
  have b4 : Traces.vecNorm (fun j => y j * (s j - s' j)) ≤ (X ^ a * δ) * Traces.vecNorm y :=
    vecNorm_le_of_le (mul_nonneg hXa hδ) fun j => by
      by_cases hy : y j = 0
      · simp [hy]
      · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h3 j hy) (norm_nonneg _)
  refine ⟨(b1.trans (mul_le_mul_of_nonneg_left h.1 hXa)).trans hbig,
    (b2.trans (mul_le_mul_of_nonneg_left h.2.1 hXa)).trans hbig, ?_⟩
  have he : ((fun j => x j * s j) - fun j => y j * s' j) =
      (fun j => (x - y) j * s j) + fun j => y j * (s j - s' j) := by
    funext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [he]
  refine (Traces.vecNorm_add_le _ _).trans ?_
  have c1 := b3.trans (mul_le_mul_of_nonneg_left h.2.2 hXa)
  have c2 := b4.trans (mul_le_mul_of_nonneg_left h.2.1 (mul_nonneg hXa hδ))
  have c3 := mul_le_mul_of_nonneg_right (two_mul_pow_le hX (n + a)) hδ
  rw [pow_add X n a] at c3
  linarith [mul_comm (X ^ n) (X ^ a)]

/-- Weighted square sums of close rows; off `N` the second row is small. -/
lemma RowNr.wsum [DecidableEq Ω] {x y : Ω → ℂ} {u u' : Ω → ℝ} {a : ℕ} (N : Finset Ω) (hX : 2 ≤ X)
    (hδ : 0 ≤ δ) (h : RowNr X δ n x y) (h1 : ∀ j, |u j| ≤ X ^ a) (h2 : ∀ j, |u' j| ≤ X ^ a)
    (h3 : ∀ j ∈ N, y j ≠ 0 → |u j - u' j| ≤ X ^ a * δ)
    (h4 : ∑ j ∈ Finset.univ \ N, ‖y j‖ ^ 2 ≤ (X ^ n) ^ 2 * δ) :
    |∑ j, ‖x j‖ ^ 2 * u j - ∑ j, ‖y j‖ ^ 2 * u' j| ≤ X ^ (2 * n + a + 3) * δ := by
  have hXa : 0 ≤ X ^ a := by linarith [one_le_pow_X hX a]
  have hXn : 0 ≤ X ^ n := by linarith [one_le_pow_X hX n]
  have hsq : ∀ z : Ω → ℂ, ∑ j, ‖z j‖ ^ 2 = Traces.vecNorm z ^ 2 := fun z => (Traces.vecNorm_sq z).symm
  have p1 : ∑ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2| ≤ (X ^ n * δ) * (2 * X ^ n) := by
    have hpt : ∀ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2| ≤ ‖(x - y) j‖ * (‖x j‖ + ‖y j‖) := fun j => by
      rw [show ‖x j‖ ^ 2 - ‖y j‖ ^ 2 = (‖x j‖ - ‖y j‖) * (‖x j‖ + ‖y j‖) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖x j‖ + ‖y j‖)]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
    have hcs : ∀ z : Ω → ℂ, ∑ j, ‖(x - y) j‖ * ‖z j‖ ≤ Traces.vecNorm (x - y) * Traces.vecNorm z := fun z => by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖(x - y) j‖) (fun j => ‖z j‖)
      rw [hsq, hsq, ← mul_pow] at this
      exact le_of_sq_le_sq this (mul_nonneg (Traces.vecNorm_nonneg _) (Traces.vecNorm_nonneg _))
    calc ∑ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2| ≤ ∑ j, ‖(x - y) j‖ * (‖x j‖ + ‖y j‖) := Finset.sum_le_sum fun j _ => hpt j
      _ = ∑ j, ‖(x - y) j‖ * ‖x j‖ + ∑ j, ‖(x - y) j‖ * ‖y j‖ := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ Traces.vecNorm (x - y) * Traces.vecNorm x + Traces.vecNorm (x - y) * Traces.vecNorm y := add_le_add (hcs x) (hcs y)
      _ = Traces.vecNorm (x - y) * (Traces.vecNorm x + Traces.vecNorm y) := by ring
      _ ≤ (X ^ n * δ) * (2 * X ^ n) := mul_le_mul h.2.2 (by linarith [h.1, h.2.1])
          (add_nonneg (Traces.vecNorm_nonneg _) (Traces.vecNorm_nonneg _)) (mul_nonneg hXn hδ)
  have p2 : ∑ j, ‖y j‖ ^ 2 * |u j - u' j| ≤ (X ^ n) ^ 2 * (X ^ a * δ) + 2 * X ^ a * ((X ^ n) ^ 2 * δ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ N), add_comm]
    refine add_le_add ?_ ?_
    · calc ∑ j ∈ N, ‖y j‖ ^ 2 * |u j - u' j| ≤ ∑ j ∈ N, ‖y j‖ ^ 2 * (X ^ a * δ) := Finset.sum_le_sum fun j hj => by
            by_cases hy : y j = 0
            · simp [hy]
            · exact mul_le_mul_of_nonneg_left (h3 j hj hy) (sq_nonneg _)
        _ = (∑ j ∈ N, ‖y j‖ ^ 2) * (X ^ a * δ) := by rw [Finset.sum_mul]
        _ ≤ (X ^ n) ^ 2 * (X ^ a * δ) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hXa hδ)
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N) fun _ _ _ => sq_nonneg _).trans ?_
            rw [hsq]; exact pow_le_pow_left₀ (Traces.vecNorm_nonneg _) h.2.1 2
    · calc ∑ j ∈ Finset.univ \ N, ‖y j‖ ^ 2 * |u j - u' j| ≤ ∑ j ∈ Finset.univ \ N, ‖y j‖ ^ 2 * (2 * X ^ a) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (by linarith [h1 j, h2 j])) (sq_nonneg _)
        _ = 2 * X ^ a * ∑ j ∈ Finset.univ \ N, ‖y j‖ ^ 2 := by rw [← Finset.sum_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have he : ∑ j, ‖x j‖ ^ 2 * u j - ∑ j, ‖y j‖ ^ 2 * u' j =
      ∑ j, ((‖x j‖ ^ 2 - ‖y j‖ ^ 2) * u j + ‖y j‖ ^ 2 * (u j - u' j)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have p3 : ∑ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2| * |u j| ≤ (X ^ n * δ) * (2 * X ^ n) * X ^ a :=
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (abs_nonneg _)).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right p1 hXa)
  rw [he]
  have p4 : |∑ j, ((‖x j‖ ^ 2 - ‖y j‖ ^ 2) * u j + ‖y j‖ ^ 2 * (u j - u' j))| ≤
      ∑ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2| * |u j| + ∑ j, ‖y j‖ ^ 2 * |u j - u' j| := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖y j‖)]
  have hP : 0 ≤ X ^ n * X ^ n * X ^ a * δ := by positivity
  have h8 : 8 * (X ^ n * X ^ n * X ^ a * δ) ≤ X ^ (2 * n + a + 3) * δ := by
    rw [show X ^ (2 * n + a + 3) * δ = X ^ 3 * (X ^ n * X ^ n * X ^ a * δ) by
      rw [pow_add, pow_add, two_mul, pow_add]; ring]
    refine mul_le_mul_of_nonneg_right ?_ hP
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  nlinarith [p2, p3, p4]

end Rows

/-! ## Matrices with polynomially many indices -/

section Mat
variable {ι : Type*} [Fintype ι] {X δ : ℝ} {n c : ℕ}

lemma opNormLe_of_entry {κ : Type*} [Fintype κ] {A : Matrix ι κ ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hc : (Fintype.card ι : ℝ) ≤ X ^ c) (hc' : (Fintype.card κ : ℝ) ≤ X ^ c)
    (h : ∀ i j, ‖A i j‖ ≤ B) : Traces.OpNormLe A (X ^ c * B) := by
  refine Traces.opNormLe_mono (Traces.opNormLe_hsNorm A) ?_
  have hXc : 0 ≤ X ^ c := (Nat.cast_nonneg _).trans hc
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hXc hB, ?_⟩
  unfold Traces.hsNormSq
  calc ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ ∑ _i : ι, ∑ _j : κ, B ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) * B ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ X ^ c * (X ^ c * B ^ 2) := mul_le_mul hc (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)) (by positivity) hXc
    _ = (X ^ c * B) ^ 2 := by ring

/-- **Neumann comparison of inverses**: entrywise close matrices, one invertible with inverse at most
`K`; then the other is invertible with inverse at most `2 K`, and the inverses are close. -/
theorem inv_near [DecidableEq ι] {A B : Matrix ι ι ℂ} {K : ℝ} (hX : 2 ≤ X) (hδ : 0 ≤ δ)
    (hc : (Fintype.card ι : ℝ) ≤ X ^ c) (hA : IsUnit A.det) (hK : Traces.OpNormLe A⁻¹ K)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ X ^ n * δ) (hs : 2 * (K * (X ^ c * (X ^ n * δ))) ≤ 1) :
    IsUnit B.det ∧ Traces.OpNormLe B⁻¹ (2 * K) ∧
      ∀ i j, ‖A⁻¹ i j - B⁻¹ i j‖ ≤ K * (X ^ c * (X ^ n * δ)) * (2 * K) := by
  have hK0 := hK.1
  have hXn : 0 ≤ X ^ n := by linarith [one_le_pow_X hX n]
  have hE : Traces.OpNormLe (A - B) (X ^ c * (X ^ n * δ)) :=
    opNormLe_of_entry (mul_nonneg hXn hδ) hc hc fun i j => hAB i j
  have hlow : ∀ v, Traces.vecNorm v ≤ 2 * K * Traces.vecNorm (B *ᵥ v) := fun v => by
    have e1 : A⁻¹ *ᵥ (A *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
    have e2 := hK.2 (A *ᵥ v)
    rw [e1] at e2
    have e3 : A *ᵥ v = (A - B) *ᵥ v + B *ᵥ v := by rw [← Matrix.add_mulVec]; congr 1; abel
    have e4 : Traces.vecNorm (A *ᵥ v) ≤ X ^ c * (X ^ n * δ) * Traces.vecNorm v + Traces.vecNorm (B *ᵥ v) := by
      rw [e3]; exact (Traces.vecNorm_add_le _ _).trans (add_le_add (hE.2 v) le_rfl)
    have e5 := mul_le_mul_of_nonneg_left e4 hK0
    have hv := Traces.vecNorm_nonneg v
    nlinarith [mul_le_mul_of_nonneg_right hs hv]
  have hinj : Function.Injective B.mulVec := by
    intro v w hvw
    have h0 : B *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvw
    have h1 := hlow (v - w)
    rw [h0, Traces.vecNorm_zero, mul_zero] at h1
    have h2 : v - w = 0 := by
      funext j
      exact norm_le_zero_iff.mp ((norm_le_vecNorm (v - w) j).trans h1)
    exact sub_eq_zero.mp h2
  have hB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hBK : Traces.OpNormLe B⁻¹ (2 * K) := ⟨by linarith, fun v => by
    have := hlow (B⁻¹ *ᵥ v)
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec] at this⟩
  refine ⟨hB, hBK, fun i j => ?_⟩
  have he : A⁻¹ - B⁻¹ = -(A⁻¹ * (A - B) * B⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul A hA, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B hB, Matrix.mul_one, neg_sub]
  have h1 := Traces.opNormLe_neg (Traces.opNormLe_mul (Traces.opNormLe_mul hK hE) hBK)
  rw [← he] at h1
  exact SweepReset.entry_norm_le_opNorm h1 i j

end Mat

end

end Anderson3D.GapTrans
