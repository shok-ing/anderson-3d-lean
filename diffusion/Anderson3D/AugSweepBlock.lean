import Anderson3D.AugSweepElim
import Anderson3D.AugSweepRec

/-!
# The augmented sweep, part 4: the block formula

The extension of the test in Section 5.2 of the diffusion paper, for abstract data. The stacked index set is `Ω ⊕ (Ω ⊕ μ)`: bits, reserves,
measurement rows. The entering kernel has the blocks `N`, `Nb`, `C`, the same for bits and reserves. With the moduli
`a`, put `K = a N a` and `B = a Nb`.

* `weighted_schur`: a symmetric nonnegative kernel with a positive almost invariant weight `p` has norm `1 + ε`.
  This is the contraction from the Ward identity.
* `block_formula`: after the elimination of the bits, the reserve and measurement rows of the final kernel are, up to
  the error `z` of the elimination and the records `J`, the rows of `(1 - w K V)⁻¹ (K, B)` and
  `Bᵀ w V (1 - w K V)⁻¹ (K, B) + (Bᵀ, C)`. The unperturbed matrix is inverted, never one which contains `J`.

`V = 1` in the main case. All errors are in `ℓ²`; the tests are bounded.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

/-- **Contraction from an almost invariant weight.** -/
theorem weighted_schur {Ω : Type*} [Fintype Ω] (F : Matrix Ω Ω ℝ) (K : Matrix Ω Ω ℂ) (p : Ω → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hK : ∀ i l, ‖K i l‖ ≤ F i l) (hs : ∀ i l, F i l = F l i) (hp0 : ∀ i, 0 ≤ p i)
    (hz : ∀ i l, p l = 0 → F i l = 0) (hp : ∀ i, ∑ l, F i l * p l ≤ b * p i) : OpNormLe K b := by
  have hF : ∀ i l, 0 ≤ F i l := fun i l => (norm_nonneg _).trans (hK i l)
  rw [Traces.opNormLe_iff_sq _ hb]
  intro y
  have hrow : ∀ i, ‖(K *ᵥ y) i‖ ^ 2 ≤ b * p i * ∑ l, F i l * (‖y l‖ ^ 2 / p l) := by
    intro i
    have h1 : ‖(K *ᵥ y) i‖ ≤ ∑ l, Real.sqrt (F i l * p l) * Real.sqrt (F i l * (‖y l‖ ^ 2 / p l)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul]
      by_cases hl : p l = 0
      · have h0 : ‖K i l‖ = 0 := le_antisymm ((hK i l).trans_eq (hz i l hl)) (norm_nonneg _)
        rw [h0, zero_mul]; positivity
      · rw [← Real.sqrt_mul (mul_nonneg (hF i l) (hp0 l))]
        rw [show F i l * p l * (F i l * (‖y l‖ ^ 2 / p l)) = (F i l * ‖y l‖) ^ 2 by field_simp,
          Real.sqrt_sq (mul_nonneg (hF i l) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hK i l) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    have h2 : ∀ l, 0 ≤ F i l * (‖y l‖ ^ 2 / p l) := fun l =>
      mul_nonneg (hF i l) (div_nonneg (sq_nonneg _) (hp0 l))
    simp_rw [Real.sq_sqrt (h2 _), fun l => Real.sq_sqrt (mul_nonneg (hF i l) (hp0 l))]
    exact mul_le_mul_of_nonneg_right (hp i) (Finset.sum_nonneg fun l _ => h2 l)
  calc vecNormSq (K *ᵥ y) ≤ ∑ i, b * p i * ∑ l, F i l * (‖y l‖ ^ 2 / p l) := Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ l, b * (‖y l‖ ^ 2 / p l) * ∑ i, F l i * p i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hs i l]; ring
    _ ≤ ∑ l, b ^ 2 * ‖y l‖ ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        have h3 : 0 ≤ b * (‖y l‖ ^ 2 / p l) := mul_nonneg hb (div_nonneg (sq_nonneg _) (hp0 l))
        refine (mul_le_mul_of_nonneg_left (hp l) h3).trans ?_
        by_cases hl : p l = 0
        · rw [hl]; simp only [mul_zero]; positivity
        · exact le_of_eq (by field_simp)
    _ = b ^ 2 * vecNormSq y := by rw [← Finset.mul_sum]; rfl

lemma vecNorm_mono {α : Type*} [Fintype α] {v w : α → ℂ} (h : ∀ i, ‖v i‖ ≤ ‖w i‖) : vecNorm v ≤ vecNorm w :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

lemma vecNorm_le_mul {α : Type*} [Fintype α] {v w : α → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖v i‖ ≤ c * ‖w i‖) :
    vecNorm v ≤ c * vecNorm w := by
  have h1 : vecNorm ((c : ℂ) • w) = c * vecNorm w := by
    rw [Traces.vecNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  rw [← h1]
  refine vecNorm_mono fun i => ?_
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact h i

section Linear

variable {Ω μ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype μ]

/-- **The solution of the unperturbed equation.** `s = (1 - w K V)⁻¹ g` is compared with `s' = K η + g`, where
`η = w V s' + z`. -/
theorem solve_compare (K : Matrix Ω Ω ℂ) (V : Ω → ℂ) {b w : ℝ} (hK : OpNormLe K b) (hV : ∀ x, ‖V x‖ ≤ 1)
    (hw : 0 ≤ w) (hwb : w * b < 1) (g η z : Ω → ℂ)
    (hη : ∀ x, η x = w * V x * ((K *ᵥ η) x + g x) + z x) :
    let R := 1 - (w : ℂ) • (K * Matrix.diagonal V)
    IsUnit R.det ∧ vecNorm (fun x => (K *ᵥ η) x + g x - (R⁻¹ *ᵥ g) x) ≤ (1 - w * b)⁻¹ * (b * vecNorm z) := by
  intro R
  have hV1 : OpNormLe (Matrix.diagonal V) 1 := Traces.opNormLe_diagonal V zero_le_one hV
  have hN : OpNormLe (-((w : ℂ) • (K * Matrix.diagonal V))) (w * b) := by
    have h1 := Traces.opNormLe_neg (Traces.opNormLe_smul (w : ℂ) (Traces.opNormLe_mul hK hV1))
    rwa [Complex.norm_real, Real.norm_of_nonneg hw, mul_one] at h1
  obtain ⟨Q, hQ1, hQ2, hQn⟩ := HeatScores.exists_inv_one_add_of_opNormLe hN hwb
  rw [← sub_eq_add_neg] at hQ1 hQ2
  have hu : IsUnit R.det := Matrix.isUnit_det_of_right_inverse hQ1
  have hRi : R⁻¹ = Q := Matrix.inv_eq_right_inv hQ1
  refine ⟨hu, ?_⟩
  set s' : Ω → ℂ := K *ᵥ η + g with hs'
  have hηv : η = (w : ℂ) • (Matrix.diagonal V *ᵥ s') + z := by
    funext x
    rw [hη x, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, hs', Pi.add_apply]; ring
  have hR : R *ᵥ s' = K *ᵥ z + g := by
    have h1 : s' = (w : ℂ) • (K *ᵥ (Matrix.diagonal V *ᵥ s')) + K *ᵥ z + g := by
      conv_lhs => rw [hs', hηv]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    change (1 - (w : ℂ) • (K * Matrix.diagonal V)) *ᵥ s' = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    nth_rewrite 1 [h1]
    abel
  have hdiff : (fun x => (K *ᵥ η) x + g x - (R⁻¹ *ᵥ g) x) = Q *ᵥ (K *ᵥ z) := by
    have h2 : s' = Q *ᵥ (K *ᵥ z) + Q *ᵥ g := by
      rw [← Matrix.mulVec_add, ← hR, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
    funext x
    have h3 := congrFun h2 x
    rw [hs', Pi.add_apply, Pi.add_apply] at h3
    rw [hRi, h3]; ring
  rw [hdiff]
  exact (hQn.2 _).trans (mul_le_mul_of_nonneg_left (hK.2 z) hQn.1)

end Linear

/-! ## The blocks -/

section Blocks

variable {Ω μ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype μ] [DecidableEq μ]

/-- Stacked index set: bits, reserves, measurement rows. -/
abbrev Stk (Ω μ : Type*) := Ω ⊕ (Ω ⊕ μ)

/-- index of a bit -/
abbrev bit (x : Ω) : Stk Ω μ := Sum.inl x
/-- index of a reserve -/
abbrev res (x : Ω) : Stk Ω μ := Sum.inr (Sum.inl x)
/-- index of a measurement row -/
abbrev mea (m : μ) : Stk Ω μ := Sum.inr (Sum.inr m)

/-- The entering kernel from its blocks. -/
def stackM (N : Matrix Ω Ω ℂ) (Nb : Matrix Ω μ ℂ) (C : Matrix μ μ ℂ) : Matrix (Stk Ω μ) (Stk Ω μ) ℂ
  | Sum.inl x, Sum.inl y => N x y
  | Sum.inl x, Sum.inr (Sum.inl y) => N x y
  | Sum.inl x, Sum.inr (Sum.inr m) => Nb x m
  | Sum.inr (Sum.inl x), Sum.inl y => N x y
  | Sum.inr (Sum.inl x), Sum.inr (Sum.inl y) => N x y
  | Sum.inr (Sum.inl x), Sum.inr (Sum.inr m) => Nb x m
  | Sum.inr (Sum.inr m), Sum.inl y => Nb y m
  | Sum.inr (Sum.inr m), Sum.inr (Sum.inl y) => Nb y m
  | Sum.inr (Sum.inr m), Sum.inr (Sum.inr m') => C m m'

/-- What the elimination needs to know about the sweep `D`. `A` active sites at entry, `Pv` sites with a pivot, `θs`
the pivot weights, `a` the moduli at entry, `V` the phases, `w` the bit mass, `ε` the error of the pivot weight. -/
structure SweepBlocks {n : ℕ} (D : SweepData (Stk Ω μ) n) (N : Matrix Ω Ω ℂ) (Nb : Matrix Ω μ ℂ)
    (C : Matrix μ μ ℂ) (A Pv : Finset Ω) (a : Ω → ℝ) (θs V : Ω → ℂ) (w ε Cθ : ℝ) : Prop where
  start : D.M 0 = stackM N Nb C
  /-- the entering kernel is padded by zero -/
  pad : ∀ i l, l ∉ D.S 0 → D.M 0 i l = 0
  bit_mem : ∀ x, (bit x : Stk Ω μ) ∈ D.S 0 → x ∈ A
  bit_end : ∀ x, (bit x : Stk Ω μ) ∉ D.S n
  pv_sub : Pv ⊆ A
  piv_bit : ∀ k < n, ∀ i, D.piv k = some i → ∃ x ∈ Pv, i = bit x
  piv_ex : ∀ x ∈ Pv, ∃ k < n, D.piv k = some (bit x) ∧ D.θ k = θs x
  a_pos : ∀ x ∈ A, 0 < a x
  a_zero : ∀ x ∉ A, a x = 0
  V_le : ∀ x, ‖V x‖ ≤ 1
  w0 : 0 ≤ w
  ε0 : 0 ≤ ε
  Cθ0 : 0 ≤ Cθ
  θ_err : ∀ x ∈ Pv, ‖θs x / (a x : ℂ) ^ 2 - w * V x‖ ≤ ε
  θ_le : ∀ x ∈ Pv, ‖θs x / (a x : ℂ)‖ ≤ Cθ

/-- `K = a N a`. -/
def Kk (a : Ω → ℝ) (N : Matrix Ω Ω ℂ) : Matrix Ω Ω ℂ := fun x y => a x * N x y * a y

/-- `B = a Nb`. -/
def Bk (a : Ω → ℝ) (Nb : Matrix Ω μ ℂ) : Matrix Ω μ ℂ := fun x m => a x * Nb x m

/-- The test on the final live set. -/
def testV (a : Ω → ℝ) (fr : Ω → ℂ) (fm : μ → ℂ) : Stk Ω μ → ℂ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl x) => a x * fr x
  | Sum.inr (Sum.inr m) => fm m

namespace SweepData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (D : SweepData ι n)

/-- The extension vanishes at every index which is not live at the end and never a pivot. -/
lemma ext_zero (v : ι → ℂ) {i : ι} (hi : i ∉ D.S n) (hp : ∀ k < n, D.piv k ≠ some i) : D.ext v i = 0 := by
  by_cases h0 : i ∈ D.S 0
  · have hex : ∃ k, i ∉ D.S k := ⟨n, hi⟩
    classical
    have hk := Nat.find_spec hex
    have hkn : Nat.find hex ≤ n := Nat.find_min' hex hi
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      rw [h] at hk; exact hk h0
    rw [hj] at hk hkn
    have hj' : i ∈ D.S j := not_not.1 (Nat.find_min hex (show j < Nat.find hex by omega))
    exact D.ext_lost v (by omega) hj' hk (hp j (by omega))
  · exact D.extAt_supp v (Nat.zero_le n) h0

end SweepData

variable {n : ℕ} {D : SweepData (Stk Ω μ) n} {N : Matrix Ω Ω ℂ} {Nb : Matrix Ω μ ℂ} {C : Matrix μ μ ℂ}
  {A Pv : Finset Ω} {a : Ω → ℝ} {θs V : Ω → ℂ} {w ε Cθ : ℝ}

/-- The final kernel applied to a test. -/
def outV (D : SweepData (Stk Ω μ) n) (v : Stk Ω μ → ℂ) (i : Stk Ω μ) : ℂ := ∑ l ∈ D.S n, D.M n i l * v l

/-- **The block formula with its errors.** `fr`, `fm` are tests on the reserves and the measurement rows which are
live at the end, `u` the extension of the test. -/
theorem block_formula (h : SweepBlocks D N Nb C A Pv a θs V w ε Cθ) {b bB Bs : ℝ} (hK : OpNormLe (Kk a N) b)
    (hB : OpNormLe (Bk a Nb)ᵀ bB) (hwb : w * b < 1) (fr : Ω → ℂ) (fm : μ → ℂ)
    (hfr : ∀ x, (res x : Stk Ω μ) ∉ D.S n → fr x = 0) (hfm : ∀ m, (mea m : Stk Ω μ) ∉ D.S n → fm m = 0) :
    let u := D.ext (testV a fr fm)
    let g := Kk a N *ᵥ fr + Bk a Nb *ᵥ fm
    let R := 1 - (w : ℂ) • (Kk a N * Matrix.diagonal V)
    let s := R⁻¹ *ᵥ g
    let E := ε * (Real.sqrt (Fintype.card Ω) * Bs) + Cθ * vecNorm (D.Jtot *ᵥ u) +
      w * (Real.sqrt ((A \ Pv).card) * Bs)
    (∀ x, ‖(a x : ℂ) * ∑ l, D.M 0 (bit x) l * u l‖ ≤ Bs) →
    IsUnit R.det ∧
    vecNorm (fun x => if (res x : Stk Ω μ) ∈ D.S n then
      (a x : ℂ) * outV D (testV a fr fm) (res x) - s x - a x * (D.Jtot *ᵥ u) (res x) else 0) ≤
        (1 - w * b)⁻¹ * (b * E) ∧
    vecNorm (fun m => if (mea m : Stk Ω μ) ∈ D.S n then
      outV D (testV a fr fm) (mea m) - (((Bk a Nb)ᵀ *ᵥ fr) m + ((Bk a Nb)ᵀ *ᵥ fun x => w * V x * s x) m +
        (C *ᵥ fm) m) - (D.Jtot *ᵥ u) (mea m) else 0) ≤
        bB * (w * ((1 - w * b)⁻¹ * (b * E)) + E) := by
  intro u g R s E hBs
  have hBs0 : ∀ _x : Ω, 0 ≤ Bs := fun x => (norm_nonneg _).trans (hBs x)
  obtain ⟨hel1, hel2⟩ := D.elimination (testV a fr fm)
  -- the values of the extension
  have hpvn : ∀ i, (∀ x ∈ Pv, i ≠ bit x) → ∀ k < n, D.piv k ≠ some i := fun i hi k hk hp => by
    obtain ⟨x, hx, rfl⟩ := h.piv_bit k hk i hp
    exact hi x hx rfl
  have hur : ∀ x, u (res x) = a x * fr x := fun x => by
    by_cases hx : (res x : Stk Ω μ) ∈ D.S n
    · exact D.ext_eq_final _ hx
    · rw [hfr x hx, mul_zero]
      exact D.ext_zero _ hx (hpvn _ fun y _ => by simp)
  have hum : ∀ m, u (mea m) = fm m := fun m => by
    by_cases hx : (mea m : Stk Ω μ) ∈ D.S n
    · exact D.ext_eq_final _ hx
    · rw [hfm m hx]
      exact D.ext_zero _ hx (hpvn _ fun y _ => by simp)
  have hub0 : ∀ x, x ∉ Pv → u (bit x) = 0 := fun x hx =>
    D.ext_zero _ (h.bit_end x) (hpvn _ fun y hy he => hx (by rw [Sum.inl.inj he]; exact hy))
  set η : Ω → ℂ := fun x => u (bit x) / a x with hηd
  have hηa : ∀ x, u (bit x) = a x * η x := fun x => by
    by_cases hx : x ∈ Pv
    · have hac : (a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.a_pos x (h.pv_sub hx)).ne'
      simp only [hηd]; rw [mul_div_cancel₀ _ hac]
    · rw [hub0 x hx]; simp only [hηd, hub0 x hx, zero_div, mul_zero]
  -- sums over the live set at the start are full sums
  have hfull : ∀ i, ∑ l ∈ D.S 0, D.M 0 i l * u l = ∑ l, D.M 0 i l * u l := fun i =>
    Finset.sum_subset (Finset.subset_univ _) fun l _ hl => by rw [h.pad i l hl, zero_mul]
  have hbr : ∀ x, ∑ l, D.M 0 (bit x) l * u l = ∑ l, D.M 0 (res x) l * u l := fun x => by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.start]; rcases l with y | y | m <;> rfl
  have hsx : ∀ x, (a x : ℂ) * ∑ l, D.M 0 (bit x) l * u l = (Kk a N *ᵥ η) x + g x := fun x => by
    rw [h.start, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [g, Pi.add_apply, Matrix.mulVec, dotProduct, Kk, Bk, stackM, mul_add, Finset.mul_sum]
    rw [← add_assoc, ← add_assoc]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [hηa y]; ring
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [hur y]; ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [hum m]; ring
  have hmx : ∀ m, ∑ l, D.M 0 (mea m) l * u l = ((Bk a Nb)ᵀ *ᵥ η) m + ((Bk a Nb)ᵀ *ᵥ fr) m + (C *ᵥ fm) m := fun m => by
    rw [h.start, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.mulVec, dotProduct, Bk, stackM, Matrix.transpose_apply]
    rw [← add_assoc]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [hηa y]; ring
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [hur y]; ring
    · exact Finset.sum_congr rfl fun m _ => by rw [hum m]
  -- the error of the elimination
  set z : Ω → ℂ := fun x => η x - w * V x * ((Kk a N *ᵥ η) x + g x) with hz
  have hηz : ∀ x, η x = w * V x * ((Kk a N *ᵥ η) x + g x) + z x := fun x => by simp only [hz]; ring
  set z₁ : Ω → ℂ := fun x => if x ∈ Pv then (θs x / (a x : ℂ) ^ 2 - w * V x) * ((Kk a N *ᵥ η) x + g x) else 0
  set z₂ : Ω → ℂ := fun x => if x ∈ Pv then θs x / a x * (D.Jtot *ᵥ u) (bit x) else 0
  set z₃ : Ω → ℂ := fun x => if x ∈ A \ Pv then -(w * V x * ((Kk a N *ᵥ η) x + g x)) else 0
  have hzdec : z = z₁ + z₂ + z₃ := by
    funext x
    simp only [Pi.add_apply, z₁, z₂, z₃, Finset.mem_sdiff]
    by_cases hx : x ∈ Pv
    · have ha := (h.a_pos x (h.pv_sub hx)).ne'
      have hac : (a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
      obtain ⟨k, hk, hkp, hkθ⟩ := h.piv_ex x hx
      have h1 := hel2 k hk _ hkp
      rw [hkθ, hfull] at h1
      have h2 : η x = θs x / a x * (((Kk a N *ᵥ η) x + g x) / a x + (D.Jtot *ᵥ u) (bit x)) := by
        rw [← hsx x, mul_div_cancel_left₀ _ hac]
        change u (bit x) / a x = _
        rw [show u (bit x) = _ from h1]; ring
      simp only [hx, not_true_eq_false, and_false, ↓reduceIte, add_zero, hz]
      nth_rewrite 1 [h2]
      ring
    · have h0 : η x = 0 := by simp only [hηd, hub0 x hx, zero_div]
      by_cases hA : x ∈ A
      · simp only [hx, hA, not_false_eq_true, and_self, ↓reduceIte, zero_add, hz, h0, zero_sub]
      · have hs0 : (Kk a N *ᵥ η) x + g x = 0 := by
          rw [← hsx x, h.a_zero x hA, Complex.ofReal_zero, zero_mul]
        simp only [hx, hA, false_and, ↓reduceIte, add_zero, hz, h0, hs0, mul_zero, sub_zero]
  have hzE : vecNorm z ≤ E := by
    have hsB : ∀ x, ‖(Kk a N *ᵥ η) x + g x‖ ≤ Bs := fun x => by rw [← hsx x]; exact hBs x
    have hcard : ∀ (T : Finset Ω) (y : Ω → ℂ) (c : ℝ), 0 ≤ c → (∀ x ∈ T, ‖y x‖ ≤ c) → (∀ x ∉ T, y x = 0) →
        vecNorm y ≤ Real.sqrt T.card * c := fun T y c hc h1 h2 => by
      rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      unfold vecNormSq
      rw [← Finset.sum_subset (Finset.subset_univ T) fun x _ hx => by rw [h2 x hx, norm_zero, zero_pow two_ne_zero]]
      refine (Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _) (h1 x hx) 2).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hΩ : Nonempty Ω
    swap
    · rw [not_nonempty_iff] at hΩ
      have h1 : vecNorm z = 0 := by unfold vecNorm vecNormSq; simp
      rw [h1]
      have h2 : Fintype.card Ω = 0 := Fintype.card_eq_zero
      have h3 : (A \ Pv).card = 0 := by rw [Finset.card_eq_zero]; ext x; exact (hΩ.false x).elim
      simp only [E, h2, h3, Nat.cast_zero, Real.sqrt_zero, zero_mul, mul_zero, zero_add, add_zero]
      exact mul_nonneg h.Cθ0 (Traces.vecNorm_nonneg _)
    have hB0 := hBs0 hΩ.some
    rw [hzdec]
    refine (Traces.vecNorm_add_le _ _).trans (add_le_add ((Traces.vecNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · have h1 := hcard Finset.univ z₁ (ε * Bs) (mul_nonneg h.ε0 hB0) (fun x _ => by
        simp only [z₁]
        split_ifs with hx
        · rw [norm_mul]; exact mul_le_mul (h.θ_err x hx) (hsB x) (norm_nonneg _) h.ε0
        · rw [norm_zero]; exact mul_nonneg h.ε0 hB0) (fun x hx => (hx (Finset.mem_univ x)).elim)
      rw [Finset.card_univ] at h1
      exact h1.trans_eq (by ring)
    · have h1 : vecNorm z₂ ≤ Cθ * vecNorm (fun x : Ω => (D.Jtot *ᵥ u) (bit x)) := by
        refine vecNorm_le_mul h.Cθ0 fun x => ?_
        simp only [z₂]
        split_ifs with hx
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.θ_le x hx) (norm_nonneg _)
        · rw [norm_zero]; exact mul_nonneg h.Cθ0 (norm_nonneg _)
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) h.Cθ0)
      unfold vecNormSq
      rw [Fintype.sum_sum_type (f := fun i : Stk Ω μ => ‖(D.Jtot *ᵥ u) i‖ ^ 2)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have h1 := hcard (A \ Pv) z₃ (w * Bs) (mul_nonneg h.w0 hB0) (fun x hx => by
        simp only [z₃, hx, ↓reduceIte, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.w0]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ h.w0
        exact (mul_le_mul (h.V_le x) (hsB x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        (fun x hx => by simp only [z₃, hx, ↓reduceIte])
      exact h1.trans_eq (by ring)
  obtain ⟨hu, hcmp⟩ := solve_compare (Kk a N) V hK h.V_le h.w0 hwb g η z hηz
  have hinv0 : 0 ≤ (1 - w * b)⁻¹ := inv_nonneg.2 (sub_pos.2 hwb).le
  have hcmp' : vecNorm (fun x => (Kk a N *ᵥ η) x + g x - s x) ≤ (1 - w * b)⁻¹ * (b * E) :=
    hcmp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzE hK.1) hinv0)
  refine ⟨hu, ?_, ?_⟩
  · refine (vecNorm_mono fun x => ?_).trans hcmp'
    split_ifs with hx
    · refine le_of_eq (congrArg _ ?_)
      unfold outV
      rw [hel1 _ hx, hfull, ← hbr x, mul_add, hsx x]; ring
    · rw [norm_zero]; exact norm_nonneg _
  · set y : Ω → ℂ := fun x => w * V x * ((Kk a N *ᵥ η) x + g x - s x) + z x with hy
    have hyE : vecNorm y ≤ w * ((1 - w * b)⁻¹ * (b * E)) + E := by
      have h1 : y = (fun x => w * V x * ((Kk a N *ᵥ η) x + g x - s x)) + z := rfl
      rw [h1]
      refine (Traces.vecNorm_add_le _ _).trans (add_le_add ?_ hzE)
      refine (vecNorm_le_mul h.w0 (w := fun x => (Kk a N *ᵥ η) x + g x - s x) fun x => ?_).trans
        (mul_le_mul_of_nonneg_left hcmp' h.w0)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.w0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h.w0
      exact mul_le_of_le_one_left (norm_nonneg _) (h.V_le x)
    refine (vecNorm_mono fun m => ?_).trans ((hB.2 y).trans (mul_le_mul_of_nonneg_left hyE hB.1))
    split_ifs with hm
    · refine le_of_eq (congrArg _ ?_)
      unfold outV
      rw [hel1 _ hm, hfull, hmx m]
      have h2 : η = (fun x => w * V x * s x) + y := by
        funext x
        rw [Pi.add_apply, hηz x]; simp only [hy]; ring
      have h3 : ((Bk a Nb)ᵀ *ᵥ η) m = ((Bk a Nb)ᵀ *ᵥ fun x => w * V x * s x) m + ((Bk a Nb)ᵀ *ᵥ y) m := by
        conv_lhs => rw [h2]
        rw [Matrix.mulVec_add, Pi.add_apply]
      rw [h3]; ring
    · rw [norm_zero]; exact norm_nonneg _

end Blocks

end

end Anderson3D.AugSweep
