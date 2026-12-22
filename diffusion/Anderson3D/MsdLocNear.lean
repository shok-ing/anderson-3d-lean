import Anderson3D.MsdLocSweep

/-!
# Locality of the potential, with explicit constants

Moment proof, step 10, for abstract data.

* `LocK`: the bounds of a kernel `M`, a diagonal `b` and a vector `v`: contraction, decay of `M`, caps.
* `LocNum`: the numerical conditions on the constants.
* `LocK.weight`: the contraction survives the weight `exp (ν d)`.
* **`LocK.near`**: two kernels that agree on `U` up to `δ` have the same potential up to `locErr` in rows at distance at least `m` from the
  complement of `U`. The vectors of the two kernels may differ.
* **`tile_rows`**: the change of the potential of the torus during a tile is the change in its box, up to `locErr`.
* **`src_near`**: the source of a box changes by at most `locErr` while the kernel on the box changes little.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Constants of the locality: decay `D₀ exp (-α d)`, sum `Sg` of `exp (-(α / 4) d)`, near distance `r₀`, caps. -/
structure LocC where
  α : ℝ
  D₀ : ℝ
  Sg : ℝ
  r₀ : ℝ
  β : ℝ
  lo : ℝ
  up : ℝ
  η : ℝ
  ν : ℝ

/-- The bounds of a kernel with its diagonal. -/
structure LocK (c : LocC) (d : V → V → ℝ) (M : Matrix V V ℝ) (b v : V → ℝ) : Prop where
  con : Con (M * Matrix.diagonal b) v c.η
  nn : ∀ i j, 0 ≤ M i j
  decay : ∀ i j, M i j ≤ c.D₀ * Real.exp (-(c.α * d i j))
  b0 : ∀ i, 0 ≤ b i
  b1 : ∀ i, b i ≤ c.β
  v0 : ∀ i, c.lo ≤ v i
  v1 : ∀ i, v i ≤ c.up

/-- The numerical conditions, and the geometry of `d`. -/
structure LocNum (c : LocC) (d : V → V → ℝ) : Prop where
  α0 : 0 ≤ c.α
  D0 : 0 ≤ c.D₀
  lo0 : 0 < c.lo
  up0 : 0 ≤ c.up
  β0 : 0 ≤ c.β
  η0 : 0 < c.η
  ν0 : 0 ≤ c.ν
  να : c.ν ≤ c.α / 2
  near : Real.exp (c.ν * c.r₀) ≤ 1 + c.η / 4
  far : c.D₀ * c.Sg * Real.exp (-(c.α / 4 * c.r₀)) * c.β * c.up ≤ c.η / 4 * c.lo
  dn : ∀ i j, 0 ≤ d i j
  ds : ∀ i, d i i = 0
  dt : ∀ i j k, d i k ≤ d i j + d j k
  sum : ∀ i, ∑ j, Real.exp (-(c.α / 4 * d i j)) ≤ c.Sg

/-- Rows of the weighted resolvent. -/
def LocC.Lc (c : LocC) : ℝ := (c.η / 2)⁻¹ * (c.up / c.lo)

/-- The error of the locality. -/
def LocC.err (c : LocC) (m δ : ℝ) : ℝ :=
  (Real.exp (-(c.ν * m)) * (c.Lc * (2 * (c.D₀ * c.Sg))) + c.Lc * δ) * (1 + c.β * (c.Lc * (c.D₀ * c.Sg)))

variable {c : LocC} {d : V → V → ℝ}

lemma LocNum.Sg0 [Nonempty V] (N : LocNum c d) : 0 ≤ c.Sg :=
  (sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (N.sum (Classical.arbitrary V))

lemma LocNum.Lc0 (N : LocNum c d) : 0 ≤ c.Lc := by
  have := N.η0; have := N.up0; have := N.lo0
  unfold LocC.Lc; positivity

lemma LocNum.err0 [Nonempty V] (N : LocNum c d) {m δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ c.err m δ := by
  have h1 := N.Lc0; have h2 := N.D0; have h3 := N.Sg0; have h4 := N.β0
  unfold LocC.err; positivity

namespace LocK

variable {M M₁ M₂ : Matrix V V ℝ} {b b₁ b₂ v v₁ v₂ : V → ℝ}

/-- A box keeps the bounds. -/
lemma box (h : LocK c d M b v) (B : Finset V) : LocK c d (boxK B M) b v :=
  ⟨h.con.box h.nn h.b0 B, boxK_nn h.nn, fun i j => (boxK_le h.nn i j).trans (h.decay i j), h.b0, h.b1, h.v0, h.v1⟩

lemma entry (N : LocNum c d) (h : LocK c d M b v) (i j : V) :
    M i j * Real.exp (c.ν * d i j) ≤ c.D₀ * Real.exp (-(c.α / 2 * d i j)) := by
  refine (mul_le_mul_of_nonneg_right (h.decay i j) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) N.D0
  have := mul_le_mul_of_nonneg_right N.να (N.dn i j)
  linarith

/-- The weighted rows. -/
lemma row (N : LocNum c d) (h : LocK c d M b v) (i : V) : ∑ j, M i j * Real.exp (c.ν * d i j) ≤ c.D₀ * c.Sg := by
  refine (sum_le_sum fun j _ => h.entry N i j).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => Real.exp_le_exp.2 ?_).trans (N.sum i)) N.D0
  have := mul_nonneg N.α0 (N.dn i j)
  linarith

/-- **The weighted kernel is a contraction.** -/
theorem weight (N : LocNum c d) (h : LocK c d M b v) : Con (expK c.ν d M * Matrix.diagonal b) v (c.η / 2) := by
  rw [← expK_mul_diag]
  have hη := N.η0
  refine h.con.exp_weight (r₀ := c.r₀) (ε := c.η / 4) (τ := c.η / 4) N.ν0 (by linarith) N.near (fun i => ?_) (by linarith)
  have hup := N.up0
  have hβ := N.β0
  have hD := N.D0
  calc ∑ j, (if d i j ≤ c.r₀ then 0 else (M * Matrix.diagonal b) i j * Real.exp (c.ν * d i j) * v j)
      ≤ ∑ j, c.D₀ * Real.exp (-(c.α / 4 * c.r₀)) * c.β * c.up * Real.exp (-(c.α / 4 * d i j)) := sum_le_sum fun j _ => by
        split_ifs with hij
        · positivity
        · rw [Matrix.mul_diagonal]
          have h1 := h.entry N i j
          have h2 : Real.exp (-(c.α / 2 * d i j)) ≤ Real.exp (-(c.α / 4 * c.r₀)) * Real.exp (-(c.α / 4 * d i j)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left (not_le.1 hij).le N.α0
            linarith
          have h3 : 0 ≤ M i j * Real.exp (c.ν * d i j) := mul_nonneg (h.nn i j) (Real.exp_pos _).le
          have hv0 : 0 ≤ v j := N.lo0.le.trans (h.v0 j)
          calc M i j * b j * Real.exp (c.ν * d i j) * v j = M i j * Real.exp (c.ν * d i j) * (b j * v j) := by ring
            _ ≤ c.D₀ * (Real.exp (-(c.α / 4 * c.r₀)) * Real.exp (-(c.α / 4 * d i j))) * (c.β * c.up) :=
                mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 hD)) (mul_le_mul (h.b1 j) (h.v1 j) hv0 hβ)
                  (mul_nonneg (h.b0 j) hv0) (by positivity)
            _ = _ := by ring
    _ = c.D₀ * Real.exp (-(c.α / 4 * c.r₀)) * c.β * c.up * ∑ j, Real.exp (-(c.α / 4 * d i j)) := (mul_sum _ _ _).symm
    _ ≤ c.D₀ * Real.exp (-(c.α / 4 * c.r₀)) * c.β * c.up * c.Sg := mul_le_mul_of_nonneg_left (N.sum i) (by positivity)
    _ = c.D₀ * c.Sg * Real.exp (-(c.α / 4 * c.r₀)) * c.β * c.up := by ring
    _ ≤ c.η / 4 * c.lo := N.far
    _ ≤ c.η / 4 * v i := mul_le_mul_of_nonneg_left (h.v0 i) (by linarith)

/-- Rows of the potential. -/
lemma pot_row (N : LocNum c d) (h : LocK c d M b v) (i : V) : ∑ j, pot M b i j ≤ c.Lc * (c.D₀ * c.Sg) := by
  have hη := N.η0
  have h1 : ∑ j, res (M * Matrix.diagonal b) i j ≤ c.Lc := by
    refine (h.con.res_row N.lo0 h.v0 h.v1 i).trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg N.up0 N.lo0.le))
    exact inv_anti₀ (by linarith) (by linarith)
  have h2 : ∀ k, ∑ j, M k j ≤ c.D₀ * c.Sg := fun k => (sum_le_sum fun j _ =>
    le_mul_of_one_le_right (h.nn k j) (Real.one_le_exp (mul_nonneg N.ν0 (N.dn k j)))).trans (h.row N k)
  have h3 : 0 ≤ c.D₀ * c.Sg := (sum_nonneg fun j _ => h.nn i j).trans (h2 i)
  unfold pot
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  calc ∑ k, ∑ j, res (M * Matrix.diagonal b) i k * M k j = ∑ k, res (M * Matrix.diagonal b) i k * ∑ j, M k j :=
        sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    _ ≤ ∑ k, res (M * Matrix.diagonal b) i k * (c.D₀ * c.Sg) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h2 k) (h.con.res_nn i k)
    _ = (∑ k, res (M * Matrix.diagonal b) i k) * (c.D₀ * c.Sg) := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h3

/-- **Locality.** -/
theorem near (N : LocNum c d) (h₁ : LocK c d M₁ b₁ v₁) (h₂ : LocK c d M₂ b₂ v₂) {U : Finset V} {m δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ i ∈ U, ∑ j ∈ U, |M₁ i j - M₂ i j| ≤ δ) (hUb : ∀ i ∈ U, b₁ i = b₂ i) {a : V} (ha : ∀ k ∉ U, m ≤ d a k) :
    ∑ j, |pot M₁ b₁ a j - pot M₂ b₂ a j| ≤ c.err m δ := by
  have hη := N.η0
  have w := h₁.weight N
  have h1 : Con (M₁ * Matrix.diagonal b₁) v₁ (c.η / 2) := ⟨h₁.con.nn, h₁.con.v0, by linarith, fun i =>
    (h₁.con.le i).trans (mul_le_mul_of_nonneg_right (by linarith) (h₁.con.v0 i).le)⟩
  refine pot_local (ν := c.ν) (L := c.Lc) (R := 2 * (c.D₀ * c.Sg)) (β := c.β) (P := c.Lc * (c.D₀ * c.Sg)) h1 w h₂.con N.ν0 N.dt N.ds N.dn
    h₁.nn h₂.nn h₁.b0 h₂.b0 h₁.b1 h₂.b1 hU hUb hδ (fun i => w.res_row N.lo0 h₁.v0 h₁.v1 i) (fun i => ?_) (h₂.pot_row N) ha
  simp only [add_mul]
  rw [sum_add_distrib, two_mul]
  exact add_le_add (h₁.row N i) (h₂.row N i)

end LocK

/-- **One tile: rows of the torus against rows of the box.** `B` is the box, `Cr` its core, `U` the sites where the tile changes nothing. -/
theorem tile_rows {w : V → V → ℝ} {W : ℝ} (hw0 : ∀ i j, 0 ≤ w i j) (hwW : ∀ i j, w i j ≤ W) (N : LocNum c d)
    {M M' : Matrix V V ℝ} {b b' v v' : V → ℝ} (h : LocK c d M b v) (h' : LocK c d M' b' v') (B Cr U : Finset V) {m δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ a ∈ Cr, ∀ k ∉ B, m ≤ d a k) (hfar : ∀ a ∉ Cr, ∀ k ∉ U, m ≤ d a k) (hU : ∀ i ∈ U, ∑ j ∈ U, |M' i j - M i j| ≤ δ)
    (hUb : ∀ i ∈ U, b' i = b i) :
    wsum w (pot M' b') ≤ wsum w (pot M b) + (wsum w (pot (boxK B M') b') - wsum w (pot (boxK B M) b)) +
      Fintype.card V * (W * (2 * c.err m δ)) := by
  have hin : ∀ X : Matrix V V ℝ, ∀ i ∈ B, ∑ j ∈ B, |X i j - boxK B X i j| ≤ δ := fun X i hi => by
    refine (le_of_eq (sum_eq_zero fun j hj => ?_)).trans hδ
    unfold boxK
    rw [ite_eq_left ⟨hi, hj⟩, sub_self, abs_zero]
  refine rows_split hw0 hwW Cr (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
  · exact h.near N (h.box B) hδ (hin M) (fun _ _ => rfl) (hB a ha)
  · exact h'.near N (h'.box B) hδ (hin M') (fun _ _ => rfl) (hB a ha)
  · exact h'.near N h hδ hU hUb (hfar a ha)
  · refine (h'.box B).near N (h.box B) hδ (fun i hi => (sum_le_sum fun j _ => ?_).trans (hU i hi)) hUb (hfar a ha)
    unfold boxK
    split_ifs
    · exact le_rfl
    · rw [sub_zero, abs_zero]; exact abs_nonneg _

/-- Only the diagonal in the box matters for the potential of the box. -/
lemma pot_box_congr {B : Finset V} {M : Matrix V V ℝ} {b b' : V → ℝ} (h : ∀ i ∈ B, b i = b' i) :
    pot (boxK B M) b = pot (boxK B M) b' := by
  have e : boxK B M * Matrix.diagonal b = boxK B M * Matrix.diagonal b' := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    by_cases hj : j ∈ B
    · rw [h j hj]
    · have : boxK B M i j = 0 := by unfold boxK; exact ite_eq_right fun q => hj q.2
      rw [this, zero_mul, zero_mul]
  unfold pot
  rw [e]

/-- **The source of a box, now and at the start of the colour.** `δ` bounds the rows of the change of the kernel on the box. -/
theorem src_near {ρ : V → V → ℝ} {Q : CutSys V E} {R₀ W : ℝ} (hW : 0 ≤ W) (hρ0 : ∀ i j, 0 ≤ ρ i j) (hρW : ∀ i j, ρ i j ≤ W)
    (hQ0 : ∀ i j, 0 ≤ Q.tot i j) (hQW : ∀ i j, Q.tot i j ≤ W) (N : LocNum c d) {M M' : Matrix V V ℝ} {b b' v v' : V → ℝ}
    (h : LocK c d M b v) (h' : LocK c d M' b' v') {B : Finset V} (m : ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ i ∈ B, ∑ j ∈ B, |M' i j - M i j| ≤ δ) (hb : ∀ i ∈ B, b' i = b i) (he : c.err m δ ≤ ε) (hδε : δ ≤ ε) :
    srcB ρ Q R₀ B M' b' ≤ srcB ρ Q R₀ B M b + 2 * (Fintype.card V * (W * ε)) := by
  have hrow : ∀ i, ∑ j, |boxK B M' i j - boxK B M i j| ≤ δ := fun i => by
    by_cases hi : i ∈ B
    · refine le_trans (le_of_eq ?_) (hM i hi)
      rw [← sum_subset (subset_univ B)]
      · exact sum_congr rfl fun j hj => by unfold boxK; rw [ite_eq_left ⟨hi, hj⟩, ite_eq_left ⟨hi, hj⟩]
      · intro j _ hj
        unfold boxK
        rw [ite_eq_right fun q => hj q.2, ite_eq_right fun q => hj q.2, sub_zero, abs_zero]
    · refine (le_of_eq (sum_eq_zero fun j _ => ?_)).trans hδ
      unfold boxK
      rw [ite_eq_right fun q => hi q.1, ite_eq_right fun q => hi q.1, sub_zero, abs_zero]
  refine box_src_local hW hρ0 hρW hQ0 hQW (fun i => ?_) fun i => (hrow i).trans hδε
  have e := pot_box_congr (M := M) hb
  rw [← e]
  have h2 : LocK c d (boxK B M) b' v := by
    refine ⟨?_, boxK_nn h.nn, (h.box B).decay, h'.b0, h'.b1, h.v0, h.v1⟩
    have e2 : boxK B M * Matrix.diagonal b' = boxK B M * Matrix.diagonal b := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
      by_cases hj : j ∈ B
      · rw [hb j hj]
      · have : boxK B M i j = 0 := by unfold boxK; exact ite_eq_right fun q => hj q.2
        rw [this, zero_mul, zero_mul]
    rw [e2]
    exact (h.box B).con
  exact ((h'.box B).near N h2 (U := univ) (m := m) hδ (fun i _ => hrow i) (fun _ _ => rfl)
    fun k hk => absurd (mem_univ k) hk).trans he

end

end Anderson3D.Msd
