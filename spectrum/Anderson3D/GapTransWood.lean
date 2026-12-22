import Anderson3D.GapTransNum

/-!
# Transfer stored → exact, 2: one comparison with the cumulative edit

* `wood_mul`, `wood_comp`: successive Woodbury updates are ONE update of the entering inverse by the
  cumulative edit, as soon as the cumulative divisors are invertible.
* `wood_near`: entering rows close, edits close, cumulative divisor invertible on ONE side: then it is
  invertible on the other side and the current rows are close.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Divisor of the entering inverse `G` for the edit `V` on `S`. -/
def dvs (G : Matrix (Torus3D L) (Torus3D L) ℂ) (S : Finset (Torus3D L)) (V : Torus3D L → ℂ) :
    Matrix {z // z ∈ S} {z // z ∈ S} ℂ :=
  1 + (G.submatrix Subtype.val Subtype.val) * Matrix.diagonal fun z => V z.1

/-- Inclusion of `S`. -/
def incl (S : Finset (Torus3D L)) : Matrix (Torus3D L) {z // z ∈ S} ℂ :=
  fun i a => if i = a.1 then 1 else 0

lemma mul_incl (A : Matrix (Torus3D L) (Torus3D L) ℂ) (S : Finset (Torus3D L)) (i : Torus3D L)
    (a : {z // z ∈ S}) : (A * incl S) i a = A i a.1 := by
  simp [Matrix.mul_apply, incl]

lemma inclT_mul {κ : Type*} (A : Matrix (Torus3D L) κ ℂ) (S : Finset (Torus3D L)) (a : {z // z ∈ S})
    (j : κ) : ((incl S)ᵀ * A) a j = A a.1 j := by
  simp [Matrix.mul_apply, incl]

omit [NeZero L] in
lemma diag_eq_incl (S : Finset (Torus3D L)) (V : Torus3D L → ℂ) (hV : ∀ z, z ∉ S → V z = 0) :
    Matrix.diagonal V = incl S * (Matrix.diagonal fun z : {z // z ∈ S} => V z.1) * (incl S)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · by_cases hij : i = j
      · subst hij; simp [incl]
      · simp [incl, hij, Ne.symm hij]
    · intro b _ hb
      have : i ≠ b.1 := fun h => hb (Subtype.ext h.symm)
      simp [incl, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · by_cases hij : i = j
      · subst hij; simp [hV i hi]
      · simp [hij]
    · intro b _
      have : i ≠ b.1 := fun h => hi (h ▸ b.2)
      simp [incl, this]

lemma wood_eq (G : Matrix (Torus3D L) (Torus3D L) ℂ) (S : Finset (Torus3D L)) (V : Torus3D L → ℂ) :
    woodburyUpdateRes G S V = G - (G * incl S) *
      ((Matrix.diagonal fun z : {z // z ∈ S} => V z.1) * (dvs G S V)⁻¹) * ((incl S)ᵀ * G) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply (M := G * incl S), mul_incl, inclT_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

lemma dvs_eq (G : Matrix (Torus3D L) (Torus3D L) ℂ) (S : Finset (Torus3D L)) (V : Torus3D L → ℂ) :
    dvs G S V = 1 + ((incl S)ᵀ * (G * incl S)) * Matrix.diagonal fun z => V z.1 := by
  unfold dvs
  congr 2
  ext a b
  rw [inclT_mul, mul_incl]; rfl

lemma dvs_unit_iff (G : Matrix (Torus3D L) (Torus3D L) ℂ) (S : Finset (Torus3D L)) (V : Torus3D L → ℂ)
    (hV : ∀ z, z ∉ S → V z = 0) :
    IsUnit (dvs G S V).det ↔ IsUnit (1 + G * Matrix.diagonal V).det := by
  have h : (1 + G * Matrix.diagonal V).det = (dvs G S V).det := by
    rw [diag_eq_incl S V hV, ← Matrix.mul_assoc, Matrix.det_one_add_mul_comm, dvs_eq]
    congr 2; simp only [Matrix.mul_assoc]
  rw [h]

lemma wood_mul (G : Matrix (Torus3D L) (Torus3D L) ℂ) (S : Finset (Torus3D L)) (V : Torus3D L → ℂ)
    (hV : ∀ z, z ∉ S → V z = 0) (hu : IsUnit (dvs G S V).det) :
    (1 + G * Matrix.diagonal V) * woodburyUpdateRes G S V = G := by
  have hM := Matrix.mul_nonsing_inv _ hu
  rw [wood_eq, diag_eq_incl S V hV]
  set D := Matrix.diagonal fun z : {z // z ∈ S} => V z.1
  set M := (dvs G S V)⁻¹
  rw [dvs_eq] at hM
  set I := incl S
  have h1 : (1 + G * (I * D * Iᵀ)) * (G - G * I * (D * M) * (Iᵀ * G)) =
      G + G * I * D * (1 - (1 + (Iᵀ * (G * I)) * D) * M) * (Iᵀ * G) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  rw [h1, hM, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- **Two successive updates are one cumulative update.** -/
theorem wood_comp (G : Matrix (Torus3D L) (Torus3D L) ℂ) (S Z : Finset (Torus3D L)) (V W : Torus3D L → ℂ)
    (hV : ∀ z, z ∉ S → V z = 0) (hW : ∀ z, z ∉ Z → W z = 0) (hu : IsUnit (dvs G S V).det)
    (hu' : IsUnit (dvs G (S ∪ Z) fun z => V z + W z).det) :
    woodburyUpdateRes (woodburyUpdateRes G S V) Z W = woodburyUpdateRes G (S ∪ Z) fun z => V z + W z := by
  have hVW : ∀ z, z ∉ S ∪ Z → V z + W z = 0 := fun z hz => by
    rw [Finset.notMem_union] at hz; rw [hV z hz.1, hW z hz.2, add_zero]
  set G1 := woodburyUpdateRes G S V with hG1
  have e1 : (1 + G * Matrix.diagonal V) * G1 = G := wood_mul G S V hV hu
  have hF : IsUnit (1 + G * Matrix.diagonal V).det := (dvs_unit_iff G S V hV).1 hu
  have hF' := (dvs_unit_iff G (S ∪ Z) _ hVW).1 hu'
  have hfac : (1 + G * Matrix.diagonal fun z => V z + W z) =
      (1 + G * Matrix.diagonal V) * (1 + G1 * Matrix.diagonal W) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, e1, add_assoc, ← Matrix.mul_add, Matrix.diagonal_add]
  have hs : IsUnit (dvs G1 Z W).det := by
    rw [dvs_unit_iff G1 Z W hW]
    rw [hfac, Matrix.det_mul] at hF'
    exact isUnit_of_mul_isUnit_right hF'
  have e2 := wood_mul G1 Z W hW hs
  have e3 := wood_mul G (S ∪ Z) _ hVW hu'
  have e4 : (1 + G * Matrix.diagonal fun z => V z + W z) * woodburyUpdateRes G1 Z W = G := by
    rw [hfac, Matrix.mul_assoc, e2, e1]
  have e5 := congrArg (fun A => (1 + G * Matrix.diagonal fun z => V z + W z)⁻¹ * A) (e4.trans e3.symm)
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF', Matrix.one_mul, Matrix.one_mul] at e5

/-- Restriction of a row to `act`. -/
def mask (act : Finset (Torus3D L)) (x : Torus3D L → ℂ) : Torus3D L → ℂ :=
  fun j => if j ∈ act then x j else 0

omit [NeZero L] in
lemma mask_mem {act : Finset (Torus3D L)} {x : Torus3D L → ℂ} {j : Torus3D L} (h : j ∈ act) :
    mask act x j = x j := ite_eq_left h

/-- Exponent of the rows after a cumulative edit. -/
def rowExp (n0 n1 c k : ℕ) : ℕ := 2 * n0 + 2 * n1 + (2 * k + (3 * c + (n0 + n1 + 1) + 1)) + 6

section Near
variable {X δ : ℝ} {n0 n1 c k : ℕ} {act S R : Finset (Torus3D L)}
  {G Gh : Matrix (Torus3D L) (Torus3D L) ℂ} {V Vh : Torus3D L → ℂ}

lemma dvs_near (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hSR : S ⊆ R) (hSA : S ⊆ act)
    (hG : ∀ i ∈ R, RowNr X δ n0 (mask act (G i)) (mask act (Gh i)))
    (hV : ∀ a ∈ S, Nr X δ n1 (V a) (Vh a)) (a b : {z // z ∈ S}) :
    ‖dvs G S V a b - dvs Gh S Vh a b‖ ≤ X ^ (n0 + n1 + 1) * δ := by
  have h1 : Nr X δ n0 (G a.1 b.1) (Gh a.1 b.1) := by
    have := (hG a.1 (hSR a.2)).entry b.1
    rwa [mask_mem (hSA b.2), mask_mem (hSA b.2)] at this
  have h2 := (h1.mul hX hδ (hV b.1 b.2)).2.2
  unfold dvs
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.submatrix_apply, add_sub_add_left_eq_sub]
  exact h2

/-- **Cumulative comparison.** -/
theorem wood_near (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hSR : S ⊆ R) (hSA : S ⊆ act)
    (hc : (S.card : ℝ) ≤ X ^ c)
    (hG : ∀ i ∈ R, RowNr X δ n0 (mask act (G i)) (mask act (Gh i)))
    (hV : ∀ a ∈ S, Nr X δ n1 (V a) (Vh a))
    (hu : IsUnit (dvs G S V).det) (hK : Traces.OpNormLe (dvs G S V)⁻¹ (X ^ k))
    (hs : 2 * (X ^ k * (X ^ c * (X ^ (n0 + n1 + 1) * δ))) ≤ 1) :
    IsUnit (dvs Gh S Vh).det ∧ Traces.OpNormLe (dvs Gh S Vh)⁻¹ (2 * X ^ k) ∧
      ∀ i ∈ R, RowNr X δ (rowExp n0 n1 c k) (mask act (woodburyUpdateRes G S V i))
        (mask act (woodburyUpdateRes Gh S Vh i)) := by
  have hcard : (Fintype.card {z // z ∈ S} : ℝ) ≤ X ^ c := by rw [Fintype.card_coe]; exact hc
  obtain ⟨hu', hK', hinv⟩ := inv_near hX hδ hcard hu hK (dvs_near hX hδ hSR hSA hG hV) hs
  refine ⟨hu', hK', fun i hi => ?_⟩
  set p := 2 * k + (c + (n0 + n1 + 1) + 1) with hp
  have hM : ∀ a b, Nr X δ p ((dvs G S V)⁻¹ a b) ((dvs Gh S Vh)⁻¹ a b) := fun a b => by
    refine ⟨(SweepReset.entry_norm_le_opNorm hK a b).trans (pow_le_pow_X hX (by omega)),
      ((SweepReset.entry_norm_le_opNorm hK' a b).trans (two_mul_pow_le hX k)).trans (pow_le_pow_X hX (by omega)),
      (hinv a b).trans ?_⟩
    have e := mul_le_mul_of_nonneg_right (two_mul_pow_le hX (2 * k + (c + (n0 + n1 + 1)))) hδ
    calc X ^ k * (X ^ c * (X ^ (n0 + n1 + 1) * δ)) * (2 * X ^ k)
        = 2 * X ^ (2 * k + (c + (n0 + n1 + 1))) * δ := by
          rw [pow_add X (2 * k), pow_add X c, two_mul k, pow_add X k k]; ring
      _ ≤ _ := e
  have hrow : ∀ G' : Matrix (Torus3D L) (Torus3D L) ℂ, ∀ V' : Torus3D L → ℂ,
      mask act (woodburyUpdateRes G' S V' i) = mask act (G' i) -
        ∑ a : {z // z ∈ S}, ∑ b : {z // z ∈ S},
          fun j => mask act (G' b.1) j * (G' i a.1 * (V' a.1 * (dvs G' S V')⁻¹ a b)) := by
    intro G' V'
    funext j
    simp only [Pi.sub_apply, Finset.sum_apply]
    unfold mask
    by_cases hj : j ∈ act
    · simp only [hj, ↓reduceIte]
      change G' i j - ∑ a : {z // z ∈ S}, ∑ b : {z // z ∈ S}, G' i a.1 *
        ((Matrix.diagonal fun z : {z // z ∈ S} => V' z.1) * (dvs G' S V')⁻¹) a b * G' b.1 j = _
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.diagonal_mul]
      ring
    · simp [hj]
  rw [hrow G V, hrow Gh Vh]
  have hterm : ∀ a b : {z // z ∈ S}, RowNr X δ (n0 + (n0 + (n1 + p + 1) + 1) + 1)
      (fun j => mask act (G b.1) j * (G i a.1 * (V a.1 * (dvs G S V)⁻¹ a b)))
      (fun j => mask act (Gh b.1) j * (Gh i a.1 * (Vh a.1 * (dvs Gh S Vh)⁻¹ a b))) := by
    intro a b
    have h1 : Nr X δ n0 (G i a.1) (Gh i a.1) := by
      have := (hG i hi).entry a.1
      rwa [mask_mem (hSA a.2), mask_mem (hSA a.2)] at this
    have h2 := h1.mul hX hδ ((hV a.1 a.2).mul hX hδ (hM a b))
    exact (hG b.1 (hSR b.2)).mulw hX hδ (fun _ => h2.1) (fun _ _ => h2.2.1) (fun _ _ => h2.2.2)
  have hsum : RowNr X δ (c + (c + (n0 + (n0 + (n1 + p + 1) + 1) + 1)))
      (∑ a : {z // z ∈ S}, ∑ b : {z // z ∈ S},
        fun j => mask act (G b.1) j * (G i a.1 * (V a.1 * (dvs G S V)⁻¹ a b)))
      (∑ a : {z // z ∈ S}, ∑ b : {z // z ∈ S},
        fun j => mask act (Gh b.1) j * (Gh i a.1 * (Vh a.1 * (dvs Gh S Vh)⁻¹ a b))) := by
    have hcu : ((Finset.univ : Finset {z // z ∈ S}).card : ℝ) ≤ X ^ c := by rw [Finset.card_univ]; exact hcard
    exact RowNr.sum _ hX hδ hcu fun a _ => RowNr.sum _ hX hδ hcu fun b _ => hterm a b
  refine (((hG i hi).mono hX hδ (m := c + (c + (n0 + (n0 + (n1 + p + 1) + 1) + 1))) (by omega)).sub hX hδ hsum).mono
    hX hδ ?_
  unfold rowExp; omega

end Near

end

end Anderson3D.GapTrans
