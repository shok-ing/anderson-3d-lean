import Mathlib.Topology.Order.Compact
import Anderson3D.AugSweepStmt

/-!
# The least majorant of the errors of one stage is measurable

No run occurs here. The records depend measurably on a parameter (the energy).

* `semiN L M` : the least `c` with `Diffu.SemiLe L M c` (`semiLe_iff`), a continuous function of the entries of `M`.
* `MatMeas.inv` : the entries of the inverse of a measurable matrix are measurable, singular values included.
* `StageErrV` : `StageErr` with the diagonal `V` of the square case as an argument (`stageErr_iff`).
* `RecMeas` : the active set and all entries of a record are measurable.
* **`exists_least_majorant`** : for measurable records and a finite family of measurable diagonals, there is a measurable
  `X₀` which is a majorant of the errors, and at most every majorant that belongs to some member of the family.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Set Filter Topology
open AndersonTools

noncomputable section

/-! ### The seminorm -/

section Semi

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The unit polydisc. -/
def polyDisc (β : Type*) : Set (β → ℂ) := {f | ∀ j, ‖f j‖ ≤ 1}

omit [Fintype β] in
lemma polyDisc_compact : IsCompact (polyDisc β) := by
  have h : polyDisc β = Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1 := by
    ext f; simp [polyDisc]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_closedBall _ _

omit [Fintype β] in
lemma polyDisc_nonempty : (polyDisc β).Nonempty := ⟨0, fun j => by simp⟩

/-- The normalized `ℓ²` norm of `M f`. -/
def semiV (L : ℕ) (M : α → β → ℂ) (f : β → ℂ) : ℝ :=
  Real.sqrt (((L : ℝ) ^ 3)⁻¹ * ∑ i, ‖∑ j, M i j * f j‖ ^ 2)

lemma continuous_semiV (L : ℕ) : Continuous fun p : (α → β → ℂ) × (β → ℂ) => semiV L p.1 p.2 := by
  unfold semiV; fun_prop

/-- The least constant of `SemiLe`. -/
def semiN (L : ℕ) (M : α → β → ℂ) : ℝ := sSup (semiV L M '' polyDisc β)

lemma continuous_semiN (L : ℕ) : Continuous (semiN L : (α → β → ℂ) → ℝ) :=
  polyDisc_compact.continuous_sSup (f := fun M f => semiV L M f) (continuous_semiV L)

lemma semiLe_iff (L : ℕ) (M : Matrix α β ℂ) (c : ℝ) : Diffu.SemiLe L M c ↔ semiN L M ≤ c := by
  constructor
  · rintro ⟨h0, h⟩
    refine csSup_le (polyDisc_nonempty.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    exact Real.sqrt_le_iff.2 ⟨h0, h f hf⟩
  · intro h
    have hb : BddAbove (semiV L M '' polyDisc β) :=
      (polyDisc_compact.image ((continuous_semiV L).comp (Continuous.prodMk_right M))).bddAbove
    have h1 : ∀ f ∈ polyDisc β, semiV L M f ≤ c := fun f hf => (le_csSup hb (mem_image_of_mem _ hf)).trans h
    refine ⟨(Real.sqrt_nonneg _).trans (h1 _ polyDisc_nonempty.some_mem), fun f hf => ?_⟩
    exact (Real.sqrt_le_iff.1 (h1 f hf)).2

end Semi

/-! ### Measurable matrices -/

section Mat

variable {Ω : Type*} [MeasurableSpace Ω] {α β γ : Type*} {𝕜 : Type*} [MeasurableSpace 𝕜]

/-- All entries are measurable. -/
def MatMeas (M : Ω → Matrix α β 𝕜) : Prop := ∀ i j, Measurable fun E => M E i j

lemma MatMeas.transpose {M : Ω → Matrix α β 𝕜} (h : MatMeas M) : MatMeas fun E => (M E)ᵀ := fun i j => h j i

variable [Field 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableSub₂ 𝕜] [MeasurableInv 𝕜]

omit [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableInv 𝕜] in
lemma MatMeas.sub {M N : Ω → Matrix α β 𝕜} (h : MatMeas M) (h' : MatMeas N) : MatMeas fun E => M E - N E :=
  fun i j => (h i j).sub (h' i j)

omit [MeasurableMul₂ 𝕜] [MeasurableSub₂ 𝕜] [MeasurableInv 𝕜] in
lemma MatMeas.add {M N : Ω → Matrix α β 𝕜} (h : MatMeas M) (h' : MatMeas N) : MatMeas fun E => M E + N E :=
  fun i j => (h i j).add (h' i j)

omit [MeasurableAdd₂ 𝕜] [MeasurableSub₂ 𝕜] [MeasurableInv 𝕜] in
lemma MatMeas.smul {M : Ω → Matrix α β 𝕜} (h : MatMeas M) (c : 𝕜) : MatMeas fun E => c • M E :=
  fun i j => (h i j).const_mul c

omit [MeasurableSub₂ 𝕜] [MeasurableInv 𝕜] in
lemma MatMeas.mul [Fintype β] {M : Ω → Matrix α β 𝕜} {N : Ω → Matrix β γ 𝕜} (h : MatMeas M) (h' : MatMeas N) :
    MatMeas fun E => M E * N E := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun x _ => (h i x).mul (h' x j)

omit [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableSub₂ 𝕜] [MeasurableInv 𝕜] in
lemma MatMeas.one [DecidableEq α] : MatMeas fun _ : Ω => (1 : Matrix α α 𝕜) := fun _ _ => measurable_const

omit [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableSub₂ 𝕜] [MeasurableInv 𝕜] in
lemma MatMeas.diagonal [DecidableEq α] {d : Ω → α → 𝕜} (h : ∀ i, Measurable fun E => d E i) :
    MatMeas fun E => Matrix.diagonal (d E) := fun i j => by
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq] using h i
  · simpa only [Matrix.diagonal_apply_ne _ hij] using measurable_const

omit [MeasurableSub₂ 𝕜] [MeasurableInv 𝕜] in
lemma measurable_det [Fintype α] [DecidableEq α] {M : Ω → Matrix α α 𝕜} (h : MatMeas M) :
    Measurable fun E => (M E).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun s _ => (Finset.measurable_prod _ fun i _ => h (s i) i).const_mul _

omit [MeasurableSub₂ 𝕜] in
/-- **The inverse**, zero at singular matrices, has measurable entries. -/
lemma MatMeas.inv [Fintype α] [DecidableEq α] {M : Ω → Matrix α α 𝕜} (h : MatMeas M) :
    MatMeas fun E => (M E)⁻¹ := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine (measurable_det h).inv.mul (measurable_det fun x y => ?_)
  by_cases hx : x = j
  · subst hx; simpa only [Matrix.updateRow_self] using measurable_const
  · simpa only [Matrix.updateRow_ne hx] using h x y

end Mat

/-! ### Records -/

/-- `StageErr` with the diagonal of the square case as an argument. -/
structure StageErrV {L : ℕ} [NeZero L] {k : ℕ} (q t : ℝ) (r r' : Diffu.StageRec L) (sh : Fin k → Diffu.Shape)
    (V : Torus3D L → ℂ) (X : ℝ) : Prop where
  F : Diffu.SemiLe L (Diffu.toC (r'.F (q * t) - Diffu.sweepT q (r.F t) * r.F t)) X
  FT : Diffu.SemiLe L (Diffu.toC (r'.F (q * t) - Diffu.sweepT q (r.F t) * r.F t)ᵀ) X
  B : Diffu.SemiLe L (Diffu.toC (r'.B sh (q * t) - Diffu.sweepT q (r.F t) * r.B sh t)) X
  BT : Diffu.SemiLe L (Diffu.toC (r'.B sh (q * t) - Diffu.sweepT q (r.F t) * r.B sh t)ᵀ) X
  C : Diffu.SemiLe L (Diffu.toC (r'.C sh (q * t) -
    (q • r.C sh t + (1 - q) • ((r.B sh t)ᵀ * Diffu.sweepT q (r.F t) * r.B sh t)))) X
  square : let w : ℂ := ((1 - q : ℝ) : ℂ)
    let T := (q : ℂ) • (1 - w • (r.K t * Matrix.diagonal V))⁻¹
    Diffu.SemiLe L (r'.B' sh (q * t) - T * r.B' sh t) X ∧
    Diffu.SemiLe L (r'.B' sh (q * t) - T * r.B' sh t)ᵀ X ∧
    Diffu.SemiLe L (r'.C' sh (q * t) -
      ((q : ℂ) • r.C' sh t + w • ((r.B' sh t)ᵀ * Matrix.diagonal V * T * r.B' sh t))) X

section Rec

variable {L : ℕ} [NeZero L] {k : ℕ} {q t : ℝ} {r r' : Diffu.StageRec L} {sh : Fin k → Diffu.Shape}

lemma stageErr_iff {X : ℝ} :
    StageErr q t r r' sh X ↔ ∃ V : Torus3D L → ℂ, (∀ x, ‖V x‖ ≤ 1) ∧ StageErrV q t r r' sh V X :=
  ⟨fun h => let ⟨V, h1, h2⟩ := h.square; ⟨V, h1, h.F, h.FT, h.B, h.BT, h.C, h2⟩,
    fun ⟨V, h1, h⟩ => ⟨h.F, h.FT, h.B, h.BT, h.C, V, h1, h.square⟩⟩

/-- The least constant in `StageErrV`. -/
def errN (q t : ℝ) (r r' : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (V : Torus3D L → ℂ) : ℝ :=
  let w : ℂ := ((1 - q : ℝ) : ℂ)
  let T := (q : ℂ) • (1 - w • (r.K t * Matrix.diagonal V))⁻¹
  max (semiN L (Diffu.toC (r'.F (q * t) - Diffu.sweepT q (r.F t) * r.F t)))
  (max (semiN L (Diffu.toC (r'.F (q * t) - Diffu.sweepT q (r.F t) * r.F t)ᵀ))
  (max (semiN L (Diffu.toC (r'.B sh (q * t) - Diffu.sweepT q (r.F t) * r.B sh t)))
  (max (semiN L (Diffu.toC (r'.B sh (q * t) - Diffu.sweepT q (r.F t) * r.B sh t)ᵀ))
  (max (semiN L (Diffu.toC (r'.C sh (q * t) -
    (q • r.C sh t + (1 - q) • ((r.B sh t)ᵀ * Diffu.sweepT q (r.F t) * r.B sh t)))))
  (max (semiN L (r'.B' sh (q * t) - T * r.B' sh t))
  (max (semiN L (r'.B' sh (q * t) - T * r.B' sh t)ᵀ)
    (semiN L (r'.C' sh (q * t) -
      ((q : ℂ) • r.C' sh t + w • ((r.B' sh t)ᵀ * Matrix.diagonal V * T * r.B' sh t))))))))))

lemma stageErrV_iff {V : Torus3D L → ℂ} {X : ℝ} : StageErrV q t r r' sh V X ↔ errN q t r r' sh V ≤ X := by
  simp only [errN, max_le_iff, ← semiLe_iff]
  exact ⟨fun h => ⟨h.F, h.FT, h.B, h.BT, h.C, h.square.1, h.square.2.1, h.square.2.2⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A record that depends measurably on a parameter. -/
structure RecMeas (r : Ω → Diffu.StageRec L) : Prop where
  D : ∀ x, MeasurableSet {E | x ∈ (r E).D}
  a : ∀ x, Measurable fun E => (r E).a x
  d : ∀ x, Measurable fun E => (r E).d x
  g : ∀ x y, Measurable fun E => (r E).g x y

namespace RecMeas

variable {r : Ω → Diffu.StageRec L} (h : RecMeas r)
include h

omit [NeZero L] in
lemma F (t : ℝ) : MatMeas fun E => (r E).F t := fun i l =>
  (((h.a i).const_mul t).mul ((h.g i l).norm.pow_const 2)).mul (h.a l)

omit [NeZero L] in
lemma aC (x : Torus3D L) : Measurable fun E => ((r E).a x : ℂ) := Complex.measurable_ofReal.comp (h.a x)

omit [NeZero L] in
lemma K (t : ℝ) : MatMeas fun E => (r E).K t := fun i l =>
  (((h.aC i).const_mul (t : ℂ)).mul ((h.g i l).pow_const 2)).mul (h.aC l)

omit [NeZero L] in
lemma row (o : Diffu.Shape) (i x : Torus3D L) : Measurable fun E => (r E).row o i x := by
  simp only [Diffu.StageRec.row, ite_apply]
  exact Measurable.ite ((h.D i).inter (h.D _)) measurable_const measurable_const

lemma gRow (o : Diffu.Shape) (i l : Torus3D L) : Measurable fun E => ((r E).g *ᵥ (r E).row o i) l := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun x _ => (h.g l x).mul (h.row o i x)

lemma rowGRow (o o' : Diffu.Shape) (i i' : Torus3D L) :
    Measurable fun E => (r E).row o i ⬝ᵥ ((r E).g *ᵥ (r E).row o' i') := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun x _ => (h.row o i x).mul (h.gRow o' i' x)

lemma B (sh : Fin k → Diffu.Shape) (t : ℝ) : MatMeas fun E => (r E).B sh t := fun l m =>
  ((h.a l).const_mul t).mul ((h.gRow (sh m.2) m.1 l).norm.pow_const 2)

lemma C (sh : Fin k → Diffu.Shape) (t : ℝ) : MatMeas fun E => (r E).C sh t := fun m m' =>
  ((h.rowGRow (sh m.2) (sh m'.2) m.1 m'.1).norm.pow_const 2).const_mul t

lemma B' (sh : Fin k → Diffu.Shape) (t : ℝ) : MatMeas fun E => (r E).B' sh t := fun l m =>
  ((h.aC l).const_mul (t : ℂ)).mul ((h.gRow (sh m.2) m.1 l).pow_const 2)

lemma C' (sh : Fin k → Diffu.Shape) (t : ℝ) : MatMeas fun E => (r E).C' sh t := fun m m' =>
  ((h.rowGRow (sh m.2) (sh m'.2) m.1 m'.1).pow_const 2).const_mul (t : ℂ)

lemma sweepT (q t : ℝ) : MatMeas fun E => Diffu.sweepT q ((r E).F t) :=
  (MatMeas.one.sub ((h.F t).smul (1 - q))).inv.smul q

end RecMeas

lemma MatMeas.toC {α β : Type*} {M : Ω → Matrix α β ℝ} (h : MatMeas M) : MatMeas fun E => Diffu.toC (M E) :=
  fun i j => Complex.measurable_ofReal.comp (h i j)

lemma MatMeas.semiN {α β : Type*} [Fintype α] [Fintype β] {M : Ω → Matrix α β ℂ} (h : MatMeas M) (L : ℕ) :
    Measurable fun E => AugSweep.semiN L (M E) :=
  (continuous_semiN L).measurable.comp (Measurable.of_eval fun i => Measurable.of_eval fun j => h i j)

lemma measurable_errN {r r' : Ω → Diffu.StageRec L} (h : RecMeas r) (h' : RecMeas r') (q t : ℝ)
    (sh : Fin k → Diffu.Shape) {V : Ω → Torus3D L → ℂ} (hV : ∀ x, Measurable fun E => V E x) :
    Measurable fun E => errN q t (r E) (r' E) sh (V E) := by
  have hT := h.sweepT q t
  have hD := MatMeas.diagonal hV
  have hS : MatMeas fun E => (q : ℂ) • (1 - ((1 - q : ℝ) : ℂ) • ((r E).K t * Matrix.diagonal (V E)))⁻¹ :=
    (MatMeas.one.sub (((h.K t).mul hD).smul _)).inv.smul _
  have eF := (h'.F (q * t)).sub (hT.mul (h.F t))
  have eB := (h'.B sh (q * t)).sub (hT.mul (h.B sh t))
  have eC := (h'.C sh (q * t)).sub
    (((h.C sh t).smul q).add ((((h.B sh t).transpose.mul hT).mul (h.B sh t)).smul (1 - q)))
  have eB' := (h'.B' sh (q * t)).sub (hS.mul (h.B' sh t))
  have eC' := (h'.C' sh (q * t)).sub (((h.C' sh t).smul (q : ℂ)).add
    (((((h.B' sh t).transpose.mul hD).mul hS).mul (h.B' sh t)).smul ((1 - q : ℝ) : ℂ)))
  exact (eF.toC.semiN L).max ((eF.transpose.toC.semiN L).max ((eB.toC.semiN L).max ((eB.transpose.toC.semiN L).max
    ((eC.toC.semiN L).max ((eB'.semiN L).max ((eB'.transpose.semiN L).max (eC'.semiN L)))))))

/-- **The least majorant is measurable.** `ι` is any finite nonempty family of diagonals. -/
theorem exists_least_majorant {r r' : Ω → Diffu.StageRec L} (h : RecMeas r) (h' : RecMeas r') (q t : ℝ)
    (sh : Fin k → Diffu.Shape) {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → Ω → Torus3D L → ℂ)
    (hV : ∀ i x, Measurable fun E => V i E x) (hV1 : ∀ i E x, ‖V i E x‖ ≤ 1) :
    ∃ X₀ : Ω → ℝ, Measurable X₀ ∧ (∀ E, StageErr q t (r E) (r' E) sh (X₀ E)) ∧
      ∀ E X i, StageErrV q t (r E) (r' E) sh (V i E) X → X₀ E ≤ X := by
  refine ⟨fun E => ⨅ i, errN q t (r E) (r' E) sh (V i E),
    Measurable.iInf fun i => measurable_errN h h' q t sh (hV i), fun E => ?_,
    fun E X i hX => (ciInf_le (Set.finite_range _).bddBelow i).trans (stageErrV_iff.1 hX)⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => errN q t (r E) (r' E) sh (V i E))
  exact stageErr_iff.2 ⟨V i E, hV1 i E, stageErrV_iff.2 hi.le⟩

end Rec

end

end Anderson3D.AugSweep
