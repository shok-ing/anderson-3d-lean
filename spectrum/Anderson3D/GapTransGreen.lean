import Anderson3D.GapTransRun

/-!
# Transfer stored → exact, 9: the two inverses at every prefix

`EntG`: entering inverse data (rows close on the comparison set `R`, tails beyond `R`, entry bounds).
`green_near`: if the cumulative divisors of ONE run are invertible with inverse at most `X^100` up to a
prefix, those of the other are invertible with inverse at most `2 X^100`, and the current inverses are
close on the rows of `R` (`GrN`).
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

section Wood
variable {L : ℕ} [NeZero L] {X δ : ℝ} {act S M : Finset (Torus3D L)}
  {G : Matrix (Torus3D L) (Torus3D L) ℂ} {V : Torus3D L → ℂ}

lemma wood_empty (V : Torus3D L → ℂ) : woodburyUpdateRes G ∅ V = G := by
  ext i j
  unfold woodburyUpdateRes
  have : IsEmpty {z // z ∈ (∅ : Finset (Torus3D L))} := ⟨fun z => Finset.notMem_empty _ z.2⟩
  simp

lemma wood_apply (G : Matrix (Torus3D L) (Torus3D L) ℂ) (S : Finset (Torus3D L)) (V : Torus3D L → ℂ)
    (i j : Torus3D L) : woodburyUpdateRes G S V i j = G i j - ∑ a : {z // z ∈ S}, ∑ b : {z // z ∈ S},
      G b.1 j * (G i a.1 * (V a.1 * (dvs G S V)⁻¹ a b)) := by
  change G i j - ∑ a : {z // z ∈ S}, ∑ b : {z // z ∈ S}, G i a.1 *
    ((Matrix.diagonal fun z : {z // z ∈ S} => V z.1) * (dvs G S V)⁻¹) a b * G b.1 j = _
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diagonal_mul]; ring

lemma mask_wood (G : Matrix (Torus3D L) (Torus3D L) ℂ) (S M : Finset (Torus3D L)) (V : Torus3D L → ℂ)
    (i : Torus3D L) : mask M (woodburyUpdateRes G S V i) = mask M (G i) -
      ∑ a : {z // z ∈ S}, ∑ b : {z // z ∈ S},
        fun j => mask M (G b.1) j * (G i a.1 * (V a.1 * (dvs G S V)⁻¹ a b)) := by
  funext j
  simp only [Pi.sub_apply, Finset.sum_apply]
  unfold mask
  by_cases hj : j ∈ M
  · simp only [hj, ↓reduceIte]; exact wood_apply G S V i j
  · simp [hj]

lemma wood_zero_col {j : Torus3D L} (h : ∀ i, G i j = 0) (i : Torus3D L) : woodburyUpdateRes G S V i j = 0 := by
  rw [wood_apply, h i]
  simp only [h, zero_mul, Finset.sum_const_zero, sub_zero]

variable (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hc : (S.card : ℝ) ≤ X ^ 41)
  (hV : ∀ a ∈ S, ‖V a‖ ≤ X ^ 26) (hK : Traces.OpNormLe (dvs G S V)⁻¹ (2 * X ^ 100))
include hX hδ hc hV hK

omit [NeZero L] hc in
lemma coef_nr {i : Torus3D L} (hi : ∀ a ∈ S, ‖G i a‖ ≤ X ^ 2) (a b : {z // z ∈ S}) :
    Nr X δ 131 (G i a.1 * (V a.1 * (dvs G S V)⁻¹ a b)) (G i a.1 * (V a.1 * (dvs G S V)⁻¹ a b)) :=
  ((Nr.refl hX hδ (hi a.1 a.2)).mul hX hδ ((Nr.refl hX hδ (hV a.1 a.2)).mul hX hδ
    (Nr.refl hX hδ (n := 101) ((SweepReset.entry_norm_le_opNorm hK a b).trans (two_mul_pow_le hX 100))))).mono hX hδ
      (by norm_num)

lemma wood_ent {i j : Torus3D L} (hij : ‖G i j‖ ≤ X ^ 2) (hi : ∀ a ∈ S, ‖G i a‖ ≤ X ^ 2)
    (hj : ∀ a ∈ S, ‖G a j‖ ≤ X ^ 2) : ‖woodburyUpdateRes G S V i j‖ ≤ X ^ 217 := by
  have hcu : ((Finset.univ : Finset {z // z ∈ S}).card : ℝ) ≤ X ^ 41 := by
    rw [Finset.card_univ, Fintype.card_coe]; exact hc
  rw [wood_apply]
  have h := ((Nr.refl hX hδ hij).mono hX hδ (m := 41 + (41 + (2 + 131 + 1))) (by norm_num)).sub hX hδ
    (Nr.sum Finset.univ hX hδ hcu fun a _ => Nr.sum Finset.univ hX hδ hcu fun b _ =>
      (Nr.refl hX hδ (hj b.1 b.2)).mul hX hδ (coef_nr hX hδ hV hK hi a b))
  exact h.1.trans (pow_le_pow_X hX (by norm_num))

lemma wood_tail (hδ1 : δ ≤ 1) {i : Torus3D L} (hi : ∀ a ∈ S, ‖G i a‖ ≤ X ^ 2)
    (ti : Traces.vecNorm (mask M (G i)) ≤ X ^ 2 * δ) (tS : ∀ b ∈ S, Traces.vecNorm (mask M (G b)) ≤ X ^ 2 * δ) :
    Traces.vecNorm (mask M (woodburyUpdateRes G S V i)) ≤ X ^ 217 * δ := by
  have hcu : ((Finset.univ : Finset {z // z ∈ S}).card : ℝ) ≤ X ^ 41 := by
    rw [Finset.card_univ, Fintype.card_coe]; exact hc
  have h0 : ∀ b, Traces.vecNorm (mask M (G b)) ≤ X ^ 2 * δ → RowNr X δ 2 (mask M (G b)) 0 := fun b hb => by
    have h2 := one_le_pow_X hX 2
    refine ⟨hb.trans (mul_le_of_le_one_right (by linarith) hδ1), ?_, by rwa [sub_zero]⟩
    rw [Traces.vecNorm_zero]; linarith
  have hsum : RowNr X δ (41 + (41 + (2 + 131 + 1)))
      (∑ a : {z // z ∈ S}, ∑ b : {z // z ∈ S},
        fun j => mask M (G b.1) j * (G i a.1 * (V a.1 * (dvs G S V)⁻¹ a b)))
      (∑ _a : {z // z ∈ S}, ∑ _b : {z // z ∈ S}, fun j => (0 : Torus3D L → ℂ) j * (0 : ℂ)) :=
    RowNr.sum _ hX hδ hcu fun a _ => RowNr.sum _ hX hδ hcu fun b _ =>
      (h0 b.1 (tS b.1 b.2)).mulw hX hδ (fun _ => (coef_nr hX hδ hV hK hi a b).1)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
  have h := ((h0 i ti).mono hX hδ (m := 41 + (41 + (2 + 131 + 1))) (by norm_num)).sub hX hδ hsum
  rw [← mask_wood] at h
  have e : (0 : Torus3D L → ℂ) - ∑ _a : {z // z ∈ S}, ∑ _b : {z // z ∈ S}, (fun j => (0 : Torus3D L → ℂ) j * (0 : ℂ)) = 0 := by
    funext j; simp
  rw [e] at h
  have := h.2.2
  rw [sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_X hX (by norm_num)) hδ)

end Wood

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ A : ℝ}
  {B R : Finset (Torus3D H.L)} {e0 h0 e h : TileExecState P H T}

/-- **Entering inverse data** on the comparison set `R`. -/
structure EntG (T : TileConfig P H s l) (X δ : ℝ) (B R : Finset (Torus3D H.L)) (e0 h0 : TileExecState P H T) :
    Prop where
  RB : R ⊆ B
  RA : R ⊆ e0.curSt.activeSet
  QB : T.Q_0 ⊆ B
  KB : T.K_0 ⊆ B
  inR : ∀ i, (i ∈ T.K_0 ∨ i ∈ T.Q_0) → i ∈ e0.curSt.activeSet → i ∈ R
  cQ : casR T ⊆ T.Q_test
  cardK : (T.K_0.card : ℝ) ≤ X ^ 41
  cardQ : (T.Q_0.card : ℝ) ≤ X ^ 41
  boxZ : ∀ i j, j ∉ B → h0.fullG i j = 0
  row : ∀ i ∈ R, RowNr X δ 2 (mask e0.curSt.activeSet (e0.fullG i)) (mask e0.curSt.activeSet (h0.fullG i))
  entE : ∀ i ∈ e0.curSt.activeSet, ∀ j ∈ e0.curSt.activeSet, ‖e0.fullG i j‖ ≤ X ^ 2
  entH : ∀ i ∈ e0.curSt.activeSet, ∀ j ∈ e0.curSt.activeSet, ‖h0.fullG i j‖ ≤ X ^ 2
  tailR : ∀ i, (i ∈ T.K_0 ∨ i ∈ T.Q_0) → i ∈ e0.curSt.activeSet →
    Traces.vecNorm (mask (e0.curSt.activeSet \ R) (h0.fullG i)) ≤ X ^ 2 * δ
  opE : tilePhysOp T e0 * e0.fullG = 1

/-- Cumulative divisor, invertible with inverse at most `K`. -/
def DivOK (T : TileConfig P H s l) (K : ℝ) (st0 st : TileExecState P H T) : Prop :=
  IsUnit (cumDivisor T st0 st).det ∧ Traces.OpNormLe (cumDivisor T st0 st)⁻¹ K

/-- **Close inverses at a prefix.** -/
structure GrN (T : TileConfig P H s l) (X δ : ℝ) (B R : Finset (Torus3D H.L)) (e0 e h : TileExecState P H T) :
    Prop where
  row : ∀ i ∈ R, RowNr X δ 415 (mask e0.curSt.activeSet (e.fullG i)) (mask e0.curSt.activeSet (h.fullG i))
  entE : ∀ i ∈ e0.curSt.activeSet, ∀ j ∈ e0.curSt.activeSet, ‖e.fullG i j‖ ≤ X ^ 217
  entH : ∀ i ∈ e0.curSt.activeSet, ∀ j ∈ e0.curSt.activeSet, ‖h.fullG i j‖ ≤ X ^ 217
  tail : ∀ i, (i ∈ T.K_0 ∨ i ∈ T.Q_0) → i ∈ e0.curSt.activeSet →
    Traces.vecNorm (mask (e0.curSt.activeSet \ R) (h.fullG i)) ≤ X ^ 217 * δ
  boxZ : ∀ i j, j ∉ B → h.fullG i j = 0

lemma δ_le1 (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1) : δ ≤ 1 := by
  have := small_of hX hδ hs (n := 0) (m := 0) (by norm_num)
  simpa using this

lemma RelD.edAct (R' : RelD T X δ B e0 h0 e h) {i : Torus3D H.L} (hi : i ∈ e.editedSet) :
    i ∈ e0.curSt.activeSet := mem_act.2 (R'.edS i hi).2.1

lemma RelD.edCard (R' : RelD T X δ B e0 h0 e h) (Gn : EntG T X δ B R e0 h0) : (e.editedSet.card : ℝ) ≤ X ^ 41 := by
  refine le_trans ?_ Gn.cardK
  exact_mod_cast Finset.card_le_card fun i hi => casR_K0 (R'.edS i hi).2.2

/-- **Comparison of the divisors and of the cumulative updates at one prefix.** -/
theorem div_near (E : EntD T X δ B e0 h0) (Gn : EntG T X δ B R e0 h0) (R' : RelD T X δ B e0 h0 e h)
    (hor : DivOK T (X ^ 100) e0 e ∨ DivOK T (X ^ 100) h0 h) :
    DivOK T (2 * X ^ 100) e0 e ∧ DivOK T (2 * X ^ 100) h0 h ∧
      ∀ i ∈ R, RowNr X δ 415 (mask e0.curSt.activeSet (woodburyUpdateRes e0.fullG e.editedSet e.cumDiagShift i))
        (mask e0.curSt.activeSet (woodburyUpdateRes h0.fullG h.editedSet h.cumDiagShift i)) := by
  have hX := E.hX
  have hδ := E.hδ
  have hSA : e.editedSet ⊆ e0.curSt.activeSet := fun i hi => R'.edAct hi
  have hSR : e.editedSet ⊆ R := fun i hi => Gn.inR i (Or.inl (casR_K0 (R'.edS i hi).2.2)) (hSA hi)
  have hc := R'.edCard Gn
  have hs : 2 * (X ^ 100 * (X ^ 41 * (X ^ (2 + 26 + 1) * δ))) ≤ 1 := by
    have h1 := small_of hX hδ E.hs (n := 170) (m := 2) (by norm_num)
    have h2 := half_ge_inv hX
    have h3 : X ^ 100 * (X ^ 41 * (X ^ (2 + 26 + 1) * δ)) = X ^ 170 * δ := by ring
    rw [h3]; linarith
  have hexp : rowExp 2 26 41 100 = 415 := by norm_num [rowExp]
  have hbig : X ^ 100 ≤ 2 * X ^ 100 := by linarith [one_le_pow_X hX 100]
  have key : ∀ S', S' = e.editedSet → (DivOK T (X ^ 100) e0 e ∨
      (IsUnit (dvs h0.fullG S' h.cumDiagShift).det ∧ Traces.OpNormLe (dvs h0.fullG S' h.cumDiagShift)⁻¹ (X ^ 100))) →
      DivOK T (2 * X ^ 100) e0 e ∧ (IsUnit (dvs h0.fullG S' h.cumDiagShift).det ∧
        Traces.OpNormLe (dvs h0.fullG S' h.cumDiagShift)⁻¹ (2 * X ^ 100)) ∧
      ∀ i ∈ R, RowNr X δ 415 (mask e0.curSt.activeSet (woodburyUpdateRes e0.fullG e.editedSet e.cumDiagShift i))
        (mask e0.curSt.activeSet (woodburyUpdateRes h0.fullG S' h.cumDiagShift i)) := by
    intro S' hS'
    subst hS'
    rintro (⟨hu, hK⟩ | ⟨hu, hK⟩)
    · obtain ⟨a1, a2, a3⟩ := wood_near hX hδ hSR hSA hc Gn.row (fun a _ => R'.cumN a) hu hK hs
      rw [hexp] at a3
      exact ⟨⟨hu, Traces.opNormLe_mono hK hbig⟩, ⟨a1, a2⟩, a3⟩
    · obtain ⟨a1, a2, a3⟩ := wood_near hX hδ hSR hSA hc (fun i hi => (Gn.row i hi).symm)
        (fun a _ => (R'.cumN a).symm) hu hK hs
      rw [hexp] at a3
      exact ⟨⟨a1, a2⟩, ⟨hu, Traces.opNormLe_mono hK hbig⟩, fun i hi => (a3 i hi).symm⟩
  exact key _ R'.ed hor

/-- `RelD` at every alarm-free prefix, with the common step. -/
lemma rel_at (E : EntD T X δ B e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false) :
    RelD T X δ B e0 h0 (iterFree T A ω e0 k) (iterFree T A ω h0 k) := (relD_run E ω k hk).2 hal

lemma step_at (E : EntD T X δ B e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k + 1 ≤ T.numSlots)
    (hal : (iterFree T A ω e0 (k + 1)).spatialAlarm = false) :
    StepP T A (iterFree T A ω e0 k) (iterFree T A ω h0 k) (iterFree T A ω e0 (k + 1)) (iterFree T A ω h0 (k + 1)) := by
  have hal0 := alarm_mono (A := A) ω (by rw [E.stE, E.alE]) (Nat.le_succ k) hal
  exact ((relD_step (A := A) E (rel_at E ω (by omega) hal0) ω
    (by rw [iterFree_stepIdx T A ω e0 E.idxE]; omega) hal0).2 hal).2

/-- **The running inverses are one cumulative update of the entering ones.** -/
theorem full_eq (E : EntD T X δ B e0 h0) (ω : TileOmega P H T) {k : ℕ} (hk : k ≤ T.numSlots)
    (hal : (iterFree T A ω e0 k).spatialAlarm = false)
    (hu : ∀ j ≤ k, IsUnit (cumDivisor T e0 (iterFree T A ω e0 j)).det ∧
      IsUnit (cumDivisor T h0 (iterFree T A ω h0 j)).det) :
    (iterFree T A ω e0 k).fullG = woodburyUpdateRes e0.fullG (iterFree T A ω e0 k).editedSet
        (iterFree T A ω e0 k).cumDiagShift ∧
      (iterFree T A ω h0 k).fullG = woodburyUpdateRes h0.fullG (iterFree T A ω h0 k).editedSet
        (iterFree T A ω h0 k).cumDiagShift := by
  induction k with
  | zero =>
    have h1 : (iterFree T A ω e0 0).editedSet = ∅ := E.edE
    have h2 : (iterFree T A ω h0 0).editedSet = ∅ := E.edH
    rw [h1, h2, wood_empty, wood_empty]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hal0 := alarm_mono (A := A) ω (by rw [E.stE, E.alE]) (Nat.le_succ k) hal
    have R0 := rel_at (A := A) E ω (by omega : k ≤ T.numSlots) hal0
    obtain ⟨i1, i2⟩ := ih (by omega) hal0 fun j hj => hu j (by omega)
    have u0 := hu k (by omega)
    have u1 := hu (k + 1) le_rfl
    cases step_at (A := A) E ω hk hal with
    | quiet c rd rd' he hh => rw [he, hh]; exact ⟨i1, i2⟩
    | edit V f pe ph Z dE dH he hh gE gH zE zH edE edH cE cH zA vA zC =>
      have s1 : (iterFree T A ω e0 (k + 1)).editedSet = (iterFree T A ω e0 k).editedSet ∪ Z := by rw [he]; exact edE
      have s2 : (iterFree T A ω h0 (k + 1)).editedSet = (iterFree T A ω h0 k).editedSet ∪ Z := by rw [hh]; exact edH
      have c1 : (iterFree T A ω e0 (k + 1)).cumDiagShift = fun i => (iterFree T A ω e0 k).cumDiagShift i + dE i := by
        rw [he]; exact cE
      have c2 : (iterFree T A ω h0 (k + 1)).cumDiagShift = fun i => (iterFree T A ω h0 k).cumDiagShift i + dH i := by
        rw [hh]; exact cH
      have g1 : (iterFree T A ω e0 (k + 1)).fullG = woodburyUpdateRes (iterFree T A ω e0 k).fullG Z dE := by
        rw [he]; exact gE
      have g2 : (iterFree T A ω h0 (k + 1)).fullG = woodburyUpdateRes (iterFree T A ω h0 k).fullG Z dH := by
        rw [hh]; exact gH
      have v1 : IsUnit (dvs e0.fullG (iterFree T A ω e0 (k + 1)).editedSet (iterFree T A ω e0 (k + 1)).cumDiagShift).det := u1.1
      have v2 : IsUnit (dvs h0.fullG (iterFree T A ω h0 (k + 1)).editedSet (iterFree T A ω h0 (k + 1)).cumDiagShift).det := u1.2
      rw [s1, c1] at v1
      rw [s2, c2] at v2
      rw [g1, g2, i1, i2, s1, s2, c1, c2]
      exact ⟨wood_comp _ _ _ _ _ (fun z hz => (R0.cumS z hz).1) zE u0.1 v1,
        wood_comp _ _ _ _ _ (fun z hz => (R0.cumS z (by rwa [← R0.ed])).2) zH u0.2 v2⟩

/-- **Close inverses along the runs.** -/
theorem green_near (E : EntD T X δ B e0 h0) (Gn : EntG T X δ B R e0 h0) (ω : TileOmega P H T) {k : ℕ}
    (hk : k ≤ T.numSlots) (hal : (iterFree T A ω e0 k).spatialAlarm = false)
    (hor : (∀ j ≤ k, DivOK T (X ^ 100) e0 (iterFree T A ω e0 j)) ∨
      (∀ j ≤ k, DivOK T (X ^ 100) h0 (iterFree T A ω h0 j))) :
    DivOK T (2 * X ^ 100) e0 (iterFree T A ω e0 k) ∧ DivOK T (2 * X ^ 100) h0 (iterFree T A ω h0 k) ∧
      GrN T X δ B R e0 (iterFree T A ω e0 k) (iterFree T A ω h0 k) := by
  have hX := E.hX
  have hδ := E.hδ
  have hst : e0.stopped = e0.spatialAlarm := by rw [E.stE, E.alE]
  have hall : ∀ j ≤ k, DivOK T (2 * X ^ 100) e0 (iterFree T A ω e0 j) ∧ DivOK T (2 * X ^ 100) h0 (iterFree T A ω h0 j) ∧ _ :=
    fun j hj => div_near E Gn (rel_at E ω (hj.trans hk) (alarm_mono ω hst hj hal))
      (hor.imp (fun h => h j hj) fun h => h j hj)
  obtain ⟨d1, d2, d3⟩ := hall k le_rfl
  obtain ⟨f1, f2⟩ := full_eq E ω hk hal fun j hj => ⟨(hall j hj).1.1, (hall j hj).2.1.1⟩
  have R' := rel_at (A := A) E ω hk hal
  refine ⟨d1, d2, ?_⟩
  have hSA : (iterFree T A ω e0 k).editedSet ⊆ e0.curSt.activeSet := fun i hi => R'.edAct hi
  have hSA' : (iterFree T A ω h0 k).editedSet ⊆ e0.curSt.activeSet := by rw [R'.ed]; exact hSA
  have hc := R'.edCard Gn
  have hc' : ((iterFree T A ω h0 k).editedSet.card : ℝ) ≤ X ^ 41 := by rw [R'.ed]; exact hc
  constructor
  · intro i hi; rw [f1, f2]; exact d3 i hi
  · intro i hi j hj
    rw [f1]
    exact wood_ent hX hδ hc (fun a _ => (R'.cumN a).1) d1.2 (Gn.entE i hi j hj) (fun a ha => Gn.entE i hi a (hSA ha))
      (fun a ha => Gn.entE a (hSA ha) j hj)
  · intro i hi j hj
    rw [f2]
    exact wood_ent hX hδ hc' (fun a _ => (R'.cumN a).2.1) d2.2 (Gn.entH i hi j hj) (fun a ha => Gn.entH i hi a (hSA' ha))
      (fun a ha => Gn.entH a (hSA' ha) j hj)
  · intro i hi hia
    rw [f2]
    refine wood_tail hX hδ hc' (fun a _ => (R'.cumN a).2.1) d2.2 (δ_le1 hX hδ E.hs)
      (fun a ha => Gn.entH i hia a (hSA' ha)) (Gn.tailR i hi hia) fun b hb => ?_
    exact Gn.tailR b (Or.inl (casR_K0 (R'.edS b (by rwa [← R'.ed])).2.2)) (hSA' hb)
  · intro i j hj
    rw [f2]; exact wood_zero_col (fun i => Gn.boxZ i j hj) i

end

end Anderson3D.GapTrans
