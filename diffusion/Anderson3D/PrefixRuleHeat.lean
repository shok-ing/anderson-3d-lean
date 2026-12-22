import Anderson3D.PrefixRuleSym
import Anderson3D.GapBIn9

/-!
# Translation of a heat context

The heat step of a component is computed from one structure `HeatExecCtx`.  `ctxSh d ctx` is its translate:
the box, the core and the active set are moved by `d`, the diagonal and the reports move with their sites, all
numbers are kept.  All properties recorded in the structure are carried over.

* `sh d S`, `shf d f`, `eqv d S`: translated sets, functions, and the bijection of the index sets.
* `cutInv_sh`: inverse on the translated box.
* `rowScore_equiv`, `score_sh`, `phi_sh`: scores do not depend on the numbering of the index sets.
* `ctxSh`: the translated context.

Needs the definitions of the copy with the factor as a parameter and without choices.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.StageTrans Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics Anderson3D.HeatExec Anderson3D.ResetGeom Anderson3D.GapBIn
open AndersonTools AndersonTools.Traces AndersonTools.Freedman
open scoped BigOperators Matrix ComplexOrder

noncomputable section

section Basic

set_option linter.unusedSectionVars false

variable {L : ℕ} [NeZero L] (d : Torus3D L)

/-- Translated set. -/
def sh (S : Finset (Torus3D L)) : Finset (Torus3D L) := S.map (addRightEmbedding d)

/-- Translated function. -/
def shf {E : Type*} (f : Torus3D L → E) : Torus3D L → E := fun x => f (x - d)

lemma sh_sh (S : Finset (Torus3D L)) : Sh d S (sh d S) := sh_map d S

@[simp] lemma mem_sh {S : Finset (Torus3D L)} {x : Torus3D L} : x + d ∈ sh d S ↔ x ∈ S := sh_map d S x

@[simp] lemma shf_add {E : Type*} (f : Torus3D L → E) (x : Torus3D L) : shf d f (x + d) = f x := by
  unfold shf; rw [add_sub_cancel_right]

lemma sh_eq {S S' : Finset (Torus3D L)} (h : Sh d S S') : S' = sh d S := h.eq_map

lemma shf_eq {E : Type*} {f f' : Torus3D L → E} (h : ∀ x, f' (x + d) = f x) : f' = shf d f := by
  funext x
  obtain ⟨y, rfl⟩ := exists_shift d x
  rw [h, shf_add]

lemma sh_union (S R : Finset (Torus3D L)) : sh d (S ∪ R) = sh d S ∪ sh d R :=
  (sh_eq d ((sh_sh d S).union (sh_sh d R))).symm

lemma sh_sdiff (S R : Finset (Torus3D L)) : sh d (S \ R) = sh d S \ sh d R :=
  (sh_eq d ((sh_sh d S).sdiff (sh_sh d R))).symm

lemma sh_subset {S R : Finset (Torus3D L)} : sh d S ⊆ sh d R ↔ S ⊆ R := Finset.map_subset_map

lemma card_sh (S : Finset (Torus3D L)) : (sh d S).card = S.card := Finset.card_map _

lemma exists_sh (S' : Finset (Torus3D L)) : ∃ S, S' = sh d S :=
  ⟨S'.map (addRightEmbedding (-d)), sh_eq d fun x => by
    have h := mem_sh (-d) (S := S') (x := x + d)
    rw [add_neg_cancel_right] at h
    exact h.symm⟩

lemma exists_shf {E : Type*} (f' : Torus3D L → E) : ∃ f, f' = shf d f :=
  ⟨fun x => f' (x + d), shf_eq d fun _ => rfl⟩

/-- Bijection of the index sets. -/
def eqv (S : Finset (Torus3D L)) : {x // x ∈ S} ≃ {x // x ∈ sh d S} := (sh_sh d S).equiv

@[simp] lemma eqv_val (S : Finset (Torus3D L)) (x : {x // x ∈ S}) : (eqv d S x).1 = x.1 + d := rfl

lemma eqv_mk {S : Finset (Torus3D L)} {x : Torus3D L} (h : x + d ∈ sh d S) :
    (⟨x + d, h⟩ : {x // x ∈ sh d S}) = eqv d S ⟨x, (mem_sh d).1 h⟩ := rfl

/-- Matrix on the translated box. -/
def shG {S : Finset (Torus3D L)} (G : Matrix {x // x ∈ S} {x // x ∈ S} ℂ) :
    Matrix {x // x ∈ sh d S} {x // x ∈ sh d S} ℂ := G.submatrix (eqv d S).symm (eqv d S).symm

@[simp] lemma shG_eqv {S : Finset (Torus3D L)} (G : Matrix {x // x ∈ S} {x // x ∈ S} ℂ) (i j : {x // x ∈ S}) :
    shG d G (eqv d S i) (eqv d S j) = G i j := by
  unfold shG; rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma shG_ext {S : Finset (Torus3D L)} {G : Matrix {x // x ∈ S} {x // x ∈ S} ℂ}
    {G' : Matrix {x // x ∈ sh d S} {x // x ∈ sh d S} ℂ} (h : ∀ i j, G' (eqv d S i) (eqv d S j) = G i j) :
    G' = shG d G := by
  ext i j
  obtain ⟨i, rfl⟩ := (eqv d S).surjective i
  obtain ⟨j, rfl⟩ := (eqv d S).surjective j
  rw [h, shG_eqv]

lemma exists_shG {S : Finset (Torus3D L)} (G' : Matrix {x // x ∈ sh d S} {x // x ∈ sh d S} ℂ) :
    ∃ G, G' = shG d G :=
  ⟨G'.submatrix (eqv d S) (eqv d S), shG_ext d fun _ _ => rfl⟩

lemma shG_mul {S : Finset (Torus3D L)} (G H : Matrix {x // x ∈ S} {x // x ∈ S} ℂ) :
    shG d G * shG d H = shG d (G * H) := by
  unfold shG; rw [Matrix.submatrix_mul_equiv]

lemma shG_eq_one {S : Finset (Torus3D L)} {G : Matrix {x // x ∈ S} {x // x ∈ S} ℂ} : shG d G = 1 ↔ G = 1 := by
  constructor
  · intro h
    ext i j
    rw [← shG_eqv d G, h, Matrix.one_apply, Matrix.one_apply]
    exact if_congr (eqv d S).injective.eq_iff rfl rfl
  · rintro rfl; unfold shG; rw [Matrix.submatrix_one_equiv]

/-! ## The inverse on the box -/

lemma cutMat_sh (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) :
    cutSchrodingerMat L (sh d Q) (shf d y) E = shG d (cutSchrodingerMat L Q y E) :=
  shG_ext d fun i j => by
    unfold cutSchrodingerMat
    simp only [eqv_val, shf_add, torusAdj_shift, (eqv d Q).injective.eq_iff]

lemma cutInv_sh (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) :
    (cutSchrodingerMat L (sh d Q) (shf d y) E)⁻¹ = shG d (cutSchrodingerMat L Q y E)⁻¹ := by
  rw [cutMat_sh]; unfold shG; rw [Matrix.inv_submatrix_equiv]

lemma inv_at (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) {i j : Torus3D L} (hi : i ∈ Q) (hj : j ∈ Q)
    (hi' : i + d ∈ sh d Q) (hj' : j + d ∈ sh d Q) :
    (cutSchrodingerMat L (sh d Q) (shf d y) E)⁻¹ ⟨i + d, hi'⟩ ⟨j + d, hj'⟩ =
      (cutSchrodingerMat L Q y E)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [cutInv_sh]; exact shG_eqv d _ ⟨i, hi⟩ ⟨j, hj⟩

end Basic

/-! ## Norms and scores under a change of numbering -/

section Num

variable {R R' B B' Ω Ω' : Type*} [Fintype R] [Fintype R'] [Fintype B] [Fintype B'] [DecidableEq B] [DecidableEq B']
  [Fintype Ω] [Fintype Ω']

omit [DecidableEq B] [DecidableEq B'] in
lemma vecNormSq_equiv (e : B' ≃ B) (v : B → ℂ) : vecNormSq (v ∘ e) = vecNormSq v :=
  Equiv.sum_comp e fun i => ‖v i‖ ^ 2

omit [DecidableEq B] [DecidableEq B'] in
lemma opNormLe_equiv (e : B' ≃ B) (A : Matrix B B ℂ) (C : ℝ) : OpNormLe (A.submatrix e e) C ↔ OpNormLe A C := by
  have key : ∀ v : B' → ℂ, vecNorm (A.submatrix e e *ᵥ v) = vecNorm (A *ᵥ (v ∘ e.symm)) := fun v => by
    rw [Matrix.submatrix_mulVec_equiv]
    unfold vecNorm; rw [vecNormSq_equiv]
  have h2 : ∀ v : B → ℂ, vecNorm (v ∘ e) = vecNorm v := fun v => by unfold vecNorm; rw [vecNormSq_equiv]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun v => ?_⟩
    have h1 := h (v ∘ e)
    rwa [key, h2, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h1
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun v => ?_⟩
    have h1 := h (v ∘ e.symm)
    rw [key]
    refine h1.trans_eq ?_
    rw [← h2 (v ∘ e.symm), Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

omit [Fintype Ω] [Fintype Ω'] in
lemma invSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (hM : M.PosDef) :
    posDefInvSqrt M hM * posDefInvSqrt M hM = M⁻¹ := by
  have h1 := posDefSqrt_mul_invSqrt M hM
  have h3 := posDefSqrt_mul_self M hM
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc M * (posDefInvSqrt M hM * posDefInvSqrt M hM)
      = (posDefSqrt M hM * posDefSqrt M hM) * (posDefInvSqrt M hM * posDefInvSqrt M hM) := by rw [h3]
    _ = posDefSqrt M hM * ((posDefSqrt M hM * posDefInvSqrt M hM) * posDefInvSqrt M hM) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.one_mul, h1]

/-- A score is a diagonal entry of `X M⁻¹ X*`. -/
lemma rowScore_entry (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) (hM : (regMat X P β α).PosDef) (i : R) :
    (rowScore X P β α hM i : ℂ) = (X * (regMat X P β α)⁻¹ * Xᴴ) i i := by
  have h1 : X * (regMat X P β α)⁻¹ * Xᴴ = scoreMat X P β α hM * (scoreMat X P β α hM)ᴴ := by
    unfold scoreMat
    rw [Matrix.conjTranspose_mul, (posDefInvSqrt_isHermitian _ hM).eq, ← invSqrt_mul_self _ hM]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_apply]
  unfold rowScore vecNormSq matRow
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']

lemma regMat_equiv (eR : R' ≃ R) (eB : B' ≃ B) (eΩ : Ω' ≃ Ω) (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) :
    regMat (X.submatrix eR eB) (P.submatrix eΩ eB) β α = (regMat X P β α).submatrix eB eB := by
  unfold regMat
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  ext i j
  simp [Matrix.one_apply, eB.injective.eq_iff]

lemma regMat_posDef_equiv (eR : R' ≃ R) (eB : B' ≃ B) (eΩ : Ω' ≃ Ω) (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ) :
    (regMat (X.submatrix eR eB) (P.submatrix eΩ eB) β α).PosDef ↔ (regMat X P β α).PosDef := by
  rw [regMat_equiv]
  constructor
  · intro h
    have h1 := h.submatrix eB.symm.injective
    rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h1
  · exact fun h => h.submatrix eB.injective

lemma rowScore_equiv (eR : R' ≃ R) (eB : B' ≃ B) (eΩ : Ω' ≃ Ω) (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (β α : ℝ)
    (hM : (regMat X P β α).PosDef) (hM' : (regMat (X.submatrix eR eB) (P.submatrix eΩ eB) β α).PosDef) (i : R') :
    rowScore (X.submatrix eR eB) (P.submatrix eΩ eB) β α hM' i = rowScore X P β α hM (eR i) := by
  have h : (rowScore (X.submatrix eR eB) (P.submatrix eΩ eB) β α hM' i : ℂ) = rowScore X P β α hM (eR i) := by
    rw [rowScore_entry, rowScore_entry, regMat_equiv, Matrix.inv_submatrix_equiv, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  exact_mod_cast h

lemma scorePotential_equiv (eR : R' ≃ R) (eB : B' ≃ B) (eΩ : Ω' ≃ Ω) (X : Matrix R B ℂ) (P : Matrix Ω B ℂ)
    (β α l : ℝ) (hM : (regMat X P β α).PosDef)
    (hM' : (regMat (X.submatrix eR eB) (P.submatrix eΩ eB) β α).PosDef) :
    scorePotential (X.submatrix eR eB) (P.submatrix eΩ eB) β α l hM' = scorePotential X P β α l hM := by
  unfold scorePotential scoreSqSum totalScore
  simp only [rowScore_equiv eR eB eΩ X P β α hM hM']
  rw [Equiv.sum_comp eR fun i => rowScore X P β α hM i ^ 2, Equiv.sum_comp eR fun i => rowScore X P β α hM i]

end Num

/-! ## The scattering blocks -/

section Blocks

variable {L : ℕ} [NeZero L] (d : Torus3D L)

/-- Bijection of the restricted index sets. -/
def eqvF (Q S : Finset (Torus3D L)) : {x // x ∈ qFilter Q S} ≃ {x // x ∈ qFilter (sh d Q) (sh d S)} :=
  (eqv d Q).subtypeEquiv fun x => by
    unfold qFilter
    rw [Finset.mem_filter, Finset.mem_filter, eqv_val, mem_sh]
    exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) Iff.rfl

lemma eqvF_val (Q S : Finset (Torus3D L)) (x : {x // x ∈ qFilter Q S}) : (eqvF d Q S x).1 = eqv d Q x.1 := rfl

lemma cutBoxD_sh (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (i : {x // x ∈ Q}) :
    cutBoxD (sh d Q) (shf d y) (eqv d Q i) = cutBoxD Q y i := by
  unfold cutBoxD; rw [eqv_val, shf_add]

lemma cutBoxX_sh (Q S B : Finset (Torus3D L)) (y : Torus3D L → ℂ) (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) :
    cutBoxX (sh d Q) (shf d y) (qFilter (sh d Q) (sh d S)) (qFilter (sh d Q) (sh d B)) (shG d G) =
      (cutBoxX Q y (qFilter Q S) (qFilter Q B) G).submatrix (eqvF d Q S).symm (eqvF d Q B).symm := by
  ext i j
  obtain ⟨i, rfl⟩ := (eqvF d Q S).surjective i
  obtain ⟨j, rfl⟩ := (eqvF d Q B).surjective j
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold cutBoxX
  rw [eqvF_val, eqvF_val, cutBoxD_sh, cutBoxD_sh, shG_eqv]

lemma greenCol_sh (Q B : Finset (Torus3D L)) (y : Torus3D L → ℂ) (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) :
    weightedGreenCol (cutBoxD (sh d Q) (shf d y)) (qFilter (sh d Q) (sh d B)) (shG d G) =
      (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G).submatrix (eqv d Q).symm (eqvF d Q B).symm := by
  ext i j
  obtain ⟨i, rfl⟩ := (eqv d Q).surjective i
  obtain ⟨j, rfl⟩ := (eqvF d Q B).surjective j
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold weightedGreenCol
  rw [eqvF_val, cutBoxD_sh, shG_eqv]

lemma reg_sh (Q S B : Finset (Torus3D L)) (y : Torus3D L → ℂ) (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) (β α : ℝ) :
    (regMat (cutBoxX (sh d Q) (shf d y) (qFilter (sh d Q) (sh d S)) (qFilter (sh d Q) (sh d B)) (shG d G))
      (weightedGreenCol (cutBoxD (sh d Q) (shf d y)) (qFilter (sh d Q) (sh d B)) (shG d G)) β α).PosDef ↔
    (regMat (cutBoxX Q y (qFilter Q S) (qFilter Q B) G)
      (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G) β α).PosDef := by
  rw [cutBoxX_sh, greenCol_sh, regMat_posDef_equiv]

lemma score_sh (Q S B : Finset (Torus3D L)) (y : Torus3D L → ℂ) (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) (β α : ℝ)
    (hM' : (regMat (cutBoxX (sh d Q) (shf d y) (qFilter (sh d Q) (sh d S)) (qFilter (sh d Q) (sh d B)) (shG d G))
      (weightedGreenCol (cutBoxD (sh d Q) (shf d y)) (qFilter (sh d Q) (sh d B)) (shG d G)) β α).PosDef)
    (hM : (regMat (cutBoxX Q y (qFilter Q S) (qFilter Q B) G)
      (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G) β α).PosDef) (i : {x // x ∈ qFilter Q S}) :
    rowScore (cutBoxX (sh d Q) (shf d y) (qFilter (sh d Q) (sh d S)) (qFilter (sh d Q) (sh d B)) (shG d G))
      (weightedGreenCol (cutBoxD (sh d Q) (shf d y)) (qFilter (sh d Q) (sh d B)) (shG d G)) β α hM' (eqvF d Q S i) =
    rowScore (cutBoxX Q y (qFilter Q S) (qFilter Q B) G)
      (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G) β α hM i := by
  have key : ∀ (X' : Matrix _ _ ℂ) (P' : Matrix _ _ ℂ)
      (_ : X' = (cutBoxX Q y (qFilter Q S) (qFilter Q B) G).submatrix (eqvF d Q S).symm (eqvF d Q B).symm)
      (_ : P' = (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G).submatrix (eqv d Q).symm (eqvF d Q B).symm)
      (h : (regMat X' P' β α).PosDef),
      rowScore X' P' β α h (eqvF d Q S i) = rowScore (cutBoxX Q y (qFilter Q S) (qFilter Q B) G)
        (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G) β α hM i := by
    rintro _ _ rfl rfl h
    rw [rowScore_equiv _ _ _ _ _ _ _ hM, Equiv.symm_apply_apply]
  exact key _ _ (cutBoxX_sh d Q S B y G) (greenCol_sh d Q B y G) hM'

lemma phi_sh (Q S B : Finset (Torus3D L)) (y : Torus3D L → ℂ) (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) (β α l : ℝ)
    (hM' : (regMat (cutBoxX (sh d Q) (shf d y) (qFilter (sh d Q) (sh d S)) (qFilter (sh d Q) (sh d B)) (shG d G))
      (weightedGreenCol (cutBoxD (sh d Q) (shf d y)) (qFilter (sh d Q) (sh d B)) (shG d G)) β α).PosDef)
    (hM : (regMat (cutBoxX Q y (qFilter Q S) (qFilter Q B) G)
      (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G) β α).PosDef) :
    scorePotential (cutBoxX (sh d Q) (shf d y) (qFilter (sh d Q) (sh d S)) (qFilter (sh d Q) (sh d B)) (shG d G))
      (weightedGreenCol (cutBoxD (sh d Q) (shf d y)) (qFilter (sh d Q) (sh d B)) (shG d G)) β α l hM' =
    scorePotential (cutBoxX Q y (qFilter Q S) (qFilter Q B) G)
      (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G) β α l hM := by
  have key : ∀ (X' : Matrix _ _ ℂ) (P' : Matrix _ _ ℂ)
      (_ : X' = (cutBoxX Q y (qFilter Q S) (qFilter Q B) G).submatrix (eqvF d Q S).symm (eqvF d Q B).symm)
      (_ : P' = (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G).submatrix (eqv d Q).symm (eqvF d Q B).symm)
      (h : (regMat X' P' β α).PosDef),
      scorePotential X' P' β α l h = scorePotential (cutBoxX Q y (qFilter Q S) (qFilter Q B) G)
        (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G) β α l hM := by
    rintro _ _ rfl rfl h
    exact scorePotential_equiv _ _ _ _ _ _ _ _ hM h
  exact key _ _ (cutBoxX_sh d Q S B y G) (greenCol_sh d Q B y G) hM'

end Blocks

/-! ## The translated context -/

section Ctx

variable {L : ℕ} [NeZero L] (d : Torus3D L)

/-- Translated input box. -/
def inpSh (I : HeatBoxInput L) : HeatBoxInput L where
  t := I.t
  t_f := I.t_f
  lam := I.lam
  A_bound := I.A_bound
  B0 := I.B0
  Q := sh d I.Q
  B := sh d I.B
  A0 := sh d I.A0
  y0 := shf d I.y0
  b_ext := shf d I.b_ext
  r_ext := shf d I.r_ext
  ht_pos := I.ht_pos
  htf_nn := I.htf_nn
  htf_le_sq := I.htf_le_sq
  ht_le_lam := I.ht_le_lam
  hA_ge1 := I.hA_ge1
  hB_ne := I.hB_ne.map
  hB_sub_A0 := (sh_subset d).2 I.hB_sub_A0
  hA0_sub_Q := (sh_subset d).2 I.hA0_sub_Q
  hQ_card := by rw [card_sh]; exact I.hQ_card
  hB_card := by rw [card_sh]; exact I.hB_card
  κ := I.κ

lemma near_sh (I : HeatBoxInput L) : heatNearSet (inpSh d I) = sh d (heatNearSet I) := by
  classical
  refine sh_eq d fun x => ?_
  unfold heatNearSet
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr (mem_sh d) ((sh_sh d I.B).exists_iff fun b => ?_)
  rw [l1_shift]; rfl

lemma near_mem (I : HeatBoxInput L) {x : Torus3D L} : x + d ∈ heatNearSet (inpSh d I) ↔ x ∈ heatNearSet I := by
  rw [near_sh, mem_sh]

/-- Translated entry data. -/
def dataSh (D : HeatEntryData L) : HeatEntryData L where
  inp := inpSh d D.inp
  E_lo := D.E_lo
  E_hi := D.E_hi
  c_D := D.c_D
  C_in := D.C_in
  C_met := D.C_met
  y_core_fin := shf d D.y_core_fin
  hL3 := D.hL3
  hE_lt := D.hE_lt
  hE_bd := D.hE_bd
  hcD_pos := D.hcD_pos
  hCD_le := D.hCD_le
  hCin_ge1 := D.hCin_ge1
  hCmet_nn := D.hCmet_nn
  hlam_pos := D.hlam_pos
  hL_large := D.hL_large
  hQ_diam x' hx y' hy := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    obtain ⟨y, rfl⟩ := exists_shift d y'
    rw [l1_shift]
    exact D.hQ_diam x ((mem_sh d).1 hx) y ((mem_sh d).1 hy)
  hB_nbhd b' hb x' hx := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    obtain ⟨b, rfl⟩ := exists_shift d b'
    rw [l1_shift] at hx
    exact (mem_sh d).2 (D.hB_nbhd b ((mem_sh d).1 hb) x hx)
  hno_cut_term x' hx hx0 w' hw := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    obtain ⟨w, rfl⟩ := exists_shift d w'
    exact (mem_sh d).2 (D.hno_cut_term x ((mem_sh d).1 hx) (fun h => hx0 ((mem_sh d).2 h)) w
      ((torusAdj_shift d x w).1 hw))
  hmetric0 x' z' := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    obtain ⟨z, rfl⟩ := exists_shift d z'
    rw [l1_shift]
    exact (D.hmetric0 x z).trans_eq (collapsed_shift ((sh_sh d D.inp.Q).sdiff (sh_sh d D.inp.A0)) x z).symm
  hy0_bd x' hx := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    change ‖shf d D.inp.y0 (x + d)‖ ≤ _
    rw [shf_add]; exact D.hy0_bd x ((mem_sh d).1 hx)
  hcore_bd x' hx := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    rw [shf_add]; exact D.hcore_bd x ((mem_sh d).1 hx)
  hreal_T0 x' hx hx0 := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    change (shf d D.inp.y0 (x + d)).im = 0
    rw [shf_add]; exact D.hreal_T0 x ((mem_sh d).1 hx) fun h => hx0 ((mem_sh d).2 h)
  hdamp_A0 x' hx := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    change _ ≤ -(shf d D.inp.y0 (x + d)).im ∧ -(shf d D.inp.y0 (x + d)).im ≤ _
    rw [shf_add]; exact D.hdamp_A0 x ((mem_sh d).1 hx)
  hb_ext x' hx := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    change shf d D.inp.b_ext (x + d) ^ 2 + _ = _
    rw [Finset.mem_sdiff, near_mem] at hx
    rw [shf_add]; exact D.hb_ext x (Finset.mem_sdiff.2 ⟨hx.1, fun h => hx.2 ((mem_sh d).2 h)⟩)
  hr_ext x' hx := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    change ‖shf d D.inp.r_ext (x + d)‖ ≤ _ ∧ _ ≤ (shf d D.inp.r_ext (x + d)).im ∧
      shf d D.inp.y0 (x + d) = ((shf d D.inp.b_ext (x + d) : ℝ) : ℂ) - _ * shf d D.inp.r_ext (x + d)
    rw [Finset.mem_sdiff, near_mem] at hx
    rw [shf_add, shf_add, shf_add]
    exact D.hr_ext x (Finset.mem_sdiff.2 ⟨hx.1, fun h => hx.2 ((mem_sh d).2 h)⟩)
  hG0_spatial E hE i' hi j' hj := by
    obtain ⟨i, rfl⟩ := exists_shift d i'
    obtain ⟨j, rfl⟩ := exists_shift d j'
    have h := D.hG0_spatial E hE i ((near_mem d _).1 hi) j ((near_mem d _).1 hj)
    rw [l1_shift]
    refine le_trans (le_of_eq ?_) h
    exact congrArg (fun z : ℂ => (1 + (torusL1Dist L i j : ℝ)) ^ betaPar * ‖z‖) (inv_at d D.inp.Q D.inp.y0 E _ _ _ _)
  hG0_row4 E hE i' hi := by
    obtain ⟨i, rfl⟩ := exists_shift d i'
    have h := D.hG0_row4 E hE i ((near_mem d _).1 hi)
    refine le_trans (le_of_eq ?_) h
    congr 3
    refine (Fintype.sum_equiv (eqv d D.inp.A0) _ _ fun j => ?_).symm
    exact congrArg (fun z : ℂ => ‖z‖ ^ 4) (inv_at d D.inp.Q D.inp.y0 E _ _ _ _).symm
  hG0_defect E hE x' hx := by
    obtain ⟨x, rfl⟩ := exists_shift d x'
    have hx1 := hx
    rw [Finset.mem_sdiff, near_mem] at hx1
    have h := D.hG0_defect E hE x (Finset.mem_sdiff.2 ⟨hx1.1, fun h => hx1.2 ((mem_sh d).2 h)⟩)
    refine le_trans (le_of_eq ?_) h
    have key : ∀ (b b' : ℝ) (r r' z z' : ℂ), b' = b → r' = r → z' = z →
        ‖heatDefect b' D.inp.t r' z'‖ = ‖heatDefect b D.inp.t r z‖ := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
    exact key _ _ _ _ _ _ (shf_add d _ x) (shf_add d _ x) (inv_at d D.inp.Q D.inp.y0 E _ _ _ _)

lemma ext_sh (D : HeatEntryData L) : (dataSh d D).extCoords = sh d D.extCoords := by
  unfold HeatEntryData.extCoords
  rw [sh_sdiff]
  exact congrArg (· \ sh d D.inp.B) (near_sh d D.inp)

/-- **Translated context.** -/
def ctxSh (ctx : HeatExecCtx L) : HeatExecCtx L where
  D := dataSh d ctx.D
  ht_ok := ctx.ht_ok
  hpos := ctx.hpos
  hloc_score T' hT hcard y' E G' β α hβ hα hreal hdamp h1 h2 hM' i' hi := by
    obtain ⟨T, rfl⟩ := exists_sh d T'
    obtain ⟨y, rfl⟩ := exists_shf d y'
    change Matrix {x // x ∈ sh d ctx.D.inp.Q} {x // x ∈ sh d ctx.D.inp.Q} ℂ at G'
    obtain ⟨G, rfl⟩ := exists_shG d G'
    suffices key : ∀ (hM' : (regMat (cutBoxX (sh d ctx.D.inp.Q) (shf d y)
        (qFilter (sh d ctx.D.inp.Q) (sh d ctx.D.inp.A0 \ (sh d ctx.D.inp.B ∪ sh d T)))
        (qFilter (sh d ctx.D.inp.Q) (sh d ctx.D.inp.B)) (shG d G))
        (weightedGreenCol (cutBoxD (sh d ctx.D.inp.Q) (shf d y)) (qFilter (sh d ctx.D.inp.Q) (sh d ctx.D.inp.B))
          (shG d G)) β α).PosDef)
        (i : {x // x ∈ qFilter (sh d ctx.D.inp.Q) (sh d ctx.D.inp.A0 \ (sh d ctx.D.inp.B ∪ sh d T))}),
        2 * ctx.D.inp.t ^ (1 + ePar) ≤ rowScore (cutBoxX (sh d ctx.D.inp.Q) (shf d y)
          (qFilter (sh d ctx.D.inp.Q) (sh d ctx.D.inp.A0 \ (sh d ctx.D.inp.B ∪ sh d T)))
          (qFilter (sh d ctx.D.inp.Q) (sh d ctx.D.inp.B)) (shG d G))
          (weightedGreenCol (cutBoxD (sh d ctx.D.inp.Q) (shf d y)) (qFilter (sh d ctx.D.inp.Q) (sh d ctx.D.inp.B))
            (shG d G)) β α hM' i →
        ∃ b ∈ sh d ctx.D.inp.B, (torusL1Dist L i.1.1 b : ℝ) ≤ (1 / 2 : ℝ) * ctx.D.inp.t ^ (-4 : ℝ) from
      key hM' i' hi
    clear hi hM' i'
    rw [← sh_union, ← sh_sdiff]
    intro hM' i' hi
    obtain ⟨i, rfl⟩ := (eqvF d ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T))).surjective i'
    have hM := (reg_sh d ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T)) ctx.D.inp.B y G β α).1 hM'
    rw [score_sh d _ _ _ y G β α hM' hM] at hi
    obtain ⟨b, hb, hd⟩ := ctx.hloc_score T
      ((sh_subset d).1 (by rw [sh_sdiff]; exact hT)) (by rw [← card_sh d T]; exact hcard) y E G hβ hα
      (fun x hx hx0 => by
        have h := hreal (x + d) ((mem_sh d).2 hx) (by
          change x + d ∉ sh d ctx.D.inp.A0 \ sh d T
          rw [← sh_sdiff, mem_sh]; exact hx0)
        rwa [shf_add] at h)
      (fun x hx => by
        have h := hdamp (x + d) (by
          change x + d ∈ sh d ctx.D.inp.A0 \ sh d T
          rw [← sh_sdiff, mem_sh]; exact hx)
        rwa [shf_add] at h)
      (by
        have h := h1
        change cutSchrodingerMat L (sh d ctx.D.inp.Q) (shf d y) E * shG d G = 1 at h
        rwa [cutMat_sh, shG_mul, shG_eq_one] at h)
      (by
        have h := h2
        change shG d G * cutSchrodingerMat L (sh d ctx.D.inp.Q) (shf d y) E = 1 at h
        rwa [cutMat_sh, shG_mul, shG_eq_one] at h) hM i hi
    refine ⟨b + d, (mem_sh d).2 hb, ?_⟩
    rw [eqvF_val, eqv_val, l1_shift]
    exact hd
  htau_Jmax := ctx.htau_Jmax

end Ctx

end

end Anderson3D.PrefixRule
