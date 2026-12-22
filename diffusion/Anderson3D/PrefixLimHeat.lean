import Anderson3D.PrefixLimBox
import Anderson3D.PrefixRuleHeatStep

/-!
# One heat box near the limit: chart, operator, scores

A heat context lives on a torus and in a cut box which change with the horizon. All data are read in a chart `e : n ≃ Q` of the box by a
fixed finite type `n`.

* `M0 A y`, `mat_chart` : the box operator in the chart, a function of the adjacency table and of the potential.
* `scoreC mR mB y G β α` : the row scores as one explicit function of chart data; `scoreC_eq` : it is `safeRowScore`.
* `continuousAt_scoreC` : continuous wherever `G` is invertible, the core is damped, `β ≥ 0` and `α > 0`. No tie comes from the case
  distinction "positive definite" in the definition.
* `scoreC_mono`, `scoreC_nonneg` : the scores rise when `β` and `α` fall.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open scoped ComplexOrder
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.HeatExec Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics
open AndersonTools AndersonTools.Traces

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The box operator at energy `0` from the adjacency table and the potential. -/
def M0 (A : n → n → Bool) (y : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => (if i = j then y i else 0) - if A i j = true then 1 else 0

omit [Fintype n] in
lemma continuous_M0 (A : n → n → Bool) : Continuous (M0 A) := by
  refine continuous_matrix fun i j => ?_
  unfold M0
  simp only [Matrix.of_apply]
  refine Continuous.sub ?_ continuous_const
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

section Chart

variable {L : ℕ} [NeZero L] {Q : Finset (Torus3D L)}

/-- Adjacency table of a chart. -/
def adjC (e : n ≃ {z // z ∈ Q}) (i j : n) : Bool := decide (torusAdj L (e i).1 (e j).1)

omit [Fintype n] in
lemma mat_chart (e : n ≃ {z // z ∈ Q}) (y : Torus3D L → ℂ) (E : ℝ) :
    (cutSchrodingerMat L Q y E).submatrix e e = M0 (adjC e) (fun i => y (e i).1) - (E : ℂ) • 1 := by
  rw [cut_energy]
  congr 1
  ext i j
  rw [chart_apply]
  simp [M0, adjC]

end Chart

/-! ## Scores -/

/-- Scattering block, extended by zero to all rows. -/
def cX (mR mB : n → Bool) (y : n → ℂ) (G : Matrix n n ℂ) : Matrix n {b // mB b = true} ℂ := Matrix.of fun i b =>
  if mR i = true then (2 * Complex.I) * (Real.sqrt (-(y i).im) : ℂ) * G i b.1 * (Real.sqrt (-(y b.1).im) : ℂ) else 0

omit [Fintype n] [DecidableEq n] in
lemma cX_pos {mR : n → Bool} (mB : n → Bool) (y : n → ℂ) (G : Matrix n n ℂ) {i : n} (h : mR i = true) (b : {b // mB b = true}) :
    cX mR mB y G i b = (2 * Complex.I) * (Real.sqrt (-(y i).im) : ℂ) * G i b.1 * (Real.sqrt (-(y b.1).im) : ℂ) := ite_eq_left h

omit [Fintype n] [DecidableEq n] in
lemma cX_neg {mR : n → Bool} (mB : n → Bool) (y : n → ℂ) (G : Matrix n n ℂ) {i : n} (h : ¬ mR i = true) (b : {b // mB b = true}) :
    cX mR mB y G i b = 0 := ite_eq_right h

/-- Weighted columns of the core. -/
def cP (mB : n → Bool) (y : n → ℂ) (G : Matrix n n ℂ) : Matrix n {b // mB b = true} ℂ := Matrix.of fun i b =>
  G i b.1 * (Real.sqrt (-(y b.1).im) : ℂ)

/-- **Row scores in a chart.** -/
def scoreC (mR mB : n → Bool) (y : n → ℂ) (G : Matrix n n ℂ) (β α : ℝ) (i : n) : ℝ :=
  ((cX mR mB y G * (regMat (cX mR mB y G) (cP mB y G) β α)⁻¹ * (cX mR mB y G)ᴴ) i i).re

lemma cP_inj {mB : n → Bool} {y : n → ℂ} {G : Matrix n n ℂ} (hG : IsUnit G.det) (hy : ∀ b, mB b = true → 0 < -(y b).im)
    (v : {b // mB b = true} → ℂ) (h : cP mB y G *ᵥ v = 0) : v = 0 := by
  let w : n → ℂ := fun j => if h : mB j = true then (Real.sqrt (-(y j).im) : ℂ) * v ⟨j, h⟩ else 0
  have h1 : G *ᵥ w = cP mB y G *ᵥ v := by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j => mB j = true)) (fun j _ hj => by
      have : ¬ mB j = true := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp [w, this])]
    rw [Finset.sum_subtype (Finset.univ.filter fun j => mB j = true) (p := fun j => mB j = true) (by simp)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [w, dite_eq_left b.2, cP, Matrix.of_apply]
    ring
  rw [h] at h1
  have h2 : w = 0 := by
    have h3 : G⁻¹ *ᵥ (G *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
    rw [← h3, h1, Matrix.mulVec_zero]
  ext b
  have h3 := congrFun h2 b.1
  simp only [w, dite_eq_left b.2, Pi.zero_apply] at h3
  exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast (Real.sqrt_pos.2 (hy b.1 b.2)).ne')

lemma regC_posDef (mR : n → Bool) {mB : n → Bool} {y : n → ℂ} {G : Matrix n n ℂ} (hG : IsUnit G.det)
    (hy : ∀ b, mB b = true → 0 < -(y b).im) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) :
    (regMat (cX mR mB y G) (cP mB y G) β α).PosDef := regMat_posDef_of_P_inj _ _ hβ hα (cP_inj hG hy)

omit [Fintype n] [DecidableEq n] in
lemma continuous_cX (mR mB : n → Bool) : Continuous fun p : (n → ℂ) × Matrix n n ℂ => cX mR mB p.1 p.2 := by
  have hs : ∀ i : n, Continuous fun p : (n → ℂ) × Matrix n n ℂ => (Real.sqrt (-(p.1 i).im) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (Complex.continuous_im.comp
      ((continuous_apply i).comp continuous_fst)).neg)
  refine continuous_matrix fun i b => ?_
  unfold cX
  simp only [Matrix.of_apply]
  split_ifs
  · exact ((continuous_const.mul (hs i)).mul (continuous_snd.matrix_elem i b.1)).mul (hs b.1)
  · exact continuous_const

omit [Fintype n] [DecidableEq n] in
lemma continuous_cP (mB : n → Bool) : Continuous fun p : (n → ℂ) × Matrix n n ℂ => cP mB p.1 p.2 := by
  refine continuous_matrix fun i b => ?_
  unfold cP
  simp only [Matrix.of_apply]
  exact (continuous_snd.matrix_elem i b.1).mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (Complex.continuous_im.comp ((continuous_apply b.1).comp continuous_fst)).neg))

omit [Fintype n] [DecidableEq n] in
lemma contAt_sandwich {Y B : Type*} [TopologicalSpace Y] [Fintype B] {Z : Y → Matrix n B ℂ} {M : Y → Matrix B B ℂ} {y : Y}
    (hZ : ContinuousAt Z y) (hM : ContinuousAt M y) (i : n) : ContinuousAt (fun p => ((Z p * M p * (Z p)ᴴ) i i).re) y := by
  have h2 : Continuous fun q : Matrix n B ℂ × Matrix B B ℂ => ((q.1 * q.2 * q.1ᴴ) i i).re :=
    Complex.continuous_re.comp (((continuous_fst.matrix_mul continuous_snd).matrix_mul
      continuous_fst.matrix_conjTranspose).matrix_elem i i)
  exact ContinuousAt.comp (f := fun p => (Z p, M p)) (g := fun q : Matrix n B ℂ × Matrix B B ℂ => ((q.1 * q.2 * q.1ᴴ) i i).re)
    h2.continuousAt (hZ.prodMk hM)

/-- **The scores are continuous**, also at `β = 0`. -/
theorem continuousAt_scoreC (mR mB : n → Bool) {y : n → ℂ} {G : Matrix n n ℂ} (hG : IsUnit G.det)
    (hy : ∀ b, mB b = true → 0 < -(y b).im) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) :
    ContinuousAt (fun p : ((n → ℂ) × Matrix n n ℂ) × (ℝ × ℝ) => scoreC mR mB p.1.1 p.1.2 p.2.1 p.2.2) ((y, G), (β, α)) := by
  have hX := (continuous_cX mR mB).comp (continuous_fst (X := (n → ℂ) × Matrix n n ℂ) (Y := ℝ × ℝ))
  have hP := (continuous_cP mB).comp (continuous_fst (X := (n → ℂ) × Matrix n n ℂ) (Y := ℝ × ℝ))
  have hM : Continuous fun p : ((n → ℂ) × Matrix n n ℂ) × (ℝ × ℝ) =>
      regMat (cX mR mB p.1.1 p.1.2) (cP mB p.1.1 p.1.2) p.2.1 p.2.2 := by
    unfold regMat
    exact ((hX.matrix_conjTranspose.matrix_mul hX).add
      ((Complex.continuous_ofReal.comp continuous_snd.fst).smul continuous_const)).add
      ((Complex.continuous_ofReal.comp continuous_snd.snd).smul (hP.matrix_conjTranspose.matrix_mul hP))
  have hI := (continuousAt_matrix_inv ((Matrix.isUnit_iff_isUnit_det _).1 (regC_posDef mR hG hy hβ hα).isUnit)).comp
    (f := fun p : ((n → ℂ) × Matrix n n ℂ) × (ℝ × ℝ) => regMat (cX mR mB p.1.1 p.1.2) (cP mB p.1.1 p.1.2) p.2.1 p.2.2)
    (x := ((y, G), (β, α))) hM.continuousAt
  exact continuousAt_pi.2 fun i => contAt_sandwich hX.continuousAt hI i

lemma scoreC_eq_row {mR mB : n → Bool} {y : n → ℂ} {G : Matrix n n ℂ} {β α : ℝ}
    (hM : (regMat (cX mR mB y G) (cP mB y G) β α).PosDef) (i : n) :
    scoreC mR mB y G β α i = rowScore (cX mR mB y G) (cP mB y G) β α hM i := by
  unfold scoreC
  rw [← PrefixRule.rowScore_entry _ _ _ _ hM, Complex.ofReal_re]

/-- The scores rise when the parameters fall. -/
theorem scoreC_mono (mR : n → Bool) {mB : n → Bool} {y : n → ℂ} {G : Matrix n n ℂ} (hG : IsUnit G.det)
    (hy : ∀ b, mB b = true → 0 < -(y b).im) {β β' α α' : ℝ} (hβ : 0 ≤ β) (hββ : β ≤ β') (hα : 0 < α) (hαα : α ≤ α') (i : n) :
    scoreC mR mB y G β' α' i ≤ scoreC mR mB y G β α i := by
  rw [scoreC_eq_row (regC_posDef mR hG hy (hβ.trans hββ) (hα.trans_le hαα)), scoreC_eq_row (regC_posDef mR hG hy hβ hα)]
  have h := rowScore_le_div (cX mR mB y G) (cP mB y G) (r := 1) one_pos le_rfl (by rwa [one_mul]) (by rwa [one_mul])
    (regC_posDef mR hG hy (hβ.trans hββ) (hα.trans_le hαα)) (regC_posDef mR hG hy hβ hα) i
  rwa [div_one] at h

/-- Rows outside the survivors have score `0`. -/
lemma scoreC_zero {mR mB : n → Bool} {y : n → ℂ} {G : Matrix n n ℂ} {β α : ℝ} {i : n} (h : ¬ mR i = true) :
    scoreC mR mB y G β α i = 0 := by
  have h1 : ∀ b, cX mR mB y G i b = 0 := fun b => cX_neg _ _ _ h b
  unfold scoreC
  rw [Matrix.mul_apply]
  simp [Matrix.mul_apply, h1]

/-! ## The scores of a heat context -/

section Ctx

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L) (e : n ≃ {z // z ∈ ctx.D.inp.Q})

/-- Table of a set of sites. -/
def tabC {L : ℕ} [NeZero L] {Q : Finset (Torus3D L)} (e : n ≃ {z // z ∈ Q}) (S : Finset (Torus3D L)) (i : n) : Bool :=
  decide ((e i).1 ∈ S)

/-- Core sites in the chart. -/
def coreEquiv {L : ℕ} [NeZero L] {Q : Finset (Torus3D L)} (e : n ≃ {z // z ∈ Q}) (S : Finset (Torus3D L)) :
    {b // tabC e S b = true} ≃ {x // x ∈ qFilter Q S} :=
  e.subtypeEquiv fun b => by simp [tabC, qFilter]

lemma reg_chart {Q : Finset (Torus3D L)} (e : n ≃ {z // z ∈ Q}) (R B : Finset (Torus3D L)) (y : Torus3D L → ℂ)
    (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) (β α : ℝ) :
    (regMat (cutBoxX Q y (qFilter Q R) (qFilter Q B) G) (weightedGreenCol (cutBoxD Q y) (qFilter Q B) G) β α).submatrix
      (coreEquiv e B) (coreEquiv e B) =
    regMat (cX (tabC e R) (tabC e B) (fun i => y (e i).1) (G.submatrix e e)) (cP (tabC e B) (fun i => y (e i).1) (G.submatrix e e))
      β α := by
  classical
  ext a b
  simp only [regMat, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg _ ?_)
  · let F : {x // x ∈ Q} → ℂ := fun x =>
      star ((2 * Complex.I) * (Real.sqrt (cutBoxD Q y x) : ℂ) * G x (e a.1) * (Real.sqrt (cutBoxD Q y (e a.1)) : ℂ)) *
        ((2 * Complex.I) * (Real.sqrt (cutBoxD Q y x) : ℂ) * G x (e b.1) * (Real.sqrt (cutBoxD Q y (e b.1)) : ℂ))
    calc _ = ∑ x : {x // x ∈ qFilter Q R}, F x.1 := rfl
      _ = ∑ x ∈ qFilter Q R, F x := Finset.sum_coe_sort _ F
      _ = ∑ x, if x.1 ∈ R then F x else 0 := by unfold qFilter; rw [Finset.sum_filter]
      _ = ∑ i, if (e i).1 ∈ R then F (e i) else 0 := (Equiv.sum_comp e fun x => if x.1 ∈ R then F x else 0).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by
        by_cases h : (e i).1 ∈ R
        · have h5 : tabC e R i = true := decide_eq_true h
          rw [ite_eq_left h, cX_pos _ _ _ h5, cX_pos _ _ _ h5]; rfl
        · rw [ite_eq_right h, cX_neg _ _ _ (show ¬ tabC e R i = true from fun h' => h (of_decide_eq_true h')), star_zero, zero_mul]
  · simp only [Matrix.one_apply, (coreEquiv e B).injective.eq_iff]
  · exact (Equiv.sum_comp e fun x => star (G x (e a.1) * (Real.sqrt (cutBoxD Q y (e a.1)) : ℂ)) *
      (G x (e b.1) * (Real.sqrt (cutBoxD Q y (e b.1)) : ℂ))).symm

/-- **The scores of the run are the scores in the chart.** -/
theorem score_chart (T : Finset (Torus3D L)) (y : Torus3D L → ℂ) (G : Matrix {x // x ∈ ctx.D.inp.Q} {x // x ∈ ctx.D.inp.Q} ℂ)
    {β α : ℝ} (hG : IsUnit (G.submatrix e e).det) (hy : ∀ b ∈ ctx.D.inp.B, 0 < -(y b).im) (hβ : 0 ≤ β) (hα : 0 < α) (i : n) :
    ctx.safeRowScore T y G β α (e i) =
      scoreC (tabC e (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T))) (tabC e ctx.D.inp.B) (fun i => y (e i).1) (G.submatrix e e) β α i := by
  classical
  set R := ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T) with hR
  have h1 := regC_posDef (tabC e R) (mB := tabC e ctx.D.inp.B) (y := fun i => y (e i).1) hG
    (fun b hb => hy _ (of_decide_eq_true hb)) hβ hα
  have h2 := reg_chart e R ctx.D.inp.B y G β α
  have hM : (regMat (cutBoxX ctx.D.inp.Q y (qFilter ctx.D.inp.Q R) (qFilter ctx.D.inp.Q ctx.D.inp.B) G)
      (weightedGreenCol (cutBoxD ctx.D.inp.Q y) (qFilter ctx.D.inp.Q ctx.D.inp.B) G) β α).PosDef := by
    rw [← h2] at h1
    have h3 := h1.submatrix (coreEquiv e ctx.D.inp.B).symm.injective
    rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h3
  unfold HeatExecCtx.safeRowScore
  dsimp only
  rw [dite_eq_left hM]
  by_cases hi : (e i).1 ∈ R
  · have hi' : e i ∈ qFilter ctx.D.inp.Q R := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [dite_eq_left hi']
    have h3 := PrefixRule.rowScore_entry _ _ β α hM ⟨e i, hi'⟩
    rw [← Complex.ofReal_re (rowScore _ _ β α hM _), h3]
    unfold scoreC
    rw [← h2, Matrix.inv_submatrix_equiv]
    refine congrArg Complex.re ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (coreEquiv e ctx.D.inp.B)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h5 : tabC e R i = true := decide_eq_true hi
    have h4 : ∀ b, cX (tabC e R) (tabC e ctx.D.inp.B) (fun i => y (e i).1) (G.submatrix e e) i b =
        cutBoxX ctx.D.inp.Q y (qFilter ctx.D.inp.Q R) (qFilter ctx.D.inp.Q ctx.D.inp.B) G ⟨e i, hi'⟩ (coreEquiv e ctx.D.inp.B b) :=
      fun b => cX_pos _ _ _ h5 b
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, h4]
    refine congrArg₂ (· * ·) ?_ rfl
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (coreEquiv e ctx.D.inp.B)]
    exact Finset.sum_congr rfl fun c _ => by rw [h4]; rfl
  · have hi' : e i ∉ qFilter ctx.D.inp.Q R := fun h => hi (Finset.mem_filter.1 h).2
    rw [dite_eq_right hi', scoreC_zero (by simp [tabC, hi])]

end Ctx

end

end Anderson3D.PrefixLim
