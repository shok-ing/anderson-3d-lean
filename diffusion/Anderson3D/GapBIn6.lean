import Anderson3D.RunRules
import Anderson3D.GapBIn5
import Anderson3D.GapB6

/-!
# Part B inputs, section 6: cell reconstruction for completed branches

For a completed branch state `r` of the concrete heat run, `exitRegion r` is the part of its cell that
the branch is responsible for: the whole cell at the last level, and the cell without the closed child
intervals otherwise.  (On an excluded child interval the inverse after the core step is not bounded by
`α⁻¹`, so a statement on the whole cell is not available.)

* `extChange r E`  : the change of the inverse by the exterior heats at energy `E`, on the surviving
  sites `A₀ \ (B ∪ T_ext)`, zero elsewhere.
* `coreChange r E` : the change of the inverse by the installation of the core at energy `E`.
* `ExteriorBounds r C` : the five bounds (2) of the statement for `extChange` at the representative.
* `completed_exit_success` : a completed branch with these five bounds satisfies
  `HeatClearingSuccessBounds` at every energy of `exitRegion`.  Everything else (positivity and score
  cap at the representative, and the transfer over the cell) is proved from `RichInvariant`.
-/

namespace Anderson3D.GapBIn

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay
open AndersonTools.Traces

noncomputable section

variable {L : ℕ} [NeZero L] {ctx : HeatExecCtx L}

/-- Surviving active sites of a branch state. -/
def survivors (r : RichHeatState ctx) : Finset (Torus3D L) :=
  ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)

lemma survivors_sub_Q (r : RichHeatState ctx) {i : Torus3D L} (hi : i ∈ survivors r) :
    i ∈ ctx.D.inp.Q := ctx.D.inp.hA0_sub_Q (Finset.mem_sdiff.mp hi).1

/-- The energies a completed branch is responsible for. -/
def exitRegion (r : RichHeatState ctx) : Set ℝ :=
  {E | E ∈ Icc r.cellLo r.cellHi ∧
    ∀ e, r.exitExcl = some e → ∀ idx p, e idx = some p → E ∉ Icc p.1 p.2}

/-- Inverse on the cut box with the state's potential. -/
def preInv (r : RichHeatState ctx) (E : ℝ) : Matrix {x // x ∈ ctx.D.inp.Q} {x // x ∈ ctx.D.inp.Q} ℂ :=
  (cutSchrodingerMat L ctx.D.inp.Q r.yCur E)⁻¹

/-- Inverse on the cut box with the entry potential. -/
def entryInv (ctx : HeatExecCtx L) (E : ℝ) : Matrix {x // x ∈ ctx.D.inp.Q} {x // x ∈ ctx.D.inp.Q} ℂ :=
  (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E)⁻¹

/-- Inverse on the cut box after the installation of the core. -/
def postInv (r : RichHeatState ctx) (E : ℝ) : Matrix {x // x ∈ ctx.D.inp.Q} {x // x ∈ ctx.D.inp.Q} ℂ :=
  (cutSchrodingerMat L ctx.D.inp.Q (ctx.ySharpOf r.yCur) E)⁻¹

/-- Exterior change at energy `E`, on the survivors. -/
def extChange (r : RichHeatState ctx) (E : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ := fun i j =>
  if h : i ∈ survivors r ∧ j ∈ survivors r then
    preInv r E ⟨i, survivors_sub_Q r h.1⟩ ⟨j, survivors_sub_Q r h.2⟩ -
      entryInv ctx E ⟨i, survivors_sub_Q r h.1⟩ ⟨j, survivors_sub_Q r h.2⟩
  else 0

/-- Core change at energy `E`. -/
def coreChange (r : RichHeatState ctx) (E : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ := fun i j =>
  if hi : i ∈ ctx.D.inp.Q then if hj : j ∈ ctx.D.inp.Q then
    (postInv r E - preInv r E) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- On the survivors the two changes add up to the full change of the inverse. -/
lemma extChange_add_coreChange (r : RichHeatState ctx) (E : ℝ) {i j : Torus3D L}
    (hi : i ∈ survivors r) (hj : j ∈ survivors r) :
    extChange r E i j + coreChange r E i j =
      postInv r E ⟨i, survivors_sub_Q r hi⟩ ⟨j, survivors_sub_Q r hj⟩ -
        entryInv ctx E ⟨i, survivors_sub_Q r hi⟩ ⟨j, survivors_sub_Q r hj⟩ := by
  unfold extChange coreChange
  rw [dite_eq_left ⟨hi, hj⟩, dite_eq_left (survivors_sub_Q r hi), dite_eq_left (survivors_sub_Q r hj),
    Matrix.sub_apply]
  ring

/-- The five bounds (2) for the exterior change at the representative. -/
structure ExteriorBounds (r : RichHeatState ctx) (C : ℝ) : Prop where
  sp : ∀ i ∈ ctx.D.inp.A0, ∀ j ∈ ctx.D.inp.A0,
    (1 + (torusL1Dist L i j : ℝ)) ^ betaPar * ‖extChange r r.E_cur i j‖ ≤ C * ctx.D.inp.t ^ (sPar / 2)
  l2 : ∀ i ∈ ctx.D.inp.A0,
    Real.sqrt (ctx.D.inp.t * ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ 2) ≤
      C * ctx.D.inp.t ^ (sPar / 2)
  l4 : ∀ i ∈ ctx.D.inp.A0,
    Real.sqrt (Real.sqrt (ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ 4)) ≤
      C * ctx.D.inp.t ^ (sPar / 2) * ctx.D.inp.t ^ ((1 + deltaPar) / 4)
  hs : ctx.D.inp.t * ∑ i ∈ ctx.D.inp.A0, ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ 2 ≤
    C * ctx.D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar))
  diag : ∃ a b₀ : Torus3D L → ℂ, (∀ i ∈ ctx.D.inp.A0, extChange r r.E_cur i i = a i + b₀ i) ∧
    (∑ i ∈ ctx.D.inp.A0, ‖a i‖ ^ 2 ≤ C * ctx.D.inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar)) ∧
    (∀ i ∈ ctx.D.inp.A0, ‖b₀ i‖ ≤ C * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar))

/-- The definite test for these bounds: thresholds divided by `κ`, and for the diagonal the excess over `5/4` of
the second threshold. -/
structure ExtTest (r : RichHeatState ctx) (C : ℝ) : Prop where
  sp : ∀ i ∈ ctx.D.inp.A0, ∀ j ∈ ctx.D.inp.A0,
    ctx.D.inp.κ.val * ((1 + (torusL1Dist L i j : ℝ)) ^ betaPar * ‖extChange r r.E_cur i j‖) ≤ C * ctx.D.inp.t ^ (sPar / 2)
  l2 : ∀ i ∈ ctx.D.inp.A0,
    ctx.D.inp.κ.val * Real.sqrt (ctx.D.inp.t * ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ 2) ≤
      C * ctx.D.inp.t ^ (sPar / 2)
  l4 : ∀ i ∈ ctx.D.inp.A0,
    ctx.D.inp.κ.val * Real.sqrt (Real.sqrt (ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ 4)) ≤
      C * ctx.D.inp.t ^ (sPar / 2) * ctx.D.inp.t ^ ((1 + deltaPar) / 4)
  hs : ctx.D.inp.κ.val * (ctx.D.inp.t * ∑ i ∈ ctx.D.inp.A0, ∑ j ∈ ctx.D.inp.A0, ‖extChange r r.E_cur i j‖ ^ 2) ≤
    C * ctx.D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar))
  diag : ctx.D.inp.κ.val * ∑ i ∈ ctx.D.inp.A0,
      max (‖extChange r r.E_cur i i‖ - 5 / 4 * C * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)) 0 ^ 2 ≤
    C * ctx.D.inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar)

/-- Splitting a complex number according to a sum of two bounds. -/
lemma split_bound {z : ℂ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ‖z‖ ≤ p + q) :
    ∃ x y : ℂ, z = x + y ∧ ‖x‖ ≤ p ∧ ‖y‖ ≤ q := by
  rcases eq_or_lt_of_le (add_nonneg hp hq) with h0 | h0
  · rw [← h0] at h
    exact ⟨0, 0, by rw [norm_le_zero_iff.mp h, add_zero], by rwa [norm_zero], by rwa [norm_zero]⟩
  · have hz : ‖z‖ / (p + q) ≤ 1 := (div_le_one h0).mpr h
    have hn : ∀ x : ℝ, 0 ≤ x → ‖z * ((x / (p + q) : ℝ) : ℂ)‖ ≤ x := fun x hx => by
      rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hx h0.le)]
      calc ‖z‖ * (x / (p + q)) = ‖z‖ / (p + q) * x := by ring
        _ ≤ 1 * x := mul_le_mul_of_nonneg_right hz hx
        _ = x := one_mul x
    refine ⟨z * ((p / (p + q) : ℝ) : ℂ), z * ((q / (p + q) : ℝ) : ℂ), ?_, hn p hp, hn q hq⟩
    rw [← mul_add, ← Complex.ofReal_add, ← add_div, div_self h0.ne', Complex.ofReal_one, mul_one]

/-- The test gives the bounds with `5/4 C`. -/
theorem ExtTest.bounds {r : RichHeatState ctx} {C : ℝ} (hC : 0 ≤ C) (h : ExtTest r C) :
    ExteriorBounds r (5 / 4 * C) := by
  have ht0 := ctx.D.inp.ht_pos
  have up : ∀ {x y : ℝ}, 0 ≤ x → ctx.D.inp.κ.val * x ≤ C * y → x ≤ 5 / 4 * C * y := fun hx h => by
    have h1 := mul_le_mul_of_nonneg_right ctx.D.inp.κ.lo hx
    linarith only [h1, h, hx]
  have hq : 0 ≤ 5 / 4 * C * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar) := by positivity
  choose x y hxy hx hy using fun i => split_bound (z := extChange r r.E_cur i i)
    (le_max_right (‖extChange r r.E_cur i i‖ - 5 / 4 * C * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)) 0) hq
    (by linarith only [le_max_left (‖extChange r r.E_cur i i‖ - 5 / 4 * C * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)) 0])
  refine ⟨fun i hi j hj => up (by positivity) (h.sp i hi j hj), fun i hi => up (by positivity) (h.l2 i hi),
    fun i hi => ?_, up (by positivity) h.hs, x, y, fun i _ => hxy i, ?_, fun i _ => hy i⟩
  · rw [mul_assoc]
    exact up (by positivity) ((h.l4 i hi).trans_eq (mul_assoc _ _ _))
  · exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans
      (up (by positivity) h.diag)

/-- The bounds with `C` give the test. -/
theorem ExteriorBounds.test {r : RichHeatState ctx} {C : ℝ} (hC : 0 ≤ C) (h : ExteriorBounds r C) : ExtTest r C := by
  have ht0 := ctx.D.inp.ht_pos
  obtain ⟨a, b, h1, h2, h3⟩ := h.diag
  have up : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → ctx.D.inp.κ.val * x ≤ y := fun hx h => (ctx.D.inp.κ.mul_le hx).trans h
  refine ⟨fun i hi j hj => up (by positivity) (h.sp i hi j hj), fun i hi => up (by positivity) (h.l2 i hi),
    fun i hi => up (by positivity) (h.l4 i hi), up (by positivity) h.hs,
    up (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_trans (Finset.sum_le_sum fun i hi => ?_) h2)⟩
  have hq : 0 ≤ C * ctx.D.inp.t ^ ((31 / 100 : ℝ) * deltaPar) := by positivity
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (norm_nonneg _)) 2
  rw [h1 i hi]
  linarith only [norm_add_le (a i) (b i), h3 i hi, hq]

/-! ## Scattering matrix of an inverse on the cut box -/

/-- A matrix with `Sᴴ S = 1` has operator norm at most `1`. -/
lemma opNormLe_one_of_isometry {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : Sᴴ * S = 1) : OpNormLe S 1 := ⟨zero_le_one, fun v => by
  rw [one_mul, Traces.vecNorm, Traces.vecNorm]
  refine le_of_eq (congrArg Real.sqrt ?_)
  have hstar : star (S *ᵥ v) = star v ᵥ* Sᴴ := by
    ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have h1 : star (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = star v ⬝ᵥ v := by
    rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hS, Matrix.vecMul_one]
  have hre := congrArg Complex.re h1
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre⟩

/-- The scattering matrix and the weighted columns only see the potential on their index set. -/
lemma scattering_congr {Q : Finset (Torus3D L)} {y y' : Torus3D L → ℂ} {A : Finset {x // x ∈ Q}}
    (h : ∀ x ∈ A, y x.1 = y' x.1) (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) :
    scatteringMat (cutBoxD Q y) A G = scatteringMat (cutBoxD Q y') A G ∧
    weightedGreenCol (cutBoxD Q y) A G = weightedGreenCol (cutBoxD Q y') A G := by
  have hD : ∀ x : {i // i ∈ A}, cutBoxD Q y x.1 = cutBoxD Q y' x.1 := fun x => by
    unfold cutBoxD; rw [h x.1 x.2]
  refine ⟨?_, ?_⟩
  · unfold scatteringMat; simp only [hD]
  · funext i j; unfold weightedGreenCol; rw [hD j]

/-! ## Cell reconstruction -/

section Cell

variable {r : RichHeatState ctx}

lemma preInv_E_cur (hr : RichInvariant ctx r) (hnd : r.status ≠ .deadBranch) :
    preInv r r.E_cur = r.G_full := Matrix.inv_eq_right_inv (hr.hinv hnd).1

/-- Tau of a completed branch. -/
lemma completed_tau (hr : RichInvariant ctx r) (hc : r.status = .completed) :
    r.tau = scheduleTau ctx.D.inp.t (r.level + 1) := by
  rcases hr.hcomp_exit hc with ⟨_, h1, h2⟩ | ⟨_, h2, _⟩
  · rw [h2, h1]
  · exact h2

/-- `ySharpOf` is the state's potential plus a potential supported on the core. -/
lemma cutSchrodingerMat_ySharp (r : RichHeatState ctx) (E : ℝ) :
    cutSchrodingerMat L ctx.D.inp.Q r.yCur E +
      Matrix.diagonal (fun i : {x // x ∈ ctx.D.inp.Q} => ctx.ySharpOf r.yCur i.1 - r.yCur i.1) =
    cutSchrodingerMat L ctx.D.inp.Q (ctx.ySharpOf r.yCur) E := by
  ext u v
  simp only [Matrix.add_apply, cutSchrodingerMat, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte]; ring
  · simp [huv]

/-- Inverse identities and the bound (9) after the core step, on the exit region. -/
lemma postInv_spec (hr : RichInvariant ctx r) (hc : r.status = .completed) {E : ℝ}
    (hE : E ∈ exitRegion r) :
    cutSchrodingerMat L ctx.D.inp.Q (ctx.ySharpOf r.yCur) E * postInv r E = 1 ∧
    postInv r E * cutSchrodingerMat L ctx.D.inp.Q (ctx.ySharpOf r.yCur) E = 1 ∧
    (postInv r E)ᵀ = postInv r E ∧ OpNormLe (postInv r E) (r.rho0 * r.tau)⁻¹ := by
  have hnd : r.status ≠ .deadBranch := by rw [hc]; decide
  obtain ⟨idx, hidx⟩ := hr.hinit_cell hnd
  have hic := ctx.initCells_spec.1 idx _ hidx
  have hcs := hr.hcell_sub hnd
  have hys := hr.ySharp_props ctx
  have hlo : ctx.D.E_lo ≤ r.cellLo := hic.1.trans hcs.1
  have hhi : r.cellHi ≤ ctx.D.E_hi := hcs.2.2.1.trans hic.2.2.1
  have hap := cutBox_apriori_exp_bound ctx.D ctx.ht_ok.1 r.T_ext hr.hT_sub hr.hT_card hr.hT_loc true
    (ctx.ySharpOf r.yCur) hys.1 (fun x hxQ hx => hys.2.1 x hxQ (by simpa using hx))
    (fun x hx => hys.2.2 x (by simpa using hx)) ⟨hlo.trans hE.1.1, hE.1.2.trans hhi⟩
  refine ⟨hap.1, hap.2.1, hap.2.2.1, ?_⟩
  have hα : 0 < r.rho0 * r.tau := mul_pos hr.hparams.1 hr.hparams.2.2.2.1
  rcases hr.hcomp_exit hc with ⟨_, _, h2⟩ | ⟨_, _, h3⟩
  · refine opNormLe_mono hap.2.2.2 ?_
    have hJ : r.tau ≤ Real.exp (-2 * ctx.D.inp.t ^ (-(106 / 100 : ℝ))) := by
      rw [h2]; exact ctx.htau_Jmax
    have hx : 0 ≤ ctx.D.inp.t ^ (-(106 / 100 : ℝ)) := Real.rpow_nonneg ctx.D.inp.ht_pos.le _
    have h1 : r.rho0 * r.tau ≤ Real.exp (-(ctx.D.inp.t ^ (-(106 / 100 : ℝ)))) :=
      (mul_le_of_le_one_left hr.hparams.2.2.2.1.le hr.hparams.2.1).trans
        (hJ.trans (Real.exp_le_exp.mpr (by linarith only [hx])))
    rw [Real.exp_neg] at h1
    exact (le_inv_comm₀ hα (Real.exp_pos _)).mp h1
  · exact (ctx.childSubdivAt_spec r.T_ext r.yCur hr.hT_sub hr.hT_card hr.hT_loc hys.1 hys.2.1 hys.2.2
      hlo hcs.2.1 hhi hα).2.2 E hE.1 (hE.2 _ h3)

/-- Scattering bounds after the core step. -/
lemma postInv_scattering (hr : RichInvariant ctx r) (hc : r.status = .completed) {E : ℝ}
    (hE : E ∈ exitRegion r) :
    OpNormLe (scatteringMat (cutBoxD ctx.D.inp.Q r.yCur)
      (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))) (postInv r E)) 1 ∧
    OpNormLe (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur)
      (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))) (postInv r E))
      (Real.sqrt (r.rho0 * r.tau)⁻¹) := by
  have hG := postInv_spec hr hc hE
  have hys := hr.ySharp_props ctx
  have hsame : ∀ x ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)),
      r.yCur x.1 = ctx.ySharpOf r.yCur x.1 := fun x hx => by
    have hxB : x.1 ∉ ctx.D.inp.B := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).2).2 (Finset.mem_union_left _ h)
    unfold HeatExecCtx.ySharpOf; rw [ite_eq_right hxB]
  rw [(scattering_congr hsame (postInv r E)).1, (scattering_congr hsame (postInv r E)).2]
  have hD_nn : ∀ w : {a // a ∈ ctx.D.inp.Q}, 0 ≤ cutBoxD ctx.D.inp.Q (ctx.ySharpOf r.yCur) w := fun w => by
    unfold cutBoxD; by_cases hw : w.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)
    · exact le_trans (mul_nonneg ctx.D.hcD_pos.le ctx.D.inp.ht_pos.le) (hys.2.2 w.1 hw)
    · rw [hys.2.1 w.1 w.2 hw, neg_zero]
  have hD_supp : ∀ w ∉ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)),
      cutBoxD ctx.D.inp.Q (ctx.ySharpOf r.yCur) w = 0 := fun w hw => by
    unfold cutBoxD; rw [hys.2.1 w.1 w.2 (by simpa [qFilter] using hw), neg_zero]
  have h1 := hG.1; have h2 := hG.2.1
  rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at h1 h2
  have hpkg := scattering_eq5_package (cutBoxH0 ctx.D.inp.Q (ctx.ySharpOf r.yCur))
    (cutBoxH0_transpose ctx.D.inp.Q (ctx.ySharpOf r.yCur)) (cutBoxD ctx.D.inp.Q (ctx.ySharpOf r.yCur))
    hD_nn _ hD_supp E (postInv r E) h1 h2
  exact ⟨opNormLe_one_of_isometry hpkg.2.1, hpkg.2.2.2.2.2.2.1 _ hG.2.2.2⟩

/-- Motion (7) of the two inverses over the cell, from the representative. -/
lemma preInv_motion (hr : RichInvariant ctx r) (hc : r.status = .completed) {E : ℝ}
    (hE : E ∈ Icc r.cellLo r.cellHi) :
    cutSchrodingerMat L ctx.D.inp.Q r.yCur E * preInv r E = 1 ∧
    preInv r E * cutSchrodingerMat L ctx.D.inp.Q r.yCur E = 1 ∧
    OpNormLe (preInv r E) (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) ∧
    OpNormLe (submat (preInv r E - preInv r r.E_cur) (qFilter ctx.D.inp.Q ctx.D.inp.A0)
      (qFilter ctx.D.inp.Q ctx.D.inp.A0)) (ctx.D.inp.t ^ (5500 : ℕ)) ∧
    OpNormLe (submat (entryInv ctx E - entryInv ctx r.E_cur) (qFilter ctx.D.inp.Q ctx.D.inp.A0)
      (qFilter ctx.D.inp.Q ctx.D.inp.A0)) (ctx.D.inp.t ^ (5500 : ℕ)) := by
  have hnd : r.status ≠ .deadBranch := by rw [hc]; decide
  obtain ⟨idx, hidx⟩ := hr.hinit_cell hnd
  obtain ⟨hi1, _, hi3, hi4, hi5, _, ⟨C_G0, hC0, hρC, hop⟩, hosc⟩ := ctx.initCells_spec.1 idx _ hidx
  have hcs := hr.hcell_sub hnd
  have hE0 : r.E_cur ∈ Icc r.initLo r.initHi :=
    ⟨hcs.1.trans hcs.2.2.2.2.1, hcs.2.2.2.2.2.trans hcs.2.2.1⟩
  have hE1 : E ∈ Icc r.initLo r.initHi := ⟨hcs.1.trans hE.1, hE.2.trans hcs.2.2.1⟩
  have hinv : (cutSchrodingerMat L ctx.D.inp.Q r.yCur r.E_cur)⁻¹ = r.G_full := preInv_E_cur hr hnd
  have hw := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok r.T_ext hr.hT_sub hr.hT_card hr.hT_loc r.yCur
    hr.hy_out (fun x hx => (hr.hy_T x hx).1) (fun x hx => (hr.hy_T x hx).2) hi1 hi3 hi4 hi5 hC0 hρC
    hop hosc hE0 hE1 (by rw [hinv]; exact hr.hP1 (Or.inr hc))
  exact ⟨hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2,
    opNormLe_mono (hosc _ hE0 _ hE1)
      (pow_le_pow_of_le_one ctx.D.inp.ht_pos.le ctx.ht1 (by norm_num))⟩

/-- Transfer of the exterior change over the cell. -/
lemma extChange_transfer (hr : RichInvariant ctx r) (hc : r.status = .completed) {E : ℝ}
    (hE : E ∈ Icc r.cellLo r.cellHi) (i j : Torus3D L) :
    ‖extChange r E i j - extChange r r.E_cur i j‖ ≤ 2 * ctx.D.inp.t ^ (5500 : ℕ) := by
  by_cases h : i ∈ survivors r ∧ j ∈ survivors r
  · have hm := preInv_motion hr hc hE
    unfold extChange; rw [dite_eq_left h, dite_eq_left h]
    exact woodbury_entry_transfer_of_opNormLe ctx.D.inp _ _ _ _ hm.2.2.2.1 hm.2.2.2.2
      (Finset.mem_sdiff.mp h.1).1 (Finset.mem_sdiff.mp h.2).1
  · unfold extChange; rw [dite_eq_right h, dite_eq_right h, sub_zero, norm_zero]
    exact mul_nonneg zero_le_two (pow_nonneg ctx.D.inp.ht_pos.le _)

/-- **Completed branch, cell reconstruction.** Given the five bounds (2) at the representative, a
completed state satisfies `HeatClearingSuccessBounds` at every energy of its exit region. -/
theorem completed_exit_success (hr : RichInvariant ctx r) (hc : r.status = .completed)
    (hcard : (r.T_ext.card : ℝ) < ctx.D.inp.t ^ (-(1 + ehPar))) {C : ℝ} (hC : 0 ≤ C)
    (hb : ExteriorBounds r C) {E : ℝ} (hE : E ∈ exitRegion r) :
    HeatClearingSuccessBounds L ctx.D.inp r.T_ext (extChange r E) (coreChange r E)
      (max (2 * C + 8) (10000 / (min ctx.D.c_D 1) ^ 4)) := by
  have hnd : r.status ≠ .deadBranch := by rw [hc]; decide
  have ht0 := ctx.D.inp.ht_pos
  have hy := hr.y_props ctx
  have hcs := hr.hcell_sub hnd
  have hτ := completed_tau hr hc
  have hα : 0 < r.rho0 * r.tau := mul_pos hr.hparams.1 hr.hparams.2.2.2.1
  have hτ1 : r.tau ≤ 1 := by
    rw [hτ, scheduleTau_eq_pow ctx.D.inp.t (r.level + 1) (by omega)]
    exact pow_le_one₀ ht0.le ctx.ht1
  have hT_disjB : ∀ x ∈ ctx.D.inp.B, x ∉ r.T_ext := fun x hxB hxT =>
    (Finset.mem_sdiff.mp (hr.hT_sub hxT)).2 hxB
  have hBdamp : ∀ x ∈ ctx.D.inp.B, ctx.D.c_D * ctx.D.inp.t ≤ -(r.yCur x).im := fun x hx =>
    (hy.2.2 x (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hx, hT_disjB x hx⟩)).1
  have hBpos : ∀ b ∈ ctx.D.inp.B, 0 < -(r.yCur b).im := fun b hbB =>
    lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ht0) (hBdamp b hbB)
  have hinv := preInv_E_cur hr hnd
  have hAG0 : cutSchrodingerMat L ctx.D.inp.Q r.yCur r.E_cur * preInv r r.E_cur = 1 := by
    rw [hinv]; exact (hr.hinv hnd).1
  have hGA0 : preInv r r.E_cur * cutSchrodingerMat L ctx.D.inp.Q r.yCur r.E_cur = 1 := by
    rw [hinv]; exact (hr.hinv hnd).2.1
  have hM0 := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur (preInv r r.E_cur) hAG0 hBpos
    (le_refl (0 : ℝ)) hα
  have hscore0 : ∀ i : {x // x ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))},
      rowScore (cutBoxX ctx.D.inp.Q r.yCur (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)))
        (qFilter ctx.D.inp.Q ctx.D.inp.B) (preInv r r.E_cur))
        (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) (qFilter ctx.D.inp.Q ctx.D.inp.B) (preInv r r.E_cur))
        0 (r.rho0 * r.tau) hM0 i ≤ 9 / 4 * ctx.D.inp.t ^ (1 + ePar) := fun i => by
    have h := (hr.hP4_comp hc).2 i.1
    rw [← hinv] at h
    unfold HeatExecCtx.safeRowScore at h; dsimp only at h
    rw [dite_eq_left hM0, dite_eq_left i.2] at h
    exact h
  refine completed_cell_satisfies_HeatClearingSuccessBounds ctx.D ctx.ht1 r.T_ext r.yCur
    (fun x => ctx.ySharpOf r.yCur x - r.yCur x) E E r.E_cur hC hα hr.hT_sub hcard hr.hT_loc
    (fun x hx => (hy.2.2 x (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun hxT => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hxT)⟩)).1)
    hBdamp hy.2.1 (fun x hx => by unfold HeatExecCtx.ySharpOf; rw [ite_eq_right hx, sub_self])
    (extChange r r.E_cur) hb.sp hb.l2 hb.l4 hb.hs hb.diag (extChange r) (preInv r) (postInv r)
    (fun _ => ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) (fun _ => (r.rho0 * r.tau)⁻¹) hAG0 hGA0 hM0 hscore0
    ?_ E ⟨le_rfl, le_rfl⟩
  intro E₁ hE₁
  obtain rfl : E₁ = E := le_antisymm hE₁.2 hE₁.1
  have hm := preInv_motion hr hc hE.1
  have hp := postInv_spec hr hc hE
  have hs := postInv_scattering hr hc hE
  have hw : |E₁ - r.E_cur| ≤ r.rho0 * scheduleTau ctx.D.inp.t r.level := by
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (hr.hcell_len hnd)
    · linarith only [hE.1.1, hcs.2.2.2.2.2]
    · linarith only [hE.1.2, hcs.2.2.2.2.1]
  have hsh := (heat_checkpoint_score_shift ctx.D ctx.ht_ok r.T_ext hr.hT_sub r.yCur r.E_cur E₁
    (preInv r r.E_cur) (preInv r E₁) hr.hparams.1 r.level hw hy.2.1 (fun x hx => (hy.2.2 x hx).1)
    hAG0 hGA0 hm.1 hm.2.1 hm.2.2.1).1
  rw [← hτ] at hsh
  refine ⟨fun i _ j _ => extChange_transfer hr hc hE.1 i j, by have := hr.hparams.1; positivity,
    (inv_pos.mpr hα).le, ?_, (mul_inv_cancel₀ hα.ne').le, hsh, hm.1, hm.2.1, ?_, ?_, hp.2.2.1, hm.2.2.1,
    hp.2.2.2, hs.1, hs.2,
    regMat_posDef_cutBox ctx.D r.T_ext r.yCur E₁ (preInv r E₁) hm.1 hBpos (le_refl (0 : ℝ)) hα⟩
  · have hρ := hr.hparams.1.ne'
    have : r.rho0 * r.tau * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) = r.tau * ctx.D.inp.t ^ (5500 : ℕ) := by
      field_simp
    rw [this]
    exact (mul_le_of_le_one_left (pow_nonneg ht0.le _) hτ1).trans (pow_le_one₀ ht0.le ctx.ht1)
  · rw [cutSchrodingerMat_ySharp]; exact hp.1
  · rw [cutSchrodingerMat_ySharp]; exact hp.2.1

end Cell

end

end Anderson3D.GapBIn
