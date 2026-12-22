import Anderson3D.GapTransTile

/-!
# Transfer stored → exact, 19: energy cuts of a tile

`trialCuts`: the level cuts of the box inverse at the entering stored state of one trial (after the
preconversion); `locTileCuts`: first trial and retry together.  `locInit_fullG`: the entering stored inverse is
the box inverse `cutExt` with these data at the representative energy.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.GapCRow
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The mixed operator is a lattice operator. -/
lemma mixedOp_eq_latOp {L : ℕ} [NeZero L] (hL : 3 ≤ L) (t : ℝ) (st : GlobalStageState L) (m : Torus3D L → ℝ) :
    mixedOp t st m = latOp (mixedDiag t st m) st.E := by
  ext i j
  unfold mixedOp latOp
  rw [torusAdj3D_eq_torusAdjMat L hL]
  simp only [ResetGeom.torusAdjMat, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> ring

/-- The box inverse with mixed masses is the inverse of the cut lattice operator. -/
lemma boxRes_eq_cutExt {L : ℕ} [NeZero L] (hL : 3 ≤ L) (B : Finset (Torus3D L)) (t : ℝ) (st : GlobalStageState L)
    (m : Torus3D L → ℝ) : boxRes B t st m = cutExt (trimBox B st) (mixedDiag t st m) st.E := by
  have h : (mixedOp t st m).submatrix (Subtype.val : {x // x ∈ trimBox B st} → _) Subtype.val =
      ResetGeom.cutSchrodingerMat L (trimBox B st) (mixedDiag t st m) st.E := by
    rw [mixedOp_eq_latOp hL]
    ext i j
    simp only [Matrix.submatrix_apply, latOp, ResetGeom.cutSchrodingerMat, Subtype.val_inj]
  funext i j
  unfold boxRes cutExt
  rw [h]

/-- Diagonal of the entering stored operator of a trial, without the energy. -/
def trialDiag (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (rec : Torus3D H.L → SiteData)
    (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool) : Torus3D H.L → ℂ :=
  mixedDiag T.t (locInit T B 0 rec mass sgn).curSt (locInit T B 0 rec mass sgn).portMass

/-- **Energy cuts of one trial**: level cuts, at resolution `δ` and range `K δ`, of the active block of the
box inverse at the entering stored state. -/
def trialCuts (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (rec : Torus3D H.L → SiteData)
    (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool) (K : ℕ) (δ : ℝ) : Finset ℝ :=
  boxCuts H.κ (trimBox B (locInit T B 0 rec mass sgn).curSt) (locInit T B 0 rec mass sgn).curSt.activeSet
    (trialDiag T B rec mass sgn) K δ

/-- **Energy cuts of a tile**: those of the first trial and those of the retry from the rejected records. -/
def locTileCuts {Ω : Type} (sch : SweepSchedule P H Ω s) (k : Fin sch.nT) (B : Finset (Torus3D H.L))
    (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool) (K : ℕ) (δ : ℝ) : Finset ℝ :=
  trialCuts (sch.cfg k) B rec mass sgn K δ ∪
    trialCuts (sch.retryCfg k) B (rejectRec (sch.cfg k).Q_test rec) mass sgn K δ

/-- **The entering stored inverse is the box inverse at the representative energy**; box, active set and
diagonal are those of the cuts and do not depend on the energy. -/
theorem locInit_fullG (hL : 3 ≤ H.L) (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (e : ℝ)
    (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool) :
    (locInit T B e rec mass sgn).fullG =
      cutExt (trimBox B (locInit T B 0 rec mass sgn).curSt) (trialDiag T B rec mass sgn) e :=
  boxRes_eq_cutExt hL B T.t (locInit T B e rec mass sgn).curSt (locInit T B e rec mass sgn).portMass

end

end Anderson3D.GapTrans
