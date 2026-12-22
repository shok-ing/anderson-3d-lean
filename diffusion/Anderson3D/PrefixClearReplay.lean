import Anderson3D.PrefixStageForms
import Anderson3D.VarStepDec

/-!
# When a clearing anchor of the stored run acts

`DecOK` for the records and the cell which the clearing step of the finished run reads, at every energy of the band off the cuts near
the anchor. The exact state of the run has the same records off its finitely many cuts, and the records are constant on the cell, so
`VarStep.decOK_iff` applies at another energy of the same cell.

* `decOK_stored` : for an abstract stored run whose records are those of a replay;
* `decOK_row` : for the stored run of a horizon with the rows of the finished proof;
* `decOK_mem` : for a member of the family, at the records after the first reset of the stage `s`.
-/

namespace Anderson3D.PrefixClear

open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.HeatExec Anderson3D.ResetGeom Anderson3D.GapA.Sched Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.GapB Anderson3D.GapBIn Anderson3D.GapCCore Anderson3D.Multiscale Anderson3D.VarStep Anderson3D.Bdry Anderson3D.BdryRun
open Anderson3D.PrefixStage
open AndersonTools

noncomputable section

section Run

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {privSite : PrivCoord → Torus3D H.L}
  {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val} {RL : RunLoc sch}

/-- The condition for an anchor to act, as discrete tests on the records `R` in its ball. -/
def ActsAt (H : HorizonConfig P) (s : Fin H.m) (y : Torus3D H.L) (R : Torus3D H.L → SiteRec) : Prop :=
  s.val + 1 ≤ H.J_clear ∧ y ∈ recPend R ∧ y = compAnchor (recCore R (H.clock (s.val + 1)) y) ∧
    ((recCore R (H.clock (s.val + 1)) y).card : ℝ) ≤ H.clock (s.val + 1) ^ (-Freedman.nuPar)

/-- **The criterion on the stored records**, at every energy off the cuts near the anchor. -/
theorem decOK_stored (hD : RunLocOK RL P.u P.v) (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre (runNode RL)) {B0 : ℕ}
    (hs : HeatRunSmall P H B0) {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} (hrec : MidRec RL ω s (pre ω s)) {e : ℝ}
    (he : e ∈ Ioo P.u P.v) {y : Torus3D H.L} (hU : e ∉ runNode RL ω s y) :
    DecOK P H B0 s y (cutRec H s y fun x => toSiteRec ((midOf RL ω s).2 e x)) (kLo P (cellOf (runNode RL ω s y) e))
        (kHi P (cellOf (runNode RL ω s y) e)) ↔
      ActsAt H s y (cutRec H s y fun x => toSiteRec ((midOf RL ω s).2 e x)) := by
  obtain ⟨hcell, hec⟩ := cell_of_sameCell he hU
  -- another energy of the cell, off the cuts of the state
  obtain ⟨e', h1, h2⟩ := (Ioo_infinite (hec.1.trans hec.2)).exists_notMem_finset (pre ω s).stageCuts
  have hsame : Replay.sameCell (runNode RL ω s y) e e' := GapCGlue.sameCell_of_isCell hcell hec h1
  have he' : e' ∈ Ioo P.u P.v := hcell.sub h1
  have hU' : e' ∉ runNode RL ω s y := hcell.not_mem h1
  have hR : (cutRec H s y fun x => toSiteRec ((midOf RL ω s).2 e x)) = cutRec H s y (recFull ((pre ω s).nextState e')) :=
    cutRec_congr fun x hx => by
      rw [recFull_of_hasRec (hrec e' he' (by exact_mod_cast h2)) x]
      exact congrArg toSiteRec (midPair_const ω hD s (runPair_const ω hD s.val) x e e' (sameCell_biUnion.mp hsame x hx))
  have hK : cellOf (runNode RL ω s y) e = inCell (runNode RL) ω s y e' := cellOf_eq_of_sameCell hsame
  rw [hR, hK]
  exact decOK_iff hrep hs.hok he' h2 hs.lam hs.clock hU'

end Run

/-! ## The finished run -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **The criterion for the stored run of a horizon.** -/
theorem decOK_row {c : Consts4 ha hab hb} {z : Hz c.k} (h : RowsAt c z) (ω : z.Om) (s : Fin z.H.m) {e : ℝ} (he : e ∈ Ioo z.P.u z.P.v)
    {y : Torus3D z.H.L} (hU : e ∉ runNode (RL3 z (stdT c.k c.D z)) ω s y) :
    DecOK z.P z.H c.k.B0 s y (cutRec z.H s y fun x => toSiteRec ((midOf (RL3 z (stdT c.k c.D z)) ω s).2 e x))
        (kLo z.P (cellOf (runNode (RL3 z (stdT c.k c.D z)) ω s y) e)) (kHi z.P (cellOf (runNode (RL3 z (stdT c.k c.D z)) ω s y) e)) ↔
      ActsAt z.H s y (cutRec z.H s y fun x => toSiteRec ((midOf (RL3 z (stdT c.k c.D z)) ω s).2 e x)) := by
  obtain ⟨G, -⟩ := c.dag z
  have L := c.loc z
  refine decOK_stored (schedRunLocOK _ _ _ _ L.ok z.S0)
    (replay3 L h.sound h.retry (firstNear_std c z) h.join (c.second z) G) z.facts.heatRun ?_ he hU
  have hb := famPre_bufMid (core3 L h.sound h.retry (firstNear_std c z) h.join (c.second z) G).X.toFamSweep
    (core3 L h.sound h.retry (firstNear_std c z) h.join (c.second z) G).CM z.S0
    (core3 L h.sound h.retry (firstNear_std c z) h.join (c.second z) G).hbuf0 ω s
  exact (hb.2.rest.1 s rfl).1

variable {D N : ℕ} {β σ t₁ : ℝ}

/-- **The criterion for a member of the family**: at an energy `e` of the band off the cuts near the anchor `y`, the anchor acts if and
only if the stage is a clearing stage, `y` is pending, it is the anchor of its component, and the component is small. -/
theorem decOK_mem (ω : Smp ha hab hb D N β σ t₁) {s : ℕ} {κ : ℝ} {x : Mem ha hab hb D N β σ t₁} (hs : s < x.d.H.m) {e : ℝ}
    (he : e ∈ Ioo (bandU a b) (bandV a b)) {y : Torus3D x.d.H.L}
    (hU : e ∉ (recBall x.d.H (stg s x) y).biUnion (midAt ω s κ x).1) :
    DecOK (x.d.p.P ha hab hb) x.d.H x.d.p.B0 (stg s x) y
        (cutRec x.d.H (stg s x) y fun z => toSiteRec ((midAt ω s κ x).2 e z))
        (kLo (x.d.p.P ha hab hb) (cellOf ((recBall x.d.H (stg s x) y).biUnion (midAt ω s κ x).1) e))
        (kHi (x.d.p.P ha hab hb) (cellOf ((recBall x.d.H (stg s x) y).biUnion (midAt ω s κ x).1) e)) ↔
      ActsAt x.d.H (stg s x) y (cutRec x.d.H (stg s x) y fun z => toSiteRec ((midAt ω s κ x).2 e z)) := by
  have hm : midAt ω s κ x = midOf (RL3 x.z (stdT x.c.k x.c.D x.z)) (ω κ x) (stg s x) := by
    have h0 : runAt ω s κ x = x.d.run (bandU a b) (bandV a b) (ω κ x) (stg s x).val :=
      congrArg (x.d.run (bandU a b) (bandV a b) (ω κ x)) (by rw [stg_val hs])
    unfold midAt sweptAt
    rw [h0]
    rfl
  rw [hm] at hU ⊢
  exact decOK_row (x.unif.rowsAt x.z) (ω κ x) (stg s x) he hU

end

end Anderson3D.PrefixClear
