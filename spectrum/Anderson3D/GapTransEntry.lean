import Anderson3D.GapTransInd
import Anderson3D.GapAPreTile

/-!
# Transfer stored → exact, 16: the entry facts of the scheduled trials

`entryFacts_of_tileEntry`: the state part of a trial (`EntryFacts`) from the exact entry facts `TileEntry`.
`beforeIn_of_soundBefore`, `entryFacts_main`, `entryFacts_retry`: the same for tile `j` of the schedule and for its
retry, from the data of the stage and `SoundBefore` at `j`.
-/

namespace Anderson3D.GapTrans

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapLoc Anderson3D.OrdinaryTile.GapAPre Anderson3D.GapA.Sched
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.Multiscale
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

theorem entryFacts_of_tileEntry {s l : ℕ} {T : TileConfig P H s l} {K : RowConst} {Rc : RunConst}
    {A_pass Rv η Xa X : ℝ} {σ : Torus3D H.L → Bool} {st : GlobalStageState H.L} {m : Torus3D H.L → ℝ}
    (h : TileEntry T K Rc A_pass Rv η Xa σ st m) (hX : Xa ≤ X) :
    EntryFacts T X η A_pass ((cRows P + 1) * T.t ^ Freedman.aStarPar) K.b st m σ :=
  ⟨⟨_, h.coord⟩, fun i hi => (h.aux i hi).trans hX, h.lag, h.cap, h.met0, fun ω k _ hal => h.met ω k hal⟩

section Concrete

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
  {st0 : GlobalStageState H.L} {τ τ' hz ηs : Torus3D H.L → Bool} {CD R₀ Rv η X : ℝ}
  {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp} {j : ℕ}

/-- The history before position `j` from soundness before `j`, the truth of the reads, and one metric sweep. -/
theorem beforeIn_of_soundBefore (ht : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hm : ∃ (d' : ∀ k, TileDecision (sched F A_pass signOf s) k) (B N : ℕ),
      MetricSweep (sched F A_pass signOf s) ω d' st0 B N)
    (hB : SoundBefore (sched F A_pass signOf s) ω d st0 j) : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j :=
  ⟨ht, fun i hi hij => (hB i hi hij).1, fun i hi hij => (hB i hi hij).2, hm⟩

/-- **Entry facts of the first trial of tile `j`.** -/
theorem entryFacts_main (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j) (hX : xAux P ≤ X)
    (hj : j < (sched F A_pass signOf s).order.length) :
    let acc := prefixAccM (sched F A_pass signOf s) ω d st0 j
    EntryFacts ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) X η A_pass
      ((cRows P + 1) * (H.clock s.val) ^ Freedman.aStarPar)
      (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)).b acc.st acc.mass (signOf acc.st) :=
  entryFacts_of_tileEntry (tileEntry_main hS h hj) hX

/-- **Entry facts of the retry of tile `j`.** -/
theorem entryFacts_retry (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j) (hX : xAux P ≤ X)
    (hj : j < (sched F A_pass signOf s).order.length) :
    let acc := prefixAccM (sched F A_pass signOf s) ω d st0 j
    let st' := rollbackM (sched F A_pass signOf s) acc (sched F A_pass signOf s).order[j]
    EntryFacts ((sched F A_pass signOf s).retryCfg (sched F A_pass signOf s).order[j]) X η A_pass
      ((cRows P + 1) * (H.clock s.val) ^ Freedman.aStarPar)
      (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)).b st' acc.mass (signOf st') :=
  entryFacts_of_tileEntry (tileEntry_retry hS h hj) hX

end Concrete

end

end Anderson3D.GapTrans
