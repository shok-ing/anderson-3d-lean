import Anderson3D.GapASchedLink6

/-!
# Part A: the entering energy of a tile lies in one cell of its cuts

* `off_sub`: an energy of the input cell which is no cut of the anchor is no cut added by the anchor at the
  records of that cell.
* `sweep_cell`: for the stored sweep and every position `j`, the energy `E` and the representative of the
  tile lie in one cell of `tsub` at the stored records of `E`, and both are no cuts.
* `stdRun_cell`: the hypothesis `hcell` of `GapTrans.soundPrefixes_stored` for the concrete stored run, off
  the cuts of the stage.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapTrans
open AndersonTools

noncomputable section

section Layer

variable {Ω X R : Type} {L : LayerStep Ω X R}

lemma off_sub (hL : StepReads L) {ω : Ω} {C : X → Finset ℝ} {r : ℝ → X → R} (hC : NodeConst C r) (c : X)
    {E e : ℝ} (he : Replay.sameCell ((L.nb c).biUnion C) E e) (hn : e ∉ ancCuts L ω C r c) :
    e ∉ L.sub c ω (r E) (cellOf ((L.nb c).biUnion C) E) := by
  classical
  intro hs
  obtain ⟨e0, he0, hs0⟩ := exists_cutRep ((L.nb c).biUnion C) E
  refine hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e0, he0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩))
  · have h1 : L.sub c ω (r e0) = L.sub c ω (r E) :=
      hL.sub c ω _ _ fun y hy => (hC y E e0 (sameCell_biUnion.mp hs0 y hy)).symm
    rw [h1, ← cellOf_eq_of_sameCell hs0]
    exact hs
  · exact sameCell_trans' (sameCell_symm' hs0) he

end Layer

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}
  {D : SweepLoc sch} {u v : ℝ} {ω : Ω} {p : (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec)}

/-- **Energy and representative of a tile lie in one cell of its cuts, off the cuts.** -/
theorem sweep_cell (hV : SweepScheduleValid sch) (hD : SweepLocOK D) (hp : NodeConst p.1 p.2) {E : ℝ}
    (hE : E ∈ Ioo u v) (j : ℕ) (hj : j < sch.order.length)
    (hn : E ∉ tileCuts D u v ω p sch.order[j]) :
    ∃ K : Set ℝ, let C := D.tsub sch.order[j] ((sweepPre D u v ω p j).2 E) K
      Replay.sameCell C E (sweepRep D u v ω p E sch.order[j]) ∧ E ∉ C ∧
        sweepRep D u v ω p E sch.order[j] ∉ C := by
  have hidx : sch.order.idxOf sch.order[j] = j := hV.order_nodup.idxOf_getElem j hj
  unfold tileCuts tilePre at hn
  unfold sweepRep
  rw [hidx] at hn ⊢
  set k := sch.order[j]
  have hL := tileLayer_reads hD k
  have hC := sweepPre_const hD u v ω hp j hj.le
  set C₀ := ((tileLayer D k).nb (D.anc k)).biUnion (sweepPre D u v ω p j).1
  obtain ⟨h1, -, h3⟩ := ancRep_spec (L := tileLayer D k) hE hn
  have hsub : ∀ (r : Torus3D H.L → SRec) K, (tileLayer D k).sub (D.anc k) ω r K = D.tsub k r K :=
    fun r K => ite_eq_left (c := D.anc k = D.anc k) rfl
  obtain ⟨h4, h5⟩ := (sameCell_ancCuts hL hC (D.anc k) E _).mp h1
  have h6 := off_sub hL hC (D.anc k) (sameCell_refl' C₀ E) hn
  have h7 := off_sub hL hC (D.anc k) h4 h3
  rw [hsub] at h5 h6 h7
  exact ⟨cellOf C₀ E, h5, h6, h7⟩

end Sweep

section Std

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- The cuts of a tile are cuts of the stage. -/
lemma tileCuts_sub_exec {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
    {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v) (rad : Fin H.m → ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
    (prevCuts : Finset ℝ) (k : Fin (sch s).nT) :
    tileCuts (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) k ⊆
      execCutsM (storedExec RL rad) ω s st_in prevCuts := fun _ hc =>
  Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, tileCuts_sub_mid hD ω s _ k hc⟩))

/-- **The cell hypothesis of `soundPrefixes_stored`** for the concrete stored run with the level parameter
`c'`: off the cuts of the stage, at every position of the processing order.  No further input. -/
theorem stdRun_cell (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (C c' D₁ D₂ : ℝ)
    (S0 : Stage0StartData P H) (rad : Fin H.m → ℝ) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ (execCutsM (storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad) ω s st_in prevCuts : Set ℝ)) :
    ∀ j (hj : j < (sched F A_pass stageSign s).order.length),
      let D := (stdRun F A_pass B0 C c' D₁ D₂ S0).sweep s
      let p := runPair (stdRun F A_pass B0 C c' D₁ D₂ S0) P.u P.v ω s.val
      let k := (sched F A_pass stageSign s).order[j]
      let q := (sweepPre D P.u P.v ω p j).2 E
      let Ct := locTileCuts (sched F A_pass stageSign s) k (D.B k) (fun i => (q i).site)
        (fun i => (q i).mass) (fun i => D.sg (q i).site.a) (resetK c' (H.clock s.val))
        ((H.clock s.val) ^ (6000 : ℕ))
      Replay.sameCell Ct E (sweepRep D P.u P.v ω p E k) ∧ E ∉ Ct ∧ sweepRep D P.u P.v ω p E k ∉ Ct := by
  intro j hj
  have hD := stdRun_ok F A_pass B0 C c' D₁ D₂ S0
  obtain ⟨K, h⟩ := sweep_cell (hD.valid s) (hD.sweep s) (runPair_const (u := P.u) (v := P.v) ω hD s.val)
    hE j hj fun hc => hn (Finset.mem_coe.mpr (tileCuts_sub_exec hD rad ω s st_in prevCuts _ hc))
  exact h

end Std

end

end Anderson3D.GapA.Sched
