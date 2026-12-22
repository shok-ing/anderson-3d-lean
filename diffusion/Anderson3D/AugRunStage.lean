import Anderson3D.AugSweepIface

/-!
# The finished run, one stage at one energy

`StageView` lists what one stage of `Dens.run3` does at an energy off its cuts: the first reset ends in a legal state;
then either the stage is over, or a commit removes a set `V` (with the rows `CommitRows`) and a second reset with
corrections at most `budget3` ends in a legal state. `run_stageView` proves it for every stage of the run.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.OrdinaryTile Anderson3D.GapCRow
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0 Anderson3D.GapBIn
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAcc famRun famStep)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

section Generic

variable {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} {I : Incl P} {π : Par}
  {Qm : FamPred H X V} {C_ord c_o : ℝ} {ε : ℕ → ℝ}

/-- Commit and second reset of a commit family at one energy. -/
lemma commit_half (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4)
    (hR : ∀ s, AllRooms P H I π s (ε s)) (D : CommitFamily3 I π C_ord c_o Qm ε)
    (ω : FullOmega H.L H.m X V) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (N : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hN : N = GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb))
    (hn : E ∉ (N.stageCuts : Set ℝ)) :
    IsUnit (termBlockReal (applySimultaneousCommit (pre.nextState E) P.σ (fullOmegaTrueSign ω)
      ((D ω s hclear pre hb).V E) ((D ω s hclear pre hb).F E))).det ∧
    ∃ zz rs : {i // i ∈ (applySimultaneousCommit (pre.nextState E) P.σ (fullOmegaTrueSign ω)
        ((D ω s hclear pre hb).V E) ((D ω s hclear pre hb).F E)).activeSet} → ℂ,
      N.nextState E = updateActiveR (applySimultaneousCommit (pre.nextState E) P.σ
        (fullOmegaTrueSign ω) ((D ω s hclear pre hb).V E) ((D ω s hclear pre hb).F E))
        (fun i => ((applySimultaneousCommit (pre.nextState E) P.σ (fullOmegaTrueSign ω)
          ((D ω s hclear pre hb).V E) ((D ω s hclear pre hb).F E)).site i.1).rExact + zz i) rs ∧
      ‖zz‖ ≤ ε s := by
  subst hN
  set C := D ω s hclear pre hb with hC
  have hn' : E ∉ (C.cuts : Set ℝ) := hn
  have hnp : E ∉ (pre.stageCuts : Set ℝ) := fun h => hn' (C.cuts_sup h)
  have hm := (hb.1.1 E hE hnp).1
  let zz := secondResetZ (P := P) (H := H) C.b (fullOmegaTrueSign ω) (pre.nextState E) (C.V E) (C.F E)
  obtain ⟨K, R_F, C_inv, J, hθ, -, -⟩ := C.core E hE hn'
  have hz : ‖zz‖ ≤ ε s := (preCommitAnalytic_of_buffered (Bf_ord P H I π) (BfMid_ord P H I π)
    (BfMid_nested_Bf P H I π (s + 1)) hm.buf K J (fun i => C.rs E i.1) (C.rs_near E hE hn')).hz₂.trans hθ
  exact ⟨K.hTT_comm, zz, _, rfl, hz⟩

end Generic

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

/-- The second half of a stage at one energy: from the state `mid` after the first reset to the next state `N`. -/
inductive HalfView (z : Hz k) (ω : z.Om) (n : ℕ) (mid : GlobalStageState z.H.L) : GlobalStageState z.H.L → Prop
  | noclear : HalfView z ω n mid mid
  | clear (V F : Finset (Torus3D z.H.L)) (hcl : n + 1 ≤ z.H.J_clear)
      (R : CommitRows z.P z.H (fullOmegaTrueSign ω) mid V F (fun _ => True) (cOut z.P k.C₅))
      (hTT : IsUnit (termBlockReal
        (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F)).det)
      (zz rs : {i // i ∈ (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).activeSet} → ℂ)
      (hz : ‖zz‖ ≤ budget3 z.H exp3 k.Cθ n) :
      HalfView z ω n mid (updateActiveR (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F)
        (fun i => ((applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).site i.1).rExact + zz i) rs)

/-- One stage of the run at one energy. -/
structure StageView (z : Hz k) (T : StoredData z.I) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m)
    (st : ℝ → GlobalStageState z.H.L) (cuts : Finset ℝ) (E : ℝ) (N : GlobalStageState z.H.L) : Prop where
  buf : Buf3 z T n ω st cuts
  off : E ∉ (execCutsM (Ex3 z T) ω ⟨n, hn⟩ st cuts : Set ℝ)
  half : HalfView z ω n (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E) N
  legal : LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) N

theorem run_stageView (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m)
    {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ)) :
    StageView z T ω n hn (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state
      (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).cuts E
      ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E) := by
  let s : Fin z.H.m := ⟨n, hn⟩
  let acc : FamAcc (Buf3 z T) ω s.val := run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)
  have hleg : LegalStageBoundary z.P z.H (fullOmegaTrueSign ω)
      ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E) :=
    ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).legal E hE hc).2
  have key : ∀ N : StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val,
      famStep (core3 L h1 h2 h3 h4 h5 G).X.toFamSweep (core3 L h1 h2 h3 h4 h5 G).CM ω s acc = N →
      E ∉ (N.stageCuts : Set ℝ) →
      E ∉ (execCutsM (Ex3 z T) ω s acc.state acc.cuts : Set ℝ) ∧
        HalfView z ω n (execNextM (Ex3 z T) ω s acc.state E) (N.nextState E) := by
    intro N hN hc
    by_cases hcl : s.val + 1 ≤ z.H.J_clear
    · rw [famStep_clear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      have hbm := preOut_mid L h1 h2 h3 h4 G ω s acc
      have hcC : E ∉ ((commitF3 L h5 ω s hcl _ hbm).cuts : Set ℝ) := hc
      have hcp : E ∉ ((preOut L h1 h2 h3 h4 G ω s acc).stageCuts : Set ℝ) := fun h =>
        hc ((commitF3 L h5 ω s hcl _ hbm).cuts_sup h)
      obtain ⟨R⟩ := commitF3_rows L h5 ω s hcl _ hbm hE hcC
      obtain ⟨hTT, zz, rs, e1, hz⟩ := commit_half (P := z.P) (H := z.H) z.coreNum.num z.coreNum.h4
        z.coreNum.rooms (commitF3 L h5) ω s hcl (preOut L h1 h2 h3 h4 G ω s acc) hbm hE
        (comOut L h1 h2 h3 h4 h5 G ω s acc hcl) rfl hc
      rw [preOut_cuts] at hcp
      refine ⟨hcp, ?_⟩
      have e : execNextM (Ex3 z T) ω s acc.state E = (preOut L h1 h2 h3 h4 G ω s acc).nextState E := by
        rw [preOut_state]
      rw [e, e1]
      have hz' : ‖zz‖ ≤ budget3 z.H exp3 k.Cθ n := hz
      have q3 := HalfView.clear _ _ hcl R hTT zz rs hz'
      with_reducible exact q3
    · rw [famStep_noclear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      rw [preOut_cuts] at hc
      refine ⟨hc, ?_⟩
      rw [preOut_state]
      exact HalfView.noclear
  obtain ⟨g1, g2⟩ := key _ rfl hc
  exact ⟨acc.buf, g1, g2, hleg⟩

namespace StageView

variable {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} {E : ℝ}
  {N : GlobalStageState z.H.L}

/-- The entering state is legal. -/
lemma in_legal (V : StageView z T ω n hn st cuts E N) (hE : E ∈ Ioo z.P.u z.P.v) :
    LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) (st E) ∧ (st E).t = z.H.clock n := by
  have h := (V.buf.1.1 E hE (mem_execCuts_of_prev V.off)).1.buf
  exact ⟨h.legal, by rw [h.legal.t_eq, h.stage_eq]⟩

/-- The state after the first reset is legal. -/
lemma mid_legal (V : StageView z T ω n hn st cuts E N) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (hE : E ∈ Ioo z.P.u z.P.v) :
    LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E) ∧
      (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).t = z.H.clock (n + 1) := by
  have hmid := stageMap3 L h1 h2 h3 h4 ω ⟨n, hn⟩ st cuts V.buf
  have h := (hmid.1.1 E hE V.off).1.buf
  exact ⟨h.legal, by rw [h.legal.t_eq, h.stage_eq]⟩

end StageView

end

end Anderson3D.AugSweep
