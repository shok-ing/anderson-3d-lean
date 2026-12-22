import Anderson3D.DensStage

/-!
# Site densities: the record of a coupled site along the finished run

* `mid_run_shift` : the stored run, one sweep and first reset, from any buffered entering family.
* `preOut_shift`, `comOut_shift` : the two halves of a stage of the honest run of the horizon (`core3`).
* `run_core_step` : one whole stage: a site coupled after the stage was coupled before it and its `κ⁻¹`
  moved by at most `stepBd`.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAcc famRun famStep)
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

lemma budget3_nonneg (z : Hz k) (s : ℕ) : 0 ≤ budget3 z.H exp3 k.Cθ s := by
  refine mul_nonneg k.hCθ.le (mul_nonneg (Real.rpow_nonneg (z.H.clock_pos _).le _) (Real.log_nonneg ?_))
  rw [le_div_iff₀ (z.H.clock_pos _)]
  linarith [z.H.clock_le_one (s + 1)]

lemma two_ell_le (z : Hz k) : 2 * z.P.C_ell ≤ k.Cθ * Real.sqrt z.P.q := by
  have h : 2 * z.P.C_ell = 8 := by
    change 2 * (4 : ℝ) = 8
    norm_num
  rw [h]; exact k.h8

/-- The bound for the change of `κ⁻¹` in stage `s`. -/
def stepBd (z : Hz k) (s : ℕ) : ℝ :=
  8 * budget3 z.H exp3 k.Cθ s + precBd z.H s

lemma active_of_next {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type}
    {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V} {s : Fin H.m} {st : ℝ → GlobalStageState H.L}
    {E : ℝ} {i : Torus3D H.L} (hk : ((execNextM D ω s st E).site i).kind = .coupled) :
    i ∈ (execSweepStateM D ω s st E).activeSet := by
  refine mem_active_of_ne ?_
  have hk' : ((execSweepStateM D ω s st E).site i).kind = .coupled := hk
  rw [hk']; exact fun h => by cases h

/-- **One sweep and first reset of the stored run.** -/
theorem mid_run_shift (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) {ω : z.Om} {s : Fin z.H.m} {st_in : ℝ → GlobalStageState z.H.L}
    {prevCuts : Finset ℝ} (hin : Buf3 z T s.val ω st_in prevCuts) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hn : E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ)) {i : Torus3D z.H.L}
    (hk : ((execNextM (Ex3 z T) ω s st_in E).site i).kind = .coupled) :
    ((st_in E).site i).kind = .coupled ∧
      ‖coreR ((execNextM (Ex3 z T) ω s st_in E).site i).a
          ((execNextM (Ex3 z T) ω s st_in E).site i).rExact -
        coreR ((st_in E).site i).a ((st_in E).site i).rExact‖ ≤
        4 * budget3 z.H exp3 k.Cθ s + precBd z.H s := by
  have hi := active_of_next (D := Ex3 z T) (ω := ω) (s := s) (st := st_in) hk
  obtain ⟨e, he, hen, hc, hroot⟩ := rootAt_cell L h1 h2 h3 h4 hin hE hn hi
  have hell : z.P.C_ell * Real.sqrt (z.P.w * z.H.clock s) ≤ budget3 z.H exp3 k.Cθ s :=
    (budget_ok z.H exp3_le exp3_le_half le_rfl k.hCθ.le (two_ell_le z) (z.P.hcell_pos.le.trans z.P.hcell_le)
      (z.facts.rooms s)).2.2
  have hmid := stageMap3 L h1 h2 h3 h4 ω s st_in prevCuts hin
  have hO : SchedOK (Ex3 z T) ω s := schedOK_stored ω s
  have hCom := (stageInS3 L h1 h2 h3 h4 hin).committed
  exact mid_core_shift (P := z.P) (H := z.H) z.facts.small (z.facts.rooms s) hO hell hin hmid hCom hE hn he hen
    hc hroot hk

/-- The sweep half of a stage of the honest run, as a stage output. -/
def preOut (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om)
    (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val) :
    StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val :=
  (sweep3 L h1 h2 h3 h4 G).toFamSweep.run ω s acc.state acc.cuts acc.legal acc.buf

lemma preOut_mid (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om)
    (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val) :
    BufMid3 z T (s.val + 1) ω (preOut L h1 h2 h3 h4 G ω s acc).nextState
      (preOut L h1 h2 h3 h4 G ω s acc).stageCuts :=
  (sweep3 L h1 h2 h3 h4 G).toFamSweep.buf_mid ω s acc.state acc.cuts acc.legal acc.buf

section Generic

variable {P : ScaleParams} {H : HorizonConfig P} {X : Type} [Fintype X] [DecidableEq X] {V : X → Type}
  [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] {P_priv : Replay.FiniteProductSpace X V}
  {privSite : X → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}

/-- The state after the sweep half of `storedB2`. -/
lemma storedB2_next {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s} {K : ℝ} {Ic : Incl P}
    {π : Par} {C_ord c_o C₁ : ℝ} {Qf Qfm : FamPred H X V} {KS : GapA.SweepConsts}
    (hD : RunLocOK RL P.u P.v)
    (hmap : StageMap Ic π C_ord c_o C₁ (recAnd RL Qf) (recAndM RL Qfm) (storedExec RL (stdRad H K ·.val)))
    (hC₁ : 0 < C₁) (hclk : H.clock 0 ≤ sharpClock P.q C₁)
    (hx : ∀ s : Fin H.m, ¬ s.val + 1 ≤ H.J_clear → ∀ ω st cuts, Qfm (s.val + 1) ω st cuts →
      Qf (s.val + 1) ω st cuts)
    (cellBound : FullOmega H.L H.m X V → Fin H.m → ℕ) (G : SweepDagData P H P_priv privSite KS)
    (ω : FullOmega H.L H.m X V) (s : Fin H.m) (st : ℝ → GlobalStageState H.L) (cuts : Finset ℝ)
    (hleg) (hb) :
    ((storedB2 hD hmap hC₁ hclk hx cellBound G).toFamSweep.run ω s st cuts hleg hb).nextState =
        execNextM (storedExec RL (stdRad H K ·.val)) ω s st ∧
      ((storedB2 hD hmap hC₁ hclk hx cellBound G).toFamSweep.run ω s st cuts hleg hb).stageCuts =
        execCutsM (storedExec RL (stdRad H K ·.val)) ω s st cuts := ⟨rfl, rfl⟩

omit [Fintype X] [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] in
/-- `commit_core_shift` for a named output. -/
theorem commit_core_shift' {I : Incl P} {π : Par} {Qm : FamPred H X V} {C_ord c_o : ℝ} {ε : ℕ → ℝ}
    (hS : CoreSmall P π (sweepKc P)) (hNum : InstallNumerics P H (stdScales H C_ord c_o))
    (h4 : H.clock 0 ≤ 1 / 4) (hR : ∀ s, AllRooms P H I π s (ε s)) (D : CommitFamily3 I π C_ord c_o Qm ε)
    (ω : FullOmega H.L H.m X V) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) {i : Torus3D H.L} (N : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hN : N = GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb))
    (hn : E ∉ (N.stageCuts : Set ℝ)) (hk : ((N.nextState E).site i).kind = .coupled) :
    ((pre.nextState E).site i).kind = .coupled ∧
      ((N.nextState E).site i).a = ((pre.nextState E).site i).a ∧
      ‖coreR ((N.nextState E).site i).a ((N.nextState E).site i).rExact -
        coreR ((pre.nextState E).site i).a ((pre.nextState E).site i).rExact‖ ≤ 4 * ε s := by
  subst hN
  exact commit_core_shift hS hNum h4 hR D ω s hclear pre hb hE hn hk

end Generic

lemma preOut_state (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om)
    (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val) :
    (preOut L h1 h2 h3 h4 G ω s acc).nextState = execNextM (Ex3 z T) ω s acc.state :=
  (storedB2_next (P := z.P) (H := z.H) _ _ _ _ _ _ G ω s _ _ _ _).1

lemma preOut_cuts (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om)
    (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val) :
    (preOut L h1 h2 h3 h4 G ω s acc).stageCuts = execCutsM (Ex3 z T) ω s acc.state acc.cuts :=
  (storedB2_next (P := z.P) (H := z.H) _ _ _ _ _ _ G ω s _ _ _ _).2

/-- `mid_run_shift` for the sweep half of a stage. -/
theorem preOut_shift (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om)
    (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hn : E ∉ ((preOut L h1 h2 h3 h4 G ω s acc).stageCuts : Set ℝ)) {i : Torus3D z.H.L}
    (hk : (((preOut L h1 h2 h3 h4 G ω s acc).nextState E).site i).kind = .coupled) :
    ((acc.state E).site i).kind = .coupled ∧
      ‖coreR (((preOut L h1 h2 h3 h4 G ω s acc).nextState E).site i).a
          (((preOut L h1 h2 h3 h4 G ω s acc).nextState E).site i).rExact -
        coreR ((acc.state E).site i).a ((acc.state E).site i).rExact‖ ≤
        4 * budget3 z.H exp3 k.Cθ s + precBd z.H s := by
  rw [preOut_state] at hk ⊢
  rw [preOut_cuts] at hn
  exact mid_run_shift L h1 h2 h3 h4 (ω := ω) (s := s) (st_in := acc.state) (prevCuts := acc.cuts) acc.buf
    hE hn (i := i) hk

section Run

variable (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

/-- The honest run of the horizon. -/
abbrev run3 (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) : FamAcc (Buf3 z T) ω n :=
  famRun (core3 L h1 h2 h3 h4 h5 G).X.toFamSweep (core3 L h1 h2 h3 h4 h5 G).CM z.S0
    (core3 L h1 h2 h3 h4 h5 G).hbuf0 ω n hn

/-- The commit half of a stage of the honest run. -/
def comOut (ω : z.Om) (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val) (hcl : s.val + 1 ≤ z.H.J_clear) :
    StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val :=
  GapC.commitOfData (preOut L h1 h2 h3 h4 G ω s acc)
    (commitStep3 (P := z.P) (H := z.H) z.coreNum.num z.coreNum.h4 z.coreNum.rooms (commitF3 L h5) ω s hcl
      (preOut L h1 h2 h3 h4 G ω s acc) (preOut_mid L h1 h2 h3 h4 G ω s acc))

lemma comOut_shift (ω : z.Om) (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val)
    (hcl : s.val + 1 ≤ z.H.J_clear) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((comOut L h1 h2 h3 h4 h5 G ω s acc hcl).stageCuts : Set ℝ)) {i : Torus3D z.H.L}
    (hk : (((comOut L h1 h2 h3 h4 h5 G ω s acc hcl).nextState E).site i).kind = .coupled) :
    (((preOut L h1 h2 h3 h4 G ω s acc).nextState E).site i).kind = .coupled ∧
      (((comOut L h1 h2 h3 h4 h5 G ω s acc hcl).nextState E).site i).a =
        (((preOut L h1 h2 h3 h4 G ω s acc).nextState E).site i).a ∧
      ‖coreR (((comOut L h1 h2 h3 h4 h5 G ω s acc hcl).nextState E).site i).a
          (((comOut L h1 h2 h3 h4 h5 G ω s acc hcl).nextState E).site i).rExact -
        coreR (((preOut L h1 h2 h3 h4 G ω s acc).nextState E).site i).a
          (((preOut L h1 h2 h3 h4 G ω s acc).nextState E).site i).rExact‖ ≤ 4 * budget3 z.H exp3 k.Cθ s := by
  exact commit_core_shift' (P := z.P) (H := z.H) z.facts.small.core z.coreNum.num z.coreNum.h4
    z.coreNum.rooms (commitF3 L h5) ω s hcl (preOut L h1 h2 h3 h4 G ω s acc)
    (preOut_mid L h1 h2 h3 h4 G ω s acc) hE (i := i) (comOut L h1 h2 h3 h4 h5 G ω s acc hcl) rfl hc hk

lemma core3_commit (ω : z.Om) (s : Fin z.H.m) (hcl : s.val + 1 ≤ z.H.J_clear)
    (pre : StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val)
    (hm : BufMid3 z T (s.val + 1) ω pre.nextState pre.stageCuts) :
    (core3 L h1 h2 h3 h4 h5 G).commit ω s hcl pre hm =
      commitStep3 (P := z.P) (H := z.H) z.coreNum.num z.coreNum.h4 z.coreNum.rooms (commitF3 L h5) ω s hcl
        pre hm := by
  delta core3 coreOfConcrete
  rfl

lemma core3_run (ω : z.Om) (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val) :
    (core3 L h1 h2 h3 h4 h5 G).X.toFamSweep.run ω s acc.state acc.cuts acc.legal acc.buf =
      preOut L h1 h2 h3 h4 G ω s acc := by
  delta core3 coreOfConcrete preOut
  rfl

lemma famStep_clear (ω : z.Om) (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val)
    (hcl : s.val + 1 ≤ z.H.J_clear) :
    famStep (core3 L h1 h2 h3 h4 h5 G).X.toFamSweep (core3 L h1 h2 h3 h4 h5 G).CM ω s acc =
      comOut L h1 h2 h3 h4 h5 G ω s acc hcl := by
  refine (dite_eq_left hcl).trans ?_
  exact congrArg (GapC.commitOfData _) (core3_commit L h1 h2 h3 h4 h5 G ω s hcl _ _)

lemma famStep_noclear (ω : z.Om) (s : Fin z.H.m) (acc : FamAcc (Buf3 z T) ω s.val)
    (hcl : ¬ s.val + 1 ≤ z.H.J_clear) :
    famStep (core3 L h1 h2 h3 h4 h5 G).X.toFamSweep (core3 L h1 h2 h3 h4 h5 G).CM ω s acc =
      preOut L h1 h2 h3 h4 G ω s acc := dite_eq_right hcl

/-- **One stage of the run**: a site coupled after the stage was coupled before it, and `κ⁻¹` moved by
at most `stepBd`. -/
theorem run_core_step (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ)) {i : Torus3D z.H.L}
    (hk : (((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E).site i).kind = .coupled) :
    (((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).site i).kind = .coupled ∧
      ‖coreR (((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E).site i).a
          (((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E).site i).rExact -
        coreR (((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).site i).a
          (((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).site i).rExact‖ ≤
        stepBd z n := by
  let s : Fin z.H.m := ⟨n, hn⟩
  let acc : FamAcc (Buf3 z T) ω s.val := run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)
  have key : ∀ N : StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val,
      famStep (core3 L h1 h2 h3 h4 h5 G).X.toFamSweep (core3 L h1 h2 h3 h4 h5 G).CM ω s acc = N →
      E ∉ (N.stageCuts : Set ℝ) → ((N.nextState E).site i).kind = .coupled →
      ((acc.state E).site i).kind = .coupled ∧
        ‖coreR ((N.nextState E).site i).a ((N.nextState E).site i).rExact -
          coreR ((acc.state E).site i).a ((acc.state E).site i).rExact‖ ≤ stepBd z s := by
    have hb0 := budget3_nonneg z s
    intro N hN hc hk
    by_cases hcl : s.val + 1 ≤ z.H.J_clear
    · rw [famStep_clear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      obtain ⟨g1, -, g2⟩ := comOut_shift L h1 h2 h3 h4 h5 G ω s acc hcl hE hc hk
      have hcp : E ∉ ((preOut L h1 h2 h3 h4 G ω s acc).stageCuts : Set ℝ) := fun h =>
        hc ((commitF3 L h5 ω s hcl _ (preOut_mid L h1 h2 h3 h4 G ω s acc)).cuts_sup h)
      obtain ⟨g3, g4⟩ := preOut_shift L h1 h2 h3 h4 G ω s acc hE hcp g1
      refine ⟨g3, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add g2 g4).trans ?_)⟩
      unfold stepBd
      linarith
    · rw [famStep_noclear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      obtain ⟨g3, g4⟩ := preOut_shift L h1 h2 h3 h4 G ω s acc hE hc hk
      refine ⟨g3, g4.trans ?_⟩
      unfold stepBd
      linarith
  exact key _ rfl hc hk

end Run

end

end Anderson3D.Dens
