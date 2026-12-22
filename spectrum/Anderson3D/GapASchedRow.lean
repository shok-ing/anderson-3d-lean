import Anderson3D.GapASchedSound
import Anderson3D.MasterRepair3Skeleton

/-!
# Part A: the rows `SoundRow` and `RetryRow` for the concrete stored data

`TrialInputs`: the inputs for a buffered entering family: the fixed data of the trials and, at
each position from the positions before it, the entry facts of both trials.  `RetryInputs`: the retry bound
at each position from the positions before it.  `soundRow_std`, `retryRow_std`: these two give the rows
`SoundRow` and `RetryRow` of the assembly with the stored data `stdStored`.  `soundBefore_rows`: the rows give
`SoundBefore` at every position.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapTrans Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.OrdinaryTile.GapAPre
open Anderson3D.Multiscale.MasterRepair3 Anderson3D.FullAssemblyRepaired3 Anderson3D.Buf0
open AndersonTools

noncomputable section

section Gen

variable {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} [Fintype X] [DecidableEq X]
  [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] {P_priv : Replay.FiniteProductSpace X V}
  {privSite : X → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}

/-- **Inputs of soundness** for the entering families of `B`; `c'` is the level parameter of the cuts. -/
def TrialInputs (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (Kr c' : ℝ)
    (B : FamPred H X V) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H Kr ·.val)) ω s st_in prevCuts : Set ℝ) →
    let sc := sched F A_pass stageSign s
    let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
    ∃ (Xt δ η C1 u0 ρ₀ N : ℝ) (K : RowConst) (c ν ρ r : ℝ) (nB : ℕ),
      (∀ (k : Fin (I.grid s).nT) (aux : Bool), TrialFix (I.cfg s k aux) (schedBox I s k) Xt δ
        (4 * (H.clock s.val) ^ (5000 : ℕ)) η A_pass C1 u0 ρ₀ N K c ν ρ r ((H.clock s.val) ^ (6000 : ℕ))
        (resetK c' (H.clock s.val)) nB) ∧
      ∀ j (hj : j < sc.order.length), SoundBefore sc ω d (st_in E) j →
        let acc := prefixAccM sc ω d (st_in E) j
        let st' := rollbackM sc acc sc.order[j]
        EntryFacts (sc.cfg sc.order[j]) Xt η A_pass u0 K.b acc.st acc.mass (stageSign acc.st) ∧
          EntryFacts (sc.retryCfg sc.order[j]) Xt η A_pass u0 K.b st' acc.mass (stageSign st')

/-- **Input of the retry** for the entering families of `B`: the bound at a rejected position, from the
positions before it. -/
def RetryInputs (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (Kr : ℝ)
    (B : FamPred H X V) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H Kr ·.val)) ω s st_in prevCuts : Set ℝ) →
    let sc := sched F A_pass stageSign s
    let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), SoundBefore sc ω d (st_in E) j → (d sc.order[j]).accept = false →
      RetryBound sc ω d (st_in E) j hj

/-- Soundness and the retry bound of the concrete run. -/
theorem soundFor_std {B0 : ℕ} {C c' D₁ D₂ Kr : ℝ} {S0 : Stage0StartData P H} {Ic : Buf0.Incl P}
    {π : Buf0.Par} {C_ord c_o : ℝ} {Qf : FamPred H X V} (hS : SweepSmall P H)
    (h1 : TrialInputs (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr c'
      (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf))))
    (h2 : RetryInputs (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr
      (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf)))) :
    SoundFor (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr
        (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf))) ∧
      RetryFor (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr
        (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf))) := by
  have key : ∀ ω (s : Fin H.m) st_in prevCuts,
      bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf)) s ω st_in prevCuts →
      ∀ E ∈ Ioo P.u P.v, E ∉ (execCutsM (storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) (stdRad H Kr ·.val))
        ω s st_in prevCuts : Set ℝ) →
      SoundPrefixes (sched F A_pass stageSign s) ω ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0)
        (stdRad H Kr ·.val)).dec ω s st_in E) (st_in E) ∧
      TrialsCommitted (sched F A_pass stageSign s) ω ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0)
        (stdRad H Kr ·.val)).dec ω s st_in E) (st_in E) := by
    intro ω s st_in prevCuts hb E hE hn
    obtain ⟨Xt, δ, η, C1, u0, ρ₀, N, K, c, ν, ρ, r, nB, hF, he⟩ := h1 ω s st_in prevCuts hb E hE hn
    exact stdRun_sound F (stdRad H Kr ·.val) hS ω s hb hE hn hF (fun j hj hB => (he j hj hB).1)
      (fun j hj hB => (he j hj hB).2) (h2 ω s st_in prevCuts hb E hE hn)
  refine ⟨fun ω s st_in prevCuts hb E hE hn => (key ω s st_in prevCuts hb E hE hn).1,
    fun ω s st_in prevCuts hb E hE hn => fun j hj ha => ?_⟩
  obtain ⟨k1, k2⟩ := key ω s st_in prevCuts hb E hE hn
  exact h2 ω s st_in prevCuts hb E hE hn j hj (fun i hi _ => ⟨k1 i hi, k2.retry _⟩) ha

/-- Soundness and the retry bounds (`SoundRow` and `RetryRow` of the assembly) give `SoundBefore` at every
position, the input `hsb` of `GapCGlue.firstTrials_storedRun`. -/
theorem soundBefore_rows {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s} {Kr : ℝ}
    {B : FamPred H X V} (h1 : SoundFor RL Kr B) (h2 : RetryFor RL Kr B) :
    ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
      E ∉ (execCutsM (storedExec RL (stdRad H Kr ·.val)) ω s st_in prevCuts : Set ℝ) →
      ∀ j, SoundBefore (sched F A_pass stageSign s) ω
        (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st_in E) j :=
  fun ω s st_in prevCuts hB E hE hn _ i hi _ => ⟨h1 ω s st_in prevCuts hB E hE hn i hi,
    (committed_rows (K := Kr) (h1 ω s st_in prevCuts hB E hE hn)
      (h2 ω s st_in prevCuts hB E hE hn)).retry _⟩

end Gen

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} (z : Hz k)
  {c' D₁ D₂ : ℝ}

/-- **The rows `SoundRow` and `RetryRow`** of the assembly for the stored data `stdStored`. -/
theorem soundRow_std (h1 : TrialInputs (RL3 z (stdStored z.I c' D₁ D₂)) k.Kr c' (Buf3 z (stdStored z.I c' D₁ D₂)))
    (h2 : RetryInputs (RL3 z (stdStored z.I c' D₁ D₂)) k.Kr (Buf3 z (stdStored z.I c' D₁ D₂))) :
    SoundRow z (stdStored z.I c' D₁ D₂) ∧ RetryRow z (stdStored z.I c' D₁ D₂) :=
  soundFor_std z.facts.small.sweep h1 h2

/-- **The row `LocalRow`** for `stdStored`, from the ranges of the two resets. -/
theorem localRow_std
    (hr : (∀ s x, ∀ y ∈ ((stdStored z.I c' D₁ D₂).reset1 s).Nb x,
        (ResetGeom.torusL1Dist z.H.L x y : ℝ) ≤ 1 / 2 * (z.H.clock (s.val + 1)) ^ (-10 : ℝ)) ∧
      ∀ s x, ∀ y ∈ ((stdStored z.I c' D₁ D₂).reset2 s).Nb x,
        (ResetGeom.torusL1Dist z.H.L x y : ℝ) ≤ 1 / 2 * (z.H.clock (s.val + 1)) ^ (-10 : ℝ)) :
    LocalRow z (stdStored z.I c' D₁ D₂) := by
  have h : ∀ n, 1 / 2 * (z.H.clock n) ^ (-10 : ℝ) ≤ (z.H.clock n) ^ (-10 : ℝ) := fun n => by
    linarith [Real.rpow_nonneg (z.H.clock_pos n).le (-10 : ℝ)]
  exact ⟨stdStored_ok z.I c' D₁ D₂, fun s x y hy => (hr.1 s x y hy).trans (h _),
    fun s x y hy => (hr.2 s x y hy).trans (h _)⟩

end

end Anderson3D.GapA.Sched
