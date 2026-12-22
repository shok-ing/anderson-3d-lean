import Anderson3D.GapALTrialAt
import Anderson3D.GapASchedRow

/-!
# Part A: the retry input of the assembly, and the constants of the band

* `cPre3_ge_eleven`: `C_pre = cPre3` meets the lower bounds asked by the trial and by `TileEntry.vol`.
* `exists_retryInputs`: `RetryInputs` from `TrialIn` at the retry of each position, where only soundness
  before that position may be used.
* `exists_retryInputs3`: the same with the constants of `exists_constants3`; its Gronwall clause is the
  condition of `retryBound_at`, and the thresholds serve every `σ`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open Set
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapTrans
open Anderson3D.GapAUniform Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.Multiscale.MasterRepair3 (FamPred)
open Anderson3D.FullAssemblyRepaired (bandP)
open AndersonTools

noncomputable section

lemma cPre3_ge_eleven {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin : ℝ} (h1 : 0 ≤ CH)
    (h2 : 0 ≤ Cin) : 11 ≤ cPre3 a b CH Cin := by
  have h3 := CrB_nn
  have h4 := crB_pos ha hab hb
  have h5 := cE3_nn h1 h2
  have h6 : 0 ≤ 24 / (3 / 4 * min (crB a b) 12) :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) (le_min h4.le (by norm_num)))
  unfold cPre3
  linarith

/-- `TrialIn` at the retry of a rejected position, from soundness before it. -/
def RetryTrialInputs {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} [Fintype X]
    [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]
    {P_priv : Replay.FiniteProductSpace X V} {privSite : X → Torus3D H.L} {I : SchedInp P H}
    {F : SeedFam P_priv I privSite} {A_pass : ℝ}
    (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (Kr : ℝ) (B : FamPred H X V)
    (C_pre : ℝ) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H Kr ·.val)) ω s st_in prevCuts : Set ℝ) →
    let sc := sched F A_pass stageSign s
    let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), SoundBefore sc ω d (st_in E) j → (d sc.order[j]).accept = false →
      TrialInRetry sc ω d (st_in E) j hj A_pass C_pre

/-- **`RetryInputs` from `TrialIn`**; the thresholds come before `σ`, the horizon and the run. -/
theorem exists_retryInputs (P₀ : ScaleParams) (B : ℕ) (hB : 100 ≤ B) (C_pre A_pass : ℝ)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log (schedC B)) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ → ∀ {H : HorizonConfig P} {X : Type} {V : X → Type}
        [Fintype X] [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]
        {P_priv : Replay.FiniteProductSpace X V} {privSite : X → Torus3D H.L} {I : SchedInp P H}
        {F : SeedFam P_priv I privSite} (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s)
        (Kr : ℝ) (Bf : FamPred H X V), I.B = B → H.clock 0 ≤ t_star → H.lam ≤ lam_star →
        RetryTrialInputs RL Kr Bf C_pre → RetryInputs RL Kr Bf := by
  obtain ⟨t_star, lam_star, h1, h2, h3, h⟩ := retryBound_at P₀ B hB C_pre A_pass hC_pre hA_pass hGron
  refine ⟨t_star, lam_star, h1, h2, h3, ?_⟩
  intro P hP H X V _ _ _ _ P_priv privSite I F RL Kr Bf hIB hcl hlam hin ω s st_in prevCuts hb E hE hn sc d
    j hj hsb ha
  exact h P hP s ω d (st_in E) j hj hIB hcl hlam (hin ω s st_in prevCuts hb E hE hn j hj hsb ha)

/-- **The same with the constants of `exists_constants3`.** `hG` is the first clause of that theorem. -/
theorem exists_retryInputs3 {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin : ℝ}
    (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    (hG : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
      let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ hσ0 hσ_lt
      scalarCwS (cPre3 a b CH Cin) P.c_r P.C_r P.c_A P.C_A *
        (22 + Real.log (schedC Freedman.BPar)) * P.w < P.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)),
        let P := bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt
        ∀ {H : HorizonConfig P} {X : Type} {V : X → Type}
          [Fintype X] [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]
          {P_priv : Replay.FiniteProductSpace X V} {privSite : X → Torus3D H.L} {I : SchedInp P H}
          {F : SeedFam P_priv I privSite}
          (RL : RunLoc fun s : Fin H.m => sched F (aPass3 Cin) stageSign s)
          (Kr : ℝ) (Bf : FamPred H X V), I.B = Freedman.BPar → H.clock 0 ≤ t_star → H.lam ≤ lam_star →
          RetryTrialInputs RL Kr Bf (cPre3 a b CH Cin) → RetryInputs RL Kr Bf := by
  have hs := stage0SigmaThresh_pos ha hab hb
  obtain ⟨t_star, lam_star, h1, h2, h3, h⟩ := exists_retryInputs
    (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 4096 (by norm_num) _ (half_pos hs) (half_lt_self hs))
    Freedman.BPar (by unfold Freedman.BPar; norm_num) (cPre3 a b CH Cin) (aPass3 Cin)
    (by linarith [cPre3_ge_eleven ha hab hb hCH hCin]) (aPass3_ge_one hCin) (hG _ _ _)
  refine ⟨t_star, lam_star, h1, h2, h3, ?_⟩
  intro σ_exec σ hσ0 hσ_lt P H X V _ _ _ _ P_priv privSite I F RL Kr Bf
  exact h P rfl RL Kr Bf

end

end Anderson3D.OrdinaryTile.GapAPass
