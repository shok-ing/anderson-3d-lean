import Anderson3D.MomRunModulus
import Anderson3D.MsdTileCon

/-!
# The moduli used in the weighted potential, along the run

Moment proof, step 13.

* `avS k t st`: the modulus of the state at the start of the stage, enlarged by the bound of `run_modulus`. `zeS k t`: the relative error.
* `sweep_active`: a site active before a tile was active at the start of the stage, and its modulus there is at least `c_A`.
* **`run_avOk`**: `AvOk` at every good prefix of every first trial of a late stage, for every seed.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapALegal
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAL Anderson3D.GapAUniform
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamAcc)
open AndersonTools

noncomputable section

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {I : Incl P} {π : Par} {X : Type} {V : X → Type}
  {Qx : FamPred H X V} {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V} {s : Fin H.m}
  {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} {C_ord c_o : ℝ}

/-- **Active before a tile, active at the start of the stage.** -/
theorem sweep_active (hS : SigmaSmall P H π) (hO : SchedOK D ω s)
    (hin : bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (hCom : TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E)) (j : ℕ) (hj : j ≤ (D.sched s).order.length)
    {i : Torus3D H.L} (hi : i ∈ (prefixAccM (D.sched s) ω (D.dec ω s st_in E) (st_in E) j).st.activeSet) :
    i ∈ (st_in E).activeSet ∧ P.c_A ≤ ‖(st_in E).siteA i‖ := by
  have hn' := mem_execCuts_of_prev hn
  have hb := (hin.1.1 E hE hn').1.buf
  have hleg := hb.legal
  have hT := sweepTruth_of_entry (D.sched s) ω hS.sweep hb hO.rule hO.seed
    (hin.1.2.sign_cons E hE hn') (hin.2.aux E hE hn')
  have h := swInv_prefixAccM (D.sched s) ω (D.dec ω s st_in E) (st_in E) _ _ _ hO.valid hT hCom j hj i
  have hia : i ∈ (st_in E).activeSet :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h.e_nonterm (Finset.mem_filter.1 hi).2⟩
  exact ⟨hia, (hleg.A_bounds i hia).1⟩

end Sweep

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- The moduli of a stage. -/
def avS (k : Consts3 ha hab hb) {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (i : Torus3D L) : ℝ :=
  ‖st.siteA i‖ + sitC (refP k) * Real.sqrt t

/-- Their relative error. -/
def zeS (k : Consts3 ha hab hb) (t : ℝ) : ℝ := 4 * (sitC (refP k) * Real.sqrt t) / (refP k).c_A

variable {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I}

lemma zeS_nonneg (k : Consts3 ha hab hb) (t : ℝ) : 0 ≤ zeS k t :=
  div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sitC_nonneg k) (Real.sqrt_nonneg _))) (refP k).hcA_pos.le

lemma av_real {x y e cA : ℝ} (hc : 0 < cA) (he0 : 0 ≤ e) (he : e ≤ cA / 2) (hy : cA ≤ y) (h : |x - y| ≤ e) :
    x ≤ y + e ∧ y + e ≤ (1 + 4 * e / cA) * x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine ⟨by linarith, ?_⟩
  have hx : cA / 2 ≤ x := by linarith
  have h3 : 2 * e ≤ 4 * e / cA * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  linarith

/-- The accumulator of the run in the form of `Ex3`. -/
lemma runAcc3_def (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (n : ℕ) (hn : n + 1 ≤ z.H.m) (E : ℝ) (j : ℕ) (ω : z.Om) :
    runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω = prefixAccM ((Ex3 z T).sched ⟨n, hn⟩) ω
      ((Ex3 z T).dec ω ⟨n, hn⟩ (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E)
      ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E) j := by
  unfold runAcc3 Ex3 storedExec
  with_reducible rfl

/-- **`AvOk` along the first trials of a late stage of the run**, for every seed `w`. -/
theorem run_avOk (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) (hl : Late z n)
    {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v) (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ))
    (he : sitC (refP k) * Real.sqrt (z.H.clock n) ≤ (refP k).c_A / 2) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length) (i₀ : ℕ)
    (hi₀ : i₀ ≤ ((sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).cfg
      (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j]).numSlots)
    (w : TileOmega z.P z.H ((sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).cfg
      (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j]))
    (hg : goodM ((sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).cfg
        (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j])
      (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).st (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).mass
      (stageSign (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).st) (aPass3 k.Cin) i₀ w) :
    Msd.AvOk ((sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).cfg
        (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j])
      (avS k (z.H.clock n) ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E)) (zeS k (z.H.clock n))
      (runTilePrefixK ((sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).cfg
          (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j])
        (passSet ((sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).cfg
          (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j]) (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).st)
        (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).st (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).mass
        (stageSign (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).st) (aPass3 k.Cin) i₀ w) := by
  intro i hi
  have W := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  have hCom := (stageInS3 L h1 h2 h3 h4 W.buf).committed E hE W.off
  have hO : SchedOK (Ex3 z T) ω ⟨n, hn⟩ := schedOK_stored ω _
  have hm := run_modulus L h1 h2 h3 h4 h5 G ω n hn hl hE hc j hj w i₀ hi₀
  have hac := runTilePrefixK_active_subset _ _ _ _ _ _ i₀ hi
  have hA := fun h => (sweep_active (P := z.P) (H := z.H) (D := Ex3 z T) (s := ⟨n, hn⟩) z.facts.small hO W.buf hE W.off hCom j
    hj.le (i := i) h).2
  dsimp only at hm
  rw [← runAcc3_def L h1 h2 h3 h4 h5 G n hn E j ω] at hm hA
  generalize runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω = acc at *
  have hfr := runTilePrefixK_eq_free _ _ _ _ _ _ hg.1
  rw [hfr] at hi ⊢
  refine av_real (cA := (refP k).c_A) (refP k).hcA_pos (mul_nonneg (sitC_nonneg k) (Real.sqrt_nonneg _)) he (hA hac) (hm ((congrArg (·.spatialAlarm) hfr.symm).trans ?_) i hi)
  have h := hg.1
  by_contra hs
  rw [alarm_stoppedK _ _ _ _ _ _ i₀ (Bool.eq_true_of_not_eq_false hs)] at h
  exact Bool.noConfusion h

end

end Anderson3D.MomRun
