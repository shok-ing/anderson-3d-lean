import Anderson3D.BdryRows

/-!
# Boundary values, step (11), part 11: late stages need no hypothesis on the signs

In the late regime (`λ > t_n^a`, `1 ≤ n`) a coupled site whose planned sign flips becomes terminal in the
same sweep. So a site which is coupled AFTER a late stage had no planned flip in it.

* `sweep_noflip`, `run_noflip` : this fact on the stored run and on the run of the horizon.
* `run_cuts_step`, `run_cuts_le` : the cuts increase with the stage.
* **`exists_late_green`** : the late Green estimate in summed form, for the exact run: if two sites are
  coupled at stage `m` and `n` is a late stage, then the physical Green entry moved between the stages `n`
  and `m` by at most `C ρ^n`. `C`, `ρ < 1` are chosen before the disorder, the horizon and the volume.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.OrdinaryTile
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAcc famRun famStep)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {I : Incl P} {π : Par} {X : Type} {V : X → Type}
  {Qx : FamPred H X V} {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V} {s : Fin H.m}
  {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} {C_ord c_o : ℝ}

/-- **A site coupled after a late sweep had no planned flip in it.** -/
theorem sweep_noflip (hS : SigmaSmall P H π) (hO : SchedOK D ω s)
    (hin : bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (hCom : TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E)) {i : Torus3D H.L}
    (hk0 : ((execNextM D ω s st_in E).site i).kind = .coupled)
    (hl : H.lam > (H.clock s) ^ Freedman.aPar) (hs : 1 ≤ s.val) :
    planSign ω s i = planSign ω (s + 1) i := by
  have hk : ((execSweepStateM D ω s st_in E).site i).kind = .coupled := hk0
  have hn' := mem_execCuts_of_prev hn
  have hT := sweepTruth_of_entry (D.sched s) ω hS.sweep (hin.1.1 E hE hn').1.buf hO.rule hO.seed
    (hin.1.2.sign_cons E hE hn') (hin.2.aux E hE hn')
  have h := swInv_prefixAccM (D.sched s) ω (D.dec ω s st_in E) (st_in E) _ _ _ hO.valid hT hCom _ le_rfl i
  rw [prefixAccM_length] at h
  obtain ⟨⟨h1, -⟩, -⟩ := markPending_core (sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).st
    (sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).guards i
  have ht := not_todoAt_end (sch := D.sched s) hO.valid i
  have hk' : ((sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).st.site i).kind = .coupled :=
    h1.symm.trans hk
  generalize (sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).st.site i = sd at h hk'
  generalize (sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).mass i = m at h
  cases h with
  | old hk1 => exact absurd (hk1.symm.trans hk') (by decide)
  | fresh hk1 ht1 p hp => exact absurd ht1 ht
  | coup hk1 ht1 p hf => exact hf hl hs
  | aux hk1 ht1 ξ p hp =>
    exfalso
    have h2 : (preconvertSite (H.clock s) ((st_in E).site i)).kind = .coupled := hk'
    by_cases hc : ((st_in E).site i).kind = .coupled
    · unfold preconvertSite at h2
      rw [ite_eq_left hc] at h2
      exact absurd h2 fun h => by cases h
    · rw [preconvertSite_of_ne _ _ hc] at h2
      exact hc h2
  | term hk1 sd h1 h3 => exact absurd (h1.symm.trans hk') (by decide)

end Sweep

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}
  (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

/-- The late regime at stage `n`. -/
structure Late (z : Hz k) (n : ℕ) : Prop where
  one_le : 1 ≤ n
  lt_lam : (z.H.clock n) ^ Freedman.aPar < z.H.lam

lemma Late.mono {n m : ℕ} (h : Late z n) (hnm : n ≤ m) : Late z m := by
  refine ⟨h.one_le.trans hnm, lt_of_le_of_lt ?_ h.lt_lam⟩
  refine Real.rpow_le_rpow (z.H.clock_pos m).le ?_ (by unfold Freedman.aPar; norm_num)
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih => exact (clock_succ_le z.H m).trans ih

/-- Every stage from some number on is late; the number depends on `q` and `σ` only. -/
lemma late_of_pow {n : ℕ} (h1 : 1 ≤ n) (h : (k.q ^ n) ^ Freedman.aPar < z.σ) : Late z n := by
  refine ⟨h1, lt_of_le_of_lt ?_ (h.trans_le ?_)⟩
  · refine Real.rpow_le_rpow (z.H.clock_pos n).le ?_ (by unfold Freedman.aPar; norm_num)
    have e : z.H.clock n = z.H.clock 0 * k.q ^ n := by
      unfold HorizonConfig.clock Replay.clockM
      rw [pow_zero, mul_one]
      rfl
    rw [e]
    exact mul_le_of_le_one_left (pow_pos (by linarith [k.hq_lo]) n).le (z.H.clock_le_one 0)
  · refine Real.le_sqrt_of_sq_le ?_
    have h1 : z.P.q ^ z.H.m ≤ 3 / 4 := z.H.hqm_le
    have h2 : 0 < z.P.q ^ z.H.m := pow_pos z.P.hq0 _
    change z.P.σ ^ 2 ≤ Replay.lambdaSq z.P.σ z.P.q z.H.m
    unfold Replay.lambdaSq
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg z.P.σ]

/-- `sweep_noflip` for the stored run of the horizon. -/
lemma mid_noflip (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) {ω : z.Om} {s : Fin z.H.m} {st_in : ℝ → GlobalStageState z.H.L}
    {prevCuts : Finset ℝ} (hin : Buf3 z T s.val ω st_in prevCuts) (hl : Late z s.val) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v)
    (hn : E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ)) {i : Torus3D z.H.L}
    (hk : ((execNextM (Ex3 z T) ω s st_in E).site i).kind = .coupled) :
    planSign ω s i = planSign ω (s + 1) i := by
  have hO : SchedOK (Ex3 z T) ω s := schedOK_stored ω s
  have hCom := (stageInS3 L h1 h2 h3 h4 hin).committed E hE hn
  have e1 : z.H.lam > (z.H.clock s) ^ Freedman.aPar := hl.lt_lam
  have e2 := sweep_noflip (P := z.P) (H := z.H) (i := i) z.facts.small hO hin hE hn hCom hk
  exact e2 e1 hl.one_le

/-- The cuts of the run increase. -/
lemma run_cuts_step (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) :
    (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).cuts ⊆ (run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts := by
  let s : Fin z.H.m := ⟨n, hn⟩
  let acc : FamAcc (Buf3 z T) ω s.val := run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)
  have hp : acc.cuts ⊆ (preOut L h1 h2 h3 h4 G ω s acc).stageCuts := by
    rw [preOut_cuts]; exact execCutsM_mono _ _ _ _ _
  have key : ∀ N : StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val,
      famStep (core3 L h1 h2 h3 h4 h5 G).X.toFamSweep (core3 L h1 h2 h3 h4 h5 G).CM ω s acc = N →
      acc.cuts ⊆ N.stageCuts := by
    intro N hN
    by_cases hcl : s.val + 1 ≤ z.H.J_clear
    · rw [famStep_clear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      exact hp.trans (commitF3 L h5 ω s hcl _ (preOut_mid L h1 h2 h3 h4 G ω s acc)).cuts_sup
    · rw [famStep_noclear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      exact hp
  exact key _ rfl

lemma run_cuts_le (ω : z.Om) {n m : ℕ} (hnm : n ≤ m) (hm : m ≤ z.H.m) :
    (run3 L h1 h2 h3 h4 h5 G ω n (hnm.trans hm)).cuts ⊆ (run3 L h1 h2 h3 h4 h5 G ω m hm).cuts := by
  induction m, hnm using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ m hnm ih =>
    exact (ih (Nat.le_of_succ_le hm)).trans (run_cuts_step L h1 h2 h3 h4 h5 G ω m hm)

/-- **A site coupled after a late stage of the run had no planned flip in it.** -/
theorem run_noflip (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) (hl : Late z n) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ))
    {i : Torus3D z.H.L} (hk : (((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E).site i).kind = .coupled) :
    planSign ω n i = planSign ω (n + 1) i := by
  let s : Fin z.H.m := ⟨n, hn⟩
  let acc : FamAcc (Buf3 z T) ω s.val := run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)
  have hpre : E ∉ ((preOut L h1 h2 h3 h4 G ω s acc).stageCuts : Set ℝ) →
      (((preOut L h1 h2 h3 h4 G ω s acc).nextState E).site i).kind = .coupled →
      planSign ω s i = planSign ω (s + 1) i := by
    intro hcp hkp
    rw [preOut_state] at hkp
    rw [preOut_cuts] at hcp
    exact mid_noflip L h1 h2 h3 h4 (ω := ω) (s := s) (st_in := acc.state) (prevCuts := acc.cuts) acc.buf hl
      hE hcp hkp
  have key : ∀ N : StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val,
      famStep (core3 L h1 h2 h3 h4 h5 G).X.toFamSweep (core3 L h1 h2 h3 h4 h5 G).CM ω s acc = N →
      E ∉ (N.stageCuts : Set ℝ) → ((N.nextState E).site i).kind = .coupled →
      planSign ω s i = planSign ω (s + 1) i := by
    intro N hN hc hk
    by_cases hcl : s.val + 1 ≤ z.H.J_clear
    · rw [famStep_clear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      exact hpre (fun h => hc ((commitF3 L h5 ω s hcl _ (preOut_mid L h1 h2 h3 h4 G ω s acc)).cuts_sup h))
        (comOut_shift L h1 h2 h3 h4 h5 G ω s acc hcl hE hc hk).1
    · rw [famStep_noclear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      exact hpre hc hk
  exact key _ rfl hc hk

/-- **Estimate (11), summed**, at one horizon. -/
theorem run_green_late (hSw : SweepGreenRow z T) (ω : z.Om) {n : ℕ} (m : ℕ) (hnm : n ≤ m) (hm : m ≤ z.H.m)
    (hl : Late z n) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω m hm).cuts : Set ℝ)) {i j : Torus3D z.H.L}
    (hi : (((run3 L h1 h2 h3 h4 h5 G ω m hm).state E).site i).kind = .coupled)
    (hj : (((run3 L h1 h2 h3 h4 h5 G ω m hm).state E).site j).kind = .coupled) :
    ‖((run3 L h1 h2 h3 h4 h5 G ω m hm).state E).fullRes i j -
      ((run3 L h1 h2 h3 h4 h5 G ω n (hnm.trans hm)).state E).fullRes i j‖ ≤
      ∑ l ∈ Finset.Ico n m, greenStep z l := by
  induction m, hnm using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.sum_empty, sub_self, norm_zero]
  | succ m hnm ih =>
    have hlm := hl.mono hnm
    have a3 := (run_green_step L h1 h2 h3 h4 h5 G hSw ω m hm hE hc
      (mem_active_of_ne (by rw [hi]; exact fun h => by cases h))
      (mem_active_of_ne (by rw [hj]; exact fun h => by cases h))
      (run_noflip L h1 h2 h3 h4 h5 G ω m hm hlm hE hc hi)
      (run_noflip L h1 h2 h3 h4 h5 G ω m hm hlm hE hc hj)).2
    have h := ih (Nat.le_of_succ_le hm)
      (fun h => hc (run_cuts_step L h1 h2 h3 h4 h5 G ω m hm h))
      (run_core_step L h1 h2 h3 h4 h5 G ω m hm hE hc hi).1
      (run_core_step L h1 h2 h3 h4 h5 G ω m hm hE hc hj).1
    rw [Finset.sum_Ico_succ_top hnm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a3 h).trans (add_comm _ _).le)

end Run

/-- **ESTIMATE (11) OF THE NOTES, summed over the stages, for the exact run, unconditional.** `C ≥ 0` and
`0 < ρ < 1` are chosen before the disorder, the horizon and the volume. For every sample, every late stage
`n ≤ m`, every energy off the finitely many cuts of stage `m` and every two sites coupled at stage `m`, the
entry of the full inverse at stage `m` is within `C ρ^n` of the one at stage `n`. No event is excluded except
through the label `coupled` at stage `m`. -/
theorem exists_late_green {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ (c : Consts4 ha hab hb) (C ρ : ℝ), 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ z : Hz c.k, ∃ h : RowsAt c z,
      ∀ (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (ω : z.Om) (n m : ℕ) (hnm : n ≤ m)
        (hm : m ≤ z.H.m), Late z n → ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((runOf h G ω m hm).cuts : Set ℝ) →
        ∀ i j, (((runOf h G ω m hm).state E).site i).kind = .coupled →
          (((runOf h G ω m hm).state E).site j).kind = .coupled →
          ‖((runOf h G ω m hm).state E).fullRes i j -
            ((runOf h G ω n (hnm.trans hm)).state E).fullRes i j‖ ≤ C * ρ ^ n := by
  obtain ⟨c, -, -, h⟩ := exists_rows4 ha hab hb (q₁ := 0) (τ := 1) one_pos one_pos (fun _ _ _ _ _ => 1)
    (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ => one_pos) fun _ _ _ _ _ => Filter.Eventually.of_forall
      fun _ => trivial
  have h1 := sub_pos.2 (sumRho_lt_one c.k)
  exact ⟨c, _, sumRho c.k, div_nonneg (greenK_nonneg c.k) h1.le, sumRho_pos c.k, sumRho_lt_one c.k,
    fun z => ⟨h z, fun G ω n m hnm hm hl E hE hc i j hi hj =>
      (run_green_late (c.loc z) (h z).sound (h z).retry (firstNear_std c z) (h z).join (c.second z) G
        (h z).green ω m hnm hm hl hE hc hi hj).trans (greenStep_sum_le z n m)⟩⟩

end

end Anderson3D.Bdry
