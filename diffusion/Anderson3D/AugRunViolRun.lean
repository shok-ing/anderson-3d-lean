import Anderson3D.AugRunViolation
import Anderson3D.AugRunCapsRun
import Anderson3D.GapALegalRowFirst
import Anderson3D.GapASchedRow

/-!
# Violations of the first trials along the finished run

* `exists_entryCapRow`: at the first trial of every tile of the stored run the entering passive caps hold.
* `runViol`: the samples for which the first trial of tile `k` in stage `n + 1` has an inner violation without alarm, at
  the state of `Dens.run3` before the tile.
* `runViol_cond_prob`: given the history of the tile (`GapCGlue.tileAtom`), the probability of `runViol` is at most
  `exp (-c_fail t^(-γ_fail))`, off a finite set of energies. The rows are those of the finished proof.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapBIn
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK PreFacts StageIn
open Anderson3D.OrdinaryTile.GapARetry Anderson3D.GapALegal
open Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.Multiscale.MasterRepair3 (FamPred)
open AndersonTools TrialUpdates

noncomputable section

/-- **Entering passive caps along the buffered families**, below one `λ` and one clock chosen before the horizon. -/
theorem exists_entryCap_stored (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass) (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.d_col = P₀.d_col → P.Nc = P₀.Nc →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ ℓ → H.clock 0 ≤ t₀ →
      ∀ (Ic : Incl P) (π : Par) (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
        (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (rad : Fin H.m → ℝ)
        (Qx : FamPred H PrivCoord PrivVal) (Rv η : ℝ),
        I.B = B₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ (s : Fin H.m) k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧
          ConvSmall (I.cfg s k aux) Rv η ∧ ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        4 * η ≤ (1 - π.τ) / 2 * gapMin P → SweepSmall P H →
        InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) →
        ∀ ω (s : Fin H.m) st_in prevCuts,
          bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π Qx) s ω st_in prevCuts →
          ∀ E ∈ Ioo P.u P.v, E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ) →
          let sc := sched F A_pass stageSign s
          let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
          ∀ j (hj : j < sc.order.length), GapTrans.SoundBefore sc ω d (st_in E) j →
            GapTrans.CapK A_pass (passSet (sc.cfg sc.order[j]) (prefixAccM sc ω d (st_in E) j).st)
              (initTileExecStateM (sc.cfg sc.order[j]) (prefixAccM sc ω d (st_in E) j).st
                (prefixAccM sc ω d (st_in E) j).mass (stageSign (prefixAccM sc ω d (st_in E) j).st) :
                TileExecState P H (sc.cfg sc.order[j])) := by
  obtain ⟨ℓ, t₁, h0, h1, h⟩ := exists_stageStart P₀ B₀ A_pass hA hCsp₀ one_pos
  refine ⟨ℓ, min t₁ (swClock B₀ 4096), h0, lt_min h1 (swClock_pos B₀ 4096), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hl hs Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F RL rad Qx Rv η
    hIB hcs hrm hsm hη hsw hnum ω s st_in prevCuts hin E hE hn sc d j hj hb
  obtain ⟨hC, hCD, hA0, hCsp, c, hst, -, -, -⟩ := h P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hl Ic π
    PrivCoord PrivVal P_priv I pSite F Qx ω s st_in prevCuts Rv η hIB
    (((GapC.clock_le_zero H s).trans hs).trans (min_le_left _ _)) hcs hrm (hsm s) hη hsw hnum
    (by rw [hIB]; exact hs.trans (min_le_right _ _)) hin
  have hS := hst E hE (mem_execCuts_of_prev hn)
  exact (tileEntry_main hS.stage (GapAPre.beforeIn_of_sound hS hb) hj).cap

section Skel

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Row: entering passive caps** at the first trial of every tile of the stored run, given soundness before it. -/
def EntryCapRow {k : Consts3 ha hab hb} (z : Hz k) (T : StoredData z.I) : Prop :=
  ∀ ω (s : Fin z.H.m) st_in prevCuts, Buf3 z T s ω st_in prevCuts → ∀ E ∈ Ioo z.P.u z.P.v,
    E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) →
    let sc := sched (privFam z.I) (aPass3 k.Cin) stageSign s
    let d := sweepDec ((RL3 z T).sweep s) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), GapTrans.SoundBefore sc ω d (st_in E) j →
      GapTrans.CapK (aPass3 k.Cin) (passSet (sc.cfg sc.order[j]) (prefixAccM sc ω d (st_in E) j).st)
        (initTileExecStateM (sc.cfg sc.order[j]) (prefixAccM sc ω d (st_in E) j).st
          (prefixAccM sc ω d (st_in E) j).mass (stageSign (prefixAccM sc ω d (st_in E) j).st) :
          TileExecState z.P z.H (sc.cfg sc.order[j]))

/-- **`EntryCapRow` in full.** The thresholds depend on the band, `q` and `Cin` only. -/
theorem exists_entryCapRow (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ ℓ₀ t₀ : ℝ, 0 < ℓ₀ ∧ 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      k.R₀ = CrB + 1 → k.η = etaB a b → k.ℓ ≤ ℓ₀ → (∀ t, k.Ex t → t ≤ t₀) →
      ∀ (z : Hz k) (T : StoredData z.I), EntryCapRow z T := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨ℓ₀, t₀, h0, h1, h⟩ := exists_entryCap_stored
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin) (aPass3_ge_one hCin) hsp0
  refine ⟨ℓ₀, t₀, h0, h1, ?_⟩
  intro k eq ei hR hη hℓ hEx z T
  subst eq ei
  have hSF := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
  rw [hR, hη] at hSF
  have hF := z.facts
  have hw : (2 * z.P.C_sp + 1) / min z.P.c_A 1 ≤ aPass3 k.Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  exact h z.P z.H rfl rfl rfl rfl rfl rfl rfl rfl g1 hw (hF.lam_le.trans hℓ) (hEx _ (hF.extra 0).1) z.Ic
    k.π _ _ _ z.I _ (privFam z.I) (RL3 z T) (stdRad z.H k.Kr ·.val) _ k.R (etaB a b) rfl hSF.coord
    hSF.room (fun s j aux => hSF.tileSmall (z.I.cfg s j aux) le_rfl)
    (etaB_margin ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) exp3_pos z.σ z.hσ0
      (z.hσ_lt.trans_le (min_le_right _ _))) hF.small.sweep hF.install

end Skel

/-! ## The event on the full sample space -/

section Event

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
  {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool}

open Classical in
/-- **Violation without alarm** in the first trial at position `j`, for the accumulators `acc`. -/
def violAt (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  Finset.univ.filter fun ω =>
    (sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω ∈
      violM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st (acc ω).mass
          (signOf (acc ω).st) A_pass \
        alarmM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st (acc ω).mass
          (signOf (acc ω).st) A_pass

variable {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s} {e1 e2 : ResetFun H}
  {S0 : ℝ → GlobalStageState H.L} {bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ}

/-- **Conditional bound of the violations along the exact run**, from the soundness, the bound of the inner failures and
the entering caps. -/
theorem violAt_cond_prob (hA : 0 < A_pass) (hD : RunLocOK D P.u P.v)
    (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
    (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω → HasRec (S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    (hsnd : ExSound D e1 e2 S0 bad) {b : Fin H.m → ℝ} (hb : TrialFailBound D e1 e2 S0 bad b) {s : Fin H.m}
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hoff : E ∉ offSet D bad)
    (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT) (j : ℕ)
    (hj : j < (sched F A_pass signOf s).order.length)
    (hacc : ∀ ω, acc ω = prefixAccM (sched F A_pass signOf s) ω
      (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E) (exAt D e1 e2 S0 E s ω) j)
    (hcap : ∀ ω, GapTrans.CapK A_pass
      (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st)
      (initTileExecStateM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st (acc ω).mass
        (signOf (acc ω).st) : TileExecState P H _))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω ∩ violAt F A_pass signOf s j hj acc) ≤
      b s * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω) := by
  refine le_trans (Replay.FiniteProductSpace.eventProb_mono _ (Finset.inter_subset_inter_left fun ω' hω => ?_))
    (tileFail_le hD hη h0 hsnd hb (sched F A_pass signOf s).order[j] hE hoff ω)
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (Finset.mem_filter.1 hω).2
  have h3 := (Finset.mem_union.1 (violM_subset hA (hcap ω') h1)).resolve_left h2
  have hidx : (sched F A_pass signOf s).order.idxOf (sched F A_pass signOf s).order[j] = j :=
    (sched_valid F A_pass signOf s).order_nodup.idxOf_getElem j hj
  have h4 : ∀ j', j' = j → ω' ∈ posFail F A_pass signOf s (D.sweep s) P.u P.v (exAt D e1 e2 S0 E s)
      (fun ω => runPair D P.u P.v ω s.val) E j' (sched F A_pass signOf s).order[j] := by
    rintro _ rfl
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hacc ω'] at h3
    exact h3
  exact h4 _ hidx

end Event

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I}

/-- The state of `Dens.run3` before position `j` of the sweep of stage `n + 1`, at the energy `E`. -/
def runAcc3 (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (h5 : SecondNearRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (n : ℕ)
    (hn : n + 1 ≤ z.H.m) (E : ℝ) (j : ℕ) (ω : z.Om) :
    SweepAccM z.H.L (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).nT :=
  prefixAccM (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩) ω
    (sweepDec ((RL3 z T).sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω n) E)
    ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E) j

/-- **Violations of the first trials of `Dens.run3`, conditional on the past.** For every tile, given the coordinates read
before it (`tileAtom`), the first trial at the state of the run has an inner violation without alarm with probability at
most `exp (-c_fail t^(-γ_fail))`, `t` the clock after the stage. The energy avoids finitely many values: the cuts of all
samples. The rows `TrialRow` and `EntryCapRow` hold for the finished run (`exists_trialRow_records`,
`exists_entryCapRow`). -/
theorem runViol_cond_prob (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (h5 : SecondNearRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)
    (hcap : EntryCapRow z T) {bad : z.Om → Finset ℝ} (hbad : ∀ ω, z.S0.initCuts ⊆ bad ω) (hsnd : ExSoundRow z T bad)
    (htr : TrialRow z T bad) (hCin : 0 ≤ k.Cin) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hoff : E ∉ offSet (RL3 z T) bad)
    (hcuts : ∀ ω, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ)) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length) (ω : z.Om) :
    (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
        (tileAtom (RL3 z T) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩
            (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j] E ω ∩
          violAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj (runAcc3 L h1 h2 h3 h4 h5 G n hn E j)) ≤
      Real.exp (-k.KS.c_fail * (z.H.clock (n + 1)) ^ (-k.KS.γ_fail)) *
        (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
          (tileAtom (RL3 z T) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩
            (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j] E ω) := by
  have V := fun ω => run_stageView L h1 h2 h3 h4 h5 G ω n hn hE (hcuts ω)
  have hpre := fun ω => mem_execCuts_of_prev (V ω).off
  have hpin := fun ω => Pin.exAt (s := ⟨n, hn⟩) (V ω).buf.2.rest.2 hE (hpre ω)
  exact violAt_cond_prob (zero_lt_one.trans_le (aPass3_ge_one hCin)) (schedRunLocOK _ _ _ _ L.ok z.S0) (fun _ _ => rfl)
    (fun ω E hE hn => (sched_start0 (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ T z.S0 ω).1 E hE
      fun h => hn (hbad ω h)) hsnd htr hE hoff (runAcc3 L h1 h2 h3 h4 h5 G n hn E j) j hj
    (fun ω => congrArg (fun x => prefixAccM (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩) ω
      (sweepDec ((RL3 z T).sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω n) E) x j) (hpin ω))
    (fun ω => hcap ω ⟨n, hn⟩ _ _ (V ω).buf E hE (V ω).off j hj
      (soundBefore_rows h1 h2 ω ⟨n, hn⟩ _ _ (V ω).buf E hE (V ω).off j)) ω

end Run

end

end Anderson3D.AugSweep
