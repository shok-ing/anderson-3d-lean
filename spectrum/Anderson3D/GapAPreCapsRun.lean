import Anderson3D.GapAPreTrial
import Anderson3D.GapALegalFormCaps

/-!
# Part A, prefix legality: the caps of an unfinished trial, and the records by induction on the prefix

* **`trialCaps_good`**: `TrialCaps` up to every unstopped prefix `kM` of a trial, from `TileEntry`.
* `site_good`, `lag_good`, `lnGood_free`: port weights, imaginary parts, lag and second record at the
  states of `runTileFreeM` up to `kM`.
* `TrialRecordsAt`, **`trialRecords_of_step`**: `TrialRecords` when the record at prefix `k` may use the
  whole prestate condition at the prefixes before `k`.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale AndersonTools Anderson3D.GapAL TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

section Caps

variable {s l : ℕ} {T : TileConfig P H s l} {K : RowConst} {Rc : RunConst} {A_pass Rv η X : ℝ}
  {σ₀ : Torus3D H.L → Bool} {st1 : GlobalStageState H.L} {m : Torus3D H.L → ℝ}
  {ω : TileOmega P H T} {kM : ℕ}

/-- The states before an unstopped prefix are unstopped states of the run over `passSet`. -/
lemma free_eq (hstop : (runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass kM ω).stopped = false)
    {k : ℕ} (hk : k ≤ kM) :
    (runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass k ω).stopped = false ∧
      runTileFreeM T st1 m σ₀ A_pass k ω = runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass k ω ∧
      (runTileFreeM T st1 m σ₀ A_pass k ω).spatialAlarm = false := by
  have h1 := runTilePrefixK_unstopped_of_le T st1 m σ₀ A_pass ω hk hstop
  have h2 := runTilePrefixK_eq_free T st1 m σ₀ A_pass ω h1
  exact ⟨h1, h2.symm, by rw [← h2]; exact GapARetry.noAlarm_of_unstopped h1⟩

/-- Core facts at the states of the free run up to `kM`. -/
lemma core_free (h : TileEntry T K Rc A_pass Rv η X σ₀ st1 m) (hkM : kM ≤ T.numSlots)
    (hstop : (runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass kM ω).stopped = false)
    (hsp : 0 ≤ P.C_sp) {k : ℕ} (hk : k ≤ kM) :
    PrefixCore T K A_pass (P.C_A + 2) (cRows P) σ₀ ω (preSiteM T st1 m) (preMass st1 m)
      (initTileExecStateM T st1 m σ₀) (runTileFreeM T st1 m σ₀ A_pass k ω) := by
  obtain ⟨h1, h2, h3⟩ := free_eq hstop hk
  have hm := h.met ω k h3
  rw [h2] at hm ⊢
  exact (coreK_prefix h.fits (by unfold cRows; linarith) h.data h.met0 ω k (hk.trans hkM) h1 hm).1

/-- **Caps up to an unstopped prefix.** -/
theorem trialCaps_good (h : TileEntry T K Rc A_pass Rv η X σ₀ st1 m) (hA : 0 ≤ A_pass)
    (hsp : 0 ≤ P.C_sp) {ρ₁ : ℝ} (hρ : ρ₁ < 1) (hkM : kM ≤ T.numSlots)
    (hstop : (runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass kM ω).stopped = false) :
    TrialCaps (farK K A_pass hA ρ₁ hρ) T st1 m σ₀ A_pass ω (ofAcc T.t st1 m).diag kM := by
  have hC0 : 0 ≤ P.C_A + 2 + 1 := by linarith [C_A_pos P]
  have hcore := fun k (hk : k ≤ kM) => core_free h hkM hstop hsp hk
  have hms : ∀ k ≤ kM, ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω) =
      msOf (runTileFreeM T st1 m σ₀ A_pass k ω) := fun k hk =>
    ofExec_eq_msOf (hcore k hk).facts.mat.mass_term
  refine
    { le := hkM
      no_alarm := fun k hk => (free_eq hstop hk).2.2
      slot_one := fun v hv hva => (h.data.sites.slot v hv (Finset.mem_filter.1 hva).2).1
      two := h.masses
      ok := fun k hk => ⟨(hcore k hk).facts.mat.inv, (hcore k hk).facts.mat.sqA⟩
      diag := fun k hk i => ?_
      mid := fun k hk a ha ha' b hb hb' => ?_
      dec := fun k hk x hx y hy => ?_
      coord := fun k hk i hi => ?_
      A_ne := fun k hk i hi => ?_ }
  · have h1 := diag_change_le hC0 h.fits.coord h.coord (b := initTileExecStateM T st1 m σ₀)
      ⟨fun v => rfl, fun v => initM_portMass T st1 m σ₀ v, fun v => rfl⟩ (hcore k hk).facts.sites i
    rw [ofExec_diag, ← init_diag h.data.ok σ₀]
    refine (h1.trans h.fits.rows.BD).trans (le_of_eq ?_)
    change K.B_D = 2 * K.B_D / 2
    ring
  · obtain ⟨h1, h2, -⟩ := free_eq hstop hk
    rw [h2]
    exact (runTilePrefixK_passive T st1 m σ₀ A_pass ω (passive_init h.fits h.data) k h1 a
      (Finset.mem_inter.2 ⟨ha, ha'⟩) b (Finset.mem_inter.2 ⟨hb, hb'⟩)).1
  · rw [hms k hk] at hx hy ⊢
    have h1 := ((hcore k hk).decay x hx y hy).2
    have h2 : 2 * K.ν = K.c / 48 := by unfold RowConst.ν; ring
    rw [h2] at h1; exact h1
  · rw [hms k hk] at hi ⊢
    have h1 := (hcore k hk).coord i hi
    exact ⟨h1.1, h1.2.1⟩
  · rw [show (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).act = _ from ofAcc_act _ _ _] at hi
    have h1 := ((hcore k hk).siteOK i (Finset.mem_filter.1 hi).2).A_lo
    rw [ofExec_A hi]
    exact norm_pos_iff.1 (P.hcA_pos.trans_le h1)

/-- **Port weights and imaginary parts** at the surviving sites, up to an unstopped prefix. -/
theorem site_good (h : TileEntry T K Rc A_pass Rv η X σ₀ st1 m) (hsp : 0 ≤ P.C_sp)
    (hkM : kM ≤ T.numSlots)
    (hstop : (runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass kM ω).stopped = false) :
    ∀ k ≤ kM, ∀ x ∈ (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).act,
      (0 ≤ massP (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)) x ∧
        massP (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)) x ≤ P.C_r / P.c_A) ∧
      (0 ≤ ((ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).site x).rExact.im ∧
        ((ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).site x).rExact.im ≤ P.C_r) := by
  intro k hk x hx
  rw [show (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).act = _ from ofAcc_act _ _ _] at hx
  have h1 := (core_free h hkM hstop hsp hk).siteOK x (Finset.mem_filter.1 hx).2
  have h2 : 0 ≤ ((runTileFreeM T st1 m σ₀ A_pass k ω).curSt.site x).rExact.im :=
    P.hcr_pos.le.trans h1.r_lo
  have h3 : ((runTileFreeM T st1 m σ₀ A_pass k ω).curSt.site x).rExact.im ≤ P.C_r :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans h1.r_hi
  have h4 : P.c_A ≤ ‖(ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).A x‖ := by
    rw [ofExec_A hx]; exact h1.A_lo
  refine ⟨⟨div_nonneg h2 (norm_nonneg _), ?_⟩, h2, h3⟩
  exact div_le_div₀ (C_r_pos P).le h3 P.hcA_pos h4

/-- **Lag** at the surviving sites, up to an unstopped prefix. -/
theorem lag_good (h : TileEntry T K Rc A_pass Rv η X σ₀ st1 m) (hsp : 0 ≤ P.C_sp)
    (hkM : kM ≤ T.numSlots)
    (hstop : (runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass kM ω).stopped = false) :
    ∀ k ≤ kM, ∀ x ∈ (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).act,
      ‖(ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).U x‖ ≤
        (cRows P + 1 + 2 + K.C_ρ) * T.t ^ Freedman.aStarPar := by
  intro k hk x hx
  have hc := core_free h hkM hstop hsp hk
  rw [show (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).act = _ from ofAcc_act _ _ _] at hx
  rw [ofExec_eq_msOf hc.facts.mat.mass_term, msOf_U hc.facts.mat]
  exact hc.caps.U x hx

/-- **Change of the lag** since the entry of the trial. -/
theorem lagChange_good (h : TileEntry T K Rc A_pass Rv η X σ₀ st1 m) (hsp : 0 ≤ P.C_sp)
    (hkM : kM ≤ T.numSlots)
    (hstop : (runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass kM ω).stopped = false) :
    ∀ k ≤ kM, ∀ x ∈ (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).act,
      ‖(ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).U x -
        (ofExec T (runTileFreeM T st1 m σ₀ A_pass 0 ω)).U x‖ ≤
        2 * (cRows P + 1 + 2 + K.C_ρ) * T.t ^ Freedman.aStarPar := by
  intro k hk x hx
  have h1 := lag_good h hsp hkM hstop k hk x hx
  have h2 : x ∈ (ofExec T (runTileFreeM T st1 m σ₀ A_pass 0 ω)).act := by
    rw [show (ofExec T (runTileFreeM T st1 m σ₀ A_pass k ω)).act = _ from ofAcc_act _ _ _] at hx
    rw [show (ofExec T (runTileFreeM T st1 m σ₀ A_pass 0 ω)).act = _ from ofAcc_act _ _ _]
    exact (core_free h hkM hstop hsp hk).tel.act hx
  have h3 := lag_good h hsp hkM hstop 0 (Nat.zero_le _) x h2
  exact (norm_sub_le _ _).trans (by linarith)

/-- The second record along the free run at a good prefix. -/
theorem lnGood_free
    (hg : prefixGood T (fun j => runTilePrefixK T (passSet T st1) st1 m σ₀ A_pass j ω) kM) :
    ∀ k ≤ kM, LNGood T (runTileFreeM T st1 m σ₀ A_pass k ω) := fun k hk => by
  rw [(free_eq hg.1 hk).2.1]; exact hg.2 k hk

end Caps

/-! ### Records by induction on the prefix -/

section Concrete

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
  {st0 : GlobalStageState H.L} {τ τ' hz ηs : Torus3D H.L → Bool} {CD R₀ Rv η : ℝ}
  {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp} {j : ℕ}

variable (F A_pass signOf s ω d st0 j) in
/-- **The record at prefix `k` may use the prestate condition at the good prefixes before `k`.** -/
def TrialRecordsStep {l : ℕ} (T : TileConfig P H s.val l) (σ₁ : Torus3D H.L → Bool)
    (st1 : GlobalStageState H.L) (C_pre ε_L : ℝ) : Prop :=
  ∀ (ωT : TileOmega P H T) (k : ℕ), k < T.numSlots →
    prefixGood T (fun i => runTilePrefixK T (passSet T st1) st1
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) k →
    (∀ i < k, prefixGood T (fun i => runTilePrefixK T (passSet T st1) st1
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) i →
      TilePrestateCondKS P H T (passSet T st1) A_pass C_pre (runTilePrefixK T (passSet T st1) st1
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT)) →
    EnergyRecords P st0 (sweepBd (sched F A_pass signOf s) d j + (k + 1))
      (GapARetry.trialPath T st1 (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass
        (sweepBd (sched F A_pass signOf s) d j) (sweepSeq (sched F A_pass signOf s) ω d st0) ωT)
      P.C_broad ((P.c_r / P.C_A) ^ 2) ε_L

/-- **`TrialRecords` from the inductive form.** -/
theorem trialRecords_of_step (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j)
    (hj : j < (sched F A_pass signOf s).order.length) {l : ℕ} {T : TileConfig P H s.val l}
    {σ₁ : Torus3D H.L → Bool} {st1 : GlobalStageState H.L}
    (hE : TileEntry T (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      A_pass Rv η (xAux P) σ₁ st1 (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass)
    {c : SiteConst} {e : ℝ} (hc : SiteFit P H s.val c e)
    (hfr : SlotsFresh c T st1 (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass)
    (hsame : (ofAcc (H.clock s.val) (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass).Same
        (ofAcc (H.clock s.val) st1 (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass))
    {C_pre : ℝ} (hCp : CpreIn P C_pre) {ε_L : ℝ} (hsm : FormSmall T c.εc ε_L)
    (hR : TrialRecordsStep F A_pass signOf s ω d st0 j T σ₁ st1 C_pre ε_L) :
    TrialRecords F A_pass signOf s ω d st0 j T σ₁ st1 ε_L := by
  have hMa : Replay.reportMag P.σ P.q H.m (s.val + 1) ≤ c.Ma := (reportMag_le_lam H _).trans hc.Ma
  have hD := siteData_stage hS.legal hS.stage hc
  have hst_t : st0.t = H.clock s.val := by rw [hS.legal.t_eq, hS.stage]
  have e0 : sweepSeq (sched F A_pass signOf s) ω d st0 0 = ofAcc (H.clock s.val) st0 (fun _ => 1) :=
    sweepSeq_bd 0 (Nat.zero_le _)
  intro ωT k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk hg
  refine hR ωT k hk hg fun i hi hgi => ?_
  have hreach := fun n (hn : n ≤ T.numSlots) hs => GapARetry.reached_prefix (σ₀ := σ₁)
    (A_pass := A_pass) hMa hfr hS.legal hS.stage (M := sweepSeq (sched F A_pass signOf s) ω d st0)
    (n₀ := sweepBd (sched F A_pass signOf s) d j)
    (by
      rw [e0]
      exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun i hi => by
        rw [ofAcc_mass (by simpa [GlobalStageState.activeSet] using hi), hst_t]; exact one_mul _⟩)
    (by rw [e0]; rfl)
    (sweepPath_before hMa (sched_valid F A_pass signOf s) hj.le (fun i hij => h.inv i hij.le (by omega))
      h.alarm h.retry hD) (by rw [sweepSeq_bd j hj.le]; exact hsame) (passSet T st1) ωT n hn hs
  have hs0 := runTilePrefixK_unstopped_of_le T st1 _ σ₁ A_pass ωT (Nat.zero_le i) hgi.1
  have hg0 : prefixGood T (fun i => runTilePrefixK T (passSet T st1) st1
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) 0 :=
    ⟨hs0, fun n hn => hgi.2 n (hn.trans (Nat.zero_le i))⟩
  have hm := hE.met ωT i (free_eq hgi.1 le_rfl).2.2
  rw [(free_eq hgi.1 le_rfl).2.1] at hm
  exact (prestateKS_prefix hE.fits (by unfold cRows; linarith) (preConst_sched hCp _) hCp.form hE.geom
    hE.data hE.masses hE.slot (hE.vol _ hCp.form.eleven) hE.met0 ωT i (by omega) hgi hm
    (hreach 0 (Nat.zero_le _) hs0) (hreach i (by omega) hgi.1)
    (ih 0 (by omega) (by omega) hg0) (ih i hi (by omega) hgi) hsm).1

end Concrete

end

end Anderson3D.OrdinaryTile.GapAPre
