import Anderson3D.GapAPreTile
import Anderson3D.GapARetryPath
import Anderson3D.GapAJoinFirst

/-!
# Part A, prefix legality: `TrialIn` at the tiles of the concrete schedule

* `CpreIn`: lower bounds on `C_pre`; none involves `q`, `σ`, a clock or a state.
* `preConst_sched`: `PreConst` for the row constants of the schedule.
* `trialIn_of_tileEntry`: `GapAPass.TrialIn` from `TileEntry`, for both configurations of a tile.
* **`trialIn_main`**: `TrialIn` at the first trial of every tile. The history enters through `BeforeIn`
  (positions `i < j` only). `EnergyRecords` along the path sweep, then trial, is a hypothesis.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale AndersonTools Anderson3D.GapAL

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **Lower bounds on `C_pre`.** -/
structure CpreIn (P : ScaleParams) (C_pre : ℝ) : Prop where
  one : 1 ≤ C_pre
  aux : 2 * P.C_A + 4 ≤ C_pre
  rows : cRows P + 3 + (P.C_r + P.C_r / P.c_A) ≤ C_pre
  tail : 24 / (3 / 4 * min P.c_r 12) ≤ C_pre
  metric : 2 * P.C_met ≤ C_pre
  form : FormConst P C_pre

theorem preConst_sched {CT CD Ap C_pre : ℝ} {hCT : 0 ≤ CT} {hCD : 0 ≤ CD} {hAp : 0 ≤ Ap}
    (h : CpreIn P C_pre) (t : Clk) :
    PreConst P (rowK (rowParOf P CT CD Ap hCT hCD hAp) t) t (P.C_A + 2) (cRows P)
      (rowParOf P CT CD Ap hCT hCD hAp).c₀ (2 * P.C_met) C_pre := by
  have h5 : 0 < (3 / 4 : ℝ) * min P.c_r 12 :=
    mul_pos (by norm_num) (lt_min P.hcr_pos (by norm_num))
  have h7 : 2 / (3 / 4 * min P.c_r 12) ≤ 24 / (3 / 4 * min P.c_r 12) :=
    div_le_div_of_nonneg_right (by norm_num) h5.le
  refine ⟨h.one, (rowParOf P CT CD Ap hCT hCD hAp).c₀_pos, rfl, ?_, by linarith [h.aux], ?_, ?_, ?_,
    h.metric⟩
  · change 2 * P.C_met * (t : ℝ) ^ (-(103 / 100 : ℝ)) = 2 * P.C_met * (t : ℝ) ^ (-1.03 : ℝ)
    norm_num
  · change cRows P + 1 + 2 + (P.C_r + P.C_r / P.c_A) ≤ _
    linarith [h.rows]
  · change 2 / (3 / 4 * min P.c_r 12) ≤ _
    exact h7.trans h.tail
  · exact h.tail

/-- Site data of the entering buffer. -/
theorem siteData_stage {s : ℕ} {ηs : Torus3D H.L → Bool} {st0 : GlobalStageState H.L}
    (hleg : LegalStageBoundary P H ηs st0) (hst : st0.stage = s) {c : SiteConst} {e : ℝ}
    (hc : SiteFit P H s c e) : ∀ v ∈ st0.activeSet,
      SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) (H.clock s) (st0.site v) := by
  have ht : st0.t = H.clock s := by rw [hleg.t_eq, hst]
  have h5 : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored - (st0.site i).rExact‖ ≤
      H.clock s ^ (5000 : ℕ) := fun i hi => by rw [← ht]; exact hleg.stored_prec i hi
  rw [← ht]
  refine siteData_of_legal hleg c hc.Ma (by linarith [hc.Cr]) hc.m (fun i hi => ?_)
    (fun i hi => (h5 i hi).trans hc.e_ge)
  have h1 := norm_le_norm_add_norm_sub' (st0.site i).rStored (st0.site i).rExact
  have h2 := h5 i hi
  have h3 : H.clock s ^ (5000 : ℕ) ≤ 1 := pow_le_one₀ (H.clock_pos s).le (H.clock_le_one s)
  linarith [(hleg.r_bounds i hi).2.2, hc.Cr]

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
/-- **`EnergyRecords` at every good prefix of one trial at position `j`**, along the committed tiles
before `j` followed by the trial. -/
def TrialRecords {l : ℕ} (T : TileConfig P H s.val l) (σ₁ : Torus3D H.L → Bool)
    (st1 : GlobalStageState H.L) (ε_L : ℝ) : Prop :=
  ∀ (ωT : TileOmega P H T) (k : ℕ), k < T.numSlots →
    prefixGood T (fun i => runTilePrefixK T (passSet T st1) st1
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) k →
    EnergyRecords P st0 (sweepBd (sched F A_pass signOf s) d j + (k + 1))
      (GapARetry.trialPath T st1 (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass
        (sweepBd (sched F A_pass signOf s) d j) (sweepSeq (sched F A_pass signOf s) ω d st0) ωT)
      P.C_broad ((P.c_r / P.C_A) ^ 2) ε_L

/-- **`TrialIn` from the entry facts**, for any configuration, entering from a state `st1` with the
matrix data of the accumulator before tile `j`. -/
theorem trialIn_of_tileEntry (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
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
    (hR : TrialRecords F A_pass signOf s ω d st0 j T σ₁ st1 ε_L) :
    GapAPass.TrialIn T st1 (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass C_pre := by
  have hMa : Replay.reportMag P.σ P.q H.m (s.val + 1) ≤ c.Ma := (reportMag_le_lam H _).trans hc.Ma
  have hD := siteData_stage hS.legal hS.stage hc
  have hst_t : st0.t = H.clock s.val := by rw [hS.legal.t_eq, hS.stage]
  have e0 : sweepSeq (sched F A_pass signOf s) ω d st0 0 = ofAcc (H.clock s.val) st0 (fun _ => 1) :=
    sweepSeq_bd 0 (Nat.zero_le _)
  refine GapARetry.trialIn_of_entry hE.fits (by unfold cRows; linarith) (preConst_sched hCp _) hCp.form
    hE.geom hE.data hE.masses (hE.vol _ hCp.form.eleven) (fun ωT k hstop => ?_)
    (fun i hq hi => (hE.defect i hq hi).trans (mul_le_mul_of_nonneg_right (by linarith [hCp.form.eleven])
      (Real.rpow_nonneg T.t_pos.le _))) hMa hfr hS.legal hS.stage (by
        rw [e0]
        exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun i hi => by
          rw [ofAcc_mass (by simpa [GlobalStageState.activeSet] using hi), hst_t]; exact one_mul _⟩)
    (by rw [e0]; rfl)
    (sweepPath_before hMa (sched_valid F A_pass signOf s) hj.le (fun i hij => h.inv i hij.le (by omega))
      h.alarm h.retry hD) (by rw [sweepSeq_bd j hj.le]; exact hsame) hsm hR
  have hal := GapARetry.noAlarm_of_unstopped hstop
  have he := runTilePrefixK_eq_free T st1 _ σ₁ A_pass ωT hstop
  rw [he] at hal ⊢
  exact hE.met ωT k hal

/-- The slots of tile `j` are fresh before it. -/
theorem slotsFresh_main (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j)
    (hj : j < (sched F A_pass signOf s).order.length) {c : SiteConst}
    (hD : ∀ v ∈ st0.activeSet,
      SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) (H.clock s.val) (st0.site v)) :
    SlotsFresh c ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass := fun v hv hnt => by
  have hI := h.inv j le_rfl hj.le v
  obtain ⟨p, h1, -, h2⟩ := hI.fresh_of
    (todoAt_slot (sched_valid F A_pass signOf s) hj (List.mem_toFinset.2 hv)).1 hnt
  have h3 := hD v (by simpa [GlobalStageState.activeSet] using hI.e_nonterm hnt)
  rw [h1]
  exact ⟨h2, h3.congr ⟨rfl, rfl, rfl, rfl⟩ rfl⟩

/-- **`TrialIn` at the first trial of tile `j`** of the concrete schedule. Only the tiles before `j`
enter, and only through soundness and the presence of a retry. -/
theorem trialIn_main (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j)
    (hj : j < (sched F A_pass signOf s).order.length)
    {c : SiteConst} {e : ℝ} (hc : SiteFit P H s.val c e) {C_pre : ℝ} (hCp : CpreIn P C_pre) {ε_L : ℝ}
    (hsm : FormSmall ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) c.εc ε_L)
    (hR : TrialRecords F A_pass signOf s ω d st0 j
      ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (signOf (prefixAccM (sched F A_pass signOf s) ω d st0 j).st)
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).st ε_L) :
    GapAPass.TrialIn ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass
      (signOf (prefixAccM (sched F A_pass signOf s) ω d st0 j).st) A_pass C_pre :=
  trialIn_of_tileEntry hS h hj (tileEntry_main hS h hj) hc
    (slotsFresh_main h hj (siteData_stage hS.legal hS.stage hc))
    ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩ hCp hsm hR

end Concrete

end

end Anderson3D.OrdinaryTile.GapAPre
