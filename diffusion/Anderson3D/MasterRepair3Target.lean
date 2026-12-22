import Anderson3D.MasterRepair3Skeleton
import Anderson3D.GapAExec2DagStd
import Anderson3D.GapALTrialSched
import Anderson3D.GapCCorePrecEnd
import Anderson3D.GapCCoreFacts
import Anderson3D.GapAPreTrial
import Anderson3D.GapALegalRowJoinRow
import Anderson3D.GapCGlueTwoPass
import Anderson3D.GapALAudit
import Anderson3D.GapAPreJoint
import Anderson3D.GapTransStart

/-!
# Two-level assembly: the target theorem with the concrete stored data

The stored data are `stdStored` with the damping constant `q · c_r`.

* `cPre4`, `cpreIn_band`, `preConst_band_of_le`: the prestate constant and the lower bounds on it.
* `Consts4`: constants for which every step except the energy records is a theorem.
* **`exists_consts4`**: they exist; the order is `CH, Cin, C_pre`, then `q`, then `C_e, C_L, κ`, then
  `C₀, Kr, C_D, Cθ`, then the conditions on `λ`, the clocks and `σ`.
* **`anderson3d_pure_AC_target`**: the target theorem from the energy records of the first trials, of the
  retries and of the finished sweep.
* **`anderson3d_pure_AC_of_records`**: the same with the quantifiers over the constants written out.
-/

namespace Anderson3D.FullAssemblyRepaired3

open scoped BigOperators
open MeasureTheory
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans Anderson3D.Operator
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamCommit famRun)
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.GapCCore (coreEx coreEx_eventually ResetPrecisionC)
open Anderson3D.OrdinaryTile.GapAPass (FirstTrials TrialIn)
open Anderson3D.OrdinaryTile.GapAPre (FirstRecords RetryRecordsRow)
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-! ## 1. A smaller threshold -/

/-- The same constants with a smaller `σ`-threshold. -/
def Consts3.shrink (k : Consts3 ha hab hb) {τ : ℝ} (h0 : 0 < τ) : Consts3 ha hab hb :=
  { k with
    σ_exec := min τ k.σ_exec
    hσ_pos := lt_min h0 k.hσ_pos
    hσ_heat := (min_le_right _ _).trans k.hσ_heat
    hσ_geo := (min_le_right _ _).trans k.hσ_geo
    core := fun σ hσ0 hσ_lt => k.core σ hσ0 (hσ_lt.trans_le (min_le_min_right _ (min_le_right _ _)))
    num := fun σ hσ0 hσ_lt H => k.num σ hσ0 (hσ_lt.trans_le (min_le_min_right _ (min_le_right _ _))) H }

/-! ## 2. The prestate constant -/

variable (a b) in
/-- **Prestate constant with the comparison forms.** -/
def cPre4 (CH Cin : ℝ) : ℝ :=
  cPre3 a b CH Cin + 8 * ((stage0CbroadLo (bandDelta (bandU a b) (bandV a b)) / 2)⁻¹ + (CrB / (1 / 2)) ^ 2) +
    4 * stage0Csharp (bandDelta (bandU a b) (bandV a b)) + 1

lemma cPre_terms_nn (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    0 < (stage0CbroadLo (bandDelta (bandU a b) (bandV a b)) / 2)⁻¹ ∧
      0 < stage0Csharp (bandDelta (bandU a b) (bandV a b)) := by
  let P := mkMultiscaleScaleParams ha hab hb (7 / 8) (by norm_num) (by norm_num) 1 le_rfl
    (stage0SigmaThresh a b / 2) (half_pos (stage0SigmaThresh_pos ha hab hb))
    (half_lt_self (stage0SigmaThresh_pos ha hab hb))
  have h : 0 < bandDelta (bandU a b) (bandV a b) := bandDelta_pos P.hu_gt P.hv_lt
  exact ⟨inv_pos.2 (half_pos (stage0CbroadLo_pos h)), stage0Csharp_pos h⟩

lemma cPre3_le_cPre4 (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (CH Cin : ℝ) :
    cPre3 a b CH Cin ≤ cPre4 a b CH Cin := by
  have h := cPre_terms_nn ha hab hb
  have h2 := sq_nonneg (CrB / (1 / 2))
  unfold cPre4; linarith [h.1, h.2]

/-- **`FormConst` for the band**, for every `q` and `σ`. -/
theorem formConst_band (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin C : ℝ} (h1 : 0 ≤ CH)
    (h2 : 0 ≤ Cin) (hC : cPre4 a b CH Cin ≤ C) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ)
    (hNc : 1 ≤ Nc) (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)) :
    OrdinaryTile.GapAPre.FormConst (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) C := by
  have h := cPre_terms_nn ha hab hb
  have h3 := sq_nonneg (CrB / (1 / 2))
  have h4 : 11 ≤ cPre3 a b CH Cin := by
    have h5 := cE3_nn h1 h2
    have h6 := CrB_nn
    have h7 : 0 < min (crB a b) 12 := lt_min (crB_pos ha hab hb) (by norm_num)
    have h8 : 0 ≤ 24 / (3 / 4 * min (crB a b) 12) := by positivity
    unfold cPre3; linarith
  unfold cPre4 at hC
  refine ⟨?_, ?_, by linarith [h.1, h.2], ?_⟩
  · change 4 * (2 * ((stage0CbroadLo (bandDelta (bandU a b) (bandV a b)) / 2)⁻¹ + (CrB / (1 / 2)) ^ 2)) + 1 ≤ C
    linarith [h.1, h.2]
  · change 2 * ((stage0CbroadLo (bandDelta (bandU a b) (bandV a b)) / 2)⁻¹ + (CrB / (1 / 2)) ^ 2) + 1 ≤ C
    linarith [h.1, h.2]
  · change 2 * (2 * stage0Csharp (bandDelta (bandU a b) (bandV a b))) ≤ C
    linarith [h.1, h.2]

lemma stage0Csp_nn : 0 ≤ stage0Csp := by
  unfold stage0Csp stage0Cdec; norm_num

/-- **`CpreIn` for the band**, for every `q` and `σ`: all lower bounds on `C_pre` which the trial theorems
ask for. The constant of the form errors does not enter. -/
theorem cpreIn_band (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin C : ℝ} (h1 : 1 ≤ CH)
    (h2 : 2 * stage0Csp ≤ Cin) (hC : cPre4 a b CH Cin ≤ C) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    (Nc : ℕ) (hNc : 1 ≤ Nc) (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)) :
    OrdinaryTile.GapAPre.CpreIn (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) C := by
  have h0 := stage0Csp_nn
  have h3 : cPre3 a b CH Cin ≤ C := (cPre3_le_cPre4 ha hab hb CH Cin).trans hC
  have h5 := cE3_nn (zero_le_one.trans h1) ((by linarith : 0 ≤ 2 * stage0Csp).trans h2)
  have h6 := CrB_nn
  have h7 : 0 < min (crB a b) 12 := lt_min (crB_pos ha hab hb) (by norm_num)
  have h8 : 0 ≤ 24 / (3 / 4 * min (crB a b) 12) := by positivity
  unfold cPre3 at h3
  refine ⟨by linarith, ?_, ?_, ?_, ?_, formConst_band ha hab hb (zero_le_one.trans h1)
    ((by linarith : 0 ≤ 2 * stage0Csp).trans h2) hC q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt⟩
  · change 2 * (2 : ℝ) + 4 ≤ C
    linarith
  · change 2 * ((1 : ℝ) + 1) + 2 * (2 * stage0Csp + 2) + 3 + (CrB + CrB / (1 / 2)) ≤ C
    unfold cE3 at h3 h5
    linarith
  · change 24 / (3 / 4 * min (crB a b) 12) ≤ C
    linarith
  · change 2 * (2 : ℝ) ≤ C
    linarith

/-- **`PreConst` for the band** with a larger prestate constant. -/
theorem preConst_band_of_le (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin Ap C : ℝ} (h1 : 0 ≤ CH)
    (h2 : 0 ≤ Cin) (hAp : 0 ≤ Ap) (hC : cPre4 a b CH Cin ≤ C) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    (Nc : ℕ) (hNc : 1 ≤ Nc) (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (t : Clk) :
    OrdinaryTile.GapAPre.PreConst (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (rowK (parB ha hab hb hAp) t) t 5 (cE3 CH Cin) (parB ha hab hb hAp).c₀ 4 C := by
  have h := preConst_band ha hab hb h1 h2 hAp q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt t
  have hle := (cPre3_le_cPre4 ha hab hb CH Cin).trans hC
  exact { h with one := h.one.trans hle, aux := h.aux.trans hle, rows := h.rows.trans hle,
                 tail₁ := h.tail₁.trans hle, tail₂ := h.tail₂.trans hle, metric := h.metric.trans hle }

/-! ## 3. The constants with the concrete stored data -/

/-- **The concrete stored data**: damping `q · c_r`, depth constant `D` of both resets. -/
abbrev stdT (k : Consts3 ha hab hb) (D : ℝ) (z : Hz k) : StoredData z.I := stdStored z.I (k.q * crB a b) D D

/-- **Constants for which the numerical rows are theorems.** Every field is a number or is proved in
`exists_consts4`. -/
structure Consts4 (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
  k : Consts3 ha hab hb
  /-- Prestate constant of the trials. -/
  C_pre : ℝ
  hC_pre : cPre4 a b k.CH k.Cin ≤ C_pre
  /-- All lower bounds of the trial theorems on `C_pre`. -/
  cpre : ∀ z : Hz k, OrdinaryTile.GapAPre.CpreIn z.P C_pre
  /-- Constant of the energy records along the trials. -/
  C_L : ℝ
  /-- Depth of the stored resets; `κr`, `tr`: constants of their precision. -/
  D : ℝ
  κr : ℝ
  tr : ℝ
  hD : 0 < D
  prec : ∀ z : Hz k, ResetPrecisionC z.P (k.q * crB a b) κr D tr
  clk : ∀ (z : Hz k) s, coreEx (k.Cθ + 8) tr κr (z.H.clock s)
  loc : ∀ z : Hz k, LocalRow z (stdT k D z)
  second : ∀ z : Hz k, SecondNearRow z (stdT k D z)
  dagClock : ∀ z : Hz k, z.H.clock 0 ≤ dagT Freedman.BPar
  dag : ∀ z : Hz k, ∃ G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS,
    G.dagCuts = dagCutsOf (RL3 z (stdT k D z))
  /-- The numerical bound of the first trials. -/
  trial1 : ∀ (z : Hz k) (bad : z.Om → Finset ℝ),
    FirstTrials (RL3 z (stdT k D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) bad C_pre →
      TrialRow z (stdT k D z) bad
  /-- `TrialIn` at the first trials from the energy records at their good prefixes. -/
  first : ∀ z : Hz k,
    FirstRecords (RL3 z (stdT k D z)) (stdRad z.H k.Kr ·.val) (Buf3 z (stdT k D z)) C_pre C_L →
      FirstStep (RL3 z (stdT k D z)) (stdRad z.H k.Kr ·.val) (Buf3 z (stdT k D z)) C_pre
  /-- `TrialIn` at the retries from the energy records at their good prefixes. -/
  retry : ∀ z : Hz k,
    RetryRecordsRow (RL3 z (stdT k D z)) (stdRad z.H k.Kr ·.val) (Buf3 z (stdT k D z)) C_pre C_L →
      OrdinaryTile.GapAPass.RetryTrialInputs (RL3 z (stdT k D z)) k.Kr (Buf3 z (stdT k D z)) C_pre
  /-- Soundness and the retry bound of the whole sweep. -/
  rows : ∀ z : Hz k,
    OrdinaryTile.GapAPass.RetryTrialInputs (RL3 z (stdT k D z)) k.Kr (Buf3 z (stdT k D z)) C_pre →
      SoundRow z (stdT k D z) ∧ RetryRow z (stdT k D z)
  /-- The exports at the sweep end from the energy records of the finished sweep. -/
  join : ∀ z : Hz k, SoundRow z (stdT k D z) → RetryRow z (stdT k D z) →
    EnergyRow z (stdT k D z) k.C_e → JoinRow z (stdT k D z)

/-- Constants of the sweep contract from the constant `C` of the cut counts. -/
def ksOf (C : ℝ) (hC : 0 ≤ C) : GapA.SweepConsts where
  C_ord_cut := C
  C_heat_cut := C
  c_fail := 3 / 8
  γ_fail := min HeatDynamics.heatFailExp (Freedman.kPar / 10)
  C_chi := 6 * ((Freedman.BPar : ℝ) + 1)
  C_u := 6 * ((Freedman.BPar : ℝ) + 1)
  C_g := 0
  hCord_nn := hC
  hCheat_nn := hC
  hc_pos := by norm_num
  hγ_pos := lt_min HeatDynamics.heatFailExp_pos
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
  hCchi_ge1 := by have := Nat.cast_nonneg (α := ℝ) Freedman.BPar; linarith
  hCu_ge1 := by have := Nat.cast_nonneg (α := ℝ) Freedman.BPar; linarith
  hCg_nn := le_rfl

lemma coreEx_mono {C C' t₀ κ t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (hC : C ≤ C') (h : coreEx C' t₀ κ t) :
    coreEx C t₀ κ t := by
  refine ⟨h.1, le_trans ?_ h.2⟩
  have hl : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hp := Real.rpow_nonneg h0.le exp3
  gcongr

set_option maxHeartbeats 800000 in
/-- **The constants of `Consts4` exist**, for all large `q`, any constants of the inputs, and any further
smallness conditions `ℓ` on `λ`, `Ex` on the clock, `τ` on `σ`. -/
theorem exists_consts4 (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin C_pre : ℝ} (hCH1 : 1 ≤ CH)
    (hCsp : 2 * stage0Csp ≤ Cin) (hC_pre : cPre4 a b CH Cin ≤ C_pre) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ (q : ℝ) (_ : 3 / 4 < q) (_ : q < 1), q₀ ≤ q →
      ∀ (C_e C_L κ : ℝ), 0 < C_e → 0 < C_L → 0 < κ →
        ∀ (Cx : ℝ → ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (τ : ℝ),
          (∀ x y z w, 0 < ℓ x y z w) → (∀ x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex x y z w t) → 0 < τ →
          ∃ c : Consts4 ha hab hb, c.k.CH = CH ∧ c.k.Cin = Cin ∧ c.C_pre = C_pre ∧ c.k.q = q ∧
            c.k.C_e = C_e ∧ c.C_L = C_L ∧ c.k.R₀ = CrB + 1 ∧ c.k.R = CrB + 2 ∧ c.k.η = etaB a b ∧ c.k.κ = κ ∧
            Cx c.k.C₀ c.k.Kr c.k.C_D ≤ c.k.Cθ ∧
            (∀ (z : Hz c.k), z.H.lam ≤ ℓ c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
              ∀ s, Ex c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) := by
  have hCH : 0 ≤ CH := zero_le_one.trans hCH1
  have hCin : 0 ≤ Cin := (by linarith [stage0Csp_nn] : 0 ≤ 2 * stage0Csp).trans hCsp
  obtain ⟨q₁, a1, a2, h⟩ := exists_consts3 ha hab hb hCH hCin
  obtain ⟨q₂, b1, b2, hG⟩ := GapA.mkMultiscale_gronwall ha hab hb 4096 (by norm_num) C_pre
    (schedC Freedman.BPar)
  refine ⟨max q₁ q₂, lt_max_of_lt_left a1, max_lt a2 b2, fun q hq_lo hq_lt1 hq => ?_⟩
  intro C_e C_L κ n1 n2 n6 Cx ℓ Ex τ hℓ hEx hτ
  have hq0 : 0 < q := by linarith
  have hcr := crB_pos ha hab hb
  have hc0 : 0 < q * crB a b := mul_pos hq0 hcr
  have hN : 1 ≤ 4096 := by norm_num
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 4096 hN with hP₀
  obtain ⟨κr, D, tr, k1, k2, k3, -, hprec⟩ := GapCCore.exists_resetPrecisionC P₀ hc0
  obtain ⟨C, td, d1, d2, d3, hdag⟩ := stdDagData Freedman.BPar hc0 k2 k2
    (Cin := max 12 (max (24 + 2 * CrB) 8)) (a := 5005) (le_max_of_le_left (by norm_num)) (by norm_num)
  obtain ⟨te, e1, hreach⟩ := stdStored_reach_half (c_r := q * crB a b) k2 k2
  have hpre1 : 1 ≤ C_pre :=
    (cPre3_ge_one ha hab hb hCH hCin).trans ((cPre3_le_cPre4 ha hab hb CH Cin).trans hC_pre)
  obtain ⟨σt, s1, htr⟩ := OrdinaryTile.GapAPass.sched_trial_bounds P₀ Freedman.BPar
    (by unfold Freedman.BPar; norm_num) C_pre (aPass3 Cin) hpre1 (aPass3_ge_one hCin)
    (hG q hq_lo hq_lt1 ((le_max_right _ _).trans hq) _ _ _)
  obtain ⟨ts, ls, s2, -, s3, hrw⟩ := OrdinaryTile.GapAPass.exists_retryInputs P₀ Freedman.BPar (by unfold Freedman.BPar; norm_num) C_pre
    (aPass3 Cin) hpre1 (aPass3_ge_one hCin) (hG q hq_lo hq_lt1 ((le_max_right _ _).trans hq) _ _ _)
  obtain ⟨ℓj, tj, j1, j2, hjoin⟩ := exists_joinRow (ha := ha) (hab := hab) (hb := hb) q hq_lo hq_lt1 hCin hCsp n1
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by linarith [stage0Csp_nn]
  obtain ⟨ℓi, ti, i1, i2, hin⟩ := GapTrans.exists_trialInputs P₀ Freedman.BPar (aPass3 Cin)
    (aPass3_ge_one hCin) hsp0
  obtain ⟨ℓr, tr', o1, o2, hrec⟩ := OrdinaryTile.GapAPre.exists_trialSteps_band ha hab hb q hq_lo hq_lt1
    4096 hN hCin hCsp n2
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  obtain ⟨k, rfl, rfl, rfl, w1, w2, rfl, r1, r2, r3, rfl, w3, w4, w5, w6⟩ :=
    h q hq_lo hq_lt1 ((le_max_left _ _).trans hq) Freedman.BPar (1 / 5) C_e (CrB + 1) (CrB + 2) (etaB a b) κ (ksOf C d1.le)
      le_rfl le_rfl n1.le (by linarith [CrB_nn]) (by linarith) (etaB_pos ha hab hb) (etaB_le a b) n6 (by change (3 / 8 : ℝ) ≤ 1; norm_num) (min_le_left _ _) le_rfl le_rfl Cx (fun x y z w => min (ℓ x y z w) (min (min ℓj ls) (min ℓi ℓr)))
      (fun x y z w t => (Ex x y z w t ∧ t ≤ tj ∧ t ≤ ti ∧ t ≤ tr') ∧ (0 < w → coreEx (w + 8) tr κr t) ∧ (t ≤ td ∧ t ≤ ts) ∧ t ≤ te) (fun x y z w => lt_min (hℓ x y z w) (lt_min (lt_min j1 s3) (lt_min i1 o1)))
      fun x y z w => ((hEx x y z w).and ((small j2).and ((small i2).and (small o2)))).and (((by
        by_cases hw : 0 < w
        · filter_upwards [coreEx_eventually (by linarith : 0 ≤ w + 8) k3 k1] with t ht _ using ht
        · exact Filter.Eventually.of_forall fun t h => absurd h hw) :
          ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 < w → coreEx (w + 8) tr κr t)).and (((small d2).and (small s2)).and (small e1)))
  have hτ' : 0 < min τ σt := lt_min hτ s1
  have hz : ∀ (z : Hz (k.shrink hτ')) s, Ex k.C₀ k.Kr k.C_D k.Cθ (z.H.clock s) ∧
      coreEx (k.Cθ + 8) tr κr (z.H.clock s) ∧ (z.H.clock s ≤ td ∧ z.H.clock s ≤ ts) ∧ z.H.clock s ≤ te := fun z s => by
    have h1 := (z.facts.extra s).1
    change k.Ex _ at h1
    rw [w6] at h1
    exact ⟨h1.1.1, h1.2.1 k.hCθ, h1.2.2⟩
  have hl : ∀ z : Hz (k.shrink hτ'), z.H.lam ≤ min (ℓ k.C₀ k.Kr k.C_D k.Cθ) (min (min ℓj ls) (min ℓi ℓr)) := fun z => by
    have h1 := z.facts.lam_le
    change z.H.lam ≤ k.ℓ at h1
    rwa [w5] at h1
  have hz2 : ∀ (z : Hz (k.shrink hτ')) s, z.H.clock s ≤ tj ∧ z.H.clock s ≤ ti ∧ z.H.clock s ≤ tr' := fun z s => by
    have h1 := (z.facts.extra s).1
    change k.Ex _ at h1
    rw [w6] at h1
    exact h1.1.2
  have hσ : ∀ z : Hz (k.shrink hτ'), z.σ ≤ min τ σt := fun z =>
    z.hσ_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcrP : ∀ z : Hz (k.shrink hτ'), k.q * crB a b ≤ z.P.c_r := fun z => by
    change k.q * crB a b ≤ crB a b
    nlinarith
  have hlocal : ∀ z : Hz (k.shrink hτ'), LocalRow z (stdT (k.shrink hτ') D z) := fun z => by
    have h1 := hreach z.P z.H z.I (hz z 0).2.2.2
    have h2 : ∀ s : Fin z.H.m, 1 / 2 * (z.H.clock (s.val + 1)) ^ (-10 : ℝ) ≤ z.H.clock (s.val + 1) ^ (-10 : ℝ) :=
      fun s => by linarith [Real.rpow_nonneg (z.H.clock_pos (s.val + 1)).le (-10 : ℝ)]
    exact ⟨stdStored_ok _ _ _ _, fun s x y hy => (h1.1 s x y hy).trans (h2 s),
      fun s x y hy => (h1.2 s x y hy).trans (h2 s)⟩
  have hcp : ∀ z : Hz (k.shrink hτ'), OrdinaryTile.GapAPre.CpreIn z.P C_pre := fun z =>
    cpreIn_band ha hab hb hCH1 hCsp hC_pre _ _ _ _ _ _ _ _ _
  have hl' : ∀ z : Hz (k.shrink hτ'), z.H.lam ≤ ℓi ∧ z.H.lam ≤ ℓr := fun z =>
    ⟨(hl z).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (hl z).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hst := fun z : Hz (k.shrink hτ') => hrec _ z.σ z.hσ0 z.hσ_lt z.H z.Ic _ _ _ _ _ C_pre z.facts
    (hl' z).2 (fun s => (hz2 z s).2.2) (hcp z) (PrivIx z.I) (PrivV z.I) (privSpace z.I) z.I (privSite z.I)
    (privFam z.I) (RL3 z (stdT (k.shrink hτ') D z)) (stdRad z.H k.Kr ·.val)
    (recAnd (RL3 z (stdT (k.shrink hτ') D z)) (Pin3 z (stdT (k.shrink hτ') D z))) rfl
  have hti : ∀ z : Hz (k.shrink hτ'), TrialInputs (RL3 z (stdT (k.shrink hτ') D z)) k.Kr (k.q * crB a b)
      (Buf3 z (stdT (k.shrink hτ') D z)) := fun z => by
    have hSF := ((k.shrink hτ').num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
    have e1 : (k.shrink hτ').R₀ = CrB + 1 := r1
    have e3 : (k.shrink hτ').η = etaB a b := r3
    rw [e1, e3] at hSF
    exact hin z.P z.H rfl rfl rfl rfl rfl (aPass3_row k.hCin).1
      (OrdinaryTile.GapAPre.aPass3_pair hCsp k.hCin) (hl' z).1 (hz2 z 0).2.1 z.Ic _ _ _ _ _ _ (privFam z.I)
      (recAnd (RL3 z (stdT (k.shrink hτ') D z)) (Pin3 z (stdT (k.shrink hτ') D z))) _ (etaB a b) rfl hSF.coord
      hSF.room (fun s j aux => hSF.tileSmall (z.I.cfg s j aux) le_rfl)
      (etaB_margin ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) exp3_pos z.σ z.hσ0
        (z.hσ_lt.trans_le (min_le_right _ _))) z.facts.small.sweep z.facts.install z.facts.sweepClock
      (RL3 z (stdT (k.shrink hτ') D z)) k.Kr (k.q * crB a b) hc0 le_rfl
  refine ⟨{ k := k.shrink hτ', C_pre := C_pre, hC_pre := hC_pre, cpre := fun z => hcp z, C_L := C_L, D := D, κr := κr, tr := tr, hD := k2,
            prec := fun z => hprec, clk := fun z s => (hz z s).2.1, loc := hlocal
            second := fun z => ?_, dagClock := fun z => (hz z 0).2.2.1.1.trans d3, dag := fun z => ?_
            trial1 := fun z bad hf => ?_, first := fun z => (hst z).1, retry := fun z => (hst z).2, rows := fun z hr => ?_
            join := fun z hs hr he => ?_ },
    rfl, rfl, rfl, rfl, rfl, rfl, r1, r2, r3, rfl, w4, fun z => ⟨?_, (hσ z).trans (min_le_left _ _), fun s => (hz z s).1⟩⟩
  · exact GapCCore.secondNear_runC hc0 (hcrP z) k.hCθ.le (k.core z.σ z.hσ0
      (z.hσ_lt.trans_le (min_le_min_right _ (min_le_right _ _)))) z.coreNum
      (le_trans (by norm_num) k.h5 : (0 : ℝ) ≤ k.C₅) (schedRunLocOK _ _ _ _ (hlocal z).ok z.S0) k.B0
      (fun _ => rfl) (fun _ => rfl) hprec
      fun s => coreEx_mono (z.H.clock_pos s) (z.H.clock_le_one s) (by linarith) (hz z s).2.1
  · have h6 := z.P.hσ6
    have g1 : HeatExec.heatEntryCin z.P ≤ max 12 (max (24 + 2 * CrB) 8) :=
      max_le_max le_rfl (max_le_max le_rfl (by linarith))
    have g2 : (z.S0.initCuts.card : ℝ) ≤ z.H.clock 0 ^ (-5005 : ℝ) :=
      mkMultiscaleStartData_initCuts_card_le _ _ _ _ _ _ _ _ _ _ _ _ _
    have g3 : C ≤ k.KS.C_ord_cut := by rw [w3]; exact le_rfl
    have g4 : C ≤ k.KS.C_heat_cut := by rw [w3]; exact le_rfl
    obtain ⟨G, hG1, -⟩ := hdag z.P z.H (PrivIx z.I) (PrivV z.I) (privSpace z.I) (privSite z.I) z.I
      (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ z.S0 k.KS rfl g1 (hz z 0).2.2.1.1 g2 g3 g4
    exact ⟨G, hG1⟩
  · refine (htr z.P rfl ((hσ z).trans (min_le_right _ _)) (privFam z.I) rfl).1 k.KS k.B0 k.C₅ _ z.S0 _ _ _
      bad ?_ ?_ hf
    · rw [w3]; change (3 / 8 : ℝ) ≤ k.q / 2; linarith
    · rw [w3]; exact min_le_right _ _
  · refine soundRow_std z (hti z) (hrw z.P rfl _ _ _ rfl ((hz z 0).2.2.1.2) ?_ hr)
    change z.H.lam ≤ ls
    exact (hl z).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  · refine hjoin (k.shrink hτ') rfl rfl rfl r1 r3 ?_ ?_ z _ (hlocal z).ok hs hr _ le_rfl he
    · change k.ℓ ≤ ℓj
      rw [w5]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · intro t ht
      change k.Ex t at ht
      rw [w6] at ht
      exact ht.1.2.1
  · exact (hl z).trans (min_le_left _ _)

/-! ## 4. The target theorem -/

/-- The replay row from the replay data of the stored run. -/
theorem dagRow_of (c : Consts4 ha hab hb) (z : Hz c.k)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (hG : G.dagCuts = dagCutsOf (RL3 z (stdT c.k c.D z))) :
    DagRow z (stdT c.k c.D z) G.dagCuts G.dagBound where
  pos := G.hdagBound_pos
  ord := G.hdagBound_ord
  heat := G.hdagBound_heat
  step := G.hdag_step
  mid := fun ω s x => by rw [hG]; exact midCuts_sub_dag s x
  tile := fun ω s y => by rw [hG]; exact runTileCuts_sub_dag _ _ _ _ (c.loc z).ok z.S0 (c.dagClock z) ω s y

/-- The first stored reset of the concrete data. -/
theorem firstNear_std (c : Consts4 ha hab hb) (z : Hz c.k) : FirstNearRow z (stdT c.k c.D z) := by
  have hq0 : 0 < c.k.q := by linarith [c.k.hq_lo]
  have hcr := crB_pos ha hab hb
  refine ⟨c.k.q * crB a b, c.κr, c.D, c.tr, mul_pos hq0 hcr, ?_, c.prec z, fun _ => rfl, c.clk z⟩
  change c.k.q * crB a b ≤ crB a b
  nlinarith [c.k.hq_lt1]

/-- `TrialIn` at the first trials of the exact run, off the final cuts of the first pass. -/
theorem first_std (c : Consts4 ha hab hb) (z : Hz c.k)
    (h1 : SoundRow z (stdT c.k c.D z)) (h2 : RetryRow z (stdT c.k c.D z)) (h4 : JoinRow z (stdT c.k c.D z))
    {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G : DagRow z (stdT c.k c.D z) N n)
    (hf : FirstStep (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val) (Buf3 z (stdT c.k c.D z)) c.C_pre) :
    FirstTrials (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0)
      (bad3 (c.loc z) h1 h2 (firstNear_std c z) h4 (c.second z) G) c.C_pre :=
  firstTrials_storedRun (schedRunLocOK _ _ _ _ (c.loc z).ok z.S0)
    (stageMap3 (c.loc z) h1 h2 (firstNear_std c z) h4) c.k.C₁_pos
    z.facts.sharp (fun _ hc _ _ _ h => pin_noclear hc h) (fun _ _ => 1) (dag0 G) exp3_le c.k.hCθ.le
    (c.k.core z.σ z.hσ0 z.hσ_lt) z.coreNum (le_trans (by norm_num) c.k.h5 : (0 : ℝ) ≤ c.k.C₅) c.k.B0
    (c.second z) (core3 (c.loc z) h1 h2 (firstNear_std c z) h4 (c.second z) (dag0 G)).commit_buf z.S0
    (core3 (c.loc z) h1 h2 (firstNear_std c z) h4 (c.second z) (dag0 G)).hbuf0
    (ht3 (c.loc z) h1 h2 (firstNear_std c z) h4 (c.second z) (dag0 G) G.mid) (fun _ => rfl) (soundBefore_rows h1 h2) hf

/-- **The target theorem from the energy records** of the concrete stored run, for constants `c` which exist
by `exists_consts4`. `hFirst`, `hRetry`: the energy records of the first trial and of the retry at one
position of one sweep, at the good prefixes, where soundness before the position and the prestate condition
at the earlier good prefixes may be used. `hEnergy`: the energy records of the finished sweep, where
soundness may be used. All families are equal to the exact run off their cuts. -/
theorem anderson3d_pure_AC_target (c : Consts4 ha hab hb)
    (hFirst : ∀ z : Hz c.k, FirstRecords (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val)
      (Buf3 z (stdT c.k c.D z)) c.C_pre c.C_L)
    (hRetry : ∀ z : Hz c.k, RetryRecordsRow (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val)
      (Buf3 z (stdT c.k c.D z)) c.C_pre c.C_L)
    (hEnergy : ∀ z : Hz c.k, SoundRow z (stdT c.k c.D z) → RetryRow z (stdT c.k c.D z) →
      EnergyRow z (stdT c.k c.D z) c.k.C_e) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) := by
  have HR := fun z => c.rows z (c.retry z (hRetry z))
  have hJ := fun z => c.join z (HR z).1 (HR z).2 (hEnergy z (HR z).1 (HR z).2)
  choose G hG using c.dag
  have hD := fun z => dagRow_of c z (G z) (hG z)
  refine anderson3d_pure_AC_skeleton c.k (fun z => stdT c.k c.D z) (fun z => (G z).dagCuts)
    (fun z => (G z).dagBound)
    (fun z => bad3 (c.loc z) (HR z).1 (HR z).2 (firstNear_std c z) (hJ z) (c.second z) (hD z))
    c.loc (fun z => (HR z).1) (fun z => (HR z).2) (firstNear_std c) hJ c.second hD fun z => ?_
  exact c.trial1 z _ (first_std c z (HR z).1 (HR z).2 (hJ z) (hD z) (c.first z (hFirst z)))

/-- **The three open records** for the constants `c`, on every horizon. -/
def RecordsAt (c : Consts4 ha hab hb) : Prop :=
  (∀ z : Hz c.k, FirstRecords (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val)
    (Buf3 z (stdT c.k c.D z)) c.C_pre c.C_L) ∧
  (∀ z : Hz c.k, RetryRecordsRow (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val)
    (Buf3 z (stdT c.k c.D z)) c.C_pre c.C_L) ∧
  ∀ z : Hz c.k, SoundRow z (stdT c.k c.D z) → RetryRow z (stdT c.k c.D z) →
    EnergyRow z (stdT c.k c.D z) c.k.C_e

/-- **The target theorem from the records, with the order of the constants.** The proof of the records may
choose: `q` above any `q₀ < 1`; then `C_e`, `C_L`, `κ`; then a lower bound `Cx` for `Cθ` and smallness
conditions `ℓ` on `λ`, `Ex` on the clocks (these may depend on `C₀, Kr, C_D, Cθ`) and `τ` on `σ`. It must
then give the records for all constants with these values. Such constants exist by `exists_consts4`. -/
theorem anderson3d_pure_AC_of_records (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin C_pre : ℝ}
    (hCH1 : 1 ≤ CH) (hCsp : 2 * stage0Csp ≤ Cin) (hC_pre : cPre4 a b CH Cin ≤ C_pre)
    (hrec : ∀ q₀ : ℝ, q₀ < 1 → ∃ q : ℝ, q₀ ≤ q ∧ 3 / 4 < q ∧ q < 1 ∧
      ∃ C_e C_L κ : ℝ, 0 < C_e ∧ 0 < C_L ∧ 0 < κ ∧
      ∃ (Cx : ℝ → ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (τ : ℝ),
        (∀ x y z w, 0 < ℓ x y z w) ∧ (∀ x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex x y z w t) ∧ 0 < τ ∧
        ∀ c : Consts4 ha hab hb, c.k.CH = CH → c.k.Cin = Cin → c.C_pre = C_pre → c.k.q = q →
          c.k.C_e = C_e → c.C_L = C_L → c.k.R₀ = CrB + 1 → c.k.R = CrB + 2 → c.k.η = etaB a b →
          c.k.κ = κ → Cx c.k.C₀ c.k.Kr c.k.C_D ≤ c.k.Cθ →
          (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
            ∀ s, Ex c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) → RecordsAt c) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) := by
  obtain ⟨q₀, -, h1, hex⟩ := exists_consts4 ha hab hb hCH1 hCsp hC_pre
  obtain ⟨q, g1, g2, g3, C_e, C_L, κ, p1, p2, p3, Cx, ℓ, Ex, τ, e1, e2, e3, hR⟩ := hrec q₀ h1
  obtain ⟨c, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    hex q g2 g3 g1 C_e C_L κ p1 p2 p3 Cx ℓ Ex τ e1 e2 e3
  obtain ⟨r1, r2, r3⟩ := hR c c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  exact anderson3d_pure_AC_target c r1 r2 r3

end

end Anderson3D.FullAssemblyRepaired3
