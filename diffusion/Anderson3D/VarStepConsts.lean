import Anderson3D.VarStepPrec
import Anderson3D.BdryRows
import Anderson3D.DensRows

/-!
# The constants and rows of the finished run at a given depth, for every large step

* `exists_consts4_ge` : `Consts4` at every `q ≥ q₀` and every depth `D ≥ D₀(q)`.
* `exists_all_rows` : at every `q ≥ q₀` and every depth `D ≥ D₀(q)` there are constants with ALL rows of the run at every
  horizon (`Dens.Rows` for the data `stdT c.k c.D z`, and `Bdry.RowsAt`), with further free conditions.

In the finished proof both existence theorems choose one `q` and one depth.
-/

namespace Anderson3D.VarStep

open scoped BigOperators
open MeasureTheory
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans Anderson3D.Operator
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.GapCCore (coreEx coreEx_eventually ResetPrecisionC)
open Anderson3D.OrdinaryTile.GapAPass (FirstTrials TrialIn)
open Anderson3D.OrdinaryTile.GapAPre (FirstRecords RetryRecordsRow)
open Anderson3D.OrdinaryTile.GapARetry (recStepC_pos exists_stageRecords)
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

set_option maxHeartbeats 800000 in
/-- **The constants of `Consts4` exist at every depth above a threshold**, which depends on `q` only.

Origin: `FullAssemblyRepaired3.exists_consts4` (`MasterRepair3Target.lean`), same proof. The one change: the
depth is given, and `exists_resetPrecisionC_ge` replaces `exists_resetPrecisionC`. -/
theorem exists_consts4_ge (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin C_pre : ℝ} (hCH1 : 1 ≤ CH)
    (hCsp : 2 * stage0Csp ≤ Cin) (hC_pre : cPre4 a b CH Cin ≤ C_pre) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ (q : ℝ) (_ : 3 / 4 < q) (_ : q < 1), q₀ ≤ q →
      ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (C_e C_L κ : ℝ), 0 < C_e → 0 < C_L → 0 < κ →
        ∀ (Cx : ℝ → ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (τ : ℝ),
          (∀ x y z w, 0 < ℓ x y z w) → (∀ x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex x y z w t) → 0 < τ →
          ∃ c : Consts4 ha hab hb, c.D = D ∧ c.k.CH = CH ∧ c.k.Cin = Cin ∧ c.C_pre = C_pre ∧ c.k.q = q ∧
            c.k.C_e = C_e ∧ c.C_L = C_L ∧ c.k.R₀ = CrB + 1 ∧ c.k.R = CrB + 2 ∧ c.k.η = etaB a b ∧ c.k.κ = κ ∧
            c.k.B0 = Freedman.BPar ∧ c.k.C₅ = 1 / 5 ∧
            Cx c.k.C₀ c.k.Kr c.k.C_D ≤ c.k.Cθ ∧
            (∀ (z : Hz c.k), z.H.lam ≤ ℓ c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
              ∀ s, Ex c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) := by
  have hCH : 0 ≤ CH := zero_le_one.trans hCH1
  have hCin : 0 ≤ Cin := (by linarith [stage0Csp_nn] : 0 ≤ 2 * stage0Csp).trans hCsp
  obtain ⟨q₁, a1, a2, h⟩ := exists_consts3 ha hab hb hCH hCin
  obtain ⟨q₂, b1, b2, hG⟩ := GapA.mkMultiscale_gronwall ha hab hb 4096 (by norm_num) C_pre
    (schedC Freedman.BPar)
  refine ⟨max q₁ q₂, lt_max_of_lt_left a1, max_lt a2 b2, fun q hq_lo hq_lt1 hq => ?_⟩
  have hq0 : 0 < q := by linarith
  have hcr := crB_pos ha hab hb
  have hc0 : 0 < q * crB a b := mul_pos hq0 hcr
  have hN : 1 ≤ 4096 := by norm_num
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 4096 hN with hP₀
  obtain ⟨D₀, hD₀, hprecD⟩ := exists_resetPrecisionC_ge P₀ hc0
  refine ⟨D₀, hD₀, fun D hD => ?_⟩
  have k2 : 0 < D := hD₀.trans_le hD
  obtain ⟨κr, tr, k1, k3, -, hprec⟩ := hprecD D hD
  intro C_e C_L κ n1 n2 n6 Cx ℓ Ex τ hℓ hEx hτ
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
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, r1, r2, r3, rfl, w1, w2, w4, fun z => ⟨?_, (hσ z).trans (min_le_left _ _), fun s => (hz z s).1⟩⟩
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

/-- **The constants that the rules read, apart from the step and the depth.** They have the same values for all steps:
`B0` caps the heat cascades, `C₅` is the constant of the clearing decision, `Cin` gives the acceptance level `aPass3 Cin`. -/
structure RunConst (c : Consts4 ha hab hb) : Prop where
  B0_eq : c.k.B0 = Freedman.BPar
  C₅_eq : c.k.C₅ = 1 / 5
  Cin_eq : c.k.Cin = 2 * stage0Csp

/-- **All rows of the run at one constant tuple.** `T` is the stored data `stdT c.k c.D z`. -/
structure AllRows (c : Consts4 ha hab hb) : Prop where
  rowsAt : ∀ z : Hz c.k, RowsAt c z
  rows : ∃ R : Rows c.k, ∀ z, R.T z = stdT c.k c.D z
  fixed : RunConst c

/-- **All rows at every large step and every large depth.** `ℓ` and `Ex` are free conditions on `λ` and on the clocks. They
may depend on the step, the depth, and the constants `C₀, Kr, C_D, Cθ`; `τ` is a free condition on `σ`.

Origin of the proof: `Bdry.exists_rows4` and `Dens.exists_rows`, with `exists_consts4_ge`. -/
theorem exists_all_rows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ ≤ q → q < 1 → ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (τ : ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → Prop), 0 < τ → (∀ x y z w, 0 < ℓ x y z w) →
        (∀ x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex x y z w t) →
        ∃ c : Consts4 ha hab hb, c.k.q = q ∧ c.D = D ∧ AllRows c ∧
          ∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
            ∀ s, Ex c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s) := by
  have hCsp : 2 * stage0Csp ≤ 2 * stage0Csp := le_rfl
  have h0 : (0 : ℝ) ≤ 2 * stage0Csp := mul_nonneg zero_le_two stage0Csp_nn
  obtain ⟨q₀, hq34, hq0, hex⟩ := exists_consts4_ge ha hab hb (CH := 1) (Cin := 2 * stage0Csp) le_rfl hCsp le_rfl
  refine ⟨q₀, hq34, hq0, fun q g1 hq_lt1 => ?_⟩
  have hq_lo : 3 / 4 < q := hq34.trans_le g1
  obtain ⟨D₀, hD₀, hexD⟩ := hex q hq_lo hq_lt1 g1
  refine ⟨D₀, hD₀, fun D hD τ ℓ Ex hτ hℓ hEx => ?_⟩
  obtain ⟨C_L, t₁, hCL, h1, h2⟩ : ∃ C_L t₁ : ℝ, 0 < C_L ∧ 0 < t₁ ∧
      OrdinaryTile.GapAPre.StageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar
        (aPass3 (2 * stage0Csp)) (cPre4 a b 1 (2 * stage0Csp)) C_L t₁ := by
    obtain ⟨t₁, h1, h2⟩ := exists_stageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) h0
      Freedman.BPar (zero_le_one.trans (aPass3_ge_one h0)) (cPre4 a b 1 (2 * stage0Csp))
    exact ⟨_, t₁, recStepC_pos _ (by norm_num), h1, h2⟩
  obtain ⟨ℓ₁, t₀, h3, h4, hrec⟩ := exists_records3 ha hab hb _ hq_lo hq_lt1 hCsp hCL h1 h2
  obtain ⟨C_e, h5, Cx, ℓ₂, Ex₂, h6, h7, hE⟩ := energyThm ha hab hb 1 _ hCsp _ hq_lo hq_lt1
  obtain ⟨tg, h8, hg⟩ := exists_sweepGreenRow (ha := ha) (hab := hab) (hb := hb) q hq_lo hq_lt1 h0 hCsp
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  obtain ⟨c, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, b0, b5, c11, c12⟩ :=
    hexD D hD C_e C_L 1 h5 hCL one_pos Cx
      (fun x y z w => min ℓ₁ (min (ℓ₂ x y z w) (ℓ x y z w)))
      (fun x y z w t => (t ≤ t₀ ∧ t ≤ tg) ∧ Ex₂ x y z w t ∧ Ex x y z w t) τ
      (fun x y z w => lt_min h3 (lt_min (h6 x y z w) (hℓ x y z w)))
      (fun x y z w => ((small h4).and (small h8)).and ((h7 x y z w).and (hEx x y z w))) hτ
  have hz := fun z : Hz c.k => hrec c.k c4 c2 z (stdT c.k c.D z)
    ((c12 z).1.trans (min_le_left _ _)) fun s => ((c12 z).2.2 s).1.1
  have hEn := hE c c1 c2 c3 c4 c5 c7 c8 c9 c11 fun z =>
    ⟨(c12 z).1.trans ((min_le_right _ _).trans (min_le_left _ _)), fun s => ((c12 z).2.2 s).2.1⟩
  have HR := fun z => c.rows z (c.retry z (by rw [c3, c6]; exact (hz z).2))
  have hF : ∀ z : Hz c.k, FirstRecords (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val)
      (Buf3 z (stdT c.k c.D z)) c.C_pre c.C_L := fun z => by rw [c3, c6]; exact (hz z).1
  have hJ := fun z => c.join z (HR z).1 (HR z).2 (hEn z (HR z).1 (HR z).2)
  refine ⟨c, c4, c0, ⟨fun z => ⟨(HR z).1, (HR z).2, hJ z,
    hg c.k c4 c2 c7 c9 z _ ((c12 z).2.2 0).1.2 (HR z).1 (HR z).2⟩, ?_, ⟨b0, b5, c2⟩⟩,
    fun z => ⟨(c12 z).1.trans ((min_le_right _ _).trans (min_le_right _ _)), (c12 z).2.1,
      fun s => ((c12 z).2.2 s).2.2⟩⟩
  choose G hG using c.dag
  have hD := fun z => dagRow_of c z (G z) (hG z)
  exact ⟨⟨fun z => stdT c.k c.D z, fun z => (G z).dagCuts, fun z => (G z).dagBound,
    fun z => bad3 (c.loc z) (HR z).1 (HR z).2 (firstNear_std c z) (hJ z) (c.second z) (hD z), c.loc,
    fun z => (HR z).1, fun z => (HR z).2, firstNear_std c, hJ, c.second, hD, fun z =>
      c.trial1 z _ (first_std c z (HR z).1 (HR z).2 (hJ z) (hD z) (c.first z (hF z)))⟩, fun _ => rfl⟩

end

end Anderson3D.VarStep
