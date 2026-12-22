import Anderson3D.GapALegalRowSkel
import Anderson3D.GapBIn32

/-!
# Part A, O3: `JoinRow` of the skeleton in full

* `energyRecords_mono`: energy records at a broad constant and an error are records at every smaller
  broad constant and every larger error.
* `exists_joinIn_stored`: `JoinIn` along the stored run at every energy off the new cuts, from the
  soundness of the decisions, the retry bound and the energy records of the finished sweep. That the
  energy is no pole of the terminal block follows from the pole cuts of the stored run.
* `EnergyRow`: the energy records of the finished sweep, with the fixed broad constant `P.C_broad`.
* `exists_joinRow`: `JoinRow` from `SoundRow`, `RetryRow` and `EnergyRow`, below one threshold for `λ`
  and one clock which depend on the band, `q`, `Cin` and `C_e` only.
* `exists_consts3_join`: constants of the skeleton for which this holds at every horizon.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3 Anderson3D.GapALegalForm
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open AndersonTools Filter Topology

noncomputable section

/-- **Monotonicity of the energy records** in the broad constant and in the error. -/
theorem energyRecords_mono {P : ScaleParams} {L : ℕ} [NeZero L] {st : GlobalStageState L} {n : ℕ}
    {Ms : ℕ → MassState L} {C C' m₀ e e' : ℝ} (h : EnergyRecords P st n Ms C m₀ e) (hC : C' ≤ C)
    (he : e ≤ e') : EnergyRecords P st n Ms C' m₀ e' := by
  obtain ⟨N, M_ov, bd, Qa, Ra, Fa, δ, ε_a, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨N, M_ov, bd, Qa, Ra, Fa, δ, ε_a, h1, h2, h3, h4, h5, le_trans ?_ (h6.trans he)⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **`JoinIn` along the stored run**, below one `λ` and one clock chosen before the horizon. -/
theorem exists_joinIn_stored (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) {C_e : ℝ} (hCe : 0 < C_e) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.ρ_shift = P₀.ρ_shift → P.w = P₀.w →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 →
      H.lam ≤ ℓ →
      ∀ (Ic : Incl P) (π : Par) (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
        (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ)
        (Qf : FamPred H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
        (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) (Rv η : ℝ),
        I.B = B₀ → H.clock 0 ≤ t₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        4 * η ≤ (1 - π.τ) / 2 * gapMin P → SweepSmall P H →
        InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) →
        RunLocOK RL P.u P.v →
        bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts →
        let D := storedExec RL (stdRad H K ·.val)
        let sc := sched F A_pass stageSign s
        let dd := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val)
        (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          SoundPrefixes sc ω (dd E) (st_in E)) →
        (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          ∀ j (hj : j < sc.order.length), (dd E sc.order[j]).accept = false →
            (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
              (trialFailM (sc.retryCfg sc.order[j])
                (rollbackM sc (prefixAccM sc ω (dd E) (st_in E) j) sc.order[j])
                (prefixAccM sc ω (dd E) (st_in E) j).mass
                (sc.signOf (rollbackM sc (prefixAccM sc ω (dd E) (st_in E) j)
                  sc.order[j])) sc.A_pass) < 1) →
        (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          EnergyRecords P (st_in E) (sweepN sc (dd E)) (sweepSeq sc ω (dd E) (st_in E)) P.C_broad
            ((P.c_r / P.C_A) ^ 2) (C_e * formClk (H.clock s))) →
        ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          JoinIn sc ω (D.dec ω s st_in E) (st_in E) (stdScales H (swCord I.B 4096) (swSep P.q))
            (P.C_r + P.C_r / P.c_A) ((BfSplice P H Ic π s).C_broad s) (C_e * formClk (H.clock s)) := by
  obtain ⟨t₁, a0, -, hr⟩ := exists_rows_stored P₀ B₀ A_pass hA hCsp₀
  obtain ⟨ℓ, t₂, b0, b1, hf⟩ := GapBIn.exists_forms_sched P₀ B₀ A_pass hA hCsp₀ hCe
  refine ⟨ℓ, min (min t₁ t₂) (min (schedTstar B₀) (swClock B₀ 4096)), b0,
    lt_min (lt_min a0 b1) (lt_min (schedTstar_pos B₀) (swClock_pos B₀ 4096)), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hlam hhalf hl Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F
    RL K Qf ω s st_in prevCuts Rv η hIB h0 hcs hrm hsm hη hsw hnum hD hin D sc dd hsound hretry hen E hE hn
  have hs : H.clock s ≤ _ := (GapC.clock_le_zero H s).trans h0
  have hs1 := hs.trans (min_le_left _ _)
  have ht : H.clock s ≤ schedTstar I.B := by
    rw [hIB]; exact hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsc : H.clock 0 ≤ swClock I.B 4096 := by
    rw [hIB]; exact h0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hn' := mem_execCuts_of_prev hn
  have hO := schedOK_stored (RL := RL) (K := K) ω s
  have hB := (hin.1.1 E hE hn').1
  have hS : SoundPrefixes sc ω (D.dec ω s st_in E) (st_in E) := hsound E hE hn
  have hrows := hr P H e1 e2 e3 e4 e5 e6 hAg hAw hlam hhalf Ic π PrivCoord PrivVal P_priv I pSite F RL K
    (recAnd RL Qf) ω s st_in prevCuts Rv η hIB (hs1.trans (min_le_left _ _)) hcs hrm hsm hη hsw hnum hsc
    hin hsound hretry E hE hn
  have hE' : EnergyRecords P (st_in E) (sweepN sc (D.dec ω s st_in E))
      (sweepSeq sc ω (D.dec ω s st_in E) (st_in E)) ((BfSplice P H Ic π s).C_broad s)
      ((P.c_r / P.C_A) ^ 2) (C_e * formClk (H.clock s)) :=
    energyRecords_mono (hen E hE hn) ((BfSplice P H Ic π s).hC_broad s) le_rfl
  have hforms := hf P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hl PrivCoord PrivVal P_priv I pSite F stageSign s
    ω (D.dec ω s st_in E) (st_in E) (Bf P H Ic π) Rv η I.B 4096 _ _ _ _ hIB
    (hs1.trans (min_le_right _ _)) hcs hrm hsm hB.buf (coordMargin_Bf Ic π s hη)
    (hin.1.2.clock_eq E hE hn')
    (sweepTruth_of_entry sc ω hsw hB.buf hO.rule hO.seed (hin.1.2.sign_cons E hE hn')
      (hin.2.aux E hE hn'))
    (committed_of_sound hO hS (hretry E hE hn)) hS
    (metricSweep_sound F A_pass stageSign s ω (D.dec ω s st_in E) (st_in E) hS hnum ht hsc hB.met)
    _ _ hE'
  refine joinIn_sched hS ht hsc hrows hforms ?_
  rw [hin.1.2.energy E hE hn']
  exact termPoles_storedExec hD hin.2.rest.1 hE hn

section Skel

open Set

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Row: energy records of the finished sweep** of the stored run, with the constant `Ce`. -/
abbrev EnergyRow {k : Consts3 ha hab hb} (z : Hz k) (T : StoredData z.I) (Ce : ℝ) : Prop :=
  ∀ ω (s : Fin z.H.m) st_in prevCuts, Buf3 z T s ω st_in prevCuts → ∀ E ∈ Ioo z.P.u z.P.v,
    E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) →
    let sc := sched (privFam z.I) (aPass3 k.Cin) stageSign s
    let d := sweepDec ((RL3 z T).sweep s) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω s.val) E
    EnergyRecords z.P (st_in E) (sweepN sc d) (sweepSeq sc ω d (st_in E)) z.P.C_broad
      ((z.P.c_r / z.P.C_A) ^ 2) (Ce * formClk (z.H.clock s))

/-- **`JoinRow` in full.** `ℓ₀` and `t₀` depend on the band, `q`, `Cin` and `C_e` only, so they can enter
the free conditions `ℓ` and `Ex` of `exists_consts3`. -/
theorem exists_joinRow (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) {Cin C_e : ℝ} (hCin : 0 ≤ Cin)
    (hsp : 2 * stage0Csp ≤ Cin) (hCe : 0 < C_e) :
    ∃ ℓ₀ t₀ : ℝ, 0 < ℓ₀ ∧ 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin → k.C_e = C_e →
      k.R₀ = CrB + 1 → k.η = etaB a b → k.ℓ ≤ ℓ₀ → (∀ t, k.Ex t → t ≤ t₀) →
      ∀ (z : Hz k) (T : StoredData z.I), StoredDataOK T → SoundRow z T → RetryRow z T →
        ∀ Ce ≤ C_e, EnergyRow z T Ce → JoinRow z T := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨ℓ₀, t₀, h0, h1, h⟩ := exists_joinIn_stored
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin) (aPass3_ge_one hCin)
    hsp0 hCe
  refine ⟨ℓ₀, t₀, h0, h1, ?_⟩
  intro k eq ei eC hR hη hℓ hEx z T hT hsound hretry Ce hCeC hen
  subst eq ei eC
  have hSF := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
  rw [hR, hη] at hSF
  have hF := z.facts
  have hw : (2 * z.P.C_sp + 1) / min z.P.c_A 1 ≤ aPass3 k.Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  intro ω s st_in prevCuts hB
  exact h z.P z.H rfl rfl rfl rfl rfl rfl rfl rfl g1 hw hSF.lam_one hSF.lam_half (hF.lam_le.trans hℓ) z.Ic
    k.π _ _ _ z.I _ (privFam z.I) (RL3 z T) k.Kr _ ω s st_in prevCuts k.R (etaB a b) rfl
    (hEx _ (hF.extra 0).1) hSF.coord hSF.room (fun j aux => hSF.tileSmall (z.I.cfg s j aux) le_rfl)
    (etaB_margin ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) exp3_pos z.σ z.hσ0
      (z.hσ_lt.trans_le (min_le_right _ _))) hF.small.sweep hF.install
    (schedRunLocOK (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ hT z.S0) hB
    (hsound ω s st_in prevCuts hB) (hretry ω s st_in prevCuts hB)
    fun E hE hn => energyRecords_mono (hen ω s st_in prevCuts hB E hE hn) le_rfl
      (mul_le_mul_of_nonneg_right hCeC (formClk_pos (z.H.clock_pos s)).le)

/-- **The conditions of `exists_joinRow` are compatible with the choice of the constants.** The form
constant `C_e` is chosen after the band and `q`, and before `Cθ` and `σ`; `Cx`, `ℓ`, `Ex` remain free for
further conditions. -/
theorem exists_consts3_join (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin : ℝ} (hCH : 0 ≤ CH)
    (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ (q : ℝ) (_ : 3 / 4 < q) (_ : q < 1), q₀ ≤ q →
      ∀ (B0 : ℕ) (C₅ C_e κ : ℝ) (KS : GapA.SweepConsts), Freedman.BPar ≤ B0 →
        1 / 5 ≤ C₅ → 0 < C_e → 0 < κ → KS.c_fail ≤ 1 → KS.γ_fail ≤ HeatDynamics.heatFailExp →
        6 * ((Freedman.BPar : ℝ) + 1) ≤ KS.C_chi → 6 * ((Freedman.BPar : ℝ) + 1) ≤ KS.C_u →
        ∀ (Cx : ℝ → ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → Prop),
          (∀ x y z w, 0 < ℓ x y z w) → (∀ x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex x y z w t) →
          ∃ k : Consts3 ha hab hb, k.CH = CH ∧ k.Cin = Cin ∧ k.q = q ∧ k.B0 = B0 ∧ k.C₅ = C₅ ∧
            k.C_e = C_e ∧ k.κ = κ ∧ k.KS = KS ∧ Cx k.C₀ k.Kr k.C_D ≤ k.Cθ ∧
            k.ℓ ≤ ℓ k.C₀ k.Kr k.C_D k.Cθ ∧ (∀ t, k.Ex t → Ex k.C₀ k.Kr k.C_D k.Cθ t) ∧
            ∀ (z : Hz k) (T : StoredData z.I), StoredDataOK T → SoundRow z T → RetryRow z T →
              ∀ Ce ≤ C_e, EnergyRow z T Ce → JoinRow z T := by
  have hCr := CrB_nn
  obtain ⟨q₀, h1, h2, h⟩ := exists_consts3 ha hab hb hCH hCin
  refine ⟨q₀, h1, h2, fun q hq_lo hq_lt1 hq => ?_⟩
  intro B0 C₅ C_e κ KS n1 n2 n3 n4 n5 n6 n7 n8 Cx ℓ Ex hℓ hEx
  obtain ⟨ℓ₀, t₀, l0, l1, hJ⟩ := exists_joinRow (ha := ha) (hab := hab) (hb := hb) q hq_lo hq_lt1 hCin
    hsp n3
  obtain ⟨k, k1, k2, k3, k4, k5, k6, k7, -, k9, k10, k11, k12, k13, k14⟩ := h q hq_lo hq_lt1 hq B0 C₅ C_e
    (CrB + 1) (CrB + 2) (etaB a b) κ KS n1 n2 n3.le (by linarith) (by linarith) (etaB_pos ha hab hb)
    (etaB_le a b) n4 n5 n6 n7 n8 Cx (fun x y z w => min (ℓ x y z w) ℓ₀)
    (fun x y z w t => Ex x y z w t ∧ t ≤ t₀) (fun x y z w => lt_min (hℓ x y z w) l0)
    (fun x y z w => (hEx x y z w).and (Filter.mem_of_superset (Ioc_mem_nhdsGT l1) fun _ h => h.2))
  refine ⟨k, k1, k2, k3, k4, k5, k6, k10, k11, k12, k13.le.trans (min_le_left _ _), fun t ht => ?_,
    hJ k k3 k2 k6 k7 k9 (k13.le.trans (min_le_right _ _)) fun t ht => ?_⟩
  · rw [k14] at ht; exact ht.1
  · rw [k14] at ht; exact ht.2

end Skel

end

end Anderson3D.GapALegal
