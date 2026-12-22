import Anderson3D.GapLocFirst
import Anderson3D.GapLocFirstStage
import Anderson3D.GapCCorePrecEnd

/-!
# Precision of the stored first reset, part 3: the stored run

* `stored_first` : off the new cuts, at an energy at which the state at the exact root is admissible
  (`RootAt`), the stored vector of the first reset is within `t^5000` of the root.
* `StoredPre` : `StoredIn` without the clause on the stored vector; `StoredPre.stageInS`.
* `stageMap_stored_start` : `StageMap` of the stored run from `StoredPre`.
* `start_of_coreEx` : the clock condition from `coreEx`.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapAReset2
open Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.GapA.Sched Anderson3D.GapCGlue Anderson3D.GapA.Exec Anderson3D.GapCCore
open Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. The clock condition -/

/-- **The clock condition of the first reset** follows from the one of the commit core with the larger
constant `Cθ + 8`. -/
theorem start_of_coreEx {Cθ t₁ κ : ℝ} (s : ℕ) (h : coreEx (Cθ + 8) t₁ κ (H.clock (s + 1))) :
    H.clock (s + 1) ≤ t₁ ∧ budget3 H exp3 Cθ s + 2 * H.clock s ^ (5000 : ℕ) ≤
      κ / Real.log (2 / H.clock (s + 1)) := by
  refine ⟨h.1, le_trans ?_ h.2⟩
  have ht := H.clock_pos (s + 1)
  have ht1 := H.clock_le_one (s + 1)
  have hℓ := log_two_div_ge ht ht1
  have h2 : H.clock s ≤ 2 * H.clock (s + 1) := by
    rw [H.clock_succ]; have := P.hq_lo; nlinarith [H.clock_pos s]
  have h3 : H.clock s ^ (5000 : ℕ) ≤ H.clock s :=
    pow_le_of_le_one (H.clock_pos s).le (H.clock_le_one s) (by norm_num)
  have h4 : H.clock (s + 1) ≤ H.clock (s + 1) ^ exp3 := by
    have := Real.rpow_le_rpow_of_exponent_ge ht ht1 (exp3_le_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    rwa [Real.rpow_one] at this
  have h5 : 0 ≤ H.clock (s + 1) ^ (5000 : ℕ) := pow_nonneg ht.le _
  unfold budget3
  set x := H.clock (s + 1) ^ exp3
  set ℓ := Real.log (2 / H.clock (s + 1))
  have h6 : x ≤ 2 * (x * ℓ) := by nlinarith
  calc _ ≤ Cθ * (x * ℓ) + 8 * (x * ℓ) := by linarith
    _ = (Cθ + 8) * (x * ℓ) := by ring
    _ ≤ _ := le_add_of_nonneg_right h5

/-! ## 2. One stage -/

section General

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- **Precision of the stored first reset along the stored run.** -/
theorem stored_first {RL : RunLoc sch} {rad : Fin H.m → ℝ} (hD : RunLocOK RL P.u P.v)
    (hS : SweepSmall P H) {κ Cr t₁ ε c' : ℝ} (hc0 : 0 < c') (hc' : c' ≤ P.c_r)
    (hP : ResetPrecisionC P c' κ Cr t₁) {s : Fin H.m}
    (hrs : RL.reset1 s = resetLoc H.L H.κ Cr c' (H.clock (s.val + 1)))
    (hent : HeatExec.HeatEntryClockOK P (H.clock (s.val + 1)))
    (hclk : H.clock (s.val + 1) ≤ t₁ ∧ ε + 2 * H.clock s ^ (5000 : ℕ) ≤
      κ / Real.log (2 / H.clock (s.val + 1)))
    {ω : FullOmega H.L H.m PrivCoord PrivVal} (hO : SchedOK (storedExec RL rad) ω s)
    {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} {Ic : Incl P} {π : Par} {C_ord c_o : ℝ}
    {Qf : FamPred H PrivCoord PrivVal}
    (hin : bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts) {E : ℝ}
    (hE : E ∈ Set.Ioo P.u P.v) (hn : E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ))
    (hC : TrialsCommitted (sch s) ω ((storedExec RL rad).dec ω s st_in E) (st_in E))
    {Sc : InstallScales} (hR : RootAt P H Ic π Sc s (fullOmegaTrueSign ω) ε
      (execSweepStateM (storedExec RL rad) ω s st_in E) (execZM (storedExec RL rad) ω s st_in E))
    (i : {i // i ∈ (execSweepStateM (storedExec RL rad) ω s st_in E).activeSet}) :
    ‖mid1Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E i.1 -
      (((execSweepStateM (storedExec RL rad) ω s st_in E).site i.1).rExact +
        execZM (storedExec RL rad) ω s st_in E i)‖ ≤ H.clock (s.val + 1) ^ (5000 : ℕ) := by
  have hF : FamRegular s.val ω st_in prevCuts := hin.1.2
  have hn' := mem_execCuts_of_prev hn
  have hb := (hin.1.1 E hE hn').1.buf
  have hB := entryBox_of_buffered hS hb
  have hT := sweepTruth_of_entry (sch s) ω hS hb hO.rule hO.seed (hF.sign_cons E hE hn')
    (hin.2.aux E hE hn')
  have hEin : (st_in E).E = E := hF.energy E hE hn'
  have hst : (st_in E).t = H.clock s := by rw [hb.legal.t_eq, hb.stage_eq]
  have hrQ : RecQ RL s.val ω st_in prevCuts := hin.2.rest.1
  have hc : E ∉ midCutsAll RL ω s := fun h =>
    hn (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  refine first_of_root hD hc0 hc' hrs hP hclk.1 hent hclk.2 hE hc (hasRec_sweepEnd hD s E (hrQ.1 E hE hn'))
    ((sweepEndM_E _ _ _ _).trans hEin) rfl (termBlock_storedExec hD hrQ hE hEin hn) _ _
    hR.buf.1.buf.legal (fun j => ?_) i
  have hj : ((execSweepStateM (storedExec RL rad) ω s st_in E).site j.1).kind ≠ .terminal :=
    (Finset.mem_filter.mp j.2).2
  have h1 := sweepEndM_err (hO.valid) hT hC hB (ε := H.clock s ^ (5000 : ℕ))
    (fun v hk => ((hb.legal.r_bounds v (mem_active_of_ne (by rw [hk]; exact fun h => by cases h))).2.2).trans
      (by linarith)) (fun v hk => by
        have := hb.legal.stored_prec v (mem_active_of_ne hk)
        rwa [hst] at this) j.1 hj
  have h2 := hR.small j
  refine le_trans ?_ (add_le_add h2 h1)
  rw [← sub_sub, add_comm ‖_‖]
  exact norm_sub_le _ _

end General

section Stored

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}

/-- **Inputs of one stage along the stored run**, off the new cuts: `StoredIn` without the precision
of the stored reset. -/
structure StoredPre (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
    (prevCuts : Finset ℝ) (Ic : Incl P) (π : Par) (Sc : InstallScales)
    (M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε : ℝ) : Prop where
  /-- Soundness of the decisions at the exact states. -/
  sound : ∀ E ∈ Set.Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    SoundPrefixes (sched F A_pass stageSign s) ω
      (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st_in E)
  /-- The retry of a rejected tile fails with probability below one. -/
  retry : ∀ E ∈ Set.Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    let sc := sched F A_pass stageSign s
    let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), (d sc.order[j]).accept = false →
      (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
        (trialFailM (sc.retryCfg sc.order[j])
          (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])
          (prefixAccM sc ω d (st_in E) j).mass
          (sc.signOf (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])) sc.A_pass) < 1
  /-- Output of the row sweep and of the installation geometry. -/
  sweepEnd : ∀ E ∈ Set.Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    Nonempty (SweepEndIn P H Ic π Sc s (st_in E)
      (execSweepStateM (storedExec RL (stdRad H K ·.val)) ω s st_in E) M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε)

variable {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s} {K : ℝ}

/-- **`StageInS` of the stored run**; the precision of the stored vector is `stored_first`. -/
theorem StoredPre.stageInS (hD : RunLocOK RL P.u P.v) (hS : SweepSmall P H) {κ Cr t₁ c' : ℝ}
    (hc0 : 0 < c') (hc' : c' ≤ P.c_r) (hP : ResetPrecisionC P c' κ Cr t₁) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {s : Fin H.m} (hrs : RL.reset1 s = resetLoc H.L H.κ Cr c' (H.clock (s.val + 1)))
    (hent : HeatExec.HeatEntryClockOK P (H.clock (s.val + 1)))
    {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} {Ic : Incl P} {π : Par}
    {C_ord c_o M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε : ℝ} {Qf : FamPred H PrivCoord PrivVal}
    (hclk : H.clock (s.val + 1) ≤ t₁ ∧ ε + 2 * H.clock s ^ (5000 : ℕ) ≤
      κ / Real.log (2 / H.clock (s.val + 1)))
    (hin : bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts)
    (h : StoredPre RL K ω s st_in prevCuts Ic π (stdScales H C_ord c_o) M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε) :
    StageInS (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts Ic π (stdScales H C_ord c_o) M_G Λ₀
      C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε :=
  have hc := fun E hE hn => committed_of_sound (schedOK_stored ω s) (h.sound E hE hn) (h.retry E hE hn)
  { committed := hc
    const := dataConst_storedExec hD ω s st_in prevCuts
    stored := fun E hE hn hR => stored_first hD hS hc0 hc' hP hrs hent hclk (schedOK_stored ω s) hin hE hn
      (hc E hE hn) hR
    sweepEnd := h.sweepEnd }

end Stored

/-- **`StageMap` of the stored run whose first reset is `resetLoc`**, without a hypothesis on the stored
vector: `StoredPre` replaces `StoredIn`.  `Qf`, `Qfm` are free clauses; `κ`, `Cr`, `t₁` are the constants of
`GapCCore.exists_resetPrecisionC`, and `hclk` is a clock condition (`start_of_coreEx`). -/
theorem stageMap_stored_start
    (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hMG : 0 ≤ M_G) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcell : 0 < c_ell) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < κ_mid) (hρm : ρ_sw < ρ_mid) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A →
        P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → c_ell ≤ P.c_ell →
        κ_mid ≤ kappaMid P.q → ρ_mid ≤ rhoMid P →
        ∀ (Ic : Incl P) (π : Par) (C_ord c_o α Cθ κ Cr t₁ c' : ℝ) (PrivCoord : Type) [Fintype PrivCoord]
          [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)]
          [∀ c, DecidableEq (PrivVal c)] (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
          (privSite : PrivCoord → Torus3D H.L) (I : SchedInp P H) (F : SeedFam P_priv I privSite)
          (A_pass : ℝ) (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s)
          (Qf Qfm : FamPred H PrivCoord PrivVal),
          SigmaSmall P H π → (∀ s, AllRooms P H Ic π s (budget3 H α Cθ s)) → α ≤ rootExp →
          α ≤ 1 / 2 → C_b ≤ Cθ → 0 ≤ P.C_ell → 2 * P.C_ell ≤ Cθ * Real.sqrt P.q →
          RunLocOK RL P.u P.v →
          0 < c' → c' ≤ P.c_r → ResetPrecisionC P c' κ Cr t₁ →
          (∀ s : Fin H.m, RL.reset1 s = resetLoc H.L H.κ Cr c' (H.clock (s.val + 1))) →
          (∀ s : Fin H.m, HeatExec.HeatEntryClockOK P (H.clock (s.val + 1))) →
          (∀ s : Fin H.m, H.clock (s.val + 1) ≤ t₁ ∧ budget3 H α Cθ s + 2 * H.clock s ^ (5000 : ℕ) ≤
            κ / Real.log (2 / H.clock (s.val + 1))) →
          (∀ ω (s : Fin H.m) st_in prevCuts,
            bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts →
            StoredPre RL K ω s st_in prevCuts Ic π (stdScales H C_ord c_o) M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D
              (budget3 H α Cθ s) ∧
            Qfm (s + 1) ω (execNextM (storedExec RL (stdRad H K ·.val)) ω s st_in)
              (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts)) →
          StageMap Ic π C_ord c_o C₁' (recAnd RL Qf) (recAndM RL Qfm)
            (storedExec RL (stdRad H K ·.val)) := by
  obtain ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, Hm⟩ := stageMap_of_inputs_start c_r c_A M_G C_A M_aux C_r ρ
    C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' hcr hcA hMG hCA hMa hCr hρ0 hρ1 hcell hΛ₀ hCρ₀
    hκ0 hκ hρm hC₁ hC₁'
  refine ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, ?_⟩
  intro P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' Ic π C_ord c_o α Cθ κ Cr t₁ c' PrivCoord _ _ PrivVal _ _ P_priv privSite
    I F A_pass RL Qf Qfm hS hR hα hα2 hCbθ hCe0 hCe hD hc0 hc' hP hrs hent hclk hin
  refine Hm P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' Ic π C_ord c_o α Cθ PrivCoord PrivVal _ _ _ hS hR hα hα2
    hCbθ hCe0 hCe schedOK_stored (fun _ => rfl) fun ω s st_in prevCuts hb => ?_
  obtain ⟨h1, h2⟩ := hin ω s st_in prevCuts hb
  exact ⟨h1.stageInS hD hS.sweep hc0 hc' hP (hrs s) (hent s) (hclk s) hb, recQm_next hD hb.2.rest.1, h2⟩

end

end Anderson3D.GapLoc
