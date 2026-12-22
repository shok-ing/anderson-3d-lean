import Anderson3D.GapAExec2Outcome
import Anderson3D.Buf0Final
import Anderson3D.MasterRepair3FamRegular

/-!
# Part A: the sweep hypotheses from the stage-entry buffer

At one energy off the cuts, a buffered legal state whose coupled sites carry the planned reports and
whose auxiliary sites are pending satisfies `EntryBox` and `SweepTruth`, under `SweepSmall`
(`λ` small depending on `C_r` and `q`; no stage).  Hence the sweep has a `SweepOutcome` and a
`SweepOutcomeK` with displacement `3 (C_r + 1)² λ` (`sweep_outcome_of_entry`).  The variable
`κ = a + 1/r` of a site coupled at the sweep end is the entering one (`kappa_of_outcomeK`), which gives
the bound needed by the first reset (`kappa_bounds_of_outcomeK`).
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Multiscale
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Smallness -/

/-- **`λ` small for the sweep.** Constants of `P` only; the same at every stage. -/
structure SweepSmall (P : ScaleParams) (H : HorizonConfig P) : Prop where
  small : (P.C_r + 1) * H.lam ≤ 1 / 8
  lam_w : H.lam ≤ P.w
  ell_lo : P.c_ell ≤ 1 / 2
  ell_hi : 3 / 2 ≤ P.C_ell

/-- `SweepSmall` from a bound on the disorder. -/
theorem sweepSmall_of_sigma (H : HorizonConfig P) (hCr : 0 ≤ P.C_r)
    (h1 : (P.C_r + 1) * (2 * P.σ) ≤ 1 / 8) (h2 : 2 * P.σ ≤ P.w) (h3 : P.c_ell ≤ 1 / 2)
    (h4 : 3 / 2 ≤ P.C_ell) : SweepSmall P H where
  small := (mul_le_mul_of_nonneg_left H.lam_le_two_sigma (by linarith)).trans h1
  lam_w := H.lam_le_two_sigma.trans h2
  ell_lo := h3
  ell_hi := h4

lemma lam_pos' (H : HorizonConfig P) : 0 < H.lam := by
  have h : 0 < H.lam ^ 2 := by
    rw [H.lam_sq]; exact Replay.lambdaSq_pos P.hσ0 P.hq0 P.hq_lt1 H.hm_pos
  exact lt_of_le_of_ne (lam_nonneg' H) fun h' => by rw [← h'] at h; norm_num at h

/-- In the late regime `t_s ≤ λ⁴`. -/
lemma late_clock_le {s : ℕ} (hl : H.lam > (H.clock s) ^ Freedman.aPar) (hl1 : H.lam ≤ 1) :
    H.clock s ≤ H.lam ^ 4 := by
  have ht := H.clock_pos s
  have ha : Freedman.aPar = 1 / (10 : ℝ) ^ 4 := rfl
  have h1 : ((H.clock s) ^ Freedman.aPar) ^ (10000 : ℕ) = H.clock s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ha]; norm_num
  rw [← h1]
  calc ((H.clock s) ^ Freedman.aPar) ^ (10000 : ℕ) ≤ H.lam ^ (10000 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) hl.le _
    _ ≤ H.lam ^ 4 := pow_le_pow_of_le_one (lam_nonneg' H) hl1 (by norm_num)

/-- **The shift of a conversion is below the report in the late regime.** -/
lemma late_shift_lt (hS : SweepSmall P H) (hCr : 0 ≤ P.C_r) {s : ℕ} (hs : 1 ≤ s)
    (hl : H.lam > (H.clock s) ^ Freedman.aPar) :
    5 / 2 * ((P.C_r + 1) * H.clock s) + 3 / 2 * Real.sqrt (P.w * H.clock s) <
      Replay.reportMag P.σ P.q H.m s := by
  have hl0 := lam_pos' H
  have hw := P.hw_pos
  have hw4 := P.hw_lt_quarter
  have hsm := hS.small
  have hlw := hS.lam_w
  have hl8 : H.lam ≤ 1 / 8 := by nlinarith
  have ht := late_clock_le hl (by linarith)
  have ht0 := H.clock_pos s
  -- `w λ ≤ reportMag`-type lower bound, through `√w ≥ 2 w`
  have hrep : Real.sqrt P.w * H.lam ≤ Replay.reportMag P.σ P.q H.m s := by
    unfold Replay.reportMag
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hw.le, H.lam_sq, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
    have : P.q ^ s ≤ P.q ^ 1 := pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hs
    unfold ScaleParams.w; linarith
  have hsw : 2 * P.w ≤ Real.sqrt P.w := by
    refine Real.le_sqrt_of_sq_le ?_; nlinarith
  have h1 : Real.sqrt (P.w * H.clock s) ≤ Real.sqrt P.w * H.lam ^ 2 := by
    rw [Real.sqrt_mul hw.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ht.trans (le_of_eq (by ring))⟩
  have h2 : (P.C_r + 1) * H.clock s ≤ 1 / 8 * H.lam ^ 3 := by
    calc (P.C_r + 1) * H.clock s ≤ (P.C_r + 1) * H.lam ^ 4 :=
          mul_le_mul_of_nonneg_left ht (by linarith)
      _ = ((P.C_r + 1) * H.lam) * H.lam ^ 3 := by ring
      _ ≤ 1 / 8 * H.lam ^ 3 := mul_le_mul_of_nonneg_right hsm (by positivity)
  have hsq0 := Real.sqrt_nonneg P.w
  have h3 : H.lam ^ 3 ≤ 1 / 8 * (Real.sqrt P.w * H.lam) := by
    have : H.lam ^ 2 ≤ 1 / 8 * Real.sqrt P.w := by nlinarith
    calc H.lam ^ 3 = H.lam ^ 2 * H.lam := by ring
      _ ≤ 1 / 8 * Real.sqrt P.w * H.lam := mul_le_mul_of_nonneg_right this hl0.le
      _ = _ := by ring
  have h4 : Real.sqrt P.w * H.lam ^ 2 ≤ 1 / 8 * (Real.sqrt P.w * H.lam) := by
    have := mul_le_mul_of_nonneg_left hl8 (mul_nonneg hsq0 hl0.le)
    nlinarith
  have h5 : 0 < Real.sqrt P.w * H.lam := mul_pos (Real.sqrt_pos.2 hw) hl0
  linarith

/-! ## 2. Entry facts -/

section Entry

variable {Bf : StageBuffers P H} {s : ℕ} {η : Torus3D H.L → Bool} {st0 : GlobalStageState H.L}

lemma mem_active_of_ne {L : ℕ} [NeZero L] {st : GlobalStageState L} {v : Torus3D L}
    (h : (st.site v).kind ≠ .terminal) : v ∈ st.activeSet := by
  simpa [GlobalStageState.activeSet] using h

theorem entryBox_of_buffered (hS : SweepSmall P H) (hb : BufferedLegal P H Bf s η st0) :
    EntryBox P H (P.C_r + 1) st0 := by
  have hCr : 0 ≤ P.C_r := P.hcr_pos.le.trans P.hcr_le
  have hact : ∀ v, (st0.site v).kind = .coupled → v ∈ st0.activeSet := fun v hk =>
    mem_active_of_ne (by rw [hk]; exact fun h => by cases h)
  have ht : st0.t = H.clock s := by rw [hb.legal.t_eq, hb.stage_eq]
  refine ⟨by linarith, hS.small, fun v hk => ?_, fun v hk h0 => ?_, fun v hk => ?_⟩
  · have h1 := hb.legal.stored_prec v (hact v hk)
    have h2 := (hb.legal.r_bounds v (hact v hk)).2.2
    have h3 : st0.t ^ (5000 : ℕ) ≤ 1 := by
      rw [ht]; exact pow_le_one₀ (H.clock_pos s).le (H.clock_le_one s)
    have h4 := norm_add_le ((st0.site v).rStored - (st0.site v).rExact) (st0.site v).rExact
    rw [sub_add_cancel] at h4; linarith
  · have h1 := (hb.legal.r_bounds v (hact v hk)).1
    rw [h0, Complex.zero_im] at h1; linarith [P.hcr_pos]
  · have h1 := hb.legal.coupled_cons v (hact v hk) hk
    refine abs_le_of_sq_le_sq ?_ (lam_nonneg' H)
    rw [H.lam_sq, ← h1, ht]; linarith [H.clock_pos s]

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- **`SweepTruth` from the stage-entry state**: the coupled sites carry the planned reports, the
auxiliary sites are pending, and the seeds read the flips of the full sample. -/
theorem sweepTruth_of_entry (sch : SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (hS : SweepSmall P H)
    (hb : BufferedLegal P H Bf s (fullOmegaTrueSign ω) st0)
    (hrule : ∀ st v, sch.signOf st v = decide (0 < (st.site v).a))
    (hseed : ∀ k, SeedReads (sch.cfg k) ω (sch.seed k ω))
    (hsign : ∀ x, (st0.site x).kind = .coupled → (st0.site x).a =
      stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x) (fun i => fullOmegaFlips ω (x, i)) s)
    (haux : ∀ i, (st0.site i).kind = .auxiliary → (st0.site i).pending = true) :
    SweepTruth sch ω st0 (planSign ω s) (planSign ω (s + 1)) (fullOmegaTrueSign ω) where
  sign_rule := hrule
  next := fun k v hv => (hseed k).next hv
  final := fun k v hv f => (hseed k).final hv f
  entry := fun v hk => by rw [hsign v hk]; exact decide_stageReportAt P H ω v s
  entry_aux := haux
  prov := fun hl hs1 v hk ξ => by
    have hCr : 0 ≤ P.C_r := P.hcr_pos.le.trans P.hcr_le
    have hB := entryBox_of_buffered hS hb
    exact prov_sign hB.hR hB.hsmall _ hk (hB.stored v hk) _
      ((hsign v hk).trans (stageReportAt_eq_planSign P H ω v (by omega))) (hB.report v hk)
      (late_shift_lt hS hCr hs1 hl) ξ

/-- **The sweep outcome with one displacement constant.** -/
theorem sweep_outcome_of_entry (sch : SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision sch k) (hS : SweepSmall P H)
    (hV : SweepScheduleValid sch) (hC : TrialsCommitted sch ω d st0)
    (hb : BufferedLegal P H Bf s (fullOmegaTrueSign ω) st0)
    (hrule : ∀ st v, sch.signOf st v = decide (0 < (st.site v).a))
    (hseed : ∀ k, SeedReads (sch.cfg k) ω (sch.seed k ω))
    (hsign : ∀ x, (st0.site x).kind = .coupled → (st0.site x).a =
      stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x) (fun i => fullOmegaFlips ω (x, i)) s)
    (haux : ∀ i, (st0.site i).kind = .auxiliary → (st0.site i).pending = true)
    (hM : 4 * H.lam ≤ Bf.M_aux (s + 1))
    (hdrift : P.C_ell * Real.sqrt (P.w * H.clock s) ≤ Bf.M_aux (s + 1) - Bf.M_aux s) :
    ∃ O : SweepOutcome P H Bf (fullOmegaTrueSign ω) s st0,
      SweepOutcomeK O (3 * (P.C_r + 1) ^ 2 * H.lam) ∧ (sweepEndM sch ω d st0).site = O.states O.n := by
  have hT := sweepTruth_of_entry sch ω hS hb hrule hseed hsign haux
  have hB := entryBox_of_buffered hS hb
  have hlast : s + 1 = H.m → planSign ω (s + 1) = fullOmegaTrueSign ω := fun h => by
    funext x; rw [h]; exact planSign_horizon ω x H.hm_pos
  have hdr : ∀ v, (st0.site v).kind = .auxiliary → ∀ ξ,
      |(auxUpd P (H.clock s) (st0.site v) ξ).a| ≤ Bf.M_aux (s + 1) := fun v hk ξ => by
    have hv := mem_active_of_ne (st := st0) (v := v) (by rw [hk]; exact fun h => by cases h)
    have hℓ := hb.legal.ell_bounds v hv
    exact aux_drift_buffered Bf _ (P.hcell_pos.le.trans hℓ.1) (hb.a_buf v hv)
      ((mul_le_mul_of_nonneg_right hℓ.2 (Real.sqrt_nonneg _)).trans hdrift) ξ 0
  exact ⟨sweepOutcomeM ω d st0 _ _ _ Bf hV hT hC hlast hB ⟨hS.ell_lo, hS.ell_hi⟩ hM hdr,
    sweepOutcomeK_M ω d st0 _ _ _ Bf hV hT hC hlast hB ⟨hS.ell_lo, hS.ell_hi⟩ hM hdr,
    sweepOutcomeM_final sch ω d st0 _ _ _ Bf hV hT hC hlast hB ⟨hS.ell_lo, hS.ell_hi⟩ hM hdr⟩

/-! ## 3. `κ` is unchanged by the sweep -/

/-- A site coupled at the sweep end was coupled at entry, with the same `κ⁻¹`. -/
theorem kappa_of_outcomeK {O : SweepOutcome P H Bf η s st0} {δ : ℝ} (hK : SweepOutcomeK O δ) :
    ∀ k ≤ O.n, ∀ i, (O.states k i).kind = .coupled → (st0.site i).kind = .coupled ∧
      coreR (O.states k i).a (O.states k i).rExact = coreR (st0.site i).a (st0.site i).rExact := by
  intro k
  induction k with
  | zero => intro _ i hi; rw [O.init] at hi ⊢; exact ⟨hi, rfl⟩
  | succ k ih =>
    intro hk i hi
    obtain ⟨h1, h2⟩ := ih (by omega) i (O.coupled_step k (by omega) i hi).1
    exact ⟨h1, (hK.kappa_step k (by omega) i hi).trans h2⟩

/-- **Pre-reset bound on `κ`** (`GapAReset2.FirstResetInputs.hκ₀`), with the stage-`s` constants. -/
theorem kappa_bounds_of_outcomeK {O : SweepOutcome P H Bf η s st0} {δ : ℝ} (hK : SweepOutcomeK O δ)
    (hb : BufferedLegal P H Bf s η st0) (st_sw : GlobalStageState H.L)
    (hsite : st_sw.site = O.states O.n) :
    ∀ i ∈ st_sw.activeSet, (st_sw.site i).kind = .coupled →
      let κ := ((st_sw.site i).a : ℂ) + ((st_sw.site i).rExact)⁻¹
      Bf.c_κ s ≤ -κ.im ∧ -κ.im ≤ Bf.C_κ s ∧ ‖κ‖ ≤ Bf.C_κ s := by
  intro i _ hk
  rw [hsite] at hk ⊢
  obtain ⟨h1, h2⟩ := kappa_of_outcomeK hK O.n le_rfl i hk
  have h3 : (((O.states O.n i).a : ℂ) + ((O.states O.n i).rExact)⁻¹) =
      ((st0.site i).a : ℂ) + ((st0.site i).rExact)⁻¹ := inv_injective h2
  dsimp only
  rw [h3]
  exact hb.kappa_buf i (mem_active_of_ne (by rw [h1]; exact fun h => by cases h)) h1

end Entry

end

end Anderson3D.GapA.Exec
