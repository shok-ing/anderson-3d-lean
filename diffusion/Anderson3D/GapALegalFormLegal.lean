import Anderson3D.GapALegalFormRun

/-!
# Part A, O1/O2: the step-level sequence from a legal entering state

`siteData_of_legal`: every survivor of a legal state has `SiteData₀` (conservation law, coordinate
bounds, stored error), for constants with `λ_m ≤ Ma`, `C_r ≤ Cr`, `m ≤ c_A`.
`sweepSeq_legal`: `SweepEnds` and `StepPath` for the real sweep; `StepPath` gives `ConvData`,
`WeightPath`, `A_i ≠ 0`, `0 ≤ p_i`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

theorem siteData_of_legal {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : LegalStageBoundary P H η st) (c : SiteConst) (hMa : H.lam ≤ c.Ma) (hCr : P.C_r ≤ c.Cr)
    (hm : c.m ≤ P.c_A) (hrS : ∀ i ∈ st.activeSet, ‖(st.site i).rStored‖ ≤ c.Cr)
    (he : ∀ i ∈ st.activeSet, ‖(st.site i).rStored - (st.site i).rExact‖ ≤ c.e) :
    ∀ v ∈ st.activeSet, SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) st.t (st.site v) := fun v hv => by
  have hr := h.r_bounds v hv
  have hA := h.A_bounds v hv
  have ht : 0 < st.t := by rw [h.t_eq]; exact H.clock_pos _
  refine ⟨P.hcr_pos.le.trans hr.1, fun _ => P.hcell_pos.trans_le (h.ell_bounds v hv).1,
    h.coupled_cons v hv, fun hk => ?_, fun _ => hr.2.2.trans hCr, fun _ => hrS v hv,
    fun _ => he v hv, fun hk => ?_⟩
  · refine (Real.abs_le_sqrt ?_).trans hMa
    have := h.coupled_cons v hv hk
    linarith
  · have h3 := hA.1
    unfold GlobalStageState.siteA at h3
    rw [ite_eq_left hk] at h3
    exact hm.trans h3

/-- **The step-level data of the real sweep, from a legal entering state.** -/
theorem sweepSeq_legal {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω}
    {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {τ τ' ηs : Torus3D H.L → Bool}
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' ηs)
    (hC : TrialsCommitted sch ω d st0) (hs : st0.stage = s) (hleg : LegalStageBoundary P H ηs st0)
    (c : SiteConst) (hMa : H.lam ≤ c.Ma) (hCr : P.C_r ≤ c.Cr) (hm : c.m ≤ P.c_A)
    (hrS : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored‖ ≤ c.Cr)
    (he : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored - (st0.site i).rExact‖ ≤ c.e) :
    SweepEnds P st0 (sweepEndM sch ω d st0) (sweepN sch d) (sweepSeq sch ω d st0) ∧
      StepPath st0.activeSet (sweepN sch d) (sweepSeq sch ω d st0) (c.ηc (H.clock s)) c.εc := by
  have ht : st0.t = H.clock s := by rw [hleg.t_eq, hs]
  have hD := siteData_of_legal hleg c hMa hCr hm hrS he
  rw [ht] at hD
  have hMa' : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma := (reportMag_le_lam H _).trans hMa
  exact ⟨sweepSeq_ends τ τ' ηs hMa' hV hT hC ht hD, sweepSeq_path τ τ' ηs hMa' hV hT hC hD⟩

end

end Anderson3D.GapALegalForm
