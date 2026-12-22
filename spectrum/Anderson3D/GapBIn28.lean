import Anderson3D.GapBIn27

/-!
# Part B: `KernelRecords` for the real sweep

`kernelRecords_of_run`: the kernel records of `JoinIn.forms` for `sweepSeq`, from the inputs of the
row sweep, sound decisions, the geometry of the committed boxes and one scalar smallness condition.
The shifted cap at the earlier steps is proved by `PhaseSeq.ball_of_cond`, not assumed.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s}
  {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool}
  {K : RowConst} {R : RunConst}

/-- The cap at the steps of the sweep: the middle between the entering cap and `1`. -/
def rhoStep (P : ScaleParams) : ℝ := (1 + P.ρ_shift) / 2

lemma rhoStep_lt (P : ScaleParams) : rhoStep P < 1 := by
  have := P.hρ_lt1; unfold rhoStep; linarith

/-- **`KernelRecords` for the real sweep.** `Rq` is the distance of the edits to the complement of the
outer box, `M_o` the overlap of the outer boxes. -/
theorem kernelRecords_of_run {R₀ Rv η H_in C_in Rq : ℝ} {M_ov Rd M_o : ℕ} {c : SiteConst}
    (hw2 : P.w ≤ 1 / 2)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' hz)
    (hC : TrialsCommitted sch ω d st0) (hA : 1 ≤ sch.A_pass) (hA0 : 0 ≤ sch.A_pass) (hg0 : 0 ≤ R.g)
    (hg : max R.g (R.W₀ / R.m) ≤ sch.A_pass)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv) (h0 : StageSites P H s R₀ η st0)
    (hF : ∀ k, TrialFits K R (sch.cfg k) sch.A_pass Rv η)
    (hF' : ∀ k, TrialFits K R (sch.retryCfg k) sch.A_pass Rv η)
    (hS : ∀ j (hj : j < sch.order.length),
      GapLoc.TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))
    (hI : RunInputs sch ω d st0 K R M_ov Rd H_in C_in)
    (hends : SweepEnds P st0 (sweepEndM sch ω d st0) (sweepN sch d) (sweepSeq sch ω d st0))
    (hP : StepPath st0.activeSet (sweepN sch d) (sweepSeq sch ω d st0) (c.ηc (H.clock s)) c.εc)
    (hη : 0 ≤ c.ηc (H.clock s))
    (hcap : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st0.activeK)) P.ρ_shift)
    (hsub : ∀ j, runK0 sch d j ⊆ runQ0 sch d j)
    (hov : ∀ x, ((Finset.range sch.order.length).filter fun j => x ∈ runQ0 sch d j).card ≤ M_o)
    (hRq : ∀ j < sch.order.length, ∀ x, x ∉ runQ0 sch d j → ∀ z ∈ runK0 sch d j, Rq ≤ dR x z)
    (hsmall : c.ηc (H.clock s) * (2 + c.ηc (H.clock s)) * (2 * P.ρ_shift + 1) +
      2 * ((1 + c.ηc (H.clock s)) ^ 2 * (M_o * kerε K R (H.clock s) +
        farδ (kerC K sch.A_pass hA0 (rhoStep P) (rhoStep_lt P)) K.ν Rq K.N M_o)) /
          (1 - P.ρ_shift) ^ 2 ≤ capGain P.w P.ρ_shift) :
    KernelRecords P st0 (sweepN sch d) (sweepSeq sch ω d st0) (c.ηc (H.clock s)) := by
  classical
  set n := sweepN sch d with hn
  set Ms := sweepSeq sch ω d st0 with hMs
  set Q := portPhase st0.activeSet P.w P.q n Ms with hQ
  set ηc := c.ηc (H.clock s) with hηc
  set F := farF (A₀ := st0.activeSet) (kerC K sch.A_pass hA0 (rhoStep P) (rhoStep_lt P)) (2 * K.ν)
    (runK0 sch d) (runQ0 sch d) with hFdef
  set δ := farδ (kerC K sch.A_pass hA0 (rhoStep P) (rhoStep_lt P)) K.ν Rq K.N M_o with hδ
  set ε_J := kerε K R (H.clock s) with hεJ
  let Qa : ℕ → Finset ({i // i ∈ st0.activeSet} ⊕ {i // i ∈ st0.activeSet}) := fun a =>
    Finset.univ.filter fun p => portSiteOf p ∈ runQ0 sch d a
  have hw := P.hw_pos
  have hq := P.hq0
  have hρ := P.hρ_lo
  have hρ1 := P.hρ_lt1
  have hA' : ∀ k ≤ n, ∀ i ∈ (Ms k).act, (Ms k).A i ≠ 0 := fun k hk i hi => (hP.A_p k hk i hi).1
  have hε0 : 0 ≤ ε_J := kerε_nn K R hg0 (H.clock_pos s).le
  have hfar : PhaseSeq.FarSum sch.order.length F δ :=
    farSum_of_geometry (kerC_nn _ _ _ _ _) K.ν_pos K.hN hRq
      (fun a _ => runK0_card (fun k => (hF k).card) (fun k => (hF' k).card) a)
      (fun z => (Finset.card_le_card fun a ha => by
        rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, hsub a ha.2⟩).trans (hov z))
  have hovQ : ∀ p, ((Finset.range sch.order.length).filter fun a => p ∈ Qa a).card ≤ M_o := fun p =>
    (Finset.card_le_card fun a ha => by
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, (Finset.mem_filter.1 ha.2).2⟩).trans (hov (portSiteOf p))
  have hrec : Q.CondRecords (rhoStep P) sch.order.length (sweepBd sch d) Qa ε_J F δ :=
    { bd_zero := by unfold sweepBd glueBd; simp
      bd_mono := sweepBd_mono
      bd_last := rfl
      far := hfar
      split := fun a ha j hj hb => by
        obtain ⟨Jl, Jf, h1, h2, h3, h4⟩ := sweep_tile_split (rhoStep_lt P) hV hT hC hA hA0 hg0 hg hcs
          hrm h0 hF hF' hS hI hP a ha j hj hb
        exact ⟨Jl, Jf, h1, fun p p' hp => ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (h2 p p' hp).1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (h2 p p' hp).2⟩⟩, h3, h4⟩ }
  have hm0 : ∀ i ∈ st0.activeSet, (Ms 0).mass i = 1 := fun i hi => (hends.path.start i hi).2
  have hL : Q.Laws := portPhase_laws P.w P.q hends.path hA'
  have hK0 : Q.K 0 = Replay.dupMat P.w P.q st0.activeK :=
    portK_entry hw.le hq.le hends.entry hm0 hends.t_in
  have hBdup : Ball (Q.K 0) P.ρ_shift := by
    rw [hK0]; exact dupMat_shifted_cap hw.le hq.le P.hwq hρ.le _ hcap
  have hcum : ∀ b j, b + j ≤ Q.n → ∀ p, ‖Q.cumFrom b j p - 1‖ ≤ ηc := fun b j hj p =>
    (cum_close hP.convData hη hA' b p j hj).1
  have hcumB : ∀ b j, b + j ≤ Q.n → ∀ p, ‖Q.cumFrom b j p‖ ≤ 1 + ηc := fun b j hj p => by
    have h1 := norm_add_le (Q.cumFrom b j p - 1) 1
    rw [sub_add_cancel, norm_one] at h1; linarith [hcum b j hj p]
  have hball := PhaseSeq.ball_of_cond hL hρ hBdup (fun k _ => portK_supp P.w P.q) hrec hε0 hη
    (by linarith : (0 : ℝ) ≤ 1 + ηc) (fun k hk p => hcum 0 k (by rw [zero_add]; exact hk) p) hcumB hovQ
    (by
      set ε := (1 + ηc) ^ 2 * (M_o * ε_J + δ) with hε
      have hεn : 0 ≤ ε := mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hε0)
        hfar.nn)
      have hle := capGain_le (ρ := P.ρ_shift) hw hw2 hρ1
      have h2 : 2 * ε ≤ 2 * ε / (1 - P.ρ_shift) ^ 2 := by
        rw [le_div_iff₀ (by have : 0 < 1 - P.ρ_shift := by linarith
                            positivity)]
        have : (1 - P.ρ_shift) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have h3 : 0 ≤ ηc * (2 + ηc) * (2 * P.ρ_shift + 1) := by positivity
      unfold rhoStep
      linarith) (rhoStep_lt P)
  exact ⟨sch.order.length, M_o, sweepBd sch d, Qa, F, δ, ε_J, hε0, PhaseSeq.prefix_of_cond hrec hball,
    hovQ, hsmall⟩

end

end Anderson3D.GapBIn
