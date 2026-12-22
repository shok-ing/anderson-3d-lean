import Anderson3D.AugRunKconv
import Anderson3D.AugRunFull

/-!
# The records of the kernel with their rate, and the norm of the kernel after one sweep of the stored run

* `kernelBound_of_run`: the records of `kernelRecords_of_run` with the number `x` that bounds them.
* `exists_kernel_rate`: this number is at most `C t^(a_* / 2)`.
* `NormRow`, **`exists_normRow`**: for one sweep of the stored run `‖K_out‖ ≤ θ ‖K_in‖ + C t^(a_* / 2)` whenever
  `‖K_in‖ ≤ 1`, with the fixed factor `θ = q / (1 - (1 - q) ρ) < 1`.
-/

namespace Anderson3D.AugSweep

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapAJoin Anderson3D.Multiscale Anderson3D.GapBIn Filter
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK PreFacts StageIn
open Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.Multiscale.MasterRepair3 (FamPred)
open AndersonTools TrialUpdates
open scoped Topology

noncomputable section

/-- Kernel records of the tiles of a sweep, with a bound `x` of their sum. -/
def KernelBound (P : ScaleParams) {L : ℕ} [NeZero L] (st_in : GlobalStageState L) (n : ℕ)
    (Ms : ℕ → MassState L) (η x : ℝ) : Prop :=
  ∃ (N M_ov : ℕ) (bd : ℕ → ℕ)
    (Qa : ℕ → Finset ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}))
    (F : ℕ → ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) →
      ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) → ℝ) (δ ε_J : ℝ),
    0 ≤ ε_J ∧ (portPhase st_in.activeSet P.w P.q n Ms).PrefixRecords N bd Qa ε_J F δ ∧
    (∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov) ∧
    η * (2 + η) * (2 * P.ρ_shift + 1) +
      2 * ((1 + η) ^ 2 * (M_ov * ε_J + δ)) / (1 - P.ρ_shift) ^ 2 ≤ capGain P.w P.ρ_shift ∧
    M_ov * ε_J + δ ≤ x

section Run

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s}
  {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool}
  {K : RowConst} {R : RunConst}

/-- `kernelRecords_of_run` with the bound of the records. -/
theorem kernelBound_of_run {R₀ Rv η H_in C_in Rq : ℝ} {M_ov Rd M_o : ℕ} {c : SiteConst}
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
    KernelBound P st0 (sweepN sch d) (sweepSeq sch ω d st0) (c.ηc (H.clock s))
      (M_o * kerε K R (H.clock s) + farδ (kerC K sch.A_pass hA0 (rhoStep P) (rhoStep_lt P)) K.ν Rq K.N M_o) := by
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
    hovQ, hsmall, le_rfl⟩

end Run

/-- **The rate of the records**, for the row constants of the construction. -/
theorem exists_kernel_rate (p : RowPar) {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) (A_pass : ℝ)
    (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ → RowSmall p hCH hCin t →
      ((4096 : ℕ) : ℝ) * kerε (rowK p t) (rowR p hCH hCin t) t +
        farδ (kerC (rowK p t) A_pass hA ρ₁ hρ) (rowK p t).ν ((t : ℝ) ^ (-6 : ℝ)) (rowK p t).N 4096 ≤
          C * formClk t := by
  have hm := p.m₀_pos
  have hc0 := p.c₀_pos
  have hCA := p.CA_nn
  have hCρ : 0 ≤ p.Cr + p.Cr / p.cA := add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le)
  set G : ℝ := (1 + (p.Cr + p.Cr / p.cA)) / p.m₀ with hG
  have hG0 : 0 ≤ G := by positivity
  set cD : ℝ := p.CA / p.m₀ * (p.Cr + p.Cr / p.cA) *
    (2 * p.CA * G + p.CA / p.m₀ * (p.Cr + p.Cr / p.cA)) with hcD
  have hcD0 : 0 ≤ cD := by positivity
  have hs : Freedman.aStarPar / 2 ≤ 1 := by
    unfold Freedman.aStarPar Freedman.sPar; norm_num
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk, RowSmall p hCH hCin ⟨t, h⟩ →
      ((4096 : ℕ) : ℝ) * kerε (rowK p ⟨t, h⟩) (rowR p hCH hCin ⟨t, h⟩) t +
        farδ (kerC (rowK p ⟨t, h⟩) A_pass hA ρ₁ hρ) (rowK p ⟨t, h⟩).ν (t ^ (-6 : ℝ))
          (rowK p ⟨t, h⟩).N 4096 ≤ (4096 * (2 * cD + 4) + 1) * formClk t := by
    filter_upwards [(expG_far p A_pass hA ρ₁ hρ).tail (c := p.c₀ / 96) (by positivity) 1] with t e1 h hR
    have ht : 0 < t := h.1
    have f1 := e1 h
    rw [Real.rpow_one] at f1
    have hform : t ≤ formClk t := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge ht h.2 hs
      rwa [Real.rpow_one] at h1
    set K := rowK p ⟨t, h⟩ with hK
    set R := rowR p hCH hCin ⟨t, h⟩ with hRd
    have hconv : convD K R ≤ t * cD := by
      change t * (p.CA / p.m₀ * (p.Cr + p.Cr / p.cA) *
        (2 * p.CA * R.g + p.CA / p.m₀ * (p.Cr + p.Cr / p.cA))) ≤ _
      have hgr : R.g ≤ G := hR.green
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht.le
      have := mul_le_mul_of_nonneg_left hgr (show 0 ≤ 2 * p.CA by positivity)
      linarith
    have g3 : farδ (kerC K A_pass hA ρ₁ hρ) K.ν (t ^ (-6 : ℝ)) K.N 4096 ≤ t := by
      have hexp : Real.exp (-(K.ν * t ^ (-6 : ℝ))) ≤ Real.exp (-(p.c₀ / 96 * t ^ (-4 : ℝ))) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have e5 : K.ν * t ^ (-6 : ℝ) = p.c₀ / 96 * t ^ (-5 : ℝ) := by
          have e6 : t ^ (-5 : ℝ) = t * t ^ (-6 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one t]
            rw [← Real.rpow_add ht]; norm_num
          rw [e6]
          change p.c₀ * t / 96 * t ^ (-6 : ℝ) = _
          ring
        rw [e5]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge ht h.2 (by norm_num)) (by positivity)
      have hZ := K.Z_pos.le
      have hN := K.hN
      have hC := kerC_nn K A_pass hA ρ₁ hρ
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ kerC K A_pass hA ρ₁ hρ * ((4096 : ℕ) * Zsum K.ν) * (2 * (K.N * Zsum K.ν)) by
          positivity)).trans f1)
      unfold farδ; ring
    unfold kerε
    push_cast
    have g4 : t * cD ≤ formClk t * cD := mul_le_mul_of_nonneg_right hform hcD0
    have g5 : t ^ (Freedman.aStarPar / 2) = formClk t := rfl
    rw [g5]
    linarith
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  exact ⟨4096 * (2 * cD + 4) + 1, t₀, by positivity, ht₀, fun t ht hR => hsub ⟨t.2.1, ht⟩ t.2 hR⟩

section Concrete

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
  (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)

lemma κc_le_εc (c : SiteConst) (h : 0 ≤ convA c.Ma c.Cr c.e) : 0 ≤ c.κc ∧ 4 * c.κc ≤ c.εc := by
  have h1 : 0 ≤ c.κc := div_nonneg h c.m_pos.le
  refine ⟨h1, ?_⟩
  have h2 : c.εc = (1 + 2 * c.κc) ^ 2 - 1 := by unfold SiteConst.εc SiteConst.κc; rw [mul_div_assoc]
  rw [h2]; nlinarith

/-- **The norm of the kernel through one sweep of the concrete schedule.** `x` bounds the records. -/
theorem sweep_norm_sched {hC : 0 ≤ schedC I.B} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp}
    {Bf : StageBuffers P H} {Rv η e x : ℝ} {B N : ℕ} {τ τ' hz ηs : Torus3D H.L → Bool} {c : SiteConst}
    (hS : RowSmall (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) CH_nn hCsp
      (clkOf H s.val))
    (ht : H.clock s.val ≤ schedTstar I.B) (hA : 1 ≤ A_pass)
    (hAg : (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass)
    (hAw : (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass)
    (hlam : H.lam ≤ 1) (hhalf : 4 * H.lam * (P.C_r + 1) ≤ 1)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H (P.C_r + 1) Rv)
    (hsm : ∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
      ConvSmall (I.cfg s k aux) Rv (2 * η))
    (hb : BufferedLegal P H Bf s.val ηs st0) (hm : CoordMargin Bf s.val η)
    (hck : ∀ v ∈ st0.activeSet, (st0.site v).clockIdx = s.val)
    (hT : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hCm : TrialsCommitted (sched F A_pass signOf s) ω d st0)
    (hSound : ∀ j (hj : j < (sched F A_pass signOf s).order.length),
      GapLoc.TileSound (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j] (d (sched F A_pass signOf s).order[j]))
    (hM : MetricSweep (sched F A_pass signOf s) ω d st0 B N)
    (hc : SiteFit P H s.val c e) (hηc : 18 * c.ηc (H.clock s.val) ≤ capGain P.w P.ρ_shift)
    (he : e ≤ 4 / 3)
    (hker : ((4096 : ℕ) : ℝ) *
        kerε (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) (clkOf H s.val))
          (rowR (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) CH_nn hCsp
            (clkOf H s.val)) (H.clock s.val) +
        farδ (kerC (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0)
            (clkOf H s.val)) A_pass hA0 (rhoStep P) (rhoStep_lt P))
          (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) (clkOf H s.val)).ν
          (H.clock s.val ^ (-6 : ℝ))
          (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) (clkOf H s.val)).N 4096 ≤ x)
    (hxs : x ≤ capGain P.w P.ρ_shift * (1 - P.ρ_shift) ^ 2 / 16) {r : ℝ}
    (hr : Traces.OpNormLe st0.activeK r) (hr1 : r ≤ 1) :
    Traces.OpNormLe (sweepEndM (sched F A_pass signOf s) ω d st0).activeK
      (sweepTheta P.w P.ρ_shift * r + 4 * (1 - P.ρ_shift)⁻¹ ^ 2 * (8 * e + 4 * x)) := by
  have hV := sched_valid F A_pass signOf s
  have hleg := hb.legal
  have h0 := stageSites_of_buffered hb hm hck hT.entry_aux
  have hD := rowCD_ge H s.val hlam
  have hst : st0.t = H.clock s.val := by rw [hleg.t_eq, hb.stage_eq]
  have hI := runInputs_sched F A_pass signOf s ω d st0 hS ht hA hAg hAw hlam hhalf hD hcs hrm hsm hleg
    hb.stage_eq h0 hT hCm hSound hM
  have hfit := fun k aux => trialFits_sched A_pass s hlam hhalf hD hS k aux (hsm k aux).1
    (hsm k aux).2.1 (hsm k aux).2.2
  have ht0 := H.clock_pos s.val
  have ht1 := H.clock_le_one s.val
  have hrS : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored‖ ≤ c.Cr := fun i hi => by
    have h1 := hleg.stored_prec i hi
    have h2 := (hleg.r_bounds i hi).2.2
    have h3 : st0.t ^ (5000 : ℕ) ≤ 1 := by rw [hst]; exact pow_le_one₀ ht0.le ht1
    have h4 := norm_sub_norm_le (st0.site i).rStored (st0.site i).rExact
    linarith [hc.Cr]
  have hD0 := siteData_of_legal hleg c hc.Ma (by linarith [hc.Cr]) hc.m hrS
    (fun i hi => (hleg.stored_prec i hi).trans (by rw [hst]; exact hc.e_ge))
  rw [hst] at hD0
  have hMa := (reportMag_le_lam H (s.val + 1)).trans hc.Ma
  have hE := sweepSeq_ends τ τ' hz hMa hV hT hCm hst hD0
  have hP := sweepSeq_path τ τ' hz hMa hV hT hCm hD0
  have hCN := sweepSeq_convNorm τ τ' hz hV hT hCm hD0
  have hce : 0 ≤ c.e := (pow_nonneg ht0.le _).trans hc.e_ge
  have hcMa : 0 ≤ c.Ma := (lam_nonneg' H).trans hc.Ma
  have hcCr : 0 ≤ c.Cr := by have := hc.Cr; have := P.hcr_pos; have := P.hcr_le; linarith
  have hcm := c.m_pos
  have hη0 : 0 ≤ c.ηc (H.clock s.val) := by unfold SiteConst.ηc convA; positivity
  obtain ⟨hκ0, hκe⟩ := κc_le_εc c (by unfold convA; positivity)
  have hκe' := hκe.trans hc.εc_le
  have hρ1 := P.hρ_lt1
  have hρ0 := P.hρ_lo
  have hw2 : P.w ≤ 1 / 2 := by linarith [P.hw_lt_quarter]
  have hg1 := capGain_le P.hw_pos hw2 hρ1
  set p := rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0 with hp
  have hg0 : 0 ≤ (rowR p CH_nn hCsp (clkOf H s.val)).g :=
    div_nonneg (add_nonneg (rowΛ_nn p _) (rowK p (clkOf H s.val)).hCρ) p.m₀_pos.le
  have hK := kernelBound_of_run hw2 hV hT hCm hA hA0 hg0
    (max_le (hS.green.trans hAg) (hS.pass.trans hAw)) hcs hrm h0 (fun k => hfit k false)
    (fun k => hfit k true) hSound hI hE hP hη0 hleg.shifted_cap (sched_runK0_sub F A_pass signOf s d)
    (sched_runQ0_overlap F A_pass signOf s d ht) (sched_runQ0_far F A_pass signOf s d) (by
      refine kernel_scalar hη0 (by linarith) hρ1 ?_ (by linarith) hηc (hker.trans hxs)
      have h1 := kerε_nn (rowK p (clkOf H s.val)) (rowR p CH_nn hCsp (clkOf H s.val)) hg0 ht0.le
      have h2 : 0 ≤ farδ (kerC (rowK p (clkOf H s.val)) A_pass hA0 (rhoStep P) (rhoStep_lt P))
          (rowK p (clkOf H s.val)).ν (H.clock s.val ^ (-6 : ℝ)) (rowK p (clkOf H s.val)).N 4096 := by
        have h3 := kerC_nn (rowK p (clkOf H s.val)) A_pass hA0 (rhoStep P) (rhoStep_lt P)
        have h4 := (rowK p (clkOf H s.val)).Z_pos
        have h5 := (rowK p (clkOf H s.val)).hN
        unfold farδ; positivity
      positivity)
  obtain ⟨N', M', bd, Qa, F', δ, ε_J, k1, k2, k3, k4, k5⟩ := hK
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hmain := sweep_norm_of_mass hw2 hE hP hη0 (by linarith) hCN hκ0 (by linarith)
    (activeK_transpose hL3 st0 hleg.inv_left) hρ0 hρ1 hleg.shifted_cap hr hr1 k2 k1 k3 k4 (k5.trans hker)
  refine Traces.opNormLe_mono hmain (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

end Concrete

set_option maxHeartbeats 1600000 in
/-- **The norm of the kernel through one sweep of the stored run**, below one `λ` and one clock chosen before the
horizon. The constant is chosen with them. -/
theorem exists_sweepNorm_stored (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ C ℓ t₀ : ℝ, 0 < C ∧ 0 < ℓ ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.ρ_shift = P₀.ρ_shift → P.w = P₀.w →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 → H.lam ≤ ℓ →
      ∀ (Ic : Incl P) (π : Par) (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
        (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ)
        (Qx : FamPred H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
        (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) (Rv η : ℝ),
        I.B = B₀ → H.clock 0 ≤ t₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        4 * η ≤ (1 - π.τ) / 2 * gapMin P → SweepSmall P H →
        InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) →
        bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π Qx) s ω st_in prevCuts →
        let D := storedExec RL (stdRad H K ·.val)
        let sc := sched F A_pass stageSign s
        let dd := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val)
        ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          SoundPrefixes sc ω (dd E) (st_in E) →
          (∀ j (hj : j < sc.order.length), (dd E sc.order[j]).accept = false →
            (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
              (trialFailM (sc.retryCfg sc.order[j])
                (rollbackM sc (prefixAccM sc ω (dd E) (st_in E) j) sc.order[j])
                (prefixAccM sc ω (dd E) (st_in E) j).mass
                (sc.signOf (rollbackM sc (prefixAccM sc ω (dd E) (st_in E) j)
                  sc.order[j])) sc.A_pass) < 1) →
          ∀ r ≤ 1, Traces.OpNormLe (st_in E).activeK r →
            Traces.OpNormLe (execSweepStateM D ω s st_in E).activeK
              (sweepTheta P.w P.ρ_shift * r + C * formClk (H.clock s)) := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hA
  have hC₀ : 0 ≤ schedC B₀ := zero_le_one.trans (one_le_schedC B₀)
  have hρ1 := P₀.hρ_lt1
  have hgain : 0 < capGain P₀.w P₀.ρ_shift :=
    capGain_pos P₀.hw_pos (by linarith [P₀.hw_lt_quarter]) P₀.hρ_lo hρ1
  obtain ⟨t₁, h1, -, h⟩ := exists_rowSmall P₀ (schedC B₀) A_pass hC₀ hA0 hCsp₀
  obtain ⟨Ck, t₂, hCk, h2, hk⟩ := exists_kernel_rate
    (rowParOf P₀ (schedC B₀) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0) CH_nn hCsp₀ A_pass hA0
    (rhoStep P₀) (rhoStep_lt P₀)
  obtain ⟨ℓ, t₃, hℓ, h3, hf⟩ := exists_siteFit_kernel P₀.C_r P₀.c_A 1 _ (C_r_pos P₀).le P₀.hcA_pos one_pos hgain
  have hε : 0 < capGain P₀.w P₀.ρ_shift * (1 - P₀.ρ_shift) ^ 2 / 16 := by
    have : 0 < 1 - P₀.ρ_shift := by linarith
    positivity
  obtain ⟨t₄, h4, hx4⟩ : ∃ t₄ : ℝ, 0 < t₄ ∧ ∀ t : ℝ, 0 < t → t ≤ t₄ →
      Ck * formClk t ≤ capGain P₀.w P₀.ρ_shift * (1 - P₀.ρ_shift) ^ 2 / 16 := by
    have hs : (0 : ℝ) < Freedman.aStarPar / 2 := by unfold Freedman.aStarPar Freedman.sPar; norm_num
    set y := capGain P₀.w P₀.ρ_shift * (1 - P₀.ρ_shift) ^ 2 / 16 / Ck with hy
    have hy0 : 0 < y := div_pos hε hCk
    refine ⟨y ^ (Freedman.aStarPar / 2)⁻¹, Real.rpow_pos_of_pos hy0 _, fun t ht hle => ?_⟩
    have h5 : formClk t ≤ y := by
      have h6 := Real.rpow_le_rpow ht.le hle hs.le
      rwa [← Real.rpow_mul hy0.le, inv_mul_cancel₀ hs.ne', Real.rpow_one] at h6
    rw [hy, le_div_iff₀ hCk] at h5
    linarith
  have hG : 0 < (1 - P₀.ρ_shift)⁻¹ ^ 2 := by
    have : 0 < 1 - P₀.ρ_shift := by linarith
    positivity
  refine ⟨4 * (1 - P₀.ρ_shift)⁻¹ ^ 2 * (8 + 4 * Ck), ℓ,
    min (min t₁ (min t₂ (min t₃ t₄))) (min (schedTstar B₀) (swClock B₀ 4096)), by positivity, hℓ,
    lt_min (lt_min h1 (lt_min h2 (lt_min h3 h4))) (lt_min (schedTstar_pos B₀) (swClock_pos B₀ 4096)), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hlam hhalf hl Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F RL K Qx
    ω s st_in prevCuts Rv η hIB hc0 hcs hrm hsm hη hsw hnumI hin D sc dd E hE hn hS' hretry r hr1 hr
  subst hIB
  have hs : H.clock s ≤ _ := (GapC.clock_le_zero H s).trans hc0
  have k1 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 := hs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k3 := hs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have k4 := hs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have ht : H.clock s ≤ schedTstar I.B := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsc : H.clock 0 ≤ swClock I.B 4096 := hc0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCsp : 0 ≤ P.C_sp := by rw [e6]; exact hCsp₀
  have hn' := mem_execCuts_of_prev hn
  have hO := schedOK_stored (RL := RL) (K := K) ω s
  have hB := (hin.1.1 E hE hn').1
  have hb := hB.buf
  have hT := sweepTruth_of_entry (sched F A_pass stageSign s) ω hsw hb hO.rule hO.seed
    (hin.1.2.sign_cons E hE hn') (hin.2.aux E hE hn')
  have hSd : SoundPrefixes sc ω (D.dec ω s st_in E) (st_in E) := hS'
  have hCm := committed_of_sound hO hSd hretry
  have hSm := h P H s.val hCsp e1 e2 e3 e4 e5 e6 k1
  obtain ⟨c, hc, hηc⟩ := hf P H s.val e2 e3 hl k3
  rw [one_mul] at hc
  have hf1 : formClk (H.clock s) ≤ 1 := Real.rpow_le_one (H.clock_pos s).le (H.clock_le_one s)
    (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have hp : rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0 =
      rowParOf P₀ (schedC I.B) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0 := by
    have hD : rowCD P = rowCD P₀ := by unfold rowCD cShift cAux; rw [e2, e4]
    unfold rowParOf
    simp only [e1, e2, e3, e4, e5, hD]
  have hrs : rhoStep P = rhoStep P₀ := by unfold rhoStep; rw [e7]
  have key : ∀ (p : RowPar) (x ρ : ℝ) (hx : 0 ≤ x) (hρ : ρ < 1),
      p = rowParOf P₀ (schedC I.B) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0 → x = P₀.C_sp →
      ρ = rhoStep P₀ → RowSmall p CH_nn hx (clkOf H s.val) →
      ((4096 : ℕ) : ℝ) * kerε (rowK p (clkOf H s.val)) (rowR p CH_nn hx (clkOf H s.val))
          (H.clock s.val) +
        farδ (kerC (rowK p (clkOf H s.val)) A_pass hA0 ρ hρ) (rowK p (clkOf H s.val)).ν
          (H.clock s.val ^ (-6 : ℝ)) (rowK p (clkOf H s.val)).N 4096 ≤ Ck * formClk (H.clock s) := by
    rintro p x ρ hx hρ rfl rfl rfl hR
    exact hk (clkOf H s.val) k2 hR
  have hmain := sweep_norm_sched F A_pass stageSign s ω (D.dec ω s st_in E) (st_in E) hSm ht hA hAg hAw hlam hhalf
    hcs hrm hsm hb (coordMargin_Bf Ic π s hη) (hin.1.2.clock_eq E hE hn') hT hCm hSd
    (metricSweep_sound F A_pass stageSign s ω (D.dec ω s st_in E) (st_in E) hSd hnumI ht hsc hB.met) hc
    (by rw [e7, e8]; exact hηc) (by linarith) (key _ _ _ hCsp (rhoStep_lt P) hp e6 hrs hSm)
    (by rw [e7, e8]; exact hx4 _ (H.clock_pos s) k4) hr hr1
  refine Traces.opNormLe_mono hmain (add_le_add le_rfl (le_of_eq ?_))
  rw [e7]; ring

section Skel

open Set

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Row: the norm of the kernel through one sweep** of the stored run, at every entering family with the buffer. -/
def NormRow {k : Consts3 ha hab hb} (z : Hz k) (T : StoredData z.I) (C : ℝ) : Prop :=
  ∀ ω (s : Fin z.H.m) st_in prevCuts, Buf3 z T s ω st_in prevCuts → ∀ E ∈ Ioo z.P.u z.P.v,
    E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) →
    ∀ r ≤ 1, Traces.OpNormLe (st_in E).activeK r →
      Traces.OpNormLe (execSweepStateM (Ex3 z T) ω s st_in E).activeK
        (sweepTheta z.P.w z.P.ρ_shift * r + C * formClk (z.H.clock s))

/-- **`NormRow` in full**, from soundness and retry. `C`, `ℓ₀`, `Ex₀` depend on the band, `q`, `Cin` only. -/
theorem exists_normRow (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ (C ℓ₀ : ℝ) (Ex₀ : ℝ → Prop), 0 < C ∧ 0 < ℓ₀ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex₀ t) ∧
      ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      ∀ (z : Hz k) (T : StoredData z.I), z.H.lam ≤ ℓ₀ → (∀ s, Ex₀ (z.H.clock s)) → SoundRow z T → RetryRow z T →
        NormRow z T C := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨C, ℓ₁, t₀, h0, h1, h2, h⟩ := exists_sweepNorm_stored
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin) (aPass3_ge_one hCin) hsp0
  obtain ⟨η, ℓ₀, -, -, hℓ, Ex₁, hEx, hη⟩ := exists_eta_band ha hab hb q hq_lo hq_lt1 4096 (by norm_num)
    (zero_le_one.trans (aPass3_ge_one hCin))
  refine ⟨C, min ℓ₀ ℓ₁, fun t => Ex₁ t ∧ t ≤ t₀, h0, lt_min hℓ h1, hEx.and
    (Filter.mem_of_superset (Ioc_mem_nhdsGT h2) fun _ h => h.2), ?_⟩
  intro k eq ei z T hl ht hsound hretry
  subst eq ei
  have hSF := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
  have hF := z.facts
  have hw : (2 * z.P.C_sp + 1) / min z.P.c_A 1 ≤ aPass3 k.Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  obtain ⟨r1, r2⟩ := hη exp3 exp3_pos z.σ z.hσ0 (z.hσ_lt.trans_le (min_le_right _ _)) z.H
  obtain ⟨r3, r4, r5⟩ := r2 (hl.trans (min_le_left _ _)) fun s => (ht s).1
  intro ω s st_in prevCuts hB E hE hn r hr1 hr
  have q3 := h z.P z.H rfl rfl rfl rfl rfl rfl rfl rfl g1 hw hSF.lam_one hSF.lam_half (hl.trans (min_le_right _ _)) z.Ic
    k.π _ _ _ z.I _ (privFam z.I) (RL3 z T) k.Kr _ ω s st_in prevCuts _ η rfl
    (ht 0).2 r3 r4 (fun j aux => r5 (z.I.cfg s j aux) le_rfl) r1 hF.small.sweep hF.install hB E hE hn
    (hsound ω s st_in prevCuts hB E hE hn) (hretry ω s st_in prevCuts hB E hE hn) r hr1 hr
  with_reducible exact q3

end Skel

end

end Anderson3D.AugSweep
