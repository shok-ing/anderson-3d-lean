import Anderson3D.AugRunTail
import Anderson3D.GapAReset2Uniform
import Anderson3D.DiffuMeas

/-!
# The exact records of the finished run as functions of the energy

The exact record of a reset is a root chosen by `Classical.epsilon`, so its dependence on the energy needs an argument.
The resets need not be followed: at EVERY stage boundary the exact records solve `U = 0` and lie within `t^5000` of the
stored records, which are constant between the cuts, and below a clock threshold there is only one such root.

* `exists_unique_root` : a root within `2 t^5000` of a legal root is equal to it.
* `tendsto_rExact` : for a family of states with locally constant discrete data and stored records, with `U = 0`, the
  exact records are continuous in the energy (compactness and uniqueness).
* `ExactCont st S` : on `S` the active set is locally constant, and the exact records, the factors `A_i` and all entries of
  the full inverse are continuous. `ExactCont.meas`: extended by zero off `S` they are Borel functions on the line.
* `FinExact k` : `ExactCont` for `Dens.run3`, every sample and every stage boundary, on the band without the cuts.
  `exists_finExact` : it holds when the clocks are below a threshold which depends on the band and on `q` only.
* `exists_exactRows` : the constants of `exists_tailRows` with `FinExact` in addition.
* `run_exactMeas` : the same off the finite set `excE`, for all samples and stages at once.
* `run_recMeas` : a measurable record (`RecMeas`) which agrees with `recOf` of the run off `excE`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.GapCRow
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

/-! ## Uniqueness of the root near a legal root -/

/-- **There is one root within `2 t^5000` of a legal root.** The threshold depends on the bounds only. -/
theorem exists_unique_root (c_r A_min M_G M_A M_a M_r ρ C_met : ℝ) (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : c_r ≤ M_r) (hρ1 : ρ < 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (L : ℕ) [NeZero L] (_ : 3 ≤ L) (S : GlobalStageState L) (ht : 0 < S.t)
      (hℓ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (hTT : IsUnit (termBlockReal S).det), S.t ≤ t₀ →
      ResetCoords S c_r A_min M_G M_A M_a M_r ρ →
      (∀ x y : Torus3D L, (ResetGeom.torusL1Dist L x y : ℝ) / 2 - C_met * S.t ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist L S.terminalSet x y) →
      (∀ i ∈ S.activeSet, S.siteU i = 0) →
      ∀ w : {i // i ∈ S.activeSet} → ℂ, ‖w‖ ≤ 2 * S.t ^ (5000 : ℕ) →
        (stageResetParams S ht hℓ hTT).siteU ((fun i => (S.site i.1).rExact) + w) = 0 → w = 0 := by
  obtain ⟨C₀, R_F, K, t₀, -, -, hK, ht₀, ht₀1, H⟩ :=
    reset_inputs_uniform c_r A_min M_G M_A M_a M_r (max ρ 0) C_met hcr hAmin hMA hMa (hcr.le.trans hMr)
      (le_max_right _ _) (max_lt hρ1 one_pos)
  refine ⟨min t₀ (1 / (4 * K)), by positivity, (min_le_left _ _).trans ht₀1, ?_⟩
  intro L _ hL S ht hℓ hTT htt hc hmet hU w hw hroot
  have h0 : (fun i : {x // x ∈ S.activeSet} => S.siteU i.1) = 0 := funext fun i => hU i.1 i.2
  have ht1 : S.t ≤ 1 := htt.trans ((min_le_left _ _).trans ht₀1)
  have hKt : 4 * K * S.t ≤ 1 := by
    have h := htt.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hb : 0 < 2 * S.t ^ (5000 : ℕ) := by positivity
  have hlog : Real.log (2 / S.t) ≤ 2 / S.t := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hKb : K * Real.log (2 / S.t) * (2 * S.t ^ (5000 : ℕ)) ≤ 1 := by
    have h2 : S.t ^ (4998 : ℕ) ≤ 1 := pow_le_one₀ ht.le ht1
    have h3 : S.t ^ (5000 : ℕ) = S.t ^ (4998 : ℕ) * S.t ^ 2 := pow_add S.t 4998 2
    calc K * Real.log (2 / S.t) * (2 * S.t ^ (5000 : ℕ)) ≤ K * (2 / S.t) * (2 * S.t ^ (5000 : ℕ)) := by gcongr
      _ = (4 * K * S.t) * S.t ^ (4998 : ℕ) := by
          rw [h3]; generalize S.t ^ (4998 : ℕ) = y; field_simp; ring
      _ ≤ 1 * 1 := mul_le_mul hKt h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have I := H L hL S ht hℓ hTT c_r A_min M_G M_A M_a M_r ρ C_met le_rfl hMr le_rfl le_rfl le_rfl le_rfl le_rfl
    (le_max_left _ _) le_rfl (htt.trans (min_le_left _ _)) hc hmet _ hb hKb
    (by rw [h0, norm_zero, mul_zero]; exact hb.le)
  have h := ((stage_reset_ball_spec hL S ht hℓ hTT hc I).2 w hw hroot).1
  rw [h0, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.1 h

/-! ## Continuity of the root -/

section Cont

variable {L : ℕ} [NeZero L]

/-- The state `S` at the energy `E` with the records `w`. -/
def atR (S : GlobalStageState L) (E : ℝ) (w : {i // i ∈ S.activeSet} → ℂ) : GlobalStageState L :=
  { updateActiveR S w w with E := E }

/-- The same clock and the same discrete data. -/
structure SameData (S S' : GlobalStageState L) : Prop where
  t : S'.t = S.t
  kind : ∀ x, (S'.site x).kind = (S.site x).kind
  a : ∀ x, (S'.site x).a = (S.site x).a
  ell : ∀ x, (S'.site x).ℓ = (S.site x).ℓ

lemma SameData.active {S S' : GlobalStageState L} (h : SameData S S') : S'.activeSet = S.activeSet := by
  ext x; simp only [GlobalStageState.activeSet, Finset.mem_filter, h.kind x]

lemma mem_active_iff {S : GlobalStageState L} {x : Torus3D L} : x ∈ S.activeSet ↔ (S.site x).kind ≠ .terminal := by
  simp [GlobalStageState.activeSet]

/-- A state with the data of `S` is `atR S` at its own energy and records, for the operator. -/
lemma SameData.fullOp_eq {S S' : GlobalStageState L} (h : SameData S S') :
    S'.fullOp = (atR S S'.E fun i => (S'.site i.1).rExact).fullOp := by
  have hd : S'.physDiag = (atR S S'.E fun i => (S'.site i.1).rExact).physDiag := by
    funext x
    have e1 : ((atR S S'.E fun i => (S'.site i.1).rExact).site x).kind = (S.site x).kind := rfl
    have e2 : ((atR S S'.E fun i => (S'.site i.1).rExact).site x).a = (S.site x).a := rfl
    have e3 : (atR S S'.E fun i => (S'.site i.1).rExact).t = S.t := rfl
    unfold GlobalStageState.physDiag
    rw [e1, e2, e3, h.kind x, h.a x, h.t]
    by_cases hx : x ∈ S.activeSet
    · have e4 : ((atR S S'.E fun i => (S'.site i.1).rExact).site x).rExact = (S'.site x).rExact :=
        updateActiveR_rExact S (fun i => (S'.site i.1).rExact) (fun i => (S'.site i.1).rExact) x hx
      rw [e4]
    · rw [mem_active_iff, not_not] at hx
      rw [hx]
  unfold GlobalStageState.fullOp
  rw [hd]; rfl

lemma SameData.fullRes_eq {S S' : GlobalStageState L} (h : SameData S S') :
    S'.fullRes = (atR S S'.E fun i => (S'.site i.1).rExact).fullRes := by
  unfold GlobalStageState.fullRes; rw [h.fullOp_eq]

lemma SameData.siteU_eq {S S' : GlobalStageState L} (h : SameData S S') {i : Torus3D L} (hi : i ∈ S.activeSet) :
    S'.siteU i = (atR S S'.E fun i => (S'.site i.1).rExact).siteU i := by
  have e1 : ((atR S S'.E fun i => (S'.site i.1).rExact).site i).kind = (S.site i).kind := rfl
  have e2 : ((atR S S'.E fun i => (S'.site i.1).rExact).site i).a = (S.site i).a := rfl
  have e3 : (atR S S'.E fun i => (S'.site i.1).rExact).t = S.t := rfl
  have e5 : ((atR S S'.E fun i => (S'.site i.1).rExact).site i).ℓ = (S.site i).ℓ := rfl
  have e4 : ((atR S S'.E fun i => (S'.site i.1).rExact).site i).rExact = (S'.site i).rExact :=
    updateActiveR_rExact S (fun i => (S'.site i.1).rExact) (fun i => (S'.site i.1).rExact) i hi
  unfold GlobalStageState.siteU
  rw [e1, e2, e3, e4, e5, ← h.fullRes_eq, h.kind i, h.a i, h.ell i, h.t]

lemma continuous_atR_rExact (S : GlobalStageState L) (x : Torus3D L) :
    Continuous fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => ((atR S p.1 p.2).site x).rExact := by
  by_cases hx : x ∈ S.activeSet
  · have e : (fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => ((atR S p.1 p.2).site x).rExact) = fun p => p.2 ⟨x, hx⟩ :=
      funext fun p => updateActiveR_rExact S p.2 p.2 x hx
    rw [e]; exact (continuous_apply _).comp continuous_snd
  · have e : (fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => ((atR S p.1 p.2).site x).rExact) =
        fun _ => (S.site x).rExact := funext fun p => dite_eq_right hx
    rw [e]; exact continuous_const

lemma continuous_atR_fullOp (S : GlobalStageState L) :
    Continuous fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => (atR S p.1 p.2).fullOp := by
  have hd : Continuous fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => (atR S p.1 p.2).physDiag := by
    refine continuous_pi fun x => ?_
    have hr := continuous_atR_rExact S x
    unfold GlobalStageState.physDiag
    change Continuous fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => match (S.site x).kind with
      | .terminal => ((S.site x).a : ℂ)
      | _ => ((S.site x).a : ℂ) - (S.t : ℂ) * ((atR S p.1 p.2).site x).rExact
    cases (S.site x).kind
    · exact continuous_const.sub (continuous_const.mul hr)
    · exact continuous_const.sub (continuous_const.mul hr)
    · exact continuous_const
  unfold GlobalStageState.fullOp
  exact (continuous_const.add hd.matrix_diagonal).sub
    ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)

lemma continuousAt_inv {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] {M : X → Matrix ι ι ℂ} {x : X}
    (hM : ContinuousAt M x) (h : IsUnit (M x).det) : ContinuousAt (fun y => (M y)⁻¹) x := by
  have e : (fun y => (M y)⁻¹) = fun y => ((M y).det)⁻¹ • (M y).adjugate :=
    funext fun y => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have h1 : ContinuousAt (fun y => (M y).det) x :=
    (Continuous.matrix_det (continuous_id (X := Matrix ι ι ℂ))).continuousAt.comp hM
  have h2 : ContinuousAt (fun y => (M y).adjugate) x :=
    (Continuous.matrix_adjugate (continuous_id (X := Matrix ι ι ℂ))).continuousAt.comp hM
  exact (h1.inv₀ h.ne_zero).smul h2

/-- The inverse is jointly continuous where the records have positive imaginary parts. -/
lemma continuousAt_atR_fullRes (hL : 3 ≤ L) (S : GlobalStageState L) (ht : 0 < S.t)
    (hℓ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (hTT : IsUnit (termBlockReal S).det)
    (w : {i // i ∈ S.activeSet} → ℂ) (hw : ∀ i, 0 < (w i).im) :
    ContinuousAt (fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => (atR S p.1 p.2).fullRes) (S.E, w) := by
  have hb := (updateActiveR_schur_bridge hL S ht hℓ hTT w w hw).1
  exact continuousAt_inv (continuous_atR_fullOp S).continuousAt (Matrix.isUnit_det_of_right_inverse hb)

lemma continuousAt_atR_siteU (hL : 3 ≤ L) (S : GlobalStageState L) (ht : 0 < S.t)
    (hℓ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (hTT : IsUnit (termBlockReal S).det)
    (w : {i // i ∈ S.activeSet} → ℂ) (hw : ∀ i, 0 < (w i).im) (i : Torus3D L) :
    ContinuousAt (fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => (atR S p.1 p.2).siteU i) (S.E, w) := by
  have hG : ContinuousAt (fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => (atR S p.1 p.2).fullRes i i) (S.E, w) :=
    (continuous_apply_apply (ρ := fun _ _ => ℂ) i i).continuousAt.comp (continuousAt_atR_fullRes hL S ht hℓ hTT w hw)
  have hr := (continuous_atR_rExact S i).continuousAt (x := (S.E, w))
  unfold GlobalStageState.siteU
  change ContinuousAt (fun p : ℝ × ({i // i ∈ S.activeSet} → ℂ) => if (S.site i).kind = .coupled then
    Replay.U_coupled (S.site i).a S.t ((atR S p.1 p.2).site i).rExact ((atR S p.1 p.2).fullRes i i) else
    Replay.U_aux (S.site i).ℓ ((atR S p.1 p.2).site i).rExact ((atR S p.1 p.2).fullRes i i)) (S.E, w)
  split_ifs
  · unfold Replay.U_coupled Replay.A_coupled
    exact (((continuousAt_const.add (continuousAt_const.mul hr)).sub (continuousAt_const.mul (hr.pow 2))).mul hG).sub hr
  · unfold Replay.U_aux
    exact (continuousAt_const.mul hG).sub (hr.div_const _)

/-- **The exact records are continuous** at `E₀`: near `E₀` the discrete data and the stored records are constant, the
exact records solve `U = 0` within `δ` of the stored ones, and at `E₀` there is only one root within `2 δ`. -/
theorem tendsto_rExact (hL : 3 ≤ L) {st : ℝ → GlobalStageState L} {E₀ δ : ℝ} (hE₀ : (st E₀).E = E₀)
    (hE : ∀ᶠ E in 𝓝 E₀, (st E).E = E) (hD : ∀ᶠ E in 𝓝 E₀, SameData (st E₀) (st E))
    (hS : ∀ᶠ E in 𝓝 E₀, ∀ i, ((st E).site i).rStored = ((st E₀).site i).rStored)
    (hP : ∀ᶠ E in 𝓝 E₀, ∀ i ∈ (st E).activeSet, ‖((st E).site i).rStored - ((st E).site i).rExact‖ ≤ δ)
    (hU : ∀ᶠ E in 𝓝 E₀, ∀ i ∈ (st E).activeSet, (st E).siteU i = 0) (ht : 0 < (st E₀).t)
    (hℓ : ∀ i ∈ (st E₀).activeSet, 0 < ((st E₀).site i).ℓ) (hTT : IsUnit (termBlockReal (st E₀)).det)
    (hδ0 : 0 ≤ δ) (him : ∀ i ∈ (st E₀).activeSet, 2 * δ < ((st E₀).site i).rExact.im)
    (huniq : ∀ w : {i // i ∈ (st E₀).activeSet} → ℂ, ‖w‖ ≤ 2 * δ →
      (stageResetParams (st E₀) ht hℓ hTT).siteU ((fun i => ((st E₀).site i.1).rExact) + w) = 0 → w = 0) :
    Tendsto (fun E => fun i : {i // i ∈ (st E₀).activeSet} => ((st E).site i.1).rExact) (𝓝 E₀)
      (𝓝 fun i => ((st E₀).site i.1).rExact) := by
  have hmem : ∀ᶠ E in 𝓝 E₀, (fun i : {i // i ∈ (st E₀).activeSet} => ((st E).site i.1).rExact) ∈
      Metric.closedBall (fun i => ((st E₀).site i.1).rStored) δ := by
    filter_upwards [hD, hS, hP] with E d s p
    rw [mem_closedBall_iff_norm]
    refine (pi_norm_le_iff_of_nonneg hδ0).2 fun i => ?_
    have h := p i.1 (by rw [d.active]; exact i.2)
    rw [s i.1, norm_sub_rev] at h
    exact h
  have h00 := hmem.self_of_nhds
  generalize st E₀ = S at *
  obtain ⟨rS, hrS⟩ : ∃ rS : {i // i ∈ S.activeSet} → ℂ, rS = fun i => (S.site i.1).rStored := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ r0 : {i // i ∈ S.activeSet} → ℂ, r0 = fun i => (S.site i.1).rExact := ⟨_, rfl⟩
  rw [← hrS] at hmem h00
  rw [← hr0] at h00 huniq ⊢
  refine (isCompact_closedBall rS δ).tendsto_nhds_of_unique_mapClusterPt hmem fun w hw hcl => ?_
  have hdist : ‖w - r0‖ ≤ 2 * δ := by
    rw [mem_closedBall_iff_norm] at hw h00
    calc ‖w - r0‖ = ‖(w - rS) - (r0 - rS)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have hwim : ∀ i, 0 < (w i).im := fun i => by
    have h1 := (Complex.abs_im_le_norm ((w - r0) i)).trans ((norm_le_pi_norm (w - r0) i).trans hdist)
    have h2 := (abs_le.1 h1).1
    have h3 : ((w - r0) i).im = (w i).im - (S.site i.1).rExact.im := by rw [hr0]; rfl
    have h4 := him i.1 i.2
    linarith
  obtain ⟨F, hF, hFw⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hroot : ∀ i ∈ S.activeSet, (atR S S.E w).siteU i = 0 := fun i hi => by
    have h1 : Tendsto (fun E => (E, fun i : {i // i ∈ S.activeSet} => ((st E).site i.1).rExact)) (F : Filter ℝ)
        (𝓝 (S.E, w)) := by
      rw [hE₀, nhds_prod_eq]
      exact (tendsto_id'.2 hF).prodMk hFw
    have h2 := (continuousAt_atR_siteU hL S ht hℓ hTT w hwim i).tendsto.comp h1
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (hF ?_))
    filter_upwards [hD, hU, hE] with E d u e
    have h3 := u i (by rw [d.active]; exact hi)
    rw [d.siteU_eq hi, e] at h3
    exact h3.symm
  have hbr := (updateActiveR_schur_bridge hL S ht hℓ hTT w w hwim).2.2.2.2.1
  have hz := huniq (w - r0) hdist (by
    rw [add_sub_cancel]
    funext i
    rw [← hbr i]
    exact hroot i.1 i.2)
  exact sub_eq_zero.1 hz

end Cont

/-! ## Families of states -/

section Fam

variable {L : ℕ} [NeZero L]

/-- **The exact records depend continuously on the energy on `S`.** The record of a terminal site has no meaning for the
operator and is replaced by zero. -/
structure ExactCont (st : ℝ → GlobalStageState L) (S : Set ℝ) : Prop where
  active : ∀ i, ∀ E ∈ S, ∀ᶠ e in 𝓝 E, (i ∈ (st e).activeSet ↔ i ∈ (st E).activeSet)
  r : ∀ i, ContinuousOn (fun E => if i ∈ (st E).activeSet then ((st E).site i).rExact else 0) S
  A : ∀ i, ContinuousOn (fun E => (st E).siteA i) S
  g : ∀ i j, ContinuousOn (fun E => (st E).fullRes i j) S

/-- **The exact records, extended by zero off `S`, are Borel functions of the energy.** -/
structure ExactMeas (st : ℝ → GlobalStageState L) (S : Set ℝ) : Prop where
  set : MeasurableSet S
  active : ∀ i, MeasurableSet {E | E ∈ S ∧ i ∈ (st E).activeSet}
  r : ∀ i, Measurable (S.indicator fun E => if i ∈ (st E).activeSet then ((st E).site i).rExact else 0)
  A : ∀ i, Measurable (S.indicator fun E => (st E).siteA i)
  g : ∀ i j, Measurable (S.indicator fun E => (st E).fullRes i j)

lemma ExactCont.mono {st : ℝ → GlobalStageState L} {S S' : Set ℝ} (h : ExactCont st S) (hS : S' ⊆ S) :
    ExactCont st S' :=
  ⟨fun i E hE => h.active i E (hS hE), fun i => (h.r i).mono hS, fun i => (h.A i).mono hS, fun i j => (h.g i j).mono hS⟩

lemma measurable_indicator_of_cont {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℂ} (hf : ContinuousOn f S) :
    Measurable (S.indicator f) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hf.measurable_piecewise continuousOn_const hS

theorem ExactCont.meas {st : ℝ → GlobalStageState L} {S : Set ℝ} (h : ExactCont st S) (hS : IsOpen S) :
    ExactMeas st S := by
  refine ⟨hS.measurableSet, fun i => ?_, fun i => measurable_indicator_of_cont hS.measurableSet (h.r i),
    fun i => measurable_indicator_of_cont hS.measurableSet (h.A i),
    fun i j => measurable_indicator_of_cont hS.measurableSet (h.g i j)⟩
  refine IsOpen.measurableSet (isOpen_iff_mem_nhds.2 fun E hE => ?_)
  filter_upwards [hS.mem_nhds hE.1, h.active i E hE.1] with e h1 h2
  exact ⟨h1, h2.2 hE.2⟩

open Classical in
/-- The record of the state on `S`, the zero record off `S`. -/
def recOn (st : ℝ → GlobalStageState L) (S : Set ℝ) (E : ℝ) : Diffu.StageRec L :=
  if E ∈ S then recOf (st E) else ⟨∅, 0, 0, 0⟩

lemma recOn_of_mem {st : ℝ → GlobalStageState L} {S : Set ℝ} {E : ℝ} (hE : E ∈ S) : recOn st S E = recOf (st E) :=
  ite_eq_left hE

/-- **The record is measurable in the energy.** -/
theorem ExactMeas.recMeas {st : ℝ → GlobalStageState L} {S : Set ℝ} (h : ExactMeas st S) : RecMeas (recOn st S) := by
  classical
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · have e : {E | x ∈ (recOn st S E).D} = {E | E ∈ S ∧ x ∈ (st E).activeSet} := by
      ext E
      by_cases hE : E ∈ S
      · simp only [mem_ofPred_eq, recOn_of_mem hE, recOf, hE, true_and]
      · simp [recOn, hE]
    rw [e]; exact h.active x
  · have e : (fun E => (recOn st S E).a x) = {E | E ∈ S ∧ x ∈ (st E).activeSet}.indicator
        fun E => ‖S.indicator (fun E => (st E).siteA x) E‖ := by
      funext E
      by_cases hE : E ∈ S <;> by_cases hx : x ∈ (st E).activeSet <;> simp [recOn, recOf, hE, hx]
    rw [e]; exact (h.A x).norm.indicator (h.active x)
  · have e : (fun E => (recOn st S E).d x) =
        fun E => (S.indicator (fun E => if x ∈ (st E).activeSet then ((st E).site x).rExact else 0) E).im := by
      funext E
      by_cases hE : E ∈ S <;> by_cases hx : x ∈ (st E).activeSet <;> simp [recOn, recOf, hE, hx]
    rw [e]; exact Complex.measurable_im.comp (h.r x)
  · have e : (fun E => (recOn st S E).g x y) =
        ({E | E ∈ S ∧ x ∈ (st E).activeSet} ∩ {E | E ∈ S ∧ y ∈ (st E).activeSet}).indicator
          (S.indicator fun E => (st E).fullRes x y) := by
      funext E
      by_cases hE : E ∈ S <;> by_cases hx : x ∈ (st E).activeSet <;> by_cases hy : y ∈ (st E).activeSet <;>
        simp [recOn, recOf, hE, hx, hy]
    rw [e]; exact (h.g x y).indicator ((h.active x).inter (h.active y))

lemma eventually_sameCell {C : Finset ℝ} {E : ℝ} (hE : E ∉ C) : ∀ᶠ e in 𝓝 E, Replay.sameCell C E e := by
  unfold Replay.sameCell
  refine (Finset.eventually_all C).2 fun c hc => ?_
  rcases lt_or_gt_of_ne (fun h : c = E => hE (h ▸ hc)) with h | h
  · filter_upwards [lt_mem_nhds h] with e he
    exact ⟨fun _ => he, fun _ => h⟩
  · filter_upwards [gt_mem_nhds h] with e he
    exact ⟨fun h1 => absurd h1 h.not_gt, fun h1 => absurd h1 he.not_gt⟩

variable {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type}

/-- **Continuity for a regular family of legal states.** `t₀` is the threshold of `exists_unique_root`. -/
theorem exactCont_of_regular {t₀ : ℝ} (huniq : ∀ (L : ℕ) [NeZero L] (_ : 3 ≤ L) (S : GlobalStageState L)
      (ht : 0 < S.t) (hℓ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (hTT : IsUnit (termBlockReal S).det), S.t ≤ t₀ →
      ResetCoords S P.c_r P.c_A (diagC P) P.C_A P.M_aux P.C_r P.ρ_shift →
      (∀ x y : Torus3D L, (ResetGeom.torusL1Dist L x y : ℝ) / 2 - P.C_met * S.t ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist L S.terminalSet x y) →
      (∀ i ∈ S.activeSet, S.siteU i = 0) →
      ∀ w : {i // i ∈ S.activeSet} → ℂ, ‖w‖ ≤ 2 * S.t ^ (5000 : ℕ) →
        (stageResetParams S ht hℓ hTT).siteU ((fun i => (S.site i.1).rExact) + w) = 0 → w = 0)
    {n : ℕ} {ω : FullOmega H.L H.m X V} {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ}
    (hreg : Multiscale.MasterRepair3.FamRegular n ω st cuts)
    (hleg : ∀ E ∈ Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
      LegalStageBoundary P H (fullOmegaTrueSign ω) (st E) ∧ (st E).t = H.clock n)
    (hTT : ∀ E ∈ Ioo P.u P.v, E ∉ (cuts : Set ℝ) → IsUnit (termBlockReal (st E)).det)
    (htt : H.clock n ≤ t₀) (hsm : 2 * H.clock n ^ (5000 : ℕ) < P.c_r) :
    ExactCont st (Ioo P.u P.v \ (cuts : Set ℝ)) := by
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hopen : IsOpen (Ioo P.u P.v \ (cuts : Set ℝ)) := isOpen_Ioo.sdiff cuts.finite_toSet.isClosed
  -- the local data at one energy
  have key : ∀ E₀ ∈ Ioo P.u P.v \ (cuts : Set ℝ), (∀ᶠ E in 𝓝 E₀, SameData (st E₀) (st E)) ∧
      (∀ᶠ E in 𝓝 E₀, (st E).E = E) ∧
      ContinuousAt (fun E => fun i : {i // i ∈ (st E₀).activeSet} => ((st E).site i.1).rExact) E₀ := by
    intro E₀ hE₀
    have hin : ∀ᶠ E in 𝓝 E₀, E ∈ Ioo P.u P.v \ (cuts : Set ℝ) := hopen.mem_nhds hE₀
    have hcell := eventually_sameCell (C := cuts) (E := E₀) (by exact_mod_cast hE₀.2)
    obtain ⟨l0, lt0⟩ := hleg E₀ hE₀.1 hE₀.2
    have hD : ∀ᶠ E in 𝓝 E₀, SameData (st E₀) (st E) := by
      filter_upwards [hin, hcell] with E h1 h2
      have h3 := GapLoc.sameCell_symm' h2
      exact ⟨by rw [(hleg E h1.1 h1.2).2, lt0], hreg.kind_const E h1.1 E₀ hE₀.1 h3, hreg.a_const E h1.1 E₀ hE₀.1 h3,
        hreg.ell_const E h1.1 E₀ hE₀.1 h3⟩
    have hE : ∀ᶠ E in 𝓝 E₀, (st E).E = E := by
      filter_upwards [hin] with E h1 using hreg.energy E h1.1 h1.2
    have ht : 0 < (st E₀).t := by rw [lt0]; exact H.clock_pos n
    have hℓ : ∀ i ∈ (st E₀).activeSet, 0 < ((st E₀).site i).ℓ := fun i hi =>
      P.hcell_pos.trans_le (l0.ell_bounds i hi).1
    refine ⟨hD, hE, ?_⟩
    refine tendsto_rExact (δ := H.clock n ^ (5000 : ℕ)) hL3 (hreg.energy E₀ hE₀.1 hE₀.2) hE hD ?_ ?_ ?_ ht hℓ
      (hTT E₀ hE₀.1 hE₀.2) (pow_nonneg (H.clock_pos n).le _)
      (fun i hi => hsm.trans_le (l0.r_bounds i hi).1) fun w hw => ?_
    · filter_upwards [hin, hcell] with E h1 h2 i
      exact hreg.stored_const E h1.1 E₀ hE₀.1 (GapLoc.sameCell_symm' h2) i
    · filter_upwards [hin] with E h1 i hi
      have h := (hleg E h1.1 h1.2).1.stored_prec i hi
      rwa [(hleg E h1.1 h1.2).2] at h
    · filter_upwards [hin] with E h1 i hi using (hleg E h1.1 h1.2).1.exact_reset i hi
    · exact huniq H.L hL3 (st E₀) ht hℓ (hTT E₀ hE₀.1 hE₀.2) (lt0.le.trans htt)
        (GapCCore.resetCoords_of_legal l0) l0.collapsed_metric l0.exact_reset w (by rw [lt0]; exact hw)
  refine ⟨fun i E₀ hE₀ => ?_, fun i E₀ hE₀ => ?_, fun i E₀ hE₀ => ?_, fun i j E₀ hE₀ => ?_⟩
  · filter_upwards [(key E₀ hE₀).1] with e d
    rw [d.active]
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨hD, -, hr⟩ := key E₀ hE₀
    by_cases hi : i ∈ (st E₀).activeSet
    · refine ((continuous_apply (⟨i, hi⟩ : {i // i ∈ (st E₀).activeSet})).continuousAt.comp hr).congr ?_
      filter_upwards [hD] with E d
      rw [d.active, ite_eq_left hi]; rfl
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hD] with E d
      rw [d.active, ite_eq_right hi]
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨hD, -, hr⟩ := key E₀ hE₀
    by_cases hk : ((st E₀).site i).kind = .coupled
    · have hi : i ∈ (st E₀).activeSet := mem_active_iff.2 (by rw [hk]; exact fun h => by cases h)
      have hri : ContinuousAt (fun E => ((st E).site i).rExact) E₀ :=
        (continuous_apply (⟨i, hi⟩ : {i // i ∈ (st E₀).activeSet})).continuousAt.comp hr
      have hc : ContinuousAt (fun E => Replay.A_coupled ((st E₀).site i).a (st E₀).t ((st E).site i).rExact) E₀ := by
        unfold Replay.A_coupled
        exact (continuousAt_const.add (continuousAt_const.mul hri)).sub (continuousAt_const.mul (hri.pow 2))
      refine hc.congr ?_
      filter_upwards [hD] with E d
      unfold GlobalStageState.siteA
      rw [d.kind i, d.a i, d.t, ite_eq_left hk]
    · refine (continuousAt_const (y := ((((st E₀).site i).ℓ : ℝ) : ℂ))).congr ?_
      filter_upwards [hD] with E d
      unfold GlobalStageState.siteA
      rw [d.kind i, d.ell i, ite_eq_right hk]
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨hD, hE, hr⟩ := key E₀ hE₀
    obtain ⟨l0, lt0⟩ := hleg E₀ hE₀.1 hE₀.2
    have ht : 0 < (st E₀).t := by rw [lt0]; exact H.clock_pos n
    have h1 : ContinuousAt (fun E => (E, fun i : {i // i ∈ (st E₀).activeSet} => ((st E).site i.1).rExact)) E₀ :=
      continuousAt_id.prodMk hr
    have hE0 := hreg.energy E₀ hE₀.1 hE₀.2
    have h2 := continuousAt_atR_fullRes hL3 (st E₀) ht (fun i hi => P.hcell_pos.trans_le (l0.ell_bounds i hi).1)
      (hTT E₀ hE₀.1 hE₀.2) (fun i => ((st E₀).site i.1).rExact)
      fun i => P.hcr_pos.trans_le (l0.r_bounds i.1 i.2).1
    rw [hE0] at h2
    have h3 : ContinuousAt (fun E => (atR (st E₀) E fun i => ((st E).site i.1).rExact).fullRes) E₀ :=
      ContinuousAt.comp (f := fun E => (E, fun i : {i // i ∈ (st E₀).activeSet} => ((st E).site i.1).rExact)) h2 h1
    refine ((continuous_apply_apply (ρ := fun _ _ => ℂ) i j).continuousAt.comp h3).congr ?_
    filter_upwards [hD, hE] with E d e
    rw [d.fullRes_eq, e]; rfl

end Fam

/-! ## The finished run -/

section Run

variable {a b : ℝ}

lemma HalfView.term {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} {z : Hz k} {ω : z.Om} {n : ℕ}
    {mid N : GlobalStageState z.H.L} (h : HalfView z ω n mid N) (hm : IsUnit (termBlockReal mid).det) :
    IsUnit (termBlockReal N).det := by
  cases h with
  | noclear => exact hm
  | clear V F hcl R hTT zz rs hz => exact hTT

/-- The first reset does not touch the terminal block. -/
lemma execNext_term {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} (D : ExecDataM P H X V)
    (ω : FullOmega H.L H.m X V) (s : Fin H.m) (st : ℝ → GlobalStageState H.L) (E : ℝ)
    (h : IsUnit (termBlockReal (execSweepStateM D ω s st E)).det) :
    IsUnit (termBlockReal (execNextM D ω s st E)).det := h

lemma StageView.term {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I}
    {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} {E : ℝ}
    {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N) (L : LocalRow z T) (hE : E ∈ Ioo z.P.u z.P.v) :
    IsUnit (termBlockReal N).det := by
  have hin := V.buf
  have hD : RunLocOK (RL3 z T) z.P.u z.P.v := schedRunLocOK _ _ _ _ L.ok z.S0
  have hTT := termBlock_storedExec (rad := (stdRad z.H k.Kr ·.val)) hD hin.2.rest.1 hE
    (hin.1.2.energy E hE (mem_execCuts_of_prev V.off)) V.off
  exact V.half.term (execNext_term _ _ _ _ _ hTT)

/-- **The exact records of the finished run are continuous in the energy off its cuts**, for every sample and at every
stage boundary. -/
def FinExact {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (k : Consts3 ha hab hb) : Prop :=
  ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T)
    (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m),
    ExactCont (run3 L h1 h2 h3 h4 h5 G ω n hn).state
      (Ioo z.P.u z.P.v \ ((run3 L h1 h2 h3 h4 h5 G ω n hn).cuts : Set ℝ))

/-- **`FinExact` below a clock threshold** which depends on the band and on `q` only. -/
theorem exists_finExact (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → (∀ (z : Hz k) s, z.H.clock s ≤ t₀) → FinExact k := by
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num) with hP₀
  obtain ⟨t₁, h1, h11, H⟩ := exists_unique_root P₀.c_r P₀.c_A (diagC P₀) P₀.C_A P₀.M_aux P₀.C_r P₀.ρ_shift P₀.C_met
    P₀.hcr_pos P₀.hcA_pos (P₀.hcA_pos.le.trans P₀.hcA_le) P₀.hMaux_pos.le P₀.hcr_le P₀.hρ_lt1
  have hc := P₀.hcr_pos
  refine ⟨min t₁ (P₀.c_r / 4), by positivity, fun k eq hz => ?_⟩
  subst eq
  intro z T L r1 r2 r3 r4 r5 G ω n hn
  have t0 := z.H.clock_pos n
  have t1 := z.H.clock_le_one n
  have htt := hz z n
  have hsm : 2 * z.H.clock n ^ (5000 : ℕ) < z.P.c_r := by
    have h2 : z.H.clock n ^ (5000 : ℕ) ≤ z.H.clock n := pow_le_of_le_one t0.le t1 (by norm_num)
    have h3 : z.H.clock n ≤ z.P.c_r / 4 := htt.trans (min_le_right _ _)
    have h4 := z.P.hcr_pos
    linarith
  have hbuf := (run3 L r1 r2 r3 r4 r5 G ω n hn).buf
  refine exactCont_of_regular (P := z.P) (H := z.H) (t₀ := t₁) H hbuf.1.2 (fun E hE hc => ?_) (fun E hE hc => ?_)
    (htt.trans (min_le_left _ _)) hsm
  · have h := (hbuf.1.1 E hE hc).1.buf
    exact ⟨h.legal, by rw [h.legal.t_eq, h.stage_eq]⟩
  · cases n with
    | zero =>
      have h : (initStageState z.P z.H z.S0 E).terminalSet = ∅ := by
        simp [GlobalStageState.terminalSet, initStageState]
      have h' : IsEmpty {i // i ∈ (initStageState z.P z.H z.S0 E).terminalSet} := by rw [h]; infer_instance
      have h2 : IsUnit (termBlockReal (initStageState z.P z.H z.S0 E)).det := by
        rw [Matrix.det_isEmpty]; exact isUnit_one
      exact h2
    | succ m => exact (run_stageView L r1 r2 r3 r4 r5 G ω m hn hE hc).term L hE

/-- **One choice of constants with all rows, the tails and the continuity of the exact records.** -/
theorem exists_exactRows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ Ct : ℝ → ℝ, (∀ q, 1 ≤ Ct q) ∧ ∀ {q₁ τ : ℝ}, q₁ < 1 → 0 < τ →
      ∀ (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop), (∀ q x y z w, 0 < ℓ q x y z w) →
        (∀ q x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex q x y z w t) →
        ∃ c : Consts4 ha hab hb, q₁ ≤ c.k.q ∧ c.k.Cin = 2 * stage0Csp ∧ c.C_pre = cPre4 a b 1 (2 * stage0Csp) ∧
          (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
            ∀ s, Ex c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) ∧
          ViolRows c ∧ FinR2 c.k ∧ FinR8 c.k ∧ FinR9 c.k ∧ FinTail (Ct c.k.q) c.k ∧ FinExact c.k := by
  have key : ∀ q : ℝ, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (_ : 3 / 4 < q) (_ : q < 1) (k : Consts3 ha hab hb), k.q = q →
      (∀ (z : Hz k) s, z.H.clock s ≤ t₀) → FinExact k := fun q => by
    by_cases h : 3 / 4 < q ∧ q < 1
    · obtain ⟨t₀, h1, h2⟩ := exists_finExact ha hab hb q h.1 h.2
      exact ⟨t₀, h1, fun _ _ => h2⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose t₀ p1 p2 using key
  obtain ⟨Ct, d1, d2⟩ := exists_tailRows ha hab hb
  refine ⟨Ct, d1, fun {q₁ τ} hq₁ hτ ℓ Ex hℓ hEx => ?_⟩
  obtain ⟨c, c1, c2, c3, c4, V, r2, r8, r9, rt⟩ := d2 hq₁ hτ ℓ (fun q x y z w t => t ≤ t₀ q ∧ Ex q x y z w t) hℓ
    fun q x y z w => (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (p1 q))).and (hEx q x y z w)
  exact ⟨c, c1, c2, c3, fun z => ⟨(c4 z).1, (c4 z).2.1, fun s => ((c4 z).2.2 s).2⟩, V, r2, r8, r9, rt,
    p2 c.k.q c.k.hq_lo c.k.hq_lt1 c.k rfl fun z s => ((c4 z).2.2 s).1⟩

variable {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- **Measurability off the finite set `excE`**, for every sample and at every stage boundary. For `E` in the band and
off `excE` the measurable functions of `ExactMeas` are the exact records (`Set.indicator_of_mem`). -/
theorem run_exactMeas (V : ViolRows c) (hF : FinExact c.k) (z : Hz c.k)
    {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G₀ : DagRow z (stdT c.k c.D z) N n₀) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (ω : z.Om)
    (n : ℕ) (hn : n ≤ z.H.m) :
    ExactCont (runOf (V.rows z) G ω n hn).state (Ioo z.P.u z.P.v \ (excE V z G₀ G : Set ℝ)) ∧
      ExactMeas (runOf (V.rows z) G ω n hn).state (Ioo z.P.u z.P.v \ (excE V z G₀ G : Set ℝ)) := by
  have h1 : ExactCont (runOf (V.rows z) G ω n hn).state (Ioo z.P.u z.P.v \ (excE V z G₀ G : Set ℝ)) :=
    (hF z (stdT c.k c.D z) (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
      ω n hn).mono fun E hE => ⟨hE.1, excE_cuts V z G₀ G (by exact_mod_cast hE.2) ω n hn⟩
  exact ⟨h1, h1.meas (isOpen_Ioo.sdiff (excE V z G₀ G).finite_toSet.isClosed)⟩

/-- **The records of the run are measurable in the energy**, in the form used for majorants: `recOn` is measurable on
the whole line and is the record of the run in the band off `excE`. -/
theorem run_recMeas (V : ViolRows c) (hF : FinExact c.k) (z : Hz c.k)
    {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G₀ : DagRow z (stdT c.k c.D z) N n₀) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (ω : z.Om)
    (n : ℕ) (hn : n ≤ z.H.m) :
    ∃ r : ℝ → Diffu.StageRec z.H.L, RecMeas r ∧ ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G →
      r E = recOf ((runOf (V.rows z) G ω n hn).state E) :=
  ⟨_, (run_exactMeas V hF z G₀ G ω n hn).2.recMeas, fun _ hE hx => recOn_of_mem ⟨hE, by exact_mod_cast hx⟩⟩

end Run

end

end Anderson3D.AugSweep
