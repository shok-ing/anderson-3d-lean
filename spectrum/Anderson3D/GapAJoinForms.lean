import Anderson3D.GapALegalFormLegal
import Anderson3D.MasterRepair3Room
import Anderson3D.Buf0Final

/-!
# The forms and the shifted cap at the sweep end, from the per-tile records

* `activeK_transpose`, `activeF_symm`: symmetry of the entering kernel.
* `portWeight_box`: `p_i⁻²` lies between the buffered broad constants (`hp_broad` of
  `mid_forms_of_hX`), for the numeric conditions `WeightRoom`, which hold for the multiscale parameters
  (`weightRoom_multiscale`).
* `EnergyRecords`, `KernelRecords`: the per-tile records of the form side.
* `forms_sweepEnd`, `cap_sweepEnd`: sharp and broad form and the shifted cap at the sweep end.
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal Anderson3D.Buf0
open Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.Multiscale
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.GapCForm
open AndersonTools TrialUpdates

noncomputable section

/-! ## 1. Symmetry -/

theorem activeK_transpose {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L)
    (hinv : st.fullRes * st.fullOp = 1) : st.activeKᵀ = st.activeK := by
  have hG := fullRes_transpose hL st hinv
  ext i j
  rw [Matrix.transpose_apply]
  unfold GlobalStageState.activeK
  by_cases h : i = j
  · subst h; rfl
  · have h1 : st.fullRes j.1 i.1 = st.fullRes i.1 j.1 := congrFun (congrFun hG i.1) j.1
    rw [ite_eq_right h, ite_eq_right (Ne.symm h), h1]; ring

theorem activeF_symm {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L)
    (hinv : st.fullRes * st.fullOp = 1) (i j : {i // i ∈ st.activeSet}) :
    st.activeF i j = st.activeF j i := by
  unfold GlobalStageState.activeF
  rw [show st.activeK i j = st.activeK j i from
    congrFun (congrFun (activeK_transpose hL st hinv) j) i]

/-! ## 2. The port weights -/

/-- Numeric room between the coordinate caps and the broad constants. -/
structure WeightRoom (P : ScaleParams) : Prop where
  lo : P.C_r ^ 2 * stage0CbroadLo (bandDelta P.u P.v) ≤ 1 / 4
  hi : P.C_A ^ 2 ≤ P.c_r ^ 2 * stage0CbroadHi (bandDelta P.u P.v)
  cA : 1 / 2 ≤ P.c_A

/-- **`WeightRoom` for the multiscale parameters.** -/
theorem weightRoom_multiscale {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ)
    (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ : ℝ) (hσ0 : 0 < σ)
    (hσ_lt : σ < stage0SigmaThresh a b) :
    WeightRoom (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) := by
  set P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt with hP
  have hδ : 0 < bandDelta P.u P.v := bandDelta_pos P.hu_gt P.hv_lt
  have h1 : P.C_r = 4 * stage0MR := rfl
  have h2 : P.c_r = stage0mR (bandDelta P.u P.v) / 2 := rfl
  have h3 : P.C_A = 2 := rfl
  have h4 : P.c_A = 1 / 2 := rfl
  have hm := stage0mR_pos hδ
  have hm1 := stage0mR_le_one (bandDelta P.u P.v)
  have hc := stage0Clo_pos hδ
  have hc1 : stage0Clo (bandDelta P.u P.v) ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hpi := Real.pi_gt_three
  have hMR : (0 : ℝ) < stage0MR := by unfold stage0MR; norm_num
  refine ⟨?_, ?_, h4.ge⟩
  · rw [h1]
    have e : (4 * stage0MR) ^ 2 * stage0CbroadLo (bandDelta P.u P.v) =
        stage0mR (bandDelta P.u P.v) ^ 2 / (2 * Real.pi ^ 2) := by
      unfold stage0CbroadLo; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [h2, h3]
    have e : (stage0mR (bandDelta P.u P.v) / 2) ^ 2 * stage0CbroadHi (bandDelta P.u P.v) =
        stage0MR ^ 2 / stage0Clo (bandDelta P.u P.v) := by
      unfold stage0CbroadHi; field_simp; norm_num
    rw [e, le_div_iff₀ hc]; unfold stage0MR; nlinarith

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

/-- **`hp_broad`**: `p_i⁻²` against the broad constants of the buffers. -/
theorem portWeight_box (hW : WeightRoom P) (I : Incl P) (p : Profile) {η : Torus3D H.L → Bool}
    {st : GlobalStageState H.L} (hb : BufferedLegal P H (bufOf P H I p) s η st) :
    ∀ i ∈ st.activeSet, 0 < st.siteP i ∧
      (P.c_r / P.C_A) ^ 2 ≤ st.siteP i ^ 2 ∧
      (bufOf P H I p).c_broad s ≤ (st.siteP i)⁻¹ ^ 2 ∧
      (st.siteP i)⁻¹ ^ 2 ≤ (bufOf P H I p).C_broad s := by
  intro i hi
  obtain ⟨r1, r2, r3⟩ := hb.legal.r_bounds i hi
  obtain ⟨a1, a2, -⟩ := hb.legal.A_bounds i hi
  have hcr := P.hcr_pos
  have hcA := P.hcA_pos
  set A := ‖st.siteA i‖ with hA
  set r := (st.site i).rExact.im with hr
  have hA0 : 0 < A := hcA.trans_le a1
  have hr0 : 0 < r := hcr.trans_le r1
  have hCA0 : 0 < P.C_A := hA0.trans_le a2
  have hp : st.siteP i = r / A := rfl
  have hinv : (st.siteP i)⁻¹ ^ 2 = A ^ 2 / r ^ 2 := by rw [hp, inv_div, div_pow]
  have k1 : (bufOf P H I p).c_broad s ≤ stage0CbroadLo (bandDelta P.u P.v) :=
    lin_le_down I.hcbroad (p.pos s).le
  have k2 : stage0CbroadHi (bandDelta P.u P.v) ≤ (bufOf P H I p).C_broad s :=
    le_lin_up I.hCbroad (p.pos s).le
  have hlo0 := stage0CbroadLo_pos (bandDelta_pos P.hu_gt P.hv_lt)
  have hhi0 : 0 ≤ stage0CbroadHi (bandDelta P.u P.v) :=
    hlo0.le.trans (stage0Cbroad_le (bandDelta_pos P.hu_gt P.hv_lt))
  refine ⟨by rw [hp]; positivity, ?_, ?_, ?_⟩
  · rw [hp]
    exact pow_le_pow_left₀ (by positivity) (div_le_div₀ hr0.le r1 hA0 a2) 2
  · rw [hinv]
    refine k1.trans ((le_div_iff₀ (by positivity)).2 ?_)
    have h1 : r ^ 2 ≤ P.C_r ^ 2 := pow_le_pow_left₀ hr0.le r2 2
    have h2 := mul_le_mul_of_nonneg_left h1 hlo0.le
    have h3 := hW.lo
    have h4 := hW.cA
    nlinarith
  · rw [hinv]
    refine le_trans ((div_le_iff₀ (by positivity)).2 ?_) k2
    have h1 : P.c_r ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hcr.le r1 2
    have h2 : A ^ 2 ≤ P.C_A ^ 2 := pow_le_pow_left₀ hA0.le a2 2
    have h3 := mul_le_mul_of_nonneg_left h1 hhi0
    linarith [hW.hi]

/-! ## 3. The records of the tiles -/

/-- Form records of the tiles (hypotheses of `hX_rel_of_mass`), with total relative error `ε_L`. -/
def EnergyRecords (P : ScaleParams) {L : ℕ} [NeZero L] (st_in : GlobalStageState L) (n : ℕ)
    (Ms : ℕ → MassState L) (C_b m₀ ε_L : ℝ) : Prop :=
  ∃ (N M_ov : ℕ) (bd : ℕ → ℕ)
    (Qa : ℕ → Finset ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}))
    (Ra : ℕ → Finset (Torus3D L))
    (Fa : ℕ → (({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) → ℂ) →
      (Torus3D L → ℂ) → ℝ) (δ ε_a : ℝ),
    0 ≤ ε_a ∧ 0 ≤ δ ∧
    (portEnergy st_in.activeSet P.w P.q n Ms).TileForms portSiteOf (st_in.t0 * st_in.t) N bd Qa Ra
      ε_a Fa δ ∧
    (∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov) ∧
    (∀ x, ((Finset.range N).filter fun a => x ∈ Ra a).card ≤ M_ov) ∧
    (M_ov * ε_a + δ) * (4 * C_b + 2 / (P.w * m₀)) ≤ ε_L

/-- Kernel records of the tiles (hypotheses of `hB_pre_of_sweep`), with the smallness condition. -/
def KernelRecords (P : ScaleParams) {L : ℕ} [NeZero L] (st_in : GlobalStageState L) (n : ℕ)
    (Ms : ℕ → MassState L) (η : ℝ) : Prop :=
  ∃ (N M_ov : ℕ) (bd : ℕ → ℕ)
    (Qa : ℕ → Finset ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}))
    (F : ℕ → ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) →
      ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) → ℝ) (δ ε_J : ℝ),
    0 ≤ ε_J ∧ (portPhase st_in.activeSet P.w P.q n Ms).PrefixRecords N bd Qa ε_J F δ ∧
    (∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov) ∧
    η * (2 + η) * (2 * P.ρ_shift + 1) +
      2 * ((1 + η) ^ 2 * (M_ov * ε_J + δ)) / (1 - P.ρ_shift) ^ 2 ≤ capGain P.w P.ρ_shift

section Ends

variable {st0 sw : GlobalStageState H.L} {n : ℕ} {Ms : ℕ → MassState H.L} {ηp εp : ℝ}
  {η : Torus3D H.L → Bool}

/-- **The shifted cap at the sweep end.** -/
theorem cap_sweepEnd (hL : 3 ≤ H.L) (hleg : LegalStageBoundary P H η st0)
    (hE : SweepEnds P st0 sw n Ms) (hS : StepPath st0.activeSet n Ms ηp εp) (hη : 0 ≤ ηp)
    (hK : KernelRecords P st0 n Ms ηp) :
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + sw.activeK)) (P.ρ_shift - capGain P.w P.ρ_shift) := by
  obtain ⟨N, M_ov, bd, Qa, F, δ, ε_J, h1, h2, h3, h4⟩ := hK
  have hw2 : P.w ≤ 1 / 2 := by have := P.hwq; have := P.hq_lo; linarith
  exact hB_pre_of_sweep hw2 hE (fun k hk i hi => (hS.A_p k hk i hi).1) hη hS.convData
    (activeK_transpose hL st0 hleg.inv_left) P.hρ_lo P.hρ_lt1 hleg.shifted_cap h2 h1 h3 h4

/-- **Sharp and broad form at the sweep end**, from the entering buffers and the form records. -/
theorem forms_sweepEnd (hL : 3 ≤ H.L) (hW : WeightRoom P) (I : Incl P) (p : Profile)
    (hb : BufferedLegal P H (bufOf P H I p) s η st0) (hne : st0.activeSet.Nonempty)
    (hE : SweepEnds P st0 sw n Ms) (hS : StepPath st0.activeSet n Ms ηp εp) (hεp : 0 ≤ εp)
    (ht0' : sw.t0 = st0.t0) {y C_s ε_L : ℝ} (hy : 0 ≤ y) (hsharp : SharpMid st0 (1 + y) C_s)
    (hR : EnergyRecords P st0 n Ms ((bufOf P H I p).C_broad s) ((P.c_r / P.C_A) ^ 2) ε_L)
    (hε0 : 0 ≤ ε_L) (hε1 : ε_L < 1) :
    SharpMid sw ((1 - ε_L)⁻¹ * ((1 + εp) * (1 + P.q * y))) ((1 - ε_L)⁻¹ * C_s) ∧
      ∀ u : {i // i ∈ sw.activeSet} → ℂ, (∑ i, u i = 0) →
        ((1 + ε_L)⁻¹ * (bufOf P H I p).c_broad s) *
            (Traces.vecNormSq u + sw.t0 * sw.t * torusInvLap H.L (sw.zeroPadActive u)) ≤
            sw.activeInvForm u ∧
          sw.activeInvForm u ≤ ((1 - ε_L)⁻¹ * (bufOf P H I p).C_broad s) *
            (Traces.vecNormSq u + sw.t0 * sw.t * torusInvLap H.L (sw.zeroPadActive u)) := by
  obtain ⟨N, M_ov, bd, Qa, Ra, Fa, δ, ε_a, e1, e2, e3, e4, e5, e6⟩ := hR
  have hleg := hb.legal
  have hbox := portWeight_box hW I p hb
  have ht : 0 < st0.t := by rw [hleg.t_eq]; exact H.clock_pos _
  have ht0 : 0 < st0.t0 := by rw [hleg.t0_eq]; exact H.clock_pos _
  have hcb : 0 < (bufOf P H I p).c_broad s :=
    P.hcbroad_pos.trans_le (le_lin_down I.hcbroad (p.le_one s))
  have hCb : 0 < (bufOf P H I p).C_broad s := by
    obtain ⟨i, hi⟩ := hne
    exact hcb.trans_le ((hbox i hi).2.2.1.trans (hbox i hi).2.2.2)
  have hCA : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  have hA : ∀ i ∈ st0.activeSet, st0.siteA i ≠ 0 := fun i hi =>
    norm_pos_iff.1 (P.hcA_pos.trans_le (hleg.A_bounds i hi).1)
  have hU : IsUnit st0.fullOp.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ hleg.inv_right)
  have hM := portMass_eq_sq hL st0 hU ht.le hA hleg.exact_reset
  have hsym := activeF_symm hL st0 hleg.inv_left
  have hwq' : P.w ≤ P.q := by have := P.hwq; have := P.hq_lo; linarith
  have hX := hX_rel_of_mass hwq' hE hne (mul_pos ht0 ht)
    (fun k hk i hi => (hS.A_p k hk i hi).2) (m₀ := (P.c_r / P.C_A) ^ 2)
    (by have := P.hcr_pos; positivity) hcb hCb (fun i hi => (hbox i hi).1) hsym
    (fun i => by rw [hM i]; exact (hbox i.1 i.2).2.1) hb.broad_buf e1 e2 e3 e4 e5 e6 hε1
  have hclock : sw.t = P.q * st0.t := by
    rw [hE.t_sw, hE.t_in]
    congr 1
    exact hS.t_all n le_rfl
  have hp0 : ∀ i ∈ sw.activeSet, (st0.siteP i)⁻¹ ^ 2 ≤ (1 + εp) * (sw.siteP i)⁻¹ ^ 2 := by
    intro i hi
    have hi' : i ∈ (Ms n).act := by rw [hE.exit.act_eq]; exact hi
    have h1 := hS.p_ratio hεp hi'
    rw [show massP (Ms 0) i = st0.siteP i from massP_eq hE.entry (hE.sub hi),
      show massP (Ms n) i = sw.siteP i from massP_eq hE.exit hi] at h1
    exact h1
  exact mid_forms_of_hX P st0 sw hE.sub hclock ht0' (mul_pos ht0 ht).le hε0 hε1 hy hcb
    (fun i hi => (hbox i hi).1) hsym hM hp0 (fun i hi => (hbox i hi).2.2) hb.broad_buf hsharp hX

end Ends

end

end Anderson3D.GapAJoin
