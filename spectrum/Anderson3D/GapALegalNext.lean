import Anderson3D.GapALegal

/-!
# Part A: buffered legality of the next state (`Buf (s+1)` of the first-reset output)

The trick: `bufP Bf hO k` is `P` with the coordinate, spatial and broad constants replaced by
the stage-`k` buffered ones, and `bufH H` is the same horizon over `bufP`. Since the replaced
constants are nested inside `P`'s,

* `legal_of_legal_bufP`: `LegalStageBoundary (bufP …) (bufH H)` implies `LegalStageBoundary P H`;
* `buffered_of_legal_bufP`: it also gives every clause of `BufferedLegal` at stage `k` except
  `‖A - 1‖ ≤ A1 k` (the `1/3` in `LegalStageBoundary` is not a `ScaleParams` field).

Running `legal_of_local_analytic` over `bufP Bf hO (s+1)` (margins taken against the stage-`s+1`
buffered constants) therefore gives the buffered next state. The `A1` clause is proved from the
Lipschitz bound `resetParams_siteA_pVec_perturb` (`legal_reset_buffered`).
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

/-- Ordering facts on the buffered constants, needed to form a `ScaleParams`. -/
structure StageBuffersOrd {P : ScaleParams} {H : HorizonConfig P} (Bf : StageBuffers P H) : Prop where
  r_le : ∀ k, Bf.c_r k ≤ Bf.C_r k
  κ_le : ∀ k, Bf.c_κ k ≤ Bf.C_κ k
  A_le : ∀ k, Bf.c_A k ≤ Bf.C_A k
  M_aux_pos : ∀ k, 0 < Bf.M_aux k
  C_sp_ge1 : ∀ k, 1 ≤ Bf.C_sp k
  broad_le : ∀ k, Bf.c_broad k ≤ Bf.C_broad k

/-- `P` with the stage-`k` buffered constants. -/
def bufP {P : ScaleParams} {H : HorizonConfig P} (Bf : StageBuffers P H) (hO : StageBuffersOrd Bf)
    (k : ℕ) : ScaleParams :=
  { P with
    c_r := Bf.c_r k, C_r := Bf.C_r k
    hcr_pos := lt_of_lt_of_le P.hcr_pos (Bf.hc_r k), hcr_le := hO.r_le k
    c_κ := Bf.c_κ k, C_κ := Bf.C_κ k
    hcκ_pos := lt_of_lt_of_le P.hcκ_pos (Bf.hc_κ k), hcκ_le := hO.κ_le k
    c_A := Bf.c_A k, C_A := Bf.C_A k
    hcA_pos := lt_of_lt_of_le P.hcA_pos (Bf.hc_A k), hcA_le := hO.A_le k
    M_aux := Bf.M_aux k, hMaux_pos := hO.M_aux_pos k
    C_sp := Bf.C_sp k, hCsp_ge1 := hO.C_sp_ge1 k
    c_broad := Bf.c_broad k, C_broad := Bf.C_broad k
    hcbroad_pos := lt_of_lt_of_le P.hcbroad_pos (Bf.hc_broad k), hcbroad_le := hO.broad_le k }

/-- The same horizon over `bufP`. -/
def bufH {P : ScaleParams} (H : HorizonConfig P) {Bf : StageBuffers P H} (hO : StageBuffersOrd Bf)
    (k : ℕ) : HorizonConfig (bufP Bf hO k) where
  m := H.m
  hm_pos := H.hm_pos
  L := H.L
  hL_ne := H.hL_ne
  hL_ge8 := H.hL_ge8
  hqm_le := H.hqm_le
  ht0_le1 := H.ht0_le1
  hL_ge_tm20 := H.hL_ge_tm20
  J_clear := H.J_clear
  hJ_le := H.hJ_le
  hJ_z_le := H.hJ_z_le
  hJ_z_ge := H.hJ_z_ge

lemma invLap_nonneg (L : ℕ) [NeZero L] (u : Torus3D L → ℂ) : 0 ≤ TrialUpdates.torusInvLap L u := by
  unfold TrialUpdates.torusInvLap
  exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma broad_weight_nonneg {L : ℕ} [NeZero L] (st : GlobalStageState L) (ht0 : 0 ≤ st.t0)
    (ht : 0 ≤ st.t) (z : {i // i ∈ st.activeSet} → ℂ) :
    0 ≤ Traces.vecNormSq z + st.t0 * st.t * TrialUpdates.torusInvLap L (st.zeroPadActive z) :=
  add_nonneg (Traces.vecNormSq_nonneg z) (mul_nonneg (mul_nonneg ht0 ht) (invLap_nonneg L _))

/-- Legality over the buffered parameters implies legality over `P`. -/
theorem legal_of_legal_bufP {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
    (hO : StageBuffersOrd Bf) (k : ℕ) (η : Torus3D H.L → Bool) (st : GlobalStageState H.L)
    (h : LegalStageBoundary (bufP Bf hO k) (bufH H hO k) η st) : LegalStageBoundary P H η st := by
  have ht0 : 0 ≤ st.t0 := by rw [h.t0_eq]; exact (H.clock_pos 0).le
  have ht : 0 ≤ st.t := by rw [h.t_eq]; exact (H.clock_pos _).le
  exact
  { stage_le := h.stage_le
    t_eq := h.t_eq
    t0_eq := h.t0_eq
    E_mem := h.E_mem
    term_true := h.term_true
    coupled_cons := h.coupled_cons
    endpoint_clean := h.endpoint_clean
    inv_right := h.inv_right
    inv_left := h.inv_left
    exact_reset := h.exact_reset
    stored_prec := h.stored_prec
    r_bounds := fun i hi => by
      obtain ⟨h1, h2, h3⟩ := h.r_bounds i hi
      exact ⟨(Bf.hc_r k).trans h1, h2.trans (Bf.hC_r k), h3.trans (Bf.hC_r k)⟩
    A_bounds := fun i hi => by
      obtain ⟨h1, h2, h3⟩ := h.A_bounds i hi
      exact ⟨(Bf.hc_A k).trans h1, h2.trans (Bf.hC_A k), h3⟩
    ell_bounds := h.ell_bounds
    a_bound := fun i hi => (h.a_bound i hi).trans (Bf.hM_aux k)
    kappa_bounds := fun i hi hc => by
      obtain ⟨h1, h2, h3⟩ := h.kappa_bounds i hi hc
      exact ⟨(Bf.hc_κ k).trans h1, h2.trans (Bf.hC_κ k), h3.trans (Bf.hC_κ k)⟩
    shifted_cap := h.shifted_cap
    fourth_cap := h.fourth_cap
    spatial_decay := fun i hi j hj hij => (h.spatial_decay i hi j hj hij).trans
      (mul_le_mul_of_nonneg_right (Bf.hC_sp k)
        (Real.rpow_nonneg (by positivity) _))
    form_broad := fun z hz => by
      obtain ⟨h1, h2⟩ := h.form_broad z hz
      have hw := broad_weight_nonneg st ht0 ht z
      exact ⟨(mul_le_mul_of_nonneg_right (Bf.hc_broad k) hw).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (Bf.hC_broad k) hw)⟩
    form_sharp := h.form_sharp
    collapsed_metric := h.collapsed_metric
    active_frac := h.active_frac }

/-- Legality over the stage-`k` buffered parameters, plus the `A1` clause, is `BufferedLegal`
at stage `k`. -/
theorem buffered_of_legal_bufP {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
    (hO : StageBuffersOrd Bf) (k : ℕ) (η : Torus3D H.L → Bool) (st : GlobalStageState H.L)
    (h : LegalStageBoundary (bufP Bf hO k) (bufH H hO k) η st) (hstage : st.stage = k)
    (hA1 : ∀ i ∈ st.activeSet, ‖st.siteA i - 1‖ ≤ Bf.A1 k) : BufferedLegal P H Bf k η st where
  stage_eq := hstage
  legal := legal_of_legal_bufP hO k η st h
  r_buf := h.r_bounds
  A_buf := fun i hi => ⟨(h.A_bounds i hi).1, (h.A_bounds i hi).2.1, hA1 i hi⟩
  a_buf := h.a_bound
  kappa_buf := h.kappa_bounds
  spatial_buf := h.spatial_decay
  broad_buf := h.form_broad

/-- Buffered legality at stage `s` implies legality over the stage-`s+1` buffered parameters
(the buffered intervals widen with the stage). -/
theorem legal_bufP_succ_of_buffered {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
    (hO : StageBuffersOrd Bf) {s : ℕ} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (hb : BufferedLegal P H Bf s η st) :
    LegalStageBoundary (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) η st := by
  have h := hb.legal
  have ht0 : 0 ≤ st.t0 := by rw [h.t0_eq]; exact (H.clock_pos 0).le
  have ht : 0 ≤ st.t := by rw [h.t_eq]; exact (H.clock_pos _).le
  exact
  { stage_le := h.stage_le
    t_eq := h.t_eq
    t0_eq := h.t0_eq
    E_mem := h.E_mem
    term_true := h.term_true
    coupled_cons := h.coupled_cons
    endpoint_clean := h.endpoint_clean
    inv_right := h.inv_right
    inv_left := h.inv_left
    exact_reset := h.exact_reset
    stored_prec := h.stored_prec
    r_bounds := fun i hi => by
      obtain ⟨h1, h2, h3⟩ := hb.r_buf i hi
      exact ⟨(Bf.mono_c_r s).trans h1, h2.trans (Bf.mono_C_r s), h3.trans (Bf.mono_C_r s)⟩
    A_bounds := fun i hi => by
      obtain ⟨h1, h2, -⟩ := hb.A_buf i hi
      exact ⟨(Bf.mono_c_A s).trans h1, h2.trans (Bf.mono_C_A s), (h.A_bounds i hi).2.2⟩
    ell_bounds := h.ell_bounds
    a_bound := fun i hi => (hb.a_buf i hi).trans (Bf.mono_M_aux s)
    kappa_bounds := fun i hi hc => by
      obtain ⟨h1, h2, h3⟩ := hb.kappa_buf i hi hc
      exact ⟨(Bf.mono_c_κ s).trans h1, h2.trans (Bf.mono_C_κ s), h3.trans (Bf.mono_C_κ s)⟩
    shifted_cap := h.shifted_cap
    fourth_cap := h.fourth_cap
    spatial_decay := fun i hi j hj hij => (hb.spatial_buf i hi j hj hij).trans
      (mul_le_mul_of_nonneg_right (Bf.mono_C_sp s) (Real.rpow_nonneg (by positivity) _))
    form_broad := fun z hz => by
      obtain ⟨h1, h2⟩ := hb.broad_buf z hz
      have hw := broad_weight_nonneg st ht0 ht z
      exact ⟨(mul_le_mul_of_nonneg_right (Bf.mono_c_broad s) hw).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (Bf.mono_C_broad s) hw)⟩
    form_sharp := h.form_sharp
    collapsed_metric := h.collapsed_metric
    active_frac := h.active_frac }

/-- **Buffered next state.** Buffered input at stage `s`, a sweep outcome, and the analytic
bundle with margins against the stage-`s+1` buffered constants (`bufP Bf hO (s+1)`), plus the
`A1` margin on the pre-reset state, give `BufferedLegal (s+1)` of the first-reset output
(which includes `stage = s + 1` and `LegalStageBoundary P H`). -/
theorem legal_reset_buffered {P : ScaleParams} {H : HorizonConfig P} (Bf : StageBuffers P H)
    (hO : StageBuffersOrd Bf) (η : Torus3D H.L → Bool) {s : ℕ} (hs_lt : s < H.m)
    (st_in : GlobalStageState H.L) (hbuf : BufferedLegal P H Bf s η st_in)
    (O : SweepOutcome P H Bf η s st_in) (st_sweep : GlobalStageState H.L)
    (hsite : st_sweep.site = O.states O.n) (z₁ rStored₁ : {i // i ∈ st_sweep.activeSet} → ℂ)
    (An : PreResetAnalytic (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) s st_sweep z₁ rStored₁)
    (hA1_pre : ∀ i ∈ st_sweep.activeSet, ‖st_sweep.siteA i - 1‖ +
      (2 * Bf.M_aux (s + 1) + 2 * st_sweep.t * An.C_r_pre + st_sweep.t * An.θ₁) * An.θ₁ ≤
        Bf.A1 (s + 1)) :
    BufferedLegal P H Bf (s + 1) η
      (updateActiveR st_sweep (fun i => (st_sweep.site i.1).rExact + z₁ i) rStored₁) := by
  have Loc := O.local_of_outcome hbuf st_sweep hsite An.hstage_sw An.ht_sw
  have Loc' : PreResetLocal (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) η st_sweep :=
    { hterm := Loc.hterm
      hcoupled := Loc.hcoupled
      hend := Loc.hend
      hell := Loc.hell
      ha := O.a_buf_of_outcome hbuf st_sweep hsite }
  have hlegal := legal_of_local_analytic (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) η hs_lt st_in
    (legal_bufP_succ_of_buffered hO hbuf) hbuf.stage_eq st_sweep z₁ rStored₁ Loc' An
  refine buffered_of_legal_bufP hO (s + 1) η _ hlegal.2 hlegal.1 ?_
  -- the `A1` clause from the Lipschitz bound on `siteA`
  intro i hi
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht_pos : 0 < st_sweep.t := An.ht_sw ▸ H.clock_pos (s + 1)
  have hℓ_pos : ∀ j ∈ st_sweep.activeSet, 0 < (st_sweep.site j).ℓ :=
    fun j hj => lt_of_lt_of_le P.hcell_pos (Loc.hell j hj).1
  let P_r := stageResetParams st_sweep ht_pos hℓ_pos An.hTT_sw
  let r_pre : {x // x ∈ st_sweep.activeSet} → ℂ := fun j => (st_sweep.site j.1).rExact
  have hr_post_pos : ∀ j : {x // x ∈ st_sweep.activeSet}, 0 < ((r_pre + z₁) j).im := fun j => by
    simp only [Pi.add_apply, Complex.add_im]
    have h1 := (An.hr_pre j.1 j.2).1
    have h2 := (abs_le.1 (Complex.abs_im_le_norm (z₁ j))).1
    have h3 := (norm_le_pi_norm z₁ j).trans An.hz₁
    have h4 := An.hcr_pos
    have h5 := (div_le_iff₀ An.hcr_pos).1 An.hθ4
    show 0 < (st_sweep.site j.1).rExact.im + (z₁ j).im
    linarith
  have hbr_pre := stage_schur_bridge hL3 st_sweep ht_pos hℓ_pos An.hTT_sw
    (fun j hj => lt_of_lt_of_le An.hcr_pos (An.hr_pre j hj).1)
  have hbr_post := updateActiveR_schur_bridge hL3 st_sweep ht_pos hℓ_pos An.hTT_sw (r_pre + z₁)
    rStored₁ hr_post_pos
  have hAp := resetParams_siteA_pVec_perturb P_r r_pre z₁ An.hcr_pos An.hAmin
    (hO.M_aux_pos (s + 1)).le (by linarith [An.hcr_le, An.hcr_pos]) An.hθ0 An.hz₁
    (fun j => (An.hr_pre j.1 j.2).1) (fun j => (An.hr_pre j.1 j.2).2.2)
    (fun j => O.a_buf_of_outcome hbuf st_sweep hsite j.1 j.2)
    (fun j => by rw [← hbr_pre.2.2.2.1 j]; exact (An.hA_pre j.1 j.2).1) An.hA_margin.1
  have hi' : i ∈ st_sweep.activeSet := hi
  have hpost : (updateActiveR st_sweep (r_pre + z₁) rStored₁).siteA i = P_r.siteA (r_pre + z₁) ⟨i, hi'⟩ :=
    hbr_post.2.2.2.1 ⟨i, hi'⟩
  have hpre : st_sweep.siteA i = P_r.siteA r_pre ⟨i, hi'⟩ := hbr_pre.2.2.2.1 ⟨i, hi'⟩
  have hdiff := hAp.1 ⟨i, hi'⟩
  have hPt : P_r.t = st_sweep.t := rfl
  rw [hPt] at hdiff
  have hgoal : ‖(updateActiveR st_sweep (r_pre + z₁) rStored₁).siteA i - 1‖ ≤ Bf.A1 (s + 1) := by
    rw [hpost]
    have htri : ‖P_r.siteA (r_pre + z₁) ⟨i, hi'⟩ - 1‖ ≤
        ‖P_r.siteA r_pre ⟨i, hi'⟩ - 1‖ + ‖P_r.siteA (r_pre + z₁) ⟨i, hi'⟩ - P_r.siteA r_pre ⟨i, hi'⟩‖ := by
      have := norm_add_le (P_r.siteA r_pre ⟨i, hi'⟩ - 1)
        (P_r.siteA (r_pre + z₁) ⟨i, hi'⟩ - P_r.siteA r_pre ⟨i, hi'⟩)
      rwa [show P_r.siteA r_pre ⟨i, hi'⟩ - 1 + (P_r.siteA (r_pre + z₁) ⟨i, hi'⟩ - P_r.siteA r_pre ⟨i, hi'⟩) =
        P_r.siteA (r_pre + z₁) ⟨i, hi'⟩ - 1 by ring] at this
    have := hA1_pre i hi'
    rw [hpre] at this
    exact htri.trans (by linarith)
  exact hgoal

/-- **Family form, shaped like `GapA.SweepExecution.legal_reset` + `Buf (s+1)` of the output.**
For every energy off the sweep cuts: the first-reset state has stage `s + 1`, is legal, and is
buffered-legal at `s + 1`. -/
theorem legal_reset_family {P : ScaleParams} {H : HorizonConfig P} (Bf : StageBuffers P H)
    (hO : StageBuffersOrd Bf) (η : Torus3D H.L → Bool) {s : ℕ} (hs_lt : s < H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts sweepCuts : Finset ℝ)
    (hprev : prevCuts ⊆ sweepCuts) (hbuf : BufferedIn P H Bf s η st_in prevCuts)
    (st_sweep : ℝ → GlobalStageState H.L)
    (z₁ rStored₁ : (E : ℝ) → {i // i ∈ (st_sweep E).activeSet} → ℂ)
    (hOut : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts : Set ℝ) →
      ∃ O : SweepOutcome P H Bf η s (st_in E), (st_sweep E).site = O.states O.n)
    (hAn : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts : Set ℝ) →
      ∃ An : PreResetAnalytic (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) s (st_sweep E) (z₁ E) (rStored₁ E),
        ∀ i ∈ (st_sweep E).activeSet, ‖(st_sweep E).siteA i - 1‖ +
          (2 * Bf.M_aux (s + 1) + 2 * (st_sweep E).t * An.C_r_pre + (st_sweep E).t * An.θ₁) * An.θ₁ ≤
            Bf.A1 (s + 1)) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts : Set ℝ) →
      let st_sw := st_sweep E
      let st_pre1 := updateActiveR st_sw (fun i => (st_sw.site i.1).rExact + z₁ E i) (rStored₁ E)
      st_pre1.stage = s + 1 ∧ LegalStageBoundary P H η st_pre1 ∧ BufferedLegal P H Bf (s + 1) η st_pre1 := by
  intro E hE hc
  have hcp : E ∉ (prevCuts : Set ℝ) := fun h => hc (hprev h)
  obtain ⟨O, hsite⟩ := hOut E hE hc
  obtain ⟨An, hA1⟩ := hAn E hE hc
  have hb := legal_reset_buffered Bf hO η hs_lt (st_in E) (hbuf E hE hcp) O (st_sweep E) hsite
    (z₁ E) (rStored₁ E) An hA1
  exact ⟨hb.stage_eq, hb.legal, hb⟩

end

end Anderson3D.GapALegal
