import Anderson3D.GapB9b
import Anderson3D.GapB8c

/-!
# Part B, section 9c: no numerical failure off `concreteBranchFail` (the combination)

* `b9_advanceLevels_numFail`: if `advanceLevels` ends in `.numFail`, its output violates `(11)` at an
  unread site, or `(P1)`, or `(P2)`; the child `(P4)` check never fails, by the checkpoint score shift.
* `b9_rBase_invariant`, `b9_richInit_numFail`: the two entry points of `advanceLevels`.
* `richRun_no_numFail_of_not_fail`: the status `.numFail` is never reached off the fail event.

Parts of the proofs below repeat blocks of `advanceLevels_traceInv`, `richRun_traceInv` (GapB5) and
`richStepWith_invariant` (HE3), which are private or do not export the intermediate states.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.HeatExec

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.ResetGeom
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.AdaptiveHeat
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay
open AndersonTools.Traces

noncomputable section

section NoNumFail

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- What a `.numFail` output of `advanceLevels` violates. -/
def b9NumFailSrc (R : RichHeatState ctx) : Prop :=
  (∃ x : {w // w ∈ ctx.D.extCoords}, x ∉ R.readSet ∧
    ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar) <
      R.primDefectSq + ‖heatDefect (ctx.D.inp.b_ext x.1) ctx.D.inp.t (ctx.D.inp.r_ext x.1)
        (R.G_full (extInQ ctx.D x) (extInQ ctx.D x))‖ ^ 2) ∨
  checkP1 ctx R.G_full = false ∨ checkP2 ctx R = false

lemma b9_selectPrimary_numFail (r : RichHeatState ctx) (x : {w // w ∈ ctx.D.extCoords}) (hx : x ∉ r.readSet)
    (h : (selectPrimaryOrFail ctx r x).status = .numFail) : b9NumFailSrc ctx (selectPrimaryOrFail ctx r x) := by
  unfold selectPrimaryOrFail at h ⊢; dsimp only at h ⊢
  split_ifs at h ⊢ with hc
  exact Or.inl ⟨x, hx, not_le.mp hc⟩

lemma b9_findHighScorePivot_unread {r : RichHeatState ctx} {x : {w // w ∈ ctx.D.extCoords}}
    (h : findHighScorePivot ctx r = some x) : x ∉ r.readSet := by
  unfold findHighScorePivot at h; split_ifs at h with h2
  simp only [Option.some.injEq] at h; subst h
  exact (Classical.choose_spec h2).1

/-- Source of a `.numFail` output of `advanceLevels`; the child `(P4)` check never fails. -/
lemma b9_advanceLevels_numFail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ∀ (fuel : ℕ) (r : RichHeatState ctx),
      RichInvariant ctx r → r.status = .active → r.queue = [] → r.blockRevs = ∅ → r.level + fuel = ctx.J_max →
      (advanceLevels ctx a fuel r).status = .numFail → b9NumFailSrc ctx (advanceLevels ctx a fuel r) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  intro fuel; induction fuel with
  | zero => intro r hr _ _ _ hlev; have := hr.hlev_lt; omega
  | succ f ih =>
    intro r hr hact hq hbr hsum
    have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
    have hlt : r.level < ctx.J_max := hr.hlev_lt
    dsimp only [advanceLevels]
    cases hfp : findHighScorePivot ctx r with
    | some x => exact b9_selectPrimary_numFail ctx r x (b9_findHighScorePivot_unread ctx hfp)
    | none =>
      dsimp only; rw [dite_eq_left hlt]
      set τ_next := scheduleTau ctx.D.inp.t (r.level + 1)
      have hτn_pos : 0 < τ_next := by
        dsimp only [τ_next]; rw [scheduleTau_eq_pow ctx.D.inp.t (r.level + 1) (by omega)]; exact pow_pos ht0 _
      by_cases hcond : ∃ (β' τ' : ℝ) (x : {w // w ∈ ctx.D.extCoords}),
          0 ≤ β' ∧ β' ≤ r.beta ∧ τ_next ≤ τ' ∧ τ' ≤ r.tau ∧ x ∉ r.readSet ∧
          (∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full β' (r.rho0 * τ') i ≤ 2 * ctx.l) ∧
          ctx.safeRowScore r.T_ext r.yCur r.G_full β' (r.rho0 * τ') (extInQ ctx.D x) = 2 * ctx.l ∧
          ctx.safeScorePhi r.T_ext r.yCur r.G_full β' (r.rho0 * τ') ≤ r.phiVal
      · rw [dite_eq_left hcond]
        have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hcond))
        exact b9_selectPrimary_numFail ctx _ _ hsp.2.2.2.2.1
      · rw [dite_eq_right hcond]
        by_cases hJ : r.level + 1 = ctx.J_max
        · rw [ite_eq_left hJ]; intro h; simp at h
        · rw [ite_eq_right hJ]
          by_cases h0 : (a.2 ⟨r.level, hlt⟩).val = 0
          · rw [ite_eq_left h0]; intro h; simp at h
          · rw [ite_eq_right h0]
            set α_next := r.rho0 * τ_next
            have hαn_pos : 0 < α_next := mul_pos hr.hparams.1 hτn_pos
            cases hch : ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi α_next (a.2 ⟨r.level, hlt⟩) with
            | none => intro h; simp at h
            | some p =>
              dsimp only
              by_cases hE' : ctx.D.E_lo < p.2 ∧ p.1 < ctx.D.E_hi
              · rw [ite_eq_left hE']
                obtain ⟨idx0, hidx0⟩ := hr.hinit_cell hnd
                have hic := ctx.initCells_spec.1 idx0 _ hidx0
                have hcs := hr.hcell_sub hnd
                have hys := hr.ySharp_props ctx
                have hy := hr.y_props ctx
                have hp_sp := (ctx.childSubdivAt_spec r.T_ext r.yCur hr.hT_sub hr.hT_card hr.hT_loc hys.1 hys.2.1 hys.2.2
                  (hic.1.trans hcs.1) hcs.2.1 (hcs.2.2.1.trans hic.2.2.1) hαn_pos).2.1 _ p hch
                set E_next := (p.1 + p.2) / 2
                set G_next := (cutSchrodingerMat L ctx.D.inp.Q r.yCur E_next)⁻¹
                have hEn_Ioo : E_next ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi := by
                  have h1 : ctx.D.E_lo ≤ p.1 := (hic.1.trans hcs.1).trans hp_sp.1
                  have h2 : p.2 ≤ ctx.D.E_hi := hp_sp.2.2.1.trans (hcs.2.2.1.trans hic.2.2.1)
                  exact ⟨by dsimp only [E_next]; linarith, by dsimp only [E_next]; linarith⟩
                have hEn_Icc : E_next ∈ Set.Icc p.1 p.2 := ⟨by dsimp only [E_next]; linarith [hp_sp.2.1], by dsimp only [E_next]; linarith [hp_sp.2.1]⟩
                have hEn_init : E_next ∈ Set.Icc r.initLo r.initHi :=
                  ⟨hcs.1.trans (hp_sp.1.trans hEn_Icc.1), hEn_Icc.2.trans (hp_sp.2.2.1.trans hcs.2.2.1)⟩
                have hEc_init : r.E_cur ∈ Set.Icc r.initLo r.initHi := ⟨hcs.1.trans hcs.2.2.2.2.1, hcs.2.2.2.2.2.trans hcs.2.2.1⟩
                obtain ⟨C_G0, hCG0_nn, hρC0, hG0_op⟩ := hic.2.2.2.2.2.2.1
                have hGeq : r.G_full = (cutSchrodingerMat L ctx.D.inp.Q r.yCur r.E_cur)⁻¹ :=
                  (Matrix.inv_eq_right_inv (hr.hinv hnd).1).symm
                have hwd := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok r.T_ext hr.hT_sub hr.hT_card hr.hT_loc r.yCur
                  hr.hy_out (fun x hx => (hr.hy_T x hx).1) (fun x hx => (hr.hy_T x hx).2)
                  hic.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1 hCG0_nn hρC0 hG0_op hic.2.2.2.2.2.2.2
                  hEc_init hEn_init (hGeq ▸ hr.hP1 (Or.inl hact))
                set r_child := advanceChildState ctx r p τ_next
                have hBd : ∀ b ∈ ctx.D.inp.B, 0 < -(r.yCur b).im := fun b hb =>
                  lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ht0) (hy.2.2 b (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hb,
                    fun hT => (Finset.mem_sdiff.mp (hr.hT_sub hT)).2 hb⟩)).1
                have hchk_sc : ∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full 0 α_next i ≤ 2 * ctx.l := by
                  have hM0 := hr.regMat_posDef ctx hnd
                  have hno_hi : ∀ i : {w // w ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))},
                      rowScore (cutBoxX ctx.D.inp.Q r.yCur _ _ r.G_full) (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) _ r.G_full)
                        r.beta (r.rho0 * r.tau) hM0 i < 2 * ctx.l := fun i => by
                    by_contra hge; push Not at hge
                    have hnear := ctx.hloc_score r.T_ext (hr.hT_sub.trans (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl))
                      hr.hT_card r.yCur r.E_cur r.G_full hr.hparams.2.2.1 (mul_pos hr.hparams.1 hr.hparams.2.2.2.1).le
                      hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 hM0 i hge
                    rcases hnear with ⟨b, hbB, hdist⟩
                    have hiK : i.1.1 ∈ heatNearSet ctx.D.inp := Finset.mem_filter.mpr
                      ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp i.2).2).1, b, hbB, by linarith [Real.rpow_pos_of_pos ht0 (-4 : ℝ)]⟩
                    have hiB : i.1.1 ∉ ctx.D.inp.B := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp i.2).2).2 (Finset.mem_union_left _ h)
                    have hiT : i.1.1 ∉ r.T_ext := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp i.2).2).2 (Finset.mem_union_right _ h)
                    let x : {w // w ∈ ctx.D.extCoords} := ⟨i.1.1, Finset.mem_sdiff.mpr ⟨hiK, hiB⟩⟩
                    have hxnot : x ∉ r.readSet := fun h => hiT (Finset.mem_image.mpr ⟨x, h, rfl⟩)
                    have hex : ∃ w : {u // u ∈ ctx.D.extCoords}, w ∉ r.readSet ∧
                        2 * ctx.l ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) (extInQ ctx.D w) :=
                      ⟨x, hxnot, by
                        have hxeq : extInQ ctx.D x = i.1 := Subtype.ext rfl
                        unfold HeatExecCtx.safeRowScore; dsimp only; rw [hxeq, dite_eq_left hM0, dite_eq_left i.2]; exact hge⟩
                    unfold findHighScorePivot at hfp; rw [dite_eq_left hex] at hfp; simp at hfp
                  have hri := advance_ridge_exists ctx.D r.T_ext hr.hT_sub r.yCur r.E_cur r.G_full hy.2.2 (hr.hinv hnd).1
                    hr.hparams.1 hr.hparams.2.2.1 hτn_pos hr.hparams.2.2.2.2.1
                    (fun i {β' α'} hβ' hα' hM' hsc => ctx.hloc_score r.T_ext
                      (hr.hT_sub.trans (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl))
                      hr.hT_card r.yCur r.E_cur r.G_full hβ' hα' hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 hM' i hsc)
                    (fun i => (hno_hi i).le)
                  rcases hri with ⟨β', τ', hβ'0, _, xR, hβ'le, hτ'lo, hτ'hi, hxext, hxnotT, _, hall', hx', hphi'⟩ | ⟨hall_end, _⟩
                  · exfalso; apply hcond
                    let x' : {w // w ∈ ctx.D.extCoords} := ⟨xR.1.1, hxext⟩
                    have hxnot : x' ∉ r.readSet := fun h => hxnotT (Finset.mem_image.mpr ⟨x', h, rfl⟩)
                    have hM' := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd hβ'0 (mul_pos hr.hparams.1 (hτn_pos.trans_le hτ'lo))
                    refine ⟨β', τ', x', hβ'0, hβ'le, hτ'lo, hτ'hi, hxnot, fun i => ?_, ?_, ?_⟩
                    · unfold HeatExecCtx.safeRowScore; dsimp only; rw [dite_eq_left hM']; split_ifs with hi
                      · exact hall' ⟨i, hi⟩
                      · linarith only [hl_pos]
                    · have hxeq : extInQ ctx.D x' = xR.1 := Subtype.ext rfl
                      unfold HeatExecCtx.safeRowScore; dsimp only; rw [hxeq, dite_eq_left hM', dite_eq_left xR.2]; exact hx'
                    · rw [hr.hphi_eq (Or.inl hact)]; unfold HeatExecCtx.safeScorePhi; dsimp only
                      rw [dite_eq_left hM', dite_eq_left hM0]; exact hphi'
                  · intro i
                    have hMc := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd le_rfl hαn_pos
                    unfold HeatExecCtx.safeRowScore; dsimp only; rw [dite_eq_left hMc]; split_ifs with hi
                    · exact hall_end ⟨i, hi⟩
                    · linarith only [hl_pos]
                have hsh := heat_checkpoint_score_shift ctx.D ctx.ht_ok r.T_ext hr.hT_sub r.yCur r.E_cur E_next
                  r.G_full G_next hr.hparams.1 r.level
                  ((abs_le.mpr ⟨by linarith [hcs.2.2.2.2.1, hcs.2.2.2.2.2, hp_sp.1, hp_sp.2.2.1, hEn_Icc.1, hEn_Icc.2],
                    by linarith [hcs.2.2.2.2.1, hcs.2.2.2.2.2, hp_sp.1, hp_sp.2.2.1, hEn_Icc.1, hEn_Icc.2]⟩).trans (hr.hcell_len hnd))
                  hy.2.1 (fun x hx => (hy.2.2 x hx).1) (hr.hinv hnd).1 (hr.hinv hnd).2.1 hwd.2.2.2.1 hwd.2.2.2.2.1 hwd.2.2.2.2.2.2.1
                have hsc_ch : ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore r.T_ext r.yCur G_next 0 α_next i ≤ 3 * ctx.l := fun i => by
                  have hMc := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd le_rfl hαn_pos
                  have hMn := regMat_posDef_cutBox ctx.D r.T_ext r.yCur E_next G_next hwd.2.2.2.1 hBd le_rfl hαn_pos
                  have h1 := hchk_sc i
                  unfold HeatExecCtx.safeRowScore at h1 ⊢; dsimp only at h1 ⊢
                  rw [dite_eq_left hMc] at h1; rw [dite_eq_left hMn]
                  split_ifs with hi
                  · have hdiff := (abs_le.mp (hsh.2.1 ⟨i, hi⟩)).2
                    have ht2500 : ctx.D.inp.t ^ (2500 : ℕ) ≤ ctx.l := by
                      unfold HeatExecCtx.l; rw [← Real.rpow_natCast]
                      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
                    rw [dite_eq_left hi] at h1
                    have key : ∀ a b c d : ℝ, a ≤ 2 * c → b - a ≤ d → d ≤ c → b ≤ 3 * c := fun _ _ _ _ h1 h2 h3 => by
                      linarith only [h1, h2, h3]
                    exact key _ _ _ _ h1 hdiff ht2500
                  · linarith only [hl_pos]
                by_cases hfail' : advanceChildFail ctx r p τ_next
                · rw [ite_eq_left hfail']; intro _
                  rcases hfail' with h1 | h2 | h3
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr h2)
                  · exfalso
                    unfold checkP4 at h3
                    exact of_decide_eq_false h3 fun i => (hsc_ch i).trans (by linarith only [hl_pos])
                · rw [ite_eq_right hfail']
                  unfold advanceChildFail at hfail'; dsimp only at hfail'; push Not at hfail'
                  obtain ⟨hP1b, hP2b, hP4b⟩ := hfail'
                  have hr_child : RichInvariant ctx r_child :=
                    { hinit_cell := fun _ => ⟨idx0, hidx0⟩
                      hcell_sub := fun _ => ⟨hcs.1.trans hp_sp.1, hp_sp.2.1, hp_sp.2.2.1.trans hcs.2.2.1, hEn_Ioo, hEn_Icc⟩
                      hcell_len := fun _ => hp_sp.2.2.2, hlev_lt := by change r.level + 1 < ctx.J_max; omega
                      hparams := ⟨hr.hparams.1, hr.hparams.2.1, le_rfl, hτn_pos,
                        scheduleTau_succ_le ht0 ht1 (r.level + 1), le_rfl⟩
                      hT_sub := hr.hT_sub, hT_card := hr.hT_card, hT_loc := hr.hT_loc, hy_out := hr.hy_out, hy_T := hr.hy_T
                      hinv := fun _ => ⟨hwd.2.2.2.1, hwd.2.2.2.2.1, hwd.2.2.2.2.2.1⟩, hG_op := fun _ => hwd.2.2.2.2.2.2.1
                      hP1 := fun _ => by have ht' := Bool.eq_true_of_not_eq_false hP1b; unfold checkP1 at ht'; exact of_decide_eq_true ht'
                      hP2 := fun _ => by have ht' := Bool.eq_true_of_not_eq_false hP2b; unfold checkP2 at ht'; exact of_decide_eq_true ht'
                      hP4 := fun _ => by have ht' := Bool.eq_true_of_not_eq_false hP4b; unfold checkP4 at ht'; exact of_decide_eq_true ht'
                      hP4_comp := fun h => by change r.status = .completed at h; rw [hact] at h; simp at h
                      hcomp_exit := fun h => by change r.status = .completed at h; rw [hact] at h; simp at h
                      hpiv_loc := fun _ _ hc => by change none = some _ at hc; simp at hc
                      hblock := fun _ => hr.hblock hact, hq_loc := fun _ e he => hr.hq_loc hact e he
                      hcnts := fun _ => hr.hcnts hact
                      hphi_lo := ctx.safeScorePhi_ge r.T_ext r.yCur G_next le_rfl hαn_pos.le
                      hphi_hi := ctx.safeScorePhi_le r.T_ext r.yCur G_next le_rfl hαn_pos.le
                      hphi_eq := fun _ => rfl, hrev_sub := hr.hrev_sub, hprim_def_nn := hr.hprim_def_nn }
                  exact ih r_child hr_child hact hq hbr (by change (r.level + 1) + f = ctx.J_max; omega)
              · rw [ite_eq_right hE']; intro h; simp at h

/-- The state passed to `advanceLevels` by `richStepWith` satisfies `RichInvariant`. -/
lemma b9_rBase_invariant
    (r : RichHeatState ctx) (hr : RichInvariant ctx r) (hact : r.status = .active)
    (c : {x // x ∈ ctx.D.extCoords}) (hnp : r.nextPivot = some c) (hcn : c ∉ r.readSet) (s : Bool)
    (hnum : ¬ richStepNumFailCond ctx (richStepMid ctx r c s)) :
    RichInvariant ctx { richStepMid ctx r c s with status := .active, queue := [], blockRevs := ∅ } := by
  classical
  let y' : Torus3D L → ℂ := Function.update r.yCur c.1
    (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ))
  let G' := heatUpdatedG r.G_full (extInQ ctx.D c)
    (heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1))
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
  have hy := hr.y_props ctx
  have hτ_le1 : r.tau ≤ 1 := hr.hparams.2.2.2.2.2.trans (by
    cases h : r.level with
    | zero => simp [scheduleTau]
    | succ k => rw [scheduleTau_eq_pow ctx.D.inp.t (k + 1) (by omega)]; exact pow_le_one₀ ht0.le ht1)
  have hα_pos : 0 < r.rho0 * r.tau := mul_pos hr.hparams.1 hr.hparams.2.2.2.1
  have hαCG : (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) ≤ ctx.D.inp.t ^ (5500 : ℕ) := by
    rw [show (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) = r.tau * ctx.D.inp.t ^ (5500 : ℕ) by field_simp [hr.hparams.1.ne']]
    exact mul_le_of_le_one_left (pow_nonneg ht0.le _) hτ_le1
  have hcnotT : c.1 ∉ r.T_ext := fun hT => by
    rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩; exact hcn (Subtype.ext hweq.symm ▸ hw)
  have hcA : c.1 ∈ ctx.D.inp.A0 \ r.T_ext :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).1, hcnotT⟩
  have hyc : r.yCur c.1 = (ctx.D.inp.b_ext c.1 : ℂ) - (ctx.D.inp.t : ℂ) * ctx.D.inp.r_ext c.1 := by
    rw [hr.hy_out c.1 hcnotT]; exact (ctx.D.hr_ext c.1 c.2).2.2
  have hM := hr.regMat_posDef ctx hnd
  have hsc_le : ∀ i, rowScore (cutBoxX ctx.D.inp.Q r.yCur _ _ r.G_full) (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) _ r.G_full)
      r.beta (r.rho0 * r.tau) hM i ≤ 8 * ctx.l := fun i => by
    have h := hr.hP4 (Or.inl hact) i.1; unfold HeatExecCtx.safeRowScore at h; rwa [dite_eq_left hM, dite_eq_left i.2] at h
  have hpkg := (heat_single_step_package ctx.D ctx.ht_ok ctx.hpos r.T_ext hr.hT_sub hr.hT_card r.yCur r.E_cur r.G_full
    (div_nonneg (pow_nonneg ht0.le _) hr.hparams.1.le) hr.hparams.2.2.1 hα_pos hαCG
    hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 (hr.hinv hnd).2.2 (hr.hG_op (Or.inl hact))
    c hcA hyc (hr.hpiv_loc hact c hnp).1 (hr.hP1 (Or.inl hact)) (hr.col_l4_le ctx hact c) hM hsc_le).1 s
  let read' := insert c r.readSet
  let T' : Finset (Torus3D L) := read'.image Subtype.val
  have hT'_eq : T' = insert c.1 r.T_ext := by simp [T', read', RichHeatState.T_ext]
  have hT'_sub : T' ⊆ ctx.D.extCoords := by
    rw [hT'_eq]; exact Finset.insert_subset c.2 hr.hT_sub
  have hT'_card : (T'.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) := by
    have h1 : T'.card ≤ ctx.N := by
      calc T'.card ≤ read'.card := Finset.card_image_le
        _ ≤ r.readSet.card + 1 := Finset.card_insert_le _ _
        _ ≤ ctx.N := (hr.hcnts hact).1
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg ht0.le _))
  have hT'_loc : ∀ x ∈ T', ∃ b ∈ ctx.D.inp.B, (torusL1Dist L x b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ) := fun x hx => by
    rw [hT'_eq] at hx; rcases Finset.mem_insert.mp hx with rfl | hrest
    · exact (hr.hpiv_loc hact c hnp).1
    · exact hr.hT_loc x hrest
  have hy'_out : ∀ x, x ∉ T' → y' x = ctx.D.inp.y0 x := fun x hx => by
    rw [hT'_eq] at hx
    have hne : x ≠ c.1 := fun h => hx (Finset.mem_insert.mpr (Or.inl h))
    have hnt : x ∉ r.T_ext := fun h => hx (Finset.mem_insert.mpr (Or.inr h))
    simp [y', hne, hr.hy_out x hnt]
  have hy'_T : ∀ x ∈ T', ‖y' x‖ ≤ ctx.D.C_in ∧ (y' x).im = 0 := fun x hx => by
    rw [hT'_eq] at hx; rcases Finset.mem_insert.mp hx with rfl | hrest
    · simp only [y', Function.update_self, Complex.ofReal_im, and_true]
      have hmag : heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f ≤ ctx.D.inp.lam := by
        unfold heatTargetMag; rw [Real.sqrt_le_left ctx.D.hlam_pos.le]; linarith [ctx.D.inp.htf_nn]
      have hlam1 : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
      cases s <;> simp [Complex.norm_real, abs_of_nonneg (heatTargetMag_pos ctx.hpos).le] <;> linarith [ctx.D.hCin_ge1]
    · have hne : x ≠ c.1 := fun h => hcnotT (h ▸ hrest)
      simp only [y', Function.update_of_ne hne]; exact hr.hy_T x hrest
  have hphiMid_lo := ctx.safeScorePhi_ge T' y' G' hr.hparams.2.2.1 hα_pos.le
  have hphiMid_hi := ctx.safeScorePhi_le T' y' G' hr.hparams.2.2.1 hα_pos.le
  set rMid := richStepMid ctx r c s
  have hrev'_sub : rMid.revCenters ⊆ rMid.readSet := by
    change (if heatIsReversal (ctx.D.inp.b_ext c.1) s then insert c r.revCenters else r.revCenters) ⊆ read'
    split_ifs
    · exact Finset.insert_subset_insert c hr.hrev_sub
    · exact hr.hrev_sub.trans (Finset.subset_insert _ _)
  have hdef'_nn : 0 ≤ rMid.primDefectSq := by
    change 0 ≤ if r.isExtra then r.primDefectSq else r.primDefectSq +
      ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ^ 2
    split_ifs; exact hr.hprim_def_nn
    linarith [hr.hprim_def_nn, sq_nonneg ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖]
  unfold richStepNumFailCond at hnum; push Not at hnum
  obtain ⟨hcnt_ok, hP1b, hP2b, hP4b, hcard_lt⟩ := hnum
  have hP1' : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G' i j‖ ≤ 2 * ctx.D.inp.A_bound := by
    have ht : checkP1 ctx G' = true := Bool.eq_true_of_not_eq_false hP1b
    unfold checkP1 at ht; exact of_decide_eq_true ht
  have hP2' : ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
      lpNorm4 (rMid.frozenRow ctx i) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := by
    have ht : checkP2 ctx rMid = true := Bool.eq_true_of_not_eq_false hP2b
    unfold checkP2 at ht; exact of_decide_eq_true ht
  have hP4' : ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore T' y' G' r.beta (r.rho0 * r.tau) i ≤ 8 * ctx.l := by
    have ht : checkP4 ctx T' y' G' r.beta (r.rho0 * r.tau) = true := Bool.eq_true_of_not_eq_false hP4b
    unfold checkP4 at ht; exact of_decide_eq_true ht
  obtain ⟨idx0, hidx0⟩ := hr.hinit_cell hnd
  have hic := ctx.initCells_spec.1 idx0 _ hidx0
  have hcs := hr.hcell_sub hnd
  obtain ⟨C_G0, hCG0_nn, hρC0, hG0_op⟩ := hic.2.2.2.2.2.2.1
  have hG'_inv : G' = (cutSchrodingerMat L ctx.D.inp.Q y' r.E_cur)⁻¹ := (Matrix.inv_eq_right_inv hpkg.2.1).symm
  have hG'_op : OpNormLe G' (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) := by
    have hEc_init : r.E_cur ∈ Set.Icc r.initLo r.initHi := ⟨hcs.1.trans hcs.2.2.2.2.1, hcs.2.2.2.2.2.trans hcs.2.2.1⟩
    have hwd := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok T' hT'_sub hT'_card hT'_loc y'
      hy'_out (fun x hx => (hy'_T x hx).1) (fun x hx => (hy'_T x hx).2)
      hic.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1 hCG0_nn hρC0 hG0_op hic.2.2.2.2.2.2.2
      hEc_init hEc_init (hG'_inv ▸ hP1')
    exact hG'_inv.symm ▸ hwd.2.2.2.2.2.2.1
  let rBase : RichHeatState ctx := { rMid with status := .active, queue := [], blockRevs := ∅ }
  have hrBase : RichInvariant ctx rBase :=
    { hinit_cell := fun _ => hr.hinit_cell hnd, hcell_sub := fun _ => hr.hcell_sub hnd, hcell_len := fun _ => hr.hcell_len hnd
      hlev_lt := hr.hlev_lt, hparams := hr.hparams, hT_sub := hT'_sub, hT_card := hT'_card, hT_loc := hT'_loc
      hy_out := hy'_out, hy_T := hy'_T, hinv := fun _ => ⟨hpkg.2.1, hpkg.2.2.1, hpkg.2.2.2⟩
      hG_op := fun _ => hG'_op, hP1 := fun _ => hP1', hP2 := fun _ => hP2', hP4 := fun _ => hP4'
      hP4_comp := fun h => by simp [rBase] at h, hcomp_exit := fun h => by simp [rBase] at h
      hpiv_loc := fun _ _ h => by simp [rBase, rMid, richStepMid] at h
      hblock := fun _ => ⟨Finset.empty_subset _, Nat.zero_le _, by simp [rBase], by simp [rBase]⟩
      hq_loc := fun _ _ h => by simp [rBase] at h
      hcnts := fun _ => ⟨hcard_lt, fun hl => hcnt_ok hl,
        fun hnl => by have h1 := (hr.hcnts hact).2.2 hnl; simp [rBase, rMid, richStepMid, h1.1, h1.2]⟩
      hphi_lo := hphiMid_lo, hphi_hi := hphiMid_hi, hphi_eq := fun _ => rfl
      hrev_sub := hrev'_sub, hprim_def_nn := hdef'_nn }
  exact hrBase

/-- Source of a `.numFail` initial state. -/
lemma b9_richInit_numFail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (h : (richInit ctx a).status = .numFail) : b9NumFailSrc ctx (richInit ctx a) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  revert h
  dsimp only [richInit]
  cases hc : ctx.initCells a.1 with
  | none => intro h; simp [deadRichState] at h
  | some c =>
    dsimp only; split_ifs with hE
    · have hic := ctx.initCells_spec.1 a.1 c hc
      set E0 := (c.1 + c.2.1) / 2
      set G0 := (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E0)⁻¹
      set β0 := ctx.D.inp.t ^ (-10 : ℝ)
      have hE0_Ioo : E0 ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi :=
        ⟨by dsimp only [E0]; linarith [hic.1, hE.1], by dsimp only [E0]; linarith [hic.2.2.1, hE.2]⟩
      have hE0_Icc : E0 ∈ Set.Icc c.1 c.2.1 := ⟨by dsimp only [E0]; linarith [hic.2.1], by dsimp only [E0]; linarith [hic.2.1]⟩
      obtain ⟨C_G0, hCG0_nn, hρC0, hG0_op⟩ := hic.2.2.2.2.2.2.1
      have hP1_0 : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
          (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G0 i j‖ ≤ 2 * ctx.D.inp.A_bound := fun i j hi hj => by
        have h1 := ctx.D.hG0_spatial E0 hE0_Ioo i.1 hi j.1 hj
        have hi_eq : (⟨i.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩ : {w // w ∈ ctx.D.inp.Q}) = i := Subtype.ext rfl
        have hj_eq : (⟨j.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hj).1⟩ : {w // w ∈ ctx.D.inp.Q}) = j := Subtype.ext rfl
        rw [hi_eq, hj_eq] at h1; linarith [ctx.D.inp.hA_ge1]
      have hwd := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok ∅ (Finset.empty_subset _) (by simp; positivity)
        (fun _ h => absurd h (Finset.notMem_empty _)) ctx.D.inp.y0 (fun _ _ => rfl)
        (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
        hic.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1 hCG0_nn hρC0 hG0_op hic.2.2.2.2.2.2.2 hE0_Icc hE0_Icc hP1_0
      let r0 : RichHeatState ctx :=
        { status := .active, readSet := ∅, yCur := ctx.D.inp.y0, initLo := c.1, initHi := c.2.1, rho0 := c.2.2
          E_cur := E0, cellLo := c.1, cellHi := c.2.1, tau := 1, beta := β0, level := 0, G_full := G0
          isExtra := false, nextPivot := none, queue := [], blockOrigin := Classical.choose ctx.D.inp.hB_ne
          blockRevs := ∅, revCenters := ∅, extraCount := 0, extraRevCount := 0, primCount := 0, primDefectSq := 0
          histH := fun _ _ => 0, cumScoreInc := fun _ => 0, baseScoreInc := fun _ => 0
          phiVal := ctx.safeScorePhi ∅ ctx.D.inp.y0 G0 β0 c.2.2, exitExcl := none }
      have hT0 : r0.T_ext = ∅ := by simp [r0, RichHeatState.T_ext]
      have hsc0 : ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore ∅ ctx.D.inp.y0 G0 β0 (c.2.2 * 1) i ≤ 3 * ctx.l := fun i => by
        rw [mul_one]; unfold HeatExecCtx.safeRowScore; dsimp only; split_ifs with hM hi
        · refine (rowScore_le_rowNormSq_div_beta _ _ (Real.rpow_pos_of_pos ht0 _) hic.2.2.2.1.le hM ⟨i, hi⟩).trans ?_
          have h4 := cutBoxX_rowNormSq_le_four ctx.D ∅ (Finset.empty_subset _) ctx.D.inp.y0 E0 G0
            (fun x hxQ hx => ctx.D.hreal_T0 x hxQ (by simpa using hx))
            (fun x hx => (ctx.D.hdamp_A0 x (by simpa using hx)).1) hwd.1 hwd.2.1 ⟨i, hi⟩
          have hinv : (4 : ℝ) / β0 = 4 * ctx.D.inp.t ^ (10 : ℝ) := by
            dsimp only [β0]; rw [div_eq_mul_inv, ← Real.rpow_neg ht0.le, neg_neg]
          have hpow : ctx.D.inp.t ^ (10 : ℝ) ≤ ctx.D.inp.t ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
          have ht2 : 4 * ctx.D.inp.t ^ (2 : ℝ) ≤ ctx.l := by
            have htq : ctx.D.inp.t ≤ 1 / 4 := ctx.ht_ok.2.2.1.trans (min_le_left _ _)
            have hsplit : ctx.D.inp.t ^ (2 : ℝ) = ctx.D.inp.t * ctx.D.inp.t := by
              rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
            have hl_eq : ctx.l = ctx.D.inp.t * ctx.D.inp.t ^ ePar := by
              unfold HeatExecCtx.l; rw [Real.rpow_add ht0, Real.rpow_one]
            have h4t : 4 * ctx.D.inp.t ≤ ctx.D.inp.t ^ ePar := by
              have h1 : ctx.D.inp.t ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
                have ht_tiny := (he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok).2.2.1
                exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 / (10 : ℝ) ^ 26) ≤ 1 / 2)).trans (ht_tiny.trans (by norm_num))
              have h2 : ctx.D.inp.t ^ (1 / 2 : ℝ) ≤ ctx.D.inp.t ^ ePar :=
                Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
              have hsq : ctx.D.inp.t = ctx.D.inp.t ^ (1 / 2 : ℝ) * ctx.D.inp.t ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add ht0]; norm_num
              calc 4 * ctx.D.inp.t = (4 * ctx.D.inp.t ^ (1 / 2 : ℝ)) * ctx.D.inp.t ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← hsq]
                _ ≤ 1 * ctx.D.inp.t ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [h1]) (Real.rpow_nonneg ht0.le _)
                _ = ctx.D.inp.t ^ (1 / 2 : ℝ) := one_mul _
                _ ≤ ctx.D.inp.t ^ ePar := h2
            rw [hsplit, hl_eq]
            calc 4 * (ctx.D.inp.t * ctx.D.inp.t) = ctx.D.inp.t * (4 * ctx.D.inp.t) := by ring
              _ ≤ ctx.D.inp.t * ctx.D.inp.t ^ ePar := mul_le_mul_of_nonneg_left h4t ht0.le
          exact (div_le_div_of_nonneg_right h4 (Real.rpow_nonneg ht0.le _)).trans (by linarith only [hinv, hpow, ht2, hl_pos])
        · positivity
        · positivity
      have hP2_0 : ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
          lpNorm4 (r0.frozenRow ctx i) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := fun i hi => by
        have hrow := ctx.D.hG0_row4 E0 hE0_Ioo i.1 hi
        have heq_sum : ∑ j : {w // w ∈ ctx.D.inp.Q}, ‖r0.frozenRow ctx i j‖ ^ 4 =
            ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0.attach,
              ‖G0 ⟨i.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩ ⟨j.1, ctx.D.inp.hA0_sub_Q j.2⟩‖ ^ 4 := by
          have hfr : ∀ j : {w // w ∈ ctx.D.inp.Q}, ‖r0.frozenRow ctx i j‖ ^ 4 =
              if j.1 ∈ ctx.D.inp.A0 then ctx.D.inp.t ^ 2 * ‖G0 i j‖ ^ 4 else 0 := fun j => by
            have h1 : r0.frozenRow ctx i j = r0.liveRow ctx i j := by unfold RichHeatState.frozenRow; split_ifs <;> simp [r0] at *
            rw [h1]; simp only [RichHeatState.liveRow, hT0, Finset.sdiff_empty]
            by_cases hjA : j.1 ∈ ctx.D.inp.A0
            · simp only [hjA, ↓reduceIte, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
              rw [show (Real.sqrt ctx.D.inp.t) ^ 4 = ((Real.sqrt ctx.D.inp.t) ^ 2) ^ 2 by ring, Real.sq_sqrt ht0.le]
            · simp [hjA]
          simp_rw [hfr]; rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : {w // w ∈ ctx.D.inp.A0}))
            (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun j _ => ⟨⟨j.1, ctx.D.inp.hA0_sub_Q j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        unfold lpNorm4; rw [heq_sum]; refine hrow.trans ?_
        unfold HeatExecCtx.H_val; have hA := ctx.D.inp.hA_ge1; have hH : 0 ≤ (ctx.D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := by positivity
        nlinarith only [hA, hH]
      have hN_pos : 0 < ctx.N := by
        unfold HeatExecCtx.N; refine Nat.floor_pos.mpr ?_
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold ehPar; norm_num)
      have hr0 : RichInvariant ctx r0 :=
        { hinit_cell := fun _ => ⟨a.1, hc⟩, hcell_sub := fun _ => ⟨le_rfl, hic.2.1, le_rfl, hE0_Ioo, hE0_Icc⟩
          hcell_len := fun _ => by simp only [r0, scheduleTau, mul_one]; exact hic.2.2.2.2.2.1
          hlev_lt := by change 0 < ctx.J_max; unfold HeatExecCtx.J_max; omega
          hparams := ⟨hic.2.2.2.1, hic.2.2.2.2.1, Real.rpow_nonneg ht0.le _, zero_lt_one,
            scheduleTau_succ_le ht0 ht1 0, by change 1 ≤ scheduleTau ctx.D.inp.t 0; simp [scheduleTau]⟩
          hT_sub := by rw [hT0]; exact Finset.empty_subset _
          hT_card := by rw [hT0]; simp; positivity
          hT_loc := by rw [hT0]; simp
          hy_out := fun _ _ => rfl, hy_T := by rw [hT0]; simp
          hinv := fun _ => ⟨hwd.1, hwd.2.1, hwd.2.2.1⟩, hG_op := fun _ => hwd.2.2.2.2.2.2.1
          hP1 := fun _ => hP1_0, hP2 := fun _ => hP2_0
          hP4 := fun _ i => by simpa [r0, hT0] using (hsc0 i).trans (by linarith only [hl_pos])
          hP4_comp := fun h => by simp [r0] at h, hcomp_exit := fun h => by simp [r0] at h
          hpiv_loc := fun _ _ h => by simp [r0] at h
          hblock := fun _ => ⟨Finset.empty_subset _, Nat.zero_le _, by simp [r0], by simp [r0]⟩
          hq_loc := fun _ _ h => by simp [r0] at h
          hcnts := fun _ => ⟨by simpa [r0] using hN_pos,
            fun _ => ⟨by simp [r0]; positivity, by simp [r0]; positivity, by simp [r0]; positivity⟩, fun _ => ⟨rfl, rfl⟩⟩
          hphi_lo := ctx.safeScorePhi_ge ∅ ctx.D.inp.y0 G0 (Real.rpow_nonneg ht0.le _) hic.2.2.2.1.le
          hphi_hi := ctx.safeScorePhi_le ∅ ctx.D.inp.y0 G0 (Real.rpow_nonneg ht0.le _) hic.2.2.2.1.le
          hphi_eq := fun _ => by simp [r0, hT0], hrev_sub := Finset.Subset.rfl, hprim_def_nn := le_rfl }
      exact b9_advanceLevels_numFail ctx a ctx.J_max r0 hr0 rfl rfl rfl (zero_add _)
    · intro h; simp [deadRichState] at h

/-- A non-dead, non-spatial state has no `.numFail` source. -/
lemma b9_not_numFailSrc (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k ≤ ctx.N)
    (hst : (richRun ctx a k ω).status = .numFail) : ¬ b9NumFailSrc ctx (richRun ctx a k ω) := by
  have hnd : (richRun ctx a k ω).status ≠ .deadBranch := by rw [hst]; decide
  have hns : (richRun ctx a k ω).status ≠ .spatialFail := by rw [hst]; decide
  rintro (⟨x, hx, hlt⟩ | h1 | h2)
  · exact absurd (richRun_defect_budget_of_not_fail ctx a hω hk hnd x hx) (not_le.mpr hlt)
  · rw [richRun_checkP1_of_not_fail ctx a hω hk hnd hns] at h1; cases h1
  · rw [richRun_checkP2_of_not_fail ctx a hω hk hnd hns] at h2; cases h2

/-- **The heat branch never fails numerically off `concreteBranchFail ctx a`.** -/
theorem richRun_no_numFail_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) :
    ∀ k ≤ ctx.N, (richRun ctx a k ω).status ≠ .numFail := by
  intro k; induction k with
  | zero =>
    intro hk h
    exact b9_not_numFailSrc ctx a hω hk h (b9_richInit_numFail ctx a h)
  | succ k ih =>
    intro hk h
    have hkN : k < ctx.N := hk
    by_cases hact : (richRun ctx a k ω).status = .active
    swap
    · have hrun : richRun ctx a (k + 1) ω = richRun ctx a k ω := by
        dsimp only [richRun]; rw [ite_eq_right hact]
      rw [hrun] at h; exact ih hkN.le h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a k ω).2.1 hact).2
    have hcn : c ∉ (richRun ctx a k ω).readSet := ((richRun_basic ctx a k ω).1 c hc).2
    have hrun : richRun ctx a (k + 1) ω = richStepWith ctx a (richRun ctx a k ω) c (ω c) := by
      dsimp only [richRun]; rw [ite_eq_left hact, hc]
    have hsrc := b9_not_numFailSrc ctx a hω hk h
    rw [hrun] at h hsrc
    revert h hsrc
    unfold richStepWith; dsimp only
    by_cases hsp : (projBranchState ctx (richRun ctx a k ω)).spatialStopTriggered c (ω c) = true
    · rw [ite_eq_left hsp]; intro h _; simp at h
    rw [ite_eq_right hsp]
    have hnum : ¬ richStepNumFailCond ctx (richStepMid ctx (richRun ctx a k ω) c (ω c)) := by
      have hcnt := (richRun_counters_ok_of_not_fail ctx a hω).2.2.1 k hkN hact c hc
      have h12 := richStepMid_checkP1P2_of_not_fail ctx a hω hkN hact hc (Bool.eq_false_of_not_eq_true hsp)
      have h4 := richRun_P4_mid_of_not_fail ctx a hω hact hc
      dsimp only at hcnt
      rintro (⟨hl, h1 | h1 | h1⟩ | h1 | h1 | h1 | h1)
      · exact absurd (hcnt.1 hl).1 (not_lt.mpr h1)
      · exact absurd (hcnt.1 hl).2.1 (not_lt.mpr h1)
      · exact absurd (hcnt.1 hl).2.2 (not_lt.mpr h1)
      · rw [h12.1] at h1; cases h1
      · rw [h12.2] at h1; cases h1
      · rw [h4] at h1; cases h1
      · exact absurd hcnt.2 (not_lt.mpr h1)
    rw [ite_eq_right hnum]
    have hinv := richRun_invariant ctx a k ω
    cases popUnreadQueue ctx (richStepMid ctx (richRun ctx a k ω) c (ω c)).readSet
        (richStepMid ctx (richRun ctx a k ω) c (ω c)).queue with
    | some q => intro h _; simp at h
    | none =>
      intro h hsrc
      exact hsrc (b9_advanceLevels_numFail ctx a _ _
        (b9_rBase_invariant ctx _ hinv hact c hc hcn (ω c) hnum) rfl rfl rfl (by
          change (richRun ctx a k ω).level + (ctx.J_max - (richRun ctx a k ω).level) = ctx.J_max
          have := hinv.hlev_lt; omega) h)

end NoNumFail

end

end Anderson3D.HeatExec
