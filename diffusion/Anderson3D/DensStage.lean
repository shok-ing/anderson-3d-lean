import Anderson3D.DensReset1

/-!
# Site densities: the change of a site record in one stage

`coreR a r = κ⁻¹` is kept by the sweep on coupled sites. Hence, for a site which is coupled after a
stage, `κ⁻¹` changes only by the two resets, each by at most `4 · budget`, up to the stored precision.

* `sweep_core_eq` : pointwise, a site coupled after the sweep was coupled before it, with the same `κ⁻¹`.
* `mid_core_shift` : the change through sweep and first reset, at every energy off the cuts.
* `commit_core_shift` : the change through commit and second reset.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {I : Incl P} {π : Par}

/-- The contribution of the stored precision `t^5000` at the two ends of stage `s`. -/
def precBd (H : HorizonConfig P) (s : ℕ) : ℝ :=
  8 * H.clock s ^ (5000 : ℕ) + 8 * H.clock (s + 1) ^ (5000 : ℕ)

lemma precBd_nonneg (H : HorizonConfig P) (s : ℕ) : 0 ≤ precBd H s := by
  have h1 := pow_nonneg (H.clock_pos s).le (5000 : ℕ)
  have h2 := pow_nonneg (H.clock_pos (s + 1)).le (5000 : ℕ)
  unfold precBd; linarith

/-- **`κ⁻¹` is Lipschitz in the record** between two legal states with the same report. -/
theorem coreR_sub_le {η₁ η₂ : Torus3D H.L → Bool} {st₁ st₂ : GlobalStageState H.L}
    (hS : CoreSmall P π (sweepKc P)) (I : Incl P)
    (h1 : LegalStageBoundary P H η₁ st₁) (h2 : LegalStageBoundary P H η₂ st₂) {i : Torus3D H.L}
    (hi1 : i ∈ st₁.activeSet) (hi2 : i ∈ st₂.activeSet) (hk : (st₁.site i).kind = .coupled)
    (ha : (st₁.site i).a = (st₂.site i).a) :
    ‖coreR (st₂.site i).a (st₂.site i).rExact - coreR (st₁.site i).a (st₁.site i).rExact‖ ≤
      4 * ‖(st₂.site i).rExact - (st₁.site i).rExact‖ := by
  have ht : 0 ≤ st₁.t := by rw [h1.t_eq]; exact (H.clock_pos _).le
  have hal := abs_le_lam H ht (h1.coupled_cons i hi1 hk)
  have hne : ∀ {r : ℂ}, P.c_r ≤ r.im → r ≠ 0 := by
    intro r hr h0
    rw [h0, Complex.zero_im] at hr
    exact absurd P.hcr_pos (not_lt.2 hr)
  have b1 := h1.r_bounds i hi1
  have b2 := h2.r_bounds i hi2
  have hlC : H.lam * P.C_r ≤ 1 / 2 := (hS.spec H I (sweepKc_nonneg P) 0 le_rfl).1
  have h := coreR_reset (a := (st₁.site i).a) (r := (st₁.site i).rExact)
    (z := (st₂.site i).rExact - (st₁.site i).rExact) (hne b1.1)
    (by rw [add_sub_cancel]; exact hne b2.1) hal b1.2.2 (by rw [add_sub_cancel]; exact b2.2.2) hlC
  rw [add_sub_cancel] at h
  rw [← ha]; exact h

/-- Between two energies of one cell the exact records differ by the stored precision only. -/
theorem rExact_cell {X : Type} {V : X → Type} {ω : FullOmega H.L H.m X V} {s : ℕ}
    {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} (h : FamRegular s ω st cuts) {E e : ℝ}
    (hE : E ∈ Ioo P.u P.v) (he : e ∈ Ioo P.u P.v) (hEn : E ∉ (cuts : Set ℝ)) (hen : e ∉ (cuts : Set ℝ))
    (hs : Replay.sameCell cuts E e) {i : Torus3D H.L} (hi : i ∈ (st E).activeSet) {t : ℝ}
    (ht : ∀ x ∈ Ioo P.u P.v, x ∉ (cuts : Set ℝ) → (st x).t = t) :
    ‖((st E).site i).rExact - ((st e).site i).rExact‖ ≤ 2 * t ^ (5000 : ℕ) := by
  have hi' : i ∈ (st e).activeSet := by rw [← h.activeSet_const hE he hs]; exact hi
  have h1 := h.stored_prec E hE hEn i hi
  have h2 := h.stored_prec e he hen i hi'
  rw [ht E hE hEn] at h1
  rw [ht e he hen, ← h.stored_const E hE e he hs i] at h2
  have h3 : ((st E).site i).rExact - ((st e).site i).rExact =
      (((st E).site i).rStored - ((st e).site i).rExact) -
        (((st E).site i).rStored - ((st E).site i).rExact) := by ring
  rw [h3]
  linarith [norm_sub_le (((st E).site i).rStored - ((st e).site i).rExact)
    (((st E).site i).rStored - ((st E).site i).rExact)]

section Sweep

variable {X : Type} [Fintype X] [DecidableEq X] {V : X → Type} [∀ c, Fintype (V c)]
  [∀ c, DecidableEq (V c)] {Qx Qmx : FamPred H X V} {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V}
  {s : Fin H.m} {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} {C_ord c_o ε : ℝ}

omit [Fintype X] [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] in
/-- **The sweep keeps `κ⁻¹`**: a site coupled after the sweep was coupled at entry, with the same `κ⁻¹`. -/
theorem sweep_core_eq (hS : SigmaSmall P H π) (hR : AllRooms P H I π s ε) (hO : SchedOK D ω s)
    (hεd : P.C_ell * Real.sqrt (P.w * H.clock s) ≤ ε)
    (hin : bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts) {e : ℝ} (he : e ∈ Ioo P.u P.v)
    (hen : e ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (hCom : TrialsCommitted (D.sched s) ω (D.dec ω s st_in e) (st_in e)) {i : Torus3D H.L}
    (hk : ((execSweepStateM D ω s st_in e).site i).kind = .coupled) :
    ((st_in e).site i).kind = .coupled ∧
      coreR ((execSweepStateM D ω s st_in e).site i).a ((execSweepStateM D ω s st_in e).site i).rExact =
        coreR ((st_in e).site i).a ((st_in e).site i).rExact := by
  have hn' := mem_execCuts_of_prev hen
  have hF : FamRegular s.val ω st_in prevCuts := hin.1.2
  have hbB := hin.1.1 e he hn'
  have hb : BufferedLegal P H (BfSplice P H I π s) s (fullOmegaTrueSign ω) (st_in e) :=
    splice_input hbB.1.buf
  obtain ⟨O, hOK, hsite⟩ := sweep_outcome_of_entry (D.sched s) ω (D.dec ω s st_in e) hS.sweep
    hO.valid hCom hb hO.rule hO.seed (hF.sign_cons e he hn') (hin.2.aux e he hn')
    (four_lam_le H I (sweepKc_nonneg P) hS.core s (s + 1))
    (hεd.trans (by linarith [hR.splice.M_aux]))
  have hsite' : (execSweepStateM D ω s st_in e).site i = O.states O.n i := congrFun hsite i
  rw [hsite'] at hk ⊢
  exact kappa_of_outcomeK hOK O.n le_rfl i hk

omit [Fintype X] [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] in
/-- After the sweep the record of a coupled site is nonzero and bounded by `C_r`. -/
theorem sweep_r_of_core (hS : SigmaSmall P H π) (hR : AllRooms P H I π s ε) (hO : SchedOK D ω s)
    (hεd : P.C_ell * Real.sqrt (P.w * H.clock s) ≤ ε)
    (hin : bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts) {e : ℝ} (he : e ∈ Ioo P.u P.v)
    (hen : e ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (hCom : TrialsCommitted (D.sched s) ω (D.dec ω s st_in e) (st_in e)) {i : Torus3D H.L}
    (hi : i ∈ (execSweepStateM D ω s st_in e).activeSet) :
    ((execSweepStateM D ω s st_in e).site i).rExact ≠ 0 ∧
      ‖((execSweepStateM D ω s st_in e).site i).rExact‖ ≤ P.C_r := by
  have hn' := mem_execCuts_of_prev hen
  have hF : FamRegular s.val ω st_in prevCuts := hin.1.2
  have hbB := hin.1.1 e he hn'
  have hb : BufferedLegal P H (BfSplice P H I π s) s (fullOmegaTrueSign ω) (st_in e) :=
    splice_input hbB.1.buf
  obtain ⟨O, hOK, hsite⟩ := sweep_outcome_of_entry (D.sched s) ω (D.dec ω s st_in e) hS.sweep
    hO.valid hCom hb hO.rule hO.seed (hF.sign_cons e he hn') (hin.2.aux e he hn')
    (four_lam_le H I (sweepKc_nonneg P) hS.core s (s + 1))
    (hεd.trans (by linarith [hR.splice.M_aux]))
  obtain ⟨hr, -, -⟩ := sweep_r_and_core I π (idx := Par.spliceIdx s) (hidx := Par.spliceIdx_mono s) O
    hOK (sweepKc_nonneg P) le_rfl hS.core hb hbB.2 (execSweepStateM D ω s st_in e) hsite
  have h := hr i hi
  refine ⟨fun h0 => ?_, h.2.2.trans ((BfSplice P H I π s).hC_r s)⟩
  have h1 := ((BfSplice P H I π s).hc_r s).trans h.1
  rw [h0, Complex.zero_im] at h1
  exact absurd P.hcr_pos (not_lt.2 h1)

omit [Fintype X] [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] in
/-- **Sweep and first reset change `κ⁻¹` by at most `4 ε`**, up to the stored precision: only the
displacement at ONE energy `e` of the cell is used. -/
theorem mid_core_shift (hS : SigmaSmall P H π) (hR : AllRooms P H I π s ε) (hO : SchedOK D ω s)
    (hεd : P.C_ell * Real.sqrt (P.w * H.clock s) ≤ ε)
    (hin : bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts) {C₁ : ℝ}
    (hmid : bufMidC I π C_ord c_o (ExtraQm π C₁ Qmx) (s + 1) ω (execNextM D ω s st_in)
      (execCutsM D ω s st_in prevCuts))
    (hCom : ∀ e ∈ Ioo P.u P.v, e ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      TrialsCommitted (D.sched s) ω (D.dec ω s st_in e) (st_in e)) {Sc : InstallScales} {i : Torus3D H.L}
    {E e : ℝ} (hE : E ∈ Ioo P.u P.v) (hEn : E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (he : e ∈ Ioo P.u P.v) (hen : e ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (hc : Replay.sameCell (execCutsM D ω s st_in prevCuts) E e)
    (hroot : RootAt P H I π Sc s (fullOmegaTrueSign ω) ε (execSweepStateM D ω s st_in e)
      (execZM D ω s st_in e))
    (hk : ((execNextM D ω s st_in E).site i).kind = .coupled) :
    ((st_in E).site i).kind = .coupled ∧
      ‖coreR ((execNextM D ω s st_in E).site i).a ((execNextM D ω s st_in E).site i).rExact -
        coreR ((st_in E).site i).a ((st_in E).site i).rExact‖ ≤
        4 * ε + precBd H s := by
  have hFi : FamRegular s.val ω st_in prevCuts := hin.1.2
  have hFm : FamRegular (s.val + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts) := hmid.1.2
  have hEp := mem_execCuts_of_prev hEn
  have hep := mem_execCuts_of_prev hen
  have hcp : Replay.sameCell prevCuts E e := GapC.sameCell_mono Finset.subset_union_left hc
  have legI : ∀ x ∈ Ioo P.u P.v, x ∉ (prevCuts : Set ℝ) →
      LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in x) ∧ (st_in x).t = H.clock s := fun x hx hn => by
    have h := (hin.1.1 x hx hn).1.buf
    exact ⟨h.legal, by rw [h.legal.t_eq, h.stage_eq]⟩
  have legM : ∀ x ∈ Ioo P.u P.v, x ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      LegalStageBoundary P H (fullOmegaTrueSign ω) (execNextM D ω s st_in x) ∧
        (execNextM D ω s st_in x).t = H.clock (s + 1) := fun x hx hn => by
    have h := (hmid.1.1 x hx hn).1.buf
    exact ⟨h.legal, by rw [h.legal.t_eq, h.stage_eq]⟩
  have act : ∀ {st : GlobalStageState H.L}, (st.site i).kind = .coupled → i ∈ st.activeSet := fun h =>
    mem_active_of_ne (by rw [h]; exact fun h => by cases h)
  -- the energy `e`
  have hke : ((execNextM D ω s st_in e).site i).kind = .coupled := by
    rw [← hFm.kind_const E hE e he hc i]; exact hk
  have hks : ((execSweepStateM D ω s st_in e).site i).kind = .coupled := hke
  obtain ⟨hie, hce⟩ := sweep_core_eq hS hR hO hεd hin he hen (hCom e he hen) hks
  have hias : i ∈ (execSweepStateM D ω s st_in e).activeSet := act hks
  have hkE : ((st_in E).site i).kind = .coupled := by
    rw [hFi.kind_const E hE e he hcp i]; exact hie
  refine ⟨hkE, ?_⟩
  -- `κ⁻¹` through the reset at `e`
  have hme : ((execNextM D ω s st_in e).site i).a = ((execSweepStateM D ω s st_in e).site i).a := rfl
  have hre : ((execNextM D ω s st_in e).site i).rExact =
      ((execSweepStateM D ω s st_in e).site i).rExact + execZM D ω s st_in e ⟨i, hias⟩ :=
    dite_eq_left hias
  have legE := legM e he hen
  have hlC := hS.core.spec H I (sweepKc_nonneg P) 0 le_rfl
  have hreset : ‖coreR ((execNextM D ω s st_in e).site i).a ((execNextM D ω s st_in e).site i).rExact -
      coreR ((execSweepStateM D ω s st_in e).site i).a ((execSweepStateM D ω s st_in e).site i).rExact‖ ≤
      4 * ε := by
    have b := legE.1.r_bounds i (act hke)
    have ha := abs_le_lam H (by rw [legE.2]; exact (H.clock_pos _).le) (legE.1.coupled_cons i (act hke) hke)
    rw [hme] at ha ⊢
    have hbe := sweep_r_of_core hS hR hO hεd hin he hen (hCom e he hen) hias
    have hne2 : ((execNextM D ω s st_in e).site i).rExact ≠ 0 := fun h0 => by
      have := b.1; rw [h0, Complex.zero_im] at this; exact absurd P.hcr_pos (not_lt.2 this)
    rw [hre] at b hne2 ⊢
    exact (coreR_reset hbe.1 hne2 ha hbe.2 b.2.2 hlC.1).trans
      (mul_le_mul_of_nonneg_left (hroot.small ⟨i, hias⟩) (by norm_num))
  rw [hce] at hreset
  -- transport to `E`
  have t1 := (coreR_sub_le hS.core I legE.1 (legM E hE hEn).1 (act hke) (act hk) hke
    (hFm.a_const E hE e he hc i).symm).trans (mul_le_mul_of_nonneg_left
      (rExact_cell hFm hE he hEn hen hc (act hk) fun x hx hn => (legM x hx hn).2) (by norm_num))
  have hd := rExact_cell hFi hE he hEp hep hcp (act hkE) fun x hx hn => (legI x hx hn).2
  rw [norm_sub_rev] at hd
  have t2 := (coreR_sub_le hS.core I (legI E hE hEp).1 (legI e he hep).1 (act hkE) (act hie) hkE
    (hFi.a_const E hE e he hcp i)).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have tri := norm_add₃_le
    (a := coreR ((execNextM D ω s st_in E).site i).a ((execNextM D ω s st_in E).site i).rExact -
      coreR ((execNextM D ω s st_in e).site i).a ((execNextM D ω s st_in e).site i).rExact)
    (b := coreR ((execNextM D ω s st_in e).site i).a ((execNextM D ω s st_in e).site i).rExact -
      coreR ((st_in e).site i).a ((st_in e).site i).rExact)
    (c := coreR ((st_in e).site i).a ((st_in e).site i).rExact -
      coreR ((st_in E).site i).a ((st_in E).site i).rExact)
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at tri
  unfold precBd
  linarith

end Sweep

section Commit

variable {X : Type} [Fintype X] [DecidableEq X] {V : X → Type} [∀ c, Fintype (V c)]
  [∀ c, DecidableEq (V c)] {Qm : FamPred H X V} {C_ord c_o : ℝ} {ε : ℕ → ℝ}

omit [Fintype X] [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] in
/-- **Commit and second reset change `κ⁻¹` by at most `4 ε`** on every coupled survivor. -/
theorem commit_core_shift (hS : CoreSmall P π (sweepKc P))
    (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4)
    (hR : ∀ s, AllRooms P H I π s (ε s)) (D : CommitFamily3 I π C_ord c_o Qm ε)
    (ω : FullOmega H.L H.m X V) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) {i : Torus3D H.L} :
    let N := GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb)
    E ∉ (N.stageCuts : Set ℝ) → ((N.nextState E).site i).kind = .coupled →
    ((pre.nextState E).site i).kind = .coupled ∧
      ((N.nextState E).site i).a = ((pre.nextState E).site i).a ∧
      ‖coreR ((N.nextState E).site i).a ((N.nextState E).site i).rExact -
        coreR ((pre.nextState E).site i).a ((pre.nextState E).site i).rExact‖ ≤ 4 * ε s := by
  intro N hn hk
  set C := D ω s hclear pre hb with hC
  have hn' : E ∉ (C.cuts : Set ℝ) := hn
  have hnp : E ∉ (pre.stageCuts : Set ℝ) := fun h => hn' (C.cuts_sup h)
  have hm := (hb.1.1 E hE hnp).1
  have hleg : LegalStageBoundary P H (fullOmegaTrueSign ω) (N.nextState E) :=
    ((commitStep3 hNum h4 hR D ω s hclear pre hb).hlegal E hE hn).2
  have hi : i ∈ (N.nextState E).activeSet := mem_active_of_ne (by rw [hk]; exact fun h => by cases h)
  set Z := applySimultaneousCommit (pre.nextState E) P.σ (fullOmegaTrueSign ω) (C.V E) (C.F E) with hZ
  have hiZ : i ∈ Z.activeSet := hi
  obtain ⟨g1, -, g3, g4, -, g6, -⟩ := applySimultaneousCommit_site_surv (pre.nextState E) P.σ
    (fullOmegaTrueSign ω) (C.V E) (C.F E) hiZ
  have hkZ : (Z.site i).kind = .coupled := hk
  have hkp : ((pre.nextState E).site i).kind = .coupled := g3 ▸ hkZ
  have ha : ((N.nextState E).site i).a = ((pre.nextState E).site i).a := g4
  let zz := secondResetZ (P := P) (H := H) C.b (fullOmegaTrueSign ω) (pre.nextState E) (C.V E) (C.F E)
  have hr : ((N.nextState E).site i).rExact = ((pre.nextState E).site i).rExact + zz ⟨i, hiZ⟩ := by
    have h : ((N.nextState E).site i).rExact = (Z.site i).rExact + zz ⟨i, hiZ⟩ := dite_eq_left hiZ
    rw [h, g6]
  obtain ⟨K, R_F, C_inv, J, hθ, -, -⟩ := C.core E hE hn'
  have hz : ‖zz‖ ≤ ε s := (preCommitAnalytic_of_buffered (Bf_ord P H I π) (BfMid_ord P H I π)
    (BfMid_nested_Bf P H I π (s + 1)) hm.buf K J (fun i => C.rs E i.1) (C.rs_near E hE hn')).hz₂.trans hθ
  refine ⟨hkp, ha, (coreR_sub_le hS I hm.buf.legal hleg g1 hi hkp ha.symm).trans ?_⟩
  rw [hr, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm zz ⟨i, hiZ⟩).trans hz) (by norm_num)

end Commit

end

end Anderson3D.Dens
