import Anderson3D.GapBIn1

/-!
# Part B inputs, section 2: heat entry data from states whose exact variables move with the energy

`HeatExec.mkHeatEntryData` asks that the *whole* site record, including `rExact`, be constant on the
energy cell, and that the state be legal at every energy of it. For the run only the kind, the
report `a`, the stored variable `rStored` and the pending flag are cell-constant (`rExact` solves the
reset equation at its own energy), and a cell of the node cuts may contain remote cuts of the run.

Here the entry estimates are taken at each legal energy from the state at that energy
(`entryStatic_of_state`, `entryG0_of_state`) for one fixed box input which agrees with the *stored*
records on the cut box, and are extended across finitely many exceptional energies by continuity of
the cut-box resolvent (`mkEntryOfFacts`).

**Where `rStored ≈ rExact` is used.** Only through `LegalStageBoundary.stored_prec`,
`‖rStored - rExact‖ ≤ t^5000` at each active site and each legal energy:
* lower/upper bounds on `Im rStored` and `‖rStored‖` (`EntryStatic.damp`, `EntryStatic.ext`), which need
  only `t^5000 ≤ c_r / 2`;
* the comparison of the cut-box resolvent (built from `rStored`) with the full resolvent (built from
  `rExact`), with error `t^4950` per row, hence `EntryG0.spatial` and `EntryG0.row4`;
* the entry defect `EntryG0.defect`, with error `C t^5000 + C t^4950 ≤ t / 2`.
After entry the heat process reads `rStored` only.
-/

namespace Anderson3D.GapBIn

open scoped BigOperators Matrix
open Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatDynamics
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open AndersonTools
open AndersonTools.Freedman

open private mkHeatEntry_geom mkHeatEntry_diag mkHeatEntry_cell_transfer_at mkHeatEntry_G0_spatial
  mkHeatEntry_G0_row4 mkHeatEntry_G0_defect from Anderson3D.HeatProcessExec

noncomputable section

/-- Energy-independent entry facts of a box input (independent of the inverse). -/
structure EntryStatic (P : ScaleParams) {L : ℕ} [NeZero L] (inp : HeatBoxInput L) : Prop where
  diam : ∀ x ∈ inp.Q, ∀ y ∈ inp.Q, (torusL1Dist L x y : ℝ) ≤ inp.t ^ (-10 : ℝ)
  large : inp.t ^ (-10 : ℝ) < (L : ℝ)
  wrap : 4 * (Nat.ceil (2 * (P.C_met * inp.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < L
  nbhd : ∀ b ∈ inp.B, ∀ x : Torus3D L, (torusL1Dist L x b : ℝ) ≤ 2 * inp.t ^ (-4 : ℝ) → x ∈ inp.Q
  no_cut : ∀ x ∈ inp.Q, x ∉ inp.A0 → ∀ w : Torus3D L, torusAdj L x w → w ∈ inp.Q
  metric : ∀ x z : Torus3D L, (1 / 2 : ℝ) * (torusL1Dist L x z : ℝ) -
    P.C_met * inp.t ^ (-(103 / 100 : ℝ)) ≤ collapsedDist L (inp.Q \ inp.A0) x z
  y_bd : ∀ x ∈ inp.Q, ‖inp.y0 x‖ ≤ heatEntryCin P
  y_real : ∀ x ∈ inp.Q, x ∉ inp.A0 → (inp.y0 x).im = 0
  damp : ∀ x ∈ inp.A0, heatEntryCD P * inp.t ≤ -(inp.y0 x).im ∧ -(inp.y0 x).im ≤ heatEntryCin P * inp.t
  report : ∀ x ∈ heatNearSet inp \ inp.B, inp.b_ext x ^ 2 + inp.t = inp.lam ^ 2
  ext : ∀ x ∈ heatNearSet inp \ inp.B, ‖inp.r_ext x‖ ≤ heatEntryCin P ∧
    heatEntryCD P ≤ (inp.r_ext x).im ∧ inp.y0 x = (inp.b_ext x : ℂ) - (inp.t : ℂ) * inp.r_ext x

/-- Entry resolvent bounds of a box input at one energy. -/
structure EntryG0 {L : ℕ} [NeZero L] (inp : HeatBoxInput L) (E : ℝ) : Prop where
  spatial : ∀ i (hi : i ∈ heatNearSet inp), ∀ j (hj : j ∈ heatNearSet inp),
    (1 + (torusL1Dist L i j : ℝ)) ^ betaPar *
      ‖(cutSchrodingerMat L inp.Q inp.y0 E)⁻¹
        ⟨i, inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩
        ⟨j, inp.hA0_sub_Q (Finset.mem_filter.mp hj).1⟩‖ ≤ inp.A_bound
  row4 : ∀ i (hi : i ∈ heatNearSet inp),
    Real.sqrt (Real.sqrt (inp.t ^ 2 * ∑ j ∈ inp.A0.attach,
      ‖(cutSchrodingerMat L inp.Q inp.y0 E)⁻¹
        ⟨i, inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩
        ⟨j.1, inp.hA0_sub_Q j.2⟩‖ ^ 4)) ≤ inp.A_bound * (inp.t ^ (1 + deltaPar)) ^ (1 / 4 : ℝ)
  defect : ∀ x (hx : x ∈ heatNearSet inp \ inp.B),
    ‖heatDefect (inp.b_ext x) inp.t (inp.r_ext x)
      ((cutSchrodingerMat L inp.Q inp.y0 E)⁻¹
        ⟨x, inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1⟩
        ⟨x, inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1⟩)‖ ≤ inp.t

lemma cutSchrodingerMat_congr {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) {y y' : Torus3D L → ℂ}
    (h : ∀ x ∈ Q, y x = y' x) (E : ℝ) : cutSchrodingerMat L Q y E = cutSchrodingerMat L Q y' E := by
  funext i j; unfold cutSchrodingerMat; rw [h i.1 i.2]

/-- Box input with the diagonal, reports and stored variables replaced by those of a state. -/
def rawInp {L : ℕ} [NeZero L] (inp : HeatBoxInput L) (st : GlobalStageState L) : HeatBoxInput L :=
  { inp with
    y0 := st.storedDiag
    b_ext := fun x => (st.site x).a
    r_ext := fun x => (st.site x).rStored }

/-- `inp` is the clearing box of `B` in the state `st`, agreeing with its stored records on `Q`. -/
structure BoxOfState (P : ScaleParams) (H : HorizonConfig P) (st : GlobalStageState H.L)
    (B : Finset (Torus3D H.L)) (inp : HeatBoxInput H.L) : Prop where
  Q_eq : inp.Q = clearingCutBox H.L st.terminalSet B (clearingRInner st.t)
  A0_eq : inp.A0 = inp.Q ∩ st.activeSet
  B_eq : inp.B = B
  t_eq : inp.t = st.t
  lam_eq : inp.lam = H.lam
  A_eq : inp.A_bound = heatEntryABound P
  y0_eq : ∀ x ∈ inp.Q, inp.y0 x = st.storedDiag x
  b_eq : ∀ x ∈ inp.Q, inp.b_ext x = (st.site x).a
  r_eq : ∀ x ∈ inp.Q, inp.r_ext x = (st.site x).rStored

section OneState

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
  {st : GlobalStageState H.L} (hleg : LegalStageBoundary P H η st)
  {s : ℕ} (hclear : s + 1 ≤ H.J_clear) (hstage : st.stage = s + 1)
  {B : Finset (Torus3D H.L)} (hB : B ∈ eligibleSmallComponents st (clearingRConn st.t))
  (hok : HeatEntryClockOK P st.t)
  (hcoup : ∀ x ∈ st.activeSet, x ∉ st.pendingSet → (st.site x).kind = .coupled)
  {inp : HeatBoxInput H.L} (hbox : BoxOfState P H st B inp)

include hleg hB hok hcoup hbox

lemma near_coupled : ∀ x ∈ heatNearSet inp \ inp.B, (st.site x).kind = .coupled ∧
    x ∈ st.activeSet ∧ x ∉ st.pendingSet := by
  intro x hx
  have hxB : x ∉ B := hbox.B_eq ▸ (Finset.mem_sdiff.mp hx).2
  have hxA0 := hbox.A0_eq ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hpad := clearingCutBox_pad_radius st.terminalSet B (clearingRInner st.t)
    (fun u v => hleg.collapsed_metric u v)
  have hnp : x ∉ st.pendingSet := fun hxP =>
    hxB (clearingCutBox_no_other_pending st.pendingSet st.terminalSet (clearingRConn st.t)
      (clearingRInner st.t) (clearingRPad P st.t) (Finset.mem_filter.mp hB).1 hpad
      hok.2.2.2.2.2.1 x (hbox.Q_eq ▸ (Finset.mem_inter.mp hxA0).1) hxP)
  exact ⟨hcoup x (Finset.mem_inter.mp hxA0).2 hnp, (Finset.mem_inter.mp hxA0).2, hnp⟩

include hclear hstage in
/-- **Energy-independent entry facts from a legal state.** -/
theorem entryStatic_of_state : EntryStatic P inp := by
  have hg := mkHeatEntry_geom P H η s hclear B st hleg hstage hB hok inp hbox.Q_eq hbox.A0_eq
    hbox.B_eq hbox.t_eq
  have hnear := near_coupled hleg hB hok hcoup hbox
  have hsubQ : ∀ x ∈ heatNearSet inp \ inp.B, x ∈ inp.Q := fun x hx =>
    inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hd := mkHeatEntry_diag P H η st hleg hok.2.1 (rawInp inp st) hbox.A0_eq rfl hbox.t_eq
    hbox.lam_eq rfl rfl (fun x hx => (hnear x hx).1)
  exact
    { diam := hg.1
      large := hg.2.1
      wrap := by rw [hbox.t_eq]; exact hg.2.2.1
      nbhd := hg.2.2.2.1
      no_cut := hg.2.2.2.2.1
      metric := hg.2.2.2.2.2
      y_bd := fun x hx => by rw [hbox.y0_eq x hx]; exact hd.1 x hx
      y_real := fun x hx hA => by rw [hbox.y0_eq x hx]; exact hd.2.1 x hx hA
      damp := fun x hx => by rw [hbox.y0_eq x (inp.hA0_sub_Q hx)]; exact hd.2.2.1 x hx
      report := fun x hx => by rw [hbox.b_eq x (hsubQ x hx)]; exact hd.2.2.2.1 x hx
      ext := fun x hx => by
        rw [hbox.b_eq x (hsubQ x hx), hbox.r_eq x (hsubQ x hx), hbox.y0_eq x (hsubQ x hx)]
        exact hd.2.2.2.2 x hx }

include hclear hstage in
/-- **Entry resolvent bounds at the energy of a legal state.** -/
theorem entryG0_of_state : EntryG0 inp st.E := by
  have hg := mkHeatEntry_geom P H η s hclear B st hleg hstage hB hok inp hbox.Q_eq hbox.A0_eq
    hbox.B_eq hbox.t_eq
  have hnear := near_coupled hleg hB hok hcoup hbox
  have ht1 : inp.t ≤ 1 := by rw [hbox.t_eq, hleg.t_eq]; exact H.clock_le_one st.stage
  have hA0act : inp.A0 ⊆ st.activeSet := by rw [hbox.A0_eq]; exact Finset.inter_subset_right
  have hM : cutSchrodingerMat H.L inp.Q inp.y0 st.E = cutSchrodingerMat H.L inp.Q st.storedDiag st.E :=
    cutSchrodingerMat_congr inp.Q hbox.y0_eq st.E
  have hvn := fun i (hi : i ∈ heatNearSet inp) =>
    mkHeatEntry_cell_transfer_at P H η st hleg B hB hok hg.2.2.1 (rawInp inp st) st.E
      hbox.Q_eq hbox.A0_eq hbox.B_eq rfl hbox.t_eq rfl i hi
  have hpt : ∀ i (hi : i ∈ heatNearSet inp), ∀ j ∈ st.activeSet, (hjQ : j ∈ inp.Q) →
      ‖(cutSchrodingerMat H.L inp.Q st.storedDiag st.E)⁻¹
          ⟨i, inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩ ⟨j, hjQ⟩ - st.fullRes i j‖ ≤
        inp.t ^ (4950 : ℕ) := fun i hi j hjA hjQ => by
    have hiQ : i ∈ inp.Q := inp.hA0_sub_Q (Finset.mem_filter.mp hi).1
    refine le_trans (Real.le_sqrt_of_sq_le ?_) (hvn i hi)
    unfold Traces.vecNormSq
    have hterm := Finset.single_le_sum (f := fun u : {u // u ∈ st.activeSet} =>
      ‖(if hi' : i ∈ inp.Q then if hj' : u.1 ∈ inp.Q then
          (cutSchrodingerMat H.L inp.Q st.storedDiag st.E)⁻¹ ⟨i, hi'⟩ ⟨u.1, hj'⟩ else 0 else 0) -
        st.fullRes i u.1‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨j, hjA⟩ : {u // u ∈ st.activeSet}))
    refine le_trans (le_of_eq ?_) hterm
    simp only [dite_eq_left hiQ, dite_eq_left hjQ]
  refine ⟨fun i hi j hj => ?_, fun i hi => ?_, fun x hx => ?_⟩
  · rw [hM, hbox.A_eq]
    exact mkHeatEntry_G0_spatial P H η (rawInp inp st) st hleg st.E hbox.t_eq hA0act hg.1
      (hbox.t_eq ▸ hok.2.2.2.2.2.2.2.2.2.2.1) hi hj
      (hpt i hi j (hA0act (Finset.mem_filter.mp hj).1) (inp.hA0_sub_Q (Finset.mem_filter.mp hj).1))
  · rw [hM, hbox.A_eq]
    exact mkHeatEntry_G0_row4 P H η (rawInp inp st) st hleg st.E hbox.t_eq ht1 hA0act hi (hvn i hi)
  · have hxK := (Finset.mem_sdiff.mp hx).1
    have hxQ := inp.hA0_sub_Q (Finset.mem_filter.mp hxK).1
    rw [hM, hbox.b_eq x hxQ, hbox.r_eq x hxQ]
    exact mkHeatEntry_G0_defect P H η (rawInp inp st) st hleg st.E hbox.t_eq ht1
      (hbox.t_eq ▸ hok.2.1) (hbox.t_eq ▸ hok.2.2.2.2.2.2.2.2.2.2.2) hx (hnear x hx).2.1
      (hnear x hx).1 rfl rfl (hpt x hxK x (hnear x hx).2.1 hxQ)

end OneState

/-! ## Continuity in the energy -/

/-- A closed bound off a finite set of an open interval holds on the interval. -/
lemma le_of_le_off_finite {f : ℝ → ℝ} (hf : Continuous f) {lo hi c : ℝ} (F : Finset ℝ)
    (h : ∀ E ∈ Set.Ioo lo hi, E ∉ F → f E ≤ c) : ∀ E ∈ Set.Ioo lo hi, f E ≤ c := by
  intro E hE
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen (Set.Ioo lo hi ∩ f ⁻¹' Set.Ioi c) := isOpen_Ioo.inter (isOpen_Ioi.preimage hf)
  have hinf : (Set.Ioo lo hi ∩ f ⁻¹' Set.Ioi c).Infinite :=
    infinite_of_mem_nhds E (hopen.mem_nhds ⟨hE, hlt⟩)
  obtain ⟨E', hE', hnF⟩ := hinf.exists_notMem_finset F
  exact absurd (h E' hE'.1 hnF) (not_le.mpr hE'.2)

variable {P : ScaleParams} {L : ℕ} [NeZero L] {inp : HeatBoxInput L}

lemma EntryStatic.isUnit_det (hs : EntryStatic P inp) (E : ℝ) :
    IsUnit (cutSchrodingerMat L inp.Q inp.y0 E).det := by
  refine cut_hamiltonian_invertible_real_energy inp.Q (inp.Q \ inp.A0) inp.y0 E
    (B_met := P.C_met * inp.t ^ (-(103 / 100 : ℝ))) hs.wrap
    (fun x hx hxT w hw => hs.no_cut x hx (Finset.mem_sdiff.mp hxT).2 w hw)
    (fun x hx hxT => hs.y_real x hx (Finset.mem_sdiff.mp hxT).2) (fun x hx hxT => ?_) hs.metric
  have hxA : x ∈ inp.A0 := by
    by_contra h; exact hxT (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  have h1 := (hs.damp x hxA).1
  have h2 : 0 < heatEntryCD P * inp.t := mul_pos (heatEntryCD_pos P) inp.ht_pos
  linarith

/-- The entries of the cut-box resolvent are continuous in the energy. -/
lemma EntryStatic.continuous_inv (hs : EntryStatic P inp) (i j : {x // x ∈ inp.Q}) :
    Continuous fun E : ℝ => (cutSchrodingerMat L inp.Q inp.y0 E)⁻¹ i j := by
  have hM : Continuous fun E : ℝ => cutSchrodingerMat L inp.Q inp.y0 E := by
    refine continuous_matrix fun a b => ?_
    unfold cutSchrodingerMat
    by_cases h : a = b
    · simp only [h, ↓reduceIte]; fun_prop
    · simp only [h, ↓reduceIte]; fun_prop
  have hdet : Continuous fun E : ℝ => ((cutSchrodingerMat L inp.Q inp.y0 E).det)⁻¹ :=
    hM.matrix_det.inv₀ fun E => (hs.isUnit_det E).ne_zero
  have hadj : Continuous fun E : ℝ => (cutSchrodingerMat L inp.Q inp.y0 E).adjugate i j :=
    hM.matrix_adjugate.matrix_elem i j
  refine (hdet.mul hadj).congr fun E => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rfl

/-- The entry resolvent bounds extend across finitely many energies. -/
theorem EntryG0.of_off_finite (hs : EntryStatic P inp) {lo hi : ℝ} (F : Finset ℝ)
    (h : ∀ E ∈ Set.Ioo lo hi, E ∉ F → EntryG0 inp E) : ∀ E ∈ Set.Ioo lo hi, EntryG0 inp E := by
  intro E hE
  refine ⟨fun i hi j hj => ?_, fun i hi => ?_, fun x hx => ?_⟩
  · exact le_of_le_off_finite ((hs.continuous_inv _ _).norm.const_mul _) F
      (fun E' hE' hF => (h E' hE' hF).spatial i hi j hj) E hE
  · refine le_of_le_off_finite (Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_finsetSum _ fun j _ => ((hs.continuous_inv _ _).norm.pow 4))))) F
      (fun E' hE' hF => (h E' hE' hF).row4 i hi) E hE
  · refine le_of_le_off_finite (f := fun E => ‖heatDefect (inp.b_ext x) inp.t (inp.r_ext x)
      ((cutSchrodingerMat L inp.Q inp.y0 E)⁻¹ _ _)‖) ?_ F
      (fun E' hE' hF => (h E' hE' hF).defect x hx) E hE
    unfold heatDefect
    exact ((continuous_const.mul (hs.continuous_inv _ _)).sub continuous_const).norm

/-- **Heat entry data from entry facts** on an open cell `(lo, hi) ⊆ [u, v]`, with the resolvent
bounds only required off a finite set. -/
def mkEntryOfFacts (inp : HeatBoxInput L) (hs : EntryStatic P inp) (hL3 : 3 ≤ L)
    (hlam : 0 < inp.lam) {lo hi : ℝ} (hlt : lo < hi) (hlo : P.u ≤ lo) (hhi : hi ≤ P.v)
    (core : Torus3D L → ℝ) (hcore : ∀ b ∈ inp.B, |core b| ≤ P.σ) (F : Finset ℝ)
    (h : ∀ E ∈ Set.Ioo lo hi, E ∉ F → EntryG0 inp E) : HeatEntryData L :=
  have hG := EntryG0.of_off_finite hs F h
  have h12 : (12 : ℝ) ≤ heatEntryCin P := le_max_left _ _
  { inp := inp
    E_lo := lo
    E_hi := hi
    c_D := heatEntryCD P
    C_in := heatEntryCin P
    C_met := P.C_met
    y_core_fin := core
    hL3 := hL3
    hE_lt := hlt
    hE_bd := by
      have h1 := P.hu_gt; have h2 := P.hv_lt
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    hcD_pos := heatEntryCD_pos P
    hCD_le := heatEntryCD_le_Cin P
    hCin_ge1 := one_le_heatEntryCin P
    hCmet_nn := P.hCmet_pos.le
    hlam_pos := hlam
    hL_large := hs.large
    hQ_diam := hs.diam
    hB_nbhd := hs.nbhd
    hno_cut_term := hs.no_cut
    hmetric0 := hs.metric
    hy0_bd := hs.y_bd
    hcore_bd := fun b hb => by
      have h2 : P.σ + 1 ≤ heatEntryCin P := (le_max_right _ _).trans (le_max_right _ _)
      linarith [hcore b hb]
    hreal_T0 := hs.y_real
    hdamp_A0 := hs.damp
    hb_ext := hs.report
    hr_ext := hs.ext
    hG0_spatial := fun E hE => (hG E hE).spatial
    hG0_row4 := fun E hE => (hG E hE).row4
    hG0_defect := fun E hE => (hG E hE).defect }

end

end Anderson3D.GapBIn
