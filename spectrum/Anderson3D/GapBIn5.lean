import Anderson3D.GapBIn4

/-!
# Part B inputs, section 5: `HeatTrialInputs` from the run's states after the first reset

`heatInputs` presents, at a clearing stage `s + 1` and anchor `y`, for each cell of the node cuts, the
local heat context of the component of `y` read off the records at an energy of the cell (none if `y`
is not pending or its component is too large). `mkHeatTrialInputs` proves the replay fields of
`GapB.HeatTrialInputs` from `PostSweepReplay`.

* `heatInputs_cover` : at every energy off the cuts and every anchor `y` of an eligible component `B`,
  the family contains the context of `B` built from the state at that energy, on a cell containing it.
* `heatInputs_sound` : conversely every presented context is such a context at each energy of its cell.
* `heatInputs_ne_empty` : in particular the family is not empty if there is an eligible component.
-/

namespace Anderson3D.GapBIn

open scoped BigOperators
open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.GapB
open AndersonTools
open AndersonTools.Freedman

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Cells -/

section Cells

variable {P : ScaleParams} {U : Finset ℝ} {lo hi : ℝ}

lemma cellEnd_mem (P : ScaleParams) (U : Finset ℝ) (lo : ℝ) :
    cellEnd P U lo ∈ insert P.v (U.filter fun c => lo < c ∧ c < P.v) := Finset.min'_mem _ _

lemma IsCell.bounds (h : IsCell P U lo hi) : P.u ≤ lo ∧ lo < hi ∧ hi ≤ P.v := by
  obtain ⟨h1, rfl⟩ := h
  have hlo : P.u ≤ lo ∧ lo < P.v := by
    rcases Finset.mem_insert.mp h1 with rfl | h
    · exact ⟨le_rfl, P.huv⟩
    · exact ⟨(Finset.mem_filter.mp h).2.1.le, (Finset.mem_filter.mp h).2.2⟩
  refine ⟨hlo.1, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _)⟩
  rcases Finset.mem_insert.mp (cellEnd_mem P U lo) with h | h
  · rw [h]; exact hlo.2
  · exact (Finset.mem_filter.mp h).2.1

lemma IsCell.sub (h : IsCell P U lo hi) : Ioo lo hi ⊆ Ioo P.u P.v := fun _ hE =>
  ⟨h.bounds.1.trans_lt hE.1, hE.2.trans_le h.bounds.2.2⟩

lemma IsCell.not_mem (h : IsCell P U lo hi) {E : ℝ} (hE : E ∈ Ioo lo hi) : E ∉ U := fun hU => by
  have h1 : hi ≤ E := h.2 ▸ Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨hU, hE.1, (h.sub hE).2⟩))
  exact absurd hE.2 (not_lt.mpr h1)

lemma exists_cell {E : ℝ} (hE : E ∈ Ioo P.u P.v) (hU : E ∉ U) :
    ∃ lo hi, IsCell P U lo hi ∧ E ∈ Ioo lo hi := by
  have hne : ((cellIdx P U).filter (· < E)).Nonempty :=
    ⟨P.u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hE.1⟩⟩
  set lo := ((cellIdx P U).filter (· < E)).max' hne with hlo
  have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
  rw [← hlo] at hm
  refine ⟨lo, _, ⟨hm.1, rfl⟩, hm.2, ?_⟩
  rcases Finset.mem_insert.mp (cellEnd_mem P U lo) with h | h
  · rw [h]; exact hE.2
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp h
    have hu : P.u ≤ lo := (IsCell.bounds ⟨hm.1, rfl⟩ : P.u ≤ lo ∧ _).1
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have : cellEnd P U lo ≤ lo := Finset.le_max' _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h1, hu.trans_lt h2, h3⟩), hlt⟩)
      exact absurd h2 (not_lt.mpr this)
    · exact hU (heq ▸ h1)

lemma card_cellIdx_le (P : ScaleParams) (U : Finset ℝ) : (cellIdx P U).card ≤ Replay.cellCount U :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_filter_le _ _))

open Classical in
/-- Some energy of `(lo, hi)` off the finite set `F`. -/
def repEnergy (F : Finset ℝ) (lo hi : ℝ) : ℝ :=
  if h : ∃ E, E ∈ Ioo lo hi ∧ E ∉ F then h.choose else lo

lemma repEnergy_spec (F : Finset ℝ) (h : lo < hi) :
    repEnergy F lo hi ∈ Ioo lo hi ∧ repEnergy F lo hi ∉ F := by
  have hex : ∃ E, E ∈ Ioo lo hi ∧ E ∉ F := (Ioo_infinite h).exists_notMem_finset F
  unfold repEnergy
  rw [dite_eq_left hex]
  exact hex.choose_spec

end Cells

/-! ## The input family -/

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L}

open Classical in
/-- The local heat context with the given data, if there is one. -/
def localCtxs (P : ScaleParams) (H : HorizonConfig P) (s B0 : ℕ) (y : Torus3D H.L)
    (R : Torus3D H.L → SiteRec) (c : Torus3D H.L → ℝ) (lo hi : ℝ) : Finset (HeatExecCtx H.L) :=
  if h : ∃ ctx, IsLocalCtx P H s B0 y R c lo hi ctx then {h.choose} else ∅

lemma localCtxs_card (s B0 : ℕ) (y : Torus3D H.L) (R : Torus3D H.L → SiteRec) (c : Torus3D H.L → ℝ)
    (lo hi : ℝ) : (localCtxs P H s B0 y R c lo hi).card ≤ 1 := by
  unfold localCtxs; split_ifs <;> simp

lemma isLocalCtx_of_mem {s B0 : ℕ} {y : Torus3D H.L} {R : Torus3D H.L → SiteRec}
    {c : Torus3D H.L → ℝ} {lo hi : ℝ} {ctx : HeatExecCtx H.L}
    (h : ctx ∈ localCtxs P H s B0 y R c lo hi) : IsLocalCtx P H s B0 y R c lo hi ctx := by
  unfold localCtxs at h
  split_ifs at h with hex
  · rw [Finset.mem_singleton.mp h]; exact hex.choose_spec
  · simp at h

lemma localCtxs_nonempty {s B0 : ℕ} {y : Torus3D H.L} {R : Torus3D H.L → SiteRec}
    {c : Torus3D H.L → ℝ} {lo hi : ℝ} (h : ∃ ctx, IsLocalCtx P H s B0 y R c lo hi ctx) :
    (localCtxs P H s B0 y R c lo hi).Nonempty := by
  unfold localCtxs; rw [dite_eq_left h]; exact Finset.singleton_nonempty _

open Classical in
/-- True core values on the component of `y`, zero elsewhere. -/
def coreVals (s : ℕ) (y : Torus3D H.L) (R : Torus3D H.L → SiteRec)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) : Torus3D H.L → ℝ := fun x =>
  if x ∈ recCore R (H.clock (s + 1)) y then P.σ * Anderson3D.signVal (fullOmegaTrueSign ω x) else 0

section Family

variable (pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (B0 : ℕ)

/-- Records near `y` on the cell `(lo, hi)`. -/
def recAt (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (y : Torus3D H.L) (lo hi : ℝ) :
    Torus3D H.L → SiteRec :=
  recOf (recBall H s y) ((pre ω s).nextState (repEnergy (pre ω s).stageCuts lo hi))

open Classical in
/-- **The heat-trial inputs of the run**, one per cell of the node cuts; none after the last clearing
stage. -/
def heatInputs (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    Finset (HeatExecCtx H.L) :=
  if s.val + 1 ≤ H.J_clear then
    (cellIdx P (node ω s y)).biUnion fun lo =>
      localCtxs P H s.val B0 y (recAt pre ω s y lo (cellEnd P (node ω s y) lo))
        (coreVals s.val y (recAt pre ω s y lo (cellEnd P (node ω s y) lo)) ω)
        lo (cellEnd P (node ω s y) lo)
  else ∅

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
lemma mem_heatInputs {s : Fin H.m} {y : Torus3D H.L} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {ctx : HeatExecCtx H.L} : ctx ∈ heatInputs pre node B0 s y ω ↔
      s.val + 1 ≤ H.J_clear ∧ ∃ lo hi, IsCell P (node ω s y) lo hi ∧
        ctx ∈ localCtxs P H s.val B0 y (recAt pre ω s y lo hi)
          (coreVals s.val y (recAt pre ω s y lo hi) ω) lo hi := by
  classical
  unfold heatInputs
  by_cases hJ : s.val + 1 ≤ H.J_clear
  · rw [ite_eq_left hJ, Finset.mem_biUnion]
    constructor
    · rintro ⟨lo, h1, h2⟩; exact ⟨hJ, lo, _, ⟨h1, rfl⟩, h2⟩
    · rintro ⟨_, lo, hi, ⟨h1, rfl⟩, h2⟩; exact ⟨lo, h1, h2⟩
  · rw [ite_eq_right hJ]; simp [hJ]

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- No heat trial is presented after the last clearing stage. -/
theorem heatInputs_late {s : Fin H.m} (h : H.J_clear ≤ s.val) (y : Torus3D H.L)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) : heatInputs pre node B0 s y ω = ∅ := by
  unfold heatInputs; rw [ite_eq_right (by omega)]

end Family

section Replay

variable {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}
    (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre node) {B0 : ℕ}

include hrep

/-- The records on a cell are those of the state at any energy of the cell off the cuts. -/
lemma recAt_eq {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} (hJ : s.val + 1 ≤ H.J_clear)
    {y : Torus3D H.L} {lo hi : ℝ} (hcell : IsCell P (node ω s y) lo hi) {E : ℝ} (hE : E ∈ Ioo lo hi)
    (hF : E ∉ (pre ω s).stageCuts) :
    recOf (recBall H s y) ((pre ω s).nextState E) = recAt pre ω s y lo hi :=
  have h := repEnergy_spec (pre ω s).stageCuts hcell.bounds.2.1
  recOf_congr (hrep.cell_const ω s hJ y lo hi hcell E hE hF _ h.1 h.2)

/-- Agreement of the records of two samples on a common cell. -/
lemma recAt_congr {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    (hJ : s.val + 1 ≤ H.J_clear) {y : Torus3D H.L} {lo hi : ℝ}
    (hcell : IsCell P (node ω s y) lo hi) (hcell' : IsCell P (node ω' s y) lo hi)
    (h : ∀ E ∈ Ioo lo hi, E ∉ (pre ω s).stageCuts → E ∉ (pre ω' s).stageCuts →
      RecAgree (recBall H s y) ((pre ω s).nextState E) ((pre ω' s).nextState E)) :
    recAt pre ω s y lo hi = recAt pre ω' s y lo hi := by
  obtain ⟨E, hE, hF⟩ := (Ioo_infinite hcell.bounds.2.1).exists_notMem_finset
    ((pre ω s).stageCuts ∪ (pre ω' s).stageCuts)
  rw [Finset.notMem_union] at hF
  rw [← recAt_eq hrep hJ hcell hE hF.1, ← recAt_eq hrep hJ hcell' hE hF.2]
  exact recOf_congr (h E hE hF.1 hF.2)

omit [Fintype PrivCoord] [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)] hrep in
lemma recCore_sub_ball {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} {y : Torus3D H.L}
    {lo hi : ℝ} : recCore (recAt pre ω s y lo hi) (H.clock (s.val + 1)) y ⊆ recBall H s y := by
  refine (pendComp_subset _ _ _).trans ?_
  unfold recAt; rw [recPend_recOf]; exact Finset.inter_subset_right

variable (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))

include hok

/-- **Soundness**: a presented context is, at every energy `E` of its cell off the cuts of the run, the
clearing context of the eligible component of `y` in the state at `E`. -/
theorem heatInputs_sound {s : Fin H.m} {y : Torus3D H.L} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {ctx : HeatExecCtx H.L} (hctx : ctx ∈ heatInputs pre node B0 s y ω) :
    IsCell P (node ω s y) ctx.D.E_lo ctx.D.E_hi ∧
    ∀ E ∈ Ioo ctx.D.E_lo ctx.D.E_hi, E ∉ (pre ω s).stageCuts →
      ctx.D.inp.B ∈ eligibleSmallComponents ((pre ω s).nextState E)
          (clearingRConn ((pre ω s).nextState E).t) ∧ y ∈ ctx.D.inp.B ∧
        BoxOfState P H ((pre ω s).nextState E) ctx.D.inp.B ctx.D.inp ∧
        ctx.D.inp.Q ⊆ recBall H s y ∧
        ∀ b ∈ ctx.D.inp.B, ctx.D.y_core_fin b = P.σ * Anderson3D.signVal (fullOmegaTrueSign ω b) := by
  obtain ⟨hJ, lo, hi, hcell, hmem⟩ := (mem_heatInputs pre node B0).mp hctx
  have hc := isLocalCtx_of_mem hmem
  rw [hc.lo_eq, hc.hi_eq]
  refine ⟨hcell, fun E hE hF => ?_⟩
  obtain ⟨hst, hleg⟩ := (pre ω s).legal_next E (hcell.sub hE) hF
  have hR := recAt_eq hrep hJ hcell hE hF
  have hbox := box_of_records hleg hst (hok s hJ) (y := y) (B0 := B0) (inp := ctx.D.inp)
    (by rw [hR]; exact hc.pend) (by rw [hR]; exact hc.small) (by rw [hR]; exact hc.inp)
  have hB := hbox.2.1.B_eq
  rw [← hB] at hbox
  refine ⟨hbox.1, ?_, hbox.2.1, hbox.2.2, fun b hb => ?_⟩
  · rw [hc.inp.B_eq]; exact mem_pendComp_self hc.pend
  · rw [hc.core]; unfold coreVals; rw [ite_eq_left (hc.inp.B_eq ▸ hb)]

variable (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
  (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar)

include hlam hsmall

/-- **Cover theorem.** At a clearing stage, at every energy `E` off the node cuts and the cuts of the
run, and for every eligible component `B` of the state after the first reset at `E` and every anchor
`y ∈ B`, the input family contains the heat context of `B` in that state, on a cell containing `E`. -/
theorem heatInputs_cover {s : Fin H.m} (hJ : s.val + 1 ≤ H.J_clear)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) {y : Torus3D H.L} {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hU : E ∉ node ω s y) (hF : E ∉ (pre ω s).stageCuts) {B : Finset (Torus3D H.L)}
    (hB : B ∈ eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)) (hyB : y ∈ B) :
    ∃ ctx ∈ heatInputs pre node B0 s y ω, E ∈ Ioo ctx.D.E_lo ctx.D.E_hi ∧ ctx.D.inp.B = B ∧
      BoxOfState P H ((pre ω s).nextState E) B ctx.D.inp ∧
      ∀ b ∈ B, ctx.D.y_core_fin b = P.σ * Anderson3D.signVal (fullOmegaTrueSign ω b) := by
  classical
  obtain ⟨lo, hi, hcell, hEc⟩ := exists_cell hE hU
  obtain ⟨hst, hleg⟩ := (pre ω s).legal_next E hE hF
  set st := (pre ω s).nextState E with hstdef
  have ht : st.t = H.clock (s.val + 1) := by rw [hleg.t_eq, hst]
  obtain ⟨hBc, hBs⟩ := Finset.mem_filter.mp hB
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hBc
  have hyP : y ∈ st.pendingSet := pendComp_subset _ _ _ hyB
  have hBy : pendComp st.pendingSet (clearingRConn st.t) y =
      pendComp st.pendingSet (clearingRConn st.t) x₀ := pendComp_eq_of_mem hyB
  have hR := recAt_eq hrep hJ hcell hEc hF
  have hyW : y ∈ recBall H s y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [torusL1Dist_self, Nat.cast_zero]; exact Real.rpow_nonneg (H.clock_pos _).le _⟩
  have hy : y ∈ recPend (recAt pre ω s y lo hi) := by
    rw [← hR, recPend_recOf]; exact Finset.mem_inter.mpr ⟨hyP, hyW⟩
  have hsub : recCore (recAt pre ω s y lo hi) (H.clock (s.val + 1)) y ⊆
      pendComp st.pendingSet (clearingRConn st.t) x₀ := by
    rw [← hBy, ← hR, ht]
    unfold recCore
    rw [recPend_recOf]
    intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).1,
      pendConn_mono Finset.inter_subset_left h2⟩
  have hsm : ((recCore (recAt pre ω s y lo hi) (H.clock (s.val + 1)) y).card : ℝ) ≤
      H.clock (s.val + 1) ^ (-Freedman.nuPar) := by
    exact (le_trans (by exact_mod_cast Finset.card_le_card hsub) hBs).trans_eq (by rw [ht])
  have hex : ∃ ctx, IsLocalCtx P H s.val B0 y (recAt pre ω s y lo hi)
      (coreVals s.val y (recAt pre ω s y lo hi) ω) lo hi ctx :=
    exists_localCtx (pre ω s).nextState hJ (hok s hJ) B0 hlam hsmall (pre ω s).stageCuts
      hcell.bounds.2.1 hcell.bounds.1 hcell.bounds.2.2
      (fun E' h1 h2 => (pre ω s).legal_next E' (hcell.sub h1) h2)
      (fun E' h1 h2 => hrep.energy ω s hJ E' (hcell.sub h1) h2)
      (fun E' h1 h2 => hrep.coupled ω s hJ E' (hcell.sub h1) h2)
      (fun E' h1 h2 => recAt_eq hrep hJ hcell h1 h2) hy hsm
      (fun b hb => by
        unfold coreVals; rw [ite_eq_left hb, abs_mul, abs_of_pos P.hσ0]
        cases fullOmegaTrueSign ω b <;> simp [Anderson3D.signVal])
  obtain ⟨ctx, hctx⟩ := localCtxs_nonempty hex
  have hmem : ctx ∈ heatInputs pre node B0 s y ω :=
    (mem_heatInputs pre node B0).mpr ⟨hJ, lo, hi, hcell, hctx⟩
  have hc := isLocalCtx_of_mem hctx
  have hEin : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi := by rw [hc.lo_eq, hc.hi_eq]; exact hEc
  obtain ⟨_, hsound⟩ := heatInputs_sound hrep hok hmem
  obtain ⟨_, _, hbox, _, hcore⟩ := hsound E hEin hF
  have hBeq : ctx.D.inp.B = pendComp st.pendingSet (clearingRConn st.t) x₀ := by
    have h := (box_of_records hleg hst (hok s hJ) (y := y) (B0 := B0) (inp := ctx.D.inp)
      (by rw [hR]; exact hc.pend) (by rw [hR]; exact hc.small) (by rw [hR]; exact hc.inp)).2.1.B_eq
    exact h.trans hBy
  rw [hBeq] at hbox hcore
  exact ⟨ctx, hmem, hEin, hBeq, hbox, hcore⟩

/-- **The family is not trivial**: it is nonempty at every anchor of an eligible component. -/
theorem heatInputs_ne_empty {s : Fin H.m} (hJ : s.val + 1 ≤ H.J_clear)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) {y : Torus3D H.L} {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hU : E ∉ node ω s y) (hF : E ∉ (pre ω s).stageCuts) {B : Finset (Torus3D H.L)}
    (hB : B ∈ eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)) (hyB : y ∈ B) :
    heatInputs pre node B0 s y ω ≠ ∅ := fun h => by
  obtain ⟨ctx, hctx, _⟩ := heatInputs_cover hrep hok hlam hsmall hJ ω hE hU hF hB hyB
  rw [h] at hctx; simp at hctx

end Replay

/-! ## The replay fields -/

section Build

/-- Node cuts at the predecessors of `clearingAnchor s y` for the cut family of a sweep contract. -/
def swNode (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (y : Torus3D H.L) : Finset ℝ :=
  ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.clearingAnchor s y)).biUnion
    (sw.dagCuts ω)

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
lemma recBall_sub_heatBall (s : Fin H.m) (y : Torus3D H.L) : recBall H s y ⊆ heatBall H s y :=
  fun u hu => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans ?_⟩
    exact Real.rpow_le_rpow_of_exponent_ge (H.clock_pos _) (H.clock_le_one _) (by norm_num)

omit [Fintype PrivCoord] [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)] in
lemma trueSign_eq_of_agree_off {S : Finset (Torus3D H.L)} {j : ℕ}
    {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} (h : ∀ c ∉ futureFlipCoords S j, ω c = ω' c)
    {x : Torus3D H.L} (hx : x ∉ S) : fullOmegaTrueSign ω x = fullOmegaTrueSign ω' x := by
  have h0 : ω (.inl x) = ω' (.inl x) := h _ (by simp [futureFlipCoords])
  have h1 : (fun i => ω (.inr (.inl (x, i)))) = fun i => ω' (.inr (.inl (x, i))) := by
    funext i; exact h _ (by simp [futureFlipCoords, hx])
  unfold fullOmegaTrueSign
  rw [h1]
  exact congrArg (fun b => StageState.reverseSignAt b _ 1) h0

variable {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}
    (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre node) {B0 : ℕ}
    (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))

include hrep hok

/-- The exterior sites of a presented context are coupled, not pending and near the anchor. -/
lemma heatInputs_ext {s : Fin H.m} {y : Torus3D H.L} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {ctx : HeatExecCtx H.L} (hctx : ctx ∈ heatInputs pre node B0 s y ω) :
    ctx.D.extCoords ⊆ recBall H s y ∧
    ∀ E ∈ Ioo ctx.D.E_lo ctx.D.E_hi, E ∉ (pre ω s).stageCuts → ∀ x ∈ ctx.D.extCoords,
      (((pre ω s).nextState E).site x).kind = .coupled ∧ x ∉ ((pre ω s).nextState E).pendingSet := by
  have hJ := ((mem_heatInputs pre node B0).mp hctx).1
  obtain ⟨hcell, hs⟩ := heatInputs_sound hrep hok hctx
  have hQ : ∀ x ∈ ctx.D.extCoords, x ∈ ctx.D.inp.Q := fun x hx =>
    ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  refine ⟨fun x hx => ?_, fun E hE hF x hx => ?_⟩
  · obtain ⟨E, hE, hF⟩ := (Ioo_infinite hcell.bounds.2.1).exists_notMem_finset (pre ω s).stageCuts
    exact (hs E hE hF).2.2.2.1 (hQ x hx)
  · obtain ⟨hst, hleg⟩ := (pre ω s).legal_next E (hcell.sub hE) hF
    have hokE : HeatEntryClockOK P ((pre ω s).nextState E).t := by
      rw [hleg.t_eq, hst]; exact hok s hJ
    have h := near_coupled hleg (hs E hE hF).1 hokE
      (hrep.coupled ω s hJ E (hcell.sub hE) hF) (hs E hE hF).2.2.1 x hx
    exact ⟨h.1, h.2.2⟩

lemma heatInputs_past_aux {s : Fin H.m} {y : Torus3D H.L} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    {ctx : HeatExecCtx H.L} (hctx : ctx ∈ heatInputs pre node B0 s y ω)
    (hag : ∀ c ∉ futureFlipCoords ctx.D.extCoords (s.val + 1), ω c = ω' c) :
    ctx ∈ heatInputs pre node B0 s y ω' := by
  obtain ⟨hsub, hcoup⟩ := heatInputs_ext hrep hok hctx
  obtain ⟨hJ, lo, hi, hcell, hmem⟩ := (mem_heatInputs pre node B0).mp hctx
  have hc := isLocalCtx_of_mem hmem
  rw [hc.lo_eq, hc.hi_eq] at hcoup
  obtain ⟨hcell', hagr⟩ := hrep.unread ω ω' s hJ y lo hi hcell ctx.D.extCoords hsub hcoup hag
  have hR := recAt_congr hrep hJ hcell hcell' hagr
  refine (mem_heatInputs pre node B0).mpr ⟨hJ, lo, hi, hcell', ?_⟩
  rw [← hR]
  convert hmem using 2
  funext x
  unfold coreVals
  by_cases hx : x ∈ recCore (recAt pre ω s y lo hi) (H.clock (s.val + 1)) y
  · rw [ite_eq_left hx, ite_eq_left hx, trueSign_eq_of_agree_off hag fun hxS =>
      (Finset.mem_sdiff.mp hxS).2 (hc.inp.B_eq ▸ hx)]
  · rw [ite_eq_right hx, ite_eq_right hx]

omit hok in
lemma heatInputs_local_aux {s : Fin H.m} {y : Torus3D H.L} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (hag : ∀ c ∈ fullSpatialSupport (m := H.m) privSite (heatBall H s y), ω c = ω' c)
    {ctx : HeatExecCtx H.L} (hctx : ctx ∈ heatInputs pre node B0 s y ω) :
    ctx ∈ heatInputs pre node B0 s y ω' := by
  obtain ⟨hJ, lo, hi, hcell, hmem⟩ := (mem_heatInputs pre node B0).mp hctx
  obtain ⟨hU, hagr⟩ := hrep.loc ω ω' s hJ y hag
  have hcell' : IsCell P (node ω' s y) lo hi := hU ▸ hcell
  have hR := recAt_congr hrep hJ hcell hcell'
    fun E hE => hagr E (hcell.sub hE) (hcell.not_mem hE)
  refine (mem_heatInputs pre node B0).mpr ⟨hJ, lo, hi, hcell', ?_⟩
  rw [← hR]
  convert hmem using 2
  funext x
  unfold coreVals
  by_cases hx : x ∈ recCore (recAt pre ω s y lo hi) (H.clock (s.val + 1)) y
  · rw [ite_eq_left hx, ite_eq_left hx, HeatTrialInputs.trueSign_eq_of_agree (heatBall H s y) hag
      (recBall_sub_heatBall s y (recCore_sub_ball hx))]
  · rw [ite_eq_right hx, ite_eq_right hx]

omit hrep hok in
/-- **`HeatTrialInputs` from the run's states after the first reset.** -/
def mkHeatTrialInputs (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre (swNode sw))
    (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1))) (B0 : ℕ) :
    HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw (heatConstsOf P B0) where
  inputs := heatInputs pre (swNode sw) B0
  consts := fun s y ω ctx hctx => by
    obtain ⟨_, lo, hi, _, hmem⟩ := (mem_heatInputs pre (swNode sw) B0).mp hctx
    have hc := isLocalCtx_of_mem hmem
    exact ⟨hc.consts, hc.inp.t_eq, hc.inp.lam_eq, hc.inp.tf_eq⟩
  count := fun s y hJ ω => by
    classical
    unfold heatInputs
    rw [ite_eq_left hJ]
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun lo _ => localCtxs_card _ _ _ _ _ _ _).trans ?_
    rw [mul_one]
    exact card_cellIdx_le P _
  past := fun s y ctx ω₁ ω₂ hag => by
    have hag' : ∀ c ∉ futureFlipCoords ctx.D.extCoords (s.val + 1), ω₁ c = ω₂ c := fun c hc =>
      hag c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => heatInputs_past_aux hrep hok h hag',
      fun h => heatInputs_past_aux hrep hok h fun c hc => (hag' c hc).symm⟩
  rep := fun s y ω ctx hctx x hx => by
    obtain ⟨_, hcoup⟩ := heatInputs_ext hrep hok hctx
    obtain ⟨hcell, hs⟩ := heatInputs_sound hrep hok hctx
    have hJ := ((mem_heatInputs pre (swNode sw) B0).mp hctx).1
    obtain ⟨E, hE, hF⟩ := (Ioo_infinite hcell.bounds.2.1).exists_notMem_finset (pre ω s).stageCuts
    have h := hcoup E hE hF x hx
    rw [(hs E hE hF).2.2.1.b_eq x (ctx.D.inp.hA0_sub_Q
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)]
    exact (hrep.report ω s hJ E (hcell.sub hE) hF x h.1 h.2).symm
  local_occ := fun s y ctx ω₁ ω₂ hag => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨heatInputs_local_aux hrep hag, heatInputs_local_aux hrep fun c hc => (hag c hc).symm⟩
  local_ext := fun s y ω ctx hctx =>
    (heatInputs_ext hrep hok hctx).1.trans (recBall_sub_heatBall s y)

end Build

end

end Anderson3D.GapBIn
