import Anderson3D.GapBIn10
import Anderson3D.GapCGlueSpatial
import Anderson3D.GapLocLayer

/-!
# Part C glue: the clearing decision of one sweep output, as commit data

For one output `pre` of the sweep and the first reset at stage `s + 1`, and node cuts `node y`, the
decisions are those of `GapBIn.runDec` (`decAt` on the records of the state). This file gives

* `clrCuts`  : cuts containing `pre.stageCuts`, the node cuts and the cuts of the decisions;
* `clrV`, `clrF` : installed and failed sites. The value at `E` is taken at a representative of the
  cell of `E`, since `Replay.sameCell` puts the right end point of a cell into the cell. So `clrV_const`,
  `clrF_const` hold without hypotheses;
* `clrV_eq`, `clrF_eq` : off the cuts these are the decisions at `E` itself, if the records near each
  anchor are constant on its node cells (`RecConst`);
* `clrRule` : the installation rule `GapC.ClearingRule` off the cuts.
-/

namespace Anderson3D.GapCGlue

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.GapB
open Anderson3D.GapBIn
open AndersonTools
open AndersonTools.Freedman

noncomputable section

/-! ## 1. Representatives of cells -/

section Cell

variable {P : ScaleParams}

/-- Representative of the cell of `E`: an energy of its interior off the cuts. -/
def cellRep (P : ScaleParams) (U : Finset ℝ) (E : ℝ) : ℝ :=
  repEnergy U (kLo P {e | Replay.sameCell U E e}) (kHi P {e | Replay.sameCell U E e})

lemma cellSet_congr {U : Finset ℝ} {E e : ℝ} (h : Replay.sameCell U E e) :
    {x | Replay.sameCell U E x} = {x | Replay.sameCell U e x} := GapLoc.cellOf_eq_of_sameCell h

lemma cellRep_congr {U : Finset ℝ} {E e : ℝ} (h : Replay.sameCell U E e) :
    cellRep P U E = cellRep P U e := by unfold cellRep; rw [cellSet_congr h]

/-- Two energies of an open cell are in the same cell. -/
lemma sameCell_of_isCell {U : Finset ℝ} {lo hi E e : ℝ} (hc : IsCell P U lo hi) (hE : E ∈ Ioo lo hi)
    (he : e ∈ Ioo lo hi) : Replay.sameCell U E e := fun c hcU => by
  have hno : ¬ (lo < c ∧ c < hi) := fun h => hc.not_mem h hcU
  constructor
  · intro h; by_contra hn
    exact hno ⟨he.1.trans_le (not_lt.mp hn), h.trans hE.2⟩
  · intro h; by_contra hn
    exact hno ⟨hE.1.trans_le (not_lt.mp hn), h.trans he.2⟩

lemma cellRep_spec {U : Finset ℝ} {E : ℝ} (hE : E ∈ Ioo P.u P.v) (hU : E ∉ U) :
    cellRep P U E ∈ Ioo P.u P.v ∧ cellRep P U E ∉ U ∧ Replay.sameCell U E (cellRep P U E) := by
  obtain ⟨hc, hEc⟩ := cell_of_sameCell hE hU
  obtain ⟨h1, h2⟩ := repEnergy_spec U hc.bounds.2.1
  exact ⟨hc.sub h1, h2, sameCell_of_isCell hc hEc h1⟩

end Cell

/-! ## 2. The decision for one output -/

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
  (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
  (node : Torus3D H.L → Finset ℝ) (B0 : ℕ) (C : ℝ)

/-- Decision at the anchor `y` and the energy `E`. -/
def clrDec (E : ℝ) (y : Torus3D H.L) : HeatDecision H.L :=
  decAt P H B0 C s y ω (recFull (pre.nextState E)) {e | Replay.sameCell (node y) E e} E

/-- It is the decision of the run, for a family of outputs. -/
lemma clrDec_run (pr : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (nd : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (E : ℝ)
    (y : Torus3D H.L) : clrDec (pr ω s) (nd ω s) B0 C E y = runDec pr nd B0 C ω s E y := rfl

/-- Representative energy of the input cell starting at `lo`. -/
def inRep (y : Torus3D H.L) (lo : ℝ) : ℝ :=
  repEnergy pre.stageCuts lo (cellEnd P (node y) lo)

/-- **Cuts of the clearing decisions**, together with the cuts of the output and the node cuts. -/
def clrCuts : Finset ℝ :=
  pre.stageCuts ∪ Finset.univ.biUnion fun y => node y ∪
    (cellIdx P (node y)).biUnion fun lo =>
      decCuts P H B0 s y ω (recFull (pre.nextState (inRep pre node y lo)))
        {e | Replay.sameCell (node y) (inRep pre node y lo) e}

/-- Records near each anchor are constant on its node cells. -/
def RecConst : Prop :=
  ∀ y lo hi, IsCell P (node y) lo hi →
    ∀ E ∈ Ioo lo hi, E ∉ pre.stageCuts → ∀ E' ∈ Ioo lo hi, E' ∉ pre.stageCuts →
      RecAgree (recBall H s y) (pre.nextState E) (pre.nextState E')

/-- Installed sites, for cuts `U`. -/
def clrV (U : Finset ℝ) (E : ℝ) : Finset (Torus3D H.L) :=
  Finset.univ.biUnion fun y => (clrDec pre node B0 C (cellRep P U E) y).V

/-- Failed sites, for cuts `U`. -/
def clrF (U : Finset ℝ) (E : ℝ) : Finset (Torus3D H.L) :=
  Finset.univ.biUnion fun y => (clrDec pre node B0 C (cellRep P U E) y).F

variable {pre node B0 C}

lemma stageCuts_sub_clrCuts : pre.stageCuts ⊆ clrCuts pre node B0 := Finset.subset_union_left

lemma node_sub_clrCuts (y : Torus3D H.L) : node y ⊆ clrCuts pre node B0 := fun _ hc =>
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, Finset.mem_union_left _ hc⟩)

theorem clrV_const {U : Finset ℝ} {E e : ℝ} (h : Replay.sameCell U E e) :
    clrV pre node B0 C U E = clrV pre node B0 C U e := by unfold clrV; rw [cellRep_congr h]

theorem clrF_const {U : Finset ℝ} {E e : ℝ} (h : Replay.sameCell U E e) :
    clrF pre node B0 C U E = clrF pre node B0 C U e := by unfold clrF; rw [cellRep_congr h]

set_option linter.unusedSectionVars false

variable [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)]

/-- **The decisions are constant on the cells of the cuts.** -/
theorem clrDec_const (hrc : RecConst pre node) {U : Finset ℝ} (hsub : clrCuts pre node B0 ⊆ U)
    {E e : ℝ} (hE : E ∈ Ioo P.u P.v) (hEU : E ∉ U) (he : e ∈ Ioo P.u P.v) (heU : e ∉ U)
    (hs : Replay.sameCell U E e) (y : Torus3D H.L) :
    clrDec pre node B0 C e y = clrDec pre node B0 C E y := by
  have hn : node y ⊆ U := (node_sub_clrCuts y).trans hsub
  have hsn : Replay.sameCell (node y) E e := fun c hc => hs c (hn hc)
  have hEc := cell_of_sameCell hE fun h => hEU (hn h)
  have hec := cell_of_sameCell he fun h => heU (hn h)
  rw [← cellSet_congr hsn] at hec
  set lo := kLo P {x | Replay.sameCell (node y) E x} with hlo
  set hi := kHi P {x | Replay.sameCell (node y) E x} with hhi
  obtain ⟨hcell, hElh⟩ := hEc
  have helh := hec.2
  have hr0 : inRep pre node y lo ∈ Ioo lo hi ∧ inRep pre node y lo ∉ pre.stageCuts := by
    have h := repEnergy_spec pre.stageCuts hcell.bounds.2.1
    unfold inRep; rw [← hcell.2]; exact h
  have hst : ∀ {x}, x ∉ U → x ∉ pre.stageCuts := fun hx h => hx (hsub (stageCuts_sub_clrCuts h))
  have hrec : ∀ {x}, x ∈ Ioo lo hi → x ∉ U → ∀ z ∈ recBall H s y,
      recFull (pre.nextState x) z = recFull (pre.nextState (inRep pre node y lo)) z :=
    fun {x} hx hxU z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hrc y lo hi hcell x hx (hst hxU) _ hr0.1 hr0.2 z hz
      unfold recFull; rw [h1, h2, h3, h4]
  have hK : ∀ {x}, x ∈ Ioo lo hi → {z | Replay.sameCell (node y) x z} =
      {z | Replay.sameCell (node y) (inRep pre node y lo) z} := fun hx =>
    cellSet_congr (sameCell_of_isCell hcell hx hr0.1)
  have hd : decCuts P H B0 s y ω (recFull (pre.nextState (inRep pre node y lo)))
      {z | Replay.sameCell (node y) (inRep pre node y lo) z} ⊆ U := fun c hc =>
    hsub (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨lo, hcell.1, hc⟩)⟩))
  have hkl : kLo P {z | Replay.sameCell (node y) (inRep pre node y lo) z} = lo :=
    (congrArg (kLo P) (hK hElh)).symm
  have hkh : kHi P {z | Replay.sameCell (node y) (inRep pre node y lo) z} = hi :=
    (congrArg (kHi P) (hK hElh)).symm
  unfold clrDec
  rw [decAt_rec (hrec hElh hEU), decAt_rec (hrec helh heU), hK hElh, hK helh]
  refine decAt_rep ?_ ?_ (fun h => heU (hd h)) (fun h => hEU (hd h)) fun c hc => hs c (hd hc)
  · rw [hkl, hkh]; exact helh
  · rw [hkl, hkh]; exact hElh

theorem clrV_eq (hrc : RecConst pre node) {U : Finset ℝ} (hsub : clrCuts pre node B0 ⊆ U) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hEU : E ∉ U) :
    clrV pre node B0 C U E = Finset.univ.biUnion fun y => (clrDec pre node B0 C E y).V := by
  obtain ⟨h1, h2, h3⟩ := cellRep_spec hE hEU
  unfold clrV
  exact congrArg _ (funext fun y => by rw [clrDec_const hrc hsub hE hEU h1 h2 h3 y])

theorem clrF_eq (hrc : RecConst pre node) {U : Finset ℝ} (hsub : clrCuts pre node B0 ⊆ U) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hEU : E ∉ U) :
    clrF pre node B0 C U E = Finset.univ.biUnion fun y => (clrDec pre node B0 C E y).F := by
  obtain ⟨h1, h2, h3⟩ := cellRep_spec hE hEU
  unfold clrF
  exact congrArg _ (funext fun y => by rw [clrDec_const hrc hsub hE hEU h1 h2 h3 y])

/-! ## 3. The installation rule -/

section Rule

variable (hok : HeatEntryClockOK P (H.clock (s.val + 1))) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
  (hF : E ∉ pre.stageCuts)

include hok hE hF

/-- A nonempty decision belongs to an eligible component, with its exterior sites near it. -/
theorem clrDec_owner {y : Torus3D H.L}
    (hne : ((clrDec pre node B0 C E y).V ∪ (clrDec pre node B0 C E y).F).Nonempty) :
    ∃ B ∈ eligibleSmallComponents (pre.nextState E) (clearingRConn (pre.nextState E).t),
      y = compAnchor B ∧ ∃ T : Finset (Torus3D H.L), Disjoint T B ∧
        ((T.card : ℝ) ≤ (pre.nextState E).t ^ (-(1 + ehPar))) ∧
        (∀ x ∈ T, ∃ b ∈ B, (torusL1Dist H.L x b : ℝ) ≤ (pre.nextState E).t ^ (-4 : ℝ)) ∧
        (clrDec pre node B0 C E y = ⟨B ∪ T, ∅⟩ ∨ clrDec pre node B0 C E y = ⟨∅, B ∪ T⟩) := by
  classical
  obtain ⟨hst, hleg⟩ := pre.legal_next E hE hF
  rcases decCtxs_cases P H B0 s y ω (recFull (pre.nextState E))
      {e | Replay.sameCell (node y) E e} with ⟨_, h1⟩ | ⟨hd, ctx, h1, hc⟩
  · have h2 : clrDec pre node B0 C E y = ⟨∅, ∅⟩ := decAt_empty h1 E
    rw [h2] at hne; simp at hne
  · have h0 := hc.inp
    have hp := hc.pend
    have hsm := hc.small
    have ha := hd.2.1
    rw [cutRec_recFull] at h0 hp hsm ha
    obtain ⟨hel, hbox, _⟩ := box_of_records hleg hst hok hp hsm h0
    have hB := h0.B_eq
    rw [← hbox.B_eq] at hel hbox
    have hinv := richRun_invariant ctx (heatAddr ctx (reps ctx ω) E) ctx.N (reps ctx ω)
    refine ⟨_, hel, by rw [hB]; exact ha, (heatFinal ctx (reps ctx ω) E).T_ext, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hinv.hT_sub hx)).2
    · rw [← hbox.t_eq]; exact hinv.hT_card
    · rw [← hbox.t_eq]; exact hinv.hT_loc
    · have hdec : clrDec pre node B0 C E y = ctxDec C ctx (reps ctx ω) E := decAt_eq h1 E
      rw [hdec]
      by_cases hA : Accept C (heatFinal ctx (reps ctx ω) E)
      · exact Or.inl (ctxDec_accept hA)
      · exact Or.inr (ctxDec_reject hA)

open Classical in
/-- The installation rule for the decisions at `E`. -/
theorem clrRule_at {leaf : Torus3D H.L → Prop}
    (hleaf : ∀ B ∈ eligibleSmallComponents (pre.nextState E) (clearingRConn (pre.nextState E).t),
      (clrDec pre node B0 C E (compAnchor B)).V = ∅ →
      ∃ b ∈ B, ∃ y, (torusL1Dist H.L b y : ℝ) ≤ (pre.nextState E).t ^ (-(8 : ℝ)) ∧ leaf y) :
    Nonempty (GapC.ClearingRule (pre.nextState E)
      (Finset.univ.biUnion fun y => (clrDec pre node B0 C E y).V)
      (Finset.univ.biUnion fun y => (clrDec pre node B0 C E y).F) leaf) := by
  have key : ∀ B ∈ (eligibleSmallComponents (pre.nextState E)
      (clearingRConn (pre.nextState E).t)).filter fun B =>
        (clrDec pre node B0 C E (compAnchor B)).V.Nonempty,
      ∃ T : Finset (Torus3D H.L), (clrDec pre node B0 C E (compAnchor B)).V \ B = T ∧
        (clrDec pre node B0 C E (compAnchor B)).V = B ∪ T ∧
        ((T.card : ℝ) ≤ (pre.nextState E).t ^ (-(1 + ehPar))) ∧
        ∀ x ∈ T, ∃ b ∈ B, (torusL1Dist H.L x b : ℝ) ≤ (pre.nextState E).t ^ (-4 : ℝ) := by
    intro B hB
    obtain ⟨hB, hne⟩ := Finset.mem_filter.mp hB
    obtain ⟨B', hB', hy, T, h1, h2, h3, h4⟩ := clrDec_owner hok hE hF
      (hne.mono Finset.subset_union_left)
    have hc := (Finset.mem_filter.mp hB).1
    have hc' := (Finset.mem_filter.mp hB').1
    obtain rfl : B = B' := comp_unique hc hc' (compAnchor_mem (comp_nonempty hc))
      (hy ▸ compAnchor_mem (comp_nonempty hc'))
    rcases h4 with h4 | h4
    · refine ⟨T, ?_, by rw [h4], h2, h3⟩
      rw [h4]; exact Finset.union_sdiff_cancel_left h1.symm
    · rw [h4] at hne; simp at hne
  exact ⟨{
    Succ := (eligibleSmallComponents (pre.nextState E)
      (clearingRConn (pre.nextState E).t)).filter fun B =>
        (clrDec pre node B0 C E (compAnchor B)).V.Nonempty
    T_ext := fun B => (clrDec pre node B0 C E (compAnchor B)).V \ B
    succ_sub := Finset.filter_subset _ _
    ext_count := fun B hB => by
      obtain ⟨T, h1, _, h3, _⟩ := key B hB
      rw [h1]; exact h3
    ext_loc := fun B hB => by
      obtain ⟨T, h1, _, _, h4⟩ := key B hB
      rw [h1]; exact h4
    install := fun v => by
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨y, _, hv⟩
        obtain ⟨B, hB, rfl, _⟩ := clrDec_owner hok hE hF ⟨v, Finset.mem_union_left _ hv⟩
        refine ⟨B, Finset.mem_filter.mpr ⟨hB, v, hv⟩, ?_⟩
        by_cases hvB : v ∈ B
        · exact Or.inl hvB
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)
      · rintro ⟨B, hB, hv⟩
        refine ⟨compAnchor B, Finset.mem_univ _, ?_⟩
        obtain ⟨T, _, h2, _⟩ := key B hB
        rcases hv with hv | hv
        · rw [h2]; exact Finset.mem_union_left _ hv
        · exact (Finset.mem_sdiff.mp hv).1
    fail_near := fun x hx => by
      obtain ⟨y, _, hv⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨B, hB, rfl, T, _, _, h3, h4⟩ := clrDec_owner hok hE hF ⟨x, Finset.mem_union_right _ hv⟩
      rcases h4 with h4 | h4
      · rw [h4] at hv; simp at hv
      · have hv' : x ∈ B ∪ T := by rw [h4] at hv; exact hv
        rcases Finset.mem_union.mp hv' with hxB | hxT
        · obtain ⟨x₀, _, hx₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
          exact Or.inl (pendComp_subset _ _ _ (hx₁ ▸ hxB))
        · refine Or.inr ⟨B, hB, fun hS => ?_, h3 x hxT⟩
          have h5 := (Finset.mem_filter.mp hS).2
          rw [h4] at h5; simp at h5
    fail_leaf := fun B hB hS => hleaf B hB (by
      by_contra hne
      exact hS (Finset.mem_filter.mpr ⟨hB, Finset.nonempty_iff_ne_empty.mpr hne⟩)) }⟩

omit hF in
/-- **The installation rule for `clrV`, `clrF` off the cuts.** -/
theorem clrRule (hrc : RecConst pre node) {U : Finset ℝ} (hsub : clrCuts pre node B0 ⊆ U)
    (hEU : E ∉ U) {leaf : Torus3D H.L → Prop}
    (hleaf : ∀ B ∈ eligibleSmallComponents (pre.nextState E) (clearingRConn (pre.nextState E).t),
      (clrDec pre node B0 C E (compAnchor B)).V = ∅ →
      ∃ b ∈ B, ∃ y, (torusL1Dist H.L b y : ℝ) ≤ (pre.nextState E).t ^ (-(8 : ℝ)) ∧ leaf y) :
    Nonempty (GapC.ClearingRule (pre.nextState E) (clrV pre node B0 C U E)
      (clrF pre node B0 C U E) leaf) := by
  rw [clrV_eq hrc hsub hE hEU, clrF_eq hrc hsub hE hEU]
  exact clrRule_at hok hE (fun h => hEU (hsub (stageCuts_sub_clrCuts h))) hleaf

end Rule

end

end Anderson3D.GapCGlue
