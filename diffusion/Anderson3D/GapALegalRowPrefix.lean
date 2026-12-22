import Anderson3D.GapALegalRowRun
import Anderson3D.GapALegalRowEnd
import Anderson3D.GapASchedEdits
import Anderson3D.GapAExec2

/-!
# Part A, O3: the row sweep of the real execution

`RunInputs`: the entering state (exact reset, fourth sum, spatial decay, coordinate caps), the
geometry of the schedule and of the post-sweep terminal set, numerical smallness, and for each tile
the data of its committed trial (`StepData`: outer bounds and end-of-trial consistency), which may
use the state before THAT tile (`EntryOK`).

* `rowStep_tileStepM`: one tile step of the execution is a `RowStep`.
* `RunInputs.steps`, `RunInputs.entry_all`: by induction over the tiles every tile step is a
  `RowStep` and every prefix state satisfies `EntryOK`.
* `RunInputs.sweep`, `RunInputs.sweep_ends`: the `RowSweep` of `prefixAccM`, with the entering stage
  state and `sweepEndM` at its ends. All conclusions of `GapALegalRowEnd`, `GapALegalRowRoom` apply.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

/-! ### Increases of one tile -/

/-- Increase of the lag. -/
def incU (K : RowConst) (R : RunConst) : ℝ := 2 * K.t ^ Freedman.sPar + R.convErrU K
/-- Increase of the fourth sum. -/
def incH (K : RowConst) (R : RunConst) : ℝ :=
  2 * K.t ^ (1 + Freedman.deltaPar) * K.t ^ (Freedman.kPar / 4) + R.convErrH
/-- Increase of the weighted defect in colour `l`. -/
def incS (P : ScaleParams) (K : RowConst) (R : RunConst) (l : ℕ) : ℝ :=
  3 / 5 * K.t ^ colorDefectExp P (l + 1) + R.convErrS K
/-- Increase of a weighted pair. -/
def incW (K : RowConst) (R : RunConst) : ℝ := 2 * K.t ^ Freedman.sPar + R.convErrW

lemma incU_nn (K : RowConst) (R : RunConst) : 0 ≤ incU K R := by
  have h1 := Real.rpow_pos_of_pos K.ht Freedman.sPar
  have h2 := mul_nonneg R.η_nn R.Λ_nn
  have h3 := R.eU_nn K
  unfold incU RunConst.convErrU; linarith
lemma incH_nn (K : RowConst) (R : RunConst) : 0 ≤ incH K R := by
  have h1 := Real.rpow_pos_of_pos K.ht (1 + Freedman.deltaPar)
  have h2 := Real.rpow_pos_of_pos K.ht (Freedman.kPar / 4)
  have h3 := R.η_nn
  have h4 := R.H₀_nn
  unfold incH RunConst.convErrH; positivity
lemma incW_nn (K : RowConst) (R : RunConst) : 0 ≤ incW K R := by
  have h1 := Real.rpow_pos_of_pos K.ht Freedman.sPar
  have h2 := mul_nonneg R.η_nn R.W₀_nn
  unfold incW RunConst.convErrW; linarith

/-! ### One committed trial -/

/-- Data of a committed trial: the outer bounds of its records, consistency and coordinate caps at
its end, and the size of `K_0`. -/
structure TrialData {l : ℕ} (K : RowConst) (R : RunConst) (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ)
    (ω : TileOmega P H T) : Prop where
  outer : GapLoc.OuterBound T A_pass fun k => runTileFreeM T st0 mass0 σ₀ A_pass k ω
  exit : ExitOK K R T st0 mass0 (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω)
  test : T.K_0 ⊆ T.Q_test
  card : (T.K_0.card : ℝ) ≤ K.N
  diam : ∀ a ∈ T.K_0, ∀ b ∈ T.K_0, dR a b ≤ K.Δ

section Trial

variable {l : ℕ} {K : RowConst} {R : RunConst} {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

theorem TrialData.rowStep (h : TrialData K R T st0 mass0 σ₀ A_pass ω) (hL : 3 ≤ H.L)
    (hE : EntryOK K R T.t st0 mass0) (hAout : K.g₀ + A_pass ≤ K.A_out) :
    RowStep K (ofAcc T.t st0 mass0) (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω))
      (T.preconvSet st0 ∪ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).editedSet) T.Q_test
      (incU K R) (incH K R) (incS P K R l) (incW K R) := by
  have hrec := h.outer.records T.numSlots le_rfl
  have hact : (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω).curSt.activeSet = st0.activeSet :=
    init_act T st0 mass0 σ₀
  rw [hact] at hrec
  exact rowStep_of_run hL hE σ₀ ω h.exit hrec h.test h.card h.diam hAout

/-- Coordinate caps after the trial, at all sites. -/
theorem TrialData.site (h : TrialData K R T st0 mass0 σ₀ A_pass ω)
    (hE : ∀ i, SiteOK K R T.t st0 mass0 i) (i : Torus3D H.L) :
    SiteOK K R T.t (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt
      (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).portMass i := by
  by_cases hi : i ∈ T.preconvSet st0 ∪ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).editedSet
  · exact h.exit.site i hi
  rw [Finset.mem_union, not_or] at hi
  obtain ⟨h1, h2⟩ := (tracked_runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).off i hi.2
  have hs : (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.site i = st0.site i := by
    rw [h1]
    change (if i ∈ T.preconvSet st0 then _ else st0.site i) = _
    rw [ite_eq_right hi.1]
  refine (hE i).congr (by rw [hs]; exact MassState.CoreEq.refl _) (by rw [hs]) fun hia => ?_
  rw [h2, initM_portMass, ite_eq_left hia]

end Trial

/-! ### One tile of the sweep -/

section Tile

lemma markPending_core {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L))
    (i : Torus3D L) : MassState.CoreEq ((markPending st S).site i) (st.site i) ∧
      ((markPending st S).site i).rStored = (st.site i).rStored := by
  unfold markPending; dsimp only
  split_ifs <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

lemma markPending_active {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L)) :
    (markPending st S).activeSet = st.activeSet := by
  ext i
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
    markPending_kind]

lemma same_markPending {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (S : Finset (Torus3D L))
    (mass : Torus3D L → ℝ) : (ofAcc t st mass).Same (ofAcc t (markPending st S) mass) :=
  ⟨rfl, rfl, fun i => (markPending_core st S i).1, fun i => by
    change (if i ∈ (markPending st S).activeSet then mass i else 0) = _
    rw [markPending_active]; rfl⟩

lemma EntryOK.markPending {L : ℕ} [NeZero L] {K : RowConst} {R : RunConst} {t : ℝ}
    {st : GlobalStageState L} {mass : Torus3D L → ℝ} (h : EntryOK K R t st mass)
    (S : Finset (Torus3D L)) : EntryOK K R t (GapA.Exec.markPending st S) mass := by
  have e := same_markPending t st S mass
  have ha := markPending_active st S
  refine ⟨h.t_eq, fun i => (h.site i).congr (markPending_core st S i).1 (markPending_core st S i).2
    fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.op_eq]; exact h.unit
  · rw [ha, e.res_eq]; exact h.decay
  · rw [ha, e.U_eq']; exact h.lag_le
  · rw [ha, e.H4_eq]; exact h.fourth_le
  · rw [ha, e.W_eq]; exact h.pair_le
  · rw [ha, e.res_eq]; exact h.green_le

lemma ofAcc_run {L : ℕ} [NeZero L] (t : ℝ) (st st' : GlobalStageState L) (hE : st'.E = st.E)
    (mass : Torus3D L → ℝ) : ofAcc t { st with site := st'.site } mass = ofAcc t st' mass := by
  unfold ofAcc; rw [hE]; rfl

variable {Ω : Type} (sch : SweepSchedule P H Ω s) (ω : Ω)

/-- Mass state of an accumulator. -/
def accM (acc : SweepAccM H.L sch.nT) : MassState H.L := ofAcc (H.clock s) acc.st acc.mass

/-- Data of the committed trial of a tile (nothing if none is committed). -/
def StepData (K : RowConst) (R : RunConst) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT)
    (d : TileDecision sch k) : Prop :=
  if d.accept then
    TrialData K R (sch.cfg k) acc.st acc.mass (sch.signOf acc.st) sch.A_pass (sch.seed k ω)
  else
    match d.retry with
    | some ω' => TrialData K R (sch.retryCfg k) (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) sch.A_pass ω'
    | none => True

/-- Tested region of the committed trial. -/
def stepTest (k : Fin sch.nT) (d : TileDecision sch k) : Finset (Torus3D H.L) :=
  if d.accept then (sch.cfg k).Q_test
  else
    match d.retry with
    | some _ => (sch.retryCfg k).Q_test
    | none => ∅

variable {sch ω}

/-- **One tile step of the real sweep is a `RowStep`.** -/
theorem rowStep_tileStepM {K : RowConst} {R : RunConst} (hL : 3 ≤ H.L)
    (hAout : K.g₀ + sch.A_pass ≤ K.A_out) {acc : SweepAccM H.L sch.nT} {k : Fin sch.nT}
    {d : TileDecision sch k} (hD : StepData sch ω K R acc k d)
    (hE : EntryOK K R (H.clock s) acc.st acc.mass) :
    RowStep K (accM sch acc) (accM sch (tileStepM sch ω acc k d)) (stepEdits sch ω acc k d)
      (stepTest sch k d) (incU K R) (incH K R) (incS P K R (sch.color k).val) (incW K R) ∧
    ∀ i, SiteOK K R (H.clock s) (tileStepM sch ω acc k d).st (tileStepM sch ω acc k d).mass i := by
  cases h : d.accept
  · cases hr : d.retry with
    | none =>
      rw [tileStepM_none sch ω acc k d h hr]
      have h1 : stepEdits sch ω acc k d = ∅ := by unfold stepEdits; rw [h, hr]; rfl
      have h2 : stepTest sch k d = ∅ := by unfold stepTest; rw [h, hr]; rfl
      rw [h1, h2]
      exact ⟨RowStep.idle (same_markPending _ _ _ _) _ _ _ _, (hE.markPending _).site⟩
    | some ω' =>
      unfold StepData at hD
      rw [h, hr] at hD
      have hD' : TrialData K R (sch.retryCfg k) (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) sch.A_pass ω' := hD
      rw [tileStepM_retry sch ω acc k d h ω' hr]
      have h1 : stepEdits sch ω acc k d = (sch.retryCfg k).preconvSet (rollbackM sch acc k) ∪
          (retryEndM sch acc k ω').editedSet := by unfold stepEdits; rw [h, hr]; rfl
      have h2 : stepTest sch k d = (sch.retryCfg k).Q_test := by unfold stepTest; rw [h, hr]; rfl
      rw [h1, h2]
      have hE' : EntryOK K R (sch.retryCfg k).t (rollbackM sch acc k) acc.mass := hE.markPending _
      have hEq : (retryEndM sch acc k ω').curSt.E = (rollbackM sch acc k).E :=
        (tracked_runTileFreeM (sch.retryCfg k) (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) sch.A_pass (sch.retryCfg k).numSlots ω').E_eq
      constructor
      · have h3 := (hD'.rowStep hL hE' hAout).congr_left (same_markPending _ acc.st _ _)
        unfold accM
        dsimp only
        rw [ofAcc_run _ (rollbackM sch acc k) (retryEndM sch acc k ω').curSt hEq]
        exact h3
      · exact fun i => (hD'.site hE'.site i).congr (MassState.CoreEq.refl _) rfl fun _ => rfl
  · unfold StepData at hD
    rw [h] at hD
    have hD' : TrialData K R (sch.cfg k) acc.st acc.mass (sch.signOf acc.st) sch.A_pass
      (sch.seed k ω) := hD
    rw [tileStepM_accept sch ω acc k d h]
    have h1 : stepEdits sch ω acc k d = (sch.cfg k).preconvSet acc.st ∪
        (mainEndM sch ω acc k).editedSet := by unfold stepEdits; rw [h]; rfl
    have h2 : stepTest sch k d = (sch.cfg k).Q_test := by unfold stepTest; rw [h]; rfl
    rw [h1, h2]
    have hE' : EntryOK K R (sch.cfg k).t acc.st acc.mass := hE
    have hEq : (mainEndM sch ω acc k).curSt.E = acc.st.E :=
      (tracked_runTileFreeM (sch.cfg k) acc.st acc.mass (sch.signOf acc.st) sch.A_pass
      (sch.cfg k).numSlots (sch.seed k ω)).E_eq
    constructor
    · unfold accM
      dsimp only
      rw [ofAcc_run _ acc.st (mainEndM sch ω acc k).curSt hEq]
      exact hD'.rowStep hL hE' hAout
    · exact fun i => (hD'.site hE'.site i).congr (MassState.CoreEq.refl _) rfl fun _ => rfl

/-- Survivors only disappear, for every sample and decision. -/
lemma accM_act_sub (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k) :
    (accM sch (tileStepM sch ω acc k d)).act ⊆ (accM sch acc).act := by
  unfold accM
  rw [ofAcc_act, ofAcc_act]
  cases h : d.accept
  · cases hr : d.retry with
    | none => rw [tileStepM_none sch ω acc k d h hr]; exact (markPending_active _ _).le
    | some ω' =>
      rw [tileStepM_retry sch ω acc k d h ω' hr]
      have h1 := (tracked_runTileFreeM (sch.retryCfg k) (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) sch.A_pass (sch.retryCfg k).numSlots ω').act
      rw [init_act] at h1
      exact h1.trans (markPending_active _ _).le
  · rw [tileStepM_accept sch ω acc k d h]
    have h1 := (tracked_runTileFreeM (sch.cfg k) acc.st acc.mass (sch.signOf acc.st) sch.A_pass
      (sch.cfg k).numSlots (sch.seed k ω)).act
    rw [init_act] at h1
    exact h1

end Tile

/-! ### The whole sweep -/

section Sweep

variable {Ω : Type} (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
  (st0 : GlobalStageState H.L)

/-- Mass state before position `j` of the processing order. -/
def runM (j : ℕ) : MassState H.L := accM sch (prefixAccM sch ω d st0 j)

/-- Edited sites at position `j`. -/
def runEdit (j : ℕ) : Finset (Torus3D H.L) :=
  if h : j < sch.order.length then
    stepEdits sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]) else ∅

/-- Tested region at position `j`. -/
def runTest (j : ℕ) : Finset (Torus3D H.L) :=
  if h : j < sch.order.length then stepTest sch sch.order[j] (d sch.order[j]) else ∅

/-- Colour at position `j`. -/
def runCol (j : ℕ) : ℕ := if h : j < sch.order.length then (sch.color sch.order[j]).val else 0

/-- Weight of all far tiles at one row. -/
def runTau (K : RowConst) (M_ov Rd : ℕ) : ℝ :=
  (M_ov : ℝ) * (Zsum K.ν * Real.exp (-(K.ν / 2 * (Rd : ℝ))))

/-- Inputs of the row sweep of the real execution. -/
structure RunInputs (K : RowConst) (R : RunConst) (M_ov Rd : ℕ) (H_in C_in : ℝ) : Prop where
  clock : H.clock s = K.t
  hL : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < H.L
  st_t : st0.t = H.clock s
  site : ∀ i, SiteOK K R (H.clock s) st0 (fun _ => 1) i
  reset : ∀ i ∈ st0.activeSet, st0.siteU i = 0
  fourth : ∀ i, st0.activeRowFourthSum i ≤ H_in
  spatial : ∀ i ∈ st0.activeSet, ∀ j ∈ st0.activeSet, i ≠ j → st0.activeOffDiagWnorm i j ≤
    C_in * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)
  data : ∀ (j : ℕ) (hj : j < sch.order.length),
    EntryOK K R (H.clock s) (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass →
      StepData sch ω K R (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j])
  overlap : ∀ i, ((Finset.range sch.order.length).filter fun j => i ∈ runTest sch d j).card ≤ M_ov
  sep : ∀ j < sch.order.length, ∀ i, i ∉ runTest sch d j → ∀ a ∈ runEdit sch ω d st0 j,
    Rd ≤ ResetGeom.torusL1Dist H.L i a
  metric : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - K.b ≤
    ResetGeom.collapsedDist H.L (sweepRunM sch ω d st0).st.activeSetᶜ x y
  hAout : K.g₀ + sch.A_pass ≤ K.A_out
  hg : (R.Λ + K.C_ρ) / R.m ≤ R.g
  lag_small : M_ov * incU K R + K.KU * runTau K M_ov Rd ≤ R.Λ
  fourth_small : H_in + M_ov * incH K R + K.KH * runTau K M_ov Rd ≤ R.H₀
  pair_small : C_in + M_ov * incW K R + 2 * K.KW * runTau K M_ov Rd ≤ R.W₀

variable {sch ω d st0} {K : RowConst} {R : RunConst} {M_ov Rd : ℕ} {H_in C_in : ℝ}

lemma runM_succ {j : ℕ} (hj : j < sch.order.length) : runM sch ω d st0 (j + 1) =
    accM sch (tileStepM sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j])) := by
  unfold runM; rw [prefixAccM_succ sch ω d st0 j hj]

lemma runM_act_anti {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ sch.order.length) :
    (runM sch ω d st0 n).act ⊆ (runM sch ω d st0 j).act := by
  induction n, hjn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [runM_succ (by omega)]
    exact (accM_act_sub _ _ _).trans (ih (by omega))

/-- Step `k` of the run has the per-tile data. -/
def StepOK (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) (K : RowConst) (R : RunConst) (k : ℕ) : Prop :=
  RowStep K (runM sch ω d st0 k) (runM sch ω d st0 (k + 1)) (runEdit sch ω d st0 k)
    (runTest sch d k) (incU K R) (incH K R) (incS P K R (runCol sch k)) (incW K R)

namespace RunInputs

variable (h : RunInputs sch ω d st0 K R M_ov Rd H_in C_in)
include h

lemma matches_in : MassState.Matches (runM sch ω d st0 0) st0 :=
  ⟨rfl, fun i => MassState.CoreEq.refl _, fun i hi => by
    change (if i ∈ st0.activeSet then (1 : ℝ) else 0) * H.clock s = st0.t
    rw [ite_eq_left hi, one_mul, h.st_t]⟩

/-- The row sweep up to position `m`, given its steps. -/
def upTo (m : ℕ) (hm : m ≤ sch.order.length) (hst : ∀ k < m, StepOK sch ω d st0 K R k) :
    RowSweep K H.L where
  n := m
  M := runM sch ω d st0
  S := runEdit sch ω d st0
  Q := runTest sch d
  δU := fun _ => incU K R
  δH := fun _ => incH K R
  δS := fun k => incS P K R (runCol sch k)
  δW := fun _ => incW K R
  M_ov := M_ov
  R := Rd
  hL := h.hL
  t_eq := h.clock
  coord₀ := coordOK_of_siteOK h.site
  step := hst
  overlap := fun i => (Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_subset_range.2 hm))).trans (h.overlap i)
  sep := fun k hk => h.sep k (by omega)
  metric := fun x y => by
    refine (h.metric x y).trans (StageTrans.collapsedDist_mono_subset (by have := h.hL; omega) ?_ x y)
    have h1 := runM_act_anti (ω := ω) (d := d) (st0 := st0) hm le_rfl
    have h2 : (runM sch ω d st0 sch.order.length).act = (sweepRunM sch ω d st0).st.activeSet := by
      unfold runM accM; rw [ofAcc_act, prefixAccM_length]
    rw [h2] at h1
    exact Finset.compl_subset_compl.2 h1

/-- **The state before tile `m` satisfies the entering bounds**, from the steps before it. -/
theorem entry (m : ℕ) (hm : m ≤ sch.order.length) (hst : ∀ k < m, StepOK sch ω d st0 K R k)
    (hs : ∀ i, SiteOK K R (H.clock s) (prefixAccM sch ω d st0 m).st
      (prefixAccM sch ω d st0 m).mass i) :
    EntryOK K R (H.clock s) (prefixAccM sch ω d st0 m).st (prefixAccM sch ω d st0 m).mass := by
  set Sw := h.upTo m hm hst with hSw
  have hact : (Sw.M m).act = (prefixAccM sch ω d st0 m).st.activeSet := ofAcc_act _ _ _
  have hst0 : ∀ i ∈ (Sw.M m).act, i ∈ st0.activeSet := fun i hi => by
    rw [← h.matches_in.act_eq]; exact runM_act_anti (Nat.zero_le m) hm hi
  have ht0 : 0 ≤ st0.t := by rw [h.st_t]; exact (H.clock_pos s).le
  have hdec := Sw.decay_all (k := m) le_rfl
  have hsum : ∀ (J : Finset ℕ) (x : ℝ), 0 ≤ x → (J.card : ℝ) ≤ M_ov → ∑ _k ∈ J, x ≤ M_ov * x :=
    fun J x hx hJ => by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hJ hx
  have hlag : ∀ i ∈ (prefixAccM sch ω d st0 m).st.activeSet,
      ‖(ofAcc (H.clock s) (prefixAccM sch ω d st0 m).st (prefixAccM sch ω d st0 m).mass).U i‖ ≤
        R.Λ := by
    intro i hi
    rw [← hact] at hi
    have h1 := Sw.lag_row (i := i) hi
    have h2 : (Sw.M 0).U i = 0 := (h.matches_in.U_eq (hst0 i hi)).trans (h.reset i (hst0 i hi))
    rw [h2, norm_zero, zero_add] at h1
    refine h1.trans (le_trans (add_le_add (hsum (Sw.near i) _ (incU_nn K R) (Sw.near_card i)) le_rfl)
      h.lag_small)
  refine ⟨h.clock, hs, Sw.isUnit_all (k := m) le_rfl, ?_, hlag, ?_, ?_, fun i hi =>
    ((hs i).green_le hi (hlag i hi)).trans h.hg⟩
  · intro x hx y hy
    rw [← hact] at hx hy
    exact (hdec x hx y hy).1
  · intro i hi
    rw [← hact] at hi
    have h1 := Sw.fourth_row (i := i) hi
    have h2 := h.matches_in.fourth_eq ht0 (κ := 1) (by rw [one_mul, h.st_t]; rfl) ⟨i, hst0 i hi⟩
    rw [one_pow, one_mul] at h2
    have h3 : (Sw.M 0).H4 i ≤ H_in := h2 ▸ h.fourth _
    refine h1.trans (le_trans (add_le_add (add_le_add h3
      (hsum (Sw.near i) _ (incH_nn K R) (Sw.near_card i))) le_rfl) h.fourth_small)
  · intro i hi j hj hij
    rw [← hact] at hi hj
    have h1 := Sw.pair_row hi hj hij
    have h2 : (Sw.M 0).W i j = st0.activeOffDiagWnorm i j :=
      h.matches_in.W_eq (hst0 i hi) (hst0 j hj)
    have h3 : wt i j * (Sw.M 0).W i j ≤ C_in := by
      rw [h2]
      refine (mul_le_mul_of_nonneg_left (h.spatial i (hst0 i hi) j (hst0 j hj) hij)
        (wt_nonneg i j)).trans (le_of_eq ?_)
      have hd : 0 < 1 + (ResetGeom.torusLinfDist H.L i j : ℝ) := by positivity
      unfold wt
      rw [mul_left_comm, ← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero, mul_one]
    refine h1.trans (le_trans (add_le_add (add_le_add h3
      (hsum (Sw.near2 i j) _ (incW_nn K R) (Sw.near2_card i j))) le_rfl) h.pair_small)

/-- **Induction over the tiles**: all steps are `RowStep`s and the coordinate caps persist. -/
theorem steps (m : ℕ) (hm : m ≤ sch.order.length) :
    (∀ k < m, StepOK sch ω d st0 K R k) ∧
      ∀ i, SiteOK K R (H.clock s) (prefixAccM sch ω d st0 m).st (prefixAccM sch ω d st0 m).mass i := by
  induction m with
  | zero => exact ⟨fun k hk => absurd hk (Nat.not_lt_zero _), h.site⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hj : m < sch.order.length := by omega
    have hE := h.entry m (by omega) h1 h2
    obtain ⟨h3, h4⟩ := rowStep_tileStepM (by have := h.hL; omega) h.hAout (h.data m hj hE) hE
    rw [prefixAccM_succ sch ω d st0 m hj]
    refine ⟨fun k hk => ?_, h4⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · exact h1 k hk'
    · unfold StepOK
      rw [runM_succ hj, runEdit, runTest, runCol, dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]
      exact h3

/-- **Every prefix state of the real sweep satisfies the entering bounds.** -/
theorem entry_all (m : ℕ) (hm : m ≤ sch.order.length) :
    EntryOK K R (H.clock s) (prefixAccM sch ω d st0 m).st (prefixAccM sch ω d st0 m).mass :=
  h.entry m hm (h.steps m hm).1 (h.steps m hm).2

/-- **The row sweep of the real execution.** -/
def sweep : RowSweep K H.L := h.upTo sch.order.length le_rfl (h.steps _ le_rfl).1

/-- **Its ends are the entering stage state and `sweepEndM`**, once every survivor has mass `q`
(`sweepRunM_mass_q`). -/
theorem sweep_ends
    (hq : ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q) :
    h.sweep.Ends st0 (sweepEndM sch ω d st0) P.q where
  entry := h.matches_in
  exit := by
    have hM : h.sweep.M h.sweep.n = accM sch (sweepRunM sch ω d st0) := by
      change runM sch ω d st0 sch.order.length = _
      unfold runM; rw [prefixAccM_length]
    have hact : (sweepEndM sch ω d st0).activeSet = (sweepRunM sch ω d st0).st.activeSet :=
      markPending_active _ _
    rw [hM]
    refine ⟨rfl, fun i => ?_, fun i hi => ?_⟩
    · obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := markPending_core (sweepRunM sch ω d st0).st
        (sweepRunM sch ω d st0).guards i
      exact ⟨a1.symm, a2.symm, a3.symm, a4.symm⟩
    · rw [hact] at hi
      change (if i ∈ (sweepRunM sch ω d st0).st.activeSet then (sweepRunM sch ω d st0).mass i
        else 0) * H.clock s = H.clock (s + 1)
      rw [ite_eq_left hi, hq i hi, H.clock_succ s]
  t_in := h.st_t.trans h.clock
  t_sw := by
    change H.clock (s + 1) = P.q * K.t
    rw [H.clock_succ s, h.clock]
  κ_nn := P.hq0.le
  κ_le := P.hq_lt1.le

end RunInputs

end Sweep

end

end Anderson3D.GapALegal
