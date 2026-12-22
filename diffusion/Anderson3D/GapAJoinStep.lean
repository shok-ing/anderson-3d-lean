import Anderson3D.GapALegalFormTrial
import Anderson3D.GapAJoinBlock

/-!
# Join, form records 4: the steps of a trial with their deleted ports

`shape_data_del`, `trial_step_del`: `GapALegalForm.shape_data` and `trial_step_cases` with the additional
statement that the deleted ports are admissible (`DelP`), so that `blk_of_prestate` applies to them.
The proofs are those of the original statements.
-/

namespace Anderson3D.GapAJoin

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec Anderson3D.GapALegalForm
open Anderson3D.GapALegal.MassState (op_mul_res)
open Anderson3D.GapTrans (DelP)
open Anderson3D.OrdinaryTile.GapAPre (StepShape preAux preCpl preCasc casc cascSite bitPorts cascPorts)
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- What a step without alarm does, with the deleted ports. -/
theorem shape_data_del {A_pass : ℝ} {e : Torus3D H.L → ℝ} {st st' : TileExecState P H T}
    (hsh : StepShape A_pass st st') (hI : SlotInv T e st) (hsl : ∀ x ∈ st.remSlots, x ∈ T.slotList)
    (hnd : st.remSlots.Nodup) :
    (st'.curSt = st.curSt ∧ st'.portMass = st.portMass ∧ st'.recJ = st.recJ ∧ st'.recL = st.recL) ∨
      ∃ pre V far Z, st' = advanceTileRecords T A_pass st pre V far ∧ StepData st pre V Z ∧
        DelP T st V := by
  have hone : ∀ (pre : TileExecState P H T) (x : Torus3D H.L) (sd : SiteData), x ∈ st.remSlots →
      x ∈ st.curSt.activeSet → sd.kind ≠ .terminal →
      pre.curSt = { st.curSt with site := fun i => if i = x then sd else st.curSt.site i } →
      pre.portMass = (fun i => if i = x then P.q else st.portMass i) →
      pre.remSlots = st.remSlots.erase x → StepData st pre (bitPorts T x) {x} := by
    intro pre x sd hx hxa hsd h1 h2 h3
    have hsite : ∀ i, pre.curSt.site i = if i = x then sd else st.curSt.site i := fun i => by rw [h1]
    have hact : ∀ i, i ∈ pre.curSt.activeSet ↔ i ∈ st.curSt.activeSet := fun i => by
      rw [mem_actSet, mem_actSet, hsite]
      by_cases hi : i = x
      · rw [ite_eq_left hi, hi]; exact ⟨fun _ => mem_actSet.1 hxa, fun _ => hsd⟩
      · rw [ite_eq_right hi]
    refine ⟨fun a => ?_, Finset.singleton_subset_iff.2 hxa,
      Finset.singleton_subset_iff.2 (slot_mem_K0 (hsl x hx)), fun i hi => ?_, by rw [h1],
      ⟨x, Finset.mem_singleton_self x, hI.rem_one hxa hx, fun _ => by rw [h2]; simp⟩⟩
    · unfold tilePortMass2 bitPorts
      dsimp only
      simp only [hact, h2, h3, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hax : portSite T a = x
      · have h4 : x ∉ st.remSlots.erase x := hnd.not_mem_erase
        cases hb : portIsBit T a <;> simp [hax, hxa, hx, h4]
      · simp [hax, List.mem_erase_of_ne hax]
    · have hi' : i ≠ x := by simpa using hi
      rw [hsite, h2]; simp [hi']
  cases hsh with
  | skip i sl rc hsl' hact h => subst h; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | aux x ξ rc hx hk ha h =>
    refine Or.inr ⟨_, _, _, {x}, h, hone _ x _ hx (mem_actSet.2 hk) ?_ rfl rfl rfl,
      delP_bit hsl hx hk⟩
    exact hk
  | cpl x f rc hx hk ha h =>
    refine Or.inr ⟨_, _, _, {x}, h, hone _ x _ hx (mem_actSet.2 (by rw [hk]; decide)) ?_ rfl rfl rfl,
      delP_bit hsl hx (by rw [hk]; decide)⟩
    change (st.curSt.site x).kind ≠ _
    rw [hk]; decide
  | casc x fin rc far hx hk ha hlate hab h =>
    have hxa : x ∈ st.curSt.activeSet := mem_actSet.2 (by rw [hk]; decide)
    have hZa := GapAPre.casc_sub_active st x fin hxa
    have hxZ : x ∈ (casc st x fin).queried := bfsCascade_root _ _ _ _ _ _
    have hact : ∀ i, i ∈ (preCasc st x fin rc).curSt.activeSet ↔
        i ∈ st.curSt.activeSet ∧ i ∉ (casc st x fin).queried := fun i => by
      rw [mem_actSet, mem_actSet]
      change (cascSite st (casc st x fin).queried fin i).kind ≠ .terminal ↔ _
      unfold cascSite
      split_ifs with hz
      · simp [hz]
      · simp [hz]
    refine Or.inr ⟨_, _, far, (casc st x fin).queried, h, ⟨fun a => ?_, hZa,
      casc_K0 st (hsl x hx) fin, fun i hi => ?_, rfl,
      ⟨x, hxZ, hI.rem_one hxa hx, fun h' => absurd hxZ ((hact x).1 h').2⟩⟩,
      delP_casc hsl hx (by rw [hk]; decide) fin⟩
    · have hrem : (preCasc st x fin rc).remSlots = st.remSlots.erase x := rfl
      have hpm : ∀ i, (preCasc st x fin rc).portMass i =
          if i ∈ (casc st x fin).queried then 0 else st.portMass i := fun i => rfl
      by_cases hz : portSite T a ∈ (casc st x fin).queried
      · have h1 : tilePortMass2 T (preCasc st x fin rc) a = 0 := by
          unfold tilePortMass2; dsimp only
          rw [ite_eq_left (fun h' => ((hact _).1 h').2 hz)]
        rw [h1]
        split_ifs with hV
        · rfl
        · by_contra hne
          exact hV (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz,
            lt_of_le_of_ne (hI.mass2_nn a) hne⟩)
      · have hV : a ∉ cascPorts st (casc st x fin).queried := fun h' => hz (Finset.mem_filter.1 h').2.1
        have hax : portSite T a ≠ x := fun h' => hz (h' ▸ hxZ)
        rw [ite_eq_right hV]
        unfold tilePortMass2
        simp only [hact, hz, not_false_eq_true, and_true, hrem, hpm, List.mem_erase_of_ne hax, ↓reduceIte]
    · change cascSite st _ fin i = _ ∧ (if i ∈ (casc st x fin).queried then 0 else st.portMass i) = _
      unfold cascSite
      rw [ite_eq_right hi, ite_eq_right hi]; exact ⟨rfl, rfl⟩

variable {c : FarConst} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}
  {base : Torus3D H.L → ℂ} {kM : ℕ}

/-- What one slot does, with the deleted ports. -/
theorem trial_step_del (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) {k : ℕ} (hk : k < kM) :
    (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) =
        ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) ∧
      (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω).recJ =
        (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recJ ∧
      (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω).recL =
        (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recL) ∨
    ∃ pre V Z, StepData (runTileFreeM T st0 mass0 σ₀ A_pass k ω) pre V Z ∧
      DelP T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) V ∧
      ExecOK T pre ∧ SlotInv T mass0 pre ∧
      ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) = ofExec T pre ∧
      (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω).recJ =
        (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recJ +
          localJIncrement T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) pre V ∧
      (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω).recL =
        (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recL +
          localLIncrement T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) pre V ∧
      FarStep c Z (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) (ofExec T pre) := by
  have hal := h.no_alarm k hk.le
  have hal' := h.no_alarm (k + 1) hk
  have hI := runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k (hk.le.trans h.le) hal
  have hstop := (runTileFreeM_stopped T st0 mass0 σ₀ A_pass ω k).trans hal
  have hsh := stepShape_of_noAlarm A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω) hI.1.rem_nd
    hstop hal'
  have hS := slotInv_run (ω := ω) (σ₀ := σ₀) (A_pass := A_pass) h.slot_one h.two (hk.le.trans h.le) hal
  have hS' := slotInv_run (ω := ω) (σ₀ := σ₀) (A_pass := A_pass) h.slot_one h.two (Nat.le_trans hk h.le) hal'
  have hO := h.ok k hk.le
  have hO' := h.ok (k + 1) hk
  have hrun : runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω =
      clearStop (stepTileExec T A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) := rfl
  rcases shape_data_del hsh hS hI.1.rem_sub hI.1.rem_nd with ⟨h1, h2, h3, h4⟩ | ⟨pre, V, far, Z, h1, h2, h3⟩
  · refine Or.inl ⟨?_, h3, h4⟩
    rw [hrun]
    change ofAcc T.t (stepTileExec T A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).curSt
      (stepTileExec T A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).portMass = _
    rw [h1, h2]; rfl
  · have hE : ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) = ofExec T pre := by
      rw [hrun, h1]; rfl
    have hOp : ExecOK T pre := by
      rw [hrun, h1] at hO'; exact ⟨hO'.hHG, hO'.hsqA⟩
    have hSp : SlotInv T mass0 pre := by
      rw [hrun, h1] at hS'; exact ⟨hS'.slot, hS'.other, hS'.two⟩
    have hG : (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω).fullG = pre.fullG := by
      rw [hrun, h1]; rfl
    have hunit : ∀ {st : TileExecState P H T}, ExecOK T st → IsUnit (ofExec T st).op.det :=
      fun {st} ho => by
        rw [ofExec_op]; exact Matrix.isUnit_det_of_right_inverse ho.hHG
    have hact : ∀ st : TileExecState P H T, (ofExec T st).act = st.curSt.activeSet :=
      fun st => ofAcc_act _ _ _
    have hZ0 : ∀ z ∈ Z, z ∈ st0.activeSet := fun z hz => by
      have h5 := (tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω).act (h2.Z_act hz)
      rwa [init_act] at h5
    refine Or.inr ⟨pre, V, Z, h2, h3, hOp, hSp, hE, by rw [hrun, h1]; rfl, by rw [hrun, h1]; rfl, ?_⟩
    exact
      { E_eq := h2.E_eq
        t_eq := rfl
        t_nn := T.t_pos.le
        t_le := T.t_le_one
        unit := hunit hO
        unit' := hunit hOp
        Z_act := by rw [hact]; exact h2.Z_act
        act_sub := by rw [hact, hact]; exact h2.act
        off := fun i hi => by
          obtain ⟨g1, g2⟩ := h2.off i hi
          refine ⟨?_, ofAcc_mass_of_eq (by rw [g1]) g2⟩
          change MassState.CoreEq (pre.curSt.site i) (GlobalStageState.site _ i)
          rw [g1]; exact MassState.CoreEq.refl _
        diag := fun i _ => by
          have g1 := h.diag k hk.le i
          have g2 := h.diag (k + 1) hk i
          rw [hE] at g2
          have g3 := norm_sub_le ((ofExec T pre).diag i - base i)
            ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).diag i - base i)
          rw [sub_sub_sub_cancel_right] at g3
          linarith
        mid := fun a ha b hb => by
          rw [ofExec_res hOp.hHG, ← hG]
          exact h.mid (k + 1) hk a (h2.Z_K0 ha) (hZ0 a ha) b (h2.Z_K0 hb) (hZ0 b hb)
        dec := h.dec k hk.le
        coord := h.coord k hk.le
        coord' := by rw [← hE]; exact h.coord (k + 1) hk }

end

end Anderson3D.GapAJoin
