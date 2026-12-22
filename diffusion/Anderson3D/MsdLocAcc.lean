import Anderson3D.MsdLocCaps
import Anderson3D.AugSweepWhole

/-!
# The weighted potential between two tiles

Moment proof, steps 10 to 12, for one sample of the run.

* `accK`, `accB`: the kernel and the diagonal of the state between two tiles.
* `start_eq`, `end_eq`: they are the kernel and the diagonal of the committed trial of the tile at its start and at its end.
* **`tile_point`**: the change on the torus during a tile is at most the change in the box `Q_test`, up to `exp (-1 / t)`.
* `acc_lost`: the same comparison when the run is killed in the tile.
-/

namespace Anderson3D.Msd

open Finset Filter
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.AugSweep Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools
open scoped BigOperators Matrix Topology

noncomputable section

/-- The kernel of the state between two tiles. -/
def accK {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (m : Torus3D L → ℝ) : Matrix (Torus3D L) (Torus3D L) ℝ :=
  sqM (rawM (ofAcc t st m))

/-- The diagonal of the state between two tiles. -/
def accB {L : ℕ} [NeZero L] (av : Torus3D L → ℝ) (β : ℝ) (st : GlobalStageState L) (m : Torus3D L → ℝ) (i : Torus3D L) : ℝ :=
  if i ∈ st.activeSet then av i ^ 2 * (m i - β) else 0

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {Ω : Type}
  {sch : SweepSchedule P H Ω s} {acc acc' : SweepAccM H.L sch.nT} {st1 : GlobalStageState H.L} {σ₁ : Torus3D H.L → Bool}
  {ω₁ : TileOmega P H T} {r : ℕ → TileExecState P H T}

lemma raw_exec {st : TileExecState P H T} (h : tilePhysOp T st * st.fullG = 1) : rawM (ofExec T st) = rawH T st := by
  have ha : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
  unfold rawM rawH; rw [ha, ofExec_res h]; rfl

lemma raw_congr {L : ℕ} [NeZero L] {M N : MassState L} (ha : N.act = M.act) (ht : N.t = M.t) (hr : N.res = M.res) : rawM N = rawM M := by
  unfold rawM; rw [ha, ht, hr]

/-- **The start of the trial.** -/
theorem start_eq (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) (hm : ∀ x ∈ acc.st.activeSet, acc.mass x ≠ 0)
    (hinv : tilePhysOp T (r 0) * (r 0).fullG = 1) (av : Torus3D H.L → ℝ) (β : ℝ) :
    accK (H.clock s) acc.st acc.mass = kerE T (r 0) ∧ accB av β acc.st acc.mass = bT T av β (r 0) := by
  have hr0 : r 0 = initTileExecStateM T st1 acc.mass σ₁ := by rw [h.run]; rfl
  have hact : (r 0).curSt.activeSet = st1.activeSet := by rw [hr0]; exact preconvertStateM_activeSet _ _ _ _
  have hop : (ofExec T (r 0)).op = (ofAcc (H.clock s) st1 acc.mass).op := by
    rw [ofExec_op, hr0, tilePhysOp_initM T st1 acc.mass σ₁ (fun i hi =>
      hm i (h.act ▸ preconvSet_subset_active T st1 hi))]
    have h1 : (ofAcc (H.clock s) st1 acc.mass).diag = mixedDiag T.t st1 acc.mass := by
      funext i
      unfold MassState.diag mixedDiag ofAcc
      dsimp only
      cases hk : (st1.site i).kind with
      | terminal => rfl
      | coupled => rw [ite_eq_left (by simp [GlobalStageState.activeSet, hk])]; rfl
      | auxiliary => rw [ite_eq_left (by simp [GlobalStageState.activeSet, hk])]; rfl
    unfold MassState.op mixedOp
    rw [h1]; rfl
  constructor
  · unfold accK kerE
    rw [← raw_exec hinv]
    refine congrArg sqM (raw_congr (h.same.act_eq.symm.trans ?_) ?_ (h.same.res_eq.symm.trans ?_))
    · unfold ofExec; rw [ofAcc_act, ofAcc_act, hact]
    · rfl
    · unfold MassState.res; rw [hop]
  · funext i
    unfold accB bT
    rw [hact, h.act]
    by_cases hi : i ∈ acc.st.activeSet
    · rw [ite_eq_left hi, ite_eq_left hi, hr0, initM_portMass, ite_eq_left (by rw [h.act]; exact hi)]
    · rw [ite_eq_right hi, ite_eq_right hi]

/-- **The end of the trial.** -/
theorem end_eq (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) (hinv : tilePhysOp T (r T.numSlots) * (r T.numSlots).fullG = 1)
    (av : Torus3D H.L → ℝ) (β : ℝ) :
    accK (H.clock s) acc'.st acc'.mass = kerE T (r T.numSlots) ∧ accB av β acc'.st acc'.mass = bT T av β (r T.numSlots) := by
  have hE : (r T.numSlots).curSt.E = acc'.st.E := by
    rw [h.run, (tracked_runTileFreeM T st1 acc.mass σ₁ sch.A_pass T.numSlots ω₁).E_eq, h.end_E, ← h.E_eq]; rfl
  have ha : (r T.numSlots).curSt.activeSet = acc'.st.activeSet := by
    ext x; rw [mem_act, mem_act, h.end_site]
  constructor
  · unfold accK kerE
    rw [← raw_exec hinv]
    refine congrArg sqM (congrArg rawM ?_)
    unfold ofExec ofAcc
    rw [hE, ha, h.end_site, h.end_mass]; rfl
  · funext i
    unfold accB bT
    rw [ha, h.end_mass]

/-- **The change on the torus is at most the change in the box**, for the committed trial of a tile. -/
theorem tile_point {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {Ω : Type}
      {sch : SweepSchedule P H Ω s} {acc acc' : SweepAccM H.L sch.nT} {st1 : GlobalStageState H.L} {σ₁ : Torus3D H.L → Bool}
      {ω₁ : TileOmega P H T} {r : ℕ → TileExecState P H T}, T.t = t → CommTrial sch acc acc' T st1 σ₁ ω₁ r → TrialTails C T r →
      (∀ x ∈ acc.st.activeSet, acc.mass x ≠ 0) → ∀ (av : Torus3D H.L → ℝ) (β ζ η : ℝ), 0 ≤ β → β ≤ P.q → 0 ≤ ζ → ζ ≤ 1 →
      AvOk T av ζ (r 0) → AvOk T av ζ (r T.numSlots) → t ^ (1 / 2 : ℝ) ≤ η → η ≤ 1 →
      (1 + ζ) ^ 2 * (1 - β) * (1 + xiC C t) ≤ 1 - η →
      ∀ (w : Torus3D H.L → Torus3D H.L → ℝ) (W : ℝ), (∀ i j, 0 ≤ w i j) → (∀ i j, w i j ≤ W) →
        wsum w (pot (accK (H.clock s) acc'.st acc'.mass) (accB av β acc'.st acc'.mass)) ≤
          wsum w (pot (accK (H.clock s) acc.st acc.mass) (accB av β acc.st acc.mass)) +
          (wsum w (pot (boxK T.Q_test (kerE T (r T.numSlots))) (bT T av β (r T.numSlots))) -
            wsum w (pot (boxK T.Q_test (accK (H.clock s) acc.st acc.mass)) (accB av β acc.st acc.mass))) +
          Fintype.card (Torus3D H.L) * (W * (2 * Real.exp (-(1 / t)))) := by
  have hC0 : 0 < C := by linarith
  filter_upwards [trial_rows (C := C) (βm := (2 * C) ^ 2) (lo := (C ^ 3)⁻¹) (up := C ^ 3) hC (by positivity) (by positivity) (by positivity),
    self_mem_nhdsWithin] with t h1 ht0
  intro P H s l T Ω sch acc acc' st1 σ₁ ω₁ r ht h hr hm av β ζ η hβ0 hβ hζ hζ1 hav0 havN hη hη1 hnum w W hw0 hwW
  have hη0 : 0 < η := (Real.rpow_pos_of_pos ht0 _).trans_le hη
  have hN := hr.near T.numSlots le_rfl
  obtain ⟨e1, e2⟩ := start_eq h hm (hr.caps 0 (Nat.zero_le _)).inv av β
  obtain ⟨e3, e4⟩ := end_eq h (hr.caps _ le_rfl).inv av β
  rw [e1, e2, e3, e4]
  have k0 := caps_locK hC (hr.caps 0 (Nat.zero_le _)) hβ0 hβ hζ hζ1 hav0 hη0 (by rw [ht]; exact hnum)
  have kN := caps_locK hC (hr.caps _ le_rfl) hβ0 hβ hζ hζ1 havN hη0 (by rw [ht]; exact hnum)
  rw [ht] at k0 kN
  refine h1 T ht r hr T.numSlots le_rfl η hη hη1 _ _ _ _ k0 kN (fun i hi => ?_) w W hw0 hwW
  obtain ⟨q1, q2⟩ := hN.off i fun q => hi (hN.S_K0 q)
  unfold bT
  by_cases ha : i ∈ (r 0).curSt.activeSet
  · rw [ite_eq_left ha, ite_eq_left ((act_iff hN hi).2 ha), q2]
  · rw [ite_eq_right ha, ite_eq_right fun q => ha ((act_iff hN hi).1 q)]

/-- **The run is killed in the tile.** -/
theorem acc_lost {C : ℝ} (hC : 1 ≤ C) (h : CommTrial sch acc acc' T st1 σ₁ ω₁ r) (h0 : PreCaps T C (r 0))
    (hm : ∀ x ∈ acc.st.activeSet, acc.mass x ≠ 0) {av : Torus3D H.L → ℝ} {β ζ η : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ P.q) (hζ : 0 ≤ ζ)
    (hav0 : AvOk T av ζ (r 0)) (hη : 0 < η) (hnum : (1 + ζ) ^ 2 * (1 - β) * (1 + xiC C T.t) ≤ 1 - η)
    {w : Torus3D H.L → Torus3D H.L → ℝ} (hw0 : ∀ i j, 0 ≤ w i j) (B : Finset (Torus3D H.L)) {err : ℝ} (he : 0 ≤ err) :
    0 ≤ wsum w (pot (accK (H.clock s) acc.st acc.mass) (accB av β acc.st acc.mass)) +
      (0 - wsum w (pot (boxK B (accK (H.clock s) acc.st acc.mass)) (accB av β acc.st acc.mass))) + err := by
  obtain ⟨e1, e2⟩ := start_eq h hm h0.inv av β
  rw [e1, e2]
  exact killed_le hw0 (caps_con hC h0 hβ0 hβ hζ hav0 hη hnum) (kerE_nn _) (fun i => (caps_b h0 hβ0 hβ hζ hav0 i).1) B he

end

end Anderson3D.Msd
