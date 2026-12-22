import Anderson3D.GapALegalFormVar
import Anderson3D.GapALegalFormStepE
import Anderson3D.GapAJoinStep
import Anderson3D.GapAJoinBox
import Anderson3D.GapALBlkU

/-!
# Part A, O1: the energy record of one tile at a good prefix

`globRec A₀ M M' f` is the global record of a step from the mass state `M` to `M'`.

* `globRec_idle`: a step that does not change the mass state has record `0`.
* `tile_rec_split`: the sum of the global records over the slots of a trial is the form of the summed
  tile weights, plus the variance terms, plus the far part.
* `tile_rec_le`: at a prefix with small second record the sum is bounded by the energy near the tile,
  with the row bound `ρ` and the far part as inputs.
* `tile_rec_le_cfg`: the same for a scheduled tile (first trial or retry) and the run over `K`, with the
  invertibility of the deleted blocks from the prestate facts.
* `tile_stepRec`: the records are the `stepRec` of `portEnergy`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {A₀ : Finset (Torus3D H.L)}

/-- Global record of a step. -/
def globRec (P : ScaleParams) {H : HorizonConfig P} (A₀ : Finset (Torus3D H.L)) (M M' : MassState H.L)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) : ℝ :=
  portForm A₀ P.w P.q M' f - trForm (portAlive A₀ M') (portForm A₀ P.w P.q M) f

/-- **An idle step has record zero.** -/
lemma globRec_idle (M : MassState H.L) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) :
    globRec P A₀ M M f = 0 := by
  unfold globRec trForm
  have : {y : ℝ | ∃ g : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ, (∀ i ∈ portAlive A₀ M, g i = f i) ∧
      y = portForm A₀ P.w P.q M g} = {portForm A₀ P.w P.q M f} := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩; exact portForm_dep _ _ g f hg
    · rintro rfl; exact ⟨f, fun _ _ => rfl, rfl⟩
  rw [this, csInf_singleton, sub_self]

open scoped Classical in
lemma stepDel_idle (M : MassState H.L) : stepDel A₀ M M = ∅ := by unfold stepDel; simp

open scoped Classical in
/-- Cross error of a step. -/
def stepCross (A₀ : Finset (Torus3D H.L)) (T : TileConfig P H s l) (M M' : MassState H.L)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (c : ℂ) : ℝ :=
  crossE (boxQ A₀ T) (stepDel A₀ M M') (portWt (P := P) A₀ M) (portAlive A₀ M') f c

section Trial

variable {c : FarConst} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}
  {base : Torus3D H.L → ℂ} {kM : ℕ}

/-- **The global records of a trial.** `W` are the step weights, `x` the cross errors. -/
theorem tile_rec_split (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM)
    (hA0 : st0.activeSet ⊆ A₀) (hKQ : T.K_0 ⊆ T.Q_0) (a0 : PortIdx T)
    (hr : ∀ j < kM, ∀ i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.activeSet,
      0 ≤ ((runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.site i).rExact.im)
    (hblk : ∀ j < kM, ∀ V, GapTrans.DelP T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) V →
      IsUnit (elimB V (GapAPre.portW T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))).det) :
    ∃ W : ℕ → PortIdx T → PortIdx T → ℝ,
      (∀ k < kM, StepW T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
        (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) (W k)) ∧
      ∀ j < kM, ∀ (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) (z : ℂ), ∃ x : ℝ, 0 ≤ x ∧
        x ≤ stepCross A₀ T (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
          (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f z ∧
        globRec P A₀ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
            (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f =
          GapAPre.gForm (W j) (boxF T mass0 a0 f v) +
            stepVar T mass0 a0 (runTileFreeM T st0 mass0 σ₀ A_pass j ω)
              (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω) f +
            stepFar (P := P) A₀ T (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
              (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f - x := by
  classical
  have hS : ∀ j ≤ kM, SlotInv T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass j ω) := fun j hj =>
    slotInv_run h.slot_one h.two (hj.trans h.le) (h.no_alarm j hj)
  have hAct : ∀ j, (runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.activeSet ⊆ A₀ := fun j x hx => by
    have h5 := (tracked_runTileFreeM T st0 mass0 σ₀ A_pass j ω).act hx
    rw [init_act] at h5; exact hA0 h5
  have hex : ∀ j, ∃ w, j < kM → StepW T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass j ω)
        (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω) w ∧
      ∀ (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) (z : ℂ), ∃ x : ℝ, 0 ≤ x ∧
        x ≤ stepCross A₀ T (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
          (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f z ∧
        globRec P A₀ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
            (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f =
          GapAPre.gForm w (boxF T mass0 a0 f v) +
            stepVar T mass0 a0 (runTileFreeM T st0 mass0 σ₀ A_pass j ω)
              (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω) f +
            stepFar (P := P) A₀ T (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
              (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f - x := by
    intro j
    by_cases hj : j < kM
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have hO := h.ok j hj.le
    have hO' := h.ok (j + 1) hj
    have hI := hS j hj.le
    have hI' := hS (j + 1) hj
    rcases GapAJoin.trial_step_del h hj with ⟨h1, -, h3⟩ | ⟨pre, V, Z, hZ, hV, hOp, hIp, hE, -, hrL, -⟩
    · refine ⟨_, fun _ => ⟨Or.inl ⟨h1, h3, rfl⟩, fun f v z => ⟨0, le_rfl, ?_, ?_⟩⟩⟩
      · rw [h1]; unfold stepCross crossE; rw [stepDel_idle, Finset.sum_empty]
      · have e1 : stepVar T mass0 a0 (runTileFreeM T st0 mass0 σ₀ A_pass j ω)
            (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω) f = 0 := by
          rw [stepVar_congr hO hO' hI hI' h1]
          unfold stepVar
          exact Finset.sum_eq_zero fun a _ => by rw [sub_self, ite_self, mul_zero]
        rw [e1, h1, globRec_idle, GapAPre.gForm_zero]
        unfold stepFar; ring
    · refine ⟨_, fun _ => ⟨Or.inr ⟨pre, V, Z, hZ, hOp, hIp, hE, hrL, rfl⟩, fun f v z => ?_⟩⟩
      have hp : ∀ i ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).act,
          0 ≤ massP (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)) i := fun i hi => by
        rw [show (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).act = _ from ofAcc_act _ _ _] at hi
        exact div_nonneg (hr j hj i hi) (norm_nonneg _)
      have hB := boxStep_of_pull (A₀ := A₀) hL hZ hKQ (execOK_symm hL hO) (execOK_symm hL hOp) hI hIp
        (hr j hj) hp (boxPull_of_exec hO hI (hAct j) a0)
        (boxPull_of_exec hOp hIp (hZ.act.trans (hAct j)) a0) (hblk j hj V hV)
      obtain ⟨x, h1, h2, h3⟩ := hB f v z
      refine ⟨x, h1, ?_, ?_⟩
      · rw [hE]; exact h2
      · rw [hE, stepVar_congr hOp hO' hIp hI' hE]; exact h3
  choose W hW using hex
  exact ⟨W, fun k hk => (hW k hk).1, fun j hj => (hW j hj).2⟩

/-- **The energy record of one tile at a prefix with small second record.** Inputs: the cutoff `hloc`
(step 4), the row bound `ρ` at the ports off the slots, and the far part on the right. -/
theorem tile_rec_le (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM)
    (hA0 : st0.activeSet ⊆ A₀) (hKQ : T.K_0 ⊆ T.Q_0) (a0 : PortIdx T)
    (hr : ∀ j < kM, ∀ i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.activeSet,
      0 ≤ ((runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.site i).rExact.im)
    (hblk : ∀ j < kM, ∀ V, GapTrans.DelP T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) V →
      IsUnit (elimB V (GapAPre.portW T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))).det)
    {Ra : Finset (Torus3D H.L)} {C : ℝ} (hC : 0 ≤ C)
    (hloc : ∀ (w : PortIdx T → PortIdx T → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ g v, |GapAPre.gForm w g| ≤ ε * GapAL.tEnergy T g v) → ∀ g v,
        |GapAPre.gForm w g| ≤ C * ε * splitE (portSite T) (H.clock 0 * T.t) Finset.univ Ra g v)
    {k : ℕ} (hk : k ≤ kM) (hg : GapAL.LNGood T (runTileFreeM T st0 mass0 σ₀ A_pass k ω))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ j ≤ k, ∀ a, 0 < tilePortMass2 T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a →
      portSite T a ∉ T.slotList →
      |tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a -
        tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω) a| ≤ ρ)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) (z : ℕ → ℂ) :
    |∑ j ∈ Finset.range k, globRec P A₀ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f| ≤
      (C * ((1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2)) + ρ) *
          splitE portSiteOf (H.clock 0 * T.t) (boxQ A₀ T) Ra f v +
        (|∑ j ∈ Finset.range k, stepFar (P := P) A₀ T (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
            (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f| +
          ∑ j ∈ Finset.range k, stepCross A₀ T (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
            (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f (z j)) := by
  obtain ⟨W, hW, hstep⟩ := tile_rec_split hL h hA0 hKQ a0 hr hblk
  have hex : ∀ j, ∃ x : ℝ, j < kM → 0 ≤ x ∧
      x ≤ stepCross A₀ T (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f (z j) ∧
      globRec P A₀ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
          (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f =
        GapAPre.gForm (W j) (boxF T mass0 a0 f v) +
          stepVar T mass0 a0 (runTileFreeM T st0 mass0 σ₀ A_pass j ω)
            (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω) f +
          stepFar (P := P) A₀ T (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
            (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f - x := fun j => by
    by_cases hj : j < kM
    · obtain ⟨x, hx⟩ := hstep j hj f v (z j); exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose x hx using hex
  have hlt : ∀ j ∈ Finset.range k, j < kM := fun j hj => (Finset.mem_range.1 hj).trans_le hk
  rw [Finset.sum_congr rfl fun j hj => (hx j (hlt j hj)).2.2, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg T.t_pos.le _)
  have hform : ∀ g v, |GapAPre.gForm (fun a b => ∑ j ∈ Finset.range k, W j a b) g| ≤
      (1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2) * GapAL.tEnergy T g v := fun g v => by
    obtain ⟨h3, -, h4⟩ := rawL_sum_of hL h hW k hk
    rw [gForm_sum, ← h4 g]; exact GapAL.rawForm_le_of_good T h3 hg g v
  have b1 := hloc _ _ e1 hform (boxF T mass0 a0 f v) v
  rw [gForm_sum] at b1
  have b2 := stepVar_sum_le (A₀ := A₀) h a0 hk hρ hrow f
  have b3 : ∑ j ∈ Finset.range k, x j ≤ ∑ j ∈ Finset.range k,
      stepCross A₀ T (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f (z j) :=
    Finset.sum_le_sum fun j hj => (hx j (hlt j hj)).2.1
  have b4 : 0 ≤ ∑ j ∈ Finset.range k, x j := Finset.sum_nonneg fun j hj => (hx j (hlt j hj)).1
  -- the two energies are paid by the global one
  have b5 := boxF_split_le mass0 a0 f v
  have hb : 0 ≤ (H.clock 0 * T.t)⁻¹ := inv_nonneg.2 (GapAL.tb_pos T).le
  set Gr := (H.clock 0 * T.t)⁻¹ * ∑ x ∈ Ra, ∑ d : Fin 3, ‖v (x + torusBasis H.L d) - v x‖ ^ 2 with hGr
  have hGr0 : 0 ≤ Gr := mul_nonneg hb (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set Vr := ∑ a, fibVar (boxL T a0) (boxG T mass0) f a with hVr
  have hVr0 : 0 ≤ Vr := Finset.sum_nonneg fun a _ => fibVar_nonneg (boxG_nn mass0) f a
  set Lt := ∑ a, ‖boxF T mass0 a0 f v a - v (portSite T a)‖ ^ 2 with hLt
  have hLt0 : 0 ≤ Lt := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e2 : splitE (portSite T) (H.clock 0 * T.t) Finset.univ Ra (boxF T mass0 a0 f v) v = Lt + Gr := rfl
  have e3 : splitE portSiteOf (H.clock 0 * T.t) (boxQ A₀ T) Ra f v =
      ∑ p ∈ boxQ A₀ T, ‖f p - v (portSiteOf p)‖ ^ 2 + Gr := rfl
  rw [e2] at b1
  rw [e3]
  set Lg := ∑ p ∈ boxQ A₀ T, ‖f p - v (portSiteOf p)‖ ^ 2 with hLg
  have hCε := mul_nonneg hC e1
  have m1 := mul_le_mul_of_nonneg_left (show Lt + Gr ≤ Lg + Gr by linarith) hCε
  have m2 := mul_le_mul_of_nonneg_left (show Vr ≤ Lg + Gr by linarith) hρ
  have a1 := abs_le.1 b1
  have a2 := abs_le.1 b2
  have a3 := neg_abs_le (∑ j ∈ Finset.range k, stepFar (P := P) A₀ T
    (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
      (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f)
  have a4 := le_abs_self (∑ j ∈ Finset.range k, stepFar (P := P) A₀ T
    (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
      (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f)
  rw [add_mul]
  exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩

/-- The records of a trial are the `stepRec` of the port energies of a sweep. -/
lemma tile_stepRec {n b k : ℕ} {Ms : ℕ → MassState H.L}
    (hMs : ∀ m ≤ k, Ms (b + (m + 1)) = ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω))
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) :
    ∑ m ∈ Finset.Ico (b + 1) (b + 1 + k), (portEnergy A₀ P.w P.q n Ms).stepRec m f =
      ∑ j ∈ Finset.range k, globRec P A₀ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω))
        (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (j + 1) ω)) f := by
  rw [Finset.sum_Ico_eq_sum_range, show b + 1 + k - (b + 1) = k by omega]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have h1 := hMs j hj'.le
  have h2 := hMs (j + 1) hj'
  rw [← h1, ← h2, show b + (j + 1) = b + 1 + j by omega, show b + (j + 1 + 1) = b + 1 + j + 1 by omega]
  rfl

/-- Caps at fewer prefixes. -/
lemma TrialCaps.mono {k : ℕ} (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) (hk : k ≤ kM) :
    TrialCaps c T st0 mass0 σ₀ A_pass ω base k where
  le := hk.trans h.le
  no_alarm := fun j hj => h.no_alarm j (hj.trans hk)
  slot_one := h.slot_one
  two := h.two
  ok := fun j hj => h.ok j (hj.trans hk)
  diag := fun j hj => h.diag j (hj.trans hk)
  mid := fun j hj => h.mid j (hj.trans hk)
  dec := fun j hj => h.dec j (hj.trans hk)
  coord := fun j hj => h.coord j (hj.trans hk)
  A_ne := fun j hj => h.A_ne j (hj.trans hk)

end Trial

/-- **The energy record of a scheduled tile at a good prefix** (first trial or retry, run over
`passSet`). The threshold `t₀` depends only on the numerical fields `fld P₀`, `C_pre`, `A_pass` and the
cascade cap; it is chosen before `σ`. Hypotheses: the row bound `ρ` off the slots, and the far part, which is the last bracket. -/
theorem tile_rec_le_cfg (P₀ : ScaleParams) (A_pass C_pre : ℝ) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), GapAUniform.fld P = GapAUniform.fld P₀ →
      ∀ (H : HorizonConfig P) (I : GapA.Sched.SchedInp P H) (s : Fin H.m)
      (i : Fin (I.grid s).nT) (aux : Bool) (c : FarConst) (st0 : GlobalStageState H.L)
      (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H (I.cfg s i aux))
      (base : Torus3D H.L → ℂ) (kM k : ℕ) (A₀ : Finset (Torus3D H.L)) (ρ : ℝ),
      I.B ≤ B → H.clock s.val ≤ t₀ → H.clock s.val ≤ GapA.Sched.schedTstar I.B →
      TrialCaps c (I.cfg s i aux) st0 mass0 σ₀ A_pass ω base kM → st0.activeSet ⊆ A₀ → k ≤ kM →
      GapAL.prefixGood (I.cfg s i aux) (fun j =>
        runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st0) st0 mass0 σ₀ A_pass j ω) k →
      (∀ j < k, GapAL.prefixGood (I.cfg s i aux) (fun j =>
          runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st0) st0 mass0 σ₀ A_pass j ω) j →
        TilePrestateCondKS P H (I.cfg s i aux) (passSet (I.cfg s i aux) st0) A_pass C_pre
          (runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st0) st0 mass0 σ₀ A_pass j ω)) →
      0 ≤ ρ →
      (∀ j ≤ k, ∀ a, 0 < tilePortMass2 (I.cfg s i aux)
          (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass j ω) a →
        portSite (I.cfg s i aux) a ∉ (I.cfg s i aux).slotList →
        |tileRow (I.cfg s i aux) (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass j ω) a -
          tileRow (I.cfg s i aux) (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass 0 ω) a| ≤ ρ) →
      ∀ (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) (z : ℕ → ℂ),
        |∑ j ∈ Finset.range k,
            globRec P A₀ (ofExec _ (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass j ω))
              (ofExec _ (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass (j + 1) ω)) f| ≤
          (650 * ((1 / 2 : ℝ) * H.clock s.val ^ (Freedman.aStarPar / 2)) + ρ) *
              splitE portSiteOf (H.clock 0 * H.clock s.val) (boxQ A₀ (I.cfg s i aux))
                (GapAJoin.boxRa I s i) f v +
            (|∑ j ∈ Finset.range k, stepFar (P := P) A₀ (I.cfg s i aux)
                (ofExec _ (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass j ω))
                (ofExec _ (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass (j + 1) ω)) f| +
              ∑ j ∈ Finset.range k, stepCross A₀ (I.cfg s i aux)
                (ofExec _ (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass j ω))
                (ofExec _ (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass (j + 1) ω)) f (z j)) := by
  obtain ⟨X, t₀, -, ht₀, hblk⟩ := GapAJoin.blk_of_prestate_unif P₀ A_pass C_pre B
  refine ⟨t₀, ht₀, ?_⟩
  intro P hP H I s i aux c st0 mass0 σ₀ ω base kM k A₀ ρ hB ht htS h hA0 hk hg hpre hρ hrow f v z
  have hfree : ∀ j ≤ k, runTilePrefixK (I.cfg s i aux) (passSet (I.cfg s i aux) st0) st0 mass0 σ₀ A_pass j ω =
      runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass j ω := fun j hj =>
    runTilePrefixK_eq_free _ st0 mass0 σ₀ A_pass ω
      (runTilePrefixK_unstopped_of_le _ st0 mass0 σ₀ A_pass ω hj hg.1)
  have hF : ∀ j < k, GapAJoin.PreFacts (I.cfg s i aux) A_pass C_pre
      (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass j ω) := fun j hj => by
    have h1 := hpre j hj ⟨runTilePrefixK_unstopped_of_le _ st0 mass0 σ₀ A_pass ω hj.le hg.1,
      fun m hm => hg.2 m (hm.trans hj.le)⟩
    rw [← hfree j hj.le]
    exact GapAJoin.preFacts_of_condKI
      ⟨h1, runTilePrefixK_active_sub_passSet (I.cfg s i aux) st0 mass0 σ₀ A_pass ω j⟩
  have hL : 3 ≤ H.L := by
    have h1 := GapAJoin.boxRad_lt I s htS
    have h2 : 1 ≤ GapAJoin.boxRad H s.val I.B :=
      le_trans (GapA.Sched.side_pos H s.val) (Nat.le_add_left _ _)
    omega
  have hKQ : (I.cfg s i aux).K_0 ⊆ (I.cfg s i aux).Q_0 :=
    (I.K0_sub_test s i aux).trans (GapA.Sched.enl_mono _ (Nat.le_add_right _ _))
  have hgood : GapAL.LNGood (I.cfg s i aux) (runTileFreeM (I.cfg s i aux) st0 mass0 σ₀ A_pass k ω) := by
    have h3 := hg.2 k le_rfl
    dsimp only at h3
    rwa [hfree k le_rfl] at h3
  obtain ⟨y, hy⟩ := (I.grid s).tile_nonempty i
  have hyQ : y ∈ (I.cfg s i aux).Q_0 := hKQ ((I.mem_K0_iff s i aux y).2
    ⟨y, by rw [I.cfg_Qtile]; exact hy, by
      have h0 : ResetGeom.torusLinfDist H.L y y = 0 := by
        simp [ResetGeom.torusLinfDist, ResetGeom.zmodDist]
      rw [h0]; exact Nat.zero_le _⟩)
  exact tile_rec_le hL (h.mono hk) hA0 hKQ (resPortOf _ y hyQ)
    (fun j hj x hx => P.hcr_pos.le.trans ((hF j hj).r x hx).1)
    (fun j hj V hV => (hblk P hP H s.val _ (I.cfg s i aux) _ hB ht (hF j hj) V hV).dU)
    (by norm_num : (0 : ℝ) ≤ 650)
    (fun w ε hε hw g v => GapAJoin.gForm_local_cfg I s htS i aux hε hw g v)
    le_rfl hgood hρ hrow f v z

end

end Anderson3D.GapALegalForm
