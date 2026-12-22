import Anderson3D.GapALegalFormLift
import Anderson3D.GapALegalFormFarSum
import Anderson3D.GapALegalRowFree

/-!
# Part A, O1/O2: the kernel record of one tile

`trial_split`: at every prefix of a committed trial, the accumulated record of the global ports is a
local part (preconversion plus the lift of `recJ`) and a part outside `Q_0` whose entries are bounded
by `farF`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open Anderson3D.GapALegal.MassState (op_mul_res)
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Caps at the first `kM` prefixes of a trial (any sample). `base` is the diagonal before the tile. -/
structure TrialCaps (c : FarConst) (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)
    (base : Torus3D H.L → ℂ) (kM : ℕ) : Prop where
  le : kM ≤ T.numSlots
  no_alarm : ∀ k ≤ kM, (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false
  slot_one : ∀ v ∈ T.slotList, v ∈ st0.activeSet → mass0 v = 1
  two : ∀ v ∈ st0.activeSet, mass0 v = 1 ∨ mass0 v = P.q
  ok : ∀ k ≤ kM, ExecOK T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
  diag : ∀ k ≤ kM, ∀ i,
    ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).diag i - base i‖ ≤ c.B_D / 2
  mid : ∀ k ≤ kM, ∀ a ∈ T.K_0, a ∈ st0.activeSet → ∀ b ∈ T.K_0, b ∈ st0.activeSet →
    ‖(runTileFreeM T st0 mass0 σ₀ A_pass k ω).fullG a b‖ ≤ c.A_out
  dec : ∀ k ≤ kM, ∀ x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
    ∀ y ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
      ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).res x y‖ ≤ c.g * Real.exp (-(c.ν * dR x y))
  coord : ∀ k ≤ kM, ∀ i ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
    ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).A i‖ ≤ c.C_A ∧
      ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).rho i‖ ≤ c.C_ρ
  A_ne : ∀ k ≤ kM, ∀ i ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
    (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).A i ≠ 0

section Trial

variable {c : FarConst} {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}
  {base : Torus3D H.L → ℂ} {kM : ℕ} {A₀ : Finset (Torus3D H.L)}

/-- What one slot does: nothing, or a deletion with record `localJIncrement`. -/
theorem trial_step_cases (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) {k : ℕ} (hk : k < kM) :
    (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) =
        ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) ∧
      (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω).recJ =
        (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recJ ∧
      (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω).recL =
        (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recL) ∨
    ∃ pre V Z, StepData (runTileFreeM T st0 mass0 σ₀ A_pass k ω) pre V Z ∧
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
  rcases shape_data hsh hS hI.1.rem_sub hI.1.rem_nd with ⟨h1, h2, h3, h4⟩ | ⟨pre, V, far, Z, h1, h2⟩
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
    refine Or.inr ⟨pre, V, Z, h2, hOp, hSp, hE, by rw [hrun, h1]; rfl, by rw [hrun, h1]; rfl, ?_⟩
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

lemma alive_mono {M M' : MassState H.L} (hact : M'.act ⊆ M.act)
    (hm : ∀ i ∈ M'.act, M'.mass i = 1 → M.mass i = 1) : portAlive A₀ M' ⊆ portAlive A₀ M := by
  intro p hp
  rw [mem_portAlive] at hp ⊢
  rcases p with p | p
  · exact ⟨hact hp.1, hm _ hp.1 hp.2⟩
  · exact hact hp

/-- The preconversion step: local part of the record of a tile, supported on the converted sites. -/
structure ConvStep (Q0 : Finset (Torus3D H.L)) (D : ℝ) (M M' : MassState H.L) : Prop where
  act : M'.act = M.act
  mass : ∀ i, M'.mass i = M.mass i
  t_eq : M'.t = M.t
  res : ∀ x y, M'.res x y = M.res x y
  gauge : ∀ i ∈ M.act, (if M.mass i = 1 then M'.A i / M.A i else 1) * M.A i = M'.A i
  off : ∀ i ∈ M.act, i ∉ Q0 → massWd M' i = (if M.mass i = 1 then M'.A i / M.A i else 1) * massWd M i
  diag : ∀ i ∈ M.act, ‖(M.t : ℂ) *
    (massWd M' i ^ 2 - ((if M.mass i = 1 then M'.A i / M.A i else 1) * massWd M i) ^ 2)‖ ≤ D

/-- Record of the preconversion. -/
theorem conv_rec {Q0 : Finset (Torus3D H.L)} {D : ℝ} {M M' : MassState H.L} (hD : 0 ≤ D)
    (h : ConvStep Q0 D M M') {w q : ℝ} (hw : w ≤ 1) (hq : q ≤ 1) :
    portAlive A₀ M' = portAlive A₀ M ∧
    ∀ R : Matrix ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ℂ,
      (∀ p p', R p p' = if p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M then
        portK A₀ w q M' p p' - portC A₀ M M' p * portK A₀ w q M p p' * portC A₀ M M' p' else 0) →
      (∀ p p', R p p' ≠ 0 → portSiteOf p ∈ Q0 ∧ portSiteOf p' ∈ Q0) ∧ Traces.OpNormLe R (2 * D) := by
  have hS : portAlive A₀ M' = portAlive A₀ M := by
    refine Finset.Subset.antisymm (alive_mono h.act.le fun i _ hi => by rwa [← h.mass i])
      (alive_mono h.act.ge fun i _ hi => by rwa [h.mass i])
  refine ⟨hS, fun R hR => ?_⟩
  set γ : Torus3D H.L → ℂ := fun i => if M.mass i = 1 then M'.A i / M.A i else 1 with hγ
  have hC : ∀ p ∈ portAlive A₀ M, portC A₀ M M' p = γ (portSiteOf p) := fun p hp => by
    unfold portC
    by_cases hm : M.mass (portSiteOf p) = 1
    · rw [ite_eq_left ⟨hS, alive_act hp, hm⟩]; simp only [hγ]; rw [ite_eq_left hm]
    · rw [ite_eq_right fun hc => hm hc.2.2]; simp only [hγ]; rw [ite_eq_right hm]
  -- the record is supported on pairs over the same site
  have hval : ∀ p p', R p p' = if p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M then
      (if portSiteOf p = portSiteOf p' then rootMu w q p * rootMu w q p' * ((M.t : ℂ) *
        (massWd M' (portSiteOf p) ^ 2 - (γ (portSiteOf p) * massWd M (portSiteOf p)) ^ 2)) else 0)
      else 0 := by
    intro p p'
    rw [hR]
    by_cases hp : p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M
    swap
    · rw [ite_eq_right hp, ite_eq_right hp]
    rw [ite_eq_left hp, ite_eq_left hp, hC p hp.1, hC p' hp.2]
    have e1 : portK A₀ w q M p p' = rootMu w q p * rootMu w q p' * massK M (portSiteOf p) (portSiteOf p') := by
      unfold portK; rw [Matrix.of_apply, ite_eq_left hp]; rfl
    have e2 : portK A₀ w q M' p p' = rootMu w q p * rootMu w q p' * massK M' (portSiteOf p) (portSiteOf p') := by
      unfold portK; rw [Matrix.of_apply, hS, ite_eq_left hp]; rfl
    rw [e1, e2]
    unfold massK
    by_cases hx : portSiteOf p = portSiteOf p'
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, h.t_eq, ← hx]; ring
    · have g1 : γ (portSiteOf p) * M.A (portSiteOf p) = M'.A (portSiteOf p) := h.gauge _ (alive_act hp.1)
      have g2 : γ (portSiteOf p') * M.A (portSiteOf p') = M'.A (portSiteOf p') :=
        h.gauge _ (alive_act hp.2)
      rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, h.t_eq, h.res, ← g1, ← g2]; ring
  constructor
  · intro p p' hne
    rw [hval] at hne
    by_cases hp : p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M
    swap
    · rw [ite_eq_right hp] at hne; exact absurd rfl hne
    rw [ite_eq_left hp] at hne
    by_cases hx : portSiteOf p = portSiteOf p'
    swap
    · rw [ite_eq_right hx] at hne; exact absurd rfl hne
    rw [← hx, and_self]
    by_contra hQ
    have := h.off _ (alive_act hp.1) hQ
    rw [ite_eq_left hx, this] at hne
    exact hne (by simp only [hγ]; ring)
  · have hent : ∀ p p', ‖R p p'‖ ≤ if portSiteOf p = portSiteOf p' then D else 0 := fun p p' => by
      rw [hval]
      by_cases hp : p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M
      swap
      · rw [ite_eq_right hp, norm_zero]; split_ifs
        · exact hD
        · exact le_rfl
      rw [ite_eq_left hp]
      by_cases hx : portSiteOf p = portSiteOf p'
      swap
      · rw [ite_eq_right hx, ite_eq_right hx, norm_zero]
      rw [ite_eq_left hx, ite_eq_left hx, norm_mul, norm_mul]
      have h1 := mul_le_mul (rootMu_le (A₀ := A₀) hw hq p) (rootMu_le hw hq p') (norm_nonneg _) zero_le_one
      rw [one_mul] at h1
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (h.diag _ (alive_act hp.1))
    have hsum : ∀ x : Torus3D H.L, ∑ p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
        (if portSiteOf p' = x then D else 0) ≤ 2 * D := fun x => by
      have h1 := sum_ports_le (V := (Finset.univ : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀})))
        (Z := Finset.univ) (fun _ _ => Finset.mem_univ _) (f := fun z => if z = x then D else 0)
        (fun z => by split_ifs; exacts [hD, le_rfl])
      rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)] at h1
      exact h1
    have h2D : 0 ≤ 2 * D := by linarith
    have h3 := ResetGeom.opNormLe_of_row_col_sum R h2D h2D
      (fun p => (Finset.sum_le_sum fun p' _ => hent p p').trans (by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun p' _ => ?_)) (hsum (portSiteOf p))
        simp only [eq_comm]))
      (fun p' => (Finset.sum_le_sum fun p _ => hent p p').trans (hsum (portSiteOf p')))
    rwa [Real.sqrt_mul_self h2D] at h3

/-- **Record of a tile at every prefix.** The trial starts after the state `Ms b`; the kernels at the
earlier prefixes are in the shifted ball of radius `c.ρ`. -/
theorem trial_split (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) {n b : ℕ} {Ms : ℕ → MassState H.L}
    (hMs : ∀ m ≤ kM, Ms (b + (m + 1)) = ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω))
    (hA0 : st0.activeSet ⊆ A₀) (hKQ : T.K_0 ⊆ T.Q_0) {D cJ : ℝ} (hD : 0 ≤ D) (hcJ : 0 ≤ cJ)
    (hconv : ConvStep T.Q_0 D (Ms b) (Ms (b + 1)))
    (hrec : ∀ k ≤ kM, Traces.OpNormLe (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recJ cJ)
    {j : ℕ} (hj : j ≤ kM + 1)
    (hball : ∀ m < j, Ball (portK A₀ P.w P.q (Ms (b + m))) c.ρ) :
    ∃ Jl Jf : Matrix ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ℂ,
      (portPhase A₀ P.w P.q n Ms).errFrom b j = Jl + Jf ∧
      (∀ p p', Jl p p' ≠ 0 → portSiteOf p ∈ T.Q_0 ∧ portSiteOf p' ∈ T.Q_0) ∧
      Traces.OpNormLe Jl (2 * D + 2 * cJ) ∧
      ∀ p p', ‖Jf p p'‖ ≤ if portSiteOf p ∈ T.Q_0 ∧ portSiteOf p' ∈ T.Q_0 then 0 else
        (kM * c.cF) * (expSum c.ν T.K_0 (portSiteOf p) * expSum c.ν T.K_0 (portSiteOf p')) := by
  have hw1 : P.w ≤ 1 := by linarith [P.hwq, P.hq0]
  have hq1 := P.hq_lt1.le
  have hee : ∀ p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
      0 ≤ expSum c.ν T.K_0 (portSiteOf p) * expSum c.ν T.K_0 (portSiteOf p') := fun p p' =>
    mul_nonneg (expSum_nonneg _ _ _) (expSum_nonneg _ _ _)
  have hNF : 0 ≤ (kM : ℝ) * c.cF := mul_nonneg (Nat.cast_nonneg _) c.cF_nn
  set Q := portPhase A₀ P.w P.q n Ms with hQ
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    refine ⟨0, 0, by simp [PhaseSeq.errFrom], fun p p' hp => absurd rfl hp, ?_, fun p p' => ?_⟩
    · have hc0 : 0 ≤ 2 * D + 2 * cJ := by linarith
      exact ⟨hc0, fun v => by
        rw [Matrix.zero_mulVec, Traces.vecNorm_zero]; exact mul_nonneg hc0 (Traces.vecNorm_nonneg v)⟩
    · rw [Matrix.zero_apply, norm_zero]; split_ifs
      · exact le_rfl
      · exact mul_nonneg hNF (hee p p')
  obtain ⟨hS, hR⟩ := conv_rec (A₀ := A₀) hD hconv hw1 hq1
  obtain ⟨hR1, hR2⟩ := hR (Q.stepRec b) fun p p' => by
    unfold PhaseSeq.stepRec
    rw [ite_eq_left (show Q.S (b + 1) = Q.S b from hS)]
    rfl
  set C := Q.stepRec b with hCdef
  -- induction over the slots
  have key : ∀ m ≤ kM, (∀ i < m + 1, Ball (portK A₀ P.w P.q (Ms (b + i))) c.ρ) →
      (∀ p p', portSiteOf p ∈ T.Q_0 → portSiteOf p' ∈ T.Q_0 → Q.errFrom b (m + 1) p p' =
        C p p' + (liftM A₀ T mass0 * (runTileFreeM T st0 mass0 σ₀ A_pass m ω).recJ *
          (liftM A₀ T mass0)ᵀ) p p') ∧
      (∀ p p', ¬ (portSiteOf p ∈ T.Q_0 ∧ portSiteOf p' ∈ T.Q_0) → ‖Q.errFrom b (m + 1) p p'‖ ≤
        m * c.cF * (expSum c.ν T.K_0 (portSiteOf p) * expSum c.ν T.K_0 (portSiteOf p'))) := by
    intro m
    induction m with
    | zero =>
      intro _ _
      have e : Q.errFrom b (0 + 1) = C := by
        simp [PhaseSeq.errFrom, hCdef]
      have hz : (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω).recJ = 0 := rfl
      rw [e, hz]
      refine ⟨fun p p' _ _ => by simp, fun p p' hp => ?_⟩
      have : C p p' = 0 := by by_contra hne; exact hp (hR1 p p' hne)
      rw [this, norm_zero]; simp
    | succ m ih =>
      intro hm hb
      obtain ⟨i1, i2⟩ := ih (by omega) fun i hi => hb i (by omega)
      have hM := hMs m (by omega)
      have hM' := hMs (m + 1) hm
      have hSm := slotInv_run (ω := ω) (σ₀ := σ₀) (A_pass := A_pass) h.slot_one h.two
        (by have := h.le; omega : m ≤ T.numSlots) (h.no_alarm m (by omega))
      have hstep : Q.errFrom b (m + 1 + 1) = Matrix.diagonal (Q.c (b + (m + 1))) * Q.errFrom b (m + 1) *
          Matrix.diagonal (Q.c (b + (m + 1))) + Q.stepRec (b + (m + 1)) := rfl
      have hbm := hb (m + 1) (by omega)
      have hcQ : Q.c (b + (m + 1)) = portC A₀ (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))) := rfl
      have hSQ : Q.S (b + (m + 1)) = portAlive A₀ (Ms (b + (m + 1))) := rfl
      have hSQ' : Q.S (b + (m + 1) + 1) = portAlive A₀ (Ms (b + (m + 1 + 1))) := rfl
      have hKQ' : Q.K (b + (m + 1)) = portK A₀ P.w P.q (Ms (b + (m + 1))) := rfl
      have hKQ'' : Q.K (b + (m + 1) + 1) = portK A₀ P.w P.q (Ms (b + (m + 1 + 1))) := rfl
      rcases trial_step_cases h (by omega : m < kM) with
        ⟨c1, c2, -⟩ | ⟨pre, V, Z, d1, d2, d3, d4, d5, -, d7⟩
      · -- idle slot
        have hMM : Ms (b + (m + 1 + 1)) = Ms (b + (m + 1)) := by rw [hM, hM', c1]
        have hc1 : Q.c (b + (m + 1)) = 1 := by
          rw [hcQ, hMM]; funext p; unfold portC
          split_ifs with hc
          · refine div_self ?_
            rw [hM] at hc ⊢
            exact h.A_ne m (by omega) _ hc.2.1
          · rfl
        have hr0 : Q.stepRec (b + (m + 1)) = 0 := by
          unfold PhaseSeq.stepRec
          rw [ite_eq_left (by rw [hSQ, hSQ', hMM]), hc1, hKQ', hKQ'', hMM]
          ext p p'; simp
        have he : Q.errFrom b (m + 1 + 1) = Q.errFrom b (m + 1) := by
          rw [hstep, hc1, hr0, PhaseSeq.diagonal_one_fun, Matrix.one_mul, Matrix.mul_one, add_zero]
        rw [he, c2]
        refine ⟨i1, fun p p' hp => (i2 p p' hp).trans ?_⟩
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ c.cF_nn) (hee p p')
        push_cast; linarith
      · -- deletion
        rw [d4] at hM'
        have hact : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω)).act =
            (runTileFreeM T st0 mass0 σ₀ A_pass m ω).curSt.activeSet := ofAcc_act _ _ _
        have hact' : (ofExec T pre).act = pre.curSt.activeSet := ofAcc_act _ _ _
        have hAm : (runTileFreeM T st0 mass0 σ₀ A_pass m ω).curSt.activeSet ⊆ A₀ := fun x hx => by
          have h5 := (tracked_runTileFreeM T st0 mass0 σ₀ A_pass m ω).act hx
          rw [init_act] at h5; exact hA0 h5
        have hsub : portAlive A₀ (ofExec T pre) ⊆
            portAlive A₀ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω)) := by
          refine alive_mono d7.act_sub fun i hi hi1 => ?_
          rw [hact'] at hi
          have hi0 := d1.act hi
          by_cases hz : i ∈ Z
          · obtain h6 | h6 := hSm.twoMass.act i (by rw [hact]; exact hi0)
            · exact h6
            · -- a site of mass `q` does not come back to mass one
              exfalso
              have hsl : i ∈ T.slotList ∨ i ∉ T.slotList := em _
              rw [exec_mass, ite_eq_left hi0] at h6
              rw [exec_mass, ite_eq_left hi] at hi1
              rcases hsl with hsl | hsl
              · rcases d3.slot i hsl hi with ⟨g1, -⟩ | ⟨-, g2⟩
                · rcases hSm.slot i hsl hi0 with ⟨g3, g4⟩ | ⟨g3, -⟩
                  · exact P.hq_lt1.ne (h6.symm.trans g4)
                  · -- the remaining slots only shrink
                    have hres := d1.mass (resPortOf T i (hKQ (d1.Z_K0 hz)))
                    have hbit := d1.mass (bitPortOf T i (hKQ (d1.Z_K0 hz)))
                    unfold tilePortMass2 at hbit
                    dsimp only at hbit
                    rw [portSite_bitPortOf, portIsBit_bitPortOf] at hbit
                    simp only [hi, hi0, g1, g3, not_true_eq_false, ↓reduceIte, ite_self] at hbit
                    exact P.hw_pos.ne' hbit
                · exact P.hq_lt1.ne (g2.symm.trans hi1)
              · have g1 := (d3.other i hsl hi).2
                have g2 := (hSm.other i hsl hi0).2
                exact P.hq_lt1.ne (h6.symm.trans (g2.trans (g1.symm.trans hi1)))
          · rw [← (d7.off i hz).2]; exact hi1
        have hne : portAlive A₀ (ofExec T pre) ≠
            portAlive A₀ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω)) := by
          obtain ⟨x, hxZ, hx1, hx2⟩ := d1.root
          have hxa := d1.Z_act hxZ
          intro hEq
          have hbit : (Sum.inl ⟨x, hAm hxa⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈
              portAlive A₀ (ofExec T pre) := by
            rw [hEq, mem_portAlive]
            exact ⟨by rw [hact]; exact hxa, by
              change (ofExec T _).mass x = 1
              rw [exec_mass, ite_eq_left hxa]; exact hx1⟩
          obtain ⟨g1, g2⟩ := mem_portAlive.1 hbit
          have g1' : x ∈ pre.curSt.activeSet := by rw [← hact']; exact g1
          have g2' : (ofExec T pre).mass x = 1 := g2
          rw [exec_mass, ite_eq_left g1', hx2 g1'] at g2'
          exact P.hq_lt1.ne g2'
        have hc1 : Q.c (b + (m + 1)) = 1 := by
          rw [hcQ, hM, hM']; funext p; unfold portC
          rw [ite_eq_right fun hc => hne hc.1]; rfl
        have hr : Q.stepRec (b + (m + 1)) = recordJ (portAlive A₀ (ofExec T pre))
            (portAlive A₀ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω)) \
              portAlive A₀ (ofExec T pre))
            (portK A₀ P.w P.q (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω)))
            (portK A₀ P.w P.q (ofExec T pre)) := by
          unfold PhaseSeq.stepRec
          rw [ite_eq_right (by rw [hSQ, hSQ', hM, hM']; exact hne), hSQ, hSQ', hKQ', hKQ'', hM, hM']
        have he : ∀ p p', Q.errFrom b (m + 1 + 1) p p' = Q.errFrom b (m + 1) p p' +
            Q.stepRec (b + (m + 1)) p p' := fun p p' => by
          rw [hstep, hc1, PhaseSeq.diagonal_one_fun, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply]
        constructor
        · intro p p' hp hp'
          rw [he, i1 p p' hp hp', hr, lift_rec d1 hKQ (h.ok m (by omega)) d2 hSm d3 hAm hsub hp hp', d5,
            Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
          ring
        · intro p p' hp
          rw [he, hr]
          rw [hM] at hbm
          have h5 := d7.recordJ_le hw1 hq1 hbm hsub p p'
          have h6 : expSum c.ν Z (portSiteOf p) * expSum c.ν Z (portSiteOf p') ≤
              expSum c.ν T.K_0 (portSiteOf p) * expSum c.ν T.K_0 (portSiteOf p') := by
            have h7 : ∀ x, expSum c.ν Z x ≤ expSum c.ν T.K_0 x := fun x =>
              Finset.sum_le_sum_of_subset_of_nonneg d1.Z_K0 fun _ _ _ => (Real.exp_pos _).le
            exact mul_le_mul (h7 _) (h7 _) (expSum_nonneg _ _ _) (expSum_nonneg _ _ _)
          refine (norm_add_le _ _).trans ((add_le_add (i2 p p' hp)
            (h5.trans (mul_le_mul_of_nonneg_left h6 c.cF_nn))).trans (le_of_eq ?_))
          push_cast; ring
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k1, k2⟩ := key m (by omega) hball
  refine ⟨C + liftM A₀ T mass0 * (runTileFreeM T st0 mass0 σ₀ A_pass m ω).recJ * (liftM A₀ T mass0)ᵀ,
    Q.errFrom b (m + 1) - (C + liftM A₀ T mass0 * (runTileFreeM T st0 mass0 σ₀ A_pass m ω).recJ *
      (liftM A₀ T mass0)ᵀ), by abel, fun p p' hne => ?_, ?_, fun p p' => ?_⟩
  · by_contra hc
    rw [Matrix.add_apply, liftM_mul_zero _ _ hc, add_zero] at hne
    exact hc (hR1 p p' hne)
  · exact Traces.opNormLe_add hR2 (liftM_opNorm _ (hrec m (by omega)))
  · rw [Matrix.sub_apply, Matrix.add_apply]
    split_ifs with hc
    · rw [k1 p p' hc.1 hc.2, sub_self, norm_zero]
    · have : C p p' = 0 := by by_contra hne; exact hc (hR1 p p' hne)
      rw [this, liftM_mul_zero _ _ hc, add_zero, sub_zero]
      refine (k2 p p' hc).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ c.cF_nn) (hee p p'))
      exact_mod_cast (by omega : m ≤ kM)

end Trial

end

end Anderson3D.GapALegalForm
