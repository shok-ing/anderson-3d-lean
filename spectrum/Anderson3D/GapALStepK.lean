import Anderson3D.GapALDrift
import Anderson3D.GapAPassLVar
import Anderson3D.GapAPassScalar

/-!
# Part A, channel `L` in the potential norm: one step of the run

The increment of the second record at one step under the fed law. A slot is a *reversal* (`RevAt`)
if it starts a cascade; all other slots delete one bit port and are treated here. The three facts
needed for the reversals are collected in `CascBd`. The run is the one over the passive
set `KP T`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.GapAL
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-! ### Coefficients of one slot -/

/-- Port coefficient of a coupled slot with next flip `fl`. -/
def cId (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (fl : Bool) : ℂ :=
  (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
    (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) *
      tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)

/-- Port coefficient of an auxiliary slot with sign `ξ`. -/
def cAux (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) (ξ : Bool) : ℂ :=
  (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)

/-- Schur divisor of the port `p`. -/
def slotD (T : TileConfig P H s l) (st : TileExecState P H T) (p : PortIdx T) : ℝ :=
  ∑ q ∈ Finset.univ.erase p, tilePortP T st p * tilePortP T st q *
    TrialUpdates.entryF (tilePortT T st) p q

/-- A slot at which a reversal starts a cascade. -/
def LateC (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L) : Prop :=
  (st.curSt.site x).kind = .coupled ∧ T.allAux = false ∧ T.isLate = true ∧ 1 ≤ s

/-- The slot `x` starts a cascade for the sample `ω`. -/
def RevAt (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (ω : TileOmega P H T) : Prop := LateC T st x ∧ omegaNextFlip T ω x = true

/-- The conclusion of `tile_single_slot_c_moments` at one state. -/
def SlotC (T : TileConfig P H s l) (st : TileExecState P H T) (C_pre C_ward C_c1 C_c2 C_c4 C_cmax : ℝ) :
    Prop :=
  ∀ {x : Torus3D H.L}, x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let D_xx : ℝ := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
    (‖K0 p_bit p_bit‖ ≤ 1 / 2 ∧ 1 - K0 p_bit p_bit ≠ 0 ∧
      ‖(1 - K0 p_bit p_bit)⁻¹ - 1‖ ≤ 2 * C_pre ^ 2 * T.t ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2) ∧
    (P_min ^ 2 / 2 ≤ D_xx ∧ D_xx ≠ 0 ∧
      |P0 p_bit ^ 2 / D_xx - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2) ∧
    (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
      let c_aux : Bool → ℂ := fun ξ => (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
      (∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖) ∧
      (∀ ξ : Bool, ‖c_aux ξ‖ ≤ C_cmax) ∧
      ‖((2⁻¹ : ℝ) : ℂ) * (c_aux true + c_aux false)‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
      ‖((2⁻¹ : ℝ) : ℂ) * ((c_aux true) ^ 2 + (c_aux false) ^ 2) - 1‖ ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
      |(2⁻¹ : ℝ) * (‖c_aux true‖ ^ 2 + ‖c_aux false‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
      (2⁻¹ : ℝ) * (‖c_aux true‖ ^ 4 + ‖c_aux false‖ ^ 4) ≤ C_c4) ∧
    (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
      let Δ : Bool → ℝ := fun b => (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1
      let γ : Bool → ℂ := fun b => (Δ b : ℂ) / (1 + (Δ b : ℂ) * tileDiagU T st x)
      let c_id : Bool → ℂ := fun b => γ b / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
      (∀ b : Bool, 1 / 2 ≤ ‖1 - (Δ b : ℂ) * (st.curSt.site x).rExact‖ ∧ 1 / 2 ≤ ‖1 + (Δ b : ℂ) * tileDiagU T st x‖) ∧
      ‖c_id false‖ ≤ 2 ∧ (∀ b : Bool, ‖c_id b‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) ∧
      (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar) ∧
        ∀ b : Bool, ‖c_id b‖ ≤ C_cmax * T.t ^ (Freedman.aPar - 1 / 2)) ∧
      ‖∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * c_id b‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
      ‖(∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * (c_id b) ^ 2) - 1‖ ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
      |(∑ b : Bool, Replay.flipStepWeight P.q s b * ‖c_id b‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
      ∑ b : Bool, Replay.flipStepWeight P.q s b * ‖c_id b‖ ^ 4 ≤ C_c4 * H.lam ^ 2 / T.t)

/-! ### Slots of a step -/

variable [PassFam]

/-- Rest sample of a step. -/
abbrev RestU (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T) : Type :=
  (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
    TileVal H.L T.numSlots T.U_phys (H.m - s) c.1

/-- Increment of the second record. -/
def dLN (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) : Matrix (PortIdx T) (PortIdx T) ℂ :=
  recLN T (runTilePrefix T st0 initSign A_pass (k + 1) ω) -
    recLN T (runTilePrefix T st0 initSign A_pass k ω)

lemma dLN_eq (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    dLN T st0 initSign A_pass k ω = convN T ((runTilePrefix T st0 initSign A_pass (k + 1) ω).recL -
      (runTilePrefix T st0 initSign A_pass k ω).recL) := (convN_sub T _ _).symm

section Slots

variable (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
  (A_pass : ℝ) (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
  (hns : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)

/-- The site of the slot `idx`. -/
def slotX (idx : Fin (T.numSlots - k)) : Torus3D H.L :=
  (runTilePrefix T st0 initSign A_pass k ω).remSlots[idx.val]'(by
    rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hns hk.le]; exact idx.isLt)

lemma slotX_mem (idx : Fin (T.numSlots - k)) :
    slotX T st0 initSign A_pass k hk ω hns idx ∈ (runTilePrefix T st0 initSign A_pass k ω).remSlots ∧
      slotX T st0 initSign A_pass k hk ω hns idx ∈ T.Q_tile ∧
      slotX T st0 initSign A_pass k hk ω hns idx ∈ T.Q_0 :=
  ((tile_step_increment_cases T st0 initSign A_pass k hk ω).2 hns idx true (fun c => ω c.1)).1

/-- The bit port of the slot `idx`. -/
def slotP (idx : Fin (T.numSlots - k)) : PortIdx T :=
  bitPortOf T (slotX T st0 initSign A_pass k hk ω hns idx) (slotX_mem T st0 initSign A_pass k hk ω hns idx).2.2

lemma slotP_inj : Function.Injective (slotP T st0 initSign A_pass k hk ω hns) :=
  tile_rem_bitPort_inj (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
    ((runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hns hk.le)
    fun idx => (slotX_mem T st0 initSign A_pass k hk ω hns idx).2.2

open Classical in
/-- Error of a reversal against the single slot. -/
def eN (ξ : Bool) (idx : Fin (T.numSlots - k)) (u : RestU T st0 initSign A_pass k hk ω) :
    Matrix (PortIdx T) (PortIdx T) ℂ :=
  let st := runTilePrefix T st0 initSign A_pass k ω
  let x := slotX T st0 initSign A_pass k hk ω hns idx
  let p := slotP T st0 initSign A_pass k hk ω hns idx
  let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
  if RevAt T st x ω' then
    dLN T st0 initSign A_pass k ω' - rieszN T (singleSlotLWeight T st p (cId T st x true) (slotD T st p))
  else 0

open Classical in
/-- **What is needed from the cascades** at one state of the run. -/
structure CascBd (K_V K_D K_S : ℝ) : Prop where
  var : ∀ (ξ : Bool) (b : PortIdx T → ℂ),
    ∑ idx : Fin (T.numSlots - k), ∑ u : RestU T st0 initSign A_pass k hk ω,
      (∏ c, (tileP T).margin c.1 (u c)) *
        (if RevAt T (runTilePrefix T st0 initSign A_pass k ω) (slotX T st0 initSign A_pass k hk ω hns idx)
            (stepOverride T st0 initSign A_pass k hk ω idx ξ u) then
          Traces.vecNormSq (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b)
        else 0) ≤ K_V * T.t ^ Freedman.sPar * Traces.vecNormSq b
  drift : ∀ ξ : Bool,
    ‖∑ idx : Fin (T.numSlots - k), ∑ u : RestU T st0 initSign A_pass k hk ω,
      (∏ c, (tileP T).margin c.1 (u c)) • eN T st0 initSign A_pass k hk ω hns ξ idx u‖ ≤
        K_D * T.t ^ Freedman.aStarPar
  step : ∀ (idx : Fin (T.numSlots - k)) (ξ : Bool) (u : RestU T st0 initSign A_pass k hk ω),
    RevAt T (runTilePrefix T st0 initSign A_pass k ω) (slotX T st0 initSign A_pass k hk ω hns idx)
        (stepOverride T st0 initSign A_pass k hk ω idx ξ u) →
      (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u))ᴴ =
          dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) ∧
        ‖dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
          K_S * T.t ^ Freedman.sPar

/-- Weight of the next flip. -/
abbrev fw (P : ScaleParams) (s : ℕ) (fl : Bool) : ℝ := Replay.flipStepWeight P.q s fl

omit [PassFam] in
lemma fw_sum (P : ScaleParams) (s : ℕ) : ∑ fl : Bool, fw P s fl = 1 := by
  rw [Fintype.sum_bool]; simp [fw, Replay.flipStepWeight]

omit [PassFam] in
lemma fw_nonneg (P : ScaleParams) (s : ℕ) (fl : Bool) : 0 ≤ fw P s fl :=
  Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s fl

open Classical in
/-- **Single slots**: coefficients, their moments, and the increment outside the reversals. -/
theorem slot_data {C_pre C_ward C_c1 C_c2 C_c4 C_cmax : ℝ} (hC4 : 0 < C_c4) (ht1 : T.t ≤ 1)
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hcm : SlotC T (runTilePrefix T st0 initSign A_pass k ω) C_pre C_ward C_c1 C_c2 C_c4 C_cmax)
    (idx : Fin (T.numSlots - k))
    (hact : ((runTilePrefix T st0 initSign A_pass k ω).curSt.site
      (slotX T st0 initSign A_pass k hk ω hns idx)).kind ≠ .terminal) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let x := slotX T st0 initSign A_pass k hk ω hns idx
    let p := slotP T st0 initSign A_pass k hk ω hns idx
    (|tilePortP T st p ^ 2 / slotD T st p - 1| ≤ (2 * C_ward / cPmin P) * T.t ^ Freedman.aStarPar ∧
      |tilePortP T st p ^ 2 / slotD T st p| ≤ 2) ∧
    ∃ c : Bool → Bool → ℂ,
      (LateC T st x → ∀ ξ, c ξ = cId T st x) ∧
      (∀ (ξ : Bool) (u : RestU T st0 initSign A_pass k hk ω),
        ¬ RevAt T st x (stepOverride T st0 initSign A_pass k hk ω idx ξ u) →
        dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) =
          rieszN T (singleSlotLWeight T st p
            (c ξ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x)) (slotD T st p))) ∧
      ‖((2⁻¹ : ℝ) : ℂ) * ∑ ξ : Bool, ∑ fl : Bool, (fw P s fl : ℂ) * c ξ fl‖ ≤
        C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
      |(2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl * ‖c ξ fl‖ ^ 2 - 1| ≤
        C_c2 * T.t ^ Freedman.aStarPar ∧
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ fl : Bool, fw P s fl *
        (if LateC T st x ∧ fl = true then 0 else ‖c ξ fl‖ ^ 4) ≤
          (C_c4 + 16) * T.t ^ (2 * Freedman.aPar - 1) ∧
      ∀ ξ fl, ¬ (LateC T st x ∧ fl = true) →
        ‖c ξ fl‖ ≤ max C_cmax 2 * T.t ^ (Freedman.aPar - 1 / 2) := by
  intro st x p
  have ht_pos := T.t_pos
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  obtain ⟨hx_rem, hx_tile, hx_Q0⟩ := slotX_mem T st0 initSign A_pass k hk ω hns idx
  have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩
  obtain ⟨hK, hD, haux, hcoup⟩ := hcm hx_rem hx_act hx_tile hx_Q0
  have hge2 : (1 : ℝ) ≤ T.t ^ (2 * Freedman.aPar - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
  have hge1 : (1 : ℝ) ≤ T.t ^ (Freedman.aPar - 1 / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
  have hw1 := fw_sum P s
  have hw0 := fw_nonneg P s
  have hmax0 : (0 : ℝ) ≤ max C_cmax 2 := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨⟨hD.2.2.1, hD.2.2.2⟩, ?_⟩
  by_cases hka : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · obtain ⟨ha1, ha2, ha3, _, ha5, ha6⟩ := haux hka
    have hnl : ¬ LateC T st x := fun h => by
      rcases hka with h1 | h1
      · rw [h.1] at h1; exact absurd h1 (by decide)
      · rw [h.2.1] at h1; exact absurd h1 (by decide)
    refine ⟨fun ξ _ => cAux T st x ξ, fun h => absurd h hnl, fun ξ u _ => ?_, ?_, ?_, ?_, ?_⟩
    · rw [dLN_eq, (((tile_step_increment_cases T st0 initSign A_pass k hk ω).2 hns idx ξ u).2.2.1
        hx_Q0 hact hka).2, ← convN_rieszLMat]
      refine congrArg (convN T) ?_
      refine step_single_slot_L_riesz hpre hnd hx_rem hx_act hx_Q0 hK.2.1 hD.2.1 ?_
      exact Or.inl ⟨hka, ξ, rfl, ha1 ξ, rfl, rfl, rfl, rfl, rfl⟩
    · have h : ∀ ξ : Bool, ∑ fl : Bool, (fw P s fl : ℂ) * cAux T st x ξ = cAux T st x ξ := fun ξ => by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_mul]
      simp only [h, Fintype.sum_bool (fun ξ => cAux T st x ξ)]
      exact ha3
    · have h : ∀ ξ : Bool, ∑ fl : Bool, fw P s fl * ‖cAux T st x ξ‖ ^ 2 = ‖cAux T st x ξ‖ ^ 2 :=
        fun ξ => by rw [← Finset.sum_mul, hw1, one_mul]
      simp only [h, Fintype.sum_bool (fun ξ => ‖cAux T st x ξ‖ ^ 2)]
      exact ha5
    · have h : ∀ ξ : Bool, ∑ fl : Bool, fw P s fl *
          (if LateC T st x ∧ fl = true then 0 else ‖cAux T st x ξ‖ ^ 4) = ‖cAux T st x ξ‖ ^ 4 :=
        fun ξ => by
          simp only [hnl, false_and, ite_false]
          rw [← Finset.sum_mul, hw1, one_mul]
      simp only [h, Fintype.sum_bool (fun ξ => ‖cAux T st x ξ‖ ^ 4)]
      have h2 : (2⁻¹ : ℝ) * (‖cAux T st x true‖ ^ 4 + ‖cAux T st x false‖ ^ 4) ≤ C_c4 := ha6
      have h3 := mul_le_mul_of_nonneg_left hge2 (by linarith : (0 : ℝ) ≤ C_c4 + 16)
      linarith
    · intro ξ fl _
      exact ((ha2 ξ).trans (le_max_left _ _)).trans (le_mul_of_one_le_right hmax0 hge1)
  · have hkc : (st.curSt.site x).kind = .coupled := by
      cases hk_x : (st.curSt.site x).kind with
      | terminal => exact absurd hk_x hact
      | auxiliary => exact absurd (Or.inl hk_x) hka
      | coupled => rfl
    have ha_f : T.allAux = false := Bool.eq_false_iff.mpr fun h => hka (Or.inr h)
    obtain ⟨hc1, hc2, hc3, hc4, hc5, _, hc7, hc8⟩ := hcoup ⟨hkc, ha_f⟩
    refine ⟨fun _ => cId T st x, fun _ _ => rfl, fun ξ u hnr => ?_, ?_, ?_, ?_, ?_⟩
    · have hnr' : ¬(T.isLate = true ∧ 1 ≤ s ∧
          omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true) :=
        fun h => hnr ⟨⟨hkc, ha_f, h.1, h.2.1⟩, h.2.2⟩
      rw [dLN_eq, (((tile_step_increment_cases T st0 initSign A_pass k hk ω).2 hns idx ξ u).2.2.2.1
        hx_Q0 hkc ha_f hnr').2, ← convN_rieszLMat]
      refine congrArg (convN T) ?_
      refine step_single_slot_L_riesz hpre hnd hx_rem hx_act hx_Q0 hK.2.1 hD.2.1 ?_
      exact Or.inr ⟨hkc, _, rfl, (hc1 _).1, (hc1 _).2, rfl, rfl, rfl, rfl, rfl⟩
    · have h : ((2⁻¹ : ℝ) : ℂ) * ∑ _ξ : Bool, ∑ fl : Bool, (fw P s fl : ℂ) * cId T st x fl =
          ∑ fl : Bool, (fw P s fl : ℂ) * cId T st x fl := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
      rw [h]; exact hc5
    · have h : (2⁻¹ : ℝ) * ∑ _ξ : Bool, ∑ fl : Bool, fw P s fl * ‖cId T st x fl‖ ^ 2 =
          ∑ fl : Bool, fw P s fl * ‖cId T st x fl‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
      rw [h]; exact hc7
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      by_cases hl : T.isLate = true ∧ 1 ≤ s
      · have hL : LateC T st x := ⟨hkc, ha_f, hl.1, hl.2⟩
        rw [Fintype.sum_bool]
        simp only [hL, true_and, ite_true, mul_zero, zero_add, Bool.false_eq_true, ite_false]
        have h1 : ‖cId T st x false‖ ^ 4 ≤ 16 :=
          (pow_le_pow_left₀ (norm_nonneg _) hc2 4).trans_eq (by norm_num)
        have h2 : fw P s false ≤ 1 := by
          have := hw0 true; rw [Fintype.sum_bool] at hw1; linarith
        have h3 := mul_le_mul h2 h1 (by positivity) zero_le_one
        have h4 := mul_le_mul_of_nonneg_left hge2 (by linarith : (0 : ℝ) ≤ C_c4 + 16)
        push_cast; linarith
      · have hL : ¬ LateC T st x := fun h => hl ⟨h.2.2.1, h.2.2.2⟩
        simp only [hL, false_and, ite_false]
        have h1 : ∑ fl : Bool, fw P s fl * ‖cId T st x fl‖ ^ 4 ≤ C_c4 * H.lam ^ 2 / T.t := hc8
        have h2 : C_c4 * H.lam ^ 2 / T.t ≤ C_c4 * T.t ^ (2 * Freedman.aPar - 1) := by
          rw [Real.rpow_sub ht_pos, Real.rpow_one, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hc4 hl).1 ht_pos.le) hC4.le
        have h3 : (0 : ℝ) ≤ 16 * T.t ^ (2 * Freedman.aPar - 1) := by positivity
        push_cast; linarith
    · intro ξ fl hfl
      by_cases hl : T.isLate = true ∧ 1 ≤ s
      · have hf : fl = false := Bool.eq_false_iff.mpr fun h => hfl ⟨⟨hkc, ha_f, hl.1, hl.2⟩, h⟩
        rw [hf]
        exact (hc2.trans (le_max_right _ _)).trans (le_mul_of_one_le_right hmax0 hge1)
      · exact ((hc4 hl).2 fl).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _))

end Slots

end

end Anderson3D.OrdinaryTile.GapAPass
