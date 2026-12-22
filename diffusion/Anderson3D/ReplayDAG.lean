import Anderson3D.StageState
import Anderson3D.Stage0Discharge
import Anderson3D.StageTransition
import Anderson3D.TraceOrliczBridge

/-!
# Anderson3D Full Product Space, Reversed-Flip Coupling, `m`-Stage Replay DAG & Bridge Contracts

Part 1 of M5 (`Anderson3D.Multiscale`):
1. **Buffered Stage-0 Setup & Full Finite Product Space**:
   Constructs buffered `ScaleParams` wired directly into `Stage0Discharge.mkStage0StartData` and
   `StageState.initStageState_legal`, builds the concrete full product space `(s₁, flips, priv)` on
   `Torus3D L`, proves exact marginal agreement with `TraceBridge.torusProductSpace L` via the
   involution `StageState.reverseSignCoupling`, and proves exact zero conditional covariance of
   flip-only masks on disjoint spatial supports.
2. **Concrete `m`-Stage `LayeredDAG`, Support Radius `≤ t_j^{-11}`, Cubic Growth & Simultaneous
   Failure Bound**:
   Constructs `stageReplayDAG` over all `m` stages (`init`, `N_c` tile colors, `prelimReset`,
   `clearingAnchor`, `secondReset`), proves ancestor distance `≤ t_j^{-11} ≤ W_j / 10`, proves
   `log T_v ≤ C_w (1 + z_j)³` via `Replay.log_treeBound_le_layer_sum` + `Replay.cubic_tree_growth_bound`,
   proves existence of deterministic representative fractions avoiding finite cuts + terminal poles,
   and proves `Pr(N_j(y)) ≤ exp(-c t_j^{-γ})` via `Replay.dag_simultaneous_failure_bound` +
   `Replay.stretched_exp_absorption`.
3. **Modular Bridge Contracts (`SweepResetExecContract`, `HeatProcessExecContract`,
   `CommitResetExecContract`, `StageReplayInputs`, `UniformStageReplayFamily`)**:
   Contracts matching `StageState` / `Stage0Discharge` / `StageTransition`.
   The final theorem uses them in the repaired form of `MasterRepairCore` and `FullAssemblyRepaired3`.

No `sorry`, no extra hypotheses, no custom axioms.
-/

namespace Anderson3D.Multiscale

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.Stage0Discharge
open Anderson3D.StageTrans
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 1: Buffered Stage-0 Setup, Torus Distance Helpers & Full Product Space
================================================================================
-/

section BufferedStage0AndProductSpace

/-- Triangle inequality for `ResetGeom.torusLinfDist` (and `TraceBridge.torusLinfDist`). -/
lemma torusLinfDist_triangle (L : ℕ) [NeZero L] (x y z : Torus3D L) :
    ResetGeom.torusLinfDist L x z ≤
      ResetGeom.torusLinfDist L x y + ResetGeom.torusLinfDist L y z := by
  unfold ResetGeom.torusLinfDist
  have h0 := ResetGeom.zmodDist_triangle (x 0) (y 0) (z 0)
  have h1 := ResetGeom.zmodDist_triangle (x 1) (y 1) (z 1)
  have h2 := ResetGeom.zmodDist_triangle (x 2) (y 2) (z 2)
  omega

/-- Symmetry of `ResetGeom.torusLinfDist`. -/
lemma torusLinfDist_comm (L : ℕ) [NeZero L] (x y : Torus3D L) :
    ResetGeom.torusLinfDist L x y = ResetGeom.torusLinfDist L y x := by
  unfold ResetGeom.torusLinfDist
  rw [ResetGeom.zmodDist_comm (x 0) (y 0), ResetGeom.zmodDist_comm (x 1) (y 1),
    ResetGeom.zmodDist_comm (x 2) (y 2)]

/-- `ResetGeom.torusLinfDist` is bounded above by `ResetGeom.torusL1Dist`. -/
lemma torusLinfDist_le_l1 (L : ℕ) [NeZero L] (x y : Torus3D L) :
    ResetGeom.torusLinfDist L x y ≤ ResetGeom.torusL1Dist L x y :=
  SweepReset.torusLinfDist_le_torusL1Dist x y

/-- `ResetGeom.torusL1Dist` is at most `3 * torusLinfDist`. -/
lemma torusL1Dist_le_three_mul_linf (L : ℕ) [NeZero L] (x y : Torus3D L) :
    ResetGeom.torusL1Dist L x y ≤ 3 * ResetGeom.torusLinfDist L x y := by
  unfold ResetGeom.torusL1Dist ResetGeom.torusLinfDist
  rw [Fin.sum_univ_three]
  omega

/-- Disjoint `ℓ∞` balls when centers are separated by more than `R₁ + R₂`. -/
lemma disjoint_torusL1Ball_of_linf_gt (L : ℕ) [NeZero L] {x y : Torus3D L} {R₁ R₂ : ℕ}
    (hsep : R₁ + R₂ < ResetGeom.torusLinfDist L x y) :
    Disjoint (Finset.univ.filter fun u : Torus3D L => ResetGeom.torusL1Dist L x u ≤ R₁)
      (Finset.univ.filter fun u : Torus3D L => ResetGeom.torusL1Dist L y u ≤ R₂) := by
  refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
  have h1 : ResetGeom.torusLinfDist L x u ≤ R₁ :=
    (torusLinfDist_le_l1 L x u).trans (Finset.mem_filter.mp hu1).2
  have h2 : ResetGeom.torusLinfDist L u y ≤ R₂ := by
    rw [torusLinfDist_comm]; exact (torusLinfDist_le_l1 L y u).trans (Finset.mem_filter.mp hu2).2
  have htri := torusLinfDist_triangle L x u y
  omega

/-- Buffered `StageState.ScaleParams` bundle for any `[a, b] ⊂ (-6, 6)`, `q ∈ (3/4, 1)`, `Nc ≥ 1`,
and `0 < σ < stage0SigmaThresh a b`, leaving strict multi-stage buffers beyond Stage-0 constants. -/
def mkMultiscaleScaleParams {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b) : ScaleParams :=
  let P0 := mkStage0ScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
  let δ := bandDelta P0.u P0.v
  { u := P0.u
    v := P0.v
    hu_gt := P0.hu_gt
    huv := P0.huv
    hv_lt := P0.hv_lt
    σ := P0.σ
    hσ0 := P0.hσ0
    hσ6 := P0.hσ6
    hu_spec := P0.hu_spec
    hv_spec := P0.hv_spec
    q := P0.q
    hq_lo := P0.hq_lo
    hq_lt1 := P0.hq_lt1
    Nc := P0.Nc
    hNc_pos := P0.hNc_pos
    d_col := P0.d_col
    hd_col_pos := P0.hd_col_pos
    hd_col_ub := P0.hd_col_ub
    c_r := stage0mR δ / 2
    C_r := 4 * stage0MR
    hcr_pos := div_pos (stage0mR_pos (bandDelta_pos P0.hu_gt P0.hv_lt)) two_pos
    hcr_le := by
      have hm1 := stage0mR_le_one δ
      unfold stage0MR; linarith
    c_κ := stage0mR δ / (8 * stage0MR ^ 2)
    C_κ := 2 * (stage0mR δ)⁻¹
    hcκ_pos := by
      have := stage0mR_pos (bandDelta_pos P0.hu_gt P0.hv_lt)
      unfold stage0MR; positivity
    hcκ_le := by
      have hm0 := stage0mR_pos (bandDelta_pos P0.hu_gt P0.hv_lt)
      have hm1 := stage0mR_le_one δ
      rw [div_le_iff₀ (by unfold stage0MR; positivity), ← div_eq_mul_inv,
        div_mul_eq_mul_div, le_div_iff₀ hm0]
      unfold stage0MR; nlinarith
    c_A := 1 / 2
    C_A := 2
    hcA_pos := by norm_num
    hcA_le := by norm_num
    c_ell := 1 / 4
    C_ell := 4
    hcell_pos := by norm_num
    hcell_le := by norm_num
    M_aux := 24
    hMaux_pos := by norm_num
    ρ_shift := 95 / 100
    hρ_lo := by norm_num
    hρ_lt1 := by norm_num
    C_sp := 2 * stage0Csp
    hCsp_ge1 := by unfold stage0Csp stage0Cdec; norm_num
    c_broad := stage0CbroadLo δ / 2
    C_broad := 2 * stage0CbroadHi δ
    hcbroad_pos := div_pos (stage0CbroadLo_pos (bandDelta_pos P0.hu_gt P0.hv_lt)) two_pos
    hcbroad_le := by
      have hle := stage0Cbroad_le (bandDelta_pos P0.hu_gt P0.hv_lt)
      have hpos := stage0CbroadLo_pos (bandDelta_pos P0.hu_gt P0.hv_lt)
      linarith
    C_sharp := 2 * stage0Csharp δ
    hCsharp_pos := mul_pos two_pos (stage0Csharp_pos (bandDelta_pos P0.hu_gt P0.hv_lt))
    C_met := 2
    hCmet_pos := by norm_num }

/-- Unconditional Stage-0 `Stage0StartData` for the buffered `mkMultiscaleScaleParams`. -/
def mkMultiscaleStartData {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b)
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt))
    (ht0_le : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) :
    Stage0StartData (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) H :=
  let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
  have hδ : 0 < bandDelta P.u P.v := bandDelta_pos P.hu_gt P.hv_lt
  mkStage0StartData P H ht0_le
    (by change stage0mR (bandDelta P.u P.v) / 2 ≤ stage0mR (bandDelta P.u P.v)
        linarith [stage0mR_pos hδ])
    (by change 2 * stage0MR ≤ 4 * stage0MR; unfold stage0MR; norm_num)
    (by change (1 / 2 : ℝ) ≤ 999 / 1000; norm_num)
    (by change (1001 / 1000 : ℝ) ≤ 2; norm_num)
    (by change stage0mR (bandDelta P.u P.v) / (8 * stage0MR ^ 2) ≤
          stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2)
        have := stage0mR_pos hδ; unfold stage0MR
        exact div_le_div_of_nonneg_left this.le (by positivity) (by norm_num))
    (by change (stage0mR (bandDelta P.u P.v))⁻¹ ≤ 2 * (stage0mR (bandDelta P.u P.v))⁻¹
        have := inv_pos.mpr (stage0mR_pos hδ); linarith)
    (by change (9 / 10 : ℝ) ≤ 95 / 100; norm_num)
    (by change stage0Csp ≤ 2 * stage0Csp; unfold stage0Csp stage0Cdec; norm_num)
    (by change stage0CbroadLo (bandDelta P.u P.v) / 2 ≤ stage0CbroadLo (bandDelta P.u P.v)
        linarith [stage0CbroadLo_pos hδ])
    (by change stage0CbroadHi (bandDelta P.u P.v) ≤ 2 * stage0CbroadHi (bandDelta P.u P.v)
        have := (stage0CbroadLo_pos hδ).le.trans (stage0Cbroad_le hδ); linarith)
    (by change stage0Csharp (bandDelta P.u P.v) ≤ 2 * stage0Csharp (bandDelta P.u P.v)
        linarith [stage0Csharp_pos hδ])

/-- Exact polynomial Stage-0 cut count bound `|initCuts| ≤ t₀^{-5005}` for `mkMultiscaleStartData`. -/
theorem mkMultiscaleStartData_initCuts_card_le {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b)
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt))
    (ht0_le : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) :
    (((mkMultiscaleStartData ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt H ht0_le).initCuts.card : ℝ)) ≤
      (H.clock 0) ^ (-5005 : ℝ) := by
  let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
  have hδ : 0 < bandDelta P.u P.v := bandDelta_pos P.hu_gt P.hv_lt
  exact mkStage0StartData_initCuts_card_le P H ht0_le
    (by change stage0mR (bandDelta P.u P.v) / 2 ≤ stage0mR (bandDelta P.u P.v)
        linarith [stage0mR_pos hδ])
    (by change 2 * stage0MR ≤ 4 * stage0MR; unfold stage0MR; norm_num)
    (by change (1 / 2 : ℝ) ≤ 999 / 1000; norm_num)
    (by change (1001 / 1000 : ℝ) ≤ 2; norm_num)
    (by change stage0mR (bandDelta P.u P.v) / (8 * stage0MR ^ 2) ≤
          stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2)
        have := stage0mR_pos hδ; unfold stage0MR
        exact div_le_div_of_nonneg_left this.le (by positivity) (by norm_num))
    (by change (stage0mR (bandDelta P.u P.v))⁻¹ ≤ 2 * (stage0mR (bandDelta P.u P.v))⁻¹
        have := inv_pos.mpr (stage0mR_pos hδ); linarith)
    (by change (9 / 10 : ℝ) ≤ 95 / 100; norm_num)
    (by change stage0Csp ≤ 2 * stage0Csp; unfold stage0Csp stage0Cdec; norm_num)
    (by change stage0CbroadLo (bandDelta P.u P.v) / 2 ≤ stage0CbroadLo (bandDelta P.u P.v)
        linarith [stage0CbroadLo_pos hδ])
    (by change stage0CbroadHi (bandDelta P.u P.v) ≤ 2 * stage0CbroadHi (bandDelta P.u P.v)
        have := (stage0CbroadLo_pos hδ).le.trans (stage0Cbroad_le hδ); linarith)
    (by change stage0Csharp (bandDelta P.u P.v) ≤ 2 * stage0Csharp (bandDelta P.u P.v)
        linarith [stage0Csharp_pos hδ])

/-! ### 1B. Concrete Full Finite Product Space `(s₁, flips, priv)` & Reversed-Flip Coupling -/

/-- Coordinate index type for the full `m`-stage finite product space on `Torus3D L`:
1. `.inl x`: initial stage-1 fair sign at `x : Torus3D L`;
2. `.inr (.inl (x, i))`: binary flip indicator between stages `i + 1` and `i + 2` at `x`;
3. `.inr (.inr c)`: private local seed coordinate `c : PrivCoord` (permutations & aux signs). -/
abbrev FullCoord (L m : ℕ) (PrivCoord : Type) : Type :=
  (Torus3D L) ⊕ ((Torus3D L × Fin (m - 1)) ⊕ PrivCoord)

/-- Value fiber over `FullCoord L m PrivCoord`. -/
def FullVal (L m : ℕ) (PrivCoord : Type) (PrivVal : PrivCoord → Type) :
    FullCoord L m PrivCoord → Type
  | .inl _ => Bool
  | .inr (.inl _) => Bool
  | .inr (.inr c) => PrivVal c

instance instFintypeFullVal (L m : ℕ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
    [∀ c, Fintype (PrivVal c)] : ∀ i : FullCoord L m PrivCoord, Fintype (FullVal L m PrivCoord PrivVal i)
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr (.inl _) => inferInstanceAs (Fintype Bool)
  | .inr (.inr c) => inferInstanceAs (Fintype (PrivVal c))

instance instDecidableEqFullVal (L m : ℕ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
    [∀ c, DecidableEq (PrivVal c)] :
    ∀ i : FullCoord L m PrivCoord, DecidableEq (FullVal L m PrivCoord PrivVal i)
  | .inl _ => inferInstanceAs (DecidableEq Bool)
  | .inr (.inl _) => inferInstanceAs (DecidableEq Bool)
  | .inr (.inr c) => inferInstanceAs (DecidableEq (PrivVal c))

/-- Sample space of the full `m`-stage product measure. -/
abbrev FullOmega (L m : ℕ) (PrivCoord : Type) (PrivVal : PrivCoord → Type) : Type :=
  (i : FullCoord L m PrivCoord) → FullVal L m PrivCoord PrivVal i

/-- Auxiliary seed space `(flips, priv)` conditioned on the true horizon configuration `η`. -/
abbrev AuxSpace (L m : ℕ) (PrivCoord : Type) (PrivVal : PrivCoord → Type) : Type :=
  ((Torus3D L × Fin (m - 1)) → Bool) × ((c : PrivCoord) → PrivVal c)

/-- Concrete full `m`-stage finite product space `(s₁, flips, priv)` on `Torus3D L`. -/
def fullProductSpace (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) :
    Replay.FiniteProductSpace (FullCoord L m PrivCoord) (FullVal L m PrivCoord PrivVal) where
  margin
    | .inl _, _ => (1 / 2 : ℝ)
    | .inr (.inl idx), b => Replay.flipStepWeight q (idx.2.val + 1) b
    | .inr (.inr c), v => P_priv.margin c v
  margin_nonneg
    | .inl _, _ => by norm_num
    | .inr (.inl idx), b => Replay.flipStepWeight_nonneg hq0 hq1 (idx.2.val + 1) b
    | .inr (.inr c), v => P_priv.margin_nonneg c v
  margin_sum_one
    | .inl _ => by change ∑ _ : Bool, (1 / 2 : ℝ) = 1; norm_num
    | .inr (.inl idx) => Replay.flipStepWeight_sum q (idx.2.val + 1)
    | .inr (.inr c) => P_priv.margin_sum_one c

/-- Product probability weight on `AuxSpace L m PrivCoord PrivVal` (independent of `η`). -/
def auxWeight (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (a : AuxSpace L m PrivCoord PrivVal) : ℝ :=
  (StageState.flipProductSpace L q hq0 hq1 m).prob a.1 * P_priv.prob a.2

lemma auxWeight_nonneg (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (a : AuxSpace L m PrivCoord PrivVal) :
    0 ≤ auxWeight L q hq0 hq1 m P_priv a :=
  mul_nonneg ((StageState.flipProductSpace L q hq0 hq1 m).prob_nonneg a.1) (P_priv.prob_nonneg a.2)

lemma sum_auxWeight_eq_one (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) :
    ∑ a : AuxSpace L m PrivCoord PrivVal, auxWeight L q hq0 hq1 m P_priv a = 1 := by
  unfold auxWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, P_priv.sum_prob_eq_one, mul_one]
  exact (StageState.flipProductSpace L q hq0 hq1 m).sum_prob_eq_one

/-- True horizon sign configuration `η` recovered from a forward sample `ω : FullOmega`. -/
def fullOmegaTrueSign {L m : ℕ} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    (ω : FullOmega L m PrivCoord PrivVal) : Torus3D L → Bool :=
  fun x => StageState.reverseSignAt (ω (.inl x)) (fun i => ω (.inr (.inl (x, i)))) 1

/-- Extract the flip array from a forward sample `ω : FullOmega`. -/
def fullOmegaFlips {L m : ℕ} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    (ω : FullOmega L m PrivCoord PrivVal) : (Torus3D L × Fin (m - 1)) → Bool :=
  fun idx => ω (.inr (.inl idx))

/-- Extract the private seed array from a forward sample `ω : FullOmega`. -/
def fullOmegaPriv {L m : ℕ} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    (ω : FullOmega L m PrivCoord PrivVal) : (c : PrivCoord) → PrivVal c :=
  fun c => ω (.inr (.inr c))

/-- Exact involution equivalence coupling `(η, (flips, priv)) ↔ ω : FullOmega` via
`StageState.reverseSignCoupling`. -/
def fullReverseCouplingEquiv (L m : ℕ) (PrivCoord : Type) (PrivVal : PrivCoord → Type) :
    ((Torus3D L → Bool) × AuxSpace L m PrivCoord PrivVal) ≃ FullOmega L m PrivCoord PrivVal where
  toFun p
    | .inl x => StageState.reverseSignAt (p.1 x) (fun i => p.2.1 (x, i)) 1
    | .inr (.inl idx) => p.2.1 idx
    | .inr (.inr c) => p.2.2 c
  invFun ω := (fullOmegaTrueSign ω, (fullOmegaFlips ω, fullOmegaPriv ω))
  left_inv p := by
    refine Prod.ext (funext fun x => ?_) rfl
    simp only [fullOmegaTrueSign, StageState.reverseSignAt, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  right_inv ω := by
    funext i
    cases i with
    | inl x =>
      let b : Bool := ω (.inl x)
      let c : Bool := StageState.flipSuffixXor (fun i => ω (.inr (.inl (x, i)))) 1
      change xor (xor b c) c = b
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    | inr j =>
      cases j with
      | inl idx => rfl
      | inr c => rfl

lemma fullOmegaTrueSign_coupling (L m : ℕ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
    (η : Torus3D L → Bool) (a : AuxSpace L m PrivCoord PrivVal) :
    fullOmegaTrueSign (fullReverseCouplingEquiv L m PrivCoord PrivVal (η, a)) = η :=
  congrArg Prod.fst ((fullReverseCouplingEquiv L m PrivCoord PrivVal).left_inv (η, a))

lemma fullOmegaFlips_coupling (L m : ℕ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
    (η : Torus3D L → Bool) (a : AuxSpace L m PrivCoord PrivVal) :
    fullOmegaFlips (fullReverseCouplingEquiv L m PrivCoord PrivVal (η, a)) = a.1 := rfl

/-- Exact product-weight factorization of `fullProductSpace.prob`. -/
theorem fullProductSpace_prob_eq_prod (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (ω : FullOmega L m PrivCoord PrivVal) :
    (fullProductSpace L q hq0 hq1 m PrivCoord PrivVal P_priv).prob ω =
      (TraceBridge.torusProductSpace L).prob (fun x => ω (.inl x)) *
        auxWeight L q hq0 hq1 m P_priv (fullOmegaFlips ω, fullOmegaPriv ω) := by
  unfold Replay.FiniteProductSpace.prob auxWeight
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  rfl

/-- **Exact Coupling Measure Preservation**:
under `fullReverseCouplingEquiv`, `(torusProductSpace L) ⊗ auxWeight` matches `fullProductSpace`
pointwise with exact equality (powered by `StageState.reverseSignCoupling_preserves_prob`). -/
theorem fullReverseCoupling_preserves_prob (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (η : Torus3D L → Bool) (a : AuxSpace L m PrivCoord PrivVal) :
    (TraceBridge.torusProductSpace L).prob η * auxWeight L q hq0 hq1 m P_priv a =
      (fullProductSpace L q hq0 hq1 m PrivCoord PrivVal P_priv).prob
        (fullReverseCouplingEquiv L m PrivCoord PrivVal (η, a)) := by
  rw [fullProductSpace_prob_eq_prod]
  have hrev := StageState.reverseSignCoupling_preserves_prob L q hq0 hq1 m η a.1
  dsimp only [StageState.reverseSignCoupling, Equiv.coe_fn_mk] at hrev
  unfold auxWeight
  calc (TraceBridge.torusProductSpace L).prob η *
        ((StageState.flipProductSpace L q hq0 hq1 m).prob a.1 * P_priv.prob a.2)
      = ((TraceBridge.torusProductSpace L).prob η *
          (StageState.flipProductSpace L q hq0 hq1 m).prob a.1) * P_priv.prob a.2 := by ring
    _ = ((TraceBridge.torusProductSpace L).prob
          (fun x => StageState.reverseSignAt (η x) (fun i => a.1 (x, i)) 1) *
          (StageState.flipProductSpace L q hq0 hq1 m).prob a.1) * P_priv.prob a.2 := by rw [← hrev]
    _ = _ := by
      change ((TraceBridge.torusProductSpace L).prob
          (fun x => StageState.reverseSignAt (η x) (fun i => a.1 (x, i)) 1) *
          (StageState.flipProductSpace L q hq0 hq1 m).prob a.1) * P_priv.prob a.2 =
        (TraceBridge.torusProductSpace L).prob
          (fun x => StageState.reverseSignAt (η x) (fun i => a.1 (x, i)) 1) *
          ((StageState.flipProductSpace L q hq0 hq1 m).prob a.1 * P_priv.prob a.2)
      ring

/-- Exact unconditional expectation identity transferring `fullProductSpace.eventProb E` directly
to the `(η, a)` double sum required by `TraceBridge.ae_pure_ac_and_full_spectrum_of_torus_omission_masks`. -/
theorem expected_aux_eq_fullEventProb (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (E : Finset (FullOmega L m PrivCoord PrivVal)) :
    ∑ η : Torus3D L → Bool, (TraceBridge.torusProductSpace L).prob η *
        (∑ a : AuxSpace L m PrivCoord PrivVal, auxWeight L q hq0 hq1 m P_priv a *
          (if fullReverseCouplingEquiv L m PrivCoord PrivVal (η, a) ∈ E then (1 : ℝ) else 0)) =
      (fullProductSpace L q hq0 hq1 m PrivCoord PrivVal P_priv).eventProb E := by
  let P_f := fullProductSpace L q hq0 hq1 m PrivCoord PrivVal P_priv
  have h1 : ∀ η : Torus3D L → Bool,
      (TraceBridge.torusProductSpace L).prob η *
          (∑ a : AuxSpace L m PrivCoord PrivVal, auxWeight L q hq0 hq1 m P_priv a *
            (if fullReverseCouplingEquiv L m PrivCoord PrivVal (η, a) ∈ E then (1 : ℝ) else 0)) =
        ∑ a : AuxSpace L m PrivCoord PrivVal,
          (if fullReverseCouplingEquiv L m PrivCoord PrivVal (η, a) ∈ E
            then P_f.prob (fullReverseCouplingEquiv L m PrivCoord PrivVal (η, a)) else 0) := fun η => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, fullReverseCoupling_preserves_prob L q hq0 hq1 m P_priv η a]
    split_ifs <;> ring
  simp_rw [h1]
  rw [← Fintype.sum_prod_type']
  rw [Equiv.sum_comp (fullReverseCouplingEquiv L m PrivCoord PrivVal)
    (fun ω => if ω ∈ E then P_f.prob ω else 0)]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun ω => ω ∈ E) = E := by ext ω; simp
  rw [hf]; rfl

/-- Exact marginal probability of any flip-only event under `auxWeight` (independent of `η`!). -/
theorem aux_flipOnly_marginal (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (E_f : Finset ((Torus3D L × Fin (m - 1)) → Bool)) :
    ∑ a : AuxSpace L m PrivCoord PrivVal,
        auxWeight L q hq0 hq1 m P_priv a * (if a.1 ∈ E_f then (1 : ℝ) else 0) =
      (StageState.flipProductSpace L q hq0 hq1 m).eventProb E_f := by
  unfold auxWeight
  rw [Fintype.sum_prod_type]
  have hinner : ∀ f : (Torus3D L × Fin (m - 1)) → Bool,
      ∑ p : (c : PrivCoord) → PrivVal c,
          (StageState.flipProductSpace L q hq0 hq1 m).prob f * P_priv.prob p *
            (if f ∈ E_f then (1 : ℝ) else 0) =
        if f ∈ E_f then (StageState.flipProductSpace L q hq0 hq1 m).prob f else 0 := fun f => by
    have hpull : ∀ p : (c : PrivCoord) → PrivVal c,
        (StageState.flipProductSpace L q hq0 hq1 m).prob f * P_priv.prob p *
            (if f ∈ E_f then (1 : ℝ) else 0) =
          ((StageState.flipProductSpace L q hq0 hq1 m).prob f *
            (if f ∈ E_f then (1 : ℝ) else 0)) * P_priv.prob p := fun p => by ring
    simp_rw [hpull, ← Finset.mul_sum, P_priv.sum_prob_eq_one, mul_one]
    split_ifs <;> ring
  simp_rw [hinner, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun f => f ∈ E_f) = E_f := by ext f; simp
  rw [hf]; rfl

/-- Exact zero conditional covariance of two flip-only events with disjoint spatial supports
under `auxWeight`, directly calling `StageState.flipProductSpace_cov_zero_of_disjoint_sites`. -/
theorem aux_flipOnly_cov_zero (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    {S₁ S₂ : Finset (Torus3D L)} (hdisj : Disjoint S₁ S₂)
    (E₁ E₂ : Finset ((Torus3D L × Fin (m - 1)) → Bool))
    (h1 : ResetGeom.dependsOnlyOn (S₁ ×ˢ (Finset.univ : Finset (Fin (m - 1)))) E₁)
    (h2 : ResetGeom.dependsOnlyOn (S₂ ×ˢ (Finset.univ : Finset (Fin (m - 1)))) E₂) :
    let μ₁ := ∑ a : AuxSpace L m PrivCoord PrivVal,
      auxWeight L q hq0 hq1 m P_priv a * (if a.1 ∈ E₁ then (1 : ℝ) else 0)
    let μ₂ := ∑ a : AuxSpace L m PrivCoord PrivVal,
      auxWeight L q hq0 hq1 m P_priv a * (if a.1 ∈ E₂ then (1 : ℝ) else 0)
    ∑ a : AuxSpace L m PrivCoord PrivVal,
        auxWeight L q hq0 hq1 m P_priv a *
          ((if a.1 ∈ E₁ then (1 : ℝ) else 0) - μ₁) *
          ((if a.1 ∈ E₂ then (1 : ℝ) else 0) - μ₂) = 0 := by
  intro μ₁ μ₂
  have hμ1 : μ₁ = (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₁ :=
    aux_flipOnly_marginal L q hq0 hq1 m P_priv E₁
  have hμ2 : μ₂ = (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₂ :=
    aux_flipOnly_marginal L q hq0 hq1 m P_priv E₂
  rw [hμ1, hμ2]
  unfold auxWeight
  rw [Fintype.sum_prod_type]
  have hpull : ∀ f : (Torus3D L × Fin (m - 1)) → Bool,
      ∑ p : (c : PrivCoord) → PrivVal c,
          (StageState.flipProductSpace L q hq0 hq1 m).prob f * P_priv.prob p *
            ((if f ∈ E₁ then (1 : ℝ) else 0) - (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₁) *
            ((if f ∈ E₂ then (1 : ℝ) else 0) - (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₂) =
        (StageState.flipProductSpace L q hq0 hq1 m).prob f *
          ((if f ∈ E₁ then (1 : ℝ) else 0) - (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₁) *
          ((if f ∈ E₂ then (1 : ℝ) else 0) - (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₂) := fun f => by
    have hre : ∀ p : (c : PrivCoord) → PrivVal c,
        (StageState.flipProductSpace L q hq0 hq1 m).prob f * P_priv.prob p *
            ((if f ∈ E₁ then (1 : ℝ) else 0) - (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₁) *
            ((if f ∈ E₂ then (1 : ℝ) else 0) - (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₂) =
          ((StageState.flipProductSpace L q hq0 hq1 m).prob f *
            ((if f ∈ E₁ then (1 : ℝ) else 0) - (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₁) *
            ((if f ∈ E₂ then (1 : ℝ) else 0) - (StageState.flipProductSpace L q hq0 hq1 m).eventProb E₂)) *
            P_priv.prob p := fun p => by ring
    simp_rw [hre, ← Finset.mul_sum, P_priv.sum_prob_eq_one, mul_one]
  simp_rw [hpull]
  exact StageState.flipProductSpace_cov_zero_of_disjoint_sites L q hq0 hq1 m hdisj E₁ E₂ h1 h2

/-- Lift a flip-only event on `(Torus3D L × Fin (m - 1)) → Bool` into `FullOmega`. -/
def liftFlipEvent {L m : ℕ} [NeZero L] {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (E_f : Finset ((Torus3D L × Fin (m - 1)) → Bool)) :
    Finset (FullOmega L m PrivCoord PrivVal) :=
  Finset.univ.filter fun ω => fullOmegaFlips ω ∈ E_f

/-- Lifting a flip-only event into `FullOmega` preserves `eventProb` identically. -/
theorem fullProductSpace_liftFlip_eventProb (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (E_f : Finset ((Torus3D L × Fin (m - 1)) → Bool)) :
    (fullProductSpace L q hq0 hq1 m PrivCoord PrivVal P_priv).eventProb (liftFlipEvent E_f) =
      (StageState.flipProductSpace L q hq0 hq1 m).eventProb E_f := by
  rw [← expected_aux_eq_fullEventProb L q hq0 hq1 m P_priv (liftFlipEvent E_f)]
  have hterm : ∀ η : Torus3D L → Bool,
      ∑ a : AuxSpace L m PrivCoord PrivVal, auxWeight L q hq0 hq1 m P_priv a *
          (if fullReverseCouplingEquiv L m PrivCoord PrivVal (η, a) ∈ liftFlipEvent E_f then (1 : ℝ) else 0) =
        (StageState.flipProductSpace L q hq0 hq1 m).eventProb E_f := fun η => by
    have hmem : ∀ a : AuxSpace L m PrivCoord PrivVal,
        (fullReverseCouplingEquiv L m PrivCoord PrivVal (η, a) ∈ liftFlipEvent E_f) ↔ a.1 ∈ E_f := fun a => by
      simp [liftFlipEvent, fullOmegaFlips_coupling]
    simp_rw [hmem]
    exact aux_flipOnly_marginal L q hq0 hq1 m P_priv E_f
  simp_rw [hterm, ← Finset.sum_mul, (TraceBridge.torusProductSpace L).sum_prob_eq_one, one_mul]

/-- Lifting a flip-only event supported on `S × Fin (m - 1)` gives a `FullOmega` event supported
on `.inr (.inl (x, i))` for `x ∈ S`. -/
lemma liftFlipEvent_dependsOnlyOn {L m : ℕ} [NeZero L] {PrivCoord : Type} [Fintype PrivCoord]
    [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    [∀ c, DecidableEq (PrivVal c)] {S : Finset (Torus3D L)}
    {E_f : Finset ((Torus3D L × Fin (m - 1)) → Bool)}
    (hdep : ResetGeom.dependsOnlyOn (S ×ˢ (Finset.univ : Finset (Fin (m - 1)))) E_f) :
    ResetGeom.dependsOnlyOn
      ((S ×ˢ (Finset.univ : Finset (Fin (m - 1)))).image
        (fun idx => (Sum.inr (Sum.inl idx) : FullCoord L m PrivCoord)))
      (liftFlipEvent (PrivVal := PrivVal) E_f) := by
  intro ω₁ ω₂ hagree
  simp only [liftFlipEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hdep (fullOmegaFlips ω₁) (fullOmegaFlips ω₂) fun idx hidx =>
    hagree (.inr (.inl idx)) (Finset.mem_image_of_mem _ hidx)

/-- Exact fair-sign XOR independence corollary on `AuxSpace` via `TraceBridge.fair_bool_xor_independent`. -/
theorem fair_sign_xor_invariance_aux (L : ℕ) [NeZero L] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (F : (Torus3D L → Bool) → AuxSpace L m PrivCoord PrivVal → ℝ) :
    ∑ η : Torus3D L → Bool, ∑ a : AuxSpace L m PrivCoord PrivVal,
        (TraceBridge.torusProductSpace L).prob η * auxWeight L q hq0 hq1 m P_priv a *
          F (fun x => StageState.reverseSignAt (η x) (fun i => a.1 (x, i)) 1) a =
      ∑ η : Torus3D L → Bool, ∑ a : AuxSpace L m PrivCoord PrivVal,
        (TraceBridge.torusProductSpace L).prob η * auxWeight L q hq0 hq1 m P_priv a * F η a :=
  TraceBridge.fair_bool_xor_independent L (auxWeight L q hq0 hq1 m P_priv)
    (fun a x => StageState.flipSuffixXor (fun i => a.1 (x, i)) 1) F

end BufferedStage0AndProductSpace

/-!
================================================================================
## Section 2: Concrete `m`-Stage `LayeredDAG`, Support Radius `≤ t_j^{-11}`,
Cubic Growth `log T_v ≤ C_w (1 + z_j)³`, Representative Fractions &
Simultaneous Numerical Failure Bound
================================================================================
-/

section ConcreteReplayDAG

/-- Concrete vertex type of the `m`-stage replay dependency DAG on `Torus3D L`:
one initialization layer, followed for each stage `s < m` by `N_c` tile-color layers, one
preliminary reset layer, one clearing-anchor layer, and one second-reset layer. -/
inductive ReplayNode (L Nc m : ℕ) where
  | init (x : Torus3D L)
  | tileColor (s : Fin m) (l : Fin Nc) (x : Torus3D L)
  | prelimReset (s : Fin m) (x : Torus3D L)
  | clearingAnchor (s : Fin m) (x : Torus3D L)
  | secondReset (s : Fin m) (x : Torus3D L)
  deriving DecidableEq

/-- Finite-sum encoding of `ReplayNode L Nc m` supplying a clean `Fintype` instance. -/
def replayNodeEquiv (L Nc m : ℕ) :
    ReplayNode L Nc m ≃
      (Torus3D L) ⊕ ((Fin m × Fin Nc × Torus3D L) ⊕
        ((Fin m × Torus3D L) ⊕ ((Fin m × Torus3D L) ⊕ (Fin m × Torus3D L)))) where
  toFun
    | .init x => .inl x
    | .tileColor s l x => .inr (.inl (s, l, x))
    | .prelimReset s x => .inr (.inr (.inl (s, x)))
    | .clearingAnchor s x => .inr (.inr (.inr (.inl (s, x))))
    | .secondReset s x => .inr (.inr (.inr (.inr (s, x))))
  invFun
    | .inl x => .init x
    | .inr (.inl (s, l, x)) => .tileColor s l x
    | .inr (.inr (.inl (s, x))) => .prelimReset s x
    | .inr (.inr (.inr (.inl (s, x)))) => .clearingAnchor s x
    | .inr (.inr (.inr (.inr (s, x)))) => .secondReset s x
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with x | ⟨⟨s, l, x⟩ | ⟨⟨s, x⟩ | ⟨⟨s, x⟩ | ⟨s, x⟩⟩⟩⟩ <;> rfl

instance instFintypeReplayNode (L Nc m : ℕ) [NeZero L] : Fintype (ReplayNode L Nc m) :=
  Fintype.ofEquiv _ (replayNodeEquiv L Nc m).symm

namespace ReplayNode

/-- Strict topological layer rank of a node in `ReplayNode L Nc m`. -/
def layer {L Nc m : ℕ} : ReplayNode L Nc m → ℕ
  | .init _ => 0
  | .tileColor s l _ => 1 + s.val * (Nc + 3) + l.val
  | .prelimReset s _ => 1 + s.val * (Nc + 3) + Nc
  | .clearingAnchor s _ => 1 + s.val * (Nc + 3) + Nc + 1
  | .secondReset s _ => 1 + s.val * (Nc + 3) + Nc + 2

/-- Torus spatial site associated to a replay node. -/
def site {L Nc m : ℕ} : ReplayNode L Nc m → Torus3D L
  | .init x => x
  | .tileColor _ _ x => x
  | .prelimReset _ x => x
  | .clearingAnchor _ x => x
  | .secondReset _ x => x

/-- Stage index (`0` at init, `s + 1` throughout stage `s`). -/
def stageIdx {L Nc m : ℕ} : ReplayNode L Nc m → ℕ
  | .init _ => 0
  | .tileColor s _ _ => s.val + 1
  | .prelimReset s _ => s.val + 1
  | .clearingAnchor s _ => s.val + 1
  | .secondReset s _ => s.val + 1

/-- Whether a node is a clearing-anchor heat layer (the unique `O((1+z)²)` log-cost layer per stage). -/
def isClearingLayer {L Nc m : ℕ} : ReplayNode L Nc m → Bool
  | .clearingAnchor _ _ => true
  | _ => false

lemma stageIdx_le_m {L Nc m : ℕ} (v : ReplayNode L Nc m) : v.stageIdx ≤ m := by
  cases v with
  | init _ => exact Nat.zero_le m
  | tileColor s _ _ => exact s.isLt
  | prelimReset s _ => exact s.isLt
  | clearingAnchor s _ => exact s.isLt
  | secondReset s _ => exact s.isLt

lemma layer_le_stage {L Nc m : ℕ} (v : ReplayNode L Nc m) :
    v.layer ≤ v.stageIdx * (Nc + 3) := by
  cases v with
  | init _ => simp [layer, stageIdx]
  | tileColor s l _ =>
    simp only [layer, stageIdx]
    have hl : l.val < Nc := l.isLt
    have hmul : (s.val + 1) * (Nc + 3) = s.val * (Nc + 3) + Nc + 3 := by ring
    omega
  | prelimReset s _ =>
    simp only [layer, stageIdx]
    have hmul : (s.val + 1) * (Nc + 3) = s.val * (Nc + 3) + Nc + 3 := by ring
    omega
  | clearingAnchor s _ =>
    simp only [layer, stageIdx]
    have hmul : (s.val + 1) * (Nc + 3) = s.val * (Nc + 3) + Nc + 3 := by ring
    omega
  | secondReset s _ =>
    simp only [layer, stageIdx]
    have hmul : (s.val + 1) * (Nc + 3) = s.val * (Nc + 3) + Nc + 3 := by ring
    omega

/-- Nodes at the same layer are uniquely identified by their torus site. -/
lemma eq_of_layer_eq_site_eq {L Nc m : ℕ} {u v : ReplayNode L Nc m}
    (hlay : u.layer = v.layer) (hsite : u.site = v.site) : u = v := by
  have hdiv : ∀ (a b r₁ r₂ : ℕ), r₁ < Nc + 3 → r₂ < Nc + 3 →
      a * (Nc + 3) + r₁ = b * (Nc + 3) + r₂ → a = b ∧ r₁ = r₂ := fun a b r₁ r₂ hr₁ hr₂ heq => by
    have h1 : (a * (Nc + 3) + r₁) / (Nc + 3) = a := by
      rw [mul_comm a (Nc + 3), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr₁, add_zero]
    have h2 : (b * (Nc + 3) + r₂) / (Nc + 3) = b := by
      rw [mul_comm b (Nc + 3), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr₂, add_zero]
    have ha : a = b := by rw [← h1, heq, h2]
    exact ⟨ha, by subst ha; omega⟩
  cases u <;> cases v <;> simp only [layer, site] at hlay hsite
  all_goals try omega
  all_goals try subst hsite
  · rfl
  · rename_i s₁ l₁ x s₂ l₂
    have h := hdiv s₁.val s₂.val l₁.val l₂.val (by have := l₁.isLt; omega) (by have := l₂.isLt; omega) (by omega)
    rw [Fin.ext h.1, Fin.ext h.2]
  · rename_i s₁ l₁ x s₂
    have h := hdiv s₁.val s₂.val l₁.val Nc (by have := l₁.isLt; omega) (by omega) (by omega)
    have := l₁.isLt; omega
  · rename_i s₁ l₁ x s₂
    have h := hdiv s₁.val s₂.val l₁.val (Nc + 1) (by have := l₁.isLt; omega) (by omega) (by omega)
    have := l₁.isLt; omega
  · rename_i s₁ l₁ x s₂
    have h := hdiv s₁.val s₂.val l₁.val (Nc + 2) (by have := l₁.isLt; omega) (by omega) (by omega)
    have := l₁.isLt; omega
  · rename_i s₁ x s₂ l₂
    have h := hdiv s₁.val s₂.val Nc l₂.val (by omega) (by have := l₂.isLt; omega) (by omega)
    have := l₂.isLt; omega
  · rename_i s₁ x s₂
    have h := hdiv s₁.val s₂.val Nc Nc (by omega) (by omega) (by omega)
    rw [Fin.ext h.1]
  · rename_i s₁ x s₂
    have h := hdiv s₁.val s₂.val Nc (Nc + 1) (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ x s₂
    have h := hdiv s₁.val s₂.val Nc (Nc + 2) (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ x s₂ l₂
    have h := hdiv s₁.val s₂.val (Nc + 1) l₂.val (by omega) (by have := l₂.isLt; omega) (by omega)
    have := l₂.isLt; omega
  · rename_i s₁ x s₂
    have h := hdiv s₁.val s₂.val (Nc + 1) Nc (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ x s₂
    have h := hdiv s₁.val s₂.val (Nc + 1) (Nc + 1) (by omega) (by omega) (by omega)
    rw [Fin.ext h.1]
  · rename_i s₁ x s₂
    have h := hdiv s₁.val s₂.val (Nc + 1) (Nc + 2) (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ x s₂ l₂
    have h := hdiv s₁.val s₂.val (Nc + 2) l₂.val (by omega) (by have := l₂.isLt; omega) (by omega)
    have := l₂.isLt; omega
  · rename_i s₁ x s₂
    have h := hdiv s₁.val s₂.val (Nc + 2) Nc (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ x s₂
    have h := hdiv s₁.val s₂.val (Nc + 2) (Nc + 1) (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ x s₂
    have h := hdiv s₁.val s₂.val (Nc + 2) (Nc + 2) (by omega) (by omega) (by omega)
    rw [Fin.ext h.1]

/-- Layer order implies stage monotonicity. -/
lemma stageIdx_le_of_layer_le {L Nc m : ℕ} {u v : ReplayNode L Nc m}
    (hlay : u.layer ≤ v.layer) : u.stageIdx ≤ v.stageIdx := by
  have hstep : ∀ (a b r₁ r₂ : ℕ), r₁ < Nc + 3 → r₂ < Nc + 3 →
      a * (Nc + 3) + r₁ ≤ b * (Nc + 3) + r₂ → a ≤ b := fun a b r₁ r₂ _ hr₂ hle => by
    by_contra hgt; push Not at hgt
    have : (b + 1) * (Nc + 3) ≤ a * (Nc + 3) := Nat.mul_le_mul_right _ hgt
    have : (b + 1) * (Nc + 3) = b * (Nc + 3) + (Nc + 3) := by ring
    omega
  cases u <;> cases v <;> simp only [layer, stageIdx] at hlay ⊢
  all_goals try omega
  · rename_i s₁ l₁ _ s₂ l₂ _
    have := hstep s₁.val s₂.val l₁.val l₂.val (by have := l₁.isLt; omega) (by have := l₂.isLt; omega) (by omega)
    omega
  · rename_i s₁ l₁ _ s₂ _
    have := hstep s₁.val s₂.val l₁.val Nc (by have := l₁.isLt; omega) (by omega) (by omega)
    omega
  · rename_i s₁ l₁ _ s₂ _
    have := hstep s₁.val s₂.val l₁.val (Nc + 1) (by have := l₁.isLt; omega) (by omega) (by omega)
    omega
  · rename_i s₁ l₁ _ s₂ _
    have := hstep s₁.val s₂.val l₁.val (Nc + 2) (by have := l₁.isLt; omega) (by omega) (by omega)
    omega
  · rename_i s₁ _ s₂ l₂ _
    have := hstep s₁.val s₂.val Nc l₂.val (by omega) (by have := l₂.isLt; omega) (by omega)
    omega
  · rename_i s₁ _ s₂ _
    have := hstep s₁.val s₂.val Nc Nc (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ _ s₂ _
    have := hstep s₁.val s₂.val Nc (Nc + 1) (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ _ s₂ _
    have := hstep s₁.val s₂.val Nc (Nc + 2) (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ _ s₂ l₂ _
    have := hstep s₁.val s₂.val (Nc + 1) l₂.val (by omega) (by have := l₂.isLt; omega) (by omega)
    omega
  · rename_i s₁ _ s₂ _
    have := hstep s₁.val s₂.val (Nc + 1) Nc (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ _ s₂ _
    have := hstep s₁.val s₂.val (Nc + 1) (Nc + 1) (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ _ s₂ _
    have := hstep s₁.val s₂.val (Nc + 1) (Nc + 2) (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ _ s₂ l₂ _
    have := hstep s₁.val s₂.val (Nc + 2) l₂.val (by omega) (by have := l₂.isLt; omega) (by omega)
    omega
  · rename_i s₁ _ s₂ _
    have := hstep s₁.val s₂.val (Nc + 2) Nc (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ _ s₂ _
    have := hstep s₁.val s₂.val (Nc + 2) (Nc + 1) (by omega) (by omega) (by omega)
    omega
  · rename_i s₁ _ s₂ _
    have := hstep s₁.val s₂.val (Nc + 2) (Nc + 2) (by omega) (by omega) (by omega)
    omega

end ReplayNode

/-- Concrete `m`-stage deterministic dependency graph on `Torus3D L`:
each node at layer `ℓ > 0` takes all immediately preceding-layer nodes within `ℓ¹`-distance
`rad v.stageIdx`. -/
def stageReplayDAG (L Nc m : ℕ) [NeZero L] (rad : ℕ → ℕ) :
    Replay.LayeredDAG (ReplayNode L Nc m) where
  preds v :=
    Finset.univ.filter fun w =>
      w.layer + 1 = v.layer ∧ ResetGeom.torusL1Dist L v.site w.site ≤ rad v.stageIdx
  layer := ReplayNode.layer
  preds_layer_lt v w hw := by
    have h := (Finset.mem_filter.mp hw).2.1
    omega

/-- Predecessor fan-in bound: `|(stageReplayDAG L Nc m rad).preds v| ≤ (2 * rad v.stageIdx + 1)³`. -/
theorem stageReplayDAG_card_preds_le (L Nc m : ℕ) [NeZero L] (rad : ℕ → ℕ)
    (v : ReplayNode L Nc m) :
    ((stageReplayDAG L Nc m rad).preds v).card ≤ (2 * rad v.stageIdx + 1) ^ 3 := by
  let S := (stageReplayDAG L Nc m rad).preds v
  have hinj : Set.InjOn ReplayNode.site (S : Set (ReplayNode L Nc m)) := fun u hu w hw hsite => by
    have hu1 := (Finset.mem_filter.mp hu).2.1
    have hw1 := (Finset.mem_filter.mp hw).2.1
    exact ReplayNode.eq_of_layer_eq_site_eq (by omega) hsite
  have hsub : S.image ReplayNode.site ⊆
      Finset.univ.filter (fun y : Torus3D L => ResetGeom.torusL1Dist L v.site y ≤ rad v.stageIdx) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩
  calc S.card = (S.image ReplayNode.site).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.filter (fun y : Torus3D L =>
          ResetGeom.torusL1Dist L v.site y ≤ rad v.stageIdx)).card := Finset.card_le_card hsub
    _ ≤ (2 * rad v.stageIdx + 1) ^ 3 := ResetGeom.card_torus_l1_ball_le v.site (rad v.stageIdx)

/-- Ancestor relation in a `LayeredDAG`. -/
def IsDAGAncestor {V : Type*} [DecidableEq V] (G : Replay.LayeredDAG V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ G.preds b) u v

/-- **Ancestor Spatial Radius Bound**:
for any monotone step-radius schedule `rad`, every ancestor `u` of `v` in `stageReplayDAG` lies
within `ℓ¹`-distance `(v.layer - u.layer) * rad v.stageIdx ≤ v.layer * rad v.stageIdx`. -/
theorem stageReplayDAG_ancestor_dist_le (L Nc m : ℕ) [NeZero L] (rad : ℕ → ℕ)
    (hrad_mono : Monotone rad) {u v : ReplayNode L Nc m}
    (hanc : IsDAGAncestor (stageReplayDAG L Nc m rad) u v) :
    u.layer ≤ v.layer ∧
      ResetGeom.torusL1Dist L u.site v.site ≤ (v.layer - u.layer) * rad v.stageIdx := by
  induction hanc with
  | refl => exact ⟨le_rfl, by simp [ResetGeom.torusL1Dist_self]⟩
  | @tail b c _ hbc ih =>
    have hb_lay : b.layer + 1 = c.layer := (Finset.mem_filter.mp hbc).2.1
    have hb_dist : ResetGeom.torusL1Dist L c.site b.site ≤ rad c.stageIdx :=
      (Finset.mem_filter.mp hbc).2.2
    have hst : b.stageIdx ≤ c.stageIdx := ReplayNode.stageIdx_le_of_layer_le (by omega)
    have hrad_le : rad b.stageIdx ≤ rad c.stageIdx := hrad_mono hst
    have htri := ResetGeom.torusL1Dist_triangle L u.site b.site c.site
    rw [ResetGeom.torusL1Dist_comm L c.site b.site] at hb_dist
    have hmul : (b.layer - u.layer) * rad b.stageIdx ≤ (b.layer - u.layer) * rad c.stageIdx :=
      Nat.mul_le_mul_left _ hrad_le
    have hdiff : c.layer - u.layer = (b.layer - u.layer) + 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [hdiff, Nat.add_mul, one_mul]
    omega

/-- Explicit per-stage step radius `rad(j) = ⌈t_j^{-10}⌉`. -/
def replayStepRadius (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) : ℕ :=
  Nat.ceil ((H.clock j) ^ (-10 : ℝ))

lemma replayStepRadius_mono (P : ScaleParams) (H : HorizonConfig P) :
    Monotone (replayStepRadius P H) := by
  intro a b hab
  unfold replayStepRadius
  refine Nat.ceil_mono (Real.rpow_le_rpow_of_nonpos (H.clock_pos b) ?_ (by norm_num))
  unfold HorizonConfig.clock Replay.clockM
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hab)
    (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)

/-- Exact stage-to-log-clock bound: `j * |log q| ≤ z_j` for all `j` (since `t_0 ≤ 1`). -/
lemma stage_mul_abs_log_q_le_zClock (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) :
    (j : ℝ) * |Real.log P.q| ≤ H.zClock j := by
  have ht0_pos : 0 < H.clock 0 := H.clock_pos 0
  have ht0_le1 : H.clock 0 ≤ 1 := H.ht0_le1
  have habs : |Real.log P.q| = -Real.log P.q := abs_of_neg (Real.log_neg P.hq0 P.hq_lt1)
  have hz_eq : H.zClock j = H.zClock 0 + (j : ℝ) * |Real.log P.q| := by
    unfold HorizonConfig.zClock HorizonConfig.clock Replay.logClock Replay.clockM
    have hlam_pos : 0 < Replay.lambdaSq P.σ P.q H.m :=
      Replay.lambdaSq_pos P.hσ0 P.hq0 P.hq_lt1 H.hm_pos
    have hq_pos : 0 < P.q ^ j := pow_pos P.hq0 j
    have hrew : 1 / (Replay.lambdaSq P.σ P.q H.m * P.q ^ j) =
        (1 / (Replay.lambdaSq P.σ P.q H.m * P.q ^ 0)) * (P.q ^ j)⁻¹ := by
      rw [pow_zero, mul_one]; field_simp [hlam_pos.ne', hq_pos.ne']
    rw [hrew, Real.log_mul (one_div_pos.mpr (by rw [pow_zero, mul_one]; exact hlam_pos)).ne'
      (inv_pos.mpr hq_pos).ne', Real.log_inv, Real.log_pow, habs]; ring
  have hz0_nn : 0 ≤ H.zClock 0 := by
    unfold HorizonConfig.zClock Replay.logClock
    exact Real.log_nonneg ((one_le_div ht0_pos).mpr ht0_le1)
  linarith

lemma zClock_nonneg (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) : 0 ≤ H.zClock j := by
  have h1 := stage_mul_abs_log_q_le_zClock P H j
  have h2 : 0 ≤ (j : ℝ) * |Real.log P.q| := mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _)
  linarith

lemma zClock_mono (P : ScaleParams) (H : HorizonConfig P) : Monotone H.zClock := by
  intro a b hab
  unfold HorizonConfig.zClock Replay.logClock
  have ha : 0 < H.clock a := H.clock_pos a
  have hb : 0 < H.clock b := H.clock_pos b
  have hle : H.clock b ≤ H.clock a := by
    unfold HorizonConfig.clock Replay.clockM
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hab)
      (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
  exact Real.log_le_log (one_div_pos.mpr ha) ((one_div_le_one_div ha hb).mpr hle)

lemma exp_neg_mul_zClock (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) (c : ℝ) :
    Real.exp (-(c * H.zClock j)) = (H.clock j) ^ c := by
  have ht : 0 < H.clock j := H.clock_pos j
  unfold HorizonConfig.zClock Replay.logClock
  rw [Real.log_div one_ne_zero ht.ne', Real.log_one, zero_sub, Real.rpow_def_of_pos ht]
  congr 1; ring

lemma exp_mul_zClock (P : ScaleParams) (H : HorizonConfig P) (j : ℕ) (c : ℝ) :
    Real.exp (c * H.zClock j) = (H.clock j) ^ (-c) := by
  have h := exp_neg_mul_zClock P H j (-c)
  simpa using h

/-- Elementary polynomial-log absorption: for any `C > 0` and `α > 0`, there is `t_* > 0` such that
`C * (1 + log(1/t)) ≤ t^{-α}` for all `0 < t ≤ t_*`. -/
lemma linear_log_le_rpow_neg {C α : ℝ} (_hC : 0 ≤ C) (hα : 0 < α) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ t : ℝ, 0 < t → t ≤ t_star → C * (1 + Replay.logClock t) ≤ t ^ (-α) := by
  let κ : ℝ := min 1 (α / 2)
  have hκ_pos : 0 < κ := lt_min zero_lt_one (by linarith)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκα : κ ≤ α / 2 := min_le_right _ _
  let M : ℝ := max 1 (C / κ ^ 2)
  let t_star : ℝ := min (1 / 2) (Real.exp (-M))
  have hts_pos : 0 < t_star := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨t_star, hts_pos, min_le_left _ _, fun t ht0 ht_le => ?_⟩
  have ht_exp : t ≤ Real.exp (-M) := ht_le.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := ht_le.trans ((min_le_left _ _).trans (by norm_num))
  have hz_ge : M ≤ Replay.logClock t := by
    unfold Replay.logClock
    rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]
    have hlog := Real.log_le_log ht0 ht_exp
    rw [Real.log_exp] at hlog; linarith
  have hz_nn : 0 ≤ Replay.logClock t := le_trans (le_trans zero_le_one (le_max_left _ _)) hz_ge
  have hC_le : C ≤ κ ^ 2 * (1 + Replay.logClock t) := by
    have hM_ge : C / κ ^ 2 ≤ M := le_max_right _ _
    have h1 : C / κ ^ 2 ≤ 1 + Replay.logClock t := by linarith
    exact (div_le_iff₀ (sq_pos_of_pos hκ_pos)).mp h1 |>.trans_eq (mul_comm _ _)
  have hsq_exp : (κ * (1 + Replay.logClock t)) ^ 2 ≤ t ^ (-α) := by
    have h1 : κ * (1 + Replay.logClock t) ≤ 1 + (α / 2) * Replay.logClock t := by nlinarith
    have h2 : 1 + (α / 2) * Replay.logClock t ≤ Real.exp ((α / 2) * Replay.logClock t) := by
      linarith [Real.add_one_le_exp ((α / 2) * Replay.logClock t)]
    have h3 : (κ * (1 + Replay.logClock t)) ^ 2 ≤ (Real.exp ((α / 2) * Replay.logClock t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
    have h4 : (Real.exp ((α / 2) * Replay.logClock t)) ^ 2 = Real.exp (α * Replay.logClock t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h5 : Real.exp (α * Replay.logClock t) = t ^ (-α) := by
      unfold Replay.logClock
      rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub, Real.rpow_def_of_pos ht0]
      congr 1; ring
    linarith
  calc C * (1 + Replay.logClock t)
      ≤ (κ ^ 2 * (1 + Replay.logClock t)) * (1 + Replay.logClock t) :=
        mul_le_mul_of_nonneg_right hC_le (by linarith)
    _ = (κ * (1 + Replay.logClock t)) ^ 2 := by ring
    _ ≤ t ^ (-α) := hsq_exp

/-- **Concrete Ancestor Support Radius**:
for any fixed `(q, Nc)`, below an explicit `t_rad > 0`, every ancestor `u` of any node `v` at
stage `≤ j` in `stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)` lies in
`B₁(v.site, t_j^{-11}) ⊆ B₁(v.site, t_j^{-12} / 10)`! -/
theorem stageReplayDAG_ancestor_support_eq2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (Nc : ℕ) :
    ∃ t_rad : ℝ, 0 < t_rad ∧ t_rad ≤ 1 / 10 ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P),
        P.q = q → P.Nc = Nc → H.clock 0 ≤ t_rad →
        ∀ {j : ℕ} {u v : ReplayNode H.L P.Nc H.m},
          v.stageIdx ≤ j →
          IsDAGAncestor (stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)) u v →
          (ResetGeom.torusL1Dist H.L u.site v.site : ℝ) ≤ (H.clock j) ^ (-11 : ℝ) ∧
          (H.clock j) ^ (-11 : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 10 := by
  have habs_pos : 0 < |Real.log q| := abs_pos.mpr (Real.log_neg hq0 hq1).ne
  let C_lay : ℝ := 2 * ((Nc : ℝ) + 3) / |Real.log q|
  obtain ⟨t₁, ht1_pos, _, ht1⟩ := linear_log_le_rpow_neg (C := C_lay) (α := 1) (by positivity) zero_lt_one
  let t_rad : ℝ := min (1 / 10) t₁
  refine ⟨t_rad, lt_min (by norm_num) ht1_pos, min_le_left _ _, fun P H hq hNc ht0 j u v hvj hanc => ?_⟩
  have ht_le0 : H.clock j ≤ H.clock 0 := by
    unfold HorizonConfig.clock Replay.clockM
    rw [pow_zero, mul_one]
    exact mul_le_of_le_one_right (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
      (pow_le_one₀ P.hq0.le P.hq_lt1.le)
  have ht_pos : 0 < H.clock j := H.clock_pos j
  have ht_le_rad : H.clock j ≤ t_rad := ht_le0.trans ht0
  have ht_le10 : H.clock j ≤ 1 / 10 := ht_le_rad.trans (min_le_left _ _)
  have ht_le1 : H.clock j ≤ 1 := ht_le10.trans (by norm_num)
  have hanc_d := (stageReplayDAG_ancestor_dist_le H.L P.Nc H.m (replayStepRadius P H)
    (replayStepRadius_mono P H) hanc).2
  have hdist_le : (ResetGeom.torusL1Dist H.L u.site v.site : ℝ) ≤
      (v.layer : ℝ) * (replayStepRadius P H j : ℝ) := by
    have h1 : ResetGeom.torusL1Dist H.L u.site v.site ≤ v.layer * replayStepRadius P H j :=
      hanc_d.trans (Nat.mul_le_mul (Nat.sub_le _ _) (replayStepRadius_mono P H hvj))
    exact_mod_cast h1
  have hrad_le : (replayStepRadius P H j : ℝ) ≤ 2 * (H.clock j) ^ (-10 : ℝ) := by
    unfold replayStepRadius
    have hge1 : (1 : ℝ) ≤ (H.clock j) ^ (-10 : ℝ) := by
      have := Real.rpow_le_rpow_of_nonpos ht_pos ht_le1 (by norm_num : (-10 : ℝ) ≤ 0)
      simpa using this
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (H.clock j) ^ (-10 : ℝ) by positivity)
    linarith
  have hlay_le : (v.layer : ℝ) ≤ (C_lay / 2) * (1 + H.zClock j) := by
    have h1 : (v.layer : ℝ) ≤ (j : ℝ) * ((Nc : ℝ) + 3) := by
      rw [← hNc]
      exact_mod_cast v.layer_le_stage.trans (Nat.mul_le_mul_right _ hvj)
    have hj_le : (j : ℝ) ≤ H.zClock j / |Real.log q| := by
      rw [le_div_iff₀ habs_pos, ← hq]; exact stage_mul_abs_log_q_le_zClock P H j
    have hz_nn := zClock_nonneg P H j
    calc (v.layer : ℝ) ≤ (j : ℝ) * ((Nc : ℝ) + 3) := h1
      _ ≤ (H.zClock j / |Real.log q|) * ((Nc : ℝ) + 3) :=
          mul_le_mul_of_nonneg_right hj_le (by positivity)
      _ ≤ ((1 + H.zClock j) / |Real.log q|) * ((Nc : ℝ) + 3) := by
          gcongr; linarith
      _ = (C_lay / 2) * (1 + H.zClock j) := by dsimp only [C_lay]; ring
  have hlin : C_lay * (1 + H.zClock j) ≤ (H.clock j) ^ (-1 : ℝ) :=
    ht1 (H.clock j) ht_pos (ht_le_rad.trans (min_le_right _ _))
  refine ⟨?_, ?_⟩
  · have hpos_cl : 0 ≤ (C_lay / 2) * (1 + H.zClock j) := by
      have := zClock_nonneg P H j; dsimp only [C_lay]; positivity
    calc (ResetGeom.torusL1Dist H.L u.site v.site : ℝ)
        ≤ (v.layer : ℝ) * (replayStepRadius P H j : ℝ) := hdist_le
      _ ≤ ((C_lay / 2) * (1 + H.zClock j)) * (2 * (H.clock j) ^ (-10 : ℝ)) :=
          mul_le_mul hlay_le hrad_le (Nat.cast_nonneg _) hpos_cl
      _ = (C_lay * (1 + H.zClock j)) * (H.clock j) ^ (-10 : ℝ) := by ring
      _ ≤ (H.clock j) ^ (-1 : ℝ) * (H.clock j) ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg ht_pos.le _)
      _ = (H.clock j) ^ (-11 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
  · unfold Freedman.K0Par
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    have h10 : (10 : ℝ) ≤ (H.clock j) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      rw [one_div] at ht_le10
      exact (le_inv_comm₀ (by norm_num) ht_pos).mpr ht_le10
    calc (H.clock j) ^ (-11 : ℝ) * 10
        ≤ (H.clock j) ^ (-11 : ℝ) * (H.clock j) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg ht_pos.le _)
      _ = (H.clock j) ^ (-12 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num

/-- **Concrete Cubic Tree-Growth Bound `log T_v ≤ C_cubic (1 + z_j)³`**:
wires `Replay.log_treeBound_le_layer_sum` + `Replay.cubic_tree_growth_bound` + `stageReplayDAG_card_preds_le`
across all `m` stages of `stageReplayDAG`. -/
theorem stageReplayDAG_cubic_log_treeBound (P : ScaleParams) (H : HorizonConfig P)
    (B : ReplayNode H.L P.Nc H.m → ℕ) {C_o C_h : ℝ}
    (hB_pos : ∀ v, 1 ≤ B v) (hCo : 0 ≤ C_o) (hCh : 0 ≤ C_h)
    (hB_ord : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = false →
      Real.log (B v : ℝ) ≤ C_o * (1 + H.zClock v.stageIdx))
    (hB_heat : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = true →
      Real.log (B v : ℝ) ≤ C_h * (1 + H.zClock v.stageIdx) ^ 2) :
    let G := stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)
    let C_deg : ℝ := 37
    let C_s : ℝ := 1 + 1 / |Real.log P.q|
    let C_cubic : ℝ := C_s * ((C_h + C_deg) + ((P.Nc : ℝ) + 2) * (C_o + C_deg))
    0 ≤ C_cubic ∧
    ∀ {j : ℕ} (v : ReplayNode H.L P.Nc H.m), v.stageIdx ≤ j →
      Real.log (Replay.treeBound G B v : ℝ) ≤ C_cubic * (1 + H.zClock j) ^ 3 ∧
      (Replay.inputBound G B v : ℝ) ≤ Real.exp (C_cubic * (1 + H.zClock j) ^ 3) := by
  intro G C_deg C_s C_cubic
  have habs_pos : 0 < |Real.log P.q| := abs_pos.mpr (Real.log_neg P.hq0 P.hq_lt1).ne
  have hCs_nn : 0 ≤ C_s := by dsimp only [C_s]; positivity
  have hCcub_nn : 0 ≤ C_cubic := by dsimp only [C_cubic, C_deg]; positivity
  refine ⟨hCcub_nn, fun {j} v hvj => ?_⟩
  have hzj_nn : 0 ≤ H.zClock j := zClock_nonneg P H j
  -- Per-layer fan-in log bound: `log(1 + (2 ⌈t_k^{-10}⌉ + 1)³) ≤ 37 (1 + z_k)`
  have hdeg_log : ∀ u : ReplayNode H.L P.Nc H.m,
      Real.log (1 + ((G.preds u).card : ℝ)) ≤ C_deg * (1 + H.zClock u.stageIdx) := fun u => by
    have hk_pos : 0 < H.clock u.stageIdx := H.clock_pos u.stageIdx
    have hk_le1 : H.clock u.stageIdx ≤ 1 := H.clock_le_one u.stageIdx
    have hzk_nn : 0 ≤ H.zClock u.stageIdx := zClock_nonneg P H u.stageIdx
    have hge1 : (1 : ℝ) ≤ (H.clock u.stageIdx) ^ (-10 : ℝ) := by
      have := Real.rpow_le_rpow_of_nonpos hk_pos hk_le1 (by norm_num : (-10 : ℝ) ≤ 0)
      simpa using this
    have hrad : (replayStepRadius P H u.stageIdx : ℝ) ≤ 2 * (H.clock u.stageIdx) ^ (-10 : ℝ) := by
      unfold replayStepRadius
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (H.clock u.stageIdx) ^ (-10 : ℝ) by positivity)]
    have hcard : 1 + ((G.preds u).card : ℝ) ≤ 2 * (5 * (H.clock u.stageIdx) ^ (-10 : ℝ)) ^ 3 := by
      have hc : ((G.preds u).card : ℝ) ≤ (2 * (replayStepRadius P H u.stageIdx : ℝ) + 1) ^ 3 := by
        exact_mod_cast stageReplayDAG_card_preds_le H.L P.Nc H.m (replayStepRadius P H) u
      have h5 : 2 * (replayStepRadius P H u.stageIdx : ℝ) + 1 ≤ 5 * (H.clock u.stageIdx) ^ (-10 : ℝ) := by
        linarith
      have hpow := pow_le_pow_left₀ (by positivity) h5 3
      have hpow_ge1 : (1 : ℝ) ≤ (5 * (H.clock u.stageIdx) ^ (-10 : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ 5 * (H.clock u.stageIdx) ^ (-10 : ℝ) := by linarith
        exact one_le_pow₀ this
      linarith
    have hpos1 : (0 : ℝ) < 1 + ((G.preds u).card : ℝ) := by positivity
    have hlog250 : Real.log (250 : ℝ) ≤ 37 := by
      have h250 : (250 : ℝ) ≤ Real.exp 37 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h8 : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he 8
        rw [← Real.exp_nat_mul] at h8; norm_num at h8
        exact (by norm_num : (250 : ℝ) ≤ 256).trans (h8.trans (Real.exp_le_exp.mpr (by norm_num)))
      calc Real.log 250 ≤ Real.log (Real.exp 37) := Real.log_le_log (by norm_num) h250
        _ = 37 := Real.log_exp 37
    have hlog_pow : Real.log ((H.clock u.stageIdx) ^ (-30 : ℝ)) = 30 * H.zClock u.stageIdx := by
      rw [← exp_mul_zClock P H u.stageIdx 30, Real.log_exp]
    have hrew : 2 * (5 * (H.clock u.stageIdx) ^ (-10 : ℝ)) ^ 3 =
        250 * (H.clock u.stageIdx) ^ (-30 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((H.clock u.stageIdx) ^ (-10 : ℝ)) 3,
        ← Real.rpow_mul hk_pos.le]; norm_num; ring
    calc Real.log (1 + ((G.preds u).card : ℝ))
        ≤ Real.log (250 * (H.clock u.stageIdx) ^ (-30 : ℝ)) := by
          rw [← hrew]; exact Real.log_le_log hpos1 hcard
      _ = Real.log 250 + Real.log ((H.clock u.stageIdx) ^ (-30 : ℝ)) :=
          Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hk_pos _).ne'
      _ = Real.log 250 + 30 * H.zClock u.stageIdx := by rw [hlog_pow]
      _ ≤ 37 * (1 + H.zClock u.stageIdx) := by linarith
  -- Define per-layer cost `Δ(ℓ)` separating clearing layers (`ℓ % (Nc + 3) = Nc + 2` for `ℓ ≥ 1`)
  let Δ : ℕ → ℝ := fun ℓ =>
    if ℓ = 0 then (C_o + C_deg) * (1 + H.zClock j)
    else if (ℓ - 1) % (P.Nc + 3) = P.Nc + 1 then (C_h + C_deg) * (1 + H.zClock j) ^ 2
    else (C_o + C_deg) * (1 + H.zClock j)
  have hΔ_nn : ∀ ℓ, 0 ≤ Δ ℓ := fun ℓ => by
    dsimp only [Δ]; split_ifs <;> dsimp only [C_deg] <;> positivity
  -- Apply `Replay.log_treeBound_le_layer_sum` on the restricted sub-bound up to `v.layer`
  have hlog_le_sum : Real.log (Replay.treeBound G B v : ℝ) ≤
      ∑ ℓ ∈ Finset.range (v.layer + 1), Δ ℓ := by
    -- Wait: `log_treeBound_le_layer_sum` needs `hbound` for ALL `u`; cap `u.stageIdx` by proving via strong induction on `v.layer` or using `Δ_full`!
    -- Even cleaner: prove directly by strong induction on `n = v.layer` (reusing `Replay.log_treeBound_le_layer_sum` on `G` with `Δ_u` = max up to `j`? Wait: for `u` with `u.stageIdx > j`, `u.layer > v.layer`!).
    -- Let's use `Δ_exact ℓ` using the stage index of layer `ℓ`!
    let stOf : ℕ → ℕ := fun ℓ => if ℓ = 0 then 0 else (ℓ - 1) / (P.Nc + 3) + 1
    have hst_eq : ∀ u : ReplayNode H.L P.Nc H.m, stOf u.layer = u.stageIdx := fun u => by
      cases u with
      | init _ => simp [stOf, ReplayNode.layer, ReplayNode.stageIdx]
      | tileColor s l _ =>
        simp only [stOf, ReplayNode.layer, ReplayNode.stageIdx]
        rw [ite_eq_right (by omega)]
        have hl : l.val < P.Nc + 3 := by have := l.isLt; omega
        have : 1 + s.val * (P.Nc + 3) + l.val - 1 = (P.Nc + 3) * s.val + l.val := by
          rw [mul_comm s.val (P.Nc + 3)]; omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, add_zero]
      | prelimReset s _ =>
        simp only [stOf, ReplayNode.layer, ReplayNode.stageIdx]
        rw [ite_eq_right (by omega)]
        have : 1 + s.val * (P.Nc + 3) + P.Nc - 1 = (P.Nc + 3) * s.val + P.Nc := by
          rw [mul_comm s.val (P.Nc + 3)]; omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : P.Nc < P.Nc + 3), add_zero]
      | clearingAnchor s _ =>
        simp only [stOf, ReplayNode.layer, ReplayNode.stageIdx]
        rw [ite_eq_right (by omega)]
        have : 1 + s.val * (P.Nc + 3) + P.Nc + 1 - 1 = (P.Nc + 3) * s.val + (P.Nc + 1) := by
          rw [mul_comm s.val (P.Nc + 3)]; omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : P.Nc + 1 < P.Nc + 3), add_zero]
      | secondReset s _ =>
        simp only [stOf, ReplayNode.layer, ReplayNode.stageIdx]
        rw [ite_eq_right (by omega)]
        have : 1 + s.val * (P.Nc + 3) + P.Nc + 2 - 1 = (P.Nc + 3) * s.val + (P.Nc + 2) := by
          rw [mul_comm s.val (P.Nc + 3)]; omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : P.Nc + 2 < P.Nc + 3), add_zero]
    have hclr_iff : ∀ u : ReplayNode H.L P.Nc H.m,
        u.isClearingLayer = true ↔ (u.layer ≠ 0 ∧ (u.layer - 1) % (P.Nc + 3) = P.Nc + 1) := fun u => by
      cases u with
      | init _ => simp [ReplayNode.isClearingLayer, ReplayNode.layer]
      | tileColor s l _ =>
        simp only [ReplayNode.isClearingLayer, Bool.false_eq_true, ReplayNode.layer, false_iff, not_and]
        intro _
        have : 1 + s.val * (P.Nc + 3) + l.val - 1 = l.val + s.val * (P.Nc + 3) := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := l.isLt; omega)]
        have := l.isLt; omega
      | prelimReset s _ =>
        simp only [ReplayNode.isClearingLayer, Bool.false_eq_true, ReplayNode.layer, false_iff, not_and]
        intro _
        have : 1 + s.val * (P.Nc + 3) + P.Nc - 1 = P.Nc + s.val * (P.Nc + 3) := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      | clearingAnchor s _ =>
        simp only [ReplayNode.isClearingLayer, ReplayNode.layer, true_iff]
        refine ⟨by omega, ?_⟩
        have : 1 + s.val * (P.Nc + 3) + P.Nc + 1 - 1 = (P.Nc + 1) + s.val * (P.Nc + 3) := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      | secondReset s _ =>
        simp only [ReplayNode.isClearingLayer, Bool.false_eq_true, ReplayNode.layer, false_iff, not_and]
        intro _
        have : 1 + s.val * (P.Nc + 3) + P.Nc + 2 - 1 = (P.Nc + 2) + s.val * (P.Nc + 3) := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    let Δ_ex : ℕ → ℝ := fun ℓ =>
      if ℓ = 0 then (C_o + C_deg) * (1 + H.zClock (stOf ℓ))
      else if (ℓ - 1) % (P.Nc + 3) = P.Nc + 1 then (C_h + C_deg) * (1 + H.zClock (stOf ℓ)) ^ 2
      else (C_o + C_deg) * (1 + H.zClock (stOf ℓ))
    have h1 := Replay.log_treeBound_le_layer_sum G B Δ_ex hB_pos
      (fun ℓ => by
        have := zClock_nonneg P H (stOf ℓ)
        dsimp only [Δ_ex, C_deg]; split_ifs <;> positivity)
      (fun u => by
        have hdu := hdeg_log u
        have hzu := zClock_nonneg P H u.stageIdx
        change Real.log (B u : ℝ) + Real.log (1 + ((G.preds u).card : ℝ)) ≤ Δ_ex u.layer
        dsimp only [Δ_ex]; rw [hst_eq u]
        by_cases h0 : u.layer = 0
        · rw [ite_eq_left h0]
          have hnc : u.isClearingLayer = false := by
            by_contra hne; have ht : u.isClearingLayer = true := by cases h : u.isClearingLayer <;> simp_all
            exact ((hclr_iff u).mp ht).1 h0
          linarith [hB_ord u hnc]
        · rw [ite_eq_right h0]
          by_cases hc : (u.layer - 1) % (P.Nc + 3) = P.Nc + 1
          · rw [ite_eq_left hc]
            have ht : u.isClearingLayer = true := (hclr_iff u).mpr ⟨h0, hc⟩
            have h1sq : 1 + H.zClock u.stageIdx ≤ (1 + H.zClock u.stageIdx) ^ 2 := by nlinarith
            have hdeg2 : C_deg * (1 + H.zClock u.stageIdx) ≤ C_deg * (1 + H.zClock u.stageIdx) ^ 2 :=
              mul_le_mul_of_nonneg_left h1sq (by dsimp only [C_deg]; norm_num)
            linarith [hB_heat u ht]
          · rw [ite_eq_right hc]
            have hnc : u.isClearingLayer = false := by
              by_contra hne; have ht : u.isClearingLayer = true := by cases h : u.isClearingLayer <;> simp_all
              exact hc ((hclr_iff u).mp ht).2
            linarith [hB_ord u hnc]) v
    refine h1.trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
    have hℓ_le : ℓ ≤ v.layer := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hst_le : stOf ℓ ≤ j := by
      have hvl : v.layer ≤ j * (P.Nc + 3) := v.layer_le_stage.trans (Nat.mul_le_mul_right _ hvj)
      dsimp only [stOf]; split_ifs with h0
      · exact Nat.zero_le j
      · have hlt : ℓ - 1 < j * (P.Nc + 3) := by omega
        have hdiv : (ℓ - 1) / (P.Nc + 3) < j := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
        omega
    have hz_le : H.zClock (stOf ℓ) ≤ H.zClock j := zClock_mono P H hst_le
    have hz_nn : 0 ≤ H.zClock (stOf ℓ) := zClock_nonneg P H (stOf ℓ)
    dsimp only [Δ_ex, Δ]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [C_deg]; positivity)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (by dsimp only [C_deg]; positivity)
    · exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [C_deg]; positivity)
  -- Sum `Δ` over `range (j * (Nc + 3) + 1)`: 1 init layer + `j` stages of `(1 heat + (Nc + 2) ord)`!
  have hsum_range : ∑ ℓ ∈ Finset.range (v.layer + 1), Δ ℓ ≤
      ((j : ℝ) + 1) * ((C_h + C_deg) * (1 + H.zClock j) ^ 2 +
        ((P.Nc : ℝ) + 2) * ((C_o + C_deg) * (1 + H.zClock j))) := by
    have hsub : Finset.range (v.layer + 1) ⊆ Finset.range (j * (P.Nc + 3) + 1) :=
      Finset.range_mono (Nat.succ_le_succ (v.layer_le_stage.trans (Nat.mul_le_mul_right _ hvj)))
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ℓ _ _ => hΔ_nn ℓ)
    have hblock : ∀ k : ℕ,
        ∑ ℓ ∈ Finset.range (k * (P.Nc + 3) + 1), Δ ℓ =
          (C_o + C_deg) * (1 + H.zClock j) +
            (k : ℝ) * ((C_h + C_deg) * (1 + H.zClock j) ^ 2 +
              ((P.Nc : ℝ) + 2) * ((C_o + C_deg) * (1 + H.zClock j))) := fun k => by
      induction k with
      | zero => simp [Δ]
      | succ k ih =>
        rw [show (k + 1) * (P.Nc + 3) + 1 = (k * (P.Nc + 3) + 1) + (P.Nc + 3) by ring,
          Finset.sum_range_add, ih]
        have hstep_sum : ∑ r ∈ Finset.range (P.Nc + 3), Δ (k * (P.Nc + 3) + 1 + r) =
            (C_h + C_deg) * (1 + H.zClock j) ^ 2 +
              ((P.Nc : ℝ) + 2) * ((C_o + C_deg) * (1 + H.zClock j)) := by
          have hterm : ∀ r ∈ Finset.range (P.Nc + 3),
              Δ (k * (P.Nc + 3) + 1 + r) =
                if r = P.Nc + 1 then (C_h + C_deg) * (1 + H.zClock j) ^ 2
                else (C_o + C_deg) * (1 + H.zClock j) := fun r hr => by
            have hr_lt : r < P.Nc + 3 := Finset.mem_range.mp hr
            dsimp only [Δ]
            rw [ite_eq_right (by omega)]
            have hmod : (k * (P.Nc + 3) + 1 + r - 1) % (P.Nc + 3) = r := by
              have : k * (P.Nc + 3) + 1 + r - 1 = r + k * (P.Nc + 3) := by omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
            rw [hmod]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          have hf1 : (Finset.range (P.Nc + 3)).filter (fun r => r = P.Nc + 1) = {P.Nc + 1} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          have hf2 : ((Finset.range (P.Nc + 3)).filter (fun r => r ≠ P.Nc + 1)).card = P.Nc + 2 := by
            have heq : (Finset.range (P.Nc + 3)).filter (fun r => r ≠ P.Nc + 1) =
                (Finset.range (P.Nc + 3)).erase (P.Nc + 1) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; tauto
            rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
            omega
          rw [hf1, Finset.card_singleton, hf2, one_nsmul, nsmul_eq_mul]; push_cast; ring
        rw [hstep_sum]; push_cast; ring
    rw [hblock j] at h1
    have hnn1 : 0 ≤ (C_h + C_deg) * (1 + H.zClock j) ^ 2 := by dsimp only [C_deg]; positivity
    have hnn2 : 0 ≤ (C_o + C_deg) * (1 + H.zClock j) := by dsimp only [C_deg]; positivity
    have hNc1 : (1 : ℝ) ≤ (P.Nc : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) P.Nc]
    linarith [mul_le_mul_of_nonneg_right hNc1 hnn2]
  -- Apply `Replay.cubic_tree_growth_bound`!
  have hNs : (j : ℝ) + 1 ≤ C_s * (1 + H.zClock j) := by
    have hj_le : (j : ℝ) ≤ H.zClock j / |Real.log P.q| := by
      rw [le_div_iff₀ habs_pos]; exact stage_mul_abs_log_q_le_zClock P H j
    rw [div_eq_mul_inv, mul_comm, ← one_div] at hj_le
    have h1 : (1 / |Real.log P.q|) * H.zClock j ≤ (1 / |Real.log P.q|) * (1 + H.zClock j) := by
      gcongr; linarith
    dsimp only [C_s]; nlinarith
  have hcub := Replay.cubic_tree_growth_bound
    (z := H.zClock j) (N_s := (j : ℝ) + 1) (L_o := (P.Nc : ℝ) + 2)
    (C_s := C_s) (C_h := C_h + C_deg) (C_L := (P.Nc : ℝ) + 2) (C_o := C_o + C_deg)
    (S_log := Real.log (Replay.treeBound G B v : ℝ))
    hzj_nn (by positivity) hNs
    (by nlinarith [hzj_nn, Nat.cast_nonneg (α := ℝ) P.Nc])
    (by dsimp only [C_deg]; positivity) (by dsimp only [C_deg]; positivity) (by positivity)
    (hlog_le_sum.trans hsum_range)
  refine ⟨hcub, ?_⟩
  have hTpos : (0 : ℝ) < (Replay.treeBound G B v : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (Replay.treeBound_pos G B hB_pos v))
  have hinp_le : (Replay.inputBound G B v : ℝ) ≤ (Replay.treeBound G B v : ℝ) := by
    rw [Replay.treeBound_eq, Nat.cast_mul]
    have hBv : (1 : ℝ) ≤ (B v : ℝ) := Nat.one_le_cast.mpr (hB_pos v)
    nlinarith [Nat.cast_nonneg (α := ℝ) (Replay.inputBound G B v)]
  calc (Replay.inputBound G B v : ℝ)
      ≤ (Replay.treeBound G B v : ℝ) := hinp_le
    _ = Real.exp (Real.log (Replay.treeBound G B v : ℝ)) := (Real.exp_log hTpos).symm
    _ ≤ Real.exp (C_cubic * (1 + H.zClock j) ^ 3) := Real.exp_le_exp.mpr hcub

/-- **Deterministic Representative-Fraction Selection**:
for any finite forbidden set `Forb : Finset ℝ` (all earlier cut endpoints + terminal-block poles
across all finite seed assignments) and any finite collection of nonempty open intervals
`Intervals`, there exists a single deterministic fraction `θ ∈ (0, 1)` such that
`a + θ (b - a) ∉ Forb` for EVERY `(a, b) ∈ Intervals`! -/
theorem exists_deterministic_rep_fraction (Forb : Finset ℝ) (Intervals : Finset (ℝ × ℝ))
    (hpos : ∀ p ∈ Intervals, p.1 < p.2) :
    ∃ θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ p ∈ Intervals, p.1 + θ * (p.2 - p.1) ∉ Forb := by
  let Bad : Finset ℝ := (Intervals ×ˢ Forb).image fun q => (q.2 - q.1.1) / (q.1.2 - q.1.1)
  have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  obtain ⟨θ, hθ_mem, hθ_not⟩ := (hinf.sdiff Bad.finite_toSet).nonempty
  refine ⟨θ, hθ_mem, fun p hp hmem => hθ_not ?_⟩
  rw [Finset.mem_coe]
  refine Finset.mem_image.mpr ⟨(p, p.1 + θ * (p.2 - p.1)), Finset.mem_product.mpr ⟨hp, hmem⟩, ?_⟩
  have hne : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (hpos p hp).ne'
  field_simp [hne]; ring

/-- **Simultaneous DAG Numerical Failure Bound**:
combines `Replay.FiniteProductSpace.dag_simultaneous_failure_bound`,
`stageReplayDAG_cubic_log_treeBound`, and `Replay.stretched_exp_absorption` to prove
`Pr(TotalFail) ≤ exp(-(c_fail / 2) * (H.clock j)^{-γ_fail})` uniformly below `t_abs > 0`! -/
theorem stageReplayDAG_simultaneous_numFail_bound
    {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : ScaleParams) (H : HorizonConfig P) (P_sp : Replay.FiniteProductSpace Coord Val)
    (B : ReplayNode H.L P.Nc H.m → ℕ) {C_o C_h c_fail γ_fail : ℝ}
    (hB_pos : ∀ v, 1 ≤ B v) (hCo : 0 ≤ C_o) (hCh : 0 ≤ C_h)
    (hc_pos : 0 < c_fail) (hγ_pos : 0 < γ_fail)
    (hB_ord : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = false →
      Real.log (B v : ℝ) ≤ C_o * (1 + H.zClock v.stageIdx))
    (hB_heat : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = true →
      Real.log (B v : ℝ) ≤ C_h * (1 + H.zClock v.stageIdx) ^ 2)
    (outCuts : ((i : Coord) → Val i) → ReplayNode H.L P.Nc H.m → Finset ℝ)
    (hstep : ∀ ω v,
      Replay.cellCount (outCuts ω v) ≤
        B v * Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion (outCuts ω)))
    {j : ℕ} (v : ReplayNode H.L P.Nc H.m) (hvj : v.stageIdx ≤ j)
    {α : Type*} (A : Finset α)
    (C Fail : α → Finset ((i : Coord) → Val i)) (TotalFail : Finset ((i : Coord) → Val i))
    (hcount : ∀ ω, (A.filter fun a => ω ∈ C a).card =
      Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion (outCuts ω)))
    (hfail : ∀ a ∈ A, P_sp.eventProb (Fail a) ≤
      Real.exp (-c_fail * (H.clock j) ^ (-γ_fail)) * P_sp.eventProb (C a))
    (hcover : TotalFail ⊆ A.biUnion Fail)
    (ht_small :
      let C_cubic := (1 + 1 / |Real.log P.q|) * ((C_h + 37) + ((P.Nc : ℝ) + 2) * (C_o + 37))
      H.clock j ≤ Real.exp (-(C_cubic / ((c_fail / 2) * (min 1 (γ_fail / 4)) ^ 4)))) :
    P_sp.eventProb TotalFail ≤ Real.exp (-(c_fail / 2) * (H.clock j) ^ (-γ_fail)) := by
  let G := stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)
  let C_cubic : ℝ := (1 + 1 / |Real.log P.q|) * ((C_h + 37) + ((P.Nc : ℝ) + 2) * (C_o + 37))
  have hdag := P_sp.dag_simultaneous_failure_bound G B outCuts hstep v A C Fail TotalFail
    (Real.exp (-c_fail * (H.clock j) ^ (-γ_fail))) (Real.exp_pos _).le hcount hfail hcover
  have hcub := stageReplayDAG_cubic_log_treeBound P H B hB_pos hCo hCh hB_ord hB_heat
  have hinp : (1 + ∑ w ∈ G.preds v, (Replay.treeBound G B w : ℝ)) ≤
      Real.exp (C_cubic * (1 + H.zClock j) ^ 3) := by
    have h1 := (hcub.2 v hvj).2
    simpa [Replay.inputBound, G, C_cubic, one_div] using h1
  have habs := Replay.stretched_exp_absorption (C_w := C_cubic) (c := c_fail) (c' := c_fail / 2)
    (γ := γ_fail) (t := H.clock j) hcub.1 (by linarith) hγ_pos (H.clock_pos j)
    (by simpa [C_cubic, one_div, show c_fail - c_fail / 2 = c_fail / 2 by ring] using ht_small)
  calc P_sp.eventProb TotalFail
      ≤ Real.exp (-c_fail * (H.clock j) ^ (-γ_fail)) *
          (1 + ∑ w ∈ G.preds v, (Replay.treeBound G B w : ℝ)) := hdag
    _ ≤ Real.exp (-c_fail * (H.clock j) ^ (-γ_fail)) *
          Real.exp (C_cubic * (1 + H.zClock j) ^ 3) :=
        mul_le_mul_of_nonneg_left hinp (Real.exp_pos _).le
    _ = Real.exp (C_cubic * (1 + H.zClock j) ^ 3) *
          Real.exp (-c_fail * (H.clock j) ^ (-γ_fail)) := mul_comm _ _
    _ ≤ Real.exp (-(c_fail / 2) * (H.clock j) ^ (-γ_fail)) := habs

end ConcreteReplayDAG

/-!
================================================================================
## Section 3: Modular Bridge Contracts (Part A / Part B / Part C)
================================================================================
-/

section BridgeContracts

/-- Spatial support Finset in `FullCoord` for coordinates (initial signs, flips, and private seeds)
attached to torus sites in `S ⊆ Torus3D L`. -/
def fullSpatialSupport {L m : ℕ} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    (privSite : PrivCoord → Torus3D L) (S : Finset (Torus3D L)) : Finset (FullCoord L m PrivCoord) :=
  S.image Sum.inl ∪
    (S ×ˢ (Finset.univ : Finset (Fin (m - 1)))).image (fun p => Sum.inr (Sum.inl p)) ∪
    (Finset.univ.filter fun c : PrivCoord => privSite c ∈ S).image (fun c => Sum.inr (Sum.inr c))

lemma disjoint_fullSpatialSupport {L m : ℕ} {PrivCoord : Type} [Fintype PrivCoord]
    [DecidableEq PrivCoord] (privSite : PrivCoord → Torus3D L)
    {S₁ S₂ : Finset (Torus3D L)} (hdisj : Disjoint S₁ S₂) :
    Disjoint (fullSpatialSupport (m := m) privSite S₁) (fullSpatialSupport (m := m) privSite S₂) := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
  unfold fullSpatialSupport at hx1 hx2
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx1 hx2
  rcases hx1 with (⟨u, hu, rfl⟩ | ⟨⟨u, i⟩, hu, rfl⟩) | ⟨c, hc, rfl⟩ <;>
    rcases hx2 with (⟨v, hv, heq⟩ | ⟨⟨v, j⟩, hv, heq⟩) | ⟨d, hd, heq⟩
  all_goals try cases heq
  · exact Finset.disjoint_left.mp hdisj hu hv
  · exact Finset.disjoint_left.mp hdisj hu.1 hv.1
  · exact Finset.disjoint_left.mp hdisj hc hd

/-- Late-stage spatial count alarm event: at least `BPar + 1` distinct
sites in the `ℓ¹`-ball `B₁(y, R_chi)` experience a future flip in `siteFlipTailEvent H.L H.m j x`. -/
def spatialCountAlarmFlipEvent (L m j : ℕ) [NeZero L] (R_chi : ℕ) (y : Torus3D L) :
    Finset ((Torus3D L × Fin (m - 1)) → Bool) :=
  let ball := Finset.univ.filter fun x : Torus3D L => ResetGeom.torusL1Dist L y x ≤ R_chi
  Finset.univ.filter fun f =>
    Freedman.BPar + 1 ≤ (ball.filter fun x => f ∈ StageState.siteFlipTailEvent L m j x).card

/-- Ordinary late-reversal terminal-installation covering event (flip-only):
some site `u ∈ B₁(v, R_u)` experiences a future flip in `siteFlipTailEvent L m j u`. -/
def ordInstallFlipEvent (L m j : ℕ) [NeZero L] (R_u : ℕ) (v : Torus3D L) :
    Finset ((Torus3D L × Fin (m - 1)) → Bool) :=
  Finset.univ.filter fun f =>
    ∃ u : Torus3D L, ResetGeom.torusL1Dist L v u ≤ R_u ∧ f ∈ StageState.siteFlipTailEvent L m j u

/-- **Sub-Bundle (A) — Concrete `N_c`-Color Tile Sweep + 1st Reset Contract (Part A: M1 + M2 + M4):**
Comes from M1 (`OrdinaryTileTrial`) + M2 (`SweepAndReset`) + M4 (`prelimSweep_and_firstReset_legal`
/ `nonClearing_stage_transition`) for one stage `s → s + 1`. -/
structure SweepResetExecContract (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L) where
  -- Uniform polynomial cut-count, stretched-exp failure, and spatial-radius parameters
  C_ord_cut : ℝ
  hCord_nn : 0 ≤ C_ord_cut
  c_tile_fail : ℝ
  γ_tile_fail : ℝ
  hc_tile_pos : 0 < c_tile_fail
  hγ_tile_pos : 0 < γ_tile_fail
  C_chi : ℝ
  hCchi_ge1 : 1 ≤ C_chi
  C_u : ℝ
  hCu_ge1 : 1 ≤ C_u
  /-- Concrete preliminary sweep + 1st reset stage transition `s → s + 1` (built via
  `StageTrans.nonClearing_stage_transition`) from any legal entering stage-`s` state family. -/
  runSweepReset : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E)) →
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val
  /-- Monotonicity of cuts: `prevCuts ⊆ (runSweepReset ...).stageCuts`. -/
  cuts_mono : ∀ ω s st_in prevCuts hleg,
    prevCuts ⊆ (runSweepReset ω s st_in prevCuts hleg).stageCuts
  /-- Energy label preserved on every non-cut energy `E ∈ (u, v)`. -/
  evalE_eq : ∀ ω s st_in (prevCuts : Finset ℝ) hleg,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((runSweepReset ω s st_in prevCuts hleg).stageCuts : Set ℝ) →
      ((runSweepReset ω s st_in prevCuts hleg).nextState E).E = E
  /-- Concrete per-node cut sets realizing the `stageReplayDAG` cut-count recurrence on
  `init` / `tileColor` / `prelimReset` layers. -/
  dagCuts : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ
  dagBound : ReplayNode H.L P.Nc H.m → ℕ
  hdagBound_pos : ∀ v, 1 ≤ dagBound v
  hdagBound_ord : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = false →
    Real.log (dagBound v : ℝ) ≤ C_ord_cut * (1 + H.zClock v.stageIdx)
  /-- Ordinary-sweep numerical failure event `ordNumFail s y` at stage `s + 1`, site `y`. -/
  ordNumFail : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  /-- Spatial coordinate support of `ordNumFail s y` lies inside `B₁(y, t_{s+1}^{-11})`. -/
  ordNumFail_supp : ∀ (s : Fin H.m) (y : Torus3D H.L),
    ResetGeom.dependsOnlyOn
      (fullSpatialSupport (m := H.m) privSite
        (Finset.univ.filter fun u : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)))
      (ordNumFail s y)
  /-- Conditional one-history cylinder covering of `ordNumFail s y` at the `prelimReset s y` DAG node,
  ready for `stageReplayDAG_simultaneous_numFail_bound` (supplied by M1's `single_tile_numerical_fail_prob`). -/
  ordNumFail_cyl : ∀ (s : Fin H.m) (y : Torus3D H.L),
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card =
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (dagCuts ω))) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        Real.exp (-c_tile_fail * (H.clock (s.val + 1)) ^ (-γ_tile_fail)) *
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      ordNumFail s y ⊆ A.biUnion Fail

/-- **Sub-Bundle (B) — Concrete Adaptive Heat Clearing Process Contract (Part B: M3 + M4):**
Comes from M3 (`AdaptiveHeat.adaptive_heat_clearing_master_theorem` /
`StageTrans.stage_clearing_master_heat_package`) on `StageTrans.mkHeatBoxInput` at clearing stages
`s + 1 ≤ H.J_clear`. -/
structure HeatProcessExecContract (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L)
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite) where
  C_heat_cut : ℝ
  hCheat_nn : 0 ≤ C_heat_cut
  c_heat_fail : ℝ
  γ_heat_fail : ℝ
  hc_heat_pos : 0 < c_heat_fail
  hγ_heat_pos : 0 < γ_heat_fail
  /-- Per-node cut-count bound at clearing-anchor nodes (`≤ exp(C_heat (1 + z)²)` from
  `StageTrans.clearing_anchor_heat_branch_card_le`). -/
  hdagBound_heat : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = true →
    Real.log (sw.dagBound v : ℝ) ≤ C_heat_cut * (1 + H.zClock v.stageIdx) ^ 2
  /-- Complete DAG cut-count recurrence across all nodes of `stageReplayDAG`. -/
  hdag_step : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (v : ReplayNode H.L P.Nc H.m),
    Replay.cellCount (sw.dagCuts ω v) ≤
      sw.dagBound v * Replay.cellCount
        (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion (sw.dagCuts ω))
  /-- Heat numerical failure event `heatNumFail s y` at clearing stage `s + 1 ≤ H.J_clear`, anchor `y`. -/
  heatNumFail : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  /-- Spatial coordinate support of `heatNumFail s y` lies inside `B₁(y, t_{s+1}^{-11})`. -/
  heatNumFail_supp : ∀ (s : Fin H.m) (y : Torus3D H.L),
    ResetGeom.dependsOnlyOn
      (fullSpatialSupport (m := H.m) privSite
        (Finset.univ.filter fun u : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)))
      (heatNumFail s y)
  /-- Conditional one-history cylinder covering of `heatNumFail s y` at the `clearingAnchor s y` DAG node. -/
  heatNumFail_cyl : ∀ (s : Fin H.m) (y : Torus3D H.L), s.val + 1 ≤ H.J_clear →
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card =
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.clearingAnchor s y)).biUnion (sw.dagCuts ω))) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        Real.exp (-c_heat_fail * (H.clock (s.val + 1)) ^ (-γ_heat_fail)) *
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      heatNumFail s y ⊆ A.biUnion Fail

/-- **Sub-Bundle (C) — Concrete Simultaneous Commit, 2nd Reset & Ancestry Geometry Contract
(Part C: M4 + the geometry of the pending sites):**
Comes from `StageTrans.clearing_stage_transition`, `commit_collapsed_metric_and_active_frac`,
`commit_survivor_K_fourth_and_defect`, `commit_simultaneous_real_form_comparison_A`, and
`secondReset_legalStageBoundary` together with the deterministic pending-ancestry / terminal-family
geometry. -/
structure CommitResetExecContract (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L)
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite sw) where
  -- Deterministic geometric constants
  C_exp : ℝ
  hCexp_ge1 : 1 ≤ C_exp
  C_guard : ℝ
  hCguard_ge1 : 1 ≤ C_guard
  C_clr_rad : ℝ
  hCclr_ge1 : 1 ≤ C_clr_rad
  c_ord_cut : ℝ
  hc_ord_pos : 0 < c_ord_cut
  c_clr_cut : ℝ
  hc_clr_pos : 0 < c_clr_cut
  /-- Concrete clearing-stage simultaneous commit + 2nd reset transition `s → s + 1`
  (for `s + 1 ≤ H.J_clear`, built via `StageTrans.clearing_stage_transition`). -/
  runCommitReset : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
    s.val + 1 ≤ H.J_clear →
    ∀ (st_pre1 : ℝ → GlobalStageState H.L) (preCuts : Finset ℝ),
      (∀ E ∈ Set.Ioo P.u P.v, E ∉ (preCuts : Set ℝ) →
        (st_pre1 E).stage = s.val + 1 ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_pre1 E)) →
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val
  /-- Cuts are monotone through commit + 2nd reset. -/
  commitCuts_mono : ∀ ω s hclear st_pre1 preCuts hleg,
    preCuts ⊆ (runCommitReset ω s hclear st_pre1 preCuts hleg).stageCuts
  /-- Energy label preserved through commit + 2nd reset on every non-cut energy `E ∈ (u, v)`. -/
  commitEvalE_eq : ∀ ω s hclear st_pre1 (preCuts : Finset ℝ) hleg,
    (∀ E ∈ Set.Ioo P.u P.v, E ∉ (preCuts : Set ℝ) → (st_pre1 E).E = E) →
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ ((runCommitReset ω s hclear st_pre1 preCuts hleg).stageCuts : Set ℝ) →
      ((runCommitReset ω s hclear st_pre1 preCuts hleg).nextState E).E = E
  /-- Concrete `m`-stage pending event at stage `j ≤ H.J_clear` and site `x`:
  true iff `x` is pending at stage `j` for some open-cell energy `E` in the induced `m`-stage run. -/
  stagePendingEv : ℕ → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  /-- No pending sites at stage `0`. -/
  stagePendingEv_zero : ∀ x, stagePendingEv 0 x = ∅
  /-- **Deterministic Pending-Ancestry BFS Structure**:
  Whenever `ω ∈ stagePendingEv j x` (`1 ≤ j ≤ H.J_clear`), for ANY lookback stage `r < j`
  (taking `r = 0` when `z_0 > α z_j`), EITHER:
  (i) some recent birth leaf (ordinary/heat numerical failure or late spatial count alarm) occurs at
      stage `ℓ ∈ (r, j]` within `W_j / 2` of `x`, OR
  (ii) `r ≥ 1` and there exist `1 + ⌊e^{ν z_j}⌋` explored sites `E_exp ⊆ B₁(x, C_exp e^{(8+ν) z_j})`
       and an ancestor map `anc : Torus3D H.L → Torus3D H.L` such that for every `w ∈ E_exp`,
       `d₁(w, anc w) ≤ C_guard e^{u z_j}` and `ω ∈ stagePendingEv r (anc w)`! -/
  pending_ancestry_bfs : ∀ {j r : ℕ}, 1 ≤ j → j ≤ H.J_clear → r < j →
    ∀ (x : Torus3D H.L) (ω : FullOmega H.L H.m PrivCoord PrivVal),
    ω ∈ stagePendingEv j x →
    (∃ (s : Fin H.m) (y : Torus3D H.L),
      r < s.val + 1 ∧ s.val + 1 ≤ j ∧
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2 ∧
      (ω ∈ sw.ordNumFail s y ∨ ω ∈ ht.heatNumFail s y ∨
        ((H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧
          fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
            (Nat.ceil (sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y))) ∨
    (1 ≤ r ∧ ∃ (E_exp : Finset (Torus3D H.L)) (anc : Torus3D H.L → Torus3D H.L),
      1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) ≤ E_exp.card ∧
      (∀ w ∈ E_exp, (ResetGeom.torusL1Dist H.L x w : ℝ) ≤
        C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j)) ∧
      (∀ w ∈ E_exp, (ResetGeom.torusL1Dist H.L w (anc w) : ℝ) ≤
        C_guard * Real.exp (Freedman.uPar * H.zClock j) ∧
        ω ∈ stagePendingEv r (anc w)))
  /-- **Post-Cutoff First-Abort Event**:
  for each post-cutoff stage `s` (`H.J_clear ≤ s < H.m`) and site `y`, `postCutoffAbort s y`
  covers any numerical failure or late spatial count alarm on any open cell at stage `s + 1`,
  and admits a feasible-ancestor cylinder covering (`ResetGeom.feasible_ancestor_simultaneous_failure_bound`)
  plus late spatial count alarm covering! -/
  postCutoffAbort : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  postCutoffAbort_cover : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
    ∃ (α : Type) (_ : Fintype α) (A_all A_feas : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      A_feas ⊆ A_all ∧
      (∀ ω, (A_all.filter fun a => ω ∈ C a).card ≤
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (sw.dagCuts ω))) ∧
      (∀ a ∈ A_feas,
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
          Real.exp (-sw.c_tile_fail * (H.clock (s.val + 1)) ^ (-sw.γ_tile_fail)) *
            (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      postCutoffAbort s y ⊆ A_feas.biUnion Fail ∪
        (if (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam then
          liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
            (Nat.ceil (sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y)
        else ∅)
  /-- **Clean Endpoint & Retained/Omitted Terminal Split on Non-Discarded Samples**:
  for any `ω` avoiding `GlobalDiscard` (no pending site at `H.J_clear` and no `postCutoffAbort`),
  if `st_m` is the stage-`H.m` state family produced by iterating `StageTrans.single_stage_transition`
  from `S0` with `runSweepReset` and `runCommitReset`, then:
  1. Every open-cell energy `E ∉ finalCuts` has `(st_m E).pendingSet = ∅`;
  2. For every `1 ≤ n` and every open-cell energy `E ∉ finalCuts`, `(st_m E).terminalSet` splits
     into `T_ret ∪ T_omit` where `T_ret` obeys `(torusL1Dist L x₀ y : ℝ)/2 - n/4 ≤ collapsedDist L T_ret x₀ y`,
     and every `v ∈ T_omit` is covered either by a late ordinary installation flip witness at stage
     `j ≥ k₁` (whenever `H.clock j ≤ (c_ord_cut / n)^{1 / (3 u)}`) OR by a clearing mark witness
     (pending site at stage `j - 1` or stage-`j` failure leaf within `C_clr_rad * t_j^{-4}`) at
     stage `j ≤ H.J_clear` with `j ≥ k₂` (whenever `H.clock j ≤ (c_clr_cut / n)^{1 / (1 + e_h)}`)! -/
  endpoint_clean_and_terminal_split :
    ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal)
      (st_m : ℝ → GlobalStageState H.L) (finalCuts : Finset ℝ),
      (∀ E ∈ Set.Ioo P.u P.v, E ∉ (finalCuts : Set ℝ) →
        (st_m E).stage = H.m ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_m E)) →
      (∀ x : Torus3D H.L, ω ∉ stagePendingEv H.J_clear x) →
      (∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → ω ∉ postCutoffAbort s y) →
      (∀ E ∈ Set.Ioo P.u P.v, E ∉ (finalCuts : Set ℝ) → (st_m E).pendingSet = ∅) ∧
      (∀ (n k₁ k₂ : ℕ), 1 ≤ n →
        (∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
        (∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
        ∀ E ∈ Set.Ioo P.u P.v, E ∉ (finalCuts : Set ℝ) →
          ∃ T_ret T_omit : Finset (Torus3D H.L),
            (st_m E).terminalSet ⊆ T_ret ∪ T_omit ∧
            (∀ x₀ y : Torus3D H.L,
              (ResetGeom.torusL1Dist H.L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤
                ResetGeom.collapsedDist H.L T_ret x₀ y) ∧
            (∀ v ∈ T_omit,
              (∃ j ∈ Finset.Ico k₁ (H.m + 1),
                1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam ∧
                fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m j
                  (Nat.ceil (sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
              (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧
                (∃ y : Torus3D H.L,
                  (ResetGeom.torusL1Dist H.L v y : ℝ) ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ) ∧
                  (ω ∈ stagePendingEv (j - 1) y ∨
                    ∃ (s : Fin H.m), s.val + 1 = j ∧
                      (ω ∈ sw.ordNumFail s y ∨ ω ∈ ht.heatNumFail s y ∨
                        ((H.clock j) ^ Freedman.aPar < H.lam ∧
                          fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m j
                            (Nat.ceil (sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y)))))))

/-- Combined per-horizon stage replay bundle packaging Part A + Part B + Part C. -/
structure StageReplayInputs (P : ScaleParams) (H : HorizonConfig P) where
  PrivCoord : Type
  instFin : Fintype PrivCoord
  instDec : DecidableEq PrivCoord
  PrivVal : PrivCoord → Type
  instFinVal : ∀ c, Fintype (PrivVal c)
  instDecVal : ∀ c, DecidableEq (PrivVal c)
  P_priv : Replay.FiniteProductSpace PrivCoord PrivVal
  privSite : PrivCoord → Torus3D H.L
  sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite
  ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite sw
  cm : CommitResetExecContract P H PrivCoord PrivVal P_priv privSite sw ht

attribute [instance] StageReplayInputs.instFin StageReplayInputs.instDec
  StageReplayInputs.instFinVal StageReplayInputs.instDecVal

/-- **Uniform-in-Horizon Family of Stage Replay Inputs**:
supplies `StageReplayInputs P H` for all sufficiently small `σ` and all horizons `H` with uniform
constants independent of `H.m` and `H.L`. The final theorem uses the repaired form of this input, see
`MasterRepairMaster` and `FullAssemblyRepaired3`. -/
structure UniformStageReplayFamily (a b : ℝ) (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
  q : ℝ
  hq_lo : 3 / 4 < q
  hq_lt1 : q < 1
  Nc : ℕ
  hNc : 1 ≤ Nc
  σ_exec : ℝ
  hσ_exec_pos : 0 < σ_exec
  -- Uniform constants across all `0 < σ < min σ_exec (stage0SigmaThresh a b)` and all horizons `H`
  C_ord_cut : ℝ
  C_heat_cut : ℝ
  c_fail : ℝ
  γ_fail : ℝ
  C_chi : ℝ
  C_u : ℝ
  C_exp : ℝ
  C_guard : ℝ
  C_clr_rad : ℝ
  c_ord_cut : ℝ
  c_clr_cut : ℝ
  hCord_nn : 0 ≤ C_ord_cut
  hCheat_nn : 0 ≤ C_heat_cut
  hcfail_pos : 0 < c_fail
  hγfail_pos : 0 < γ_fail
  hCchi_ge1 : 1 ≤ C_chi
  hCu_ge1 : 1 ≤ C_u
  hCexp_ge1 : 1 ≤ C_exp
  hCguard_ge1 : 1 ≤ C_guard
  hCclr_ge1 : 1 ≤ C_clr_rad
  hcord_pos : 0 < c_ord_cut
  hcclr_pos : 0 < c_clr_cut
  /-- Concrete `StageReplayInputs P H` at every small disorder `σ` and every valid horizon `H`. -/
  inputs : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _)))),
    StageReplayInputs (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
      (lt_of_lt_of_le hσ_lt (min_le_right _ _))) H
  /-- Uniform constant bounds matching the family constants across every `(σ, H)`. -/
  hconsts : ∀ σ hσ0 hσ_lt H,
    let I := inputs σ hσ0 hσ_lt H
    I.sw.C_ord_cut ≤ C_ord_cut ∧
    I.ht.C_heat_cut ≤ C_heat_cut ∧
    c_fail ≤ I.sw.c_tile_fail ∧ γ_fail ≤ I.sw.γ_tile_fail ∧
    c_fail ≤ I.ht.c_heat_fail ∧ γ_fail ≤ I.ht.γ_heat_fail ∧
    I.sw.C_chi ≤ C_chi ∧ I.sw.C_u ≤ C_u ∧
    I.cm.C_exp ≤ C_exp ∧ I.cm.C_guard ≤ C_guard ∧ I.cm.C_clr_rad ≤ C_clr_rad ∧
    I.cm.c_ord_cut ≤ c_ord_cut ∧ I.cm.c_clr_cut ≤ c_clr_cut

end BridgeContracts

end

end Anderson3D.Multiscale
