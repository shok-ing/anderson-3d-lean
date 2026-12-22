import Anderson3D.StageState
import Anderson3D.HeatScores
import Anderson3D.HeatDynamics
import Anderson3D.ResetAndGeometry
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Anderson3D Adaptive Heat Clearing State Machine & 7-Channel Failure Theorem (M3)
Formalization of the clearing of one pending component (Section 9 of the spectral paper, Proposition 9.1)
and its single-branch replay discipline:
1. **Section 1 — Finite Product Measure & Adaptive Atomic Filtration Bridge**:
   Realizes `Replay.FiniteProductSpace Coord (fun _ => Bool)` as a `MeasureTheory.Measure` with
   `IsProbabilityMeasure`, builds non-repeating adaptive query processes with exact cylinder atoms
   (zero sibling leakage), proves the finite atomic conditional-expectation identity for both step
   filtrations and predictable stopping-time sub-filtrations (for extra reversals), and packages
   raw-increment centering wrappers into `HeatDynamics.pinelis_freedman_{lp2,lp4,hsNorm,scalar}`.
2. **Section 2 — Cut-Box Resolvent, Complex Spectrum & Location**:
   Defines concrete `HeatEntryConditions` for the entry bounds of the trial, proves complex
   triangularization / spectral trace-inverse identities for `nonnormal_complex_symm_resolvent_bound`,
   collapsed-metric update + terminal propagation a priori bound `‖G‖ ≤ exp(t^{-1.06})`,
   and exterior-contact location `dist_1(x, B) ≤ t^{-4}` via `HeatScores.far_row_score_decay`
   and `HeatScores.relative_column_localization`.
3. **Section 3 — Dyadic Bands, Woodbury Motion, Core Completion & Adaptive Tree**:
   Constructs dyadic spectral bands and `ρ = t^{6000} d_0` initial cells, proves prefix Woodbury
   transfer and score oscillation, continuous ridge descent, pole-avoidance child
   subdivision with `≤ exp(C (1 + z)²)` prescribed addresses / output cells, and core-completion
   `StageState.HeatClearingSuccessBounds` clauses.
4. **Section 4 — Instantiation of All 7 Pinelis / Lyapunov Channels**:
   Wires concrete heat observables into `reversal_count_mgf_and_tail` (total & extra reversals),
   `pinelis_freedman_lp2` (diagonal & rows), `pinelis_freedman_lp4` (normalized 4th rows),
   `pinelis_freedman_scalar` (weighted pairs & score caps), `pinelis_freedman_hsNorm` (full submatrix),
   and `lyapunov_conditional_markov_duration_tail` + `lyapunov_clearing_terminates_before_N`.
5. **Section 5 — Master Theorem**:
   Combines all 7 channels via `HeatDynamics.heat_clearing_failure_probability_bound` to prove
   `Pr(TotalNumFail) ≤ exp(-t^{-10^{-12}})` AND proves `StageState.HeatClearingSuccessBounds`
   at EVERY admissible energy in every completed cell.
-/
namespace Anderson3D.AdaptiveHeat
open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.ResetGeom
open AndersonTools
open AndersonTools.Traces
open AndersonTools.Freedman
open AndersonTools.Replay
noncomputable section

/-! ## Section 1: Finite Product Measure, Adaptive Cylinder Filtration & Pinelis Wrappers -/
section FiniteProductFiltration
variable {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
/-- Concrete finite probability measure induced by `Replay.FiniteProductSpace Coord (fun _ => Bool)`. -/
def prodMeasure (P : FiniteProductSpace Coord (fun _ => Bool)) : Measure (Coord → Bool) :=
  ∑ ω : Coord → Bool, ENNReal.ofReal (P.prob ω) • Measure.dirac ω
lemma prodMeasure_apply_set (P : FiniteProductSpace Coord (fun _ => Bool)) (s : Set (Coord → Bool)) [DecidablePred (· ∈ s)] :
    prodMeasure P s = ∑ ω : Coord → Bool, if ω ∈ s then ENNReal.ofReal (P.prob ω) else 0 := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete; unfold prodMeasure; simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ s <;> simp [hω]
lemma prodMeasure_apply_finset (P : FiniteProductSpace Coord (fun _ => Bool)) (E : Finset (Coord → Bool)) :
    prodMeasure P (E : Set (Coord → Bool)) = ENNReal.ofReal (P.eventProb E) := by
  classical
  rw [prodMeasure_apply_set]; unfold FiniteProductSpace.eventProb; rw [ENNReal.ofReal_sum_of_nonneg fun ω _ => P.prob_nonneg ω, ← Finset.sum_filter]; congr 1; ext ω; simp
instance isProbabilityMeasure_prodMeasure (P : FiniteProductSpace Coord (fun _ => Bool)) :
    IsProbabilityMeasure (prodMeasure P) where
  measure_univ := by have h := prodMeasure_apply_finset P Finset.univ; rw [Finset.coe_univ] at h; rw [h, show P.eventProb Finset.univ = 1 from P.sum_prob_eq_one, ENNReal.ofReal_one]
lemma prodMeasure_real_finset (P : FiniteProductSpace Coord (fun _ => Bool)) (E : Finset (Coord → Bool)) :
    (prodMeasure P).real (E : Set (Coord → Bool)) = P.eventProb E := by
  rw [Measure.real, prodMeasure_apply_finset, ENNReal.toReal_ofReal (P.eventProb_nonneg E)]
lemma integral_prodMeasure (P : FiniteProductSpace Coord (fun _ => Bool)) (f : (Coord → Bool) → ℝ) :
    ∫ ω, f ω ∂(prodMeasure P) = ∑ ω : Coord → Bool, P.prob ω * f ω := by
  unfold prodMeasure; rw [integral_finsetSum_measure (fun ω _ => Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable), ENNReal.toReal_ofReal (P.prob_nonneg ω), smul_eq_mul]
lemma setIntegral_prodMeasure (P : FiniteProductSpace Coord (fun _ => Bool)) (s : Set (Coord → Bool)) [DecidablePred (· ∈ s)] (f : (Coord → Bool) → ℝ) :
    ∫ ω in s, f ω ∂(prodMeasure P) = ∑ ω : Coord → Bool, if ω ∈ s then P.prob ω * f ω else 0 := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete; rw [← integral_indicator hs, integral_prodMeasure]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]
lemma setIntegral_prodMeasure_finset (P : FiniteProductSpace Coord (fun _ => Bool)) (E : Finset (Coord → Bool)) (f : (Coord → Bool) → ℝ) :
    ∫ ω in (E : Set (Coord → Bool)), f ω ∂(prodMeasure P) = ∑ ω ∈ E, P.prob ω * f ω := by
  classical
  rw [setIntegral_prodMeasure, ← Finset.sum_filter]; congr 1; ext ω; simp
/-- Discrete `comap` σ-algebra generated by an observable `h : Ω → α`. -/
@[instance_reducible]
def comapTop {Ω α : Type*} (h : Ω → α) : MeasurableSpace Ω :=
  MeasurableSpace.comap h ⊤
lemma comapTop_le_top {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (h : Ω → α) : comapTop h ≤ (inferInstance : MeasurableSpace Ω) :=
  fun _ _ => MeasurableSet.of_discrete
lemma stronglyMeasurable_comapTop_comp {Ω α E : Type*} [TopologicalSpace E] (h : Ω → α) (g : α → E) [Finite Ω] :
    StronglyMeasurable[comapTop h] (fun ω => g (h ω)) :=
  @SimpleFunc.stronglyMeasurable Ω E (comapTop h) _ (@SimpleFunc.mk Ω (comapTop h) E (fun ω => g (h ω)) (fun y => ⟨g ⁻¹' {y}, trivial, rfl⟩) (Set.finite_range _))
lemma comapTop_mono_of_factor {Ω α β : Type*} (h₁ : Ω → α) (h₂ : Ω → β) (proj : β → α) (hfac : ∀ ω, proj (h₂ ω) = h₁ ω) :
    comapTop h₁ ≤ comapTop h₂ := by
  intro s ⟨U, _, hs⟩; refine ⟨proj ⁻¹' U, trivial, ?_⟩; rw [← hs]; ext ω; simp [hfac ω]
/-- **Finite Atomic Conditional Expectation Identity**: For `ℱ = comapTop h` on `prodMeasure P`, if `g` factors through `h` and matches the set integral of `f` on every fiber atom `{ω | h ω = a}`, then `(prodMeasure P)[f | ℱ] =ᵐ g`. -/
theorem condExp_comapTop_eq_of_atoms {α : Type*} [DecidableEq α] (P : FiniteProductSpace Coord (fun _ => Bool)) (h : (Coord → Bool) → α) (f : (Coord → Bool) → ℝ) (gVal : α → ℝ)
    (hatom : ∀ a ∈ Finset.univ.image h,
      ∑ ω ∈ Finset.univ.filter (fun ω => h ω = a), P.prob ω * f ω =
        P.eventProb (Finset.univ.filter (fun ω => h ω = a)) * gVal a) :
    (prodMeasure P)[f | comapTop h] =ᵐ[prodMeasure P] (fun ω => gVal (h ω)) := by
  classical
  have hle : comapTop h ≤ (inferInstance : MeasurableSpace (Coord → Bool)) := comapTop_le_top h; have : SigmaFinite ((prodMeasure P).trim hle) := IsFiniteMeasure.toSigmaFinite _; have hg_int : Integrable (fun ω => gVal (h ω)) (prodMeasure P) := Integrable.of_finite; symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle Integrable.of_finite (fun _ _ _ => hg_int.integrableOn) ?_ (stronglyMeasurable_comapTop_comp h gVal).aestronglyMeasurable; intro s ⟨U, _, hs⟩ _; subst hs; let A : Finset α := (Finset.univ.image h).filter (fun a => a ∈ U)
  let fib : α → Finset (Coord → Bool) := fun a => Finset.univ.filter (fun ω => h ω = a)
  have hset_eq : (h ⁻¹' U : Set (Coord → Bool)) = (A.biUnion fib : Finset (Coord → Bool)) := by
    ext ω; simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_biUnion, A, fib, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨fun hω => ⟨h ω, ⟨⟨ω, rfl⟩, hω⟩, rfl⟩, fun ⟨_, ⟨_, haU⟩, heq⟩ => heq ▸ haU⟩
  have hdisj : Set.PairwiseDisjoint (A : Set α) fib := fun a₁ _ a₂ _ hne => Finset.disjoint_left.mpr fun ω h1 h2 => hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  rw [hset_eq, setIntegral_prodMeasure_finset, setIntegral_prodMeasure_finset, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hatom a (Finset.mem_filter.mp ha).1, FiniteProductSpace.eventProb, Finset.sum_mul]; exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
/-- Exact cylinder average for one unread Boolean coordinate `c ∉ S` in `FiniteProductSpace`. -/
theorem sum_cylinder_unread_coord (P : FiniteProductSpace Coord (fun _ => Bool)) (S : Finset Coord) (vals : Coord → Bool) {c : Coord} (hc : c ∉ S) (φ : Bool → ℝ) :
    ∑ ω ∈ FiniteProductSpace.cylinder S vals, P.prob ω * φ (ω c) = P.eventProb (FiniteProductSpace.cylinder S vals) * (∑ s : Bool, P.margin c s * φ s) := by
  have hind : ∀ b : Bool,
      P.eventProb (FiniteProductSpace.cylinder S vals ∩ Finset.univ.filter (fun ω => ω c = b)) = P.eventProb (FiniteProductSpace.cylinder S vals) * P.margin c b := fun b => by
    rw [P.eventProb_cylinder_inter_unread S vals _ (fun ω₁ ω₂ heq => by simp [heq c hc])]
    congr 1
    have hcyl : Finset.univ.filter (fun ω : Coord → Bool => ω c = b) =
        FiniteProductSpace.cylinder ({c} : Finset Coord) (fun _ => b) := by
      ext ω; simp [FiniteProductSpace.cylinder]
    rw [hcyl, P.eventProb_cylinder]; simp
  have hpart : ∀ b : Bool,
      ∑ ω ∈ (FiniteProductSpace.cylinder S vals).filter (fun ω => ω c = b), P.prob ω * φ b = P.eventProb (FiniteProductSpace.cylinder S vals ∩ Finset.univ.filter (fun ω => ω c = b)) * φ b := fun b => by
    rw [FiniteProductSpace.eventProb, Finset.sum_mul]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext ω; simp [Finset.mem_inter, Finset.mem_filter]
  have hsplit : ∑ ω ∈ FiniteProductSpace.cylinder S vals, P.prob ω * φ (ω c) =
      (∑ ω ∈ (FiniteProductSpace.cylinder S vals).filter (fun ω => ω c = true), P.prob ω * φ true) +
      (∑ ω ∈ (FiniteProductSpace.cylinder S vals).filter (fun ω => ω c = false), P.prob ω * φ false) := by
    rw [← Finset.sum_filter_add_sum_filter_not (FiniteProductSpace.cylinder S vals) (fun ω => ω c = true)]; congr 1
    · exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
    · refine Finset.sum_congr (by ext ω; simp) fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2]
  rw [hsplit, hpart true, hpart false, hind true, hind false, Fintype.sum_bool]; ring
/-- Concrete non-repeating adaptive query process on `Coord → Bool` (zero sibling leakage). -/
structure AdaptiveQueryProcess (Coord : Type*) [Fintype Coord] [DecidableEq Coord]
    (State : Type*) where
  init : State
  nextCoord : State → Option Coord
  step : State → Coord → Bool → State
  readSet : State → Finset Coord
  readSet_init : readSet init = ∅
  nextCoord_fresh : ∀ st c, nextCoord st = some c → c ∉ readSet st
  readSet_step : ∀ st c b, readSet (step st c b) = insert c (readSet st)
namespace AdaptiveQueryProcess
variable {State : Type*}
/-- State after `k` adaptive steps on realization `ω`. -/
def run (proc : AdaptiveQueryProcess Coord State) : ℕ → (Coord → Bool) → State
  | 0, _ => proc.init
  | k + 1, ω =>
      let st := proc.run k ω
      match proc.nextCoord st with
      | none => st
      | some c => proc.step st c (ω c)
/-- Exact `k`-step query-reply transcript (`none` on stopped steps; `List.tail` drops step `k`). -/
def trans (proc : AdaptiveQueryProcess Coord State) : ℕ → (Coord → Bool) → List (Option (Coord × Bool))
  | 0, _ => []
  | k + 1, ω =>
      (match proc.nextCoord (proc.run k ω) with
      | none => none
      | some c => some (c, ω c)) :: proc.trans k ω
lemma trans_length_eq (proc : AdaptiveQueryProcess Coord State) :
    ∀ k ω, (proc.trans k ω).length = k
  | 0, _ => rfl
  | k + 1, ω => by simp [trans, proc.trans_length_eq k ω]
lemma trans_drop_sub_eq (proc : AdaptiveQueryProcess Coord State) {a b : ℕ} (hab : a ≤ b) (ω : Coord → Bool) :
    (proc.trans b ω).drop (b - a) = proc.trans a ω := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have hsub : k + 1 - a = (k - a) + 1 := by omega
    rw [hsub, trans, List.drop_succ_cons, ih]
/-- Natural filtration `ℱ_k = comap (trans k) ⊤` of the adaptive query process. -/
@[instance_reducible]
def filt (proc : AdaptiveQueryProcess Coord State) (k : ℕ) : MeasurableSpace (Coord → Bool) :=
  comapTop (proc.trans k)
lemma filt_mono (proc : AdaptiveQueryProcess Coord State) : Monotone proc.filt :=
  monotone_nat_of_le_succ fun k => comapTop_mono_of_factor (proc.trans k) (proc.trans (k + 1)) List.tail (fun _ => rfl)
lemma filt_le (proc : AdaptiveQueryProcess Coord State) (k : ℕ) :
    proc.filt k ≤ (inferInstance : MeasurableSpace (Coord → Bool)) :=
  comapTop_le_top (proc.trans k)
/-- Agreement on `readSet (run k ω)` preserves state, readSet, and exact `k`-step transcript. -/
theorem run_trans_eq_of_agree (proc : AdaptiveQueryProcess Coord State) :
    ∀ (k : ℕ) (ω ω' : Coord → Bool),
      (∀ i ∈ proc.readSet (proc.run k ω), ω' i = ω i) →
      proc.run k ω' = proc.run k ω ∧ proc.trans k ω' = proc.trans k ω
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, ω, ω', h => by
      have hsub : ∀ i ∈ proc.readSet (proc.run k ω), ω' i = ω i := fun i hi => by
        refine h i ?_
        simp only [run]
        cases hc : proc.nextCoord (proc.run k ω) with
        | none => exact hi
        | some c => rw [proc.readSet_step]; exact Finset.mem_insert_of_mem hi
      obtain ⟨hr, ht⟩ := proc.run_trans_eq_of_agree k ω ω' hsub; simp only [run, trans, hr, ht]
      cases hc : proc.nextCoord (proc.run k ω) with
      | none => exact ⟨rfl, rfl⟩
      | some c =>
        have hcmem : c ∈ proc.readSet (proc.run (k + 1) ω) := by simp only [run, hc, proc.readSet_step]; exact Finset.mem_insert_self c _
        simp [h c hcmem]
/-- Conversely, identical `k`-step transcript forces identical state and agreement on `readSet`. -/
theorem agree_of_trans_eq (proc : AdaptiveQueryProcess Coord State) :
    ∀ (k : ℕ) (ω ω' : Coord → Bool),
      proc.trans k ω' = proc.trans k ω →
      proc.run k ω' = proc.run k ω ∧ ∀ i ∈ proc.readSet (proc.run k ω), ω' i = ω i
  | 0, _, _, _ => ⟨rfl, fun _ hi => by simp [run, proc.readSet_init] at hi⟩
  | k + 1, ω, ω', h => by
      obtain ⟨hr, hag⟩ := proc.agree_of_trans_eq k ω ω' (congrArg List.tail h); have hhead := congrArg List.head? h; simp only [trans, hr, List.head?_cons, Option.some.injEq] at hhead; simp only [run, hr]
      cases hc : proc.nextCoord (proc.run k ω) with
      | none => exact ⟨rfl, hag⟩
      | some c =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq, true_and] at hhead; refine ⟨by dsimp only; rw [hhead], fun i hi => ?_⟩; rw [proc.readSet_step] at hi; rcases Finset.mem_insert.mp hi with rfl | hrest
        · exact hhead
        · exact hag i hrest
/-- **Exact Cylinder-Atom Theorem**: Every fiber `{ω' | trans k ω' = trans k ω}` is literally the product cylinder fixing `readSet (run k ω)`. -/
theorem trans_fiber_eq_cylinder (proc : AdaptiveQueryProcess Coord State) (k : ℕ) (ω : Coord → Bool) :
    Finset.univ.filter (fun ω' => proc.trans k ω' = proc.trans k ω) = FiniteProductSpace.cylinder (proc.readSet (proc.run k ω)) ω := by
  ext ω'; simp only [FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => (proc.agree_of_trans_eq k ω ω' h).2, fun h => (proc.run_trans_eq_of_agree k ω ω' h).2⟩
/-- State `run k` factors deterministically through `trans k` (hence `ℱ_k`-measurable). -/
def stateOfTrans (proc : AdaptiveQueryProcess Coord State) (k : ℕ) (l : List (Option (Coord × Bool))) : State :=
  open Classical in
  if h : ∃ ω : Coord → Bool, proc.trans k ω = l then proc.run k (Classical.choose h) else proc.init
lemma stateOfTrans_eq_run (proc : AdaptiveQueryProcess Coord State) (k : ℕ) (ω : Coord → Bool) :
    proc.stateOfTrans k (proc.trans k ω) = proc.run k ω := by
  classical
  have hex : ∃ ω' : Coord → Bool, proc.trans k ω' = proc.trans k ω := ⟨ω, rfl⟩; unfold stateOfTrans; rw [dite_eq_left hex]; exact (proc.agree_of_trans_eq k ω (Classical.choose hex) (Classical.choose_spec hex)).1
lemma stronglyMeasurable_run_comp {E : Type*} [TopologicalSpace E] (proc : AdaptiveQueryProcess Coord State) (k : ℕ) (f : State → E) :
    StronglyMeasurable[proc.filt k] (fun ω => f (proc.run k ω)) := by
  have heq : (fun ω => f (proc.run k ω)) = fun ω => f (proc.stateOfTrans k (proc.trans k ω)) := by funext ω; rw [proc.stateOfTrans_eq_run]
  rw [heq]; exact stronglyMeasurable_comapTop_comp (proc.trans k) (fun l => f (proc.stateOfTrans k l))
/-- Step observable evaluated on the active query bit `ω c`, or `0` once stopped. -/
def stepObs (proc : AdaptiveQueryProcess Coord State) (φ : State → Bool → ℝ) (k : ℕ) (ω : Coord → Bool) : ℝ :=
  match proc.nextCoord (proc.run k ω) with
  | none => 0
  | some c => φ (proc.run k ω) (ω c)
/-- **Master One-Step Adaptive Conditional Expectation Identity**: Under `prodMeasure P`, conditional on `ℱ_k = proc.filt k`, any step observable `φ (run k ω) (ω c)` has exact conditional expectation equal to the binary average over `P.margin c`. -/
theorem condExp_stepObs (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (k : ℕ) (φ : State → Bool → ℝ) :
    (prodMeasure P)[proc.stepObs φ k | proc.filt k] =ᵐ[prodMeasure P]
    (fun ω => match proc.nextCoord (proc.run k ω) with
      | none => 0
      | some c => ∑ s : Bool, P.margin c s * φ (proc.run k ω) s) := by
  let gVal : List (Option (Coord × Bool)) → ℝ := fun l =>
    match proc.nextCoord (proc.stateOfTrans k l) with
    | none => 0
    | some c => ∑ s : Bool, P.margin c s * φ (proc.stateOfTrans k l) s
  have hmain := condExp_comapTop_eq_of_atoms P (proc.trans k) (proc.stepObs φ k) gVal (by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨ω₀, _, rfl⟩; have hfib := proc.trans_fiber_eq_cylinder k ω₀
    have hrun_eq : ∀ ω ∈ Finset.univ.filter (fun ω' => proc.trans k ω' = proc.trans k ω₀),
        proc.run k ω = proc.run k ω₀ := fun ω hω =>
      (proc.agree_of_trans_eq k ω₀ ω (Finset.mem_filter.mp hω).2).1
    dsimp only [gVal]; rw [proc.stateOfTrans_eq_run]
    cases hc : proc.nextCoord (proc.run k ω₀) with
    | none =>
      rw [mul_zero]; exact Finset.sum_eq_zero fun ω hω => by simp [stepObs, hrun_eq ω hω, hc]
    | some c =>
      have hsum_eq : ∑ ω ∈ Finset.univ.filter (fun ω' => proc.trans k ω' = proc.trans k ω₀),
            P.prob ω * proc.stepObs φ k ω =
          ∑ ω ∈ FiniteProductSpace.cylinder (proc.readSet (proc.run k ω₀)) ω₀, P.prob ω * φ (proc.run k ω₀) (ω c) := by
        rw [← hfib]; exact Finset.sum_congr rfl fun ω hω => by simp [stepObs, hrun_eq ω hω, hc]
      rw [hsum_eq, hfib]
      exact sum_cylinder_unread_coord P (proc.readSet (proc.run k ω₀)) ω₀
        (proc.nextCoord_fresh _ c hc) (fun s => φ (proc.run k ω₀) s))
  filter_upwards [hmain] with ω hω
  simpa [filt, gVal, proc.stateOfTrans_eq_run] using hω

/-! ### Predictable Sub-Slot Hitting Times (for Extra Reversals Channel 2) -/
/-- Index `k < N` of the `m`-th step satisfying a state predicate `sel` (or `N` if `< m + 1` exist). -/
def nthSelectedSlot (proc : AdaptiveQueryProcess Coord State) (sel : State → Bool) (N : ℕ) (m : ℕ) (ω : Coord → Bool) : ℕ :=
  open Classical in
  if h : ∃ k < N, sel (proc.run k ω) = true ∧ ((Finset.range k).filter (fun j => sel (proc.run j ω) = true)).card = m
  then Nat.find h else N
lemma nthSelectedSlot_le (proc : AdaptiveQueryProcess Coord State) (sel : State → Bool) (N m : ℕ) (ω : Coord → Bool) : proc.nthSelectedSlot sel N m ω ≤ N := by
  classical
  unfold nthSelectedSlot
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl
lemma nthSelectedSlot_spec_of_lt (proc : AdaptiveQueryProcess Coord State) (sel : State → Bool) (N m : ℕ) (ω : Coord → Bool) (hlt : proc.nthSelectedSlot sel N m ω < N) :
    sel (proc.run (proc.nthSelectedSlot sel N m ω) ω) = true ∧
    ((Finset.range (proc.nthSelectedSlot sel N m ω)).filter (fun j => sel (proc.run j ω) = true)).card = m := by
  classical
  unfold nthSelectedSlot at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Nat.find_spec h).2
  · exact absurd hlt (lt_irrefl N)
lemma nthSelectedSlot_eq_of_trans_eq (proc : AdaptiveQueryProcess Coord State) (sel : State → Bool) (N m : ℕ) (ω ω' : Coord → Bool) (ht : proc.trans (proc.nthSelectedSlot sel N m ω) ω' = proc.trans (proc.nthSelectedSlot sel N m ω) ω) :
    proc.nthSelectedSlot sel N m ω' = proc.nthSelectedSlot sel N m ω := by
  classical
  set k := proc.nthSelectedSlot sel N m ω
  have hrun_le : ∀ j ≤ k, proc.run j ω' = proc.run j ω := fun j hj => by
    have htj : proc.trans j ω' = proc.trans j ω := by have := congrArg (List.drop (k - j)) ht; rwa [proc.trans_drop_sub_eq hj ω', proc.trans_drop_sub_eq hj ω] at this
    exact (proc.agree_of_trans_eq j ω ω' htj).1
  have hcnt_eq : ∀ j ≤ k,
      ((Finset.range j).filter (fun i => sel (proc.run i ω') = true)).card =
      ((Finset.range j).filter (fun i => sel (proc.run i ω) = true)).card := fun j hj => by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; exact and_congr_right fun hi => by rw [hrun_le i (hi.le.trans hj)]
  by_cases hkN : k < N
  · obtain ⟨hsel_k, hcnt_k⟩ := proc.nthSelectedSlot_spec_of_lt sel N m ω hkN
    have hex' : ∃ j < N, sel (proc.run j ω') = true ∧
        ((Finset.range j).filter (fun i => sel (proc.run i ω') = true)).card = m :=
      ⟨k, hkN, by rw [hrun_le k le_rfl]; exact hsel_k, by rw [hcnt_eq k le_rfl]; exact hcnt_k⟩
    unfold nthSelectedSlot; rw [dite_eq_left hex']
    refine le_antisymm (Nat.find_min' hex' ⟨hkN, by rw [hrun_le k le_rfl]; exact hsel_k, by rw [hcnt_eq k le_rfl]; exact hcnt_k⟩) ?_
    by_contra hlt; push Not at hlt
    obtain ⟨_, hj_sel, hj_cnt⟩ := Nat.find_spec hex'; rw [hrun_le _ hlt.le] at hj_sel; rw [hcnt_eq _ hlt.le] at hj_cnt
    have hlt_card : ((Finset.range (Nat.find hex')).filter (fun i => sel (proc.run i ω) = true)).card <
        ((Finset.range k).filter (fun i => sel (proc.run i ω) = true)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        exact ⟨lt_trans hi.1 hlt, hi.2⟩, fun heq => ?_⟩)
      have hmem : Nat.find hex' ∈ (Finset.range k).filter (fun i => sel (proc.run i ω) = true) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hj_sel⟩; rw [← heq] at hmem; exact (lt_irrefl _) (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
    exact ne_of_lt hlt_card (hj_cnt.trans hcnt_k.symm)
  · have hk_eq : k = N := le_antisymm (proc.nthSelectedSlot_le sel N m ω) (Nat.le_of_not_lt hkN)
    have hno : ¬ ∃ j < N, sel (proc.run j ω) = true ∧
        ((Finset.range j).filter (fun i => sel (proc.run i ω) = true)).card = m := fun hex =>
      hkN (by change proc.nthSelectedSlot sel N m ω < N; unfold nthSelectedSlot; rw [dite_eq_left hex]; exact (Nat.find_spec hex).1)
    have hno' : ¬ ∃ j < N, sel (proc.run j ω') = true ∧
        ((Finset.range j).filter (fun i => sel (proc.run i ω') = true)).card = m := by
      rintro ⟨j, hjN, hjs, hjc⟩; exact hno ⟨j, hjN, by rwa [hrun_le j (by omega)] at hjs, by rwa [hcnt_eq j (by omega)] at hjc⟩
    unfold nthSelectedSlot; rw [dite_eq_right hno', hk_eq]
lemma nthSelectedSlot_strictMono_lt (proc : AdaptiveQueryProcess Coord State) (sel : State → Bool) (N m : ℕ) (ω : Coord → Bool) :
    proc.nthSelectedSlot sel N m ω ≤ proc.nthSelectedSlot sel N (m + 1) ω ∧
    (proc.nthSelectedSlot sel N (m + 1) ω < N → proc.nthSelectedSlot sel N m ω < proc.nthSelectedSlot sel N (m + 1) ω) := by
  classical
  set k₁ := proc.nthSelectedSlot sel N (m + 1) ω
  by_cases hk1 : k₁ < N
  · obtain ⟨_, hcnt1⟩ := proc.nthSelectedSlot_spec_of_lt sel N (m + 1) ω hk1; let S := (Finset.range k₁).filter (fun j => sel (proc.run j ω) = true)
    have hSne : S.Nonempty := Finset.card_pos.mp (by change S.card > 0; rw [show S.card = m + 1 from hcnt1]; omega); let j₀ := S.max' hSne; have hj₀_mem : j₀ ∈ S := Finset.max'_mem S hSne; have hj₀_lt : j₀ < k₁ := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1
    have hj₀_sel : sel (proc.run j₀ ω) = true := (Finset.mem_filter.mp hj₀_mem).2
    have hsub_eq : (Finset.range j₀).filter (fun j => sel (proc.run j ω) = true) = S.erase j₀ := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]; exact ⟨fun ⟨hjj, hjs⟩ => ⟨hjj.ne, lt_trans hjj hj₀_lt, hjs⟩, fun ⟨hne, hjk, hjs⟩ => ⟨lt_of_le_of_ne (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hjs⟩)) hne, hjs⟩⟩
    have hj₀_cnt : ((Finset.range j₀).filter (fun j => sel (proc.run j ω) = true)).card = m := by rw [hsub_eq, Finset.card_erase_of_mem hj₀_mem, hcnt1]; omega
    have hex0 : ∃ j < N, sel (proc.run j ω) = true ∧
        ((Finset.range j).filter (fun i => sel (proc.run i ω) = true)).card = m :=
      ⟨j₀, lt_trans hj₀_lt hk1, hj₀_sel, hj₀_cnt⟩
    have hk0_le : proc.nthSelectedSlot sel N m ω ≤ j₀ := by unfold nthSelectedSlot; rw [dite_eq_left hex0]; exact Nat.find_min' hex0 ⟨lt_trans hj₀_lt hk1, hj₀_sel, hj₀_cnt⟩
    exact ⟨hk0_le.trans hj₀_lt.le, fun _ => lt_of_le_of_lt hk0_le hj₀_lt⟩
  · have hk1_eq : k₁ = N := le_antisymm (proc.nthSelectedSlot_le sel N (m + 1) ω) (Nat.le_of_not_lt hk1); exact ⟨hk1_eq ▸ proc.nthSelectedSlot_le sel N m ω, fun h => absurd h hk1⟩
/-- Stopped transcript at the `m`-th selected slot `τ_m`. -/
def stoppedTrans (proc : AdaptiveQueryProcess Coord State) (sel : State → Bool) (N m : ℕ) (ω : Coord → Bool) : List (Option (Coord × Bool)) :=
  proc.trans (proc.nthSelectedSlot sel N m ω) ω
/-- Stopped filtration `𝒢_m = comap (stoppedTrans m) ⊤` for predictable sub-slots. -/
@[instance_reducible]
def stoppedFilt (proc : AdaptiveQueryProcess Coord State) (sel : State → Bool) (N m : ℕ) :
    MeasurableSpace (Coord → Bool) :=
  comapTop (proc.stoppedTrans sel N m)
private lemma stoppedTrans_eq_imp {proc : AdaptiveQueryProcess Coord State} {sel : State → Bool} {N m : ℕ} {ω ω' : Coord → Bool} (hst : proc.stoppedTrans sel N m ω' = proc.stoppedTrans sel N m ω) :
    proc.nthSelectedSlot sel N m ω' = proc.nthSelectedSlot sel N m ω ∧
    proc.trans (proc.nthSelectedSlot sel N m ω) ω' = proc.trans (proc.nthSelectedSlot sel N m ω) ω ∧
    proc.run (proc.nthSelectedSlot sel N m ω) ω' = proc.run (proc.nthSelectedSlot sel N m ω) ω := by
  have hlen : proc.nthSelectedSlot sel N m ω' = proc.nthSelectedSlot sel N m ω := by have := congrArg List.length hst; simpa [stoppedTrans, proc.trans_length_eq] using this
  have htr : proc.trans (proc.nthSelectedSlot sel N m ω) ω' = proc.trans (proc.nthSelectedSlot sel N m ω) ω := by simpa [stoppedTrans, hlen] using hst
  exact ⟨hlen, htr, (proc.agree_of_trans_eq _ ω ω' htr).1⟩
lemma stoppedFilt_mono (proc : AdaptiveQueryProcess Coord State) (sel : State → Bool) (N : ℕ) :
    Monotone (proc.stoppedFilt sel N) := by
  refine monotone_nat_of_le_succ fun m => ?_
  classical
  let proj : List (Option (Coord × Bool)) → List (Option (Coord × Bool)) := fun l =>
    if h : ∃ ω : Coord → Bool, proc.stoppedTrans sel N (m + 1) ω = l
    then proc.stoppedTrans sel N m (Classical.choose h) else []
  refine comapTop_mono_of_factor _ _ proj fun ω => ?_
  have hex : ∃ ω' : Coord → Bool, proc.stoppedTrans sel N (m + 1) ω' = proc.stoppedTrans sel N (m + 1) ω := ⟨ω, rfl⟩; dsimp only [proj]; rw [dite_eq_left hex]; obtain ⟨_, htr', _⟩ := stoppedTrans_eq_imp (Classical.choose_spec hex)
  have hle := (proc.nthSelectedSlot_strictMono_lt sel N m ω).1
  have htm : proc.trans (proc.nthSelectedSlot sel N m ω) (Classical.choose hex) =
      proc.trans (proc.nthSelectedSlot sel N m ω) ω := by
    have := congrArg (List.drop (proc.nthSelectedSlot sel N (m + 1) ω - proc.nthSelectedSlot sel N m ω)) htr'; rwa [proc.trans_drop_sub_eq hle _, proc.trans_drop_sub_eq hle ω] at this
  have hm := proc.nthSelectedSlot_eq_of_trans_eq sel N m ω _ htm; change proc.trans (proc.nthSelectedSlot sel N m (Classical.choose hex)) (Classical.choose hex) = proc.trans (proc.nthSelectedSlot sel N m ω) ω; rw [hm]; exact htm
/-- Reversal indicator at the `m`-th selected slot (0 if fewer than `m + 1` selected slots occur before `N`). -/
def slotRevInd (proc : AdaptiveQueryProcess Coord State) (sel : State → Bool) (N : ℕ) (isRev : State → Bool → Bool) (m : ℕ) (ω : Coord → Bool) : ℝ :=
  let k := proc.nthSelectedSlot sel N m ω
  if k < N then
    match proc.nextCoord (proc.run k ω) with
    | none => 0
    | some c => if isRev (proc.run k ω) (ω c) then 1 else 0
  else 0
/-- **Stopped Sub-Filtration Reversal-Count Tail**: Over the first `N_slots` predictably selected slots (`sel`), if each active slot has reversal probability `≤ p`, then `μ {ω | M ≤ ∑_{m < N_slots} slotRevInd m ω} ≤ exp((e - 1) N_slots p - M)`. -/
theorem selected_slots_reversal_tail (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (sel : State → Bool) (N N_slots : ℕ) (isRev : State → Bool → Bool) {p M : ℝ} (hp : 0 ≤ p)
    (hprob : ∀ st c, sel st = true → proc.nextCoord st = some c → ∑ s : Bool, P.margin c s * (if isRev st s then (1 : ℝ) else 0) ≤ p) :
    prodMeasure P {ω | M ≤ ∑ m ∈ Finset.range N_slots, proc.slotRevInd sel N isRev m ω} ≤ ENNReal.ofReal (Real.exp ((Real.exp 1 - 1) * (N_slots : ℝ) * p - M)) := by
  classical
  have hcond : ∀ m < N_slots, ∀ᵐ ω ∂(prodMeasure P),
      (prodMeasure P)[proc.slotRevInd sel N isRev m | proc.stoppedFilt sel N m] ω ≤ p := by
    intro m _
    let stOf : List (Option (Coord × Bool)) → State := fun l =>
      if h : ∃ ω : Coord → Bool, proc.stoppedTrans sel N m ω = l
      then proc.run (proc.nthSelectedSlot sel N m (Classical.choose h)) (Classical.choose h)
      else proc.init
    let gVal : List (Option (Coord × Bool)) → ℝ := fun l =>
      if l.length < N then
        match proc.nextCoord (stOf l) with
        | none => 0
        | some c => ∑ s : Bool, P.margin c s * (if isRev (stOf l) s then (1 : ℝ) else 0)
      else 0
    have hstOf_eq : ∀ ω₀, stOf (proc.stoppedTrans sel N m ω₀) =
        proc.run (proc.nthSelectedSlot sel N m ω₀) ω₀ := fun ω₀ => by
      have hex : ∃ ω', proc.stoppedTrans sel N m ω' = proc.stoppedTrans sel N m ω₀ := ⟨ω₀, rfl⟩; dsimp only [stOf]; rw [dite_eq_left hex]; obtain ⟨hl, _, hr⟩ := stoppedTrans_eq_imp (Classical.choose_spec hex); rw [hl]; exact hr
    have hce := condExp_comapTop_eq_of_atoms P (proc.stoppedTrans sel N m)
      (proc.slotRevInd sel N isRev m) gVal (by
        intro a ha; rcases Finset.mem_image.mp ha with ⟨ω₀, _, rfl⟩; set k := proc.nthSelectedSlot sel N m ω₀
        have hfib : Finset.univ.filter (fun ω' => proc.stoppedTrans sel N m ω' = proc.stoppedTrans sel N m ω₀) =
            FiniteProductSpace.cylinder (proc.readSet (proc.run k ω₀)) ω₀ := by
          ext ω'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, FiniteProductSpace.cylinder]
          exact ⟨fun h => (proc.agree_of_trans_eq k ω₀ ω' (stoppedTrans_eq_imp h).2.1).2, fun h => by have htr := (proc.run_trans_eq_of_agree k ω₀ ω' h).2; simpa [stoppedTrans, proc.nthSelectedSlot_eq_of_trans_eq sel N m ω₀ ω' htr] using htr⟩
        dsimp only [gVal]; rw [hstOf_eq ω₀]; have hlen_eq : (proc.stoppedTrans sel N m ω₀).length = k := proc.trans_length_eq k ω₀
        by_cases hkN : k < N
        · have hlt' : (proc.stoppedTrans sel N m ω₀).length < N := hlen_eq ▸ hkN; rw [ite_eq_left hlt']
          cases hc : proc.nextCoord (proc.run k ω₀) with
          | none =>
            rw [mul_zero]; exact Finset.sum_eq_zero fun ω hω => by obtain ⟨hkω, _, hrω⟩ := stoppedTrans_eq_imp (Finset.mem_filter.mp hω).2; unfold slotRevInd; dsimp only; rw [hkω, ite_eq_left hkN, hrω, hc, mul_zero]
          | some c =>
            have hsum_eq : ∑ ω ∈ Finset.univ.filter (fun ω' => proc.stoppedTrans sel N m ω' = proc.stoppedTrans sel N m ω₀),
                  P.prob ω * proc.slotRevInd sel N isRev m ω =
                ∑ ω ∈ FiniteProductSpace.cylinder (proc.readSet (proc.run k ω₀)) ω₀, P.prob ω * (if isRev (proc.run k ω₀) (ω c) then (1 : ℝ) else 0) := by
              rw [← hfib]; exact Finset.sum_congr rfl fun ω hω => by obtain ⟨hkω, _, hrω⟩ := stoppedTrans_eq_imp (Finset.mem_filter.mp hω).2; unfold slotRevInd; dsimp only; rw [hkω, ite_eq_left hkN, hrω, hc]
            rw [hsum_eq, hfib]; exact sum_cylinder_unread_coord P (proc.readSet (proc.run k ω₀)) ω₀ (proc.nextCoord_fresh _ c hc) (fun s => if isRev (proc.run k ω₀) s then (1 : ℝ) else 0)
        · have hge' : ¬ (proc.stoppedTrans sel N m ω₀).length < N := hlen_eq ▸ hkN; rw [ite_eq_right hge', mul_zero]
          exact Finset.sum_eq_zero fun ω hω => by
            obtain ⟨hkω, _, _⟩ := stoppedTrans_eq_imp (Finset.mem_filter.mp hω).2
            unfold slotRevInd; dsimp only; rw [hkω, ite_eq_right hkN, mul_zero])
    filter_upwards [hce] with ω hω
    change (prodMeasure P)[proc.slotRevInd sel N isRev m | comapTop (proc.stoppedTrans sel N m)] ω ≤ p; rw [hω]; dsimp only [gVal]; rw [hstOf_eq ω]; have hlen_eq : (proc.stoppedTrans sel N m ω).length = proc.nthSelectedSlot sel N m ω := proc.trans_length_eq _ ω
    by_cases hkN : proc.nthSelectedSlot sel N m ω < N
    · rw [ite_eq_left (hlen_eq ▸ hkN)]
      cases hc : proc.nextCoord (proc.run (proc.nthSelectedSlot sel N m ω) ω) with
      | none => exact hp
      | some c => exact hprob _ c (proc.nthSelectedSlot_spec_of_lt sel N m ω hkN).1 hc
    · rw [ite_eq_right (hlen_eq ▸ hkN)]; exact hp
  have hind_meas : ∀ m < N_slots,
      StronglyMeasurable[proc.stoppedFilt sel N (m + 1)] (proc.slotRevInd sel N isRev m) := by
    intro m _
    let fVal : List (Option (Coord × Bool)) → ℝ := fun l =>
      if h : ∃ ω : Coord → Bool, proc.stoppedTrans sel N (m + 1) ω = l
      then proc.slotRevInd sel N isRev m (Classical.choose h) else 0
    have heq : proc.slotRevInd sel N isRev m = fun ω => fVal (proc.stoppedTrans sel N (m + 1) ω) := by
      funext ω; have hex : ∃ ω', proc.stoppedTrans sel N (m + 1) ω' = proc.stoppedTrans sel N (m + 1) ω := ⟨ω, rfl⟩; dsimp only [fVal]; rw [dite_eq_left hex]; set ω' := Classical.choose hex; obtain ⟨_, htr1, _⟩ := stoppedTrans_eq_imp (Classical.choose_spec hex)
      have hle := (proc.nthSelectedSlot_strictMono_lt sel N m ω).1
      have htr0 : proc.trans (proc.nthSelectedSlot sel N m ω) ω' =
          proc.trans (proc.nthSelectedSlot sel N m ω) ω := by
        have := congrArg (List.drop (proc.nthSelectedSlot sel N (m + 1) ω - proc.nthSelectedSlot sel N m ω)) htr1; rwa [proc.trans_drop_sub_eq hle ω', proc.trans_drop_sub_eq hle ω] at this
      have hlen0 := proc.nthSelectedSlot_eq_of_trans_eq sel N m ω ω' htr0; have hrun0 := (proc.agree_of_trans_eq _ ω ω' htr0).1; set k := proc.nthSelectedSlot sel N m ω
      by_cases hkN : k < N
      · have hsucc_le : k + 1 ≤ proc.nthSelectedSlot sel N (m + 1) ω := by
          by_cases hk1 : proc.nthSelectedSlot sel N (m + 1) ω < N
          · exact Nat.succ_le_of_lt ((proc.nthSelectedSlot_strictMono_lt sel N m ω).2 hk1)
          · have : proc.nthSelectedSlot sel N (m + 1) ω = N :=
              le_antisymm (proc.nthSelectedSlot_le sel N (m + 1) ω) (Nat.le_of_not_lt hk1)
            omega
        have htr_succ : proc.trans (k + 1) ω' = proc.trans (k + 1) ω := by have := congrArg (List.drop (proc.nthSelectedSlot sel N (m + 1) ω - (k + 1))) htr1; rwa [proc.trans_drop_sub_eq hsucc_le ω', proc.trans_drop_sub_eq hsucc_le ω] at this
        have hhead := congrArg List.head? htr_succ; simp only [trans, hrun0, List.head?_cons, Option.some.injEq] at hhead; unfold slotRevInd; dsimp only; rw [hlen0, ite_eq_left hkN, ite_eq_left hkN, hrun0]
        cases hc : proc.nextCoord (proc.run k ω) with
        | none => rfl
        | some c =>
          simp only [hc, Option.some.injEq, Prod.mk.injEq, true_and] at hhead; dsimp only; rw [hhead]
      · unfold slotRevInd; dsimp only; rw [hlen0, ite_eq_right hkN, ite_eq_right hkN]
    rw [heq]; exact stronglyMeasurable_comapTop_comp (proc.stoppedTrans sel N (m + 1)) fVal
  exact (reversal_count_mgf_and_tail (proc.stoppedFilt sel N) (proc.stoppedFilt_mono sel N)
    N_slots (fun k _ => comapTop_le_top _) (proc.slotRevInd sel N isRev) hind_meas
    (fun m _ ω => by
      unfold slotRevInd; dsimp only
      split_ifs
      · cases proc.nextCoord (proc.run (proc.nthSelectedSlot sel N m ω) ω) with
        | none => norm_num
        | some c => dsimp only; split_ifs <;> norm_num
      · norm_num) hcond).2

/-! ### Unified Raw-Increment Centering & Direct Pinelis `ℓ²`/`ℓ⁴`/`HS`/`ℂ` Wrappers -/
/-- Stepwise conditional expectation of a complex vector observable on `AdaptiveQueryProcess`. -/
def stepMeanVec {ι : Type*} (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (raw : State → Bool → (ι → ℂ)) (st : State) : ι → ℂ :=
  match proc.nextCoord st with
  | none => 0
  | some c => fun i => ∑ s : Bool, (P.margin c s : ℂ) * raw st s i
/-- Centered vector martingale built from a raw adaptive step observable `raw st (ω c)`. -/
def centeredMartVec {ι : Type*} (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (raw : State → Bool → (ι → ℂ)) :
    ℕ → (Coord → Bool) → (ι → ℂ)
  | 0, _ => 0
  | k + 1, ω =>
      let st := proc.run k ω
      let inc : ι → ℂ := match proc.nextCoord st with
        | none => 0
        | some c => raw st (ω c) - proc.stepMeanVec P raw st
      proc.centeredMartVec P raw k ω + inc
lemma centeredMartVec_step_eq {ι : Type*} (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (raw : State → Bool → (ι → ℂ)) (k : ℕ) (ω : Coord → Bool) :
    proc.centeredMartVec P raw (k + 1) ω - proc.centeredMartVec P raw k ω =
      match proc.nextCoord (proc.run k ω) with
      | none => 0
      | some c => raw (proc.run k ω) (ω c) - proc.stepMeanVec P raw (proc.run k ω) := by
  simp [centeredMartVec]
private lemma centeredMartVec_stronglyMeasurable {ι : Type*} [Fintype ι] (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (raw : State → Bool → (ι → ℂ)) :
    ∀ k, StronglyMeasurable[proc.filt k] (proc.centeredMartVec P raw k) := by
  intro k; classical
  let valOf : List (Option (Coord × Bool)) → (ι → ℂ) := fun l => if h : ∃ ω : Coord → Bool, proc.trans k ω = l then proc.centeredMartVec P raw k (Classical.choose h) else 0
  have hfac : ∀ j (ω₁ ω₂ : Coord → Bool), proc.trans j ω₁ = proc.trans j ω₂ →
      proc.centeredMartVec P raw j ω₁ = proc.centeredMartVec P raw j ω₂ := by
    intro j; induction j with
    | zero => intros; rfl
    | succ j ih =>
      intro ω₁ ω₂ h; have ht := congrArg List.tail h; have hh := congrArg List.head? h; have hr := (proc.agree_of_trans_eq j ω₂ ω₁ ht).1; simp only [trans, hr, List.head?_cons, Option.some.injEq] at hh; simp only [centeredMartVec, ih ω₁ ω₂ ht, hr]
      cases hc : proc.nextCoord (proc.run j ω₂) with
      | none => rfl
      | some c =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq, true_and] at hh; dsimp only; rw [hh]
  have heq : proc.centeredMartVec P raw k = fun ω => valOf (proc.trans k ω) := by funext ω; have hex : ∃ ω' : Coord → Bool, proc.trans k ω' = proc.trans k ω := ⟨ω, rfl⟩; dsimp only [valOf]; rw [dite_eq_left hex]; exact (hfac k _ ω (Classical.choose_spec hex)).symm
  rw [heq]; exact stronglyMeasurable_comapTop_comp (proc.trans k) valOf
private lemma centeredMartVec_martingale {ι : Type*} (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (raw : State → Bool → (ι → ℂ)) (k : ℕ) (i : ι) :
    (prodMeasure P)[fun ω => (proc.centeredMartVec P raw (k + 1) ω i - proc.centeredMartVec P raw k ω i).re | proc.filt k] =ᵐ[prodMeasure P] 0 ∧ (prodMeasure P)[fun ω => (proc.centeredMartVec P raw (k + 1) ω i - proc.centeredMartVec P raw k ω i).im | proc.filt k] =ᵐ[prodMeasure P] 0 := by
  have hre : (fun ω => (proc.centeredMartVec P raw (k + 1) ω i - proc.centeredMartVec P raw k ω i).re) =
      proc.stepObs (fun st s => (raw st s i - proc.stepMeanVec P raw st i).re) k := by
    funext ω; have h := congrFun (proc.centeredMartVec_step_eq P raw k ω) i; simp only [Pi.sub_apply] at h; rw [h]; unfold stepObs
    cases proc.nextCoord (proc.run k ω) <;> simp
  have him : (fun ω => (proc.centeredMartVec P raw (k + 1) ω i - proc.centeredMartVec P raw k ω i).im) =
      proc.stepObs (fun st s => (raw st s i - proc.stepMeanVec P raw st i).im) k := by
    funext ω; have h := congrFun (proc.centeredMartVec_step_eq P raw k ω) i; simp only [Pi.sub_apply] at h; rw [h]; unfold stepObs
    cases proc.nextCoord (proc.run k ω) <;> simp
  constructor
  · rw [hre]
    filter_upwards [proc.condExp_stepObs P k (fun st s => (raw st s i - proc.stepMeanVec P raw st i).re)] with ω hω
    rw [hω]; simp only [Pi.zero_apply]
    cases hc : proc.nextCoord (proc.run k ω) with
    | none => rfl
    | some c =>
      simp only [stepMeanVec, hc, Complex.sub_re, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        P.margin_sum_one c, one_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
  · rw [him]
    filter_upwards [proc.condExp_stepObs P k (fun st s => (raw st s i - proc.stepMeanVec P raw st i).im)] with ω hω
    rw [hω]; simp only [Pi.zero_apply]
    cases hc : proc.nextCoord (proc.run k ω) with
    | none => rfl
    | some c =>
      simp only [stepMeanVec, hc, Complex.sub_im, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        P.margin_sum_one c, one_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      ring
/-- Generic centering jump & second-moment helper for any seminorm `ν` on `ι → ℂ`. -/
private lemma centered_seminorm_jump_and_var {ι : Type*} (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (raw : State → Bool → (ι → ℂ))
    (ν : (ι → ℂ) → ℝ) (hν0 : ν 0 = 0) (hν_nn : ∀ x, 0 ≤ ν x) (hν_neg : ∀ x, ν (-x) = ν x) (hν_add : ∀ x y, ν (x + y) ≤ ν x + ν y) (hν_smul : ∀ (a : ℝ), 0 ≤ a → ∀ x, ν ((a : ℂ) • x) = a * ν x) (vState : State → ℝ) {D₀ : ℝ} (hD₀ : 0 ≤ D₀) (hv_nn : ∀ st, 0 ≤ vState st)
    (k : ℕ) (hjump : ∀ ω c s, proc.nextCoord (proc.run k ω) = some c → ν (raw (proc.run k ω) s) ≤ D₀) (hvar : ∀ ω c, proc.nextCoord (proc.run k ω) = some c → ∑ s : Bool, P.margin c s * (ν (raw (proc.run k ω) s)) ^ 2 ≤ vState (proc.run k ω)) :
    (∀ ω, ν (proc.centeredMartVec P raw (k + 1) ω - proc.centeredMartVec P raw k ω) ≤ 2 * D₀) ∧
    (∀ᵐ ω ∂(prodMeasure P), (prodMeasure P)[fun ω =>
      (ν (proc.centeredMartVec P raw (k + 1) ω - proc.centeredMartVec P raw k ω)) ^ 2 | proc.filt k] ω ≤
        4 * vState (proc.run k ω)) := by
  have hconv : ∀ (w : Bool → ℝ) (v : Bool → ι → ℂ), (∀ s, 0 ≤ w s) →
      ν (fun i => ∑ s : Bool, (w s : ℂ) * v s i) ≤ ∑ s : Bool, w s * ν (v s) := fun w v hw => by
    have heq : (fun i => ∑ s : Bool, (w s : ℂ) * v s i) =
        ((w true : ℂ) • v true) + ((w false : ℂ) • v false) := by
      funext i; rw [Fintype.sum_bool]; simp
    rw [heq, Fintype.sum_bool]; exact (hν_add _ _).trans (by rw [hν_smul _ (hw true), hν_smul _ (hw false)])
  have hsub_le : ∀ x y, ν (x - y) ≤ ν x + ν y := fun x y => by rw [sub_eq_add_neg]; exact (hν_add x (-y)).trans (by rw [hν_neg])
  constructor
  · intro ω; rw [proc.centeredMartVec_step_eq]
    cases hc : proc.nextCoord (proc.run k ω) with
    | none => rw [hν0]; linarith
    | some c =>
      have hmean : ν (proc.stepMeanVec P raw (proc.run k ω)) ≤ D₀ := by
        simp only [stepMeanVec, hc]
        calc ν _ ≤ ∑ s : Bool, P.margin c s * ν (raw (proc.run k ω) s) :=
              hconv (P.margin c) _ (P.margin_nonneg c)
          _ ≤ ∑ s : Bool, P.margin c s * D₀ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hjump ω c s hc) (P.margin_nonneg c s)
          _ = D₀ := by rw [← Finset.sum_mul, P.margin_sum_one c, one_mul]
      linarith [hsub_le (raw (proc.run k ω) (ω c)) (proc.stepMeanVec P raw (proc.run k ω)), hjump ω c (ω c) hc]
  · have heq : (fun ω => (ν (proc.centeredMartVec P raw (k + 1) ω - proc.centeredMartVec P raw k ω)) ^ 2) =
        proc.stepObs (fun st s => (ν (raw st s - proc.stepMeanVec P raw st)) ^ 2) k := by
      funext ω; rw [proc.centeredMartVec_step_eq]; unfold stepObs
      cases proc.nextCoord (proc.run k ω) <;> simp [hν0]
    rw [heq]
    filter_upwards [proc.condExp_stepObs P k (fun st s => (ν (raw st s - proc.stepMeanVec P raw st)) ^ 2)] with ω hω
    rw [hω]
    cases hc : proc.nextCoord (proc.run k ω) with
    | none => exact mul_nonneg (by norm_num) (hv_nn _)
    | some c =>
      have hmean_sq : (ν (proc.stepMeanVec P raw (proc.run k ω))) ^ 2 ≤
          ∑ s : Bool, P.margin c s * (ν (raw (proc.run k ω) s)) ^ 2 := by
        simp only [stepMeanVec, hc]; have hcs := real_sum_mul_sq_le Finset.univ (fun s : Bool => Real.sqrt (P.margin c s)) (fun s : Bool => Real.sqrt (P.margin c s) * ν (raw (proc.run k ω) s))
        have h1 : ∑ s : Bool, (Real.sqrt (P.margin c s)) ^ 2 = 1 := by simpa [Real.sq_sqrt (P.margin_nonneg c _)] using P.margin_sum_one c
        have h2 : ∑ s : Bool, (Real.sqrt (P.margin c s) * ν (raw (proc.run k ω) s)) ^ 2 =
            ∑ s : Bool, P.margin c s * (ν (raw (proc.run k ω) s)) ^ 2 :=
          Finset.sum_congr rfl fun s _ => by rw [mul_pow, Real.sq_sqrt (P.margin_nonneg c s)]
        have h3 : ∑ s : Bool, Real.sqrt (P.margin c s) * (Real.sqrt (P.margin c s) * ν (raw (proc.run k ω) s)) =
            ∑ s : Bool, P.margin c s * ν (raw (proc.run k ω) s) :=
          Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, Real.mul_self_sqrt (P.margin_nonneg c s)]
        rw [h1, h2, h3, one_mul] at hcs; exact (pow_le_pow_left₀ (hν_nn _) (hconv (P.margin c) _ (P.margin_nonneg c)) 2).trans hcs
      have hpt : ∀ s : Bool, (ν (raw (proc.run k ω) s - proc.stepMeanVec P raw (proc.run k ω))) ^ 2 ≤
          2 * (ν (raw (proc.run k ω) s)) ^ 2 + 2 * (ν (proc.stepMeanVec P raw (proc.run k ω))) ^ 2 := fun s => by
        have hsq := pow_le_pow_left₀ (hν_nn _) (hsub_le (raw (proc.run k ω) s) (proc.stepMeanVec P raw (proc.run k ω))) 2; nlinarith [sq_nonneg (ν (raw (proc.run k ω) s) - ν (proc.stepMeanVec P raw (proc.run k ω)))]
      calc ∑ s : Bool, P.margin c s * (ν (raw (proc.run k ω) s - proc.stepMeanVec P raw (proc.run k ω))) ^ 2
          ≤ ∑ s : Bool, P.margin c s * (2 * (ν (raw (proc.run k ω) s)) ^ 2 +
              2 * (ν (proc.stepMeanVec P raw (proc.run k ω))) ^ 2) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (P.margin_nonneg c s)
        _ = 2 * (∑ s : Bool, P.margin c s * (ν (raw (proc.run k ω) s)) ^ 2) +
              2 * (ν (proc.stepMeanVec P raw (proc.run k ω))) ^ 2 := by
            have hrw : ∀ s : Bool, P.margin c s * (2 * (ν (raw (proc.run k ω) s)) ^ 2 +
                2 * (ν (proc.stepMeanVec P raw (proc.run k ω))) ^ 2) =
                2 * (P.margin c s * (ν (raw (proc.run k ω) s)) ^ 2) +
                P.margin c s * (2 * (ν (proc.stepMeanVec P raw (proc.run k ω))) ^ 2) := fun _ => by ring
            simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P.margin_sum_one c, one_mul]
        _ ≤ 4 * (∑ s : Bool, P.margin c s * (ν (raw (proc.run k ω) s)) ^ 2) := by linarith
        _ ≤ 4 * vState (proc.run k ω) := mul_le_mul_of_nonneg_left (hvar ω c hc) (by norm_num)
private lemma lpNorm2_smul_nonneg {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 ≤ a) (x : ι → ℂ) :
    lpNorm2 ((a : ℂ) • x) = a * lpNorm2 x := by
  unfold lpNorm2
  have h2 : ∑ i : ι, ‖((a : ℂ) • x) i‖ ^ 2 = a ^ 2 * ∑ i : ι, ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.norm_real, abs_of_nonneg ha, mul_pow]
  rw [h2, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
private lemma lpNorm4_smul_nonneg {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 ≤ a) (x : ι → ℂ) :
    lpNorm4 ((a : ℂ) • x) = a * lpNorm4 x := by
  unfold lpNorm4
  have h4 : ∑ i : ι, ‖((a : ℂ) • x) i‖ ^ 4 = a ^ 4 * ∑ i : ι, ‖x i‖ ^ 4 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.norm_real, abs_of_nonneg ha, mul_pow]
  rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.sqrt_nonneg _), show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg a), Real.sqrt_sq ha]
/-- **Raw-Increment `ℓ²` Pinelis Wrapper**: directly wires raw adaptive increments into `HeatDynamics.pinelis_freedman_lp2`. -/
theorem pinelis_lp2_of_raw {ι : Type*} [Fintype ι] (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (N : ℕ)
    (raw : State → Bool → (ι → ℂ)) (vState : State → ℝ) {D₀ V₀ z : ℝ} (hD₀ : 0 < D₀) (hV₀ : 0 < V₀) (hz : 0 < z) (hv_nn : ∀ st, 0 ≤ vState st) (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, vState (proc.run k ω) ≤ V₀)
    (hjump : ∀ k < N, ∀ ω c s, proc.nextCoord (proc.run k ω) = some c → lpNorm2 (raw (proc.run k ω) s) ≤ D₀) (hvar : ∀ k < N, ∀ ω c, proc.nextCoord (proc.run k ω) = some c → ∑ s : Bool, P.margin c s * (lpNorm2 (raw (proc.run k ω) s)) ^ 2 ≤ vState (proc.run k ω)) :
    prodMeasure P {ω | ∃ k ≤ N, z ≤ lpNorm2 (proc.centeredMartVec P raw k ω)} ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (4 * Real.exp 1)) * min (z ^ 2 / (4 * V₀)) (z / (2 * D₀)))) := by
  have hjv := fun k hk => proc.centered_seminorm_jump_and_var P raw lpNorm2 lpNorm2_zero lpNorm2_nonneg
    (fun x => by unfold lpNorm2; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp)
    lpNorm2_add_le (fun _ ha => lpNorm2_smul_nonneg ha) vState hD₀.le hv_nn k
    (hjump k hk) (hvar k hk)
  exact pinelis_freedman_lp2 proc.filt proc.filt_mono N (fun k _ => proc.filt_le k)
    (proc.centeredMartVec P raw) (fun k ω => 4 * vState (proc.run k ω)) (by positivity) (by positivity) hz (fun _ => rfl) (fun k _ => proc.centeredMartVec_stronglyMeasurable P raw k) (fun k _ => proc.stronglyMeasurable_run_comp k (fun st => 4 * vState st))
    (fun k _ ω => mul_nonneg (by norm_num) (hv_nn _)) (fun ω => by rw [← Finset.mul_sum]; linarith [hv_sum ω]) (fun k hk => (hjv k hk).1) (fun k _ i => proc.centeredMartVec_martingale P raw k i) (fun k hk => (hjv k hk).2)
/-- **Raw-Increment `ℓ⁴` Pinelis Wrapper**: directly wires raw adaptive increments into `HeatDynamics.pinelis_freedman_lp4`. -/
theorem pinelis_lp4_of_raw {ι : Type*} [Fintype ι] (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (N : ℕ)
    (raw : State → Bool → (ι → ℂ)) (vState : State → ℝ) {D₀ V₀ z : ℝ} (hD₀ : 0 < D₀) (hV₀ : 0 < V₀) (hz : 0 < z) (hv_nn : ∀ st, 0 ≤ vState st) (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, vState (proc.run k ω) ≤ V₀)
    (hjump : ∀ k < N, ∀ ω c s, proc.nextCoord (proc.run k ω) = some c → lpNorm4 (raw (proc.run k ω) s) ≤ D₀) (hvar : ∀ k < N, ∀ ω c, proc.nextCoord (proc.run k ω) = some c → ∑ s : Bool, P.margin c s * (lpNorm4 (raw (proc.run k ω) s)) ^ 2 ≤ vState (proc.run k ω)) :
    prodMeasure P {ω | ∃ k ≤ N, z ≤ lpNorm4 (proc.centeredMartVec P raw k ω)} ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (8 * Real.exp 1)) * min (z ^ 2 / (4 * V₀)) (z / (2 * D₀)))) := by
  have hjv := fun k hk => proc.centered_seminorm_jump_and_var P raw lpNorm4 lpNorm4_zero lpNorm4_nonneg
    (fun x => by unfold lpNorm4; congr 2; exact Finset.sum_congr rfl fun _ _ => by simp)
    lpNorm4_add_le (fun _ ha => lpNorm4_smul_nonneg ha) vState hD₀.le hv_nn k
    (hjump k hk) (hvar k hk)
  exact pinelis_freedman_lp4 proc.filt proc.filt_mono N (fun k _ => proc.filt_le k)
    (proc.centeredMartVec P raw) (fun k ω => 4 * vState (proc.run k ω)) (by positivity) (by positivity) hz (fun _ => rfl) (fun k _ => proc.centeredMartVec_stronglyMeasurable P raw k) (fun k _ => proc.stronglyMeasurable_run_comp k (fun st => 4 * vState st))
    (fun k _ ω => mul_nonneg (by norm_num) (hv_nn _)) (fun ω => by rw [← Finset.mul_sum]; linarith [hv_sum ω]) (fun k hk => (hjv k hk).1) (fun k _ i => proc.centeredMartVec_martingale P raw k i) (fun k hk => (hjv k hk).2)
/-- **Raw-Increment Scalar `ℂ` Pinelis Wrapper**: directly calls `HeatDynamics.pinelis_freedman_scalar`. -/
theorem pinelis_scalar_of_raw (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (N : ℕ)
    (raw : State → Bool → ℂ) (vState : State → ℝ) {D₀ V₀ z : ℝ} (hD₀ : 0 < D₀) (hV₀ : 0 < V₀) (hz : 0 < z) (hv_nn : ∀ st, 0 ≤ vState st) (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, vState (proc.run k ω) ≤ V₀)
    (hjump : ∀ k < N, ∀ ω c s, proc.nextCoord (proc.run k ω) = some c → ‖raw (proc.run k ω) s‖ ≤ D₀) (hvar : ∀ k < N, ∀ ω c, proc.nextCoord (proc.run k ω) = some c → ∑ s : Bool, P.margin c s * ‖raw (proc.run k ω) s‖ ^ 2 ≤ vState (proc.run k ω)) :
    let M : ℕ → (Coord → Bool) → ℂ := fun k ω => proc.centeredMartVec P (fun st s (_ : Unit) => raw st s) k ω ()
    prodMeasure P {ω | ∃ k ≤ N, z ≤ ‖M k ω‖} ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (4 * Real.exp 1)) * min (z ^ 2 / (4 * V₀)) (z / (2 * D₀)))) := by
  intro M; have hnorm : ∀ x : Unit → ℂ, lpNorm2 x = ‖x ()‖ := fun x => by simp [lpNorm2, Real.sqrt_sq (norm_nonneg _)]
  have hjv := fun k hk => proc.centered_seminorm_jump_and_var P (fun st s (_ : Unit) => raw st s)
    lpNorm2 lpNorm2_zero lpNorm2_nonneg
    (fun x => by unfold lpNorm2; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp)
    lpNorm2_add_le (fun _ ha => lpNorm2_smul_nonneg ha) vState hD₀.le hv_nn k
    (fun ω c s hc => by rw [hnorm]; exact hjump k hk ω c s hc) (fun ω c hc => by simp only [hnorm]; exact hvar k hk ω c hc)
  exact pinelis_freedman_scalar proc.filt proc.filt_mono N (fun k _ => proc.filt_le k)
    M (fun k ω => 4 * vState (proc.run k ω)) (by positivity) (by positivity) hz
    (fun _ => rfl) (fun k _ => (continuous_apply ()).comp_stronglyMeasurable (proc.centeredMartVec_stronglyMeasurable P _ k)) (fun k _ => proc.stronglyMeasurable_run_comp k (fun st => 4 * vState st)) (fun k _ ω => mul_nonneg (by norm_num) (hv_nn _))
    (fun ω => by rw [← Finset.mul_sum]; linarith [hv_sum ω]) (fun k hk ω => by simpa [M, hnorm] using (hjv k hk).1 ω) (fun k _ => proc.centeredMartVec_martingale P _ k ()) (fun k hk => by simpa [M, hnorm] using (hjv k hk).2)
/-- **Raw-Increment Hilbert–Schmidt Matrix Pinelis Wrapper**: directly calls `HeatDynamics.pinelis_freedman_hsNorm`. -/
theorem pinelis_hs_of_raw {m n : Type*} [Fintype m] [Fintype n] (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool)) (N : ℕ)
    (raw : State → Bool → Matrix m n ℂ) (vState : State → ℝ) {D₀ V₀ z : ℝ} (hD₀ : 0 < D₀) (hV₀ : 0 < V₀) (hz : 0 < z) (hv_nn : ∀ st, 0 ≤ vState st) (hv_sum : ∀ ω, ∑ k ∈ Finset.range N, vState (proc.run k ω) ≤ V₀)
    (hjump : ∀ k < N, ∀ ω c s, proc.nextCoord (proc.run k ω) = some c → hsNorm (raw (proc.run k ω) s) ≤ D₀) (hvar : ∀ k < N, ∀ ω c, proc.nextCoord (proc.run k ω) = some c → ∑ s : Bool, P.margin c s * hsNormSq (raw (proc.run k ω) s) ≤ vState (proc.run k ω)) :
    let M : ℕ → (Coord → Bool) → Matrix m n ℂ := fun k ω i j => proc.centeredMartVec P (fun st s (p : m × n) => raw st s p.1 p.2) k ω (i, j)
    prodMeasure P {ω | ∃ k ≤ N, z ≤ hsNorm (M k ω)} ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (4 * Real.exp 1)) * min (z ^ 2 / (4 * V₀)) (z / (2 * D₀)))) := by
  intro M; have hflat : ∀ A : Matrix m n ℂ, lpNorm2 (fun p : m × n => A p.1 p.2) = hsNorm A := fun A => by unfold lpNorm2 hsNorm hsNormSq; rw [Fintype.sum_prod_type]
  have hjv := fun k hk => proc.centered_seminorm_jump_and_var P
    (fun st s (p : m × n) => raw st s p.1 p.2)
    lpNorm2 lpNorm2_zero lpNorm2_nonneg
    (fun x => by unfold lpNorm2; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp)
    lpNorm2_add_le (fun _ ha => lpNorm2_smul_nonneg ha) vState hD₀.le hv_nn k
    (fun ω c s hc => by rw [hflat]; exact hjump k hk ω c s hc) (fun ω c hc => by simp only [hflat, hsNorm_sq]; exact hvar k hk ω c hc)
  exact pinelis_freedman_hsNorm proc.filt proc.filt_mono N (fun k _ => proc.filt_le k)
    M (fun k ω => 4 * vState (proc.run k ω)) (by positivity) (by positivity) hz
    (fun _ => rfl) (fun k _ => (continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)).comp_stronglyMeasurable (proc.centeredMartVec_stronglyMeasurable P _ k))
    (fun k _ => proc.stronglyMeasurable_run_comp k (fun st => 4 * vState st)) (fun k _ ω => mul_nonneg (by norm_num) (hv_nn _)) (fun ω => by rw [← Finset.mul_sum]; linarith [hv_sum ω])
    (fun k hk ω => by
      have heq : hsNorm (M (k + 1) ω - M k ω) =
          lpNorm2 (proc.centeredMartVec P (fun st s (p : m × n) => raw st s p.1 p.2) (k + 1) ω - proc.centeredMartVec P (fun st s (p : m × n) => raw st s p.1 p.2) k ω) :=
        (hflat (M (k + 1) ω - M k ω)).symm
      rw [heq]; exact (hjv k hk).1 ω)
    (fun k _ i j => proc.centeredMartVec_martingale P _ k (i, j))
    (fun k hk => by
      have heq : (fun ω => hsNormSq (M (k + 1) ω - M k ω)) =
          fun ω => (lpNorm2 (proc.centeredMartVec P (fun st s (p : m × n) => raw st s p.1 p.2) (k + 1) ω - proc.centeredMartVec P (fun st s (p : m × n) => raw st s p.1 p.2) k ω)) ^ 2 := by
        funext ω; rw [← hsNorm_sq, ← hflat (M (k + 1) ω - M k ω)]; rfl
      rw [heq]; exact (hjv k hk).2)
end AdaptiveQueryProcess
end FiniteProductFiltration

/-! ## Section 2: Cut-Box Resolvent, Complex Spectrum & Location -/
section CutBoxResolventAndLocation

/-! ### 2A. Complex Upper Triangularization & Spectral Resolvent Bound -/
/-- Any complex matrix `A : Matrix (Fin k) (Fin k) ℂ` is similar to an upper-triangular matrix `T`. -/
private theorem exists_upperTriangular_conj_fin :
    ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ), ∃ (P T : Matrix (Fin k) (Fin k) ℂ), IsUnit P.det ∧ (∀ i j : Fin k, j < i → T i j = 0) ∧ P⁻¹ * A * P = T
  | 0, _ => ⟨1, 0, by simp, fun i => Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | k + 1, A => by
      have hdeg : 0 < A.charpoly.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
      obtain ⟨lam0, hroot⟩ := IsAlgClosed.exists_root A.charpoly (ne_of_gt (by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero]; exact_mod_cast hdeg))
      have hdet0 : (lam0 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) - A).det = 0 := by
        have hev : A.charpoly.eval lam0 = (lam0 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) - A).det := by rw [Matrix.eval_charpoly]; congr 1; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
        rw [← hev]; exact Polynomial.IsRoot.eq_zero hroot
      obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hAv : A *ᵥ v = lam0 • v := by
        have h1 : (lam0 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) *ᵥ v - A *ᵥ v = 0 := by simpa [Matrix.sub_mulVec] using hv0
        have h2 : lam0 • v - A *ᵥ v = 0 := by simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using h1
        exact (sub_eq_zero.mp h2).symm
      have hexr : ∃ r₀ : Fin (k + 1), v r₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hvne (funext hall)
      obtain ⟨r₀, hr₀⟩ := hexr; let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 r₀; let P₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun i j => if j = 0 then v i else if i = sw j then 1 else 0
      have hP₁_unit : IsUnit P₁.det := by
        refine isUnit_det_of_mulVec_injective fun c hc => ?_
        have hmul : ∀ i, v i * c 0 + ∑ j : Fin (k + 1), (if j = 0 then 0 else if i = sw j then c j else 0) = 0 := by
          intro i; have hi := congrFun hc i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, P₁] at hi
          have hsp : ∑ j : Fin (k + 1), (if j = 0 then v i else if i = sw j then 1 else 0) * c j =
              v i * c 0 + ∑ j : Fin (k + 1), (if j = 0 then 0 else if i = sw j then c j else 0) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 1)))]; simp only [↓reduceIte]; congr 1; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 1)))]; simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1; simp only [hj0, ↓reduceIte]
            split_ifs <;> ring
          rw [← hsp]; exact hi
        have hc0 : c 0 = 0 := by
          have hr := hmul r₀
          have hsum0 : ∑ j : Fin (k + 1), (if j = 0 then (0 : ℂ) else if r₀ = sw j then c j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj0 : j = 0
            · simp [hj0]
            · have hne : r₀ ≠ sw j := by
                intro heq; have : sw 0 = sw j := by simpa [sw] using heq
                exact hj0 (sw.injective this).symm
              simp [hj0, hne]
          rw [hsum0, add_zero] at hr; exact (mul_eq_zero.mp hr).resolve_left hr₀
        funext j
        by_cases hj0 : j = 0
        · rw [hj0, hc0]; rfl
        · have hj := hmul (sw j); rw [hc0, mul_zero, zero_add] at hj
          have hsumj : ∑ l : Fin (k + 1), (if l = 0 then (0 : ℂ) else if sw j = sw l then c l else 0) = c j := by
            rw [Finset.sum_eq_single j]
            · simp [hj0]
            · intro l _ hlj
              by_cases hl0 : l = 0
              · simp [hl0]
              · have hne : sw j ≠ sw l := fun h => hlj (sw.injective h).symm; simp [hl0, hne]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hsumj] at hj; exact hj
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := P₁⁻¹ * A * P₁; have hP₁_e0 : P₁ *ᵥ Pi.single 0 (1 : ℂ) = v := by funext i; simp [Matrix.mulVec, dotProduct, P₁, Pi.single_apply]
      have hB_col0 : B *ᵥ Pi.single 0 (1 : ℂ) = lam0 • Pi.single 0 (1 : ℂ) := by
        calc B *ᵥ Pi.single 0 1 = P₁⁻¹ *ᵥ (A *ᵥ (P₁ *ᵥ Pi.single 0 1)) := by
              simp only [B, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = P₁⁻¹ *ᵥ (lam0 • v) := by rw [hP₁_e0, hAv]
          _ = lam0 • (P₁⁻¹ *ᵥ (P₁ *ᵥ Pi.single 0 1)) := by rw [Matrix.mulVec_smul, hP₁_e0]
          _ = lam0 • Pi.single 0 1 := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP₁_unit, Matrix.one_mulVec]
      have hB_j0 : ∀ i : Fin k, B i.succ 0 = 0 := fun i => by have h := congrFun hB_col0 i.succ; simp [Matrix.mulVec, dotProduct, Pi.single_apply] at h; exact h
      let A' : Matrix (Fin k) (Fin k) ℂ := fun i j => B i.succ j.succ; obtain ⟨Q, T', hQ_unit, hT'_tri, hQ_conj⟩ := exists_upperTriangular_conj_fin k A'
      let liftMat : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun M => Matrix.of fun i j => Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j) (fun i' => Fin.cases (0 : ℂ) (fun j' => M i' j') j) i; let P₂ := liftMat Q; let P₂inv := liftMat Q⁻¹
      have hP₂_mul_inv : P₂inv * P₂ = 1 := by
        ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [P₂, P₂inv, liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
        · simp [P₂, P₂inv, liftMat, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
        · simp [P₂, P₂inv, liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
        · have hQ1 := congrFun (congrFun (Matrix.nonsing_inv_mul Q hQ_unit) i') j'; simpa [P₂, P₂inv, liftMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using hQ1
      have hP₂_unit : IsUnit P₂.det := isUnit_iff_ne_zero.mpr fun h0 => by have := congrArg Matrix.det hP₂_mul_inv; rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
      have hP₂inv_eq : P₂⁻¹ = P₂inv := Matrix.inv_eq_left_inv hP₂_mul_inv; refine ⟨P₁ * P₂, P₂inv * B * P₂, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul]; exact hP₁_unit.mul hP₂_unit
      · intro i j hji; refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun i' hji => ?_) i hji; refine Fin.cases (fun _ => ?_) (fun j' hji' => ?_) j hji
        · simp only [Matrix.mul_apply, P₂, P₂inv, liftMat, Matrix.of_apply, Fin.sum_univ_succ,
            Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, zero_mul, zero_add]
          simp [hB_j0]
        · have hsub : (P₂inv * B * P₂) i'.succ j'.succ = (Q⁻¹ * A' * Q) i' j' := by
            simp only [Matrix.mul_apply, P₂, P₂inv, liftMat, A', Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add]
            refine Finset.sum_congr rfl fun r _ => ?_
            change (∑ i, Q⁻¹ i' i * B i.succ r.succ) * Q r j' = (∑ i, Q⁻¹ i' i * B i.succ r.succ) * Q r j'; rfl
          rw [hsub, hQ_conj]; exact hT'_tri i' j' (Fin.succ_lt_succ_iff.mp hji')
      · rw [Matrix.mul_inv_rev, hP₂inv_eq]; simp only [B, Matrix.mul_assoc]
/-- Inverse of an invertible upper-triangular matrix is upper triangular with reciprocal diagonal. -/
private lemma upperTriangular_inv_diag {k : ℕ} (U V : Matrix (Fin k) (Fin k) ℂ) (hU : ∀ i j : Fin k, j < i → U i j = 0) (hUV : U * V = 1) :
    (∀ i : Fin k, U i i ≠ 0) ∧ (∀ i j : Fin k, j < i → V i j = 0) ∧ (∀ i : Fin k, V i i = (U i i)⁻¹) := by
  have hdet : U.det = ∏ i : Fin k, U i i := Matrix.det_of_isUpperTriangular fun i j hij => hU i j hij; have hUunit : IsUnit U.det := isUnit_iff_ne_zero.mpr fun h0 => by have := congrArg Matrix.det hUV; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have hUdiag : ∀ i : Fin k, U i i ≠ 0 := fun i h0 => by have hprod0 : (∏ j : Fin k, U j j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0; rw [← hdet] at hprod0; exact isUnit_iff_ne_zero.mp hUunit hprod0
  have hVtri : ∀ d : ℕ, ∀ i j : Fin k, k - 1 - i.val = d → j < i → V i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hd hji; have hij := congrFun (congrFun hUV i) j; rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hji)] at hij
      have hsum : ∑ l : Fin k, U i l * V l j = U i i * V i j := by
        rw [Finset.sum_eq_single i]
        · intro l _ hli; rcases lt_or_gt_of_ne hli with hlt | hgt
          · rw [hU i l hlt, zero_mul]
          · have hdl : k - 1 - l.val < d := by omega
            rw [ih _ hdl l j rfl (lt_trans hji hgt), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum] at hij; exact (mul_eq_zero.mp hij).resolve_left (hUdiag i)
  refine ⟨hUdiag, fun i j hji => hVtri (k - 1 - i.val) i j rfl hji, fun i => ?_⟩; have hii := congrFun (congrFun hUV i) i; rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  have hsum : ∑ l : Fin k, U i l * V l i = U i i * V i i := by
    rw [Finset.sum_eq_single i]
    · intro l _ hli; rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [hU i l hlt, zero_mul]
      · rw [hVtri (k - 1 - l.val) l i rfl hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum] at hii; exact eq_inv_of_mul_eq_one_right hii
/-- **Complex Spectrum & Trace-Inverse Theorem**: every `A : Matrix n n ℂ` has an eigenvalue tuple `μ : n → ℂ` (independent of `E`) such that for every `E : ℝ` with `(A - E • 1) * G = 1`, `μ i ≠ E`, `trace G = ∑ (μ i - E)⁻¹`, and `trace (G * G) = ∑ ((μ i - E)⁻¹)²`. -/
theorem exists_complex_spectrum_trace_inv {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ∃ μ : n → ℂ,
      (∀ i : n, ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ i • v) ∧
      ∀ (E : ℝ) (G : Matrix n n ℂ),
        (A - (E : ℂ) • (1 : Matrix n n ℂ)) * G = 1 →
        (∀ i : n, μ i ≠ (E : ℂ)) ∧
        Matrix.trace G = ∑ i : n, (μ i - (E : ℂ))⁻¹ ∧
        Matrix.trace (G * G) = ∑ i : n, ((μ i - (E : ℂ))⁻¹) ^ 2 := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n; let A_fin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := Matrix.reindex e e A
  obtain ⟨P, T, hP_unit, hT_tri, hP_conj⟩ := exists_upperTriangular_conj_fin (Fintype.card n) A_fin; refine ⟨fun i => T (e i) (e i), fun i => ?_, fun E G hAG => ?_⟩
  · have hdetT : (T (e i) (e i) • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - T).det = 0 := by
      rw [Matrix.det_of_isUpperTriangular fun r c hcr => by
        change c < r at hcr
        simp [hT_tri r c hcr, Matrix.one_apply_ne (ne_of_gt hcr)]]
      exact Finset.prod_eq_zero (Finset.mem_univ (e i)) (by simp)
    have hdetAfin : (T (e i) (e i) • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - A_fin).det = 0 := by
      have hconj : P⁻¹ * (T (e i) (e i) • 1 - A_fin) * P = T (e i) (e i) • 1 - T := by simp only [← hP_conj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hP_unit]
      have h1 := congrArg Matrix.det hconj; rw [Matrix.det_mul, Matrix.det_mul, hdetT, mul_assoc, mul_comm _ P.det, ← mul_assoc, ← Matrix.det_mul, Matrix.nonsing_inv_mul _ hP_unit, Matrix.det_one, one_mul] at h1; exact h1
    obtain ⟨w, hwne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetAfin; refine ⟨fun x => w (e x), fun h0 => hwne (funext fun k => by simpa using congrFun h0 (e.symm k)), ?_⟩
    funext x; have hx := congrFun hw0 (e x); rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hx; simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, A_fin, Matrix.reindex_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hx ⊢
    have hsum : ∑ k : Fin (Fintype.card n), A x (e.symm k) * w k = ∑ k : n, A x k * w (e k) := by simpa using Equiv.sum_comp e.symm (fun k : n => A x k * w (e k))
    rw [hsum] at hx; exact (sub_eq_zero.mp hx).symm
  let G_fin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := Matrix.reindex e e G
  have hAG_fin : (A_fin - (E : ℂ) • 1) * G_fin = 1 := by
    ext i j; have h := congrFun (congrFun hAG (e.symm i)) (e.symm j); simp only [A_fin, G_fin, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
    rw [← Equiv.sum_comp e.symm (fun l => ((A (e.symm i) l - (E : ℂ) * if e.symm i = l then 1 else 0) * G l (e.symm j)))] at h; simpa [Equiv.symm_apply_eq] using h
  let U : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := T - (E : ℂ) • 1; let V : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := P⁻¹ * G_fin * P
  have hUV : U * V = 1 := by
    have hUeq : U = P⁻¹ * (A_fin - (E : ℂ) • 1) * P := by simp only [U, ← hP_conj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hP_unit]
    calc U * V = P⁻¹ * ((A_fin - (E : ℂ) • 1) * (P * P⁻¹) * G_fin) * P := by
          rw [hUeq]; simp only [V, Matrix.mul_assoc]
      _ = P⁻¹ * ((A_fin - (E : ℂ) • 1) * G_fin) * P := by rw [Matrix.mul_nonsing_inv _ hP_unit, Matrix.mul_one]
      _ = 1 := by rw [hAG_fin, Matrix.mul_one, Matrix.nonsing_inv_mul _ hP_unit]
  have hUtri : ∀ i j : Fin (Fintype.card n), j < i → U i j = 0 := fun i j hji => by simp [U, hT_tri i j hji, Matrix.one_apply_ne (ne_of_gt hji)]
  obtain ⟨hUdiag, hVtri, hVdiag⟩ := upperTriangular_inv_diag U V hUtri hUV; have hUii : ∀ j, U j j = T j j - (E : ℂ) := fun j => by simp [U]
  have htrV : Matrix.trace V = Matrix.trace G := by
    have h1 : Matrix.trace V = Matrix.trace G_fin := by rw [show V = P⁻¹ * (G_fin * P) by simp [V, Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_unit, Matrix.mul_one]
    rw [h1]; exact Equiv.sum_comp e (fun j => G_fin j j) |>.symm.trans (by
      refine Finset.sum_congr rfl fun i _ => ?_; simp [G_fin])
  have htrV2 : Matrix.trace (V * V) = Matrix.trace (G * G) := by
    have hV2 : V * V = P⁻¹ * (G_fin * G_fin) * P := by
      calc V * V = P⁻¹ * G_fin * (P * P⁻¹) * G_fin * P := by simp only [V, Matrix.mul_assoc]
        _ = P⁻¹ * (G_fin * G_fin) * P := by rw [Matrix.mul_nonsing_inv _ hP_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h1 : Matrix.trace (V * V) = Matrix.trace (G_fin * G_fin) := by rw [hV2, show P⁻¹ * (G_fin * G_fin) * P = P⁻¹ * ((G_fin * G_fin) * P) by simp [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_unit, Matrix.mul_one]
    have hGG : G_fin * G_fin = Matrix.reindex e e (G * G) := by simp [G_fin, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [h1, hGG]; exact Equiv.sum_comp e (fun j => Matrix.reindex e e (G * G) j j) |>.symm.trans (by
      refine Finset.sum_congr rfl fun i _ => ?_; simp)
  have hV2_diag : ∀ j : Fin (Fintype.card n), (V * V) j j = (V j j) ^ 2 := fun j => by
    rw [Matrix.mul_apply, sq, Finset.sum_eq_single j]
    · intro l _ hlj; rcases lt_or_gt_of_ne hlj with hlt | hgt
      · rw [hVtri j l hlt, zero_mul]
      · rw [hVtri l j hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  refine ⟨fun i => sub_ne_zero.mp (by rw [← hUii]; exact hUdiag (e i)), ?_, ?_⟩
  · rw [← htrV, Matrix.trace]; simp only [Matrix.diag_apply]; rw [← Equiv.sum_comp e (fun j => V j j)]; exact Finset.sum_congr rfl fun i _ => by rw [hVdiag (e i), hUii]
  · rw [← htrV2, Matrix.trace]; simp only [Matrix.diag_apply]; rw [← Equiv.sum_comp e (fun j => (V * V) j j)]; exact Finset.sum_congr rfl fun i _ => by rw [hV2_diag (e i), hVdiag (e i), hUii]
/-- **Spectral Resolvent Bound**: if `H₀` is real symmetric, `D_vec ≥ 0` supported on `A`, and every complex eigenvalue `μ i` of `H_y = H₀ - i D` satisfies `d ≤ ‖μ i - E‖`, then `‖G‖_op ≤ ‖G‖_HS ≤ 2 |Ω| / d`. -/
theorem dissipative_spectral_resolvent_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀) (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A : Finset Ω) (hD_supp : ∀ i ∉ A, D_vec i = 0) :
    ∃ μ : Ω → ℂ,
      (∀ (E C : ℝ) (G : Matrix Ω Ω ℂ), 0 < C → OpNormLe G C → G * shiftedDissipativeOp H₀ D_vec E = 1 → ∀ i : Ω, C⁻¹ ≤ ‖μ i - (E : ℂ)‖) ∧
      ∀ (E d : ℝ) (G : Matrix Ω Ω ℂ),
        0 < d → (∀ i : Ω, d ≤ ‖μ i - (E : ℂ)‖) →
        shiftedDissipativeOp H₀ D_vec E * G = 1 →
        G * shiftedDissipativeOp H₀ D_vec E = 1 →
        hsNorm G ≤ 2 * (Fintype.card Ω : ℝ) / d ∧ OpNormLe G (2 * (Fintype.card Ω : ℝ) / d) := by
  let H_y : Matrix Ω Ω ℂ := H₀.map Complex.ofReal - Matrix.diagonal (fun i => Complex.I * (D_vec i : ℂ)); obtain ⟨μ, heig, hμ⟩ := exists_complex_spectrum_trace_inv H_y
  have hshift : ∀ E : ℝ, H_y - (E : ℂ) • 1 = shiftedDissipativeOp H₀ D_vec E := fun E => by ext i j; simp [H_y, shiftedDissipativeOp]; ring
  refine ⟨μ, fun E C G hC hGC hGA i => ?_, fun E d G hd hdist hAG hGA => ?_⟩
  · obtain ⟨v, hvne, hAv⟩ := heig i
    have hvn_pos : 0 < vecNorm v := by
      unfold vecNorm Traces.vecNormSq; refine Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm ?_)); intro h0
      have hall : ∀ x, v x = 0 := fun x => norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 x (Finset.mem_univ x))); exact hvne (funext hall)
    have hOpv : shiftedDissipativeOp H₀ D_vec E *ᵥ v = (μ i - (E : ℂ)) • v := by rw [← hshift E, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, sub_smul]
    have hv_eq : v = (μ i - (E : ℂ)) • (G *ᵥ v) := by
      calc v = (G * shiftedDissipativeOp H₀ D_vec E) *ᵥ v := by rw [hGA, Matrix.one_mulVec]
        _ = G *ᵥ (shiftedDissipativeOp H₀ D_vec E *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (μ i - (E : ℂ)) • (G *ᵥ v) := by rw [hOpv, Matrix.mulVec_smul]
    have h1 : vecNorm v ≤ ‖μ i - (E : ℂ)‖ * (C * vecNorm v) := by
      calc vecNorm v = vecNorm ((μ i - (E : ℂ)) • (G *ᵥ v)) := congrArg vecNorm hv_eq
        _ = ‖μ i - (E : ℂ)‖ * vecNorm (G *ᵥ v) := vecNorm_smul _ _
        _ ≤ ‖μ i - (E : ℂ)‖ * (C * vecNorm v) := mul_le_mul_of_nonneg_left (hGC.2 v) (norm_nonneg _)
    rw [inv_le_iff_one_le_mul₀' hC]; nlinarith
  · have hAG' : (H_y - (E : ℂ) • 1) * G = 1 := by rwa [hshift E]
    obtain ⟨_, htr1, htr2⟩ := hμ E G hAG'; have hward := complex_symm_ward_and_unitary_scattering H₀ hH₀ D_vec hD_nn A hD_supp E G hAG hGA; exact nonnormal_complex_symm_resolvent_bound G hward.1 hward.2.2.2.1 E hd μ hdist htr1 htr2

/-! ### 2B. Cut-Box Operator, Collapsed-Metric Update & Location -/
/-- Cut-box real symmetric part `H₀(y) = -Adj_Q + diag(Re y)`. -/
def cutBoxH0 {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) :
    Matrix {x // x ∈ Q} {x // x ∈ Q} ℝ :=
  fun i j => (if i = j then (y i.1).re else 0) - (if torusAdj L i.1 j.1 then 1 else 0)
/-- Cut-box nonnegative damping vector `D_vec(y) i = -(y i).im`. -/
def cutBoxD {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) :
    {x // x ∈ Q} → ℝ :=
  fun i => -(y i.1).im
lemma cutBoxH0_transpose {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) :
    (cutBoxH0 Q y)ᵀ = cutBoxH0 Q y := by
  ext i j; simp only [Matrix.transpose_apply, cutBoxH0]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij; simp [hij, hji, torusAdj_comm L j.1 i.1]
lemma cutSchrodingerMat_eq_shiftedDissipativeOp {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) :
    cutSchrodingerMat L Q y E = shiftedDissipativeOp (cutBoxH0 Q y) (cutBoxD Q y) E := by
  ext i j; simp only [cutSchrodingerMat, shiftedDissipativeOp, cutBoxH0, cutBoxD, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; have hnad : ¬ torusAdj L i.1 i.1 := by unfold torusAdj; simp [torusL1Dist_self]
    simp only [↓reduceIte, hnad, sub_zero, mul_one, Complex.ofReal_neg]; have hy : ((y i.1).re : ℂ) + Complex.I * ((y i.1).im : ℂ) = y i.1 := by simpa [mul_comm] using Complex.re_add_im (y i.1)
    linear_combination -hy
  · simp only [hij, ↓reduceIte, zero_sub, mul_zero, sub_zero, Complex.ofReal_neg]
    split_ifs <;> simp
/-- **Collapsed-Metric Update Lemma**: adding a finite set `S` of new terminals reduces `collapsedDist L T x z` by at most `2 * S.card`. -/
theorem collapsedDist_union_ge_sub_two_card {L : ℕ} [NeZero L] (hL : 3 ≤ L) (T S : Finset (Torus3D L)) (x z : Torus3D L) :
    collapsedDist L T x z - 2 * (S.card : ℝ) ≤ collapsedDist L (T ∪ S) x z := by
  obtain ⟨p, hp, hnodup, hlen⟩ := exists_nodup_path_eq_collapsedDistNat hL (T ∪ S) x z
  have hinv : ∀ (l : List (Torus3D L)), l.Nodup →
      collapsedLenNat T l + (match l with | [] => 0 | a :: _ => if a ∈ S then 1 else 0) ≤ collapsedLenNat (T ∪ S) l + 2 * (S.filter (· ∈ l)).card := by
    intro l
    induction l with
    | nil => intro _; simp [collapsedLenNat]
    | cons a rest ih =>
      intro hnd
      cases rest with
      | nil =>
        simp only [collapsedLenNat, zero_add]
        by_cases haS : a ∈ S
        · have h1 : S.filter (· ∈ [a]) = {a} := by
            ext w; simp only [Finset.mem_filter, List.mem_singleton, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ haS, h⟩⟩
          rw [h1]; simp [haS]
        · simp [haS]
      | cons b tail =>
        have hnd_rest : (b :: tail).Nodup := (List.nodup_cons.mp hnd).2; have ha_not : a ∉ b :: tail := (List.nodup_cons.mp hnd).1; have hih := ih hnd_rest
        have hcard : (S.filter (· ∈ a :: b :: tail)).card =
            (S.filter (· ∈ b :: tail)).card + (if a ∈ S then 1 else 0) := by
          by_cases haS : a ∈ S
          · simp only [haS, ↓reduceIte]
            have hins : S.filter (· ∈ a :: b :: tail) = insert a (S.filter (· ∈ b :: tail)) := by
              ext w; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]; exact ⟨fun ⟨hwS, hw⟩ => hw.elim (fun h => Or.inl h) (fun h => Or.inr ⟨hwS, h⟩), fun h => h.elim (fun h => ⟨h ▸ haS, Or.inl h⟩) (fun ⟨hwS, hw⟩ => ⟨hwS, Or.inr hw⟩)⟩
            rw [hins, Finset.card_insert_of_notMem (fun h => ha_not (Finset.mem_filter.mp h).2)]
          · simp only [haS, ↓reduceIte, add_zero]; congr 1; ext w; simp only [Finset.mem_filter, List.mem_cons]; exact ⟨fun ⟨hwS, hw⟩ => ⟨hwS, hw.resolve_left fun h => haS (h ▸ hwS)⟩, fun ⟨hwS, hw⟩ => ⟨hwS, Or.inr hw⟩⟩
        simp only [collapsedLenNat, hcard] at hih ⊢
        by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;>
          by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
          simp [haT, hbT, haS, hbS, Finset.mem_union] at hih ⊢ <;> omega
  have h1 := hinv p hnodup; have hsub : (S.filter (· ∈ p)).card ≤ S.card := Finset.card_filter_le S _; have hdist_le : collapsedDistNat L T x z ≤ collapsedLenNat T p := collapsedDistNat_le_of_path T hp
  have hnat : collapsedDistNat L T x z ≤ collapsedDistNat L (T ∪ S) x z + 2 * S.card := by rw [← hlen]; omega
  unfold collapsedDist; have hreal : (collapsedDistNat L T x z : ℝ) ≤ (collapsedDistNat L (T ∪ S) x z : ℝ) + 2 * (S.card : ℝ) := by exact_mod_cast hnat
  linarith
/-- Concrete 6 forward lattice steps `e_1, 2 e_1, e_1 ± e_2, e_1 ± e_3` used in the a priori resolvent bound. -/
def heatFwdStep (L : ℕ) [NeZero L] : Fin 6 → Torus3D L
  | 0 => fun i => if i = 0 then 1 else 0
  | 1 => fun i => if i = 0 then 2 else 0
  | 2 => fun i => if i = 0 then 1 else if i = 1 then 1 else 0
  | 3 => fun i => if i = 0 then 1 else if i = 1 then (-1 : ZMod L) else 0
  | 4 => fun i => if i = 0 then 1 else if i = 2 then 1 else 0
  | 5 => fun i => if i = 0 then 1 else if i = 2 then (-1 : ZMod L) else 0
/-- **Cut-Box A Priori Invertibility & Resolvent Bound**: From `d_T ≥ d/2 - B_met` on `T = Q \ A`, no cut edge touching `T`, `c_D t ≤ -Im(y_i)` on `A`, and `4 (⌈2 B_met⌉ + 1) < L`, `cutSchrodingerMat L Q y E` is invertible with explicit operator-norm bound `2 M + M² / (c_D t)` where `M = √|Q| (C_y + |E| + 6)^{⌈2 B_met⌉ + 1}`. -/
theorem cutBox_apriori_resolvent_bound {L : ℕ} [NeZero L] (Q A : Finset (Torus3D L)) (hAQ : A ⊆ Q) (y : Torus3D L → ℂ) (E : ℝ) {c_D t C_y B_met : ℝ} (hcD : 0 < c_D) (ht : 0 < t) (hCy : 0 ≤ C_y) (_hBmet : 0 ≤ B_met)
    (hL : 4 * (Nat.ceil (2 * B_met) + 1) + 2 < L) (hno_cut : ∀ x ∈ Q, x ∉ A → ∀ w : Torus3D L, torusAdj L x w → w ∈ Q) (hy_bd : ∀ x ∈ Q, ‖y x‖ ≤ C_y) (hreal_T : ∀ x ∈ Q, x ∉ A → (y x).im = 0) (hdamp_A : ∀ x ∈ A, c_D * t ≤ -(y x).im)
    (hmetric : ∀ x z : Torus3D L, (1 / 2 : ℝ) * (torusL1Dist L x z : ℝ) - B_met ≤ collapsedDist L (Q \ A) x z) :
    let K : ℕ := Nat.ceil (2 * B_met) + 1; let M : ℝ := Real.sqrt (Q.card : ℝ) * (C_y + |E| + 6) ^ K
    ∃ G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ,
      cutSchrodingerMat L Q y E * G = 1 ∧
      G * cutSchrodingerMat L Q y E = 1 ∧
      OpNormLe G (2 * M + M ^ 2 / (c_D * t)) := by
  intro K M; have hL3 : 3 ≤ L := by omega
  let A_Q : Finset {x // x ∈ Q} := Finset.univ.filter (fun x => x.1 ∈ A)
  have hD_nn : ∀ i : {x // x ∈ Q}, 0 ≤ cutBoxD Q y i := fun i => by
    unfold cutBoxD
    by_cases hiA : i.1 ∈ A
    · exact le_trans (mul_nonneg hcD.le ht.le) (hdamp_A i.1 hiA)
    · rw [hreal_T i.1 i.2 hiA, neg_zero]
  have hD_A : ∀ i ∈ A_Q, c_D * t ≤ cutBoxD Q y i := fun i hi => hdamp_A i.1 (Finset.mem_filter.mp hi).2
  let A_ext : Finset (Torus3D L) := Finset.univ \ (Q \ A)
  have hgood_all : ∀ x : Torus3D L, x ∈ goodSet (heatFwdStep L) A_ext K := by
    have hchain : ∀ m : ℕ, ∀ x : Torus3D L, x ∉ goodSet (heatFwdStep L) A_ext m →
        ∃ (z : Torus3D L) (Δ0 : ℕ), m ≤ Δ0 ∧ Δ0 ≤ 2 * m ∧ z 0 = x 0 + (Δ0 : ZMod L) ∧ collapsedDist L (Q \ A) x z = 0 := by
      intro m
      induction m with
      | zero =>
        intro x hx; exact ⟨x, 0, le_rfl, le_rfl, by simp, collapsedDist_self L _ x⟩
      | succ m ih =>
        intro x hx; have hx_notA : x ∉ A_ext := fun hA => hx ((mem_goodSet_iff _ _ (m + 1) x).mpr (Or.inl hA)); have hx_T : x ∈ Q \ A := by simpa [A_ext] using hx_notA
        have hex_s : ∃ s : Fin 6, x + heatFwdStep L s ∉ goodSet (heatFwdStep L) A_ext m := by
          by_contra hall; push Not at hall
          exact hx ((mem_goodSet_iff _ _ (m + 1) x).mpr (Or.inr fun s => (mem_goodSet_iff _ _ m _).mp (hall s)))
        obtain ⟨s, hs⟩ := hex_s; obtain ⟨z, Δ0, hΔ_lo, hΔ_hi, hz0, hcd_rest⟩ := ih (x + heatFwdStep L s) hs
        have hstep_cd : collapsedDist L (Q \ A) x (x + heatFwdStep L s) = 0 := by
          let e1 : Torus3D L := fun i => if i = 0 then 1 else 0
          have hadj1 : torusAdj L x (x + e1) := by
            have h1 : torusL1Dist L x (x + e1) = 1 := by
              unfold torusL1Dist; rw [Fin.sum_univ_three]; have h0 : zmodDist (x 0) (x 0 + 1) = 1 := by simpa using zmodDist_add_natCast (x 0) (k := 1) (by omega)
              simp [e1, h0, zmodDist_self]
            exact h1
          have hcd1 : collapsedDist L (Q \ A) x (x + e1) = 0 := collapsedDist_eq_zero_of_adj_terminal (Q \ A) hadj1 (Or.inl hx_T)
          have hxs_T : x + heatFwdStep L s ∈ Q \ A := by
            have hnot : x + heatFwdStep L s ∉ A_ext := fun hA =>
              hs (by cases m with
                | zero => rwa [goodSet_zero]
                | succ m' => exact (mem_goodSet_iff _ _ _ _).mpr (Or.inl hA))
            simpa [A_ext] using hnot
          by_cases hs0 : s = 0
          · subst hs0; exact hcd1
          · have hadj2 : torusAdj L (x + e1) (x + heatFwdStep L s) := by
              have h1 : zmodDist (x 0 + 1) (x 0 + 2) = 1 := by have := zmodDist_add_natCast (x 0 + 1) (k := 1) (by omega); simpa [add_assoc, one_add_one_eq_two] using this
              have hp1 : ∀ a : ZMod L, zmodDist a (a + 1) = 1 := fun a => by simpa using zmodDist_add_natCast a (k := 1) (by omega)
              have hm1 : ∀ a : ZMod L, zmodDist a (a + (-1 : ZMod L)) = 1 := fun a => by simpa using zmodDist_add_intCast a (m := -1) (by omega)
              fin_cases s
              · exact absurd rfl hs0
              all_goals unfold torusAdj torusL1Dist; rw [Fin.sum_univ_three]; simp [e1, heatFwdStep, h1, hp1, hm1, zmodDist_self]
            have hcd2 : collapsedDist L (Q \ A) (x + e1) (x + heatFwdStep L s) = 0 := collapsedDist_eq_zero_of_adj_terminal (Q \ A) hadj2 (Or.inr hxs_T); exact le_antisymm (by linarith [collapsedDist_triangle hL3 (Q \ A) x (x + e1) (x + heatFwdStep L s)]) (collapsedDist_nonneg L _ _ _)
        have hstep_coord : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 ∧ (x + heatFwdStep L s) 0 = x 0 + (d : ZMod L) := by
          fin_cases s
          · exact ⟨1, by omega, by omega, by simp [heatFwdStep]⟩
          · exact ⟨2, by omega, by omega, by simp [heatFwdStep]⟩
          · exact ⟨1, by omega, by omega, by simp [heatFwdStep]⟩
          · exact ⟨1, by omega, by omega, by simp [heatFwdStep]⟩
          · exact ⟨1, by omega, by omega, by simp [heatFwdStep]⟩
          · exact ⟨1, by omega, by omega, by simp [heatFwdStep]⟩
        obtain ⟨d, hd1, hd2, hdx0⟩ := hstep_coord; refine ⟨z, d + Δ0, by omega, by omega, ?_, ?_⟩
        · rw [hz0, hdx0, Nat.cast_add, add_assoc]
        · exact le_antisymm (by linarith [collapsedDist_triangle hL3 (Q \ A) x (x + heatFwdStep L s) z])
            (collapsedDist_nonneg L _ _ _)
    intro x
    by_contra hxnot
    obtain ⟨z, Δ0, hΔ_lo, hΔ_hi, hz0, hcd0⟩ := hchain K x hxnot; have hd0 : zmodDist (x 0) (z 0) = Δ0 := by rw [hz0]; exact zmodDist_add_natCast (x 0) (by omega)
    have hl1_ge : (K : ℝ) ≤ (torusL1Dist L x z : ℝ) := by
      have h1 : Δ0 ≤ torusL1Dist L x z := by unfold torusL1Dist; rw [Fin.sum_univ_three, hd0]; omega
      exact_mod_cast le_trans hΔ_lo h1
    have hmet := hmetric x z; rw [hcd0] at hmet
    have hK_gt : 2 * B_met < (K : ℝ) := by
      have hceil : 2 * B_met ≤ (Nat.ceil (2 * B_met) : ℝ) := Nat.le_ceil _; have hK_eq : (K : ℝ) = (Nat.ceil (2 * B_met) : ℝ) + 1 := by simp [K]
      linarith
    linarith
  have hprop : ∀ u : {x // x ∈ Q} → ℂ,
      vecNorm u ≤ M * (vecNorm (shiftedDissipativeOp (cutBoxH0 Q y) (cutBoxD Q y) E *ᵥ u) + Real.sqrt (∑ i ∈ A_Q, ‖u i‖ ^ 2)) := by
    intro u; let f := shiftedDissipativeOp (cutBoxH0 Q y) (cutBoxD Q y) E *ᵥ u; let uExt : Torus3D L → ℂ := fun x => if hx : x ∈ Q then u ⟨x, hx⟩ else 0; let fExt : Torus3D L → ℂ := fun x => if hx : x ∈ Q then f ⟨x, hx⟩ else 0; have hCstep : 1 ≤ C_y + |E| + 5 := by linarith [abs_nonneg E]
    have hrec : ∀ x : Torus3D L, x ∉ A_ext →
        ‖uExt x‖ ≤ (C_y + |E| + 5) *
          (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖uExt (x + heatFwdStep L s)‖)) +
          vecNorm fExt := by
      intro x hxnot; have hxT : x ∈ Q \ A := by simpa [A_ext] using hxnot
      have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxT).1; have hxnotA : x ∉ A := (Finset.mem_sdiff.mp hxT).2; let e1 : Torus3D L := fun i => if i = 0 then 1 else 0; let w : Torus3D L := x + e1
      have hadj_xw : torusAdj L x w := by
        unfold torusAdj torusL1Dist; rw [Fin.sum_univ_three]; have h0 : zmodDist (x 0) (x 0 + 1) = 1 := by simpa using zmodDist_add_natCast (x 0) (k := 1) (by omega)
        simp [w, e1, h0, zmodDist_self]
      have hwQ : w ∈ Q := hno_cut x hxQ hxnotA w hadj_xw
      have hrow := congrFun (show cutSchrodingerMat L Q y E *ᵥ u = f by
        rw [cutSchrodingerMat_eq_shiftedDissipativeOp]) ⟨w, hwQ⟩
      have hsum_adj : ∑ j : {a // a ∈ Q}, (if torusAdj L w j.1 then (1 : ℂ) else 0) * u j =
          ∑ k : Fin 6, uExt (torusStep L w k) := by
        have h1 : ∑ j : {a // a ∈ Q}, (if torusAdj L w j.1 then (1 : ℂ) else 0) * u j =
            ∑ z : Torus3D L, if torusAdj L w z then uExt z else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ Q) (fun z _ hz => by simp [uExt, hz]), ← Finset.sum_coe_sort Q]
          exact Finset.sum_congr rfl fun j _ => by by_cases h : torusAdj L w j.1 <;> simp [h, uExt, j.2]
        rw [h1, ← Finset.sum_filter]; symm
        refine Finset.sum_bij (fun k _ => torusStep L w k)
          (fun k _ => by simp [torusAdj_iff_exists_step hL3])
          (fun _ _ _ _ h => torusStep_injective hL3 w h) (fun z hz => ?_) (fun _ _ => rfl)
        obtain ⟨k, rfl⟩ := (torusAdj_iff_exists_step hL3 w z).mp (Finset.mem_filter.mp hz).2; exact ⟨k, Finset.mem_univ k, rfl⟩
      have hrow_eq : (y w - (E : ℂ)) * uExt w - ∑ k : Fin 6, uExt (torusStep L w k) = fExt w := by
        have hdiag : ∑ j : {a // a ∈ Q}, (if (⟨w, hwQ⟩ : {a // a ∈ Q}) = j then y w - (E : ℂ) else 0) * u j =
            (y w - (E : ℂ)) * uExt w := by
          simp [uExt, hwQ]
        have hmat : (cutSchrodingerMat L Q y E *ᵥ u) ⟨w, hwQ⟩ =
            (y w - (E : ℂ)) * uExt w - ∑ k : Fin 6, uExt (torusStep L w k) := by
          rw [← hdiag, ← hsum_adj]; simp [Matrix.mulVec, dotProduct, cutSchrodingerMat, sub_mul, Finset.sum_sub_distrib]
        simpa [fExt, hwQ, hmat] using hrow
      have h6 : ∑ k : Fin 6, uExt (torusStep L w k) =
          uExt (x + heatFwdStep L 1) + uExt x + uExt (x + heatFwdStep L 2) +
          uExt (x + heatFwdStep L 3) + uExt (x + heatFwdStep L 4) + uExt (x + heatFwdStep L 5) := by
        rw [Fin.sum_univ_six]; have heq0 : torusStep L w 0 = x + heatFwdStep L 1 := by funext i; fin_cases i <;> simp [w, e1, torusStep, unitStep3D, heatFwdStep, add_assoc, one_add_one_eq_two]
        have heq1 : torusStep L w 1 = x := by funext i; fin_cases i <;> simp [w, e1, torusStep, unitStep3D]
        have heq2 : torusStep L w 2 = x + heatFwdStep L 2 := by funext i; fin_cases i <;> simp [w, e1, torusStep, unitStep3D, heatFwdStep]
        have heq3 : torusStep L w 3 = x + heatFwdStep L 3 := by funext i; fin_cases i <;> simp [w, e1, torusStep, unitStep3D, heatFwdStep]
        have heq4 : torusStep L w 4 = x + heatFwdStep L 4 := by funext i; fin_cases i <;> simp [w, e1, torusStep, unitStep3D, heatFwdStep]
        have heq5 : torusStep L w 5 = x + heatFwdStep L 5 := by funext i; fin_cases i <;> simp [w, e1, torusStep, unitStep3D, heatFwdStep]
        rw [heq0, heq1, heq2, heq3, heq4, heq5]
      have hu_eq : uExt x = (y w - (E : ℂ)) * uExt (x + heatFwdStep L 0) -
          (uExt (x + heatFwdStep L 1) + uExt (x + heatFwdStep L 2) +
           uExt (x + heatFwdStep L 3) + uExt (x + heatFwdStep L 4) +
           uExt (x + heatFwdStep L 5)) - fExt w := by
        have hw0 : w = x + heatFwdStep L 0 := rfl; rw [h6] at hrow_eq; rw [← hw0]; linear_combination -hrow_eq
      set Ssup := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖uExt (x + heatFwdStep L s)‖); have hle_sup : ∀ s : Fin 6, ‖uExt (x + heatFwdStep L s)‖ ≤ Ssup := fun s => Finset.le_sup' (fun s : Fin 6 => ‖uExt (x + heatFwdStep L s)‖) (Finset.mem_univ s)
      have hfw : ‖fExt w‖ ≤ vecNorm fExt := Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun z => ‖fExt z‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ w))
      have hyE : ‖y w - (E : ℂ)‖ ≤ C_y + |E| := by
        calc ‖y w - (E : ℂ)‖ ≤ ‖y w‖ + ‖(E : ℂ)‖ := norm_sub_le _ _
          _ ≤ C_y + |E| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hy_bd w hwQ]
      have htri : ‖uExt x‖ ≤ ‖(y w - (E : ℂ)) * uExt (x + heatFwdStep L 0)‖ +
          (‖uExt (x + heatFwdStep L 1)‖ + ‖uExt (x + heatFwdStep L 2)‖ +
           ‖uExt (x + heatFwdStep L 3)‖ + ‖uExt (x + heatFwdStep L 4)‖ +
           ‖uExt (x + heatFwdStep L 5)‖) + ‖fExt w‖ := by
        rw [hu_eq]
        have h1 := norm_sub_le ((y w - (E : ℂ)) * uExt (x + heatFwdStep L 0) -
          (uExt (x + heatFwdStep L 1) + uExt (x + heatFwdStep L 2) +
           uExt (x + heatFwdStep L 3) + uExt (x + heatFwdStep L 4) +
           uExt (x + heatFwdStep L 5))) (fExt w)
        have h2 := norm_sub_le ((y w - (E : ℂ)) * uExt (x + heatFwdStep L 0))
          (uExt (x + heatFwdStep L 1) + uExt (x + heatFwdStep L 2) +
           uExt (x + heatFwdStep L 3) + uExt (x + heatFwdStep L 4) +
           uExt (x + heatFwdStep L 5))
        have h3 := norm_add_le (uExt (x + heatFwdStep L 1) + uExt (x + heatFwdStep L 2) + uExt (x + heatFwdStep L 3) + uExt (x + heatFwdStep L 4)) (uExt (x + heatFwdStep L 5))
        have h4 := norm_add_le (uExt (x + heatFwdStep L 1) + uExt (x + heatFwdStep L 2) + uExt (x + heatFwdStep L 3)) (uExt (x + heatFwdStep L 4)); have h5 := norm_add_le (uExt (x + heatFwdStep L 1) + uExt (x + heatFwdStep L 2)) (uExt (x + heatFwdStep L 3))
        have h6' := norm_add_le (uExt (x + heatFwdStep L 1)) (uExt (x + heatFwdStep L 2)); linarith
      rw [norm_mul] at htri; have hterm0 : ‖y w - (E : ℂ)‖ * ‖uExt (x + heatFwdStep L 0)‖ ≤ (C_y + |E|) * Ssup := mul_le_mul hyE (hle_sup 0) (norm_nonneg _) (by positivity); linarith [hle_sup 1, hle_sup 2, hle_sup 3, hle_sup 4, hle_sup 5]
    have hR_eq : ∑ i ∈ A_ext, ‖uExt i‖ ^ 2 = ∑ i ∈ A_Q, ‖u i‖ ^ 2 := by
      have h1 : ∑ i ∈ A_ext, ‖uExt i‖ ^ 2 = ∑ i ∈ A, ‖uExt i‖ ^ 2 := by
        symm; refine Finset.sum_subset (fun x hx => by simp [A_ext, hx]) (fun x hx hnotA => ?_)
        have hxnotQ : x ∉ Q := fun hxQ => by simp [A_ext, hxQ, hnotA] at hx
        simp [uExt, hxnotQ]
      have h2 : ∑ i ∈ A, ‖uExt i‖ ^ 2 = ∑ i ∈ Q, if i ∈ A then ‖uExt i‖ ^ 2 else 0 := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAQ]
      have h3 : ∑ i ∈ A_Q, ‖u i‖ ^ 2 = ∑ i : {x // x ∈ Q}, if i.1 ∈ A then ‖u i‖ ^ 2 else 0 := by rw [← Finset.sum_filter]
      rw [h1, h2, h3, ← Finset.sum_coe_sort Q]; exact Finset.sum_congr rfl fun i _ => by by_cases hi : i.1 ∈ A <;> simp [uExt, i.2, hi]
    have hf_eq : vecNorm fExt = vecNorm f := by
      unfold vecNorm Traces.vecNormSq; congr 1; rw [← Finset.sum_subset (Finset.subset_univ Q) (fun x _ hx => by simp [fExt, hx]), ← Finset.sum_coe_sort Q]
      exact Finset.sum_congr rfl fun i _ => by simp [fExt, i.2]
    let R_val : ℝ := vecNorm f + Real.sqrt (∑ i ∈ A_Q, ‖u i‖ ^ 2)
    have hpt : ∀ k : ℕ, ∀ x ∈ goodSet (heatFwdStep L) A_ext k, ‖uExt x‖ ≤ (C_y + |E| + 6) ^ k * R_val := by
      intro k
      induction k with
      | zero =>
        intro x hx; rw [goodSet_zero] at hx; simp only [pow_zero, one_mul]; have hxA : ‖uExt x‖ ≤ Real.sqrt (∑ i ∈ A_Q, ‖u i‖ ^ 2) := by rw [← hR_eq]; exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖uExt i‖ ^ 2) (fun _ _ => sq_nonneg _) hx)
        linarith [vecNorm_nonneg f]
      | succ k ih =>
        intro x hx
        by_cases hxA : x ∈ A_ext
        · have hxA' : ‖uExt x‖ ≤ R_val := by
            have := Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖uExt i‖ ^ 2) (fun _ _ => sq_nonneg _) hxA); rw [hR_eq] at this; linarith [vecNorm_nonneg f]
          have hpow1 : (1 : ℝ) ≤ (C_y + |E| + 6) ^ (k + 1) := one_le_pow₀ (by linarith); nlinarith [vecNorm_nonneg f, Real.sqrt_nonneg (∑ i ∈ A_Q, ‖u i‖ ^ 2)]
        · have hstep := ((mem_goodSet_iff (heatFwdStep L) A_ext (k + 1) x).mp hx).resolve_left hxA
          have hsup : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun s : Fin 6 => ‖uExt (x + heatFwdStep L s)‖) ≤
              (C_y + |E| + 6) ^ k * R_val :=
            Finset.sup'_le _ _ fun s _ => ih _ ((mem_goodSet_iff _ _ k _).mpr (hstep s))
          have hpow1 : (1 : ℝ) ≤ (C_y + |E| + 6) ^ k := one_le_pow₀ (by linarith); have hfx : vecNorm fExt ≤ (C_y + |E| + 6) ^ k * R_val := by rw [hf_eq]; nlinarith [Real.sqrt_nonneg (∑ i ∈ A_Q, ‖u i‖ ^ 2), vecNorm_nonneg f]
          have hmul := mul_le_mul_of_nonneg_left hsup (by linarith : 0 ≤ C_y + |E| + 5); have hring : (C_y + |E| + 6) ^ (k + 1) * R_val = (C_y + |E| + 5) * ((C_y + |E| + 6) ^ k * R_val) + (C_y + |E| + 6) ^ k * R_val := by ring
          linarith [hrec x hxA]
    have hsq : Traces.vecNormSq u ≤ (Q.card : ℝ) * ((C_y + |E| + 6) ^ K * R_val) ^ 2 := by
      unfold Traces.vecNormSq
      calc ∑ i : {x // x ∈ Q}, ‖u i‖ ^ 2
          ≤ ∑ _i : {x // x ∈ Q}, ((C_y + |E| + 6) ^ K * R_val) ^ 2 := Finset.sum_le_sum fun i _ => by have hi := hpt K i.1 (hgood_all i.1); simp only [uExt, i.2, ↓reduceDIte] at hi; exact pow_le_pow_left₀ (norm_nonneg _) hi 2
        _ = (Q.card : ℝ) * ((C_y + |E| + 6) ^ K * R_val) ^ 2 := by simp
    have hM_nn : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by positivity) _); rw [vecNorm, Real.sqrt_le_iff]; refine ⟨mul_nonneg hM_nn (add_nonneg (vecNorm_nonneg _) (Real.sqrt_nonneg _)), ?_⟩
    rw [show M * R_val = Real.sqrt (Q.card : ℝ) * ((C_y + |E| + 6) ^ K * R_val) by simp [M]; ring, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hsq
  have hM_nn : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by positivity) _); obtain ⟨G, hGR, hGL, hGop⟩ := apriori_invertibility_and_resolvent_bound (cutBoxH0 Q y) (cutBoxH0_transpose Q y) (cutBoxD Q y) hD_nn A_Q hcD ht hM_nn hD_A E hprop
  rw [← cutSchrodingerMat_eq_shiftedDissipativeOp] at hGR hGL; exact ⟨G, hGR, hGL, hGop⟩
/-- **Exterior-Contact Localization & Score Decay**: On cut box `Q` with active set `A = B ⊔ R`, `c_D t ≤ D_i ≤ C_D t` on `A`, and `d_T ≥ d/2 - B_met`, any row `i ∈ R` with `∀ b ∈ B, D_far < (torusL1Dist L i b : ℝ) / 2 - B_met` (and `1 < D_far`) satisfies `rowScore X P β α hM i ≤ (12 * Real.sqrt (C_D / c_D) / (c_D * t) * Real.exp (2 * c' * t) * Real.exp (-(c' * t * D_far))) ^ 2` for `c' = c_D / 24`. -/
theorem cutBox_far_row_score_decay {L : ℕ} [NeZero L] (hL : 3 ≤ L) (Q A B R : Finset (Torus3D L)) (_hAQ : A ⊆ Q) (_hBA : B ⊆ A) (hRA : R ⊆ A) (hAB_R : ∀ x ∈ A, x ∉ B → x ∈ R) (hBne : B.Nonempty)
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) {c_D C_D t β α D_far : ℝ} (hcD : 0 < c_D) (hCD : c_D ≤ C_D) (ht : 0 < t) (hct_le : c_D * t ≤ 24) (hβ : 0 ≤ β) (hα : 0 ≤ α) (hDfar : 1 < D_far) (hreal_T : ∀ x ∈ Q, x ∉ A → (y x).im = 0)
    (hD_lo : ∀ x ∈ A, c_D * t ≤ -(y x).im) (hD_hi : ∀ x ∈ A, -(y x).im ≤ C_D * t) (hAG : cutSchrodingerMat L Q y E * G = 1) (hGA : G * cutSchrodingerMat L Q y E = 1) (A_Q B_Q R_Q : Finset {x // x ∈ Q}) (hAQ_def : A_Q = Finset.univ.filter (fun x => x.1 ∈ A))
    (hBQ_def : B_Q = Finset.univ.filter (fun x => x.1 ∈ B)) (hRQ_def : R_Q = Finset.univ.filter (fun x => x.1 ∈ R))
    (hM : (regMat
      (fun (i : {x // x ∈ R_Q}) (j : {x // x ∈ B_Q}) =>
        (2 * Complex.I) * (Real.sqrt (cutBoxD Q y i.1) : ℂ) * G i.1 j.1 *
          (Real.sqrt (cutBoxD Q y j.1) : ℂ))
      (weightedGreenCol (cutBoxD Q y) B_Q G) β α).PosDef)
    (i : {x // x ∈ R_Q}) (hfar : ∀ b ∈ B, D_far ≤ collapsedDist L (Q \ A) i.1.1 b) :
    let X : Matrix {x // x ∈ R_Q} {x // x ∈ B_Q} ℂ := fun r b => (2 * Complex.I) * (Real.sqrt (cutBoxD Q y r.1) : ℂ) * G r.1 b.1 * (Real.sqrt (cutBoxD Q y b.1) : ℂ); let P := weightedGreenCol (cutBoxD Q y) B_Q G; let c' : ℝ := c_D / 24
    rowScore X P β α hM i ≤ (12 * Real.sqrt (C_D / c_D) / (c_D * t) * Real.exp (2 * c' * t) * Real.exp (-(c' * t * D_far))) ^ 2 := by
  intro X P c'; rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG hGA
  have hD_nn : ∀ x : {a // a ∈ Q}, 0 ≤ cutBoxD Q y x := fun x => by
    unfold cutBoxD
    by_cases hxA : x.1 ∈ A
    · exact le_trans (mul_nonneg hcD.le ht.le) (hD_lo x.1 hxA)
    · rw [hreal_T x.1 x.2 hxA, neg_zero]
  have hD_supp : ∀ x : {a // a ∈ Q}, x ∉ A_Q → cutBoxD Q y x = 0 := fun x hx => by
    have hxnot : x.1 ∉ A := by simpa [hAQ_def] using hx
    simp [cutBoxD, hreal_T x.1 x.2 hxnot]
  have hD_A : ∀ x ∈ A_Q, c_D * t ≤ cutBoxD Q y x := fun x hx => hD_lo x.1 (by simpa [hAQ_def] using hx); have hRQ_A : R_Q ⊆ A_Q := fun x hx => by simp only [hAQ_def, hRQ_def, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hRA hx
  have hAB_RQ : ∀ x ∈ A_Q, x ∉ B_Q → x ∈ R_Q := fun x hxA hxB => by simp only [hAQ_def, hBQ_def, hRQ_def, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB ⊢; exact hAB_R x.1 hxA hxB
  have hH_row : ∀ x : {a // a ∈ Q},
      ∑ z : {a // a ∈ Q}, (if x ≠ z then |cutBoxH0 Q y x z| else 0) ≤ (6 : ℝ) * 1 := fun x => by
    have hle : ∑ z : {a // a ∈ Q}, (if x ≠ z then |cutBoxH0 Q y x z| else 0) ≤
        ∑ z : Torus3D L, if torusAdj L x.1 z then (1 : ℝ) else 0 := by
      refine (Finset.sum_le_sum fun z _ => ?_).trans ((Finset.sum_coe_sort Q (fun z => if torusAdj L x.1 z then (1 : ℝ) else 0)).le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q) fun _ _ _ => by split_ifs <;> norm_num))
      by_cases hxz : x = z
      · simp only [hxz, ne_eq, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [hxz, ne_eq, not_false_eq_true, ↓reduceIte, cutBoxH0, zero_sub, abs_neg]
        split_ifs <;> norm_num
    have hcard6 : (∑ z : Torus3D L, if torusAdj L x.1 z then (1 : ℝ) else 0) = 6 := by
      rw [← Finset.sum_filter]
      have hbij : ∑ _z ∈ Finset.univ.filter (fun z => torusAdj L x.1 z), (1 : ℝ) =
          ∑ _k : Fin 6, (1 : ℝ) := by
        symm
        refine Finset.sum_bij (fun k _ => torusStep L x.1 k)
          (fun k _ => by simp [torusAdj_iff_exists_step hL])
          (fun _ _ _ _ h => torusStep_injective hL x.1 h) (fun z hz => ?_) (fun _ _ => rfl)
        obtain ⟨k, rfl⟩ := (torusAdj_iff_exists_step hL x.1 z).mp (Finset.mem_filter.mp hz).2; exact ⟨k, Finset.mem_univ k, rfl⟩
      rw [hbij]; simp
    linarith
  let distB : {x // x ∈ Q} → ℝ := fun x => B.inf' hBne (fun b => collapsedDist L (Q \ A) x.1 b)
  have hdistB_B : ∀ x ∈ B_Q, distB x = 0 := fun x hx => by
    have hxB : x.1 ∈ B := by simpa [hBQ_def] using hx
    refine le_antisymm ?_ (Finset.le_inf' hBne _ fun b _ => collapsedDist_nonneg L _ _ _); exact (Finset.inf'_le (fun b => collapsedDist L (Q \ A) x.1 b) hxB).trans_eq (collapsedDist_self L _ x.1)
  have hdistB_term : ∀ x z : {a // a ∈ Q}, (x ∉ A_Q ∨ z ∉ A_Q) → cutBoxH0 Q y x z ≠ 0 →
      distB x = distB z := fun x z hnot hne => by
    by_cases hxz : x = z
    · rw [hxz]
    · have hadj : torusAdj L x.1 z.1 := by
        by_contra hn; exact hne (by simp [cutBoxH0, hxz, hn])
      have hT : x.1 ∈ Q \ A ∨ z.1 ∈ Q \ A := by
        rcases hnot with hx | hz
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨x.2, by simpa [hAQ_def] using hx⟩)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨z.2, by simpa [hAQ_def] using hz⟩)
      have h0 := collapsedDist_eq_zero_of_adj_terminal (Q \ A) hadj hT; have h0' : collapsedDist L (Q \ A) z.1 x.1 = 0 := by rwa [collapsedDist_comm hL]
      have hsame : ∀ b : Torus3D L, collapsedDist L (Q \ A) x.1 b = collapsedDist L (Q \ A) z.1 b := fun b => le_antisymm (by linarith [collapsedDist_triangle hL (Q \ A) x.1 z.1 b]) (by linarith [collapsedDist_triangle hL (Q \ A) z.1 x.1 b]); unfold distB
      exact le_antisymm
        (Finset.le_inf' hBne _ fun b hb => by rw [← hsame b]; exact Finset.inf'_le _ hb)
        (Finset.le_inf' hBne _ fun b hb => by rw [hsame b]; exact Finset.inf'_le _ hb)
  have hdistB_lip : ∀ x z : {a // a ∈ Q}, cutBoxH0 Q y x z ≠ 0 → |distB x - distB z| ≤ 1 :=
    fun x z hne => by
      by_cases hxz : x = z
      · simp [hxz]
      · have hadj : torusAdj L x.1 z.1 := by
          by_contra hn; exact hne (by simp [cutBoxH0, hxz, hn])
        have hstep : ∀ b ∈ B, |collapsedDist L (Q \ A) x.1 b - collapsedDist L (Q \ A) z.1 b| ≤ 1 :=
          fun b _ => by have h1 := abs_collapsedDist_sub_le_of_adj hL (Q \ A) b hadj; rw [collapsedDist_comm hL (Q \ A) b x.1, collapsedDist_comm hL (Q \ A) b z.1] at h1; exact h1.trans (by split_ifs <;> norm_num)
        rw [abs_le]; constructor
        · have hle : distB z ≤ distB x + 1 := by
            obtain ⟨b, hbB, hbeq⟩ := Finset.exists_mem_eq_inf' hBne (fun b => collapsedDist L (Q \ A) x.1 b); have h1 : distB z ≤ collapsedDist L (Q \ A) z.1 b := Finset.inf'_le _ hbB; have h2 := (abs_le.mp (hstep b hbB)).1; dsimp only [distB] at hbeq ⊢; linarith
          linarith
        · have hle : distB x ≤ distB z + 1 := by
            obtain ⟨b, hbB, hbeq⟩ := Finset.exists_mem_eq_inf' hBne (fun b => collapsedDist L (Q \ A) z.1 b); have h1 : distB x ≤ collapsedDist L (Q \ A) x.1 b := Finset.inf'_le _ hbB; have h2 := (abs_le.mp (hstep b hbB)).2; dsimp only [distB] at hbeq ⊢; linarith
          linarith
  have hsmall : (6 : ℝ) * (2 * 1 * (c' * t)) * (c_D * t)⁻¹ ≤ 1 / 2 := by
    have hct_pos : 0 < c_D * t := mul_pos hcD ht; have heq : (6 : ℝ) * (2 * 1 * (c' * t)) * (c_D * t)⁻¹ = 1 / 2 := by unfold c'; field_simp [hcD.ne', ht.ne']; ring
    linarith
  have hrel := relative_column_localization (cutBoxH0 Q y) (cutBoxH0_transpose Q y)
    (cutBoxD Q y) hD_nn A_Q B_Q R_Q hD_supp hRQ_A hAB_RQ E G hAG hGA hcD ht zero_le_one (by positivity : 0 ≤ c') (by unfold c'; linarith) hD_A hH_row distB hdistB_B hdistB_term
    hdistB_lip hsmall
  have hε_nn : 0 ≤ 12 * Real.sqrt (C_D / c_D) / (c_D * t) * Real.exp (2 * c' * t) * Real.exp (-(c' * t * D_far)) := by positivity
  refine far_row_score_decay X P hβ hα hε_nn hM i fun v => ?_
  let w : {x // x ∈ Q} → ℂ := fun x => if hx : x ∈ B_Q then (Real.sqrt (cutBoxD Q y x) : ℂ) * v ⟨x, hx⟩ else 0
  have hXv : ∀ r : {x // x ∈ R_Q}, (X *ᵥ v) r =
      (2 * Complex.I) * (Real.sqrt (cutBoxD Q y r.1) : ℂ) * (G *ᵥ w) r.1 := fun r => by
    simp only [X, Matrix.mulVec, dotProduct, w]; rw [← Finset.sum_subset (Finset.subset_univ B_Q) (fun x _ hx => by simp [hx]), ← Finset.sum_coe_sort B_Q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp [b.2]; ring
  have hdi : D_far ≤ distB i.1 := Finset.le_inf' hBne _ hfar; have hloc := hrel w (fun x hx => by simp [w, hx]) i.1 i.2 (lt_of_lt_of_le hDfar hdi)
  have hsqrt_hi : Real.sqrt (cutBoxD Q y i.1) ≤ Real.sqrt (C_D * t) := Real.sqrt_le_sqrt (hD_hi i.1.1 (hRA (by simpa [hRQ_def] using i.2)))
  have hR_norm : Real.sqrt (∑ j ∈ R_Q, ‖(G *ᵥ w) j‖ ^ 2) ≤
      (2 * Real.sqrt (c_D * t))⁻¹ * vecNorm (X *ᵥ v) := by
    have hsq : (2 * Real.sqrt (c_D * t)) ^ 2 * ∑ j ∈ R_Q, ‖(G *ᵥ w) j‖ ^ 2 ≤ Traces.vecNormSq (X *ᵥ v) := by
      unfold Traces.vecNormSq; rw [← Finset.sum_coe_sort R_Q, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [hXv r, norm_mul, norm_mul, show ‖(2 : ℂ) * Complex.I‖ = 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow]
      have hDr : Real.sqrt (c_D * t) ≤ Real.sqrt (cutBoxD Q y r.1) := Real.sqrt_le_sqrt (hD_lo r.1.1 (hRA (by simpa [hRQ_def] using r.2))); have hsqDr : (Real.sqrt (c_D * t)) ^ 2 ≤ (Real.sqrt (cutBoxD Q y r.1)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hDr 2
      have h2sq : 2 ^ 2 * (Real.sqrt (c_D * t)) ^ 2 ≤ (2 * Real.sqrt (cutBoxD Q y r.1)) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h2sq (sq_nonneg _)
    have hpos2 : 0 < 2 * Real.sqrt (c_D * t) := by positivity
    rw [le_inv_mul_iff₀ hpos2, vecNorm]; have h1 := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos2.le] at h1
  have hexp_le : Real.exp (-(c' * t * distB i.1)) ≤ Real.exp (-(c' * t * D_far)) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (by positivity : 0 ≤ c') ht.le])
  rw [hXv i, norm_mul, norm_mul, show ‖(2 : ℂ) * Complex.I‖ = 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hratio : Real.sqrt (C_D * t) * (Real.sqrt (c_D * t))⁻¹ = Real.sqrt (C_D / c_D) := by rw [Real.sqrt_mul (by linarith) t, Real.sqrt_mul hcD.le t, Real.sqrt_div (by linarith)]; have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'; field_simp [hst]
  calc 2 * Real.sqrt (cutBoxD Q y i.1) * ‖(G *ᵥ w) i.1‖
      ≤ 2 * Real.sqrt (C_D * t) * (2 * (c_D * t)⁻¹ * Real.exp (2 * c' * t) * ((6 : ℝ) * 1) *
          Real.exp (-(c' * t * distB i.1)) * Real.sqrt (∑ j ∈ R_Q, ‖(G *ᵥ w) j‖ ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_hi zero_le_two) hloc (norm_nonneg _) (by positivity)
    _ ≤ 2 * Real.sqrt (C_D * t) * (2 * (c_D * t)⁻¹ * Real.exp (2 * c' * t) * 6 *
          Real.exp (-(c' * t * D_far)) * ((2 * Real.sqrt (c_D * t))⁻¹ * vecNorm (X *ᵥ v))) := by
        gcongr; linarith
    _ = 12 * Real.sqrt (C_D / c_D) / (c_D * t) * Real.exp (2 * c' * t) *
          Real.exp (-(c' * t * D_far)) * vecNorm (X *ᵥ v) := by
        rw [← hratio]; ring
end CutBoxResolventAndLocation

/-! ## Section 3: Dyadic Bands, Woodbury Motion, Core Completion & Adaptive Tree -/
section AdaptiveHeatTreeAndTransfer
/-- Named subtype filter on cut box `Q` to prevent `whnf` unfolding blowups. -/
def qFilter {L : ℕ} [NeZero L] (Q S : Finset (Torus3D L)) : Finset {x // x ∈ Q} :=
  Finset.univ.filter (fun x => x.1 ∈ S)
/-- Named off-diagonal weighted scattering block `X = 2i W_R G_{RB} W_B`. -/
def cutBoxX {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (R_Q B_Q : Finset {x // x ∈ Q}) (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) :
    Matrix {x // x ∈ R_Q} {x // x ∈ B_Q} ℂ :=
  fun i j => (2 * Complex.I) * (Real.sqrt (cutBoxD Q y i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (cutBoxD Q y j.1) : ℂ)
/-- Named scattering core-completion matrix `Z = 2i W_R (G^\sharp - G)_{RR} W_R`. -/
def cutBoxZ {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (R_Q : Finset {x // x ∈ Q}) (DG : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) :
    Matrix {x // x ∈ R_Q} {x // x ∈ R_Q} ℂ :=
  let W_R : Matrix {x // x ∈ R_Q} {x // x ∈ R_Q} ℂ := Matrix.diagonal (fun x => (Real.sqrt (cutBoxD Q y x.1) : ℂ))
  (2 * Complex.I) • (W_R * submat DG R_Q R_Q * W_R)
/-- Near-core active neighborhood `K(inp) = {x ∈ A₀ | d(x, B) ≤ 2 t^{-4}}`. -/
def heatNearSet {L : ℕ} [NeZero L] (inp : HeatBoxInput L) : Finset (Torus3D L) :=
  inp.A0.filter (fun w => ∃ b ∈ inp.B, (torusL1Dist L w b : ℝ) ≤ 2 * inp.t ^ (-4 : ℝ))
/-- Concrete entry data for a cut box `Q` (the entry bounds of the trial). -/
structure HeatEntryData (L : ℕ) [NeZero L] where
  inp : HeatBoxInput L
  E_lo : ℝ
  E_hi : ℝ
  c_D : ℝ
  C_in : ℝ
  C_met : ℝ
  y_core_fin : Torus3D L → ℝ
  hL3 : 3 ≤ L
  hE_lt : E_lo < E_hi
  hE_bd : |E_lo| ≤ C_in ∧ |E_hi| ≤ C_in
  hcD_pos : 0 < c_D
  hCD_le : c_D ≤ C_in
  hCin_ge1 : 1 ≤ C_in
  hCmet_nn : 0 ≤ C_met
  hlam_pos : 0 < inp.lam
  hL_large : inp.t ^ (-10 : ℝ) < (L : ℝ)
  hQ_diam : ∀ x ∈ inp.Q, ∀ y ∈ inp.Q, (torusL1Dist L x y : ℝ) ≤ inp.t ^ (-10 : ℝ)
  hB_nbhd : ∀ b ∈ inp.B, ∀ x : Torus3D L, (torusL1Dist L x b : ℝ) ≤ 2 * inp.t ^ (-4 : ℝ) → x ∈ inp.Q
  hno_cut_term : ∀ x ∈ inp.Q, x ∉ inp.A0 → ∀ w : Torus3D L, torusAdj L x w → w ∈ inp.Q
  hmetric0 : ∀ x z : Torus3D L, (1 / 2 : ℝ) * (torusL1Dist L x z : ℝ) - C_met * inp.t ^ (-(103 / 100 : ℝ)) ≤ collapsedDist L (inp.Q \ inp.A0) x z
  hy0_bd : ∀ x ∈ inp.Q, ‖inp.y0 x‖ ≤ C_in
  hcore_bd : ∀ b ∈ inp.B, |y_core_fin b| ≤ C_in
  hreal_T0 : ∀ x ∈ inp.Q, x ∉ inp.A0 → (inp.y0 x).im = 0
  hdamp_A0 : ∀ x ∈ inp.A0, c_D * inp.t ≤ -(inp.y0 x).im ∧ -(inp.y0 x).im ≤ C_in * inp.t
  hb_ext : ∀ x ∈ heatNearSet inp \ inp.B, inp.b_ext x ^ 2 + inp.t = inp.lam ^ 2
  hr_ext : ∀ x ∈ heatNearSet inp \ inp.B, ‖inp.r_ext x‖ ≤ C_in ∧ c_D ≤ (inp.r_ext x).im ∧ inp.y0 x = (inp.b_ext x : ℂ) - (inp.t : ℂ) * inp.r_ext x
  hG0_spatial : ∀ E ∈ Set.Ioo E_lo E_hi, ∀ i (hi : i ∈ heatNearSet inp), ∀ j (hj : j ∈ heatNearSet inp),
      (1 + (torusL1Dist L i j : ℝ)) ^ betaPar *
        ‖(cutSchrodingerMat L inp.Q inp.y0 E)⁻¹
          ⟨i, inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩
          ⟨j, inp.hA0_sub_Q (Finset.mem_filter.mp hj).1⟩‖ ≤ inp.A_bound
  hG0_row4 : ∀ E ∈ Set.Ioo E_lo E_hi, ∀ i (hi : i ∈ heatNearSet inp),
      Real.sqrt (Real.sqrt (inp.t ^ 2 * ∑ j ∈ inp.A0.attach,
        ‖(cutSchrodingerMat L inp.Q inp.y0 E)⁻¹
          ⟨i, inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩
          ⟨j.1, inp.hA0_sub_Q j.2⟩‖ ^ 4)) ≤ inp.A_bound * (inp.t ^ (1 + deltaPar)) ^ (1 / 4 : ℝ)
  hG0_defect : ∀ E ∈ Set.Ioo E_lo E_hi, ∀ x (hx : x ∈ heatNearSet inp \ inp.B),
      ‖heatDefect (inp.b_ext x) inp.t (inp.r_ext x)
        ((cutSchrodingerMat L inp.Q inp.y0 E)⁻¹
          ⟨x, inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1⟩
          ⟨x, inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1⟩)‖ ≤ inp.t
/-- Queryable exterior coordinates `K_ext = K \ B`. -/
def HeatEntryData.extCoords {L : ℕ} [NeZero L] (D : HeatEntryData L) : Finset (Torus3D L) :=
  heatNearSet D.inp \ D.inp.B

/-! ### 3A. Dyadic Initial Cells, Pole-Avoidance Subdivision & `exp(C (1 + z)²)` Tree Count -/
/-- Uniform subdivision of `[a, b]` into `m` equal subintervals of length `(b - a) / m`. -/
def subdivInterval (a b : ℝ) (m : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range m).image fun k : ℕ => (a + ((k : ℝ) / (m : ℝ)) * (b - a), a + (((k : ℝ) + 1) / (m : ℝ)) * (b - a))
lemma subdivInterval_props (a b : ℝ) (m : ℕ) (hm : 1 ≤ m) (hab : a ≤ b) :
    (subdivInterval a b m).card ≤ m ∧ (∀ p ∈ subdivInterval a b m, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ p.2 - p.1 = (b - a) / (m : ℝ)) ∧ (∀ E ∈ Set.Icc a b, ∃ p ∈ subdivInterval a b m, E ∈ Set.Icc p.1 p.2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le zero_lt_one hm)
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab; refine ⟨Finset.card_image_le.trans (by simp), fun p hp => ?_, fun E ⟨hEa, hEb⟩ => ?_⟩
  · rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩; have hkm : k + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hk); have hk1_le : ((k : ℝ) + 1) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hkm)
    have hdiff : (a + (((k : ℝ) + 1) / (m : ℝ)) * (b - a)) - (a + ((k : ℝ) / (m : ℝ)) * (b - a)) = (b - a) / (m : ℝ) := by field_simp [hm_pos.ne']; ring
    exact ⟨by nlinarith [div_nonneg (Nat.cast_nonneg k) hm_pos.le], by linarith [div_nonneg hba_nn hm_pos.le], by nlinarith, hdiff⟩
  · by_cases hba0 : b = a
    · refine ⟨(a, a), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [hba0]⟩,
        ⟨hEa, hba0 ▸ hEb⟩⟩
    · have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hba0)); let k : ℕ := min (m - 1) (Nat.floor ((E - a) / (b - a) * (m : ℝ))); have hk_lt : k < m := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) zero_lt_one)
      refine ⟨(a + ((k : ℝ) / (m : ℝ)) * (b - a), a + (((k : ℝ) + 1) / (m : ℝ)) * (b - a)), Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩, ?_, ?_⟩
      · have hkf : (k : ℝ) ≤ (E - a) / (b - a) * (m : ℝ) :=
          (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
        have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mpr hkf) hba_pos.le; rw [div_mul_cancel₀ _ hba_pos.ne'] at h2; linarith
      · by_cases htop : m - 1 ≤ Nat.floor ((E - a) / (b - a) * (m : ℝ))
        · have hk_eq : k = m - 1 := min_eq_left htop
          have h1 : ((k : ℝ) + 1) / (m : ℝ) = 1 := by
            have hk1 : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show k + 1 = m by omega)
            rw [hk1, div_self hm_pos.ne']
          rw [h1, one_mul]; linarith
        · have hk_eq : k = Nat.floor ((E - a) / (b - a) * (m : ℝ)) := min_eq_right (by omega); have hlt : (E - a) / (b - a) * (m : ℝ) < (k : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one ((E - a) / (b - a) * (m : ℝ))
          have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hm_pos).mpr hlt.le) hba_pos.le; rw [div_mul_cancel₀ _ hba_pos.ne'] at h2; linarith
/-- **Dyadic Spectral Band Initial Cell Partition**: Covers all `E ∈ [E_lo, E_hi]` with `∀ r, d_min ≤ ‖μ r - E‖` by cells `(a, b, d₀)` of length `b - a ≤ t^{6000} d₀` on which `∀ E' ∈ [a, b], ∀ r, (1/2) d₀ ≤ ‖μ r - E'‖`. -/
theorem dyadic_initial_cell_partition {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (E_lo E_hi d_min t : ℝ) (hE : E_lo ≤ E_hi) (hd_pos : 0 < d_min) (_hd_le : d_min ≤ 1) (ht0 : 0 < t) (ht_half : t ≤ 1 / 2) (μ : Ω → ℂ) :
    let K_band : ℕ := Nat.ceil (Real.log (1 / d_min) / Real.log 2) + 2
    ∃ cells : Finset (ℝ × ℝ × ℝ),
      (cells.card : ℝ) ≤
        ((E_hi - E_lo) / t ^ (6000 : ℕ) + 2) +
        (K_band : ℝ) * (Fintype.card Ω : ℝ) * (4 / t ^ (6000 : ℕ) + 2) ∧
      (∀ c ∈ cells, E_lo ≤ c.1 ∧ c.1 ≤ c.2.1 ∧ c.2.1 ≤ E_hi ∧
        0 < c.2.2 ∧ c.2.2 ≤ 1 ∧ c.2.1 - c.1 ≤ t ^ (6000 : ℕ) * c.2.2 ∧
        ∀ E' ∈ Set.Icc c.1 c.2.1, ∀ r : Ω, (1 / 2 : ℝ) * c.2.2 ≤ ‖μ r - (E' : ℂ)‖) ∧
      (∀ E ∈ Set.Icc E_lo E_hi, (∀ r : Ω, d_min ≤ ‖μ r - (E : ℂ)‖) → ∃ c ∈ cells, E ∈ Set.Icc c.1 c.2.1) := by
  classical
  intro K_band; have ht6_pos : 0 < t ^ (6000 : ℕ) := pow_pos ht0 6000; have ht6_le : t ^ (6000 : ℕ) ≤ 1 / 2 := (pow_le_pow_left₀ ht0.le ht_half 6000).trans (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
  let m_top : ℕ := Nat.ceil ((E_hi - E_lo) / t ^ (6000 : ℕ)) + 1; let m_band : ℕ := Nat.ceil (4 / t ^ (6000 : ℕ)) + 1; let topRaw : Finset (ℝ × ℝ × ℝ) := (subdivInterval E_lo E_hi m_top).image fun p => (p.1, p.2, 1)
  let bandRaw : ℕ → Finset (ℝ × ℝ × ℝ) := fun k =>
    let d_k : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    Finset.univ.biUnion fun r : Ω =>
      if max E_lo ((μ r).re - 2 * d_k) ≤ min E_hi ((μ r).re + 2 * d_k) then (subdivInterval (max E_lo ((μ r).re - 2 * d_k)) (min E_hi ((μ r).re + 2 * d_k)) m_band).image fun p => (p.1, p.2, d_k)
      else ∅
  let cells : Finset (ℝ × ℝ × ℝ) := (topRaw ∪ (Finset.Icc 1 K_band).biUnion bandRaw).filter fun c => ∀ E' ∈ Set.Icc c.1 c.2.1, ∀ r : Ω, (1 / 2 : ℝ) * c.2.2 ≤ ‖μ r - (E' : ℂ)‖
  have hlen_top : (E_hi - E_lo) / (m_top : ℝ) ≤ t ^ (6000 : ℕ) := by
    have hm_pos : (0 : ℝ) < (m_top : ℝ) := by positivity
    have h1 : (E_hi - E_lo) / t ^ (6000 : ℕ) ≤ (m_top : ℝ) := (Nat.le_ceil _).trans (by simp [m_top]); rw [div_le_iff₀ hm_pos]; exact ((div_le_iff₀ ht6_pos).mp h1).trans_eq (mul_comm _ _)
  have hlen_band : ∀ (d : ℝ), 0 < d → (4 * d) / (m_band : ℝ) ≤ t ^ (6000 : ℕ) * d := fun d hd => by
    have hm_pos : (0 : ℝ) < (m_band : ℝ) := by positivity
    have h1 : 4 / t ^ (6000 : ℕ) ≤ (m_band : ℝ) := (Nat.le_ceil _).trans (by simp [m_band]); rw [div_le_iff₀ hm_pos]; nlinarith [(div_le_iff₀ ht6_pos).mp h1]
  have htri_E : ∀ (r : Ω) (E E' : ℝ), ‖μ r - (E : ℂ)‖ ≤ ‖μ r - (E' : ℂ)‖ + |E - E'| := fun r E E' => by
    have h1 : μ r - (E : ℂ) = (μ r - (E' : ℂ)) + ((E' - E : ℝ) : ℂ) := by push_cast; ring
    rw [h1]; refine (norm_add_le _ _).trans_eq ?_; rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hm_top1 : 1 ≤ m_top := Nat.succ_le_succ (Nat.zero_le _); have hm_band1 : 1 ≤ m_band := Nat.succ_le_succ (Nat.zero_le _); have hm_top_cast : (m_top : ℝ) = (Nat.ceil ((E_hi - E_lo) / t ^ (6000 : ℕ)) : ℝ) + 1 := by simp [m_top]
  have hm_band_cast : (m_band : ℝ) = (Nat.ceil (4 / t ^ (6000 : ℕ)) : ℝ) + 1 := by simp [m_band]
  refine ⟨cells, ?_, ?_, ?_⟩
  · have htop_c : (topRaw.card : ℝ) ≤ (E_hi - E_lo) / t ^ (6000 : ℕ) + 2 := by
      have h1 : (topRaw.card : ℝ) ≤ (m_top : ℝ) := by exact_mod_cast (Finset.card_image_le.trans (subdivInterval_props E_lo E_hi m_top hm_top1 hE).1)
      linarith [Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hE) ht6_pos.le)]
    have hband_c : ∀ k ∈ Finset.Icc 1 K_band, ((bandRaw k).card : ℝ) ≤ (Fintype.card Ω : ℝ) * (4 / t ^ (6000 : ℕ) + 2) := fun k _ => by
      have hle : (bandRaw k).card ≤ Fintype.card Ω * m_band := by
        have h1 : (bandRaw k).card ≤ ∑ _r : Ω, m_band := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => by
          split_ifs with h
          · exact Finset.card_image_le.trans (subdivInterval_props _ _ m_band hm_band1 h).1
          · simp)
        simpa using h1
      have hler : ((bandRaw k).card : ℝ) ≤ (Fintype.card Ω : ℝ) * (m_band : ℝ) := by exact_mod_cast hle
      exact hler.trans (mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 / t ^ (6000 : ℕ) by positivity)]) (Nat.cast_nonneg _))
    have htot : (cells.card : ℝ) ≤ (topRaw.card : ℝ) + ∑ k ∈ Finset.Icc 1 K_band, ((bandRaw k).card : ℝ) := by exact_mod_cast ((Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)))
    have hsum_le : ∑ k ∈ Finset.Icc 1 K_band, ((bandRaw k).card : ℝ) ≤ (K_band : ℝ) * ((Fintype.card Ω : ℝ) * (4 / t ^ (6000 : ℕ) + 2)) := by
      refine (Finset.sum_le_sum hband_c).trans_eq ?_
      simp [Nat.card_Icc]
    linarith
  · intro c hc; obtain ⟨hraw, hdist⟩ := Finset.mem_filter.mp hc; rcases Finset.mem_union.mp hraw with htop | hband
    · rcases Finset.mem_image.mp htop with ⟨p, hp, rfl⟩; obtain ⟨h1, h2, h3, h4⟩ := (subdivInterval_props E_lo E_hi m_top hm_top1 hE).2.1 p hp; exact ⟨h1, h2, h3, zero_lt_one, le_rfl, by linarith, hdist⟩
    · rcases Finset.mem_biUnion.mp hband with ⟨k, _, hbk⟩; rcases Finset.mem_biUnion.mp hbk with ⟨r, _, hbr⟩
      split_ifs at hbr with hlo
      · rcases Finset.mem_image.mp hbr with ⟨p, hp, rfl⟩; have hdk_pos : 0 < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos zero_lt_two _; have hdk_le1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        obtain ⟨h1, h2, h3, h4⟩ := (subdivInterval_props _ _ m_band hm_band1 hlo).2.1 p hp
        have hdiff_le : min E_hi ((μ r).re + 2 * (2 : ℝ) ^ (-(k : ℤ))) - max E_lo ((μ r).re - 2 * (2 : ℝ) ^ (-(k : ℤ))) ≤ 4 * (2 : ℝ) ^ (-(k : ℤ)) := by linarith [min_le_right E_hi ((μ r).re + 2 * (2 : ℝ) ^ (-(k : ℤ))), le_max_right E_lo ((μ r).re - 2 * (2 : ℝ) ^ (-(k : ℤ)))]
        have hlen_le : p.2 - p.1 ≤ t ^ (6000 : ℕ) * (2 : ℝ) ^ (-(k : ℤ)) := by rw [h4]; exact (div_le_div_of_nonneg_right hdiff_le (by positivity)).trans (hlen_band _ hdk_pos)
        exact ⟨(le_max_left _ _).trans h1, h2, h3.trans (min_le_left _ _), hdk_pos, hdk_le1, hlen_le, hdist⟩
      · simp at hbr
  · intro E hE_mem hdE
    by_cases hall1 : ∀ r : Ω, (1 : ℝ) ≤ ‖μ r - (E : ℂ)‖
    · obtain ⟨p, hp, hEp⟩ := (subdivInterval_props E_lo E_hi m_top hm_top1 hE).2.2 E hE_mem; have hplen := (subdivInterval_props E_lo E_hi m_top hm_top1 hE).2.1 p hp
      refine ⟨(p.1, p.2, 1), Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩), fun E' hE' r => ?_⟩, hEp⟩; have hEE' : |E - E'| ≤ t ^ (6000 : ℕ) := abs_le.mpr ⟨by linarith [hEp.1, hE'.2, hplen.2.2.2], by linarith [hEp.2, hE'.1, hplen.2.2.2]⟩
      linarith [htri_E r E E', hall1 r]
    · push Not at hall1; obtain ⟨r₀, hr₀⟩ := hall1; have hne : (Finset.univ : Finset Ω).Nonempty := ⟨r₀, Finset.mem_univ r₀⟩; let dE : ℝ := Finset.univ.inf' hne fun r => ‖μ r - (E : ℂ)‖
      obtain ⟨r_min, _, hr_min⟩ := Finset.exists_mem_eq_inf' hne fun r => ‖μ r - (E : ℂ)‖; have hdE_ge : d_min ≤ dE := Finset.le_inf' hne _ fun r _ => hdE r
      have hdE_lt1 : dE < 1 := lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ r₀)) hr₀; have hdE_pos : 0 < dE := lt_of_lt_of_le hd_pos hdE_ge; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; let k : ℕ := Nat.ceil (Real.log (1 / dE) / Real.log 2)
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 => by
        have hle0 : Real.log (1 / dE) / Real.log 2 ≤ 0 := by have h := Nat.le_ceil (Real.log (1 / dE) / Real.log 2); change _ ≤ (k : ℝ) at h; rw [hk0] at h; simpa using h
        linarith [div_pos (Real.log_pos ((one_lt_div hdE_pos).mpr hdE_lt1)) hlog2]
      have hk_le : k ≤ K_band := (Nat.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (one_div_pos.mpr hdE_pos) (one_div_le_one_div_of_le hd_pos hdE_ge)) hlog2.le)).trans (Nat.le_add_right _ 2); set d_k : ℝ := (2 : ℝ) ^ (-(k : ℤ)); have hdk_pos : 0 < d_k := zpow_pos zero_lt_two _
      have h2k_eq : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast]
      have hdk_le : d_k ≤ dE := by
        have h1 : Real.log (1 / dE) ≤ (k : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp (Nat.le_ceil _); have h2 : 1 / dE ≤ (2 : ℝ) ^ k := by rw [h2k_eq, ← Real.exp_log (one_div_pos.mpr hdE_pos)]; exact Real.exp_le_exp.mpr h1
        rw [show d_k = ((2 : ℝ) ^ k)⁻¹ by simp [d_k, zpow_neg]]
        exact inv_le_of_inv_le₀ hdE_pos (by simpa [one_div] using h2)
      have hdE_le2 : dE ≤ 2 * d_k := by
        have hlt : (k : ℝ) - 1 < Real.log (1 / dE) / Real.log 2 := by linarith [Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hdE_pos).mpr hdE_lt1.le)) hlog2.le)]
        have h1 : ((k : ℝ) - 1) * Real.log 2 ≤ Real.log (1 / dE) := ((lt_div_iff₀ hlog2).mp hlt).le
        have h2 : (2 : ℝ) ^ k / 2 ≤ dE⁻¹ := by
          have hpow : (2 : ℝ) ^ k / 2 = Real.exp (((k : ℝ) - 1) * Real.log 2) := by rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log zero_lt_two, h2k_eq]
          rw [hpow, ← one_div, ← Real.exp_log (one_div_pos.mpr hdE_pos)]; exact Real.exp_le_exp.mpr h1
        have hdk_inv : 2 * d_k = ((2 : ℝ) ^ k / 2)⁻¹ := by simp only [d_k, zpow_neg, zpow_natCast, inv_div]; field_simp [pow_ne_zero k two_ne_zero]
        rw [hdk_inv]; exact (le_inv_comm₀ hdE_pos (by positivity)).mpr h2
      have hre_near : |(μ r_min).re - E| ≤ 2 * d_k := ((by simp : |(μ r_min).re - E| = |(μ r_min - (E : ℂ)).re|).le.trans (Complex.abs_re_le_norm _)).trans (by rw [← hr_min]; exact hdE_le2); set lo := max E_lo ((μ r_min).re - 2 * d_k); set hi := min E_hi ((μ r_min).re + 2 * d_k)
      have hE_lh : E ∈ Set.Icc lo hi := ⟨max_le hE_mem.1 (by linarith [(abs_le.mp hre_near).2]), le_min hE_mem.2 (by linarith [(abs_le.mp hre_near).1])⟩; have hlh : lo ≤ hi := le_trans hE_lh.1 hE_lh.2; obtain ⟨p, hp, hEp⟩ := (subdivInterval_props lo hi m_band hm_band1 hlh).2.2 E hE_lh
      have hplen := (subdivInterval_props lo hi m_band hm_band1 hlh).2.1 p hp; have hdiff_le : hi - lo ≤ 4 * d_k := by linarith [min_le_right E_hi ((μ r_min).re + 2 * d_k), le_max_right E_lo ((μ r_min).re - 2 * d_k)]
      have hlen_p : p.2 - p.1 ≤ t ^ (6000 : ℕ) * d_k := by rw [hplen.2.2.2]; exact (div_le_div_of_nonneg_right hdiff_le (by positivity)).trans (hlen_band d_k hdk_pos)
      refine ⟨(p.1, p.2, d_k), Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
          Finset.mem_biUnion.mpr ⟨r_min, Finset.mem_univ _, by
            rw [ite_eq_left hlh]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩⟩),
        fun E' hE' r => ?_⟩, hEp⟩
      have hEE' : |E - E'| ≤ t ^ (6000 : ℕ) * d_k := abs_le.mpr ⟨by linarith [hEp.1, hE'.2], by linarith [hEp.2, hE'.1]⟩
      have hr_ge : d_k ≤ ‖μ r - (E : ℂ)‖ := hdk_le.trans (Finset.inf'_le _ (Finset.mem_univ r)); nlinarith [htri_E r E E']
/-- **Pole-Avoidance Child Subdivision**: Splits parent cell `[a, b]` into `≤ |Ω| * (2 t^{-50} + 2)` child intervals of length `≤ α` covering all energies within `t^{-50} α` of `{Re(μ^\sharp r)}`. -/
theorem pole_avoidance_child_subdivision {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (a b α t : ℝ) (_hab : a ≤ b) (hα : 0 < α) (ht : 0 < t) (μ_sharp : Ω → ℂ) :
    ∃ children : Finset (ℝ × ℝ),
      (children.card : ℝ) ≤ (Fintype.card Ω : ℝ) * (2 * t ^ (-50 : ℝ) + 2) ∧
      (∀ p ∈ children, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ p.2 - p.1 ≤ α) ∧
      (∀ E ∈ Set.Icc a b, (∀ p ∈ children, E ∉ Set.Icc p.1 p.2) → ∀ r : Ω, t ^ (-50 : ℝ) * α ≤ ‖μ_sharp r - (E : ℂ)‖) := by
  classical
  let R : ℝ := t ^ (-50 : ℝ) * α; let mk : ℕ := Nat.ceil (2 * t ^ (-50 : ℝ)) + 1; have hmk1 : 1 ≤ mk := Nat.succ_le_succ (Nat.zero_le _); have hmk_cast : (mk : ℝ) = (Nat.ceil (2 * t ^ (-50 : ℝ)) : ℝ) + 1 := by simp [mk]
  let children : Finset (ℝ × ℝ) := Finset.univ.biUnion fun r : Ω =>
    if max a ((μ_sharp r).re - R) ≤ min b ((μ_sharp r).re + R) then subdivInterval (max a ((μ_sharp r).re - R)) (min b ((μ_sharp r).re + R)) mk
    else ∅
  refine ⟨children, ?_, ?_, ?_⟩
  · have hle : children.card ≤ Fintype.card Ω * mk := by
      have h1 : children.card ≤ ∑ _r : Ω, mk := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => by
        split_ifs with h
        · exact (subdivInterval_props _ _ mk hmk1 h).1
        · simp)
      simpa using h1
    have hler : (children.card : ℝ) ≤ (Fintype.card Ω : ℝ) * (mk : ℝ) := by exact_mod_cast hle
    exact hler.trans (mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * t ^ (-50 : ℝ) by positivity)]) (Nat.cast_nonneg _))
  · intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨r, _, hpr⟩
    split_ifs at hpr with hlo
    · obtain ⟨h1, h2, h3, h4⟩ := (subdivInterval_props _ _ mk hmk1 hlo).2.1 p hpr; have hdiff_le : min b ((μ_sharp r).re + R) - max a ((μ_sharp r).re - R) ≤ 2 * R := by linarith [min_le_right b ((μ_sharp r).re + R), le_max_right a ((μ_sharp r).re - R)]
      have hlen_le : (2 * R) / (mk : ℝ) ≤ α := by
        have hmk_pos : (0 : ℝ) < (mk : ℝ) := by positivity
        have h1' : 2 * t ^ (-50 : ℝ) ≤ (mk : ℝ) := (Nat.le_ceil _).trans (by simp [mk])
        rw [div_le_iff₀ hmk_pos]; calc 2 * R = (2 * t ^ (-50 : ℝ)) * α := by simp [R]; ring
          _ ≤ (mk : ℝ) * α := mul_le_mul_of_nonneg_right h1' hα.le
          _ = α * (mk : ℝ) := mul_comm _ _
      exact ⟨(le_max_left _ _).trans h1, h2, h3.trans (min_le_left _ _), by rw [h4]; exact (div_le_div_of_nonneg_right hdiff_le (by positivity)).trans hlen_le⟩
    · simp at hpr
  · intro E hE hout r; by_contra hlt; push Not at hlt; have hre : |(μ_sharp r).re - E| ≤ R := ((by simp : |(μ_sharp r).re - E| = |(μ_sharp r - (E : ℂ)).re|).le.trans (Complex.abs_re_le_norm _)).trans hlt.le
    set lo := max a ((μ_sharp r).re - R); set hi := min b ((μ_sharp r).re + R); have hE_lh : E ∈ Set.Icc lo hi := ⟨max_le hE.1 (by linarith [(abs_le.mp hre).2]), le_min hE.2 (by linarith [(abs_le.mp hre).1])⟩
    have hlh : lo ≤ hi := le_trans hE_lh.1 hE_lh.2; obtain ⟨p, hp, hEp⟩ := (subdivInterval_props lo hi mk hmk1 hlh).2.2 E hE_lh; exact hout p (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, by rw [ite_eq_left hlh]; exact hp⟩) hEp
/-- **Adaptive Tree Depth & `exp(C_cells (1 + logClock t)²)` Address Count**: With `J_max = ⌈4 (1 + logClock t)⌉ + 4`, `scheduleTau t J_max ≤ exp(-2 t^{-1.06})`, and `M_init * M_child ^ J_max ≤ exp(C_cells (1 + logClock t)²)`. -/
theorem heat_tree_schedule_and_address_count {C_in : ℝ} (hCin : 1 ≤ C_in) :
    ∃ (C_cells t_star : ℝ), 0 ≤ C_cells ∧ 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ t : ℝ, 0 < t → t ≤ t_star →
        let J_max : ℕ := Nat.ceil (4 * (1 + logClock t)) + 4; let M_init : ℕ := Nat.ceil (C_in * t ^ (-6040 : ℝ)) + 1; let M_child : ℕ := Nat.ceil (4 * t ^ (-80 : ℝ)) + 1
        scheduleTau t J_max ≤ Real.exp (-2 * t ^ (-(106 / 100 : ℝ))) ∧
        ((M_init * M_child ^ J_max : ℕ) : ℝ) ≤ Real.exp (C_cells * (1 + logClock t) ^ 2) := by
  let C_cells : ℝ := 10 ^ 5; let t_star : ℝ := min (1 / 4) (Real.exp (-(max (Real.log C_in + 10) 100))); refine ⟨C_cells, t_star, by positivity, lt_min (by norm_num) (Real.exp_pos _), (min_le_left _ _).trans (by norm_num), fun t ht0 ht_le => ?_⟩
  intro J_max M_init M_child; have ht1 : t ≤ 1 := ht_le.trans ((min_le_left _ _).trans (by norm_num)); have hz_eq : -Real.log t = logClock t := by unfold logClock; rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]
  have hz_ge : max (Real.log C_in + 10) 100 ≤ logClock t := by have h1 := Real.log_le_log ht0 (ht_le.trans (min_le_right _ _)); rw [Real.log_exp] at h1; linarith
  have hz_ge100 : (100 : ℝ) ≤ logClock t := (le_max_right _ _).trans hz_ge; have hz_geC : Real.log C_in + 10 ≤ logClock t := (le_max_left _ _).trans hz_ge
  constructor
  · rw [show (-2 : ℝ) * t ^ (-(106 / 100 : ℝ)) = -(2 * t ^ (-(106 / 100 : ℝ))) by ring]
    refine (scheduleTau_bounds ht0 ht1).2 J_max (2 * t ^ (-(106 / 100 : ℝ))) (by omega) ?_
    rw [hz_eq]
    have hJ1 : 4 * (1 + logClock t) ≤ ((J_max - 1 : ℕ) : ℝ) := by
      have : J_max - 1 = Nat.ceil (4 * (1 + logClock t)) + 3 := by simp [J_max]
      rw [this]; push_cast; linarith [Nat.le_ceil (4 * (1 + logClock t))]
    have h2pow : Real.exp (2 * logClock t) ≤ ((2 ^ (J_max - 1) : ℕ) : ℝ) := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [← Real.exp_le_exp, Real.exp_log zero_lt_two]; have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [exp_one_bounds.2, Real.exp_pos (1 / 2)]
      calc Real.exp (2 * logClock t) ≤ Real.exp (((J_max - 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
        _ = ((2 ^ (J_max - 1) : ℕ) : ℝ) := by rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast]; push_cast; rfl
    have ht106 : t ^ (-(106 / 100 : ℝ)) ≤ Real.exp (2 * logClock t) := by rw [Real.rpow_def_of_pos ht0]; exact Real.exp_le_exp.mpr (by rw [← hz_eq]; nlinarith)
    have h64 : ((64 * 2 ^ (J_max - 1) : ℕ) : ℝ) = 64 * ((2 ^ (J_max - 1) : ℕ) : ℝ) := by push_cast; rfl
    rw [h64]; nlinarith [Real.exp_pos (2 * logClock t)]
  · have hMinit : (M_init : ℝ) ≤ Real.exp (6050 * logClock t) := by
      have h1 : (M_init : ℝ) ≤ C_in * t ^ (-6040 : ℝ) + 2 := by simp only [M_init, Nat.cast_add, Nat.cast_one]; linarith [Nat.ceil_lt_add_one (show 0 ≤ C_in * t ^ (-6040 : ℝ) by positivity)]
      have hC_exp : C_in ≤ Real.exp (logClock t) := by rw [← Real.exp_log (by linarith : 0 < C_in)]; exact Real.exp_le_exp.mpr (by linarith)
      have ht_exp' : t ^ (-6040 : ℝ) = Real.exp (6040 * logClock t) := by rw [Real.rpow_def_of_pos ht0, ← hz_eq]; congr 1; ring
      have h2_le : (2 : ℝ) ≤ Real.exp (6041 * logClock t) := by linarith [Real.add_one_le_exp (6041 * logClock t)]
      calc (M_init : ℝ) ≤ Real.exp (logClock t) * Real.exp (6040 * logClock t) + Real.exp (6041 * logClock t) := by
            rw [← ht_exp']; nlinarith [Real.rpow_pos_of_pos ht0 (-6040 : ℝ)]
        _ = 2 * Real.exp (6041 * logClock t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (9 * logClock t) * Real.exp (6041 * logClock t) := by gcongr; linarith [Real.add_one_le_exp (9 * logClock t)]
        _ = Real.exp (6050 * logClock t) := by rw [← Real.exp_add]; ring_nf
    have hMchild : (M_child : ℝ) ≤ Real.exp (90 * logClock t) := by
      have h1 : (M_child : ℝ) ≤ 4 * t ^ (-80 : ℝ) + 2 := by simp only [M_child, Nat.cast_add, Nat.cast_one]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * t ^ (-80 : ℝ) by positivity)]
      have ht80 : t ^ (-80 : ℝ) = Real.exp (80 * logClock t) := by rw [Real.rpow_def_of_pos ht0, ← hz_eq]; congr 1; ring
      calc (M_child : ℝ) ≤ 6 * Real.exp (80 * logClock t) := by
            rw [← ht80]; linarith [Real.one_le_exp (show 0 ≤ 80 * logClock t by linarith), ht80]
        _ ≤ Real.exp (10 * logClock t) * Real.exp (80 * logClock t) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (10 * logClock t)]) (Real.exp_pos _).le
        _ = Real.exp (90 * logClock t) := by rw [← Real.exp_add]; ring_nf
    have hJ_le : (J_max : ℝ) ≤ 5 * (1 + logClock t) := by simp only [J_max, Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * (1 + logClock t) by linarith)]
    have hpow_le : ((M_child : ℝ) ^ J_max) ≤ Real.exp (450 * (1 + logClock t) ^ 2) := by
      calc (M_child : ℝ) ^ J_max ≤ (Real.exp (90 * logClock t)) ^ J_max := pow_le_pow_left₀ (Nat.cast_nonneg _) hMchild _
        _ = Real.exp ((J_max : ℝ) * (90 * logClock t)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (450 * (1 + logClock t) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    calc ((M_init * M_child ^ J_max : ℕ) : ℝ) = (M_init : ℝ) * (M_child : ℝ) ^ J_max := by push_cast; rfl
      _ ≤ Real.exp (6050 * logClock t) * Real.exp (450 * (1 + logClock t) ^ 2) := mul_le_mul hMinit hpow_le (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
      _ = Real.exp (6050 * logClock t + 450 * (1 + logClock t) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (C_cells * (1 + logClock t) ^ 2) := Real.exp_le_exp.mpr (by unfold C_cells; nlinarith)

/-! ### 3B. Prefix Woodbury Motion & Core Completion → `HeatClearingSuccessBounds` -/
/-- **Score-Shift Transfer Wrapper**: wires `HeatScores.energy_shift_X_P_bounds` and `HeatScores.rowScore_energy_shift_bound` across a shift `|w| ≤ w_max` at parameter `α = ρ τ_j`. -/
theorem heat_energy_shift_score_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀) (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A B R : Finset Ω) (hD_supp : ∀ i ∉ A, D_vec i = 0) (hBA : B ⊆ A) (hRA : R ⊆ A)
    (hdisj : Disjoint B R) (E w : ℝ) (G G' : Matrix Ω Ω ℂ) {C_G' β α η : ℝ} (hCG' : 0 ≤ C_G') (hβ : 0 ≤ β) (hα : 0 < α) (_hη_nn : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hAG : shiftedDissipativeOp H₀ D_vec E * G = 1) (hGA : G * shiftedDissipativeOp H₀ D_vec E = 1) (hAG' : shiftedDissipativeOp H₀ D_vec (E + w) * G' = 1) (hGA' : G' * shiftedDissipativeOp H₀ D_vec (E + w) = 1) (hGC' : OpNormLe G' C_G')
    (hM : (regMat (fun (i : {x // x ∈ R}) (j : {x // x ∈ B}) =>
      (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ))
      (weightedGreenCol D_vec B G) β α).PosDef)
    (hM' : (regMat (fun (i : {x // x ∈ R}) (j : {x // x ∈ B}) =>
      (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G' i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ))
      (weightedGreenCol D_vec B G') β α).PosDef)
    (hsmall : Real.sqrt ((2 * |w| * Real.sqrt C_G' / Real.sqrt α) ^ 2 + (|w| * C_G') ^ 2) ≤ η) :
    let X : Matrix {i // i ∈ R} {j // j ∈ B} ℂ := fun i j => (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    let X' : Matrix {i // i ∈ R} {j // j ∈ B} ℂ := fun i j => (2 * Complex.I) * (Real.sqrt (D_vec i.1) : ℂ) * G' i.1 j.1 * (Real.sqrt (D_vec j.1) : ℂ)
    ∀ i : {i // i ∈ R},
      |rowScore X' (weightedGreenCol D_vec B G') β α hM' i -
       rowScore X (weightedGreenCol D_vec B G) β α hM i| ≤ 8 * η := by
  intro X X' i; obtain ⟨_, hPbd, hXbd⟩ := energy_shift_X_P_bounds H₀ hH₀ D_vec hD_nn A B R hD_supp hBA hRA hdisj E w G G' hAG hGA hAG' hGA' hGC'; have hsqα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hPv_le : ∀ v : {j // j ∈ B} → ℂ,
      Real.sqrt α * vecNorm (weightedGreenCol D_vec B G *ᵥ v) ≤ Real.sqrt (Traces.vecNormSq (X *ᵥ v) + β * Traces.vecNormSq v + α * Traces.vecNormSq (weightedGreenCol D_vec B G *ᵥ v)) := fun v => by
    rw [← Real.sqrt_sq (mul_nonneg hsqα.le (vecNorm_nonneg _)), mul_pow, Real.sq_sqrt hα.le, vecNorm_sq]; exact Real.sqrt_le_sqrt (by linarith [Traces.vecNormSq_nonneg (X *ᵥ v), mul_nonneg hβ (Traces.vecNormSq_nonneg v)])
  have hres := rowScore_energy_shift_bound X X' (weightedGreenCol D_vec B G) (weightedGreenCol D_vec B G')
    hβ hα.le (by positivity) (by positivity) hM hM'
    (fun v => (hXbd v).trans (by
      calc 2 * |w| * Real.sqrt C_G' * vecNorm (weightedGreenCol D_vec B G *ᵥ v)
          = (2 * |w| * Real.sqrt C_G' / Real.sqrt α) * (Real.sqrt α * vecNorm (weightedGreenCol D_vec B G *ᵥ v)) := by field_simp [hsqα.ne']
        _ ≤ (2 * |w| * Real.sqrt C_G' / Real.sqrt α) * _ := mul_le_mul_of_nonneg_left (hPv_le v) (by positivity)))
    (fun v => by
      calc Real.sqrt α * vecNorm ((weightedGreenCol D_vec B G' - weightedGreenCol D_vec B G) *ᵥ v)
          ≤ Real.sqrt α * (|w| * C_G' * vecNorm (weightedGreenCol D_vec B G *ᵥ v)) := mul_le_mul_of_nonneg_left (hPbd v) hsqα.le
        _ = (|w| * C_G') * (Real.sqrt α * vecNorm (weightedGreenCol D_vec B G *ᵥ v)) := by ring
        _ ≤ (|w| * C_G') * _ := mul_le_mul_of_nonneg_left (hPv_le v) (by positivity))
    (hsmall.trans hη_half) i
  exact hres.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))
/-- **Core Completion Theorem (→ `StageState.HeatClearingSuccessBounds`)**: Wires `core_completion_woodbury_and_Z_bounds` and `core_completion_score_estimates` into ALL FIVE `core_*` fields of `StageState.HeatClearingSuccessBounds` with `C_core = 10000 / c_D^4`. -/
theorem core_completion_to_success_bounds {L : ℕ} [NeZero L] (inp : HeatBoxInput L) (T_ext : Finset (Torus3D L)) (y_pre : Torus3D L → ℂ) (vB_tor : Torus3D L → ℂ) (E : ℝ)
    (G G_sharp : Matrix {x // x ∈ inp.Q} {x // x ∈ inp.Q} ℂ) {c_D C_G C_Gs α : ℝ} (hcD : 0 < c_D) (hcD1 : c_D ≤ 1) (_ht1 : inp.t ≤ 1) (_hCG : 0 ≤ C_G) (_hCGs : 0 ≤ C_Gs) (hα : 0 ≤ α) (heq9_G : α * C_G ≤ 1) (heq9_Gs : α * C_Gs ≤ 1)
    (hR_eq : ∀ x ∈ inp.A0 \ (inp.B ∪ T_ext), c_D * inp.t ≤ -(y_pre x).im) (hB_damp : ∀ x ∈ inp.B, c_D * inp.t ≤ -(y_pre x).im) (hT_real : ∀ x ∈ inp.Q, x ∉ inp.A0 \ T_ext → (y_pre x).im = 0) (hvB_supp : ∀ x, x ∉ inp.B → vB_tor x = 0)
    (hAG : cutSchrodingerMat L inp.Q y_pre E * G = 1) (hGA : G * cutSchrodingerMat L inp.Q y_pre E = 1) (hAGs : (cutSchrodingerMat L inp.Q y_pre E + Matrix.diagonal (fun i : {x // x ∈ inp.Q} => vB_tor i.1)) * G_sharp = 1)
    (hGAs : G_sharp * (cutSchrodingerMat L inp.Q y_pre E + Matrix.diagonal (fun i : {x // x ∈ inp.Q} => vB_tor i.1)) = 1) (hGs_sym : G_sharpᵀ = G_sharp) (hG_op : OpNormLe G C_G) (hGs_op : OpNormLe G_sharp C_Gs)
    (hS_sharp : OpNormLe (scatteringMat (cutBoxD inp.Q y_pre) (qFilter inp.Q (inp.A0 \ (inp.B ∪ T_ext))) G_sharp) 1) (hFR_sharp : OpNormLe (weightedGreenCol (cutBoxD inp.Q y_pre) (qFilter inp.Q (inp.A0 \ (inp.B ∪ T_ext))) G_sharp) (Real.sqrt C_Gs))
    (hM : (regMat (cutBoxX inp.Q y_pre (qFilter inp.Q (inp.A0 \ (inp.B ∪ T_ext))) (qFilter inp.Q inp.B) G) (weightedGreenCol (cutBoxD inp.Q y_pre) (qFilter inp.Q inp.B) G) 0 α).PosDef)
    (hscore_cap : ∀ i : {x // x ∈ qFilter inp.Q (inp.A0 \ (inp.B ∪ T_ext))},
      rowScore (cutBoxX inp.Q y_pre (qFilter inp.Q (inp.A0 \ (inp.B ∪ T_ext))) (qFilter inp.Q inp.B) G)
        (weightedGreenCol (cutBoxD inp.Q y_pre) (qFilter inp.Q inp.B) G) 0 α hM i ≤ 3 * inp.t ^ (1 + ePar)) :
    let DG : Matrix (Torus3D L) (Torus3D L) ℂ := fun i j => if hi : i ∈ inp.Q then if hj : j ∈ inp.Q then (G_sharp - G) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0; let C_core : ℝ := 10000 / c_D ^ 4
    (∀ i ∈ inp.A0 \ (inp.B ∪ T_ext), ∀ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i j‖ ≤ C_core * inp.t ^ ePar) ∧ (∀ i ∈ inp.A0 \ (inp.B ∪ T_ext), inp.t * ∑ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i j‖ ^ 2 ≤ C_core * inp.t ^ ePar) ∧
    (∀ i ∈ inp.A0 \ (inp.B ∪ T_ext), inp.t ^ 2 * ∑ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i j‖ ^ 4 ≤ C_core * inp.t ^ (1 + 3 * ePar)) ∧ (inp.t * ∑ i ∈ inp.A0 \ (inp.B ∪ T_ext), ∑ j ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i j‖ ^ 2 ≤ C_core * (inp.B.card : ℝ) / inp.t) ∧
    (∑ i ∈ inp.A0 \ (inp.B ∪ T_ext), ‖DG i i‖ ^ 2 ≤ C_core * (inp.B.card : ℝ) * inp.t ^ (ePar - 1)) := by
  intro DG C_core; set A_Q := qFilter inp.Q (inp.A0 \ T_ext); set B_Q := qFilter inp.Q inp.B; set R_Q := qFilter inp.Q (inp.A0 \ (inp.B ∪ T_ext))
  set X := cutBoxX inp.Q y_pre R_Q B_Q G; set P := weightedGreenCol (cutBoxD inp.Q y_pre) B_Q G; set U := scoreMat X P 0 α hM; set Z := cutBoxZ inp.Q y_pre R_Q (G_sharp - G)
  have hD_nn : ∀ x : {a // a ∈ inp.Q}, 0 ≤ cutBoxD inp.Q y_pre x := fun x => by
    unfold cutBoxD
    by_cases hxA : x.1 ∈ inp.A0 \ T_ext
    · by_cases hxB : x.1 ∈ inp.B
      · exact le_trans (mul_nonneg hcD.le inp.ht_pos.le) (hB_damp x.1 hxB)
      · exact le_trans (mul_nonneg hcD.le inp.ht_pos.le) (hR_eq x.1 (by
          simp only [Finset.mem_sdiff, Finset.mem_union] at hxA ⊢; exact ⟨hxA.1, fun h => h.elim hxB hxA.2⟩))
    · rw [hT_real x.1 x.2 hxA, neg_zero]
  have hD_supp : ∀ x : {a // a ∈ inp.Q}, x ∉ A_Q → cutBoxD inp.Q y_pre x = 0 := fun x hx => by simp [cutBoxD, hT_real x.1 x.2 (by simpa [A_Q, qFilter] using hx)]
  have hBA_Q : B_Q ⊆ A_Q := fun x hx => by
    have hxB : x.1 ∈ inp.B := by simpa [B_Q, qFilter] using hx
    have hxnotT : x.1 ∉ T_ext := fun hxT => by have h0 : (y_pre x.1).im = 0 := hT_real x.1 x.2 (by simp [hxT]); linarith [hB_damp x.1 hxB, mul_pos hcD inp.ht_pos]
    simp only [A_Q, qFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; exact ⟨inp.hB_sub_A0 hxB, hxnotT⟩
  have hRA_Q : R_Q ⊆ A_Q := fun x hx => by simp only [A_Q, R_Q, qFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union] at hx ⊢; exact ⟨hx.1, fun h => hx.2 (Or.inr h)⟩
  rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG hGA hAGs hGAs
  obtain ⟨_, _, hZ_U, _, hZ_tr, hZ_hs, hK_op⟩ :=
    core_completion_woodbury_and_Z_bounds (cutBoxH0 inp.Q y_pre) (cutBoxH0_transpose inp.Q y_pre)
      (cutBoxD inp.Q y_pre) hD_nn A_Q B_Q R_Q hD_supp hBA_Q hRA_Q
      (fun j hj => lt_of_lt_of_le (mul_pos hcD inp.ht_pos) (hB_damp j.1 (by simpa [B_Q, qFilter] using hj)))
      E G G_sharp (fun x => vB_tor x.1) (fun x hx => hvB_supp x.1 (by simpa [B_Q, qFilter] using hx))
      hα hAG hGA hAGs hGAs hGs_sym hG_op hGs_op hS_sharp hFR_sharp hM
  have hK_le14 : OpNormLe _ 14 := opNormLe_mono hK_op (by
    have h1 : Real.sqrt α * Real.sqrt C_G ≤ 1 := by rw [← Real.sqrt_mul hα]; exact Real.sqrt_le_one.mpr heq9_G
    have h2 : Real.sqrt α * Real.sqrt C_Gs ≤ 1 := by rw [← Real.sqrt_mul hα]; exact Real.sqrt_le_one.mpr heq9_Gs
    linarith)
  have hBQ_card : Fintype.card {x // x ∈ B_Q} = inp.B.card := by
    rw [Fintype.card_coe]
    exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [B_Q, qFilter] using hx)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, inp.hA0_sub_Q (inp.hB_sub_A0 hb)⟩, by simpa [B_Q, qFilter] using hb, rfl⟩)
  have hU_op : OpNormLe U 1 := (scoreMat_contraction_bounds X P le_rfl hα hM).2.1; have hm_nn : 0 ≤ 3 * inp.t ^ (1 + ePar) := mul_nonneg (by norm_num) (Real.rpow_nonneg inp.ht_pos.le _)
  obtain ⟨hZ_ent, hZ_row, _, hZ_d2, hZ_r4⟩ := core_completion_score_estimates Z U _ hZ_U hU_op hK_le14 (by rwa [hBQ_card] at hZ_tr) hm_nn hscore_cap
  have hZ_norm : ∀ i j : {x // x ∈ R_Q}, 2 * c_D * inp.t * ‖(G_sharp - G) i.1 j.1‖ ≤ ‖Z i j‖ := fun i j => by
    simp only [Z, cutBoxZ, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, submat,
      norm_mul, show ‖(2 : ℂ) * Complex.I‖ = 2 by simp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hDi := Real.sqrt_le_sqrt (hR_eq i.1.1 (by simpa [R_Q, qFilter] using i.2)); have hDj := Real.sqrt_le_sqrt (hR_eq j.1.1 (by simpa [R_Q, qFilter] using j.2))
    have hmul : c_D * inp.t ≤ Real.sqrt (cutBoxD inp.Q y_pre i.1) * Real.sqrt (cutBoxD inp.Q y_pre j.1) := by have := mul_le_mul hDi hDj (Real.sqrt_nonneg _) (Real.sqrt_nonneg _); rwa [Real.mul_self_sqrt (mul_nonneg hcD.le inp.ht_pos.le)] at this
    calc 2 * c_D * inp.t * ‖(G_sharp - G) i.1 j.1‖
        ≤ 2 * (Real.sqrt (cutBoxD inp.Q y_pre i.1) * Real.sqrt (cutBoxD inp.Q y_pre j.1)) * ‖(G_sharp - G) i.1 j.1‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = 2 * (Real.sqrt (cutBoxD inp.Q y_pre i.1) * ‖(G_sharp - G) i.1 j.1‖ * Real.sqrt (cutBoxD inp.Q y_pre j.1)) := by ring
  have ht_pos := inp.ht_pos
  have hZ_sq : ∀ i j : {x // x ∈ R_Q}, (2 * c_D * inp.t) ^ 2 * ‖DG i.1.1 j.1.1‖ ^ 2 ≤ ‖Z i j‖ ^ 2 := fun i j => by
    have hDG : DG i.1.1 j.1.1 = (G_sharp - G) i.1 j.1 := by dsimp only [DG]; rw [dite_eq_left i.1.2, dite_eq_left j.1.2]
    rw [hDG, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hZ_norm i j) 2
  have hZ_p4 : ∀ i j : {x // x ∈ R_Q}, (2 * c_D * inp.t) ^ 4 * ‖DG i.1.1 j.1.1‖ ^ 4 ≤ ‖Z i j‖ ^ 4 := fun i j => by
    have hDG : DG i.1.1 j.1.1 = (G_sharp - G) i.1 j.1 := by dsimp only [DG]; rw [dite_eq_left i.1.2, dite_eq_left j.1.2]
    rw [hDG, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hZ_norm i j) 4
  have hsum_R : ∀ f : Torus3D L → ℝ, ∑ x ∈ inp.A0 \ (inp.B ∪ T_ext), f x = ∑ r : {x // x ∈ R_Q}, f r.1.1 := fun f => by
    symm
    refine Finset.sum_bij (fun r _ => r.1.1) (fun r _ => (Finset.mem_filter.mp r.2).2)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      (fun x hx => ⟨⟨⟨x, inp.hA0_sub_Q (Finset.mem_sdiff.mp hx).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hpow1 : inp.t ^ (1 + ePar) = inp.t * inp.t ^ ePar := by rw [Real.rpow_add ht_pos, Real.rpow_one]
  have hpow3 : inp.t ^ (1 + 3 * ePar) = (inp.t ^ (1 + ePar)) ^ 3 / inp.t ^ 2 := by
    have h1 : (inp.t ^ (1 + ePar)) ^ 3 = inp.t ^ (3 * (1 + ePar)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
    rw [h1, show inp.t ^ 2 = inp.t ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub ht_pos]; congr 1; ring
  have hpowm : inp.t ^ (ePar - 1) = inp.t ^ (1 + ePar) / inp.t ^ 2 := by rw [show inp.t ^ 2 = inp.t ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub ht_pos]; congr 1; ring
  have hsq1 : c_D ^ 2 ≤ 1 := by nlinarith only [hcD, hcD1]
  have hcD4 : c_D ^ 4 ≤ c_D ^ 2 := by nlinarith only [sq_nonneg c_D, hsq1]
  have hcD4_1 : c_D ^ 4 ≤ c_D := by nlinarith only [hcD, hcD1, sq_nonneg c_D, hcD4]
  have hC1 : 21 / (2 * c_D) ≤ C_core := by unfold C_core; rw [div_le_div_iff₀ (by positivity) (pow_pos hcD 4)]; nlinarith only [hcD, hcD4_1]
  have hC2 : 147 / (4 * c_D ^ 2) ≤ C_core := by unfold C_core; rw [div_le_div_iff₀ (by positivity) (pow_pos hcD 4)]; nlinarith only [hcD, hcD4]
  have hC3 : 14 ^ 4 * 27 / (256 * c_D ^ 4) ≤ C_core := by unfold C_core; rw [div_le_div_iff₀ (by positivity) (pow_pos hcD 4)]; nlinarith only [pow_pos hcD 4]
  have hC4 : 1 / c_D ^ 2 ≤ C_core := by unfold C_core; rw [div_le_div_iff₀ (pow_pos hcD 2) (pow_pos hcD 4)]; nlinarith only [hcD, hcD4]
  have hC5 : 42 / (4 * c_D ^ 2) ≤ C_core := by unfold C_core; rw [div_le_div_iff₀ (by positivity) (pow_pos hcD 4)]; nlinarith only [hcD, hcD4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj; let ri : {x // x ∈ R_Q} := ⟨⟨i, inp.hA0_sub_Q (Finset.mem_sdiff.mp hi).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let rj : {x // x ∈ R_Q} := ⟨⟨j, inp.hA0_sub_Q (Finset.mem_sdiff.mp hj).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩; have h1 := (hZ_norm ri rj).trans (hZ_ent ri rj)
    have hsq : Real.sqrt (Traces.vecNormSq (matRow U ri) * Traces.vecNormSq (matRow U rj)) ≤ 3 * inp.t ^ (1 + ePar) := by rw [← Real.sqrt_sq hm_nn, sq]; exact Real.sqrt_le_sqrt (mul_le_mul (hscore_cap ri) (hscore_cap rj) (Traces.vecNormSq_nonneg _) hm_nn)
    have h2 : 2 * c_D * inp.t * ‖DG i j‖ ≤ 21 * (inp.t * inp.t ^ ePar) := by
      have hDG : DG i j = (G_sharp - G) ri.1 rj.1 := by dsimp only [DG, ri, rj]; rw [dite_eq_left ri.1.2, dite_eq_left rj.1.2]
      rw [hDG, ← hpow1]; linarith only [h1, hsq]
    have h3 : ‖DG i j‖ ≤ (21 / (2 * c_D)) * inp.t ^ ePar := by
      rw [show (21 / (2 * c_D)) * inp.t ^ ePar = (21 * (inp.t * inp.t ^ ePar)) / (2 * c_D * inp.t) by field_simp [hcD.ne', ht_pos.ne']]
      exact (le_div_iff₀' (by positivity)).mpr h2
    exact h3.trans (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg ht_pos.le _))
  · intro i hi; let ri : {x // x ∈ R_Q} := ⟨⟨i, inp.hA0_sub_Q (Finset.mem_sdiff.mp hi).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩; rw [hsum_R]
    have hsum_le : (2 * c_D * inp.t) ^ 2 * ∑ j : {x // x ∈ R_Q}, ‖DG ri.1.1 j.1.1‖ ^ 2 ≤ 147 * (inp.t * inp.t ^ ePar) := by
      rw [Finset.mul_sum, ← hpow1]; have h147 : (14 ^ 2 / 4 : ℝ) * (3 * inp.t ^ (1 + ePar)) = 147 * inp.t ^ (1 + ePar) := by ring
      calc ∑ j : {x // x ∈ R_Q}, (2 * c_D * inp.t) ^ 2 * ‖DG ri.1.1 j.1.1‖ ^ 2
          ≤ Traces.vecNormSq (matRow Z ri) := Finset.sum_le_sum fun j _ => hZ_sq ri j
        _ ≤ (14 ^ 2 / 4) * Traces.vecNormSq (matRow U ri) := hZ_row ri
        _ ≤ (14 ^ 2 / 4) * (3 * inp.t ^ (1 + ePar)) := mul_le_mul_of_nonneg_left (hscore_cap ri) (by norm_num)
        _ = 147 * inp.t ^ (1 + ePar) := h147
    have hdiv : inp.t * ∑ j : {x // x ∈ R_Q}, ‖DG i j.1.1‖ ^ 2 ≤ (147 / (4 * c_D ^ 2)) * inp.t ^ ePar := by
      rw [show (147 / (4 * c_D ^ 2)) * inp.t ^ ePar = (147 * (inp.t * inp.t ^ ePar)) / (4 * c_D ^ 2 * inp.t) by field_simp [hcD.ne', ht_pos.ne'], le_div_iff₀' (by positivity)]
      have hring : 4 * c_D ^ 2 * inp.t * (inp.t * ∑ j : {x // x ∈ R_Q}, ‖DG i j.1.1‖ ^ 2) = (2 * c_D * inp.t) ^ 2 * ∑ j : {x // x ∈ R_Q}, ‖DG ri.1.1 j.1.1‖ ^ 2 := by ring
      linarith only [hsum_le, hring]
    exact hdiv.trans (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg ht_pos.le _))
  · intro i hi; let ri : {x // x ∈ R_Q} := ⟨⟨i, inp.hA0_sub_Q (Finset.mem_sdiff.mp hi).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩; rw [hsum_R, hpow3]
    have hsum_le : (2 * c_D * inp.t) ^ 4 * ∑ j : {x // x ∈ R_Q}, ‖DG ri.1.1 j.1.1‖ ^ 4 ≤ (14 ^ 4 / 16) * (3 * inp.t ^ (1 + ePar)) ^ 3 := by
      rw [Finset.mul_sum]
      calc ∑ j : {x // x ∈ R_Q}, (2 * c_D * inp.t) ^ 4 * ‖DG ri.1.1 j.1.1‖ ^ 4
          ≤ ∑ j : {x // x ∈ R_Q}, ‖Z ri j‖ ^ 4 := Finset.sum_le_sum fun j _ => hZ_p4 ri j
        _ ≤ (14 ^ 4 / 16) * (Traces.vecNormSq (matRow U ri)) ^ 2 * (3 * inp.t ^ (1 + ePar)) := hZ_r4 ri
        _ ≤ (14 ^ 4 / 16) * (3 * inp.t ^ (1 + ePar)) ^ 2 * (3 * inp.t ^ (1 + ePar)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Traces.vecNormSq_nonneg _) (hscore_cap ri) 2) (by positivity)) hm_nn
        _ = (14 ^ 4 / 16) * (3 * inp.t ^ (1 + ePar)) ^ 3 := by ring
    have hdiv : inp.t ^ 2 * ∑ j : {x // x ∈ R_Q}, ‖DG i j.1.1‖ ^ 4 ≤
        (14 ^ 4 * 27 / (256 * c_D ^ 4)) * ((inp.t ^ (1 + ePar)) ^ 3 / inp.t ^ 2) := by
      rw [show (14 ^ 4 * 27 / (256 * c_D ^ 4)) * ((inp.t ^ (1 + ePar)) ^ 3 / inp.t ^ 2) =
        ((14 ^ 4 / 16) * (3 * inp.t ^ (1 + ePar)) ^ 3) / (16 * c_D ^ 4 * inp.t ^ 2) by field_simp [hcD.ne', ht_pos.ne']; ring,
        le_div_iff₀' (by positivity)]
      have hring : 16 * c_D ^ 4 * inp.t ^ 2 * (inp.t ^ 2 * ∑ j : {x // x ∈ R_Q}, ‖DG i j.1.1‖ ^ 4) = (2 * c_D * inp.t) ^ 4 * ∑ j : {x // x ∈ R_Q}, ‖DG ri.1.1 j.1.1‖ ^ 4 := by ring
      linarith only [hsum_le, hring]
    exact hdiv.trans (mul_le_mul_of_nonneg_right hC3 (by positivity))
  · rw [hsum_R]; simp_rw [hsum_R]; rw [hBQ_card] at hZ_hs
    have hsum_le : (2 * c_D * inp.t) ^ 2 * ∑ i : {x // x ∈ R_Q}, ∑ j : {x // x ∈ R_Q}, ‖DG i.1.1 j.1.1‖ ^ 2 ≤ 4 * (inp.B.card : ℝ) := by rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hZ_sq i j).trans hZ_hs
    have hdiv : inp.t * ∑ i : {x // x ∈ R_Q}, ∑ j : {x // x ∈ R_Q}, ‖DG i.1.1 j.1.1‖ ^ 2 ≤ (1 / c_D ^ 2) * (inp.B.card : ℝ) / inp.t := by
      rw [show (1 / c_D ^ 2) * (inp.B.card : ℝ) / inp.t = (4 * (inp.B.card : ℝ)) / (4 * c_D ^ 2 * inp.t) by field_simp [hcD.ne', ht_pos.ne'], le_div_iff₀' (by positivity)]
      have hring : 4 * c_D ^ 2 * inp.t * (inp.t * ∑ i : {x // x ∈ R_Q}, ∑ j : {x // x ∈ R_Q}, ‖DG i.1.1 j.1.1‖ ^ 2) = (2 * c_D * inp.t) ^ 2 * ∑ i : {x // x ∈ R_Q}, ∑ j : {x // x ∈ R_Q}, ‖DG i.1.1 j.1.1‖ ^ 2 := by ring
      linarith only [hsum_le, hring]
    exact hdiv.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC4 (Nat.cast_nonneg _)) ht_pos.le)
  · rw [hsum_R, hpowm]; have hsum_le : (2 * c_D * inp.t) ^ 2 * ∑ i : {x // x ∈ R_Q}, ‖DG i.1.1 i.1.1‖ ^ 2 ≤ 14 * (inp.B.card : ℝ) * (3 * inp.t ^ (1 + ePar)) := by rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun i _ => hZ_sq i i).trans hZ_d2
    have hdiv : ∑ i : {x // x ∈ R_Q}, ‖DG i.1.1 i.1.1‖ ^ 2 ≤ (42 / (4 * c_D ^ 2)) * (inp.B.card : ℝ) * (inp.t ^ (1 + ePar) / inp.t ^ 2) := by
      rw [show (42 / (4 * c_D ^ 2)) * (inp.B.card : ℝ) * (inp.t ^ (1 + ePar) / inp.t ^ 2) =
        (14 * (inp.B.card : ℝ) * (3 * inp.t ^ (1 + ePar))) / (4 * c_D ^ 2 * inp.t ^ 2) by field_simp [hcD.ne', ht_pos.ne']; ring,
        le_div_iff₀' (by positivity)]
      have hring : 4 * c_D ^ 2 * inp.t ^ 2 * ∑ i : {x // x ∈ R_Q}, ‖DG i.1.1 i.1.1‖ ^ 2 = (2 * c_D * inp.t) ^ 2 * ∑ i : {x // x ∈ R_Q}, ‖DG i.1.1 i.1.1‖ ^ 2 := by ring
      linarith only [hsum_le, hring]
    exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5 (Nat.cast_nonneg _)) (by positivity))

/-! ### 3C. Exterior-Contact Location, Product Query Law, Moments & Woodbury -/
/-- **Exterior-Contact Location Theorem:** For `0 < t ≤ t_loc` and any exterior edit set `T_ext ⊆ A₀ \ B` of size `≤ t^{-(1 + e_h)}`: 1. Every exterior active site `x ∈ A₀ \ (B ∪ T_ext)` with row score `≥ 2 t^{1 + e}` lies within `dist_1(x, B) ≤ (1/2) t^{-4}`. 2. Every site reached by `≤ B₀ + 1` queue hops of radius `⌈t^{-u}⌉` from such a primary lies within `dist_1(y, B) ≤ t^{-4}` (hence inside `D.extCoords = K \ B` if active). -/
theorem heat_exterior_contact_location {c_D C_in C_met : ℝ} (B0 : ℕ) (hcD : 0 < c_D) (hCD : c_D ≤ C_in) (hCin : 1 ≤ C_in) (hCmet : 0 ≤ C_met) :
    ∃ t_loc : ℝ, 0 < t_loc ∧ t_loc ≤ 1 / 2 ∧
      ∀ {L : ℕ} [NeZero L] (D : HeatEntryData L),
        D.c_D = c_D → D.C_in = C_in → D.C_met = C_met → D.inp.B0 = B0 → D.inp.t ≤ t_loc →
        (∀ (T_ext : Finset (Torus3D L)) (_hT_sub : T_ext ⊆ D.inp.A0 \ D.inp.B)
          (_hT_card : (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)))
          (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {x // x ∈ D.inp.Q} {x // x ∈ D.inp.Q} ℂ)
          {β α : ℝ} (_hβ : 0 ≤ β) (_hα : 0 ≤ α),
          let A := D.inp.A0 \ T_ext; let R := A \ D.inp.B; let B_Q := qFilter D.inp.Q D.inp.B; let R_Q := qFilter D.inp.Q R
          (∀ x ∈ D.inp.Q, x ∉ A → (y x).im = 0) →
          (∀ x ∈ A, c_D * D.inp.t ≤ -(y x).im ∧ -(y x).im ≤ C_in * D.inp.t) →
          cutSchrodingerMat L D.inp.Q y E * G = 1 → G * cutSchrodingerMat L D.inp.Q y E = 1 →
          ∀ (hM : (regMat (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) β α).PosDef)
            (i : {x // x ∈ R_Q}),
            2 * D.inp.t ^ (1 + ePar) ≤ rowScore (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) β α hM i →
            ∃ b ∈ D.inp.B, (torusL1Dist L i.1.1 b : ℝ) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-4 : ℝ)) ∧
        (∀ (x₀ y : Torus3D L),
          (∃ b ∈ D.inp.B, (torusL1Dist L x₀ b : ℝ) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-4 : ℝ)) →
          (torusL1Dist L y x₀ : ℝ) ≤ ((B0 + 1 : ℕ) : ℝ) * (Nat.ceil (D.inp.t ^ (-uPar)) : ℝ) →
          ∃ b ∈ D.inp.B, (torusL1Dist L y b : ℝ) ≤ D.inp.t ^ (-4 : ℝ)) := by
  let K_loc : ℝ := max 1 ((12 * Real.sqrt (C_in / c_D) / c_D * Real.exp 2) ^ 2)
  obtain ⟨t_exp, hte_pos, _, hte_bd⟩ := exists_threshold_poly_stretched_exp (C_poly := K_loc) (M := 3 + ePar) (c := c_D / 96) (c' := 0) (γ_lo := 1) (γ_hi := 3) (le_max_left _ _) (by unfold ePar; norm_num) (by positivity) le_rfl zero_lt_one (by norm_num)
  let t_loc : ℝ := min (1 / 2) (min t_exp (min (12 / c_D) (min (1 / (8 * (C_met + 2))) (1 / (4 * ((B0 + 1 : ℕ) : ℝ))))))
  refine ⟨t_loc, lt_min (by norm_num) (lt_min hte_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))), min_le_left _ _, fun {L} _ D hcDeq hCineq hCmeq hB0eq ht_le => ?_⟩
  have ht0 : 0 < D.inp.t := D.inp.ht_pos; have ht_half : D.inp.t ≤ 1 / 2 := ht_le.trans (min_le_left _ _); have ht1 : D.inp.t ≤ 1 := ht_half.trans (by norm_num); have ht_exp : D.inp.t ≤ t_exp := ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_cD : D.inp.t ≤ 12 / c_D := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); have ht_met : D.inp.t ≤ 1 / (8 * (C_met + 2)) := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have ht_B0 : D.inp.t ≤ 1 / (4 * ((B0 + 1 : ℕ) : ℝ)) := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  constructor
  · intro T_ext hT_sub hT_card y E G β α hβ hα A R B_Q R_Q hreal_T hdamp hAG hGA hM i hscore; let A_Q := qFilter D.inp.Q A
    by_contra hfar; push Not at hfar
    have hQA : D.inp.Q \ A = (D.inp.Q \ D.inp.A0) ∪ T_ext := by
      ext w; simp only [A, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hwQ, hwA⟩ => if hA0 : w ∈ D.inp.A0 then Or.inr (by tauto) else Or.inl ⟨hwQ, hA0⟩, fun h => h.elim (fun ⟨hwQ, hw0⟩ => ⟨hwQ, fun ⟨h0, _⟩ => hw0 h0⟩) (fun hwT => ⟨D.inp.hA0_sub_Q (Finset.mem_sdiff.mp (hT_sub hwT)).1, fun ⟨_, hnt⟩ => hnt hwT⟩)⟩
    set D_far : ℝ := (1 / 8 : ℝ) * D.inp.t ^ (-4 : ℝ)
    have hDfar1 : 1 < D_far := by
      have h16 : (16 : ℝ) ≤ D.inp.t ^ (-4 : ℝ) := by
        have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (D.inp.t⁻¹) ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by rw [le_inv_comm₀ zero_lt_two ht0]; norm_num; exact ht_half) (by norm_num); rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le] at h1; have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
        linarith only [h1, h24]
      dsimp only [D_far]; linarith only [h16]
    have hcd_far : ∀ b ∈ D.inp.B, D_far ≤ collapsedDist L (D.inp.Q \ A) i.1.1 b := fun b hb => by
      have h1 := collapsedDist_union_ge_sub_two_card D.hL3 (D.inp.Q \ D.inp.A0) T_ext i.1.1 b; have h0 := D.hmetric0 i.1.1 b; rw [hCmeq] at h0; rw [hQA]; have hlt : (1 / 2 : ℝ) * D.inp.t ^ (-4 : ℝ) < (torusL1Dist L i.1.1 b : ℝ) := hfar b hb
      have hpow_eh : D.inp.t ^ (-(1 + ehPar)) ≤ D.inp.t ^ (-(103 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar; norm_num)
      have hpow_gap : (C_met + 2) * D.inp.t ^ (-(103 / 100 : ℝ)) ≤ (1 / 8 : ℝ) * D.inp.t ^ (-4 : ℝ) := by
        have h297 : D.inp.t ^ (297 / 100 : ℝ) ≤ D.inp.t := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 : ℝ) ≤ 297 / 100)
        have hmul : (C_met + 2) * D.inp.t ^ (297 / 100 : ℝ) ≤ 1 / 8 := by have hle := (le_div_iff₀ (by positivity : 0 < 8 * (C_met + 2))).mp ht_met; nlinarith only [hle, h297, hCmet]
        have hrel : D.inp.t ^ (-(103 / 100 : ℝ)) = D.inp.t ^ (297 / 100 : ℝ) * D.inp.t ^ (-4 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
        rw [hrel, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg ht0.le _)
      dsimp only [D_far]; linarith only [h1, h0, hlt, hT_card, hpow_eh, hpow_gap]
    have hct24 : c_D * D.inp.t ≤ 24 := by have h1 := (le_div_iff₀ hcD).mp ht_cD; linarith only [h1]
    have hdec := cutBox_far_row_score_decay D.hL3 D.inp.Q A D.inp.B R
      (Finset.sdiff_subset.trans D.inp.hA0_sub_Q)
      (fun b hb => Finset.mem_sdiff.mpr ⟨D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hT_sub hT)).2 hb⟩)
      Finset.sdiff_subset (fun x hx hxB => Finset.mem_sdiff.mpr ⟨hx, hxB⟩) D.inp.hB_ne y E G
      hcD hCD ht0 hct24 hβ hα hDfar1 hreal_T (fun x hx => (hdamp x hx).1) (fun x hx => (hdamp x hx).2)
      hAG hGA A_Q B_Q R_Q rfl rfl rfl hM i hcd_far
    have h4c : 2 * (c_D / 24) * D.inp.t ≤ 2 := by have h1 := (le_div_iff₀ hcD).mp ht_cD; linarith only [h1]
    have hexp_arg : c_D / 24 * D.inp.t * D_far = (c_D / 192) * D.inp.t ^ (-3 : ℝ) := by
      dsimp only [D_far]
      have h1 : D.inp.t * D.inp.t ^ (-4 : ℝ) = D.inp.t ^ (-3 : ℝ) := by
        calc D.inp.t * D.inp.t ^ (-4 : ℝ) = D.inp.t ^ (1 : ℝ) * D.inp.t ^ (-4 : ℝ) := by rw [Real.rpow_one]
          _ = D.inp.t ^ ((1 : ℝ) + (-4 : ℝ)) := (Real.rpow_add ht0 _ _).symm
          _ = D.inp.t ^ (-3 : ℝ) := by norm_num
      calc c_D / 24 * D.inp.t * ((1 / 8 : ℝ) * D.inp.t ^ (-4 : ℝ))
          = (c_D / 192) * (D.inp.t * D.inp.t ^ (-4 : ℝ)) := by ring
        _ = (c_D / 192) * D.inp.t ^ (-3 : ℝ) := by rw [h1]
    have hbase_le : 12 * Real.sqrt (C_in / c_D) / (c_D * D.inp.t) * Real.exp (2 * (c_D / 24) * D.inp.t) *
        Real.exp (-(c_D / 24 * D.inp.t * D_far)) ≤
        (12 * Real.sqrt (C_in / c_D) / c_D * Real.exp 2) * D.inp.t⁻¹ * Real.exp (-(c_D / 192) * D.inp.t ^ (-3 : ℝ)) := by
      rw [hexp_arg, show 12 * Real.sqrt (C_in / c_D) / (c_D * D.inp.t) = 12 * Real.sqrt (C_in / c_D) / c_D * D.inp.t⁻¹ by field_simp [hcD.ne', ht0.ne']]
      have he2 : Real.exp (2 * (c_D / 24) * D.inp.t) ≤ Real.exp 2 := Real.exp_le_exp.mpr h4c; have hmul := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 12 * Real.sqrt (C_in / c_D) / c_D * D.inp.t⁻¹)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(c_D / 192 * D.inp.t ^ (-3 : ℝ)))).le; have hneg : -(c_D / 192 * D.inp.t ^ (-3 : ℝ)) = -(c_D / 192) * D.inp.t ^ (-3 : ℝ) := by ring
      rw [hneg] at hmul2 ⊢; linarith only [hmul2]
    have hsq_le : rowScore (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) β α hM i ≤
        K_loc * D.inp.t ^ (-2 : ℝ) * Real.exp (-(c_D / 96) * D.inp.t ^ (-3 : ℝ)) := by
      refine hdec.trans ((pow_le_pow_left₀ (by positivity) hbase_le 2).trans ?_); have hexp2 : (Real.exp (-(c_D / 192) * D.inp.t ^ (-3 : ℝ))) ^ 2 = Real.exp (-(c_D / 96) * D.inp.t ^ (-3 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have ht2 : (D.inp.t⁻¹) ^ 2 = D.inp.t ^ (-2 : ℝ) := by rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      rw [mul_pow, mul_pow, hexp2, ht2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le
    have hsmall := hte_bd D.inp.t ht0 ht_exp; simp only [zero_mul, neg_zero, Real.exp_zero] at hsmall; have hrel2 : D.inp.t ^ (-2 : ℝ) = D.inp.t ^ (-(3 + ePar)) * D.inp.t ^ (1 + ePar) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have hlt2 : K_loc * D.inp.t ^ (-2 : ℝ) * Real.exp (-(c_D / 96) * D.inp.t ^ (-3 : ℝ)) ≤ D.inp.t ^ (1 + ePar) := by
      rw [hrel2, show K_loc * (D.inp.t ^ (-(3 + ePar)) * D.inp.t ^ (1 + ePar)) * Real.exp (-(c_D / 96) * D.inp.t ^ (-3 : ℝ)) = (K_loc * D.inp.t ^ (-(3 + ePar)) * Real.exp (-(c_D / 96) * D.inp.t ^ (-3 : ℝ))) * D.inp.t ^ (1 + ePar) by ring]
      simpa using mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg ht0.le _)
    linarith [Real.rpow_pos_of_pos ht0 (1 + ePar)]
  · rintro x₀ y ⟨b, hbB, hx₀b⟩ hyx₀; refine ⟨b, hbB, ?_⟩; have htri : (torusL1Dist L y b : ℝ) ≤ (torusL1Dist L y x₀ : ℝ) + (torusL1Dist L x₀ b : ℝ) := by exact_mod_cast torusL1Dist_triangle L y x₀ b
    have hceil : (Nat.ceil (D.inp.t ^ (-uPar)) : ℝ) ≤ 2 * D.inp.t ^ (-1 : ℝ) := by
      have h1 : D.inp.t ^ (-uPar) ≤ D.inp.t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold uPar; norm_num); have h2 : (1 : ℝ) ≤ D.inp.t ^ (-1 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg ht0.le (-uPar))]
    have hstep : ((B0 + 1 : ℕ) : ℝ) * (2 * D.inp.t ^ (-1 : ℝ)) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-4 : ℝ) := by
      have h3 : D.inp.t ^ (3 : ℝ) ≤ D.inp.t := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 : ℝ) ≤ 3)
      have h4B : 4 * ((B0 + 1 : ℕ) : ℝ) * D.inp.t ^ (3 : ℝ) ≤ 1 := by have hle := (le_div_iff₀ (by positivity : 0 < 4 * ((B0 + 1 : ℕ) : ℝ))).mp ht_B0; nlinarith
      have hrel : D.inp.t ^ (-1 : ℝ) = D.inp.t ^ (3 : ℝ) * D.inp.t ^ (-4 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
      rw [hrel]; have hmul := mul_le_mul_of_nonneg_right h4B (Real.rpow_nonneg ht0.le (-4 : ℝ)); linarith
    linarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) (B0 + 1))]
/-- Exact independent binary product space on queryable exterior sites `K \ B`. -/
def heatExtProductSpace {L : ℕ} [NeZero L] (D : HeatEntryData L) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2) :
    FiniteProductSpace {x // x ∈ D.extCoords} (fun _ => Bool) where
  margin x s := heatProb (D.inp.b_ext x.1) D.inp.lam D.inp.t_f s
  margin_nonneg x s := heatProb_nonneg (D.hb_ext x.1 x.2) (D.inp.htf_le_sq.trans (by nlinarith [D.inp.ht_pos])) hpos s
  margin_sum_one _ := heatProb_sum_one hpos
/-- Reversal predicate for binary query bit `s` against prestate real report `b`. -/
def heatIsReversal (b : ℝ) (s : Bool) : Bool :=
  if 0 ≤ b then !s else s
/-- **Prestate Denominator Floor & Conditional Moment Package:** Under explicit uniform thresholds `lam ≤ lam_den`, `t ≤ t_den` and passive diagonal cap `‖G_{xx}‖ ≤ 2 A_bound`, proves `c_den = 1/2` denominator floors and wires directly into `HeatDynamics.heatCoeff_pointwise_bounds`, `heatQuery_coeff_moments`, `heatReversalProb_le_div_lam_sq`, and `heatNonReversal_delta_le`. -/
theorem heat_prestate_coeff_moments {c_D C_in A_bound : ℝ} (_hcD : 0 < c_D) (hCin : 1 ≤ C_in) (hA : 1 ≤ A_bound) :
    let lam_den : ℝ := min (1 / 2) (1 / (64 * C_in * (4 * A_bound + C_in + 2))); let t_den : ℝ := min (1 / 4) (1 / (32 * C_in ^ 2 * (4 * A_bound + C_in + 2))); let M_z : ℝ := 2 + 2 * C_in; let C_z2 : ℝ := 2 + 8 * C_in ^ 2; let C_pt : ℝ := 2 * (2 + C_in); let C_1 : ℝ := 4 * max C_in C_z2
    let C_2 : ℝ := 4 * max (1 + 8 * C_in + 4 * C_in ^ 2) (6 * M_z * C_z2); let C_4 : ℝ := C_pt ^ 2 * (4 + C_2 * (1 + 4 * A_bound + C_in))
    0 < lam_den ∧ 0 < t_den ∧ 0 < C_pt ∧ 0 < C_1 ∧ 0 < C_2 ∧ 0 < C_4 ∧
    ∀ {b t t_f lam : ℝ} {r G_xx : ℂ},
      0 < t → t ≤ t_den → 0 < lam → lam ≤ lam_den → t ≤ lam ^ 2 → 0 ≤ t_f → t_f ≤ t ^ 2 →
      b ^ 2 + t = lam ^ 2 → ‖r‖ ≤ C_in → c_D ≤ r.im → ‖G_xx‖ ≤ 2 * A_bound →
      (1 / 2 : ℝ) ≤ ‖heatA b t r‖ ∧ ‖heatA b t r‖ ≤ 2 ∧
      (∀ s : Bool, (1 / 2 : ℝ) ≤ ‖1 + heatXi t (heatDelta b lam t_f s) r * G_xx‖ ∧
        |heatDelta b lam t_f s| ≤ 2 * lam ∧
        ‖heatCoeff t (heatDelta b lam t_f s) r G_xx‖ ≤ C_pt * lam / Real.sqrt t) ∧
      (∀ s : Bool, heatIsReversal b s = false →
        |heatDelta b lam t_f s| ≤ Real.sqrt 2 * Real.sqrt t ∧
        ‖heatCoeff t (heatDelta b lam t_f s) r G_xx‖ ≤ C_pt) ∧
      (∑ s : Bool, heatProb b lam t_f s * (if heatIsReversal b s then (1 : ℝ) else 0)) ≤ t / lam ^ 2 ∧
      ‖∑ s : Bool, (heatProb b lam t_f s : ℂ) * heatCoeff t (heatDelta b lam t_f s) r G_xx‖ ≤ C_1 * Real.sqrt t * (‖heatDefect b t r G_xx‖ + t) ∧
      |(∑ s : Bool, heatProb b lam t_f s * ‖heatCoeff t (heatDelta b lam t_f s) r G_xx‖ ^ 2) - ‖heatA b t r‖ ^ 2| ≤
        C_2 * (t + ‖heatDefect b t r G_xx‖) ∧
      ∑ s : Bool, heatProb b lam t_f s * ‖heatCoeff t (heatDelta b lam t_f s) r G_xx‖ ^ 4 ≤ C_4 / t := by
  intro lam_den t_den M_z C_z2 C_pt C_1 C_2 C_4; have hlam_pos : 0 < lam_den := lt_min (by norm_num) (by positivity); have ht_den_pos : 0 < t_den := lt_min (by norm_num) (by positivity); have hCz2_pos : 0 < C_z2 := by positivity
  have hC1_pos : 0 < C_1 := mul_pos (by norm_num) (lt_of_lt_of_le (by linarith) (le_max_left _ _)); have hC2_pos : 0 < C_2 := mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_left _ _)); refine ⟨hlam_pos, ht_den_pos, by positivity, hC1_pos, hC2_pos, by positivity, ?_⟩
  intro b t t_f lam r G_xx ht0 ht_le hlam0 hlam_le ht_lam htf0 htf_sq hb hr hrim hGxx; have ht_q : t ≤ 1 / 4 := ht_le.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := ht_q.trans (by norm_num); have hlam_half : lam ≤ 1 / 2 := hlam_le.trans (min_le_left _ _); have hlam1 : lam ≤ 1 := hlam_half.trans (by norm_num); have htf_t : t_f ≤ t := htf_sq.trans (by nlinarith); have htf_half : t_f ≤ lam ^ 2 / 2 := by nlinarith
  have hpos_tf : t_f < lam ^ 2 := by nlinarith
  have hlam_bd : 64 * C_in * (4 * A_bound + C_in + 2) * lam ≤ 1 := by have h1 := (le_div_iff₀ (by positivity : 0 < 64 * C_in * (4 * A_bound + C_in + 2))).mp (hlam_le.trans (min_le_right _ _)); linarith
  have ht_bd : 32 * C_in ^ 2 * (4 * A_bound + C_in + 2) * t ≤ 1 := by have h1 := (le_div_iff₀ (by positivity : 0 < 32 * C_in ^ 2 * (4 * A_bound + C_in + 2))).mp (ht_le.trans (min_le_right _ _)); linarith
  have hb_abs : |b| ≤ lam := le_of_sq_le_sq (by rw [sq_abs]; linarith) hlam0.le
  have hA_diff : ‖heatA b t r - 1‖ ≤ 1 / 2 := by
    have h1 : heatA b t r - 1 = 2 * (b : ℂ) * r - (t : ℂ) * r ^ 2 := by unfold heatA; ring
    rw [h1]
    calc ‖2 * (b : ℂ) * r - (t : ℂ) * r ^ 2‖ ≤ ‖2 * (b : ℂ) * r‖ + ‖(t : ℂ) * r ^ 2‖ := norm_sub_le _ _
      _ = 2 * |b| * ‖r‖ + t * ‖r‖ ^ 2 := by simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; norm_num
      _ ≤ 2 * lam * C_in + t * C_in ^ 2 := by have h1' : 2 * |b| * ‖r‖ ≤ 2 * lam * C_in := mul_le_mul (by linarith) hr (norm_nonneg _) (by positivity); have h2' : t * ‖r‖ ^ 2 ≤ t * C_in ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) ht0.le; linarith
      _ ≤ 1 / 2 := by nlinarith [hCin, hA, hlam0, ht0]
  have hA_lo : (1 / 2 : ℝ) ≤ ‖heatA b t r‖ := by have h1 := norm_sub_norm_le (1 : ℂ) (heatA b t r); rw [norm_one, norm_sub_rev] at h1; linarith
  have hA_hi : ‖heatA b t r‖ ≤ 2 := by have h1 := norm_add_le (1 : ℂ) (heatA b t r - 1); rw [add_sub_cancel, norm_one] at h1; linarith
  have hA_ne : heatA b t r ≠ 0 := fun h0 => by rw [h0, norm_zero] at hA_lo; linarith
  have hU_bd : ‖heatDefect b t r G_xx‖ ≤ 4 * A_bound + C_in := by
    unfold heatDefect
    calc ‖heatA b t r * G_xx - r‖ ≤ ‖heatA b t r‖ * ‖G_xx‖ + ‖r‖ := (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ 2 * (2 * A_bound) + C_in := add_le_add (mul_le_mul hA_hi hGxx (norm_nonneg _) zero_le_two) hr
      _ = 4 * A_bound + C_in := by ring
  have hden1 : ∀ s : Bool, (1 / 2 : ℝ) ≤ ‖1 + 2 * (b : ℂ) * r + r * (heatDelta b lam t_f s : ℂ)‖ := fun s => by
    have hΔ := heatDelta_abs_le hlam0.le ht0.le htf0 hb s
    have hsub : ‖2 * (b : ℂ) * r + r * (heatDelta b lam t_f s : ℂ)‖ ≤ 1 / 2 := by
      calc ‖2 * (b : ℂ) * r + r * (heatDelta b lam t_f s : ℂ)‖ ≤ 2 * |b| * ‖r‖ + ‖r‖ * |heatDelta b lam t_f s| := by
            refine (norm_add_le _ _).trans_eq ?_; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
        _ ≤ 2 * lam * C_in + C_in * (2 * lam) := add_le_add (mul_le_mul (by linarith) hr (norm_nonneg _) (by positivity)) (mul_le_mul hr hΔ (abs_nonneg _) (by positivity))
        _ ≤ 1 / 2 := by nlinarith [hCin, hA, hlam0]
    have htri := norm_sub_norm_le (1 : ℂ) (-(2 * (b : ℂ) * r + r * (heatDelta b lam t_f s : ℂ))); rw [sub_neg_eq_add, norm_one, norm_neg, show 1 + (2 * (b : ℂ) * r + r * (heatDelta b lam t_f s : ℂ)) = 1 + 2 * (b : ℂ) * r + r * (heatDelta b lam t_f s : ℂ) by ring] at htri; linarith
  have hdenG : ∀ s : Bool, (1 / 2 : ℝ) ≤ ‖1 + heatXi t (heatDelta b lam t_f s) r * G_xx‖ := fun s => by
    have hΔ := heatDelta_abs_le hlam0.le ht0.le htf0 hb s
    have hxi : ‖heatXi t (heatDelta b lam t_f s) r‖ ≤ (2 + C_in) * lam := by
      unfold heatXi
      calc ‖(heatDelta b lam t_f s : ℂ) + (t : ℂ) * r‖ ≤ |heatDelta b lam t_f s| + t * ‖r‖ := by
            refine (norm_add_le _ _).trans_eq ?_; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        _ ≤ 2 * lam + lam * C_in := add_le_add hΔ (mul_le_mul (by nlinarith) hr (norm_nonneg _) hlam0.le)
        _ = (2 + C_in) * lam := by ring
    have hmul : ‖heatXi t (heatDelta b lam t_f s) r * G_xx‖ ≤ 1 / 2 := by
      rw [norm_mul]; have h1 : (2 + C_in) * (2 * A_bound) ≤ 6 * C_in * (4 * A_bound + C_in + 2) := by nlinarith only [hCin, hA]
      have h2 : (2 + C_in) * lam * (2 * A_bound) ≤ 6 * C_in * (4 * A_bound + C_in + 2) * lam := by have := mul_le_mul_of_nonneg_right h1 hlam0.le; linarith only [this]
      exact (mul_le_mul hxi hGxx (norm_nonneg _) (by positivity)).trans (by linarith only [h2, hlam_bd])
    have htri := norm_sub_norm_le (1 : ℂ) (-(heatXi t (heatDelta b lam t_f s) r * G_xx)); rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith only [htri, hmul]
  have hpt_raw := fun s => heatCoeff_pointwise_bounds ht0 ht1 hlam0.le hlam1 htf0 htf_sq hb (heatDelta_conservation hb hpos_tf.le s).1 (by norm_num : (0 : ℝ) < 1 / 2) (hden1 s) (hdenG s)
  have hdenU : ∀ s : Bool, (1 / 2 : ℝ) ≤ ‖1 + heatZ b t (heatDelta b lam t_f s) r * heatDefect b t r G_xx‖ := fun s => by
    have hz : ‖heatZ b t (heatDelta b lam t_f s) r‖ ≤ 2 * lam + 2 * t ^ 2 * C_in := by
      have h1 := (hpt_raw s).2.1; have hΔ := (hpt_raw s).1
      have h2 : t_f * ‖r‖ / (1 / 2 : ℝ) ≤ 2 * t ^ 2 * C_in := by
        rw [div_eq_mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
        have h3 := mul_le_mul htf_sq hr (norm_nonneg _) (sq_nonneg t); linarith only [h3]
      linarith only [h1, hΔ, h2]
    have hz2 : ‖heatZ b t (heatDelta b lam t_f s) r‖ ≤ (2 + 2 * C_in) * lam := by
      have ht2_lam : t ^ 2 ≤ lam := by nlinarith only [ht0, ht1, ht_lam, hlam0, hlam1]
      have h3 := mul_le_mul_of_nonneg_right ht2_lam (by linarith only [hCin] : 0 ≤ 2 * C_in); linarith only [hz, h3]
    have hmul : ‖heatZ b t (heatDelta b lam t_f s) r * heatDefect b t r G_xx‖ ≤ 1 / 2 := by
      rw [norm_mul]; have h1 : (2 + 2 * C_in) * (4 * A_bound + C_in) ≤ 4 * C_in * (4 * A_bound + C_in + 2) := by nlinarith only [hCin, hA]
      have h2 : (2 + 2 * C_in) * lam * (4 * A_bound + C_in) ≤ 4 * C_in * (4 * A_bound + C_in + 2) * lam := by have := mul_le_mul_of_nonneg_right h1 hlam0.le; linarith only [this]
      exact (mul_le_mul hz2 hU_bd (norm_nonneg _) (by positivity)).trans (by linarith only [h2, hlam_bd])
    have htri := norm_sub_norm_le (1 : ℂ) (-(heatZ b t (heatDelta b lam t_f s) r * heatDefect b t r G_xx)); rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith only [htri, hmul]
  have hmom := heatQuery_coeff_moments ht0 ht1 hlam0.le hlam1 htf0 htf_sq hb hpos_tf (by norm_num : (0 : ℝ) < 1 / 2) hA_ne hden1 hdenG hdenU; refine ⟨hA_lo, hA_hi, fun s => ⟨hdenG s, (hpt_raw s).1, ?_⟩, fun s hstay => ?_, ?_, ?_, ?_, ?_⟩
  · refine (hpt_raw s).2.2.2.trans ?_
    have h1 : (2 + ‖r‖) / (1 / 2 : ℝ) ≤ C_pt := by dsimp only [C_pt]; linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hlam0.le) (Real.sqrt_nonneg t)
  · have hst : (s = true ∧ 0 ≤ b) ∨ (s = false ∧ b ≤ 0) := by
      unfold heatIsReversal at hstay
      by_cases hb0 : 0 ≤ b
      · rw [ite_eq_left hb0] at hstay; cases s <;> simp at hstay; exact Or.inl ⟨rfl, hb0⟩
      · rw [ite_eq_right hb0] at hstay; cases s <;> simp at hstay; exact Or.inr ⟨rfl, le_of_not_ge hb0⟩
    have hΔs : |heatDelta b lam t_f s| ≤ Real.sqrt 2 * Real.sqrt t :=
      ((heatNonReversal_delta_le hb ht0 hlam0 htf0 htf_t htf_half s hst).1.trans
        (heatNonReversal_delta_le hb ht0 hlam0 htf0 htf_t htf_half s hst).2.1).trans
        (heatNonReversal_delta_le hb ht0 hlam0 htf0 htf_t htf_half s hst).2.2
    refine ⟨hΔs, ?_⟩; unfold heatCoeff; rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]; have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hxi_st : ‖heatXi t (heatDelta b lam t_f s) r‖ ≤ (2 + C_in) * Real.sqrt t := by
      unfold heatXi
      have hts : t ≤ Real.sqrt t := by
        calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0.le).symm
          _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (by nlinarith only [ht0, ht1])
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc ‖(heatDelta b lam t_f s : ℂ) + (t : ℂ) * r‖ ≤ |heatDelta b lam t_f s| + t * ‖r‖ := by
            refine (norm_add_le _ _).trans_eq ?_; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        _ ≤ 2 * Real.sqrt t + Real.sqrt t * C_in := add_le_add (hΔs.trans (mul_le_mul_of_nonneg_right hs2 hsqt_pos.le)) (mul_le_mul hts hr (norm_nonneg _) hsqt_pos.le)
        _ = (2 + C_in) * Real.sqrt t := by ring
    calc ‖heatXi t (heatDelta b lam t_f s) r‖ / (Real.sqrt t * ‖1 + heatXi t (heatDelta b lam t_f s) r * G_xx‖)
        ≤ ((2 + C_in) * Real.sqrt t) / (Real.sqrt t * (1 / 2)) := div_le_div₀ (by positivity) hxi_st (by positivity) (mul_le_mul_of_nonneg_left (hdenG s) hsqt_pos.le)
      _ = C_pt := by dsimp only [C_pt]; field_simp [hsqt_pos.ne']
  · rw [Fintype.sum_bool]; have hrev := heatReversalProb_le_div_lam_sq hb ht0 htf0 htf_t htf_half; rw [(heatReversalProb_eq_and_le hb htf_t hpos_tf).1] at hrev; have ha_pos : 0 < heatTargetMag lam t_f := heatTargetMag_pos hpos_tf
    by_cases hb0 : 0 ≤ b
    · simp only [heatIsReversal, hb0, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, mul_zero, mul_one, zero_add]
      have hle : heatProb b lam t_f false ≤ heatProb b lam t_f true := by unfold heatProb; simp only [↓reduceIte, Bool.false_eq_true]; exact div_le_div_of_nonneg_right (by linarith only [hb0]) (by positivity)
      rwa [min_eq_right hle] at hrev
    · simp only [heatIsReversal, hb0, ↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, add_zero]
      have hle : heatProb b lam t_f true ≤ heatProb b lam t_f false := by unfold heatProb; simp only [↓reduceIte, Bool.false_eq_true]; exact div_le_div_of_nonneg_right (by linarith only [not_le.mp hb0]) (by positivity)
      rwa [min_eq_left hle] at hrev
  · refine hmom.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg t)) (by positivity)); have h1 : ‖heatA b t r‖ / (1 / 2 : ℝ) ≤ 4 := by linarith only [hA_hi]
    have h2 : max ‖r‖ (2 + 2 * (‖r‖ / (1 / 2 : ℝ)) ^ 2) ≤ max C_in C_z2 := by
      refine max_le (hr.trans (le_max_left _ _)) (le_trans ?_ (le_max_right _ _)); have hr2 : ‖r‖ ^ 2 ≤ C_in ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2; have hr4 : (‖r‖ / (1 / 2 : ℝ)) ^ 2 = 4 * ‖r‖ ^ 2 := by ring
      dsimp only [C_z2]; linarith only [hr2, hr4]
    exact mul_le_mul h1 h2 (le_trans (norm_nonneg r) (le_max_left _ _)) (by norm_num)
  · refine hmom.2.1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)); have hA2 : ‖heatA b t r‖ ^ 2 ≤ 4 := by nlinarith only [hA_hi, norm_nonneg (heatA b t r)]
    have hr2 : ‖r‖ ^ 2 ≤ C_in ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
    have hm1 : 1 + 4 * ‖r‖ / (1 / 2 : ℝ) + (‖r‖ / (1 / 2 : ℝ)) ^ 2 ≤ 1 + 8 * C_in + 4 * C_in ^ 2 := by
      have ha : 4 * ‖r‖ / (1 / 2 : ℝ) = 8 * ‖r‖ := by ring
      have hb' : (‖r‖ / (1 / 2 : ℝ)) ^ 2 = 4 * ‖r‖ ^ 2 := by ring
      linarith only [hr, hr2, ha, hb']
    have hm2 : ((1 / 2 : ℝ)⁻¹ * ((1 / 2 : ℝ)⁻¹ + 1)) * (2 + ‖r‖ / (1 / 2 : ℝ)) * (2 + 2 * (‖r‖ / (1 / 2 : ℝ)) ^ 2) ≤ 6 * M_z * C_z2 := by
      have ha : (1 / 2 : ℝ)⁻¹ * ((1 / 2 : ℝ)⁻¹ + 1) = 6 := by norm_num
      have hb' : 2 + ‖r‖ / (1 / 2 : ℝ) ≤ M_z := by dsimp only [M_z]; linarith only [hr]
      have hc' : 2 + 2 * (‖r‖ / (1 / 2 : ℝ)) ^ 2 ≤ C_z2 := by
        have h4 : (‖r‖ / (1 / 2 : ℝ)) ^ 2 = 4 * ‖r‖ ^ 2 := by ring
        dsimp only [C_z2]; linarith only [hr2, h4]
      rw [ha]; exact mul_le_mul (mul_le_mul_of_nonneg_left hb' (by norm_num)) hc' (by positivity) (by positivity)
    exact mul_le_mul hA2 (max_le_max hm1 hm2) (le_trans (by positivity) (le_max_left _ _)) (by norm_num)
  · refine hmom.2.2.trans (div_le_div_of_nonneg_right ?_ ht0.le); have hA2 : ‖heatA b t r‖ ^ 2 ≤ 4 := by nlinarith only [hA_hi, norm_nonneg (heatA b t r)]
    have hr2 : ‖r‖ ^ 2 ≤ C_in ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2; have hCpt : ((2 + ‖r‖) / (1 / 2 : ℝ)) ^ 2 ≤ C_pt ^ 2 := pow_le_pow_left₀ (by positivity) (by dsimp only [C_pt]; linarith only [hr]) 2
    have hC2_le : ‖heatA b t r‖ ^ 2 * max (1 + 4 * ‖r‖ / (1 / 2 : ℝ) + (‖r‖ / (1 / 2 : ℝ)) ^ 2)
        (((1 / 2 : ℝ)⁻¹ * ((1 / 2 : ℝ)⁻¹ + 1)) * (2 + ‖r‖ / (1 / 2 : ℝ)) * (2 + 2 * (‖r‖ / (1 / 2 : ℝ)) ^ 2)) ≤ C_2 := by
      have hm1 : 1 + 4 * ‖r‖ / (1 / 2 : ℝ) + (‖r‖ / (1 / 2 : ℝ)) ^ 2 ≤ 1 + 8 * C_in + 4 * C_in ^ 2 := by
        have ha : 4 * ‖r‖ / (1 / 2 : ℝ) = 8 * ‖r‖ := by ring
        have hb' : (‖r‖ / (1 / 2 : ℝ)) ^ 2 = 4 * ‖r‖ ^ 2 := by ring
        linarith only [hr, hr2, ha, hb']
      have hm2 : ((1 / 2 : ℝ)⁻¹ * ((1 / 2 : ℝ)⁻¹ + 1)) * (2 + ‖r‖ / (1 / 2 : ℝ)) * (2 + 2 * (‖r‖ / (1 / 2 : ℝ)) ^ 2) ≤ 6 * M_z * C_z2 := by
        have ha : (1 / 2 : ℝ)⁻¹ * ((1 / 2 : ℝ)⁻¹ + 1) = 6 := by norm_num
        have hb' : 2 + ‖r‖ / (1 / 2 : ℝ) ≤ M_z := by dsimp only [M_z]; linarith only [hr]
        have hc' : 2 + 2 * (‖r‖ / (1 / 2 : ℝ)) ^ 2 ≤ C_z2 := by
          have h4 : (‖r‖ / (1 / 2 : ℝ)) ^ 2 = 4 * ‖r‖ ^ 2 := by ring
          dsimp only [C_z2]; linarith only [hr2, h4]
        rw [ha]; exact mul_le_mul (mul_le_mul_of_nonneg_left hb' (by norm_num)) hc' (by positivity) (by positivity)
      exact mul_le_mul hA2 (max_le_max hm1 hm2) (le_trans (by positivity) (le_max_left _ _)) (by norm_num)
    exact mul_le_mul hCpt (add_le_add hA2 (mul_le_mul hC2_le (by linarith only [hU_bd]) (by positivity) hC2_pos.le)) (by positivity) (by positivity)
/-- **Prefix Woodbury Motion Bounds:** From initial cell bounds `ρ ‖G⁰‖ ≤ t^{5900}`, `osc G⁰_{A₀ A₀} ≤ t^{5800}`, diagonal edit `vT` supported on `T ⊆ A₀` (`‖vT‖_∞ ≤ 2 C_in`), and `‖K(E)⁻¹‖_op ≤ t^{-40}` at representative `E`, proves `ρ ‖G(E')‖_op ≤ t^{5500}` and `‖(G(E') - G(E))_{A₀ A₀}‖_op ≤ t^{5500}` across `[E, E']`. -/
theorem heat_woodbury_prefix_eq7 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (H₀ : Matrix Ω Ω ℝ) (hH₀ : H₀ᵀ = H₀) (D_vec : Ω → ℝ) (hD_nn : ∀ i, 0 ≤ D_vec i) (A₀ T : Finset Ω) (hTA : T ⊆ A₀) (hD_supp : ∀ i ∉ A₀, D_vec i = 0)
    {c_D C_in t ρ C_G0 : ℝ} (hcD : 0 < c_D) (hCin : 1 ≤ C_in) (ht0 : 0 < t) (ht1 : t ≤ 1) (hρ_pos : 0 < ρ) (_hρ_le1 : ρ ≤ 1) (hD_A : ∀ i ∈ A₀, c_D * t ≤ D_vec i) (E E' : ℝ) (G0 G0' G G' : Matrix Ω Ω ℂ) (vT : Ω → ℂ) (hv_supp : ∀ i ∉ T, vT i = 0) (hv_bd : ∀ i ∈ T, ‖vT i‖ ≤ 2 * C_in)
    (hA0 : shiftedDissipativeOp H₀ D_vec E * G0 = 1) (hG0A : G0 * shiftedDissipativeOp H₀ D_vec E = 1) (hA0' : shiftedDissipativeOp H₀ D_vec E' * G0' = 1) (hG0A' : G0' * shiftedDissipativeOp H₀ D_vec E' = 1)
    (hAG : (shiftedDissipativeOp H₀ D_vec E + Matrix.diagonal vT) * G = 1) (hGA : G * (shiftedDissipativeOp H₀ D_vec E + Matrix.diagonal vT) = 1)
    (hAG' : (shiftedDissipativeOp H₀ D_vec E' + Matrix.diagonal vT) * G' = 1) (hGA' : G' * (shiftedDissipativeOp H₀ D_vec E' + Matrix.diagonal vT) = 1)
    (_hG0_op : OpNormLe G0 C_G0) (hG0'_op : OpNormLe G0' C_G0) (hρG0 : ρ * C_G0 ≤ t ^ (5900 : ℕ)) (hosc0 : OpNormLe (submat (G0' - G0) A₀ A₀) (t ^ (5800 : ℕ))) (hKinv_E : OpNormLe (1 - submat G T T * Matrix.diagonal (fun i : {x // x ∈ T} => vT i.1)) (t ^ (-40 : ℝ)))
    (ht_small : (8 * C_in ^ 2 + 4) * max 1 ((c_D * t)⁻¹ ^ 2) * t ^ (200 : ℕ) ≤ 1 / 4) :
    OpNormLe G' (t ^ (5500 : ℕ) / ρ) ∧ OpNormLe (submat (G' - G) A₀ A₀) (t ^ (5500 : ℕ)) := by
  let V_T : Matrix {x // x ∈ T} {x // x ∈ T} ℂ := Matrix.diagonal (fun i => vT i.1); have hVT_op : OpNormLe V_T (2 * C_in) := opNormLe_diagonal _ (by positivity) fun i => hv_bd i.1 i.2
  obtain ⟨hKE1, hKE2, hGsub, hGfull⟩ := woodbury_diag_block_identity (shiftedDissipativeOp H₀ D_vec E) G0 G T A₀ A₀ vT hv_supp hA0 hG0A hAG hGA
  obtain ⟨hKE'1, _, hG'sub, hG'full⟩ := woodbury_diag_block_identity (shiftedDissipativeOp H₀ D_vec E') G0' G' T A₀ A₀ vT hv_supp hA0' hG0A' hAG' hGA'
  let K_E := 1 + submat G0 T T * V_T; let K_E' := 1 + submat G0' T T * V_T; let Kinv_E := 1 - submat G T T * V_T; let Kinv_E' := 1 - submat G' T T * V_T
  have hsub_inc : ∀ (M : Matrix Ω Ω ℂ) {C : ℝ}, OpNormLe (submat M A₀ A₀) C →
      OpNormLe (submat M T T) C ∧ OpNormLe (submat M A₀ T) C ∧ OpNormLe (submat M T A₀) C := fun M {C} hM => by
    let S_T : Finset {x // x ∈ A₀} := Finset.univ.filter fun y => y.1 ∈ T
    let e : {x // x ∈ T} ≃ {x // x ∈ S_T} :=
      { toFun := fun x => ⟨⟨x.1, hTA x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hv_e : ∀ v : {x // x ∈ T} → ℂ, vecNorm (v ∘ e.symm) = vecNorm v := fun v => by unfold vecNorm Traces.vecNormSq; congr 1; exact Equiv.sum_comp e.symm (fun x => ‖v x‖ ^ 2)
    refine ⟨⟨hM.1, fun v => ?_⟩, ⟨hM.1, fun v => ?_⟩, ⟨hM.1, fun v => ?_⟩⟩
    · have h1 := (opNormLe_submat hM S_T S_T).2 (v ∘ e.symm); rw [hv_e] at h1; refine (le_of_eq ?_).trans h1; unfold vecNorm Traces.vecNormSq; congr 1; symm; refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun i _ => ?_); congr 2
      simp only [Matrix.mulVec, dotProduct, submat, Function.comp_apply]; exact (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun j _ => by simp [e])
    · have h1 := (opNormLe_submat hM Finset.univ S_T).2 (v ∘ e.symm); rw [hv_e] at h1; refine (le_of_eq ?_).trans h1; unfold vecNorm Traces.vecNormSq; congr 1; symm
      refine (Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm _).symm.trans (Finset.sum_congr rfl fun i _ => ?_); congr 2; simp only [Matrix.mulVec, dotProduct, submat, Function.comp_apply]; exact (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun j _ => rfl)
    · let w : {x // x ∈ (Finset.univ : Finset {y // y ∈ A₀})} → ℂ := fun x => v x.1; have h1 := (opNormLe_submat hM S_T Finset.univ).2 w
      have hw : vecNorm w = vecNorm v := by unfold vecNorm Traces.vecNormSq; congr 1; exact Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ) (fun x => ‖v x‖ ^ 2)
      rw [hw] at h1; refine (le_of_eq ?_).trans h1; unfold vecNorm Traces.vecNormSq; congr 1; symm; refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun i _ => ?_); congr 2; simp only [Matrix.mulVec, dotProduct, submat, w]
      exact (Equiv.sum_comp (Equiv.subtypeUnivEquiv Finset.mem_univ).symm _).symm.trans (Finset.sum_congr rfl fun j _ => rfl)
  have hmax1 : 1 ≤ max 1 ((c_D * t)⁻¹ ^ 2) := le_max_left _ _; have hmax2 : (c_D * t)⁻¹ ^ 2 ≤ max 1 ((c_D * t)⁻¹ ^ 2) := le_max_right _ _
  have hmax_lin : (c_D * t)⁻¹ ≤ max 1 ((c_D * t)⁻¹ ^ 2) := by
    rcases le_or_gt (c_D * t)⁻¹ 1 with h | h
    · exact h.trans hmax1
    · exact (by nlinarith only [h] : (c_D * t)⁻¹ ≤ (c_D * t)⁻¹ ^ 2).trans hmax2
  have hsm_plain : (8 * C_in ^ 2 + 4) * t ^ (200 : ℕ) ≤ 1 / 4 := by have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax1 (by positivity : 0 ≤ 8 * C_in ^ 2 + 4)) (pow_nonneg ht0.le 200); rw [mul_one] at h1; exact h1.trans ht_small
  have hsm_ct : (8 * C_in ^ 2 + 4) * (c_D * t)⁻¹ * t ^ (200 : ℕ) ≤ 1 / 4 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_lin (by positivity : 0 ≤ 8 * C_in ^ 2 + 4)) (pow_nonneg ht0.le 200)).trans ht_small
  have hsm_ct2 : (8 * C_in ^ 2 + 4) * (c_D * t)⁻¹ ^ 2 * t ^ (200 : ℕ) ≤ 1 / 4 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax2 (by positivity : 0 ≤ 8 * C_in ^ 2 + 4)) (pow_nonneg ht0.le 200)).trans ht_small; have hΔG0_inc := hsub_inc (G0' - G0) hosc0
  have hΔK : OpNormLe (K_E' - K_E) (t ^ (5800 : ℕ) * (2 * C_in)) := by
    have heq : K_E' - K_E = submat (G0' - G0) T T * V_T := by have h1 : submat (G0' - G0) T T = submat G0' T T - submat G0 T T := rfl; rw [h1, Matrix.sub_mul]; simp only [K_E', K_E]; abel
    rw [heq]; exact opNormLe_mul hΔG0_inc.1 hVT_op
  have hΔK_mul : OpNormLe (Kinv_E * (K_E' - K_E)) (1 / 2) := by
    refine opNormLe_mono (opNormLe_mul hKinv_E hΔK) ?_
    have hpow : t ^ (-40 : ℝ) * t ^ (5800 : ℕ) = t ^ (5760 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; norm_num
    have ht_le : t ^ (5760 : ℕ) ≤ t ^ (200 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega); rw [← mul_assoc, hpow]
    have h1 : t ^ (5760 : ℕ) * (2 * C_in) ≤ (8 * C_in ^ 2 + 4) * t ^ (200 : ℕ) := by
      have h2 : 2 * C_in ≤ 8 * C_in ^ 2 + 4 := by nlinarith only [hCin]
      rw [mul_comm]; exact mul_le_mul h2 ht_le (pow_nonneg ht0.le _) (by positivity)
    linarith only [h1, hsm_plain]
  obtain ⟨P, _, hPL, hPop⟩ := exists_inv_one_add_of_opNormLe hΔK_mul (by norm_num : (1 / 2 : ℝ) < 1); have hPop2 : OpNormLe P 2 := opNormLe_mono hPop (by norm_num)
  have hKinv'_eq : Kinv_E' = P * Kinv_E := by
    have h1 : (1 + Kinv_E * (K_E' - K_E)) * Kinv_E' = Kinv_E := by
      have h2 : 1 + Kinv_E * (K_E' - K_E) = Kinv_E * K_E' := by rw [Matrix.mul_sub, ← hKE2]; abel
      rw [h2, Matrix.mul_assoc, hKE'1, Matrix.mul_one]
    calc Kinv_E' = (P * (1 + Kinv_E * (K_E' - K_E))) * Kinv_E' := by rw [hPL, Matrix.one_mul]
      _ = P * Kinv_E := by rw [Matrix.mul_assoc, h1]
  have hKinv'_op : OpNormLe Kinv_E' (2 * t ^ (-40 : ℝ)) := by rw [hKinv'_eq]; exact opNormLe_mul hPop2 hKinv_E
  have hKinv_diff : OpNormLe (Kinv_E' - Kinv_E) (4 * C_in * t ^ (5720 : ℕ)) := by
    have hdiff : Kinv_E' - Kinv_E = -(Kinv_E' * (K_E' - K_E) * Kinv_E) := by have h := inv_sub_inv_eq K_E K_E' Kinv_E Kinv_E' hKE1 (AndersonTools.Replay.matrix_mul_eq_one_comm _ _ hKE'1); simpa using h
    rw [hdiff]; refine opNormLe_mono (opNormLe_neg (opNormLe_mul (opNormLe_mul hKinv'_op hΔK) hKinv_E)) ?_
    have hpow : t ^ (-40 : ℝ) * t ^ (5800 : ℕ) * t ^ (-40 : ℝ) = t ^ (5720 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num
    have hring : 2 * t ^ (-40 : ℝ) * (t ^ (5800 : ℕ) * (2 * C_in)) * t ^ (-40 : ℝ) = 4 * C_in * (t ^ (-40 : ℝ) * t ^ (5800 : ℕ) * t ^ (-40 : ℝ)) := by ring
    rw [hring, hpow]
  have hpkg := scattering_eq5_package H₀ hH₀ D_vec hD_nn A₀ hD_supp E G0 hA0 hG0A; have hpkg' := scattering_eq5_package H₀ hH₀ D_vec hD_nn A₀ hD_supp E' G0' hA0' hG0A'; have hct_pos : 0 < c_D * t := mul_pos hcD ht0
  constructor
  · let G0'col : Matrix Ω {x // x ∈ T} ℂ := Matrix.of fun i k => G0' i k.1; let G0'row : Matrix {x // x ∈ T} Ω ℂ := Matrix.of fun k j => G0' k.1 j; let F' := weightedGreenCol D_vec A₀ G0'; have hF'op : OpNormLe F' (Real.sqrt C_G0) := hpkg'.2.2.2.2.2.2.1 C_G0 hG0'_op
    have hcol_op : OpNormLe G0'col (Real.sqrt C_G0 * (Real.sqrt (c_D * t))⁻¹) := ⟨by positivity, fun v => by
      let w : {x // x ∈ A₀} → ℂ := fun x => if hx : x.1 ∈ T then ((Real.sqrt (D_vec x.1))⁻¹ : ℂ) * v ⟨x.1, hx⟩ else 0
      have hmul : G0'col *ᵥ v = F' *ᵥ w := by
        funext i; simp only [Matrix.mulVec, dotProduct, G0'col, F', weightedGreenCol, Matrix.of_apply, w]
        symm; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : {y // y ∈ A₀} => x.1 ∈ T)) (fun x _ hx => by have hn : x.1 ∉ T := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); simp [hn])]
        refine Finset.sum_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : {y // y ∈ T}))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun k _ => ⟨⟨k.1, hTA k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Subtype.ext rfl⟩) (fun x hx => ?_)
        have hxT : x.1 ∈ T := (Finset.mem_filter.mp hx).2; have hne : (Real.sqrt (D_vec x.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hct_pos.trans_le (hD_A x.1 x.2))).ne'; simp only [hxT, ↓reduceDIte]; field_simp [hne]
      have hwn : vecNorm w ≤ (Real.sqrt (c_D * t))⁻¹ * vecNorm v := by
        rw [vecNorm, vecNorm, ← Real.sqrt_sq (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Real.sqrt_mul (sq_nonneg _)]; refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : {y // y ∈ A₀} => x.1 ∈ T)) (fun x _ hx => by have hn : x.1 ∉ T := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); simp [w, hn])]
        have hbij : ∑ x ∈ Finset.univ.filter (fun x : {y // y ∈ A₀} => x.1 ∈ T),
              (Real.sqrt (c_D * t))⁻¹ ^ 2 * ‖if hx : x.1 ∈ T then v ⟨x.1, hx⟩ else 0‖ ^ 2 =
            ∑ k : {y // y ∈ T}, (Real.sqrt (c_D * t))⁻¹ ^ 2 * ‖v k‖ ^ 2 :=
          Finset.sum_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : {y // y ∈ T}))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun k _ => ⟨⟨k.1, hTA k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Subtype.ext rfl⟩)
            (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
        rw [← hbij]; refine Finset.sum_le_sum fun x hx => ?_
        have hxT : x.1 ∈ T := (Finset.mem_filter.mp hx).2; simp only [w, hxT, ↓reduceDIte, norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (inv_anti₀ (Real.sqrt_pos.mpr hct_pos) (Real.sqrt_le_sqrt (hD_A x.1 x.2))) 2) (sq_nonneg _)
      rw [hmul]; exact (hF'op.2 w).trans ((mul_le_mul_of_nonneg_left hwn (Real.sqrt_nonneg _)).trans_eq (by ring))⟩
    have hrow_op : OpNormLe G0'row (Real.sqrt C_G0 * (Real.sqrt (c_D * t))⁻¹) := by
      have hT : G0'row = G0'colᵀ := by ext k j; simp only [G0'row, G0'col, Matrix.transpose_apply, Matrix.of_apply]; exact (congrFun (congrFun hpkg'.1 k.1) j).symm
      rw [hT]; exact opNormLe_transpose hcol_op
    have hG'_op : OpNormLe G' (C_G0 + 4 * C_in * C_G0 * (c_D * t)⁻¹ * t ^ (-40 : ℝ)) := by
      rw [hG'full]; have hterm := opNormLe_mul (opNormLe_mul (opNormLe_mul hcol_op hVT_op) hKinv'_op) hrow_op
      have hsq : Real.sqrt C_G0 * (Real.sqrt (c_D * t))⁻¹ * (2 * C_in) * (2 * t ^ (-40 : ℝ)) *
          (Real.sqrt C_G0 * (Real.sqrt (c_D * t))⁻¹) = 4 * C_in * C_G0 * (c_D * t)⁻¹ * t ^ (-40 : ℝ) := by
        have h1 : Real.sqrt C_G0 * Real.sqrt C_G0 = C_G0 := Real.mul_self_sqrt hG0'_op.1; have h2 : (Real.sqrt (c_D * t))⁻¹ * (Real.sqrt (c_D * t))⁻¹ = (c_D * t)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hct_pos.le]
        calc _ = (Real.sqrt C_G0 * Real.sqrt C_G0) * ((Real.sqrt (c_D * t))⁻¹ * (Real.sqrt (c_D * t))⁻¹) * (4 * C_in * t ^ (-40 : ℝ)) := by ring
          _ = _ := by rw [h1, h2]; ring
      rw [hsq] at hterm; exact opNormLe_sub hG0'_op hterm
    refine opNormLe_mono hG'_op ((le_div_iff₀ hρ_pos).mpr ?_); have hpow1 : t ^ (5900 : ℕ) = t ^ (5500 : ℕ) * t ^ (400 : ℕ) := by rw [← pow_add]
    have hpow2 : t ^ (5900 : ℕ) * t ^ (-40 : ℝ) = t ^ (5500 : ℕ) * t ^ (360 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num
    have h1 : C_G0 * ρ ≤ t ^ (5500 : ℕ) * t ^ (400 : ℕ) := by linarith only [hρG0, hpow1]
    have h2 : (4 * C_in * C_G0 * (c_D * t)⁻¹ * t ^ (-40 : ℝ)) * ρ ≤
        (4 * C_in * (c_D * t)⁻¹ * t ^ (360 : ℕ)) * t ^ (5500 : ℕ) := by
      have hr : (4 * C_in * C_G0 * (c_D * t)⁻¹ * t ^ (-40 : ℝ)) * ρ = (ρ * C_G0) * (4 * C_in * (c_D * t)⁻¹ * t ^ (-40 : ℝ)) := by ring
      rw [hr]
      refine (mul_le_mul_of_nonneg_right hρG0 (by positivity)).trans_eq ?_
      calc t ^ (5900 : ℕ) * (4 * C_in * (c_D * t)⁻¹ * t ^ (-40 : ℝ))
          = 4 * C_in * (c_D * t)⁻¹ * (t ^ (5900 : ℕ) * t ^ (-40 : ℝ)) := by ring
        _ = (4 * C_in * (c_D * t)⁻¹ * t ^ (360 : ℕ)) * t ^ (5500 : ℕ) := by rw [hpow2]; ring
    have ht400 : t ^ (400 : ℕ) ≤ t ^ (200 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega); have ht360 : t ^ (360 : ℕ) ≤ t ^ (200 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have hA : t ^ (400 : ℕ) ≤ 1 / 4 := by have h1' : t ^ (400 : ℕ) ≤ (8 * C_in ^ 2 + 4) * t ^ (200 : ℕ) := ht400.trans (le_mul_of_one_le_left (pow_nonneg ht0.le _) (by nlinarith only [hCin])); linarith only [h1', hsm_plain]
    have hB : 4 * C_in * (c_D * t)⁻¹ * t ^ (360 : ℕ) ≤ 1 / 4 := by
      have hcoef : 4 * C_in ≤ 8 * C_in ^ 2 + 4 := by nlinarith only [hCin]
      have h1' : 4 * C_in * (c_D * t)⁻¹ * t ^ (360 : ℕ) ≤ (8 * C_in ^ 2 + 4) * (c_D * t)⁻¹ * t ^ (200 : ℕ) := mul_le_mul (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hct_pos.le)) ht360 (pow_nonneg ht0.le _) (by positivity); linarith only [h1', hsm_ct]
    have h1' : C_G0 * ρ ≤ (1 / 4 : ℝ) * t ^ (5500 : ℕ) := h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hA (pow_nonneg ht0.le _))
    have h2' : (4 * C_in * C_G0 * (c_D * t)⁻¹ * t ^ (-40 : ℝ)) * ρ ≤ (1 / 4 : ℝ) * t ^ (5500 : ℕ) := h2.trans (mul_le_mul_of_nonneg_right hB (pow_nonneg ht0.le _)); rw [add_mul]; linarith only [h1', h2', pow_nonneg ht0.le 5500]
  · have hG0A_op := hsub_inc G0 (hpkg.2.2.2.2.2.2.2 hcD ht0 hD_A); have hG0'A_op := hsub_inc G0' (hpkg'.2.2.2.2.2.2.2 hcD ht0 hD_A); let L := submat G0 A₀ T; let L' := submat G0' A₀ T; let R := submat G0 T A₀; let R' := submat G0' T A₀; let M := V_T * Kinv_E; let M' := V_T * Kinv_E'
    have hsub_eq : submat (G' - G) A₀ A₀ = submat (G0' - G0) A₀ A₀ -
        ((L' - L) * M' * R' + L * (M' - M) * R' + L * M * (R' - R)) := by
      have h1 : submat (G' - G) A₀ A₀ = submat G' A₀ A₀ - submat G A₀ A₀ := rfl; have h2 : submat (G0' - G0) A₀ A₀ = submat G0' A₀ A₀ - submat G0 A₀ A₀ := rfl
      have hG'sub' : submat G' A₀ A₀ = submat G0' A₀ A₀ - L' * M' * R' := by simpa only [L', M', R', V_T, Kinv_E', Matrix.mul_assoc] using hG'sub
      have hGsub' : submat G A₀ A₀ = submat G0 A₀ A₀ - L * M * R := by simpa only [L, M, R, V_T, Kinv_E, Matrix.mul_assoc] using hGsub
      rw [h1, h2, hG'sub', hGsub']; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    have hM_op : OpNormLe M (2 * C_in * t ^ (-40 : ℝ)) := opNormLe_mul hVT_op hKinv_E; have hM'_op : OpNormLe M' (4 * C_in * t ^ (-40 : ℝ)) := opNormLe_mono (opNormLe_mul hVT_op hKinv'_op) (by ring_nf; exact le_rfl)
    have hMdiff_op : OpNormLe (M' - M) (8 * C_in ^ 2 * t ^ (5720 : ℕ)) := by
      have heq : M' - M = V_T * (Kinv_E' - Kinv_E) := by simp only [M', M, Matrix.mul_sub]
      rw [heq]; exact opNormLe_mono (opNormLe_mul hVT_op hKinv_diff) (by ring_nf; exact le_rfl)
    have hLdiff : L' - L = submat (G0' - G0) A₀ T := rfl; have hRdiff : R' - R = submat (G0' - G0) T A₀ := rfl; have ht1_op := opNormLe_mul (opNormLe_mul (hLdiff ▸ hΔG0_inc.2.1) hM'_op) hG0'A_op.2.2; have ht2_op := opNormLe_mul (opNormLe_mul hG0A_op.2.1 hMdiff_op) hG0'A_op.2.2
    have ht3_op := opNormLe_mul (opNormLe_mul hG0A_op.2.1 hM_op) (hRdiff ▸ hΔG0_inc.2.2)
    rw [hsub_eq]; refine opNormLe_mono (opNormLe_sub hosc0 (opNormLe_add (opNormLe_add ht1_op ht2_op) ht3_op)) ?_
    have hp1 : t ^ (5800 : ℕ) = t ^ (5500 : ℕ) * t ^ (300 : ℕ) := by rw [← pow_add]
    have hp2 : t ^ (5800 : ℕ) * t ^ (-40 : ℝ) = t ^ (5500 : ℕ) * t ^ (260 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num
    have hp3 : t ^ (5720 : ℕ) = t ^ (5500 : ℕ) * t ^ (220 : ℕ) := by rw [← pow_add]
    have h300 : t ^ (300 : ℕ) ≤ t ^ (200 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega); have h260 : t ^ (260 : ℕ) ≤ t ^ (200 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega); have h220 : t ^ (220 : ℕ) ≤ t ^ (200 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have hB0 : t ^ (5800 : ℕ) ≤ (1 / 4 : ℝ) * t ^ (5500 : ℕ) := by have h1' : t ^ (300 : ℕ) ≤ 1 / 4 := (h300.trans (le_mul_of_one_le_left (pow_nonneg ht0.le _) (by nlinarith only [hCin]))).trans hsm_plain; rw [hp1, mul_comm]; exact mul_le_mul_of_nonneg_right h1' (pow_nonneg ht0.le _)
    have hB1 : t ^ (5800 : ℕ) * (4 * C_in * t ^ (-40 : ℝ)) * (c_D * t)⁻¹ ≤ (1 / 4 : ℝ) * t ^ (5500 : ℕ) := by
      have heq : t ^ (5800 : ℕ) * (4 * C_in * t ^ (-40 : ℝ)) * (c_D * t)⁻¹ =
          (4 * C_in * (c_D * t)⁻¹ * t ^ (260 : ℕ)) * t ^ (5500 : ℕ) := by
        rw [show t ^ (5800 : ℕ) * (4 * C_in * t ^ (-40 : ℝ)) * (c_D * t)⁻¹ = 4 * C_in * (c_D * t)⁻¹ * (t ^ (5800 : ℕ) * t ^ (-40 : ℝ)) by ring, hp2]; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0.le _); have hcoef : 4 * C_in ≤ 8 * C_in ^ 2 + 4 := by nlinarith only [hCin]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hct_pos.le)) h260 (pow_nonneg ht0.le _) (by positivity)).trans hsm_ct
    have hB2 : (c_D * t)⁻¹ * (8 * C_in ^ 2 * t ^ (5720 : ℕ)) * (c_D * t)⁻¹ ≤ (1 / 4 : ℝ) * t ^ (5500 : ℕ) := by
      rw [hp3, show (c_D * t)⁻¹ * (8 * C_in ^ 2 * (t ^ (5500 : ℕ) * t ^ (220 : ℕ))) * (c_D * t)⁻¹ = (8 * C_in ^ 2 * (c_D * t)⁻¹ ^ 2 * t ^ (220 : ℕ)) * t ^ (5500 : ℕ) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0.le _); have hcoef : 8 * C_in ^ 2 ≤ 8 * C_in ^ 2 + 4 := by linarith
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) h220 (pow_nonneg ht0.le _) (by positivity)).trans hsm_ct2
    have hB3 : (c_D * t)⁻¹ * (2 * C_in * t ^ (-40 : ℝ)) * t ^ (5800 : ℕ) ≤ (1 / 4 : ℝ) * t ^ (5500 : ℕ) := by
      have heq : (c_D * t)⁻¹ * (2 * C_in * t ^ (-40 : ℝ)) * t ^ (5800 : ℕ) =
          (2 * C_in * (c_D * t)⁻¹ * t ^ (260 : ℕ)) * t ^ (5500 : ℕ) := by
        rw [show (c_D * t)⁻¹ * (2 * C_in * t ^ (-40 : ℝ)) * t ^ (5800 : ℕ) = 2 * C_in * (c_D * t)⁻¹ * (t ^ (5800 : ℕ) * t ^ (-40 : ℝ)) by ring, hp2]; ring
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0.le _); have hcoef : 2 * C_in ≤ 8 * C_in ^ 2 + 4 := by nlinarith only [hCin]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hct_pos.le)) h260 (pow_nonneg ht0.le _) (by positivity)).trans hsm_ct
    linarith only [hB0, hB1, hB2, hB3]
end AdaptiveHeatTreeAndTransfer

/-! ## Section 4: Concrete Heat State Machine & All 7 Pinelis / Lyapunov Channels -/
section HeatStateMachineAndChannels
/-- Step-`k` observable `stepObs φ k` is `ℱ_{k+1}`-measurable on any `AdaptiveQueryProcess`. -/
lemma AdaptiveQueryProcess.stepObs_stronglyMeasurable_succ {Coord State : Type*} [Fintype Coord] [DecidableEq Coord] (proc : AdaptiveQueryProcess Coord State) (φ : State → Bool → ℝ) (k : ℕ) :
    StronglyMeasurable[proc.filt (k + 1)] (proc.stepObs φ k) := by
  classical
  let fVal : List (Option (Coord × Bool)) → ℝ := fun l => if h : ∃ ω : Coord → Bool, proc.trans (k + 1) ω = l then proc.stepObs φ k (Classical.choose h) else 0
  have heq : proc.stepObs φ k = fun ω => fVal (proc.trans (k + 1) ω) := by
    funext ω; have hex : ∃ ω', proc.trans (k + 1) ω' = proc.trans (k + 1) ω := ⟨ω, rfl⟩; dsimp only [fVal]; rw [dite_eq_left hex]; set ω' := Classical.choose hex; have htr : proc.trans (k + 1) ω' = proc.trans (k + 1) ω := Classical.choose_spec hex
    have hrun : proc.run k ω' = proc.run k ω := (proc.agree_of_trans_eq k ω ω' (congrArg List.tail htr)).1; have hhd := congrArg List.head? htr; simp only [AdaptiveQueryProcess.trans, List.head?_cons, Option.some.injEq] at hhd
    rw [hrun] at hhd; unfold AdaptiveQueryProcess.stepObs; rw [hrun]
    cases hc : proc.nextCoord (proc.run k ω) with
    | none => rfl
    | some c =>
      simp only [hc, Option.some.injEq, Prod.mk.injEq, true_and] at hhd; simp only [hhd]
  rw [heq]; exact stronglyMeasurable_comapTop_comp (proc.trans (k + 1)) fVal
/-- Outcome classification of a single prescribed adaptive heat branch. -/
inductive HeatStopStatus | active | completed | deadBranch | spatialFail | numFail
  deriving DecidableEq, Repr
/-- Prescribed single-branch address: initial cell index + child indices across `J_max` levels. -/
abbrev HeatBranchAddr (M_init M_child J_max : ℕ) := Fin M_init × (Fin J_max → Fin M_child)
/-- Embedding of queryable exterior coordinate `K \ B` into cut-box subtype `{x // x ∈ Q}`. -/
def extInQ {L : ℕ} [NeZero L] (D : HeatEntryData L) (x : {w // w ∈ D.extCoords}) : {w // w ∈ D.inp.Q} :=
  ⟨x.1, D.inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1⟩
/-- Concrete state along one prescribed adaptive heat branch (no sibling data). -/
structure HeatBranchState (L : ℕ) [NeZero L] (D : HeatEntryData L) where
  status : HeatStopStatus
  readSet : Finset {x // x ∈ D.extCoords}
  yCur : Torus3D L → ℂ
  E_cur : ℝ
  cellLo : ℝ
  cellHi : ℝ
  rho : ℝ
  tau : ℝ
  beta : ℝ
  level : ℕ
  G_cur : Matrix {x // x ∈ D.inp.Q} {x // x ∈ D.inp.Q} ℂ
  isExtra : Bool
  revCenters : Finset {x // x ∈ D.extCoords}
  extraCount : ℕ
  extraRevCount : ℕ
  primCount : ℕ
  primDefectSq : ℝ
  scores : {x // x ∈ D.inp.Q} → ℝ
  phiCur : ℝ
namespace HeatBranchState
variable {L : ℕ} [NeZero L] {D : HeatEntryData L}
/-- Rescaled resolvent `h = √t G` on cut box `Q`. -/
def hCur (st : HeatBranchState L D) : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ :=
  (Real.sqrt D.inp.t : ℂ) • st.G_cur
/-- Retained exterior set in `K \ B` after excluding already-queried sites and current pivot `x`. -/
def retSet (st : HeatBranchState L D) (x : {w // w ∈ D.extCoords}) : Finset {w // w ∈ D.inp.Q} :=
  Finset.univ.filter fun w => ∃ h : w.1 ∈ D.extCoords, ⟨w.1, h⟩ ∉ insert x st.readSet
/-- Exact rank-1 physical heat update scalar `c_x(s)` at prestate `st`, pivot `x`, and reply bit `s`. -/
def stepCoeff (st : HeatBranchState L D) (x : {w // w ∈ D.extCoords}) (s : Bool) : ℂ :=
  heatCoeff D.inp.t (heatDelta (D.inp.b_ext x.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext x.1) (st.G_cur (extInQ D x) (extInQ D x))
/-- Spatial count failure test: late regime `> B₀` reversals in one `10 t^{-0.001}`-ball (priority over numerical failure). -/
def spatialStopTriggered (st : HeatBranchState L D) (x : {w // w ∈ D.extCoords}) (s : Bool) : Bool :=
  open Classical in
  decide (D.inp.t ^ aPar < D.inp.lam ∧ ∃ center ∈ D.inp.Q,
    D.inp.B0 < ((if heatIsReversal (D.inp.b_ext x.1) s then insert x st.revCenters else st.revCenters).filter
      fun w => (torusL1Dist L w.1 center : ℝ) ≤ 10 * D.inp.t ^ (-chiPar)).card)
/-- Late primary reversal omission predicate for row `i` at distance `≤ 2 t^{-0.001}`. -/
def omitNearRev (D : HeatEntryData L) (i : Torus3D L) (x : {w // w ∈ D.extCoords}) (s : Bool) : Bool :=
  decide (D.inp.t ^ aPar < D.inp.lam ∧ heatIsReversal (D.inp.b_ext x.1) s = true ∧ (torusL1Dist L i x.1 : ℝ) ≤ 2 * D.inp.t ^ (-chiPar))
end HeatBranchState
/-- Concrete non-repeating `AdaptiveQueryProcess` builder for one prescribed heat branch with spatial-stop priority over simultaneous numerical failure. -/
def mkHeatBranchProcess {L : ℕ} [NeZero L] (D : HeatEntryData L) (initSt : HeatBranchState L D) (hinit : initSt.readSet = ∅) (pickNext : HeatBranchState L D → Option {x // x ∈ D.extCoords}) (hfresh : ∀ st c, pickNext st = some c → st.status = .active ∧ c ∉ st.readSet)
    (nextStatus : HeatBranchState L D → {x // x ∈ D.extCoords} → Bool → HeatStopStatus) (postUpdate : HeatBranchState L D → {x // x ∈ D.extCoords} → Bool → HeatBranchState L D) (hpost_read : ∀ st c s, (postUpdate st c s).readSet = insert c st.readSet) :
    AdaptiveQueryProcess {x // x ∈ D.extCoords} (HeatBranchState L D) where
  init := initSt
  nextCoord st := if st.status = .active then pickNext st else none
  step st c s :=
    let st' := postUpdate st c s; let finalSt := if st.spatialStopTriggered c s then .spatialFail else nextStatus st c s
    { st' with status := finalSt }
  readSet st := st.readSet
  readSet_init := hinit
  nextCoord_fresh st c hc := by
    by_cases ha : st.status = .active
    · rw [ite_eq_left ha] at hc; exact (hfresh st c hc).2
    · rw [ite_eq_right ha] at hc; exact absurd hc (by simp)
  readSet_step st c s := hpost_read st c s
/-- **Concrete Single-Step Score Update & Lyapunov Drift Bridge:** Wires `HeatScores.full_column_orthogonality_bound`, `rank1_heat_score_update_and_regularizer_bound`, `D0_traceNorm_bounds`, `score_Z_perturbation_bounds`, `single_row_score_hat_decomposition`, `totalScore_hat_diff_trace_and_mean_bound`, `scoreSqSum_linear_raw_fourth_sum_bound`, `scorePotential_one_step_drift`, and `HeatDynamics.lyapunovPhi_single_step_drift` directly on cut-box rank-1 physical heat updates `G'(s) = heatUpdatedG G x (heatXi t Δ_s r)`. -/
theorem heat_step_score_and_potential_drift {L : ℕ} [NeZero L] (D : HeatEntryData L) (T_ext : Finset (Torus3D L)) (_hT : T_ext ⊆ D.inp.A0 \ D.inp.B)
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {x // x ∈ D.inp.Q} {x // x ∈ D.inp.Q} ℂ) {C_G β α : ℝ} (ht1 : D.inp.t ≤ 1) (hβ : 0 ≤ β) (hα : 0 ≤ α) (hαCG : α * C_G ≤ 1)
    (hreal : ∀ w ∈ D.inp.Q, w ∉ D.inp.A0 \ T_ext → (y w).im = 0) (hdamp : ∀ w ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y w).im ∧ -(y w).im ≤ D.C_in * D.inp.t)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1) (hGC : OpNormLe G C_G) (x : {w // w ∈ D.extCoords}) (hxA : x.1 ∈ D.inp.A0 \ T_ext)
    (hden : ∀ s : Bool, 1 + heatXi D.inp.t (heatDelta (D.inp.b_ext x.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext x.1) * G (extInQ D x) (extInQ D x) ≠ 0) :
    let A := D.inp.A0 \ T_ext; let R := A \ D.inp.B; let B_Q := qFilter D.inp.Q D.inp.B; let R_Q := qFilter D.inp.Q R; let X := cutBoxX D.inp.Q y R_Q B_Q G; let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let d_vec : {w // w ∈ D.inp.Q} → ℝ := fun w => if w.1 ∈ A then -(y w.1).im / D.inp.t else 0; let xR : {w // w ∈ R_Q} := ⟨extInQ D x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hxA, (Finset.mem_sdiff.mp x.2).2⟩⟩⟩; let R' := R_Q.erase xR.1
    let c_s : Bool → ℂ := fun s => heatCoeff D.inp.t (heatDelta (D.inp.b_ext x.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext x.1) (G (extInQ D x) (extInQ D x))
    let G' : Bool → Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ := fun s => heatUpdatedG G (extInQ D x) (heatXi D.inp.t (heatDelta (D.inp.b_ext x.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext x.1))
    ∀ (hM : (regMat X P β α).PosDef),
      let U := scoreMat X P β α hM; let u := matRow U xR; let U_R' : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j; let v : {w // w ∈ R'} → ℂ := fun i => (Real.sqrt D.inp.t : ℂ) * G i.1 xR.1 * (Real.sqrt (d_vec i.1 / d_vec xR.1) : ℂ)
      let b : {w // w ∈ B_Q} → ℂ := U_R'ᴴ *ᵥ v
      vecNorm b ≤ ((Real.sqrt 3 + 1) / (2 * d_vec xR.1)) * Real.sqrt (rowScore X P β α hM xR / D.inp.t) ∧
      (∀ s : Bool,
        let Y_s := cutBoxX D.inp.Q y R' B_Q (G' s) * posDefInvSqrt (regMat X P β α) hM; let D0_s := Y_sᴴ * Y_s - Uᴴ * U; let E_Ps := ((Real.sqrt α : ℂ) • (weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s) - P)) * posDefInvSqrt (regMat X P β α) hM
        let Z_s := (α : ℂ) • (posDefInvSqrt (regMat X P β α) hM * ((weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s))ᴴ * weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s) - Pᴴ * P) * posDefInvSqrt (regMat X P β α) hM)
        Y_s = U_R' + c_s s • outerProd v u ∧
        D0_s = rankOneD0 u b (Traces.vecNormSq v) (c_s s) ∧
        traceNorm E_Ps ≤ (Real.sqrt α * ‖c_s s‖ * Real.sqrt C_G * Real.sqrt (rowScore X P β α hM xR)) / (2 * d_vec xR.1 * Real.sqrt D.inp.t) ∧
        traceNorm Z_s ≤ 2 * traceNorm E_Ps + (traceNorm E_Ps) ^ 2) ∧
      (∀ (w : Bool → ℝ) (_hw_nn : ∀ s, 0 ≤ w s) (_hw_sum : ∑ s : Bool, w s = 1) (m' : Bool → {w // w ∈ R'} → ℝ)
        (ΔA : Bool → ℝ) (C_lin C_sub : ℝ),
        0 ≤ C_lin → C_sub ≤ 3 →
        let l := D.inp.t ^ (1 + ePar); let ΔΦ : Bool → ℝ := fun s => ((∑ i : {w // w ∈ R'}, (m' s i) ^ 2) - ((rowScore X P β α hM xR) ^ 2 + ∑ i : {w // w ∈ R'}, (rowScore X P β α hM ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2)) - 10 * l * ΔA s
        finExp Finset.univ w (fun s => (∑ i : {w // w ∈ R'}, (2 * rowScore X P β α hM ⟨i.1, Finset.mem_of_mem_erase i.2⟩ *
            (m' s i - rowScore X P β α hM ⟨i.1, Finset.mem_of_mem_erase i.2⟩) +
            (m' s i - rowScore X P β α hM ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2)) - 10 * l * ΔA s) ≤
          C_lin * Real.sqrt D.inp.t * (‖heatDefect (D.inp.b_ext x.1) D.inp.t (D.inp.r_ext x.1) (G (extInQ D x) (extInQ D x))‖ + D.inp.t) * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) + C_sub * l ^ 2 →
        (2 * l ≤ rowScore X P β α hM xR → finExp Finset.univ w ΔΦ ≤ -(l ^ 2) +
          C_lin * l ^ 2 * D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) *
            (‖heatDefect (D.inp.b_ext x.1) D.inp.t (D.inp.r_ext x.1) (G (extInQ D x) (extInQ D x))‖ + D.inp.t)) ∧
        finExp Finset.univ w ΔΦ ≤ (3 + C_lin * (‖heatDefect (D.inp.b_ext x.1) D.inp.t (D.inp.r_ext x.1) (G (extInQ D x) (extInQ D x))‖ + D.inp.t)) *
          l ^ 2 * D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar)) := by
  intro A R B_Q R_Q X P d_vec xR R' c_s G' hM U u U_R' v b; let A_Q := qFilter D.inp.Q A; have ht0 := D.inp.ht_pos
  have hD_nn : ∀ w : {a // a ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y w := fun w => by
    unfold cutBoxD; by_cases hw : w.1 ∈ A
    · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hdamp w.1 hw).1
    · rw [hreal w.1 w.2 hw, neg_zero]
  have hd_nn : ∀ w : {a // a ∈ D.inp.Q}, 0 ≤ d_vec w := fun w => by
    dsimp only [d_vec]; split_ifs with hw
    · exact div_nonneg (le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hdamp w.1 hw).1) ht0.le
    · exact le_rfl
  have hAB : A_Q = B_Q ∪ R_Q := by
    ext w; simp only [A_Q, B_Q, R_Q, qFilter, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact ⟨fun hwA => if hwB : w.1 ∈ D.inp.B then Or.inl hwB else Or.inr ⟨hwA, hwB⟩, fun h => h.elim (fun hwB => Finset.mem_sdiff.mpr ⟨D.inp.hB_sub_A0 hwB, fun hwT => (Finset.mem_sdiff.mp (_hT hwT)).2 hwB⟩) And.left⟩
  have hdisj : Disjoint B_Q R_Q := Finset.disjoint_left.mpr fun w hwB hwR => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwR).2).2 (Finset.mem_filter.mp hwB).2
  have hD_supp : ∀ w ∉ A_Q, cutBoxD D.inp.Q y w = 0 := fun w hw => by
    have hwA : w.1 ∉ D.inp.A0 \ T_ext := by simpa [A_Q, qFilter, A] using hw
    simp [cutBoxD, hreal w.1 w.2 hwA]
  have hD_eq : ∀ w ∈ A_Q, cutBoxD D.inp.Q y w = D.inp.t * d_vec w := fun w hw => by have hwA : w.1 ∈ A := (Finset.mem_filter.mp hw).2; simp only [cutBoxD, d_vec, hwA, ↓reduceIte]; field_simp [ht0.ne']
  have hdx : 0 < d_vec xR.1 := by have hxA' : xR.1.1 ∈ A := hxA; simp only [d_vec, hxA', ↓reduceIte]; exact div_pos (lt_of_lt_of_le (mul_pos D.hcD_pos ht0) (hdamp x.1 hxA).1) ht0
  rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG hGA; have horth := full_column_orthogonality_bound (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y) (cutBoxD D.inp.Q y) d_vec hD_nn hd_nn A_Q B_Q R_Q hAB hdisj hD_supp ht0 hD_eq hβ hα hαCG E G hAG hGA hGC hM xR hdx
  refine ⟨horth.2.2.2, fun s => ?_, fun w _ hw_sum m' ΔA C_lin C_sub hClin hCsub herr => ?_⟩
  · have hG'_eq : ∀ i j : {a // a ∈ D.inp.Q}, G' s i j = G i j + c_s s * (Real.sqrt D.inp.t : ℂ) * G i xR.1 * G xR.1 j := fun i j => by
      have hsqt : (Real.sqrt D.inp.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'; simp only [G', heatUpdatedG, Matrix.of_apply, c_s, heatCoeff, xR]; field_simp [hsqt, hden s]; ring
    have hrk := rank1_heat_score_update_and_regularizer_bound (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y)
      (cutBoxD D.inp.Q y) d_vec hD_nn hd_nn A_Q B_Q R_Q (hAB ▸ Finset.subset_union_left) (hAB ▸ Finset.subset_union_right)
      hD_supp ht0 hD_eq hβ hα E G (G' s) (c_s s) hAG hGA hGC hM xR hdx hG'_eq
    exact ⟨hrk.1, hrk.2.1, hrk.2.2.2.2.2.2.1, hrk.2.2.2.2.2.2.2⟩
  · have hpot := scorePotential_one_step_drift Finset.univ w hw_sum
      (fun i : {w // w ∈ R'} => rowScore X P β α hM ⟨i.1, Finset.mem_of_mem_erase i.2⟩) m' (rowScore X P β α hM xR) (D.inp.t ^ (1 + ePar)) (Real.rpow_nonneg ht0.le _) ΔA
    exact lyapunovPhi_single_step_drift ht0 ht1 (norm_nonneg _) hClin hCsub (by rw [hpot.2.1]; linarith only [herr])
/-- **Companion Step-Score Trace, `Z`-Perturbation & Fourth-Sum Package:** Directly wires `D0_traceNorm_bounds`, `score_Z_perturbation_bounds`, `single_row_score_hat_decomposition`, `totalScore_hat_diff_trace_and_mean_bound`, and `scoreSqSum_linear_raw_fourth_sum_bound` onto the cut-box rank-1 score update matrices `(U, U_R', v, u, b, Y_s, D0_s, Z_s)`. -/
theorem heat_step_D0_Z_row_and_trace_bounds {R R' B : Type*} [Fintype R] [Fintype R'] [Fintype B] [DecidableEq R'] [DecidableEq B] (U : Matrix R B ℂ) (U_R' : Matrix R' B ℂ) (v : R' → ℂ) (u b : B → ℂ)
    (w : Bool → ℝ) (c : Bool → ℂ) (Z D0inv D1inv : Bool → Matrix B B ℂ) {C_Y : ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : Bool, w s = 1) (hU_op : OpNormLe U_R' 1) (hIUU : OpNormLe (1 - Uᴴ * U) 1) (hY_op : ∀ s, OpNormLe (U_R' + c s • outerProd v u) C_Y)
    (hYY : ∀ s, (U_R' + c s • outerProd v u)ᴴ * (U_R' + c s • outerProd v u) = Uᴴ * U + rankOneD0 u b (Traces.vecNormSq v) (c s)) (hD0 : ∀ s, (1 + rankOneD0 u b (Traces.vecNormSq v) (c s)) * D0inv s = 1)
    (hD1 : ∀ s, (1 + (rankOneD0 u b (Traces.vecNormSq v) (c s) + Z s)) * D1inv s = 1) (hD0_op : ∀ s, OpNormLe (D0inv s) 2) (hD1_op : ∀ s, OpNormLe (D1inv s) 2) :
    let Y : Bool → Matrix R' B ℂ := fun s => U_R' + c s • outerProd v u; let D0 : Bool → Matrix B B ℂ := fun s => rankOneD0 u b (Traces.vecNormSq v) (c s)
    (traceNorm (finExpMat Finset.univ w D0) ≤
      |finExp Finset.univ w (fun s => ‖c s‖ ^ 2) * Traces.vecNormSq v - 1| * Traces.vecNormSq u +
        2 * ‖finExpC Finset.univ w c‖ * Traces.vecNorm b * Traces.vecNorm u) ∧
    (∀ s, ∑ i : R', |((Y s * D1inv s * (Y s)ᴴ) i i).re - ((Y s * D0inv s * (Y s)ᴴ) i i).re| ≤ 4 * C_Y ^ 2 * traceNorm (Z s)) ∧ (∀ s i, |((Y s * D0inv s * (Y s)ᴴ) i i).re - Traces.vecNormSq (matRow (Y s) i)| ≤ 2 * Traces.vecNormSq (matRow (Y s) i) * traceNorm (D0 s)) ∧
    |finExp Finset.univ w (fun s => (∑ i : R', ((Y s * D0inv s * (Y s)ᴴ) i i).re) - (∑ i : R, Traces.vecNormSq (matRow U i)))| ≤
      traceNorm (finExpMat Finset.univ w D0) + 2 * finExp Finset.univ w (fun s => (traceNorm (D0 s)) ^ 2) ∧
    (∀ s, |∑ i : R', Traces.vecNormSq (matRow U_R' i) * (2 * (c s * v i * Traces.cInner (matRow U_R' i) u).re)| ≤
      2 * ‖c s‖ * Traces.vecNorm u *
        Real.sqrt (Real.sqrt (∑ i : R', (Traces.vecNormSq (matRow U_R' i)) ^ 4) * Real.sqrt (∑ i : R', ‖v i‖ ^ 4))) := by
  intro Y D0
  refine ⟨(D0_traceNorm_bounds u b (Traces.vecNormSq v) Finset.univ w c (fun s _ => hw_nn s) hw_sum).2.1,
    fun s => (score_Z_perturbation_bounds (Y s) (D0 s) (Z s) (D0inv s) (D1inv s) (hY_op s) (hD0 s) (hD1 s) (hD0_op s) (hD1_op s)).2,
    fun s i => (single_row_score_hat_decomposition U_R' v u (c s) (D0 s) (D0inv s) (hD0 s) (hD0_op s) i).2.2.2.1,
    (totalScore_hat_diff_trace_and_mean_bound U hIUU Finset.univ w (fun s _ => hw_nn s) Y D0 D0inv (fun s _ => hYY s) (fun s _ => hD0 s) (fun s _ => hD0_op s)).2,
    fun s => scoreSqSum_linear_raw_fourth_sum_bound U_R' hU_op v u (c s)⟩

/-! ### 4B. Instantiation of ALL 7 Pinelis / Lyapunov Channels -/
/-- **Channel 1 — Total Reversals Tail:** Calls `HeatDynamics.reversal_count_mgf_and_tail` directly on `proc.filt` in the late regime. -/
theorem channel1_total_reversals_tail {L : ℕ} [NeZero L] (D : HeatEntryData L) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2) (hsmall : 4 * D.inp.t ^ (2 / 10000 : ℝ) ≤ 1) (hlate : D.inp.t ^ aPar < D.inp.lam) (proc : AdaptiveQueryProcess {x // x ∈ D.extCoords} (HeatBranchState L D))
    (hrev_le : ∀ st c, proc.nextCoord st = some c →
      ∑ s : Bool, (heatExtProductSpace D ht1 hpos).margin c s * (if heatIsReversal (D.inp.b_ext c.1) s then (1 : ℝ) else 0) ≤
        D.inp.t / D.inp.lam ^ 2) :
    let P := heatExtProductSpace D ht1 hpos; let N : ℕ := Nat.floor (D.inp.t ^ (-(1 + ehPar))); let I : ℕ → ({x // x ∈ D.extCoords} → Bool) → ℝ := fun k => proc.stepObs (fun st s => match proc.nextCoord st with | none => 0 | some c => if heatIsReversal (D.inp.b_ext c.1) s then 1 else 0) k
    prodMeasure P {ω | D.inp.t ^ (-(4 / 1000 : ℝ)) ≤ ∑ k ∈ Finset.range N, I k ω} ≤ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * D.inp.t ^ (-(4 / 1000 : ℝ)))) := by
  intro P N I; have ht0 := D.inp.ht_pos
  have hp_le : D.inp.t / D.inp.lam ^ 2 ≤ D.inp.t ^ (1 - 2 * aPar) := by
    have hlam2 : D.inp.t ^ (2 * aPar) ≤ D.inp.lam ^ 2 := by
      rw [show (2 * aPar : ℝ) = aPar * (2 : ℕ) by ring, Real.rpow_mul ht0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _) hlate.le 2
    rw [show (1 - 2 * aPar : ℝ) = 1 - 2 * aPar from rfl, Real.rpow_sub ht0, Real.rpow_one]; exact div_le_div_of_nonneg_left ht0.le (Real.rpow_pos_of_pos ht0 _) hlam2
  have hcond : ∀ k < N, ∀ᵐ ω ∂(prodMeasure P), (prodMeasure P)[I k | proc.filt k] ω ≤ D.inp.t ^ (1 - 2 * aPar) := fun k _ => by
    filter_upwards [proc.condExp_stepObs P k _] with ω hω; rw [hω]
    cases hc : proc.nextCoord (proc.run k ω) with
    | none => exact Real.rpow_nonneg ht0.le _
    | some c =>
      have h1 := (hrev_le (proc.run k ω) c hc).trans hp_le; simpa [hc] using h1
  have htail := (reversal_count_mgf_and_tail proc.filt proc.filt_mono N (fun k _ => proc.filt_le k) I
    (fun k _ => proc.stepObs_stronglyMeasurable_succ _ k) (fun k _ ω => by unfold I AdaptiveQueryProcess.stepObs; cases hc : proc.nextCoord (proc.run k ω) <;> simp [hc]; split_ifs <;> norm_num)
    hcond (M := D.inp.t ^ (-(4 / 1000 : ℝ)))).2
  refine htail.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)); have hN_le : (N : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)) := Nat.floor_le (Real.rpow_nonneg ht0.le _); have he2 : Real.exp 1 - 1 ≤ 2 := by linarith only [exp_one_bounds.2]
  have hprod : (Real.exp 1 - 1) * (N : ℝ) * D.inp.t ^ (1 - 2 * aPar) ≤ 2 * D.inp.t ^ (-(ehPar + 2 * aPar)) := by
    have h1 : (Real.exp 1 - 1) * (N : ℝ) ≤ 2 * D.inp.t ^ (-(1 + ehPar)) := mul_le_mul he2 hN_le (Nat.cast_nonneg _) zero_le_two
    calc (Real.exp 1 - 1) * (N : ℝ) * D.inp.t ^ (1 - 2 * aPar)
        ≤ (2 * D.inp.t ^ (-(1 + ehPar))) * D.inp.t ^ (1 - 2 * aPar) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      _ = 2 * D.inp.t ^ (-(ehPar + 2 * aPar)) := by rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
  have hgap : 2 * D.inp.t ^ (-(ehPar + 2 * aPar)) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-(4 / 1000 : ℝ)) := by
    have hrel : D.inp.t ^ (-(ehPar + 2 * aPar)) = D.inp.t ^ (2 / 10000 : ℝ) * D.inp.t ^ (-(4 / 1000 : ℝ)) := by rw [← Real.rpow_add ht0]; congr 1; unfold ehPar aPar; norm_num
    rw [hrel, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [hsmall]) (Real.rpow_nonneg ht0.le _)
  linarith only [hprod, hgap]
/-- **Channel 2 — Extra Reversals Tail:** Calls `AdaptiveQueryProcess.selected_slots_reversal_tail` on the first `N_ext = ⌈t^{-0.005}⌉ + 1` extra slots. -/
theorem channel2_extra_reversals_tail {L : ℕ} [NeZero L] (D : HeatEntryData L) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2) (hsmall : 12 * D.inp.t ^ (1 - 2 * aPar - 5 / 1000 : ℝ) ≤ 1)
    (hlate : D.inp.t ^ aPar < D.inp.lam) (proc : AdaptiveQueryProcess {x // x ∈ D.extCoords} (HeatBranchState L D))
    (hrev_le : ∀ st c, proc.nextCoord st = some c →
      ∑ s : Bool, (heatExtProductSpace D ht1 hpos).margin c s * (if heatIsReversal (D.inp.b_ext c.1) s then (1 : ℝ) else 0) ≤
        D.inp.t / D.inp.lam ^ 2) :
    let P := heatExtProductSpace D ht1 hpos; let N : ℕ := Nat.floor (D.inp.t ^ (-(1 + ehPar))); let N_ext : ℕ := Nat.ceil (D.inp.t ^ (-(5 / 1000 : ℝ))) + 1; let sel : HeatBranchState L D → Bool := fun st => decide (st.status = .active ∧ st.isExtra = true)
    let isRev : HeatBranchState L D → Bool → Bool := fun st s =>
      match proc.nextCoord st with | none => false | some c => heatIsReversal (D.inp.b_ext c.1) s
    prodMeasure P {ω | D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) ≤ ∑ m ∈ Finset.range N_ext, proc.slotRevInd sel N isRev m ω} ≤ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)))) := by
  intro P N N_ext sel isRev; have ht0 := D.inp.ht_pos
  have hp_le : D.inp.t / D.inp.lam ^ 2 ≤ D.inp.t ^ (1 - 2 * aPar) := by
    have hlam2 : D.inp.t ^ (2 * aPar) ≤ D.inp.lam ^ 2 := by
      rw [show (2 * aPar : ℝ) = aPar * (2 : ℕ) by ring, Real.rpow_mul ht0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _) hlate.le 2
    rw [Real.rpow_sub ht0, Real.rpow_one]; exact div_le_div_of_nonneg_left ht0.le (Real.rpow_pos_of_pos ht0 _) hlam2
  have htail := proc.selected_slots_reversal_tail P sel N N_ext isRev (Real.rpow_nonneg ht0.le _) (fun st c _ hc => by have h1 := (hrev_le st c hc).trans hp_le; simpa [isRev, hc] using h1) (M := D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)))
  refine htail.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)); have h1_le : (1 : ℝ) ≤ D.inp.t ^ (-(5 / 1000 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
  have h1_leM : (1 : ℝ) ≤ D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
  have hN_le : (N_ext : ℝ) ≤ 3 * D.inp.t ^ (-(5 / 1000 : ℝ)) := by simp only [N_ext, Nat.cast_add, Nat.cast_one]; linarith only [Nat.ceil_lt_add_one (Real.rpow_nonneg ht0.le (-(5 / 1000 : ℝ))), h1_le]
  have he2 : Real.exp 1 - 1 ≤ 2 := by linarith only [exp_one_bounds.2]
  have hprod : (Real.exp 1 - 1) * (N_ext : ℝ) * D.inp.t ^ (1 - 2 * aPar) ≤ 6 * D.inp.t ^ (1 - 2 * aPar - 5 / 1000 : ℝ) := by
    have h1 := mul_le_mul he2 hN_le (Nat.cast_nonneg _) zero_le_two; have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le (1 - 2 * aPar))
    have hadd : D.inp.t ^ (-(5 / 1000 : ℝ)) * D.inp.t ^ (1 - 2 * aPar) = D.inp.t ^ (1 - 2 * aPar - 5 / 1000 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; ring
    linarith only [h2, show 2 * (3 * D.inp.t ^ (-(5 / 1000 : ℝ))) * D.inp.t ^ (1 - 2 * aPar) = 6 * (D.inp.t ^ (-(5 / 1000 : ℝ)) * D.inp.t ^ (1 - 2 * aPar)) by ring, hadd]
  linarith only [hprod, hsmall, h1_leM]
/-- **Channel 3 — Joint Diagonal `ℓ²` Pinelis Tail:** Wires `HeatDynamics.lpNorm2_heatDiagIncVec_le` directly into `pinelis_lp2_of_raw` (`HeatDynamics.pinelis_freedman_lp2`). -/
theorem channel3_joint_diag_tail {L : ℕ} [NeZero L] (D : HeatEntryData L) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2) (proc : AdaptiveQueryProcess {x // x ∈ D.extCoords} (HeatBranchState L D)) {C_pt C_c2 : ℝ} (hCpt : 0 < C_pt) (hCc2 : 0 < C_c2)
    (hc_pt : ∀ st c s, proc.nextCoord st = some c → ‖st.stepCoeff c s‖ ≤ C_pt / Real.sqrt D.inp.t) (hc_2 : ∀ st c, proc.nextCoord st = some c → ∑ s : Bool, (heatExtProductSpace D ht1 hpos).margin c s * ‖st.stepCoeff c s‖ ^ 2 ≤ C_c2)
    (hrow4 : ∀ st c, proc.nextCoord st = some c →
      Real.sqrt (∑ i : {w // w ∈ D.inp.Q}, ‖st.hCur i (extInQ D c)‖ ^ 4) ≤
        (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar))) :
    let P := heatExtProductSpace D ht1 hpos; let N : ℕ := Nat.floor (D.inp.t ^ (-(1 + ehPar)))
    let rawDiag : HeatBranchState L D → Bool → ({w // w ∈ D.inp.Q} → ℂ) := fun st s =>
      if st.status = .active ∧ st.isExtra = false then
        match proc.nextCoord st with
        | none => 0
        | some c => heatDiagIncVec st.hCur (st.stepCoeff c s) D.inp.t (extInQ D c) (st.retSet c)
      else 0
    let z : ℝ := D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2) / 10; let C_d : ℝ := C_pt * (2 * D.inp.A_bound) ^ 2; let C_v : ℝ := C_c2 * (2 * D.inp.A_bound) ^ 4; let c_diag : ℝ := (1 / (4 * Real.exp 1)) * min (1 / (400 * C_v)) (1 / (20 * C_d))
    prodMeasure P {ω | ∃ k ≤ N, z ≤ lpNorm2 (proc.centeredMartVec P rawDiag k ω)} ≤ ENNReal.ofReal (2 * Real.exp (-c_diag * D.inp.t ^ (-(6 / 10000 : ℝ)))) := by
  intro P N rawDiag z C_d C_v c_diag; have ht0 := D.inp.ht_pos; have _ := D.inp.hA_ge1; have hCd_pos : 0 < C_d := by positivity
  have hCv_pos : 0 < C_v := by positivity
  let D₀ : ℝ := C_d * D.inp.t ^ ((-1 + deltaPar) / 2); let V₀ : ℝ := C_v * D.inp.t ^ (-1 + deltaPar - ehPar); let vSt : HeatBranchState L D → ℝ := fun _ => C_v * D.inp.t ^ deltaPar
  have hsqH : Real.sqrt (D.inp.t ^ (1 + deltaPar)) / D.inp.t = D.inp.t ^ ((-1 + deltaPar) / 2) := by
    calc Real.sqrt (D.inp.t ^ (1 + deltaPar)) / D.inp.t
        = D.inp.t ^ ((1 + deltaPar) * (1 / 2 : ℝ)) / D.inp.t ^ (1 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, Real.rpow_one]
      _ = D.inp.t ^ ((-1 + deltaPar) / 2) := by rw [← Real.rpow_sub ht0]; congr 1; ring
  have hpin := proc.pinelis_lp2_of_raw P N rawDiag vSt (by positivity : 0 < D₀) (by positivity : 0 < V₀) (by positivity : 0 < z)
    (fun _ => by positivity)
    (fun _ => by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; have hN : (N : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)) := Nat.floor_le (Real.rpow_nonneg ht0.le _); have h1 := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ C_v * D.inp.t ^ deltaPar)
      refine h1.trans_eq ?_; dsimp only [V₀]; rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; ring)
    (fun k _ ω c s hc => by
      dsimp only [rawDiag]; split_ifs with hact
      · rw [hc]; refine (lpNorm2_heatDiagIncVec_le _ _ ht0 _ _).trans ?_
        have h1 : ‖(proc.run k ω).stepCoeff c s‖ / Real.sqrt D.inp.t ≤ C_pt / D.inp.t := by
          refine (div_le_div_of_nonneg_right (hc_pt _ c s hc) (Real.sqrt_nonneg _)).trans_eq ?_
          rw [div_div, Real.mul_self_sqrt ht0.le]
        have h2 := mul_le_mul h1 (hrow4 _ c hc) (Real.sqrt_nonneg _) (by positivity); refine h2.trans_eq ?_; dsimp only [D₀, C_d]; rw [← hsqH]; ring
      · rw [lpNorm2_zero]; positivity)
    (fun k _ ω c hc => by
      dsimp only [rawDiag]; split_ifs with hact
      · rw [hc]
        have hpt : ∀ s : Bool, (lpNorm2 (heatDiagIncVec (proc.run k ω).hCur ((proc.run k ω).stepCoeff c s) D.inp.t (extInQ D c)
            ((proc.run k ω).retSet c))) ^ 2 ≤ ‖(proc.run k ω).stepCoeff c s‖ ^ 2 * ((2 * D.inp.A_bound) ^ 4 * D.inp.t ^ deltaPar) := fun s => by
          have h1 := (lpNorm2_heatDiagIncVec_le (proc.run k ω).hCur ((proc.run k ω).stepCoeff c s) ht0 (extInQ D c) ((proc.run k ω).retSet c)).trans (mul_le_mul_of_nonneg_left (hrow4 _ c hc) (by positivity)); have h2 := pow_le_pow_left₀ (lpNorm2_nonneg _) h1 2
          refine h2.trans_eq ?_
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt (Real.rpow_nonneg ht0.le _)]; rw [Real.rpow_add ht0, Real.rpow_one]; field_simp [ht0.ne']
        calc ∑ s : Bool, P.margin c s * (lpNorm2 _) ^ 2
            ≤ ∑ s : Bool, P.margin c s * (‖(proc.run k ω).stepCoeff c s‖ ^ 2 * ((2 * D.inp.A_bound) ^ 4 * D.inp.t ^ deltaPar)) := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (P.margin_nonneg c s)
          _ = (∑ s : Bool, P.margin c s * ‖(proc.run k ω).stepCoeff c s‖ ^ 2) * ((2 * D.inp.A_bound) ^ 4 * D.inp.t ^ deltaPar) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ C_c2 * ((2 * D.inp.A_bound) ^ 4 * D.inp.t ^ deltaPar) := mul_le_mul_of_nonneg_right (hc_2 _ c hc) (by positivity)
          _ = vSt (proc.run k ω) := by dsimp only [vSt, C_v]; ring
      · simp [lpNorm2_zero]; positivity)
  refine hpin.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two))
  have h1 : (1 / (400 * C_v)) * D.inp.t ^ (-(6 / 10000 : ℝ)) ≤ z ^ 2 / (4 * V₀) := by
    dsimp only [z, V₀]; have hsq : (D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2)) ^ 2 = D.inp.t ^ (-1 + (58 / 100 : ℝ) * deltaPar) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    have hdiv : D.inp.t ^ (-1 + (58 / 100 : ℝ) * deltaPar) / D.inp.t ^ (-1 + deltaPar - ehPar) = D.inp.t ^ (-(6 / 10000 : ℝ)) := by rw [← Real.rpow_sub ht0]; congr 1; unfold deltaPar ehPar; norm_num
    rw [div_pow, hsq, show D.inp.t ^ (-1 + (58 / 100 : ℝ) * deltaPar) / 10 ^ 2 / (4 * (C_v * D.inp.t ^ (-1 + deltaPar - ehPar))) = (1 / (400 * C_v)) * (D.inp.t ^ (-1 + (58 / 100 : ℝ) * deltaPar) / D.inp.t ^ (-1 + deltaPar - ehPar)) by ring, hdiv]
  have h2 : (1 / (20 * C_d)) * D.inp.t ^ (-(6 / 10000 : ℝ)) ≤ z / (2 * D₀) := by
    dsimp only [z, D₀]; have hdiv : D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2) / D.inp.t ^ ((-1 + deltaPar) / 2) = D.inp.t ^ (-(21 / 10000 : ℝ)) := by rw [← Real.rpow_sub ht0]; congr 1; unfold deltaPar; norm_num
    rw [show D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2) / 10 / (2 * (C_d * D.inp.t ^ ((-1 + deltaPar) / 2))) = (1 / (20 * C_d)) * (D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2) / D.inp.t ^ ((-1 + deltaPar) / 2)) by ring, hdiv]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)) (by positivity)
  have hmin : min (1 / (400 * C_v)) (1 / (20 * C_d)) * D.inp.t ^ (-(6 / 10000 : ℝ)) ≤ min (z ^ 2 / (4 * V₀)) (z / (2 * D₀)) :=
    le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht0.le _)).trans h1) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht0.le _)).trans h2)
  have hpref : 0 ≤ 1 / (4 * Real.exp 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmin hpref; dsimp only [c_diag]; linarith only [hmul]
/-- **Channel 4 — Passive Row `ℓ²`, Normalized Row `ℓ⁴`, and Weighted Pair Union Tail:** Wires `lpNorm2_heatRowIncVec_le`, `lpNorm4_heatRowIncVec_le`, and `spatial_weight_two_factor_le` into `pinelis_lp2_of_raw`, `pinelis_lp4_of_raw`, and `pinelis_scalar_of_raw`, unioning over `≤ 3 |Q|² ≤ 3 t^{-60}` tests. -/
theorem channel4_row_pair_union_tail {L : ℕ} [NeZero L] (D : HeatEntryData L) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2) (proc : AdaptiveQueryProcess {x // x ∈ D.extCoords} (HeatBranchState L D)) {C_j C_v2 C_vp : ℝ} (hCj : 0 < C_j) (hCv2 : 0 < C_v2) (hCvp : 0 < C_vp)
    (rawRow2 rawRow4 : {w // w ∈ D.inp.Q} → HeatBranchState L D → Bool → ({w // w ∈ D.inp.Q} → ℂ)) (rawPair : {w // w ∈ D.inp.Q} → {w // w ∈ D.inp.Q} → HeatBranchState L D → Bool → ℂ)
    (vRow2 vRow4 : {w // w ∈ D.inp.Q} → HeatBranchState L D → ℝ) (vPair : {w // w ∈ D.inp.Q} → {w // w ∈ D.inp.Q} → HeatBranchState L D → ℝ)
    (hv2_nn : ∀ i st, 0 ≤ vRow2 i st) (hv4_nn : ∀ i st, 0 ≤ vRow4 i st) (hvp_nn : ∀ i j st, 0 ≤ vPair i j st) (hv2_sum : ∀ i ω, ∑ k ∈ Finset.range (Nat.floor (D.inp.t ^ (-(1 + ehPar)))), vRow2 i (proc.run k ω) ≤ C_v2 * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar))
    (hv4_sum : ∀ i ω, ∑ k ∈ Finset.range (Nat.floor (D.inp.t ^ (-(1 + ehPar)))), vRow4 i (proc.run k ω) ≤ C_v2 * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar))
    (hvp_sum : ∀ i j ω, ∑ k ∈ Finset.range (Nat.floor (D.inp.t ^ (-(1 + ehPar)))), vPair i j (proc.run k ω) ≤ C_vp * D.inp.t ^ (deltaPar - 20 * betaPar))
    (hj2 : ∀ i k, k < Nat.floor (D.inp.t ^ (-(1 + ehPar))) → ∀ ω c s, proc.nextCoord (proc.run k ω) = some c → lpNorm2 (rawRow2 i (proc.run k ω) s) ≤ C_j * D.inp.t ^ (chiPar * betaPar))
    (hj4 : ∀ i k, k < Nat.floor (D.inp.t ^ (-(1 + ehPar))) → ∀ ω c s, proc.nextCoord (proc.run k ω) = some c → lpNorm4 (rawRow4 i (proc.run k ω) s) ≤ C_j * D.inp.t ^ (chiPar * betaPar))
    (hjp : ∀ i j k, k < Nat.floor (D.inp.t ^ (-(1 + ehPar))) → ∀ ω c s, proc.nextCoord (proc.run k ω) = some c → ‖rawPair i j (proc.run k ω) s‖ ≤ C_j * D.inp.t ^ (chiPar * betaPar))
    (hvar2 : ∀ i k, k < Nat.floor (D.inp.t ^ (-(1 + ehPar))) → ∀ ω c, proc.nextCoord (proc.run k ω) = some c → ∑ s : Bool, (heatExtProductSpace D ht1 hpos).margin c s * (lpNorm2 (rawRow2 i (proc.run k ω) s)) ^ 2 ≤ vRow2 i (proc.run k ω))
    (hvar4 : ∀ i k, k < Nat.floor (D.inp.t ^ (-(1 + ehPar))) → ∀ ω c, proc.nextCoord (proc.run k ω) = some c → ∑ s : Bool, (heatExtProductSpace D ht1 hpos).margin c s * (lpNorm4 (rawRow4 i (proc.run k ω) s)) ^ 2 ≤ vRow4 i (proc.run k ω))
    (hvarp : ∀ i j k, k < Nat.floor (D.inp.t ^ (-(1 + ehPar))) → ∀ ω c, proc.nextCoord (proc.run k ω) = some c → ∑ s : Bool, (heatExtProductSpace D ht1 hpos).margin c s * ‖rawPair i j (proc.run k ω) s‖ ^ 2 ≤ vPair i j (proc.run k ω)) :
    let P := heatExtProductSpace D ht1 hpos; let N : ℕ := Nat.floor (D.inp.t ^ (-(1 + ehPar))); let z : ℝ := D.inp.t ^ (sPar / 2) / 100; let c_rp : ℝ := (1 / (8 * Real.exp 1)) * min (min (1 / (40000 * C_v2)) (1 / (40000 * C_vp))) (1 / (200 * C_j))
    let FailRP : Set ({x // x ∈ D.extCoords} → Bool) :=
      (⋃ i : {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, z ≤ lpNorm2 (proc.centeredMartVec P (rawRow2 i) k ω)}) ∪
      (⋃ i : {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, z ≤ lpNorm4 (proc.centeredMartVec P (rawRow4 i) k ω)}) ∪
      (⋃ p : {w // w ∈ D.inp.Q} × {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, z ≤ ‖proc.centeredMartVec P (fun st s (_ : Unit) => rawPair p.1 p.2 st s) k ω ()‖})
    0 < c_rp ∧ prodMeasure P FailRP ≤ ENNReal.ofReal (6 * D.inp.t ^ (-60 : ℝ) * Real.exp (-c_rp * D.inp.t ^ (-heatPinelisUnionExp))) := by
  intro P N z c_rp FailRP; have ht0 := D.inp.ht_pos; have hcrp_pos : 0 < c_rp := by positivity
  have hD_pos : 0 < C_j * D.inp.t ^ (chiPar * betaPar) := by positivity
  have hV2_pos : 0 < C_v2 * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by positivity
  have hVp_pos : 0 < C_vp * D.inp.t ^ (deltaPar - 20 * betaPar) := by positivity
  have hz_pos : 0 < z := by positivity
  have hrate_D : (1 / (200 * C_j)) * D.inp.t ^ (-heatPinelisUnionExp) ≤ z / (2 * (C_j * D.inp.t ^ (chiPar * betaPar))) := by
    dsimp only [z]; rw [show D.inp.t ^ (sPar / 2) / 100 / (2 * (C_j * D.inp.t ^ (chiPar * betaPar))) = (1 / (200 * C_j)) * (D.inp.t ^ (sPar / 2) / D.inp.t ^ (chiPar * betaPar)) by ring, ← Real.rpow_sub ht0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold heatPinelisUnionExp chiPar betaPar sPar; norm_num)) (by positivity)
  have hrate_V2 : (1 / (40000 * C_v2)) * D.inp.t ^ (-heatPinelisUnionExp) ≤ z ^ 2 / (4 * (C_v2 * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar))) := by
    dsimp only [z]; have hsq : (D.inp.t ^ (sPar / 2)) ^ 2 = D.inp.t ^ sPar := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    rw [div_pow, hsq, show D.inp.t ^ sPar / 100 ^ 2 / (4 * (C_v2 * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar))) = (1 / (40000 * C_v2)) * (D.inp.t ^ sPar / D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) by ring, ← Real.rpow_sub ht0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold heatPinelisUnionExp deltaPar sPar; norm_num)) (by positivity)
  have hrate_Vp : (1 / (40000 * C_vp)) * D.inp.t ^ (-heatPinelisUnionExp) ≤ z ^ 2 / (4 * (C_vp * D.inp.t ^ (deltaPar - 20 * betaPar))) := by
    dsimp only [z]; have hsq : (D.inp.t ^ (sPar / 2)) ^ 2 = D.inp.t ^ sPar := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    rw [div_pow, hsq, show D.inp.t ^ sPar / 100 ^ 2 / (4 * (C_vp * D.inp.t ^ (deltaPar - 20 * betaPar))) = (1 / (40000 * C_vp)) * (D.inp.t ^ sPar / D.inp.t ^ (deltaPar - 20 * betaPar)) by ring, ← Real.rpow_sub ht0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold heatPinelisUnionExp deltaPar betaPar sPar; norm_num)) (by positivity)
  set E_rp : ℝ := 2 * Real.exp (-c_rp * D.inp.t ^ (-heatPinelisUnionExp)); have h14_ge : 1 / (8 * Real.exp 1) ≤ 1 / (4 * Real.exp 1) := by exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [Real.exp_pos 1])
  have hE2 : ∀ i, prodMeasure P {ω | ∃ k ≤ N, z ≤ lpNorm2 (proc.centeredMartVec P (rawRow2 i) k ω)} ≤ ENNReal.ofReal E_rp := fun i => by
    refine (proc.pinelis_lp2_of_raw P N (rawRow2 i) (vRow2 i) hD_pos hV2_pos hz_pos (hv2_nn i) (hv2_sum i) (hj2 i) (hvar2 i)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hm : min (min (1 / (40000 * C_v2)) (1 / (40000 * C_vp))) (1 / (200 * C_j)) * D.inp.t ^ (-heatPinelisUnionExp) ≤
        min (z ^ 2 / (4 * (C_v2 * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)))) (z / (2 * (C_j * D.inp.t ^ (chiPar * betaPar)))) :=
      le_min ((mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (Real.rpow_nonneg ht0.le _)).trans hrate_V2) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht0.le _)).trans hrate_D)
    have hmul := mul_le_mul h14_ge hm (by positivity) (by positivity); dsimp only [c_rp]; linarith only [hmul]
  have hE4 : ∀ i, prodMeasure P {ω | ∃ k ≤ N, z ≤ lpNorm4 (proc.centeredMartVec P (rawRow4 i) k ω)} ≤ ENNReal.ofReal E_rp := fun i => by
    refine (proc.pinelis_lp4_of_raw P N (rawRow4 i) (vRow4 i) hD_pos hV2_pos hz_pos (hv4_nn i) (hv4_sum i) (hj4 i) (hvar4 i)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hm : min (min (1 / (40000 * C_v2)) (1 / (40000 * C_vp))) (1 / (200 * C_j)) * D.inp.t ^ (-heatPinelisUnionExp) ≤
        min (z ^ 2 / (4 * (C_v2 * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)))) (z / (2 * (C_j * D.inp.t ^ (chiPar * betaPar)))) :=
      le_min ((mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (Real.rpow_nonneg ht0.le _)).trans hrate_V2) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht0.le _)).trans hrate_D)
    have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (8 * Real.exp 1)); dsimp only [c_rp]; linarith only [hmul]
  have hEp : ∀ p : {w // w ∈ D.inp.Q} × {w // w ∈ D.inp.Q},
      prodMeasure P {ω | ∃ k ≤ N, z ≤ ‖proc.centeredMartVec P (fun st s (_ : Unit) => rawPair p.1 p.2 st s) k ω ()‖} ≤ ENNReal.ofReal E_rp := fun p => by
    refine (proc.pinelis_scalar_of_raw P N (rawPair p.1 p.2) (vPair p.1 p.2) hD_pos hVp_pos hz_pos (hvp_nn p.1 p.2) (hvp_sum p.1 p.2) (hjp p.1 p.2) (hvarp p.1 p.2)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hm : min (min (1 / (40000 * C_v2)) (1 / (40000 * C_vp))) (1 / (200 * C_j)) * D.inp.t ^ (-heatPinelisUnionExp) ≤
        min (z ^ 2 / (4 * (C_vp * D.inp.t ^ (deltaPar - 20 * betaPar)))) (z / (2 * (C_j * D.inp.t ^ (chiPar * betaPar)))) :=
      le_min ((mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (Real.rpow_nonneg ht0.le _)).trans hrate_Vp) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht0.le _)).trans hrate_D)
    have hmul := mul_le_mul h14_ge hm (by positivity) (by positivity); dsimp only [c_rp]; linarith only [hmul]
  refine ⟨hcrp_pos, ?_⟩; let S2 : {w // w ∈ D.inp.Q} → Set ({x // x ∈ D.extCoords} → Bool) := fun i => {ω | ∃ k ≤ N, z ≤ lpNorm2 (proc.centeredMartVec P (rawRow2 i) k ω)}
  let S4 : {w // w ∈ D.inp.Q} → Set ({x // x ∈ D.extCoords} → Bool) := fun i => {ω | ∃ k ≤ N, z ≤ lpNorm4 (proc.centeredMartVec P (rawRow4 i) k ω)}
  let Sp : {w // w ∈ D.inp.Q} × {w // w ∈ D.inp.Q} → Set ({x // x ∈ D.extCoords} → Bool) := fun p => {ω | ∃ k ≤ N, z ≤ ‖proc.centeredMartVec P (fun st s (_ : Unit) => rawPair p.1 p.2 st s) k ω ()‖}
  have hU1 : prodMeasure P (⋃ i, S2 i) ≤ (D.inp.Q.card : ENNReal) * ENNReal.ofReal E_rp := by
    rw [show (⋃ i, S2 i) = ⋃ i ∈ (Finset.univ : Finset {w // w ∈ D.inp.Q}), S2 i by ext; simp]
    exact (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => hE2 i).trans (by simp))
  have hU2 : prodMeasure P (⋃ i, S4 i) ≤ (D.inp.Q.card : ENNReal) * ENNReal.ofReal E_rp := by
    rw [show (⋃ i, S4 i) = ⋃ i ∈ (Finset.univ : Finset {w // w ∈ D.inp.Q}), S4 i by ext; simp]
    exact (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => hE4 i).trans (by simp))
  have hU3 : prodMeasure P (⋃ p, Sp p) ≤ ((D.inp.Q.card * D.inp.Q.card : ℕ) : ENNReal) * ENNReal.ofReal E_rp := by
    rw [show (⋃ p, Sp p) = ⋃ p ∈ (Finset.univ : Finset ({w // w ∈ D.inp.Q} × {w // w ∈ D.inp.Q})), Sp p by ext; simp]
    exact (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p _ => hEp p).trans (by simp))
  have htot := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hU1 hU2)) hU3)
  have hQ_sq : ((D.inp.Q.card : ℝ) + (D.inp.Q.card : ℝ) + ((D.inp.Q.card * D.inp.Q.card : ℕ) : ℝ)) ≤ 3 * D.inp.t ^ (-60 : ℝ) := by
    have hQ := D.inp.hQ_card; have hsq : (D.inp.Q.card : ℝ) ^ 2 ≤ D.inp.t ^ (-60 : ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; norm_num)
    have hlin : (D.inp.Q.card : ℝ) ≤ D.inp.t ^ (-60 : ℝ) := hQ.trans (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)); push_cast; nlinarith only [hsq, hlin, Nat.cast_nonneg (α := ℝ) D.inp.Q.card]
  refine htot.trans ?_
  rw [← add_mul, ← add_mul,
    show (D.inp.Q.card : ENNReal) + (D.inp.Q.card : ENNReal) + ((D.inp.Q.card * D.inp.Q.card : ℕ) : ENNReal) =
      ENNReal.ofReal ((D.inp.Q.card : ℝ) + (D.inp.Q.card : ℝ) + ((D.inp.Q.card * D.inp.Q.card : ℕ) : ℝ)) by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hQ_sq (by positivity)).trans_eq ?_); dsimp only [E_rp]; ring
/-- **Channel 5 — Full Exterior Submatrix Hilbert–Schmidt Pinelis Tail:** Wires `HeatDynamics.hsNorm_heatSubmatInc_le` directly into `pinelis_hs_of_raw` (`HeatDynamics.pinelis_freedman_hsNorm`). -/
theorem channel5_hs_submat_tail {L : ℕ} [NeZero L] (D : HeatEntryData L) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2) (proc : AdaptiveQueryProcess {x // x ∈ D.extCoords} (HeatBranchState L D)) {C_pt C_c2 C_w : ℝ} (hCpt : 0 < C_pt) (hCc2 : 0 < C_c2) (hCw : 0 < C_w)
    (hc_pt : ∀ st c s, proc.nextCoord st = some c → ‖st.stepCoeff c s‖ ≤ C_pt / Real.sqrt D.inp.t) (hc_2 : ∀ st c, proc.nextCoord st = some c → ∑ s : Bool, (heatExtProductSpace D ht1 hpos).margin c s * ‖st.stepCoeff c s‖ ^ 2 ≤ C_c2)
    (hward : ∀ st c, proc.nextCoord st = some c → lpNorm2 (fun i => st.hCur i (extInQ D c)) ≤ C_w ∧ lpNorm2 (fun j => st.hCur (extInQ D c) j) ≤ C_w) :
    let P := heatExtProductSpace D ht1 hpos; let N : ℕ := Nat.floor (D.inp.t ^ (-(1 + ehPar)))
    let rawHS : HeatBranchState L D → Bool → Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ := fun st s =>
      if st.status = .active ∧ st.isExtra = false then
        match proc.nextCoord st with
        | none => 0
        | some c => heatSubmatInc st.hCur (st.stepCoeff c s) (extInQ D c) (st.retSet c)
      else 0
    let M : ℕ → ({x // x ∈ D.extCoords} → Bool) → Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ := fun k ω i j => proc.centeredMartVec P (fun st s p => rawHS st s p.1 p.2) k ω (i, j); let z : ℝ := D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) / 10
    let c_hs : ℝ := (1 / (4 * Real.exp 1)) * min (1 / (400 * (C_c2 * C_w ^ 4))) (1 / (20 * (C_pt * C_w ^ 2)))
    0 < c_hs ∧ prodMeasure P {ω | ∃ k ≤ N, z ≤ hsNorm (M k ω)} ≤ ENNReal.ofReal (2 * Real.exp (-c_hs * D.inp.t ^ (-(14 / 10000 : ℝ)))) := by
  intro P N rawHS M z c_hs; have ht0 := D.inp.ht_pos; have hchs_pos : 0 < c_hs := by positivity
  let D₀ : ℝ := C_pt * C_w ^ 2 * D.inp.t ^ (-(1 / 2 : ℝ)); let V₀ : ℝ := C_c2 * C_w ^ 4 * D.inp.t ^ (-(1 + ehPar)); let vSt : HeatBranchState L D → ℝ := fun _ => C_c2 * C_w ^ 4; have hsq : (Real.sqrt D.inp.t)⁻¹ = D.inp.t ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le]
  have hpin := proc.pinelis_hs_of_raw P N rawHS vSt (by positivity : 0 < D₀) (by positivity : 0 < V₀) (by positivity : 0 < z)
    (fun _ => by positivity) (fun _ => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg ht0.le _)) (by positivity))
    (fun k _ ω c s hc => by
      dsimp only [rawHS]; split_ifs with hact
      · rw [hc]; refine (hsNorm_heatSubmatInc_le _ _ _ _).trans ?_
        have h1 := mul_le_mul (mul_le_mul (hc_pt _ c s hc) (hward _ c hc).1 (lpNorm2_nonneg _) (by positivity)) (hward _ c hc).2 (lpNorm2_nonneg _) (by positivity); refine h1.trans_eq ?_; dsimp only [D₀]; rw [div_eq_mul_inv, hsq]; ring
      · unfold hsNorm hsNormSq; simp; positivity)
    (fun k _ ω c hc => by
      dsimp only [rawHS]; split_ifs with hact
      · rw [hc]
        have hpt : ∀ s : Bool, hsNormSq (heatSubmatInc (proc.run k ω).hCur ((proc.run k ω).stepCoeff c s) (extInQ D c) ((proc.run k ω).retSet c)) ≤
            ‖(proc.run k ω).stepCoeff c s‖ ^ 2 * C_w ^ 4 := fun s => by
          have h1 := (hsNorm_heatSubmatInc_le (proc.run k ω).hCur ((proc.run k ω).stepCoeff c s) (extInQ D c) ((proc.run k ω).retSet c)).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hward _ c hc).1 (norm_nonneg _)) (hward _ c hc).2 (lpNorm2_nonneg _) (by positivity))
          have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2; rwa [Real.sq_sqrt (by unfold hsNormSq; positivity), mul_pow, mul_pow, mul_assoc, show C_w ^ 2 * C_w ^ 2 = C_w ^ 4 by ring] at h2
        calc ∑ s : Bool, P.margin c s * hsNormSq _
            ≤ ∑ s : Bool, P.margin c s * (‖(proc.run k ω).stepCoeff c s‖ ^ 2 * C_w ^ 4) := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (P.margin_nonneg c s)
          _ = (∑ s : Bool, P.margin c s * ‖(proc.run k ω).stepCoeff c s‖ ^ 2) * C_w ^ 4 := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ vSt (proc.run k ω) := mul_le_mul_of_nonneg_right (hc_2 _ c hc) (by positivity)
      · unfold hsNormSq; simp; positivity)
  refine ⟨hchs_pos, hpin.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two))⟩
  have h1 : (1 / (400 * (C_c2 * C_w ^ 4))) * D.inp.t ^ (-(14 / 10000 : ℝ)) ≤ z ^ 2 / (4 * V₀) := by
    dsimp only [z, V₀]; have hsq2 : (D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2)) ^ 2 = D.inp.t ^ (-1 - (1 / 2 : ℝ) * deltaPar) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    have hdiv : D.inp.t ^ (-1 - (1 / 2 : ℝ) * deltaPar) / D.inp.t ^ (-(1 + ehPar)) = D.inp.t ^ (-(14 / 10000 : ℝ)) := by rw [← Real.rpow_sub ht0]; congr 1; unfold deltaPar ehPar; norm_num
    rw [div_pow, hsq2, show D.inp.t ^ (-1 - (1 / 2 : ℝ) * deltaPar) / 10 ^ 2 / (4 * (C_c2 * C_w ^ 4 * D.inp.t ^ (-(1 + ehPar)))) = (1 / (400 * (C_c2 * C_w ^ 4))) * (D.inp.t ^ (-1 - (1 / 2 : ℝ) * deltaPar) / D.inp.t ^ (-(1 + ehPar))) by ring, hdiv]
  have h2 : (1 / (20 * (C_pt * C_w ^ 2))) * D.inp.t ^ (-(14 / 10000 : ℝ)) ≤ z / (2 * D₀) := by
    dsimp only [z, D₀]; have hdiv : D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) / D.inp.t ^ (-(1 / 2 : ℝ)) = D.inp.t ^ (-(25 / 10000 : ℝ)) := by rw [← Real.rpow_sub ht0]; congr 1; unfold deltaPar; norm_num
    rw [show D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) / 10 / (2 * (C_pt * C_w ^ 2 * D.inp.t ^ (-(1 / 2 : ℝ)))) = (1 / (20 * (C_pt * C_w ^ 2))) * (D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) / D.inp.t ^ (-(1 / 2 : ℝ))) by ring, hdiv]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)) (by positivity)
  have hmin : min (1 / (400 * (C_c2 * C_w ^ 4))) (1 / (20 * (C_pt * C_w ^ 2))) * D.inp.t ^ (-(14 / 10000 : ℝ)) ≤
      min (z ^ 2 / (4 * V₀)) (z / (2 * D₀)) :=
    le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht0.le _)).trans h1) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht0.le _)).trans h2)
  have hmul := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 1 / (4 * Real.exp 1)); dsimp only [c_hs]; linarith only [hmul]
/-- **Channel 6 — Row Score-Cap Scalar Pinelis Union Tail:** Calls `pinelis_scalar_of_raw` (`HeatDynamics.pinelis_freedman_scalar`) across all `≤ |Q| ≤ t^{-30}` rows. -/
theorem channel6_score_cap_tail {L : ℕ} [NeZero L] (D : HeatEntryData L) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2) (proc : AdaptiveQueryProcess {x // x ∈ D.extCoords} (HeatBranchState L D)) {C_sj C_sv : ℝ} (hCsj : 0 < C_sj) (hCsv : 0 < C_sv)
    (rawScore : {w // w ∈ D.inp.Q} → HeatBranchState L D → Bool → ℂ) (vScore : {w // w ∈ D.inp.Q} → HeatBranchState L D → ℝ)
    (hvs_nn : ∀ i st, 0 ≤ vScore i st) (hvs_sum : ∀ i ω, ∑ k ∈ Finset.range (Nat.floor (D.inp.t ^ (-(1 + ehPar)))), vScore i (proc.run k ω) ≤ C_sv * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar))
    (hjs : ∀ i k, k < Nat.floor (D.inp.t ^ (-(1 + ehPar))) → ∀ ω c s, proc.nextCoord (proc.run k ω) = some c → ‖rawScore i (proc.run k ω) s‖ ≤ C_sj * D.inp.t ^ (chiPar * betaPar))
    (hvars : ∀ i k, k < Nat.floor (D.inp.t ^ (-(1 + ehPar))) → ∀ ω c, proc.nextCoord (proc.run k ω) = some c → ∑ s : Bool, (heatExtProductSpace D ht1 hpos).margin c s * ‖rawScore i (proc.run k ω) s‖ ^ 2 ≤ vScore i (proc.run k ω)) :
    let P := heatExtProductSpace D ht1 hpos; let N : ℕ := Nat.floor (D.inp.t ^ (-(1 + ehPar))); let c_sc : ℝ := (1 / (4 * Real.exp 1)) * min (1 / (400 * C_sv)) (1 / (20 * C_sj))
    let FailSc : Set ({x // x ∈ D.extCoords} → Bool) := ⋃ i : {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, (1 / 10 : ℝ) ≤ ‖proc.centeredMartVec P (fun st s (_ : Unit) => rawScore i st s) k ω ()‖}
    0 < c_sc ∧ prodMeasure P FailSc ≤ ENNReal.ofReal (2 * D.inp.t ^ (-30 : ℝ) * Real.exp (-c_sc * D.inp.t ^ (-heatPinelisUnionExp))) := by
  intro P N c_sc FailSc; have ht0 := D.inp.ht_pos; have hcsc_pos : 0 < c_sc := by positivity
  have hD_pos : 0 < C_sj * D.inp.t ^ (chiPar * betaPar) := by positivity
  have hV_pos : 0 < C_sv * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by positivity
  have hrow : ∀ i : {w // w ∈ D.inp.Q},
      prodMeasure P {ω | ∃ k ≤ N, (1 / 10 : ℝ) ≤ ‖proc.centeredMartVec P (fun st s (_ : Unit) => rawScore i st s) k ω ()‖} ≤ ENNReal.ofReal (2 * Real.exp (-c_sc * D.inp.t ^ (-heatPinelisUnionExp))) := fun i => by
    refine (proc.pinelis_scalar_of_raw P N (rawScore i) (vScore i) hD_pos hV_pos (by norm_num) (hvs_nn i) (hvs_sum i) (hjs i) (hvars i)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have h1 : (1 / (400 * C_sv)) * D.inp.t ^ (-heatPinelisUnionExp) ≤ (1 / 10 : ℝ) ^ 2 / (4 * (C_sv * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar))) := by
      rw [show (1 / 10 : ℝ) ^ 2 / (4 * (C_sv * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar))) = (1 / (400 * C_sv)) * (D.inp.t ^ ((32 / 100 : ℝ) * deltaPar))⁻¹ by ring, ← Real.rpow_neg ht0.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold heatPinelisUnionExp deltaPar; norm_num)) (by positivity)
    have h2 : (1 / (20 * C_sj)) * D.inp.t ^ (-heatPinelisUnionExp) ≤ (1 / 10 : ℝ) / (2 * (C_sj * D.inp.t ^ (chiPar * betaPar))) := by
      rw [show (1 / 10 : ℝ) / (2 * (C_sj * D.inp.t ^ (chiPar * betaPar))) = (1 / (20 * C_sj)) * (D.inp.t ^ (chiPar * betaPar))⁻¹ by ring, ← Real.rpow_neg ht0.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold heatPinelisUnionExp chiPar betaPar; norm_num)) (by positivity)
    have hmin := le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht0.le _)).trans h1) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht0.le _)).trans h2); have hmul := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 1 / (4 * Real.exp 1))
    dsimp only [c_sc]; linarith only [hmul]
  refine ⟨hcsc_pos, ?_⟩; let Ssc : {w // w ∈ D.inp.Q} → Set ({x // x ∈ D.extCoords} → Bool) := fun i => {ω | ∃ k ≤ N, (1 / 10 : ℝ) ≤ ‖proc.centeredMartVec P (fun st s (_ : Unit) => rawScore i st s) k ω ()‖}
  rw [show FailSc = ⋃ i ∈ (Finset.univ : Finset {w // w ∈ D.inp.Q}), Ssc i by ext; simp [FailSc, Ssc]]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => hrow i).trans ?_); simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [show (D.inp.Q.card : ENNReal) = ENNReal.ofReal (D.inp.Q.card : ℝ) by simp, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right D.inp.hQ_card (by positivity)).trans_eq (by ring))
/-- **Channel 7 — Lyapunov Conditional-Markov Duration Decay:** Calls `HeatDynamics.lyapunov_conditional_markov_duration_tail` and `half_pow_eq_exp_neg_log_two`. -/
theorem channel7_lyapunov_duration_tail {L : ℕ} [NeZero L] (D : HeatEntryData L) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2)
    (ht_dur : D.inp.t ^ (ehPar - ePar - nuPar) ≤ 1 / 100 ∧ 8 * D.inp.t ^ (-(5 / 1000 : ℝ)) ≤ D.inp.t ^ (-(1 + ehPar))) (proc : AdaptiveQueryProcess {x // x ∈ D.extCoords} (HeatBranchState L D))
    (err : ℕ → ({x // x ∈ D.extCoords} → Bool) → ℝ) {B_Φ : ℝ} (hΦ_lo : ∀ k ≤ Nat.floor (D.inp.t ^ (-(1 + ehPar))), ∀ ω, -(10 * D.inp.t ^ (1 + ePar) * D.inp.t ^ (-nuPar)) ≤ (proc.run k ω).phiCur) (hΦ_hi : ∀ k ≤ Nat.floor (D.inp.t ^ (-(1 + ehPar))), ∀ ω, (proc.run k ω).phiCur ≤ B_Φ)
    (hΦ_act : ∀ k < Nat.floor (D.inp.t ^ (-(1 + ehPar))), ∀ ω, ((proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false) → (proc.run k ω).phiCur ≤ 0)
    (herr_meas : ∀ k < Nat.floor (D.inp.t ^ (-(1 + ehPar))), StronglyMeasurable[proc.filt k] (err k)) (herr_nn : ∀ k < Nat.floor (D.inp.t ^ (-(1 + ehPar))), ∀ ω, 0 ≤ err k ω)
    (herr_sum : ∀ ω, ∑ k ∈ Finset.range (Nat.floor (D.inp.t ^ (-(1 + ehPar)))), err k ω ≤ D.inp.t ^ (1 + ePar) * D.inp.t ^ (-nuPar))
    (hdrift : ∀ k < Nat.floor (D.inp.t ^ (-(1 + ehPar))), ∀ᵐ ω ∂(prodMeasure (heatExtProductSpace D ht1 hpos)),
      (prodMeasure (heatExtProductSpace D ht1 hpos))[fun ω => (proc.run (k + 1) ω).phiCur - (proc.run k ω).phiCur | proc.filt k] ω ≤
        -(D.inp.t ^ (1 + ePar)) ^ 2 * (if (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false then (1 : ℝ) else 0) + err k ω) :
    let P := heatExtProductSpace D ht1 hpos; let N : ℕ := Nat.floor (D.inp.t ^ (-(1 + ehPar))); let N_prim : ℕ := N - (Nat.ceil (D.inp.t ^ (-(5 / 1000 : ℝ))) + 1)
    let I_prim : ℕ → ({x // x ∈ D.extCoords} → Bool) → ℝ := fun k ω => if (proc.run k ω).status = .active ∧ (proc.run k ω).isExtra = false then 1 else 0
    prodMeasure P {ω | (N_prim : ℝ) ≤ ∑ k ∈ Finset.range N, I_prim k ω} ≤ ENNReal.ofReal (Real.exp (-(1 / 200 : ℝ) * D.inp.t ^ (-(ehPar - ePar - nuPar)))) := by
  intro P N N_prim I_prim; have ht0 := D.inp.ht_pos; set l : ℝ := D.inp.t ^ (1 + ePar); set r_star : ℝ := D.inp.t ^ (-nuPar); have hl_pos : 0 < l := Real.rpow_pos_of_pos ht0 _; let L_blk : ℕ := Nat.ceil (22 * r_star / l) + 1
  have hL_ge : 2 * (10 * r_star / l + (l * r_star) / l ^ 2) ≤ (L_blk : ℝ) := by
    have hrw : 2 * (10 * r_star / l + (l * r_star) / l ^ 2) = 22 * r_star / l := by field_simp [hl_pos.ne']; ring
    rw [hrw]; simp only [L_blk, Nat.cast_add, Nat.cast_one]; linarith only [Nat.le_ceil (22 * r_star / l)]
  have hmarkov := lyapunov_conditional_markov_duration_tail proc.filt proc.filt_mono N (fun k _ => proc.filt_le k)
    (fun k ω => (proc.run k ω).phiCur) I_prim err hl_pos (fun k _ => proc.stronglyMeasurable_run_comp k (fun st => st.phiCur)) hΦ_lo hΦ_hi
    (fun k _ => proc.stronglyMeasurable_run_comp k (fun st => if st.status = .active ∧ st.isExtra = false then (1 : ℝ) else 0)) (fun k _ ω => by dsimp only [I_prim]; split_ifs <;> simp)
    (fun k hk ω h1 => hΦ_act k hk ω (by dsimp only [I_prim] at h1; split_ifs at h1 with h; exact h; norm_num at h1))
    herr_meas herr_nn herr_sum hdrift (Nat.succ_le_succ (Nat.zero_le _)) hL_ge
  let m_dur : ℕ := N_prim / L_blk
  have hsub : {ω | (N_prim : ℝ) ≤ ∑ k ∈ Finset.range N, I_prim k ω} ⊆
      {ω | ((m_dur * L_blk : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range N, I_prim k ω} := fun ω hω =>
    show ((m_dur * L_blk : ℕ) : ℝ) ≤ _ from (Nat.cast_le (α := ℝ).mpr (Nat.div_mul_le_self N_prim L_blk)).trans hω
  refine (measure_mono hsub).trans ((hmarkov m_dur).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [half_pow_eq_exp_neg_log_two]; refine Real.exp_le_exp.mpr ?_
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [← Real.exp_le_exp, Real.exp_log zero_lt_two]; have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith only [exp_one_bounds.2, Real.exp_pos (1 / 2), hsq]
  have hL_le : (L_blk : ℝ) ≤ 24 * (r_star / l) := by
    have hrl1 : (1 : ℝ) ≤ r_star / l := by dsimp only [r_star, l]; rw [← Real.rpow_sub ht0]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold nuPar ePar; norm_num)
    simp only [L_blk, Nat.cast_add, Nat.cast_one]; have hc := Nat.ceil_lt_add_one (show 0 ≤ 22 * r_star / l by positivity)
    have hmul : 22 * r_star / l = 22 * (r_star / l) := mul_div_assoc _ _ _; linarith only [hc, hmul, hrl1]
  have hN_prim_ge : (1 / 2 : ℝ) * D.inp.t ^ (-(1 + ehPar)) ≤ (N_prim : ℝ) := by
    have h1e : (1 : ℝ) ≤ D.inp.t ^ (-(5 / 1000 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num); have hN_ge : D.inp.t ^ (-(1 + ehPar)) - 1 ≤ (N : ℝ) := by linarith only [Nat.lt_floor_add_one (D.inp.t ^ (-(1 + ehPar)))]
    have hNext_le : ((Nat.ceil (D.inp.t ^ (-(5 / 1000 : ℝ))) + 1 : ℕ) : ℝ) ≤ 3 * D.inp.t ^ (-(5 / 1000 : ℝ)) := by push_cast; linarith only [Nat.ceil_lt_add_one (Real.rpow_nonneg ht0.le (-(5 / 1000 : ℝ))), h1e]
    have hle_nat : Nat.ceil (D.inp.t ^ (-(5 / 1000 : ℝ))) + 1 ≤ N := by
      have : ((Nat.ceil (D.inp.t ^ (-(5 / 1000 : ℝ))) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by linarith only [hNext_le, hN_ge, ht_dur.2, h1e]
      exact_mod_cast this
    rw [show N_prim = N - (Nat.ceil (D.inp.t ^ (-(5 / 1000 : ℝ))) + 1) from rfl, Nat.cast_sub hle_nat]; linarith only [hN_ge, hNext_le, ht_dur.2, h1e]
  have hrat : (D.inp.t ^ (-(1 + ehPar))) / (r_star / l) = D.inp.t ^ (-(ehPar - ePar - nuPar)) := by dsimp only [r_star, l]; rw [← Real.rpow_sub ht0, ← Real.rpow_sub ht0]; congr 1; ring
  have hm_ge : (1 / 100 : ℝ) * D.inp.t ^ (-(ehPar - ePar - nuPar)) ≤ (m_dur : ℝ) := by
    have hL_pos : (0 : ℝ) < (L_blk : ℝ) := by positivity
    have hdiv_ge : (N_prim : ℝ) / (L_blk : ℝ) - 1 ≤ (m_dur : ℝ) := by
      have h1 : N_prim < (m_dur + 1) * L_blk := by change N_prim < (N_prim / L_blk + 1) * L_blk; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by simp only [L_blk]; omega)
      have h2 : (N_prim : ℝ) ≤ ((m_dur : ℝ) + 1) * (L_blk : ℝ) := by exact_mod_cast h1.le
      linarith only [(div_le_iff₀ hL_pos).mpr h2]
    have hq_ge : (1 / 48 : ℝ) * D.inp.t ^ (-(ehPar - ePar - nuPar)) ≤ (N_prim : ℝ) / (L_blk : ℝ) := by
      rw [← hrat, show (1 / 48 : ℝ) * (D.inp.t ^ (-(1 + ehPar)) / (r_star / l)) = ((1 / 2 : ℝ) * D.inp.t ^ (-(1 + ehPar))) / (24 * (r_star / l)) by ring]
      exact div_le_div₀ (by positivity) hN_prim_ge hL_pos hL_le
    have h100 : (100 : ℝ) ≤ D.inp.t ^ (-(ehPar - ePar - nuPar)) := by rw [Real.rpow_neg ht0.le, le_inv_comm₀ (by norm_num : (0 : ℝ) < 100) (Real.rpow_pos_of_pos ht0 _)]; norm_num; exact ht_dur.1
    linarith only [hdiv_ge, hq_ge, h100]
  nlinarith only [hlog2, hm_ge, Real.rpow_pos_of_pos ht0 (-(ehPar - ePar - nuPar))]
/-- **Channel 7B — Deterministic Lyapunov Barrier Termination (`HeatDynamics.lyapunov_clearing_terminates_before_N`):** Direct instantiation proving that any trajectory whose Lyapunov martingale stays below barrier `B_mart` terminates strictly before `N_prim` primary queries. -/
theorem channel7_deterministic_barrier_termination {L : ℕ} [NeZero L] (D : HeatEntryData L) (n N_prim : ℕ) (Φ I_prim drift err dM : ℕ → ℝ) {E_tot B_mart : ℝ}
    (hΦ0 : Φ 0 ≤ 0) (hΦn : -(10 * D.inp.t ^ (1 + ePar) * D.inp.t ^ (-nuPar)) ≤ Φ n) (hdecomp : ∀ k < n, Φ (k + 1) - Φ k = drift k + dM k) (hdrift : ∀ k < n, drift k ≤ -(D.inp.t ^ (1 + ePar)) ^ 2 * I_prim k + err k) (herr : ∑ k ∈ Finset.range n, err k ≤ E_tot)
    (hmart : ∑ k ∈ Finset.range n, dM k ≤ B_mart) (hbarrier : 10 * D.inp.t ^ (-nuPar) / D.inp.t ^ (1 + ePar) + (E_tot + B_mart) / (D.inp.t ^ (1 + ePar)) ^ 2 < (N_prim : ℝ)) :
    ∑ k ∈ Finset.range n, I_prim k < (N_prim : ℝ) :=
  lyapunov_clearing_terminates_before_N n N_prim Φ I_prim drift err dM (Real.rpow_pos_of_pos D.inp.ht_pos _) hΦ0 hΦn hdecomp hdrift herr hmart hbarrier
end HeatStateMachineAndChannels

/-! ## Section 5: All-Energy `StageState.HeatClearingSuccessBounds` & Master Theorem (`Pr(fail) ≤ exp(-t^{-10^{-12}})` and the success bounds) -/
section MasterHeatClearingTheorem
/-- Entrywise transfer bound from Woodbury operator norm bounds on `A₀ × A₀`: if `G_pre E - G_pre E₀` and `G_0 E - G_0 E₀` each have operator norm `≤ t^5500` on `A₀`, then `‖(G_pre E - G_0 E) i j - (G_pre E₀ - G_0 E₀) i j‖ ≤ 2 t^5500` for all `i, j ∈ A₀`. -/
lemma woodbury_entry_transfer_of_opNormLe {L : ℕ} [NeZero L] (inp : HeatBoxInput L) (G_pre G_pre0 G_0 G_00 : Matrix {x // x ∈ inp.Q} {x // x ∈ inp.Q} ℂ)
    (hpre : OpNormLe (submat (G_pre - G_pre0) (qFilter inp.Q inp.A0) (qFilter inp.Q inp.A0)) (inp.t ^ (5500 : ℕ))) (h0 : OpNormLe (submat (G_0 - G_00) (qFilter inp.Q inp.A0) (qFilter inp.Q inp.A0)) (inp.t ^ (5500 : ℕ))) {i j : Torus3D L} (hi : i ∈ inp.A0) (hj : j ∈ inp.A0) :
    ‖(G_pre ⟨i, inp.hA0_sub_Q hi⟩ ⟨j, inp.hA0_sub_Q hj⟩ - G_0 ⟨i, inp.hA0_sub_Q hi⟩ ⟨j, inp.hA0_sub_Q hj⟩) -
      (G_pre0 ⟨i, inp.hA0_sub_Q hi⟩ ⟨j, inp.hA0_sub_Q hj⟩ - G_00 ⟨i, inp.hA0_sub_Q hi⟩ ⟨j, inp.hA0_sub_Q hj⟩)‖ ≤
      2 * inp.t ^ (5500 : ℕ) := by
  let ia : {x // x ∈ qFilter inp.Q inp.A0} := ⟨⟨i, inp.hA0_sub_Q hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩; let ja : {x // x ∈ qFilter inp.Q inp.A0} := ⟨⟨j, inp.hA0_sub_Q hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have h1 : ‖G_pre ia.1 ja.1 - G_pre0 ia.1 ja.1‖ ≤ inp.t ^ (5500 : ℕ) := by simpa [submat, Matrix.sub_apply] using norm_entry_le_of_opNormLe hpre ia ja
  have h2 : ‖G_0 ia.1 ja.1 - G_00 ia.1 ja.1‖ ≤ inp.t ^ (5500 : ℕ) := by simpa [submat, Matrix.sub_apply] using norm_entry_le_of_opNormLe h0 ia ja
  have hsplit : (G_pre ia.1 ja.1 - G_0 ia.1 ja.1) - (G_pre0 ia.1 ja.1 - G_00 ia.1 ja.1) = (G_pre ia.1 ja.1 - G_pre0 ia.1 ja.1) - (G_0 ia.1 ja.1 - G_00 ia.1 ja.1) := by ring
  rw [hsplit]; exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
/-- **Completed Cell All-Energy `StageState.HeatClearingSuccessBounds` Theorem:** On a completed energy cell `[cellLo, cellHi]` with representative `E₀ ∈ [cellLo, cellHi]`, combines: - Exterior count & contact location (`T_ext ⊆ D.extCoords`, `|T_ext| < t^{-(1+e_h)}`, `dist_1(x, B) ≤ t^{-4}`), - Representative exterior bounds (2) at `E₀` transferred across all `E ∈ [cellLo, cellHi]` via Woodbury eq. (7) (`‖ΔG E i j - ΔG₀ i j‖ ≤ 2 t^{5500}`), - Energy-shift score transfer eq. (8) (`heat_energy_shift_score_bound`, upgrading `rowScore(E₀) ≤ 2 l` to `rowScore(E) ≤ 3 l`), - Core completion eq. (9) (`core_completion_to_success_bounds`), to prove ALL 13 fields of `StageState.HeatClearingSuccessBounds L D.inp T_ext (ΔG E) (DG E) C_out` at EVERY `E ∈ Set.Icc cellLo cellHi`. -/
theorem completed_cell_satisfies_HeatClearingSuccessBounds {L : ℕ} [NeZero L] (D : HeatEntryData L) (ht1 : D.inp.t ≤ 1) (T_ext : Finset (Torus3D L)) (y_pre vB_tor : Torus3D L → ℂ) (cellLo cellHi E₀ : ℝ) {C_rep α : ℝ} (hCrep : 0 ≤ C_rep) (hα : 0 < α)
    (hT_sub : T_ext ⊆ D.extCoords) (hT_card : (T_ext.card : ℝ) < D.inp.t ^ (-(1 + ehPar))) (hT_loc : ∀ x ∈ T_ext, ∃ b ∈ D.inp.B, (torusL1Dist L x b : ℝ) ≤ D.inp.t ^ (-4 : ℝ)) (hR_damp : ∀ x ∈ D.inp.A0 \ (D.inp.B ∪ T_ext), D.c_D * D.inp.t ≤ -(y_pre x).im)
    (hB_damp : ∀ x ∈ D.inp.B, D.c_D * D.inp.t ≤ -(y_pre x).im) (hT_real : ∀ x ∈ D.inp.Q, x ∉ D.inp.A0 \ T_ext → (y_pre x).im = 0) (hvB_supp : ∀ x, x ∉ D.inp.B → vB_tor x = 0) (ΔG₀ : Matrix (Torus3D L) (Torus3D L) ℂ)
    (hrep_sp : ∀ i ∈ D.inp.A0, ∀ j ∈ D.inp.A0, (1 + (torusL1Dist L i j : ℝ)) ^ betaPar * ‖ΔG₀ i j‖ ≤ C_rep * D.inp.t ^ (sPar / 2)) (hrep_l2 : ∀ i ∈ D.inp.A0, Real.sqrt (D.inp.t * ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 2) ≤ C_rep * D.inp.t ^ (sPar / 2))
    (hrep_l4 : ∀ i ∈ D.inp.A0, Real.sqrt (Real.sqrt (D.inp.t ^ 2 * ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 4)) ≤ C_rep * D.inp.t ^ (sPar / 2) * D.inp.t ^ ((1 + deltaPar) / 4)) (hrep_hs : D.inp.t * ∑ i ∈ D.inp.A0, ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 2 ≤ C_rep * D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar)))
    (hrep_diag : ∃ a b₀ : Torus3D L → ℂ, (∀ i ∈ D.inp.A0, ΔG₀ i i = a i + b₀ i) ∧
      (∑ i ∈ D.inp.A0, ‖a i‖ ^ 2 ≤ C_rep * D.inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar)) ∧
      (∀ i ∈ D.inp.A0, ‖b₀ i‖ ≤ C_rep * D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)))
    (ΔG : ℝ → Matrix (Torus3D L) (Torus3D L) ℂ) (G_pre G_sharp : ℝ → Matrix {x // x ∈ D.inp.Q} {x // x ∈ D.inp.Q} ℂ) (C_G C_Gs : ℝ → ℝ) (hAG0 : cutSchrodingerMat L D.inp.Q y_pre E₀ * G_pre E₀ = 1) (hGA0 : G_pre E₀ * cutSchrodingerMat L D.inp.Q y_pre E₀ = 1)
    (hM0 : (regMat (cutBoxX D.inp.Q y_pre (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) (G_pre E₀)) (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q D.inp.B) (G_pre E₀)) 0 α).PosDef)
    (hscore0 : ∀ i : {x // x ∈ qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))},
      rowScore (cutBoxX D.inp.Q y_pre (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) (G_pre E₀))
        (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q D.inp.B) (G_pre E₀)) 0 α hM0 i ≤ 2 * D.inp.t ^ (1 + ePar))
    (hcell : ∀ E ∈ Set.Icc cellLo cellHi,
      (∀ i ∈ D.inp.A0, ∀ j ∈ D.inp.A0, ‖ΔG E i j - ΔG₀ i j‖ ≤ 2 * D.inp.t ^ (5500 : ℕ)) ∧
      0 ≤ C_G E ∧ 0 ≤ C_Gs E ∧ α * C_G E ≤ 1 ∧ α * C_Gs E ≤ 1 ∧
      Real.sqrt ((2 * |E - E₀| * Real.sqrt (C_G E) / Real.sqrt α) ^ 2 + (|E - E₀| * C_G E) ^ 2) ≤ (1 / 8 : ℝ) * D.inp.t ^ (1 + ePar) ∧
      cutSchrodingerMat L D.inp.Q y_pre E * G_pre E = 1 ∧ G_pre E * cutSchrodingerMat L D.inp.Q y_pre E = 1 ∧
      (cutSchrodingerMat L D.inp.Q y_pre E + Matrix.diagonal (fun i : {x // x ∈ D.inp.Q} => vB_tor i.1)) * G_sharp E = 1 ∧
      G_sharp E * (cutSchrodingerMat L D.inp.Q y_pre E + Matrix.diagonal (fun i : {x // x ∈ D.inp.Q} => vB_tor i.1)) = 1 ∧
      (G_sharp E)ᵀ = G_sharp E ∧ OpNormLe (G_pre E) (C_G E) ∧ OpNormLe (G_sharp E) (C_Gs E) ∧
      OpNormLe (scatteringMat (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (G_sharp E)) 1 ∧
      OpNormLe (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (G_sharp E)) (Real.sqrt (C_Gs E)) ∧
      (regMat (cutBoxX D.inp.Q y_pre (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) (G_pre E))
        (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q D.inp.B) (G_pre E)) 0 α).PosDef) :
    let DG : ℝ → Matrix (Torus3D L) (Torus3D L) ℂ := fun E i j => if hi : i ∈ D.inp.Q then if hj : j ∈ D.inp.Q then (G_sharp E - G_pre E) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0; let C_out : ℝ := max (2 * C_rep + 8) (10000 / (min D.c_D 1) ^ 4)
    ∀ E ∈ Set.Icc cellLo cellHi, StageState.HeatClearingSuccessBounds L D.inp T_ext (ΔG E) (DG E) C_out := by
  intro DG C_out E hE; obtain ⟨hΔtr, hCG, hCGs, hαG, hαGs, hshift, hAG, hGA, hAGs, hGAs, hGs_sym, hG_op, hGs_op, hS_sh, hFR_sh, hME⟩ := hcell E hE; have ht0 := D.inp.ht_pos; have hCout_rep : 2 * C_rep + 8 ≤ C_out := le_max_left _ _
  have hCout_core : 10000 / (min D.c_D 1) ^ 4 ≤ C_out := le_max_right _ _; have hCout_nn : 0 ≤ C_out := le_trans (by linarith only [hCrep]) hCout_rep; have hcD'_pos : 0 < min D.c_D 1 := lt_min D.hcD_pos zero_lt_one
  have hdisj_TB : Disjoint T_ext D.inp.B := Finset.disjoint_left.mpr fun x hxT => (Finset.mem_sdiff.mp (hT_sub hxT)).2; have hA0_card : (D.inp.A0.card : ℝ) ≤ D.inp.t ^ (-30 : ℝ) := (Nat.cast_le.mpr (Finset.card_le_card D.inp.hA0_sub_Q)).trans D.inp.hQ_card
  have hD_nn : ∀ x : {a // a ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y_pre x := fun x => by
    unfold cutBoxD; by_cases hxA : x.1 ∈ D.inp.A0 \ T_ext
    · by_cases hxB : x.1 ∈ D.inp.B
      · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hB_damp x.1 hxB)
      · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hR_damp x.1 (by simp only [Finset.mem_sdiff, Finset.mem_union] at hxA ⊢; exact ⟨hxA.1, fun h => h.elim hxB hxA.2⟩))
    · rw [hT_real x.1 x.2 hxA, neg_zero]
  have hscoreE : ∀ i : {x // x ∈ qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))},
      rowScore (cutBoxX D.inp.Q y_pre (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) (G_pre E)) (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q D.inp.B) (G_pre E)) 0 α hME i ≤ 3 * D.inp.t ^ (1 + ePar) := fun i => by
    let A_Q := qFilter D.inp.Q (D.inp.A0 \ T_ext); let B_Q := qFilter D.inp.Q D.inp.B; let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    have hBA_Q : B_Q ⊆ A_Q := fun x hx => by
      have hxB : x.1 ∈ D.inp.B := by simpa [B_Q, qFilter] using hx
      simp only [A_Q, qFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; exact ⟨D.inp.hB_sub_A0 hxB, Finset.disjoint_right.mp hdisj_TB hxB⟩
    have hRA_Q : R_Q ⊆ A_Q := fun x hx => by simp only [A_Q, R_Q, qFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union] at hx ⊢; exact ⟨hx.1, fun h => hx.2 (Or.inr h)⟩
    have hBR_disj : Disjoint B_Q R_Q := Finset.disjoint_left.mpr fun x hxB hxR => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxR).2).2 (Finset.mem_union_left _ (Finset.mem_filter.mp hxB).2)
    have hD_supp : ∀ x ∉ A_Q, cutBoxD D.inp.Q y_pre x = 0 := fun x hx => by simp [cutBoxD, hT_real x.1 x.2 (by simpa [A_Q, qFilter] using hx)]
    have hη_half : (1 / 8 : ℝ) * D.inp.t ^ (1 + ePar) ≤ 1 / 2 := by have hle1 : D.inp.t ^ (1 + ePar) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold ePar; norm_num); linarith only [hle1]
    have hE_eq : E₀ + (E - E₀) = E := by ring
    rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG0 hGA0 hAG hGA
    have hsh := heat_energy_shift_score_bound (cutBoxH0 D.inp.Q y_pre) (cutBoxH0_transpose D.inp.Q y_pre)
      (cutBoxD D.inp.Q y_pre) hD_nn A_Q B_Q R_Q hD_supp hBA_Q hRA_Q hBR_disj E₀ (E - E₀) (G_pre E₀) (G_pre E)
      hCG le_rfl hα (by positivity) hη_half hAG0 hGA0 (hE_eq.symm ▸ hAG) (hE_eq.symm ▸ hGA) hG_op hM0 hME hshift i
    have h1 : rowScore (cutBoxX D.inp.Q y_pre (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) (G_pre E))
        (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q D.inp.B) (G_pre E)) 0 α hME i -
      rowScore (cutBoxX D.inp.Q y_pre (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) (G_pre E₀)) (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q D.inp.B) (G_pre E₀)) 0 α hM0 i ≤
      8 * ((1 / 8 : ℝ) * D.inp.t ^ (1 + ePar)) := (abs_le.mp hsh).2
    have h0 := hscore0 i; linarith only [h1, h0]
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := core_completion_to_success_bounds D.inp T_ext y_pre vB_tor E (G_pre E) (G_sharp E)
    hcD'_pos (min_le_right _ _) ht1 hCG hCGs hα.le hαG hαGs
    (fun x hx => (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le).trans (hR_damp x hx)) (fun x hx => (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le).trans (hB_damp x hx))
    hT_real hvB_supp hAG hGA hAGs hGAs hGs_sym hG_op hGs_op hS_sh hFR_sh hME hscoreE
  have hsq_pt : ∀ i ∈ D.inp.A0, ∀ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 2 ≤ 2 * ‖ΔG₀ i j‖ ^ 2 + 8 * D.inp.t ^ (11000 : ℕ) := fun i hi j hj => by
    have htri : ‖ΔG E i j‖ ≤ ‖ΔG₀ i j‖ + 2 * D.inp.t ^ (5500 : ℕ) := by have h := norm_add_le (ΔG₀ i j) (ΔG E i j - ΔG₀ i j); rw [add_sub_cancel] at h; linarith only [h, hΔtr i hi j hj]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖ΔG₀ i j‖ + 2 * D.inp.t ^ (5500 : ℕ)) ^ 2 ≤ 2 * ‖ΔG₀ i j‖ ^ 2 + 8 * D.inp.t ^ (11000 : ℕ) := by
      have hpow : (2 * D.inp.t ^ (5500 : ℕ)) ^ 2 = 4 * D.inp.t ^ (11000 : ℕ) := by ring
      nlinarith only [sq_nonneg (‖ΔG₀ i j‖ - 2 * D.inp.t ^ (5500 : ℕ)), hpow]
    exact hsq.trans h2
  have hp4_pt : ∀ i ∈ D.inp.A0, ∀ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 4 ≤ 8 * ‖ΔG₀ i j‖ ^ 4 + 128 * D.inp.t ^ (22000 : ℕ) := fun i hi j hj => by
    have h2 := hsq_pt i hi j hj; have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2; have hpow : (8 * D.inp.t ^ (11000 : ℕ)) ^ 2 = 64 * D.inp.t ^ (22000 : ℕ) := by ring
    have hbd : (2 * ‖ΔG₀ i j‖ ^ 2 + 8 * D.inp.t ^ (11000 : ℕ)) ^ 2 ≤ 8 * ‖ΔG₀ i j‖ ^ 4 + 128 * D.inp.t ^ (22000 : ℕ) := by nlinarith only [sq_nonneg (2 * ‖ΔG₀ i j‖ ^ 2 - 8 * D.inp.t ^ (11000 : ℕ)), hpow]
    exact (show ‖ΔG E i j‖ ^ 4 ≤ (2 * ‖ΔG₀ i j‖ ^ 2 + 8 * D.inp.t ^ (11000 : ℕ)) ^ 2 by convert h4 using 1; ring).trans hbd
  refine ⟨hT_card, hT_loc, hdisj_TB, ?_, ?_, ?_, ?_, ?_,
    fun i hi j hj => (hc1 i hi j hj).trans (mul_le_mul_of_nonneg_right hCout_core (Real.rpow_nonneg ht0.le _)),
    fun i hi => (hc2 i hi).trans (mul_le_mul_of_nonneg_right hCout_core (Real.rpow_nonneg ht0.le _)),
    fun i hi => (hc3 i hi).trans (mul_le_mul_of_nonneg_right hCout_core (Real.rpow_nonneg ht0.le _)),
    (hc4).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCout_core (Nat.cast_nonneg _)) ht0.le), (hc5).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCout_core (Nat.cast_nonneg _)) (Real.rpow_nonneg ht0.le _))⟩
  · -- ext_spatial
    intro i hi j hj; have htri : ‖ΔG E i j‖ ≤ ‖ΔG₀ i j‖ + 2 * D.inp.t ^ (5500 : ℕ) := by have h := norm_add_le (ΔG₀ i j) (ΔG E i j - ΔG₀ i j); rw [add_sub_cancel] at h; linarith only [h, hΔtr i hi j hj]
    have hd_ge1 : (1 : ℝ) ≤ 1 + (torusL1Dist L i j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (torusL1Dist L i j)]
    have hw_le : (1 + (torusL1Dist L i j : ℝ)) ^ betaPar ≤ 2 * D.inp.t ^ (-10 : ℝ) := by
      have h1 : (1 + (torusL1Dist L i j : ℝ)) ^ betaPar ≤ (1 + (torusL1Dist L i j : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge1 (by unfold betaPar; norm_num); rw [Real.rpow_one] at h1; have h2 := D.hQ_diam i (D.inp.hA0_sub_Q hi) j (D.inp.hA0_sub_Q hj)
      have h3 : (1 : ℝ) ≤ D.inp.t ^ (-10 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num); linarith only [h1, h2, h3]
    have herr : (1 + (torusL1Dist L i j : ℝ)) ^ betaPar * (2 * D.inp.t ^ (5500 : ℕ)) ≤ 4 * D.inp.t ^ (sPar / 2) := by
      have h1 := mul_le_mul_of_nonneg_right hw_le (by positivity : 0 ≤ 2 * D.inp.t ^ (5500 : ℕ))
      have h2 : 2 * D.inp.t ^ (-10 : ℝ) * (2 * D.inp.t ^ (5500 : ℕ)) = 4 * D.inp.t ^ (5490 : ℝ) := by
        rw [show D.inp.t ^ (5500 : ℕ) = D.inp.t ^ (5500 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        rw [show 2 * D.inp.t ^ (-10 : ℝ) * (2 * D.inp.t ^ (5500 : ℝ)) = 4 * (D.inp.t ^ (-10 : ℝ) * D.inp.t ^ (5500 : ℝ)) by ring, ← Real.rpow_add ht0]
        congr 2; norm_num
      have h3 : D.inp.t ^ (5490 : ℝ) ≤ D.inp.t ^ (sPar / 2) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold sPar; norm_num); rw [h2] at h1; linarith only [h1, h3]
    have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (show 0 ≤ 1 + (torusL1Dist L i j : ℝ) by linarith only [hd_ge1]) betaPar)
    rw [mul_add] at hmul; have hsum : (1 + (torusL1Dist L i j : ℝ)) ^ betaPar * ‖ΔG E i j‖ ≤ (C_rep + 4) * D.inp.t ^ (sPar / 2) := by linarith only [hmul, hrep_sp i hi j hj, herr]
    exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith only [hCout_rep, hCrep]) (Real.rpow_nonneg ht0.le _))
  · -- ext_row_l2
    intro i hi; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; have ht_sq : (D.inp.t ^ (sPar / 2)) ^ 2 = D.inp.t ^ sPar := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    have h0_sq : D.inp.t * ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 2 ≤ C_rep ^ 2 * D.inp.t ^ sPar := by have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrep_l2 i hi) 2; rwa [Real.sq_sqrt (mul_nonneg ht0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)), mul_pow, ht_sq] at h
    have hsum_le : D.inp.t * ∑ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 2 ≤
        2 * (D.inp.t * ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 2) + 8 * D.inp.t * (D.inp.A0.card : ℝ) * D.inp.t ^ (11000 : ℕ) := by
      have h1 : ∑ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 2 ≤ ∑ j ∈ D.inp.A0, (2 * ‖ΔG₀ i j‖ ^ 2 + 8 * D.inp.t ^ (11000 : ℕ)) := Finset.sum_le_sum fun j hj => hsq_pt i hi j hj; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ht0.le; linarith only [h2]
    have herr : 8 * D.inp.t * (D.inp.A0.card : ℝ) * D.inp.t ^ (11000 : ℕ) ≤ 8 * D.inp.t ^ sPar := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA0_card (by positivity : 0 ≤ 8 * D.inp.t)) (pow_nonneg ht0.le 11000)
      have h2 : 8 * D.inp.t * D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (11000 : ℕ) = 8 * D.inp.t ^ (10971 : ℝ) := by
        rw [show D.inp.t ^ (11000 : ℕ) = D.inp.t ^ (11000 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        calc 8 * D.inp.t * D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (11000 : ℝ)
            = 8 * ((D.inp.t ^ (1 : ℝ) * D.inp.t ^ (-30 : ℝ)) * D.inp.t ^ (11000 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 8 * D.inp.t ^ (10971 : ℝ) := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; norm_num
      have h3 : D.inp.t ^ (10971 : ℝ) ≤ D.inp.t ^ sPar := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold sPar; norm_num); rw [h2] at h1; linarith only [h1, h3]
    have hsq_rhs : (C_out * D.inp.t ^ (sPar / 2)) ^ 2 = C_out ^ 2 * D.inp.t ^ sPar := by rw [mul_pow, ht_sq]
    rw [hsq_rhs]; have hC2 : 2 * C_rep ^ 2 + 8 ≤ C_out ^ 2 := by nlinarith only [hCout_rep, hCrep]
    exact (by linarith only [hsum_le, h0_sq, herr] : D.inp.t * ∑ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 2 ≤ (2 * C_rep ^ 2 + 8) * D.inp.t ^ sPar).trans (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg ht0.le _))
  · -- ext_row_l4
    intro i hi; refine Real.sqrt_le_iff.mpr ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
    have hp4_pow : (D.inp.t ^ (sPar / 2) * D.inp.t ^ ((1 + deltaPar) / 4)) ^ 4 = D.inp.t ^ (2 * sPar + 1 + deltaPar) := by rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; congr 1; push_cast; ring
    have h0_p4 : D.inp.t ^ 2 * ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 4 ≤ C_rep ^ 4 * D.inp.t ^ (2 * sPar + 1 + deltaPar) := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrep_l4 i hi) 2; rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at h1; have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2; rw [Real.sq_sqrt (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))] at h2
      have hr : ((C_rep * D.inp.t ^ (sPar / 2) * D.inp.t ^ ((1 + deltaPar) / 4)) ^ 2) ^ 2 = C_rep ^ 4 * D.inp.t ^ (2 * sPar + 1 + deltaPar) := by rw [← pow_mul, show 2 * 2 = 4 by norm_num, mul_assoc, mul_pow, hp4_pow]
      linarith only [h2, hr]
    have hsum_le : D.inp.t ^ 2 * ∑ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 4 ≤
        8 * (D.inp.t ^ 2 * ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 4) + 128 * D.inp.t ^ 2 * (D.inp.A0.card : ℝ) * D.inp.t ^ (22000 : ℕ) := by
      have h1 : ∑ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 4 ≤ ∑ j ∈ D.inp.A0, (8 * ‖ΔG₀ i j‖ ^ 4 + 128 * D.inp.t ^ (22000 : ℕ)) := Finset.sum_le_sum fun j hj => hp4_pt i hi j hj; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg D.inp.t); linarith only [h2]
    have herr : 128 * D.inp.t ^ 2 * (D.inp.A0.card : ℝ) * D.inp.t ^ (22000 : ℕ) ≤ 128 * D.inp.t ^ (2 * sPar + 1 + deltaPar) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA0_card (by positivity : 0 ≤ 128 * D.inp.t ^ 2)) (pow_nonneg ht0.le 22000)
      have h2 : 128 * D.inp.t ^ 2 * D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (22000 : ℕ) = 128 * D.inp.t ^ (21972 : ℝ) := by
        rw [show D.inp.t ^ (2 : ℕ) = D.inp.t ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num, show D.inp.t ^ (22000 : ℕ) = D.inp.t ^ (22000 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        calc 128 * D.inp.t ^ (2 : ℝ) * D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (22000 : ℝ)
            = 128 * ((D.inp.t ^ (2 : ℝ) * D.inp.t ^ (-30 : ℝ)) * D.inp.t ^ (22000 : ℝ)) := by ring
          _ = 128 * D.inp.t ^ (21972 : ℝ) := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; norm_num
      have h3 : D.inp.t ^ (21972 : ℝ) ≤ D.inp.t ^ (2 * sPar + 1 + deltaPar) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold sPar deltaPar; norm_num); rw [h2] at h1; linarith only [h1, h3]
    have hrhs : ((C_out * D.inp.t ^ (sPar / 2) * D.inp.t ^ ((1 + deltaPar) / 4)) ^ 2) ^ 2 = C_out ^ 4 * D.inp.t ^ (2 * sPar + 1 + deltaPar) := by rw [← pow_mul, show 2 * 2 = 4 by norm_num, mul_assoc, mul_pow, hp4_pow]
    rw [hrhs]
    have hC4 : 8 * C_rep ^ 4 + 128 ≤ C_out ^ 4 := by
      have hpow4 : (2 * C_rep + 8) ^ 4 ≤ C_out ^ 4 := pow_le_pow_left₀ (by linarith only [hCrep]) hCout_rep 4; have hexp : (2 * C_rep + 8) ^ 4 = 16 * C_rep ^ 4 + 256 * C_rep ^ 3 + 1536 * C_rep ^ 2 + 4096 * C_rep + 4096 := by ring
      have hc0 : 0 ≤ C_rep ^ 4 := pow_nonneg hCrep 4; have hc3 : 0 ≤ C_rep ^ 3 := pow_nonneg hCrep 3; have hc2 : 0 ≤ C_rep ^ 2 := sq_nonneg C_rep; linarith only [hpow4, hexp, hCrep, hc2, hc3, hc0]
    exact (by linarith only [hsum_le, h0_p4, herr] : D.inp.t ^ 2 * ∑ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 4 ≤ (8 * C_rep ^ 4 + 128) * D.inp.t ^ (2 * sPar + 1 + deltaPar)).trans (mul_le_mul_of_nonneg_right hC4 (Real.rpow_nonneg ht0.le _))
  · -- ext_hs_sq
    have hsum_le : D.inp.t * ∑ i ∈ D.inp.A0, ∑ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 2 ≤
        2 * (D.inp.t * ∑ i ∈ D.inp.A0, ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 2) + 8 * D.inp.t * (D.inp.A0.card : ℝ) ^ 2 * D.inp.t ^ (11000 : ℕ) := by
      have h1 : ∑ i ∈ D.inp.A0, ∑ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 2 ≤
          ∑ i ∈ D.inp.A0, (2 * (∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 2) + (D.inp.A0.card : ℝ) * (8 * D.inp.t ^ (11000 : ℕ))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi1 := Finset.sum_le_sum fun j hj => hsq_pt i hi j hj; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hi1; exact hi1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1; have h2 := mul_le_mul_of_nonneg_left h1 ht0.le; linarith only [h2]
    have herr : 8 * D.inp.t * (D.inp.A0.card : ℝ) ^ 2 * D.inp.t ^ (11000 : ℕ) ≤ 8 * D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar)) := by
      have hA2 : (D.inp.A0.card : ℝ) ^ 2 ≤ D.inp.t ^ (-60 : ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hA0_card 2).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; norm_num)
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ 8 * D.inp.t)) (pow_nonneg ht0.le 11000)
      have h2 : 8 * D.inp.t * D.inp.t ^ (-60 : ℝ) * D.inp.t ^ (11000 : ℕ) = 8 * D.inp.t ^ (10941 : ℝ) := by
        rw [show D.inp.t ^ (11000 : ℕ) = D.inp.t ^ (11000 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        calc 8 * D.inp.t * D.inp.t ^ (-60 : ℝ) * D.inp.t ^ (11000 : ℝ)
            = 8 * ((D.inp.t ^ (1 : ℝ) * D.inp.t ^ (-60 : ℝ)) * D.inp.t ^ (11000 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 8 * D.inp.t ^ (10941 : ℝ) := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; norm_num
      have h3 : D.inp.t ^ (10941 : ℝ) ≤ D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar)) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold deltaPar; norm_num); rw [h2] at h1; linarith only [h1, h3]
    exact (by linarith only [hsum_le, hrep_hs, herr] : D.inp.t * ∑ i ∈ D.inp.A0, ∑ j ∈ D.inp.A0, ‖ΔG E i j‖ ^ 2 ≤ (2 * C_rep + 8) * D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar))).trans (mul_le_mul_of_nonneg_right hCout_rep (Real.rpow_nonneg ht0.le _))
  · -- ext_diag_split
    obtain ⟨a, b₀, hsplit0, ha2, hb0⟩ := hrep_diag; refine ⟨a, fun i => b₀ i + (ΔG E i i - ΔG₀ i i), fun i hi => by dsimp only; rw [hsplit0 i hi]; ring, ha2.trans (mul_le_mul_of_nonneg_right (by linarith only [hCout_rep, hCrep]) (Real.rpow_nonneg ht0.le _)), fun i hi => ?_⟩
    have htri := (norm_add_le (b₀ i) (ΔG E i i - ΔG₀ i i)).trans (add_le_add (hb0 i hi) (hΔtr i hi i hi))
    have ht5500 : D.inp.t ^ (5500 : ℕ) ≤ D.inp.t ^ ((31 / 100 : ℝ) * deltaPar) := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold deltaPar; norm_num)
    exact (by linarith only [htri, ht5500] : ‖b₀ i + (ΔG E i i - ΔG₀ i i)‖ ≤ (C_rep + 2) * D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)).trans (mul_le_mul_of_nonneg_right (by linarith only [hCout_rep, hCrep]) (Real.rpow_nonneg ht0.le _))
/-- **Master Adaptive Heat-Clearing Theorem (Unconditional):** For any fixed positive entry/moment constants `(c_D, C_in, C_met, A_bound, B0, C_pt, C_c2, C_j, C_v2, C_vp, C_w, C_sj, C_sv, C_rep)`, there exist uniform `(C_cells, C_out, t_star)` such that on ANY torus side `L`, ANY cut-box input `D : HeatEntryData L` with `D.inp.t ≤ t_star` and `D.inp.t_f < D.inp.lam ^ 2`, and ANY family of prescribed single-branch adaptive heat executions indexed by `HeatBranchAddr M_init M_child J_max` (with `J_max = ⌈4(1 + logClock t)⌉ + 4`, `M_init = ⌈C_in t^{-6040}⌉ + 1`, `M_child = ⌈4 t^{-80}⌉ + 1`): 1. **Schedule & Address Count:** `scheduleTau t J_max ≤ exp(-2 t^{-1.06})` and `|HeatBranchAddr| ≤ exp(C_cells (1 + logClock t)²)`. 2. **Conditional Failure Probability:** Under the independent unread exterior binary product law `prodMeasure (heatExtProductSpace D ht1 hpos)`, the union of all 7 numerical failure channels across all prescribed branches has probability **`≤ exp(-t^{-10^{-12}})`** (via `HeatDynamics.heat_clearing_failure_probability_bound`). 3. **All-Energy Success Bounds:** Every completed (non-failed) energy cell satisfies **`StageState.HeatClearingSuccessBounds L D.inp T_ext (ΔG E) (DG E) C_out`** simultaneously at EVERY energy `E` in the cell. -/
theorem adaptive_heat_clearing_master_theorem {c_D C_in C_met A_bound C_pt C_c2 C_j C_v2 C_vp C_w C_sj C_sv C_rep : ℝ} (B0 : ℕ)
    (hcD : 0 < c_D) (hCD : c_D ≤ C_in) (hCin : 1 ≤ C_in) (hCmet : 0 ≤ C_met) (hA : 1 ≤ A_bound) (hCpt : 0 < C_pt) (hCc2 : 0 < C_c2) (hCj : 0 < C_j) (hCv2 : 0 < C_v2) (hCvp : 0 < C_vp) (hCw : 0 < C_w) (hCsj : 0 < C_sj) (hCsv : 0 < C_sv) (hCrep : 0 ≤ C_rep) :
    ∃ (C_cells C_out t_star : ℝ), 0 ≤ C_cells ∧ 0 < C_out ∧ 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ {L : ℕ} [NeZero L] (D : HeatEntryData L) (_ht_le : D.inp.t ≤ t_star) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2),
        D.c_D = c_D → D.C_in = C_in → D.C_met = C_met → D.inp.A_bound = A_bound → D.inp.B0 = B0 →
        let P := heatExtProductSpace D ht1 hpos; let J_max : ℕ := Nat.ceil (4 * (1 + logClock D.inp.t)) + 4; let M_init : ℕ := Nat.ceil (C_in * D.inp.t ^ (-6040 : ℝ)) + 1; let M_child : ℕ := Nat.ceil (4 * D.inp.t ^ (-80 : ℝ)) + 1; let N : ℕ := Nat.floor (D.inp.t ^ (-(1 + ehPar)))
        let N_ext : ℕ := Nat.ceil (D.inp.t ^ (-(5 / 1000 : ℝ))) + 1; let N_prim : ℕ := N - N_ext
        scheduleTau D.inp.t J_max ≤ Real.exp (-2 * D.inp.t ^ (-(106 / 100 : ℝ))) ∧
        ((Finset.univ : Finset (HeatBranchAddr M_init M_child J_max)).card : ℝ) ≤ Real.exp (C_cells * (1 + logClock D.inp.t) ^ 2) ∧
        (∀ (proc : HeatBranchAddr M_init M_child J_max → AdaptiveQueryProcess {x // x ∈ D.extCoords} (HeatBranchState L D))
          (rawRow2 rawRow4 : HeatBranchAddr M_init M_child J_max → {w // w ∈ D.inp.Q} → HeatBranchState L D → Bool → ({w // w ∈ D.inp.Q} → ℂ))
          (rawPair : HeatBranchAddr M_init M_child J_max → {w // w ∈ D.inp.Q} → {w // w ∈ D.inp.Q} → HeatBranchState L D → Bool → ℂ)
          (vRow2 vRow4 : HeatBranchAddr M_init M_child J_max → {w // w ∈ D.inp.Q} → HeatBranchState L D → ℝ)
          (vPair : HeatBranchAddr M_init M_child J_max → {w // w ∈ D.inp.Q} → {w // w ∈ D.inp.Q} → HeatBranchState L D → ℝ)
          (rawScore : HeatBranchAddr M_init M_child J_max → {w // w ∈ D.inp.Q} → HeatBranchState L D → Bool → ℂ)
          (vScore : HeatBranchAddr M_init M_child J_max → {w // w ∈ D.inp.Q} → HeatBranchState L D → ℝ)
          (errPhi : HeatBranchAddr M_init M_child J_max → ℕ → ({x // x ∈ D.extCoords} → Bool) → ℝ)
          (B_Φ : HeatBranchAddr M_init M_child J_max → ℝ)
          (TotalNumFail : Set ({x // x ∈ D.extCoords} → Bool)),
          (∀ a,
            (∀ st c, (proc a).nextCoord st = some c → ∑ s : Bool, P.margin c s * (if heatIsReversal (D.inp.b_ext c.1) s then (1 : ℝ) else 0) ≤ D.inp.t / D.inp.lam ^ 2) ∧
            (∀ st c s, (proc a).nextCoord st = some c → ‖st.stepCoeff c s‖ ≤ C_pt / Real.sqrt D.inp.t) ∧
            (∀ st c, (proc a).nextCoord st = some c → ∑ s : Bool, P.margin c s * ‖st.stepCoeff c s‖ ^ 2 ≤ C_c2) ∧
            (∀ st c, (proc a).nextCoord st = some c → Real.sqrt (∑ i : {w // w ∈ D.inp.Q}, ‖st.hCur i (extInQ D c)‖ ^ 4) ≤ (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar))) ∧
            (∀ st c, (proc a).nextCoord st = some c → lpNorm2 (fun i => st.hCur i (extInQ D c)) ≤ C_w ∧ lpNorm2 (fun j => st.hCur (extInQ D c) j) ≤ C_w) ∧
            (∀ i st, 0 ≤ vRow2 a i st) ∧ (∀ i st, 0 ≤ vRow4 a i st) ∧ (∀ i j st, 0 ≤ vPair a i j st) ∧
            (∀ i ω, ∑ k ∈ Finset.range N, vRow2 a i ((proc a).run k ω) ≤ C_v2 * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) ∧
            (∀ i ω, ∑ k ∈ Finset.range N, vRow4 a i ((proc a).run k ω) ≤ C_v2 * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) ∧
            (∀ i j ω, ∑ k ∈ Finset.range N, vPair a i j ((proc a).run k ω) ≤ C_vp * D.inp.t ^ (deltaPar - 20 * betaPar)) ∧
            (∀ i k, k < N → ∀ ω c s, (proc a).nextCoord ((proc a).run k ω) = some c → lpNorm2 (rawRow2 a i ((proc a).run k ω) s) ≤ C_j * D.inp.t ^ (chiPar * betaPar)) ∧
            (∀ i k, k < N → ∀ ω c s, (proc a).nextCoord ((proc a).run k ω) = some c → lpNorm4 (rawRow4 a i ((proc a).run k ω) s) ≤ C_j * D.inp.t ^ (chiPar * betaPar)) ∧
            (∀ i j k, k < N → ∀ ω c s, (proc a).nextCoord ((proc a).run k ω) = some c → ‖rawPair a i j ((proc a).run k ω) s‖ ≤ C_j * D.inp.t ^ (chiPar * betaPar)) ∧
            (∀ i k, k < N → ∀ ω c, (proc a).nextCoord ((proc a).run k ω) = some c → ∑ s : Bool, P.margin c s * (lpNorm2 (rawRow2 a i ((proc a).run k ω) s)) ^ 2 ≤ vRow2 a i ((proc a).run k ω)) ∧
            (∀ i k, k < N → ∀ ω c, (proc a).nextCoord ((proc a).run k ω) = some c → ∑ s : Bool, P.margin c s * (lpNorm4 (rawRow4 a i ((proc a).run k ω) s)) ^ 2 ≤ vRow4 a i ((proc a).run k ω)) ∧
            (∀ i j k, k < N → ∀ ω c, (proc a).nextCoord ((proc a).run k ω) = some c → ∑ s : Bool, P.margin c s * ‖rawPair a i j ((proc a).run k ω) s‖ ^ 2 ≤ vPair a i j ((proc a).run k ω)) ∧
            (∀ i st, 0 ≤ vScore a i st) ∧
            (∀ i ω, ∑ k ∈ Finset.range N, vScore a i ((proc a).run k ω) ≤ C_sv * D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) ∧
            (∀ i k, k < N → ∀ ω c s, (proc a).nextCoord ((proc a).run k ω) = some c → ‖rawScore a i ((proc a).run k ω) s‖ ≤ C_sj * D.inp.t ^ (chiPar * betaPar)) ∧
            (∀ i k, k < N → ∀ ω c, (proc a).nextCoord ((proc a).run k ω) = some c → ∑ s : Bool, P.margin c s * ‖rawScore a i ((proc a).run k ω) s‖ ^ 2 ≤ vScore a i ((proc a).run k ω)) ∧
            (∀ k ≤ N, ∀ ω, -(10 * D.inp.t ^ (1 + ePar) * D.inp.t ^ (-nuPar)) ≤ ((proc a).run k ω).phiCur) ∧
            (∀ k ≤ N, ∀ ω, ((proc a).run k ω).phiCur ≤ B_Φ a) ∧
            (∀ k < N, ∀ ω, (((proc a).run k ω).status = .active ∧ ((proc a).run k ω).isExtra = false) → ((proc a).run k ω).phiCur ≤ 0) ∧
            (∀ k < N, StronglyMeasurable[(proc a).filt k] (errPhi a k)) ∧
            (∀ k < N, ∀ ω, 0 ≤ errPhi a k ω) ∧
            (∀ ω, ∑ k ∈ Finset.range N, errPhi a k ω ≤ D.inp.t ^ (1 + ePar) * D.inp.t ^ (-nuPar)) ∧
            (∀ k < N, ∀ᵐ ω ∂(prodMeasure P),
              (prodMeasure P)[fun ω => ((proc a).run (k + 1) ω).phiCur - ((proc a).run k ω).phiCur | (proc a).filt k] ω ≤
                -(D.inp.t ^ (1 + ePar)) ^ 2 * (if ((proc a).run k ω).status = .active ∧ ((proc a).run k ω).isExtra = false then (1 : ℝ) else 0) + errPhi a k ω)) →
          (TotalNumFail ⊆ ⋃ a : HeatBranchAddr M_init M_child J_max,
            ((if D.inp.t ^ aPar < D.inp.lam then
                {ω | D.inp.t ^ (-(4 / 1000 : ℝ)) ≤ ∑ k ∈ Finset.range N, (proc a).stepObs (fun st s => match (proc a).nextCoord st with | none => 0 | some c => if heatIsReversal (D.inp.b_ext c.1) s then 1 else 0) k ω}
              else ∅) ∪
             (if D.inp.t ^ aPar < D.inp.lam then
                {ω | D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) ≤ ∑ m ∈ Finset.range N_ext, (proc a).slotRevInd (fun st => decide (st.status = .active ∧ st.isExtra = true)) N (fun st s => match (proc a).nextCoord st with | none => false | some c => heatIsReversal (D.inp.b_ext c.1) s) m ω}
              else ∅) ∪
             {ω | ∃ k ≤ N, D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2) / 10 ≤ lpNorm2 ((proc a).centeredMartVec P (fun st s => if st.status = .active ∧ st.isExtra = false then match (proc a).nextCoord st with | none => 0 | some c => heatDiagIncVec st.hCur (st.stepCoeff c s) D.inp.t (extInQ D c) (st.retSet c) else 0) k ω)} ∪
             ((⋃ i : {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, D.inp.t ^ (sPar / 2) / 100 ≤ lpNorm2 ((proc a).centeredMartVec P (rawRow2 a i) k ω)}) ∪
              (⋃ i : {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, D.inp.t ^ (sPar / 2) / 100 ≤ lpNorm4 ((proc a).centeredMartVec P (rawRow4 a i) k ω)}) ∪
              (⋃ p : {w // w ∈ D.inp.Q} × {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, D.inp.t ^ (sPar / 2) / 100 ≤ ‖(proc a).centeredMartVec P (fun st s (_ : Unit) => rawPair a p.1 p.2 st s) k ω ()‖})) ∪
             {ω | ∃ k ≤ N, D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) / 10 ≤ hsNorm (fun i j => (proc a).centeredMartVec P (fun st s p => (if st.status = HeatStopStatus.active ∧ st.isExtra = false then match (proc a).nextCoord st with | none => 0 | some c => heatSubmatInc st.hCur (st.stepCoeff c s) (extInQ D c) (st.retSet c) else 0) p.1 p.2) k ω (i, j))} ∪
             (⋃ i : {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, (1 / 10 : ℝ) ≤ ‖(proc a).centeredMartVec P (fun st s (_ : Unit) => rawScore a i st s) k ω ()‖}) ∪
             {ω | (N_prim : ℝ) ≤ ∑ k ∈ Finset.range N, (if ((proc a).run k ω).status = HeatStopStatus.active ∧ ((proc a).run k ω).isExtra = false then (1 : ℝ) else 0)})) →
          prodMeasure P TotalNumFail ≤ ENNReal.ofReal (Real.exp (-D.inp.t ^ (-heatFailExp)))) ∧
        (∀ (T_ext : Finset (Torus3D L)) (y_pre vB_tor : Torus3D L → ℂ) (cellLo cellHi E₀ α : ℝ)
          (_hα : 0 < α) (_hT_sub : T_ext ⊆ D.extCoords) (_hT_card : (T_ext.card : ℝ) < D.inp.t ^ (-(1 + ehPar)))
          (_hT_loc : ∀ x ∈ T_ext, ∃ b ∈ D.inp.B, (torusL1Dist L x b : ℝ) ≤ D.inp.t ^ (-4 : ℝ))
          (_hR_damp : ∀ x ∈ D.inp.A0 \ (D.inp.B ∪ T_ext), D.c_D * D.inp.t ≤ -(y_pre x).im)
          (_hB_damp : ∀ x ∈ D.inp.B, D.c_D * D.inp.t ≤ -(y_pre x).im)
          (_hT_real : ∀ x ∈ D.inp.Q, x ∉ D.inp.A0 \ T_ext → (y_pre x).im = 0)
          (_hvB_supp : ∀ x, x ∉ D.inp.B → vB_tor x = 0)
          (ΔG₀ : Matrix (Torus3D L) (Torus3D L) ℂ)
          (_ : ∀ i ∈ D.inp.A0, ∀ j ∈ D.inp.A0, (1 + (torusL1Dist L i j : ℝ)) ^ betaPar * ‖ΔG₀ i j‖ ≤ C_rep * D.inp.t ^ (sPar / 2))
          (_ : ∀ i ∈ D.inp.A0, Real.sqrt (D.inp.t * ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 2) ≤ C_rep * D.inp.t ^ (sPar / 2))
          (_ : ∀ i ∈ D.inp.A0, Real.sqrt (Real.sqrt (D.inp.t ^ 2 * ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 4)) ≤ C_rep * D.inp.t ^ (sPar / 2) * D.inp.t ^ ((1 + deltaPar) / 4))
          (_ : D.inp.t * ∑ i ∈ D.inp.A0, ∑ j ∈ D.inp.A0, ‖ΔG₀ i j‖ ^ 2 ≤ C_rep * D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar)))
          (_ : ∃ a b₀ : Torus3D L → ℂ, (∀ i ∈ D.inp.A0, ΔG₀ i i = a i + b₀ i) ∧
            (∑ i ∈ D.inp.A0, ‖a i‖ ^ 2 ≤ C_rep * D.inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar)) ∧
            (∀ i ∈ D.inp.A0, ‖b₀ i‖ ≤ C_rep * D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)))
          (ΔG : ℝ → Matrix (Torus3D L) (Torus3D L) ℂ)
          (G_pre G_sharp : ℝ → Matrix {x // x ∈ D.inp.Q} {x // x ∈ D.inp.Q} ℂ) (C_G C_Gs : ℝ → ℝ)
          (_ : cutSchrodingerMat L D.inp.Q y_pre E₀ * G_pre E₀ = 1) (_ : G_pre E₀ * cutSchrodingerMat L D.inp.Q y_pre E₀ = 1)
          (hM0 : (regMat (cutBoxX D.inp.Q y_pre (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) (G_pre E₀)) (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q D.inp.B) (G_pre E₀)) 0 α).PosDef)
          (_ : ∀ i : {x // x ∈ qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))},
            rowScore (cutBoxX D.inp.Q y_pre (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) (G_pre E₀))
              (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q D.inp.B) (G_pre E₀)) 0 α hM0 i ≤ 2 * D.inp.t ^ (1 + ePar))
          (_ : ∀ E ∈ Set.Icc cellLo cellHi,
            (∀ i ∈ D.inp.A0, ∀ j ∈ D.inp.A0, ‖ΔG E i j - ΔG₀ i j‖ ≤ 2 * D.inp.t ^ (5500 : ℕ)) ∧
            0 ≤ C_G E ∧ 0 ≤ C_Gs E ∧ α * C_G E ≤ 1 ∧ α * C_Gs E ≤ 1 ∧
            Real.sqrt ((2 * |E - E₀| * Real.sqrt (C_G E) / Real.sqrt α) ^ 2 + (|E - E₀| * C_G E) ^ 2) ≤ (1 / 8 : ℝ) * D.inp.t ^ (1 + ePar) ∧
            cutSchrodingerMat L D.inp.Q y_pre E * G_pre E = 1 ∧ G_pre E * cutSchrodingerMat L D.inp.Q y_pre E = 1 ∧
            (cutSchrodingerMat L D.inp.Q y_pre E + Matrix.diagonal (fun i : {x // x ∈ D.inp.Q} => vB_tor i.1)) * G_sharp E = 1 ∧
            G_sharp E * (cutSchrodingerMat L D.inp.Q y_pre E + Matrix.diagonal (fun i : {x // x ∈ D.inp.Q} => vB_tor i.1)) = 1 ∧
            (G_sharp E)ᵀ = G_sharp E ∧ OpNormLe (G_pre E) (C_G E) ∧ OpNormLe (G_sharp E) (C_Gs E) ∧
            OpNormLe (scatteringMat (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (G_sharp E)) 1 ∧
            OpNormLe (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (G_sharp E)) (Real.sqrt (C_Gs E)) ∧
            (regMat (cutBoxX D.inp.Q y_pre (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) (G_pre E))
              (weightedGreenCol (cutBoxD D.inp.Q y_pre) (qFilter D.inp.Q D.inp.B) (G_pre E)) 0 α).PosDef),
          let DG : ℝ → Matrix (Torus3D L) (Torus3D L) ℂ := fun E i j => if hi : i ∈ D.inp.Q then if hj : j ∈ D.inp.Q then (G_sharp E - G_pre E) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
          ∀ E ∈ Set.Icc cellLo cellHi, StageState.HeatClearingSuccessBounds L D.inp T_ext (ΔG E) (DG E) C_out) := by
  obtain ⟨C_cells, t_tree, hCc_nn, htt_pos, htt_half, htree⟩ := heat_tree_schedule_and_address_count hCin; obtain ⟨t_loc, htl_pos, _, _⟩ := heat_exterior_contact_location B0 hcD hCD hCin hCmet
  let c_diag : ℝ := (1 / (4 * Real.exp 1)) * min (1 / (400 * (C_c2 * (2 * A_bound) ^ 4))) (1 / (20 * (C_pt * (2 * A_bound) ^ 2))); let c_rp : ℝ := (1 / (8 * Real.exp 1)) * min (min (1 / (40000 * C_v2)) (1 / (40000 * C_vp))) (1 / (200 * C_j))
  let c_hs : ℝ := (1 / (4 * Real.exp 1)) * min (1 / (400 * (C_c2 * C_w ^ 4))) (1 / (20 * (C_pt * C_w ^ 2))); let c_sc : ℝ := (1 / (4 * Real.exp 1)) * min (1 / (400 * C_sv)) (1 / (20 * C_sj)); let c_min : ℝ := min (1 / 200) (min c_diag (min c_rp (min c_hs c_sc)))
  have hA_pos : 0 < A_bound := lt_of_lt_of_le zero_lt_one hA; have hc_min_pos : 0 < c_min := by dsimp only [c_min, c_diag, c_rp, c_hs, c_sc]; positivity
  obtain ⟨t_prob, htp_pos, _, hprob⟩ := heat_clearing_failure_probability_bound hCc_nn (by norm_num : (1 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 60) hc_min_pos; let t_sm : ℝ := min ((1 / 4 : ℝ) ^ (5000 : ℕ)) (min (1 / 144 : ℝ) ((1 / 100 : ℝ) ^ (20000 : ℕ)))
  have htsm_pos : 0 < t_sm := lt_min (by positivity) (lt_min (by norm_num) (by positivity)); let C_out : ℝ := max (2 * C_rep + 8) (10000 / (min c_D 1) ^ 4); let t_star : ℝ := min t_tree (min t_loc (min t_prob t_sm))
  refine ⟨C_cells, C_out, t_star, hCc_nn, lt_of_lt_of_le (by positivity : (0 : ℝ) < 10000 / (min c_D 1) ^ 4) (le_max_right _ _), lt_min htt_pos (lt_min htl_pos (lt_min htp_pos htsm_pos)), (min_le_left _ _).trans htt_half, ?_⟩
  intro L _ D ht_le ht1 hpos hcDeq _ _ hAeq _ P J_max M_init M_child N N_ext N_prim; have ht0 := D.inp.ht_pos; have ht_tree : D.inp.t ≤ t_tree := ht_le.trans (min_le_left _ _)
  have ht_prob : D.inp.t ≤ t_prob := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); have ht_sm : D.inp.t ≤ t_sm := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨htau, hcard_nat⟩ := htree D.inp.t ht0 ht_tree
  have hcard_addr : ((Finset.univ : Finset (HeatBranchAddr M_init M_child J_max)).card : ℝ) ≤ Real.exp (C_cells * (1 + logClock D.inp.t) ^ 2) := by
    have heq : (Finset.univ : Finset (HeatBranchAddr M_init M_child J_max)).card = M_init * M_child ^ J_max := by simp [HeatBranchAddr, Fintype.card_prod, Fintype.card_fin]
    rw [heq]; exact hcard_nat
  refine ⟨htau, hcard_addr, ?_, ?_⟩
  · -- (2) Master Failure Probability Bound via `HeatDynamics.heat_clearing_failure_probability_bound`
    intro proc rawRow2 rawRow4 rawPair vRow2 vRow4 vPair rawScore vScore errPhi B_Φ TotalNumFail hbr hcover
    have hsm1 : 4 * D.inp.t ^ (2 / 10000 : ℝ) ≤ 1 := by
      have h1 : D.inp.t ≤ (1 / 4 : ℝ) ^ (5000 : ℕ) := ht_sm.trans (min_le_left _ _); have h2 : D.inp.t ^ (2 / 10000 : ℝ) ≤ ((1 / 4 : ℝ) ^ (5000 : ℕ)) ^ (2 / 10000 : ℝ) := Real.rpow_le_rpow ht0.le h1 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), show ((5000 : ℕ) : ℝ) * (2 / 10000 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      linarith only [h2]
    have hhalf12 : D.inp.t ^ (1 / 2 : ℝ) ≤ 1 / 12 := by
      have h1 : D.inp.t ≤ 1 / 144 := ht_sm.trans ((min_le_right _ _).trans (min_le_left _ _)); have h4 : (1 / 144 : ℝ) ^ (1 / 2 : ℝ) = 1 / 12 := by rw [← Real.sqrt_eq_rpow, show (1 / 144 : ℝ) = (1 / 12 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact (Real.rpow_le_rpow ht0.le h1 (by norm_num)).trans_eq h4
    have hsm2 : 12 * D.inp.t ^ (1 - 2 * aPar - 5 / 1000 : ℝ) ≤ 1 := by have h2 : D.inp.t ^ (1 - 2 * aPar - 5 / 1000 : ℝ) ≤ D.inp.t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold aPar; norm_num); linarith only [h2, hhalf12]
    have hdur_sm : D.inp.t ^ (ehPar - ePar - nuPar) ≤ 1 / 100 ∧ 8 * D.inp.t ^ (-(5 / 1000 : ℝ)) ≤ D.inp.t ^ (-(1 + ehPar)) := by
      constructor
      · have h1 : D.inp.t ≤ (1 / 100 : ℝ) ^ (20000 : ℕ) := ht_sm.trans ((min_le_right _ _).trans (min_le_right _ _)); have h2 : D.inp.t ^ (ehPar - ePar - nuPar) ≤ D.inp.t ^ (1 / 20000 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar ePar nuPar; norm_num)
        have h3 : D.inp.t ^ (1 / 20000 : ℝ) ≤ ((1 / 100 : ℝ) ^ (20000 : ℕ)) ^ (1 / 20000 : ℝ) := Real.rpow_le_rpow ht0.le h1 (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 100), show ((20000 : ℕ) : ℝ) * (1 / 20000 : ℝ) = 1 by norm_num, Real.rpow_one] at h3
        exact h2.trans h3
      · have h2 : D.inp.t ^ (1 + ehPar - 5 / 1000 : ℝ) ≤ D.inp.t ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar; norm_num)
        have h4 : 8 * D.inp.t ^ (1 + ehPar - 5 / 1000 : ℝ) ≤ 1 := by linarith only [h2, hhalf12]
        have hrel : D.inp.t ^ (-(5 / 1000 : ℝ)) = D.inp.t ^ (1 + ehPar - 5 / 1000 : ℝ) * D.inp.t ^ (-(1 + ehPar)) := by rw [← Real.rpow_add ht0]; congr 1; ring
        rw [hrel, ← mul_assoc]; simpa using mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ht0.le (-(1 + ehPar)))
    let FailRev : HeatBranchAddr M_init M_child J_max → Set ({x // x ∈ D.extCoords} → Bool) := fun a =>
      if D.inp.t ^ aPar < D.inp.lam then {ω | D.inp.t ^ (-(4 / 1000 : ℝ)) ≤ ∑ k ∈ Finset.range N, (proc a).stepObs (fun st s => match (proc a).nextCoord st with | none => 0 | some c => if heatIsReversal (D.inp.b_ext c.1) s then 1 else 0) k ω}
      else ∅
    let FailExtRev : HeatBranchAddr M_init M_child J_max → Set ({x // x ∈ D.extCoords} → Bool) := fun a =>
      if D.inp.t ^ aPar < D.inp.lam then
        {ω | D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) ≤ ∑ m ∈ Finset.range N_ext, (proc a).slotRevInd (fun st => decide (st.status = .active ∧ st.isExtra = true)) N (fun st s => match (proc a).nextCoord st with | none => false | some c => heatIsReversal (D.inp.b_ext c.1) s) m ω}
      else ∅
    let FailDiag : HeatBranchAddr M_init M_child J_max → Set ({x // x ∈ D.extCoords} → Bool) := fun a =>
      {ω | ∃ k ≤ N, D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2) / 10 ≤ lpNorm2 ((proc a).centeredMartVec P (fun st s => if st.status = .active ∧ st.isExtra = false then match (proc a).nextCoord st with | none => 0 | some c => heatDiagIncVec st.hCur (st.stepCoeff c s) D.inp.t (extInQ D c) (st.retSet c) else 0) k ω)}
    let FailRowPair : HeatBranchAddr M_init M_child J_max → Set ({x // x ∈ D.extCoords} → Bool) := fun a =>
      (⋃ i : {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, D.inp.t ^ (sPar / 2) / 100 ≤ lpNorm2 ((proc a).centeredMartVec P (rawRow2 a i) k ω)}) ∪
      (⋃ i : {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, D.inp.t ^ (sPar / 2) / 100 ≤ lpNorm4 ((proc a).centeredMartVec P (rawRow4 a i) k ω)}) ∪
      (⋃ p : {w // w ∈ D.inp.Q} × {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, D.inp.t ^ (sPar / 2) / 100 ≤ ‖(proc a).centeredMartVec P (fun st s (_ : Unit) => rawPair a p.1 p.2 st s) k ω ()‖})
    let FailHS : HeatBranchAddr M_init M_child J_max → Set ({x // x ∈ D.extCoords} → Bool) := fun a =>
      {ω | ∃ k ≤ N, D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) / 10 ≤ hsNorm (fun i j => (proc a).centeredMartVec P (fun st s p => (if st.status = HeatStopStatus.active ∧ st.isExtra = false then match (proc a).nextCoord st with | none => 0 | some c => heatSubmatInc st.hCur (st.stepCoeff c s) (extInQ D c) (st.retSet c) else 0) p.1 p.2) k ω (i, j))}
    let FailScore : HeatBranchAddr M_init M_child J_max → Set ({x // x ∈ D.extCoords} → Bool) := fun a => ⋃ i : {w // w ∈ D.inp.Q}, {ω | ∃ k ≤ N, (1 / 10 : ℝ) ≤ ‖(proc a).centeredMartVec P (fun st s (_ : Unit) => rawScore a i st s) k ω ()‖}
    let FailDur : HeatBranchAddr M_init M_child J_max → Set ({x // x ∈ D.extCoords} → Bool) := fun a => {ω | (N_prim : ℝ) ≤ ∑ k ∈ Finset.range N, (if ((proc a).run k ω).status = HeatStopStatus.active ∧ ((proc a).run k ω).isExtra = false then (1 : ℝ) else 0)}
    refine hprob (prodMeasure P) Finset.univ FailRev FailExtRev FailDiag FailRowPair FailHS FailScore FailDur TotalNumFail D.inp.t ht0 ht_prob hcard_addr (by simpa only [Finset.mem_univ, Set.iUnion_true] using hcover) (fun a _ => ?_)
    obtain ⟨hrev, hcpt, hc2, hrow4, hward, hv2n, hv4n, hvpn, hv2s, hv4s, hvps, hj2, hj4, hjp, hvr2, hvr4, hvrp, hvsn, hvss, hjs, hvrs, hΦlo, hΦhi, hΦact, hem, henn, hesum, hΦdr⟩ := hbr a; have hcmin_half : c_min ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
    have hcmin_200 : c_min ≤ 1 / 200 := min_le_left _ _; have hcmin_diag : c_min ≤ c_diag := (min_le_right _ _).trans (min_le_left _ _); have hcmin_rp : c_min ≤ c_rp := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hcmin_hs : c_min ≤ c_hs := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); have hcmin_sc : c_min ≤ c_sc := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [FailRev]; by_cases hlate : D.inp.t ^ aPar < D.inp.lam
      · rw [ite_eq_left hlate]; exact (channel1_total_reversals_tail D ht1 hpos hsm1 hlate (proc a) hrev).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hcmin_half, Real.rpow_nonneg ht0.le (-(4 / 1000 : ℝ))])))
      · rw [ite_eq_right hlate, measure_empty]; exact zero_le
    · dsimp only [FailExtRev]; by_cases hlate : D.inp.t ^ aPar < D.inp.lam
      · rw [ite_eq_left hlate]; exact (channel2_extra_reversals_tail D ht1 hpos hsm2 hlate (proc a) hrev).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hcmin_half, Real.rpow_nonneg ht0.le (-(1 / (10 : ℝ) ^ 9))])))
      · rw [ite_eq_right hlate, measure_empty]; exact zero_le
    · refine (channel3_joint_diag_tail D ht1 hpos (proc a) hCpt hCc2 hcpt hc2 hrow4).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two))
      rw [hAeq]; nlinarith only [hcmin_diag, Real.rpow_nonneg ht0.le (-(6 / 10000 : ℝ))]
    · refine (channel4_row_pair_union_tail D ht1 hpos (proc a) hCj hCv2 hCvp (rawRow2 a) (rawRow4 a) (rawPair a)
        (vRow2 a) (vRow4 a) (vPair a) hv2n hv4n hvpn hv2s hv4s hvps hj2 hj4 hjp hvr2 hvr4 hvrp).2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)))
      nlinarith only [hcmin_rp, Real.rpow_nonneg ht0.le (-heatPinelisUnionExp)]
    · refine (channel5_hs_submat_tail D ht1 hpos (proc a) hCpt hCc2 hCw hcpt hc2 hward).2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two))
      nlinarith only [hcmin_hs, Real.rpow_nonneg ht0.le (-(14 / 10000 : ℝ))]
    · refine (channel6_score_cap_tail D ht1 hpos (proc a) hCsj hCsv (rawScore a) (vScore a) hvsn hvss hjs hvrs).2.trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hpre : 2 * D.inp.t ^ (-30 : ℝ) ≤ 6 * D.inp.t ^ (-60 : ℝ) := by have h30 : D.inp.t ^ (-30 : ℝ) ≤ D.inp.t ^ (-60 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num); linarith only [h30, Real.rpow_nonneg ht0.le (-60 : ℝ)]
      exact mul_le_mul hpre (Real.exp_le_exp.mpr (by nlinarith only [hcmin_sc, Real.rpow_nonneg ht0.le (-heatPinelisUnionExp)])) (Real.exp_pos _).le (by positivity)
    · exact (channel7_lyapunov_duration_tail D ht1 hpos hdur_sm (proc a) (errPhi a) hΦlo hΦhi hΦact hem henn hesum hΦdr).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hcmin_200, Real.rpow_nonneg ht0.le (-(ehPar - ePar - nuPar))])))
  · -- (3) Completed Cell All-Energy `StageState.HeatClearingSuccessBounds`
    intro T_ext y_pre vB_tor cellLo cellHi E₀ α hα hT_sub hT_card hT_loc hR_damp hB_damp hT_real hvB_supp ΔG₀ hsp hl2 hl4 hhs hdg ΔG G_pre G_sharp C_G C_Gs hAG0 hGA0 hM0 hsc0 hcell
    simpa only [C_out, ← hcDeq] using
      completed_cell_satisfies_HeatClearingSuccessBounds D ht1 T_ext y_pre vB_tor cellLo cellHi E₀ hCrep hα
        hT_sub hT_card hT_loc hR_damp hB_damp hT_real hvB_supp ΔG₀ hsp hl2 hl4 hhs hdg ΔG G_pre G_sharp C_G C_Gs
        hAG0 hGA0 hM0 hsc0 hcell
end MasterHeatClearingTheorem
end
end Anderson3D.AdaptiveHeat
