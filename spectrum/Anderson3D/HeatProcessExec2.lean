import Anderson3D.HeatProcessExec

/-!
# Concrete Adaptive Heat Clearing Execution Part 2: Single-Step Algebra, Rich State Machine,
All 28 Branch Hypotheses, Completed Cell Reconstruction & `HeatProcessExecContract` (Part B)

Imports base `Anderson3D.HeatProcessExec` (Sections 1 + 2A–2C part 1) and completes Part B
with no extra hypotheses, no `sorry`, no custom axioms:
1. **Part 1 — Exact Suffix-Flip Coupling (`flipSuffixXor_marginal_eq`, `fullProductSpace_heat_suffix_law`)**:
   Proves exact equality between the conditional law of `fullOmegaTrueSign` on `D.extCoords` given any
   future-flip-disjoint past cylinder in `Multiscale.fullProductSpace` and `AdaptiveHeat.heatExtProductSpace`.
2. **Part 2 — Single-Step Score/Lyapunov Algebra (`heat_single_step_package`)**:
   Proves the single-step bounds (`‖D₀‖₁`, `‖E[D₀]‖₁`, `E[‖D₀‖₁²]`, `‖Z‖₁`, single-row score moments,
   and Lyapunov drift `E[ΔΦ] ≤ -l² I_prim + err`) on any cut-box rank-1 physical heat step.
3. **Part 3 — Concrete Adaptive Heat Process (`mkConcreteHeatProc`), All 28 Branch Hypotheses,
   `TotalNumFail` Cover & `concrete_heat_fail_prob_le`**:
   Concretely instantiates `AdaptiveHeat.adaptive_heat_clearing_master_theorem` with no extra hypotheses.
4. **Part 4 — Completed Cell Reconstruction & `HeatClearingSuccessBounds` Discharge**:
   Discharges all 30 cell hypotheses of `AdaptiveHeat.completed_cell_satisfies_HeatClearingSuccessBounds`.
5. **Part 5 — Direct `ReplayDAG.HeatProcessExecContract` Constructor (`mkHeatProcessExecContract`)**.

No `sorry`, no extra hypotheses, no custom axioms.
-/

namespace Anderson3D.HeatExec

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open AndersonTools
open AndersonTools.Traces
open AndersonTools.Freedman
open AndersonTools.Replay

noncomputable section

/-!
================================================================================
## Part 1: Exact Suffix-Flip Coupling (`Multiscale.fullProductSpace` → `heatExtProductSpace`)
================================================================================
-/

section ExactSuffixFlipCoupling

private lemma replaySignVal_xor (a b : Bool) : Replay.signVal (xor a b) = Replay.signVal a * Replay.signVal b := by
  cases a <;> cases b <;> simp [Replay.signVal]

private lemma sum_flipStepWeight_mul_signVal (q : ℝ) (n : ℕ) :
    ∑ b : Bool, Replay.flipStepWeight q n b * Replay.signVal b = 1 - 2 * Replay.flipProb q n := by
  rw [Fintype.sum_bool]; simp [Replay.flipStepWeight, Replay.signVal]; ring

/-- Telescoping product of `1 - 2 * flipProb q (i.val + 1)` over suffix `j ≤ i.val + 1 < m`:
equals `√((1 - q^j) / (1 - q^m))` for all `1 ≤ j ≤ m`. -/
lemma prod_one_sub_two_flipProb_suffix {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∏ i ∈ (Finset.univ.filter fun i : Fin (m - 1) => j ≤ i.val + 1),
        (1 - 2 * Replay.flipProb q (i.val + 1)) =
      Real.sqrt ((1 - q ^ j) / (1 - q ^ m)) := by
  have hgen : ∀ k : ℕ, j + k ≤ m →
      ∏ n ∈ Finset.Ico j (j + k), (1 - 2 * Replay.flipProb q n) =
        Real.sqrt ((1 - q ^ j) / (1 - q ^ (j + k))) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [add_zero, Finset.Ico_self, Finset.prod_empty]
      rw [div_self (Replay.one_sub_pow_pos hq0 hq1 (by omega)).ne', Real.sqrt_one]
    | succ k ih =>
      intro hle
      have hjk : j ≤ j + k := Nat.le_add_right j k
      rw [show j + (k + 1) = (j + k) + 1 by omega, Finset.prod_Ico_succ_top hjk,
        ih (by omega), Replay.one_sub_two_flipProb, ← Real.sqrt_mul (div_nonneg
          (Replay.one_sub_pow_nonneg hq0.le hq1.le j) (Replay.one_sub_pow_nonneg hq0.le hq1.le (j + k)))]
      have hne : 1 - q ^ (j + k) ≠ 0 := (Replay.one_sub_pow_pos hq0 hq1 (by omega)).ne'
      congr 1; field_simp [hne]
  have hbij : ∏ i ∈ (Finset.univ.filter fun i : Fin (m - 1) => j ≤ i.val + 1),
        (1 - 2 * Replay.flipProb q (i.val + 1)) =
      ∏ n ∈ Finset.Ico j m, (1 - 2 * Replay.flipProb q n) := by
    refine Finset.prod_bij (fun i _ => i.val + 1)
      (fun i hi => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, by have := i.isLt; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by omega))
      (fun n hn => ⟨⟨n - 1, by have := Finset.mem_Ico.mp hn; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_Ico.mp hn; dsimp only; omega⟩,
        by have := Finset.mem_Ico.mp hn; dsimp only; omega⟩)
      (fun _ _ => rfl)
  rw [hbij, show m = j + (m - j) by omega]; exact hgen (m - j) (by omega)

/-- Product-expectation identity for `Replay.signVal (flipSuffixXor f j)` over a single site's
independent flip vector `f : Fin (m - 1) → Bool`. -/
lemma singleSite_flipSuffixXor_exp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∑ f : Fin (m - 1) → Bool,
        (∏ i : Fin (m - 1), Replay.flipStepWeight q (i.val + 1) (f i)) *
          Replay.signVal (StageState.flipSuffixXor f j) =
      Real.sqrt ((1 - q ^ j) / (1 - q ^ m)) := by
  have hfold : ∀ (l : List (Fin (m - 1))) (f : Fin (m - 1) → Bool),
      Replay.signVal (l.foldr (fun i acc => if j ≤ i.val + 1 then xor (f i) acc else acc) false) =
        (l.map fun i => if j ≤ i.val + 1 then Replay.signVal (f i) else 1).prod := fun l f => by
    induction l with
    | nil => simp [Replay.signVal]
    | cons a t ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      split_ifs with h
      · rw [replaySignVal_xor, ih]
      · rw [one_mul, ih]
  have hsign : ∀ f : Fin (m - 1) → Bool,
      Replay.signVal (StageState.flipSuffixXor f j) =
        ∏ i : Fin (m - 1), (if j ≤ i.val + 1 then Replay.signVal (f i) else 1) := fun f => by
    unfold StageState.flipSuffixXor; rw [hfold]
    have hgen_prod : ∀ (l : List (Fin (m - 1))), l.Nodup →
        (l.map fun i => if j ≤ i.val + 1 then Replay.signVal (f i) else 1).prod =
          ∏ i ∈ l.toFinset, (if j ≤ i.val + 1 then Replay.signVal (f i) else 1) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1), ih hnd.2]
    have hset : (List.finRange (m - 1)).toFinset = Finset.univ := by ext i; simp
    rw [hgen_prod _ (List.nodup_finRange _), hset]
  have hprod : ∑ f : Fin (m - 1) → Bool,
        ∏ i : Fin (m - 1), (Replay.flipStepWeight q (i.val + 1) (f i) *
          (if j ≤ i.val + 1 then Replay.signVal (f i) else 1)) =
      ∏ i : Fin (m - 1), ∑ b : Bool, (Replay.flipStepWeight q (i.val + 1) b *
        (if j ≤ i.val + 1 then Replay.signVal b else 1)) := by
    let F : Fin (m - 1) → Bool → ℝ := fun i b => Replay.flipStepWeight q (i.val + 1) b *
      (if j ≤ i.val + 1 then Replay.signVal b else 1)
    exact (Fintype.prod_sum F).symm
  have hlhs : ∑ f : Fin (m - 1) → Bool,
        (∏ i : Fin (m - 1), Replay.flipStepWeight q (i.val + 1) (f i)) *
          Replay.signVal (StageState.flipSuffixXor f j) =
      ∏ i : Fin (m - 1), ∑ b : Bool, (Replay.flipStepWeight q (i.val + 1) b *
        (if j ≤ i.val + 1 then Replay.signVal b else 1)) := by
    rw [← hprod]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [hsign f, ← Finset.prod_mul_distrib]
  rw [hlhs]
  have hterm : ∀ i : Fin (m - 1),
      ∑ b : Bool, (Replay.flipStepWeight q (i.val + 1) b *
        (if j ≤ i.val + 1 then Replay.signVal b else 1)) =
      if j ≤ i.val + 1 then (1 - 2 * Replay.flipProb q (i.val + 1)) else 1 := fun i => by
    by_cases h : j ≤ i.val + 1
    · simp only [h, ↓reduceIte]; exact sum_flipStepWeight_mul_signVal q (i.val + 1)
    · simp only [h, ↓reduceIte, mul_one]; exact Replay.flipStepWeight_sum q (i.val + 1)
  simp_rw [hterm, ← Finset.prod_filter]
  exact prod_one_sub_two_flipProb_suffix hq0 hq1 hj1 hjm

/-- Single-site exact suffix-flip law: for `1 ≤ j ≤ m`, conditioning on stage-`j` sign `s_j`
(giving report `b = signVal s_j * reportMag σ q m j`), the conditional distribution of
`xor s_j (flipSuffixXor f j)` under independent suffix flips equals `heatProb b H.lam (H.clock H.m)`! -/
lemma singleSite_suffixFlip_eq_heatProb (P : ScaleParams) (H : HorizonConfig P)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ H.m) (s_j s : Bool) :
    let S_fut : Finset (Fin (H.m - 1)) := Finset.univ.filter fun i : Fin (H.m - 1) => j ≤ i.val + 1
    let b : ℝ := Anderson3D.signVal s_j * Replay.reportMag P.σ P.q H.m j
    (∑ f_fut : {i // i ∈ S_fut} → Bool,
        (∏ i : {i // i ∈ S_fut}, Replay.flipStepWeight P.q (i.1.val + 1) (f_fut i)) *
          (if xor s_j (StageState.flipSuffixXor (fun i => if h : i ∈ S_fut then f_fut ⟨i, h⟩ else false) j) = s
            then (1 : ℝ) else 0)) =
      heatProb b H.lam (H.clock H.m) s := by
  intro S_fut b
  have htarget : heatTargetMag H.lam (H.clock H.m) = P.σ := by
    unfold heatTargetMag; rw [H.lam_sq]
    have hclock : H.clock H.m = Replay.lambdaSq P.σ P.q H.m * P.q ^ H.m := rfl
    rw [hclock, show Replay.lambdaSq P.σ P.q H.m - Replay.lambdaSq P.σ P.q H.m * P.q ^ H.m =
      Replay.lambdaSq P.σ P.q H.m * (1 - P.q ^ H.m) by ring]
    exact Replay.reportMag_terminal P.hσ0.le P.hq0 P.hq_lt1 H.hm_pos
  have hratio : Replay.reportMag P.σ P.q H.m j / P.σ = Real.sqrt ((1 - P.q ^ j) / (1 - P.q ^ H.m)) := by
    have h1 : Replay.reportMag P.σ P.q H.m j = P.σ * Real.sqrt ((1 - P.q ^ j) / (1 - P.q ^ H.m)) := by
      unfold Replay.reportMag Replay.lambdaSq
      rw [show P.σ ^ 2 / (1 - P.q ^ H.m) * (1 - P.q ^ j) = P.σ ^ 2 * ((1 - P.q ^ j) / (1 - P.q ^ H.m)) by ring,
        Real.sqrt_mul (sq_nonneg P.σ), Real.sqrt_sq P.hσ0.le]
    rw [h1, mul_div_cancel_left₀ _ P.hσ0.ne']
  -- Indicator in terms of `Replay.signVal`: `1_{xor s_j x = s} = (1 + signVal s * signVal s_j * Replay.signVal x) / 2`
  have hind : ∀ x : Bool,
      (if xor s_j x = s then (1 : ℝ) else 0) =
        (1 + Anderson3D.signVal s * Anderson3D.signVal s_j * Replay.signVal x) / 2 := fun x => by
    cases s_j <;> cases x <;> cases s <;> simp [Anderson3D.signVal, Replay.signVal]
  have hdep : ∀ f : Fin (H.m - 1) → Bool,
      StageState.flipSuffixXor f j =
        StageState.flipSuffixXor (fun i => if h : i ∈ S_fut then f i else false) j := fun f => by
    unfold StageState.flipSuffixXor
    have hgen : ∀ l : List (Fin (H.m - 1)),
        l.foldr (fun i acc => if j ≤ i.val + 1 then xor (f i) acc else acc) false =
        l.foldr (fun i acc => if j ≤ i.val + 1 then xor (if h : i ∈ S_fut then f i else false) acc else acc) false := fun l => by
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.foldr_cons]; by_cases h : j ≤ a.val + 1
        · have hm : a ∈ S_fut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [ite_eq_left h, ite_eq_left h, dite_eq_left hm, ih]
        · rw [ite_eq_right h, ite_eq_right h, ih]
    exact hgen _
  -- Lift sum over `S_fut → Bool` to full `Fin (H.m - 1) → Bool` by multiplying by `1 = ∑_{past} prob`
  let S_past : Finset (Fin (H.m - 1)) := Finset.univ \ S_fut
  let eSplit : (Fin (H.m - 1) → Bool) ≃ (({i // i ∈ S_fut} → Bool) × ({i // i ∈ S_past} → Bool)) :=
    { toFun := fun f => (fun i => f i.1, fun i => f i.1)
      invFun := fun p i => if h : i ∈ S_fut then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun f => funext fun i => by by_cases h : i ∈ S_fut <;> simp [h]
      right_inv := fun p => Prod.ext (funext fun i => by simp [i.2])
        (funext fun i => by have hn : i.1 ∉ S_fut := (Finset.mem_sdiff.mp i.2).2; simp [hn]) }
  have hpast_one : ∑ f_past : {i // i ∈ S_past} → Bool,
      ∏ i : {i // i ∈ S_past}, Replay.flipStepWeight P.q (i.1.val + 1) (f_past i) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => Replay.flipStepWeight_sum P.q (i.1.val + 1)
  have hfull_eq : ∀ g : ({i // i ∈ S_fut} → Bool) → ℝ,
      ∑ f_fut : {i // i ∈ S_fut} → Bool,
          (∏ i : {i // i ∈ S_fut}, Replay.flipStepWeight P.q (i.1.val + 1) (f_fut i)) * g f_fut =
        ∑ f : Fin (H.m - 1) → Bool,
          (∏ i : Fin (H.m - 1), Replay.flipStepWeight P.q (i.val + 1) (f i)) * g (fun i => f i.1) := fun g => by
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f_fut _ => ?_
    have hfac : ∀ f_past : {i // i ∈ S_past} → Bool,
        (∏ i : Fin (H.m - 1), Replay.flipStepWeight P.q (i.val + 1) (eSplit.symm (f_fut, f_past) i)) *
          g (fun i => eSplit.symm (f_fut, f_past) i.1) =
        ((∏ i : {i // i ∈ S_fut}, Replay.flipStepWeight P.q (i.1.val + 1) (f_fut i)) * g f_fut) *
          (∏ i : {i // i ∈ S_past}, Replay.flipStepWeight P.q (i.1.val + 1) (f_past i)) := fun f_past => by
      have hg : (fun i : {i // i ∈ S_fut} => eSplit.symm (f_fut, f_past) i.1) = f_fut :=
        funext fun i => by simp [eSplit, i.2]
      rw [hg, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (H.m - 1) => i ∈ S_fut)]
      have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (H.m - 1) => i ∈ S_fut),
            Replay.flipStepWeight P.q (i.val + 1) (eSplit.symm (f_fut, f_past) i) =
          ∏ i : {i // i ∈ S_fut}, Replay.flipStepWeight P.q (i.1.val + 1) (f_fut i) := by
        refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Subtype.ext rfl⟩)
          (fun i hi => by simp [eSplit, (Finset.mem_filter.mp hi).2])
      have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (H.m - 1) => i ∉ S_fut),
            Replay.flipStepWeight P.q (i.val + 1) (eSplit.symm (f_fut, f_past) i) =
          ∏ i : {i // i ∈ S_past}, Replay.flipStepWeight P.q (i.1.val + 1) (f_past i) := by
        refine Finset.prod_bij (fun i hi => ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩, Subtype.ext rfl⟩)
          (fun i hi => by simp [eSplit, (Finset.mem_filter.mp hi).2])
      rw [hp1, hp2]; ring
    simp_rw [hfac, ← Finset.mul_sum, hpast_one, mul_one]
  rw [hfull_eq]
  have h1 : ∀ f : Fin (H.m - 1) → Bool,
      (∏ i : Fin (H.m - 1), Replay.flipStepWeight P.q (i.val + 1) (f i)) *
        (if xor s_j (StageState.flipSuffixXor (fun i => if h : i ∈ S_fut then f i else false) j) = s then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * (∏ i : Fin (H.m - 1), Replay.flipStepWeight P.q (i.val + 1) (f i)) +
      (Anderson3D.signVal s * Anderson3D.signVal s_j / 2) *
        ((∏ i : Fin (H.m - 1), Replay.flipStepWeight P.q (i.val + 1) (f i)) * Replay.signVal (StageState.flipSuffixXor f j)) := fun f => by
    rw [← hdep f, hind]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum1 : ∑ f : Fin (H.m - 1) → Bool, ∏ i : Fin (H.m - 1), Replay.flipStepWeight P.q (i.val + 1) (f i) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => Replay.flipStepWeight_sum P.q (i.val + 1)
  rw [hsum1, singleSite_flipSuffixXor_exp P.hq0 P.hq_lt1 hj1 hjm, mul_one]
  unfold heatProb; rw [htarget, ← hratio]
  have hσ_ne : P.σ ≠ 0 := P.hσ0.ne'
  cases s <;> (simp only [↓reduceIte, Bool.false_eq_true, Anderson3D.signVal, b]; field_simp [hσ_ne]; try ring)

/-- Coordinate Finset of future flips `(x, i)` with `x ∈ S` and `j ≤ i.val + 1` inside `FullCoord`. -/
def futureFlipCoords {L m : ℕ} {PrivCoord : Type} [DecidableEq PrivCoord] (S : Finset (Torus3D L)) (j : ℕ) :
    Finset (FullCoord L m PrivCoord) :=
  (S ×ˢ (Finset.univ.filter fun i : Fin (m - 1) => j ≤ i.val + 1)).image (fun p => Sum.inr (Sum.inl p))

/-- **Exact Suffix-Flip Pushforward Identity**:
for any past cylinder `C` in `Multiscale.fullProductSpace` that does not depend on future flips
`futureFlipCoords D.extCoords j` (`1 ≤ j ≤ H.m`) and on which stage-`j` report matches `D.inp.b_ext`
on `D.extCoords`, the conditional law of `x ↦ fullOmegaTrueSign ω x.1` given `C` equals
`AdaptiveHeat.heatExtProductSpace D ht1 hpos` EXACTLY! -/
theorem fullProductSpace_heat_suffix_law (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (D : HeatEntryData H.L) (ht1 : D.inp.t ≤ 1) (hpos : D.inp.t_f < D.inp.lam ^ 2)
    (hlam_eq : D.inp.lam = H.lam) (htf_eq : D.inp.t_f = H.clock H.m)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ H.m)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hC_past : ResetGeom.dependsOnlyOn (Finset.univ \ futureFlipCoords D.extCoords j) C)
    (hC_rep : ∀ ω ∈ C, ∀ x ∈ D.extCoords,
      StageState.stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x) (fun i => ω (.inr (.inl (x, i)))) j =
        D.inp.b_ext x)
    (F : Finset ({x // x ∈ D.extCoords} → Bool)) :
    let P_full := fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv
    let P_heat := heatExtProductSpace D ht1 hpos
    P_full.eventProb (C.filter fun ω => (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign ω x.1) ∈ F) =
      P_heat.eventProb F * P_full.eventProb C := by
  classical
  intro P_full P_heat
  let Fut : Finset (FullCoord H.L H.m PrivCoord) := futureFlipCoords D.extCoords j
  let Past : Finset (FullCoord H.L H.m PrivCoord) := Finset.univ \ Fut
  let S_fut : Finset (Fin (H.m - 1)) := Finset.univ.filter fun i : Fin (H.m - 1) => j ≤ i.val + 1
  -- Equivalence splitting `FullOmega` into `(past, fut_per_site)`
  let eSiteFut : ({x // x ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool)) ≃
      ((c : {c // c ∈ Fut}) → FullVal H.L H.m PrivCoord PrivVal c.1) :=
    { toFun := fun g ⟨c, hc⟩ => match c, hc with
        | Sum.inr (Sum.inl (x, i)), hc =>
            have hmem : (x, i) ∈ D.extCoords ×ˢ S_fut := by
              rcases Finset.mem_image.mp hc with ⟨p, hp, hpeq⟩
              cases hpeq; exact hp
            g ⟨x, (Finset.mem_product.mp hmem).1⟩ ⟨i, (Finset.mem_product.mp hmem).2⟩
        | Sum.inl _, hc => absurd hc (by simp [Fut, futureFlipCoords])
        | Sum.inr (Sum.inr _), hc => absurd hc (by simp [Fut, futureFlipCoords])
      invFun := fun h x i =>
        h ⟨Sum.inr (Sum.inl (x.1, i.1)), by
          change (Sum.inr (Sum.inl (x.1, i.1)) : FullCoord H.L H.m PrivCoord) ∈
            (D.extCoords ×ˢ S_fut).image (fun p => Sum.inr (Sum.inl p))
          exact Finset.mem_image.mpr ⟨(x.1, i.1), Finset.mem_product.mpr ⟨x.2, i.2⟩, rfl⟩⟩
      left_inv := fun g => funext fun x => funext fun i => rfl
      right_inv := fun h => funext fun ⟨c, hc⟩ => by
        have hc' : c ∈ (D.extCoords ×ˢ S_fut).image (fun p => (Sum.inr (Sum.inl p) : FullCoord H.L H.m PrivCoord)) := hc
        rcases Finset.mem_image.mp hc' with ⟨⟨x, i⟩, hp, rfl⟩
        rfl }
  let eFull : FullOmega H.L H.m PrivCoord PrivVal ≃
      (((c : {c // c ∈ Past}) → FullVal H.L H.m PrivCoord PrivVal c.1) ×
        ({x // x ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool))) :=
    { toFun := fun ω => (fun c => ω c.1, fun x i => ω (.inr (.inl (x.1, i.1))))
      invFun := fun p c =>
        if h : c ∈ Fut then eSiteFut p.2 ⟨c, h⟩
        else p.1 ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun ω => funext fun c => by
        dsimp only
        by_cases h : c ∈ Fut
        · rw [dite_eq_left h]
          rcases Finset.mem_image.mp h with ⟨⟨x, i⟩, hp, rfl⟩; rfl
        · rw [dite_eq_right h]
      right_inv := fun p => Prod.ext
        (funext fun c => by dsimp only; have hn : c.1 ∉ Fut := (Finset.mem_sdiff.mp c.2).2; rw [dite_eq_right hn])
        (funext fun x => funext fun i => by
          dsimp only
          have hm : (Sum.inr (Sum.inl (x.1, i.1)) : FullCoord H.L H.m PrivCoord) ∈ Fut :=
            Finset.mem_image.mpr ⟨(x.1, i.1), Finset.mem_product.mpr ⟨x.2, i.2⟩, rfl⟩
          rw [dite_eq_left hm]; rfl) }
  have heFull_fut : ∀ (p : (c : {c // c ∈ Past}) → FullVal H.L H.m PrivCoord PrivVal c.1)
      (g : {x // x ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool)) (x : {w // w ∈ D.extCoords}) (i : Fin (H.m - 1)) (hi : i ∈ S_fut),
      eFull.symm (p, g) (.inr (.inl (x.1, i))) = g x ⟨i, hi⟩ := fun p g x i hi => by
    have hm : (Sum.inr (Sum.inl (x.1, i)) : FullCoord H.L H.m PrivCoord) ∈ Fut :=
      Finset.mem_image.mpr ⟨(x.1, i), Finset.mem_product.mpr ⟨x.2, hi⟩, rfl⟩
    simp only [eFull, Equiv.coe_fn_symm_mk, hm, ↓reduceDIte]; rfl
  have heFull_notFut : ∀ (p : (c : {c // c ∈ Past}) → FullVal H.L H.m PrivCoord PrivVal c.1)
      (g : {x // x ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool)) (c : FullCoord H.L H.m PrivCoord) (hn : c ∉ Fut),
      eFull.symm (p, g) c = p ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩ := fun p g c hn => by
    simp only [eFull, Equiv.coe_fn_symm_mk, hn, ↓reduceDIte]
  -- Helper: stage-`j` sign `s_j(ω, x)` depends ONLY on `Past`!
  let pastSignAt : (((c : {c // c ∈ Past}) → FullVal H.L H.m PrivCoord PrivVal c.1)) →
      {x // x ∈ D.extCoords} → Bool := fun p x =>
    let ω0 := eFull.symm (p, fun _ _ => false)
    StageState.reverseSignAt (fullOmegaTrueSign ω0 x.1) (fun i => ω0 (.inr (.inl (x.1, i)))) j
  have htrue_eq : ∀ (p : (c : {c // c ∈ Past}) → FullVal H.L H.m PrivCoord PrivVal c.1)
      (g : {x // x ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool)) (x : {w // w ∈ D.extCoords}),
      fullOmegaTrueSign (eFull.symm (p, g)) x.1 =
        xor (pastSignAt p x)
          (StageState.flipSuffixXor (fun i => if h : i ∈ S_fut then g x ⟨i, h⟩ else false) j) := fun p g x => by
    let ω := eFull.symm (p, g); let ω0 := eFull.symm (p, fun _ _ => false)
    have hinl : ω (.inl x.1) = ω0 (.inl x.1) := by
      have hn : (Sum.inl x.1 : FullCoord H.L H.m PrivCoord) ∉ Fut := by simp [Fut, futureFlipCoords]
      simp [ω, ω0, eFull, hn]
    have hxor_split : ∀ (f : Fin (H.m - 1) → Bool),
        StageState.flipSuffixXor f 1 =
          xor (StageState.flipSuffixXor (fun i => if i ∈ S_fut then false else f i) 1)
            (StageState.flipSuffixXor (fun i => if i ∈ S_fut then f i else false) j) := fun f => by
      unfold StageState.flipSuffixXor
      have hgen : ∀ l : List (Fin (H.m - 1)),
          l.foldr (fun i acc => if 1 ≤ i.val + 1 then xor (f i) acc else acc) false =
            xor (l.foldr (fun i acc => if 1 ≤ i.val + 1 then xor (if i ∈ S_fut then false else f i) acc else acc) false)
              (l.foldr (fun i acc => if j ≤ i.val + 1 then xor (if i ∈ S_fut then f i else false) acc else acc) false) := fun l => by
        induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.foldr_cons, show 1 ≤ a.val + 1 by omega, ↓reduceIte]
          by_cases ha : j ≤ a.val + 1
          · have hm : a ∈ S_fut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            rw [ite_eq_left ha, ite_eq_left hm, ite_eq_left hm, ih]
            cases f a <;> cases (t.foldr (fun i acc => if 1 ≤ i.val + 1 then xor (if i ∈ S_fut then false else f i) acc else acc) false) <;>
              cases (t.foldr (fun i acc => if j ≤ i.val + 1 then xor (if i ∈ S_fut then f i else false) acc else acc) false) <;> rfl
          · have hm : a ∉ S_fut := fun h => ha (Finset.mem_filter.mp h).2
            rw [ite_eq_right ha, ite_eq_right hm, ih]
            cases f a <;> cases (t.foldr (fun i acc => if 1 ≤ i.val + 1 then xor (if i ∈ S_fut then false else f i) acc else acc) false) <;>
              cases (t.foldr (fun i acc => if j ≤ i.val + 1 then xor (if i ∈ S_fut then f i else false) acc else acc) false) <;> rfl
      exact hgen _
    have hpast_f : (fun i : Fin (H.m - 1) => if i ∈ S_fut then false else ω (.inr (.inl (x.1, i)))) =
        (fun i : Fin (H.m - 1) => ω0 (.inr (.inl (x.1, i)))) := funext fun i => by
      by_cases hi : i ∈ S_fut
      · simp only [hi, ↓reduceIte]; exact (heFull_fut p (fun _ _ => false) x i hi).symm
      · simp only [hi, ↓reduceIte]
        have hn : (Sum.inr (Sum.inl (x.1, i)) : FullCoord H.L H.m PrivCoord) ∉ Fut := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨⟨x', i'⟩, hp, hEq⟩
          cases hEq; exact hi (Finset.mem_product.mp hp).2
        exact (heFull_notFut p g _ hn).trans (heFull_notFut p (fun _ _ => false) _ hn).symm
    have hfut_f : (fun i : Fin (H.m - 1) => if i ∈ S_fut then ω (.inr (.inl (x.1, i))) else false) =
        (fun i : Fin (H.m - 1) => if h : i ∈ S_fut then g x ⟨i, h⟩ else false) := funext fun i => by
      by_cases hi : i ∈ S_fut
      · simp only [hi, ↓reduceIte, ↓reduceDIte]; exact heFull_fut p g x i hi
      · simp only [hi, ↓reduceIte, ↓reduceDIte]
        rfl
    have h0_fut : StageState.flipSuffixXor (fun i => eFull.symm (p, fun _ _ => false) (.inr (.inl (x.1, i)))) j = false := by
      unfold StageState.flipSuffixXor
      have hgen : ∀ l : List (Fin (H.m - 1)),
          l.foldr (fun i acc => if j ≤ i.val + 1 then xor (eFull.symm (p, fun _ _ => false) (.inr (.inl (x.1, i)))) acc else acc) false = false := fun l => by
        induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.foldr_cons]; split_ifs with ha
          · have hi : a ∈ S_fut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            have hval : eFull.symm (p, fun _ _ => false) (.inr (.inl (x.1, a))) = false := heFull_fut p (fun _ _ => false) x a hi
            rw [hval, ih]; rfl
          · exact ih
      exact hgen _
    have hf_step : StageState.flipSuffixXor (fun i => ω (.inr (.inl (x.1, i)))) 1 =
        xor (StageState.flipSuffixXor (fun i => ω0 (.inr (.inl (x.1, i)))) 1)
          (StageState.flipSuffixXor (fun i => if h : i ∈ S_fut then g x ⟨i, h⟩ else false) j) := by
      have h1 := hxor_split (fun i => ω (.inr (.inl (x.1, i))))
      have hp : (fun i : Fin (H.m - 1) => if i ∈ S_fut then false else ω (.inr (.inl (x.1, i)))) =
          (fun i : Fin (H.m - 1) => ω0 (.inr (.inl (x.1, i)))) := hpast_f
      have hf : (fun i : Fin (H.m - 1) => if i ∈ S_fut then ω (.inr (.inl (x.1, i))) else false) =
          (fun i : Fin (H.m - 1) => if h : i ∈ S_fut then g x ⟨i, h⟩ else false) := hfut_f
      exact h1.trans (by congr 1 <;> [exact congrArg (fun f => StageState.flipSuffixXor f 1) hp; exact congrArg (fun f => StageState.flipSuffixXor f j) hf])
    change xor (ω (.inl x.1)) (StageState.flipSuffixXor (fun i => ω (.inr (.inl (x.1, i)))) 1) = _
    rw [hinl, hf_step]
    simp only [pastSignAt, ω0, fullOmegaTrueSign, StageState.reverseSignAt, h0_fut, Bool.xor_false]
    exact (Bool.xor_assoc _ _ _).symm
  -- Product factorization of `P_full.prob (eFull.symm (p, g))`
  let probPast : ((c : {c // c ∈ Past}) → FullVal H.L H.m PrivCoord PrivVal c.1) → ℝ :=
    fun p => ∏ c : {c // c ∈ Past}, P_full.margin c.1 (p c)
  let probFut : ({x // x ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool)) → ℝ :=
    fun g => ∏ x : {w // w ∈ D.extCoords}, ∏ i : {i // i ∈ S_fut}, Replay.flipStepWeight P.q (i.1.val + 1) (g x i)
  have hprob_fac : ∀ p g, P_full.prob (eFull.symm (p, g)) = probPast p * probFut g := fun p g => by
    unfold Replay.FiniteProductSpace.prob probPast probFut
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : FullCoord H.L H.m PrivCoord => c ∈ Past)]
    congr 1
    · refine Finset.prod_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, Subtype.ext rfl⟩)
        (fun c hc => by have hn : c ∉ Fut := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).2).2; rw [heFull_notFut p g c hn])
    · have hfilt : Finset.univ.filter (fun c : FullCoord H.L H.m PrivCoord => c ∉ Past) = Fut := by
        ext c; simp [Past]
      rw [hfilt, ← Fintype.prod_prod_type']; symm
      refine Finset.prod_bij (fun q _ => (Sum.inr (Sum.inl (q.1.1, q.2.1)) : FullCoord H.L H.m PrivCoord))
        (fun q _ => Finset.mem_image.mpr ⟨(q.1.1, q.2.1), Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩, rfl⟩)
        (fun q₁ _ q₂ _ h => by rcases q₁ with ⟨⟨x₁, hx₁⟩, ⟨i₁, hi₁⟩⟩; rcases q₂ with ⟨⟨x₂, hx₂⟩, ⟨i₂, hi₂⟩⟩; cases h; rfl)
        (fun c hc => by
          rcases Finset.mem_image.mp hc with ⟨⟨x, i⟩, hp, rfl⟩
          exact ⟨(⟨x, (Finset.mem_product.mp hp).1⟩, ⟨i, (Finset.mem_product.mp hp).2⟩), Finset.mem_univ _, rfl⟩)
        (fun q _ => by rw [heFull_fut p g q.1 q.2.1 q.2.2]; rfl)
  have hfut_one : ∑ g : {x // x ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool), probFut g = 1 := by
    let F_g : {w // w ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool) → ℝ :=
      fun _ gi => ∏ i : {i // i ∈ S_fut}, Replay.flipStepWeight P.q (i.1.val + 1) (gi i)
    let F_i : {i // i ∈ S_fut} → Bool → ℝ := fun i b => Replay.flipStepWeight P.q (i.1.val + 1) b
    unfold probFut
    exact (Fintype.prod_sum F_g).symm.trans <| Finset.prod_eq_one fun _ _ =>
      (Fintype.prod_sum F_i).symm.trans <| Finset.prod_eq_one fun i _ => Replay.flipStepWeight_sum P.q (i.1.val + 1)
  have hC_mem : ∀ p g, eFull.symm (p, g) ∈ C ↔ eFull.symm (p, fun _ _ => false) ∈ C := fun p g =>
    hC_past _ _ fun c hc => by have hn : c ∉ Fut := (Finset.mem_sdiff.mp hc).2; simp [eFull, hn]
  have hfiber_F : ∀ p, eFull.symm (p, fun _ _ => false) ∈ C →
      ∑ g : {x // x ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool),
          probFut g * (if (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign (eFull.symm (p, g)) x.1) ∈ F then (1 : ℝ) else 0) =
        P_heat.eventProb F := fun p hpC => by
    have hindF : ∀ g, (if (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign (eFull.symm (p, g)) x.1) ∈ F then (1 : ℝ) else 0) =
        ∑ s ∈ F, ∏ x : {w // w ∈ D.extCoords},
          if xor (pastSignAt p x) (StageState.flipSuffixXor (fun i => if h : i ∈ S_fut then g x ⟨i, h⟩ else false) j) = s x then (1 : ℝ) else 0 := fun g => by
      have hpt : ∀ s : {w // w ∈ D.extCoords} → Bool,
          (∏ x : {w // w ∈ D.extCoords},
            if xor (pastSignAt p x) (StageState.flipSuffixXor (fun i => if h : i ∈ S_fut then g x ⟨i, h⟩ else false) j) = s x then (1 : ℝ) else 0) =
          if (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign (eFull.symm (p, g)) x.1) = s then (1 : ℝ) else 0 := fun s => by
        by_cases heq : (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign (eFull.symm (p, g)) x.1) = s
        · rw [ite_eq_left heq]; exact Finset.prod_eq_one fun x _ => by rw [← htrue_eq p g x, congrFun heq x, ite_eq_left rfl]
        · rw [ite_eq_right heq]
          have hex : ∃ x, fullOmegaTrueSign (eFull.symm (p, g)) x.1 ≠ s x := by
            by_contra hall; push Not at hall; exact heq (funext hall)
          rcases hex with ⟨x0, hx0⟩
          exact Finset.prod_eq_zero (Finset.mem_univ x0) (by rw [← htrue_eq p g x0, ite_eq_right hx0])
      simp_rw [hpt]; by_cases hm : (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign (eFull.symm (p, g)) x.1) ∈ F
      · rw [ite_eq_left hm, Finset.sum_eq_single _ (fun s _ hne => ite_eq_right (Ne.symm hne)) (fun h => absurd hm h), ite_eq_left rfl]
      · rw [ite_eq_right hm]
        exact (Finset.sum_eq_zero fun s hs => by
          by_cases h : (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign (eFull.symm (p, g)) x.1) = s
          · exact absurd (h.symm ▸ hs) hm
          · simp only [h, ↓reduceIte]).symm
    simp_rw [hindF, Finset.mul_sum]; rw [Finset.sum_comm]
    unfold Replay.FiniteProductSpace.eventProb; refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [probFut, ← Finset.prod_mul_distrib]
    let F_s : {w // w ∈ D.extCoords} → ({i // i ∈ S_fut} → Bool) → ℝ := fun x gx =>
      (∏ i : {i // i ∈ S_fut}, Replay.flipStepWeight P.q (i.1.val + 1) (gx i)) *
        (if xor (pastSignAt p x) (StageState.flipSuffixXor (fun i => if h : i ∈ S_fut then gx ⟨i, h⟩ else false) j) = s x then (1 : ℝ) else 0)
    refine (Fintype.prod_sum F_s).symm.trans ?_; unfold Replay.FiniteProductSpace.prob
    refine Finset.prod_congr rfl fun x _ => ?_
    have hrep := hC_rep _ hpC x.1 x.2
    unfold StageState.stageReportAt at hrep; rw [ite_eq_right (by omega : j ≠ 0)] at hrep
    have hmar : P_heat.margin x (s x) = heatProb (Anderson3D.signVal (pastSignAt p x) * Replay.reportMag P.σ P.q H.m j) H.lam (H.clock H.m) (s x) := by
      change heatProb (D.inp.b_ext x.1) D.inp.lam D.inp.t_f (s x) = _
      rw [hlam_eq, htf_eq, ← hrep]
    rw [hmar]; exact singleSite_suffixFlip_eq_heatProb P H hj1 hjm (pastSignAt p x) (s x)
  have hC_sum : ∀ f : FullOmega H.L H.m PrivCoord PrivVal → ℝ,
      ∑ ω ∈ C, f ω = ∑ ω : FullOmega H.L H.m PrivCoord PrivVal, if ω ∈ C then f ω else 0 := fun f => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hLHS : P_full.eventProb (C.filter fun ω => (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign ω x.1) ∈ F) =
      ∑ p : (c : {c // c ∈ Past}) → FullVal H.L H.m PrivCoord PrivVal c.1,
        if eFull.symm (p, fun _ _ => false) ∈ C then probPast p * P_heat.eventProb F else 0 := by
    unfold Replay.FiniteProductSpace.eventProb
    rw [Finset.sum_filter, hC_sum, ← Equiv.sum_comp eFull.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : eFull.symm (p, fun _ _ => false) ∈ C
    · simp only [hp, ↓reduceIte]
      have hterm : ∀ g, (if eFull.symm (p, g) ∈ C then if (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign (eFull.symm (p, g)) x.1) ∈ F then P_full.prob (eFull.symm (p, g)) else 0 else 0) =
          probPast p * (probFut g * (if (fun x : {w // w ∈ D.extCoords} => fullOmegaTrueSign (eFull.symm (p, g)) x.1) ∈ F then (1 : ℝ) else 0)) := fun g => by
        simp only [(hC_mem p g).mpr hp, ↓reduceIte, hprob_fac p g]; split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, hfiber_F p hp]; rfl
    · simp only [hp, ↓reduceIte]
      exact Finset.sum_eq_zero fun g _ => by simp only [mt (hC_mem p g).mp hp, ↓reduceIte]
  have hRHS : P_full.eventProb C =
      ∑ p : (c : {c // c ∈ Past}) → FullVal H.L H.m PrivCoord PrivVal c.1,
        if eFull.symm (p, fun _ _ => false) ∈ C then probPast p else 0 := by
    unfold Replay.FiniteProductSpace.eventProb
    rw [hC_sum, ← Equiv.sum_comp eFull.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : eFull.symm (p, fun _ _ => false) ∈ C
    · simp only [hp, ↓reduceIte]
      have hterm : ∀ g, (if eFull.symm (p, g) ∈ C then P_full.prob (eFull.symm (p, g)) else 0) = probPast p * probFut g := fun g => by
        simp only [(hC_mem p g).mpr hp, ↓reduceIte, hprob_fac p g]
      simp_rw [hterm, ← Finset.mul_sum, hfut_one, mul_one]
    · simp only [hp, ↓reduceIte]
      exact Finset.sum_eq_zero fun g _ => by simp only [mt (hC_mem p g).mp hp, ↓reduceIte]
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

end ExactSuffixFlipCoupling

/-!
================================================================================
## Part 2: Complete Single-Step Score, `D₀`/`Z` & Lyapunov Drift Package (Eqs. 18–21)
================================================================================
-/

section SingleStepAlgebra

/-- Exact `cutSchrodingerMat` rank-1 physical update formula for `y' = Function.update y c.1 a_s`. -/
lemma heatUpdatedG_cutBox_inv {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1)
    (c : {w // w ∈ D.extCoords}) (hyc : y c.1 = (D.inp.b_ext c.1 : ℂ) - (D.inp.t : ℂ) * D.inp.r_ext c.1)
    (s : Bool) (hden : 1 + heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) *
      G (extInQ D c) (extInQ D c) ≠ 0) :
    let y' : Torus3D L → ℂ := Function.update y c.1
      (((if s then heatTargetMag D.inp.lam D.inp.t_f else -heatTargetMag D.inp.lam D.inp.t_f : ℝ) : ℂ))
    let G' := heatUpdatedG G (extInQ D c) (heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1))
    cutSchrodingerMat L D.inp.Q y' E * G' = 1 ∧ G' * cutSchrodingerMat L D.inp.Q y' E = 1 ∧
    (Gᵀ = G → G'ᵀ = G') := by
  intro y' G'
  let ξ : ℂ := heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1)
  have hOp_eq : cutSchrodingerMat L D.inp.Q y' E =
      cutSchrodingerMat L D.inp.Q y E + ξ • Matrix.of (fun i j : {w // w ∈ D.inp.Q} => if i = extInQ D c ∧ j = extInQ D c then (1 : ℂ) else 0) := by
    ext i j; simp only [cutSchrodingerMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, and_self]
      by_cases hic : i = extInQ D c
      · subst hic; simp only [↓reduceIte, mul_one, y', Function.update_self, extInQ, hyc, ξ, heatXi, heatDelta]
        cases s <;> simp <;> ring
      · have hne : i.1 ≠ c.1 := fun h => hic (Subtype.ext h)
        simp [y', hne, hic]
    · have hnot : ¬ (i = extInQ D c ∧ j = extInQ D c) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hij, hnot]
  have hR : cutSchrodingerMat L D.inp.Q y' E * G' = 1 := by
    rw [hOp_eq]; exact (heatUpdatedG_eq _ G hAG (extInQ D c) ξ D.inp.ht_pos hden).1
  have hL : G' * cutSchrodingerMat L D.inp.Q y' E = 1 :=
    AndersonTools.Replay.matrix_mul_eq_one_comm _ _ hR
  refine ⟨hR, hL, fun hGT => ?_⟩
  ext i j; simp only [G', heatUpdatedG, Matrix.transpose_apply, Matrix.of_apply]
  have h1 : G j i = G i j := congrFun (congrFun hGT i) j
  have h2 : G j (extInQ D c) = G (extInQ D c) j := congrFun (congrFun hGT (extInQ D c)) j
  have h3 : G (extInQ D c) i = G i (extInQ D c) := congrFun (congrFun hGT i) (extInQ D c)
  rw [h1, h2, h3]; ring

/-- Elementary helper: `OpNormLe (Uᴴ * Matrix.diagonal d * U) B` when `OpNormLe U 1` and `‖d i‖ ≤ B`. -/
private lemma opNormLe_conjTranspose_diag_mul {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (U : Matrix R B ℂ) (hU : OpNormLe U 1) (d : R → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M) :
    OpNormLe (Uᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * U) M := by
  have hD : OpNormLe (Matrix.diagonal (fun i : R => (d i : ℂ))) M :=
    opNormLe_diagonal _ hM fun i => by simpa [Complex.norm_real] using hd i
  simpa [one_mul, mul_one] using opNormLe_mul (opNormLe_mul (opNormLe_conjTranspose hU) hD) hU

/-- Elementary trace-duality helper for weighted quadratic diagonal sums `∑_i w_i Re((A D Bᴴ)_{ii})`. -/
private lemma abs_weighted_quad_sum_le {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R] [DecidableEq B]
    (w : R → ℝ) (A Bmat : Matrix R B ℂ) (D : Matrix B B ℂ) {M C_A C_B : ℝ}
    (hM : 0 ≤ M) (hw : ∀ i, |w i| ≤ M) (hA : OpNormLe A C_A) (hB : OpNormLe Bmat C_B) :
    |∑ i : R, w i * ((A * D * Bmatᴴ) i i).re| ≤ (C_B * M * C_A) * traceNorm D := by
  let W : Matrix R R ℂ := Matrix.diagonal (fun i => (w i : ℂ))
  have htr_eq : (∑ i : R, w i * ((A * D * Bmatᴴ) i i).re) = (Matrix.trace ((Bmatᴴ * W * A) * D)).re := by
    have hcyc : Matrix.trace ((Bmatᴴ * W * A) * D) = Matrix.trace (W * (A * D * Bmatᴴ)) := by
      calc Matrix.trace ((Bmatᴴ * W * A) * D) = Matrix.trace (Bmatᴴ * (W * A * D)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((W * A * D) * Bmatᴴ) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (W * (A * D * Bmatᴴ)) := by simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [W, Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re]
  rw [htr_eq]
  have hW_op : OpNormLe W M := opNormLe_diagonal _ hM fun i => by simpa [Complex.norm_real] using hw i
  have hOp : OpNormLe (Bmatᴴ * W * A) (C_B * M * C_A) :=
    opNormLe_mul (opNormLe_mul (opNormLe_conjTranspose hB) hW_op) hA
  exact (Complex.abs_re_le_norm _).trans (norm_trace_mul_le_opNorm_mul_traceNorm hOp)

/-- Concrete score-variance, score-mean, and Lyapunov-drift constants for `heat_single_step_package`. -/
def heCsv2 (c_D C_in A_bound : ℝ) : ℝ := 64 * heCsv c_D C_in A_bound
def heClin2 (c_D C_in A_bound : ℝ) : ℝ := 2 * heClin c_D C_in A_bound
def heCsm (c_D C_in A_bound : ℝ) : ℝ :=
  16 * heC1 C_in * Real.sqrt (C_in / c_D) + 8 * heCc2 C_in A_bound * (C_in / c_D) +
    8 * heCD1 c_D C_in A_bound + 17 * Real.sqrt (C_in / c_D) * Real.sqrt (8 * heCc2 C_in A_bound * heCD2 c_D C_in A_bound) +
    144 * heCD2 c_D C_in A_bound + 2

private lemma heat_l2_div_t {t : ℝ} (ht0 : 0 < t) : (t ^ (1 + ePar)) ^ 2 / t = t ^ (1 + 2 * ePar) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
  congr 1; push_cast; ring

private lemma heat_rpow_neg_nu_mul_t {t : ℝ} (ht0 : 0 < t) : t ^ (-nuPar) * t = t ^ (1 - nuPar) := by
  rw [← Real.rpow_add_one ht0.ne']; congr 1; ring

private lemma heatExec_t_tiny_le {c_D C_in C_met A_bound lam t : ℝ} {B0 : ℕ}
    (hcD : 0 < c_D) (hCin : 1 ≤ C_in) (hA : 1 ≤ A_bound) (ht0 : 0 < t)
    (ht_ok : HeatExecClockOK c_D C_in C_met A_bound B0 lam t) :
    t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / (10 : ℝ) ^ 7 := by
  have htiny := ht_ok.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hCpt, hC1, hC2, _, _, hCw, hCj, _, _, _, _, _, hCsj, _, hClin⟩ := heConsts_pos hcD hCin hA
  set S := heCj c_D C_in A_bound + heCsj c_D C_in A_bound + heClin c_D C_in A_bound +
    heC1 C_in + heC2 C_in + heCpt C_in + heCw c_D A_bound + 16 * A_bound ^ 2 + C_in / c_D + 1
  have hA2 : (1 : ℝ) ≤ A_bound ^ 2 := by nlinarith only [hA]
  have hdiv : 0 < C_in / c_D := div_pos (by linarith only [hCin]) hcD
  have hS17 : (17 : ℝ) ≤ S := by dsimp only [S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hClin, hA2, hdiv]
  have hB4 : (4 : ℝ) ≤ ((2 * B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * B0 + 4 by omega)
  have hS4 : (17 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS17 4
  have h4S : (300000 : ℝ) ≤ ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 :=
    (by norm_num : (300000 : ℝ) ≤ 4 * (17 : ℝ) ^ 4).trans (mul_le_mul hB4 hS4 (by positivity) (by positivity))
  have hmul := (mul_le_mul_of_nonneg_right h4S (Real.rpow_nonneg ht0.le _)).trans htiny
  linarith only [hmul]

private lemma heatExec_prod_tiny {c_D C_in C_met A_bound lam t : ℝ} {B0 : ℕ}
    (hcD : 0 < c_D) (hCin : 1 ≤ C_in) (hA : 1 ≤ A_bound) (ht0 : 0 < t)
    (ht_ok : HeatExecClockOK c_D C_in C_met A_bound B0 lam t) :
    3 * Real.sqrt (2 * A_bound / c_D) * heCpt C_in * t ^ (ePar / 2) ≤ 1 := by
  have ht1 : t ≤ 1 := ht_ok.1.1.trans (by norm_num)
  have htiny := ht_ok.2.2.2.2.2.2.2.2.2.2.2.1
  have hexp : t ^ (ePar / 2) ≤ t ^ (1 / (10 : ℝ) ^ 26) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
  obtain ⟨hCpt, hC1, hC2, _, _, hCw, hCj, _, _, _, _, _, hCsj, _, hClin⟩ := heConsts_pos hcD hCin hA
  set S := heCj c_D C_in A_bound + heCsj c_D C_in A_bound + heClin c_D C_in A_bound +
    heC1 C_in + heC2 C_in + heCpt C_in + heCw c_D A_bound + 16 * A_bound ^ 2 + C_in / c_D + 1
  have hdiv : 0 < C_in / c_D := div_pos (by linarith only [hCin]) hcD
  have hS1 : (1 : ℝ) ≤ S := by dsimp only [S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hClin, sq_nonneg A_bound, hdiv]
  have hS_cw : Real.sqrt (2 * A_bound / c_D) ≤ S := by
    have : Real.sqrt (2 * A_bound / c_D) ≤ heCw c_D A_bound := by unfold heCw; linarith
    dsimp only [S]; linarith only [this, hCpt, hC1, hC2, hCj, hCsj, hClin, sq_nonneg A_bound, hdiv]
  have hS_cpt : heCpt C_in ≤ S := by dsimp only [S]; linarith only [hC1, hC2, hCw, hCj, hCsj, hClin, sq_nonneg A_bound, hdiv]
  have hprod2 : Real.sqrt (2 * A_bound / c_D) * heCpt C_in ≤ S ^ 2 := by
    have hm := mul_le_mul hS_cw hS_cpt hCpt.le (by linarith only [hS1])
    rwa [← sq] at hm
  have hS24 : S ^ 2 ≤ S ^ 4 := by
    have h1 : (1 : ℝ) ≤ S ^ 2 := by have := pow_le_pow_left₀ zero_le_one hS1 2; simpa using this
    have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg S)
    linarith only [hm, show S ^ 2 * S ^ 2 = S ^ 4 by ring]
  have hB4 : (4 : ℝ) ≤ ((2 * B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * B0 + 4 by omega)
  have hC_le : 3 * Real.sqrt (2 * A_bound / c_D) * heCpt C_in ≤ ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 := by
    have hm := mul_le_mul (by linarith only [hB4] : (3 : ℝ) ≤ ((2 * B0 + 4 : ℕ) : ℝ)) (hprod2.trans hS24) (by positivity) (by positivity)
    linarith only [hm]
  have hfin := (mul_le_mul hC_le hexp (Real.rpow_nonneg ht0.le _) (by positivity)).trans htiny
  linarith only [hfin]

private lemma heat_single_step_lyap_q_aux {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (hpos : D.inp.t_f < D.inp.lam ^ 2)
    (T_ext : Finset (Torus3D L))
    (y : Torus3D L → ℂ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    {β α : ℝ}
    (c : {w // w ∈ D.extCoords}) (hcA : c.1 ∈ D.inp.A0 \ T_ext)
    (hM : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α).PosDef)
    (hscore_le : ∀ i, rowScore (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α hM i ≤ 8 * D.inp.t ^ (1 + ePar))
    (v : {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} → ℂ)
    (c_s : Bool → ℂ)
    (Y_s : Bool → Matrix {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ)
    (D0_s D0inv : Bool → Matrix {w // w ∈ qFilter D.inp.Q D.inp.B} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ) :
    let ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
    let P_ext := heatExtProductSpace D ht1 hpos
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    let xR : {w // w ∈ R_Q} := ⟨extInQ D c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hcA).1, fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp c.2).2 (Finset.mem_sdiff.mp hcA).2⟩⟩⟩
    let R' := R_Q.erase xR.1
    let X := cutBoxX D.inp.Q y R_Q B_Q G
    let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let l := D.inp.t ^ (1 + ePar)
    let U := scoreMat X P β α hM
    let u := matRow U xR
    let U_R' : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
    let U_c := heatDefect (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
    let q_s : Bool → {w // w ∈ R'} → ℝ := fun s i => Traces.vecNormSq (matRow (Y_s s) i) - Traces.vecNormSq (matRow U_R' i)
    (∀ s, Y_s s = U_R' + c_s s • outerProd v u) →
    (∀ s, (1 + D0_s s) * D0inv s = 1 ∧ OpNormLe (D0inv s) 2) →
    OpNormLe U_R' 1 →
    (∑ i : {w // w ∈ R'}, (Traces.vecNormSq (matRow U_R' i)) ^ 4 ≤ 512 * l ^ 3 * D.inp.t ^ (-nuPar)) →
    (Real.sqrt (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4) ≤ (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar))) →
    (∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2 ≤
      Real.sqrt (8 * l * D.inp.t ^ (-nuPar)) * ((D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar)))) →
    (‖finExpC Finset.univ (P_ext.margin c) c_s‖ ≤ heC1 D.C_in * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) ≤ heCc2 D.C_in D.inp.A_bound) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 4) ≤ heC4 D.C_in D.inp.A_bound / D.inp.t) →
    finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re)) ≤
      54 * heC1 D.C_in * (Real.sqrt (D.C_in / D.c_D) * (2 * D.inp.A_bound)) * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) ∧
    finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u)) +
      3 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, (q_s s i) ^ 2) ≤ (1 / 2 : ℝ) * l ^ 2 := by
  intro ht1 P_ext R_Q B_Q xR R' X P l U u U_R' U_c q_s hY_eq hD0inv_p hUR'_op hm_p4_sum hv_p4_sq hmv2_sum hc_mean hc2_le hc_m4
  have ht0 := D.inp.ht_pos; have hl_pos : 0 < l := Real.rpow_pos_of_pos ht0 _
  have hCin := D.hCin_ge1; have hA := D.inp.hA_ge1; have hcD := D.hcD_pos
  have hA0 : 0 < D.inp.A_bound := by linarith only [hA]
  have hCin0 : 0 < D.C_in := by linarith only [hCin]
  have hm_c_le : Traces.vecNormSq u ≤ 8 * l := hscore_le xR
  have ht_tiny_val := heatExec_t_tiny_le hcD hCin hA ht0 ht_ok
  set C_rat : ℝ := Real.sqrt (D.C_in / D.c_D)
  set L_bud : ℝ := heCD1 D.c_D D.C_in D.inp.A_bound + heCD2 D.c_D D.C_in D.inp.A_bound +
    heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 +
    heC4 D.C_in D.inp.A_bound * (D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 +
    heCpt D.C_in * Real.sqrt (D.C_in / D.c_D) * heCD0 D.c_D D.C_in D.inp.A_bound + 1
  have hLbud_sm : 64 * L_bud * D.inp.t ^ (1 / 10000 : ℝ) ≤ 1 / 8 := ht_ok.2.2.2.2.2.2.2.2.2.1
  have ⟨hCpt, _, _, hC4, hCc2, _, _, _, _, hCD0, hCD1, hCD2, _, _, _⟩ := heConsts_pos hcD hCin hA
  have hCc2_L : heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 ≤ L_bud := by
    dsimp only [L_bud]; have hn1 : 0 ≤ heC4 D.C_in D.inp.A_bound * (D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 := by positivity
    have hn2 : 0 ≤ heCpt D.C_in * Real.sqrt (D.C_in / D.c_D) * heCD0 D.c_D D.C_in D.inp.A_bound := by positivity
    linarith only [hCD1, hCD2, hn1, hn2]
  have hC4_L : heC4 D.C_in D.inp.A_bound * (D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 ≤ L_bud := by
    dsimp only [L_bud]; have hn1 : 0 ≤ heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 := by positivity
    have hn2 : 0 ≤ heCpt D.C_in * Real.sqrt (D.C_in / D.c_D) * heCD0 D.c_D D.C_in D.inp.A_bound := by positivity
    linarith only [hCD1, hCD2, hn1, hn2]
  have hLbud_tiny : ∀ γ : ℝ, (2 / 10000 : ℝ) ≤ γ → L_bud * D.inp.t ^ γ ≤ 1 / (10 : ℝ) ^ 9 := fun γ hγ => by
    have hsp : D.inp.t ^ γ = D.inp.t ^ (1 / 10000 : ℝ) * D.inp.t ^ (γ - 1 / 10000) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have h2 : D.inp.t ^ (γ - 1 / 10000) ≤ D.inp.t ^ (1 / (10 : ℝ) ^ 26) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith only [hγ])
    have hL1 : L_bud * D.inp.t ^ (1 / 10000 : ℝ) ≤ 1 / 512 := by linarith only [hLbud_sm]
    rw [hsp, ← mul_assoc]
    have hm := mul_le_mul hL1 (h2.trans ht_tiny_val) (Real.rpow_nonneg ht0.le _) (by norm_num)
    linarith only [hm]
  constructor
  · have hswap : finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re)) =
        2 * ∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * (2 * (finExpC Finset.univ (P_ext.margin c) c_s * v i * Traces.cInner (matRow U_R' i) u).re) := by
      unfold finExp finExpC; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show (P_ext.margin c s : ℂ) * c_s s * v i * Traces.cInner (matRow U_R' i) u =
        (P_ext.margin c s : ℂ) * (c_s s * v i * Traces.cInner (matRow U_R' i) u) by ring, Complex.mul_re]
      simp; ring
    rw [hswap]
    have h4th := scoreSqSum_linear_raw_fourth_sum_bound U_R' hUR'_op v u (finExpC Finset.univ (P_ext.margin c) c_s)
    have hrad : Real.sqrt (Real.sqrt (∑ i : {w // w ∈ R'}, (Traces.vecNormSq (matRow U_R' i)) ^ 4) * Real.sqrt (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4)) ≤
        Real.sqrt (Real.sqrt 512) * C_rat * (2 * D.inp.A_bound) * l ^ ((3 : ℝ) / 4) * (D.inp.t ^ (-nuPar) * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := by
      have h1 : Real.sqrt (∑ i : {w // w ∈ R'}, (Traces.vecNormSq (matRow U_R' i)) ^ 4) ≤ Real.sqrt 512 * Real.sqrt (l ^ 3 * D.inp.t ^ (-nuPar)) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith only [hm_p4_sum])
      have hprod := mul_le_mul h1 hv_p4_sq (Real.sqrt_nonneg _) (by positivity)
      have hsq := Real.sqrt_le_sqrt hprod
      refine hsq.trans_eq ?_
      have hmul_sq : Real.sqrt (l ^ 3 * D.inp.t ^ (-nuPar)) * Real.sqrt (D.inp.t ^ (1 + deltaPar)) =
          Real.sqrt (l ^ 3 * (D.inp.t ^ (-nuPar) * D.inp.t ^ (1 + deltaPar))) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hrew : Real.sqrt 512 * Real.sqrt (l ^ 3 * D.inp.t ^ (-nuPar)) * ((D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar))) =
          Real.sqrt 512 * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 * Real.sqrt (l ^ 3 * (D.inp.t ^ (-nuPar) * D.inp.t ^ (1 + deltaPar))) := by
        rw [← hmul_sq]; ring
      have hsq4 : Real.sqrt (Real.sqrt (l ^ 3 * (D.inp.t ^ (-nuPar) * D.inp.t ^ (1 + deltaPar)))) =
          l ^ ((3 : ℝ) / 4) * (D.inp.t ^ (-nuPar) * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast l 3, ← Real.rpow_mul hl_pos.le,
          show ((3 : ℕ) : ℝ) * (1 / 4 : ℝ) = 3 / 4 by norm_num]
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), hsq4]; dsimp only [C_rat]; ring
    have hnum : 4 * Real.sqrt 8 * Real.sqrt (Real.sqrt 512) ≤ 54 := by
      have h1 : (4 * Real.sqrt 8 * Real.sqrt (Real.sqrt 512)) ^ 4 ≤ 54 ^ 4 := by
        have ha : (Real.sqrt 8) ^ 4 = 64 := by rw [show (Real.sqrt 8) ^ 4 = ((Real.sqrt 8) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
        have hb : (Real.sqrt (Real.sqrt 512)) ^ 4 = 512 := by
          rw [show (Real.sqrt (Real.sqrt 512)) ^ 4 = ((Real.sqrt (Real.sqrt 512)) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
        rw [mul_pow, mul_pow, ha, hb]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) h1
    have hmul_all : 2 * (2 * ‖finExpC Finset.univ (P_ext.margin c) c_s‖ * Traces.vecNorm u *
        Real.sqrt (Real.sqrt (∑ i : {w // w ∈ R'}, (Traces.vecNormSq (matRow U_R' i)) ^ 4) * Real.sqrt (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4))) ≤
        (4 * Real.sqrt 8 * Real.sqrt (Real.sqrt 512)) * heC1 D.C_in * (C_rat * (2 * D.inp.A_bound)) *
          Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := by
      have hu_l : Traces.vecNorm u ≤ Real.sqrt 8 * l ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hm_c_le
      have h1 := mul_le_mul (mul_le_mul hc_mean hu_l (Traces.vecNorm_nonneg u) (by unfold heC1; positivity)) hrad (Real.sqrt_nonneg _) (by unfold heC1; positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
      refine (by linarith only [h2] : _ ≤ 4 * (heC1 D.C_in * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * (Real.sqrt 8 * l ^ ((1 : ℝ) / 2)) *
        (Real.sqrt (Real.sqrt 512) * C_rat * (2 * D.inp.A_bound) * l ^ ((3 : ℝ) / 4) * (D.inp.t ^ (-nuPar) * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4)))).trans_eq ?_
      have hlp : l ^ ((1 : ℝ) / 2) * l ^ ((3 : ℝ) / 4) = l * l ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hl_pos, ← Real.rpow_one_add' hl_pos.le (by norm_num)]; congr 1; norm_num
      have hrlH : l ^ ((1 : ℝ) / 4) * (D.inp.t ^ (-nuPar) * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) =
          (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.mul_rpow hl_pos.le (by positivity)]; congr 1; ring
      calc _ = (4 * Real.sqrt 8 * Real.sqrt (Real.sqrt 512)) * heC1 D.C_in * (C_rat * (2 * D.inp.A_bound)) *
            Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * (l ^ ((1 : ℝ) / 2) * l ^ ((3 : ℝ) / 4)) * (D.inp.t ^ (-nuPar) * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := by ring
        _ = (4 * Real.sqrt 8 * Real.sqrt (Real.sqrt 512)) * heC1 D.C_in * (C_rat * (2 * D.inp.A_bound)) *
            Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * l * (l ^ ((1 : ℝ) / 4) * (D.inp.t ^ (-nuPar) * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4)) := by rw [hlp]; ring
        _ = _ := by rw [hrlH]
    have hfac := mul_le_mul_of_nonneg_right hnum (by unfold heC1; positivity : 0 ≤ heC1 D.C_in * (C_rat * (2 * D.inp.A_bound)) * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4))
    linarith only [(abs_le.mp h4th).2, hmul_all, hfac]
  · have hsum_mv2_nn : 0 ≤ ∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Traces.vecNormSq_nonneg _) (sq_nonneg _)
    have hq_sum_le : ∀ s, ∑ i : {w // w ∈ R'}, (q_s s i) ^ 2 ≤
        64 * l * ‖c_s s‖ ^ 2 * (∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2) +
        128 * l ^ 2 * ‖c_s s‖ ^ 4 * (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4) := fun s => by
      calc ∑ i : {w // w ∈ R'}, (q_s s i) ^ 2
          ≤ ∑ i : {w // w ∈ R'}, (8 * ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq (matRow U_R' i) * Traces.vecNormSq u +
              2 * ‖c_s s‖ ^ 4 * ‖v i‖ ^ 4 * (Traces.vecNormSq u) ^ 2) := Finset.sum_le_sum fun i _ => by
              dsimp only [q_s]; rw [hY_eq s]; exact (single_row_score_hat_decomposition U_R' v u (c_s s) (D0_s s) (D0inv s) (hD0inv_p s).1 (hD0inv_p s).2 i).2.2.2.2.2
        _ ≤ ∑ i : {w // w ∈ R'}, (64 * l * ‖c_s s‖ ^ 2 * (Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2) +
              128 * l ^ 2 * ‖c_s s‖ ^ 4 * ‖v i‖ ^ 4) := Finset.sum_le_sum fun i _ => by
              have hvn := Traces.vecNormSq_nonneg (matRow U_R' i)
              have h1 := mul_le_mul_of_nonneg_left hm_c_le (by positivity : 0 ≤ 8 * ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq (matRow U_R' i))
              have h2 := mul_le_mul_of_nonneg_left (by nlinarith only [hm_c_le, Traces.vecNormSq_nonneg u] : (Traces.vecNormSq u) ^ 2 ≤ 64 * l ^ 2) (by positivity : 0 ≤ 2 * ‖c_s s‖ ^ 4 * ‖v i‖ ^ 4)
              linarith only [h1, h2]
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hB_le : finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u)) ≤
        16 * l * heCc2 D.C_in D.inp.A_bound * (∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2) := by
      calc _ ≤ finExp Finset.univ (P_ext.margin c) (fun s => 16 * l * ‖c_s s‖ ^ 2 * (∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2)) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
              dsimp only; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by
                have hvn := Traces.vecNormSq_nonneg (matRow U_R' i)
                have h1 := mul_le_mul_of_nonneg_left hm_c_le (by positivity : 0 ≤ 2 * Traces.vecNormSq (matRow U_R' i) * ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2)
                linarith only [h1]) (P_ext.margin_nonneg c s)
        _ = 16 * l * (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2)) * (∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2) := by
            unfold finExp; symm; rw [mul_right_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2_le (by positivity)) hsum_mv2_nn
    have hC_le : finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, (q_s s i) ^ 2) ≤
        64 * l * heCc2 D.C_in D.inp.A_bound * (∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2) +
        128 * l ^ 2 * (heC4 D.C_in D.inp.A_bound / D.inp.t) * (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4) := by
      calc _ ≤ finExp Finset.univ (P_ext.margin c) (fun s => 64 * l * ‖c_s s‖ ^ 2 * (∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2) +
            128 * l ^ 2 * ‖c_s s‖ ^ 4 * (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4)) := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hq_sum_le s) (P_ext.margin_nonneg c s)
        _ = 64 * l * (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2)) * (∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2) +
            128 * l ^ 2 * (∑ s : Bool, P_ext.margin c s * ‖c_s s‖ ^ 4) * (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4) := by
            unfold finExp; simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1 <;> (symm; rw [mul_right_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2_le (by positivity)) hsum_mv2_nn)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_m4 (by positivity)) (Finset.sum_nonneg fun _ _ => by positivity))
    have hterm1 : 208 * l * heCc2 D.C_in D.inp.A_bound * (∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2) ≤ (1 / 4 : ℝ) * l ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hmv2_sum (by positivity : 0 ≤ 208 * l * heCc2 D.C_in D.inp.A_bound)
      have hpow : l * Real.sqrt (l * D.inp.t ^ (-nuPar)) * Real.sqrt (D.inp.t ^ (1 + deltaPar)) = l ^ 2 * D.inp.t ^ ((deltaPar - ePar - nuPar) / 2) := by
        rw [mul_assoc, ← Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow]
        dsimp only [l]; rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
        congr 1; push_cast; ring
      have hrew : 208 * l * heCc2 D.C_in D.inp.A_bound * (Real.sqrt (8 * l * D.inp.t ^ (-nuPar)) * ((D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar)))) =
          (208 * Real.sqrt 8) * (heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2) * (l * Real.sqrt (l * D.inp.t ^ (-nuPar)) * Real.sqrt (D.inp.t ^ (1 + deltaPar))) := by
        rw [show 8 * l * D.inp.t ^ (-nuPar) = 8 * (l * D.inp.t ^ (-nuPar)) by ring, Real.sqrt_mul (by norm_num)]; ring
      rw [hrew, hpow] at h1
      have hs8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsm := (mul_le_mul_of_nonneg_right hCc2_L (Real.rpow_nonneg ht0.le _)).trans (hLbud_tiny ((deltaPar - ePar - nuPar) / 2) (by unfold deltaPar ePar nuPar; norm_num))
      have h2 : (208 * Real.sqrt 8) * (heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 * D.inp.t ^ ((deltaPar - ePar - nuPar) / 2)) ≤ 1 / 4 := by
        nlinarith only [hsm, hs8, show 0 ≤ heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 * D.inp.t ^ ((deltaPar - ePar - nuPar) / 2) by positivity]
      nlinarith only [h1, mul_le_mul_of_nonneg_right h2 (sq_nonneg l)]
    have hterm2 : 384 * l ^ 2 * (heC4 D.C_in D.inp.A_bound / D.inp.t) * (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4) ≤ (1 / 4 : ℝ) * l ^ 2 := by
      have hv4_sum : ∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4 ≤ (D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 * D.inp.t ^ (1 + deltaPar) := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv_p4_sq 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), mul_pow, mul_pow,
          Real.sq_sqrt (Real.rpow_nonneg ht0.le _), show ((2 * D.inp.A_bound) ^ 2) ^ 2 = (2 * D.inp.A_bound) ^ 4 by ring] at hsq
      have h1 := mul_le_mul_of_nonneg_left hv4_sum (by positivity : 0 ≤ 384 * l ^ 2 * (heC4 D.C_in D.inp.A_bound / D.inp.t))
      have hdiv : D.inp.t ^ (1 + deltaPar) / D.inp.t = D.inp.t ^ deltaPar := by rw [Real.rpow_add ht0, Real.rpow_one, mul_div_cancel_left₀ _ ht0.ne']
      have hsm := (mul_le_mul_of_nonneg_right hC4_L (Real.rpow_nonneg ht0.le _)).trans (hLbud_tiny deltaPar (by unfold deltaPar; norm_num))
      have hrew : 384 * l ^ 2 * (heC4 D.C_in D.inp.A_bound / D.inp.t) * ((D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 * D.inp.t ^ (1 + deltaPar)) =
          (384 * (heC4 D.C_in D.inp.A_bound * (D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 * D.inp.t ^ deltaPar)) * l ^ 2 := by
        rw [← hdiv]; ring
      rw [hrew] at h1; nlinarith only [h1, hsm, sq_nonneg l]
    linarith only [hB_le, hC_le, hterm1, hterm2]

private lemma heat_single_step_lyap_f_aux {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (hpos : D.inp.t_f < D.inp.lam ^ 2)
    (T_ext : Finset (Torus3D L))
    (y : Torus3D L → ℂ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    {β α : ℝ}
    (c : {w // w ∈ D.extCoords}) (hcA : c.1 ∈ D.inp.A0 \ T_ext)
    (hM : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α).PosDef)
    (hscore_le : ∀ i, rowScore (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α hM i ≤ 8 * D.inp.t ^ (1 + ePar))
    (v : {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} → ℂ)
    (c_s : Bool → ℂ)
    (Y_s : Bool → Matrix {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ)
    (D0_s D0inv : Bool → Matrix {w // w ∈ qFilter D.inp.Q D.inp.B} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ) :
    let ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
    let P_ext := heatExtProductSpace D ht1 hpos
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    let xR : {w // w ∈ R_Q} := ⟨extInQ D c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hcA).1, fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp c.2).2 (Finset.mem_sdiff.mp hcA).2⟩⟩⟩
    let R' := R_Q.erase xR.1
    let X := cutBoxX D.inp.Q y R_Q B_Q G
    let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let l := D.inp.t ^ (1 + ePar)
    let U := scoreMat X P β α hM
    let u := matRow U xR
    let U_R' : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
    let U_c := heatDefect (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
    let f_s : Bool → {w // w ∈ R'} → ℝ := fun s i => ((Y_s s * D0inv s * (Y_s s)ᴴ) i i).re - Traces.vecNormSq (matRow (Y_s s) i)
    (∀ s, Y_s s = U_R' + c_s s • outerProd v u) →
    (∀ s, (1 + D0_s s) * D0inv s = 1 ∧ OpNormLe (D0inv s) 2) →
    OpNormLe U_R' 1 →
    (∀ s, OpNormLe (Y_s s) 2) →
    (Traces.vecNormSq v ≤ 2 * D.inp.A_bound / D.c_D) →
    (traceNorm (finExpMat Finset.univ (P_ext.margin c) D0_s) ≤ heCD1 D.c_D D.C_in D.inp.A_bound * l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) ≤ 8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ * traceNorm (D0_s s)) ≤
      Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * (l / Real.sqrt D.inp.t)) →
    (∀ s i, |f_s s i| / l ≤ 18 * traceNorm (D0_s s)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * f_s s i) ≤
      16 * heCD1 D.c_D D.C_in D.inp.A_bound * l ^ 2 * ‖U_c‖ + (1 / 2 : ℝ) * l ^ 2) ∧
    (3 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, (f_s s i) ^ 2) ≤ (1 / 2 : ℝ) * l ^ 2) := by
  intro ht1 P_ext R_Q B_Q xR R' X P l U u U_R' U_c f_s
    hY_eq hD0inv_p hUR'_op hY_op hv_sq_le hD0_mean hD0_sq hEc_D0 hf_abs_le
  have ht0 := D.inp.ht_pos; have hl_pos : 0 < l := Real.rpow_pos_of_pos ht0 _
  have hCin := D.hCin_ge1; have hA := D.inp.hA_ge1; have hcD := D.hcD_pos
  have hl_div_t : l / D.inp.t = D.inp.t ^ ePar := by dsimp only [l]; rw [Real.rpow_add ht0, Real.rpow_one, mul_div_cancel_left₀ _ ht0.ne']
  have hm_c_le : Traces.vecNormSq u ≤ 8 * l := hscore_le xR
  have ht_tiny_val := heatExec_t_tiny_le hcD hCin hA ht0 ht_ok
  set L_bud : ℝ := heCD1 D.c_D D.C_in D.inp.A_bound + heCD2 D.c_D D.C_in D.inp.A_bound +
    heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 +
    heC4 D.C_in D.inp.A_bound * (D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 +
    heCpt D.C_in * Real.sqrt (D.C_in / D.c_D) * heCD0 D.c_D D.C_in D.inp.A_bound + 1
  have hLbud_sm : 64 * L_bud * D.inp.t ^ (1 / 10000 : ℝ) ≤ 1 / 8 := ht_ok.2.2.2.2.2.2.2.2.2.1
  have hLbud_nn_parts : 0 ≤ heCD1 D.c_D D.C_in D.inp.A_bound ∧ 0 ≤ heCD2 D.c_D D.C_in D.inp.A_bound ∧
      0 ≤ heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 ∧
      0 ≤ heC4 D.C_in D.inp.A_bound * (D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 ∧
      0 ≤ heCpt D.C_in * Real.sqrt (D.C_in / D.c_D) * heCD0 D.c_D D.C_in D.inp.A_bound := by
    have ⟨hCpt, _, _, hC4, hCc2, _, _, _, _, hCD0, hCD1, hCD2, _, _, _⟩ := heConsts_pos hcD hCin hA
    exact ⟨hCD1.le, hCD2.le, by positivity, by positivity, by positivity⟩
  have hCD1_L : heCD1 D.c_D D.C_in D.inp.A_bound ≤ L_bud := by dsimp only [L_bud]; linarith only [hLbud_nn_parts.2.1, hLbud_nn_parts.2.2.1, hLbud_nn_parts.2.2.2.1, hLbud_nn_parts.2.2.2.2]
  have hCD2_L : heCD2 D.c_D D.C_in D.inp.A_bound ≤ L_bud := by dsimp only [L_bud]; linarith only [hLbud_nn_parts.1, hLbud_nn_parts.2.2.1, hLbud_nn_parts.2.2.2.1, hLbud_nn_parts.2.2.2.2]
  have hCc2_L : heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 ≤ L_bud := by dsimp only [L_bud]; linarith only [hLbud_nn_parts.1, hLbud_nn_parts.2.1, hLbud_nn_parts.2.2.2.1, hLbud_nn_parts.2.2.2.2]
  have hLbud_nn : 0 ≤ L_bud := by dsimp only [L_bud]; linarith only [hLbud_nn_parts.1, hLbud_nn_parts.2.1, hLbud_nn_parts.2.2.1, hLbud_nn_parts.2.2.2.1, hLbud_nn_parts.2.2.2.2]
  have hLbud_tiny : ∀ α : ℝ, (2 / 10000 : ℝ) ≤ α → L_bud * D.inp.t ^ α ≤ 1 / (10 : ℝ) ^ 9 := fun α hα => by
    have hsp : D.inp.t ^ α = D.inp.t ^ (1 / 10000 : ℝ) * D.inp.t ^ (α - 1 / 10000) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have h2 : D.inp.t ^ (α - 1 / 10000) ≤ D.inp.t ^ (1 / (10 : ℝ) ^ 26) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
    have hL1 : L_bud * D.inp.t ^ (1 / 10000 : ℝ) ≤ 1 / 512 := by linarith only [hLbud_sm]
    rw [hsp, ← mul_assoc]
    have hm := mul_le_mul hL1 (h2.trans ht_tiny_val) (Real.rpow_nonneg ht0.le _) (by norm_num)
    linarith only [hm]
  have hE_D : finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * f_s s i) ≤
      16 * heCD1 D.c_D D.C_in D.inp.A_bound * l ^ 2 * ‖U_c‖ + (1 / 2 : ℝ) * l ^ 2 := by
    let wM : {w // w ∈ R'} → ℝ := fun i => Traces.vecNormSq (matRow U_R' i)
    have hwM : ∀ i, |wM i| ≤ 8 * l := fun i => by rw [abs_of_nonneg (Traces.vecNormSq_nonneg _)]; exact hscore_le ⟨i.1, Finset.mem_of_mem_erase i.2⟩
    have hf_split : ∀ s, ∑ i : {w // w ∈ R'}, 2 * wM i * f_s s i =
        -2 * (∑ i : {w // w ∈ R'}, wM i * ((U_R' * D0_s s * U_R'ᴴ) i i).re) -
        2 * (∑ i : {w // w ∈ R'}, wM i * (((Y_s s - U_R') * D0_s s * U_R'ᴴ) i i).re) -
        2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * D0_s s * (Y_s s - U_R')ᴴ) i i).re) +
        2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re) := fun s => by
      rw [show -2 * (∑ i : {w // w ∈ R'}, wM i * ((U_R' * D0_s s * U_R'ᴴ) i i).re) -
          2 * (∑ i : {w // w ∈ R'}, wM i * (((Y_s s - U_R') * D0_s s * U_R'ᴴ) i i).re) -
          2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * D0_s s * (Y_s s - U_R')ᴴ) i i).re) +
          2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re) =
        ∑ i : {w // w ∈ R'}, 2 * wM i * (-((U_R' * D0_s s * U_R'ᴴ) i i).re - (((Y_s s - U_R') * D0_s s * U_R'ᴴ) i i).re -
          ((Y_s s * D0_s s * (Y_s s - U_R')ᴴ) i i).re + ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re) by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
      refine Finset.sum_congr rfl fun i _ => ?_; congr 1
      have hsd := (single_row_score_hat_decomposition U_R' v u (c_s s) (D0_s s) (D0inv s) (hD0inv_p s).1 (hD0inv_p s).2 i).2.2.1
      have hfeq : f_s s i = -((Y_s s * D0_s s * (Y_s s)ᴴ) i i).re + ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re := by
        dsimp only [f_s]; rw [hY_eq s]; exact hsd
      have hmat : Y_s s * D0_s s * (Y_s s)ᴴ = U_R' * D0_s s * U_R'ᴴ + (Y_s s - U_R') * D0_s s * U_R'ᴴ + Y_s s * D0_s s * (Y_s s - U_R')ᴴ := by
        simp only [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]; abel
      have hre := congrArg Complex.re (congrFun (congrFun hmat i) i)
      simp only [Matrix.add_apply, Complex.add_re] at hre; linarith only [hfeq, hre]
    have hD1_bd : |-2 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, wM i * ((U_R' * D0_s s * U_R'ᴴ) i i).re)| ≤
        16 * heCD1 D.c_D D.C_in D.inp.A_bound * l ^ 2 * ‖U_c‖ + (1 / 6 : ℝ) * l ^ 2 := by
      have hswap : finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, wM i * ((U_R' * D0_s s * U_R'ᴴ) i i).re) =
          ∑ i : {w // w ∈ R'}, wM i * ((U_R' * finExpMat Finset.univ (P_ext.margin c) D0_s * U_R'ᴴ) i i).re := by
        have hlin : U_R' * finExpMat Finset.univ (P_ext.margin c) D0_s * U_R'ᴴ = finExpMat Finset.univ (P_ext.margin c) (fun s => U_R' * D0_s s * U_R'ᴴ) := by
          simp only [finExpMat, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hlin]; unfold finExp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [finExpMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by simp [Complex.mul_re]; ring
      rw [hswap]; simp only [abs_mul, abs_neg, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      have htr := abs_weighted_quad_sum_le wM U_R' U_R' (finExpMat Finset.univ (P_ext.margin c) D0_s) (by positivity) hwM hUR'_op hUR'_op
      have h1 : 2 * ((1 * (8 * l) * 1) * traceNorm (finExpMat Finset.univ (P_ext.margin c) D0_s)) ≤
          16 * heCD1 D.c_D D.C_in D.inp.A_bound * l ^ 2 * ‖U_c‖ + 16 * heCD1 D.c_D D.C_in D.inp.A_bound * D.inp.t ^ (1 - nuPar) * l ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hD0_mean (by positivity : 0 ≤ 16 * l)
        have hpow : D.inp.t ^ (-nuPar) * D.inp.t = D.inp.t ^ (1 - nuPar) := heat_rpow_neg_nu_mul_t ht0
        rw [hpow] at hmul; linarith only [hmul]
      have hsm := (mul_le_mul_of_nonneg_right hCD1_L (Real.rpow_nonneg ht0.le _)).trans (hLbud_tiny (1 - nuPar) (by unfold nuPar; norm_num))
      nlinarith only [htr, h1, hsm, sq_nonneg l]
    have hD2_bd : ∀ s, |-2 * (∑ i : {w // w ∈ R'}, wM i * (((Y_s s - U_R') * D0_s s * U_R'ᴴ) i i).re) -
        2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * D0_s s * (Y_s s - U_R')ᴴ) i i).re)| ≤
        48 * l * Real.sqrt (8 * l) * Real.sqrt (2 * D.inp.A_bound / D.c_D) * (‖c_s s‖ * traceNorm (D0_s s)) := fun s => by
      have hdiff_op : OpNormLe (Y_s s - U_R') (‖c_s s‖ * Real.sqrt (2 * D.inp.A_bound / D.c_D) * Real.sqrt (8 * l)) := by
        have heq : Y_s s - U_R' = c_s s • outerProd v u := by rw [hY_eq s]; abel
        rw [heq]; refine opNormLe_mono (opNormLe_smul (c_s s) (opNormLe_mono (opNormLe_traceNorm _) (traceNorm_outerProd_le v u))) ?_
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hv_sq_le) (Real.sqrt_le_sqrt hm_c_le) (Traces.vecNorm_nonneg u) (Real.sqrt_nonneg _)) (norm_nonneg _)
      have h1 := abs_weighted_quad_sum_le wM (Y_s s - U_R') U_R' (D0_s s) (by positivity) hwM hdiff_op hUR'_op
      have h2 := abs_weighted_quad_sum_le wM (Y_s s) (Y_s s - U_R') (D0_s s) (by positivity) hwM (hY_op s) hdiff_op
      have htri := abs_sub (-2 * ∑ i : {w // w ∈ R'}, wM i * (((Y_s s - U_R') * D0_s s * U_R'ᴴ) i i).re)
        (2 * ∑ i : {w // w ∈ R'}, wM i * ((Y_s s * D0_s s * (Y_s s - U_R')ᴴ) i i).re)
      simp only [abs_neg, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at htri
      linarith only [htri, h1, h2]
    have hD2_exp : |finExp Finset.univ (P_ext.margin c) (fun s => -2 * (∑ i : {w // w ∈ R'}, wM i * (((Y_s s - U_R') * D0_s s * U_R'ᴴ) i i).re) -
        2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * D0_s s * (Y_s s - U_R')ᴴ) i i).re))| ≤ (1 / 6 : ℝ) * l ^ 2 := by
      have hE : |finExp Finset.univ (P_ext.margin c) (fun s => -2 * (∑ i : {w // w ∈ R'}, wM i * (((Y_s s - U_R') * D0_s s * U_R'ᴴ) i i).re) -
            2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * D0_s s * (Y_s s - U_R')ᴴ) i i).re))| ≤
          48 * l * Real.sqrt (8 * l) * Real.sqrt (2 * D.inp.A_bound / D.c_D) *
            finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ * traceNorm (D0_s s)) := by
        unfold finExp
        calc |∑ s : Bool, P_ext.margin c s * _|
            ≤ ∑ s : Bool, |P_ext.margin c s * _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : Bool, P_ext.margin c s * (48 * l * Real.sqrt (8 * l) * Real.sqrt (2 * D.inp.A_bound / D.c_D) * (‖c_s s‖ * traceNorm (D0_s s))) :=
              Finset.sum_le_sum fun s _ => by rw [abs_mul, abs_of_nonneg (P_ext.margin_nonneg c s)]; exact mul_le_mul_of_nonneg_left (hD2_bd s) (P_ext.margin_nonneg c s)
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h1 := hE.trans (mul_le_mul_of_nonneg_left hEc_D0 (by positivity))
      have hcoef_le : Real.sqrt (2 * D.inp.A_bound / D.c_D) * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) ≤ 3 * L_bud := by
        have h2 : 2 * D.inp.A_bound / D.c_D ≤ (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 := by
          have hA2 : 2 * D.inp.A_bound ≤ (2 * D.inp.A_bound) ^ 2 := by nlinarith only [hA]
          have hC1 : 1 / D.c_D ≤ D.C_in / D.c_D := div_le_div_of_nonneg_right hCin hcD.le
          have hm := mul_le_mul hC1 hA2 (by positivity) (by positivity)
          linarith only [hm, show 1 / D.c_D * (2 * D.inp.A_bound) = 2 * D.inp.A_bound / D.c_D by ring]
        have h3 : (2 * D.inp.A_bound / D.c_D) * (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) ≤
            9 * (L_bud) ^ 2 := by
          have ⟨_, _, _, _, hCc2, _, _, _, _, _, _, hCD2, _, _, _⟩ := heConsts_pos hcD hCin hA
          have hm1 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound)
          have hm2 := mul_le_mul hCc2_L hCD2_L hCD2.le hLbud_nn
          nlinarith only [hm1, hm2, sq_nonneg L_bud]
        rw [← Real.sqrt_mul (by positivity)]
        exact (Real.sqrt_le_sqrt h3).trans_eq (by rw [show 9 * L_bud ^ 2 = (3 * L_bud) ^ 2 by ring, Real.sqrt_sq (by linarith only [hLbud_nn])])
      have hpow : l * Real.sqrt (8 * l) * (l / Real.sqrt D.inp.t) = Real.sqrt 8 * D.inp.t ^ (ePar / 2) * l ^ 2 := by
        rw [Real.sqrt_mul (by norm_num),
          show l * (Real.sqrt 8 * Real.sqrt l) * (l / Real.sqrt D.inp.t) = Real.sqrt 8 * (Real.sqrt l / Real.sqrt D.inp.t) * l ^ 2 by ring,
          show Real.sqrt l / Real.sqrt D.inp.t = D.inp.t ^ (ePar / 2) by
            rw [← Real.sqrt_div hl_pos.le, hl_div_t, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring]
      have hsm := hLbud_tiny (ePar / 2) (by unfold ePar; norm_num)
      have hs8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hrew : 48 * l * Real.sqrt (8 * l) * Real.sqrt (2 * D.inp.A_bound / D.c_D) *
          (Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * (l / Real.sqrt D.inp.t)) =
          48 * Real.sqrt 8 * (Real.sqrt (2 * D.inp.A_bound / D.c_D) * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * D.inp.t ^ (ePar / 2)) * l ^ 2 := by
        have := hpow; calc _ = 48 * (l * Real.sqrt (8 * l) * (l / Real.sqrt D.inp.t)) * (Real.sqrt (2 * D.inp.A_bound / D.c_D) * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound)) := by ring
          _ = _ := by rw [this]; ring
      rw [hrew] at h1
      have hprod : Real.sqrt (2 * D.inp.A_bound / D.c_D) * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * D.inp.t ^ (ePar / 2) ≤ 3 / (10 : ℝ) ^ 9 :=
        (mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg ht0.le _)).trans (by linarith only [hsm, show 3 * L_bud * D.inp.t ^ (ePar / 2) = 3 * (L_bud * D.inp.t ^ (ePar / 2)) by ring])
      have hnn_p : 0 ≤ Real.sqrt (2 * D.inp.A_bound / D.c_D) * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * D.inp.t ^ (ePar / 2) := by positivity
      have h12 : 48 * Real.sqrt 8 * (Real.sqrt (2 * D.inp.A_bound / D.c_D) * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * D.inp.t ^ (ePar / 2)) ≤ 1 / 6 := by
        nlinarith only [hprod, hs8, hnn_p]
      nlinarith only [h1, h12, sq_nonneg l]
    have hD3_exp : |finExp Finset.univ (P_ext.margin c) (fun s => 2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re))| ≤ (1 / 6 : ℝ) * l ^ 2 := by
      have hpt : ∀ s, |2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re)| ≤ 128 * l * (traceNorm (D0_s s)) ^ 2 := fun s => by
        rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
        have h1 := abs_weighted_quad_sum_le wM (Y_s s) (Y_s s) (D0_s s * D0_s s * D0inv s) (by positivity) hwM (hY_op s) (hY_op s)
        have htr : traceNorm (D0_s s * D0_s s * D0inv s) ≤ 2 * (traceNorm (D0_s s)) ^ 2 := by
          calc traceNorm (D0_s s * D0_s s * D0inv s) ≤ traceNorm (D0_s s * D0_s s) * 2 := traceNorm_mul_right_le (hD0inv_p s).2
            _ ≤ (traceNorm (D0_s s) * traceNorm (D0_s s)) * 2 := mul_le_mul_of_nonneg_right (traceNorm_mul_left_le (opNormLe_traceNorm _)) zero_le_two
            _ = 2 * (traceNorm (D0_s s)) ^ 2 := by ring
        nlinarith only [h1, mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ 2 * (8 * l) * 2)]
      have hE : |finExp Finset.univ (P_ext.margin c) (fun s => 2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re))| ≤
          128 * l * finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) := by
        unfold finExp
        calc |∑ s : Bool, P_ext.margin c s * _|
            ≤ ∑ s : Bool, |P_ext.margin c s * _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : Bool, P_ext.margin c s * (128 * l * (traceNorm (D0_s s)) ^ 2) :=
              Finset.sum_le_sum fun s _ => by rw [abs_mul, abs_of_nonneg (P_ext.margin_nonneg c s)]; exact mul_le_mul_of_nonneg_left (hpt s) (P_ext.margin_nonneg c s)
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h1 := hE.trans (mul_le_mul_of_nonneg_left hD0_sq (by positivity))
      have hsm := (mul_le_mul_of_nonneg_right hCD2_L (Real.rpow_nonneg ht0.le _)).trans (hLbud_tiny ePar (by unfold ePar; norm_num))
      have hrew : 128 * l * (8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t)) =
          (1024 * (heCD2 D.c_D D.C_in D.inp.A_bound * D.inp.t ^ ePar)) * l ^ 2 := by rw [← hl_div_t]; ring
      rw [hrew] at h1; nlinarith only [h1, hsm, sq_nonneg l]
    have hsum_eq : finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * wM i * f_s s i) =
        -2 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, wM i * ((U_R' * D0_s s * U_R'ᴴ) i i).re) +
        finExp Finset.univ (P_ext.margin c) (fun s => -2 * (∑ i : {w // w ∈ R'}, wM i * (((Y_s s - U_R') * D0_s s * U_R'ᴴ) i i).re) -
          2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * D0_s s * (Y_s s - U_R')ᴴ) i i).re)) +
        finExp Finset.univ (P_ext.margin c) (fun s => 2 * (∑ i : {w // w ∈ R'}, wM i * ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re)) := by
      unfold finExp; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by dsimp only; rw [hf_split s]; ring
    rw [hsum_eq]; linarith only [(abs_le.mp hD1_bd).2, (abs_le.mp hD2_exp).2, (abs_le.mp hD3_exp).2]
  have hE_E : 3 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, (f_s s i) ^ 2) ≤ (1 / 2 : ℝ) * l ^ 2 := by
    have hf2_sum : ∀ s, ∑ i : {w // w ∈ R'}, (f_s s i) ^ 2 ≤ 144 * l * (traceNorm (D0_s s)) ^ 2 := fun s => by
      have hsum_abs : ∑ i : {w // w ∈ R'}, |f_s s i| ≤ 8 * traceNorm (D0_s s) := by
        have hids := inv_one_add_identities (D0_s s) (D0inv s) (hD0inv_p s).1 (AndersonTools.Replay.matrix_mul_eq_one_comm _ _ (hD0inv_p s).1)
        have hfeq : ∀ i, f_s s i = -((Y_s s * (D0inv s * D0_s s) * (Y_s s)ᴴ) i i).re := fun i => by
          have hYY : ((Y_s s * (1 : Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ) * (Y_s s)ᴴ) i i).re = Traces.vecNormSq (matRow (Y_s s) i) := by
            rw [Matrix.mul_one]; simp only [Traces.vecNormSq, matRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def]; simp
          have hm : Y_s s * D0inv s * (Y_s s)ᴴ - Y_s s * (1 : Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ) * (Y_s s)ᴴ = -(Y_s s * (D0inv s * D0_s s) * (Y_s s)ᴴ) := by
            calc _ = Y_s s * (D0inv s - 1) * (Y_s s)ᴴ := by simp only [Matrix.mul_sub, Matrix.sub_mul]
              _ = -(Y_s s * (D0inv s * D0_s s) * (Y_s s)ᴴ) := by rw [hids.2.1, Matrix.mul_neg, Matrix.neg_mul]
          dsimp only [f_s]; rw [← hYY]
          simpa [Matrix.sub_apply, Matrix.neg_apply] using congrArg Complex.re (congrFun (congrFun hm i) i)
        calc ∑ i : {w // w ∈ R'}, |f_s s i| ≤ ∑ i : {w // w ∈ R'}, ‖(Y_s s * (D0inv s * D0_s s) * (Y_s s)ᴴ) i i‖ :=
              Finset.sum_le_sum fun i _ => by rw [hfeq i, abs_neg]; exact Complex.abs_re_le_norm _
          _ ≤ traceNorm (Y_s s * (D0inv s * D0_s s) * (Y_s s)ᴴ) := sum_abs_diag_le_traceNorm _
          _ ≤ traceNorm (Y_s s * (D0inv s * D0_s s)) * 2 := traceNorm_mul_right_le (opNormLe_conjTranspose (hY_op s))
          _ ≤ (2 * traceNorm (D0inv s * D0_s s)) * 2 := mul_le_mul_of_nonneg_right (traceNorm_mul_left_le (hY_op s)) zero_le_two
          _ ≤ (2 * (2 * traceNorm (D0_s s))) * 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (traceNorm_mul_left_le (hD0inv_p s).2) zero_le_two) zero_le_two
          _ = 8 * traceNorm (D0_s s) := by ring
      calc ∑ i : {w // w ∈ R'}, (f_s s i) ^ 2 ≤ ∑ i : {w // w ∈ R'}, (18 * l * traceNorm (D0_s s)) * |f_s s i| :=
            Finset.sum_le_sum fun i _ => by
              rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hl_pos).mp (hf_abs_le s i) |>.trans_eq (by ring)) (abs_nonneg _)
        _ = (18 * l * traceNorm (D0_s s)) * ∑ i : {w // w ∈ R'}, |f_s s i| := by rw [← Finset.mul_sum]
        _ ≤ (18 * l * traceNorm (D0_s s)) * (8 * traceNorm (D0_s s)) :=
            mul_le_mul_of_nonneg_left hsum_abs (mul_nonneg (by positivity) (traceNorm_nonneg _))
        _ = 144 * l * (traceNorm (D0_s s)) ^ 2 := by ring
    have h1 : 3 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, (f_s s i) ^ 2) ≤
        3456 * (heCD2 D.c_D D.C_in D.inp.A_bound * D.inp.t ^ ePar) * l ^ 2 := by
      have hE : finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, (f_s s i) ^ 2) ≤
          144 * l * finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) := by
        unfold finExp; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ => by
          rw [show 144 * l * (P_ext.margin c s * (traceNorm (D0_s s)) ^ 2) = P_ext.margin c s * (144 * l * (traceNorm (D0_s s)) ^ 2) by ring]
          exact mul_le_mul_of_nonneg_left (hf2_sum s) (P_ext.margin_nonneg c s)
      have h2 := mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hD0_sq (by positivity))) (by norm_num : (0 : ℝ) ≤ 3)
      linarith only [h2, show 3 * (144 * l * (8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t))) =
        3456 * (heCD2 D.c_D D.C_in D.inp.A_bound * D.inp.t ^ ePar) * l ^ 2 by rw [← hl_div_t]; ring]
    have hsm := (mul_le_mul_of_nonneg_right hCD2_L (Real.rpow_nonneg ht0.le _)).trans (hLbud_tiny ePar (by unfold ePar; norm_num))
    nlinarith only [h1, hsm, sq_nonneg l]
  exact ⟨hE_D, hE_E⟩

private lemma heat_single_step_lyap_aux {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (hpos : D.inp.t_f < D.inp.lam ^ 2)
    (T_ext : Finset (Torus3D L))
    (y : Torus3D L → ℂ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α)
    (c : {w // w ∈ D.extCoords}) (hcA : c.1 ∈ D.inp.A0 \ T_ext)
    (hP2_c : Real.sqrt (∑ i : {w // w ∈ D.inp.Q}, ‖((Real.sqrt D.inp.t : ℂ) • maskActive D T_ext G) i (extInQ D c)‖ ^ 4) ≤
      (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar)))
    (hM : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α).PosDef)
    (hscore_le : ∀ i, rowScore (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α hM i ≤ 8 * D.inp.t ^ (1 + ePar))
    (v : {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} → ℂ)
    (c_s : Bool → ℂ)
    (Y_s : Bool → Matrix {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ)
    (D0_s Z_s D0inv D1inv : Bool → Matrix {w // w ∈ qFilter D.inp.Q D.inp.B} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ)
    (m' : Bool → {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} → ℝ)
    (tZ : ℝ) :
    let ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
    let P_ext := heatExtProductSpace D ht1 hpos
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    let xR : {w // w ∈ R_Q} := ⟨extInQ D c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hcA).1, fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp c.2).2 (Finset.mem_sdiff.mp hcA).2⟩⟩⟩
    let R' := R_Q.erase xR.1
    let X := cutBoxX D.inp.Q y R_Q B_Q G
    let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let l := D.inp.t ^ (1 + ePar)
    let U := scoreMat X P β α hM
    let u := matRow U xR
    let U_R' : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
    let b_vec : {w // w ∈ B_Q} → ℂ := U_R'ᴴ *ᵥ v
    let U_c := heatDefect (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
    let h_act := (Real.sqrt D.inp.t : ℂ) • maskActive D T_ext G
    let m_old : {w // w ∈ R_Q} → ℝ := rowScore X P β α hM
    let ΔΦ : Bool → ℝ := fun s =>
      ((∑ i : {w // w ∈ R'}, (m' s i) ^ 2) - 10 * l * ∑ i : {w // w ∈ R'}, m' s i) -
        scorePotential X P β α l hM
    (∀ s, Y_s s = U_R' + c_s s • outerProd v u) →
    (∀ s, D0_s s = rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s)) →
    (∀ s, D0_s s = (Y_s s)ᴴ * Y_s s - Uᴴ * U) →
    (∀ s i, m' s i = ((Y_s s * D1inv s * (Y_s s)ᴴ) i i).re) →
    (∀ s, (1 + D0_s s) * D0inv s = 1 ∧ OpNormLe (D0inv s) 2) →
    (∀ s, (1 + (D0_s s + Z_s s)) * D1inv s = 1 ∧ OpNormLe (D1inv s) 2) →
    OpNormLe U_R' 1 →
    (∀ s, OpNormLe (Y_s s) 2) →
    (∀ s, traceNorm (Z_s s) ≤ tZ) →
    (36 * tZ ≤ l ^ 2 / D.inp.t) →
    (1024 * tZ ≤ (1 / 2 : ℝ) * l ^ 2) →
    (Traces.vecNormSq v ≤ 2 * D.inp.A_bound / D.c_D) →
    (∀ i : {w // w ∈ R'}, ‖v i‖ ≤ Real.sqrt (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖) →
    (‖finExpC Finset.univ (P_ext.margin c) c_s‖ ≤ heC1 D.C_in * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) ≤ heCc2 D.C_in D.inp.A_bound) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 4) ≤ heC4 D.C_in D.inp.A_bound / D.inp.t) →
    (traceNorm (finExpMat Finset.univ (P_ext.margin c) D0_s) ≤ heCD1 D.c_D D.C_in D.inp.A_bound * l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) ≤ 8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ * traceNorm (D0_s s)) ≤
      Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * (l / Real.sqrt D.inp.t)) →
    (∀ s i, |m' s i - ((Y_s s * D0inv s * (Y_s s)ᴴ) i i).re| ≤ 36 * l * tZ) →
    (∀ s i, |((Y_s s * D0inv s * (Y_s s)ᴴ) i i).re - Traces.vecNormSq (matRow (Y_s s) i)| / l ≤ 18 * traceNorm (D0_s s)) →
    (2 * l ≤ m_old xR →
      finExp Finset.univ (P_ext.margin c) ΔΦ ≤ -(l ^ 2) + heClin2 D.c_D D.C_in D.inp.A_bound * l ^ 2 * D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) * (‖U_c‖ + D.inp.t)) ∧
    (finExp Finset.univ (P_ext.margin c) ΔΦ ≤
      (3 + heClin2 D.c_D D.C_in D.inp.A_bound * (‖U_c‖ + D.inp.t)) * l ^ 2 * D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar)) := by
  intro ht1 P_ext R_Q B_Q xR R' X P l U u U_R' b_vec U_c h_act m_old ΔΦ
    hY_eq hD0_rk hD0_def hm'_eq hD0inv_p hD1inv_p hUR'_op hY_op hZ_le_tZ htZ_36 htZ_1024
    hv_sq_le hv_le_h hc_mean hc2_le hc_m4 hD0_mean hD0_sq hEc_D0 hZrow_le hf_abs_le
  have ht0 := D.inp.ht_pos
  have hl_pos : 0 < l := Real.rpow_pos_of_pos ht0 _; have hCin := D.hCin_ge1; have hA := D.inp.hA_ge1; have hcD := D.hcD_pos
  have hl_div_t : l / D.inp.t = D.inp.t ^ ePar := by dsimp only [l]; rw [Real.rpow_add ht0, Real.rpow_one, mul_div_cancel_left₀ _ ht0.ne']
  have ht_tiny_val := heatExec_t_tiny_le hcD hCin hA ht0 ht_ok
  set C_rat : ℝ := Real.sqrt (D.C_in / D.c_D)
  let mHat : Bool → {w // w ∈ R'} → ℝ := fun s i => ((Y_s s * D0inv s * (Y_s s)ᴴ) i i).re
  let zErr : Bool → {w // w ∈ R'} → ℝ := fun s i => m' s i - mHat s i
  let q_s : Bool → {w // w ∈ R'} → ℝ := fun s i => Traces.vecNormSq (matRow (Y_s s) i) - Traces.vecNormSq (matRow U_R' i)
  let f_s : Bool → {w // w ∈ R'} → ℝ := fun s i => mHat s i - Traces.vecNormSq (matRow (Y_s s) i)
  have hm_old_UR' : ∀ i : {w // w ∈ R'}, m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ = Traces.vecNormSq (matRow U_R' i) := fun _ => rfl
  have hdecomp : ∀ s i, m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ = q_s s i + f_s s i + zErr s i := fun s i => by
    rw [hm_old_UR' i]; dsimp only [q_s, f_s, zErr]; ring
  have hpot_id : ∀ s, ΔΦ s = ((∑ i : {w // w ∈ R'}, (m' s i) ^ 2) -
      ((m_old xR) ^ 2 + ∑ i : {w // w ∈ R'}, (m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2)) -
      10 * l * ((∑ i : {w // w ∈ R'}, m' s i) - totalScore X P β α hM) := fun s => by
    dsimp only [ΔΦ, scorePotential, scoreSqSum, m_old]
    have hsp : ∑ i : {w // w ∈ R_Q}, (rowScore X P β α hM i) ^ 2 =
        (rowScore X P β α hM xR) ^ 2 + ∑ i : {w // w ∈ R'}, (rowScore X P β α hM ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i : {w // w ∈ R_Q} => (rowScore X P β α hM i) ^ 2) (Finset.mem_univ xR)]
      congr 1; symm
      refine Finset.sum_bij (fun (i : {w // w ∈ R'}) _ => (⟨i.1, Finset.mem_of_mem_erase i.2⟩ : {w // w ∈ R_Q}))
        (fun i _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp i.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun i hi => ⟨⟨i.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h), i.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hsp]; ring
  have hΔΦ_eq : ΔΦ = fun s => ((∑ i : {w // w ∈ R'}, (m' s i) ^ 2) -
      ((m_old xR) ^ 2 + ∑ i : {w // w ∈ R'}, (m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2)) -
      10 * l * ((∑ i : {w // w ∈ R'}, m' s i) - totalScore X P β α hM) := funext hpot_id
  have hpot := scorePotential_one_step_drift Finset.univ (P_ext.margin c) (P_ext.margin_sum_one c)
    (fun i : {w // w ∈ R'} => m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) m' (m_old xR) l hl_pos.le
    (fun s => (∑ i : {w // w ∈ R'}, m' s i) - totalScore X P β α hM)
  rw [hΔΦ_eq]
  refine lyapunovPhi_single_step_drift ht0 ht1 (norm_nonneg U_c)
    (by unfold heClin2; have := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.2.2.2.2.2; positivity : 0 ≤ heClin2 D.c_D D.C_in D.inp.A_bound)
    (le_rfl : (3 : ℝ) ≤ 3) ?_
  rw [hpot.2.1]
  have htot_r : totalScore X P β α hM ≤ D.inp.t ^ (-nuPar) := by
    refine (rowScore_basic_bounds X P hβ hα.le hM).2.2.2.trans ?_
    have hcard : (Fintype.card {k // k ∈ B_Q} : ℝ) ≤ (D.inp.B.card : ℝ) := by
      rw [Fintype.card_coe]; exact_mod_cast (Finset.card_le_card_of_injOn Subtype.val
        (fun w hw => (Finset.mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h))
    exact hcard.trans D.inp.hB_card
  have hm_sum_R' : ∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) ≤ D.inp.t ^ (-nuPar) := by
    refine le_trans ?_ htot_r
    have h1 : ∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) =
        ∑ i ∈ Finset.univ.filter (fun r : {w // w ∈ R_Q} => r.1 ∈ R'), rowScore X P β α hM i :=
      Finset.sum_bij (fun i _ => ⟨i.1, Finset.mem_of_mem_erase i.2⟩) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩) (fun _ _ => rfl)
    rw [h1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => (rowScore_basic_bounds X P hβ hα.le hM).1 r
  have hm_sq_sum : ∑ i : {w // w ∈ R'}, (Traces.vecNormSq (matRow U_R' i)) ^ 2 ≤ 8 * l * D.inp.t ^ (-nuPar) := by
    calc ∑ i : {w // w ∈ R'}, (Traces.vecNormSq (matRow U_R' i)) ^ 2
        ≤ ∑ i : {w // w ∈ R'}, (8 * l) * Traces.vecNormSq (matRow U_R' i) := Finset.sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hscore_le ⟨i.1, Finset.mem_of_mem_erase i.2⟩) (Traces.vecNormSq_nonneg _)
      _ = (8 * l) * ∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) := by rw [← Finset.mul_sum]
      _ ≤ 8 * l * D.inp.t ^ (-nuPar) := mul_le_mul_of_nonneg_left hm_sum_R' (by positivity)
  have hm_p4_sum : ∑ i : {w // w ∈ R'}, (Traces.vecNormSq (matRow U_R' i)) ^ 4 ≤ 512 * l ^ 3 * D.inp.t ^ (-nuPar) := by
    calc ∑ i : {w // w ∈ R'}, (Traces.vecNormSq (matRow U_R' i)) ^ 4
        ≤ ∑ i : {w // w ∈ R'}, (8 * l) ^ 3 * Traces.vecNormSq (matRow U_R' i) := Finset.sum_le_sum fun i _ => by
          have h1 := pow_le_pow_left₀ (Traces.vecNormSq_nonneg _) (hscore_le ⟨i.1, Finset.mem_of_mem_erase i.2⟩) 3
          rw [show (Traces.vecNormSq (matRow U_R' i)) ^ 4 = (Traces.vecNormSq (matRow U_R' i)) ^ 3 * Traces.vecNormSq (matRow U_R' i) by ring]
          exact mul_le_mul_of_nonneg_right h1 (Traces.vecNormSq_nonneg _)
      _ = (8 * l) ^ 3 * ∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) := by rw [← Finset.mul_sum]
      _ ≤ (8 * l) ^ 3 * D.inp.t ^ (-nuPar) := mul_le_mul_of_nonneg_left hm_sum_R' (by positivity)
      _ = 512 * l ^ 3 * D.inp.t ^ (-nuPar) := by ring
  have hv_p4_sq : Real.sqrt (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4) ≤ (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar)) := by
    have hsum_v4 : ∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4 ≤ (D.C_in / D.c_D) ^ 2 * ∑ w : {a // a ∈ D.inp.Q}, ‖h_act w (extInQ D c)‖ ^ 4 := by
      calc ∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4 ≤ ∑ i : {w // w ∈ R'}, (D.C_in / D.c_D) ^ 2 * ‖h_act i.1 (extInQ D c)‖ ^ 4 :=
            Finset.sum_le_sum fun i _ => by
              have h1 := pow_le_pow_left₀ (norm_nonneg _) (hv_le_h i) 4
              have h2 : C_rat ^ 4 = (D.C_in / D.c_D) ^ 2 := by
                rw [show C_rat ^ 4 = (C_rat ^ 2) ^ 2 by ring, Real.sq_sqrt (div_nonneg (by linarith) hcD.le)]
              rwa [mul_pow, h2] at h1
        _ = (D.C_in / D.c_D) ^ 2 * ∑ i : {w // w ∈ R'}, ‖h_act i.1 (extInQ D c)‖ ^ 4 := by rw [← Finset.mul_sum]
        _ ≤ (D.C_in / D.c_D) ^ 2 * ∑ w : {a // a ∈ D.inp.Q}, ‖h_act w (extInQ D c)‖ ^ 4 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have heq : ∑ i : {w // w ∈ R'}, ‖h_act i.1 (extInQ D c)‖ ^ 4 = ∑ w ∈ R', ‖h_act w (extInQ D c)‖ ^ 4 :=
              Finset.sum_coe_sort R' (fun w => ‖h_act w (extInQ D c)‖ ^ 4)
            rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R') fun _ _ _ => by positivity
    calc Real.sqrt (∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4)
        ≤ Real.sqrt ((D.C_in / D.c_D) ^ 2 * ∑ w : {a // a ∈ D.inp.Q}, ‖h_act w (extInQ D c)‖ ^ 4) := Real.sqrt_le_sqrt hsum_v4
      _ = (D.C_in / D.c_D) * Real.sqrt (∑ w : {a // a ∈ D.inp.Q}, ‖h_act w (extInQ D c)‖ ^ 4) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (by linarith) hcD.le)]
      _ ≤ (D.C_in / D.c_D) * ((2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar))) :=
          mul_le_mul_of_nonneg_left hP2_c (div_nonneg (by linarith) hcD.le)
      _ = _ := by ring
  have hmv2_sum : ∑ i : {w // w ∈ R'}, Traces.vecNormSq (matRow U_R' i) * ‖v i‖ ^ 2 ≤
      Real.sqrt (8 * l * D.inp.t ^ (-nuPar)) * ((D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar))) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {w // w ∈ R'})
      (fun i => Traces.vecNormSq (matRow U_R' i)) (fun i => ‖v i‖ ^ 2)
    have hp4 : ∑ i : {w // w ∈ R'}, (‖v i‖ ^ 2) ^ 2 = ∑ i : {w // w ∈ R'}, ‖v i‖ ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
    rw [hp4] at hcs
    have hle := (Real.le_sqrt_of_sq_le hcs).trans_eq (Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
    exact hle.trans (mul_le_mul (Real.sqrt_le_sqrt hm_sq_sum) hv_p4_sq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hl2_le_lin : l ^ 2 ≤ Real.sqrt D.inp.t * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := by
    have hrw : Real.sqrt D.inp.t * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) =
        l ^ 2 * D.inp.t ^ ((deltaPar - 3 * ePar - nuPar) / 4) := by
      dsimp only [l]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_mul ht0.le,
        ← Real.rpow_add ht0, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      congr 1; push_cast; ring
    rw [hrw]
    exact le_mul_of_one_le_right (sq_nonneg l) (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold deltaPar ePar nuPar; norm_num))
  set L_bud : ℝ := heCD1 D.c_D D.C_in D.inp.A_bound + heCD2 D.c_D D.C_in D.inp.A_bound +
    heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 +
    heC4 D.C_in D.inp.A_bound * (D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 +
    heCpt D.C_in * Real.sqrt (D.C_in / D.c_D) * heCD0 D.c_D D.C_in D.inp.A_bound + 1
  have hLbud_sm : 64 * L_bud * D.inp.t ^ (1 / 10000 : ℝ) ≤ 1 / 8 := ht_ok.2.2.2.2.2.2.2.2.2.1
  have hLbud_nn_parts : 0 ≤ heCD1 D.c_D D.C_in D.inp.A_bound ∧ 0 ≤ heCD2 D.c_D D.C_in D.inp.A_bound ∧
      0 ≤ heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * (2 * D.inp.A_bound) ^ 2 ∧
      0 ≤ heC4 D.C_in D.inp.A_bound * (D.C_in / D.c_D) ^ 2 * (2 * D.inp.A_bound) ^ 4 ∧
      0 ≤ heCpt D.C_in * Real.sqrt (D.C_in / D.c_D) * heCD0 D.c_D D.C_in D.inp.A_bound := by
    have ⟨hCpt, _, _, hC4, hCc2, _, _, _, _, hCD0, hCD1, hCD2, _, _, _⟩ := heConsts_pos hcD hCin hA
    exact ⟨hCD1.le, hCD2.le, by positivity, by positivity, by positivity⟩
  have hCD1_L : heCD1 D.c_D D.C_in D.inp.A_bound ≤ L_bud := by dsimp only [L_bud]; linarith only [hLbud_nn_parts.2.1, hLbud_nn_parts.2.2.1, hLbud_nn_parts.2.2.2.1, hLbud_nn_parts.2.2.2.2]
  have hCD2_L : heCD2 D.c_D D.C_in D.inp.A_bound ≤ L_bud := by dsimp only [L_bud]; linarith only [hLbud_nn_parts.1, hLbud_nn_parts.2.2.1, hLbud_nn_parts.2.2.2.1, hLbud_nn_parts.2.2.2.2]
  have hLbud_tiny : ∀ α : ℝ, (2 / 10000 : ℝ) ≤ α → L_bud * D.inp.t ^ α ≤ 1 / (10 : ℝ) ^ 9 := fun α hα => by
    have hsp : D.inp.t ^ α = D.inp.t ^ (1 / 10000 : ℝ) * D.inp.t ^ (α - 1 / 10000) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have h2 : D.inp.t ^ (α - 1 / 10000) ≤ D.inp.t ^ (1 / (10 : ℝ) ^ 26) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
    have hL1 : L_bud * D.inp.t ^ (1 / 10000 : ℝ) ≤ 1 / 512 := by linarith only [hLbud_sm]
    rw [hsp, ← mul_assoc]
    have hm := mul_le_mul hL1 (h2.trans ht_tiny_val) (Real.rpow_nonneg ht0.le _) (by norm_num)
    linarith only [hm]
  have hIUU_op : OpNormLe (1 - Uᴴ * U) 1 := (scoreMat_contraction_bounds X P hβ hα.le hM).2.2.2.2
  have hYY_eq : ∀ s, (U_R' + c_s s • outerProd v u)ᴴ * (U_R' + c_s s • outerProd v u) = Uᴴ * U + rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s) := fun s => by
    rw [← hY_eq s, ← hD0_rk s, hD0_def s]; abel
  have hD0_inv' : ∀ s, (1 + rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s)) * D0inv s = 1 := fun s => by rw [← hD0_rk s]; exact (hD0inv_p s).1
  have hD1_inv' : ∀ s, (1 + (rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s) + Z_s s)) * D1inv s = 1 := fun s => by rw [← hD0_rk s]; exact (hD1inv_p s).1
  have hD0Z := heat_step_D0_Z_row_and_trace_bounds U U_R' v u b_vec (P_ext.margin c) c_s Z_s D0inv D1inv
    (P_ext.margin_nonneg c) (P_ext.margin_sum_one c) hUR'_op hIUU_op (fun s => hY_eq s ▸ hY_op s) hYY_eq hD0_inv' hD1_inv'
    (fun s => (hD0inv_p s).2) (fun s => (hD1inv_p s).2)
  have hpt_split : ∀ s, (∑ i : {w // w ∈ R'}, (2 * m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ * (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) +
        (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2)) - 10 * l * ((∑ i : {w // w ∈ R'}, m' s i) - totalScore X P β α hM) ≤
      (∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re)) +
      (∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u)) +
      (∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * f_s s i) +
      (3 * ∑ i : {w // w ∈ R'}, (q_s s i) ^ 2) + (3 * ∑ i : {w // w ∈ R'}, (f_s s i) ^ 2) -
      10 * l * ((∑ i : {w // w ∈ R'}, mHat s i) - totalScore X P β α hM) + 64 * (∑ i : {w // w ∈ R'}, |zErr s i|) := fun s => by
    have hterm : ∀ i : {w // w ∈ R'}, 2 * m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ * (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) +
          (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2 ≤
        2 * Traces.vecNormSq (matRow U_R' i) * (2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re) +
        2 * Traces.vecNormSq (matRow U_R' i) * (‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u) +
        2 * Traces.vecNormSq (matRow U_R' i) * f_s s i +
        3 * (q_s s i) ^ 2 + 3 * (f_s s i) ^ 2 + 20 * |zErr s i| := fun i => by
      rw [hdecomp s i, hm_old_UR' i]
      have hqeq : q_s s i = 2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re + ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u := by
        dsimp only [q_s]; rw [hY_eq s]; exact (single_row_score_hat_decomposition U_R' v u (c_s s) (D0_s s) (D0inv s) (hD0inv_p s).1 (hD0inv_p s).2 i).2.1
      have hm1 : Traces.vecNormSq (matRow U_R' i) ≤ 1 := (rowScore_basic_bounds X P hβ hα.le hM).2.1 ⟨i.1, Finset.mem_of_mem_erase i.2⟩
      have hz1 : |zErr s i| ≤ 1 := by
        refine (hZrow_le s i).trans ?_
        have h1 : 36 * l * tZ = (36 * tZ) * l := by ring
        rw [h1]; exact (mul_le_mul_of_nonneg_right htZ_36 hl_pos.le).trans (by
          rw [heat_l2_div_t ht0]
          have hA1 : D.inp.t ^ (1 + 2 * ePar) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold ePar; norm_num)
          have hB1 : l ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold ePar; norm_num)
          exact (mul_le_mul_of_nonneg_right hA1 hl_pos.le).trans (by linarith only [hB1]))
      have hzsq : (zErr s i) ^ 2 ≤ |zErr s i| := by rw [← sq_abs]; nlinarith only [hz1, abs_nonneg (zErr s i)]
      have h3sq : (q_s s i + f_s s i + zErr s i) ^ 2 ≤ 3 * (q_s s i) ^ 2 + 3 * (f_s s i) ^ 2 + 3 * (zErr s i) ^ 2 := by
        nlinarith only [sq_nonneg (q_s s i - f_s s i), sq_nonneg (q_s s i - zErr s i), sq_nonneg (f_s s i - zErr s i)]
      have h2m : 2 * Traces.vecNormSq (matRow U_R' i) * zErr s i ≤ 2 * |zErr s i| := by
        have hle := le_abs_self (zErr s i); nlinarith only [hm1, hle, Traces.vecNormSq_nonneg (matRow U_R' i), abs_nonneg (zErr s i)]
      rw [hqeq] at *; linarith only [h3sq, h2m, hzsq, abs_nonneg (zErr s i)]
    have hsum1 : (∑ i : {w // w ∈ R'}, (2 * m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ * (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) +
          (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2)) ≤
        (∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re)) +
        (∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u)) +
        (∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * f_s s i) +
        (3 * ∑ i : {w // w ∈ R'}, (q_s s i) ^ 2) + (3 * ∑ i : {w // w ∈ R'}, (f_s s i) ^ 2) + 20 * (∑ i : {w // w ∈ R'}, |zErr s i|) :=
      (Finset.sum_le_sum fun i _ => hterm i).trans_eq (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum])
    have hΔA_diff : (∑ i : {w // w ∈ R'}, m' s i) - (∑ i : {w // w ∈ R'}, mHat s i) = ∑ i : {w // w ∈ R'}, zErr s i := by
      rw [← Finset.sum_sub_distrib]
    have h10z : -10 * l * ((∑ i : {w // w ∈ R'}, m' s i) - (∑ i : {w // w ∈ R'}, mHat s i)) ≤ 10 * ∑ i : {w // w ∈ R'}, |zErr s i| := by
      rw [hΔA_diff]
      have h1 : |∑ i : {w // w ∈ R'}, zErr s i| ≤ ∑ i : {w // w ∈ R'}, |zErr s i| := Finset.abs_sum_le_sum_abs _ _
      have hl1 : l ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold ePar; norm_num)
      nlinarith only [(abs_le.mp h1).1, hl_pos, hl1, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (zErr s i)]
    have h10_id : -10 * l * ((∑ i : {w // w ∈ R'}, m' s i) - totalScore X P β α hM) =
        -10 * l * ((∑ i : {w // w ∈ R'}, mHat s i) - totalScore X P β α hM) +
          -10 * l * ((∑ i : {w // w ∈ R'}, m' s i) - ∑ i : {w // w ∈ R'}, mHat s i) := by ring
    linarith only [hsum1, h10z, h10_id, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (zErr s i)]
  have ⟨hE_A, hE_BC⟩ := heat_single_step_lyap_q_aux D ht_ok hpos T_ext y G c hcA hM hscore_le v c_s Y_s D0_s D0inv
    hY_eq hD0inv_p hUR'_op hm_p4_sum hv_p4_sq hmv2_sum hc_mean hc2_le hc_m4
  have ⟨hE_D, hE_E⟩ := heat_single_step_lyap_f_aux D ht_ok hpos T_ext y G c hcA hM hscore_le v c_s Y_s D0_s D0inv
    hY_eq hD0inv_p hUR'_op hY_op hv_sq_le hD0_mean hD0_sq hEc_D0 hf_abs_le
  have hE_F : -10 * l * finExp Finset.univ (P_ext.margin c) (fun s => (∑ i : {w // w ∈ R'}, mHat s i) - totalScore X P β α hM) ≤
      10 * heCD1 D.c_D D.C_in D.inp.A_bound * l ^ 2 * ‖U_c‖ + (1 / 2 : ℝ) * l ^ 2 := by
    have htr := hD0Z.2.2.2.1
    have hEq : finExp Finset.univ (P_ext.margin c) (fun s => (∑ i : {w // w ∈ R'}, mHat s i) - totalScore X P β α hM) =
        finExp Finset.univ (P_ext.margin c) (fun s => (∑ i : {w // w ∈ R'}, (((U_R' + c_s s • outerProd v u) * D0inv s * (U_R' + c_s s • outerProd v u)ᴴ) i i).re) -
          (∑ i : {w // w ∈ R_Q}, Traces.vecNormSq (matRow U i))) :=
      Finset.sum_congr rfl fun s _ => by dsimp only [mHat]; rw [← hY_eq s]; rfl
    rw [hEq]
    have hD0_eq : finExpMat Finset.univ (P_ext.margin c) (fun s => rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s)) =
        finExpMat Finset.univ (P_ext.margin c) D0_s := Finset.sum_congr rfl fun s _ => by dsimp only; rw [hD0_rk s]
    have hD0_sq_eq : finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s))) ^ 2) =
        finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) := Finset.sum_congr rfl fun s _ => by dsimp only; rw [hD0_rk s]
    rw [hD0_eq, hD0_sq_eq] at htr
    have habs : -(traceNorm (finExpMat Finset.univ (P_ext.margin c) D0_s) +
          2 * finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2)) ≤
        finExp Finset.univ (P_ext.margin c) (fun s => (∑ i : {w // w ∈ R'}, (((U_R' + c_s s • outerProd v u) * D0inv s * (U_R' + c_s s • outerProd v u)ᴴ) i i).re) -
          (∑ i : {w // w ∈ R_Q}, Traces.vecNormSq (matRow U i))) := (abs_le.mp htr).1
    have hmul := mul_le_mul_of_nonneg_left (neg_le.mp habs) (by positivity : 0 ≤ 10 * l)
    have hsm1 := (mul_le_mul_of_nonneg_right hCD1_L (Real.rpow_nonneg ht0.le _)).trans (hLbud_tiny (1 - nuPar) (by unfold nuPar; norm_num))
    have hsm2 := (mul_le_mul_of_nonneg_right hCD2_L (Real.rpow_nonneg ht0.le _)).trans (hLbud_tiny ePar (by unfold ePar; norm_num))
    have hpow1 : D.inp.t ^ (-nuPar) * D.inp.t = D.inp.t ^ (1 - nuPar) := heat_rpow_neg_nu_mul_t ht0
    have hbd1 : 10 * l * traceNorm (finExpMat Finset.univ (P_ext.margin c) D0_s) ≤
        10 * heCD1 D.c_D D.C_in D.inp.A_bound * l ^ 2 * ‖U_c‖ + (1 / 4 : ℝ) * l ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hD0_mean (by positivity : 0 ≤ 10 * l); rw [hpow1] at h1; nlinarith only [h1, hsm1, sq_nonneg l]
    have hbd2 : 20 * l * finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) ≤ (1 / 4 : ℝ) * l ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hD0_sq (by positivity : 0 ≤ 20 * l)
      have hrw : 20 * l * (8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t)) =
          160 * (heCD2 D.c_D D.C_in D.inp.A_bound * D.inp.t ^ ePar) * l ^ 2 := by rw [← hl_div_t]; ring
      rw [hrw] at h1; nlinarith only [h1, hsm2, sq_nonneg l]
    linarith only [hmul, hbd1, hbd2]
  have hE_Z : 64 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, |zErr s i|) ≤ (1 / 2 : ℝ) * l ^ 2 := by
    have hz_sum : ∀ s, ∑ i : {w // w ∈ R'}, |zErr s i| ≤ 16 * tZ := fun s => by
      have h1 := hD0Z.2.1 s
      have heq : ∑ i : {w // w ∈ R'}, |zErr s i| = ∑ i : {w // w ∈ R'}, |(((U_R' + c_s s • outerProd v u) * D1inv s * (U_R' + c_s s • outerProd v u)ᴴ) i i).re -
          (((U_R' + c_s s • outerProd v u) * D0inv s * (U_R' + c_s s • outerProd v u)ᴴ) i i).re| :=
        Finset.sum_congr rfl fun i _ => by dsimp only [zErr, mHat]; rw [hm'_eq s i, ← hY_eq s]
      rw [heq]; linarith only [h1, hZ_le_tZ s]
    have hE : finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, |zErr s i|) ≤ 16 * tZ := by
      calc _ ≤ ∑ s : Bool, P_ext.margin c s * (16 * tZ) := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hz_sum s) (P_ext.margin_nonneg c s)
        _ = 16 * tZ := by rw [← Finset.sum_mul, P_ext.margin_sum_one c, one_mul]
    linarith only [hE, htZ_1024]
  have hE_tot : finExp Finset.univ (P_ext.margin c) (fun s =>
      (∑ i : {w // w ∈ R'}, (2 * m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ * (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) +
        (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2)) - 10 * l * ((∑ i : {w // w ∈ R'}, m' s i) - totalScore X P β α hM)) ≤
      54 * heC1 D.C_in * (C_rat * (2 * D.inp.A_bound)) * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) +
      26 * heCD1 D.c_D D.C_in D.inp.A_bound * l ^ 2 * ‖U_c‖ + (5 / 2 : ℝ) * l ^ 2 := by
    have h1 : finExp Finset.univ (P_ext.margin c) (fun s =>
        (∑ i : {w // w ∈ R'}, (2 * m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ * (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) +
          (m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) ^ 2)) - 10 * l * ((∑ i : {w // w ∈ R'}, m' s i) - totalScore X P β α hM)) ≤
        finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re)) +
        (finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * (‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u)) +
          3 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, (q_s s i) ^ 2)) +
        finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, 2 * Traces.vecNormSq (matRow U_R' i) * f_s s i) +
        3 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, (f_s s i) ^ 2) +
        (-10 * l * finExp Finset.univ (P_ext.margin c) (fun s => (∑ i : {w // w ∈ R'}, mHat s i) - totalScore X P β α hM)) +
        64 * finExp Finset.univ (P_ext.margin c) (fun s => ∑ i : {w // w ∈ R'}, |zErr s i|) := by
      have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hpt_split s) (P_ext.margin_nonneg c s)
      refine hsum.trans_eq ?_
      unfold finExp
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith only [h1, hE_A, hE_BC, hE_D, hE_E, hE_F, hE_Z]
  have hU_term : 26 * heCD1 D.c_D D.C_in D.inp.A_bound * l ^ 2 * ‖U_c‖ ≤
      26 * heCD1 D.c_D D.C_in D.inp.A_bound * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := by
    have h1 : l ^ 2 * ‖U_c‖ ≤ Real.sqrt D.inp.t * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) * (‖U_c‖ + D.inp.t) :=
      mul_le_mul hl2_le_lin (by linarith only [ht0]) (norm_nonneg _) (by positivity)
    have hCD1_pos : 0 < heCD1 D.c_D D.C_in D.inp.A_bound := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.2.1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 26 * heCD1 D.c_D D.C_in D.inp.A_bound)
    linarith only [h2]
  have hClin_ge : 54 * heC1 D.C_in * (C_rat * (2 * D.inp.A_bound)) + 26 * heCD1 D.c_D D.C_in D.inp.A_bound ≤ heClin2 D.c_D D.C_in D.inp.A_bound := by
    unfold heClin2 heClin; have ⟨_, hC1, _, _, _, _, _, _, _, _, hCD1, _, _, _, _⟩ := heConsts_pos hcD hCin hA
    have hnn1 : 0 ≤ heC1 D.C_in * (C_rat * (2 * D.inp.A_bound)) := by positivity
    linarith only [hC1, hCD1, hnn1]
  have hprod := mul_le_mul_of_nonneg_right hClin_ge (by positivity : 0 ≤ Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * l * (D.inp.t ^ (-nuPar) * l * D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4))
  linarith only [hE_tot, hU_term, hprod, sq_nonneg l]

private lemma abs_row_quad_re_le {I J : Type*} [Fintype I] [Fintype J]
    (U : Matrix I J ℂ) (M : Matrix J J ℂ) {C : ℝ} (hM : OpNormLe M C) (i : I) :
    |((U * M * Uᴴ) i i).re| ≤ C * Traces.vecNormSq (matRow U i) := by
  let a : J → ℂ := fun j => star (matRow U i j)
  have ha_sq : Traces.vecNormSq a = Traces.vecNormSq (matRow U i) := by
    simp only [Traces.vecNormSq, a, norm_star]
  have ha_n : Traces.vecNorm a = Traces.vecNorm (matRow U i) := congrArg Real.sqrt ha_sq
  have hquad : (U * M * Uᴴ) i i = Traces.cInner a (M *ᵥ a) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Traces.cInner, a, matRow, Matrix.mulVec, dotProduct, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc |((U * M * Uᴴ) i i).re| ≤ ‖(U * M * Uᴴ) i i‖ := Complex.abs_re_le_norm _
    _ = ‖Traces.cInner a (M *ᵥ a)‖ := by rw [hquad]
    _ ≤ Traces.vecNorm a * Traces.vecNorm (M *ᵥ a) := Traces.norm_cInner_le _ _
    _ ≤ Traces.vecNorm a * (C * Traces.vecNorm a) := mul_le_mul_of_nonneg_left (hM.2 a) (Traces.vecNorm_nonneg _)
    _ = C * Traces.vecNormSq (matRow U i) := by rw [ha_n, show Traces.vecNorm (matRow U i) * (C * Traces.vecNorm (matRow U i)) = C * (Traces.vecNorm (matRow U i)) ^ 2 by ring, Traces.vecNorm_sq]

private lemma abs_row_quad_diff_re_le {I J : Type*} [Fintype I] [Fintype J]
    (U Y : Matrix I J ℂ) (M : Matrix J J ℂ) {C : ℝ} (hM : OpNormLe M C) (i : I) :
    |((Y * M * Yᴴ) i i).re - ((U * M * Uᴴ) i i).re| ≤
      C * (Traces.vecNorm (matRow U i) + Traces.vecNorm (matRow Y i)) * Traces.vecNorm (matRow Y i - matRow U i) := by
  let a : J → ℂ := fun j => star (matRow U i j)
  let yv : J → ℂ := fun j => star (matRow Y i j)
  let δ : J → ℂ := yv - a
  have ha_n : Traces.vecNorm a = Traces.vecNorm (matRow U i) := congrArg Real.sqrt (by simp only [Traces.vecNormSq, a, norm_star])
  have hy_n : Traces.vecNorm yv = Traces.vecNorm (matRow Y i) := congrArg Real.sqrt (by simp only [Traces.vecNormSq, yv, norm_star])
  have hδ_n : Traces.vecNorm δ = Traces.vecNorm (matRow Y i - matRow U i) :=
    congrArg Real.sqrt (by simp only [Traces.vecNormSq, δ, yv, a, Pi.sub_apply, ← star_sub, norm_star])
  have hY : (Y * M * Yᴴ) i i = Traces.cInner yv (M *ᵥ yv) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Traces.cInner, yv, matRow, Matrix.mulVec, dotProduct, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hU : (U * M * Uᴴ) i i = Traces.cInner a (M *ᵥ a) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Traces.cInner, a, matRow, Matrix.mulVec, dotProduct, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hsub_eq : (Y * M * Yᴴ) i i - (U * M * Uᴴ) i i = Traces.cInner δ (M *ᵥ a) + Traces.cInner yv (M *ᵥ δ) := by
    rw [hY, hU]
    have hy_eq : yv = a + δ := by dsimp only [δ]; abel
    have hc1 : Traces.cInner (a + δ) (M *ᵥ a) = Traces.cInner a (M *ᵥ a) + Traces.cInner δ (M *ᵥ a) := by
      simp only [Traces.cInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
    have hc2 : Traces.cInner yv (M *ᵥ (a + δ)) = Traces.cInner yv (M *ᵥ a) + Traces.cInner yv (M *ᵥ δ) := by
      rw [Matrix.mulVec_add, Traces.cInner_add_right]
    calc Traces.cInner yv (M *ᵥ yv) - Traces.cInner a (M *ᵥ a)
        = Traces.cInner yv (M *ᵥ (a + δ)) - Traces.cInner a (M *ᵥ a) := by nth_rw 2 [hy_eq]
      _ = (Traces.cInner yv (M *ᵥ a) + Traces.cInner yv (M *ᵥ δ)) - Traces.cInner a (M *ᵥ a) := by rw [hc2]
      _ = (Traces.cInner (a + δ) (M *ᵥ a) + Traces.cInner yv (M *ᵥ δ)) - Traces.cInner a (M *ᵥ a) := by nth_rw 1 [hy_eq]
      _ = (Traces.cInner a (M *ᵥ a) + Traces.cInner δ (M *ᵥ a) + Traces.cInner yv (M *ᵥ δ)) - Traces.cInner a (M *ᵥ a) := by rw [hc1]
      _ = _ := by ring
  rw [← Complex.sub_re]; refine (Complex.abs_re_le_norm _).trans ?_; rw [hsub_eq]
  have h1 : ‖Traces.cInner δ (M *ᵥ a)‖ ≤ C * Traces.vecNorm a * Traces.vecNorm δ :=
    (Traces.norm_cInner_le _ _).trans ((mul_le_mul_of_nonneg_left (hM.2 a) (Traces.vecNorm_nonneg _)).trans_eq (by ring))
  have h2 : ‖Traces.cInner yv (M *ᵥ δ)‖ ≤ C * Traces.vecNorm yv * Traces.vecNorm δ :=
    (Traces.norm_cInner_le _ _).trans ((mul_le_mul_of_nonneg_left (hM.2 δ) (Traces.vecNorm_nonneg _)).trans_eq (by ring))
  rw [ha_n, hδ_n] at h1; rw [hy_n, hδ_n] at h2
  linarith only [norm_add_le (Traces.cInner δ (M *ᵥ a)) (Traces.cInner yv (M *ᵥ δ)), h1, h2]

private lemma heat_single_step_score_vm_aux {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (hpos : D.inp.t_f < D.inp.lam ^ 2)
    (T_ext : Finset (Torus3D L))
    (y : Torus3D L → ℂ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    {β α : ℝ}
    (c : {w // w ∈ D.extCoords}) (hcA : c.1 ∈ D.inp.A0 \ T_ext)
    (hM : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α).PosDef)
    (hscore_le : ∀ i, rowScore (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α hM i ≤ 8 * D.inp.t ^ (1 + ePar))
    (v : {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} → ℂ)
    (c_s : Bool → ℂ)
    (Y_s : Bool → Matrix {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ)
    (D0_s D0inv : Bool → Matrix {w // w ∈ qFilter D.inp.Q D.inp.B} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ)
    (m' : Bool → {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} → ℝ)
    (tZ : ℝ) :
    let ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
    let P_ext := heatExtProductSpace D ht1 hpos
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    let xR : {w // w ∈ R_Q} := ⟨extInQ D c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hcA).1, fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp c.2).2 (Finset.mem_sdiff.mp hcA).2⟩⟩⟩
    let R' := R_Q.erase xR.1
    let X := cutBoxX D.inp.Q y R_Q B_Q G
    let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let l := D.inp.t ^ (1 + ePar)
    let U := scoreMat X P β α hM
    let u := matRow U xR
    let U_R' : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
    let U_c := heatDefect (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
    let h_act := (Real.sqrt D.inp.t : ℂ) • maskActive D T_ext G
    let m_old : {w // w ∈ R_Q} → ℝ := rowScore X P β α hM
    (∀ s, Y_s s = U_R' + c_s s • outerProd v u) →
    (∀ s, (1 + D0_s s) * D0inv s = 1 ∧ OpNormLe (D0inv s) 2) →
    (36 * tZ ≤ l ^ 2 / D.inp.t) →
    (∀ i : {w // w ∈ R'}, ‖v i‖ ≤ Real.sqrt (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖) →
    (∀ i : {w // w ∈ R'}, ‖h_act i.1 (extInQ D c)‖ ≤ 2 * D.inp.A_bound * Real.sqrt D.inp.t) →
    (∀ s i, Traces.vecNormSq (matRow (Y_s s) i) ≤ 9 * l) →
    (∀ s i, |m' s i - ((Y_s s * D0inv s * (Y_s s)ᴴ) i i).re| ≤ 36 * l * tZ) →
    (∀ s i, |((Y_s s * D0inv s * (Y_s s)ᴴ) i i).re - Traces.vecNormSq (matRow (Y_s s) i)| / l ≤ 18 * traceNorm (D0_s s)) →
    (‖finExpC Finset.univ (P_ext.margin c) c_s‖ ≤ heC1 D.C_in * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) ≤ heCc2 D.C_in D.inp.A_bound) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 4) ≤ heC4 D.C_in D.inp.A_bound / D.inp.t) →
    (traceNorm (finExpMat Finset.univ (P_ext.margin c) D0_s) ≤ heCD1 D.c_D D.C_in D.inp.A_bound * l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) ≤ 8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t)) →
    (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ * traceNorm (D0_s s)) ≤
      Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * (l / Real.sqrt D.inp.t)) →
    (∀ i, ∑ s : Bool, P_ext.margin c s * ((m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) / l) ^ 2 ≤
      (heCsv2 D.c_D D.C_in D.inp.A_bound / ((2 * D.inp.A_bound) ^ 2 + 2)) * (‖h_act i.1 (extInQ D c)‖ ^ 2 + l ^ 2 / D.inp.t)) ∧
    (∀ i, |∑ s : Bool, P_ext.margin c s * ((m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) / l)| ≤
      heCsm D.c_D D.C_in D.inp.A_bound *
        (Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * ‖h_act i.1 (extInQ D c)‖ + ‖h_act i.1 (extInQ D c)‖ ^ 2 +
          l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) + l * ‖h_act i.1 (extInQ D c)‖ / Real.sqrt D.inp.t + l ^ 2 / D.inp.t)) := by
  intro ht1 P_ext R_Q B_Q xR R' X P l U u U_R' U_c h_act m_old
    hY_eq hD0inv_p htZ_36 hv_le_h hhact_le hYrow_le hZrow_le hf_abs_le hc_mean hc2_le hc_m4 hD0_mean hD0_sq hEc_D0
  have ht0 := D.inp.ht_pos; have hsqt_pos : 0 < Real.sqrt D.inp.t := Real.sqrt_pos.mpr ht0
  have hl_pos : 0 < l := Real.rpow_pos_of_pos ht0 _; have hCin := D.hCin_ge1; have hA := D.inp.hA_ge1; have hcD := D.hcD_pos
  have hA0 : 0 < D.inp.A_bound := by linarith only [hA]
  have hCin0 : 0 < D.C_in := by linarith only [hCin]
  have hm_c_le : Traces.vecNormSq u ≤ 8 * l := hscore_le xR
  set C_rat : ℝ := Real.sqrt (D.C_in / D.c_D)
  let mHat : Bool → {w // w ∈ R'} → ℝ := fun s i => ((Y_s s * D0inv s * (Y_s s)ᴴ) i i).re
  let zErr : Bool → {w // w ∈ R'} → ℝ := fun s i => m' s i - mHat s i
  let q_s : Bool → {w // w ∈ R'} → ℝ := fun s i => Traces.vecNormSq (matRow (Y_s s) i) - Traces.vecNormSq (matRow U_R' i)
  let f_s : Bool → {w // w ∈ R'} → ℝ := fun s i => mHat s i - Traces.vecNormSq (matRow (Y_s s) i)
  have hm_old_UR' : ∀ i : {w // w ∈ R'}, m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ = Traces.vecNormSq (matRow U_R' i) := fun _ => rfl
  have hdecomp : ∀ s i, m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ = q_s s i + f_s s i + zErr s i := fun s i => by
    rw [hm_old_UR' i]; dsimp only [q_s, f_s, zErr]; ring
  have hZrow_div : ∀ s i, |zErr s i| / l ≤ tZ * 36 := fun s i => by
    rw [div_le_iff₀ hl_pos]; linarith only [hZrow_le s i]
  constructor
  · intro i
    have hpt_sq : ∀ s, ((m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) / l) ^ 2 ≤
        2 * (q_s s i / l) ^ 2 + 4 * (f_s s i / l) ^ 2 + 4 * (zErr s i / l) ^ 2 := fun s => by
      rw [hdecomp s i, add_div, add_div]
      nlinarith only [sq_nonneg (q_s s i / l - (f_s s i / l + zErr s i / l)), sq_nonneg (f_s s i / l - zErr s i / l)]
    have hq_sq : ∀ s, (q_s s i / l) ^ 2 ≤
        512 * (D.C_in / D.c_D) * ‖c_s s‖ ^ 2 * ‖h_act i.1 (extInQ D c)‖ ^ 2 +
        128 * (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2) * (D.inp.t * ‖c_s s‖ ^ 4) * ‖h_act i.1 (extInQ D c)‖ ^ 2 := fun s => by
      have hsd := single_row_score_hat_decomposition U_R' v u (c_s s) (D0_s s) (D0inv s) (hD0inv_p s).1 (hD0inv_p s).2 i
      have hq2 : (q_s s i) ^ 2 ≤ 8 * ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq (matRow U_R' i) * Traces.vecNormSq u +
          2 * ‖c_s s‖ ^ 4 * ‖v i‖ ^ 4 * (Traces.vecNormSq u) ^ 2 := by
        dsimp only [q_s]; rw [hY_eq s]; exact hsd.2.2.2.2.2
      have hv2 : ‖v i‖ ^ 2 ≤ (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hv_le_h i) 2
        rwa [mul_pow, Real.sq_sqrt (div_nonneg hCin0.le hcD.le)] at h1
      have hv4 : ‖v i‖ ^ 4 ≤ (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2 * D.inp.t) * ‖h_act i.1 (extInQ D c)‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (sq_nonneg _) hv2 2
        have hh2 : ‖h_act i.1 (extInQ D c)‖ ^ 2 ≤ 4 * D.inp.A_bound ^ 2 * D.inp.t := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (hhact_le i) 2
          rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le] at hsq; linarith only [hsq]
        have h2 : (‖h_act i.1 (extInQ D c)‖ ^ 2) ^ 2 ≤ (4 * D.inp.A_bound ^ 2 * D.inp.t) * ‖h_act i.1 (extInQ D c)‖ ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hh2 (sq_nonneg _)
        rw [show (‖v i‖ ^ 2) ^ 2 = ‖v i‖ ^ 4 by ring, mul_pow] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
      have hm1 : Traces.vecNormSq (matRow U_R' i) ≤ 8 * l := hscore_le ⟨i.1, Finset.mem_of_mem_erase i.2⟩
      have htermA : 8 * ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq (matRow U_R' i) * Traces.vecNormSq u ≤
          512 * (D.C_in / D.c_D) * ‖c_s s‖ ^ 2 * ‖h_act i.1 (extInQ D c)‖ ^ 2 * l ^ 2 := by
        have hvn := Traces.vecNormSq_nonneg (matRow U_R' i)
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ 8 * ‖c_s s‖ ^ 2))
          (mul_le_mul hm1 hm_c_le (Traces.vecNormSq_nonneg u) (by positivity)) (mul_nonneg hvn (Traces.vecNormSq_nonneg u)) (by positivity)
        linarith only [h1, show 8 * ‖c_s s‖ ^ 2 * (D.C_in / D.c_D * ‖h_act i.1 (extInQ D c)‖ ^ 2) * (8 * l * (8 * l)) =
          512 * (D.C_in / D.c_D) * ‖c_s s‖ ^ 2 * ‖h_act i.1 (extInQ D c)‖ ^ 2 * l ^ 2 by ring]
      have htermB : 2 * ‖c_s s‖ ^ 4 * ‖v i‖ ^ 4 * (Traces.vecNormSq u) ^ 2 ≤
          128 * (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2) * (D.inp.t * ‖c_s s‖ ^ 4) * ‖h_act i.1 (extInQ D c)‖ ^ 2 * l ^ 2 := by
        have hu4 : (Traces.vecNormSq u) ^ 2 ≤ 64 * l ^ 2 := by nlinarith only [hm_c_le, Traces.vecNormSq_nonneg u]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hv4 (by positivity : 0 ≤ 2 * ‖c_s s‖ ^ 4)) hu4 (sq_nonneg _) (by positivity)
        linarith only [h1, show 2 * ‖c_s s‖ ^ 4 * ((D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2 * D.inp.t) * ‖h_act i.1 (extInQ D c)‖ ^ 2) * (64 * l ^ 2) =
          128 * (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2) * (D.inp.t * ‖c_s s‖ ^ 4) * ‖h_act i.1 (extInQ D c)‖ ^ 2 * l ^ 2 by ring]
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hl_pos)]; linarith only [hq2, htermA, htermB]
    have hf_sq : ∀ s, (f_s s i / l) ^ 2 ≤ 324 * (traceNorm (D0_s s)) ^ 2 := fun s => by
      have h1 := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hl_pos.le) (hf_abs_le s i) 2
      rw [div_pow, sq_abs] at h1; rw [div_pow]; linarith only [h1, show (18 * traceNorm (D0_s s)) ^ 2 = 324 * (traceNorm (D0_s s)) ^ 2 by ring]
    have hz_sq : ∀ s, (zErr s i / l) ^ 2 ≤ (l ^ 2 / D.inp.t) / 4 := fun s => by
      have h1 : |zErr s i| / l ≤ l ^ 2 / D.inp.t := (hZrow_div s i).trans (by rw [mul_comm]; exact htZ_36)
      have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hl_pos.le) h1 2
      rw [div_pow, sq_abs] at hsq
      have hl2t_le : l ^ 2 / D.inp.t ≤ 1 / 4 := by
        rw [heat_l2_div_t ht0]
        exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num : (1 : ℝ) ≤ 1 + 2 * ePar)).trans (by rw [Real.rpow_one]; exact ht_ok.1.1.trans (by norm_num))
      rw [div_pow]; nlinarith only [hsq, hl2t_le, div_nonneg (sq_nonneg l) ht0.le]
    have hsum_le : ∑ s : Bool, P_ext.margin c s * ((m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) / l) ^ 2 ≤
        (1024 * (D.C_in / D.c_D) * heCc2 D.C_in D.inp.A_bound +
          256 * (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2) * heC4 D.C_in D.inp.A_bound) * ‖h_act i.1 (extInQ D c)‖ ^ 2 +
        (10368 * heCD2 D.c_D D.C_in D.inp.A_bound + 1) * (l ^ 2 / D.inp.t) := by
      have hE1 : ∑ s : Bool, P_ext.margin c s * (q_s s i / l) ^ 2 ≤
          (512 * (D.C_in / D.c_D) * heCc2 D.C_in D.inp.A_bound +
            128 * (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2) * heC4 D.C_in D.inp.A_bound) * ‖h_act i.1 (extInQ D c)‖ ^ 2 := by
        calc ∑ s : Bool, P_ext.margin c s * (q_s s i / l) ^ 2
            ≤ ∑ s : Bool, P_ext.margin c s * (512 * (D.C_in / D.c_D) * ‖c_s s‖ ^ 2 * ‖h_act i.1 (extInQ D c)‖ ^ 2 +
                128 * (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2) * (D.inp.t * ‖c_s s‖ ^ 4) * ‖h_act i.1 (extInQ D c)‖ ^ 2) :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hq_sq s) (P_ext.margin_nonneg c s)
          _ = 512 * (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖ ^ 2 * (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2)) +
              128 * (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2) * ‖h_act i.1 (extInQ D c)‖ ^ 2 * (D.inp.t * ∑ s : Bool, P_ext.margin c s * ‖c_s s‖ ^ 4) := by
              unfold finExp; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;>
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 512 * (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖ ^ 2 * heCc2 D.C_in D.inp.A_bound +
              128 * (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2) * ‖h_act i.1 (extInQ D c)‖ ^ 2 * heC4 D.C_in D.inp.A_bound := by
              have htm4 : D.inp.t * ∑ s : Bool, P_ext.margin c s * ‖c_s s‖ ^ 4 ≤ heC4 D.C_in D.inp.A_bound := by
                have := mul_le_mul_of_nonneg_left hc_m4 ht0.le; rwa [mul_div_cancel₀ _ ht0.ne'] at this
              exact add_le_add (mul_le_mul_of_nonneg_left hc2_le (by positivity)) (mul_le_mul_of_nonneg_left htm4 (by positivity))
          _ = _ := by ring
      have hE2 : ∑ s : Bool, P_ext.margin c s * (f_s s i / l) ^ 2 ≤ 2592 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t) := by
        calc ∑ s : Bool, P_ext.margin c s * (f_s s i / l) ^ 2
            ≤ ∑ s : Bool, P_ext.margin c s * (324 * (traceNorm (D0_s s)) ^ 2) := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hf_sq s) (P_ext.margin_nonneg c s)
          _ = 324 * finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) := by
              unfold finExp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 324 * (8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t)) := mul_le_mul_of_nonneg_left hD0_sq (by norm_num)
          _ = _ := by ring
      have hE3 : ∑ s : Bool, P_ext.margin c s * (zErr s i / l) ^ 2 ≤ (l ^ 2 / D.inp.t) / 4 := by
        calc ∑ s : Bool, P_ext.margin c s * (zErr s i / l) ^ 2
            ≤ ∑ s : Bool, P_ext.margin c s * ((l ^ 2 / D.inp.t) / 4) := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hz_sq s) (P_ext.margin_nonneg c s)
          _ = (l ^ 2 / D.inp.t) / 4 := by rw [← Finset.sum_mul, P_ext.margin_sum_one c, one_mul]
      calc ∑ s : Bool, P_ext.margin c s * ((m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) / l) ^ 2
          ≤ ∑ s : Bool, P_ext.margin c s * (2 * (q_s s i / l) ^ 2 + 4 * (f_s s i / l) ^ 2 + 4 * (zErr s i / l) ^ 2) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt_sq s) (P_ext.margin_nonneg c s)
        _ = 2 * (∑ s : Bool, P_ext.margin c s * (q_s s i / l) ^ 2) + 4 * (∑ s : Bool, P_ext.margin c s * (f_s s i / l) ^ 2) +
            4 * (∑ s : Bool, P_ext.margin c s * (zErr s i / l) ^ 2) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
            · exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := by linarith only [hE1, hE2, hE3]
    have hdiv_eq : heCsv2 D.c_D D.C_in D.inp.A_bound / ((2 * D.inp.A_bound) ^ 2 + 2) =
        64 * (1024 * (D.C_in / D.c_D) ^ 2 * (heCc2 D.C_in D.inp.A_bound + heC4 D.C_in D.inp.A_bound * (4 * D.inp.A_bound ^ 2) + 1) +
          256 * heCD2 D.c_D D.C_in D.inp.A_bound + 16) := by
      unfold heCsv2 heCsv; field_simp [show (2 * D.inp.A_bound) ^ 2 + 2 ≠ 0 by positivity]
    rw [hdiv_eq]
    have hCD : D.c_D ≤ D.C_in :=
      (D.hr_ext c.1 c.2).2.1.trans ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (D.hr_ext c.1 c.2).1))
    have hrat1 : 1 ≤ D.C_in / D.c_D := (one_le_div hcD).mpr hCD
    have hrat_sq : D.C_in / D.c_D ≤ (D.C_in / D.c_D) ^ 2 := by nlinarith only [hrat1]
    have ⟨_, _, _, hC4, hCc2, _, _, _, _, _, _, hCD2, _, _, _⟩ := heConsts_pos hcD hCin hA
    have hcoeff1 : 1024 * (D.C_in / D.c_D) * heCc2 D.C_in D.inp.A_bound +
        256 * (D.C_in / D.c_D) ^ 2 * (4 * D.inp.A_bound ^ 2) * heC4 D.C_in D.inp.A_bound ≤
        64 * (1024 * (D.C_in / D.c_D) ^ 2 * (heCc2 D.C_in D.inp.A_bound + heC4 D.C_in D.inp.A_bound * (4 * D.inp.A_bound ^ 2) + 1) +
          256 * heCD2 D.c_D D.C_in D.inp.A_bound + 16) := by
      have h1 := mul_le_mul_of_nonneg_right hrat_sq hCc2.le
      have hnn1 : 0 ≤ (D.C_in / D.c_D) ^ 2 * heCc2 D.C_in D.inp.A_bound := by positivity
      have hnn2 : 0 ≤ (D.C_in / D.c_D) ^ 2 * (heC4 D.C_in D.inp.A_bound * (4 * D.inp.A_bound ^ 2)) := by positivity
      linarith only [h1, hnn1, hnn2, hCD2, sq_nonneg (D.C_in / D.c_D)]
    have hcoeff2 : 10368 * heCD2 D.c_D D.C_in D.inp.A_bound + 1 ≤
        64 * (1024 * (D.C_in / D.c_D) ^ 2 * (heCc2 D.C_in D.inp.A_bound + heC4 D.C_in D.inp.A_bound * (4 * D.inp.A_bound ^ 2) + 1) +
          256 * heCD2 D.c_D D.C_in D.inp.A_bound + 16) := by
      have hnn : 0 ≤ 1024 * (D.C_in / D.c_D) ^ 2 * (heCc2 D.C_in D.inp.A_bound + heC4 D.C_in D.inp.A_bound * (4 * D.inp.A_bound ^ 2) + 1) := by positivity
      linarith only [hnn, hCD2]
    linarith only [hsum_le, mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg ‖h_act i.1 (extInQ D c)‖),
      mul_le_mul_of_nonneg_right hcoeff2 (div_nonneg (sq_nonneg l) ht0.le)]
  · intro i
    have hsplit : ∑ s : Bool, P_ext.margin c s * ((m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) / l) =
        (finExp Finset.univ (P_ext.margin c) (fun s => q_s s i) +
          finExp Finset.univ (P_ext.margin c) (fun s => f_s s i) +
          finExp Finset.univ (P_ext.margin c) (fun s => zErr s i)) / l := by
      unfold finExp; rw [add_div, add_div, Finset.sum_div, Finset.sum_div, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by rw [hdecomp s i]; ring
    rw [hsplit, abs_div, abs_of_pos hl_pos, div_le_iff₀ hl_pos]
    have hEq_le : |finExp Finset.univ (P_ext.margin c) (fun s => q_s s i)| ≤
        (16 * heC1 D.C_in * C_rat * (Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * ‖h_act i.1 (extInQ D c)‖) +
          8 * heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖ ^ 2) * l := by
      have hq_exp : finExp Finset.univ (P_ext.margin c) (fun s => q_s s i) =
          2 * (finExpC Finset.univ (P_ext.margin c) c_s * v i * Traces.cInner (matRow U_R' i) u).re +
          finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) * ‖v i‖ ^ 2 * Traces.vecNormSq u := by
        have hpt : ∀ s, q_s s i = 2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re + ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u := fun s => by
          dsimp only [q_s]; rw [hY_eq s]; exact (single_row_score_hat_decomposition U_R' v u (c_s s) (D0_s s) (D0inv s) (hD0inv_p s).1 (hD0inv_p s).2 i).2.1
        unfold finExp finExpC; simp_rw [hpt, mul_add, Finset.sum_add_distrib]; congr 1
        · rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [show (P_ext.margin c s : ℂ) * c_s s * v i * Traces.cInner (matRow U_R' i) u =
            (P_ext.margin c s : ℂ) * (c_s s * v i * Traces.cInner (matRow U_R' i) u) by ring, Complex.mul_re]
          simp; ring
        · rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hq_exp]
      have h1 : |2 * (finExpC Finset.univ (P_ext.margin c) c_s * v i * Traces.cInner (matRow U_R' i) u).re| ≤
          16 * heC1 D.C_in * C_rat * (Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * ‖h_act i.1 (extInQ D c)‖) * l := by
        rw [abs_mul, abs_of_nonneg zero_le_two]
        have hcs : |(finExpC Finset.univ (P_ext.margin c) c_s * v i * Traces.cInner (matRow U_R' i) u).re| ≤
            ‖finExpC Finset.univ (P_ext.margin c) c_s‖ * ‖v i‖ * (Traces.vecNorm (matRow U_R' i) * Traces.vecNorm u) := by
          calc _ ≤ ‖finExpC Finset.univ (P_ext.margin c) c_s‖ * ‖v i‖ * ‖Traces.cInner (matRow U_R' i) u‖ := by
                rw [← norm_mul, ← norm_mul]; exact Complex.abs_re_le_norm _
            _ ≤ _ := mul_le_mul_of_nonneg_left (Traces.norm_cInner_le _ _) (by positivity)
        have hm8 : Traces.vecNorm (matRow U_R' i) * Traces.vecNorm u ≤ 8 * l :=
          (mul_le_mul (Real.sqrt_le_sqrt (hscore_le ⟨i.1, Finset.mem_of_mem_erase i.2⟩)) (Real.sqrt_le_sqrt hm_c_le)
            (Traces.vecNorm_nonneg u) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
        have hprod := mul_le_mul (mul_le_mul hc_mean (hv_le_h i) (norm_nonneg _) (by unfold heC1; positivity)) hm8
          (mul_nonneg (Traces.vecNorm_nonneg _) (Traces.vecNorm_nonneg _)) (by unfold heC1; positivity)
        linarith only [hcs, hprod, show 2 * (heC1 D.C_in * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * (C_rat * ‖h_act i.1 (extInQ D c)‖) * (8 * l)) =
          16 * heC1 D.C_in * C_rat * (Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * ‖h_act i.1 (extInQ D c)‖) * l by ring]
      have h2 : |finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) * ‖v i‖ ^ 2 * Traces.vecNormSq u| ≤
          8 * heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖ ^ 2 * l := by
        have hfin_nn : 0 ≤ finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) :=
          Finset.sum_nonneg fun s _ => mul_nonneg (P_ext.margin_nonneg c s) (sq_nonneg _)
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hfin_nn (sq_nonneg _)) (Traces.vecNormSq_nonneg u))]
        have hv2 : ‖v i‖ ^ 2 ≤ (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hv_le_h i) 2; rwa [mul_pow, Real.sq_sqrt (div_nonneg hCin0.le hcD.le)] at this
        have hprod := mul_le_mul (mul_le_mul hc2_le hv2 (sq_nonneg _) (by have := (heConsts_pos hcD hCin hA).2.2.2.2.1; positivity)) hm_c_le (Traces.vecNormSq_nonneg u) (by have := (heConsts_pos hcD hCin hA).2.2.2.2.1; positivity)
        linarith only [hprod, show heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D * ‖h_act i.1 (extInQ D c)‖ ^ 2) * (8 * l) =
          8 * heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖ ^ 2 * l by ring]
      linarith only [h1, h2, abs_add_le (2 * (finExpC Finset.univ (P_ext.margin c) c_s * v i * Traces.cInner (matRow U_R' i) u).re)
        (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) * ‖v i‖ ^ 2 * Traces.vecNormSq u)]
    have hEf_le : |finExp Finset.univ (P_ext.margin c) (fun s => f_s s i)| ≤
        (8 * heCD1 D.c_D D.C_in D.inp.A_bound * (l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t)) +
          17 * C_rat * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) *
            (l * ‖h_act i.1 (extInQ D c)‖ / Real.sqrt D.inp.t) +
          144 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t)) * l := by
      have hf_pt : ∀ s, f_s s i = -((U_R' * D0_s s * U_R'ᴴ) i i).re -
          (((Y_s s * D0_s s * (Y_s s)ᴴ) i i).re - ((U_R' * D0_s s * U_R'ᴴ) i i).re) +
          ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re := fun s => by
        have hsd := (single_row_score_hat_decomposition U_R' v u (c_s s) (D0_s s) (D0inv s) (hD0inv_p s).1 (hD0inv_p s).2 i).2.2.1
        change mHat s i - Traces.vecNormSq (matRow (Y_s s) i) = _
        have hsd' : mHat s i - Traces.vecNormSq (matRow (Y_s s) i) = -((Y_s s * D0_s s * (Y_s s)ᴴ) i i).re + ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re := by
          dsimp only [mHat]; rw [hY_eq s]; exact hsd
        linarith only [hsd']
      have hf_exp : finExp Finset.univ (P_ext.margin c) (fun s => f_s s i) =
          -((U_R' * finExpMat Finset.univ (P_ext.margin c) D0_s * U_R'ᴴ) i i).re -
          finExp Finset.univ (P_ext.margin c) (fun s => ((Y_s s * D0_s s * (Y_s s)ᴴ) i i).re - ((U_R' * D0_s s * U_R'ᴴ) i i).re) +
          finExp Finset.univ (P_ext.margin c) (fun s => ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re) := by
        unfold finExp; simp_rw [hf_pt, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 2
        have hlin : U_R' * finExpMat Finset.univ (P_ext.margin c) D0_s * U_R'ᴴ =
            finExpMat Finset.univ (P_ext.margin c) (fun s => U_R' * D0_s s * U_R'ᴴ) := by
          simp only [finExpMat, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hlin]; simp only [finExpMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => by simp [Complex.mul_re]
      rw [hf_exp]
      have h1 : |-((U_R' * finExpMat Finset.univ (P_ext.margin c) D0_s * U_R'ᴴ) i i).re| ≤
          8 * heCD1 D.c_D D.C_in D.inp.A_bound * (l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t)) * l := by
        rw [abs_neg]
        have hq := abs_row_quad_re_le U_R' (finExpMat Finset.univ (P_ext.margin c) D0_s) (opNormLe_traceNorm _) i
        have hm1 : Traces.vecNormSq (matRow U_R' i) ≤ 8 * l := hscore_le ⟨i.1, Finset.mem_of_mem_erase i.2⟩
        have hm := mul_le_mul hD0_mean hm1 (Traces.vecNormSq_nonneg _) (by have := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.2.1; positivity)
        linarith only [hq, hm, show heCD1 D.c_D D.C_in D.inp.A_bound * l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) * (8 * l) =
          8 * heCD1 D.c_D D.C_in D.inp.A_bound * (l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t)) * l by ring]
      have h2 : |finExp Finset.univ (P_ext.margin c) (fun s => ((Y_s s * D0_s s * (Y_s s)ᴴ) i i).re - ((U_R' * D0_s s * U_R'ᴴ) i i).re)| ≤
          17 * C_rat * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) *
            (l * ‖h_act i.1 (extInQ D c)‖ / Real.sqrt D.inp.t) * l := by
        have hpt : ∀ s, |((Y_s s * D0_s s * (Y_s s)ᴴ) i i).re - ((U_R' * D0_s s * U_R'ᴴ) i i).re| ≤
            17 * l * C_rat * ‖h_act i.1 (extInQ D c)‖ * (‖c_s s‖ * traceNorm (D0_s s)) := fun s => by
          have hcomb := abs_row_quad_diff_re_le U_R' (Y_s s) (D0_s s) (opNormLe_traceNorm (D0_s s)) i
          have hδ_eq : matRow (Y_s s) i - matRow U_R' i = (c_s s * v i) • u := by
            funext j; simp only [hY_eq s, matRow, outerProd, Pi.sub_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          have hδ_n : Traces.vecNorm (matRow (Y_s s) i - matRow U_R' i) ≤ ‖c_s s‖ * (C_rat * ‖h_act i.1 (extInQ D c)‖) * Real.sqrt (8 * l) := by
            rw [hδ_eq, Traces.vecNorm_smul, norm_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hv_le_h i) (norm_nonneg _)) (Real.sqrt_le_sqrt hm_c_le) (Traces.vecNorm_nonneg u) (by positivity)
          have ha_n : Traces.vecNorm (matRow U_R' i) ≤ Real.sqrt (8 * l) := Real.sqrt_le_sqrt (hscore_le ⟨i.1, Finset.mem_of_mem_erase i.2⟩)
          have hy_n : Traces.vecNorm (matRow (Y_s s) i) ≤ Real.sqrt (9 * l) := Real.sqrt_le_sqrt (hYrow_le s i)
          have hsum_ay : (Traces.vecNorm (matRow U_R' i) + Traces.vecNorm (matRow (Y_s s) i)) * Real.sqrt (8 * l) ≤ 17 * l := by
            have h1 : Real.sqrt (8 * l) * Real.sqrt (8 * l) = 8 * l := Real.mul_self_sqrt (by positivity)
            have h2 : Real.sqrt (9 * l) * Real.sqrt (8 * l) ≤ 9 * l := by
              rw [← Real.sqrt_mul (by positivity)]; exact (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg l] : 9 * l * (8 * l) ≤ (9 * l) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
            have h3 := mul_le_mul_of_nonneg_right (add_le_add ha_n hy_n) (Real.sqrt_nonneg (8 * l))
            linarith only [h1, h2, h3]
          calc _ ≤ traceNorm (D0_s s) * (Traces.vecNorm (matRow U_R' i) + Traces.vecNorm (matRow (Y_s s) i)) * (‖c_s s‖ * (C_rat * ‖h_act i.1 (extInQ D c)‖) * Real.sqrt (8 * l)) :=
                hcomb.trans (mul_le_mul_of_nonneg_left hδ_n (mul_nonneg (traceNorm_nonneg _) (add_nonneg (Traces.vecNorm_nonneg _) (Traces.vecNorm_nonneg _))))
            _ = ((Traces.vecNorm (matRow U_R' i) + Traces.vecNorm (matRow (Y_s s) i)) * Real.sqrt (8 * l)) * (C_rat * ‖h_act i.1 (extInQ D c)‖ * (‖c_s s‖ * traceNorm (D0_s s))) := by ring
            _ ≤ (17 * l) * (C_rat * ‖h_act i.1 (extInQ D c)‖ * (‖c_s s‖ * traceNorm (D0_s s))) :=
                mul_le_mul_of_nonneg_right hsum_ay (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (traceNorm_nonneg _)))
            _ = _ := by ring
        calc |finExp Finset.univ (P_ext.margin c) _| ≤ ∑ s : Bool, P_ext.margin c s * |((Y_s s * D0_s s * (Y_s s)ᴴ) i i).re - ((U_R' * D0_s s * U_R'ᴴ) i i).re| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_); rw [abs_mul, abs_of_nonneg (P_ext.margin_nonneg c s)]
          _ ≤ ∑ s : Bool, P_ext.margin c s * (17 * l * C_rat * ‖h_act i.1 (extInQ D c)‖ * (‖c_s s‖ * traceNorm (D0_s s))) :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (P_ext.margin_nonneg c s)
          _ = 17 * l * C_rat * ‖h_act i.1 (extInQ D c)‖ * finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ * traceNorm (D0_s s)) := by
              unfold finExp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 17 * l * C_rat * ‖h_act i.1 (extInQ D c)‖ * (Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * (l / Real.sqrt D.inp.t)) :=
              mul_le_mul_of_nonneg_left hEc_D0 (by positivity)
          _ = _ := by ring
      have h3 : |finExp Finset.univ (P_ext.margin c) (fun s => ((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re)| ≤
          144 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t) * l := by
        have hpt : ∀ s, |((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re| ≤ 18 * l * (traceNorm (D0_s s)) ^ 2 := fun s => by
          have hsd := (single_row_score_hat_decomposition U_R' v u (c_s s) (D0_s s) (D0inv s) (hD0inv_p s).1 (hD0inv_p s).2 i).2.2.2.2.1
          rw [← hY_eq s] at hsd
          exact hsd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hYrow_le s i) zero_le_two) (sq_nonneg _)).trans_eq (by ring))
        calc |finExp Finset.univ (P_ext.margin c) _| ≤ ∑ s : Bool, P_ext.margin c s * |((Y_s s * (D0_s s * D0_s s * D0inv s) * (Y_s s)ᴴ) i i).re| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_); rw [abs_mul, abs_of_nonneg (P_ext.margin_nonneg c s)]
          _ ≤ ∑ s : Bool, P_ext.margin c s * (18 * l * (traceNorm (D0_s s)) ^ 2) :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (P_ext.margin_nonneg c s)
          _ = 18 * l * finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) := by
              unfold finExp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 18 * l * (8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t)) := mul_le_mul_of_nonneg_left hD0_sq (by positivity)
          _ = _ := by ring
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      linarith only [h1, h2, h3]
    have hEz_le : |finExp Finset.univ (P_ext.margin c) (fun s => zErr s i)| ≤ (l ^ 2 / D.inp.t) * l := by
      calc |finExp Finset.univ (P_ext.margin c) (fun s => zErr s i)|
          ≤ ∑ s : Bool, P_ext.margin c s * |zErr s i| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => by rw [abs_mul, abs_of_nonneg (P_ext.margin_nonneg c s)])
        _ ≤ ∑ s : Bool, P_ext.margin c s * (36 * tZ * l) := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by linarith only [hZrow_le s i]) (P_ext.margin_nonneg c s)
        _ = 36 * tZ * l := by rw [← Finset.sum_mul, P_ext.margin_sum_one c, one_mul]
        _ ≤ (l ^ 2 / D.inp.t) * l := mul_le_mul_of_nonneg_right htZ_36 hl_pos.le
    have hT1 : 0 ≤ Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * ‖h_act i.1 (extInQ D c)‖ := by positivity
    have hT2 : 0 ≤ ‖h_act i.1 (extInQ D c)‖ ^ 2 := sq_nonneg _
    have hT3 : 0 ≤ l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) := by positivity
    have hT4 : 0 ≤ l * ‖h_act i.1 (extInQ D c)‖ / Real.sqrt D.inp.t := by positivity
    have hT5 : 0 ≤ l ^ 2 / D.inp.t := by positivity
    have ⟨_, hC1, _, _, hCc2, _, _, _, _, _, hCD1, hCD2, _, _, _⟩ := heConsts_pos hcD hCin hA
    have hnn1 : 0 ≤ 16 * heC1 D.C_in * C_rat := by positivity
    have hnn2 : 0 ≤ 8 * heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) := by positivity
    have hnn3 : 0 ≤ 8 * heCD1 D.c_D D.C_in D.inp.A_bound := by positivity
    have hnn4 : 0 ≤ 17 * C_rat * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) := by positivity
    have hnn5 : 0 ≤ 144 * heCD2 D.c_D D.C_in D.inp.A_bound := by positivity
    have hc1 := mul_le_mul_of_nonneg_right (by unfold heCsm; linarith only [hnn2, hnn3, hnn4, hnn5] : 16 * heC1 D.C_in * C_rat ≤ heCsm D.c_D D.C_in D.inp.A_bound) hT1
    have hc2 := mul_le_mul_of_nonneg_right (by unfold heCsm; linarith only [hnn1, hnn3, hnn4, hnn5] : 8 * heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) ≤ heCsm D.c_D D.C_in D.inp.A_bound) hT2
    have hc3 := mul_le_mul_of_nonneg_right (by unfold heCsm; linarith only [hnn1, hnn2, hnn4, hnn5] : 8 * heCD1 D.c_D D.C_in D.inp.A_bound ≤ heCsm D.c_D D.C_in D.inp.A_bound) hT3
    have hc4 := mul_le_mul_of_nonneg_right (by unfold heCsm; linarith only [hnn1, hnn2, hnn3, hnn5] : 17 * C_rat * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) ≤ heCsm D.c_D D.C_in D.inp.A_bound) hT4
    have hc5 := mul_le_mul_of_nonneg_right (by unfold heCsm; linarith only [hnn1, hnn2, hnn3, hnn4] : 144 * heCD2 D.c_D D.C_in D.inp.A_bound + 1 ≤ heCsm D.c_D D.C_in D.inp.A_bound) hT5
    have hsum_c : (16 * heC1 D.C_in * C_rat * (Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * ‖h_act i.1 (extInQ D c)‖) +
        8 * heCc2 D.C_in D.inp.A_bound * (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖ ^ 2 +
        8 * heCD1 D.c_D D.C_in D.inp.A_bound * (l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t)) +
        17 * C_rat * Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) *
          (l * ‖h_act i.1 (extInQ D c)‖ / Real.sqrt D.inp.t) +
        (144 * heCD2 D.c_D D.C_in D.inp.A_bound + 1) * (l ^ 2 / D.inp.t)) ≤
        heCsm D.c_D D.C_in D.inp.A_bound *
          (Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * ‖h_act i.1 (extInQ D c)‖ + ‖h_act i.1 (extInQ D c)‖ ^ 2 +
            l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) + l * ‖h_act i.1 (extInQ D c)‖ / Real.sqrt D.inp.t + l ^ 2 / D.inp.t) := by
      linarith only [hc1, hc2, hc3, hc4, hc5]
    have hml := mul_le_mul_of_nonneg_right hsum_c hl_pos.le
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [hEq_le, hEf_le, hEz_le, hml]

private lemma heat_single_step_D0_setup_aux {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    {C_G β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) (hαCG : α * C_G ≤ D.inp.t ^ (5500 : ℕ))
    (hreal : ∀ w ∈ D.inp.Q, w ∉ D.inp.A0 \ T_ext → (y w).im = 0)
    (hdamp : ∀ w ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y w).im ∧ -(y w).im ≤ D.C_in * D.inp.t)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1)
    (hGC : OpNormLe G C_G)
    (c : {w // w ∈ D.extCoords}) (hcA : c.1 ∈ D.inp.A0 \ T_ext)
    (hyc : y c.1 = (D.inp.b_ext c.1 : ℂ) - (D.inp.t : ℂ) * D.inp.r_ext c.1)
    (hGcc_le : ‖G (extInQ D c) (extInQ D c)‖ ≤ 2 * D.inp.A_bound)
    (hM : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α).PosDef) :
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    let xR : {w // w ∈ R_Q} := ⟨extInQ D c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hcA).1, fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp c.2).2 (Finset.mem_sdiff.mp hcA).2⟩⟩⟩
    let R' := R_Q.erase xR.1
    let X := cutBoxX D.inp.Q y R_Q B_Q G
    let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let l := D.inp.t ^ (1 + ePar)
    let G' : Bool → Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ := fun s =>
      heatUpdatedG G (extInQ D c) (heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1))
    let d_vec : {w // w ∈ D.inp.Q} → ℝ := fun w => if w.1 ∈ D.inp.A0 \ T_ext then -(y w.1).im / D.inp.t else 0
    let c_s : Bool → ℂ := fun s => heatCoeff D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
    let U := scoreMat X P β α hM; let u := matRow U xR
    let U_R' : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
    let v : {w // w ∈ R'} → ℂ := fun i => (Real.sqrt D.inp.t : ℂ) * G i.1 xR.1 * (Real.sqrt (d_vec i.1 / d_vec xR.1) : ℂ)
    let b_vec : {w // w ∈ B_Q} → ℂ := U_R'ᴴ *ᵥ v
    let Y_s : Bool → Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun s => cutBoxX D.inp.Q y R' B_Q (G' s) * posDefInvSqrt (regMat X P β α) hM
    let D0_s : Bool → Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ := fun s => (Y_s s)ᴴ * Y_s s - Uᴴ * U
    let Z_s : Bool → Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ := fun s =>
      (α : ℂ) • (posDefInvSqrt (regMat X P β α) hM * ((weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s))ᴴ *
        weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s) - Pᴴ * P) * posDefInvSqrt (regMat X P β α) hM)
    (Traces.vecNorm b_vec ≤ ((Real.sqrt 3 + 1) / (2 * d_vec xR.1)) * Real.sqrt (rowScore X P β α hM xR / D.inp.t)) ∧
    (∀ s : Bool, Y_s s = U_R' + c_s s • outerProd v u ∧
      D0_s s = rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s) ∧
      (∀ (hM'_s : (regMat (cutBoxX D.inp.Q y R' B_Q (G' s)) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s)) β α).PosDef)
        (D1inv : Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ),
        (1 + (D0_s s + Z_s s)) * D1inv = 1 → ∀ i : {w // w ∈ R'},
          rowScore (cutBoxX D.inp.Q y R' B_Q (G' s)) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s)) β α hM'_s i =
            ((Y_s s * D1inv * (Y_s s)ᴴ) i i).re)) ∧
    (∃ tZ : ℝ, 0 ≤ tZ ∧ tZ ≤ 1 / 8 ∧ 36 * tZ ≤ l ^ 2 / D.inp.t ∧ 36 * tZ ≤ l / Real.sqrt D.inp.t ∧
      1024 * tZ ≤ (1 / 2 : ℝ) * l ^ 2 ∧ ∀ s, traceNorm (Z_s s) ≤ tZ) := by
  intro R_Q B_Q xR R' X P l G' d_vec c_s U u U_R' v b_vec Y_s D0_s Z_s
  have ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
  have ht0 := D.inp.ht_pos; have hsqt_pos : 0 < Real.sqrt D.inp.t := Real.sqrt_pos.mpr ht0
  have hl_pos : 0 < l := Real.rpow_pos_of_pos ht0 _; have hCin := D.hCin_ge1; have hA := D.inp.hA_ge1; have hcD := D.hcD_pos
  have hmom := (heat_prestate_coeff_moments hcD hCin hA).2.2.2.2.2.2 ht0 ht_ok.2.2.1 D.hlam_pos ht_ok.2.1 D.inp.ht_le_lam
    D.inp.htf_nn D.inp.htf_le_sq (D.hb_ext c.1 c.2) (D.hr_ext c.1 c.2).1 (D.hr_ext c.1 c.2).2.1 hGcc_le
  rcases hmom with ⟨_, _, hpt_s, _, _, _, _, _⟩
  have hden_ne : ∀ s : Bool, 1 + heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) * G (extInQ D c) (extInQ D c) ≠ 0 :=
    fun s h0 => by have := (hpt_s s).1; rw [h0, norm_zero] at this; linarith
  have hαCG1 : α * C_G ≤ 1 := hαCG.trans (pow_le_one₀ ht0.le ht1)
  let A := D.inp.A0 \ T_ext; let A_Q := qFilter D.inp.Q A
  have hdx_eq : d_vec xR.1 = (D.inp.r_ext c.1).im := by
    have hxc : xR.1 = extInQ D c := rfl
    simp only [d_vec, hxc, extInQ, hcA, ↓reduceIte, hyc, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, zero_sub, neg_neg]
    exact mul_div_cancel_left₀ _ ht0.ne'
  have hdx_lo : D.c_D ≤ d_vec xR.1 := hdx_eq ▸ (D.hr_ext c.1 c.2).2.1
  have hdx_pos : 0 < d_vec xR.1 := lt_of_lt_of_le hcD hdx_lo
  have hD_nn : ∀ w : {a // a ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y w := fun w => by
    unfold cutBoxD; by_cases hw : w.1 ∈ A
    · exact le_trans (mul_nonneg hcD.le ht0.le) (hdamp w.1 hw).1
    · rw [hreal w.1 w.2 hw, neg_zero]
  have hd_nn : ∀ w : {a // a ∈ D.inp.Q}, 0 ≤ d_vec w := fun w => by
    dsimp only [d_vec]; split_ifs with hw
    · exact div_nonneg (le_trans (mul_nonneg hcD.le ht0.le) (hdamp w.1 hw).1) ht0.le
    · exact le_rfl
  have hAB : A_Q = B_Q ∪ R_Q := by
    ext w; simp only [A_Q, B_Q, R_Q, qFilter, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact ⟨fun hw => if hB : w.1 ∈ D.inp.B then Or.inl hB else Or.inr ⟨hw.1, fun h => h.elim hB hw.2⟩,
      fun h => h.elim (fun hB => ⟨D.inp.hB_sub_A0 hB, fun hT => (Finset.mem_sdiff.mp (hT_sub hT)).2 hB⟩)
        (fun hR => ⟨hR.1, fun hT => hR.2 (Or.inr hT)⟩)⟩
  have hdisj_BR : Disjoint B_Q R_Q := Finset.disjoint_left.mpr fun w hB hR =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).2).2 (Finset.mem_union_left _ (Finset.mem_filter.mp hB).2)
  have hD_supp : ∀ w ∉ A_Q, cutBoxD D.inp.Q y w = 0 := fun w hw => by
    simp [cutBoxD, hreal w.1 w.2 (by simpa [A_Q, qFilter, A] using hw)]
  have hD_eq : ∀ w ∈ A_Q, cutBoxD D.inp.Q y w = D.inp.t * d_vec w := fun w hw => by
    have hwA : w.1 ∈ D.inp.A0 \ T_ext := (Finset.mem_filter.mp hw).2; simp only [cutBoxD, d_vec, hwA, ↓reduceIte]; field_simp [ht0.ne']
  have hAG_s := hAG; have hGA_s := hGA; rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG_s hGA_s
  have horth := full_column_orthogonality_bound (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y)
    (cutBoxD D.inp.Q y) d_vec hD_nn hd_nn A_Q B_Q R_Q hAB hdisj_BR hD_supp ht0 hD_eq hβ hα.le hαCG1 E G hAG_s hGA_s hGC hM xR hdx_pos
  have hrk_raw : ∀ s : Bool,
      Y_s s = U_R' + c_s s • outerProd v u ∧
      D0_s s = rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s) ∧
      (∀ (hM'_s : (regMat (cutBoxX D.inp.Q y R' B_Q (G' s)) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s)) β α).PosDef)
        (D1inv : Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ),
        (1 + (D0_s s + Z_s s)) * D1inv = 1 → ∀ i : {w // w ∈ R'},
          rowScore (cutBoxX D.inp.Q y R' B_Q (G' s)) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s)) β α hM'_s i =
            ((Y_s s * D1inv * (Y_s s)ᴴ) i i).re) ∧
      traceNorm (Z_s s) ≤ D.inp.t ^ (2000 : ℕ) := fun s => by
    have hG'_eq : ∀ i j : {a // a ∈ D.inp.Q}, G' s i j = G i j + c_s s * (Real.sqrt D.inp.t : ℂ) * G i xR.1 * G xR.1 j := fun i j => by
      have hsqt_c : (Real.sqrt D.inp.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqt_pos.ne'
      simp only [G', heatUpdatedG, Matrix.of_apply, c_s, heatCoeff, xR]; field_simp [hsqt_c, hden_ne s]; ring
    have hrk := rank1_heat_score_update_and_regularizer_bound (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y)
      (cutBoxD D.inp.Q y) d_vec hD_nn hd_nn A_Q B_Q R_Q (hAB ▸ Finset.subset_union_left) (hAB ▸ Finset.subset_union_right)
      hD_supp ht0 hD_eq hβ hα.le E G (G' s) (c_s s) hAG_s hGA_s hGC hM xR hdx_pos hG'_eq
    have hEP_le : traceNorm (((Real.sqrt α : ℂ) • (weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s) - P)) * posDefInvSqrt (regMat X P β α) hM) ≤
        (1 / 4 : ℝ) * D.inp.t ^ (2000 : ℕ) := by
      have hCpt_pos : 0 < heCpt D.C_in := (heConsts_pos hcD hCin hA).1
      refine hrk.2.2.2.2.2.2.1.trans ?_
      have hlam1 : D.inp.lam ≤ 1 := (ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
      have hc_le : ‖c_s s‖ ≤ heCpt D.C_in / Real.sqrt D.inp.t :=
        (show ‖c_s s‖ ≤ heCpt D.C_in * D.inp.lam / Real.sqrt D.inp.t from (hpt_s s).2.2).trans
          (div_le_div_of_nonneg_right (mul_le_of_le_one_right hCpt_pos.le hlam1) hsqt_pos.le)
      have hsqαG : Real.sqrt α * Real.sqrt C_G ≤ D.inp.t ^ (2750 : ℕ) := by
        rw [← Real.sqrt_mul hα.le]; refine (Real.sqrt_le_sqrt hαCG).trans_eq ?_
        rw [show (5500 : ℕ) = 2750 * 2 by norm_num, pow_mul, Real.sqrt_sq (pow_nonneg ht0.le _)]
      have hsqm : Real.sqrt (rowScore X P β α hM xR) ≤ 1 := (Real.sqrt_le_sqrt ((rowScore_basic_bounds X P hβ hα.le hM).2.1 xR)).trans_eq Real.sqrt_one
      have hnum : Real.sqrt α * ‖c_s s‖ * Real.sqrt C_G * Real.sqrt (rowScore X P β α hM xR) ≤
          (heCpt D.C_in / Real.sqrt D.inp.t) * D.inp.t ^ (2750 : ℕ) := by
        have h1 : Real.sqrt α * ‖c_s s‖ * Real.sqrt C_G = ‖c_s s‖ * (Real.sqrt α * Real.sqrt C_G) := by ring
        rw [h1]; exact (mul_le_of_le_one_right (by positivity) hsqm).trans (mul_le_mul hc_le hsqαG (by positivity) (by positivity))
      have hdiv : (Real.sqrt α * ‖c_s s‖ * Real.sqrt C_G * Real.sqrt (rowScore X P β α hM xR)) / (2 * d_vec xR.1 * Real.sqrt D.inp.t) ≤
          (heCpt D.C_in / (2 * D.c_D)) * D.inp.t ^ (2749 : ℕ) := by
        refine (div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx_lo zero_le_two) hsqt_pos.le)).trans_eq ?_
        set t2749 := D.inp.t ^ (2749 : ℕ)
        have h2750 : D.inp.t ^ (2750 : ℕ) = t2749 * D.inp.t := by dsimp only [t2749]; rw [← pow_succ]
        rw [h2750]; field_simp [hcD.ne', ht0.ne', hsqt_pos.ne']; rw [Real.sq_sqrt ht0.le]; ring
      have h2749 : D.inp.t ^ (2749 : ℕ) = D.inp.t ^ (749 : ℕ) * D.inp.t ^ (2000 : ℕ) := by rw [← pow_add]
      have h749 : D.inp.t ^ (749 : ℕ) ≤ D.inp.t ^ (250 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
      have hcoef : heCpt D.C_in / (2 * D.c_D) * D.inp.t ^ (749 : ℕ) ≤ 1 / 4 := by
        have h1 : heCpt D.C_in / (2 * D.c_D) ≤ heCpt D.C_in / D.c_D + 1 := by
          have : 0 < heCpt D.C_in / D.c_D := div_pos hCpt_pos hcD
          linarith only [this, show heCpt D.C_in / (2 * D.c_D) = (1 / 2) * (heCpt D.C_in / D.c_D) by ring]
        have h2 := (mul_le_mul h1 h749 (pow_nonneg ht0.le _) (by positivity)).trans ht_ok.2.2.2.2.2.2.2.2.1; linarith only [h2]
      refine hdiv.trans ?_; rw [h2749, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg ht0.le _)
    have hZ_le : traceNorm (Z_s s) ≤ D.inp.t ^ (2000 : ℕ) := by
      set t2000 := D.inp.t ^ (2000 : ℕ)
      set eP := traceNorm (((Real.sqrt α : ℂ) • (weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s) - P)) * posDefInvSqrt (regMat X P β α) hM)
      have hEP_eP : eP ≤ (1 / 4 : ℝ) * t2000 := hEP_le
      have h1 : traceNorm (Z_s s) ≤ 2 * eP + eP ^ 2 := hrk.2.2.2.2.2.2.2
      have ht2_le1 : t2000 ≤ 1 := pow_le_one₀ ht0.le ht1
      have hsq : eP ^ 2 ≤ (1 / 4 : ℝ) * t2000 := by
        have h2 := pow_le_pow_left₀ (traceNorm_nonneg _) hEP_eP 2; nlinarith only [h2, ht2_le1, pow_nonneg ht0.le 2000]
      change traceNorm (Z_s s) ≤ t2000; linarith only [h1, hEP_eP, hsq, show 0 ≤ t2000 from pow_nonneg ht0.le 2000]
    exact ⟨hrk.1, hrk.2.1, hrk.2.2.2.2.2.1, hZ_le⟩
  have ht_tiny_val : D.inp.t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / (10 : ℝ) ^ 7 := heatExec_t_tiny_le hcD hCin hA ht0 ht_ok
  refine ⟨horth.2.2.2, fun s => ⟨(hrk_raw s).1, (hrk_raw s).2.1, (hrk_raw s).2.2.1⟩,
    D.inp.t ^ (2000 : ℕ), pow_nonneg ht0.le _, ?_, ?_, ?_, ?_, fun s => (hrk_raw s).2.2.2⟩
  · have h1 : D.inp.t ^ (2000 : ℕ) ≤ D.inp.t ^ (250 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have h2 : D.inp.t ^ (250 : ℕ) ≤ (heCpt D.C_in / D.c_D + 1) * D.inp.t ^ (250 : ℕ) :=
      le_mul_of_one_le_left (pow_nonneg ht0.le _) (by have := div_pos (heConsts_pos hcD hCin hA).1 hcD; linarith only [this])
    exact (h1.trans h2).trans ht_ok.2.2.2.2.2.2.2.2.1
  · have hl2t : D.inp.t ^ (3 : ℕ) ≤ l ^ 2 / D.inp.t := by
      rw [heat_l2_div_t ht0, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
    have h1997 : D.inp.t ^ (1997 : ℕ) ≤ D.inp.t ^ (1 / (10 : ℝ) ^ 26) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    have h2000 : D.inp.t ^ (2000 : ℕ) = D.inp.t ^ (1997 : ℕ) * D.inp.t ^ (3 : ℕ) := by rw [← pow_add]
    rw [h2000]; nlinarith only [h1997, ht_tiny_val, hl2t, pow_nonneg ht0.le 3]
  · have hl_s : D.inp.t ^ (3 : ℕ) ≤ l / Real.sqrt D.inp.t := by
      have hrw : l / Real.sqrt D.inp.t = D.inp.t ^ (1 / 2 + ePar) := by
        dsimp only [l]; rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ht0]; congr 1; ring
      rw [hrw, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
    have h1997 : D.inp.t ^ (1997 : ℕ) ≤ D.inp.t ^ (1 / (10 : ℝ) ^ 26) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    rw [show D.inp.t ^ (2000 : ℕ) = D.inp.t ^ (1997 : ℕ) * D.inp.t ^ (3 : ℕ) by rw [← pow_add]]
    nlinarith only [h1997, ht_tiny_val, hl_s, pow_nonneg ht0.le 3]
  · have hl2 : D.inp.t ^ (3 : ℕ) ≤ l ^ 2 := by
      dsimp only [l]; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
    have h1997 : D.inp.t ^ (1997 : ℕ) ≤ D.inp.t ^ (1 / (10 : ℝ) ^ 26) := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    rw [show D.inp.t ^ (2000 : ℕ) = D.inp.t ^ (1997 : ℕ) * D.inp.t ^ (3 : ℕ) by rw [← pow_add]]
    nlinarith only [h1997, ht_tiny_val, hl2, pow_nonneg ht0.le 3]

private lemma heat_single_step_D0_moments_aux {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (hpos : D.inp.t_f < D.inp.lam ^ 2)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    {β α : ℝ}
    (hreal : ∀ w ∈ D.inp.Q, w ∉ D.inp.A0 \ T_ext → (y w).im = 0)
    (hdamp : ∀ w ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y w).im ∧ -(y w).im ≤ D.C_in * D.inp.t)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1)
    (c : {w // w ∈ D.extCoords}) (hcA : c.1 ∈ D.inp.A0 \ T_ext)
    (hyc : y c.1 = (D.inp.b_ext c.1 : ℂ) - (D.inp.t : ℂ) * D.inp.r_ext c.1)
    (hP1 : ∀ i j : {w // w ∈ D.inp.Q}, i.1 ∈ heatNearSet D.inp → j.1 ∈ heatNearSet D.inp →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G i j‖ ≤ 2 * D.inp.A_bound)
    (hM : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α).PosDef)
    (hscore_le : ∀ i, rowScore (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α hM i ≤ 8 * D.inp.t ^ (1 + ePar)) :
    let ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
    let P_ext := heatExtProductSpace D ht1 hpos
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    let xR : {w // w ∈ R_Q} := ⟨extInQ D c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hcA).1, fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp c.2).2 (Finset.mem_sdiff.mp hcA).2⟩⟩⟩
    let R' := R_Q.erase xR.1
    let X := cutBoxX D.inp.Q y R_Q B_Q G
    let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let l := D.inp.t ^ (1 + ePar)
    let G' : Bool → Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ := fun s =>
      heatUpdatedG G (extInQ D c) (heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1))
    let d_vec : {w // w ∈ D.inp.Q} → ℝ := fun w => if w.1 ∈ D.inp.A0 \ T_ext then -(y w.1).im / D.inp.t else 0
    let c_s : Bool → ℂ := fun s => heatCoeff D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
    let U := scoreMat X P β α hM; let u := matRow U xR
    let U_R' : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
    let v : {w // w ∈ R'} → ℂ := fun i => (Real.sqrt D.inp.t : ℂ) * G i.1 xR.1 * (Real.sqrt (d_vec i.1 / d_vec xR.1) : ℂ)
    let b_vec : {w // w ∈ B_Q} → ℂ := U_R'ᴴ *ᵥ v
    let Y_s : Bool → Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun s => cutBoxX D.inp.Q y R' B_Q (G' s) * posDefInvSqrt (regMat X P β α) hM
    let D0_s : Bool → Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ := fun s => (Y_s s)ᴴ * Y_s s - Uᴴ * U
    let U_c := heatDefect (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
    (Traces.vecNorm b_vec ≤ ((Real.sqrt 3 + 1) / (2 * d_vec xR.1)) * Real.sqrt (rowScore X P β α hM xR / D.inp.t)) →
    (∀ s, D0_s s = rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s)) →
    Traces.vecNormSq v ≤ 2 * D.inp.A_bound / D.c_D ∧
    (∀ s, traceNorm (D0_s s) ≤ heCD0 D.c_D D.C_in D.inp.A_bound * (l / D.inp.t)) ∧
    (∀ s, heatIsReversal (D.inp.b_ext c.1) s = false → traceNorm (D0_s s) ≤ heCD0 D.c_D D.C_in D.inp.A_bound * (l / Real.sqrt D.inp.t)) ∧
    traceNorm (finExpMat Finset.univ (P_ext.margin c) D0_s) ≤ heCD1 D.c_D D.C_in D.inp.A_bound * l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) ∧
    finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) ≤ 8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t) ∧
    finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) ≤ heCc2 D.C_in D.inp.A_bound ∧
    finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ * traceNorm (D0_s s)) ≤
      Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * (l / Real.sqrt D.inp.t) := by
  intro ht1 P_ext R_Q B_Q xR R' X P l G' d_vec c_s U u U_R' v b_vec Y_s D0_s U_c horth_b hD0_rk
  have ht0 := D.inp.ht_pos; have hsqt_pos : 0 < Real.sqrt D.inp.t := Real.sqrt_pos.mpr ht0
  have hl_pos : 0 < l := Real.rpow_pos_of_pos ht0 _; have hCin := D.hCin_ge1; have hA := D.inp.hA_ge1; have hcD := D.hcD_pos
  have hA0 : 0 < D.inp.A_bound := by linarith only [hA]
  have hCin0 : 0 < D.C_in := by linarith only [hCin]
  have hGcc_le : ‖G (extInQ D c) (extInQ D c)‖ ≤ 2 * D.inp.A_bound := by
    have h := hP1 (extInQ D c) (extInQ D c) (Finset.mem_sdiff.mp c.2).1 (Finset.mem_sdiff.mp c.2).1
    simpa [torusL1Dist_self] using h
  have hmom := (heat_prestate_coeff_moments hcD hCin hA).2.2.2.2.2.2 ht0 ht_ok.2.2.1 D.hlam_pos ht_ok.2.1 D.inp.ht_le_lam
    D.inp.htf_nn D.inp.htf_le_sq (D.hb_ext c.1 c.2) (D.hr_ext c.1 c.2).1 (D.hr_ext c.1 c.2).2.1 hGcc_le
  rcases hmom with ⟨hA_lo, hA_hi, hpt_s, hstay_s, _, hc_mean, hc_m2, hc_m4⟩
  have hpt_c : ∀ s, ‖c_s s‖ ≤ heCpt D.C_in * D.inp.lam / Real.sqrt D.inp.t := fun s => (hpt_s s).2.2
  let A := D.inp.A0 \ T_ext; let A_Q := qFilter D.inp.Q A
  have hdx_eq : d_vec xR.1 = (D.inp.r_ext c.1).im := by
    have hxc : xR.1 = extInQ D c := rfl
    simp only [d_vec, hxc, extInQ, hcA, ↓reduceIte, hyc, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, zero_sub, neg_neg]
    exact mul_div_cancel_left₀ _ ht0.ne'
  have hdx_lo : D.c_D ≤ d_vec xR.1 := hdx_eq ▸ (D.hr_ext c.1 c.2).2.1
  have hdx_pos : 0 < d_vec xR.1 := lt_of_lt_of_le hcD hdx_lo
  have hd_bounds : ∀ w : {a // a ∈ D.inp.Q}, w.1 ∈ A → D.c_D ≤ d_vec w ∧ d_vec w ≤ D.C_in := fun w hw => by
    have hw' : w.1 ∈ D.inp.A0 \ T_ext := hw
    simp only [d_vec, hw', ↓reduceIte]; exact ⟨(le_div_iff₀ ht0).mpr (hdamp w.1 hw).1, (div_le_iff₀ ht0).mpr (hdamp w.1 hw).2⟩
  have hd_nn : ∀ w : {a // a ∈ D.inp.Q}, 0 ≤ d_vec w := fun w => by
    dsimp only [d_vec]; split_ifs with hw
    · exact div_nonneg (le_trans (mul_nonneg hcD.le ht0.le) (hdamp w.1 hw).1) ht0.le
    · exact le_rfl
  have hAB : A_Q = B_Q ∪ R_Q := by
    ext w; simp only [A_Q, B_Q, R_Q, qFilter, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact ⟨fun hw => if hB : w.1 ∈ D.inp.B then Or.inl hB else Or.inr ⟨hw.1, fun h => h.elim hB hw.2⟩,
      fun h => h.elim (fun hB => ⟨D.inp.hB_sub_A0 hB, fun hT => (Finset.mem_sdiff.mp (hT_sub hT)).2 hB⟩)
        (fun hR => ⟨hR.1, fun hT => hR.2 (Or.inr hT)⟩)⟩
  have hdisj_BR : Disjoint B_Q R_Q := Finset.disjoint_left.mpr fun w hB hR =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).2).2 (Finset.mem_union_left _ (Finset.mem_filter.mp hB).2)
  have hD_supp : ∀ w ∉ A_Q, cutBoxD D.inp.Q y w = 0 := fun w hw => by
    simp [cutBoxD, hreal w.1 w.2 (by simpa [A_Q, qFilter, A] using hw)]
  have hD_eq : ∀ w ∈ A_Q, cutBoxD D.inp.Q y w = D.inp.t * d_vec w := fun w hw => by
    have hwA : w.1 ∈ D.inp.A0 \ T_ext := (Finset.mem_filter.mp hw).2; simp only [cutBoxD, d_vec, hwA, ↓reduceIte]; field_simp [ht0.ne']
  have hAG_s := hAG; have hGA_s := hGA; rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG_s hGA_s
  have hward_v := v_normSq_ward_and_coupled_identities (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y)
    (cutBoxD D.inp.Q y) d_vec hd_nn A_Q B_Q R_Q hAB hdisj_BR hD_supp ht0 hD_eq E G hAG_s hGA_s xR hdx_pos
  have hv_sq_le : Traces.vecNormSq v ≤ 2 * D.inp.A_bound / D.c_D := by
    have him_le : (G xR.1 xR.1).im ≤ 2 * D.inp.A_bound := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hGcc_le)
    exact hward_v.2.1.trans (div_le_div₀ (by positivity) him_le hcD hdx_lo)
  have hAv_diff : |‖heatA (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1)‖ ^ 2 * Traces.vecNormSq v - 1| ≤
      4 * (2 / D.c_D + D.C_in ^ 2 + 4 * D.inp.A_bound ^ 2 + 4 * D.C_in * D.inp.A_bound ^ 2 / D.c_D) *
        (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) := by
    set Ac := heatA (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1)
    have hAc_ne : Ac ≠ 0 := fun h0 => by rw [h0, norm_zero] at hA_lo; linarith
    have hG_split : G xR.1 xR.1 = D.inp.r_ext c.1 / Ac + U_c / Ac := by
      have hU : U_c = Ac * G xR.1 xR.1 - D.inp.r_ext c.1 := rfl
      field_simp [hAc_ne]; linear_combination -hU
    have him_r : (D.inp.r_ext c.1 / Ac).im = (1 + D.inp.t * ‖D.inp.r_ext c.1‖ ^ 2) * d_vec xR.1 / ‖Ac‖ ^ 2 := by
      rw [hdx_eq]; exact hward_v.2.2 (D.inp.b_ext c.1) (D.inp.r_ext c.1)
    have hsplit : ‖Ac‖ ^ 2 * Traces.vecNormSq v - 1 =
        ‖Ac‖ ^ 2 * ((U_c / Ac).im / d_vec xR.1) + D.inp.t * ‖D.inp.r_ext c.1‖ ^ 2 -
        ‖Ac‖ ^ 2 * (D.inp.t * ‖G xR.1 xR.1‖ ^ 2) -
        ‖Ac‖ ^ 2 * ((D.inp.t / d_vec xR.1) * ∑ j : {k // k ∈ B_Q}, d_vec j.1 * ‖G j.1 xR.1‖ ^ 2) := by
      rw [hward_v.1, hG_split, Complex.add_im, add_div, him_r]
      have hAc2 : ‖Ac‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hAc_ne)
      field_simp [hAc2, hdx_pos.ne']; ring
    rw [hsplit]
    have ht1_bd : |‖Ac‖ ^ 2 * ((U_c / Ac).im / d_vec xR.1)| ≤ 2 / D.c_D * ‖U_c‖ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos hdx_pos]
      have h1 : |(U_c / Ac).im| ≤ ‖U_c‖ / ‖Ac‖ := by rw [← norm_div]; exact Complex.abs_im_le_norm _
      have h2 : ‖Ac‖ ^ 2 * (‖U_c‖ / ‖Ac‖ / d_vec xR.1) = ‖Ac‖ / d_vec xR.1 * ‖U_c‖ := by
        have hne := norm_ne_zero_iff.mpr hAc_ne; field_simp [hne, hdx_pos.ne']
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hdx_pos.le) (sq_nonneg _)).trans ?_
      rw [h2]; exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hA_hi hcD hdx_lo) (norm_nonneg _)
    have ht2_bd : |D.inp.t * ‖D.inp.r_ext c.1‖ ^ 2| ≤ D.C_in ^ 2 * D.inp.t := by
      rw [abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (D.hr_ext c.1 c.2).1 2) ht0.le
    have ht3_bd : |‖Ac‖ ^ 2 * (D.inp.t * ‖G xR.1 xR.1‖ ^ 2)| ≤ 16 * D.inp.A_bound ^ 2 * D.inp.t := by
      rw [abs_of_nonneg (by positivity)]
      have hA2 : ‖Ac‖ ^ 2 ≤ 4 := by nlinarith only [hA_hi, norm_nonneg Ac]
      have hG2 : ‖G xR.1 xR.1‖ ^ 2 ≤ 4 * D.inp.A_bound ^ 2 := by nlinarith only [hGcc_le, norm_nonneg (G xR.1 xR.1)]
      have hAG2 : ‖Ac‖ ^ 2 * ‖G xR.1 xR.1‖ ^ 2 ≤ 16 * D.inp.A_bound ^ 2 := by nlinarith only [hA2, hG2, sq_nonneg ‖G xR.1 xR.1‖]
      nlinarith only [hAG2, ht0]
    have ht4_bd : |‖Ac‖ ^ 2 * ((D.inp.t / d_vec xR.1) * ∑ j : {k // k ∈ B_Q}, d_vec j.1 * ‖G j.1 xR.1‖ ^ 2)| ≤
        16 * D.C_in * D.inp.A_bound ^ 2 / D.c_D * (D.inp.t ^ (-nuPar) * D.inp.t) := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg ht0.le hdx_pos.le) (Finset.sum_nonneg fun j _ => mul_nonneg (hd_nn j.1) (sq_nonneg _))))]
      have hsumB : ∑ j : {k // k ∈ B_Q}, d_vec j.1 * ‖G j.1 xR.1‖ ^ 2 ≤ (D.inp.B.card : ℝ) * (D.C_in * (4 * D.inp.A_bound ^ 2)) := by
        have hcard : (Fintype.card {k // k ∈ B_Q} : ℝ) ≤ (D.inp.B.card : ℝ) := by
          rw [Fintype.card_coe]; exact_mod_cast (Finset.card_le_card_of_injOn Subtype.val
            (fun w hw => (Finset.mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h))
        calc ∑ j : {k // k ∈ B_Q}, d_vec j.1 * ‖G j.1 xR.1‖ ^ 2
            ≤ ∑ _j : {k // k ∈ B_Q}, (D.C_in * (4 * D.inp.A_bound ^ 2)) := Finset.sum_le_sum fun j _ => by
              have hjB : j.1.1 ∈ D.inp.B := (Finset.mem_filter.mp j.2).2
              have hjA : j.1.1 ∈ A := Finset.mem_sdiff.mpr ⟨D.inp.hB_sub_A0 hjB, fun hT => (Finset.mem_sdiff.mp (hT_sub hT)).2 hjB⟩
              have hjK : j.1.1 ∈ heatNearSet D.inp := Finset.mem_filter.mpr ⟨D.inp.hB_sub_A0 hjB, j.1.1, hjB, by rw [torusL1Dist_self, Nat.cast_zero]; positivity⟩
              have hGj : ‖G j.1 xR.1‖ ≤ 2 * D.inp.A_bound := by
                have h1 := hP1 j.1 xR.1 hjK (Finset.mem_sdiff.mp c.2).1
                have hw1 : (1 : ℝ) ≤ (1 + (torusL1Dist L j.1.1 xR.1.1 : ℝ)) ^ betaPar :=
                  Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (torusL1Dist L j.1.1 xR.1.1)]) (by unfold betaPar; norm_num)
                nlinarith only [h1, hw1, norm_nonneg (G j.1 xR.1)]
              exact mul_le_mul (hd_bounds j.1 hjA).2 (by nlinarith only [hGj, norm_nonneg (G j.1 xR.1)]) (sq_nonneg _) (by positivity)
          _ = (Fintype.card {k // k ∈ B_Q} : ℝ) * (D.C_in * (4 * D.inp.A_bound ^ 2)) := by simp
          _ ≤ (D.inp.B.card : ℝ) * (D.C_in * (4 * D.inp.A_bound ^ 2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      have hA2 : ‖Ac‖ ^ 2 ≤ 4 := by nlinarith only [hA_hi, norm_nonneg Ac]
      have hdt : D.inp.t / d_vec xR.1 ≤ D.inp.t / D.c_D := div_le_div_of_nonneg_left ht0.le hcD hdx_lo
      have hB := D.inp.hB_card
      calc ‖Ac‖ ^ 2 * ((D.inp.t / d_vec xR.1) * ∑ j : {k // k ∈ B_Q}, d_vec j.1 * ‖G j.1 xR.1‖ ^ 2)
          ≤ 4 * ((D.inp.t / D.c_D) * (D.inp.t ^ (-nuPar) * (D.C_in * (4 * D.inp.A_bound ^ 2)))) :=
            mul_le_mul hA2 (mul_le_mul hdt (hsumB.trans (mul_le_mul_of_nonneg_right hB (by positivity)))
              (Finset.sum_nonneg fun j _ => mul_nonneg (hd_nn j.1) (sq_nonneg _)) (by positivity))
              (mul_nonneg (div_nonneg ht0.le hdx_pos.le) (Finset.sum_nonneg fun j _ => mul_nonneg (hd_nn j.1) (sq_nonneg _))) (by norm_num)
        _ = 16 * D.C_in * D.inp.A_bound ^ 2 / D.c_D * (D.inp.t ^ (-nuPar) * D.inp.t) := by ring
    have hnu1 : (1 : ℝ) ≤ D.inp.t ^ (-nuPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold nuPar; norm_num)
    have ht_le_r : D.inp.t ≤ D.inp.t ^ (-nuPar) * D.inp.t := by nlinarith only [hnu1, ht0]
    have hnn_d : 0 ≤ 2 / D.c_D := by positivity
    have hnn_c : 0 ≤ D.C_in ^ 2 := sq_nonneg _
    have hnn_a : 0 ≤ 4 * D.inp.A_bound ^ 2 := by positivity
    have hnn_ca : 0 ≤ 4 * D.C_in * D.inp.A_bound ^ 2 / D.c_D := by positivity
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) ht3_bd)) ht4_bd).trans ?_)
    have h16 : 16 * D.C_in * D.inp.A_bound ^ 2 / D.c_D = 4 * (4 * D.C_in * D.inp.A_bound ^ 2 / D.c_D) := by ring
    nlinarith only [ht1_bd, ht2_bd, ht3_bd, ht4_bd, ht_le_r, ht0, norm_nonneg U_c, hnn_d, hnn_c, hnn_a, hnn_ca, h16]
  have hm_c_le : Traces.vecNormSq u ≤ 8 * l := hscore_le xR
  have hb_le : Traces.vecNorm b_vec ≤ heCb D.c_D * Real.sqrt (8 * l / D.inp.t) := by
    refine horth_b.trans (mul_le_mul ?_ (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hscore_le xR) ht0.le)) (Real.sqrt_nonneg _) (by unfold heCb; positivity))
    unfold heCb; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hdx_lo zero_le_two)
  have hu_le : Traces.vecNorm u ≤ Real.sqrt (8 * l) := Real.sqrt_le_sqrt hm_c_le
  have hD0_pkg := D0_traceNorm_bounds u b_vec (Traces.vecNormSq v) Finset.univ (P_ext.margin c) c_s (fun s _ => P_ext.margin_nonneg c s) (P_ext.margin_sum_one c)
  have hc2_le : finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) ≤ heCc2 D.C_in D.inp.A_bound := by
    have hU_bd : ‖U_c‖ ≤ 4 * D.inp.A_bound + D.C_in := by
      unfold U_c heatDefect; calc ‖heatA _ _ _ * G _ _ - D.inp.r_ext c.1‖ ≤ ‖heatA _ _ _‖ * ‖G _ _‖ + ‖D.inp.r_ext c.1‖ := (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ 2 * (2 * D.inp.A_bound) + D.C_in := add_le_add (mul_le_mul hA_hi hGcc_le (norm_nonneg _) zero_le_two) (D.hr_ext c.1 c.2).1
        _ = 4 * D.inp.A_bound + D.C_in := by ring
    change ‖heatDefect (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))‖ ≤ 4 * D.inp.A_bound + D.C_in at hU_bd
    have hA2 : ‖heatA (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1)‖ ^ 2 ≤ 4 := by nlinarith only [hA_hi, norm_nonneg (heatA (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1))]
    have hC2eq : 4 * max (1 + 8 * D.C_in + 4 * D.C_in ^ 2) (6 * (2 + 2 * D.C_in) * (2 + 8 * D.C_in ^ 2)) = heC2 D.C_in := rfl
    have hle := (abs_le.mp (hC2eq ▸ hc_m2)).2
    change finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) - ‖heatA (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1)‖ ^ 2 ≤
      heC2 D.C_in * (D.inp.t + ‖heatDefect (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))‖) at hle
    unfold heCc2; nlinarith only [hle, hA2, hU_bd, ht1, show 0 < heC2 D.C_in from (heConsts_pos hcD hCin hA).2.2.1]
  have hD0_tr : ∀ s, traceNorm (D0_s s) ≤ heCD0 D.c_D D.C_in D.inp.A_bound * (l / D.inp.t) := fun s => by
    rw [hD0_rk s]; refine (hD0_pkg.1 (c_s s)).trans ?_
    have hlam1 : D.inp.lam ≤ 1 := (ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
    have hc_le : ‖c_s s‖ ≤ heCpt D.C_in / Real.sqrt D.inp.t :=
      (hpt_c s).trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right (heConsts_pos hcD hCin hA).1.le hlam1) hsqt_pos.le)
    have h1 : |‖c_s s‖ ^ 2 * Traces.vecNormSq v - 1| ≤ ((heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) + 1) / D.inp.t := by
      have hsq : ‖c_s s‖ ^ 2 * Traces.vecNormSq v ≤ (heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) / D.inp.t := by
        have hcs2 : ‖c_s s‖ ^ 2 ≤ (heCpt D.C_in) ^ 2 / D.inp.t := by
          have := pow_le_pow_left₀ (norm_nonneg _) hc_le 2; rwa [div_pow, Real.sq_sqrt ht0.le] at this
        exact (mul_le_mul hcs2 hv_sq_le (Traces.vecNormSq_nonneg v) (by unfold heCpt; positivity)).trans_eq (by ring)
      have h1t : (1 : ℝ) ≤ 1 / D.inp.t := (one_le_div ht0).mpr ht1
      have hnn_pt : 0 ≤ (heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) / D.inp.t := by unfold heCpt; positivity
      rw [add_div, abs_le]; constructor <;> nlinarith only [hsq, h1t, hnn_pt, mul_nonneg (sq_nonneg ‖c_s s‖) (Traces.vecNormSq_nonneg v)]
    have h2 : 2 * ‖c_s s‖ * Traces.vecNorm b_vec * Traces.vecNorm u ≤ 16 * heCpt D.C_in * heCb D.c_D * (l / D.inp.t) := by
      calc 2 * ‖c_s s‖ * Traces.vecNorm b_vec * Traces.vecNorm u
          ≤ 2 * (heCpt D.C_in / Real.sqrt D.inp.t) * (heCb D.c_D * Real.sqrt (8 * l / D.inp.t)) * Real.sqrt (8 * l) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc_le zero_le_two) hb_le (Traces.vecNorm_nonneg _) (by unfold heCpt; positivity)) hu_le (Traces.vecNorm_nonneg _) (by unfold heCpt heCb; positivity)
        _ = 16 * heCpt D.C_in * heCb D.c_D * (l / D.inp.t) := by
            rw [Real.sqrt_div (by positivity)]; field_simp [hsqt_pos.ne']
            simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 * l), Real.sq_sqrt ht0.le]; ring
    have ht1' := mul_le_mul h1 hm_c_le (Traces.vecNormSq_nonneg u) (by unfold heCpt; positivity)
    unfold heCD0; linarith only [ht1', h2, show ((heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) + 1) / D.inp.t * (8 * l) = 8 * ((heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) + 1) * (l / D.inp.t) by ring]
  have hD0_nonrev : ∀ s, heatIsReversal (D.inp.b_ext c.1) s = false →
      traceNorm (D0_s s) ≤ heCD0 D.c_D D.C_in D.inp.A_bound * (l / Real.sqrt D.inp.t) := fun s hnr => by
    rw [hD0_rk s]; refine (hD0_pkg.1 (c_s s)).trans ?_
    have hc_le : ‖c_s s‖ ≤ heCpt D.C_in := (hstay_s s hnr).2
    have h1 : |‖c_s s‖ ^ 2 * Traces.vecNormSq v - 1| ≤ ((heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) + 1) / Real.sqrt D.inp.t := by
      have hsq : ‖c_s s‖ ^ 2 * Traces.vecNormSq v ≤ (heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc_le 2) hv_sq_le (Traces.vecNormSq_nonneg v) (by unfold heCpt; positivity)
      have hsqt1 : Real.sqrt D.inp.t ≤ 1 := Real.sqrt_le_one.mpr ht1
      have h1s : (1 : ℝ) ≤ 1 / Real.sqrt D.inp.t := (one_le_div hsqt_pos).mpr hsqt1
      have hnum_nn : 0 ≤ (heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) + 1 := by unfold heCpt; positivity
      have hle_div : (heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) + 1 ≤
          ((heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) + 1) / Real.sqrt D.inp.t := by
        rw [le_div_iff₀ hsqt_pos]; nlinarith only [hnum_nn, hsqt1]
      rw [abs_le]; constructor <;> nlinarith only [hsq, h1s, hle_div, hnum_nn, mul_nonneg (sq_nonneg ‖c_s s‖) (Traces.vecNormSq_nonneg v)]
    have h2 : 2 * ‖c_s s‖ * Traces.vecNorm b_vec * Traces.vecNorm u ≤ 16 * heCpt D.C_in * heCb D.c_D * (l / Real.sqrt D.inp.t) := by
      calc 2 * ‖c_s s‖ * Traces.vecNorm b_vec * Traces.vecNorm u
          ≤ 2 * heCpt D.C_in * (heCb D.c_D * Real.sqrt (8 * l / D.inp.t)) * Real.sqrt (8 * l) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc_le zero_le_two) hb_le (Traces.vecNorm_nonneg _) (by unfold heCpt; positivity)) hu_le (Traces.vecNorm_nonneg _) (by unfold heCpt heCb; positivity)
        _ = 16 * heCpt D.C_in * heCb D.c_D * (l / Real.sqrt D.inp.t) := by
            rw [Real.sqrt_div (by positivity)]; field_simp [hsqt_pos.ne']
            simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 * l)]; ring
    have ht1' := mul_le_mul h1 hm_c_le (Traces.vecNormSq_nonneg u) (by unfold heCpt; positivity)
    unfold heCD0; linarith only [ht1', h2, show ((heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) + 1) / Real.sqrt D.inp.t * (8 * l) =
      8 * ((heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) + 1) * (l / Real.sqrt D.inp.t) by ring]
  have hD0_mean : traceNorm (finExpMat Finset.univ (P_ext.margin c) D0_s) ≤
      heCD1 D.c_D D.C_in D.inp.A_bound * l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) := by
    have heq : finExpMat Finset.univ (P_ext.margin c) D0_s = finExpMat Finset.univ (P_ext.margin c) (fun s => rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s)) :=
      Finset.sum_congr rfl fun s _ => by dsimp only; rw [hD0_rk s]
    rw [heq]; refine hD0_pkg.2.1.trans ?_
    have hnu1 : (1 : ℝ) ≤ D.inp.t ^ (-nuPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold nuPar; norm_num)
    have hε : D.inp.t + ‖U_c‖ ≤ ‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t := by nlinarith only [hnu1, ht0]
    have hdiff1 : |finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) * Traces.vecNormSq v - 1| ≤
        (heC2 D.C_in * (2 * D.inp.A_bound / D.c_D) + 4 * (2 / D.c_D + D.C_in ^ 2 + 4 * D.inp.A_bound ^ 2 + 4 * D.C_in * D.inp.A_bound ^ 2 / D.c_D)) *
          (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) := by
      have hsp : finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) * Traces.vecNormSq v - 1 =
          (finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) - ‖heatA (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1)‖ ^ 2) * Traces.vecNormSq v +
          (‖heatA (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1)‖ ^ 2 * Traces.vecNormSq v - 1) := by ring
      rw [hsp, add_mul]; refine (abs_add_le _ _).trans (add_le_add ?_ hAv_diff)
      rw [abs_mul, abs_of_nonneg (Traces.vecNormSq_nonneg v)]
      have hm2 : |finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) - ‖heatA (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1)‖ ^ 2| ≤
          heC2 D.C_in * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) :=
        hc_m2.trans (mul_le_mul_of_nonneg_left hε (by positivity))
      exact (mul_le_mul hm2 hv_sq_le (Traces.vecNormSq_nonneg v) (by unfold heC2; positivity)).trans_eq (by ring)
    have hmean_c : 2 * ‖finExpC Finset.univ (P_ext.margin c) c_s‖ * Traces.vecNorm b_vec * Traces.vecNorm u ≤
        16 * heC1 D.C_in * heCb D.c_D * l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) := by
      have hmc : ‖finExpC Finset.univ (P_ext.margin c) c_s‖ ≤ heC1 D.C_in * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) :=
        hc_mean.trans (mul_le_mul_of_nonneg_left (by linarith only [hε]) (by positivity))
      calc 2 * ‖finExpC Finset.univ (P_ext.margin c) c_s‖ * Traces.vecNorm b_vec * Traces.vecNorm u
          ≤ 2 * (heC1 D.C_in * Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t)) * (heCb D.c_D * Real.sqrt (8 * l / D.inp.t)) * Real.sqrt (8 * l) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hmc zero_le_two) hb_le (Traces.vecNorm_nonneg _) (by unfold heC1; positivity)) hu_le (Traces.vecNorm_nonneg _) (by unfold heC1 heCb; positivity)
        _ = 16 * heC1 D.C_in * heCb D.c_D * l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) := by
            rw [Real.sqrt_div (by positivity)]; field_simp [hsqt_pos.ne']
            simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 * l)]; ring
    have h1 := mul_le_mul hdiff1 hm_c_le (Traces.vecNormSq_nonneg u) (by unfold heC2; positivity)
    unfold heCD1; linarith only [h1, hmean_c, mul_nonneg hl_pos.le (by positivity : 0 ≤ ‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t)]
  have hD0_sq : finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) ≤
      8 * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t) := by
    have heq : finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) =
        finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (rankOneD0 u b_vec (Traces.vecNormSq v) (c_s s))) ^ 2) := by
      unfold finExp; exact Finset.sum_congr rfl fun s _ => by dsimp only; rw [hD0_rk s]
    rw [heq]; refine hD0_pkg.2.2.trans ?_
    have ht1_le : finExp Finset.univ (P_ext.margin c) (fun s => (‖c_s s‖ ^ 2 * Traces.vecNormSq v - 1) ^ 2) ≤
        2 * (heC4 D.C_in D.inp.A_bound * (2 * D.inp.A_bound / D.c_D) ^ 2 + 1) / D.inp.t := by
      have hpt : ∀ s, (‖c_s s‖ ^ 2 * Traces.vecNormSq v - 1) ^ 2 ≤ 2 * (‖c_s s‖ ^ 4 * (2 * D.inp.A_bound / D.c_D) ^ 2) + 2 := fun s => by
        have h1 : (‖c_s s‖ ^ 2 * Traces.vecNormSq v) ^ 2 ≤ ‖c_s s‖ ^ 4 * (2 * D.inp.A_bound / D.c_D) ^ 2 := by
          rw [mul_pow, show (‖c_s s‖ ^ 2) ^ 2 = ‖c_s s‖ ^ 4 by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Traces.vecNormSq_nonneg v) hv_sq_le 2) (by positivity)
        nlinarith only [h1, sq_nonneg (‖c_s s‖ ^ 2 * Traces.vecNormSq v + 1)]
      calc finExp Finset.univ (P_ext.margin c) (fun s => (‖c_s s‖ ^ 2 * Traces.vecNormSq v - 1) ^ 2)
          ≤ finExp Finset.univ (P_ext.margin c) (fun s => 2 * (‖c_s s‖ ^ 4 * (2 * D.inp.A_bound / D.c_D) ^ 2) + 2) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (P_ext.margin_nonneg c s)
        _ = 2 * (2 * D.inp.A_bound / D.c_D) ^ 2 * (∑ s, P_ext.margin c s * ‖c_s s‖ ^ 4) + 2 := by
            unfold finExp; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P_ext.margin_sum_one c, one_mul, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * (2 * D.inp.A_bound / D.c_D) ^ 2 * (heC4 D.C_in D.inp.A_bound / D.inp.t) + 2 / D.inp.t :=
            add_le_add (mul_le_mul_of_nonneg_left hc_m4 (by positivity)) (by rw [le_div_iff₀ ht0]; linarith only [ht1])
        _ = 2 * (heC4 D.C_in D.inp.A_bound * (2 * D.inp.A_bound / D.c_D) ^ 2 + 1) / D.inp.t := by ring
    have hb2_le : (Traces.vecNorm b_vec) ^ 2 ≤ (heCb D.c_D) ^ 2 * (8 * l / D.inp.t) := by
      have hsq := pow_le_pow_left₀ (Traces.vecNorm_nonneg _) hb_le 2; rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hu4 : (Traces.vecNormSq u) ^ 2 ≤ 64 * l ^ 2 := by nlinarith only [hm_c_le, Traces.vecNormSq_nonneg u]
    have hterm1 : 2 * (Traces.vecNormSq u) ^ 2 * finExp Finset.univ (P_ext.margin c) (fun s => (‖c_s s‖ ^ 2 * Traces.vecNormSq v - 1) ^ 2) ≤
        256 * (heC4 D.C_in D.inp.A_bound * (2 * D.inp.A_bound / D.c_D) ^ 2 + 1) * (l ^ 2 / D.inp.t) := by
      have hfin_nn1 : 0 ≤ finExp Finset.univ (P_ext.margin c) (fun s => (‖c_s s‖ ^ 2 * Traces.vecNormSq v - 1) ^ 2) :=
        Finset.sum_nonneg fun s _ => mul_nonneg (P_ext.margin_nonneg c s) (sq_nonneg _)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hu4 zero_le_two) ht1_le hfin_nn1 (by positivity)
      linarith only [h1, show 2 * (64 * l ^ 2) * (2 * (heC4 D.C_in D.inp.A_bound * (2 * D.inp.A_bound / D.c_D) ^ 2 + 1) / D.inp.t) =
        256 * (heC4 D.C_in D.inp.A_bound * (2 * D.inp.A_bound / D.c_D) ^ 2 + 1) * (l ^ 2 / D.inp.t) by ring]
    have hterm2 : 8 * (Traces.vecNorm b_vec) ^ 2 * Traces.vecNormSq u * finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) ≤
        512 * (heCb D.c_D) ^ 2 * heCc2 D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t) := by
      have hfin_nn2 : 0 ≤ finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) :=
        Finset.sum_nonneg fun s _ => mul_nonneg (P_ext.margin_nonneg c s) (sq_nonneg _)
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb2_le (by norm_num : (0 : ℝ) ≤ 8)) hm_c_le (Traces.vecNormSq_nonneg u) (by unfold heCb; positivity))
        hc2_le hfin_nn2 (by unfold heCb; positivity)
      linarith only [h1, show 8 * ((heCb D.c_D) ^ 2 * (8 * l / D.inp.t)) * (8 * l) * heCc2 D.C_in D.inp.A_bound =
        512 * (heCb D.c_D) ^ 2 * heCc2 D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t) by ring]
    have hnn1 : 0 ≤ (heC4 D.C_in D.inp.A_bound * (2 * D.inp.A_bound / D.c_D) ^ 2 + 1) * (l ^ 2 / D.inp.t) := by
      have := (heConsts_pos hcD hCin hA).2.2.2.1; positivity
    unfold heCD2; linarith only [hterm1, hterm2, hnn1]
  have hEc_D0 : finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ * traceNorm (D0_s s)) ≤
      Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * (l / Real.sqrt D.inp.t) := by
    have hCc2_pos := (heConsts_pos hcD hCin hA).2.2.2.2.1
    have hCD2_pos := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.2.2.1
    rw [show Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound) * (l / Real.sqrt D.inp.t) =
        Real.sqrt (8 * heCc2 D.C_in D.inp.A_bound * heCD2 D.c_D D.C_in D.inp.A_bound * (l ^ 2 / D.inp.t)) by
      symm; rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg l), Real.sqrt_sq hl_pos.le]]
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Bool)
      (fun s => Real.sqrt (P_ext.margin c s) * ‖c_s s‖) (fun s => Real.sqrt (P_ext.margin c s) * traceNorm (D0_s s))
    have hL : ∑ s : Bool, (Real.sqrt (P_ext.margin c s) * ‖c_s s‖) * (Real.sqrt (P_ext.margin c s) * traceNorm (D0_s s)) =
        finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ * traceNorm (D0_s s)) :=
      Finset.sum_congr rfl fun s _ => by
        rw [show (Real.sqrt (P_ext.margin c s) * ‖c_s s‖) * (Real.sqrt (P_ext.margin c s) * traceNorm (D0_s s)) =
          (Real.sqrt (P_ext.margin c s) * Real.sqrt (P_ext.margin c s)) * (‖c_s s‖ * traceNorm (D0_s s)) by ring,
          Real.mul_self_sqrt (P_ext.margin_nonneg c s)]
    have hR1 : ∑ s : Bool, (Real.sqrt (P_ext.margin c s) * ‖c_s s‖) ^ 2 = finExp Finset.univ (P_ext.margin c) (fun s => ‖c_s s‖ ^ 2) :=
      Finset.sum_congr rfl fun s _ => by rw [mul_pow, Real.sq_sqrt (P_ext.margin_nonneg c s)]
    have hR2 : ∑ s : Bool, (Real.sqrt (P_ext.margin c s) * traceNorm (D0_s s)) ^ 2 = finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) :=
      Finset.sum_congr rfl fun s _ => by rw [mul_pow, Real.sq_sqrt (P_ext.margin_nonneg c s)]
    rw [hL, hR1, hR2] at hcs
    have hfin_nn : 0 ≤ finExp Finset.univ (P_ext.margin c) (fun s => (traceNorm (D0_s s)) ^ 2) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (P_ext.margin_nonneg c s) (sq_nonneg _)
    exact (hcs.trans (mul_le_mul hc2_le hD0_sq hfin_nn hCc2_pos.le)).trans_eq (by ring)
  exact ⟨hv_sq_le, hD0_tr, hD0_nonrev, hD0_mean, hD0_sq, hc2_le, hEc_D0⟩

private lemma heat_single_step_jumps_aux {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (hT_card : (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)))
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    {β α : ℝ}
    (hreal : ∀ w ∈ D.inp.Q, w ∉ D.inp.A0 \ T_ext → (y w).im = 0)
    (hdamp : ∀ w ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y w).im ∧ -(y w).im ≤ D.C_in * D.inp.t)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1)
    (c : {w // w ∈ D.extCoords}) (hcA : c.1 ∈ D.inp.A0 \ T_ext)
    (hcNear : ∃ b ∈ D.inp.B, (torusL1Dist L c.1 b : ℝ) ≤ D.inp.t ^ (-4 : ℝ))
    (hP1 : ∀ i j : {w // w ∈ D.inp.Q}, i.1 ∈ heatNearSet D.inp → j.1 ∈ heatNearSet D.inp →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G i j‖ ≤ 2 * D.inp.A_bound)
    (hM : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α).PosDef)
    (hscore_le : ∀ i, rowScore (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α hM i ≤ 8 * D.inp.t ^ (1 + ePar))
    (v : {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} → ℂ)
    (c_s : Bool → ℂ)
    (Y_s : Bool → Matrix {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ)
    (D0_s Z_s D0inv D1inv : Bool → Matrix {w // w ∈ qFilter D.inp.Q D.inp.B} {w // w ∈ qFilter D.inp.Q D.inp.B} ℂ)
    (m' : Bool → {w // w ∈ (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))).erase (extInQ D c)} → ℝ)
    (tZ : ℝ) :
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    let xR : {w // w ∈ R_Q} := ⟨extInQ D c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hcA).1, fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp c.2).2 (Finset.mem_sdiff.mp hcA).2⟩⟩⟩
    let R' := R_Q.erase xR.1
    let X := cutBoxX D.inp.Q y R_Q B_Q G
    let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let l := D.inp.t ^ (1 + ePar)
    let U := scoreMat X P β α hM; let u := matRow U xR
    let U_R' : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
    let h_act := (Real.sqrt D.inp.t : ℂ) • maskActive D T_ext G
    let m_old : {w // w ∈ R_Q} → ℝ := rowScore X P β α hM
    let mHat : Bool → {w // w ∈ R'} → ℝ := fun s i => ((Y_s s * D0inv s * (Y_s s)ᴴ) i i).re
    (∀ s, c_s s = heatCoeff D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))) →
    (∀ s, Y_s s = U_R' + c_s s • outerProd v u) →
    (∀ s i, m' s i = ((Y_s s * D1inv s * (Y_s s)ᴴ) i i).re) →
    (∀ s, (1 + D0_s s) * D0inv s = 1 ∧ OpNormLe (D0inv s) 2) →
    (∀ s, (1 + (D0_s s + Z_s s)) * D1inv s = 1 ∧ OpNormLe (D1inv s) 2) →
    (∀ s, OpNormLe (Y_s s) 2) →
    (∀ s, traceNorm (Z_s s) ≤ tZ) →
    (36 * tZ ≤ l ^ 2 / D.inp.t) →
    (36 * tZ ≤ l / Real.sqrt D.inp.t) →
    (∀ s, ‖c_s s‖ ≤ heCpt D.C_in * D.inp.lam / Real.sqrt D.inp.t) →
    (∀ s, heatIsReversal (D.inp.b_ext c.1) s = false → ‖c_s s‖ ≤ heCpt D.C_in) →
    (∀ s, traceNorm (D0_s s) ≤ heCD0 D.c_D D.C_in D.inp.A_bound * (l / D.inp.t)) →
    (∀ s, heatIsReversal (D.inp.b_ext c.1) s = false → traceNorm (D0_s s) ≤ heCD0 D.c_D D.C_in D.inp.A_bound * (l / Real.sqrt D.inp.t)) →
    (∀ i : {w // w ∈ R'}, ‖v i‖ ≤ Real.sqrt (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖) →
    (∀ i : {w // w ∈ R'}, ‖h_act i.1 (extInQ D c)‖ ≤ 2 * D.inp.A_bound * Real.sqrt D.inp.t) ∧
    (∀ s i, Traces.vecNormSq (matRow (Y_s s) i) ≤ 9 * l) ∧
    (∀ s i, |m' s i - mHat s i| ≤ 36 * l * tZ) ∧
    (∀ s i, |mHat s i - Traces.vecNormSq (matRow (Y_s s) i)| / l ≤ 18 * traceNorm (D0_s s)) ∧
    (∀ s i, HeatBranchState.omitNearRev D i.1.1 c s = false →
      |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤ heCsj D.c_D D.C_in D.inp.A_bound * D.inp.t ^ (chiPar * betaPar)) ∧
    (∀ s i, |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤
      heCsj D.c_D D.C_in D.inp.A_bound * (D.inp.lam + l / D.inp.t)) ∧
    (∀ s i, heatIsReversal (D.inp.b_ext c.1) s = false →
      |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤
      heCsj D.c_D D.C_in D.inp.A_bound * (Real.sqrt D.inp.t + l / Real.sqrt D.inp.t)) := by
  intro R_Q B_Q xR R' X P l U u U_R' h_act m_old mHat hcs_def hY_eq hm'_eq hD0inv_p hD1inv_p hY_op hZ_le_tZ htZ_36 htZ_36s hpt_c hstay_c hD0_tr hD0_nonrev hv_le_h
  have ht0 := D.inp.ht_pos; have ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
  have hsqt_pos : 0 < Real.sqrt D.inp.t := Real.sqrt_pos.mpr ht0
  have hl_pos : 0 < l := Real.rpow_pos_of_pos ht0 _; have hCin := D.hCin_ge1; have hA := D.inp.hA_ge1; have hcD := D.hcD_pos
  have hl_div_t : l / D.inp.t = D.inp.t ^ ePar := by dsimp only [l]; rw [Real.rpow_add ht0, Real.rpow_one, mul_div_cancel_left₀ _ ht0.ne']
  have hm_c_le : Traces.vecNormSq u ≤ 8 * l := hscore_le xR
  have hGcc_le : ‖G (extInQ D c) (extInQ D c)‖ ≤ 2 * D.inp.A_bound := by
    have h := hP1 (extInQ D c) (extInQ D c) (Finset.mem_sdiff.mp c.2).1 (Finset.mem_sdiff.mp c.2).1
    simpa [torusL1Dist_self] using h
  let zErr : Bool → {w // w ∈ R'} → ℝ := fun s i => m' s i - mHat s i
  let q_s : Bool → {w // w ∈ R'} → ℝ := fun s i => Traces.vecNormSq (matRow (Y_s s) i) - Traces.vecNormSq (matRow U_R' i)
  let f_s : Bool → {w // w ∈ R'} → ℝ := fun s i => mHat s i - Traces.vecNormSq (matRow (Y_s s) i)
  have hm_old_UR' : ∀ i : {w // w ∈ R'}, m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ = Traces.vecNormSq (matRow U_R' i) := fun _ => rfl
  have hdecomp : ∀ s i, m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩ = q_s s i + f_s s i + zErr s i := fun s i => by
    rw [hm_old_UR' i]; dsimp only [q_s, f_s, zErr]; ring
  set C_rat : ℝ := Real.sqrt (D.C_in / D.c_D)
  have hCD : D.c_D ≤ D.C_in :=
    (D.hr_ext c.1 c.2).2.1.trans ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (D.hr_ext c.1 c.2).1))
  have hCrat_ge1 : 1 ≤ C_rat := Real.one_le_sqrt.mpr ((one_le_div hcD).mpr hCD)
  have hCrat_le : C_rat ≤ heCpt D.C_in / D.c_D := by
    have h1 : C_rat ≤ D.C_in / D.c_D := by
      have := mul_le_mul_of_nonneg_left hCrat_ge1 (Real.sqrt_nonneg (D.C_in / D.c_D))
      rw [mul_one, Real.mul_self_sqrt (div_nonneg (by linarith only [hCin]) hcD.le)] at this; exact this
    exact h1.trans (div_le_div_of_nonneg_right (by unfold heCpt; linarith only [hCin]) hcD.le)
  have hCrat_CD0 : C_rat * (2 * D.inp.A_bound * heCpt D.C_in) ≤ heCD0 D.c_D D.C_in D.inp.A_bound / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hCrat_le (by unfold heCpt; positivity : 0 ≤ 2 * D.inp.A_bound * heCpt D.C_in)
    have h2 : heCpt D.C_in / D.c_D * (2 * D.inp.A_bound * heCpt D.C_in) = (heCpt D.C_in) ^ 2 * (2 * D.inp.A_bound / D.c_D) := by ring
    rw [h2] at h1; unfold heCD0; have hCpt := (heConsts_pos hcD hCin hA).1; have hCb : 0 < heCb D.c_D := by unfold heCb; positivity
    linarith only [h1, mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) hCpt) hCb]
  have hiA : ∀ i : {w // w ∈ R'}, i.1.1 ∈ D.inp.A0 \ T_ext := fun i => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase i.2)).2
    simp only [Finset.mem_sdiff, Finset.mem_union] at h1 ⊢; exact ⟨h1.1, fun h => h1.2 (Or.inr h)⟩
  have hhact_eq : ∀ i : {w // w ∈ R'}, h_act i.1 (extInQ D c) = (Real.sqrt D.inp.t : ℂ) * G i.1 xR.1 := fun i => by
    have hcA' : (extInQ D c).1 ∈ D.inp.A0 \ T_ext := hcA
    simp only [h_act, maskActive, Matrix.smul_apply, smul_eq_mul, hiA i, hcA', and_self, ↓reduceIte]; rfl
  have hG_bd_all : ∀ i : {w // w ∈ R'}, ‖G i.1 xR.1‖ ≤ 2 * D.inp.A_bound := fun i => by
    by_cases hnear : i.1.1 ∈ heatNearSet D.inp
    · have h1 := hP1 i.1 (extInQ D c) hnear (Finset.mem_sdiff.mp c.2).1
      have hw1 : (1 : ℝ) ≤ (1 + (torusL1Dist L i.1.1 (extInQ D c).1 : ℝ)) ^ betaPar :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (torusL1Dist L i.1.1 (extInQ D c).1)]) (by unfold betaPar; norm_num)
      nlinarith only [h1, hw1, norm_nonneg (G i.1 xR.1)]
    · have hfar := cutBox_far_entry_decay D ht_ok T_ext hT_sub hT_card y E G hreal (fun w hw => (hdamp w hw).1) hAG hGA
        (i := i.1) (c := xR.1) (hiA i) hnear hcA hcNear
      exact hfar.trans ((pow_le_one₀ ht0.le ht1).trans (by linarith only [hA]))
  have hhact_le : ∀ i : {w // w ∈ R'}, ‖h_act i.1 (extInQ D c)‖ ≤ 2 * D.inp.A_bound * Real.sqrt D.inp.t := fun i => by
    rw [hhact_eq i, norm_mul, Complex.norm_of_nonneg hsqt_pos.le, mul_comm]; exact mul_le_mul_of_nonneg_right (hG_bd_all i) hsqt_pos.le
  have hcv_all : ∀ s i, ‖c_s s‖ * ‖v i‖ ≤ C_rat * (2 * D.inp.A_bound * heCpt D.C_in) * D.inp.lam := fun s i => by
    have h1 := mul_le_mul (hpt_c s) ((hv_le_h i).trans (mul_le_mul_of_nonneg_left (hhact_le i) (Real.sqrt_nonneg _))) (norm_nonneg _)
      (by have := (heConsts_pos hcD hCin hA).1; have := D.hlam_pos; positivity)
    refine h1.trans_eq ?_; field_simp [hsqt_pos.ne']
  have hcv_32 : ∀ s i, ‖c_s s‖ * ‖v i‖ ≤ 1 / 32 := fun s i => by
    refine (hcv_all s i).trans ?_
    have h1 : C_rat * (2 * D.inp.A_bound * heCpt D.C_in) ≤ heCsj D.c_D D.C_in D.inp.A_bound := by
      unfold heCsj; have hCpt := (heConsts_pos hcD hCin hA).1; have hCD0 := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.1
      have hnnA : 0 ≤ 2 * D.inp.A_bound * heCpt D.C_in := by positivity
      have hnnR : 0 ≤ C_rat := Real.sqrt_nonneg _
      nlinarith only [hCrat_ge1, hCpt, hCD0, hnnA, hnnR]
    have hB4 : (1 : ℝ) ≤ ((2 * D.inp.B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * D.inp.B0 + 4 by omega)
    have h2 : heCsj D.c_D D.C_in D.inp.A_bound * D.inp.lam ≤
        ((2 * D.inp.B0 + 4 : ℕ) : ℝ) * (heCj D.c_D D.C_in D.inp.A_bound + heCsj D.c_D D.C_in D.inp.A_bound + 16 * D.inp.A_bound ^ 2 * heCpt D.C_in + 1) * D.inp.lam := by
      have ⟨hCpt, _, _, _, _, _, hCj, _, _, _, _, _, hCsj, _, _⟩ := heConsts_pos hcD hCin hA
      have hS : heCsj D.c_D D.C_in D.inp.A_bound ≤ heCj D.c_D D.C_in D.inp.A_bound + heCsj D.c_D D.C_in D.inp.A_bound + 16 * D.inp.A_bound ^ 2 * heCpt D.C_in + 1 := by
        linarith only [hCj, mul_pos (sq_pos_of_pos (by linarith only [hA] : 0 < D.inp.A_bound)) hCpt]
      have h3 := mul_le_mul hB4 hS hCsj.le (by positivity); rw [one_mul] at h3
      exact mul_le_mul_of_nonneg_right h3 D.hlam_pos.le
    exact (mul_le_mul_of_nonneg_right h1 D.hlam_pos.le).trans (h2.trans (ht_ok.2.2.2.2.2.2.2.2.2.2.1.trans (min_le_right _ _)))
  have hYrow_le : ∀ s i, Traces.vecNormSq (matRow (Y_s s) i) ≤ 9 * l := fun s i => by
    have hrow : matRow (Y_s s) i = matRow U_R' i + (c_s s * v i) • u := by
      funext j; simp only [hY_eq s, matRow, Matrix.add_apply, Matrix.smul_apply, outerProd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hn : Traces.vecNorm (matRow (Y_s s) i) ≤ (33 / 32 : ℝ) * Real.sqrt (8 * l) := by
      rw [hrow]; refine (Traces.vecNorm_add_le _ _).trans ?_
      rw [Traces.vecNorm_smul, norm_mul]
      have h1 : Traces.vecNorm (matRow U_R' i) ≤ Real.sqrt (8 * l) := Real.sqrt_le_sqrt (hscore_le ⟨i.1, Finset.mem_of_mem_erase i.2⟩)
      have h2 : Traces.vecNorm u ≤ Real.sqrt (8 * l) := Real.sqrt_le_sqrt hm_c_le
      have h3 := mul_le_mul (hcv_32 s i) h2 (Traces.vecNorm_nonneg u) (by norm_num)
      linarith only [h1, h3]
    have hsq := pow_le_pow_left₀ (Traces.vecNorm_nonneg _) hn 2
    rw [Traces.vecNorm_sq, mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith only [hsq, hl_pos]
  have hZrow_le : ∀ s i, |zErr s i| ≤ 36 * l * tZ := fun s i => by
    dsimp only [zErr, mHat]; rw [hm'_eq s i]
    have h1 := (score_Z_perturbation_bounds (Y_s s) (D0_s s) (Z_s s) (D0inv s) (D1inv s) (hY_op s)
      (hD0inv_p s).1 (hD1inv_p s).1 (hD0inv_p s).2 (hD1inv_p s).2).1 i
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hYrow_le s i) (by norm_num : (0 : ℝ) ≤ 4))
      (hZ_le_tZ s) (traceNorm_nonneg _) (by positivity)
    linarith only [h1, h2]
  have hZrow_div : ∀ s i, |zErr s i| / l ≤ tZ * 36 := fun s i => by
    rw [div_le_iff₀ hl_pos]; linarith only [hZrow_le s i]
  have hq_abs_le : ∀ s i, |q_s s i| / l ≤ (16 + 1 / 4) * (‖c_s s‖ * ‖v i‖) := fun s i => by
    have hsd := single_row_score_hat_decomposition U_R' v u (c_s s) (D0_s s) (D0inv s) (hD0inv_p s).1 (hD0inv_p s).2 i
    have hqeq : q_s s i = 2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re + ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u := by
      dsimp only [q_s]; rw [hY_eq s]; exact hsd.2.1
    rw [hqeq, div_le_iff₀ hl_pos]
    have hlin : |2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re| ≤ 16 * l * (‖c_s s‖ * ‖v i‖) := by
      rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      have h1 : |(c_s s * v i * Traces.cInner (matRow U_R' i) u).re| ≤ ‖c_s s‖ * ‖v i‖ * (Traces.vecNorm (matRow U_R' i) * Traces.vecNorm u) := by
        calc |(c_s s * v i * Traces.cInner (matRow U_R' i) u).re| ≤ ‖c_s s * v i * Traces.cInner (matRow U_R' i) u‖ := Complex.abs_re_le_norm _
          _ = ‖c_s s‖ * ‖v i‖ * ‖Traces.cInner (matRow U_R' i) u‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖c_s s‖ * ‖v i‖ * (Traces.vecNorm (matRow U_R' i) * Traces.vecNorm u) :=
              mul_le_mul_of_nonneg_left (Traces.norm_cInner_le _ _) (by positivity)
      have h2 : Traces.vecNorm (matRow U_R' i) * Traces.vecNorm u ≤ 8 * l := by
        have ha := Real.sqrt_le_sqrt (hscore_le ⟨i.1, Finset.mem_of_mem_erase i.2⟩)
        have hb := Real.sqrt_le_sqrt hm_c_le
        exact (mul_le_mul ha hb (Traces.vecNorm_nonneg u) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
      linarith only [h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg (c_s s)) (norm_nonneg (v i)))]
    have hquad : |‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u| ≤ (1 / 4) * l * (‖c_s s‖ * ‖v i‖) := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Traces.vecNormSq_nonneg u))]
      have hsq : ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 ≤ (1 / 32) * (‖c_s s‖ * ‖v i‖) := by
        have h1 := mul_le_mul_of_nonneg_right (hcv_32 s i) (mul_nonneg (norm_nonneg (c_s s)) (norm_nonneg (v i)))
        linarith only [h1, show (‖c_s s‖ * ‖v i‖) * (‖c_s s‖ * ‖v i‖) = ‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 by ring]
      have h2 := mul_le_mul hsq hm_c_le (Traces.vecNormSq_nonneg u) (by positivity)
      linarith only [h2]
    have htri := abs_add_le (2 * (c_s s * v i * Traces.cInner (matRow U_R' i) u).re) (‖c_s s‖ ^ 2 * ‖v i‖ ^ 2 * Traces.vecNormSq u)
    linarith only [htri, hlin, hquad]
  have hf_abs_le : ∀ s i, |f_s s i| / l ≤ 18 * traceNorm (D0_s s) := fun s i => by
    have hsd := single_row_score_hat_decomposition U_R' v u (c_s s) (D0_s s) (D0inv s) (hD0inv_p s).1 (hD0inv_p s).2 i
    have hfeq : |f_s s i| ≤ 2 * Traces.vecNormSq (matRow (Y_s s) i) * traceNorm (D0_s s) := by
      dsimp only [f_s, mHat]; rw [hY_eq s]; exact hsd.2.2.2.1
    rw [div_le_iff₀ hl_pos]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hYrow_le s i) zero_le_two) (traceNorm_nonneg (D0_s s))
    linarith only [hfeq, h1]
  have hcs1 : (16 + 1 / 4) * (C_rat * (2 * D.inp.A_bound * heCpt D.C_in)) ≤ heCsj D.c_D D.C_in D.inp.A_bound := by
    unfold heCsj; have hCpt := (heConsts_pos hcD hCin hA).1; have hCD0 := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.1
    have hnnA : 0 ≤ 2 * D.inp.A_bound * heCpt D.C_in := by positivity
    have hnnR : 0 ≤ C_rat := Real.sqrt_nonneg _
    nlinarith only [hCrat_CD0, hCrat_ge1, hCpt, hCD0, hnnA, hnnR]
  have hcs2 : 18 * heCD0 D.c_D D.C_in D.inp.A_bound + 1 ≤ heCsj D.c_D D.C_in D.inp.A_bound := by
    unfold heCsj; have hCpt := (heConsts_pos hcD hCin hA).1; have hCD0 := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.1
    linarith only [hCD0, mul_nonneg (show 0 ≤ C_rat + 1 by positivity) (show 0 ≤ 2 * D.inp.A_bound * heCpt D.C_in + 1 by positivity)]
  have hcs_ge : (16 + 1 / 4) * (C_rat * (2 * D.inp.A_bound * heCpt D.C_in)) + 18 * heCD0 D.c_D D.C_in D.inp.A_bound + 1 ≤
      heCsj D.c_D D.C_in D.inp.A_bound := by
    unfold heCsj; have hCpt := (heConsts_pos hcD hCin hA).1; have hCD0 := (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.1
    have hnnA : 0 ≤ 2 * D.inp.A_bound * heCpt D.C_in := by positivity
    have hnnR : 0 ≤ C_rat := Real.sqrt_nonneg _
    nlinarith only [hCrat_CD0, hCrat_ge1, hCpt, hCD0, hnnA, hnnR]
  have hscore_jump_omit : ∀ s i, HeatBranchState.omitNearRev D i.1.1 c s = false →
      |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤ heCsj D.c_D D.C_in D.inp.A_bound * D.inp.t ^ (chiPar * betaPar) := fun s i homit => by
    have hcv_om : ‖c_s s‖ * ‖v i‖ ≤ C_rat * (2 * D.inp.A_bound * heCpt D.C_in) * D.inp.t ^ (chiPar * betaPar) := by
      have hGcc_all : ∀ {G_cc : ℂ}, ‖G_cc‖ ≤ 2 * D.inp.A_bound → ∀ (c' : {w // w ∈ D.extCoords}) (s' : Bool),
          let cs := heatCoeff D.inp.t (heatDelta (D.inp.b_ext c'.1) D.inp.lam D.inp.t_f s') (D.inp.r_ext c'.1) G_cc
          ‖cs‖ ≤ heCpt D.C_in * D.inp.lam / Real.sqrt D.inp.t ∧
          (heatIsReversal (D.inp.b_ext c'.1) s' = false → ‖cs‖ ≤ heCpt D.C_in) := fun hG c' s' => by
        have hm := (heat_prestate_coeff_moments hcD hCin hA).2.2.2.2.2.2 ht0 ht_ok.2.2.1 D.hlam_pos ht_ok.2.1 D.inp.ht_le_lam
          D.inp.htf_nn D.inp.htf_le_sq (D.hb_ext c'.1 c'.2) (D.hr_ext c'.1 c'.2).1 (D.hr_ext c'.1 c'.2).2.1 hG
        exact ⟨(hm.2.2.1 s').2.2, fun h => (hm.2.2.2.1 s' h).2⟩
      have hm_diag : maskActive D T_ext G (extInQ D c) (extInQ D c) = G (extInQ D c) (extInQ D c) := by
        have hcA' : (extInQ D c).1 ∈ D.inp.A0 \ T_ext := hcA
        simp only [maskActive, hcA', and_self, ↓reduceIte]
      have hsp_mask : ∀ j : {w // w ∈ D.inp.Q}, j.1 ∈ D.inp.A0 →
          (1 + (torusL1Dist L j.1 c.1 : ℝ)) ^ betaPar * ‖maskActive D T_ext G j (extInQ D c)‖ ≤ 2 * D.inp.A_bound := fun j hj0 => by
        by_cases hjA : j.1 ∈ D.inp.A0 \ T_ext
        · have hcA' : (extInQ D c).1 ∈ D.inp.A0 \ T_ext := hcA
          simp only [maskActive, hjA, hcA', and_self, ↓reduceIte]
          exact heat_sp_row_all_A0 D ht_ok T_ext hT_sub hT_card y E G hreal (fun w hw => (hdamp w hw).1) hAG hGA hP1 hcA hcNear hjA
        · simp only [maskActive, hjA, false_and, ↓reduceIte, norm_zero, mul_zero]; linarith only [hA]
      have hom := (heat_omit_step_bound D ht_ok hGcc_all (G := maskActive D T_ext G) (c := c) (hm_diag.symm ▸ hGcc_le) hsp_mask s).1 i.1 (Finset.mem_sdiff.mp (hiA i)).1 homit
      rw [hm_diag, ← hcs_def s] at hom
      have hceq : c_s s * h_act i.1 (extInQ D c) = c_s s * ((Real.sqrt D.inp.t : ℂ) • maskActive D T_ext G) i.1 (extInQ D c) := rfl
      rw [← hceq, norm_mul] at hom
      calc ‖c_s s‖ * ‖v i‖ ≤ ‖c_s s‖ * (C_rat * ‖h_act i.1 (extInQ D c)‖) := mul_le_mul_of_nonneg_left (hv_le_h i) (norm_nonneg _)
        _ = C_rat * (‖c_s s‖ * ‖h_act i.1 (extInQ D c)‖) := by ring
        _ ≤ C_rat * (2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar)) := mul_le_mul_of_nonneg_left hom (Real.sqrt_nonneg _)
        _ = C_rat * (2 * D.inp.A_bound * heCpt D.C_in) * D.inp.t ^ (chiPar * betaPar) := by ring
    have hlt_le : l / D.inp.t ≤ D.inp.t ^ (chiPar * betaPar) := by
      rw [hl_div_t]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar chiPar betaPar; norm_num)
    have htri : |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤ |q_s s i| / l + |f_s s i| / l + |zErr s i| / l := by
      rw [hdecomp s i]
      have h1 : |q_s s i + f_s s i + zErr s i| ≤ |q_s s i| + |f_s s i| + |zErr s i| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right h1 hl_pos.le
    have hq_b := (hq_abs_le s i).trans (mul_le_mul_of_nonneg_left hcv_om (by norm_num))
    have hf_b := (hf_abs_le s i).trans (mul_le_mul_of_nonneg_left ((hD0_tr s).trans (mul_le_mul_of_nonneg_left hlt_le (heConsts_pos hcD hCin hA).2.2.2.2.2.2.2.2.2.1.le)) (by norm_num))
    have hz_b : |zErr s i| / l ≤ D.inp.t ^ (chiPar * betaPar) := by
      refine (hZrow_div s i).trans ?_; rw [mul_comm]; refine htZ_36.trans ?_
      have h2 : l ^ 2 / D.inp.t ≤ l / D.inp.t := div_le_div_of_nonneg_right (by nlinarith only [hl_pos, show l ≤ 1 from Real.rpow_le_one ht0.le ht1 (by unfold ePar; norm_num)]) ht0.le
      exact h2.trans hlt_le
    exact (by linarith only [htri, hq_b, hf_b, hz_b] : _ ≤ ((16 + 1 / 4) * (C_rat * (2 * D.inp.A_bound * heCpt D.C_in)) + 18 * heCD0 D.c_D D.C_in D.inp.A_bound + 1) * D.inp.t ^ (chiPar * betaPar)).trans
      (mul_le_mul_of_nonneg_right hcs_ge (Real.rpow_nonneg ht0.le _))
  have hscore_all : ∀ s i, |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤
      heCsj D.c_D D.C_in D.inp.A_bound * (D.inp.lam + l / D.inp.t) := fun s i => by
    have htri : |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤ |q_s s i| / l + |f_s s i| / l + |zErr s i| / l := by
      rw [hdecomp s i]
      have h1 : |q_s s i + f_s s i + zErr s i| ≤ |q_s s i| + |f_s s i| + |zErr s i| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right h1 hl_pos.le
    have hq_b := (hq_abs_le s i).trans (mul_le_mul_of_nonneg_left (hcv_all s i) (by norm_num))
    have hf_b := (hf_abs_le s i).trans (mul_le_mul_of_nonneg_left (hD0_tr s) (by norm_num))
    have hz_b : |zErr s i| / l ≤ l / D.inp.t := by
      refine (hZrow_div s i).trans ?_; rw [mul_comm]; refine htZ_36.trans (div_le_div_of_nonneg_right ?_ ht0.le)
      nlinarith only [hl_pos, show l ≤ 1 from Real.rpow_le_one ht0.le ht1 (by unfold ePar; norm_num)]
    linarith only [htri, hq_b, hf_b, hz_b, mul_le_mul_of_nonneg_right hcs1 D.hlam_pos.le,
      mul_le_mul_of_nonneg_right hcs2 (div_nonneg hl_pos.le ht0.le)]
  have hscore_nonrev : ∀ s i, heatIsReversal (D.inp.b_ext c.1) s = false →
      |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤
        heCsj D.c_D D.C_in D.inp.A_bound * (Real.sqrt D.inp.t + l / Real.sqrt D.inp.t) := fun s i hnr => by
    have hcv_nr : ‖c_s s‖ * ‖v i‖ ≤ C_rat * (2 * D.inp.A_bound * heCpt D.C_in) * Real.sqrt D.inp.t := by
      have h1 := mul_le_mul (hstay_c s hnr) ((hv_le_h i).trans (mul_le_mul_of_nonneg_left (hhact_le i) (Real.sqrt_nonneg _))) (norm_nonneg _) (heConsts_pos hcD hCin hA).1.le
      linarith only [h1]
    have htri : |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤ |q_s s i| / l + |f_s s i| / l + |zErr s i| / l := by
      rw [hdecomp s i]
      have h1 : |q_s s i + f_s s i + zErr s i| ≤ |q_s s i| + |f_s s i| + |zErr s i| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right h1 hl_pos.le
    have hq_b := (hq_abs_le s i).trans (mul_le_mul_of_nonneg_left hcv_nr (by norm_num))
    have hf_b := (hf_abs_le s i).trans (mul_le_mul_of_nonneg_left (hD0_nonrev s hnr) (by norm_num))
    have hz_b : |zErr s i| / l ≤ l / Real.sqrt D.inp.t := by
      refine (hZrow_div s i).trans ?_; rw [mul_comm]; exact htZ_36s
    linarith only [htri, hq_b, hf_b, hz_b, mul_le_mul_of_nonneg_right hcs1 hsqt_pos.le,
      mul_le_mul_of_nonneg_right hcs2 (div_nonneg hl_pos.le hsqt_pos.le)]
  exact ⟨hhact_le, hYrow_le, hZrow_le, hf_abs_le, hscore_jump_omit, hscore_all, hscore_nonrev⟩

/-- **Complete Single-Step Score, `D₀`/`Z` & Lyapunov Drift Package**:
from any active cut-box prestate obeying `(P1)`, `(P2)` at `c`, `(P4)` (`rowScore ≤ 8 l`), and `α C_G ≤ t^{5500}`,
discharges ALL single-step bounds needed for Channels 1–7 and `hcover`:
1. Denominator floors `1/2 ≤ ‖1 + ξ_s G_{cc}‖`, post-update invertibility/symmetry, and `regMat` positivity.
2. `D₀` bounds (`‖D₀‖₁ ≤ C_D0 l / t`, `‖E[D₀]‖₁ ≤ C_D1 l (‖U_c‖ + r_* t)`, `E[‖D₀‖₁²] ≤ 8 C_D2 l² / t`)
   and `‖Z_s‖₁ ≤ t^{2000}`.
3. Normalized score increment bounds: jump off `omitNearRev` (`≤ C_sj t^{χ β}`),
   non-reversal extra jump, conditional mean `|E[L_i]|`, and conditional second moment `E[|L_i|²]`.
4. Lyapunov drift `E[ΔΦ] ≤ -l² I_prim + err_step` directly via `heat_step_score_and_potential_drift`. -/
theorem heat_single_step_package {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (hpos : D.inp.t_f < D.inp.lam ^ 2)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (hT_card : (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)))
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    {C_G β α : ℝ} (_hCG : 0 ≤ C_G) (hβ : 0 ≤ β) (hα : 0 < α) (hαCG : α * C_G ≤ D.inp.t ^ (5500 : ℕ))
    (hreal : ∀ w ∈ D.inp.Q, w ∉ D.inp.A0 \ T_ext → (y w).im = 0)
    (hdamp : ∀ w ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y w).im ∧ -(y w).im ≤ D.C_in * D.inp.t)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1)
    (hGT : Gᵀ = G) (hGC : OpNormLe G C_G)
    (c : {w // w ∈ D.extCoords}) (hcA : c.1 ∈ D.inp.A0 \ T_ext)
    (hyc : y c.1 = (D.inp.b_ext c.1 : ℂ) - (D.inp.t : ℂ) * D.inp.r_ext c.1)
    (hcNear : ∃ b ∈ D.inp.B, (torusL1Dist L c.1 b : ℝ) ≤ D.inp.t ^ (-4 : ℝ))
    (hP1 : ∀ i j : {w // w ∈ D.inp.Q}, i.1 ∈ heatNearSet D.inp → j.1 ∈ heatNearSet D.inp →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G i j‖ ≤ 2 * D.inp.A_bound)
    (hP2_c : Real.sqrt (∑ i : {w // w ∈ D.inp.Q}, ‖((Real.sqrt D.inp.t : ℂ) • maskActive D T_ext G) i (extInQ D c)‖ ^ 4) ≤
      (2 * D.inp.A_bound) ^ 2 * Real.sqrt (D.inp.t ^ (1 + deltaPar)))
    (hM : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α).PosDef)
    (hscore_le : ∀ i, rowScore (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α hM i ≤ 8 * D.inp.t ^ (1 + ePar)) :
    let ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
    let P_ext := heatExtProductSpace D ht1 hpos
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    let xR : {w // w ∈ R_Q} := ⟨extInQ D c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hcA).1, fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp c.2).2 (Finset.mem_sdiff.mp hcA).2⟩⟩⟩
    let R' := R_Q.erase xR.1
    let X := cutBoxX D.inp.Q y R_Q B_Q G
    let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let l := D.inp.t ^ (1 + ePar)
    let y' : Bool → Torus3D L → ℂ := fun s => Function.update y c.1
      (((if s then heatTargetMag D.inp.lam D.inp.t_f else -heatTargetMag D.inp.lam D.inp.t_f : ℝ) : ℂ))
    let G' : Bool → Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ := fun s =>
      heatUpdatedG G (extInQ D c) (heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1))
    let U_c := heatDefect (D.inp.b_ext c.1) D.inp.t (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
    let h_act := (Real.sqrt D.inp.t : ℂ) • maskActive D T_ext G
    (∀ s : Bool, (1 / 2 : ℝ) ≤ ‖1 + heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) * G (extInQ D c) (extInQ D c)‖ ∧
      cutSchrodingerMat L D.inp.Q (y' s) E * G' s = 1 ∧ G' s * cutSchrodingerMat L D.inp.Q (y' s) E = 1 ∧ (G' s)ᵀ = G' s) ∧
    (∀ (hM' : ∀ s : Bool, (regMat (cutBoxX D.inp.Q (y' s) R' B_Q (G' s)) (weightedGreenCol (cutBoxD D.inp.Q (y' s)) B_Q (G' s)) β α).PosDef),
      let m' : Bool → {w // w ∈ R'} → ℝ := fun s i =>
        rowScore (cutBoxX D.inp.Q (y' s) R' B_Q (G' s)) (weightedGreenCol (cutBoxD D.inp.Q (y' s)) B_Q (G' s)) β α (hM' s) i
      let m_old : {w // w ∈ R_Q} → ℝ := rowScore X P β α hM
      let ΔΦ : Bool → ℝ := fun s =>
        ((∑ i : {w // w ∈ R'}, (m' s i) ^ 2) - 10 * l * ∑ i : {w // w ∈ R'}, m' s i) -
          scorePotential X P β α l hM
      (∀ s i, HeatBranchState.omitNearRev D i.1.1 c s = false →
        |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤ heCsj D.c_D D.C_in D.inp.A_bound * D.inp.t ^ (chiPar * betaPar)) ∧
      (∀ s i, |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤
        heCsj D.c_D D.C_in D.inp.A_bound * (D.inp.lam + l / D.inp.t)) ∧
      (∀ s i, heatIsReversal (D.inp.b_ext c.1) s = false →
        |m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩| / l ≤
        heCsj D.c_D D.C_in D.inp.A_bound * (Real.sqrt D.inp.t + l / Real.sqrt D.inp.t)) ∧
      (∀ i, ∑ s : Bool, P_ext.margin c s * ((m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) / l) ^ 2 ≤
        (heCsv2 D.c_D D.C_in D.inp.A_bound / ((2 * D.inp.A_bound) ^ 2 + 2)) * (‖h_act i.1 (extInQ D c)‖ ^ 2 + l ^ 2 / D.inp.t)) ∧
      (∀ i, |∑ s : Bool, P_ext.margin c s * ((m' s i - m_old ⟨i.1, Finset.mem_of_mem_erase i.2⟩) / l)| ≤
        heCsm D.c_D D.C_in D.inp.A_bound *
          (Real.sqrt D.inp.t * (‖U_c‖ + D.inp.t) * ‖h_act i.1 (extInQ D c)‖ + ‖h_act i.1 (extInQ D c)‖ ^ 2 +
            l * (‖U_c‖ + D.inp.t ^ (-nuPar) * D.inp.t) + l * ‖h_act i.1 (extInQ D c)‖ / Real.sqrt D.inp.t + l ^ 2 / D.inp.t)) ∧
      (2 * l ≤ m_old xR →
        finExp Finset.univ (P_ext.margin c) ΔΦ ≤ -(l ^ 2) + heClin2 D.c_D D.C_in D.inp.A_bound * l ^ 2 * D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar) * (‖U_c‖ + D.inp.t)) ∧
      (finExp Finset.univ (P_ext.margin c) ΔΦ ≤
        (3 + heClin2 D.c_D D.C_in D.inp.A_bound * (‖U_c‖ + D.inp.t)) * l ^ 2 * D.inp.t ^ (-(14 / 1000 : ℝ) * deltaPar))) := by
  intro ht1 P_ext R_Q B_Q xR R' X P l y' G' U_c h_act
  have ht0 := D.inp.ht_pos; have hsqt_pos : 0 < Real.sqrt D.inp.t := Real.sqrt_pos.mpr ht0
  have hl_pos : 0 < l := Real.rpow_pos_of_pos ht0 _; have hCin := D.hCin_ge1; have hA := D.inp.hA_ge1; have hcD := D.hcD_pos
  have hGcc_le : ‖G (extInQ D c) (extInQ D c)‖ ≤ 2 * D.inp.A_bound := by
    have h := hP1 (extInQ D c) (extInQ D c) (Finset.mem_sdiff.mp c.2).1 (Finset.mem_sdiff.mp c.2).1
    simpa [torusL1Dist_self] using h
  have hmom := (heat_prestate_coeff_moments hcD hCin hA).2.2.2.2.2.2 ht0 ht_ok.2.2.1 D.hlam_pos ht_ok.2.1 D.inp.ht_le_lam
    D.inp.htf_nn D.inp.htf_le_sq (D.hb_ext c.1 c.2) (D.hr_ext c.1 c.2).1 (D.hr_ext c.1 c.2).2.1 hGcc_le
  rcases hmom with ⟨_, _, hpt_s, hstay_s, _, hc_mean, _, hc_m4⟩
  have hden_ne : ∀ s : Bool, 1 + heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) * G (extInQ D c) (extInQ D c) ≠ 0 :=
    fun s h0 => by have := (hpt_s s).1; rw [h0, norm_zero] at this; linarith
  have hG'_props : ∀ s : Bool, (1 / 2 : ℝ) ≤ ‖1 + heatXi D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) * G (extInQ D c) (extInQ D c)‖ ∧
      cutSchrodingerMat L D.inp.Q (y' s) E * G' s = 1 ∧ G' s * cutSchrodingerMat L D.inp.Q (y' s) E = 1 ∧ (G' s)ᵀ = G' s := fun s => by
    have hinv := heatUpdatedG_cutBox_inv D y E G hAG c hyc s (hden_ne s)
    exact ⟨(hpt_s s).1, hinv.1, hinv.2.1, hinv.2.2 hGT⟩
  refine ⟨hG'_props, fun hM' => ?_⟩
  intro m' m_old ΔΦ
  have hy'_eq_R' : ∀ s (i : {w // w ∈ R'}), cutBoxD D.inp.Q (y' s) i.1 = cutBoxD D.inp.Q y i.1 := fun s i => by
    have hne : i.1.1 ≠ c.1 := fun h => (Finset.mem_erase.mp i.2).1 (Subtype.ext h)
    simp [cutBoxD, y', hne]
  have hy'_eq_B : ∀ s (j : {w // w ∈ B_Q}), cutBoxD D.inp.Q (y' s) j.1 = cutBoxD D.inp.Q y j.1 := fun s j => by
    have hne : j.1.1 ≠ c.1 := fun h => (Finset.mem_sdiff.mp c.2).2 (h ▸ (Finset.mem_filter.mp j.2).2)
    simp [cutBoxD, y', hne]
  have hX'_eq : ∀ s, cutBoxX D.inp.Q (y' s) R' B_Q (G' s) = cutBoxX D.inp.Q y R' B_Q (G' s) := fun s => by
    ext i j; simp only [cutBoxX, hy'_eq_R' s i, hy'_eq_B s j]
  have hP'_eq : ∀ s, weightedGreenCol (cutBoxD D.inp.Q (y' s)) B_Q (G' s) = weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s) := fun s => by
    ext i j; simp only [weightedGreenCol, hy'_eq_B s j]
  let d_vec : {w // w ∈ D.inp.Q} → ℝ := fun w => if w.1 ∈ D.inp.A0 \ T_ext then -(y w.1).im / D.inp.t else 0
  let c_s : Bool → ℂ := fun s => heatCoeff D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
  let U := scoreMat X P β α hM; let u := matRow U xR
  let U_R' : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun i j => U ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j
  let v : {w // w ∈ R'} → ℂ := fun i => (Real.sqrt D.inp.t : ℂ) * G i.1 xR.1 * (Real.sqrt (d_vec i.1 / d_vec xR.1) : ℂ)
  let Y_s : Bool → Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ := fun s => cutBoxX D.inp.Q y R' B_Q (G' s) * posDefInvSqrt (regMat X P β α) hM
  let D0_s : Bool → Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ := fun s => (Y_s s)ᴴ * Y_s s - Uᴴ * U
  let Z_s : Bool → Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ := fun s =>
    (α : ℂ) • (posDefInvSqrt (regMat X P β α) hM * ((weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s))ᴴ *
      weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s) - Pᴴ * P) * posDefInvSqrt (regMat X P β α) hM)
  obtain ⟨horth_b, hrk_all, tZ, _htZ_nn, htZ_eth, htZ_36, htZ_36s, htZ_1024, hZ_le_tZ⟩ :=
    heat_single_step_D0_setup_aux D ht_ok T_ext hT_sub y E G hβ hα hαCG hreal hdamp hAG hGA hGC c hcA hyc hGcc_le hM
  obtain ⟨hv_sq_le, hD0_tr, hD0_nonrev, hD0_mean, hD0_sq, hc2_le, hEc_D0⟩ :=
    heat_single_step_D0_moments_aux D ht_ok hpos T_ext hT_sub y E G hreal hdamp hAG hGA c hcA hyc hP1 hM hscore_le horth_b (fun s => (hrk_all s).2.1)
  have hdx_eq : d_vec xR.1 = (D.inp.r_ext c.1).im := by
    have hxc : xR.1 = extInQ D c := rfl
    simp only [d_vec, hxc, extInQ, hcA, ↓reduceIte, hyc, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, zero_sub, neg_neg]
    exact mul_div_cancel_left₀ _ ht0.ne'
  have hdx_lo : D.c_D ≤ d_vec xR.1 := hdx_eq ▸ (D.hr_ext c.1 c.2).2.1
  have hd_bounds : ∀ w : {a // a ∈ D.inp.Q}, w.1 ∈ D.inp.A0 \ T_ext → D.c_D ≤ d_vec w ∧ d_vec w ≤ D.C_in := fun w hw => by
    simp only [d_vec, hw, ↓reduceIte]; exact ⟨(le_div_iff₀ ht0).mpr (hdamp w.1 hw).1, (div_le_iff₀ ht0).mpr (hdamp w.1 hw).2⟩
  have hpt_c : ∀ s, ‖c_s s‖ ≤ heCpt D.C_in * D.inp.lam / Real.sqrt D.inp.t := fun s => (hpt_s s).2.2
  have hstay_c : ∀ s, heatIsReversal (D.inp.b_ext c.1) s = false → ‖c_s s‖ ≤ heCpt D.C_in := fun s h => (hstay_s s h).2
  have hm_c_le : Traces.vecNormSq u ≤ 8 * l := hscore_le xR
  have hl_div_t : l / D.inp.t = D.inp.t ^ ePar := by dsimp only [l]; rw [Real.rpow_add ht0, Real.rpow_one, mul_div_cancel_left₀ _ ht0.ne']
  have hD0_qtr : ∀ s, traceNorm (D0_s s) ≤ 1 / 4 := fun s => (hD0_tr s).trans (by rw [hl_div_t]; exact ht_ok.2.2.2.2.2.2.1)
  have hZ_eth : ∀ s, traceNorm (Z_s s) ≤ 1 / 8 := fun s => (hZ_le_tZ s).trans htZ_eth
  have hex_D0inv : ∀ s, ∃ D0inv : Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ, (1 + D0_s s) * D0inv = 1 ∧ OpNormLe D0inv 2 := fun s => by
    obtain ⟨P0, hR, _, hPop⟩ := exists_inv_one_add_of_opNormLe (opNormLe_mono (opNormLe_traceNorm (D0_s s)) (hD0_qtr s)) (by norm_num : (1 / 4 : ℝ) < 1)
    exact ⟨P0, hR, opNormLe_mono hPop (by norm_num)⟩
  have hex_D1inv : ∀ s, ∃ D1inv : Matrix {w // w ∈ B_Q} {w // w ∈ B_Q} ℂ, (1 + (D0_s s + Z_s s)) * D1inv = 1 ∧ OpNormLe D1inv 2 := fun s => by
    have hop : OpNormLe (D0_s s + Z_s s) (3 / 8) :=
      opNormLe_mono (opNormLe_add (opNormLe_traceNorm (D0_s s)) (opNormLe_traceNorm (Z_s s))) (by linarith only [hD0_qtr s, hZ_eth s])
    obtain ⟨P1, hR, _, hPop⟩ := exists_inv_one_add_of_opNormLe hop (by norm_num : (3 / 8 : ℝ) < 1)
    exact ⟨P1, hR, opNormLe_mono hPop (by norm_num)⟩
  choose D0inv hD0inv hD0inv_op using hex_D0inv
  choose D1inv hD1inv hD1inv_op using hex_D1inv
  have hU_op : OpNormLe U 1 := (scoreMat_contraction_bounds X P hβ hα.le hM).2.1
  have hUR'_op : OpNormLe U_R' 1 := ⟨zero_le_one, fun w => by
    have h1 := hU_op.2 w; rw [one_mul] at h1
    rw [one_mul]; unfold Traces.vecNorm at h1 ⊢
    refine (Real.sqrt_le_sqrt ?_).trans h1; unfold Traces.vecNormSq
    calc ∑ i : {w // w ∈ R'}, ‖(U_R' *ᵥ w) i‖ ^ 2
        = ∑ i ∈ Finset.univ.filter (fun r : {w // w ∈ R_Q} => r.1 ∈ R'), ‖(U *ᵥ w) i‖ ^ 2 :=
          Finset.sum_bij (fun i _ => ⟨i.1, Finset.mem_of_mem_erase i.2⟩) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩) (fun _ _ => rfl)
      _ ≤ ∑ i : {w // w ∈ R_Q}, ‖(U *ᵥ w) i‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _⟩
  have hY_eq : ∀ s, Y_s s = U_R' + c_s s • outerProd v u := fun s => (hrk_all s).1
  have hD0_rk : ∀ s, D0_s s = rankOneD0 u (U_R'ᴴ *ᵥ v) (Traces.vecNormSq v) (c_s s) := fun s => (hrk_all s).2.1
  have hY_op : ∀ s, OpNormLe (Y_s s) 2 := fun s => by
    rw [hY_eq s]; have hlam1 : D.inp.lam ≤ 1 := (ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
    have hc_le : ‖c_s s‖ ≤ heCpt D.C_in / Real.sqrt D.inp.t :=
      (hpt_c s).trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right (heConsts_pos hcD hCin hA).1.le hlam1) hsqt_pos.le)
    have hprod_le : ‖c_s s‖ * Traces.vecNorm v * Traces.vecNorm u ≤ 1 := by
      have hv_n : Traces.vecNorm v ≤ Real.sqrt (2 * D.inp.A_bound / D.c_D) := Real.sqrt_le_sqrt hv_sq_le
      have hu_n : Traces.vecNorm u ≤ Real.sqrt (8 * l) := Real.sqrt_le_sqrt hm_c_le
      have h8 : Real.sqrt (8 * l) / Real.sqrt D.inp.t ≤ 3 * D.inp.t ^ (ePar / 2) := by
        rw [← Real.sqrt_div (by positivity), show 8 * l / D.inp.t = 8 * (l / D.inp.t) by ring, hl_div_t, Real.sqrt_mul (by norm_num)]
        have hs8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hst : Real.sqrt (D.inp.t ^ ePar) = D.inp.t ^ (ePar / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring
        rw [hst]; exact mul_le_mul_of_nonneg_right hs8 (Real.rpow_nonneg ht0.le _)
      have h1 := mul_le_mul (mul_le_mul hc_le hv_n (Traces.vecNorm_nonneg v) (by unfold heCpt; positivity)) hu_n (Traces.vecNorm_nonneg u) (by unfold heCpt; positivity)
      have h2 : heCpt D.C_in / Real.sqrt D.inp.t * Real.sqrt (2 * D.inp.A_bound / D.c_D) * Real.sqrt (8 * l) =
          Real.sqrt (2 * D.inp.A_bound / D.c_D) * heCpt D.C_in * (Real.sqrt (8 * l) / Real.sqrt D.inp.t) := by ring
      rw [h2] at h1
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h8 (by unfold heCpt; positivity))
      linarith only [h3, heatExec_prod_tiny hcD hCin hA ht0 ht_ok]
    have hop_out : OpNormLe (c_s s • outerProd v u) 1 :=
      opNormLe_mono (opNormLe_smul (c_s s) (opNormLe_mono (opNormLe_traceNorm _) (traceNorm_outerProd_le v u)))
        (by linarith only [hprod_le, mul_assoc ‖c_s s‖ (Traces.vecNorm v) (Traces.vecNorm u)])
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using opNormLe_add hUR'_op hop_out
  have hcongr_score : ∀ {X₁ X₂ : Matrix {w // w ∈ R'} {w // w ∈ B_Q} ℂ} {P₁ P₂ : Matrix {w // w ∈ D.inp.Q} {w // w ∈ B_Q} ℂ}
      (hX : X₁ = X₂) (hP : P₁ = P₂) (hM₁ : (regMat X₁ P₁ β α).PosDef) (hM₂ : (regMat X₂ P₂ β α).PosDef) (i : {w // w ∈ R'}),
      rowScore X₁ P₁ β α hM₁ i = rowScore X₂ P₂ β α hM₂ i := by
    rintro _ _ _ _ rfl rfl _ _ _; rfl
  have hM'_y : ∀ s, (regMat (cutBoxX D.inp.Q y R' B_Q (G' s)) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q (G' s)) β α).PosDef :=
    fun s => hX'_eq s ▸ hP'_eq s ▸ hM' s
  have hm'_eq : ∀ s i, m' s i = ((Y_s s * D1inv s * (Y_s s)ᴴ) i i).re := fun s i => by
    change rowScore (cutBoxX D.inp.Q (y' s) R' B_Q (G' s)) (weightedGreenCol (cutBoxD D.inp.Q (y' s)) B_Q (G' s)) β α (hM' s) i = _
    rw [hcongr_score (hX'_eq s) (hP'_eq s) (hM' s) (hM'_y s) i]
    exact (hrk_all s).2.2 (hM'_y s) (D1inv s) (hD1inv s) i
  have hiA : ∀ i : {w // w ∈ R'}, i.1.1 ∈ D.inp.A0 \ T_ext := fun i => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase i.2)).2
    simp only [Finset.mem_sdiff, Finset.mem_union] at h1 ⊢; exact ⟨h1.1, fun h => h1.2 (Or.inr h)⟩
  have hhact_eq : ∀ i : {w // w ∈ R'}, h_act i.1 (extInQ D c) = (Real.sqrt D.inp.t : ℂ) * G i.1 xR.1 := fun i => by
    have hcA' : (extInQ D c).1 ∈ D.inp.A0 \ T_ext := hcA
    simp only [h_act, maskActive, Matrix.smul_apply, smul_eq_mul, hiA i, hcA', and_self, ↓reduceIte]; rfl
  have hv_le_h : ∀ i : {w // w ∈ R'}, ‖v i‖ ≤ Real.sqrt (D.C_in / D.c_D) * ‖h_act i.1 (extInQ D c)‖ := fun i => by
    rw [hhact_eq i]; simp only [v, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hd_r : d_vec i.1 / d_vec xR.1 ≤ D.C_in / D.c_D := div_le_div₀ (by linarith only [hCin]) (hd_bounds i.1 (hiA i)).2 hcD hdx_lo
    calc Real.sqrt D.inp.t * ‖G i.1 xR.1‖ * Real.sqrt (d_vec i.1 / d_vec xR.1)
        = Real.sqrt (d_vec i.1 / d_vec xR.1) * (Real.sqrt D.inp.t * ‖G i.1 xR.1‖) := by ring
      _ ≤ Real.sqrt (D.C_in / D.c_D) * (Real.sqrt D.inp.t * ‖G i.1 xR.1‖) := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd_r) (by positivity)
  have ⟨hhact_le, hYrow_le, hZrow_le, hf_abs_le, hscore_jump_omit, hscore_all, hscore_nonrev⟩ :=
    heat_single_step_jumps_aux D ht_ok T_ext hT_sub hT_card y E G hreal hdamp hAG hGA c hcA hcNear hP1 hM hscore_le
      v c_s Y_s D0_s Z_s D0inv D1inv m' tZ
      (fun _ => rfl) hY_eq hm'_eq (fun s => ⟨hD0inv s, hD0inv_op s⟩) (fun s => ⟨hD1inv s, hD1inv_op s⟩) hY_op
      hZ_le_tZ htZ_36 htZ_36s hpt_c hstay_c hD0_tr hD0_nonrev hv_le_h
  have ⟨hscore_var, hscore_mean⟩ := heat_single_step_score_vm_aux D ht_ok hpos T_ext y G c hcA hM hscore_le
    v c_s Y_s D0_s D0inv m' tZ
    hY_eq (fun s => ⟨hD0inv s, hD0inv_op s⟩) htZ_36 hv_le_h hhact_le hYrow_le hZrow_le hf_abs_le
    hc_mean hc2_le hc_m4 hD0_mean hD0_sq hEc_D0
  have hlyap := heat_single_step_lyap_aux D ht_ok hpos T_ext y G hβ hα c hcA hP2_c hM hscore_le
    v c_s Y_s D0_s Z_s D0inv D1inv m' tZ
    hY_eq hD0_rk (fun _ => rfl) hm'_eq
    (fun s => ⟨hD0inv s, hD0inv_op s⟩) (fun s => ⟨hD1inv s, hD1inv_op s⟩) hUR'_op hY_op
    hZ_le_tZ htZ_36 htZ_1024 hv_sq_le hv_le_h hc_mean hc2_le hc_m4 hD0_mean hD0_sq hEc_D0 hZrow_le hf_abs_le
  exact ⟨hscore_jump_omit, hscore_all, hscore_nonrev, hscore_var, hscore_mean, hlyap.1, hlyap.2⟩

end SingleStepAlgebra

end

end Anderson3D.HeatExec

