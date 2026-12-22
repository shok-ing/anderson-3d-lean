import Anderson3D.GapB5

/-!
# Part B, section 7b: Stop `(P2_fr)` (frozen row `ℓ⁴` cap) reduced to the row-increment budget

Stop P2 of the concrete heat process (`checkP2`) declares
`.numFail` when some frozen row `r^{fr}_i`, `i ∈ K = heatNearSet`, has
`‖r^{fr}_i‖₄ > 2 A H^{1/4}`.  This file proves, along the whole concrete run `richRun`:

* `b7b_initFrozenRow_lpNorm4_le`: the initial frozen row (at the fixed branch initial energy)
  is within half the threshold, `‖r^{fr,0}_i‖₄ ≤ A H^{1/4}` (input `hG0_row4`);
* `b7b_frozenRow_lpNorm4_le_tel`: exact telescoping (`RichTraceInv.hFr_tel`) gives
  `‖r^{fr}_i‖₄ ≤ A H^{1/4} + ‖∑_{m<k} activeRowInc m i‖₄ + |Q|^{1/4} · level · t^{5500}`;
* `b7b_tel_err_absorb`: the checkpoint-transfer error is `≤ (1/4) A H^{1/4}`;
* `richRun_P2_of_rowInc_budget`: if the accumulated row increments satisfy the budget
  `‖∑_{m<k} activeRowInc m i‖₄ ≤ (1/2) A H^{1/4}`, then `‖r^{fr}_i‖₄ < 2 A H^{1/4}` — strictly
  inside the stop threshold — on every non-dead state of the run (this includes the
  prospective state on which a failing `checkP2` would be evaluated, since `.numFail` states
  keep the prospective `frozenRow`).
* `b7b_activeRowInc_lpNorm4_le`: single-step bound `‖activeRowInc m i‖₄ ≤ |c| · |h_{ix}| · 2A H^{1/4}`.
* `b7bRawAt`, `b7bMeanAt`, `b7b_centered_row2_eq`, `b7b_centered_row4_eq`, `b7b_mart_lpNorm4_lt`:
  the martingale part of the budget, `‖∑_{m<k}(raw_m − E raw_m)‖₄ < H^{1/4} t^{s/2}/100` off
  `concreteBranchFail`, for `k ≤ N`.

The budget hypothesis `hInc` of
`richRun_P2_of_rowInc_budget` (compensator and omitted/extra-step terms) is proved in `b7b_rowInc_budget` (module `GapB8b`).

No `sorry`, no custom axioms.
-/

namespace Anderson3D.HeatExec

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.ResetGeom
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.AdaptiveHeat
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay
open AndersonTools.Traces

noncomputable section

section StopP2

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- Entrywise bound implies `ℓ⁴` bound with a `card^{1/4}` factor. -/
lemma b7b_lpNorm4_le_of_entry {ι : Type*} [Fintype ι] (v : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j, ‖v j‖ ≤ ε) :
    lpNorm4 v ≤ (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 4) * ε := by
  have hc0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hpow : ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (Fintype.card ι : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0]; norm_num
  have h4 : (lpNorm4 v) ^ 4 ≤ ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 4) * ε) ^ 4 := by
    rw [lpNorm4_pow4, mul_pow, hpow]
    calc ∑ j : ι, ‖v j‖ ^ 4 ≤ ∑ _j : ι, ε ^ 4 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 4
      _ = (Fintype.card ι : ℝ) * ε ^ 4 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4

/-- The branch initial energy `(initLo + initHi)/2` lies in `(E_lo, E_hi)` on non-dead states. -/
lemma b7b_initMid_mem (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch) :
    ((richRun ctx a k ω).initLo + (richRun ctx a k ω).initHi) / 2 ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi := by
  have hr := richRun_invariant ctx a k ω
  obtain ⟨idx, hidx⟩ := hr.hinit_cell hnd
  obtain ⟨h1, h2, h3, _⟩ := (ctx.initCells_spec.1 idx _ hidx)
  obtain ⟨hs1, hs2, hs3, ⟨hE1, hE2⟩, hE3, hE4⟩ := hr.hcell_sub hnd
  simp only at h1 h2 h3
  rcases lt_or_eq_of_le h2 with hlt | heq
  · exact ⟨by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith⟩

/-- Initial frozen row is within half the `(P2_fr)` threshold. -/
lemma b7b_initFrozenRow_lpNorm4_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch)
    (i : {w // w ∈ ctx.D.inp.Q}) (hi : i.1 ∈ heatNearSet ctx.D.inp) :
    lpNorm4 (fun j => initFrozenRow ctx (richRun ctx a k ω) i j) ≤
      ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := by
  have ht0 := ctx.D.inp.ht_pos
  set r := richRun ctx a k ω
  set E0 := (r.initLo + r.initHi) / 2
  set G0 := (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E0)⁻¹
  have hE0 : E0 ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi := b7b_initMid_mem ctx a ω k hnd
  have hrow := ctx.D.hG0_row4 E0 hE0 i.1 hi
  have heq_sum : ∑ j : {w // w ∈ ctx.D.inp.Q}, ‖initFrozenRow ctx r i j‖ ^ 4 =
      ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0.attach,
        ‖G0 ⟨i.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩ ⟨j.1, ctx.D.inp.hA0_sub_Q j.2⟩‖ ^ 4 := by
    have hfr : ∀ j : {w // w ∈ ctx.D.inp.Q}, ‖initFrozenRow ctx r i j‖ ^ 4 =
        if j.1 ∈ ctx.D.inp.A0 then ctx.D.inp.t ^ 2 * ‖G0 i j‖ ^ 4 else 0 := fun j => by
      unfold initFrozenRow
      by_cases hjA : j.1 ∈ ctx.D.inp.A0
      · simp only [hjA, ↓reduceIte, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        rw [show (Real.sqrt ctx.D.inp.t) ^ 4 = ((Real.sqrt ctx.D.inp.t) ^ 2) ^ 2 by ring, Real.sq_sqrt ht0.le]
      · simp [hjA]
    simp_rw [hfr]; rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : {w // w ∈ ctx.D.inp.A0}))
      (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun j _ => ⟨⟨j.1, ctx.D.inp.hA0_sub_Q j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  unfold lpNorm4; rw [heq_sum]
  exact hrow

/-- Telescoped frozen-row bound: initial row + accumulated increments + checkpoint transfer error. -/
lemma b7b_frozenRow_lpNorm4_le_tel (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch)
    (i : {w // w ∈ ctx.D.inp.Q}) (hi : i.1 ∈ heatNearSet ctx.D.inp) :
    lpNorm4 ((richRun ctx a k ω).frozenRow ctx i) ≤
      ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) +
      lpNorm4 (∑ m ∈ Finset.range k, activeRowInc ctx a ω m i) +
      (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) ^ ((1 : ℝ) / 4) *
        (((richRun ctx a k ω).level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ)) := by
  set r := richRun ctx a k ω
  have htr := (richRun_traceInv ctx a ω k).hFr_tel hnd i
  have hiA : i.1 ∈ ctx.D.inp.A0 := (Finset.mem_filter.mp hi).1
  set S : {w // w ∈ ctx.D.inp.Q} → ℂ := ∑ m ∈ Finset.range k, activeRowInc ctx a ω m i
  set I0 : {w // w ∈ ctx.D.inp.Q} → ℂ := fun j => initFrozenRow ctx r i j
  set err : {w // w ∈ ctx.D.inp.Q} → ℂ := fun j => (r.frozenRow ctx i j - I0 j) - S j
  have hS_apply : ∀ j, S j = ∑ m ∈ Finset.range k, activeRowInc ctx a ω m i j := fun j => by
    simp only [S, Finset.sum_apply]
  have hdecomp : r.frozenRow ctx i = I0 + S + err := by
    funext j; simp only [Pi.add_apply, err]; ring
  have herr : lpNorm4 err ≤ (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) ^ ((1 : ℝ) / 4) *
      ((r.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ)) := by
    refine b7b_lpNorm4_le_of_entry err (by have := ctx.D.inp.ht_pos; positivity) fun j => ?_
    have := htr j hiA
    simp only [err, I0, hS_apply]; exact this
  have hI0 := b7b_initFrozenRow_lpNorm4_le ctx a ω k hnd i hi
  rw [hdecomp]
  calc lpNorm4 (I0 + S + err) ≤ lpNorm4 (I0 + S) + lpNorm4 err := he5_lpNorm4_add_le _ _
    _ ≤ (lpNorm4 I0 + lpNorm4 S) + lpNorm4 err := by
        have := he5_lpNorm4_add_le I0 S; linarith
    _ ≤ _ := by linarith

/-- The checkpoint transfer error is absorbed: `|Q|^{1/4} · level · t^{5500} ≤ (1/4) A H^{1/4}`. -/
lemma b7b_tel_err_absorb {lev : ℕ} (hlev : lev < ctx.J_max) :
    (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) ^ ((1 : ℝ) / 4) * ((lev : ℝ) * ctx.D.inp.t ^ (5500 : ℕ)) ≤
      (1 / 4 : ℝ) * (ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)) := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hA := ctx.D.inp.hA_ge1
  have htq : ctx.D.inp.t ≤ 1 / 4 := ctx.ht_ok.2.2.1.trans (min_le_left _ _)
  have hcard : (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) ≤ ctx.D.inp.t ^ (-30 : ℝ) := by
    simpa [Fintype.card_coe] using ctx.D.inp.hQ_card
  have hcard1 : (1 : ℝ) ≤ (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) := by
    have : 0 < Fintype.card {w // w ∈ ctx.D.inp.Q} := by
      rw [Fintype.card_coe]
      exact Finset.card_pos.mpr (ctx.D.inp.hB_ne.mono (ctx.D.inp.hB_sub_A0.trans ctx.D.inp.hA0_sub_Q))
    exact_mod_cast this
  have hc14 : (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) ^ ((1 : ℝ) / 4) ≤ ctx.D.inp.t ^ (-30 : ℝ) := by
    have h1 : (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) ^ ((1 : ℝ) / 4) ≤
        (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hcard1 (by norm_num)
    rw [Real.rpow_one] at h1; exact h1.trans hcard
  have hlevR : (lev : ℝ) ≤ 10 / ctx.D.inp.t :=
    (Nat.cast_le.mpr hlev.le).trans (he5_Jmax_le ctx)
  -- `t^{-30} · (10/t) · t^{5500} = 10 · t^{5469}`
  have hprod : ctx.D.inp.t ^ (-30 : ℝ) * ((10 / ctx.D.inp.t) * ctx.D.inp.t ^ (5500 : ℕ)) =
      10 * ctx.D.inp.t ^ (5469 : ℕ) := by
    have e1 : ctx.D.inp.t ^ (5500 : ℕ) = ctx.D.inp.t ^ (30 : ℕ) * ctx.D.inp.t * ctx.D.inp.t ^ (5469 : ℕ) := by
      rw [← pow_succ, ← pow_add]
    have e2 : ctx.D.inp.t ^ (-30 : ℝ) * ctx.D.inp.t ^ (30 : ℕ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; norm_num
    rw [e1]
    calc ctx.D.inp.t ^ (-30 : ℝ) * ((10 / ctx.D.inp.t) * (ctx.D.inp.t ^ (30 : ℕ) * ctx.D.inp.t * ctx.D.inp.t ^ (5469 : ℕ)))
        = 10 * (ctx.D.inp.t ^ (-30 : ℝ) * ctx.D.inp.t ^ (30 : ℕ)) * (ctx.D.inp.t ^ (5469 : ℕ) * (ctx.D.inp.t / ctx.D.inp.t)) := by ring
      _ = 10 * ctx.D.inp.t ^ (5469 : ℕ) := by rw [e2, div_self ht0.ne']; ring
  have hsmall : ctx.D.inp.t ^ (5469 : ℕ) ≤ ctx.D.inp.t ^ (4 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
  have ht4 : 10 * ctx.D.inp.t ^ (4 : ℕ) ≤ (1 / 4 : ℝ) * ctx.D.inp.t := by
    have h3 : ctx.D.inp.t ^ (3 : ℕ) ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ ht0.le htq 3
    have : ctx.D.inp.t ^ (4 : ℕ) = ctx.D.inp.t ^ (3 : ℕ) * ctx.D.inp.t := by ring
    rw [this]; nlinarith
  have hH : ctx.D.inp.t ≤ ctx.H_val ^ ((1 : ℝ) / 4) := by
    unfold HeatExecCtx.H_val
    rw [← Real.rpow_mul ht0.le]
    have h := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (show (1 + deltaPar) * (1 / 4 : ℝ) ≤ 1 by
      unfold deltaPar; norm_num)
    rwa [Real.rpow_one] at h
  have hlevt : (lev : ℝ) * ctx.D.inp.t ^ (5500 : ℕ) ≤ (10 / ctx.D.inp.t) * ctx.D.inp.t ^ (5500 : ℕ) :=
    mul_le_mul_of_nonneg_right hlevR (by positivity)
  calc (Fintype.card {w // w ∈ ctx.D.inp.Q} : ℝ) ^ ((1 : ℝ) / 4) * ((lev : ℝ) * ctx.D.inp.t ^ (5500 : ℕ))
      ≤ ctx.D.inp.t ^ (-30 : ℝ) * ((10 / ctx.D.inp.t) * ctx.D.inp.t ^ (5500 : ℕ)) :=
        mul_le_mul hc14 hlevt (by positivity) (by positivity)
    _ = 10 * ctx.D.inp.t ^ (5469 : ℕ) := hprod
    _ ≤ (1 / 4 : ℝ) * ctx.D.inp.t := by linarith
    _ ≤ (1 / 4 : ℝ) * (ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)) := by
        have h0 : 0 ≤ ctx.H_val ^ ((1 : ℝ) / 4) := by unfold HeatExecCtx.H_val; positivity
        nlinarith

/-- **Stop P2 reduced to the row-increment budget.**  On every non-dead state of the concrete
run (including `.numFail` states, which carry the prospective frozen rows on which `checkP2`
was evaluated), if the accumulated frozen-row increments of row `i ∈ K` satisfy
`‖∑_{m<k} activeRowInc m i‖₄ ≤ (1/2) A H^{1/4}`, then the frozen row is strictly inside the
`(P2_fr)` threshold. -/
theorem richRun_P2_of_rowInc_budget (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch)
    (i : {w // w ∈ ctx.D.inp.Q}) (hi : i.1 ∈ heatNearSet ctx.D.inp)
    (hInc : lpNorm4 (∑ m ∈ Finset.range k, activeRowInc ctx a ω m i) ≤
      (1 / 2 : ℝ) * (ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4))) :
    lpNorm4 ((richRun ctx a k ω).frozenRow ctx i) < 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := by
  have h1 := b7b_frozenRow_lpNorm4_le_tel ctx a ω k hnd i hi
  have h2 := b7b_tel_err_absorb ctx (richRun_invariant ctx a k ω).hlev_lt
  have hpos : 0 < ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := by
    have := ctx.D.inp.hA_ge1; have ht0 := ctx.D.inp.ht_pos
    unfold HeatExecCtx.H_val; positivity
  linarith

/-! ### Per-step row increments, realized raw increments and their means -/

lemma b7b_lpNorm4_mono {ι : Type*} [Fintype ι] (u v : ι → ℂ) (h : ∀ j, ‖u j‖ ≤ ‖v j‖) :
    lpNorm4 u ≤ lpNorm4 v := by
  have h4 : (lpNorm4 u) ^ 4 ≤ (lpNorm4 v) ^ 4 := by
    rw [lpNorm4_pow4, lpNorm4_pow4]
    exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 4
  exact le_of_pow_le_pow_left₀ (by norm_num) (lpNorm4_nonneg _) h4

lemma b7b_lpNorm4_masked_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (κ : ℂ) (h : ι → ℂ) :
    lpNorm4 (fun j => if j ∈ S then κ * h j else 0) ≤ ‖κ‖ * lpNorm4 h := by
  rw [← he5_lpNorm4_smul]
  refine b7b_lpNorm4_mono _ _ fun j => ?_
  split_ifs
  · simp
  · simp only [norm_zero, Pi.smul_apply, smul_eq_mul, norm_mul]; positivity

/-- Shape of `activeRowInc` at an active step with pivot `c`. -/
lemma b7b_activeRowInc_eq (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c)
    (i : {w // w ∈ ctx.D.inp.Q}) :
    activeRowInc ctx a ω m i = fun j =>
      if j ∈ Finset.univ.erase (extInQ ctx.D c) then
        ((projBranchState ctx (richRun ctx a m ω)).stepCoeff c (ω c) *
          (richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)) * (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) j
      else 0 := by
  unfold activeRowInc; dsimp only; rw [ite_eq_left hact, hc]

lemma b7b_activeRowInc_zero (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ}
    (h : ¬ ((richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).nextPivot.isSome))
    (i : {w // w ∈ ctx.D.inp.Q}) :
    activeRowInc ctx a ω m i = 0 := by
  unfold activeRowInc; dsimp only
  by_cases hact : (richRun ctx a m ω).status = .active
  · rw [ite_eq_left hact]
    cases hnp : (richRun ctx a m ω).nextPivot with
    | none => rfl
    | some c => exact absurd ⟨hact, by rw [hnp]; rfl⟩ h
  · rw [ite_eq_right hact]

/-- Single-step bound: `‖activeRowInc m i‖₄ ≤ |c_m| · |h_{i x_m}| · 2A H^{1/4}`. -/
lemma b7b_activeRowInc_lpNorm4_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c)
    (i : {w // w ∈ ctx.D.inp.Q}) :
    lpNorm4 (activeRowInc ctx a ω m i) ≤
      ‖(projBranchState ctx (richRun ctx a m ω)).stepCoeff c (ω c)‖ *
        ‖(richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)‖ *
        (2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)) := by
  rw [b7b_activeRowInc_eq ctx a ω hact hc i]
  have hpt := (he5_step_pointwise ctx a ω hact hc).2.2.2.2.2.2.2.1
  refine (b7b_lpNorm4_masked_smul (Finset.univ.erase (extInQ ctx.D c))
    ((projBranchState ctx (richRun ctx a m ω)).stepCoeff c (ω c) * (richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)) (fun j => (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) j)).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hpt (by positivity)

/-- Realized raw `rawRow2` increment at step `m` (zero if no query at step `m`). -/
def b7bRawAt (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) :
    {w // w ∈ ctx.D.inp.Q} → ℂ :=
  match (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
  | none => 0
  | some c => concreteRawRow2 ctx a i ((mkConcreteHeatProc ctx a).run m ω) (ω c)

/-- Conditional mean (given the transcript) of the raw `rawRow2` increment at step `m`. -/
def b7bMeanAt (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) :
    {w // w ∈ ctx.D.inp.Q} → ℂ :=
  (mkConcreteHeatProc ctx a).stepMeanVec ctx.P_ext (concreteRawRow2 ctx a i) ((mkConcreteHeatProc ctx a).run m ω)

lemma b7b_centered_row2_eq (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (k : ℕ) :
    (mkConcreteHeatProc ctx a).centeredMartVec ctx.P_ext (concreteRawRow2 ctx a i) k ω =
      ∑ m ∈ Finset.range k, (b7bRawAt ctx a ω i m - b7bMeanAt ctx a ω i m) := by
  rw [he5_centeredMartVec_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold b7bRawAt b7bMeanAt AdaptiveQueryProcess.stepMeanVec
  cases (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
  | none => simp
  | some c => rfl

lemma b7b_centered_row4_eq (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (k : ℕ) :
    (mkConcreteHeatProc ctx a).centeredMartVec ctx.P_ext (concreteRawRow4 ctx a i) k ω =
      (((ctx.H_val ^ ((1 : ℝ) / 4)) : ℝ) : ℂ)⁻¹ •
        (mkConcreteHeatProc ctx a).centeredMartVec ctx.P_ext (concreteRawRow2 ctx a i) k ω := by
  rw [he5_centeredMartVec_eq_sum, he5_centeredMartVec_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold AdaptiveQueryProcess.stepMeanVec
  cases (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
  | none => simp
  | some c =>
    dsimp only; funext j
    simp only [concreteRawRow4, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub]; congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- **Martingale term** (fail channel `concreteRawRow4`): off `concreteBranchFail`, for `k ≤ N`,
`‖∑_{m<k} (raw_m − E raw_m)‖₄ < H^{1/4} t^{s/2} / 100`. -/
lemma b7b_mart_lpNorm4_lt (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a)
    (i : {w // w ∈ ctx.D.inp.Q}) {k : ℕ} (hk : k ≤ ctx.N) :
    lpNorm4 (∑ m ∈ Finset.range k, (b7bRawAt ctx a ω i m - b7bMeanAt ctx a ω i m)) <
      ctx.H_val ^ ((1 : ℝ) / 4) * (ctx.D.inp.t ^ (sPar / 2) / 100) := by
  have hf := (not_mem_concreteBranchFail_unpack ctx a hω).2.2.2.2.1 i k hk
  have hH : 0 < ctx.H_val ^ ((1 : ℝ) / 4) := by
    have := ctx.D.inp.ht_pos; unfold HeatExecCtx.H_val; positivity
  rw [b7b_centered_row4_eq, he5_lpNorm4_smul, b7b_centered_row2_eq] at hf
  rw [norm_inv, Complex.norm_of_nonneg hH.le] at hf
  rw [inv_mul_lt_iff₀ hH] at hf
  exact hf

end StopP2

end

end Anderson3D.HeatExec
