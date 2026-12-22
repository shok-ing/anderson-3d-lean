import Anderson3D.GapBIn6

/-!
# Part B inputs, section 7: the heat branch followed at one energy

The heat process is defined for prescribed branch addresses.  `heatAddr ctx ω E` is the address
followed at the energy `E`: start in an initial cell containing `E`, and whenever the branch completes
on an exit region with `E` in one of its child intervals, enter the least such child.

* `followed_spec` : the final state is not dead, `E` lies in its cell, and if it is completed then `E`
  lies in its exit region.
* `heatAddr_congr` : the address and the final state depend on the replies only through the sites read
  by the followed branch itself.
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatExec
open AndersonTools
open AndersonTools.Replay

noncomputable section

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- Replies of the exterior sites. -/
abbrev Replies := {x // x ∈ ctx.D.extCoords} → Bool

/-- Branch addresses of a context. -/
abbrev Addr := HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max

/-! ## One checkpoint -/

/-- Same cell and level, not dead, and no exit region. -/
structure Keeps (r s : RichHeatState ctx) : Prop where
  live : s.status ≠ .deadBranch
  lo : s.cellLo = r.cellLo
  hi : s.cellHi = r.cellHi
  level : s.level = r.level
  noexit : s.status = .completed → s.exitExcl = none

/-- State after a checkpoint without a high score. -/
def chkState (r : RichHeatState ctx) : RichHeatState ctx :=
  { r with
    beta := 0, tau := scheduleTau ctx.D.inp.t (r.level + 1), baseScoreInc := r.cumScoreInc, nextPivot := none,
    phiVal := ctx.safeScorePhi r.T_ext r.yCur r.G_full 0 (r.rho0 * scheduleTau ctx.D.inp.t (r.level + 1)) }

open Classical in
/-- Choice of slot `i` among the child intervals `e`, continuing with `k`. -/
def branchStep (r : RichHeatState ctx) (e : Fin ctx.M_child → Option (ℝ × ℝ)) (i : Fin ctx.M_child)
    (k : RichHeatState ctx → RichHeatState ctx) : RichHeatState ctx :=
  if i.val = 0 then
    { chkState ctx r with status := .completed, nextPivot := none, exitExcl := some e }
  else
    match e i with
    | none => { chkState ctx r with status := .deadBranch, nextPivot := none }
    | some p =>
        if ctx.D.E_lo < p.2 ∧ p.1 < ctx.D.E_hi then
          if advanceChildFail ctx r p (scheduleTau ctx.D.inp.t (r.level + 1)) then
            { advanceChildState ctx r p (scheduleTau ctx.D.inp.t (r.level + 1)) with
              status := .numFail, nextPivot := none }
          else k (advanceChildState ctx r p (scheduleTau ctx.D.inp.t (r.level + 1)))
        else { chkState ctx r with status := .deadBranch, nextPivot := none }

lemma selectPrimary_keeps (r : RichHeatState ctx) (x : {w // w ∈ ctx.D.extCoords}) :
    Keeps ctx r (selectPrimaryOrFail ctx r x) := by
  unfold selectPrimaryOrFail; dsimp only
  split_ifs
  · exact ⟨by simp, rfl, rfl, rfl, by simp⟩
  · exact ⟨by simp, rfl, rfl, rfl, by simp⟩

/-- The address enters a call of `advanceLevels` only through the slot at the current level. -/
lemma advance_cases (f : ℕ) (r : RichHeatState ctx) :
    (∃ s, (∀ a : Addr ctx, advanceLevels ctx a (f + 1) r = s) ∧ Keeps ctx r s) ∨
    ∃ hlev : r.level < ctx.J_max, ∃ e, ∀ a : Addr ctx,
      advanceLevels ctx a (f + 1) r = branchStep ctx r e (a.2 ⟨r.level, hlev⟩) (advanceLevels ctx a f) := by
  classical
  cases hfp : findHighScorePivot ctx r with
  | some x =>
    exact Or.inl ⟨_, fun a => by simp only [advanceLevels, hfp], selectPrimary_keeps ctx r x⟩
  | none =>
    by_cases hlev : r.level < ctx.J_max
    · by_cases hcond : ∃ (β' τ' : ℝ) (x : {w // w ∈ ctx.D.extCoords}),
          0 ≤ β' ∧ β' ≤ r.beta ∧ scheduleTau ctx.D.inp.t (r.level + 1) ≤ τ' ∧ τ' ≤ r.tau ∧ x ∉ r.readSet ∧
          (∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full β' (r.rho0 * τ') i ≤ 2 * ctx.l) ∧
          ctx.safeRowScore r.T_ext r.yCur r.G_full β' (r.rho0 * τ') (extInQ ctx.D x) = 2 * ctx.l ∧
          ctx.safeScorePhi r.T_ext r.yCur r.G_full β' (r.rho0 * τ') ≤ r.phiVal
      · left
        refine ⟨_, fun a => by simp only [advanceLevels, hfp]; rw [dite_eq_left hlev, dite_eq_left hcond], ?_⟩
        have h := selectPrimary_keeps ctx
          { r with
            beta := Classical.choose hcond, tau := Classical.choose (Classical.choose_spec hcond),
            baseScoreInc := r.cumScoreInc, nextPivot := none,
            phiVal := ctx.safeScorePhi r.T_ext r.yCur r.G_full (Classical.choose hcond)
              (r.rho0 * Classical.choose (Classical.choose_spec hcond)) }
          (Classical.choose (Classical.choose_spec (Classical.choose_spec hcond)))
        exact ⟨h.live, h.lo, h.hi, h.level, h.noexit⟩
      · by_cases hJ : r.level + 1 = ctx.J_max
        · left
          refine ⟨{ chkState ctx r with status := .completed, nextPivot := none, exitExcl := none },
            fun a => ?_, ⟨by simp, rfl, rfl, rfl, fun _ => rfl⟩⟩
          simp only [advanceLevels, hfp]; rw [dite_eq_left hlev, dite_eq_right hcond, ite_eq_left hJ]; rfl
        · right
          refine ⟨hlev, ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi
            (r.rho0 * scheduleTau ctx.D.inp.t (r.level + 1)), fun a => ?_⟩
          simp only [advanceLevels, hfp]; rw [dite_eq_left hlev, dite_eq_right hcond, ite_eq_right hJ]
          rfl
    · left
      refine ⟨{ r with status := .completed, nextPivot := none, exitExcl := none },
        fun a => ?_, ⟨by simp, rfl, rfl, rfl, fun _ => rfl⟩⟩
      simp only [advanceLevels, hfp]; rw [dite_eq_right hlev]

/-- Without fuel the address is not used. -/
lemma advance_zero_fuel (r : RichHeatState ctx) :
    ∃ s, (∀ a : Addr ctx, advanceLevels ctx a 0 r = s) ∧ Keeps ctx r s := by
  by_cases h : ∃ x, findHighScorePivot ctx r = some x
  · exact ⟨_, fun a => by simp only [advanceLevels]; rw [dite_eq_left h], selectPrimary_keeps ctx r _⟩
  · exact ⟨{ r with status := .completed, nextPivot := none, exitExcl := none },
      fun a => by simp only [advanceLevels]; rw [dite_eq_right h], ⟨by simp, rfl, rfl, rfl, fun _ => rfl⟩⟩

/-- If all slots from the current level on are `0`, the cell is kept. -/
lemma advance_zero (a : Addr ctx) (f : ℕ) (r : RichHeatState ctx)
    (h0 : ∀ j : Fin ctx.J_max, r.level ≤ j.val → (a.2 j).val = 0) :
    (advanceLevels ctx a f r).status ≠ .deadBranch ∧ (advanceLevels ctx a f r).cellLo = r.cellLo ∧
      (advanceLevels ctx a f r).cellHi = r.cellHi ∧ (advanceLevels ctx a f r).level = r.level := by
  cases f with
  | zero => obtain ⟨s, h, hk⟩ := advance_zero_fuel ctx r; rw [h]; exact ⟨hk.live, hk.lo, hk.hi, hk.level⟩
  | succ f =>
    rcases advance_cases ctx f r with ⟨s, h, hk⟩ | ⟨hlev, e, h⟩
    · rw [h]; exact ⟨hk.live, hk.lo, hk.hi, hk.level⟩
    · rw [h]; unfold branchStep; rw [ite_eq_left (h0 ⟨r.level, hlev⟩ le_rfl)]
      exact ⟨by simp, rfl, rfl, rfl⟩

/-! ## Changing one slot -/

/-- `r` has completed at level `ℓ` on an exit region, and `r'` has gone on; if slot `idx` contains `E`,
then `r'` is in a cell containing `E` at a later level. -/
def Fork (E : ℝ) (ℓ : ℕ) (idx : Fin ctx.M_child) (r r' : RichHeatState ctx) : Prop :=
  r.status = .completed ∧ r.level = ℓ ∧ r.readSet ⊆ r'.readSet ∧ ∃ e, r.exitExcl = some e ∧
    ∀ p, e idx = some p → E ∈ Icc p.1 p.2 →
      r'.status ≠ .deadBranch ∧ E ∈ Icc r'.cellLo r'.cellHi ∧ ℓ < r'.level

/-- Equal states, not completed on an exit region at level `ℓ`. -/
def SameNoExit (ℓ : ℕ) (r r' : RichHeatState ctx) : Prop :=
  r = r' ∧ (r.status = .completed → r.exitExcl ≠ none → r.level ≠ ℓ)

/-- `a'` arises from `a` by putting `idx ≠ 0` at level `ℓ`, where and beyond which `a` has zeros. -/
structure SlotChange (ℓ : ℕ) (idx : Fin ctx.M_child) (a a' : Addr ctx) : Prop where
  init : a'.1 = a.1
  off : ∀ j : Fin ctx.J_max, j.val ≠ ℓ → a'.2 j = a.2 j
  at_ : ∀ j : Fin ctx.J_max, j.val = ℓ → a'.2 j = idx
  zero : ∀ j : Fin ctx.J_max, ℓ ≤ j.val → (a.2 j).val = 0
  ne : idx.val ≠ 0

variable {ctx}

lemma SlotChange.zero' {ℓ : ℕ} {idx : Fin ctx.M_child} {a a' : Addr ctx} (h : SlotChange ctx ℓ idx a a')
    {m : ℕ} (hm : ℓ < m) (j : Fin ctx.J_max) (hj : m ≤ j.val) : (a'.2 j).val = 0 := by
  rw [h.off j (by omega)]; exact h.zero j (by omega)

lemma advance_fork {E : ℝ} (hE : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi) {ℓ : ℕ} {idx : Fin ctx.M_child}
    {a a' : Addr ctx} (hs : SlotChange ctx ℓ idx a a') (f : ℕ) : ∀ r : RichHeatState ctx,
    SameNoExit ctx ℓ (advanceLevels ctx a f r) (advanceLevels ctx a' f r) ∨
      Fork ctx E ℓ idx (advanceLevels ctx a f r) (advanceLevels ctx a' f r) := by
  classical
  induction f with
  | zero =>
    intro r
    obtain ⟨s, h, hk⟩ := advance_zero_fuel ctx r
    rw [h, h]; exact Or.inl ⟨rfl, fun h1 h2 => absurd (hk.noexit h1) h2⟩
  | succ f ih =>
    intro r
    rcases advance_cases ctx f r with ⟨s, h, hk⟩ | ⟨hlev, e, h⟩
    · rw [h, h]; exact Or.inl ⟨rfl, fun h1 h2 => absurd (hk.noexit h1) h2⟩
    · by_cases hl : r.level = ℓ
      · right
        have hread : (advanceLevels ctx a' (f + 1) r).readSet = r.readSet :=
          (advanceLevels_basic ctx a' (f + 1) r).1
        have h1 : advanceLevels ctx a (f + 1) r =
            { chkState ctx r with status := .completed, nextPivot := none, exitExcl := some e } := by
          rw [h]; unfold branchStep; rw [ite_eq_left (hs.zero ⟨r.level, hlev⟩ hl.ge)]
        rw [h1]
        refine ⟨rfl, hl, by rw [hread]; exact Finset.Subset.refl _, e, rfl, fun p hp hEp => ?_⟩
        rw [h a', hs.at_ ⟨r.level, hlev⟩ hl]
        unfold branchStep
        rw [ite_eq_right hs.ne, hp]
        dsimp only
        rw [ite_eq_left ⟨hE.1.trans_le hEp.2, hEp.1.trans_lt hE.2⟩]
        split_ifs with hf
        · exact ⟨by simp, hEp, by change ℓ < r.level + 1; omega⟩
        · obtain ⟨k1, k2, k3, k4⟩ := advance_zero ctx a' f
            (advanceChildState ctx r p (scheduleTau ctx.D.inp.t (r.level + 1)))
            (fun j hj => hs.zero' (m := r.level + 1) (by omega) j hj)
          refine ⟨k1, by rw [k2, k3]; exact hEp, ?_⟩
          rw [k4]; change ℓ < r.level + 1; omega
      · rw [h a, h a', hs.off ⟨r.level, hlev⟩ hl]
        unfold branchStep
        split_ifs with h0
        · exact Or.inl ⟨rfl, fun _ _ => hl⟩
        · cases e (a.2 ⟨r.level, hlev⟩) with
          | none => exact Or.inl ⟨rfl, fun h1 => by simp at h1⟩
          | some p =>
            dsimp only
            split_ifs with h2 h3
            · exact Or.inl ⟨rfl, fun h1 => by simp at h1⟩
            · exact ih _
            · exact Or.inl ⟨rfl, fun h1 => by simp at h1⟩

/-! ## One query and the start -/

lemma step_cases (r : RichHeatState ctx) (c : {x // x ∈ ctx.D.extCoords}) (b : Bool) :
    (∃ s, (∀ a : Addr ctx, richStepWith ctx a r c b = s) ∧ Keeps ctx r s) ∨
    ∃ (f : ℕ) (r₁ : RichHeatState ctx), (∀ a : Addr ctx, richStepWith ctx a r c b = advanceLevels ctx a f r₁) ∧
      r₁.cellLo = r.cellLo ∧ r₁.cellHi = r.cellHi ∧ r₁.level = r.level := by
  classical
  by_cases h1 : (projBranchState ctx r).spatialStopTriggered c b = true
  · left
    refine ⟨{ richStepMid ctx r c b with status := .spatialFail }, fun a => ?_,
      ⟨by simp, rfl, rfl, rfl, by simp⟩⟩
    unfold richStepWith; dsimp only; rw [ite_eq_left h1]
  · by_cases h2 : richStepNumFailCond ctx (richStepMid ctx r c b)
    · left
      refine ⟨{ richStepMid ctx r c b with status := .numFail }, fun a => ?_,
        ⟨by simp, rfl, rfl, rfl, by simp⟩⟩
      unfold richStepWith; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]
    · cases hq : popUnreadQueue ctx (richStepMid ctx r c b).readSet (richStepMid ctx r c b).queue with
      | some q =>
        left
        refine ⟨{ richStepMid ctx r c b with
            status := .active, isExtra := true, nextPivot := some q.1.1, queue := (q.1.1, q.1.2) :: q.2 },
          fun a => ?_, ⟨by simp, rfl, rfl, rfl, by simp⟩⟩
        unfold richStepWith; dsimp only; rw [ite_eq_right h1, ite_eq_right h2, hq]
      | none =>
        right
        refine ⟨ctx.J_max - (richStepMid ctx r c b).level,
          { richStepMid ctx r c b with status := .active, queue := [], blockRevs := ∅ }, fun a => ?_,
          rfl, rfl, rfl⟩
        unfold richStepWith; dsimp only; rw [ite_eq_right h1, ite_eq_right h2, hq]

lemma init_cases {i : Fin ctx.M_init} {c : ℝ × ℝ × ℝ} (hc : ctx.initCells i = some c) {E : ℝ}
    (hE : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi) (hEc : E ∈ Icc c.1 c.2.1) :
    ∃ r₁ : RichHeatState ctx, (∀ a : Addr ctx, a.1 = i → richInit ctx a = advanceLevels ctx a ctx.J_max r₁) ∧
      r₁.cellLo = c.1 ∧ r₁.cellHi = c.2.1 ∧ r₁.level = 0 := by
  classical
  refine ⟨_, fun a ha => by
    subst ha; unfold richInit; rw [hc]; dsimp only
    rw [ite_eq_left ⟨hE.1.trans_le hEc.2, hEc.1.trans_lt hE.2⟩], rfl, rfl, rfl⟩

/-! ## Runs -/

lemma run_succ (a : Addr ctx) (k : ℕ) (ω : Replies ctx) :
    ((richRun ctx a k ω).status = .active ∧ ∃ c, (richRun ctx a k ω).nextPivot = some c ∧
      richRun ctx a (k + 1) ω = richStepWith ctx a (richRun ctx a k ω) c (ω c)) ∨
    ((¬ (richRun ctx a k ω).status = .active ∨ (richRun ctx a k ω).nextPivot = none) ∧
      richRun ctx a (k + 1) ω = richRun ctx a k ω) := by
  by_cases h : (richRun ctx a k ω).status = .active
  · cases hc : (richRun ctx a k ω).nextPivot with
    | none =>
      refine Or.inr ⟨Or.inr rfl, ?_⟩
      conv_lhs => dsimp only [richRun]
      rw [ite_eq_left h, hc]
    | some c =>
      refine Or.inl ⟨h, c, rfl, ?_⟩
      conv_lhs => dsimp only [richRun]
      rw [ite_eq_left h, hc]
  · refine Or.inr ⟨Or.inl h, ?_⟩
    conv_lhs => dsimp only [richRun]
    rw [ite_eq_right h]

/-- One query keeps the cell if all slots from the current level on are `0`. -/
lemma run_keeps (a : Addr ctx) (k : ℕ) (ω : Replies ctx)
    (h0 : ∀ j : Fin ctx.J_max, (richRun ctx a k ω).level ≤ j.val → (a.2 j).val = 0)
    (hl : (richRun ctx a k ω).status ≠ .deadBranch) :
    (richRun ctx a (k + 1) ω).status ≠ .deadBranch ∧
      (richRun ctx a (k + 1) ω).cellLo = (richRun ctx a k ω).cellLo ∧
      (richRun ctx a (k + 1) ω).cellHi = (richRun ctx a k ω).cellHi ∧
      (richRun ctx a (k + 1) ω).level = (richRun ctx a k ω).level := by
  rcases run_succ a k ω with ⟨_, c, _, h⟩ | ⟨_, h⟩
  · rw [h]
    rcases step_cases (richRun ctx a k ω) c (ω c) with ⟨s, hs, hk⟩ | ⟨f, r₁, hs, h1, h2, h3⟩
    · rw [hs]; exact ⟨hk.live, hk.lo, hk.hi, hk.level⟩
    · rw [hs]
      obtain ⟨k1, k2, k3, k4⟩ := advance_zero ctx a f r₁ (by rw [h3]; exact h0)
      exact ⟨k1, k2.trans h1, k3.trans h2, k4.trans h3⟩
  · rw [h]; exact ⟨hl, rfl, rfl, rfl⟩

lemma run_fork {E : ℝ} (hE : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi) {ℓ : ℕ} {idx : Fin ctx.M_child}
    {a a' : Addr ctx} (hs : SlotChange ctx ℓ idx a a') {c : ℝ × ℝ × ℝ} (hc : ctx.initCells a.1 = some c)
    (hEc : E ∈ Icc c.1 c.2.1) (ω : Replies ctx) (k : ℕ) :
    SameNoExit ctx ℓ (richRun ctx a k ω) (richRun ctx a' k ω) ∨
      Fork ctx E ℓ idx (richRun ctx a k ω) (richRun ctx a' k ω) := by
  induction k with
  | zero =>
    obtain ⟨r₁, h, _⟩ := init_cases hc hE hEc
    change SameNoExit ctx ℓ (richInit ctx a) (richInit ctx a') ∨ Fork ctx E ℓ idx (richInit ctx a) (richInit ctx a')
    rw [h a rfl, h a' hs.init]; exact advance_fork hE hs _ r₁
  | succ k ih =>
    rcases ih with ⟨heq, hno⟩ | hf
    · rcases run_succ a k ω with ⟨hact, d, hd, h⟩ | ⟨hstop, h⟩
      · have h' : richRun ctx a' (k + 1) ω = richStepWith ctx a' (richRun ctx a k ω) d (ω d) := by
          rcases run_succ a' k ω with ⟨_, d', hd', h'⟩ | ⟨h1, _⟩
          · rw [← heq] at hd' h'
            obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
            exact h'
          · rw [← heq] at h1
            rcases h1 with h1 | h1
            · exact absurd hact h1
            · rw [hd] at h1; simp at h1
        rw [h, h']
        rcases step_cases (richRun ctx a k ω) d (ω d) with ⟨s, hs', hk⟩ | ⟨f, r₁, hs', _⟩
        · rw [hs', hs']; exact Or.inl ⟨rfl, fun h1 h2 => absurd (hk.noexit h1) h2⟩
        · rw [hs', hs']; exact advance_fork hE hs f r₁
      · have h' : richRun ctx a' (k + 1) ω = richRun ctx a' k ω := by
          rcases run_succ a' k ω with ⟨h1, d', hd', _⟩ | ⟨_, h'⟩
          · rw [← heq] at h1 hd'
            rcases hstop with h2 | h2
            · exact absurd h1 h2
            · rw [hd'] at h2; simp at h2
          · exact h'
        rw [h, h']; exact Or.inl ⟨heq, hno⟩
    · obtain ⟨h1, h2, h3, e, h4, h5⟩ := hf
      have h : richRun ctx a (k + 1) ω = richRun ctx a k ω := by
        rcases run_succ a k ω with ⟨h, _⟩ | ⟨_, h⟩
        · rw [h1] at h; simp at h
        · exact h
      rw [h]
      refine Or.inr ⟨h1, h2, h3.trans (richRun_readSet_mono ctx a' ω (Nat.le_succ k)), e, h4,
        fun p hp hEp => ?_⟩
      obtain ⟨g1, g2, g3⟩ := h5 p hp hEp
      obtain ⟨k1, k2, k3, k4⟩ := run_keeps a' k ω (fun j hj => hs.zero' g3 j hj) g1
      exact ⟨k1, by rw [k2, k3]; exact g2, by rw [k4]; exact g3⟩

/-- A run depends on the replies only through the sites it has read. -/
lemma run_congr (a : Addr ctx) {ω ω' : Replies ctx} (k : ℕ)
    (h : ∀ x ∈ (richRun ctx a k ω).readSet, ω x = ω' x) : richRun ctx a k ω' = richRun ctx a k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih fun x hx => h x (richRun_readSet_mono ctx a ω (Nat.le_succ k) hx)
    rcases run_succ a k ω with ⟨hact, c, hc, h1⟩ | ⟨hstop, h1⟩
    · have hcm : c ∈ (richRun ctx a (k + 1) ω).readSet := by
        rw [h1, (richStepWith_readSet ctx a _ c _).1]; exact Finset.mem_insert_self _ _
      rcases run_succ a k ω' with ⟨_, c', hc', h2⟩ | ⟨h2, _⟩
      · rw [hk] at hc' h2
        obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
        rw [h2, h1, h c hcm]
      · rw [hk] at h2
        rcases h2 with h2 | h2
        · exact absurd hact h2
        · rw [hc] at h2; simp at h2
    · rcases run_succ a k ω' with ⟨h2, c', hc', _⟩ | ⟨_, h2⟩
      · rw [hk] at h2 hc'
        rcases hstop with h3 | h3
        · exact absurd h2 h3
        · rw [hc'] at h3; simp at h3
      · rw [h2, h1, hk]

/-! ## The followed address -/

open Classical in
/-- Slots whose closed interval contains `E`. -/
def hitSet {M : ℕ} (e : Fin M → Option (ℝ × ℝ)) (E : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun i => ∃ p, e i = some p ∧ E ∈ Icc p.1 p.2

/-- Least slot whose closed interval contains `E`. -/
def pick {M : ℕ} (e : Fin M → Option (ℝ × ℝ)) (E : ℝ) : Option (Fin M) :=
  if h : (hitSet e E).Nonempty then some ((hitSet e E).min' h) else none

lemma pick_some {M : ℕ} {e : Fin M → Option (ℝ × ℝ)} {E : ℝ} {i : Fin M} (h : pick e E = some i) :
    ∃ p, e i = some p ∧ E ∈ Icc p.1 p.2 := by
  classical
  unfold pick at h
  split_ifs at h with hn
  rw [← Option.some.inj h]
  exact (Finset.mem_filter.mp ((hitSet e E).min'_mem hn)).2

lemma pick_none {M : ℕ} {e : Fin M → Option (ℝ × ℝ)} {E : ℝ} (h : pick e E = none) (i : Fin M)
    (p : ℝ × ℝ) (hp : e i = some p) : E ∉ Icc p.1 p.2 := fun hE => by
  classical
  have hn : (hitSet e E).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hE⟩⟩
  unfold pick at h; rw [dite_eq_left hn] at h; simp at h

variable (ctx)

/-- Intervals of the initial cells. -/
def initIvl : Fin ctx.M_init → Option (ℝ × ℝ) := fun i => (ctx.initCells i).map fun c => (c.1, c.2.1)

/-- Starting address at `E`: an initial cell containing `E`, all slots `0`. -/
def startAddr (E : ℝ) : Addr ctx :=
  ((pick (initIvl ctx) E).getD ⟨0, Nat.succ_pos _⟩, fun _ => ⟨0, Nat.succ_pos _⟩)

/-- Child slot of a final state to be entered at `E`. -/
def childSlot (r : RichHeatState ctx) (E : ℝ) : Option (Fin ctx.M_child) :=
  if r.status = .completed then r.exitExcl.bind fun e => pick e E else none

/-- Put slot `i` at level `ℓ`. -/
def setSlot (a : Addr ctx) (ℓ : ℕ) : Option (Fin ctx.M_child) → Addr ctx
  | none => a
  | some i => (a.1, fun j => if j.val = ℓ then i else a.2 j)

/-- One refinement of the address at `E`. -/
def nextAddr (ω : Replies ctx) (E : ℝ) (a : Addr ctx) : Addr ctx :=
  setSlot ctx a (richRun ctx a ctx.N ω).level (childSlot ctx (richRun ctx a ctx.N ω) E)

/-- **The branch address followed at the energy `E`.** -/
def heatAddr (ω : Replies ctx) (E : ℝ) : Addr ctx := (nextAddr ctx ω E)^[ctx.J_max] (startAddr ctx E)

/-- Final state of the branch followed at `E`. -/
def heatFinal (ω : Replies ctx) (E : ℝ) : RichHeatState ctx := richRun ctx (heatAddr ctx ω E) ctx.N ω

variable {ctx}

/-- Invariant of the refinement. -/
structure GoodAddr (ω : Replies ctx) (E : ℝ) (a : Addr ctx) : Prop where
  init : ∃ c, ctx.initCells a.1 = some c ∧ E ∈ Icc c.1 c.2.1
  live : (richRun ctx a ctx.N ω).status ≠ .deadBranch
  cell : E ∈ Icc (richRun ctx a ctx.N ω).cellLo (richRun ctx a ctx.N ω).cellHi
  zero : ∀ j : Fin ctx.J_max, (richRun ctx a ctx.N ω).level ≤ j.val → (a.2 j).val = 0

lemma startAddr_good (ω : Replies ctx) {E : ℝ} (hE : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi) :
    GoodAddr ω E (startAddr ctx E) := by
  obtain ⟨i₀, c₀, h1, h2⟩ := ctx.initCells_spec.2 E ⟨hE.1.le, hE.2.le⟩
  have hinit : ∃ c, ctx.initCells (startAddr ctx E).1 = some c ∧ E ∈ Icc c.1 c.2.1 := by
    cases hp : pick (initIvl ctx) E with
    | none => exact absurd h2 (pick_none hp i₀ (c₀.1, c₀.2.1) (by unfold initIvl; rw [h1]; rfl))
    | some i =>
      obtain ⟨p, h3, h4⟩ := pick_some hp
      have hs : (startAddr ctx E).1 = i := by unfold startAddr; rw [hp]; rfl
      rw [hs]
      unfold initIvl at h3
      obtain ⟨c, h5, rfl⟩ := Option.map_eq_some_iff.mp h3
      exact ⟨c, h5, h4⟩
  obtain ⟨c, hc, hEc⟩ := hinit
  have h0 : ∀ j : Fin ctx.J_max, ((startAddr ctx E).2 j).val = 0 := fun _ => rfl
  have key : ∀ k, (richRun ctx (startAddr ctx E) k ω).status ≠ .deadBranch ∧
      E ∈ Icc (richRun ctx (startAddr ctx E) k ω).cellLo (richRun ctx (startAddr ctx E) k ω).cellHi := by
    intro k
    induction k with
    | zero =>
      obtain ⟨r₁, h, g1, g2, _⟩ := init_cases hc hE hEc
      obtain ⟨k1, k2, k3, _⟩ := advance_zero ctx (startAddr ctx E) ctx.J_max r₁ fun j _ => h0 j
      change (richInit ctx _).status ≠ _ ∧ E ∈ Icc (richInit ctx _).cellLo (richInit ctx _).cellHi
      rw [h _ rfl]
      exact ⟨k1, by rw [k2, k3, g1, g2]; exact hEc⟩
    | succ k ih =>
      obtain ⟨k1, k2, k3, _⟩ := run_keeps (startAddr ctx E) k ω (fun j _ => h0 j) ih.1
      exact ⟨k1, by rw [k2, k3]; exact ih.2⟩
  exact ⟨⟨c, hc, hEc⟩, (key ctx.N).1, (key ctx.N).2, fun j _ => h0 j⟩

lemma childSlot_some {r : RichHeatState ctx} {E : ℝ} {i : Fin ctx.M_child}
    (h : childSlot ctx r E = some i) : r.status = .completed ∧ ∃ e p, r.exitExcl = some e ∧
      e i = some p ∧ E ∈ Icc p.1 p.2 := by
  unfold childSlot at h
  split_ifs at h with hc
  obtain ⟨e, he, hp⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, h1, h2⟩ := pick_some hp
  exact ⟨hc, e, p, he, h1, h2⟩

/-- A real refinement keeps the invariant, raises the level and only adds reads. -/
lemma nextAddr_good {ω : Replies ctx} {E : ℝ} (hE : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi) {a : Addr ctx}
    (ha : GoodAddr ω E a) {i : Fin ctx.M_child} (hi : childSlot ctx (richRun ctx a ctx.N ω) E = some i) :
    GoodAddr ω E (nextAddr ctx ω E a) ∧
      (richRun ctx a ctx.N ω).level < (richRun ctx (nextAddr ctx ω E a) ctx.N ω).level ∧
      (richRun ctx a ctx.N ω).readSet ⊆ (richRun ctx (nextAddr ctx ω E a) ctx.N ω).readSet := by
  obtain ⟨r, hr⟩ : ∃ r, r = richRun ctx a ctx.N ω := ⟨_, rfl⟩
  have hinv : RichInvariant ctx r := hr ▸ richRun_invariant ctx a ctx.N ω
  have hlive := ha.live
  have hzero := ha.zero
  rw [← hr] at hi hlive hzero
  obtain ⟨hc, e, p, he, hp, hEp⟩ := childSlot_some hi
  have hi0 : i.val ≠ 0 := fun h0 => by
    have hcs := hinv.hcell_sub hlive
    obtain ⟨idx, hidx⟩ := hinv.hinit_cell hlive
    have hic := ctx.initCells_spec.1 idx _ hidx
    have hys := hinv.ySharp_props ctx
    rcases hinv.hcomp_exit hc with ⟨h1, _, _⟩ | ⟨_, _, h1⟩
    · rw [h1] at he; simp at he
    · rw [h1] at he
      have hz := (ctx.childSubdivAt_spec r.T_ext r.yCur hinv.hT_sub hinv.hT_card hinv.hT_loc hys.1 hys.2.1
        hys.2.2 (hic.1.trans hcs.1) hcs.2.1 (hcs.2.2.1.trans hic.2.2.1)
        (mul_pos hinv.hparams.1 hinv.hparams.2.2.2.1)).1
      have h2 : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
      rw [← Option.some.inj he, h2, hz] at hp
      simp at hp
  have ha' : nextAddr ctx ω E a = (a.1, fun j => if j.val = r.level then i else a.2 j) := by
    unfold nextAddr; rw [← hr, hi]; rfl
  have hs : SlotChange ctx r.level i a (nextAddr ctx ω E a) := by
    rw [ha']
    exact ⟨rfl, fun j hj => ite_eq_right hj, fun j hj => ite_eq_left hj, hzero, hi0⟩
  obtain ⟨c, hc1, hc2⟩ := ha.init
  rcases run_fork hE hs hc1 hc2 ω ctx.N with ⟨_, h2⟩ | ⟨_, _, h3, e', h4, h5⟩
  · rw [← hr] at h2
    exact absurd rfl (h2 hc (by rw [he]; simp))
  · rw [← hr, he] at h4
    rw [← Option.some.inj h4] at h5
    obtain ⟨g1, g2, g3⟩ := h5 p hp hEp
    exact ⟨⟨⟨c, by rw [hs.init]; exact hc1, hc2⟩, g1, g2, fun j hj => hs.zero' g3 j hj⟩,
      by rw [← hr]; exact g3, h3⟩

lemma nextAddr_none {ω : Replies ctx} {E : ℝ} {a : Addr ctx}
    (h : childSlot ctx (richRun ctx a ctx.N ω) E = none) : nextAddr ctx ω E a = a := by
  unfold nextAddr; rw [h]; rfl

lemma iterate_good {ω : Replies ctx} {E : ℝ} (hE : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi) (n : ℕ) :
    GoodAddr ω E ((nextAddr ctx ω E)^[n] (startAddr ctx E)) ∧
    (childSlot ctx (richRun ctx ((nextAddr ctx ω E)^[n] (startAddr ctx E)) ctx.N ω) E = none ∨
      n ≤ (richRun ctx ((nextAddr ctx ω E)^[n] (startAddr ctx E)) ctx.N ω).level) := by
  induction n with
  | zero => exact ⟨startAddr_good ω hE, Or.inr (Nat.zero_le _)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (nextAddr ctx ω E)^[n] (startAddr ctx E) = a at ih ⊢
    cases h : childSlot ctx (richRun ctx a ctx.N ω) E with
    | none => rw [nextAddr_none h]; exact ⟨ih.1, Or.inl h⟩
    | some i =>
      obtain ⟨g1, g2, _⟩ := nextAddr_good hE ih.1 h
      refine ⟨g1, Or.inr ?_⟩
      rcases ih.2 with h' | h'
      · rw [h] at h'; simp at h'
      · omega

/-- **The followed branch.** Its final state is not dead, `E` lies in its cell, and if it is completed
then `E` lies in its exit region. -/
theorem followed_spec (ω : Replies ctx) {E : ℝ} (hE : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi) :
    (heatFinal ctx ω E).status ≠ .deadBranch ∧
    E ∈ Icc (heatFinal ctx ω E).cellLo (heatFinal ctx ω E).cellHi ∧
    ((heatFinal ctx ω E).status = .completed → E ∈ exitRegion (heatFinal ctx ω E)) := by
  obtain ⟨h1, h2⟩ := iterate_good (ω := ω) hE ctx.J_max
  refine ⟨h1.live, h1.cell, fun hc => ⟨h1.cell, fun e he idx p hp => ?_⟩⟩
  have hlev := (richRun_invariant ctx (heatAddr ctx ω E) ctx.N ω).hlev_lt
  have hn : childSlot ctx (heatFinal ctx ω E) E = none := h2.resolve_right (not_le.mpr hlev)
  unfold childSlot at hn
  rw [ite_eq_left hc, he] at hn
  exact pick_none hn idx p hp

/-- **Transcript property.** If the replies agree on the sites read by the branch followed at `E`, the
followed address and its final state are the same. -/
theorem heatAddr_congr {ω ω' : Replies ctx} {E : ℝ} (hE : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi)
    (h : ∀ x ∈ (heatFinal ctx ω E).readSet, ω x = ω' x) :
    heatAddr ctx ω' E = heatAddr ctx ω E ∧ heatFinal ctx ω' E = heatFinal ctx ω E := by
  have hmono : ∀ n, (richRun ctx ((nextAddr ctx ω E)^[n] (startAddr ctx E)) ctx.N ω).readSet ⊆
      (richRun ctx ((nextAddr ctx ω E)^[n + 1] (startAddr ctx E)) ctx.N ω).readSet := fun n => by
    rw [Function.iterate_succ_apply']
    cases hc : childSlot ctx (richRun ctx ((nextAddr ctx ω E)^[n] (startAddr ctx E)) ctx.N ω) E with
    | none => rw [nextAddr_none hc]
    | some i => exact (nextAddr_good hE (iterate_good hE n).1 hc).2.2
  have hsub : ∀ n ≤ ctx.J_max, (richRun ctx ((nextAddr ctx ω E)^[n] (startAddr ctx E)) ctx.N ω).readSet ⊆
      (heatFinal ctx ω E).readSet := fun n hn =>
    monotone_nat_of_le_succ (f := fun n => (richRun ctx ((nextAddr ctx ω E)^[n] (startAddr ctx E)) ctx.N ω).readSet)
      hmono hn
  have hit : ∀ n ≤ ctx.J_max, (nextAddr ctx ω' E)^[n] (startAddr ctx E) =
      (nextAddr ctx ω E)^[n] (startAddr ctx E) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have h2 := run_congr _ ctx.N fun x hx => h x (hsub n (by omega) hx)
      change setSlot ctx _ (richRun ctx _ ctx.N ω').level (childSlot ctx (richRun ctx _ ctx.N ω') E) = _
      rw [h2]; rfl
  have h1 : heatAddr ctx ω' E = heatAddr ctx ω E := hit _ le_rfl
  refine ⟨h1, ?_⟩
  unfold heatFinal
  rw [h1]
  exact run_congr _ ctx.N h

end

end Anderson3D.GapBIn
