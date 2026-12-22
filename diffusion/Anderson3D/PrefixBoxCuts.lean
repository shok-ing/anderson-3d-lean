import Anderson3D.GapBIn8
import Anderson3D.PrefixRuleHeatStep

/-!
# The energy cuts of a heat box are midpoints

One heat context, no limits. `S` is a set of energies which contains the two ends of the cell and is closed under midpoints.

* `pt_mem`, `gcell_mem`, `bcell_mem` : the points of the dyadic meshes between two points of `S` lie in `S`, so the initial cells and
  the cells of the children have their ends in `S`.
* `CIn S r` : the cell of the state `r` and the children which it excludes have their ends in `S`. `CIn.advance`, `CIn.step`, `CIn.run` :
  this is kept by the recursion over the levels, by a step and by the run.
* `heatCuts_sub` : the energy cuts of the context lie in `S`, for all replies.
-/

namespace Anderson3D.PrefixLim

open Set
open Anderson3D Anderson3D.HeatExec Anderson3D.AdaptiveHeat Anderson3D.GapBIn Anderson3D.PrefixRule

noncomputable section

variable {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, (a + b) / 2 ∈ S)

/-! ## Meshes -/

lemma gcut_le (P : ℝ → ℝ → Prop) (a b : ℝ) (i : ℕ) : GridCells.gcut P a b i ≤ 2 ^ GridCells.glev P a b := by
  classical
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    change PrefixLemma.gstep _ _ _ _ ≤ _
    unfold PrefixLemma.gstep
    split_ifs
    · exact Nat.findGreatest_le _
    · exact le_rfl

include hS

lemma pt_mem {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : ∀ n k : ℕ, k ≤ 2 ^ n → GridCells.pt a b n k ∈ S
  | 0, k, h => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa using h) with rfl | rfl
    · rwa [GridCells.pt_zero]
    · have h1 := GridCells.pt_top a b 0
      rw [pow_zero] at h1; rwa [h1]
  | n + 1, k, h => by
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [pow_succ] at h
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
    · have h1 : GridCells.pt a b (n + 1) k = GridCells.pt a b n j := by
        unfold GridCells.pt; rw [hj, pow_succ]; push_cast; field_simp
      rw [h1]; exact pt_mem ha hb n j (by omega)
    · have h1 : GridCells.pt a b (n + 1) k = (GridCells.pt a b n j + GridCells.pt a b n (j + 1)) / 2 := by
        unfold GridCells.pt; rw [hj, pow_succ]; push_cast; field_simp; ring
      rw [h1]; exact hS _ (pt_mem ha hb n j (by omega)) _ (pt_mem ha hb n (j + 1) (by omega))

lemma gcell_mem {P : ℝ → ℝ → Prop} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) {i : ℕ} {c : ℝ × ℝ × ℝ} (h : GridCells.gcell P a b i = some c) :
    c.1 ∈ S ∧ c.2.1 ∈ S := by
  classical
  unfold GridCells.gcell at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  exact ⟨pt_mem hS ha hb _ _ (gcut_le _ _ _ _), pt_mem hS ha hb _ _ (gcut_le _ _ _ _)⟩

lemma bcell_mem {B : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ} (ha : a ∈ S) (hb : b ∈ S) {i : ℕ} {p : ℝ × ℝ}
    (h : GridCells.bcell B a b n i = some p) : p.1 ∈ S ∧ p.2 ∈ S := by
  classical
  cases i with
  | zero => exact absurd h (by simp [GridCells.bcell])
  | succ i =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := List.mem_range.1 (List.mem_of_mem_filter (List.mem_of_getElem? hk))
    exact ⟨pt_mem hS ha hb _ _ h1.le, pt_mem hS ha hb _ _ h1⟩

/-! ## States -/

variable {L : ℕ} [NeZero L] {ctx : HeatExecCtx L}

omit hS in
/-- Cell and excluded children of a state have their ends in `S`. -/
structure CIn (S : Set ℝ) (r : RichHeatState ctx) : Prop where
  lo : r.cellLo ∈ S
  hi : r.cellHi ∈ S
  ex : ∀ e, r.exitExcl = some e → ∀ i p, e i = some p → p.1 ∈ S ∧ p.2 ∈ S

omit hS in
lemma CIn.congr {r r' : RichHeatState ctx} (h : CIn S r) (h1 : r'.cellLo = r.cellLo) (h2 : r'.cellHi = r.cellHi)
    (h3 : r'.exitExcl = r.exitExcl ∨ r'.exitExcl = none) : CIn S r' := by
  refine ⟨h1 ▸ h.lo, h2 ▸ h.hi, fun e he => ?_⟩
  rcases h3 with h3 | h3
  · exact h.ex e (h3 ▸ he)
  · rw [h3] at he; exact absurd he (by simp)

omit hS in
lemma CIn.select {r : RichHeatState ctx} (h : CIn S r) (x : {w // w ∈ ctx.D.extCoords}) : CIn S (selectPrimaryOrFail ctx r x) := by
  classical
  unfold selectPrimaryOrFail
  dsimp only
  split_ifs
  · exact h.congr rfl rfl (Or.inl rfl)
  · exact h.congr rfl rfl (Or.inl rfl)

lemma child_mem {r : RichHeatState ctx} (h : CIn S r) (α : ℝ) (i : Fin ctx.M_child) (p : ℝ × ℝ)
    (hp : ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi α i = some p) : p.1 ∈ S ∧ p.2 ∈ S := bcell_mem hS h.lo h.hi hp

lemma CIn.branch {r : RichHeatState ctx} (h : CIn S r) (α : ℝ) (i : Fin ctx.M_child) {k : RichHeatState ctx → RichHeatState ctx}
    (hk : ∀ s, CIn S s → CIn S (k s)) :
    CIn S (branchStep ctx r (ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi α) i k) := by
  classical
  unfold branchStep
  split_ifs with h0
  · exact ⟨h.lo, h.hi, fun e he j p hp => child_mem hS h α j p (by obtain rfl := Option.some.inj he; exact hp)⟩
  · cases hp : ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi α i with
    | none => exact h.congr rfl rfl (Or.inl rfl)
    | some p =>
      have h1 := child_mem hS h α i p hp
      have h2 : ∀ τ, CIn S (advanceChildState ctx r p τ) := fun τ => ⟨h1.1, h1.2, h.ex⟩
      dsimp only
      split_ifs
      · exact (h2 (HeatScores.scheduleTau ctx.D.inp.t (r.level + 1))).congr rfl rfl (Or.inl rfl)
      · exact hk _ (h2 _)
      · exact h.congr rfl rfl (Or.inl rfl)

/-- **The recursion over the levels.** -/
theorem CIn.advance (a : Addr ctx) (f : ℕ) : ∀ {r : RichHeatState ctx}, CIn S r → CIn S (advanceLevels ctx a f r) := by
  classical
  induction f with
  | zero =>
    intro r h
    cases hp : findHighScorePivot ctx r with
    | some x => rw [advance_some a 0 r hp]; exact h.select x
    | none => rw [advance_zero_none a r hp]; exact h.congr rfl rfl (Or.inr rfl)
  | succ f ih =>
    intro r h
    cases hp : findHighScorePivot ctx r with
    | some x => rw [advance_some a _ r hp]; exact h.select x
    | none =>
      by_cases hl : r.level < ctx.J_max
      swap
      · rw [advance_top a f r hp hl]; exact h.congr rfl rfl (Or.inr rfl)
      cases hr : ridgePick ctx r (HeatScores.scheduleTau ctx.D.inp.t (r.level + 1)) with
      | some q =>
        rw [advance_ridge a f r hp hl hr]
        exact CIn.select (CIn.congr (r' := ridgeSt r q.1 q.2.1) h rfl rfl (Or.inl rfl)) _
      | none =>
        by_cases hJ : r.level + 1 = ctx.J_max
        · rw [advance_last a f r hp hl hr hJ]; exact h.congr rfl rfl (Or.inr rfl)
        · rw [advance_branch a f r hp hl hr hJ]; exact h.branch hS _ _ fun s hs => ih hs

/-- One step. -/
lemma CIn.step (a : Addr ctx) {r : RichHeatState ctx} (h : CIn S r) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool) :
    CIn S (richStepWith ctx a r c s) := by
  classical
  have hm : CIn S (richStepMid ctx r c s) := h.congr rfl rfl (Or.inl rfl)
  unfold richStepWith
  dsimp only
  split_ifs
  · exact hm.congr rfl rfl (Or.inl rfl)
  · exact hm.congr rfl rfl (Or.inl rfl)
  · cases popUnreadQueue ctx (richStepMid ctx r c s).readSet (richStepMid ctx r c s).queue with
    | none => exact CIn.advance hS a _ (hm.congr rfl rfl (Or.inl rfl))
    | some p => exact hm.congr rfl rfl (Or.inl rfl)

variable (hlo : ctx.D.E_lo ∈ S) (hhi : ctx.D.E_hi ∈ S)

include hlo hhi

/-- Ends of the initial cells. -/
lemma init_mem {i : Fin ctx.M_init} {c : ℝ × ℝ × ℝ} (h : ctx.initCells i = some c) : c.1 ∈ S ∧ c.2.1 ∈ S :=
  gcell_mem hS hlo hhi h

/-- **The run.** -/
theorem CIn.run (a : Addr ctx) (ω : Replies ctx) : ∀ k, CIn S (richRun ctx a k ω)
  | 0 => by
    classical
    have hd : CIn S (deadRichState ctx) := ⟨hlo, hhi, fun e he => absurd he (by simp [deadRichState])⟩
    change CIn S (richInit ctx a)
    unfold richInit
    cases hc : ctx.initCells a.1 with
    | none => exact hd
    | some c =>
      have h1 := init_mem hS hlo hhi hc
      dsimp only
      split_ifs
      · exact CIn.advance hS a _ ⟨h1.1, h1.2, fun e he => absurd he (by simp)⟩
      · exact hd
  | k + 1 => by
    have ih := CIn.run a ω k
    unfold richRun
    dsimp only
    split_ifs
    · cases (richRun ctx a k ω).nextPivot with
      | none => exact ih
      | some c => exact ih.step hS a c _
    · exact ih

/-- **The energy cuts of a heat box lie in `S`.** -/
theorem heatCuts_sub (ω : Replies ctx) : (heatCuts ctx ω : Set ℝ) ⊆ S := by
  classical
  have key : ∀ {M : ℕ} (e : Fin M → Option (ℝ × ℝ)), (∀ i p, e i = some p → p.1 ∈ S ∧ p.2 ∈ S) → ∀ c ∈ ends e, c ∈ S := by
    intro M e he c hc
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hc
    cases hp : e i with
    | none => rw [hp] at hi; exact absurd hi (Finset.notMem_empty c)
    | some p =>
      rw [hp] at hi
      rcases Finset.mem_insert.1 hi with rfl | h
      · exact (he i p hp).1
      · rw [Finset.mem_singleton.1 h]; exact (he i p hp).2
  intro c hc
  have h1 := (Finset.mem_filter.1 hc).1
  rcases Finset.mem_union.1 h1 with h | h
  · refine key _ (fun i p hp => ?_) c h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact init_mem hS hlo hhi hq
  · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 h
    refine key _ (fun i p hp => ?_) c ha
    have h2 := CIn.run hS hlo hhi a ω ctx.N
    unfold exitTable at hp
    cases he : (richRun ctx a ctx.N ω).exitExcl with
    | none => rw [he] at hp; exact absurd hp (by simp)
    | some e => rw [he] at hp; exact h2.ex e he i p hp

end

end Anderson3D.PrefixLim
