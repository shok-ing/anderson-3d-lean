import Anderson3D.StageTransition

/-!
# Part C glue: a region holding a long segment has many active sites

In a state with the collapsed metric bound, a straight segment of `n` steps contains at least
`n / 2 - B` active sites. Hence a pending set containing all active sites of a region which contains
such a segment has a large component there.
-/

namespace Anderson3D.GapCGlue

open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.StageTrans

noncomputable section

variable {L : ℕ} [NeZero L]

/-- The site `x + n e_0`. -/
def lineSite (x : Torus3D L) (n : ℕ) : Torus3D L := Function.update x 0 (x 0 + (n : ZMod L))

omit [NeZero L] in
lemma lineSite_zero (x : Torus3D L) : lineSite x 0 = x := by
  unfold lineSite; simp

omit [NeZero L] in
lemma lineSite_succ (x : Torus3D L) (n : ℕ) : lineSite x (n + 1) = lineSite (lineSite x n) 1 := by
  unfold lineSite; simp [add_assoc]

lemma torusL1Dist_line (x : Torus3D L) {n : ℕ} (hn : 2 * n ≤ L) :
    torusL1Dist L x (lineSite x n) = n := by
  unfold torusL1Dist lineSite
  rw [Fin.sum_univ_three]
  simp [zmodDist_add_natCast (x 0) hn, zmodDist_self]

lemma torusLinfDist_line (x : Torus3D L) {n : ℕ} (hn : 2 * n ≤ L) :
    torusLinfDist L x (lineSite x n) = n := by
  unfold torusLinfDist lineSite
  simp [zmodDist_add_natCast (x 0) hn, zmodDist_self]

omit [NeZero L] in
lemma lineSite_inj (x : Torus3D L) {i j : ℕ} (hi : i < L) (hj : j < L)
    (h : lineSite x i = lineSite x j) : i = j := by
  have h0 := congrFun h 0
  simp only [lineSite, Function.update_self, add_right_inj] at h0
  have h1 := congrArg ZMod.val h0
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h1

/-- The collapsed length of a segment is at most its number of nonterminal sites. -/
lemma collapsedDist_line_le (hL : 3 ≤ L) (T : Finset (Torus3D L)) (x : Torus3D L) (n : ℕ) :
    collapsedDist L T x (lineSite x n) ≤
      (((Finset.range n).filter fun i => lineSite x i ∉ T).card : ℝ) := by
  induction n with
  | zero => rw [lineSite_zero, collapsedDist_self]; exact Nat.cast_nonneg _
  | succ n ih =>
    have hadj : torusAdj L (lineSite x n) (lineSite x (n + 1)) := by
      rw [lineSite_succ]; exact torusL1Dist_line _ (by omega)
    have h1 := collapsedDist_triangle hL T x (lineSite x n) (lineSite x (n + 1))
    have h2 := collapsedDist_le_one_of_adj T hadj
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hx : lineSite x n ∈ T
    · rw [ite_eq_left (Or.inl hx)] at h2
      simp only [hx, not_true_eq_false, ↓reduceIte]
      linarith
    · have h3 : collapsedDist L T (lineSite x n) (lineSite x (n + 1)) ≤ 1 := by
        refine h2.trans ?_
        split_ifs <;> norm_num
      rw [ite_eq_left hx, Finset.card_insert_of_notMem (by simp)]
      push_cast
      linarith

/-- **Lower bound on the active sites of a region holding a segment.** -/
theorem active_lower (hL : 3 ≤ L) (T Q : Finset (Torus3D L)) (Bm : ℝ)
    (hmet : ∀ a b : Torus3D L, (torusL1Dist L a b : ℝ) / 2 - Bm ≤ collapsedDist L T a b)
    (x : Torus3D L) (n : ℕ) (hn : 2 * n ≤ L) (hQ : ∀ i < n, lineSite x i ∈ Q) :
    (n : ℝ) / 2 - Bm ≤ ((Q.filter fun v => v ∉ T).card : ℝ) := by
  have h1 := hmet x (lineSite x n)
  rw [torusL1Dist_line x hn] at h1
  refine (h1.trans (collapsedDist_line_le hL T x n)).trans ?_
  have h2 : ((Finset.range n).filter fun i => lineSite x i ∉ T).card ≤
      (Q.filter fun v => v ∉ T).card := by
    refine Finset.card_le_card_of_injOn (lineSite x) (fun i hi => ?_) fun i hi j hj h => ?_
    · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hQ i (Finset.mem_range.1 hi1), hi2⟩)
    · have hi1 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
      have hj1 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
      exact lineSite_inj x (by omega) (by omega) h
  exact_mod_cast h2

lemma mem_pendComp_iff' {S : Finset (Torus3D L)} {R : ℕ} {x y : Torus3D L} :
    y ∈ pendComp S R x ↔ y ∈ S ∧ pendConn S R x y := by
  classical exact Finset.mem_filter

/-- A pending site near all of a set of pending sites has them in its component. -/
lemma subset_pendComp {S A : Finset (Torus3D L)} {R : ℕ} {y : Torus3D L} (hy : y ∈ S) (hA : A ⊆ S)
    (hR : ∀ w ∈ A, torusL1Dist L y w ≤ R) : A ⊆ pendComp S R y := fun w hw =>
  (mem_pendComp_iff').2 ⟨hA hw, Relation.ReflTransGen.single ⟨hy, hA hw, hR w hw⟩⟩

/-- **Large component**: all active sites of `Q` are pending, `Q` holds a segment of `n` steps, and
`y` is a pending site near `Q`. -/
theorem pendComp_large (hL : 3 ≤ L) (st : GlobalStageState L) (Q : Finset (Torus3D L)) (Bm : ℝ)
    (hmet : ∀ a b : Torus3D L,
      (torusL1Dist L a b : ℝ) / 2 - Bm ≤ collapsedDist L st.terminalSet a b)
    (hpend : ∀ v ∈ Q, v ∈ st.activeSet → v ∈ st.pendingSet)
    (x : Torus3D L) (n : ℕ) (hn : 2 * n ≤ L) (hQ : ∀ i < n, lineSite x i ∈ Q)
    {R : ℕ} {y : Torus3D L} (hy : y ∈ st.pendingSet) (hR : ∀ w ∈ Q, torusL1Dist L y w ≤ R) :
    (n : ℝ) / 2 - Bm ≤ ((pendComp st.pendingSet R y).card : ℝ) := by
  refine (active_lower hL st.terminalSet Q Bm hmet x n hn hQ).trans ?_
  have hsub : (Q.filter fun v => v ∉ st.terminalSet) ⊆ pendComp st.pendingSet R y := by
    refine subset_pendComp hy (fun v hv => ?_) fun w hw => hR w (Finset.mem_filter.1 hw).1
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    refine hpend v h1 ?_
    rw [GlobalStageState.terminalSet_eq_compl_activeSet] at h2
    simpa using h2
  exact_mod_cast Finset.card_le_card hsub

end

end Anderson3D.GapCGlue
