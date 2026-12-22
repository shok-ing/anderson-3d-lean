import Anderson3D.PrefixLimReset
import Anderson3D.PrefixZeroTrim

/-!
# The trimmed boxes of a convergent cube

`trim_of_kind` : in the chart of a cube of `ℤ³`, the trimmed boxes of the balls which lie in the cube of radius `N` are stable, if the
kinds in the cube of radius `N + 1` are.  This is the hypothesis `trim` of `TameWin`.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.GapLoc Anderson3D.Operator Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {st : ∀ κ x, GlobalStageState (L κ x)} {o : ∀ κ x, Torus3D (L κ x)} {t : ℝ → X → Site3D} {z₀ : Site3D} {N : ℕ}

/-- **The kinds in the cube of radius `N + 1` decide the trimmed boxes** of the balls which lie in the cube of radius `N`. -/
theorem trim_of_kind {R : ℕ} (hL : ∀ κ ∈ C, Tendsto (L κ) (l κ) atTop)
    (hk : ∀ v, dZ z₀ v ≤ N + 1 → StableOn l C fun κ x => ((st κ x).site (coordChart (o κ x) (t κ x) v)).kind) {v : Site3D}
    (hv : dZ z₀ v + R ≤ N) {w : Site3D} (hw : dZ z₀ w ≤ N) : StableOn l C fun κ x =>
      decide (coordChart (o κ x) (t κ x) w ∈ trimBox (l1B (coordChart (o κ x) (t κ x) v) R) (st κ x)) := by
  classical
  have hv1 : dZ z₀ v ≤ N + 1 := by omega
  have hB : StableOn l C fun κ x (i : {v // v ∈ winB z₀ (N + 1)}) =>
      decide (winF (o κ x) (t κ x) i ∈ l1B (coordChart (o κ x) (t κ x) v) R) := by
    refine (stableOn_const fun i : {v // v ∈ winB z₀ (N + 1)} => decide (∑ a : Fin 3, (v a - i.1 a).natAbs ≤ R)).congr
      fun κ hκ => ((hL κ hκ).eventually_ge_atTop (4 * (N + 1))).mono fun x hx => funext fun i => decide_eq_decide.2 ?_
    rw [mem_l1B, ← winF_l1 hx (o κ x) (t κ x) ⟨v, mem_winB.2 hv1⟩ i]
    rfl
  have h1 := PrefixZero.stableOn_trimBox (f := fun κ x => winF (z₀ := z₀) (N := N + 1) (o κ x) (t κ x)) (st := st) hL hB
    (((hB.prodMk (StableOn.pi fun i : {v // v ∈ winB z₀ (N + 1)} => hk i.1 (mem_winB.1 i.2))).map
      fun p (i : {v // v ∈ winB z₀ (N + 1)}) => p.1 i && decide (p.2 i = .terminal)).congr fun κ _ => Eventually.of_forall fun x =>
        funext fun i => by simp only [Bool.decide_and]; rfl)
    ((stableOn_const fun v w : {v // v ∈ winB z₀ (N + 1)} => decide (PrefixGreen.adjZ v.1 w.1)).congr fun κ hκ =>
      ((hL κ hκ).eventually_ge_atTop (4 * (N + 1))).mono fun x hx => funext fun v => funext fun w =>
        decide_eq_decide.2 (winF_adj hx _ _ v w).symm)
    fun κ _ => Eventually.of_forall fun x z hz u hu => by
      have h2 : u ∈ l1B (winF (z₀ := z₀) (N := N + 1) (o κ x) (t κ x) ⟨v, mem_winB.2 hv1⟩) (R + 1) := by
        rw [mem_l1B] at hz ⊢
        exact (torusL1Dist_triangle _ _ z _).trans (Nat.add_le_add hz (le_of_eq hu))
      obtain ⟨k, _, e⟩ := winF_cov (r := N + 1) (o κ x) (t κ x) (by change dZ z₀ v + (R + 1) ≤ N + 1; omega) le_rfl u h2
      exact ⟨k, e⟩
  exact h1.map fun p => p ⟨w, mem_winB.2 (by omega)⟩

end

end Anderson3D.PrefixLim
