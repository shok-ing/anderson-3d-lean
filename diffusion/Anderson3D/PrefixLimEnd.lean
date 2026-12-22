import Anderson3D.PrefixLimRun
import Anderson3D.PrefixBoxEnd
import Anderson3D.PrefixBoxCuts

/-!
# The decision of a heat context near the limit

* `final_wk` : the final state of a followed branch which is not dead has the right inverse.
* `dec_of` : the decision is stable if the end test and the group of the final state are.
* `ctxDec_stable` : **the decision of a heat context at a fixed energy is stable.**
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.HeatExec Anderson3D.AdaptiveHeat
open Anderson3D.GapBIn

noncomputable section

lemma final_wk {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (ω : Replies ctx) (E : ℝ) (h : (heatFinal ctx ω E).status ≠ .deadBranch) :
    Wk (heatFinal ctx ω E) :=
  .of_rich (richRun_invariant ctx (heatAddr ctx ω E) ctx.N ω) h

variable {n : Type*} {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {ctx : ∀ κ x, HeatExecCtx (L κ x)} {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}}

open Classical in
/-- **The decision is stable** if the end test and the group are. -/
theorem dec_of {ω : ∀ κ x, Replies (ctx κ x)} {K : ℝ → X → ℝ} {E : ℝ}
    (hA : StableOn l C fun κ x => decide (Accept (K κ x) (heatFinal (ctx κ x) (ω κ x) E)))
    (hG : StableOn l C fun κ x => tabC (e κ x) (group (heatFinal (ctx κ x) (ω κ x) E))) :
    StableOn l C fun κ x => (tabC (e κ x) (ctxDec (K κ x) (ctx κ x) (ω κ x) E).V, tabC (e κ x) (ctxDec (K κ x) (ctx κ x) (ω κ x) E).F) := by
  have h0 : ∀ κ x, tabC (e κ x) ∅ = fun _ => false := fun κ x => funext fun i => decide_eq_false (Finset.notMem_empty _)
  refine ((hA.prodMk hG).map fun p => (if p.1 = true then p.2 else fun _ => false, if p.1 = true then fun _ => false else p.2)).congr
    fun κ _ => Eventually.of_forall fun x => ?_
  by_cases h : Accept (K κ x) (heatFinal (ctx κ x) (ω κ x) E)
  · rw [ctxDec_accept h]
    dsimp only
    rw [ite_eq_left (decide_eq_true h), ite_eq_left (decide_eq_true h), h0]
  · rw [ctxDec_reject h]
    dsimp only
    rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h), h0]

/-- **The decision of a heat context at a fixed energy is stable.** -/
theorem ctxDec_stable [Fintype n] [DecidableEq n] [∀ κ, NeBot (l κ)] {a₀ b₀ : ℝ} (hc : TCtx l C ctx e a₀ b₀)
    {ω : ∀ κ x, Replies (ctx κ x)} (hω : StableOn l C fun κ x => repC (e κ x) (ω κ x)) {K : ℝ → X → ℝ} (hK : TameOn l C K)
    (hK0 : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ K κ x) (E : ℝ) :
    StableOn l C fun κ x => (tabC (e κ x) (ctxDec (K κ x) (ctx κ x) (ω κ x) E).V, tabC (e κ x) (ctxDec (K κ x) (ctx κ x) (ω κ x) E).F) :=
  have h := tc_final hc hω E
  dec_of (stable_accept hc h (.of_forall fun _ _ => Eventually.of_forall fun _ => final_wk _ E) hK hK0) (stable_group hc h)

end

end Anderson3D.PrefixLim
