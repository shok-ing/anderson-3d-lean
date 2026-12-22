import Anderson3D.PrefixResetCuts
import Anderson3D.PrefixLimTile
import Anderson3D.GapASchedCuts2

/-!
# The cuts of a tile in `[-8, 8]` are eventually constant

* `mem_active_locInit` : the active sites of the entering stored state are those of the records in the box.
* `cutsOn_trialCuts` : one trial. The shape of the trimmed box is eventually constant in a chart, the diagonal converges there, the
  entry data hold.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.GapLoc
open Anderson3D.GapTrans Anderson3D.GapCRow Anderson3D.AugSweep Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

section One

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The active sites of the entering stored state. -/
lemma mem_active_locInit (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (E : ℝ) (rec : Torus3D H.L → SiteData)
    (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool) (z : Torus3D H.L) :
    z ∈ (locInit T B E rec m σ).curSt.activeSet ↔ z ∈ B ∧ (rec z).kind ≠ .terminal := by
  have key : ∀ (t : ℝ) (sd : SiteData), (preconvertSite t sd).kind ≠ .terminal ↔ sd.kind ≠ .terminal := fun t sd => by
    unfold preconvertSite
    split_ifs with h
    · simp [h]
    · rfl
  have h1 : ((locInit T B E rec m σ).curSt.site z).kind ≠ .terminal ↔
      ((locState B s (H.clock s) (H.clock 0) E rec).site z).kind ≠ .terminal := by
    change ((preconvertStateM T.t (locState B s (H.clock s) (H.clock 0) E rec) _ _).site z).kind ≠ .terminal ↔ _
    unfold preconvertStateM
    dsimp only
    split_ifs <;> first | exact key _ _ | exact Iff.rfl
  rw [GapTrans.mem_act, h1]
  change (if z ∈ B then { rec z with rExact := (rec z).rStored } else voidSite).kind ≠ .terminal ↔ _
  by_cases hz : z ∈ B
  · rw [ite_eq_left hz]; simp [hz]
  · rw [ite_eq_right hz]; simp [hz, voidSite]

end One

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {P : ∀ _ : ℝ, X → ScaleParams}
  {H : ∀ κ x, HorizonConfig (P κ x)}

section Trial

variable {s lv : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (lv κ x)}
  {B : ∀ κ x, Finset (Torus3D (H κ x).L)} {A E : ℝ → X → ℝ} {rec : ∀ κ x, Torus3D (H κ x).L → SiteData}
  {mass : ∀ κ x, Torus3D (H κ x).L → ℝ} {sgn : ∀ κ x, Torus3D (H κ x).L → Bool} {f : ∀ κ x, n → Torus3D (H κ x).L}
  {K : ℝ → X → ℕ} {δ : ℝ → X → ℝ}

/-- **The cuts of one trial in `[-8, 8]` are eventually constant.** `E` is the energy at which the entry data hold; the cuts do not
depend on it. -/
theorem cutsOn_trialCuts (hI : ∀ κ ∈ C, ∀ᶠ x in l κ,
      StoredEntry (T κ x) (T κ x).t⁻¹ (A κ x) (B κ x) (E κ x) (rec κ x) (mass κ x) (sgn κ x))
    (hc : ∀ κ ∈ C, ∃ c₀ > 0, Tendsto (fun x => (P κ x).q * (T κ x).t * ((P κ x).c_r / 2)) (l κ) (𝓝 c₀))
    (hf : ∀ κ ∈ C, ∀ᶠ x in l κ, Function.Injective (f κ x) ∧
      ∀ z ∈ trimBox (B κ x) (locInit (T κ x) (B κ x) 0 (rec κ x) (mass κ x) (sgn κ x)).curSt, ∃ i, f κ x i = z)
    (hQ : StableOn l C fun κ x (i : n) =>
      decide (f κ x i ∈ trimBox (B κ x) (locInit (T κ x) (B κ x) 0 (rec κ x) (mass κ x) (sgn κ x)).curSt))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (H κ x).L (f κ x i) (f κ x j)))
    (hy : ∀ i, TameOn l C fun κ x => trialDiag (T κ x) (B κ x) (rec κ x) (mass κ x) (sgn κ x) (f κ x i))
    (hB : ∀ i, StableOn l C fun κ x => decide (f κ x i ∈ B κ x)) (hkind : ∀ i, StableOn l C fun κ x => (rec κ x (f κ x i)).kind)
    (hkf : ∀ κ ∈ C, ∀ᶠ x in l κ, (H κ x).κ.val = κ) (hδ : TameOn l C δ) (hδ0 : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ δ κ x)
    (hK : StableOn l C K) :
    CutsOn l C fun κ x => trialCuts (T κ x) (B κ x) (rec κ x) (mass κ x) (sgn κ x) (K κ x) (δ κ x) := by
  refine cutsOn_boxCuts hf hQ hadj hy (fun κ hκ => ?_) hkf hδ hδ0 (fun i => ?_) hK
  · obtain ⟨c₀, h0, h1⟩ := hc κ hκ
    refine ⟨c₀ / 2, half_pos h0, ?_⟩
    filter_upwards [hI κ hκ, h1.eventually_const_lt (half_lt_self h0)] with x h2 h3 S e
    obtain ⟨η, C1, u0, ρ, N, K, st, m, σ, I1, I2⟩ := h2
    exact (isBox_tile I1 I2 e 0).mono h3.le
  · refine (((hB i).prodMk (hkind i)).map fun q : Bool × SiteKind => q.1 && decide (q.2 ≠ .terminal)).congr fun κ _ =>
      Eventually.of_forall fun x => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_active_locInit]
    simp

end Trial

end

end Anderson3D.PrefixLim
