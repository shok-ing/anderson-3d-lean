import Anderson3D.PrefixResetCuts

/-!
# The cuts of a stored reset in `[-8, 8]` are eventually constant

* `tame_storedDiag` : the stored diagonal converges with the records.
* `cutsOn_oneCuts` : the cuts of one box.
* `cutsOn_resetCuts` : **the cuts of the stored value at one site**: the union over the ball of radius `depth * rad`.
* `meshCuts_oneCuts`, `meshCuts_resetCuts` : inside `[-8, 8]` these cuts are mesh points.

The chart `f` has a fixed finite type and contains all boxes (`J` contains their centres); the radius and the number of levels may still change with the horizon.
The hypothesis `hbox` is the metric condition and a lower bound of the stored damping on the trimmed boxes.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D Anderson3D.StageState Anderson3D.GapLoc Anderson3D.PrefixTree Anderson3D.ResetGeom Anderson3D.GapCRow

noncomputable section

lemma meshCuts_oneCuts {L : ℕ} [NeZero L] (kf : Factor) (c_r : ℝ) (st : GlobalStageState L) (x : Torus3D L) :
    MeshCuts (oneCuts kf c_r st x) := meshCuts_matCuts _ _ _ _ _

lemma meshCuts_resetCuts {L : ℕ} [NeZero L] (kf : Factor) (C₁ c_r : ℝ) (st : GlobalStageState L) (y : Torus3D L) :
    MeshCuts (resetCuts kf C₁ c_r st y) := MeshCuts.biUnion fun x _ => meshCuts_oneCuts kf c_r st x

variable {n : Type*} {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {st : ∀ κ x, GlobalStageState (L κ x)} {f : ∀ κ x, n → Torus3D (L κ x)}

lemma storedDiag_eq {L : ℕ} [NeZero L] (st : GlobalStageState L) (z : Torus3D L) :
    storedDiag st z = if decide ((st.site z).kind = .terminal) = true then ((st.site z).a : ℂ)
      else ((st.site z).a : ℂ) - (st.t : ℂ) * (st.site z).rStored := by
  unfold storedDiag
  by_cases hz : (st.site z).kind = .terminal
  · rw [ite_eq_left (decide_eq_true hz)]
    exact physDiag_terminal (st := withR st fun i => (st.site i).rStored) fun h' => GapLoc.mem_active_iff.1 h' hz
  · rw [ite_eq_right (by simpa using hz)]
    exact physDiag_active (st := withR st fun i => (st.site i).rStored) (GapLoc.mem_active_iff.2 hz)

/-- **The stored diagonal converges.** -/
theorem tame_storedDiag {z : ∀ κ x, Torus3D (L κ x)} (hk : StableOn l C fun κ x => ((st κ x).site (z κ x)).kind)
    (ha : TameOn l C fun κ x => ((st κ x).site (z κ x)).a) (hr : TameOn l C fun κ x => ((st κ x).site (z κ x)).rStored)
    (ht : TameOn l C fun κ x => (st κ x).t) : TameOn l C fun κ x => storedDiag (st κ x) (z κ x) := by
  simp only [storedDiag_eq]
  refine TameOn.ite (hk.map fun k => decide (k = .terminal)) ?_ ?_
  · exact (ha.mono fun κ hκ => hκ.1).map_continuous Complex.continuous_ofReal
  · exact (((ha.prodMk ht).prodMk hr).mono fun κ hκ => hκ.1).map_continuous
      (g := fun p : (ℝ × ℝ) × ℂ => (p.1.1 : ℂ) - (p.1.2 : ℂ) * p.2) (by fun_prop)

variable [Fintype n] [DecidableEq n] [∀ κ, NeBot (l κ)] {kf : ℝ → X → Factor} {c_r : ℝ → X → ℝ}

/-- **The cuts of one box of the stored reset in `[-8, 8]` are eventually constant.** -/
theorem cutsOn_oneCuts {i : n} (hinj : ∀ κ ∈ C, ∀ᶠ x in l κ, Function.Injective (f κ x))
    (hcov : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ resetBall (st κ x).t (f κ x i), ∃ j, f κ x j = z)
    (hQ : StableOn l C fun κ x (j : n) => decide (f κ x j ∈ trimBox (resetBall (st κ x).t (f κ x i)) (st κ x)))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (f κ x i) (f κ x j)))
    (hk : ∀ j, StableOn l C fun κ x => ((st κ x).site (f κ x j)).kind)
    (ha : ∀ j, TameOn l C fun κ x => ((st κ x).site (f κ x j)).a)
    (hr : ∀ j, TameOn l C fun κ x => ((st κ x).site (f κ x j)).rStored)
    (ht : TameOn l C fun κ x => (st κ x).t) (ht0 : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ (st κ x).t)
    (hbox : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∃ b : ℝ, 4 * (Nat.ceil (2 * b) + 2) + 2 < L κ x ∧
      (∀ y z : Torus3D (L κ x), (torusL1Dist (L κ x) y z : ℝ) / 2 - b ≤ collapsedDist (L κ x) (st κ x).terminalSet y z) ∧
      ∀ z ∈ trimBox (resetBall (st κ x).t (f κ x i)) (st κ x), z ∈ (st κ x).activeSet →
        c ≤ (st κ x).t * ((st κ x).site z).rStored.im)
    (hkf : ∀ κ ∈ C, ∀ᶠ x in l κ, (kf κ x).val = κ) (hK : StableOn l C fun κ x => resetK (c_r κ x) (st κ x).t) :
    CutsOn l C fun κ x => oneCuts (kf κ x) (c_r κ x) (st κ x) (f κ x i) := by
  refine cutsOn_boxCuts (f := f) (fun κ hκ => ?_) hQ hadj (fun j => tame_storedDiag (hk j) (ha j) (hr j) ht) (fun κ hκ => ?_)
    hkf (ht.map_continuous (continuous_pow 6000)) (fun κ hκ => ?_) (fun j => ?_) hK
  · filter_upwards [hinj κ hκ, hcov κ hκ] with x h1 h2
    exact ⟨h1, fun z hz => h2 z (trimBox_sub _ _ hz)⟩
  · obtain ⟨c, hc, h1⟩ := hbox κ hκ
    refine ⟨c, hc, h1.mono fun x ⟨b, h2, h3, h4⟩ S e => ?_⟩
    exact isBox_reset (st κ x) _ (fun z => ((st κ x).site z).rStored) h2 h3 h4 e 0
  · obtain ⟨c, hc, h1⟩ := ht0 κ hκ
    exact ⟨c ^ 6000, pow_pos hc _, h1.mono fun x hx => pow_le_pow_left₀ hc.le hx _⟩
  · refine ((hk j).map fun k => decide (k ≠ .terminal)).congr fun κ _ => Eventually.of_forall fun x => ?_
    exact decide_eq_decide.2 GapLoc.mem_active_iff.symm

/-- **The cuts of the stored value at one site in `[-8, 8]` are eventually constant.** -/
theorem cutsOn_resetCuts {i : n} {D : ℝ → X → ℝ} (hinj : ∀ κ ∈ C, ∀ᶠ x in l κ, Function.Injective (f κ x))
    (hball : StableOn l C fun κ x (j : n) =>
      decide (f κ x j ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t)))
    (hcov₀ : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t), ∃ j, f κ x j = z)
    (hcov : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ y ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t),
      ∀ z ∈ resetBall (st κ x).t y, ∃ j, f κ x j = z)
    {J : Set n} (hJ : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ j, f κ x j ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t) → j ∈ J)
    (hQ : ∀ i' ∈ J, StableOn l C fun κ x (j : n) => decide (f κ x j ∈ trimBox (resetBall (st κ x).t (f κ x i')) (st κ x)))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (f κ x i) (f κ x j)))
    (hk : ∀ j, StableOn l C fun κ x => ((st κ x).site (f κ x j)).kind)
    (ha : ∀ j, TameOn l C fun κ x => ((st κ x).site (f κ x j)).a)
    (hr : ∀ j, TameOn l C fun κ x => ((st κ x).site (f κ x j)).rStored)
    (ht : TameOn l C fun κ x => (st κ x).t) (ht0 : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ (st κ x).t)
    (hbox : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, ∃ b : ℝ, 4 * (Nat.ceil (2 * b) + 2) + 2 < L κ x ∧
      (∀ y z : Torus3D (L κ x), (torusL1Dist (L κ x) y z : ℝ) / 2 - b ≤ collapsedDist (L κ x) (st κ x).terminalSet y z) ∧
      ∀ y ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t), ∀ z ∈ resetBall (st κ x).t y,
        z ∈ (st κ x).activeSet → c ≤ (st κ x).t * ((st κ x).site z).rStored.im)
    (hkf : ∀ κ ∈ C, ∀ᶠ x in l κ, (kf κ x).val = κ) (hK : StableOn l C fun κ x => resetK (c_r κ x) (st κ x).t) :
    CutsOn l C fun κ x => resetCuts (kf κ x) (D κ x) (c_r κ x) (st κ x) (f κ x i) := by
  refine CellOn.bind (K := fun κ x (j : n) =>
      decide (f κ x j ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t)))
    (G := fun _ κ x => (resetCuts (kf κ x) (D κ x) (c_r κ x) (st κ x) (f κ x i)).filter fun c => |c| ≤ 8)
    (cellOn_of_stable hball) fun m => ?_
  refine cutsOn_biUnion (f := f) (Finset.univ.filter fun j => m j = true) (fun κ hκ => ?_) fun j hj => ?_
  · filter_upwards [hκ.2, hcov₀ κ hκ.1] with x h1 h2
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    have h3 : ∀ j, m j = true ↔ f κ x j ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t) := fun j => by
      rw [← h1, decide_eq_true_iff]
    constructor
    · intro hz
      obtain ⟨j, rfl⟩ := h2 z hz
      exact ⟨j, (h3 j).2 hz, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact (h3 j).1 hj
  · have hm : m j = true := (Finset.mem_filter.1 hj).2
    have hin : ∀ κ ∈ {κ ∈ C | ∀ᶠ x in l κ, (fun j : n =>
        decide (f κ x j ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t))) = m}, ∀ᶠ x in l κ,
        f κ x j ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t) := fun κ hκ =>
      hκ.2.mono fun x h1 => by rw [← h1] at hm; exact of_decide_eq_true hm
    have hC : {κ ∈ C | ∀ᶠ x in l κ, (fun j : n =>
        decide (f κ x j ∈ l1B (f κ x i) (resetDepth (D κ x) (st κ x).t * resetRad (st κ x).t))) = m} ⊆ C := fun κ h => h.1
    by_cases hjJ : j ∉ J
    · refine ⟨∅, ∅, countable_empty, countable_empty, fun κ hκ => absurd ?_ hjJ⟩
      obtain ⟨x, h1, h2⟩ := ((hin κ hκ).and (hJ κ hκ.1)).exists
      exact h2 j h1
    rw [not_not] at hjJ
    refine cutsOn_oneCuts (fun κ hκ => hinj κ hκ.1) (fun κ hκ => ?_) ((hQ j hjJ).mono hC) (hadj.mono hC) (fun j => (hk j).mono hC)
      (fun j => (ha j).mono hC) (fun j => (hr j).mono hC) (ht.mono hC) (fun κ hκ => ht0 κ hκ.1) (fun κ hκ => ?_)
      (fun κ hκ => hkf κ hκ.1) (hK.mono hC)
    · filter_upwards [hin κ hκ, hcov κ hκ.1] with x h1 h2
      exact h2 _ h1
    · obtain ⟨c, hc, h1⟩ := hbox κ hκ.1
      refine ⟨c, hc, ?_⟩
      filter_upwards [hin κ hκ, h1] with x h2 ⟨b, h3, h4, h5⟩
      exact ⟨b, h3, h4, fun z hz => h5 _ h2 z (trimBox_sub _ _ hz)⟩

end

end Anderson3D.PrefixLim
