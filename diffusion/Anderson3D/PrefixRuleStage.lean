import Anderson3D.PrefixRuleCuts
import Anderson3D.PrefixRuleClear
import Anderson3D.PrefixChartRun

/-!
# The concrete stored run in two charts of one torus

* `slotOrd_std`: the slot lists of translated tiles are translates.
* `stageChart_std`: one stage of the concrete run satisfies `StageChart`; no hypothesis on a definition is left.
* `runPair_std`: after `j` stages, cuts and records agree near two roots which have the same position in the grids, if
  the samples match there.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc Anderson3D.GapA.Exec
  Anderson3D.GapA.Sched Anderson3D.GapAProb Anderson3D.SweepReset Anderson3D.Multiscale Anderson3D.PrefixTree
  Anderson3D.GapCGlue Anderson3D.ResetGeom AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {I : SchedInp P H} {s : Fin H.m} {t t' z₀ w : Fin 3 → ℤ}

/-! ## Order of the slots -/

lemma l1_le_three {L : ℕ} [NeZero L] (x y : Torus3D L) : torusL1Dist L x y ≤ 3 * torusLinfDist L x y := by
  have h0 := Grid.zmodDist_le_linf x y 0
  have h1 := Grid.zmodDist_le_linf x y 1
  have h2 := Grid.zmodDist_le_linf x y 2
  unfold torusL1Dist
  rw [Fin.sum_univ_three]; omega

lemma enl_zero {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) : enl S 0 = S := by
  refine Finset.Subset.antisymm (fun x hx => ?_) (subset_enl S 0)
  obtain ⟨y, hy, h⟩ := mem_enl.1 hx
  have h2 : y = x := funext fun a => (zmodDist_eq_zero_iff _ _).1 (by have := Grid.zmodDist_le_linf y x a; omega)
  exact h2 ▸ hy

/-- **The slot lists are translates.** -/
theorem slotOrd_std (hL : 18 * side H s.val < H.L) (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a)
    (hw : NoSeam s t t' w) : SlotOrd I s t t' w := by
  have h1 : Sh (dv H.L t t') ((I.grid s).tile (tileAt I s t w)) ((I.grid s).tile (tileAt I s t' w)) := by
    have := nbhd_shift (I := I) hd hw 0
    unfold SchedInp.nbhd at this
    rwa [enl_zero, enl_zero] at this
  have hne : ((I.grid s).tile (tileAt I s t w)).Nonempty := ⟨_, (I.grid s).mem_tile.2 rfl⟩
  have hsm : SmallS ((I.grid s).tile (tileAt I s t w)) := fun u hu v hv => by
    have h2 := (I.grid s).linf_lt_of_same (((I.grid s).mem_tile.1 hu).trans ((I.grid s).mem_tile.1 hv).symm)
    have h3 : (I.grid s).b = side H s.val := rfl
    have h4 := l1_le_three u v
    omega
  have h2 := siteOrder_sh (dv H.L t t') hne hsm
  rw [← sh_eq _ h1] at h2
  exact h2

/-! ## True signs -/

lemma trueSign_match {N J : ℕ} {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)} (hω : SampleMatch I I t t' z₀ N J ω ω')
    {z : Fin 3 → ℤ} (hz : dZ z₀ z ≤ N) :
    fullOmegaTrueSign ω (coordChart (I.o 0) t z) = fullOmegaTrueSign ω' (coordChart (I.o 0) t' z) := by
  unfold fullOmegaTrueSign
  rw [hω.sign z hz]
  exact congrArg (fun f => reverseSignAt (ω' (.inl (coordChart (I.o 0) t' z))) f 1)
    (funext fun n => hω.flip z hz n n rfl)

/-! ## One stage -/

/-- The torus is large at the stage `s`. -/
structure LargeAt (H : HorizonConfig P) (s : Fin H.m) : Prop where
  side : 18 * side H s.val < H.L
  ball : BigL H s

/-- **`StageChart` for the concrete stored run.** -/
theorem stageChart_std {N J : ℕ} {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)}
    (hω : SampleMatch I I t t' z₀ N J ω ω') (h0 : I.o s.val = I.o 0) (hsJ : s.val < J) (hL : LargeAt H s)
    (hclk : H.clock s.val ≤ schedTstar I.B)
    (hd : ∀ a, ((8 * side H s.val : ℕ) : ℤ) ∣ t' a - t a) (hreg : ∀ w, dZ z₀ w ≤ N → NoSeam s t t' w)
    (A : ℝ) (B0 : ℕ) (C c_r D₁ D₂ : ℝ) (S0 : Stage0StartData P H) :
    let D := schedRunLoc (privFam I) A B0 C (stdStored I c_r D₁ D₂) S0
    StageChart D D ω ω' (coordChart (I.o 0) t) (coordChart (I.o 0) t') dZ z₀ N s s P.Nc
      (testR H s.val I.B + (side H s.val + boxR H s.val I.B))
      ((resetDepth D₁ (H.clock (s.val + 1)) + 1) * resetRad (H.clock (s.val + 1))) (2 * clearRad H s)
      ((resetDepth D₂ (H.clock (s.val + 1)) + 1) * resetRad (H.clock (s.val + 1))) := by
  have hanc : ∀ k, chargeSite I s k ∈ (I.cfg s k false).Q_test := fun k => subset_enl _ _ (chargeSite_mem I s k)
  have h1 := tilingChart_std hω h0 hsJ hd hreg (fun w hw => slotOrd_std hL.side hd (hreg w hw)) A
    (fun s => resetK c_r (H.clock s.val)) fun s => (H.clock s.val) ^ (6000 : ℕ)
  rw [h0] at h1
  have h2 : ∀ D₀ : ℝ, ResetChart (resetLoc H.L H.κ D₀ c_r (H.clock (s.val + 1))) (resetLoc H.L H.κ D₀ c_r (H.clock (s.val + 1)))
      (coordChart (I.o 0) t) (coordChart (I.o 0) t') dZ z₀ N
      ((resetDepth D₀ (H.clock (s.val + 1)) + 1) * resetRad (H.clock (s.val + 1))) := fun D₀ =>
    resetChart_std _ _ _ _ _ _ _ _ _
  have h3 := clearChart_std (B0 := B0) hL.ball (I.o 0) t t' z₀ N C fun z hz => trueSign_match hω hz
  have hdis : ∀ j k, j ≠ k → I.color s j = I.color s k → Disjoint (schedBox I s j) (schedBox I s k) := fun j k =>
    schedBox_disjoint I s hclk
  intro D
  constructor
  · exact hanc
  · exact hanc
  · exact ⟨I.color s, I.color s, rfl, rfl, hdis, hdis, h1⟩
  · exact h2 D₁
  · exact h3
  · exact h2 D₂
  · exact Iff.rfl

/-- Radius read by the stage `s`. -/
def stageRad (I : SchedInp P H) (D₁ D₂ : ℝ) (s : Fin H.m) : ℕ :=
  P.Nc * (testR H s.val I.B + (side H s.val + boxR H s.val I.B)) +
    (resetDepth D₁ (H.clock (s.val + 1)) + 1) * resetRad (H.clock (s.val + 1)) + 2 * clearRad H s +
    (resetDepth D₂ (H.clock (s.val + 1)) + 1) * resetRad (H.clock (s.val + 1))

/-- **The concrete run near two roots of one torus.** -/
theorem runPair_std {N j : ℕ} (hj : j ≤ H.m) {ω ω' : FullOmega H.L H.m (PrivIx I) (PrivV I)}
    (hω : SampleMatch I I t t' z₀ N j ω ω') (h0 : ∀ s < j, I.o s = I.o 0) (hL : ∀ s : Fin H.m, s.val < j → LargeAt H s)
    (hclk : ∀ s < j, H.clock s ≤ schedTstar I.B)
    (hd : ∀ s < j, ∀ a, ((8 * side H s : ℕ) : ℤ) ∣ t' a - t a)
    (hreg : ∀ s : Fin H.m, s.val < j → ∀ w, dZ z₀ w ≤ N → NoSeam s t t' w)
    (A : ℝ) (B0 : ℕ) (C c_r D₁ D₂ : ℝ) (S0 : Stage0StartData P H) {r : ℕ}
    (hr : r + ∑ l ∈ Finset.range j, (if h : l < H.m then stageRad I D₁ D₂ ⟨l, h⟩ else 0) ≤ N) :
    let D := schedRunLoc (privFam I) A B0 C (stdStored I c_r D₁ D₂) S0
    PairMatch (chartRel (coordChart (I.o 0) t) (coordChart (I.o 0) t') (zball dZ z₀ r)) Eq
      (runPair D P.u P.v ω j) (runPair D P.u P.v ω' j) := by
  intro D
  have hOK : RunLocOK D P.u P.v := schedRunLocOK _ _ _ _ (stdStored_ok I c_r D₁ D₂) S0
  have hsum : ∀ l ∈ Finset.range j, (fun l => P.Nc * (testR H l I.B + (side H l + boxR H l I.B)) +
      (resetDepth D₁ (H.clock (l + 1)) + 1) * resetRad (H.clock (l + 1)) +
      2 * Nat.floor (H.clock (l + 1) ^ (-10 : ℝ)) +
      (resetDepth D₂ (H.clock (l + 1)) + 1) * resetRad (H.clock (l + 1))) l =
        if h : l < H.m then stageRad I D₁ D₂ ⟨l, h⟩ else 0 := fun l hl => by
    rw [dite_eq_left ((Finset.mem_range.1 hl).trans_le hj)]; rfl
  refine runPair_chart (D := D) (D' := D) (z₀ := z₀) (N := N) (e := coordChart (I.o 0) t) (e' := coordChart (I.o 0) t')
    hOK hOK hj hj (n := fun _ => P.Nc) (a := fun l => testR H l I.B + (side H l + boxR H l I.B))
    (b₁ := fun l => (resetDepth D₁ (H.clock (l + 1)) + 1) * resetRad (H.clock (l + 1)))
    (c := fun l => 2 * Nat.floor (H.clock (l + 1) ^ (-10 : ℝ)))
    (b₂ := fun l => (resetDepth D₂ (H.clock (l + 1)) + 1) * resetRad (H.clock (l + 1))) rfl (fun _ _ _ => rfl)
    (fun i hi => ?_) j le_rfl r ?_
  · exact stageChart_std (s := ⟨i, hi.trans_le hj⟩) hω (h0 i hi) hi (hL _ hi) (hclk i hi) (hd i hi) (hreg _ hi)
      A B0 C c_r D₁ D₂ S0
  · rw [Finset.sum_congr rfl hsum]; exact hr

end

end Anderson3D.PrefixRule
