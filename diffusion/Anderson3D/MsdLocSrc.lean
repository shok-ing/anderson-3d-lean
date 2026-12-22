import Anderson3D.MsdLocStep

/-!
# The source of a box while another tile is processed

Moment proof, step 12. The tiles of one colour have disjoint boxes, so the box of one of them lies far from the sites changed
by the others.

* **`src_point`**: a committed trial changes the source of a far box by an exponentially small amount.
* `away_of_disjoint`: a box disjoint from the box of a tile is far from the sites changed in this tile.
* `cIx`: the first position of a colour in a list sorted by colours.
-/

namespace Anderson3D.Msd

open Finset Filter
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.AugSweep Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools
open scoped BigOperators Matrix Topology

noncomputable section

lemma away_of_disjoint {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {C : ℝ} (hg : TileGeo T C)
    {B : Finset (Torus3D H.L)} (hB : Disjoint B T.Q_test) : B ⊆ awayT T := by
  intro i hi
  refine mem_filter.2 ⟨mem_univ _, fun a ha => ?_⟩
  have h1 := hg.far_test i (fun h => disjoint_left.1 hB hi h) a ha
  have h2 : 0 < T.t ^ (-5 : ℝ) := Real.rpow_pos_of_pos T.t_pos _
  linarith

/-- **The source of a far box in one committed trial.** -/
theorem src_point {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {Ω : Type}
      {sch : SweepSchedule P H Ω s} {acc acc' : SweepAccM H.L sch.nT} {st1 : GlobalStageState H.L} {σ₁ : Torus3D H.L → Bool}
      {ω₁ : TileOmega P H T} {r : ℕ → TileExecState P H T}, T.t = t → CommTrial sch acc acc' T st1 σ₁ ω₁ r → TrialTails C T r →
      (∀ x ∈ acc.st.activeSet, acc.mass x ≠ 0) → ∀ (av : Torus3D H.L → ℝ) (β ζ η : ℝ), 0 ≤ β → β ≤ P.q → 0 ≤ ζ → ζ ≤ 1 →
      AvOk T av ζ (r 0) → AvOk T av ζ (r T.numSlots) → t ^ (1 / 2 : ℝ) ≤ η → η ≤ 1 →
      (1 + ζ) ^ 2 * (1 - β) * (1 + xiC C t) ≤ 1 - η →
      ∀ {E : Type} [Fintype E] (ρ : Torus3D H.L → Torus3D H.L → ℝ) (Q : CutSys (Torus3D H.L) E) (R₀ W : ℝ), (∀ i j, 0 ≤ ρ i j) →
        (∀ i j, ρ i j ≤ W) → (∀ i j, 0 ≤ Q.tot i j) → (∀ i j, Q.tot i j ≤ W) → ∀ B ⊆ awayT T,
        srcB ρ Q R₀ B (accK (H.clock s) acc'.st acc'.mass) (accB av β acc'.st acc'.mass) ≤
          srcB ρ Q R₀ B (accK (H.clock s) acc.st acc.mass) (accB av β acc.st acc.mass) +
          Fintype.card (Torus3D H.L) * (W * (2 * Real.exp (-(1 / t)))) := by
  have hC0 : 0 < C := by linarith
  filter_upwards [loc_num (C := C) (βm := (2 * C) ^ 2) (lo := (C ^ 3)⁻¹) (up := C ^ 3) hC (by positivity) (by positivity) (by positivity),
    chgC_small hC0.le, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t h1 h2 ht0
  intro P H s l T Ω sch acc acc' st1 σ₁ ω₁ r ht h hr hm av β ζ η hβ0 hβ hζ hζ1 hav0 havN hη hη1 hnum E _ ρ Q R₀ W hρ0 hρW hQ0 hQW B hB
  have hη0 : 0 < η := (Real.rpow_pos_of_pos ht0.1 _).trans_le hη
  have hN := hr.near T.numSlots le_rfl
  obtain ⟨e1, e2⟩ := start_eq h hm (hr.caps 0 (Nat.zero_le _)).inv av β
  obtain ⟨e3, e4⟩ := end_eq h (hr.caps _ le_rfl).inv av β
  rw [e1, e2, e3, e4]
  have k0 := caps_locK hC (hr.caps 0 (Nat.zero_le _)) hβ0 hβ hζ hζ1 hav0 hη0 (by rw [ht]; exact hnum)
  have kN := caps_locK hC (hr.caps _ le_rfl) hβ0 hβ hζ hζ1 havN hη0 (by rw [ht]; exact hnum)
  subst ht
  obtain ⟨N, herr⟩ := h1 η hη hη1 H.L
  have hc0 : 0 ≤ chgC C T.t := by have := T.t_pos; unfold chgC; positivity
  have hgle : ∀ i, gT T i ≤ 1 := fun i => Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hW : 0 ≤ W := (hρ0 0 0).trans (hρW 0 0)
  have hδε : Real.exp (-T.t ^ (-2 : ℝ)) ≤ Real.exp (-(1 / T.t)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h3 : T.t ^ (-1 : ℝ) ≤ T.t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0.1 ht0.2 (by norm_num)
    rwa [Real.rpow_neg_one, ← one_div] at h3
  refine (src_near hW hρ0 hρW hQ0 hQW N k0 kN (T.t ^ (-5 : ℝ) / 4) (Real.exp_pos _).le (fun i hi => ?_) (fun i hi => ?_)
    (herr _ (Real.exp_pos _).le le_rfl) hδε).trans (le_of_eq (by ring))
  · refine (sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => abs_nonneg _).trans ?_
    exact (trial_change hC0.le hr ht0.2 le_rfl (hB hi)).trans ((mul_le_of_le_one_right hc0 (hgle i)).trans h2.2)
  · have hi' := away_not (hB hi)
    obtain ⟨q1, q2⟩ := hN.off i fun q => hi' (hN.S_K0 q)
    unfold bT
    by_cases ha : i ∈ (r 0).curSt.activeSet
    · rw [ite_eq_left ha, ite_eq_left ((act_iff hN hi').2 ha), q2]
    · rw [ite_eq_right ha, ite_eq_right fun q => ha ((act_iff hN hi').1 q)]

/-! ## The colours -/

section Colours

variable (col : ℕ → ℕ) (len : ℕ)

/-- The first position whose colour is at least `c`. -/
def cIx (c : ℕ) : ℕ := Nat.find (p := fun n => len ≤ n ∨ c ≤ col n) ⟨len, Or.inl le_rfl⟩

variable {col len}

lemma cIx_le (c : ℕ) : cIx col len c ≤ len := Nat.find_min' _ (Or.inl le_rfl)

lemma cIx_lt {c j : ℕ} (h : j < cIx col len c) : j < len ∧ col j < c := by
  have := Nat.find_min _ h
  push Not at this
  exact this

lemma cIx_ge (hmono : ∀ i j, i ≤ j → j < len → col i ≤ col j) {c j : ℕ} (h : cIx col len c ≤ j) (hj : j < len) : c ≤ col j := by
  rcases Nat.find_spec (p := fun n => len ≤ n ∨ c ≤ col n) ⟨len, Or.inl le_rfl⟩ with h1 | h1
  · exact absurd (h1.trans h) (not_le.2 hj)
  · exact h1.trans (hmono _ _ h hj)

lemma cIx_mono {c c' : ℕ} (h : c ≤ c') : cIx col len c ≤ cIx col len c' := by
  refine Nat.find_min' _ ?_
  rcases Nat.find_spec (p := fun n => len ≤ n ∨ c' ≤ col n) ⟨len, Or.inl le_rfl⟩ with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (h.trans h1)

lemma cIx_zero : cIx col len 0 = 0 := Nat.le_zero.1 (Nat.find_min' _ (Or.inr (Nat.zero_le _)))

lemma cIx_top {m : ℕ} (h : ∀ j < len, col j < m) : cIx col len m = len := by
  refine le_antisymm (cIx_le _) ?_
  by_contra hlt
  rcases Nat.find_spec (p := fun n => len ≤ n ∨ m ≤ col n) ⟨len, Or.inl le_rfl⟩ with h1 | h1
  · exact hlt h1
  · exact absurd (h _ (not_le.1 hlt)) (not_lt.2 h1)

/-- Two positions between the first positions of two successive colours have the same colour. -/
lemma cIx_col (hmono : ∀ i j, i ≤ j → j < len → col i ≤ col j) {c j : ℕ} (h1 : cIx col len c ≤ j) (h2 : j < cIx col len (c + 1)) :
    col j = c := by
  obtain ⟨h3, h4⟩ := cIx_lt h2
  have := cIx_ge hmono h1 h3
  omega

end Colours

end

end Anderson3D.Msd
