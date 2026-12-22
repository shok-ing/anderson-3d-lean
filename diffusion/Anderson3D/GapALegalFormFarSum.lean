import Anderson3D.GapALegalFormFar

/-!
# Part A, O1/O2: volume-free sum of the far parts of all tiles

`farSum_of_geometry`: the entries of the records outside the boxes `Q_a` have row and column sums,
over all tiles together, which are exponentially small in the distance between `K_a` and the
complement of `Q_a` and do not depend on the volume.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapALegal.MassState
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L] {A₀ : Finset (Torus3D L)}

/-- Bound of the far part of tile `a`: `C e(x) e(y)` unless both sites are in `Q_a`. -/
def farF (C ν : ℝ) (Ka Qs : ℕ → Finset (Torus3D L)) (a : ℕ)
    (p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : ℝ :=
  if portSiteOf p ∈ Qs a ∧ portSiteOf p' ∈ Qs a then 0
  else C * (expSum ν (Ka a) (portSiteOf p) * expSum ν (Ka a) (portSiteOf p'))

/-- Total far part of the tiles. -/
def farδ (C μ R Nk : ℝ) (M_ov : ℕ) : ℝ :=
  C * Real.exp (-(μ * R)) * (M_ov * Zsum μ) * (2 * (Nk * Zsum μ))

lemma expSum_far {μ R : ℝ} (hμ : 0 ≤ μ) {S : Finset (Torus3D L)} {x : Torus3D L}
    (hR : ∀ z ∈ S, R ≤ dR x z) : expSum (2 * μ) S x ≤ Real.exp (-(μ * R)) * expSum μ S x := by
  unfold expSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (hR z hz) hμ
  linarith

/-- The sizes of all tiles at one site: overlap times a volume-free constant. -/
lemma sum_tiles_expSum {N M_ov : ℕ} {μ : ℝ} (hμ : 0 < μ) {Ka : ℕ → Finset (Torus3D L)}
    (hov : ∀ z, ((Finset.range N).filter fun a => z ∈ Ka a).card ≤ M_ov) (x : Torus3D L) :
    ∑ a ∈ Finset.range N, expSum μ (Ka a) x ≤ M_ov * Zsum μ := by
  have h1 : ∀ a, expSum μ (Ka a) x = ∑ z, if z ∈ Ka a then Real.exp (-(μ * dR x z)) else 0 := fun a => by
    unfold expSum; rw [← Finset.sum_filter]; congr 1; ext z; simp
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  calc _ ≤ ∑ z, (M_ov : ℝ) * Real.exp (-(μ * dR x z)) := Finset.sum_le_sum fun z _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hov z) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_exp_le hμ x) (Nat.cast_nonneg _)

/-- **The far parts of all tiles together are exponentially small, without a volume factor.** -/
theorem farSum_of_geometry {N M_ov : ℕ} {C μ R Nk : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hNk : 0 ≤ Nk)
    {Ka Qs : ℕ → Finset (Torus3D L)}
    (hR : ∀ a < N, ∀ x, x ∉ Qs a → ∀ z ∈ Ka a, R ≤ dR x z)
    (hcard : ∀ a < N, ((Ka a).card : ℝ) ≤ Nk)
    (hov : ∀ z, ((Finset.range N).filter fun a => z ∈ Ka a).card ≤ M_ov) :
    PhaseSeq.FarSum (Ω := {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) N (farF C (2 * μ) Ka Qs) (farδ C μ R Nk M_ov) := by
  have hZ := (Zsum_pos hμ).le
  have hE : 0 ≤ Real.exp (-(μ * R)) := (Real.exp_pos _).le
  have hnn : ∀ a p p', 0 ≤ farF (A₀ := A₀) C (2 * μ) Ka Qs a p p' := fun a p p' => by
    unfold farF; split_ifs
    · exact le_rfl
    · exact mul_nonneg hC (mul_nonneg (expSum_nonneg _ _ _) (expSum_nonneg _ _ _))
  have hsym : ∀ a p p', farF (A₀ := A₀) C (2 * μ) Ka Qs a p p' = farF C (2 * μ) Ka Qs a p' p :=
    fun a p p' => by
      unfold farF
      by_cases h1 : portSiteOf p ∈ Qs a <;> by_cases h2 : portSiteOf p' ∈ Qs a
      · simp [h1, h2]
      all_goals
        simp only [h1, h2, and_true, and_false, ↓reduceIte]
        ring
  have hpt : ∀ a < N, ∀ p p', farF (A₀ := A₀) C (2 * μ) Ka Qs a p p' ≤
      C * Real.exp (-(μ * R)) * (expSum μ (Ka a) (portSiteOf p) * expSum μ (Ka a) (portSiteOf p')) := by
    intro a ha p p'
    have h1 := expSum_nonneg μ (Ka a) (portSiteOf p)
    have h2 := expSum_nonneg μ (Ka a) (portSiteOf p')
    have m1 := expSum_mono (by linarith : μ ≤ 2 * μ) (Ka a) (portSiteOf p)
    have m2 := expSum_mono (by linarith : μ ≤ 2 * μ) (Ka a) (portSiteOf p')
    unfold farF
    split_ifs with hc
    · exact mul_nonneg (mul_nonneg hC hE) (mul_nonneg h1 h2)
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      by_cases hp : portSiteOf p ∈ Qs a
      · have hp' : portSiteOf p' ∉ Qs a := fun h => hc ⟨hp, h⟩
        have h3 := expSum_far hμ.le (hR a ha _ hp')
        calc _ ≤ expSum μ (Ka a) (portSiteOf p) * (Real.exp (-(μ * R)) * expSum μ (Ka a) (portSiteOf p')) :=
              mul_le_mul m1 h3 (expSum_nonneg _ _ _) h1
          _ = _ := by ring
      · have h3 := expSum_far hμ.le (hR a ha _ hp)
        calc _ ≤ (Real.exp (-(μ * R)) * expSum μ (Ka a) (portSiteOf p)) * expSum μ (Ka a) (portSiteOf p') :=
              mul_le_mul h3 m2 (expSum_nonneg _ _ _) (mul_nonneg hE h1)
          _ = _ := by ring
  have hsumP : ∀ a < N, ∑ p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, expSum μ (Ka a) (portSiteOf p') ≤
      2 * (Nk * Zsum μ) := by
    intro a ha
    have h1 := sum_ports_le (V := (Finset.univ : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀})))
      (Z := Finset.univ) (fun _ _ => Finset.mem_univ _) (f := expSum μ (Ka a)) (expSum_nonneg μ (Ka a))
    have h2 := sum_expSum_le hμ (Ka a) Finset.univ
    have h3 := mul_le_mul_of_nonneg_right (hcard a ha) hZ
    linarith
  have hrow : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
      ∑ p', ∑ a ∈ Finset.range N, farF C (2 * μ) Ka Qs a p p' ≤ farδ C μ R Nk M_ov := by
    intro p
    rw [Finset.sum_comm]
    calc _ ≤ ∑ a ∈ Finset.range N, C * Real.exp (-(μ * R)) * (expSum μ (Ka a) (portSiteOf p) *
            (2 * (Nk * Zsum μ))) := Finset.sum_le_sum fun a ha => by
          have ha' := Finset.mem_range.1 ha
          refine (Finset.sum_le_sum fun p' _ => hpt a ha' p p').trans ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsumP a ha')
            (expSum_nonneg _ _ _)) (mul_nonneg hC hE)
      _ = C * Real.exp (-(μ * R)) * ((∑ a ∈ Finset.range N, expSum μ (Ka a) (portSiteOf p)) *
            (2 * (Nk * Zsum μ))) := by rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ C * Real.exp (-(μ * R)) * ((M_ov * Zsum μ) * (2 * (Nk * Zsum μ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_tiles_expSum hμ hov _)
            (mul_nonneg zero_le_two (mul_nonneg hNk hZ))) (mul_nonneg hC hE)
      _ = _ := by unfold farδ; ring
  refine ⟨?_, hnn, hrow, fun p' => ?_⟩
  · unfold farδ; positivity
  · rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => hsym a p p']
    exact hrow p'

end

end Anderson3D.GapALegalForm
