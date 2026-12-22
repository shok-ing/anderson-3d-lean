import Anderson3D.GapALegalFormEnd

/-!
# Part A, O2: fixed room in the shifted cap at the sweep endpoint

`capGain w ρ = w (1 - ρ) (2 ρ - 1) / (2 (1 + w - 2 w ρ))` is positive and depends on `w` and `ρ`
only. If the entering cap is `ρ` and the accumulated records are small against `capGain w ρ`, then
the cap after the sweep is `ρ - capGain w ρ`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.SweepReset
open AndersonTools
open scoped Matrix

noncomputable section

/-- Half of the Möbius gain at the entering cap `ρ`. -/
def capGain (w ρ : ℝ) : ℝ := w * (1 - ρ) * (2 * ρ - 1) / (2 * (1 + w - 2 * w * ρ))

lemma capGain_pos {w ρ : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1) :
    0 < capGain w ρ := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 2 * ρ - 1 := by linarith
  have h3 : 0 < 1 + w - 2 * w * ρ := by nlinarith
  unfold capGain; positivity

lemma capGain_le {w ρ : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hρ1 : ρ < 1) :
    capGain w ρ ≤ (1 - ρ) / 2 := by
  have h1 : 0 < 1 - ρ := by linarith
  have h3 : 0 < 1 + w - 2 * w * ρ := by nlinarith
  unfold capGain
  rw [div_le_div_iff₀ (by linarith) two_pos]
  have h4 : w * (2 * ρ - 1) ≤ 1 + w - 2 * w * ρ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 h1.le]

/-- The endpoint cap as a function of the entering cap has slope at most `2`, so a perturbation `x`
of the entering cap and an error `y` leave `capGain w ρ` of room. -/
lemma cap_room {w ρ x y : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hρ : 1 / 2 < ρ) (hx : 0 ≤ x)
    (hx1 : ρ + x < 1) (hsmall : 2 * x + y ≤ capGain w ρ) :
    (ρ + x) - w * (1 - (ρ + x)) * (2 * (ρ + x) - 1) / (1 + w - 2 * w * (ρ + x)) + y ≤
      ρ - capGain w ρ := by
  have hd1 : 0 < 1 + w - 2 * w * (ρ + x) := by nlinarith
  have hd2 : 0 < 1 + w - 2 * w * ρ := by nlinarith
  have hg : 2 * capGain w ρ = w * (1 - ρ) * (2 * ρ - 1) / (1 + w - 2 * w * ρ) := by
    unfold capGain; field_simp
  have h1 : (ρ + x) - w * (1 - (ρ + x)) * (2 * (ρ + x) - 1) / (1 + w - 2 * w * (ρ + x)) =
      (w + (1 - 2 * w) * (ρ + x)) / (1 + w - 2 * w * (ρ + x)) := by
    rw [eq_div_iff hd1.ne', sub_mul, div_mul_cancel₀ _ hd1.ne']; ring
  have h2 : ρ - 2 * capGain w ρ = (w + (1 - 2 * w) * ρ) / (1 + w - 2 * w * ρ) := by
    rw [hg, eq_div_iff hd2.ne', sub_mul, div_mul_cancel₀ _ hd2.ne']; ring
  have h3 : (w + (1 - 2 * w) * (ρ + x)) / (1 + w - 2 * w * (ρ + x)) ≤
      (w + (1 - 2 * w) * ρ) / (1 + w - 2 * w * ρ) + 2 * x := by
    have e1 : 1 - w ≤ 1 + w - 2 * w * (ρ + x) := by nlinarith
    have e2 : 1 - w ≤ 1 + w - 2 * w * ρ := by nlinarith
    have e0 : 0 < 1 - w := by linarith
    have e3 : (1 - w) * (1 - w) ≤ (1 + w - 2 * w * (ρ + x)) * (1 + w - 2 * w * ρ) :=
      mul_le_mul e1 e2 e0.le hd1.le
    have e4 : 1 - w ≤ 2 * ((1 + w - 2 * w * (ρ + x)) * (1 + w - 2 * w * ρ)) := by nlinarith
    have e5 : (w + (1 - 2 * w) * (ρ + x)) / (1 + w - 2 * w * (ρ + x)) -
        (w + (1 - 2 * w) * ρ) / (1 + w - 2 * w * ρ) =
        (1 - w) * x / ((1 + w - 2 * w * (ρ + x)) * (1 + w - 2 * w * ρ)) := by
      rw [div_sub_div _ _ hd1.ne' hd2.ne']; congr 1; ring
    have e6 : (1 - w) * x / ((1 + w - 2 * w * (ρ + x)) * (1 + w - 2 * w * ρ)) ≤ 2 * x := by
      rw [div_le_iff₀ (mul_pos hd1 hd2)]
      nlinarith [mul_le_mul_of_nonneg_right e4 hx]
    linarith
  rw [h1]; linarith

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- **Cap after a sweep with fixed room.** Hypotheses as in `sweep_mobius_decomposition`; the only
smallness condition is `hsmall`: conversion factors `1 + O(δD)` and tile records are small against
`capGain w ρ`, a positive number that depends on `w` and `ρ` only. -/
theorem sweep_end_cap {φ : B → X} (hφ : Function.Injective φ) {w q ρ δD ε_J Bc : ℝ}
    (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hwq : w + q = 1) (Q : PhaseSeq (X ⊕ X)) (hL : Q.Laws)
    {K_in : Matrix X X ℂ} (hsym : K_inᵀ = K_in) (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1) (hB : Ball K_in ρ)
    (h0 : Q.K 0 = Replay.dupMat w q K_in) (hSn : Q.S Q.n = resImg φ)
    (hKn : SuppOn (resImg φ) (Q.K Q.n))
    (hpiv : ∀ k < Q.n, IsUnit (1 - pivotBlock (Q.S k \ Q.S (k + 1)) (Q.K k)).det)
    (hports : ∀ i, Q.cumFrom 0 Q.n (.inl i) = Q.cumFrom 0 Q.n (.inr i)) (hδD : 0 ≤ δD)
    (hD : ∀ i, ‖Q.cumFrom 0 Q.n (.inr i) - 1‖ ≤ δD)
    {N : ℕ} {bd : ℕ → ℕ} {Qa : ℕ → Finset (X ⊕ X)} {F : ℕ → (X ⊕ X) → (X ⊕ X) → ℝ} {δ : ℝ} {M_ov : ℕ}
    (hrec : Q.TileRecords N bd Qa ε_J F δ) (hεJ : 0 ≤ ε_J) (hBc : 0 ≤ Bc)
    (hc : ∀ k ≤ Q.n, ∀ i, ‖Q.cumFrom k (Q.n - k) i‖ ≤ Bc)
    (hov : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hsmall : δD * (2 + δD) * (2 * ρ + 1) +
      2 * (Bc ^ 2 * (M_ov * ε_J + δ)) / (1 - ρ) ^ 2 ≤ capGain w ρ) :
    Ball ((Q.K Q.n).submatrix (fun b => Sum.inr (φ b)) (fun b => Sum.inr (φ b)))
      (ρ - capGain w ρ) := by
  set ε := Bc ^ 2 * (M_ov * ε_J + δ) with hε
  have hε0 : 0 ≤ ε := (Q.errFrom_norm_le hrec hεJ hBc hc hov).1
  set x := δD * (2 + δD) * (2 * ρ + 1) / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : 0 < 1 - ρ := by linarith
  have hle := capGain_le hw hw2 hρ1
  have h2 : 2 * ε ≤ 2 * ε / (1 - ρ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hs : 2 * x + 2 * ε / (1 - ρ) ^ 2 ≤ capGain w ρ := by
    have : 2 * x = δD * (2 + δD) * (2 * ρ + 1) := by rw [hx]; ring
    rw [this]; exact hsmall
  have hρ₁ : ρ + x + ε / 2 ≤ (1 + ρ) / 2 := by linarith
  obtain ⟨T, E, hT, hE, hdec⟩ := sweep_mobius_decomposition hφ hw hw2 hwq Q hL hsym hρ hB h0 hSn hKn
    hpiv hports hδD hD hrec hεJ hBc hc hov hρ₁ (by linarith)
  have hx1 : ρ + x < 1 := by linarith
  obtain ⟨Pm, hPm, -, hfin⟩ := full_sweep_shifted_mobius_contraction T E hw hw2 hwq
    (by linarith : 1 / 2 < ρ + x) hx1 hT hE
  rw [hdec Pm hPm]
  have hnum : (1 - (1 + ρ) / 2)⁻¹ ^ 2 * ε / 2 = 2 * ε / (1 - ρ) ^ 2 := by
    have : 1 - (1 + ρ) / 2 = (1 - ρ) / 2 := by ring
    rw [this]; field_simp
  have hroom := cap_room hw hw2 hρ hx0 hx1 hs
  rw [← hnum] at hroom
  exact ⟨hfin.1.trans hroom, fun v => (hfin.2 v).trans
    (mul_le_mul_of_nonneg_right hroom (Traces.vecNorm_nonneg v))⟩

end

end Anderson3D.GapALegalForm
