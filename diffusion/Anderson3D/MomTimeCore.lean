import Anderson3D.MomTimeBall
import Anderson3D.MomTimeSRepOp
import Anderson3D.MomTimeTaylor
import Anderson3D.MomTimeAvg

/-!
# Time transfer for one Hermitian matrix

`core`: for `F = G F` with Fourier representations and supports in `(c, d)`, and a diagonal `X` with
`‖[X, H]‖ ≤ κ θ`, `‖[X, [X, H]]‖ ≤ κ θ²`, at a height `s ≤ 1/T`,

`T ‖[X, [X, e^{-iTH} F(H)]]‖₂² ≤ K (∫_c^d ‖[X, [X, (H - E - is)⁻¹]]‖₂² dE + θ⁴ N / s³)`,

with `K` depending only on the moments of the representations, `κ` and the bound `M` of the spectrum.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix MeasureTheory AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open scoped BigOperators ComplexOrder ENNReal

noncomputable section

/-- Moments of a representation. -/
def m0 (g : ℝ → ℂ) : ℝ := ∫ τ, ‖g τ‖
def m1 (g : ℝ → ℂ) : ℝ := ∫ τ, |τ| * ‖g τ‖
def m2 (g : ℝ → ℂ) : ℝ := ∫ τ, τ ^ 2 * ‖g τ‖
def m3 (g : ℝ → ℂ) : ℝ := ∫ τ, |τ| ^ 3 * ‖g τ‖

/-- The constant of `taylor_bound` for a function with representation `g`. -/
def KF (g : ℝ → ℂ) (κ M : ℝ) : ℝ :=
  Kt (m0 g) (m0 g) (κ * m1 g) (κ ^ 2 * m2 g + κ * m1 g) (m1 g) (κ * m2 g) (κ ^ 2 * m3 g + κ * m2 g) κ M

/-- The constant of `core`. -/
def Kc (gF gG : ℝ → ℂ) (κ M : ℝ) : ℝ :=
  16 * Real.exp 2 / Real.pi * (m0 gF ^ 2 * KF gG κ M + m0 gG ^ 2 * KF gF κ M)

lemma Kt_nonneg (aI a0 a1 a2 b0 b1 b2 κ M : ℝ) : 0 ≤ Kt aI a0 a1 a2 b0 b1 b2 κ M := by
  unfold Kt KQt; positivity

lemma KF_nonneg (g : ℝ → ℂ) (κ M : ℝ) : 0 ≤ KF g κ M := Kt_nonneg _ _ _ _ _ _ _ _ _

lemma Kc_nonneg (gF gG : ℝ → ℂ) (κ M : ℝ) : 0 ≤ Kc gF gG κ M := by
  unfold Kc
  have := KF_nonneg gF κ M
  have := KF_nonneg gG κ M
  have := Real.pi_pos
  positivity

variable {F g : ℝ → ℂ}

lemma norm_le_m0 (hF : SRep F g) (x : ℝ) : ‖F x‖ ≤ m0 g := by
  rw [hF.2.2 x, m0]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext τ
  rw [norm_mul, norm_exp_I_mul, mul_one]

lemma int_one' (hF : SRep F g) : Integrable fun τ : ℝ => |τ| * ‖g τ‖ := by
  have := mom_int hF (k := 1) (by norm_num); simpa only [pow_one] using this

lemma int_two' (hF : SRep F g) : Integrable fun τ : ℝ => τ ^ 2 * ‖g τ‖ := by
  have := mom_int hF (k := 2) (by norm_num); simpa only [sq_abs] using this

lemma int_three' (hF : SRep F g) : Integrable fun τ : ℝ => |τ| ^ 3 * ‖g τ‖ := mom_int hF (by norm_num)

lemma int_two (hF : SRep F g) (c₁ c₂ : ℝ) :
    ∫ τ, (τ ^ 2 * c₁ ^ 2 + |τ| * c₂) * ‖g τ‖ = c₁ ^ 2 * m2 g + c₂ * m1 g := by
  have e : (fun τ : ℝ => (τ ^ 2 * c₁ ^ 2 + |τ| * c₂) * ‖g τ‖) =
      fun τ => c₁ ^ 2 * (τ ^ 2 * ‖g τ‖) + c₂ * (|τ| * ‖g τ‖) := by
    funext τ; ring
  rw [e, integral_add ((int_two' hF).const_mul _) ((int_one' hF).const_mul _), integral_const_mul,
    integral_const_mul, m2, m1]

lemma int_three (hF : SRep F g) (c₁ c₂ : ℝ) :
    ∫ τ, (|τ| ^ 3 * c₁ ^ 2 + τ ^ 2 * c₂) * ‖g τ‖ = c₁ ^ 2 * m3 g + c₂ * m2 g := by
  have e : (fun τ : ℝ => (|τ| ^ 3 * c₁ ^ 2 + τ ^ 2 * c₂) * ‖g τ‖) =
      fun τ => c₁ ^ 2 * (|τ| ^ 3 * ‖g τ‖) + c₂ * (τ ^ 2 * ‖g τ‖) := by
    funext τ; ring
  rw [e, integral_add ((int_three' hF).const_mul _) ((int_two' hF).const_mul _), integral_const_mul,
    integral_const_mul, m3, m2]

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- `taylor_bound` for a function with a Fourier representation. -/
theorem fres_bound (hH : H.IsHermitian) (X : n → ℝ) {θ κ M s c d : ℝ} (hF : SRep F g)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (heig : ∀ k, |hH.eigenvalues k| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) (hFs : ∀ x, x ∉ Set.Ioo c d → F x = 0)
    (h1 : OpNormLe (cm X H) (κ * θ)) (h2 : OpNormLe (cm X (cm X H)) (κ * θ ^ 2)) :
    ∫⁻ E, ENNReal.ofReal (hs2 X (fres hH F s E)) ≤
      ENNReal.ofReal (KF g κ M) * (∫⁻ E in Set.Icc c d, ENNReal.ofReal (hs2 X (res hH s E)))
      + ENNReal.ofReal (KF g κ M * θ ^ 4 * (Fintype.card n : ℝ) / s ^ 3) := by
  have hb1 := ball1 hH X h1
  have hb2 := ball2 hH X h1 h2
  unfold KF
  refine taylor_bound hH X (q := qf g) (aI := m0 g) (a0 := m0 g) (a1 := κ * m1 g) (a2 := κ ^ 2 * m2 g + κ * m1 g)
    (b0 := m1 g) (b1 := κ * m2 g) (b2 := κ ^ 2 * m3 g + κ * m2 g)
    hθ hθ1 hs hs1 hM heig hc hd hFs (norm_le_m0 hF) h1 h2 (op0_fn hH hF) ?_ ?_ (qf_mul hF)
    (fun E => opq0 hH hF E) ?_ ?_
  · exact opNormLe_mono (op1_fn hH X hb1 hF) (le_of_eq (by rw [m1]; ring))
  · refine opNormLe_mono (op2_fn hH X hb2 hF) (le_of_eq ?_)
    rw [int_two hF]; ring
  · intro E; exact opNormLe_mono (opq1 hH X hb1 hF E) (le_of_eq (by rw [m2]; ring))
  · intro E
    refine opNormLe_mono (opq2 hH X hb2 hF E) (le_of_eq ?_)
    rw [int_three hF]; ring

/-- **Time transfer at order two for one Hermitian matrix.** -/
theorem core (hH : H.IsHermitian) (X : n → ℝ) {θ κ M s c d T : ℝ} {G gF gG : ℝ → ℂ}
    (hF : SRep F gF) (hG : SRep G gG)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hT : 0 < T) (hsT : s * T ≤ 1)
    (hM : 0 ≤ M) (heig : ∀ k, |hH.eigenvalues k| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (hFs : ∀ x, x ∉ Set.Ioo c d → F x = 0) (hGs : ∀ x, x ∉ Set.Ioo c d → G x = 0)
    (hGF : ∀ x, G x * F x = F x)
    (h1 : OpNormLe (cm X H) (κ * θ)) (h2 : OpNormLe (cm X (cm X H)) (κ * θ ^ 2)) :
    ENNReal.ofReal (T * hs2 X (fev hH F T)) ≤
      ENNReal.ofReal (Kc gF gG κ M) * ((∫⁻ E in Set.Icc c d, ENNReal.ofReal (hs2 X (res hH s E)))
        + ENNReal.ofReal (θ ^ 4 * (Fintype.card n : ℝ) / s ^ 3)) := by
  set W := ∫⁻ E in Set.Icc c d, ENNReal.ofReal (hs2 X (res hH s E)) with hW
  set Y := θ ^ 4 * (Fintype.card n : ℝ) / s ^ 3 with hY
  have hA := avg_bound hH X hT hs hsT F G hGF (norm_le_m0 hF) (norm_le_m0 hG)
  have hBF := fres_bound hH X hF hθ hθ1 hs hs1 hM heig hc hd hFs h1 h2
  have hBG := fres_bound hH X hG hθ hθ1 hs hs1 hM heig hc hd hGs h1 h2
  have eF : ENNReal.ofReal (KF gF κ M * θ ^ 4 * (Fintype.card n : ℝ) / s ^ 3) =
      ENNReal.ofReal (KF gF κ M) * ENNReal.ofReal Y := by
    rw [← ENNReal.ofReal_mul (KF_nonneg _ _ _), hY]; congr 1; ring
  have eG : ENNReal.ofReal (KF gG κ M * θ ^ 4 * (Fintype.card n : ℝ) / s ^ 3) =
      ENNReal.ofReal (KF gG κ M) * ENNReal.ofReal Y := by
    rw [← ENNReal.ofReal_mul (KF_nonneg _ _ _), hY]; congr 1; ring
  rw [eF] at hBF
  rw [eG] at hBG
  have eK : ENNReal.ofReal (Kc gF gG κ M) = ENNReal.ofReal (16 * Real.exp 2 / Real.pi) *
      (ENNReal.ofReal (m0 gF ^ 2) * ENNReal.ofReal (KF gG κ M) + ENNReal.ofReal (m0 gG ^ 2) * ENNReal.ofReal (KF gF κ M)) := by
    have := KF_nonneg gF κ M
    have := KF_nonneg gG κ M
    have := Real.pi_pos
    rw [Kc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine hA.trans ?_
  calc ENNReal.ofReal (16 * Real.exp 2 / Real.pi) *
        (ENNReal.ofReal (m0 gF ^ 2) * (∫⁻ E, ENNReal.ofReal (hs2 X (fres hH G s E)))
          + ENNReal.ofReal (m0 gG ^ 2) * (∫⁻ E, ENNReal.ofReal (hs2 X (fres hH F s E))))
      ≤ ENNReal.ofReal (16 * Real.exp 2 / Real.pi) *
        (ENNReal.ofReal (m0 gF ^ 2) * (ENNReal.ofReal (KF gG κ M) * W + ENNReal.ofReal (KF gG κ M) * ENNReal.ofReal Y)
          + ENNReal.ofReal (m0 gG ^ 2) * (ENNReal.ofReal (KF gF κ M) * W + ENNReal.ofReal (KF gF κ M) * ENNReal.ofReal Y)) := by
        gcongr
    _ = ENNReal.ofReal (Kc gF gG κ M) * (W + ENNReal.ofReal Y) := by
        rw [eK]; ring

end

end Anderson3D.MomTime
