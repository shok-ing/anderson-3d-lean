import Anderson3D.DiffuCtx
import Anderson3D.DiffuTime
import Anderson3D.DensOffDiag

/-!
# Diffusion, analytic part: resolvent columns on the torus and on the lattice

For a finitely supported source `w`, the column `f = R_L(ζ) w` of the torus resolvent and `F = R(ζ) w` of the lattice
resolvent have nearly the same squared moduli, tested against a phase, uniformly in the signs and in `Re ζ`.

`vol_cmp`: with `t = Im ζ`, a cutoff `N` and `|θ(proj x) - Θ x| ≤ κ` for `|x|_∞ ≤ N`,
`|∑ θ |f|² - ∑ Θ |F|²| ≤ volErr`. The far part of `f` needs no decay estimate on the torus: total mass and near mass
are compared with the lattice, where the Combes-Thomas bound holds.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.TraceBridge
open scoped InnerProductSpace ENNReal ComplexConjugate Matrix BigOperators

noncomputable section

/-! ### Abstract comparison -/

/-- Two vectors that agree near the origin and have the same total mass. -/
theorem mass_cmp {Y : Type*} [Fintype Y] (j : Site3D → Y) (B : Finset Site3D) (hj : Set.InjOn j B)
    (f : Y → ℂ) (F : Hilb3D) {d M m τ κ : ℝ} (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (h1 : ∀ x ∈ B, ‖f (j x) - F x‖ ≤ d) (h2 : ∀ y, ‖f y‖ ≤ M) (h3 : ∀ x, ‖F x‖ ≤ M)
    (h4 : |∑ y, ‖f y‖ ^ 2 - ‖F‖ ^ 2| ≤ m) (h5 : ‖F‖ ^ 2 - ∑ x ∈ B, ‖F x‖ ^ 2 ≤ τ)
    (θ : Y → ℂ) (Θ : Site3D → ℂ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hΘ : ∀ x, ‖Θ x‖ ≤ 1)
    (h6 : ∀ x ∈ B, ‖θ (j x) - Θ x‖ ≤ κ) :
    ‖∑ y, θ y * ((‖f y‖ ^ 2 : ℝ) : ℂ) - ∑' x, Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ)‖ ≤
      2 * τ + m + 2 * (B.card * (d * (2 * M))) + κ * ‖F‖ ^ 2 := by
  classical
  have hsum := summable_norm_sq F
  have hmass := norm_sq_eq_tsum F
  -- near difference
  have hn : ∀ x ∈ B, |‖f (j x)‖ ^ 2 - ‖F x‖ ^ 2| ≤ d * (2 * M) := fun x hx => by
    rw [sq_sub_sq, abs_mul, mul_comm]
    refine mul_le_mul ((abs_norm_sub_norm_le _ _).trans (h1 x hx)) ?_ (abs_nonneg _) hd
    rw [abs_of_nonneg (by positivity)]
    linarith [h2 (j x), h3 x]
  have hnear : |∑ x ∈ B, ‖f (j x)‖ ^ 2 - ∑ x ∈ B, ‖F x‖ ^ 2| ≤ B.card * (d * (2 * M)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hn).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  -- far part on `Y`
  have himg : ∀ g : Y → ℂ, ∑ y ∈ B.image j, g y = ∑ x ∈ B, g (j x) := fun g => Finset.sum_image hj
  have himgR : ∑ y ∈ B.image j, ‖f y‖ ^ 2 = ∑ x ∈ B, ‖f (j x)‖ ^ 2 := Finset.sum_image hj
  have hfar : ∑ y ∈ (B.image j)ᶜ, ‖f y‖ ^ 2 ≤ τ + m + B.card * (d * (2 * M)) := by
    have h := Finset.sum_add_sum_compl (B.image j) fun y => ‖f y‖ ^ 2
    rw [himgR] at h
    have a1 := (abs_le.1 h4).2
    have a2 := (abs_le.1 hnear).1
    linarith
  -- tail of the lattice sum
  have hΘs : Summable fun x => Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
    refine Summable.of_norm_bounded hsum fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (hΘ x)
  have htail : ‖∑' x, Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ) - ∑ x ∈ B, Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ)‖ ≤ τ := by
    have e : ∑' x, Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ) - ∑ x ∈ B, Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ) =
        ∑' x : {x // x ∉ B}, Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hΘs.sum_add_tsum_compl (s := B), add_sub_cancel_left]; rfl
    have hs2 : Summable fun x : {x // x ∉ B} => ‖F (x : Site3D)‖ ^ 2 := hsum.subtype _
    have e2 : ∑' x : {x // x ∉ B}, ‖F (x : Site3D)‖ ^ 2 = ‖F‖ ^ 2 - ∑ x ∈ B, ‖F x‖ ^ 2 := by
      rw [hmass, ← hsum.sum_add_tsum_compl (s := B), add_sub_cancel_left]; rfl
    rw [e]
    refine (tsum_of_norm_bounded hs2.hasSum fun x => ?_).trans (e2.le.trans h5)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (hΘ x)
  -- near part with phases
  have hph : ‖∑ x ∈ B, θ (j x) * ((‖f (j x)‖ ^ 2 : ℝ) : ℂ) - ∑ x ∈ B, Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ)‖ ≤
      B.card * (d * (2 * M)) + κ * ‖F‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have e : ∀ x ∈ B, ‖θ (j x) * ((‖f (j x)‖ ^ 2 : ℝ) : ℂ) - Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ)‖ ≤
        d * (2 * M) + κ * ‖F x‖ ^ 2 := fun x hx => by
      have e1 : θ (j x) * ((‖f (j x)‖ ^ 2 : ℝ) : ℂ) - Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ) =
          θ (j x) * ((‖f (j x)‖ ^ 2 - ‖F x‖ ^ 2 : ℝ) : ℂ) + (θ (j x) - Θ x) * ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hθ _)).trans (hn x hx)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (h6 x hx) (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum e).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have : ∑ x ∈ B, ‖F x‖ ^ 2 ≤ ‖F‖ ^ 2 := by
      rw [hmass]; exact hsum.sum_le_tsum _ fun _ _ => by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this hκ)
  have hfar2 : ‖∑ y ∈ (B.image j)ᶜ, θ y * ((‖f y‖ ^ 2 : ℝ) : ℂ)‖ ≤ τ + m + B.card * (d * (2 * M)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans hfar)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (hθ y)
  have h := Finset.sum_add_sum_compl (B.image j) fun y => θ y * ((‖f y‖ ^ 2 : ℝ) : ℂ)
  rw [himg] at h
  rw [← h]
  have e : ∀ a b c d' : ℂ, a + b - c = (a - d') + b - (c - d') := fun a b c d' => by ring
  rw [e _ _ _ (∑ x ∈ B, Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ))]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (∑ x ∈ B, θ (j x) * ((‖f (j x)‖ ^ 2 : ℝ) : ℂ) - ∑ x ∈ B, Θ x * ((‖F x‖ ^ 2 : ℝ) : ℂ))
    (∑ y ∈ (B.image j)ᶜ, θ y * ((‖f y‖ ^ 2 : ℝ) : ℂ))
  linarith

/-! ### Sources and columns -/

/-- The vector with coefficients `w`. -/
def srcV (w : Site3D →₀ ℂ) : Hilb3D := w.sum fun u c => c • siteBasis u

lemma mem_finSupp_iff {v : Hilb3D} : v ∈ FinSupp ↔ ∃ w : Site3D →₀ ℂ, srcV w = v := Finsupp.mem_span_range_iff_exists_finsupp

/-- The same coefficients on the torus, moved to `x`. -/
def srcT (L : ℕ) (w : Site3D →₀ ℂ) (x : Torus3D L) : Torus3D L → ℂ := w.sum fun u c => Pi.single (x + projTorus L u) c

/-- `ℓ¹` norm of the coefficients. -/
def w1 (w : Site3D →₀ ℂ) : ℝ := w.sum fun _ c => ‖c‖

lemma w1_nonneg (w : Site3D →₀ ℂ) : 0 ≤ w1 w := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Range of the support. -/
def wr (w : Site3D →₀ ℂ) : ℕ := w.support.sup fun u => linfDist3D u 0

lemma le_wr {w : Site3D →₀ ℂ} {u : Site3D} (hu : u ∈ w.support) : linfDist3D u 0 ≤ wr w :=
  Finset.le_sup (f := fun u => linfDist3D u 0) hu

variable {σ : ℝ}

/-- Entries of the lattice resolvent are symmetric up to conjugation of the parameter. -/
lemma norm_star_res (ω : Config3D) {z : ℂ} (hz : 0 < z.im) (u x : Site3D) :
    ‖(star (resolvent3D σ ω z)) (siteBasis u) x‖ = ‖resolvent3D σ ω z (siteBasis u) x‖ := by
  set R := resolvent3D σ ω z
  set A := ham3D σ ω - z • (1 : Op3D)
  -- the conjugate of `R* e_u` solves the equation of `R e_u`
  set φ : Hilb3D := star ((star R) (siteBasis u)) with hφ
  have hφx : ∀ y, φ y = conj ((star R) (siteBasis u) y) := fun y => rfl
  have h1 : (star A) ((star R) (siteBasis u)) = siteBasis u := by
    have h := congrArg star (resolvent3D_mul_ham3D_sub_smul σ ω hz)
    rw [star_mul, star_one] at h
    exact congrArg (fun B : Op3D => B (siteBasis u)) h
  have hsA : ∀ ψ : Hilb3D, ∀ y, (star A) ψ y = ham3D σ ω ψ y - conj z * ψ y := fun ψ y => by
    have e : star A = ham3D σ ω - (conj z) • (1 : Op3D) := by
      change star (ham3D σ ω - z • (1 : Op3D)) = _
      rw [star_sub (ham3D σ ω) (z • (1 : Op3D)), star_smul, star_one, (isSelfAdjoint_ham3D σ ω).star_eq]; rfl
    rw [e]; rfl
  have h2 : A φ = siteBasis u := by
    ext y
    change ham3D σ ω φ y - z * φ y = _
    have h3 := congrArg conj (congrArg (fun ψ : Hilb3D => ψ y) h1)
    dsimp only at h3
    rw [hsA, ham3D_apply] at h3
    rw [ham3D_apply, hφx, siteBasis_apply]
    simp only [hφx]
    rw [siteBasis_apply] at h3
    simp only [map_sub, map_add, map_neg, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_conj] at h3
    rw [h3]; split_ifs <;> simp
  have h4 : φ = R (siteBasis u) := by
    have h := congrArg (fun B : Op3D => B φ) (resolvent3D_mul_ham3D_sub_smul σ ω hz)
    change R (A φ) = φ at h
    rw [h2] at h; exact h.symm
  rw [← h4, hφx, RCLike.norm_conj]

/-- Combes-Thomas tail of one column. -/
lemma col_tail (ω : Config3D) (u : Site3D) (N : ℕ) (E : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (B : Finset Site3D)
    (hB : ∀ y, y ∉ B → N ≤ linfDist3D y u) :
    √(∑' y : {y // y ∉ B}, ‖resolvent3D σ ω (E + t * Complex.I) (siteBasis u) y‖ ^ 2) ≤ 2 * t⁻¹ * Real.exp (-(t / 24) * N) := by
  have h := combes_thomas_tail σ ω u N E ht0 ht1
  dsimp only at h
  have hz : 0 < ((E : ℂ) + Complex.I * (t : ℂ)).im := by simpa using ht0
  have key : ∀ P : Hilb3D, (∀ y, y ∉ B → ‖resolvent3D σ ω (E + t * Complex.I) (siteBasis u) y‖ = ‖P y‖) →
      √(∑' y : {y // y ∉ B}, ‖resolvent3D σ ω (E + t * Complex.I) (siteBasis u) y‖ ^ 2) ≤ ‖P‖ := fun P hP => by
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    rw [norm_sq_eq_tsum, tsum_congr fun y : {y // y ∉ B} => by rw [hP y y.2]]
    exact Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => by positivity) (fun _ => le_rfl)
      ((summable_norm_sq P).subtype _) (summable_norm_sq P)
  refine (key _ fun y hy => ?_).trans h
  change _ = ‖(if N ≤ linfDist3D y u then (1 : ℂ) else 0) * _‖
  rw [ite_eq_left (hB y hy), one_mul, norm_star_res ω hz, mul_comm Complex.I]

end

end Anderson3D.Diffu
