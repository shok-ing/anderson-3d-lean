import Anderson3D.DiffuEdge

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: homogenization of a frozen finite-range form

For environments with an ergodic limit law, `frozen_lower` shows that the explicit field
`ψ c₀ (1 + i √t φ(X))`, `c₀ = E[p b] / (E[p²] + k^T H k)`, minimizes the functional
`t⁻¹ · ½ avg ∑_u c_u(X) |v(· + u) - v|² + avg |ψ b(X) - p(X) v|²` up to `o(1)`, among bounded fields with gradient
of size `√t`. No minimizer and no regularity theory is used, only convexity and weak limits.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

variable {Env : Type*} [TopologicalSpace Env] [CompactSpace Env] [T2Space Env] [SecondCountableTopology Env]
  [MeasurableSpace Env] [BorelSpace Env] [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env]
  {μ : Measure Env} [IsFiniteMeasure μ]
  {𝒰 : Ultrafilter ℕ} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {X : ∀ n, Torus3D (L n) → Env} {t : ℕ → ℝ}

/-- Scaled increment. -/
def inc (t : ℕ → ℝ) (u : Site3D) (y : ∀ n, Torus3D (L n) → ℂ) (n : ℕ) (x : Torus3D (L n)) : ℂ :=
  (((√(t n))⁻¹ : ℝ) : ℂ) * (y n (x + projTorus (L n) u) - y n x)

lemma projTorus_add' (L : ℕ) (u v : Site3D) : projTorus L (u + v) = projTorus L u + projTorus L v := by
  funext i; simp [projTorus]

lemma projTorus_zero' (L : ℕ) : projTorus L 0 = 0 := by funext i; simp [projTorus]

section

variable (hX : EnvSeq μ 𝒰 L X)
include hX

/-- The weak limits of all increments are given by the weak limits of the three unit increments through one bounded
operator, which also maps gradients to increments. -/
lemma wlim_inc {y : ∀ n, Torus3D (L n) → ℂ} {ξ : PiLp 2 (fun _ : Fin 3 => Lp ℂ 2 μ)}
    (h : ∀ j, WLim μ 𝒰 X (inc t (bv j) y) (ξ j)) (u : Site3D) :
    ∃ P : PiLp 2 (fun _ : Fin 3 => Lp ℂ 2 μ) →L[ℂ] Lp ℂ 2 μ,
      (∀ f, P (grd (fun j => (Kp hX.law (bv j)).toContinuousLinearMap) f) = Kp hX.law u f - f) ∧
      WLim μ 𝒰 X (inc t u y) (P ξ) := by
  refine site_induction (P := fun u => ∃ P : PiLp 2 (fun _ : Fin 3 => Lp ℂ 2 μ) →L[ℂ] Lp ℂ 2 μ,
      (∀ f, P (grd (fun j => (Kp hX.law (bv j)).toContinuousLinearMap) f) = Kp hX.law u f - f) ∧
      WLim μ 𝒰 X (inc t u y) (P ξ)) ?_ ?_ ?_ ?_ u
  · refine ⟨0, fun f => by rw [Kp_zero]; simp, ?_⟩
    have : inc t 0 y = fun n x => (0 : ℂ) := by
      funext n x; rw [inc, projTorus_zero', add_zero, sub_self, mul_zero]
    rw [this]
    exact wlim_zero hX (by simp only [norm_zero, zero_pow two_ne_zero, avg_const]; exact tendsto_const_nhds)
  · exact fun j => ⟨PiLp.proj 2 _ j, fun f => rfl, h j⟩
  · rintro u v ⟨P, hP1, hP2⟩ ⟨Q, hQ1, hQ2⟩
    refine ⟨(Kp hX.law v).toContinuousLinearMap ∘L P + Q, fun f => ?_, ?_⟩
    · simp only [add_apply, ContinuousLinearMap.comp_apply, hP1, hQ1]
      change Kp hX.law v (Kp hX.law u f - f) + _ = _
      rw [map_sub, ← Kp_add]; abel
    · have h1 := (hP2.shift hX v).add hQ2
      have e : inc t (u + v) y = fun n x => inc t u y n (x + projTorus (L n) v) + inc t v y n x := by
        funext n x
        rw [inc, inc, inc, projTorus_add', show x + (projTorus (L n) u + projTorus (L n) v) =
          x + projTorus (L n) v + projTorus (L n) u by abel]; ring
      rw [e]; exact h1
  · rintro u ⟨P, hP1, hP2⟩
    refine ⟨-((Kp hX.law (-u)).toContinuousLinearMap ∘L P), fun f => ?_, ?_⟩
    · simp only [neg_apply, ContinuousLinearMap.comp_apply, hP1]
      change -Kp hX.law (-u) (Kp hX.law u f - f) = _
      rw [map_sub, Kp_neg]; abel
    · have h1 := (hP2.shift hX (-u)).smul (tendsto_const_nhds (x := (-1 : ℂ)))
      have e : inc t (-u) y = fun n x => (-1 : ℂ) * inc t u y n (x + projTorus (L n) (-u)) := by
        funext n x
        rw [inc, inc, show x + projTorus (L n) (-u) + projTorus (L n) u = x by
          rw [add_assoc, ← projTorus_add', neg_add_cancel, projTorus_zero', add_zero]]; ring
      rw [e]
      convert h1 using 1
      simp

/-- **Structure of weak limits**: a bounded field with gradient `O(√t)` has a constant weak limit, and its scaled
increments converge weakly to a limit of gradients. -/
theorem wlim_structure (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) (F : Finset Site3D) (c : Site3D → C(Env, ℝ))
    {y : ∀ n, Torus3D (L n) → ℂ} {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hy : ∀ᶠ n in 𝒰, avg (L n) (fun x => ‖y n x‖ ^ 2) ≤ R ^ 2)
    (hg : ∀ j, ∀ᶠ n in 𝒰, avg (L n) (fun x => ‖y n (x + projTorus (L n) (bv j)) - y n x‖ ^ 2) ≤ M ^ 2 * t n) :
    ∃ (l : ℂ) (Ξ : ESp μ F) (ξ : Site3D → Lp ℂ 2 μ), WLim μ 𝒰 X y (tL μ (ContinuousMap.const Env l)) ∧
      Ξ ∈ GF hX.law F c ∧ (∀ u : F, Ξ u = mulL μ (wt c u) (ξ u)) ∧ ∀ u, WLim μ 𝒰 X (inc t u y) (ξ u) := by
  have hst : ∀ n, 0 < √(t n) := fun n => Real.sqrt_pos.2 (ht n)
  -- weak limit of `y`
  obtain ⟨y', -, hy'⟩ := exists_wlim hX hR hy
  obtain ⟨l, rfl⟩ := wlim_const hX hy' fun j => by
    refine squeeze_zero' (Eventually.of_forall fun n => avg_nonneg fun x => sq_nonneg _) (hg j) ?_
    simpa using ht0.const_mul (M ^ 2)
  -- weak limits of the unit increments
  have hinc : ∀ j, ∀ᶠ n in 𝒰, avg (L n) (fun x => ‖inc t (bv j) y n x‖ ^ 2) ≤ M ^ 2 := fun j => by
    filter_upwards [hg j] with n hn
    simp only [inc]
    rw [avg_norm_sq_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hst n).le), inv_pow,
      Real.sq_sqrt (ht n).le, inv_mul_le_iff₀ (ht n)]
    linarith
  choose ξ₀ _ hξ₀ using fun j => exists_wlim hX hM (hinc j)
  set ξ : PiLp 2 (fun _ : Fin 3 => Lp ℂ 2 μ) := WithLp.toLp 2 ξ₀ with hξd
  have hξ : ∀ j, WLim μ 𝒰 X (inc t (bv j) y) (ξ j) := hξ₀
  -- the family is a limit of gradients
  have hmem := curl_free_mem (S := fun j : Fin 3 => (Kp hX.law (bv j)).toContinuousLinearMap)
    (S' := fun j : Fin 3 => (Kp hX.law (-(bv j))).toContinuousLinearMap) (fun j x y => Kp_adj hX.law _ x y)
    (fun j x => Kp_neg hX.law _ x) (fun j l x => Kp_comm hX.law _ _ x) (fun j l x => Kp_comm hX.law _ _ x) ξ
    (fun j l => by
      refine (((hξ j).shift hX (bv l)).sub (hξ j)).unique ?_
      have h1 := ((hξ l).shift hX (bv j)).sub (hξ l)
      have e : (fun n x => inc t (bv j) y n (x + projTorus (L n) (bv l)) - inc t (bv j) y n x) =
          fun n x => inc t (bv l) y n (x + projTorus (L n) (bv j)) - inc t (bv l) y n x := by
        funext n x
        simp only [inc]
        rw [show x + projTorus (L n) (bv l) + projTorus (L n) (bv j) = x + projTorus (L n) (bv j) + projTorus (L n) (bv l) by abel]
        ring
      rw [e]; exact h1)
    (fun z hz j => by
      obtain ⟨c₀, hc₀⟩ := const_of_inv hX.law hz
      have e : z = tL μ (ContinuousMap.const Env c₀) := by
        refine Lp.ext ?_
        filter_upwards [hc₀, coeFn_tL (μ := μ) (ContinuousMap.const Env c₀)] with x a b
        rw [a, b]; rfl
      have h1 := hξ j (ContinuousMap.const Env c₀)
      have h2 : ∀ n, (cavg (L n) fun x => conj (inc t (bv j) y n x) * (ContinuousMap.const Env c₀) (X n x)) = 0 := fun n => by
        have e2 : (fun x => conj (inc t (bv j) y n x) * (ContinuousMap.const Env c₀) (X n x)) =
            fun x => c₀ * conj (inc t (bv j) y n x) := funext fun x => mul_comm _ _
        rw [e2, cavg_smul, cavg_conj]
        have e3 : cavg (L n) (inc t (bv j) y n) = 0 := by
          change (cavg (L n) fun x => (((√(t n))⁻¹ : ℝ) : ℂ) * (y n (x + projTorus (L n) (bv j)) - y n x)) = 0
          rw [cavg_smul, cavg_sub, cavg_shift, sub_self, mul_zero]
        rw [e3, map_zero, mul_zero]
      have h3 := tendsto_nhds_unique tendsto_const_nhds (h1.congr h2)
      rw [e, ← inner_conj_symm, ← h3, map_zero])
  choose P hP1 hP2 using fun u => wlim_inc (t := t) hX hξ u
  refine ⟨l, WithLp.toLp 2 fun u => mulL μ (wt c u) (P u ξ), fun u => P u ξ, hy', ?_, fun u => rfl, hP2⟩
  -- transport of the closure
  let Q : PiLp 2 (fun _ : Fin 3 => Lp ℂ 2 μ) →L[ℂ] ESp μ F :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : F => Lp ℂ 2 μ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun u => mulL μ (wt c u) ∘L P u
  change Q ξ ∈ (GF hX.law F c : Set (ESp μ F))
  rw [GF, Submodule.topologicalClosure_coe]
  have hm2 : ξ ∈ closure ((LinearMap.range (grd (fun j : Fin 3 => (Kp hX.law (bv j)).toContinuousLinearMap)).toLinearMap :
    Submodule ℂ _) : Set (PiLp 2 (fun _ : Fin 3 => Lp ℂ 2 μ))) := by
    rw [← Submodule.topologicalClosure_coe]; exact hmem
  refine map_mem_closure Q.continuous hm2 ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨f, ?_⟩
  ext1 u
  change mulL μ (wt c u) (Kp hX.law u f - f) = mulL μ (wt c u) (P u _)
  rw [← hP1]; rfl

end

end

end Anderson3D.Diffu
