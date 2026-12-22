import Anderson3D.DiffuResp
import Anderson3D.GapCFormDual

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: two-sided bounds of the frozen coefficient

`kap_upper`, `kap_lower`: the frozen coefficient is between two multiples of `|k|²` that do not depend on the stage. The upper
bound uses the lower comparison of the inverse forms, the lower bound uses the upper comparison. The lower bound makes the
diffusion constant positive.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

section

variable {L : ℕ} [NeZero L]

/-- **Fenchel duality in the other direction**: comparison of the inverse forms from below bounds the form by the gradient. -/
lemma dir_le_grad {r : StageRec L} {t c b : ℝ} (ht : 0 ≤ t) (hs : r.gᵀ = r.g) (hd : ∀ x, 0 ≤ r.d x) (hdD : ∀ x, x ∉ r.D → r.d x = 0) (hc : 0 < c) (hb : 0 < b)
    (hlow : ∀ z, r.Neutral z → c * b * torusInvLap L z ≤ r.inv t z) (v : Torus3D L → ℂ) :
    c * b * r.dir t v ≤ torusGradNormSq L v := by
  have hw := dw_nonneg (r := r) (t := t) ht hd
  have hn : r.Neutral (ch r t v) := ⟨fun i hi => by simp [ch, hdD i hi], ch_sum r t hs v⟩
  have h1 : r.inv t (ch r t v) ≤ r.dir t v := by
    refine dual_le fun h => ?_
    rw [← gB_dw r t hs, dir_eq]
    exact gB_young hw v h
  have h2 : r.dir t v = rp (ch r t v) v := by rw [← gB_dw r t hs, gB_self, dir_eq]
  have hcb : 0 < c * b := mul_pos hc hb
  have h3 := Anderson3D.GapCForm.two_re_pairing_le (ch r t v) v hn.2 hcb
  rw [← rp_eq, ← h2] at h3
  have h4 := (hlow _ hn).trans h1
  have h5 : r.dir t v ≤ (c * b)⁻¹ * torusGradNormSq L v := by linarith
  calc c * b * r.dir t v ≤ c * b * ((c * b)⁻¹ * torusGradNormSq L v) := mul_le_mul_of_nonneg_left h5 hcb.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hcb.ne', one_mul]

end

section

variable {Env : Type*} [TopologicalSpace Env] [CompactSpace Env] [T2Space Env] [SecondCountableTopology Env] [MeasurableSpace Env] [BorelSpace Env]
  [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env] {μ : Measure Env} [IsFiniteMeasure μ] {𝒰 : Ultrafilter ℕ} {L : ℕ → ℕ} [∀ n, NeZero (L n)]
  {X : ∀ n, Torus3D (L n) → Env} {t : ℕ → ℝ} {k : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (L n) → ℂ} {ep : ℕ → Site3D → ℂ}

/-- Gradient energy of the trial field. -/
lemma trial_grad (hX : EnvSeq μ 𝒰 L X) (hψ : Phase 𝒰 L t k ψ ep) (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto t 𝒰 (𝓝 0)) (φ : C(Env, ℂ)) :
    Tendsto (fun n => GF' (t n) (X n) F c (trial (t n) (X n) (ψ n) 1 φ)) 𝒰 (𝓝 (kap hX.law F c k + ‖defc hX.law F c k φ‖ ^ 2)) := by
  have h1 : Tendsto (fun n => ∑ u ∈ F, avg (L n) fun x => ‖trF c φ u ((((√(t n))⁻¹ : ℝ) : ℂ) * (ep n u - 1)) (ep n u) (X n x)‖ ^ 2) 𝒰
      (𝓝 (∑ u ∈ F, ‖tL μ (rmul (wt c u) (qC k φ u))‖ ^ 2)) := tendsto_finsetSum _ fun u _ => trF_energy hX hψ c ht ht0 φ u
  rw [← field_norm_sum F c hX.law, field_norm_sq] at h1
  refine h1.congr fun n => ?_
  rw [GF']
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1; funext x
  rw [← norm_conj_mul (hψ.norm_one n x) ((wt c u (X n x) : ℂ) * _), trial_inc hX hψ c ht, one_mul]

/-- **A slowly varying field that agrees with the plane wave on a set of positive density has at least its gradient energy.** -/
lemma grad_low (hX : EnvSeq μ 𝒰 L X) (hψ : Phase 𝒰 L t k ψ ep) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t 𝒰 (𝓝 0)) {p : C(Env, ℝ)}
    (hp : ∫ x, p x ∂μ ≠ 0) {w : ∀ n, Torus3D (L n) → ℂ} {A G : ℝ} (hA : 0 ≤ A) (hwA : ∀ n x, ‖w n x‖ ≤ A)
    (hpw : Tendsto (fun n => avg (L n) fun x => ‖(p (X n x) : ℂ) * (w n x - ψ n x)‖ ^ 2) 𝒰 (𝓝 0))
    (hG : ∀ᶠ n in 𝒰, ((L n : ℝ) ^ 3)⁻¹ * torusGradNormSq (L n) (w n) ≤ G * t n) : ∑ j, k j ^ 2 ≤ G := by
  -- the phase-free field
  set y : ∀ n, Torus3D (L n) → ℂ := fun n x => conj (ψ n x) * w n x with hy
  have hN : ∀ n, (0 : ℝ) < (L n : ℝ) ^ 3 := fun n => by have := NeZero.pos (L n); positivity
  have hep1 : ∀ n u, ‖ep n u‖ = 1 := fun n u => by
    have h1 := congrArg norm (hψ.shift n 0 u)
    rwa [norm_mul, hψ.norm_one, hψ.norm_one, mul_one, eq_comm] at h1
  have hinc : ∀ n j, avg (L n) (fun x => ‖w n (x + projTorus (L n) (bv j)) - w n x‖ ^ 2) ≤ ((L n : ℝ) ^ 3)⁻¹ * torusGradNormSq (L n) (w n) := fun n j => by
    rw [avg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [projTorus_bv]
    exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun j : Fin 3 => ‖w n (x + torusBasis (L n) j) - w n x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  -- the mean of the phase-free field controls the increments
  have hW : ∀ n j, ‖ep n (bv j) - 1‖ ^ 2 * ‖cavg (L n) (y n)‖ ^ 2 ≤ avg (L n) (fun x => ‖w n (x + projTorus (L n) (bv j)) - w n x‖ ^ 2) := fun n j => by
    have h1 : cavg (L n) (fun x => conj (ψ n x) * (w n (x + projTorus (L n) (bv j)) - w n x)) = (ep n (bv j) - 1) * cavg (L n) (y n) := by
      have h2 : ∀ x, conj (ψ n x) * w n (x + projTorus (L n) (bv j)) = ep n (bv j) * y n (x + projTorus (L n) (bv j)) := fun x => by
        rw [hy]
        dsimp only
        rw [hψ.shift, map_mul, ← mul_assoc, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hep1]; simp
      simp only [mul_sub, h2]
      rw [cavg_sub, cavg_smul, cavg_shift]; ring
    have h3 := norm_cavg_mul_le (fun x => conj (ψ n x)) (fun x => w n (x + projTorus (L n) (bv j)) - w n x)
    rw [h1, norm_mul] at h3
    have h4 : (avg (L n) fun x => ‖conj (ψ n x)‖ ^ 2) = 1 := by
      simp only [RCLike.norm_conj, hψ.norm_one, one_pow]; exact avg_const 1
    rw [h4, Real.sqrt_one, one_mul] at h3
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    rwa [Real.sq_sqrt (avg_nonneg fun x => sq_nonneg _), mul_pow] at h5
  -- weak limit
  have hybd : ∀ n x, ‖y n x‖ ≤ A := fun n x => by rw [hy, norm_mul, RCLike.norm_conj, hψ.norm_one, one_mul]; exact hwA n x
  obtain ⟨a, -, ha⟩ := exists_wlim hX (y := y) (K := A) hA (Eventually.of_forall fun n => avg_le_of fun x => pow_le_pow_left₀ (norm_nonneg _) (hybd n x) 2)
  have hsmall : ∀ j, Tendsto (fun n => avg (L n) fun x => ‖y n (x + projTorus (L n) (bv j)) - y n x‖ ^ 2) 𝒰 (𝓝 0) := fun j => by
    have h1 : Tendsto (fun n => 2 * (G * t n) + 2 * (‖ep n (bv j) - 1‖ ^ 2 * A ^ 2)) 𝒰 (𝓝 0) := by
      have h2 := ((hψ.lim_one ht ht0 (bv j)).sub_const 1).norm
      rw [sub_self, norm_zero] at h2
      have h3 := ((ht0.const_mul G).const_mul 2).add (((h2.pow 2).mul_const (A ^ 2)).const_mul 2)
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun n => avg_nonneg fun x => sq_nonneg _) ?_
    filter_upwards [hG] with n hn
    have h4 : ∀ x, ‖y n (x + projTorus (L n) (bv j)) - y n x‖ ^ 2 ≤ 2 * ‖w n (x + projTorus (L n) (bv j)) - w n x‖ ^ 2 + 2 * (‖ep n (bv j) - 1‖ ^ 2 * A ^ 2) := fun x => by
      have e1 : y n (x + projTorus (L n) (bv j)) - y n x = conj (ψ n (x + projTorus (L n) (bv j))) * (w n (x + projTorus (L n) (bv j)) - w n x) +
          conj (ep n (bv j) - 1) * (conj (ψ n x) * w n x) := by
        rw [hy]; dsimp only; rw [hψ.shift, map_mul, map_sub, map_one]; ring
      rw [e1]
      refine (norm_sq_two _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, RCLike.norm_conj, hψ.norm_one, one_mul]
      · rw [norm_mul, RCLike.norm_conj, mul_pow]
        have := pow_le_pow_left₀ (norm_nonneg _) (hybd n x) 2
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (sq_nonneg _)) zero_le_two
    refine (avg_mono h4).trans ?_
    rw [avg_add, avg_smul, avg_const]
    linarith [(hinc n j).trans hn]
  obtain ⟨c₀, hc₀⟩ := wlim_const hX ha hsmall
  -- the constant is one
  have hc1 : c₀ = 1 := by
    have h1 := ha (rmul p (ContinuousMap.const Env 1))
    rw [hc₀, inner_tL] at h1
    have h2 := hX.empC (rmul p (ContinuousMap.const Env 1))
    have h3 : Tendsto (fun n => cavg (L n) (fun x => conj (y n x) * (rmul p (ContinuousMap.const Env 1)) (X n x)) - cavg (L n) fun x => (rmul p (ContinuousMap.const Env 1)) (X n x))
        𝒰 (𝓝 0) := by
      have h4 := (Real.continuous_sqrt.tendsto _).comp hpw
      rw [Real.sqrt_zero] at h4
      refine squeeze_zero_norm (fun n => ?_) h4
      rw [← cavg_sub]
      have h5 : ∀ x, conj (y n x) * (rmul p (ContinuousMap.const Env 1)) (X n x) - (rmul p (ContinuousMap.const Env 1)) (X n x) =
          conj ((p (X n x) : ℂ) * (w n x - ψ n x)) * ψ n x := fun x => by
        have h6 : conj (ψ n x) * ψ n x = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ.norm_one]; simp
        simp only [hy, rmul, ContinuousMap.coe_mk, ContinuousMap.const_apply, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_conj]
        linear_combination (p (X n x) : ℂ) * h6
      simp only [h5]
      refine (norm_cavg_mul_le _ _).trans (le_of_eq ?_)
      simp only [RCLike.norm_conj, hψ.norm_one, one_pow, avg_const, Real.sqrt_one, mul_one, Function.comp_def]
    have h7 := tendsto_nhds_unique (h1.sub h2) h3
    have h8 : ∫ x, (rmul p (ContinuousMap.const Env 1)) x ∂μ = ((∫ x, p x ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; congr 1; funext x; simp [rmul]
    have h9 : ∫ x, (rmul p (ContinuousMap.const Env 1)) x * conj ((ContinuousMap.const Env c₀ : C(Env, ℂ)) x) ∂μ = ((∫ x, p x ∂μ : ℝ) : ℂ) * conj c₀ := by
      simp only [ContinuousMap.const_apply]; rw [integral_mul_const, h8]
    rw [h8, h9] at h7
    have h10 : ((∫ x, p x ∂μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
    have h11 : conj c₀ = 1 := mul_left_cancel₀ h10 (by rw [mul_one]; exact sub_eq_zero.1 h7)
    simpa using congrArg conj h11
  -- mean of the phase-free field
  have := hX.law.prob
  have hmass : Tendsto (fun n => ‖cavg (L n) (y n)‖) 𝒰 (𝓝 1) := by
    have h1 := ha (ContinuousMap.const Env 1)
    rw [hc₀, hc1, inner_tL] at h1
    have e : ∫ x, (ContinuousMap.const Env (1 : ℂ)) x * conj ((ContinuousMap.const Env (1 : ℂ) : C(Env, ℂ)) x) ∂μ = 1 := by simp
    rw [e] at h1
    have h2 := h1.norm
    rw [norm_one] at h2
    refine h2.congr fun n => ?_
    simp only [ContinuousMap.const_apply, mul_one]
    have h3 : cavg (L n) (fun x => conj (y n x)) = conj (cavg (L n) (y n)) := by
      simp only [cavg, map_mul, map_sum, Complex.conj_ofReal]
    rw [h3, RCLike.norm_conj]
  have hk : ∀ j, Tendsto (fun n => ‖(((√(t n))⁻¹ : ℝ) : ℂ) * (ep n (bv j) - 1)‖ ^ 2 * ‖cavg (L n) (y n)‖ ^ 2) 𝒰 (𝓝 (k j ^ 2)) := fun j => by
    have h1 := ((hψ.lim (bv j)).norm.pow 2).mul (hmass.pow 2)
    have h2 : dotp k (bv j) = k j := by simp [dotp, bv, Pi.single_apply]
    rw [h2] at h1
    simpa using h1
  refine le_of_tendsto (tendsto_finsetSum Finset.univ fun j _ => hk j) ?_
  filter_upwards [hG] with n hn
  have h1 : ∑ j, avg (L n) (fun x => ‖w n (x + projTorus (L n) (bv j)) - w n x‖ ^ 2) = ((L n : ℝ) ^ 3)⁻¹ * torusGradNormSq (L n) (w n) := by
    simp only [avg, ← Finset.mul_sum]
    rw [Finset.sum_comm, torusGradNormSq]
    simp only [projTorus_bv]
  have h2 : ∀ j, ‖(((√(t n))⁻¹ : ℝ) : ℂ) * (ep n (bv j) - 1)‖ ^ 2 * ‖cavg (L n) (y n)‖ ^ 2 ≤
      (t n)⁻¹ * avg (L n) (fun x => ‖w n (x + projTorus (L n) (bv j)) - w n x‖ ^ 2) := fun j => by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (ht n).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW n j) (inv_pos.2 (ht n)).le
  refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
  rw [← Finset.mul_sum, h1]
  refine (mul_le_mul_of_nonneg_left hn (inv_pos.2 (ht n)).le).trans (le_of_eq ?_)
  have := (ht n).ne'
  field_simp

end

end

end Anderson3D.Diffu
