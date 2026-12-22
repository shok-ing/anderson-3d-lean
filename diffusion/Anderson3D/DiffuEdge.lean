import Anderson3D.DiffuWeak
import Anderson3D.DiffuOp

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: the edge space and the homogenized form of a frozen finite-range environment

`kap c F k` is the squared distance of the affine field `(k·u)_u` to the closure of the gradients, in the edge space
with weights `c u / 2`, `u ∈ F`. It is the coefficient `k^T H k` of the frozen form, a quadratic form in `k`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

variable {Env : Type*} [TopologicalSpace Env] [CompactSpace Env] [T2Space Env] [SecondCountableTopology Env]
  [MeasurableSpace Env] [BorelSpace Env] [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env]
  {μ : Measure Env} [IsFiniteMeasure μ]

lemma memLp_mulL (w : C(Env, ℝ)) (f : Lp ℂ 2 μ) : MemLp (fun x => (w x : ℂ) * f x) 2 μ :=
  MemLp.of_le_mul (c := ‖w‖) (Lp.memLp f)
    ((Complex.continuous_ofReal.comp w.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm x) (norm_nonneg _))

/-- Multiplication by a real continuous function on `L²(μ)`. -/
def mulL (μ : Measure Env) [IsFiniteMeasure μ] (w : C(Env, ℝ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => MemLp.toLp (fun x => (w x : ℂ) * f x) (memLp_mulL w f)
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_mulL w (f + g)), Lp.coeFn_add f g,
          MemLp.coeFn_toLp (memLp_mulL w f),
          MemLp.coeFn_toLp (memLp_mulL w g),
          Lp.coeFn_add (MemLp.toLp (μ := μ) (fun x => (w x : ℂ) * f x) (memLp_mulL w f)) (MemLp.toLp (μ := μ) (fun x => (w x : ℂ) * g x) (memLp_mulL w g))]
          with x a b c d e
        rw [a, b, e, Pi.add_apply, Pi.add_apply, c, d, mul_add]
      map_smul' := fun r f => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_mulL w (r • f)), Lp.coeFn_smul r f,
          MemLp.coeFn_toLp (memLp_mulL w f),
          Lp.coeFn_smul r (MemLp.toLp (μ := μ) (fun x => (w x : ℂ) * f x) (memLp_mulL w f))] with x a b c d
        rw [a, b, RingHom.id_apply, d, Pi.smul_apply, Pi.smul_apply, c, smul_eq_mul, smul_eq_mul]; ring }
    ‖w‖ (fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_mulL w f)] with x a
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [a, norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm x) (norm_nonneg _))

lemma coeFn_mulL (w : C(Env, ℝ)) (f : Lp ℂ 2 μ) : mulL μ w f =ᵐ[μ] fun x => (w x : ℂ) * f x :=
  MemLp.coeFn_toLp (memLp_mulL w f)

/-- Real function times complex function. -/
def rmul (w : C(Env, ℝ)) (G : C(Env, ℂ)) : C(Env, ℂ) := ⟨fun x => (w x : ℂ) * G x, by fun_prop⟩

lemma mulL_tL (w : C(Env, ℝ)) (G : C(Env, ℂ)) : mulL μ w (tL μ G) = tL μ (rmul w G) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL (μ := μ) w (tL μ G), coeFn_tL (μ := μ) G, coeFn_tL (μ := μ) (rmul w G)] with x a b c
  rw [a, b, c]; rfl

lemma mulL_adj (w : C(Env, ℝ)) (f g : Lp ℂ 2 μ) : ⟪mulL μ w f, g⟫_ℂ = ⟪f, mulL μ w g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL (μ := μ) w f, coeFn_mulL (μ := μ) w g] with x a b
  rw [a, b, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

section

variable (hμ : ErgodicLaw μ) (F : Finset Site3D) (c : Site3D → C(Env, ℝ))

/-- `√(c u / 2)`. -/
def wt (u : Site3D) : C(Env, ℝ) := ⟨fun x => √(c u x / 2), by fun_prop⟩

/-- Edge space. -/
abbrev ESp (μ : Measure Env) (F : Finset Site3D) := PiLp 2 (fun _ : F => Lp ℂ 2 μ)

/-- Weighted gradient. -/
def gF : Lp ℂ 2 μ →L[ℂ] ESp μ F :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : F => Lp ℂ 2 μ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun u => mulL μ (wt c u) ∘L ((Kp hμ u).toContinuousLinearMap - ContinuousLinearMap.id ℂ _)

lemma gF_apply (φ : Lp ℂ 2 μ) (u : F) : gF hμ F c φ u = mulL μ (wt c u) (Kp hμ u φ - φ) := rfl

/-- The affine field `(k·u)_u`. -/
def Kv (μ : Measure Env) [IsFiniteMeasure μ] (F : Finset Site3D) (c : Site3D → C(Env, ℝ)) (k : Fin 3 → ℝ) : ESp μ F :=
  WithLp.toLp 2 fun u => tL μ (rmul (wt c u) (ContinuousMap.const Env (dotp k u : ℂ)))

lemma Kv_add (k k' : Fin 3 → ℝ) : Kv μ F c (k + k') = Kv μ F c k + Kv μ F c k' := by
  ext1 u
  simp only [Kv, PiLp.add_apply]
  rw [← map_add]; congr 1; ext x
  simp only [rmul, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.const_apply, dotp, Pi.add_apply]
  push_cast; simp only [add_mul, Finset.sum_add_distrib, mul_add]

lemma Kv_smul (r : ℝ) (k : Fin 3 → ℝ) : Kv μ F c (r • k) = (r : ℂ) • Kv μ F c k := by
  ext1 u
  simp only [Kv, PiLp.smul_apply]
  rw [← map_smul]; congr 1; ext x
  simp only [rmul, ContinuousMap.coe_mk, ContinuousMap.smul_apply, ContinuousMap.const_apply, dotp_smul, smul_eq_mul]
  push_cast; ring

/-- Closure of the gradients. -/
def GF : Submodule ℂ (ESp μ F) := (LinearMap.range (gF hμ F c).toLinearMap).topologicalClosure

lemma isClosed_GF : IsClosed (GF hμ F c : Set (ESp μ F)) := Submodule.isClosed_topologicalClosure _

/-- Residual of the affine field. -/
def rv (k : Fin 3 → ℝ) : ESp μ F :=
  have : CompleteSpace (GF hμ F c) := (isClosed_GF hμ F c).completeSpace_coe
  Kv μ F c k - (GF hμ F c).starProjection (Kv μ F c k)

/-- **Homogenized coefficient of the frozen form.** -/
def kap (k : Fin 3 → ℝ) : ℝ := ‖rv hμ F c k‖ ^ 2

lemma rv_ortho (k : Fin 3 → ℝ) {v : ESp μ F} (hv : v ∈ GF hμ F c) : ⟪v, rv hμ F c k⟫_ℂ = 0 := by
  have : CompleteSpace (GF hμ F c) := (isClosed_GF hμ F c).completeSpace_coe
  exact (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal (K := GF hμ F c) (Kv μ F c k)) v hv

lemma Kv_sub_rv (k : Fin 3 → ℝ) : Kv μ F c k - rv hμ F c k ∈ GF hμ F c := by
  have : CompleteSpace (GF hμ F c) := (isClosed_GF hμ F c).completeSpace_coe
  rw [rv, sub_sub_cancel]; exact Submodule.starProjection_apply_mem _ _

lemma inner_Kv_rv (k : Fin 3 → ℝ) : ⟪Kv μ F c k, rv hμ F c k⟫_ℂ = (kap hμ F c k : ℂ) := by
  have h : ⟪Kv μ F c k, rv hμ F c k⟫_ℂ = ⟪rv hμ F c k, rv hμ F c k⟫_ℂ + ⟪Kv μ F c k - rv hμ F c k, rv hμ F c k⟫_ℂ := by
    rw [← inner_add_left, add_sub_cancel]
  rw [h, rv_ortho hμ F c k (Kv_sub_rv hμ F c k), add_zero, inner_self_eq_norm_sq_to_K, kap]
  push_cast; rfl

lemma rv_add (k k' : Fin 3 → ℝ) : rv hμ F c (k + k') = rv hμ F c k + rv hμ F c k' := by
  simp only [rv, Kv_add, map_add]; abel

lemma rv_smul (r : ℝ) (k : Fin 3 → ℝ) : rv hμ F c (r • k) = (r : ℂ) • rv hμ F c k := by
  simp only [rv, Kv_smul, map_smul, smul_sub]

lemma kap_nonneg (k : Fin 3 → ℝ) : 0 ≤ kap hμ F c k := sq_nonneg _

lemma kap_smul (r : ℝ) (k : Fin 3 → ℝ) : kap hμ F c (r • k) = r ^ 2 * kap hμ F c k := by
  rw [kap, rv_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, kap]

/-- Parallelogram identity. -/
lemma kap_para (k k' : Fin 3 → ℝ) : kap hμ F c (k + k') + kap hμ F c (k + (-1 : ℝ) • k') =
    2 * (kap hμ F c k + kap hμ F c k') := by
  have := parallelogram_law_with_norm ℂ (rv hμ F c k) (rv hμ F c k')
  simp only [kap]
  rw [rv_add, rv_add, rv_smul]
  have e : ((-1 : ℝ) : ℂ) • rv hμ F c k' = - rv hμ F c k' := by simp
  rw [e, ← sub_eq_add_neg]; nlinarith [this]

/-- **Explicit approximate correctors.** -/
lemma exists_corrector (k : Fin 3 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C(Env, ℂ), ‖Kv μ F c k + gF hμ F c (tL μ φ) - rv hμ F c k‖ < ε := by
  have h1 : -(Kv μ F c k - rv hμ F c k) ∈ closure (range fun φ : C(Env, ℂ) => gF hμ F c (tL μ φ)) := by
    have h2 : -(Kv μ F c k - rv hμ F c k) ∈ GF hμ F c := (GF hμ F c).neg_mem (Kv_sub_rv hμ F c k)
    have h3 : (GF hμ F c : Set (ESp μ F)) ⊆ closure (range fun φ : C(Env, ℂ) => gF hμ F c (tL μ φ)) := by
      rw [GF, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨ψ, rfl⟩
      have h4 := (gF hμ F c).continuous.range_subset_closure_image_dense (s := range (tL μ)) dense_tL
      rw [← range_comp] at h4
      exact h4 ⟨ψ, rfl⟩
    exact h3 h2
  obtain ⟨_, ⟨φ, rfl⟩, h⟩ := Metric.mem_closure_iff.1 h1 ε hε
  refine ⟨φ, ?_⟩
  rw [dist_comm, dist_eq_norm] at h
  refine lt_of_eq_of_lt ?_ h
  congr 1; abel

/-- `k·u + φ(u + ·) - φ`. -/
def qC (k : Fin 3 → ℝ) (φ : C(Env, ℂ)) (u : Site3D) : C(Env, ℂ) := ContinuousMap.const Env (dotp k u : ℂ) + (shC u φ - φ)

lemma field_apply (k : Fin 3 → ℝ) (φ : C(Env, ℂ)) (u : F) :
    (Kv μ F c k + gF hμ F c (tL μ φ)) u = tL μ (rmul (wt c u) (qC k φ u)) := by
  rw [PiLp.add_apply, gF_apply, Kp_tL, ← map_sub, mulL_tL]
  change tL μ _ + _ = _
  rw [← map_add]; congr 1; ext x
  simp only [rmul, qC, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.const_apply]; ring

end

end

end Anderson3D.Diffu
