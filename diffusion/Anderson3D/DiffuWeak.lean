import Anderson3D.DiffuIface
import Anderson3D.DiffuHilb
import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Metrizable.Urysohn

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: weak limits of fields on growing tori

`EnvSeq μ 𝒰 L X`: the environments `X n` seen from the sites of the torus of side `L n` are equivariant and their
empirical laws converge to the ergodic law `μ` along the ultrafilter `𝒰`. A family of fields `y n`, bounded in
normalized `ℓ²`, has a weak limit `y' ∈ L²(μ)` (`WLim`), tested against continuous functions of the environment.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Averages -/

section Avg

variable (L : ℕ) [NeZero L]

/-- Complex average over the torus. -/
def cavg (f : Torus3D L → ℂ) : ℂ := (((L : ℝ) ^ 3)⁻¹ : ℝ) * ∑ x, f x

variable {L}

lemma vol_pos : 0 < ((L : ℝ) ^ 3)⁻¹ := by have := NeZero.pos L; positivity

lemma card_torus : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by
  simp [Torus3D, ZMod.card]

lemma avg_nonneg {f : Torus3D L → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg L f :=
  mul_nonneg vol_pos.le (Finset.sum_nonneg fun x _ => h x)

lemma avg_mono {f g : Torus3D L → ℝ} (h : ∀ x, f x ≤ g x) : avg L f ≤ avg L g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) vol_pos.le

lemma avg_const (c : ℝ) : avg L (fun _ => c) = c := by
  have : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_torus, ← mul_assoc, inv_mul_cancel₀ this.ne', one_mul]

lemma avg_add (f g : Torus3D L → ℝ) : avg L (fun x => f x + g x) = avg L f + avg L g := by
  rw [avg, avg, avg, Finset.sum_add_distrib, mul_add]

lemma avg_smul (c : ℝ) (f : Torus3D L → ℝ) : avg L (fun x => c * f x) = c * avg L f := by
  rw [avg, avg, ← Finset.mul_sum]; ring

lemma avg_shift (f : Torus3D L → ℝ) (a : Torus3D L) : avg L (fun x => f (x + a)) = avg L f := by
  rw [avg, avg]; congr 1; exact Equiv.sum_comp (Equiv.addRight a) f

lemma cavg_add (f g : Torus3D L → ℂ) : cavg L (fun x => f x + g x) = cavg L f + cavg L g := by
  rw [cavg, cavg, cavg, Finset.sum_add_distrib, mul_add]

lemma cavg_sub (f g : Torus3D L → ℂ) : cavg L (fun x => f x - g x) = cavg L f - cavg L g := by
  rw [cavg, cavg, cavg, Finset.sum_sub_distrib, mul_sub]

lemma cavg_smul (c : ℂ) (f : Torus3D L → ℂ) : cavg L (fun x => c * f x) = c * cavg L f := by
  rw [cavg, cavg, ← Finset.mul_sum]; ring

lemma cavg_sum {ι : Type*} (s : Finset ι) (f : ι → Torus3D L → ℂ) :
    cavg L (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cavg L (f i) := by
  simp only [cavg]; rw [Finset.sum_comm, Finset.mul_sum]

lemma cavg_shift (f : Torus3D L → ℂ) (a : Torus3D L) : cavg L (fun x => f (x + a)) = cavg L f := by
  rw [cavg, cavg]; congr 1; exact Equiv.sum_comp (Equiv.addRight a) f

lemma cavg_const (c : ℂ) : cavg L (fun _ => c) = c := by
  have h := avg_const (L := L) 1
  rw [avg] at h
  rw [cavg, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [← mul_assoc]
  have : ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * ((Finset.univ : Finset (Torus3D L)).card : ℂ) = 1 := by exact_mod_cast h
  rw [this, one_mul]

lemma cavg_ofReal (f : Torus3D L → ℝ) : cavg L (fun x => (f x : ℂ)) = (avg L f : ℂ) := by
  rw [cavg, avg]; push_cast; rfl

lemma cavg_conj (f : Torus3D L → ℂ) : cavg L (fun x => conj (f x)) = conj (cavg L f) := by
  rw [cavg, cavg, map_mul, map_sum, Complex.conj_ofReal]

lemma norm_cavg_le (f : Torus3D L → ℂ) : ‖cavg L f‖ ≤ avg L (fun x => ‖f x‖) := by
  rw [cavg, avg, norm_mul, Complex.norm_real, Real.norm_of_nonneg vol_pos.le]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) vol_pos.le

lemma avg_mul_le (f g : Torus3D L → ℝ) : avg L (fun x => f x * g x) ≤ √(avg L fun x => f x ^ 2) * √(avg L fun x => g x ^ 2) := by
  have hv := vol_pos (L := L)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [← Real.sqrt_mul (avg_nonneg fun x => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [avg]
  calc _ = (((L : ℝ) ^ 3)⁻¹) ^ 2 * (∑ x, f x * g x) ^ 2 := by ring
    _ ≤ (((L : ℝ) ^ 3)⁻¹) ^ 2 * ((∑ x, f x ^ 2) * ∑ x, g x ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma norm_cavg_mul_le (f g : Torus3D L → ℂ) :
    ‖cavg L (fun x => f x * g x)‖ ≤ √(avg L fun x => ‖f x‖ ^ 2) * √(avg L fun x => ‖g x‖ ^ 2) := by
  refine (norm_cavg_le _).trans (le_trans (le_of_eq ?_) (avg_mul_le (fun x => ‖f x‖) fun x => ‖g x‖))
  simp only [norm_mul]

lemma avg_add_sq_le (f g : Torus3D L → ℂ) : avg L (fun x => ‖f x + g x‖ ^ 2) ≤
    2 * avg L (fun x => ‖f x‖ ^ 2) + 2 * avg L (fun x => ‖g x‖ ^ 2) := by
  rw [← avg_smul, ← avg_smul, ← avg_add]
  refine avg_mono fun x => ?_
  have := norm_add_le (f x) (g x)
  nlinarith [norm_nonneg (f x + g x), sq_nonneg (‖f x‖ - ‖g x‖), norm_nonneg (f x), norm_nonneg (g x)]

lemma avg_norm_sq_smul (c : ℂ) (f : Torus3D L → ℂ) :
    avg L (fun x => ‖c * f x‖ ^ 2) = ‖c‖ ^ 2 * avg L (fun x => ‖f x‖ ^ 2) := by
  rw [← avg_smul]; simp only [norm_mul, mul_pow]

lemma avg_le_of {f : Torus3D L → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : avg L f ≤ c :=
  (avg_mono h).trans (avg_const c).le

end Avg

/-! ### Translations in `L²` -/

variable {Env : Type*} [TopologicalSpace Env] [CompactSpace Env] [T2Space Env] [SecondCountableTopology Env]
  [MeasurableSpace Env] [BorelSpace Env] [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env]
  {μ : Measure Env}

/-- `f ↦ f(u + ·)` on `L²(μ)`. -/
def Kp (hμ : ErgodicLaw μ) (u : Site3D) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Env => u +ᵥ x) (hμ.inv u)

/-- Shifted continuous function. -/
def shC (u : Site3D) (G : C(Env, ℂ)) : C(Env, ℂ) := ⟨fun x => G (u +ᵥ x), by fun_prop⟩

section

variable (hμ : ErgodicLaw μ)

lemma coeFn_Kp (u : Site3D) (f : Lp ℂ 2 μ) : Kp hμ u f =ᵐ[μ] fun x => f (u +ᵥ x) :=
  Lp.coeFn_compMeasurePreserving f (hμ.inv u)

lemma Kp_add (u v : Site3D) (f : Lp ℂ 2 μ) : Kp hμ (u + v) f = Kp hμ v (Kp hμ u f) := by
  refine Lp.ext ?_
  have h1 := (hμ.inv v).quasiMeasurePreserving.ae_eq_comp (coeFn_Kp hμ u f)
  filter_upwards [coeFn_Kp hμ (u + v) f, coeFn_Kp hμ v (Kp hμ u f), h1] with x a b c
  simp only [Function.comp_def] at c
  rw [a, b, c, vadd_vadd]

lemma Kp_zero (f : Lp ℂ 2 μ) : Kp hμ 0 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_Kp hμ 0 f] with x a
  rw [a, zero_vadd]

lemma Kp_neg (u : Site3D) (f : Lp ℂ 2 μ) : Kp hμ (-u) (Kp hμ u f) = f := by
  rw [← Kp_add, add_neg_cancel, Kp_zero]

lemma Kp_comm (u v : Site3D) (f : Lp ℂ 2 μ) : Kp hμ u (Kp hμ v f) = Kp hμ v (Kp hμ u f) := by
  rw [← Kp_add, ← Kp_add, add_comm]

lemma Kp_adj (u : Site3D) (f g : Lp ℂ 2 μ) : ⟪Kp hμ (-u) f, g⟫_ℂ = ⟪f, Kp hμ u g⟫_ℂ := by
  rw [← (Kp hμ u).inner_map_map, ← Kp_add, neg_add_cancel, Kp_zero]

/-- Class of a continuous function. -/
def tL (μ : Measure Env) [IsFiniteMeasure μ] : C(Env, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ

variable [IsFiniteMeasure μ]

lemma coeFn_tL (G : C(Env, ℂ)) : tL μ G =ᵐ[μ] G := ContinuousMap.coeFn_toLp μ G

lemma Kp_tL (u : Site3D) (G : C(Env, ℂ)) : Kp hμ u (tL μ G) = tL μ (shC u G) := by
  refine Lp.ext ?_
  have h1 := (hμ.inv u).quasiMeasurePreserving.ae_eq_comp (coeFn_tL (μ := μ) G)
  filter_upwards [coeFn_Kp hμ u (tL μ G), coeFn_tL (μ := μ) (shC u G), h1] with x a b c
  simp only [Function.comp_def] at c
  rw [a, b, c]; rfl

lemma inner_tL (F G : C(Env, ℂ)) : ⟪tL μ F, tL μ G⟫_ℂ = ∫ x, G x * conj (F x) ∂μ := ContinuousMap.inner_toLp μ F G

lemma dense_tL : DenseRange (tL μ) := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)

lemma ext_tL {f g : Lp ℂ 2 μ} (h : ∀ G, ⟪f, tL μ G⟫_ℂ = ⟪g, tL μ G⟫_ℂ) : f = g := by
  have h1 : ∀ z, ⟪f - g, z⟫_ℂ = 0 := fun z => by
    refine dense_tL.induction_on (p := fun z => ⟪f - g, z⟫_ℂ = 0) z
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun G => ?_
    rw [inner_sub_left, h, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (h1 (f - g)))

/-- Unit vector of `ℤ³`. -/
def bv (j : Fin 3) : Site3D := Pi.single j 1

lemma sum_bv (u : Site3D) : u = ∑ j, u j • bv j := by
  funext i; simp [bv, Finset.sum_apply, Pi.single_apply]

/-- A property of displacements that holds for unit vectors and is stable under sums and negation. -/
lemma site_induction {P : Site3D → Prop} (h0 : P 0) (h1 : ∀ j, P (bv j)) (ha : ∀ u v, P u → P v → P (u + v))
    (hn : ∀ u, P u → P (-u)) (u : Site3D) : P u := by
  let A : AddSubgroup Site3D := ⟨⟨⟨{u | P u}, fun {a b} => ha a b⟩, h0⟩, fun {a} => hn a⟩
  have : u ∈ A := by
    rw [sum_bv u]
    exact A.sum_mem fun j _ => A.zsmul_mem (h1 j) _
  exact this

/-- Invariant functions are constant. -/
lemma const_of_inv {f : Lp ℂ 2 μ} (h : ∀ j, Kp hμ (bv j) f = f) : ∃ c : ℂ, f =ᵐ[μ] fun _ => c := by
  have hall : ∀ u, Kp hμ u f = f := site_induction (Kp_zero hμ f) h
    (fun u v hu hv => by rw [Kp_add, hu, hv]) (fun u hu => by conv_lhs => rw [← hu, Kp_neg])
  have := hμ.prob
  have h2 : ∀ U : Set ℂ, MeasurableSet U → (∀ᶠ x in ae μ, f x ∈ U) ∨ ∀ᶠ x in ae μ, f x ∉ U := by
    intro U hU
    have hfm : AEMeasurable f μ := (Lp.aestronglyMeasurable f).aemeasurable
    set s : Set Env := hfm.mk f ⁻¹' U with hs
    have hsm : MeasurableSet s := hfm.measurable_mk hU
    have hinv : ∀ᵐ x ∂μ, ∀ u : Site3D, (u +ᵥ x ∈ s ↔ x ∈ s) := ae_all_iff.2 fun u => by
      have h3 := coeFn_Kp hμ u f
      rw [hall u] at h3
      have h4 := (hμ.inv u).quasiMeasurePreserving.ae_eq_comp hfm.ae_eq_mk
      filter_upwards [h3, h4, hfm.ae_eq_mk] with x a b c
      simp only [Function.comp_def] at b
      rw [hs, mem_preimage, mem_preimage, ← b, ← c, a]
    -- replace `s` by a strictly invariant set
    set s' : Set Env := ⋂ u : Site3D, (fun x => u +ᵥ x) ⁻¹' s with hs'
    have hm : MeasurableSet s' := MeasurableSet.iInter fun u => (hμ.inv u).measurable hsm
    have he : ∀ᵐ x ∂μ, x ∈ s' ↔ f x ∈ U := by
      filter_upwards [hinv, hfm.ae_eq_mk] with x hx c
      rw [c]
      exact ⟨fun h => (hx 0).1 (mem_iInter.1 h 0), fun h => mem_iInter.2 fun u => (hx u).2 h⟩
    have hi : ∀ u : Site3D, (fun x : Env => u +ᵥ x) ⁻¹' s' = s' := fun u => by
      ext x
      simp only [hs', mem_preimage, mem_iInter, vadd_vadd]
      constructor
      · intro h v; have := h (v - u); rwa [sub_add_cancel] at this
      · intro h v; exact h (v + u)
    rcases hμ.triv s' hm hi with h2 | h2
    · right
      filter_upwards [he, compl_mem_ae_iff.2 h2] with x a b
      exact fun h => b (a.2 h)
    · left
      filter_upwards [he, compl_mem_ae_iff.2 h2] with x a b
      rw [compl_compl] at b
      exact a.1 b
  exact exists_eventuallyEq_const_of_forall_separating MeasurableSet h2

end

/-! ### Weak limits -/

/-- Environments on growing tori with convergent empirical laws. -/
structure EnvSeq (μ : Measure Env) (𝒰 : Ultrafilter ℕ) (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (X : ∀ n, Torus3D (L n) → Env) : Prop where
  law : ErgodicLaw μ
  equivar : ∀ n x (w : Site3D), X n (x + projTorus (L n) w) = w +ᵥ X n x
  emp : ∀ G : C(Env, ℝ), Tendsto (fun n => avg (L n) fun x => G (X n x)) 𝒰 (𝓝 (∫ y, G y ∂μ))

variable {𝒰 : Ultrafilter ℕ} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {X : ∀ n, Torus3D (L n) → Env}

/-- Weak limit. -/
def WLim (μ : Measure Env) [IsFiniteMeasure μ] (𝒰 : Ultrafilter ℕ) (X : ∀ n, Torus3D (L n) → Env)
    (y : ∀ n, Torus3D (L n) → ℂ) (y' : Lp ℂ 2 μ) : Prop :=
  ∀ G : C(Env, ℂ), Tendsto (fun n => cavg (L n) fun x => conj (y n x) * G (X n x)) 𝒰 (𝓝 ⟪y', tL μ G⟫_ℂ)

/-- `|G|²` as a real continuous function. -/
def nsqC (G : C(Env, ℂ)) : C(Env, ℝ) := ⟨fun x => ‖G x‖ ^ 2, by fun_prop⟩

section

variable [IsFiniteMeasure μ]

lemma norm_tL_sq (G : C(Env, ℂ)) : ‖tL μ G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂μ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tL μ G)
  rw [inner_tL] at h
  have e : ∀ x, G x * conj (G x) = ((‖G x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  rw [integral_complex_ofReal] at h
  have : ((∫ x, ‖G x‖ ^ 2 ∂μ : ℝ) : ℂ) = ((‖tL μ G‖ ^ 2 : ℝ) : ℂ) := by rw [h]; push_cast; rfl
  exact_mod_cast this.symm

variable (hX : EnvSeq μ 𝒰 L X)
include hX

/-- Empirical averages of complex functions. -/
lemma EnvSeq.empC (G : C(Env, ℂ)) :
    Tendsto (fun n => cavg (L n) fun x => G (X n x)) 𝒰 (𝓝 (∫ y, G y ∂μ)) := by
  have h1 := hX.emp ⟨fun x => (G x).re, by fun_prop⟩
  have h2 := hX.emp ⟨fun x => (G x).im, by fun_prop⟩
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp h1).add
    (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)
  have hi : Integrable G μ := G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ y, G y ∂μ) = ((∫ y, (G y).re ∂μ : ℝ) : ℂ) + ((∫ y, (G y).im ∂μ : ℝ) : ℂ) * Complex.I :=
    (integral_re_add_im hi).symm
  rw [e]
  refine h3.congr fun n => ?_
  simp only [Function.comp_def, ContinuousMap.coe_mk]
  rw [← cavg_ofReal, ← cavg_ofReal, mul_comm, ← cavg_smul, ← cavg_add]
  congr 1; funext x
  rw [mul_comm]; exact Complex.re_add_im _

theorem exists_wlim {y : ∀ n, Torus3D (L n) → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hy : ∀ᶠ n in 𝒰, avg (L n) (fun x => ‖y n x‖ ^ 2) ≤ K ^ 2) : ∃ y' : Lp ℂ 2 μ, ‖y'‖ ≤ K ∧ WLim μ 𝒰 X y y' := by
  have hb : ∀ G : C(Env, ℂ), ∀ᶠ n in 𝒰, ‖cavg (L n) fun x => conj (y n x) * G (X n x)‖ ≤
      K * √(avg (L n) fun x => nsqC G (X n x)) := fun G => by
    filter_upwards [hy] with n hn
    refine (norm_cavg_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    simp only [RCLike.norm_conj]
    exact (Real.sqrt_le_sqrt hn).trans (Real.sqrt_sq hK).le
  have hs : ∀ G : C(Env, ℂ), Tendsto (fun n => K * √(avg (L n) fun x => nsqC G (X n x))) 𝒰 (𝓝 (K * ‖tL μ G‖)) := fun G => by
    have h1 := ((Real.continuous_sqrt.tendsto _).comp (hX.emp (nsqC G))).const_mul K
    have e : √(∫ x, nsqC G x ∂μ) = ‖tL μ G‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (tL μ G)), norm_tL_sq]; rfl
    rw [e] at h1
    exact h1
  have hex : ∀ G : C(Env, ℂ), ∃ l : ℂ, Tendsto (fun n => cavg (L n) fun x => conj (y n x) * G (X n x)) 𝒰 (𝓝 l) := fun G => by
    have h1 : ∀ᶠ n in 𝒰, (cavg (L n) fun x => conj (y n x) * G (X n x)) ∈ Metric.closedBall (0 : ℂ) (K * ‖tL μ G‖ + 1) := by
      filter_upwards [hb G, (hs G).eventually (gt_mem_nhds (lt_add_one _))] with n h1 h2
      rw [mem_closedBall_zero_iff]; exact h1.trans h2.le
    obtain ⟨l, -, hl⟩ := (isCompact_closedBall (0 : ℂ) (K * ‖tL μ G‖ + 1)).ultrafilter_le_nhds
      (𝒰.map fun n => cavg (L n) fun x => conj (y n x) * G (X n x)) (le_principal_iff.2 h1)
    exact ⟨l, hl⟩
  choose l hl using hex
  let lin : C(Env, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := l
      map_add' := fun F G => tendsto_nhds_unique (hl (F + G)) (((hl F).add (hl G)).congr fun n => by
        rw [← cavg_add]; congr 1; funext x; rw [ContinuousMap.add_apply]; ring)
      map_smul' := fun c G => tendsto_nhds_unique (hl (c • G)) (((hl G).const_mul c).congr fun n => by
        rw [← cavg_smul]; congr 1; funext x; rw [ContinuousMap.smul_apply, smul_eq_mul]; ring) }
  obtain ⟨y', h1, h2⟩ := exists_repr (tL μ).toLinearMap lin hK fun G =>
    le_of_tendsto_of_tendsto (hl G).norm (hs G) (hb G)
  refine ⟨y', h1, fun G => ?_⟩
  have := h2 G
  rw [show ⟪y', tL μ G⟫_ℂ = l G from this]; exact hl G

omit hX in
lemma WLim.unique {y : ∀ n, Torus3D (L n) → ℂ} {a b : Lp ℂ 2 μ} (h1 : WLim μ 𝒰 X y a) (h2 : WLim μ 𝒰 X y b) : a = b :=
  ext_tL fun G => tendsto_nhds_unique (h1 G) (h2 G)

lemma wlim_env (G : C(Env, ℂ)) : WLim μ 𝒰 X (fun n x => G (X n x)) (tL μ G) := fun F => by
  rw [inner_tL]
  have := hX.empC ⟨fun x => F x * conj (G x), by fun_prop⟩
  refine this.congr fun n => ?_
  congr 1; funext x; exact mul_comm _ _

lemma WLim.shift {y : ∀ n, Torus3D (L n) → ℂ} {a : Lp ℂ 2 μ} (h : WLim μ 𝒰 X y a) (u : Site3D) :
    WLim μ 𝒰 X (fun n x => y n (x + projTorus (L n) u)) (Kp hX.law u a) := fun G => by
  have h1 := h (shC (-u) G)
  rw [← Kp_tL hX.law] at h1
  have e : ⟪a, Kp hX.law (-u) (tL μ G)⟫_ℂ = ⟪Kp hX.law u a, tL μ G⟫_ℂ := by
    rw [← Kp_adj hX.law (-u), neg_neg]
  rw [e] at h1
  refine h1.congr fun n => ?_
  rw [← cavg_shift _ (projTorus (L n) u)]
  congr 1; funext x
  rw [hX.equivar]
  change _ * G (-u +ᵥ (u +ᵥ X n x)) = _
  rw [neg_vadd_vadd]

omit hX in
lemma WLim.add {y z : ∀ n, Torus3D (L n) → ℂ} {a b : Lp ℂ 2 μ} (h1 : WLim μ 𝒰 X y a) (h2 : WLim μ 𝒰 X z b) :
    WLim μ 𝒰 X (fun n x => y n x + z n x) (a + b) := fun G => by
  rw [inner_add_left]
  refine ((h1 G).add (h2 G)).congr fun n => ?_
  rw [← cavg_add]; congr 1; funext x; rw [map_add, add_mul]

omit hX in
lemma WLim.smul {y : ∀ n, Torus3D (L n) → ℂ} {a : Lp ℂ 2 μ} (h1 : WLim μ 𝒰 X y a) {c : ℕ → ℂ} {c' : ℂ}
    (hc : Tendsto c 𝒰 (𝓝 c')) : WLim μ 𝒰 X (fun n x => c n * y n x) (c' • a) := fun G => by
  rw [inner_smul_left]
  refine (((Complex.continuous_conj.tendsto _).comp hc).mul (h1 G)).congr fun n => ?_
  simp only [Function.comp_def]
  rw [← cavg_smul]; congr 1; funext x; rw [map_mul, mul_assoc]

omit hX in
lemma WLim.sub {y z : ∀ n, Torus3D (L n) → ℂ} {a b : Lp ℂ 2 μ} (h1 : WLim μ 𝒰 X y a) (h2 : WLim μ 𝒰 X z b) :
    WLim μ 𝒰 X (fun n x => y n x - z n x) (a - b) := by
  have h3 := h1.add (h2.smul (tendsto_const_nhds (x := (-1 : ℂ))))
  simpa [sub_eq_add_neg] using h3

lemma wlim_zero {y : ∀ n, Torus3D (L n) → ℂ} (hy : Tendsto (fun n => avg (L n) fun x => ‖y n x‖ ^ 2) 𝒰 (𝓝 0)) :
    WLim μ 𝒰 X y 0 := fun G => by
  rw [inner_zero_left]
  have h1 := ((Real.continuous_sqrt.tendsto _).comp hy).mul ((Real.continuous_sqrt.tendsto _).comp (hX.emp (nsqC G)))
  rw [Real.sqrt_zero, zero_mul] at h1
  refine squeeze_zero_norm (fun n => ?_) h1
  refine (norm_cavg_mul_le _ _).trans (le_of_eq ?_)
  simp only [RCLike.norm_conj]; rfl

/-- **A field with small increments has a constant weak limit.** -/
theorem wlim_const {y : ∀ n, Torus3D (L n) → ℂ} {a : Lp ℂ 2 μ} (h : WLim μ 𝒰 X y a)
    (hy : ∀ j, Tendsto (fun n => avg (L n) fun x => ‖y n (x + projTorus (L n) (bv j)) - y n x‖ ^ 2) 𝒰 (𝓝 0)) :
    ∃ c : ℂ, a = tL μ (ContinuousMap.const Env c) := by
  have h1 : ∀ j, Kp hX.law (bv j) a = a := fun j => by
    have h2 := ((h.shift hX (bv j)).sub h).unique (wlim_zero hX (hy j))
    exact sub_eq_zero.1 h2
  obtain ⟨c, hc⟩ := const_of_inv hX.law h1
  refine ⟨c, Lp.ext ?_⟩
  filter_upwards [hc, coeFn_tL (μ := μ) (ContinuousMap.const Env c)] with x a b
  rw [a, b]; rfl

end

end

end Anderson3D.Diffu
