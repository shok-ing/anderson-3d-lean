import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Diffusion, analytic part: two Hilbert space lemmas

* `exists_repr`: a functional on a vector space, bounded by the norm of a linear image in a Hilbert space, is an inner
  product.
* `curl_free_mem`: for commuting isometries `S j`, a family `(ξ j)` with `(S l - 1) ξ j = (S j - 1) ξ l` whose
  members are orthogonal to the common invariant vectors is a limit of gradients `((S j - 1) ψ) j`. This replaces a
  multiparameter ergodic theorem.
-/

namespace Anderson3D.Diffu

open Filter Topology
open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma exists_repr {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] H) (l : V →ₗ[ℂ] ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v, ‖l v‖ ≤ K * ‖T v‖) : ∃ y : H, ‖y‖ ≤ K ∧ ∀ v, ⟪y, T v⟫_ℂ = l v := by
  have hker : LinearMap.ker T ≤ LinearMap.ker l := fun v hv => by
    have := h v
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  set m : LinearMap.range T →ₗ[ℂ] ℂ := ((LinearMap.ker T).liftQ l hker) ∘ₗ (T.quotKerEquivRange.symm : _ →ₗ[ℂ] _) with hm
  have hmv : ∀ v, m ⟨T v, v, rfl⟩ = l v := fun v => by
    have e : T.quotKerEquivRange (Submodule.Quotient.mk v) = ⟨T v, v, rfl⟩ := rfl
    rw [hm, LinearMap.comp_apply, ← e]
    simp
  have hb : ∀ w : LinearMap.range T, ‖m w‖ ≤ K * ‖w‖ := by
    rintro ⟨_, v, rfl⟩
    rw [hmv]; exact h v
  obtain ⟨g, hg1, hg2⟩ := exists_extension_norm_eq (LinearMap.range T) (m.mkContinuous K hb)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm g, ?_, fun v => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hg2]; exact LinearMap.mkContinuous_norm_le _ hK _
  · rw [InnerProductSpace.toDual_symm_apply, ← hmv]
    exact hg1 ⟨T v, v, rfl⟩

variable {ι : Type*} [Fintype ι] {S S' : ι → H →L[ℂ] H}

/-- Gradient. -/
def grd (S : ι → H →L[ℂ] H) : H →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j => S j - ContinuousLinearMap.id ℂ H

omit [CompleteSpace H] [Fintype ι] in
@[simp] lemma grd_apply (ψ : H) (j : ι) : grd S ψ j = S j ψ - ψ := rfl

omit [CompleteSpace H] [Fintype ι] in
lemma zero_of_sum_inner (s : Finset ι) (w : ι → H) (h : ∑ l ∈ s, ⟪w l, w l⟫_ℂ = 0) : ∀ l ∈ s, w l = 0 := by
  have e : ∀ l, ⟪w l, w l⟫_ℂ = ((‖w l‖ ^ 2 : ℝ) : ℂ) := fun l => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp only [e] at h
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
  intro l hl
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg ‖w l‖).1 h l hl
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)

theorem curl_free_mem (hadj : ∀ j x y, ⟪S' j x, y⟫_ℂ = ⟪x, S j y⟫_ℂ) (hinv : ∀ j x, S' j (S j x) = x)
    (hcomm : ∀ j l x, S j (S l x) = S l (S j x)) (hcomm' : ∀ j l x, S' j (S l x) = S l (S' j x))
    (ξ : PiLp 2 (fun _ : ι => H)) (hcurl : ∀ j l, S l (ξ j) - ξ j = S j (ξ l) - ξ l)
    (hort : ∀ y : H, (∀ l, S l y = y) → ∀ j, ⟪y, ξ j⟫_ℂ = 0) :
    ξ ∈ (LinearMap.range (grd S).toLinearMap).topologicalClosure := by
  set G := (LinearMap.range (grd S).toLinearMap).topologicalClosure with hG
  have hGc : IsClosed (G : Set (PiLp 2 (fun _ : ι => H))) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace G := hGc.completeSpace_coe
  have hrange : ∀ ψ, grd S ψ ∈ G := fun ψ => Submodule.le_topologicalClosure _ ⟨ψ, rfl⟩
  have hclos : ∀ {P : PiLp 2 (fun _ : ι => H) → Prop}, IsClosed {v | P v} → (∀ ψ, P (grd S ψ)) → ∀ v ∈ G, P v := by
    intro P hP h v hv
    have h1 : (G : Set (PiLp 2 (fun _ : ι => H))) ⊆ {v | P v} := by
      rw [hG, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ hP
      rintro _ ⟨ψ, rfl⟩; exact h ψ
    exact h1 hv
  have hev : ∀ j, Continuous fun v : PiLp 2 (fun _ : ι => H) => v j := fun j => PiLp.continuous_apply 2 _ j
  obtain ⟨π, ζ, hmem, hζ, hζo⟩ : ∃ π ζ : PiLp 2 (fun _ : ι => H), π ∈ G ∧ ζ = ξ - π ∧ ∀ v ∈ G, ⟪v, ζ⟫_ℂ = 0 :=
    ⟨G.starProjection ξ, _, Submodule.starProjection_apply_mem _ _, rfl, fun v hv =>
      (Submodule.mem_orthogonal G _).1 (Submodule.sub_starProjection_mem_orthogonal (K := G) ξ) v hv⟩
  -- `ζ` is curl free
  have hcG : ∀ v ∈ G, ∀ j l, S l (v j) - v j = S j (v l) - v l := by
    intro v hv j l
    refine hclos (P := fun v => S l (v j) - v j = S j (v l) - v l) (isClosed_eq ?_ ?_) (fun ψ => ?_) v hv
    · exact ((S l).continuous.comp (hev j)).sub (hev j)
    · exact ((S j).continuous.comp (hev l)).sub (hev l)
    · simp only [grd_apply, map_sub, hcomm l j]; abel
  have hζc : ∀ j l, S l (ζ j) - ζ j = S j (ζ l) - ζ l := fun j l => by
    have h1 := hcurl j l
    have h2 := hcG _ hmem j l
    simp only [hζ, PiLp.sub_apply, map_sub]
    calc _ = (S l (ξ j) - ξ j) - (S l (π j) -
          π j) := by abel
      _ = _ := by rw [h1, h2]; abel
  -- `ζ j` is invariant
  have hζi : ∀ j l, S l (ζ j) = ζ j := by
    intro j
    have h0 : ∑ l, ⟪S l (ζ j) - ζ j, S l (ζ j) - ζ j⟫_ℂ = 0 := by
      have h1 := hζo _ (hrange (S' j (ζ j) - ζ j))
      rw [PiLp.inner_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : ∀ x y, ⟪x, S j y - y⟫_ℂ = ⟪S' j x - x, y⟫_ℂ := fun x y => by
        rw [inner_sub_right, inner_sub_left, hadj]
      have e2 : ⟪S l (ζ j) - ζ j, S l (ζ j) - ζ j⟫_ℂ = ⟪S l (ζ j) - ζ j, S j (ζ l) - ζ l⟫_ℂ := by rw [← hζc j l]
      rw [e2, e, grd_apply, map_sub, map_sub, hcomm']
      congr 1; abel
    intro l
    exact sub_eq_zero.1 (zero_of_sum_inner Finset.univ (fun l => S l (ζ j) - ζ j) h0 l (Finset.mem_univ l))
  -- hence zero
  have hz : ∀ j, ζ j = 0 := fun j => by
    have h1 := hort (ζ j) (hζi j) j
    have h2 : ⟪ζ j, π j⟫_ℂ = 0 := by
      refine hclos (P := fun v => ⟪ζ j, v j⟫_ℂ = 0) (isClosed_eq (continuous_const.inner (hev j)) continuous_const)
        (fun ψ => ?_) _ hmem
      have h3 : S' j (ζ j) = ζ j := by conv_lhs => rw [← hζi j j, hinv]
      rw [grd_apply, inner_sub_right, ← hadj, h3, sub_self]
    have h5 : ζ j = ξ j - π j := by rw [hζ]; rfl
    have h4 : ⟪ζ j, ζ j⟫_ℂ = 0 := by
      have : ⟪ζ j, ζ j⟫_ℂ = ⟪ζ j, ξ j - π j⟫_ℂ := by rw [← h5]
      rw [this, inner_sub_right, h1, h2, sub_zero]
    exact inner_self_eq_zero.1 h4
  have : ζ = 0 := by ext j; exact hz j
  rw [hζ, sub_eq_zero] at this
  rw [this]; exact hmem

end

end Anderson3D.Diffu
