import Anderson3D.DiffuIter
import Anderson3D.DiffuMin

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: the fixed-stage functional in terms of the marks

`grad_lower`, `grad_upper`: the Dirichlet form of the fixed stage against its truncation to displacements in a finite
set `F`, written with the marks. The truncation costs a relative error, by the extension theorem and the tail of the
Green matrix.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

/-- Properties of the record at a fixed stage and of its marks, for one environment array. -/
structure MarkRec {Env : Type*} [TopologicalSpace Env] [AddAction Site3D Env] {L : ℕ} (rs : StageRec L) (X : Torus3D L → Env)
    (mD mA md : C(Env, ℝ)) (mg : Site3D → C(Env, ℂ)) (c C : ℝ) : Prop where
  equivar : ∀ x (w : Site3D), X (x + projTorus L w) = w +ᵥ X x
  D : ∀ x, mD (X x) = if x ∈ rs.D then 1 else 0
  A : ∀ x, mA (X x) = rs.a x
  d : ∀ x, md (X x) = rs.d x
  g : ∀ x w, mg w (X x) = if Canon L w then rs.g x (x + projTorus L w) else 0
  supp : ∀ x, x ∉ rs.D → rs.a x = 0 ∧ rs.d x = 0
  bounds : ∀ x ∈ rs.D, c ≤ rs.a x ∧ rs.a x ≤ C ∧ c ≤ rs.d x ∧ rs.d x ≤ C

section

variable {Env : Type*} [TopologicalSpace Env] [AddAction Site3D Env] [ContinuousConstVAdd Site3D Env]

/-- Conductance marks `τ² d(0) d(u) |g(0,u)|²`. -/
def cM (τ : ℝ) (md : C(Env, ℝ)) (mg : Site3D → C(Env, ℂ)) (u : Site3D) : C(Env, ℝ) :=
  ⟨fun y => τ ^ 2 * md y * md (u +ᵥ y) * ‖mg u y‖ ^ 2, by fun_prop⟩

/-- Mark of `p = d / a`. -/
def pM (c : ℝ) (hc : 0 < c) (mA md : C(Env, ℝ)) : C(Env, ℝ) :=
  ⟨fun y => md y / max (mA y) c, by
    refine md.continuous.div (mA.continuous.max continuous_const) fun y => ?_
    exact (hc.trans_le (le_max_right _ _)).ne'⟩

variable {L : ℕ} [NeZero L] {rs : StageRec L} {X : Torus3D L → Env} {mD mA md : C(Env, ℝ)} {mg : Site3D → C(Env, ℂ)} {c C : ℝ}

/-- Truncated gradient energy. -/
def GF' (T : ℝ) (X : Torus3D L → Env) (F : Finset Site3D) (cm : Site3D → C(Env, ℝ)) (v : Torus3D L → ℂ) : ℝ :=
  ∑ u ∈ F, avg L (fun x => ‖(wt cm u (X x) : ℂ) * ((((√T)⁻¹ : ℝ) : ℂ) * (v (x + projTorus L u) - v x))‖ ^ 2)

/-- Energy of one bond. -/
def bond (rs : StageRec L) (ts T : ℝ) (v : Torus3D L → ℂ) (x l : Torus3D L) : ℝ :=
  1 / 2 * (ts ^ 2 / T * rs.d x * rs.d l * ‖rs.g x l‖ ^ 2) * ‖v l - v x‖ ^ 2

namespace MarkRec

variable (h : MarkRec rs X mD mA md mg c C)
include h

lemma pM_eq (hc : 0 < c) (x : Torus3D L) : pM c hc mA md (X x) = rs.p x := by
  change md (X x) / max (mA (X x)) c = _
  rw [h.A, h.d, StageRec.p]
  by_cases hx : x ∈ rs.D
  · rw [max_eq_left (h.bounds x hx).1]
  · rw [(h.supp x hx).2, zero_div, zero_div]

lemma d_nn (hc : 0 < c) (x : Torus3D L) : 0 ≤ rs.d x := by
  by_cases hx : x ∈ rs.D
  · exact hc.le.trans (h.bounds x hx).2.2.1
  · rw [(h.supp x hx).2]

lemma d_le (hC : 0 < C) (x : Torus3D L) : rs.d x ≤ C := by
  by_cases hx : x ∈ rs.D
  · exact (h.bounds x hx).2.2.2
  · rw [(h.supp x hx).2]; exact hC.le

/-- One bond in terms of the marks. -/
lemma bond_eq (hc : 0 < c) {τ ts T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (v : Torus3D L → ℂ) (u : Site3D) (x : Torus3D L) :
    (ts / τ) ^ 2 * ‖(wt (cM τ md mg) u (X x) : ℂ) * ((((√T)⁻¹ : ℝ) : ℂ) * (v (x + projTorus L u) - v x))‖ ^ 2 =
      if Canon L u then bond rs ts T v x (x + projTorus L u) else 0 := by
  have h1 : (wt (cM τ md mg) u (X x)) ^ 2 = τ ^ 2 * rs.d x * rs.d (x + projTorus L u) *
      (if Canon L u then ‖rs.g x (x + projTorus L u)‖ ^ 2 else 0) / 2 := by
    change √(τ ^ 2 * md (X x) * md (u +ᵥ X x) * ‖mg u (X x)‖ ^ 2 / 2) ^ 2 = _
    rw [← h.equivar, h.d, h.d, h.g]
    have a1 := h.d_nn hc x
    have a2 := h.d_nn hc (x + projTorus L u)
    rw [Real.sq_sqrt (by positivity)]
    split_ifs <;> simp
  rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    h1, inv_pow, Real.sq_sqrt hT.le]
  split_ifs
  · rw [bond]; field_simp
  · simp

omit h in
lemma bond_nonneg {ts T : ℝ} (hT : 0 < T) (hd : ∀ x, 0 ≤ rs.d x) (v : Torus3D L → ℂ) (x l : Torus3D L) : 0 ≤ bond rs ts T v x l := by
  have := hd x; have := hd l; unfold bond; positivity

omit h in
/-- The form of the fixed stage as a sum over displacements. -/
lemma dir_bond {ts T : ℝ} (hts : 0 < ts) (hT : 0 < T) (v : Torus3D L → ℂ) :
    (T / ts)⁻¹ * rs.dir ts v = ∑ u : Torus3D L, ∑ x, bond rs ts T v x (x + u) := by
  rw [Finset.sum_comm, StageRec.dir, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∑ u, bond rs ts T v x (x + u) = ∑ l, bond rs ts T v x l := Equiv.sum_comp (Equiv.addLeft x) fun l => bond rs ts T v x l
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [bond, norm_sub_rev (v x)]; field_simp

omit h in
lemma avg_mul_vol (f : Torus3D L → ℝ) : (L : ℝ) ^ 3 * avg L f = ∑ x, f x := by
  have : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  rw [avg, ← mul_assoc, mul_inv_cancel₀ this.ne', one_mul]

lemma GF_eq (hc : 0 < c) {τ ts T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (F : Finset Site3D) (v : Torus3D L → ℂ) :
    (ts / τ) ^ 2 * ((L : ℝ) ^ 3 * GF' T X F (cM τ md mg) v) =
      ∑ u ∈ (Finset.univ : Finset (Torus3D L)).filter (fun u => torusRep L u ∈ F), ∑ x, bond rs ts T v x (x + u) := by
  classical
  rw [GF', Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ u ∈ F, (ts / τ) ^ 2 * ((L : ℝ) ^ 3 * avg L (fun x => ‖(wt (cM τ md mg) u (X x) : ℂ) * ((((√T)⁻¹ : ℝ) : ℂ) *
      (v (x + projTorus L u) - v x))‖ ^ 2)) = if Canon L u then ∑ x, bond rs ts T v x (x + projTorus L u) else 0 := fun u _ => by
    rw [avg_mul_vol, Finset.mul_sum, Finset.sum_congr rfl fun x _ => h.bond_eq hc hτ hT v u x]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun u => projTorus L u) (fun u => torusRep L u) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [show torusRep L (projTorus L u) = u from hu2]; exact hu1
  · intro u hu
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).2, ?_⟩
    unfold Canon; rw [projTorus_torusRep]
  · intro u hu; exact (Finset.mem_filter.1 hu).2
  · intro u _; exact projTorus_torusRep L u
  · intro u _; rfl

lemma grad_lower (hc : 0 < c) {τ ts T : ℝ} (hτ : 0 < τ) (hts : 0 < ts) (hT : 0 < T) (F : Finset Site3D) (v : Torus3D L → ℂ) :
    (ts / τ) ^ 2 * ((L : ℝ) ^ 3 * GF' T X F (cM τ md mg) v) ≤ (T / ts)⁻¹ * rs.dir ts v := by
  rw [h.GF_eq hc hτ hT, dir_bond hts hT]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => Finset.sum_nonneg fun x _ =>
    bond_nonneg hT (h.d_nn hc) v x _

lemma grad_upper (hc : 0 < c) (hC : 0 < C) {τ ts T : ℝ} (hτ : 0 < τ) (hts : 0 < ts) (hT : 0 < T) {F : Finset Site3D} {b : Site3D → ℝ} {δ : ℝ}
    (hb : ∀ w y, ‖mg w y‖ ^ 2 ≤ b w) (hF : ∀ G : Finset Site3D, Disjoint G F → ∑ w ∈ G, siteNorm w ^ 2 * b w ≤ δ)
    {v k : Torus3D L → ℂ} (hk : ∀ x ∈ rs.D, k x = v x) {K : ℝ} (hK : torusGradNormSq L k ≤ K * rs.dir ts v) :
    (1 - ts * C ^ 2 * δ * K / 2) * ((T / ts)⁻¹ * rs.dir ts v) ≤ (ts / τ) ^ 2 * ((L : ℝ) ^ 3 * GF' T X F (cM τ md mg) v) := by
  classical
  have h1 := dir_bond (rs := rs) hts hT v
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Torus3D L => torusRep L u ∈ F), ← h.GF_eq hc hτ hT] at h1
  have h2 : ∑ u ∈ (Finset.univ : Finset (Torus3D L)).filter (fun u => ¬ torusRep L u ∈ F), ∑ x, bond rs ts T v x (x + u) ≤
      ts * C ^ 2 * δ * K / 2 * ((T / ts)⁻¹ * rs.dir ts v) := by
    have h3 : ∀ u : Torus3D L, ∑ x, bond rs ts T v x (x + u) ≤
        1 / 2 * (ts ^ 2 / T * C ^ 2) * torusGradNormSq L k * (siteNorm (torusRep L u) ^ 2 * b (torusRep L u)) := fun u => by
      have h4 : ∀ x, bond rs ts T v x (x + u) ≤ 1 / 2 * (ts ^ 2 / T * C ^ 2) * b (torusRep L u) * ‖k (x + projTorus L (torusRep L u)) - k x‖ ^ 2 := fun x => by
        rw [projTorus_torusRep]
        have hb0 : 0 ≤ b (torusRep L u) := (sq_nonneg _).trans (hb _ (X x))
        by_cases hx : x ∈ rs.D
        · by_cases hl : x + u ∈ rs.D
          · have hg : ‖rs.g x (x + u)‖ ^ 2 ≤ b (torusRep L u) := by
              have := hb (torusRep L u) (X x)
              rwa [h.g, ite_eq_left (by unfold Canon; rw [projTorus_torusRep]), projTorus_torusRep] at this
            rw [bond, hk x hx, hk _ hl]
            have a1 := h.d_nn hc x
            have a2 := h.d_nn hc (x + u)
            have a3 := h.d_le hC x
            have a4 := h.d_le hC (x + u)
            have a5 : rs.d x * rs.d (x + u) ≤ C ^ 2 := by rw [sq]; exact mul_le_mul a3 a4 a2 hC.le
            have a6 : rs.d x * rs.d (x + u) * ‖rs.g x (x + u)‖ ^ 2 ≤ C ^ 2 * b (torusRep L u) := mul_le_mul a5 hg (sq_nonneg _) (sq_nonneg _)
            have a7 : 0 ≤ ts ^ 2 / T := by positivity
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have := mul_le_mul_of_nonneg_left a6 a7
            linarith
          · rw [bond, (h.supp _ hl).2]; simp; positivity
        · rw [bond, (h.supp x hx).2]; simp; positivity
      have hb0 : 0 ≤ b (torusRep L u) := (sq_nonneg _).trans (hb _ (X 0))
      refine (Finset.sum_le_sum fun x _ => h4 x).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ 1 / 2 * (ts ^ 2 / T * C ^ 2) * b (torusRep L u) * (siteNorm (torusRep L u) ^ 2 * torusGradNormSq L k) :=
            mul_le_mul_of_nonneg_left (sum_shift_le k _) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun u _ => h3 u).trans ?_
    rw [← Finset.mul_sum]
    have h5 : ∑ u ∈ (Finset.univ : Finset (Torus3D L)).filter (fun u => ¬ torusRep L u ∈ F), siteNorm (torusRep L u) ^ 2 * b (torusRep L u) ≤ δ := by
      rw [← Finset.sum_image (f := fun w => siteNorm w ^ 2 * b w) (g := torusRep L) fun a _ a' _ haa => torusRep_injective L haa]
      refine hF _ (Finset.disjoint_left.2 fun w hw => ?_)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
      exact (Finset.mem_filter.1 hu).2
    have hG := GapALegalForm.grad_nonneg k
    calc _ ≤ 1 / 2 * (ts ^ 2 / T * C ^ 2) * (K * rs.dir ts v) * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) h5
            (Finset.sum_nonneg fun u _ => mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (hb _ (X 0)))) (mul_nonneg (by positivity) (hG.trans hK))
      _ = _ := by field_simp
  linarith

end MarkRec

end

end

end Anderson3D.Diffu
