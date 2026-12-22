import Anderson3D.GapALegalFormSite
import Anderson3D.GapALegalRowTail

/-!
# Part A, O1/O2: deletion records away from the edited sites

* `FarStep`: one deletion step that changes the sites of `Z`, with exponential decay of the inverse
  before the step.  `FarStep.massK_change`: every entry of the change of the kernel is bounded by
  `4 κ² e_Z(x) e_Z(y)`, where `e_Z(x) = ∑_{z ∈ Z} exp(-ν dist(x, z))`.
* `FarStep.recordJ_le`: the same for the deletion record.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapALegal.MassState
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

/-! ### The inverse of a pivot block -/

section Pivot

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Pivot blocks of a shifted-ball kernel have an inverse of norm at most `1 / (2 (1 - ρ))`. -/
theorem pivot_inv_entry {K : Matrix Ω Ω ℂ} {ρ : ℝ} (hρ1 : ρ < 1) (hB : Ball K ρ) (V : Finset Ω)
    (u v : {a // a ∈ V}) : ‖(1 - pivotBlock V K)⁻¹ u v‖ ≤ (2 * (1 - ρ))⁻¹ := by
  have hu := pivot_isUnit hρ1 hB V
  let g : {a // a ∈ V} → ℂ := Pi.single v 1
  let w : {a // a ∈ V} → ℂ := (1 - pivotBlock V K)⁻¹ *ᵥ g
  let w' : Ω → ℂ := fun i => if h : i ∈ V then w ⟨i, h⟩ else 0
  have hw : (1 - pivotBlock V K) *ᵥ w = g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hK : ∀ i (hi : i ∈ V), (K *ᵥ w') i = (pivotBlock V K *ᵥ w) ⟨i, hi⟩ := by
    intro i hi
    simp only [Matrix.mulVec, dotProduct, pivotBlock]
    rw [← Finset.sum_subset (Finset.subset_univ V) (fun j _ hj => by simp [w', hj]),
      ← Finset.sum_coe_sort V]
    exact Finset.sum_congr rfl fun j _ => by simp [w', j.2]
  have hn : Traces.vecNormSq w' = Traces.vecNormSq w := by
    unfold Traces.vecNormSq
    rw [← Finset.sum_subset (Finset.subset_univ V) (fun j _ hj => by simp [w', hj]),
      ← Finset.sum_coe_sort V]
    exact Finset.sum_congr rfl fun j _ => by simp [w', j.2]
  have hB2 := (Traces.opNormLe_iff_sq _ hB.1).mp hB w'
  have hg : ∑ i, ‖g i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single v (fun i _ hi => by simp [g, hi]) (by simp)]; simp [g]
  -- `w = ½ (1 + K) w' + ½ g` on `V`
  have hdec : ∀ i : {a // a ∈ V}, w i = ((((1 : ℂ) / 2) • (1 + K)) *ᵥ w') i.1 + (1 / 2) * g i := by
    intro i
    have h1 := congrFun hw i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h1
    rw [half_shift_mulVec, hK i.1 i.2, show w' i.1 = w i by simp [w', i.2], ← h1]; ring
  set h : {a // a ∈ V} → ℂ := fun i => ((((1 : ℂ) / 2) • (1 + K)) *ᵥ w') i.1 with hh
  have hh2 : ∑ i, ‖h i‖ ^ 2 ≤ ρ ^ 2 * Traces.vecNormSq w := by
    rw [← hn]
    refine le_trans ?_ hB2
    unfold Traces.vecNormSq
    rw [Finset.sum_coe_sort V (fun i => ‖((((1 : ℂ) / 2) • (1 + K)) *ᵥ w') i‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) fun _ _ _ => sq_nonneg _
  -- `|w|² ≤ (ρ |w| + ½)²`
  set W := Real.sqrt (Traces.vecNormSq w) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hWsq : W ^ 2 = Traces.vecNormSq w := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcs : (∑ i, ‖h i‖ * ‖g i‖) ≤ ρ * W := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖h i‖) (fun i => ‖g i‖)
    rw [hg, mul_one] at h1
    refine le_of_sq_le_sq ?_ (mul_nonneg hB.1 hW0)
    rw [mul_pow, hWsq]; exact h1.trans hh2
  have hmain : W ^ 2 ≤ (ρ * W + 1 / 2) ^ 2 := by
    have h1 : W ^ 2 ≤ ∑ i, (‖h i‖ ^ 2 + ‖h i‖ * ‖g i‖ + 1 / 4 * ‖g i‖ ^ 2) := by
      rw [hWsq]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hdec i]
      have h2 := norm_add_le (h i) (1 / 2 * g i)
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      refine h3.trans (le_of_eq (by ring))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hg] at h1
    have h2 : (ρ * W + 1 / 2) ^ 2 = ρ ^ 2 * W ^ 2 + ρ * W + 1 / 4 := by ring
    rw [h2, hWsq]
    rw [hWsq] at h1
    linarith
  have hWle : W ≤ (2 * (1 - ρ))⁻¹ := by
    have h1 := abs_le_of_sq_le_sq hmain (by have := mul_nonneg hB.1 hW0; linarith)
    have h1' := (le_abs_self W).trans h1
    have h2 : 0 < 2 * (1 - ρ) := by linarith
    rw [← one_div, le_div_iff₀ h2]; linarith
  have hent : (1 - pivotBlock V K)⁻¹ u v = w u := by simp [w, g]
  rw [hent]
  refine le_trans ?_ hWle
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ u)

end Pivot

/-! ### One deletion step -/

variable {L : ℕ} [NeZero L]

/-- Constants of the far estimate: prefactor `g` and rate `ν` of the inverse, diagonal change `B_D`,
passive cap `A_out`, coordinate caps `C_A`, `C_ρ`, cap `ρ` of the kernel. -/
structure FarConst where
  g : ℝ
  ν : ℝ
  B_D : ℝ
  A_out : ℝ
  C_A : ℝ
  C_ρ : ℝ
  ρ : ℝ
  g_nn : 0 ≤ g
  ν_pos : 0 < ν
  B_nn : 0 ≤ B_D
  A_nn : 0 ≤ A_out
  C_A_nn : 0 ≤ C_A
  C_ρ_nn : 0 ≤ C_ρ
  ρ_lt : ρ < 1

namespace FarConst

variable (c : FarConst)

/-- Change of the inverse. -/
def cG : ℝ := (c.B_D + c.B_D ^ 2 * c.A_out) * c.g ^ 2
/-- Cap of the kernel gauge before and after the step. -/
def κ : ℝ := c.C_A * (c.g + c.cG * (1 + Zsum c.ν ^ 2)) + c.C_ρ
/-- Constant of the record. -/
def cF : ℝ := 4 * c.κ ^ 2 + 4 * c.κ ^ 4 * (2 * (1 - c.ρ))⁻¹

lemma cG_nn : 0 ≤ c.cG := by
  have := c.B_nn; have := c.A_nn; unfold cG; positivity
lemma cap_nn : 0 ≤ c.g + c.cG * (1 + Zsum c.ν ^ 2) := by
  have := c.g_nn; have := c.cG_nn; positivity
lemma κ_nn : 0 ≤ c.κ := by
  have := c.cap_nn; have := c.C_A_nn; have := c.C_ρ_nn; unfold κ; positivity
lemma CAB_le : c.C_A * (c.g + c.cG * (1 + Zsum c.ν ^ 2)) ≤ c.κ := by
  unfold κ; linarith [c.C_ρ_nn]
lemma cF_nn : 0 ≤ c.cF := by
  have := c.κ_nn; have h : 0 < 1 - c.ρ := by linarith [c.ρ_lt]
  unfold cF; positivity

end FarConst

/-- One step that changes the sites of `Z` only. -/
structure FarStep (c : FarConst) (Z : Finset (Torus3D L)) (M M' : MassState L) : Prop where
  E_eq : M'.E = M.E
  t_eq : M'.t = M.t
  t_nn : 0 ≤ M.t
  t_le : M.t ≤ 1
  unit : IsUnit M.op.det
  unit' : IsUnit M'.op.det
  Z_act : Z ⊆ M.act
  act_sub : M'.act ⊆ M.act
  off : ∀ i, i ∉ Z → MassState.CoreEq (M'.site i) (M.site i) ∧ M'.mass i = M.mass i
  diag : ∀ i ∈ Z, ‖M'.diag i - M.diag i‖ ≤ c.B_D
  mid : ∀ a ∈ Z, ∀ b ∈ Z, ‖M'.res a b‖ ≤ c.A_out
  dec : ∀ x ∈ M.act, ∀ y ∈ M.act, ‖M.res x y‖ ≤ c.g * Real.exp (-(c.ν * dR x y))
  coord : ∀ i ∈ M.act, ‖M.A i‖ ≤ c.C_A ∧ ‖M.rho i‖ ≤ c.C_ρ
  coord' : ∀ i ∈ M'.act, ‖M'.A i‖ ≤ c.C_A ∧ ‖M'.rho i‖ ≤ c.C_ρ

lemma dR_self (x : Torus3D L) : dR x x = 0 := by
  unfold dR; rw [ResetGeom.torusL1Dist_self]; norm_num

lemma massWd_le (M : MassState L) (i : Torus3D L) :
    ‖massWd M i‖ ≤ ‖M.A i‖ * ‖M.res i i‖ + ‖M.rho i‖ := by
  unfold massWd
  split_ifs with h
  · rw [M.U_eq]; exact (norm_sub_le _ _).trans (by rw [norm_mul])
  · have : M.A i = ((M.site i).ℓ : ℂ) := by unfold MassState.A; rw [ite_eq_right h]
    rw [← this, norm_mul]; linarith [norm_nonneg (M.rho i)]

namespace FarStep

variable {c : FarConst} {Z : Finset (Torus3D L)} {M M' : MassState L} (h : FarStep c Z M M')
include h

/-- **Change of the inverse.** -/
theorem res_change {x y : Torus3D L} (hx : x ∈ M.act) (hy : y ∈ M.act) :
    ‖M'.res x y - M.res x y‖ ≤ c.cG * (expSum c.ν Z x * expSum c.ν Z y) := by
  have h1 := resolvent_change_le (H₁ := M.op) (G := M.res) (G' := M'.res)
    (D := fun i => M'.diag i - M.diag i) (S := Z) (op_mul_res h.unit)
    (by rw [← M.op_sub M' h.E_eq]; exact op_mul_res h.unit')
    (fun i hi => by rw [diag_congr h.t_eq (h.off i hi).1 (h.off i hi).2, sub_self]) c.B_nn h.diag
    c.A_nn h.mid x y
  refine h1.trans ?_
  have e1 : ∑ a ∈ Z, ‖M.res x a‖ ≤ c.g * expSum c.ν Z x := by
    unfold expSum; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => h.dec x hx a (h.Z_act ha)
  have e2 : ∑ b ∈ Z, ‖M.res b y‖ ≤ c.g * expSum c.ν Z y := by
    unfold expSum; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => by rw [dR_comm]; exact h.dec a (h.Z_act ha) y hy
  have hB : 0 ≤ c.B_D + c.B_D ^ 2 * c.A_out := by
    have := c.B_nn; have := c.A_nn; positivity
  calc _ ≤ (c.B_D + c.B_D ^ 2 * c.A_out) * ((c.g * expSum c.ν Z x) * (c.g * expSum c.ν Z y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg c.g_nn (expSum_nonneg _ _ _))) hB
    _ = _ := by unfold FarConst.cG; ring

lemma res_le {x y : Torus3D L} (hx : x ∈ M.act) (hy : y ∈ M.act) : ‖M.res x y‖ ≤ c.g := by
  refine (h.dec x hx y hy).trans (mul_le_of_le_one_right c.g_nn (Real.exp_le_one_iff.2 ?_))
  have := mul_nonneg c.ν_pos.le (dR_nonneg x y); linarith

/-- Common cap of the inverse before and after the step. -/
lemma res_cap {x y : Torus3D L} (hx : x ∈ M.act) (hy : y ∈ M.act) :
    ‖M.res x y‖ ≤ c.g + c.cG * (1 + Zsum c.ν ^ 2) ∧
      ‖M'.res x y‖ ≤ c.g + c.cG * (1 + Zsum c.ν ^ 2) := by
  have h1 := h.res_le hx hy
  have h2 := h.res_change hx hy
  have h3 := c.cG_nn
  have h4 : expSum c.ν Z x * expSum c.ν Z y ≤ Zsum c.ν ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (expSum_le_Zsum c.ν_pos _ _) (expSum_le_Zsum c.ν_pos _ _) (expSum_nonneg _ _ _)
      (Zsum_pos c.ν_pos).le
  have h5 := mul_le_mul_of_nonneg_left h4 h3
  have h6 := norm_sub_norm_le (M'.res x y) (M.res x y)
  have h7 : 0 ≤ c.cG * Zsum c.ν ^ 2 := mul_nonneg h3 (sq_nonneg _)
  constructor <;> linarith

lemma wd_le {x : Torus3D L} (hx : x ∈ M.act) : ‖massWd M x‖ ≤ c.κ := by
  refine (massWd_le M x).trans ?_
  unfold FarConst.κ
  exact add_le_add (mul_le_mul (h.coord x hx).1 (h.res_cap hx hx).1 (norm_nonneg _) c.C_A_nn)
    (h.coord x hx).2

lemma wd_le' {x : Torus3D L} (hx : x ∈ M'.act) : ‖massWd M' x‖ ≤ c.κ := by
  refine (massWd_le M' x).trans ?_
  unfold FarConst.κ
  have hx0 := h.act_sub hx
  exact add_le_add (mul_le_mul (h.coord' x hx).1 (h.res_cap hx0 hx0).2 (norm_nonneg _) c.C_A_nn)
    (h.coord' x hx).2

/-- Decay of the kernel. -/
theorem massK_le {x u : Torus3D L} (hx : x ∈ M.act) (hu : u ∈ M.act) :
    ‖massK M x u‖ ≤ c.κ ^ 2 * Real.exp (-(c.ν * dR x u)) := by
  have hκ := c.κ_nn
  unfold massK
  split_ifs with hxu
  · subst hxu
    rw [dR_self, mul_zero, neg_zero, Real.exp_zero, mul_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h.t_nn]
    have := pow_le_pow_left₀ (norm_nonneg _) (h.wd_le hx) 2
    exact (mul_le_of_le_one_left (sq_nonneg _) h.t_le).trans this
  · rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h.t_nn]
    have h1 := h.dec x hx u hu
    have h2 := (h.res_cap hx hu).1
    have hB := c.cap_nn
    have hCB := c.CAB_le
    have hgB : c.g ≤ c.g + c.cG * (1 + Zsum c.ν ^ 2) := by
      have := mul_nonneg c.cG_nn (by positivity : (0 : ℝ) ≤ 1 + Zsum c.ν ^ 2); linarith
    set B := c.g + c.cG * (1 + Zsum c.ν ^ 2) with hBdef
    set E := Real.exp (-(c.ν * dR x u))
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have h3 : ‖M.res x u‖ ^ 2 ≤ B * (B * E) := by
      rw [pow_two]
      exact mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_right hgB hE)) (norm_nonneg _) hB
    have hA := (h.coord x hx).1
    have hA' := (h.coord u hu).1
    have hCA := c.C_A_nn
    have ht0 := h.t_nn
    have ht1 := h.t_le
    calc M.t * ‖M.A x‖ * ‖M.res x u‖ ^ 2 * ‖M.A u‖ ≤ 1 * c.C_A * (B * (B * E)) * c.C_A := by
          gcongr
      _ = (c.C_A * B) ^ 2 * E := by ring
      _ ≤ c.κ ^ 2 * E :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hCA hB) hCB 2) hE

omit h in
lemma one_le_e {z : Torus3D L} (hz : z ∈ Z) : 1 ≤ expSum c.ν Z z := by
  have := single_le_expSum c.ν hz (i := z)
  rw [dR_self, mul_zero, neg_zero, Real.exp_zero] at this; exact this

/-- **Change of the kernel between survivors.** -/
theorem massK_change {x y : Torus3D L} (hx' : x ∈ M'.act) (hy' : y ∈ M'.act) :
    ‖massK M' x y - massK M x y‖ ≤ 4 * c.κ ^ 2 * (expSum c.ν Z x * expSum c.ν Z y) := by
  have hx := h.act_sub hx'
  have hy := h.act_sub hy'
  have hκ := c.κ_nn
  have hCA := c.C_A_nn
  have hex := expSum_nonneg c.ν Z x
  have hey := expSum_nonneg c.ν Z y
  have hee := mul_nonneg hex hey
  have hB := c.cap_nn
  have hCB := c.CAB_le
  obtain ⟨r1, r2⟩ := h.res_cap hx hy
  have hcG := c.cG_nn
  have hgB : c.g + c.cG ≤ c.g + c.cG * (1 + Zsum c.ν ^ 2) := by
    have := mul_nonneg hcG (sq_nonneg (Zsum c.ν)); linarith
  have hΔ := h.res_change hx hy
  set B := c.g + c.cG * (1 + Zsum c.ν ^ 2) with hBdef
  set ee := expSum c.ν Z x * expSum c.ν Z y with hee_def
  have ht := h.t_nn
  have ht1 := h.t_le
  by_cases hZ : x ∈ Z ∨ y ∈ Z
  · -- one of the sites is edited: both kernels are small
    have hE : Real.exp (-(c.ν * dR x y)) ≤ ee := by
      rcases hZ with hz | hz
      · rw [dR_comm]
        have h1 := single_le_expSum c.ν hz (i := y)
        calc _ ≤ expSum c.ν Z y := h1
          _ ≤ _ := le_mul_of_one_le_left hey (one_le_e hz)
      · have h1 := single_le_expSum c.ν hz (i := x)
        calc _ ≤ expSum c.ν Z x := h1
          _ ≤ _ := le_mul_of_one_le_right hex (one_le_e hz)
    have k1 : ‖massK M x y‖ ≤ c.κ ^ 2 * ee :=
      (h.massK_le hx hy).trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
    have k2 : ‖massK M' x y‖ ≤ c.κ ^ 2 * ee := by
      unfold massK
      split_ifs with hxy
      · subst hxy
        have hxZ : x ∈ Z := hZ.elim id id
        have h1ee : 1 ≤ ee := by
          have := one_le_e (c := c) hxZ
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ _ := mul_le_mul this this zero_le_one hex
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by rw [h.t_eq]; exact ht), h.t_eq]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (h.wd_le' hx') 2
        have h3 := (mul_le_of_le_one_left (sq_nonneg ‖massWd M' x‖) ht1).trans h2
        exact h3.trans (le_mul_of_one_le_right (sq_nonneg _) h1ee)
      · rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by rw [h.t_eq]; exact ht), h.t_eq]
        have h1 : ‖M'.res x y‖ ≤ B * ee := by
          have h2 := norm_sub_norm_le (M'.res x y) (M.res x y)
          have h3 := (h.dec x hx y hy).trans (mul_le_mul_of_nonneg_left hE c.g_nn)
          have h4 := mul_le_mul_of_nonneg_right hgB hee
          linarith
        have h3 : ‖M'.res x y‖ ^ 2 ≤ B * (B * ee) := by
          rw [pow_two]; exact mul_le_mul r2 h1 (norm_nonneg _) hB
        have hA := (h.coord' x hx').1
        have hA' := (h.coord' y hy').1
        calc M.t * ‖M'.A x‖ * ‖M'.res x y‖ ^ 2 * ‖M'.A y‖ ≤ 1 * c.C_A * (B * (B * ee)) * c.C_A := by
              gcongr
          _ = (c.C_A * B) ^ 2 * ee := by ring
          _ ≤ c.κ ^ 2 * ee :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hCA hB) hCB 2) hee
    have h0 := mul_nonneg (sq_nonneg c.κ) hee
    refine (norm_sub_le _ _).trans ?_
    linarith
  · rw [not_or] at hZ
    obtain ⟨cx, mx⟩ := h.off x hZ.1
    obtain ⟨cy, my⟩ := h.off y hZ.2
    have hAx := MassState.A_congr h.t_eq cx mx
    have hAy := MassState.A_congr h.t_eq cy my
    have hcG2 : c.C_A * (c.cG * ee) ≤ c.κ * ee := by
      have h1 : c.C_A * c.cG ≤ c.κ := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hCA) hCB
        linarith [c.g_nn]
      calc _ = c.C_A * c.cG * ee := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hee
    have h0 := mul_nonneg (sq_nonneg c.κ) hee
    have hfin : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ c.κ * ee → b ≤ 2 * c.κ →
        M.t * (a * b) ≤ 4 * c.κ ^ 2 * ee := fun a b ha hb h1 h2 => by
      have h3 := mul_le_mul h1 h2 hb (mul_nonneg hκ hee)
      have h4 := mul_le_of_le_one_left (mul_nonneg ha hb) ht1
      have h5 : c.κ * ee * (2 * c.κ) = 2 * (c.κ ^ 2 * ee) := by ring
      linarith
    unfold massK
    split_ifs with hxy
    · subst hxy
      have hwd : massWd M' x - massWd M x = M.A x * (M'.res x x - M.res x x) := by
        have hr := MassState.rho_congr cx
        unfold massWd
        rw [cx.1]
        split_ifs with hk
        · rw [M'.U_eq, M.U_eq, hAx, hr]; ring
        · have h1 : M.A x = ((M.site x).ℓ : ℂ) := by unfold MassState.A; rw [ite_eq_right hk]
          rw [cx.2.2.1, h1]; ring
      have e : (M'.t : ℂ) * massWd M' x ^ 2 - (M.t : ℂ) * massWd M x ^ 2 =
          (M.t : ℂ) * ((massWd M' x - massWd M x) * (massWd M' x + massWd M x)) := by
        rw [h.t_eq]; ring
      rw [e, hwd, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
      exact hfin _ _ (by positivity) (norm_nonneg _)
        ((mul_le_mul (h.coord x hx).1 hΔ (norm_nonneg _) hCA).trans hcG2)
        ((norm_add_le _ _).trans (by linarith [h.wd_le hx, h.wd_le' hx']))
    · have e : (M'.t : ℂ) * M'.A x * M'.res x y ^ 2 * M'.A y - (M.t : ℂ) * M.A x * M.res x y ^ 2 * M.A y =
          (M.t : ℂ) * ((M.A x * (M'.res x y - M.res x y)) * (M.A y * (M'.res x y + M.res x y))) := by
        rw [h.t_eq, hAx, hAy]; ring
      rw [e, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
      refine hfin _ _ (by positivity) (by positivity)
        ((mul_le_mul (h.coord x hx).1 hΔ (norm_nonneg _) hCA).trans hcG2) ?_
      have h5 := (norm_add_le (M'.res x y) (M.res x y)).trans (add_le_add r2 r1)
      have h6 := mul_le_mul (h.coord y hy).1 h5 (norm_nonneg _) hCA
      linarith

end FarStep

/-! ### Entries of the record -/

section Ports

variable {A₀ : Finset (Torus3D L)} {w q : ℝ}

omit [NeZero L] in
lemma rootMu_le (hw : w ≤ 1) (hq : q ≤ 1) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :
    ‖rootMu w q p‖ ≤ 1 := by
  unfold rootMu
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_one.2 ?_
  rcases p with p | p
  · exact hw
  · exact hq

omit [NeZero L] in
/-- A sum over ports with their sites in `Z`. -/
lemma sum_ports_le {V : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀})} {Z : Finset (Torus3D L)}
    (hV : ∀ v ∈ V, portSiteOf v ∈ Z) {f : Torus3D L → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ v ∈ V, f (portSiteOf v) ≤ 2 * ∑ z ∈ Z, f z := by
  classical
  have h1 : ∑ v ∈ V, f (portSiteOf v) ≤
      ∑ v : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, if portSiteOf v ∈ Z then f (portSiteOf v) else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, hV v hv⟩)
      fun _ _ _ => hf _
  have h2 : ∑ i : {i // i ∈ A₀}, (if i.1 ∈ Z then f i.1 else 0) ≤ ∑ z ∈ Z, f z := by
    rw [Finset.sum_coe_sort A₀ (fun i => if i ∈ Z then f i else 0), ← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.1 hv).2)
      fun _ _ _ => hf _
  refine h1.trans ?_
  rw [Fintype.sum_sum_type, two_mul]
  exact add_le_add h2 h2

/-- **Every entry of the deletion record is exponentially small away from the edited sites.** -/
theorem FarStep.recordJ_le {c : FarConst} {Z : Finset (Torus3D L)} {M M' : MassState L}
    (h : FarStep c Z M M') (hw : w ≤ 1) (hq : q ≤ 1) (hB : Ball (portK A₀ w q M) c.ρ)
    (hS : portAlive A₀ M' ⊆ portAlive A₀ M) (p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :
    ‖recordJ (portAlive A₀ M') (portAlive A₀ M \ portAlive A₀ M') (portK A₀ w q M) (portK A₀ w q M') p p'‖ ≤
      c.cF * (expSum c.ν Z (portSiteOf p) * expSum c.ν Z (portSiteOf p')) := by
  have hex := expSum_nonneg c.ν Z (portSiteOf p)
  have hey := expSum_nonneg c.ν Z (portSiteOf p')
  have hκ := c.κ_nn
  have hr : ∀ p, ‖rootMu (A₀ := A₀) w q p‖ ≤ 1 := rootMu_le hw hq
  set V := portAlive A₀ M \ portAlive A₀ M' with hVdef
  have hVZ : ∀ v ∈ V, portSiteOf v ∈ Z := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    by_contra hz
    obtain ⟨g1, g2⟩ := h.off _ hz
    refine h2 (mem_portAlive.2 ?_)
    have h3 := mem_portAlive.1 h1
    have ha := (MassState.act_iff_of_core g1).2 (alive_act h1)
    rcases v with v | v
    · exact ⟨ha, g2.trans h3.2⟩
    · exact ha
  have hK : ∀ a ∈ portAlive A₀ M, ∀ b ∈ portAlive A₀ M,
      ‖portK A₀ w q M a b‖ ≤ c.κ ^ 2 * Real.exp (-(c.ν * dR (portSiteOf a) (portSiteOf b))) :=
    fun a ha b hb => by
      unfold portK
      rw [Matrix.of_apply, ite_eq_left ⟨ha, hb⟩, norm_mul, norm_mul]
      have h1 := mul_le_mul (hr a) (hr b) (norm_nonneg _) zero_le_one
      have h2 := h.massK_le (alive_act ha) (alive_act hb)
      rw [one_mul] at h1
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
  by_cases hp : p ∈ portAlive A₀ M' ∧ p' ∈ portAlive A₀ M'
  swap
  · unfold recordJ; rw [ite_eq_right hp, norm_zero]
    exact mul_nonneg c.cF_nn (mul_nonneg hex hey)
  have hp0 := hS hp.1
  have hp0' := hS hp.2
  have e1 : ‖portK A₀ w q M' p p' - portK A₀ w q M p p'‖ ≤
      4 * c.κ ^ 2 * (expSum c.ν Z (portSiteOf p) * expSum c.ν Z (portSiteOf p')) := by
    unfold portK
    rw [Matrix.of_apply, Matrix.of_apply, ite_eq_left hp, ite_eq_left ⟨hp0, hp0'⟩, ← mul_sub,
      norm_mul, norm_mul]
    have h1 := mul_le_mul (hr p) (hr p') (norm_nonneg _) zero_le_one
    rw [one_mul] at h1
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
      (h.massK_change (alive_act hp.1) (alive_act hp.2))
  have hρ : 0 < 2 * (1 - c.ρ) := by linarith [c.ρ_lt]
  have s1 : ∑ u : {v // v ∈ V}, ‖portK A₀ w q M p u.1‖ ≤ c.κ ^ 2 * (2 * expSum c.ν Z (portSiteOf p)) := by
    rw [Finset.sum_coe_sort V (fun u => ‖portK A₀ w q M p u‖)]
    refine (Finset.sum_le_sum fun u hu => hK p hp0 u (Finset.mem_sdiff.1 hu).1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_ports_le (V := V) hVZ
      (f := fun z => Real.exp (-(c.ν * dR (portSiteOf p) z))) fun _ => (Real.exp_pos _).le)
        (sq_nonneg _)
  have s2 : ∑ v : {v // v ∈ V}, ‖portK A₀ w q M v.1 p'‖ ≤ c.κ ^ 2 * (2 * expSum c.ν Z (portSiteOf p')) := by
    rw [Finset.sum_coe_sort V (fun u => ‖portK A₀ w q M u p'‖)]
    have h1 : ∀ u ∈ V, ‖portK A₀ w q M u p'‖ ≤
        c.κ ^ 2 * Real.exp (-(c.ν * dR (portSiteOf p') (portSiteOf u))) := fun u hu => by
      rw [dR_comm]; exact hK u (Finset.mem_sdiff.1 hu).1 p' hp0'
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_ports_le (V := V) hVZ
      (f := fun z => Real.exp (-(c.ν * dR (portSiteOf p') z))) fun _ => (Real.exp_pos _).le)
        (sq_nonneg _)
  have e2 : ‖∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, portK A₀ w q M p u.1 *
      (1 - pivotBlock V (portK A₀ w q M))⁻¹ u v * portK A₀ w q M v.1 p'‖ ≤
        4 * c.κ ^ 4 * (2 * (1 - c.ρ))⁻¹ * (expSum c.ν Z (portSiteOf p) * expSum c.ν Z (portSiteOf p')) := by
    have h1 : ∀ u v : {v // v ∈ V}, ‖portK A₀ w q M p u.1 * (1 - pivotBlock V (portK A₀ w q M))⁻¹ u v *
        portK A₀ w q M v.1 p'‖ ≤ (2 * (1 - c.ρ))⁻¹ * (‖portK A₀ w q M p u.1‖ * ‖portK A₀ w q M v.1 p'‖) :=
      fun u v => by
        rw [norm_mul, norm_mul]
        have h2 := pivot_inv_entry c.ρ_lt hB V u v
        have h3 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg (norm_nonneg (portK A₀ w q M p u.1)) (norm_nonneg (portK A₀ w q M v.1 p')))
        linarith
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun v _ => h1 u v)).trans ?_)
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have h4 := mul_le_mul s1 s2 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hex))
    have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hρ.le)
    refine h5.trans (le_of_eq (by ring))
  unfold recordJ
  rw [ite_eq_left hp]
  refine (norm_sub_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
  unfold FarConst.cF; ring

end Ports

end

end Anderson3D.GapALegalForm
