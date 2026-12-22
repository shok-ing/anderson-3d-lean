import Anderson3D.GapALegalRowTail

/-!
# Part A, O3: what one committed tile does to every row

`RowStep` is the data a committed successful tile provides: the touched set `S`,
the change of the diagonal there, the passive bound on the touched block, coordinate bounds at the
touched survivors, and the net increases of the records at the tested rows (`i ∈ Q`) and tested
pairs (`i, j ∈ Q`) only. Nothing is assumed at rows outside `Q`.

The four `*_remote` theorems bound the changes at every row that the tile does not touch by
`K * expSum ν S i`, `expSum ν S i = ∑_{a ∈ S} exp(-ν dist(i,a))`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

/-- Constants of a sweep: damping floor `c ≤ m_i t Im r_i`, metric defect `b`, coordinate caps
`‖A_i‖ ≤ M_A`, `‖ρ_i‖ ≤ C_ρ`, diagonal change `B_D`, passive bound `A_out`, number `N` and diameter
`Δ` of the sites touched by one tile. -/
structure RowConst where
  t : ℝ
  c : ℝ
  b : ℝ
  M_A : ℝ
  C_ρ : ℝ
  B_D : ℝ
  A_out : ℝ
  N : ℝ
  Δ : ℝ
  ht : 0 < t
  hc : 0 < c
  hc12 : c ≤ 12
  hMA : 0 ≤ M_A
  hCρ : 0 ≤ C_ρ
  hBD : 0 ≤ B_D
  hAout : 0 ≤ A_out
  hN : 0 ≤ N
  hΔ : 0 ≤ Δ

namespace RowConst

variable (K : RowConst)

/-- Plain bound of the inverse between surviving sites. -/
def g₀ : ℝ := 2 / K.c
/-- Prefactor of the exponential bound. -/
def g : ℝ := 2 / K.c * Real.exp (K.c / 24 * K.b)
/-- Half of the decay rate. -/
def ν : ℝ := K.c / 96
/-- Norm of the effective vertex `D - D G' D`. -/
def B : ℝ := K.B_D + K.B_D ^ 2 * K.A_out
/-- Crude bound of the lag of any surviving site. -/
def V : ℝ := K.M_A * K.g₀ + K.C_ρ
/-- Constant of the lag tail. -/
def KU : ℝ := K.M_A * (K.B * K.g ^ 2 * Zsum K.ν)
/-- Constant of the fourth-sum tail. -/
def KH : ℝ := K.t ^ 2 * K.M_A ^ 4 * K.g₀ ^ 3 * (4 * (K.B * K.g ^ 2) * (K.N * Zsum K.ν) + K.g)
/-- Constant of the weighted-defect tail. -/
def KS : ℝ := K.t * K.M_A ^ 2 * (2 * K.g₀ * K.V ^ 2 * (K.B * K.g ^ 2) * (K.N * Zsum K.ν) +
  2 * K.V * K.g₀ * K.g * K.KU * Zsum K.ν + K.V ^ 2 * K.g₀ * K.g)
/-- Constant of the weighted pair tail. -/
def KW : ℝ := K.M_A * ((1 + 1 / K.ν) * K.g +
  K.B * K.g ^ 2 * ((1 + K.Δ) * (1 + 1 / K.ν) ^ 2 * Zsum K.ν))

lemma g₀_pos : 0 < K.g₀ := div_pos two_pos K.hc
lemma g_pos : 0 < K.g := mul_pos K.g₀_pos (Real.exp_pos _)
lemma ν_pos : 0 < K.ν := div_pos K.hc (by norm_num)
lemma Z_pos : 0 < Zsum K.ν := Zsum_pos K.ν_pos
lemma B_nonneg : 0 ≤ K.B := add_nonneg K.hBD (mul_nonneg (sq_nonneg _) K.hAout)
lemma Bg_nonneg : 0 ≤ K.B * K.g ^ 2 := mul_nonneg K.B_nonneg (sq_nonneg _)
lemma V_nonneg : 0 ≤ K.V := add_nonneg (mul_nonneg K.hMA K.g₀_pos.le) K.hCρ
lemma KU_nonneg : 0 ≤ K.KU := mul_nonneg K.hMA (mul_nonneg K.Bg_nonneg K.Z_pos.le)
lemma KH_nonneg : 0 ≤ K.KH := by
  have := K.g₀_pos; have := K.g_pos; have := K.Z_pos; have := K.Bg_nonneg; have := K.hN
  unfold KH; positivity
lemma KS_nonneg : 0 ≤ K.KS := by
  have := K.g₀_pos; have := K.g_pos; have := K.Z_pos; have := K.Bg_nonneg; have := K.hN
  have := K.V_nonneg; have := K.KU_nonneg; have := K.ht
  unfold KS; positivity
lemma KW_nonneg : 0 ≤ K.KW := by
  have := K.g_pos; have := K.Z_pos; have := K.Bg_nonneg; have := K.hΔ; have := K.ν_pos
  have := K.hMA
  unfold KW; positivity

end RowConst

variable {L : ℕ} [NeZero L]

/-- Coordinate caps at every surviving site. -/
def CoordOK (K : RowConst) (M : MassState L) : Prop :=
  ∀ i ∈ M.act, ‖M.A i‖ ≤ K.M_A ∧ ‖M.rho i‖ ≤ K.C_ρ ∧
    K.c ≤ M.mass i * M.t * (M.site i).rExact.im

/-- Spatial weight `(1 + dist_∞)^β`. -/
def wt (i j : Torus3D L) : ℝ := (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ Freedman.betaPar

lemma wt_nonneg (i j : Torus3D L) : 0 ≤ wt i j := by unfold wt; positivity

lemma wt_le (i j : Torus3D L) : wt i j ≤ 1 + dR i j := by
  have h0 : (0 : ℝ) ≤ (ResetGeom.torusLinfDist L i j : ℝ) := Nat.cast_nonneg _
  have h1 : (ResetGeom.torusLinfDist L i j : ℝ) ≤ dR i j := by
    unfold dR; exact_mod_cast torusLinfDist_le_torusL1Dist i j
  have hβ : Freedman.betaPar ≤ 1 := by unfold Freedman.betaPar; norm_num
  calc wt i j ≤ (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hβ
    _ ≤ _ := by rw [Real.rpow_one]; linarith

/-- **Per-tile success data** of a committed step `M → M'` with touched set `S` and tested region
`Q`. The four last fields are the NET increases over the whole tile at tested rows/pairs; `δU, δH,
δS, δW` are the outer allowances plus the conversion errors. -/
structure RowStep (K : RowConst) (M M' : MassState L) (S Q : Finset (Torus3D L))
    (δU δH δS δW : ℝ) : Prop where
  E_eq : M'.E = M.E
  t_eq : M'.t = M.t
  S_sub : S ⊆ Q
  S_act : S ⊆ M.act
  off : ∀ i, i ∉ S → MassState.CoreEq (M'.site i) (M.site i) ∧ M'.mass i = M.mass i
  diag_change : ∀ i ∈ S, ‖M'.diag i - M.diag i‖ ≤ K.B_D
  passive : ∀ a ∈ S, ∀ b ∈ S, ‖M'.res a b‖ ≤ K.A_out
  coord : ∀ i ∈ S, i ∈ M'.act → ‖M'.A i‖ ≤ K.M_A ∧ ‖M'.rho i‖ ≤ K.C_ρ ∧
    K.c ≤ M'.mass i * M'.t * (M'.site i).rExact.im
  card : (S.card : ℝ) ≤ K.N
  diam : ∀ a ∈ S, ∀ b ∈ S, dR a b ≤ K.Δ
  lag : ∀ i ∈ Q, i ∈ M'.act → ‖M'.U i‖ ≤ ‖M.U i‖ + δU
  fourth : ∀ i ∈ Q, i ∈ M'.act → M'.H4 i ≤ M.H4 i + δH
  defect : ∀ i ∈ Q, i ∈ M'.act → M'.S2 i ≤ M.S2 i + δS
  pair : ∀ i ∈ Q, ∀ j ∈ Q, i ∈ M'.act → j ∈ M'.act → i ≠ j →
    wt i j * M'.W i j ≤ wt i j * M.W i j + δW

namespace MassState

lemma W_sq (M : MassState L) (i j : Torus3D L) :
    M.W i j ^ 2 = ‖M.A i‖ * ‖M.res i j‖ ^ 2 * ‖M.A j‖ := by
  unfold W; rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]

lemma W_symm (hL : 3 ≤ L) (M : MassState L) (i j : Torus3D L) : M.W i j = M.W j i := by
  unfold W; rw [M.res_symm hL i j]; ring

lemma W_le {M : MassState L} {i j : Torus3D L} {m : ℝ} (hm : 0 ≤ m) (hi : ‖M.A i‖ ≤ m)
    (hj : ‖M.A j‖ ≤ m) : M.W i j ≤ m * ‖M.res i j‖ := by
  unfold W
  have h1 := Real.sqrt_le_sqrt hi
  have h2 := Real.sqrt_le_sqrt hj
  calc Real.sqrt ‖M.A i‖ * ‖M.res i j‖ * Real.sqrt ‖M.A j‖
      ≤ Real.sqrt m * ‖M.res i j‖ * Real.sqrt m :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (Real.sqrt_nonneg _)
          (by positivity)
    _ = (Real.sqrt m * Real.sqrt m) * ‖M.res i j‖ := by ring
    _ = m * ‖M.res i j‖ := by rw [Real.mul_self_sqrt hm]

lemma U_norm_le {K : RowConst} {M : MassState L} (hC : CoordOK K M)
    (hd : ∀ x ∈ M.act, ∀ y ∈ M.act, ‖M.res x y‖ ≤ K.g₀) {i : Torus3D L} (hi : i ∈ M.act) :
    ‖M.U i‖ ≤ K.V := by
  rw [U_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (mul_le_mul (hC i hi).1 (hd i hi i hi) (norm_nonneg _) K.hMA) (hC i hi).2.1

end MassState

namespace RowStep

variable {K : RowConst} {M M' : MassState L} {S Q : Finset (Torus3D L)} {δU δH δS δW : ℝ}

lemma act_sub (h : RowStep K M M' S Q δU δH δS δW) : M'.act ⊆ M.act := fun i hi => by
  by_cases hS : i ∈ S
  · exact h.S_act hS
  · exact (MassState.act_iff_of_core (h.off i hS).1).1 hi

lemma A_eq (h : RowStep K M M' S Q δU δH δS δW) {i : Torus3D L} (hi : i ∉ S) : M'.A i = M.A i :=
  MassState.A_congr h.t_eq (h.off i hi).1 (h.off i hi).2

/-- The coordinate caps propagate through the step. -/
lemma coordOK (h : RowStep K M M' S Q δU δH δS δW) (hC : CoordOK K M) : CoordOK K M' := by
  intro i hi
  by_cases hS : i ∈ S
  · exact h.coord i hS hi
  · obtain ⟨h1, h2, h3⟩ := hC i (h.act_sub hi)
    refine ⟨by rw [h.A_eq hS]; exact h1, by rw [MassState.rho_congr (h.off i hS).1]; exact h2, ?_⟩
    rw [(h.off i hS).2, h.t_eq, (h.off i hS).1.2.2.2]; exact h3

/-- **Change of the inverse between any two entering survivors.** -/
theorem res_change (h : RowStep K M M' S Q δU δH δS δW) (hU : IsUnit M.op.det)
    (hU' : IsUnit M'.op.det) (hd : M.Decay K.g₀ K.g (2 * K.ν)) {i j : Torus3D L}
    (hi : i ∈ M.act) (hj : j ∈ M.act) :
    ‖M'.res i j - M.res i j‖ ≤
      K.B * K.g ^ 2 * (expSum (2 * K.ν) S i * expSum (2 * K.ν) S j) := by
  have hG' : (M.op + Matrix.diagonal fun i => M'.diag i - M.diag i) * M'.res = 1 := by
    rw [← MassState.op_sub M M' h.E_eq]; exact MassState.op_mul_res hU'
  have h1 := resolvent_change_le (MassState.op_mul_res hU) hG'
    (fun i hi => by rw [MassState.diag_congr h.t_eq (h.off i hi).1 (h.off i hi).2, sub_self])
    K.hBD h.diag_change K.hAout h.passive i j
  have hi' : ∑ a ∈ S, ‖M.res i a‖ ≤ K.g * expSum (2 * K.ν) S i := by
    unfold expSum; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => (hd i hi a (h.S_act ha)).2
  have hj' : ∑ a ∈ S, ‖M.res a j‖ ≤ K.g * expSum (2 * K.ν) S j := by
    unfold expSum; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => by rw [dR_comm j a]; exact (hd a (h.S_act ha) j hj).2
  refine h1.trans ?_
  calc (K.B_D + K.B_D ^ 2 * K.A_out) * ((∑ a ∈ S, ‖M.res i a‖) * ∑ b ∈ S, ‖M.res b j‖)
      ≤ K.B * ((K.g * expSum (2 * K.ν) S i) * (K.g * expSum (2 * K.ν) S j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hi' hj' (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg K.g_pos.le (expSum_nonneg _ _ _))) K.B_nonneg
    _ = _ := by ring

/-- Sum over the columns of the three kinds of error terms. -/
lemma sum_errors_le (K : RowConst) (S J : Finset (Torus3D L)) (hcard : (S.card : ℝ) ≤ K.N)
    (i : Torus3D L) {P₁ P₂ P₃ : ℝ} (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂) (h₃ : 0 ≤ P₃) :
    ∑ j ∈ J, (P₁ * (expSum K.ν S i * expSum K.ν S j) +
        P₂ * (Real.exp (-(2 * K.ν * dR i j)) * expSum (2 * K.ν) S j) +
        if j ∈ S then P₃ * Real.exp (-(K.ν * dR i j)) else 0) ≤
      (P₁ * (K.N * Zsum K.ν) + P₂ * Zsum K.ν + P₃) * expSum K.ν S i := by
  have hΦ := expSum_nonneg K.ν S i
  have e1 : ∑ j ∈ J, P₁ * (expSum K.ν S i * expSum K.ν S j) ≤
      P₁ * (K.N * Zsum K.ν) * expSum K.ν S i := by
    have hs := (sum_expSum_le K.ν_pos S J).trans (mul_le_mul_of_nonneg_right hcard K.Z_pos.le)
    calc _ = P₁ * expSum K.ν S i * ∑ j ∈ J, expSum K.ν S j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ P₁ * expSum K.ν S i * (K.N * Zsum K.ν) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have e2 : ∑ j ∈ J, P₂ * (Real.exp (-(2 * K.ν * dR i j)) * expSum (2 * K.ν) S j) ≤
      P₂ * Zsum K.ν * expSum K.ν S i := by
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_exp_mul_expSum_le K.ν_pos S J i) h₂
  have e3 : ∑ j ∈ J, (if j ∈ S then P₃ * Real.exp (-(K.ν * dR i j)) else 0) ≤
      P₃ * expSum K.ν S i := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ h₃
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.1 hj).2)
      fun _ _ _ => (Real.exp_pos _).le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

section Remote

variable (h : RowStep K M M' S Q δU δH δS δW) (hMt : M.t = K.t)
  (hU : IsUnit M.op.det) (hU' : IsUnit M'.op.det)
  (hd : M.Decay K.g₀ K.g (2 * K.ν)) (hd' : M'.Decay K.g₀ K.g (2 * K.ν))
  (hC : CoordOK K M) (hC' : CoordOK K M')
include h hU hU' hd

/-- Entry of the new inverse between an untouched row and any new survivor. -/
lemma res_new_le {i j : Torus3D L} (hi : i ∈ M'.act) (hj : j ∈ M'.act) :
    ‖M'.res i j‖ ≤ K.g * Real.exp (-(2 * K.ν * dR i j)) +
      K.B * K.g ^ 2 * (expSum (2 * K.ν) S i * expSum (2 * K.ν) S j) := by
  have h1 := h.res_change hU hU' hd (h.act_sub hi) (h.act_sub hj)
  have h2 := (hd i (h.act_sub hi) j (h.act_sub hj)).2
  have h3 := norm_sub_norm_le (M'.res i j) (M.res i j)
  unfold dR; linarith

include hC

/-- **Lag at an untouched row**. -/
theorem lag_diff_remote {i : Torus3D L} (hi : i ∈ M'.act) (hiS : i ∉ S) :
    ‖M'.U i - M.U i‖ ≤ K.KU * expSum (2 * K.ν) S i := by
  have hiM := h.act_sub hi
  have hG := h.res_change hU hU' hd hiM hiM
  have hE := expSum_nonneg (2 * K.ν) S i
  have hEZ : expSum (2 * K.ν) S i ≤ Zsum K.ν :=
    (expSum_mono (by linarith [K.ν_pos]) S i).trans (expSum_le_Zsum K.ν_pos S i)
  rw [MassState.U_eq, MassState.U_eq, h.A_eq hiS, MassState.rho_congr (h.off i hiS).1]
  rw [show M.A i * M'.res i i - M.rho i - (M.A i * M.res i i - M.rho i) =
    M.A i * (M'.res i i - M.res i i) by ring, norm_mul]
  calc ‖M.A i‖ * ‖M'.res i i - M.res i i‖
      ≤ K.M_A * (K.B * K.g ^ 2 * (Zsum K.ν * expSum (2 * K.ν) S i)) :=
        mul_le_mul (hC i hiM).1 (hG.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hEZ hE) K.Bg_nonneg)) (norm_nonneg _) K.hMA
    _ = _ := by unfold RowConst.KU; ring

theorem lag_remote {i : Torus3D L} (hi : i ∈ M'.act) (hiS : i ∉ S) :
    ‖M'.U i‖ ≤ ‖M.U i‖ + K.KU * expSum K.ν S i := by
  have h1 := h.lag_diff_remote hU hU' hd hC hi hiS
  have h2 := mul_le_mul_of_nonneg_left (expSum_mono (by linarith [K.ν_pos] : K.ν ≤ 2 * K.ν) S i)
    K.KU_nonneg
  have h3 := norm_sub_norm_le (M'.U i) (M.U i)
  linarith

include hd' hC'

include hMt

omit hC in
/-- **Fourth sum at an untouched row**. -/
theorem fourth_remote {i : Torus3D L} (hi : i ∈ M'.act) (hiS : i ∉ S) :
    M'.H4 i ≤ M.H4 i + K.KH * expSum K.ν S i := by
  have hiM := h.act_sub hi
  have hg0 := K.g₀_pos
  have hBg := K.Bg_nonneg
  set Θ : ℝ := K.t ^ 2 * K.M_A ^ 4 * K.g₀ ^ 3 with hΘ
  have hΘ0 : 0 ≤ Θ := by have := K.hMA; positivity
  have hterm : ∀ (N : MassState L) (j : Torus3D L), (N.t * N.W i j ^ 2) ^ 2 =
      N.t ^ 2 * (‖N.A i‖ ^ 2 * ‖N.A j‖ ^ 2) * ‖N.res i j‖ ^ 4 := fun N j => by
    rw [N.W_sq]; ring
  have hsq : ∀ {x : ℝ}, 0 ≤ x → x ≤ K.M_A → x ^ 2 ≤ K.M_A ^ 2 := fun h0 h1 =>
    pow_le_pow_left₀ h0 h1 2
  have hpt : ∀ j ∈ M'.act, (if j = i then (0 : ℝ) else (M'.t * M'.W i j ^ 2) ^ 2) ≤
      (if j = i then 0 else (M.t * M.W i j ^ 2) ^ 2) +
      (4 * Θ * (K.B * K.g ^ 2) * (expSum K.ν S i * expSum K.ν S j) +
        0 * (Real.exp (-(2 * K.ν * dR i j)) * expSum (2 * K.ν) S j) +
        if j ∈ S then Θ * K.g * Real.exp (-(K.ν * dR i j)) else 0) := by
    intro j hj
    have hjM := h.act_sub hj
    have hνν : K.ν ≤ 2 * K.ν := by linarith [K.ν_pos]
    have hEi := expSum_nonneg (2 * K.ν) S i
    have hEj := expSum_nonneg (2 * K.ν) S j
    have hEE : expSum (2 * K.ν) S i * expSum (2 * K.ν) S j ≤ expSum K.ν S i * expSum K.ν S j :=
      mul_le_mul (expSum_mono hνν S i) (expSum_mono hνν S j) hEj (expSum_nonneg _ _ _)
    have hEE0 : 0 ≤ expSum K.ν S i * expSum K.ν S j :=
      mul_nonneg (expSum_nonneg _ _ _) (expSum_nonneg _ _ _)
    have hexp := (Real.exp_pos (-(K.ν * dR i j))).le
    have hlast : 0 ≤ (if j ∈ S then Θ * K.g * Real.exp (-(K.ν * dR i j)) else 0 : ℝ) := by
      have := K.g_pos; split_ifs <;> positivity
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hΘ0) hBg)
        (mul_nonneg (expSum_nonneg K.ν S i) (expSum_nonneg K.ν S i))
      rw [hji] at hlast; linarith
    simp only [hji, ↓reduceIte]
    rw [hterm M' j, hterm M j, h.t_eq, hMt]
    have hx0 := norm_nonneg (M'.res i j)
    have hx1 := (hd' i hi j hj).1
    have hAi' := hsq (norm_nonneg _) (hC' i hi).1
    have hAj' := hsq (norm_nonneg _) (hC' j hj).1
    have hAA' : K.t ^ 2 * (‖M'.A i‖ ^ 2 * ‖M'.A j‖ ^ 2) ≤ K.t ^ 2 * K.M_A ^ 4 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul hAi' hAj' (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg _)).trans_eq (by ring)
    by_cases hjS : j ∈ S
    · simp only [hjS, ↓reduceIte]
      have h1 := h.res_new_le hU hU' hd hi hj
      have h4 : ‖M'.res i j‖ ^ 4 ≤ K.g₀ ^ 3 * ‖M'.res i j‖ := by
        rw [show ‖M'.res i j‖ ^ 4 = ‖M'.res i j‖ ^ 3 * ‖M'.res i j‖ by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 3) hx0
      have h5 : Real.exp (-(2 * K.ν * dR i j)) ≤ Real.exp (-(K.ν * dR i j)) :=
        Real.exp_le_exp.2 (by have := mul_nonneg K.ν_pos.le (dR_nonneg i j); linarith)
      have h6 : ‖M'.res i j‖ ≤ K.g * Real.exp (-(K.ν * dR i j)) +
          K.B * K.g ^ 2 * (expSum K.ν S i * expSum K.ν S j) :=
        h1.trans (add_le_add (mul_le_mul_of_nonneg_left h5 K.g_pos.le)
          (mul_le_mul_of_nonneg_left hEE hBg))
      have h7 : K.t ^ 2 * (‖M'.A i‖ ^ 2 * ‖M'.A j‖ ^ 2) * ‖M'.res i j‖ ^ 4 ≤
          K.t ^ 2 * K.M_A ^ 4 * (K.g₀ ^ 3 * ‖M'.res i j‖) :=
        mul_le_mul hAA' h4 (by positivity) (by positivity)
      have h8 : K.t ^ 2 * K.M_A ^ 4 * (K.g₀ ^ 3 * ‖M'.res i j‖) = Θ * ‖M'.res i j‖ := by
        rw [hΘ]; ring
      have h9 := mul_le_mul_of_nonneg_left h6 hΘ0
      have h10 : 0 ≤ K.t ^ 2 * (‖M.A i‖ ^ 2 * ‖M.A j‖ ^ 2) * ‖M.res i j‖ ^ 4 := by positivity
      have h11 : 0 ≤ Θ * (K.B * K.g ^ 2 * (expSum K.ν S i * expSum K.ν S j)) := by positivity
      rw [h8] at h7
      nlinarith
    · simp only [hjS, ↓reduceIte]
      rw [h.A_eq hiS, h.A_eq hjS] at *
      have hy0 := norm_nonneg (M.res i j)
      have hy1 := (hd i hiM j hjM).1
      have hdiff : ‖M'.res i j‖ ≤ ‖M.res i j‖ +
          K.B * K.g ^ 2 * (expSum K.ν S i * expSum K.ν S j) := by
        have h1 := h.res_change hU hU' hd hiM hjM
        have h2 := norm_sub_norm_le (M'.res i j) (M.res i j)
        have h3 := mul_le_mul_of_nonneg_left hEE hBg
        linarith
      set e := K.B * K.g ^ 2 * (expSum K.ν S i * expSum K.ν S j) with he
      have he0 : 0 ≤ e := by positivity
      have h4 : ‖M'.res i j‖ ^ 4 ≤ ‖M.res i j‖ ^ 4 + 4 * K.g₀ ^ 3 * e := by
        set x := ‖M'.res i j‖; set y := ‖M.res i j‖
        rcases le_total x y with hxy | hxy
        · have := pow_le_pow_left₀ hx0 hxy 4
          have : 0 ≤ 4 * K.g₀ ^ 3 * e := by positivity
          linarith
        · have e1 : x ^ 4 - y ^ 4 = (x - y) * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := by ring
          have hx3 := pow_le_pow_left₀ hx0 hx1 3
          have hy3 := pow_le_pow_left₀ hy0 hy1 3
          have hxy1 : x ^ 2 * y ≤ K.g₀ ^ 2 * K.g₀ :=
            mul_le_mul (pow_le_pow_left₀ hx0 hx1 2) hy1 hy0 (by positivity)
          have hxy2 : x * y ^ 2 ≤ K.g₀ * K.g₀ ^ 2 :=
            mul_le_mul hx1 (pow_le_pow_left₀ hy0 hy1 2) (by positivity) hg0.le
          have e2 : x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 ≤ 4 * K.g₀ ^ 3 := by nlinarith
          have e3 : (x - y) * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) ≤ e * (4 * K.g₀ ^ 3) :=
            mul_le_mul (by linarith) e2 (by positivity) he0
          linarith
      have h5 := mul_le_mul_of_nonneg_left h4
        (by positivity : 0 ≤ K.t ^ 2 * (‖M.A i‖ ^ 2 * ‖M.A j‖ ^ 2))
      have h6 := mul_le_mul_of_nonneg_right hAA' (by positivity : 0 ≤ 4 * K.g₀ ^ 3 * e)
      have h7 : K.t ^ 2 * K.M_A ^ 4 * (4 * K.g₀ ^ 3 * e) = 4 * Θ * e := by rw [hΘ]; ring
      have h8 : 4 * Θ * (K.B * K.g ^ 2) * (expSum K.ν S i * expSum K.ν S j) = 4 * Θ * e := by
        rw [he]; ring
      rw [h8]; linarith
  unfold MassState.H4
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg h.act_sub fun j _ _ => by
    split_ifs <;> positivity) ?_
  refine (sum_errors_le K S M'.act h.card i (by positivity) le_rfl
    (mul_nonneg hΘ0 K.g_pos.le)).trans (le_of_eq ?_)
  unfold RowConst.KH; rw [hΘ]; ring

/-- **Weighted defect at an untouched row**. The lag of a column near the tile
may change by `O(1)`; it is damped by the inverse between the row and that column. -/
theorem defect_remote {i : Torus3D L} (hi : i ∈ M'.act) (hiS : i ∉ S) :
    M'.S2 i ≤ M.S2 i + K.KS * expSum K.ν S i := by
  have hiM := h.act_sub hi
  have hg0 := K.g₀_pos
  have hg := K.g_pos
  have hBg := K.Bg_nonneg
  have hV := K.V_nonneg
  have hKU := K.KU_nonneg
  have hKt := K.ht
  set Θ : ℝ := K.t * K.M_A ^ 2 with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  have hsqd : ∀ {x' x e m : ℝ}, 0 ≤ x → x' ≤ m → x ≤ m → 0 ≤ x' → 0 ≤ e → x' ≤ x + e →
      x' ^ 2 ≤ x ^ 2 + 2 * m * e := by
    intro x' x e m h0 h1 h2 h3 h4 h5
    rcases le_total x' x with hxy | hxy
    · have := pow_le_pow_left₀ h3 hxy 2
      have : 0 ≤ 2 * m * e := by have := h0.trans h2; positivity
      linarith
    · nlinarith [mul_le_mul (by linarith : x' - x ≤ e) (by linarith : x' + x ≤ 2 * m)
        (by linarith) h4]
  have hpt : ∀ j ∈ M'.act, (if j = i then (0 : ℝ) else M'.t * M'.W i j ^ 2 * ‖M'.U j‖ ^ 2) ≤
      (if j = i then 0 else M.t * M.W i j ^ 2 * ‖M.U j‖ ^ 2) +
      (Θ * (2 * K.g₀ * K.V ^ 2 * (K.B * K.g ^ 2)) * (expSum K.ν S i * expSum K.ν S j) +
        Θ * (2 * K.V * K.g₀ * K.g * K.KU) *
          (Real.exp (-(2 * K.ν * dR i j)) * expSum (2 * K.ν) S j) +
        if j ∈ S then Θ * (K.V ^ 2 * K.g₀ * K.g) * Real.exp (-(K.ν * dR i j)) else 0) := by
    intro j hj
    have hjM := h.act_sub hj
    have hνν : K.ν ≤ 2 * K.ν := by linarith [K.ν_pos]
    have hEj := expSum_nonneg (2 * K.ν) S j
    have hEE : expSum (2 * K.ν) S i * expSum (2 * K.ν) S j ≤ expSum K.ν S i * expSum K.ν S j :=
      mul_le_mul (expSum_mono hνν S i) (expSum_mono hνν S j) hEj (expSum_nonneg _ _ _)
    have hEE0 : 0 ≤ expSum K.ν S i * expSum K.ν S j :=
      mul_nonneg (expSum_nonneg _ _ _) (expSum_nonneg _ _ _)
    have hexp := (Real.exp_pos (-(K.ν * dR i j))).le
    have hexp2 := (Real.exp_pos (-(2 * K.ν * dR i j))).le
    have hP1 : 0 ≤ Θ * (2 * K.g₀ * K.V ^ 2 * (K.B * K.g ^ 2)) *
        (expSum K.ν S i * expSum K.ν S j) := by positivity
    have hP2 : 0 ≤ Θ * (2 * K.V * K.g₀ * K.g * K.KU) *
        (Real.exp (-(2 * K.ν * dR i j)) * expSum (2 * K.ν) S j) := by positivity
    have hP3 : 0 ≤ (if j ∈ S then Θ * (K.V ^ 2 * K.g₀ * K.g) * Real.exp (-(K.ν * dR i j))
        else 0 : ℝ) := by split_ifs <;> positivity
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]; linarith
    rw [ite_eq_right hji, ite_eq_right hji, M'.W_sq, M.W_sq, h.t_eq, hMt]
    have hx0 := norm_nonneg (M'.res i j)
    have hx1 := (hd' i hi j hj).1
    have hu0 := norm_nonneg (M'.U j)
    have hu1 := MassState.U_norm_le hC' (fun x hx y hy => (hd' x hx y hy).1) hj
    have hAA' : K.t * (‖M'.A i‖ * ‖M'.A j‖) ≤ Θ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul (hC' i hi).1 (hC' j hj).1 (norm_nonneg _) K.hMA)
        hKt.le).trans_eq (by rw [hΘ]; ring)
    have hform : K.t * (‖M'.A i‖ * ‖M'.res i j‖ ^ 2 * ‖M'.A j‖) * ‖M'.U j‖ ^ 2 =
        K.t * (‖M'.A i‖ * ‖M'.A j‖) * (‖M'.res i j‖ ^ 2 * ‖M'.U j‖ ^ 2) := by ring
    rw [hform]
    by_cases hjS : j ∈ S
    · rw [ite_eq_left hjS]
      have h1 := h.res_new_le hU hU' hd hi hj
      have h5 : Real.exp (-(2 * K.ν * dR i j)) ≤ Real.exp (-(K.ν * dR i j)) :=
        Real.exp_le_exp.2 (by have := mul_nonneg K.ν_pos.le (dR_nonneg i j); linarith)
      have h6 : ‖M'.res i j‖ ≤ K.g * Real.exp (-(K.ν * dR i j)) +
          K.B * K.g ^ 2 * (expSum K.ν S i * expSum K.ν S j) :=
        h1.trans (add_le_add (mul_le_mul_of_nonneg_left h5 hg.le)
          (mul_le_mul_of_nonneg_left hEE hBg))
      have h7 : ‖M'.res i j‖ ^ 2 * ‖M'.U j‖ ^ 2 ≤ K.g₀ * ‖M'.res i j‖ * K.V ^ 2 :=
        mul_le_mul (by rw [sq]; exact mul_le_mul_of_nonneg_right hx1 hx0)
          (pow_le_pow_left₀ hu0 hu1 2) (sq_nonneg _) (by positivity)
      have h8 := mul_le_mul hAA' h7 (by positivity) hΘ0
      have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ Θ * K.g₀ * K.V ^ 2)
      have h10 : 0 ≤ K.t * (‖M.A i‖ * ‖M.res i j‖ ^ 2 * ‖M.A j‖) * ‖M.U j‖ ^ 2 := by positivity
      have h11 : 0 ≤ Θ * K.g₀ * K.V ^ 2 *
        (K.B * K.g ^ 2 * (expSum K.ν S i * expSum K.ν S j)) := by positivity
      calc _ ≤ Θ * (K.g₀ * ‖M'.res i j‖ * K.V ^ 2) := h8
        _ = Θ * K.g₀ * K.V ^ 2 * ‖M'.res i j‖ := by ring
        _ ≤ _ := h9
        _ = Θ * (K.V ^ 2 * K.g₀ * K.g) * Real.exp (-(K.ν * dR i j)) + Θ * K.g₀ * K.V ^ 2 *
            (K.B * K.g ^ 2 * (expSum K.ν S i * expSum K.ν S j)) := by ring
        _ ≤ Θ * (K.V ^ 2 * K.g₀ * K.g) * Real.exp (-(K.ν * dR i j)) +
            Θ * (2 * K.g₀ * K.V ^ 2 * (K.B * K.g ^ 2)) * (expSum K.ν S i * expSum K.ν S j) := by
          linarith
        _ ≤ _ := by linarith
    · rw [ite_eq_right hjS]
      rw [h.A_eq hiS, h.A_eq hjS] at hAA' ⊢
      have hy0 := norm_nonneg (M.res i j)
      have hy1 := (hd i hiM j hjM).1
      have hv0 := norm_nonneg (M.U j)
      have hv1 := MassState.U_norm_le hC (fun x hx y hy => (hd x hx y hy).1) hjM
      set e := K.B * K.g ^ 2 * (expSum K.ν S i * expSum K.ν S j) with he
      set f := K.KU * expSum (2 * K.ν) S j with hf
      have he0 : 0 ≤ e := by positivity
      have hf0 : 0 ≤ f := by positivity
      have hdx : ‖M'.res i j‖ ≤ ‖M.res i j‖ + e := by
        have h1 := h.res_change hU hU' hd hiM hjM
        have h2 := norm_sub_norm_le (M'.res i j) (M.res i j)
        have h3 := mul_le_mul_of_nonneg_left hEE hBg
        linarith
      have hdu : ‖M'.U j‖ ≤ ‖M.U j‖ + f := by
        have h1 := h.lag_diff_remote hU hU' hd hC hj hjS
        have h2 := norm_sub_norm_le (M'.U j) (M.U j)
        linarith
      have h1 := hsqd hy0 hx1 hy1 hx0 he0 hdx
      have h2 := hsqd hv0 hu1 hv1 hu0 hf0 hdu
      have h3 : ‖M.res i j‖ ^ 2 ≤ K.g₀ * (K.g * Real.exp (-(2 * K.ν * dR i j))) := by
        rw [sq]; exact mul_le_mul hy1 (hd i hiM j hjM).2 hy0 hg0.le
      have h4 : ‖M'.res i j‖ ^ 2 * ‖M'.U j‖ ^ 2 ≤ ‖M.res i j‖ ^ 2 * ‖M.U j‖ ^ 2 +
          (2 * K.g₀ * e * K.V ^ 2 +
            K.g₀ * (K.g * Real.exp (-(2 * K.ν * dR i j))) * (2 * K.V * f)) := by
        have e1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖M'.U j‖)
        have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu1 2)
          (by positivity : 0 ≤ 2 * K.g₀ * e)
        have e3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖M.res i j‖)
        have e4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * K.V * f)
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4
        (by positivity : 0 ≤ K.t * (‖M.A i‖ * ‖M.A j‖))
      have h6 := mul_le_mul_of_nonneg_right hAA' (by positivity :
        0 ≤ 2 * K.g₀ * e * K.V ^ 2 +
            K.g₀ * (K.g * Real.exp (-(2 * K.ν * dR i j))) * (2 * K.V * f))
      calc _ ≤ _ := h5
        _ = K.t * (‖M.A i‖ * ‖M.res i j‖ ^ 2 * ‖M.A j‖) * ‖M.U j‖ ^ 2 +
            K.t * (‖M.A i‖ * ‖M.A j‖) * (2 * K.g₀ * e * K.V ^ 2 +
            K.g₀ * (K.g * Real.exp (-(2 * K.ν * dR i j))) * (2 * K.V * f)) := by ring
        _ ≤ _ := add_le_add le_rfl h6
        _ = _ := by rw [he, hf]; ring
  unfold MassState.S2
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg h.act_sub fun j _ _ => by
    rw [hMt]; split_ifs <;> positivity) ?_
  refine (sum_errors_le K S M'.act h.card i (by positivity) (by positivity)
    (by positivity)).trans (le_of_eq ?_)
  unfold RowConst.KS; rw [hΘ]; ring

omit hd' hMt in
/-- **Weighted pair with one untouched endpoint**. The spatial weight costs half
of the exponential rate. -/
theorem pair_remote {i j : Torus3D L} (hi : i ∈ M'.act) (hiS : i ∉ S) (hj : j ∈ M'.act) :
    wt i j * M'.W i j ≤ wt i j * M.W i j + K.KW * expSum K.ν S i := by
  have hiM := h.act_sub hi
  have hjM := h.act_sub hj
  have hν := K.ν_pos
  have hg := K.g_pos
  have hBg := K.Bg_nonneg
  have hΔ := K.hΔ
  have hw := wt_nonneg i j
  have hMA := K.hMA
  have hΦ := expSum_nonneg K.ν S i
  set c₁ : ℝ := 1 + 1 / K.ν with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hvert : wt i j * (expSum (2 * K.ν) S i * expSum (2 * K.ν) S j) ≤
      (1 + K.Δ) * c₁ ^ 2 * Zsum K.ν * expSum K.ν S i := by
    have h1 : wt i j * (expSum (2 * K.ν) S i * expSum (2 * K.ν) S j) ≤
        (1 + K.Δ) * c₁ ^ 2 * (expSum K.ν S i * expSum K.ν S j) := by
      unfold expSum
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have hx := dR_nonneg i a
      have hy := dR_nonneg j b
      have hwab : wt i j ≤ (1 + K.Δ) * ((1 + dR i a) * (1 + dR j b)) := by
        have t1 := dR_triangle i a j
        have t2 := dR_triangle a b j
        have t3 := h.diam a ha b hb
        rw [dR_comm b j] at t2
        have := wt_le i j
        have hxy := mul_nonneg hx hy
        have p1 : 1 + dR i a + dR j b ≤ (1 + dR i a) * (1 + dR j b) := by nlinarith
        have p2 : 1 ≤ (1 + dR i a) * (1 + dR j b) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left p2 hΔ]
      have ea := one_add_mul_exp_le hν hx
      have eb := one_add_mul_exp_le hν hy
      have hE := mul_pos (Real.exp_pos (-(2 * K.ν * dR i a))) (Real.exp_pos (-(2 * K.ν * dR j b)))
      calc wt i j * (Real.exp (-(2 * K.ν * dR i a)) * Real.exp (-(2 * K.ν * dR j b)))
          ≤ (1 + K.Δ) * ((1 + dR i a) * (1 + dR j b)) *
            (Real.exp (-(2 * K.ν * dR i a)) * Real.exp (-(2 * K.ν * dR j b))) :=
            mul_le_mul_of_nonneg_right hwab hE.le
        _ = (1 + K.Δ) * (((1 + dR i a) * Real.exp (-(2 * K.ν * dR i a))) *
            ((1 + dR j b) * Real.exp (-(2 * K.ν * dR j b)))) := by ring
        _ ≤ (1 + K.Δ) * ((c₁ * Real.exp (-(K.ν * dR i a))) * (c₁ * Real.exp (-(K.ν * dR j b)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul ea eb (by positivity) (by positivity))
              (by positivity)
        _ = _ := by ring
    refine h1.trans ?_
    calc _ ≤ (1 + K.Δ) * c₁ ^ 2 * (expSum K.ν S i * Zsum K.ν) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (expSum_le_Zsum hν S j) hΦ)
            (by positivity)
      _ = _ := by ring
  have hvert2 := mul_le_mul_of_nonneg_left hvert (mul_nonneg hMA hBg)
  have hKW : K.KW * expSum K.ν S i = K.M_A * (c₁ * K.g * expSum K.ν S i) +
      K.M_A * (K.B * K.g ^ 2) * ((1 + K.Δ) * c₁ ^ 2 * Zsum K.ν * expSum K.ν S i) := by
    unfold RowConst.KW; ring
  have hfirst : 0 ≤ K.M_A * (c₁ * K.g * expSum K.ν S i) := by positivity
  by_cases hjS : j ∈ S
  · have h1 := MassState.W_le hMA (hC' i hi).1 (hC' j hj).1
    have h2 := h.res_new_le hU hU' hd hi hj
    have h3 : wt i j * Real.exp (-(2 * K.ν * dR i j)) ≤ c₁ * expSum K.ν S i := by
      calc wt i j * Real.exp (-(2 * K.ν * dR i j))
          ≤ (1 + dR i j) * Real.exp (-(2 * K.ν * dR i j)) :=
            mul_le_mul_of_nonneg_right (wt_le i j) (Real.exp_pos _).le
        _ ≤ c₁ * Real.exp (-(K.ν * dR i j)) := one_add_mul_exp_le hν (dR_nonneg i j)
        _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_expSum K.ν hjS) hc₁0.le
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hMA)) hw
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hMA hg.le)
    have h6 := mul_nonneg hw (M.W_nonneg i j)
    rw [hKW]
    calc _ ≤ _ := h4
      _ = K.M_A * K.g * (wt i j * Real.exp (-(2 * K.ν * dR i j))) + K.M_A * (K.B * K.g ^ 2) *
          (wt i j * (expSum (2 * K.ν) S i * expSum (2 * K.ν) S j)) := by ring
      _ ≤ K.M_A * K.g * (c₁ * expSum K.ν S i) + K.M_A * (K.B * K.g ^ 2) *
          ((1 + K.Δ) * c₁ ^ 2 * Zsum K.ν * expSum K.ν S i) := add_le_add h5 hvert2
      _ ≤ _ := by linarith
  · have h1 := h.res_change hU hU' hd hiM hjM
    have h2 := norm_sub_norm_le (M'.res i j) (M.res i j)
    have hs : Real.sqrt ‖M.A i‖ * Real.sqrt ‖M.A j‖ ≤ K.M_A :=
      (mul_le_mul (Real.sqrt_le_sqrt (hC i hiM).1) (Real.sqrt_le_sqrt (hC j hjM).1)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hMA)
    have hs0 : 0 ≤ Real.sqrt ‖M.A i‖ * Real.sqrt ‖M.A j‖ := by positivity
    have hr0 : 0 ≤ K.B * K.g ^ 2 * (expSum (2 * K.ν) S i * expSum (2 * K.ν) S j) :=
      mul_nonneg hBg (mul_nonneg (expSum_nonneg _ _ _) (expSum_nonneg _ _ _))
    have h3 : M'.W i j ≤ M.W i j +
        K.M_A * (K.B * K.g ^ 2 * (expSum (2 * K.ν) S i * expSum (2 * K.ν) S j)) := by
      unfold MassState.W
      rw [h.A_eq hiS, h.A_eq hjS]
      have h4 := mul_le_mul_of_nonneg_left (by linarith : ‖M'.res i j‖ ≤ ‖M.res i j‖ +
        K.B * K.g ^ 2 * (expSum (2 * K.ν) S i * expSum (2 * K.ν) S j)) hs0
      have h5 := mul_le_mul_of_nonneg_right hs hr0
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hw
    rw [hKW]
    linarith

end Remote

end RowStep

end

end Anderson3D.GapALegal
