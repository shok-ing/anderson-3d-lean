import Anderson3D.MomFwd
import Anderson3D.DiffuPrefixTail

/-!
# The start of the recursion

The namespace `MomRun.ThmA` keeps the constant `cS` of this file apart from the one in `MsdTileStage`.

Moment proof, step 18, *Start*: a crude bound of the moment at a legal boundary, polynomial in `1 / t`, from the exponential
decay of the inverse (`legal_exp_decay`).

* **`start_le`**: `R ^ p momSt ≤ (Ks p) ^ p (R ^ p + t ^ (-5 p)) N` for `p ≥ 4`. `Ks` depends on the constants of the band only.
-/

namespace Anderson3D.MomRun.ThmA

open scoped BigOperators
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.Msd
open AndersonTools
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}

/-- Lower bound of the damping. -/
def cS (P : ScaleParams) : ℝ := min P.c_r 1

/-- The constant of `start_le`. -/
def Ks (P : ScaleParams) : ℝ :=
  (1 + 2 * phi P / (P.c_A ^ 2 * plo P) + 8788 * Real.exp (P.C_met / 12)) * (48 / cS P) ^ 3

lemma Ks_ref {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} (z z' : Hz k) : Ks z.P = Ks z'.P := rfl

lemma cS_spec (P : ScaleParams) : 0 < cS P ∧ cS P ≤ 1 ∧ cS P ≤ P.c_r := ⟨lt_min P.hcr_pos one_pos, min_le_right _ _, min_le_left _ _⟩

lemma one_sub_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h2 := Real.add_one_le_exp x
  have h3 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h4 : 1 / (1 + x) ≤ 1 - x / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- The distance part of a row. -/
lemma dist_row (hleg : LegalStageBoundary P H η st) (ht1 : st.t ≤ 1) {p : ℕ} (hp : 4 ≤ p) (i : Torus3D H.L) :
    ∑ l, dT H.L i l ^ p * kerSt st i l ≤
      (p : ℝ) ^ p * (8788 * Real.exp (P.C_met / 12) * ((48 / cS P) ^ 3) ^ p * (st.t⁻¹) ^ (5 * p)) := by
  obtain ⟨hc0, hc1, hcr⟩ := cS_spec P
  have ht := legal_t hleg
  set c := cS P with hc
  set ν : ℝ := c * st.t ^ 2 / 48 with hν
  have hτ : 0 < st.t ^ 2 := by positivity
  have hν0 : 0 < ν := by positivity
  have ht2 : st.t ^ 2 ≤ st.t := by nlinarith
  have hν1 : ν ≤ 1 := by rw [hν, div_le_one (by norm_num)]; nlinarith
  have hCm := P.hCmet_pos
  set E1 := Real.exp (P.C_met / 12) with hE1
  have hE10 : 0 < E1 := Real.exp_pos _
  -- entries
  have hker : ∀ l, kerSt st i l ≤ ν⁻¹ ^ 2 * E1 * Real.exp (-(2 * ν * dT H.L i l)) := fun l => by
    unfold kerSt
    split_ifs with h
    · have h1 := DiffuEx.legal_exp_decay hleg hc0 hcr hτ ht2 (by nlinarith) hleg.collapsed_metric h.1 h.2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e1 : c * st.t ^ 2 / 24 * (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ≤ P.C_met / 24 := by
        have h3 : st.t ^ 2 * st.t ^ (-(103 / 100 : ℝ)) ≤ 1 := by
          rw [← Real.rpow_natCast st.t 2, ← Real.rpow_add ht]
          exact Real.rpow_le_one ht.le ht1 (by norm_num)
        have h4 : 0 ≤ st.t ^ 2 * st.t ^ (-(103 / 100 : ℝ)) := by positivity
        have h5 : c * (st.t ^ 2 * st.t ^ (-(103 / 100 : ℝ))) ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ P.C_met / 24 by positivity)
        linarith
      have e2 : Real.exp (c * st.t ^ 2 / 24 * (P.C_met * st.t ^ (-(103 / 100 : ℝ)))) ^ 2 ≤ E1 := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
      have e3 : Real.exp (-(c * st.t ^ 2 / 48 * (ResetGeom.torusL1Dist H.L i l : ℝ))) ^ 2 = Real.exp (-(2 * ν * dT H.L i l)) := by
        rw [← Real.exp_nat_mul]; congr 1; unfold dT; rw [hν]; push_cast; ring
      have e4 : (2 * (c * st.t ^ 2)⁻¹) ^ 2 ≤ ν⁻¹ ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [hν, inv_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      rw [mul_pow, mul_pow, e3] at h2
      have h6 : ‖st.fullRes i l‖ ^ 2 ≤ ν⁻¹ ^ 2 * E1 * Real.exp (-(2 * ν * dT H.L i l)) :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul e4 e2 (by positivity) (by positivity)) (Real.exp_pos _).le)
      exact (mul_le_of_le_one_left (sq_nonneg _) ht1).trans h6
    · positivity
  have hterm : ∀ l, dT H.L i l ^ p * kerSt st i l ≤ (p : ℝ) ^ p * ν⁻¹ ^ p * (ν⁻¹ ^ 2 * E1) * Real.exp (-(ν * dT H.L i l)) := fun l => by
    have hd : 0 ≤ dT H.L i l := dT_met.nn i l
    have h1 := Real.pow_div_factorial_le_exp (ν * dT H.L i l) (by positivity) p
    have h2 : (ν * dT H.L i l) ^ p ≤ (p : ℝ) ^ p * Real.exp (ν * dT H.L i l) := by
      rw [div_le_iff₀ (by positivity)] at h1
      refine h1.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow p) (Real.exp_pos _).le
    have e1 : dT H.L i l ^ p = ν⁻¹ ^ p * (ν * dT H.L i l) ^ p := by rw [← mul_pow, inv_mul_cancel_left₀ hν0.ne']
    have e2 : Real.exp (-(ν * dT H.L i l)) = Real.exp (ν * dT H.L i l) * Real.exp (-(2 * ν * dT H.L i l)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ (ν⁻¹ ^ p * ((p : ℝ) ^ p * Real.exp (ν * dT H.L i l))) * (ν⁻¹ ^ 2 * E1 * Real.exp (-(2 * ν * dT H.L i l))) := by
          rw [e1]; exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) (hker l) (ker_nn ht.le i l) (by positivity)
      _ = _ := by rw [e2]; ring
  have hsum := ResetGeom.sum_exp_neg_torusL1Dist_le i hν0
  have hs2 : (1 + 12 / ν) ^ 3 / (1 - Real.exp (-(ν / 2))) ≤ 8788 * ν⁻¹ ^ 4 := by
    have h1 := one_sub_exp (x := ν / 2) (by positivity) (by linarith)
    have h2 : 1 + 12 / ν ≤ 13 * ν⁻¹ := by
      have : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).2 hν1
      rw [div_eq_mul_inv]; linarith
    rw [div_le_iff₀ (by linarith)]
    calc (1 + 12 / ν) ^ 3 ≤ (13 * ν⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      _ = 8788 * ν⁻¹ ^ 4 * (ν / 2 / 2) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hνi : ν⁻¹ = 48 / c * (st.t⁻¹) ^ 2 := by rw [hν]; field_simp
  have hq1 : 1 ≤ 48 / c := by rw [le_div_iff₀ hc0]; linarith
  have hti : 1 ≤ st.t⁻¹ := (one_le_inv₀ ht).2 ht1
  calc _ ≤ ∑ l, (p : ℝ) ^ p * ν⁻¹ ^ p * (ν⁻¹ ^ 2 * E1) * Real.exp (-(ν * dT H.L i l)) := sum_le_sum fun l _ => hterm l
    _ = (p : ℝ) ^ p * ν⁻¹ ^ p * (ν⁻¹ ^ 2 * E1) * ∑ l, Real.exp (-(ν * dT H.L i l)) := by rw [mul_sum]
    _ ≤ (p : ℝ) ^ p * ν⁻¹ ^ p * (ν⁻¹ ^ 2 * E1) * (8788 * ν⁻¹ ^ 4) :=
      mul_le_mul_of_nonneg_left (hsum.trans hs2) (by positivity)
    _ = (p : ℝ) ^ p * (8788 * E1 * ((48 / c) ^ (p + 6) * (st.t⁻¹) ^ (2 * (p + 6)))) := by rw [hνi, pow_mul]; ring
    _ ≤ (p : ℝ) ^ p * (8788 * E1 * (((48 / c) ^ 3) ^ p * (st.t⁻¹) ^ (5 * p))) := by
      rw [← pow_mul (48 / c)]
      gcongr ?_ * (?_ * (?_ * ?_))
      · exact pow_le_pow_right₀ hq1 (by omega)
      · exact pow_le_pow_right₀ hti (by omega)
    _ = _ := by ring

/-- **The crude bound at a boundary.** -/
theorem start_le (hleg : LegalStageBoundary P H η st) (hc : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled)
    (hε : P.C_r ^ 2 * st.t ≤ 1) (ht1 : st.t ≤ 1) {Rw : ℝ} (hRw : 0 < Rw) {p : ℕ} (hp : 4 ≤ p) :
    Rw ^ p * momSt st Rw p ≤ (Ks P * p) ^ p * (Rw ^ p + (st.t⁻¹) ^ (5 * p)) * (H.L : ℝ) ^ 3 := by
  obtain ⟨hc0, hc1, -⟩ := cS_spec P
  have ht := legal_t hleg
  have hplo := plo_pos P
  have hphi := phi_pos P
  have hcA := P.hcA_pos
  set C1 := 2 * phi P / (P.c_A ^ 2 * plo P) with hC1
  set C2 := 8788 * Real.exp (P.C_met / 12) with hC2
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  set q := (48 / cS P) ^ 3 with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by rw [le_div_iff₀ hc0]; linarith)
  have hK : Ks P = (1 + C1 + C2) * q := rfl
  have hpp : (1 : ℝ) ≤ (p : ℝ) ^ p := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  have e : Rw ^ p * momSt st Rw p = ∑ i, (Rw ^ p * ∑ l, kerSt st i l + ∑ l, dT H.L i l ^ p * kerSt st i l) := by
    unfold momSt
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    unfold rhoT rhoW
    rw [div_pow]; field_simp
  have k1 : C1 ≤ ((1 + C1 + C2) * q) ^ p :=
    (le_mul_of_one_le_right hC10 (one_le_pow₀ hq1)).trans (const_pow hC10 hq1 (by linarith) (by omega))
  have k2 : C2 * q ^ p ≤ ((1 + C1 + C2) * q) ^ p := const_pow hC20 hq1 (by linarith) (by omega)
  have hrow : ∀ i, Rw ^ p * ∑ l, kerSt st i l + ∑ l, dT H.L i l ^ p * kerSt st i l ≤ (Ks P * p) ^ p * (Rw ^ p + (st.t⁻¹) ^ (5 * p)) := fun i => by
    have h1 := ker_row hleg hc hε i
    have h2 := dist_row hleg ht1 hp i
    have hKp : 0 ≤ ((1 + C1 + C2) * q) ^ p := hC10.trans k1
    rw [mul_pow, hK, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (h1.trans (k1.trans (le_mul_of_one_le_right hKp hpp))) (by positivity)
    · refine h2.trans ?_
      have := mul_le_mul_of_nonneg_right k2 (show 0 ≤ (p : ℝ) ^ p * (st.t⁻¹) ^ (5 * p) by positivity)
      calc _ = C2 * q ^ p * ((p : ℝ) ^ p * (st.t⁻¹) ^ (5 * p)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
  rw [e]
  refine (sum_le_sum fun i _ => hrow i).trans (le_of_eq ?_)
  rw [sum_const, card_univ, TraceBridge.card_torus3D, nsmul_eq_mul]
  push_cast; ring

end

end Anderson3D.MomRun.ThmA
