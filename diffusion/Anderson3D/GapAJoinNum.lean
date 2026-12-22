import Anderson3D.GapAReset2ExecM

/-!
# Scalar margins of the first reset

The margins of `PreResetCore` that are inequalities between powers of the clock, all from
`C · rootEps t ≤ 1`, and the sizes of the prescribed `θ₁`, `ψ₁`.
-/

namespace Anderson3D.GapAJoin

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapAReset2
open AndersonTools

noncomputable section

section Scalar

variable {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
include ht ht1

/-- `t^(-3β) ψ ≤ Cψ rootEps t` for `ψ ≤ Cψ t^psiExp log(2/t)`. -/
lemma psi_near_le {ψ Cψ : ℝ} (hC : 0 ≤ Cψ) (h : ψ ≤ Cψ * (t ^ psiExp * Real.log (2 / t))) :
    t ^ (-3 * Freedman.betaPar) * ψ ≤ Cψ * rootEps t := by
  have h0 : 0 < t ^ (-3 * Freedman.betaPar) := Real.rpow_pos_of_pos ht _
  have he : rootExp ≤ -3 * Freedman.betaPar + psiExp := by
    unfold rootExp lagExp psiExp Freedman.sPar Freedman.betaPar Freedman.deltaPar Freedman.etaPar
    norm_num
  calc _ ≤ t ^ (-3 * Freedman.betaPar) * (Cψ * (t ^ psiExp * Real.log (2 / t))) :=
        mul_le_mul_of_nonneg_left h h0.le
    _ = Cψ * (t ^ (-3 * Freedman.betaPar + psiExp) * Real.log (2 / t)) := by
        rw [Real.rpow_add ht]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_log_le_rootEps ht ht1 he) hC

/-- `hmet_far`. -/
lemma met_far_le {C : ℝ} (hC : 0 ≤ C) (h : 8 * C * rootEps t ≤ 1) :
    C * t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * t ^ (-3 : ℝ) := by
  have h1 := le_two_rootEps ht ht1
  have h2 : t ^ (197 / 100 : ℝ) ≤ t := by
    calc _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
      _ = t := Real.rpow_one t
  have h3 : t ^ (-(103 / 100 : ℝ)) = t ^ (197 / 100 : ℝ) * t ^ (-3 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  rw [h3, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
  have := mul_le_mul_of_nonneg_left (h2.trans h1) hC
  linarith

/-- `hsp_far`. -/
lemma sp_far_le {M c c₀ C : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hM : 0 ≤ M) (hMC : M ≤ C)
    (h : 2 * (C * (8 * 384 * 6 * 384 ^ 3) / c₀ ^ 5) * rootEps t ≤ 1) :
    M * (4 / (t * (c / 2))) * (384 / (c * t)) * (6 / ((c / 384) * t ^ (-2 : ℝ)) ^ 3) ≤ 1 := by
  have hcp : 0 < c := hc₀.trans_le hc
  have hC : 0 ≤ C := hM.trans hMC
  have h2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_two]
  have h3 : M * (4 / (t * (c / 2))) * (384 / (c * t)) * (6 / ((c / 384) * t ^ (-2 : ℝ)) ^ 3) =
      M * (8 * 384 * 6 * 384 ^ 3) / c ^ 5 * t ^ 4 := by
    rw [h2]; field_simp; ring
  have h4 : t ^ 4 ≤ t := by
    calc t ^ 4 ≤ t ^ 1 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
      _ = t := pow_one t
  have h5 := le_two_rootEps ht ht1
  rw [h3]
  calc M * (8 * 384 * 6 * 384 ^ 3) / c ^ 5 * t ^ 4
      ≤ C * (8 * 384 * 6 * 384 ^ 3) / c₀ ^ 5 * (2 * rootEps t) := by
        refine mul_le_mul ?_ (h4.trans h5) (by positivity) (by positivity)
        gcongr
    _ ≤ 1 := by linarith

/-- `hH_margin`. -/
lemma fourth_margin {a κ C4 Cψ ψ K : ℝ} (hκ0 : 0 ≤ κ) (ha : 0 ≤ a)
    (hC4 : 0 ≤ C4) (hCψ : 0 ≤ Cψ) (hψ0 : 0 ≤ ψ)
    (haK : a ≤ K * rootEps t) (hψ : ψ ≤ Cψ * (t ^ psiExp * Real.log (2 / t)))
    (h : (K * κ ^ (1 / 4 : ℝ) + C4 * Cψ) * rootEps t ≤
      (3 / 4 : ℝ) ^ (1 / 4 : ℝ) - κ ^ (1 / 4 : ℝ)) :
    ((1 + a) * (κ * t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) + C4 * t ^ (1 / 4 : ℝ) * ψ) ^ 4 ≤
      (3 / 4 : ℝ) * t ^ (1 + Freedman.deltaPar) := by
  have hpt : 0 ≤ t ^ (1 + Freedman.deltaPar) := Real.rpow_nonneg ht.le _
  have hpow : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 4 : ℝ)) ^ 4 = y := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hquart : t ^ (1 / 4 : ℝ) * t ^ (Freedman.deltaPar / 4) =
      (t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add ht, ← Real.rpow_mul ht.le]; congr 1; ring
  have hw : 0 ≤ (t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hpt _
  have hk : 0 ≤ κ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hκ0 _
  have hψw : t ^ (1 / 4 : ℝ) * ψ ≤
      (t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) * (Cψ * rootEps t) := by
    calc t ^ (1 / 4 : ℝ) * ψ
        ≤ t ^ (1 / 4 : ℝ) * (Cψ * (t ^ (Freedman.deltaPar / 4) * rootEps t)) := by
          refine mul_le_mul_of_nonneg_left (hψ.trans ?_) (Real.rpow_nonneg ht.le _)
          exact mul_le_mul_of_nonneg_left (psi_mul_log_le ht ht1) hCψ
      _ = t ^ (1 / 4 : ℝ) * t ^ (Freedman.deltaPar / 4) * (Cψ * rootEps t) := by ring
      _ = _ := by rw [hquart]
  have hb : (1 + a) * (κ * t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) + C4 * t ^ (1 / 4 : ℝ) * ψ ≤
      (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * (t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hκ0 hpt, mul_assoc C4]
    calc _ ≤ (1 + K * rootEps t) *
            (κ ^ (1 / 4 : ℝ) * (t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ)) +
            C4 * ((t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) * (Cψ * rootEps t)) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hk hw))
            (mul_le_mul_of_nonneg_left hψw hC4)
      _ = (κ ^ (1 / 4 : ℝ) + (K * κ ^ (1 / 4 : ℝ) + C4 * Cψ) * rootEps t) *
            (t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hw
  have h0 : 0 ≤ (1 + a) * (κ * t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) +
      C4 * t ^ (1 / 4 : ℝ) * ψ := by
    have := Real.rpow_nonneg ht.le (1 / 4 : ℝ)
    have := Real.rpow_nonneg (mul_nonneg hκ0 hpt) (1 / 4 : ℝ)
    positivity
  refine (pow_le_pow_left₀ h0 hb 4).trans_eq ?_
  rw [mul_pow, hpow _ (by norm_num), hpow _ hpt]

end Scalar

/-- Exponent comparison for the sharp coefficient: `t^rootExp ≤ T^(a*/2)` for `t ≤ T ≤ 1`. -/
lemma rootExp_clock_le {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) (hT1 : T ≤ 1) :
    t ^ rootExp ≤ T ^ (Freedman.aStarPar / 2) := by
  refine (Real.rpow_le_rpow ht.le htT rootExp_pos.le).trans
    (Real.rpow_le_rpow_of_exponent_ge (ht.trans_le htT) hT1 ?_)
  unfold rootExp lagExp Freedman.aStarPar Freedman.sPar; norm_num

/-- Sizes of the prescribed `θ₁` and `ψ₁`. -/
theorem prescribed_sizes {P : ScaleParams} (H : HorizonConfig P) (s : ℕ) {C₀ Λ₀ C_ρ₀ Λ C_ρ : ℝ}
    (hC₀ : 1 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀) (hΛ : 0 ≤ Λ) (hΛle : Λ ≤ Λ₀) (hCρ : 0 ≤ C_ρ)
    (hCρle : C_ρ ≤ C_ρ₀) :
    let t := H.clock (s + 1)
    let θ := 2 * resetCinv C₀ t * (Λ * H.clock s ^ lagExp)
    let ψ := 2 * resetCinv C₀ t * lagBPlus H s Λ C_ρ
    0 ≤ θ ∧ 0 ≤ ψ ∧ θ ≤ 4 * C₀ * Λ₀ * (t ^ lagExp * Real.log (2 / t)) ∧
      θ ≤ 4 * C₀ * Λ₀ * rootEps t ∧
      ψ ≤ 4 * C₀ * (1 + (Λ₀ + C_ρ₀ + 1) * Λ₀) * (t ^ psiExp * Real.log (2 / t)) := by
  intro t θ ψ
  have hts : t = P.q * H.clock s := H.clock_succ s
  have hT : 0 < H.clock s := H.clock_pos s
  have hT1 : H.clock s ≤ 1 := H.clock_le_one s
  have ht : 0 < t := H.clock_pos _
  have ht1 : t ≤ 1 := H.clock_le_one _
  have hℓ := log_two_div_ge ht ht1
  have hℓ0 : 0 < Real.log (2 / t) := by linarith
  have hTl := entering_rpow_le ht P.hq_lo hT hts lagExp_pos.le lagExp_le_one
  have hTp := entering_rpow_le ht P.hq_lo hT hts psiExp_pos.le (psiExp_le_half.trans (by norm_num))
  have hTl0 : 0 < H.clock s ^ lagExp := Real.rpow_pos_of_pos hT _
  have hTl1 : H.clock s ^ lagExp ≤ 1 := Real.rpow_le_one hT.le hT1 lagExp_pos.le
  have hTb : 0 ≤ H.clock s ^ bPlusExp P := Real.rpow_nonneg hT.le _
  have hCi : resetCinv C₀ t = C₀ * Real.log (2 / t) := rfl
  have hroot : rootExp ≤ lagExp := by have := lagExp_pos; unfold rootExp; linarith
  have hθL : θ ≤ 4 * C₀ * Λ₀ * (t ^ lagExp * Real.log (2 / t)) := by
    change 2 * resetCinv C₀ t * (Λ * H.clock s ^ lagExp) ≤ _
    rw [hCi]
    calc 2 * (C₀ * Real.log (2 / t)) * (Λ * H.clock s ^ lagExp)
        ≤ 2 * (C₀ * Real.log (2 / t)) * (Λ₀ * (2 * t ^ lagExp)) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, hθL, hθL.trans
    (mul_le_mul_of_nonneg_left (rpow_mul_log_le_rootEps ht ht1 hroot) (by positivity)), ?_⟩
  · change 0 ≤ 2 * resetCinv C₀ t * (Λ * H.clock s ^ lagExp)
    rw [hCi]; positivity
  · change 0 ≤ 2 * resetCinv C₀ t * lagBPlus H s Λ C_ρ
    rw [hCi]; unfold lagBPlus; positivity
  have k1 : H.clock s ^ bPlusExp P ≤ H.clock s ^ psiExp :=
    Real.rpow_le_rpow_of_exponent_ge hT hT1 (psiExp_le_bPlusExp P)
  have k2 : Real.sqrt (H.clock s) ≤ H.clock s ^ psiExp := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hT hT1 psiExp_le_half
  have k3 : Λ * H.clock s ^ lagExp ≤ Λ₀ := by
    calc _ ≤ Λ₀ * 1 := by gcongr
      _ = Λ₀ := mul_one _
  change 2 * resetCinv C₀ t * lagBPlus H s Λ C_ρ ≤ _
  rw [hCi]; unfold lagBPlus
  calc 2 * (C₀ * Real.log (2 / t)) * (H.clock s ^ bPlusExp P + Real.sqrt (H.clock s) *
          ((Λ * H.clock s ^ lagExp + C_ρ + 1) * (Λ * H.clock s ^ lagExp)))
      ≤ 2 * (C₀ * Real.log (2 / t)) * (H.clock s ^ psiExp + H.clock s ^ psiExp *
          ((Λ₀ + C_ρ₀ + 1) * Λ₀)) := by gcongr
    _ = 2 * (C₀ * Real.log (2 / t)) * (1 + (Λ₀ + C_ρ₀ + 1) * Λ₀) * H.clock s ^ psiExp := by ring
    _ ≤ 2 * (C₀ * Real.log (2 / t)) * (1 + (Λ₀ + C_ρ₀ + 1) * Λ₀) * (2 * t ^ psiExp) := by gcongr
    _ = _ := by ring

end

end Anderson3D.GapAJoin
