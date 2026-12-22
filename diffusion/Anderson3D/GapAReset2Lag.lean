import Anderson3D.GapAReset2Uniform
import Anderson3D.GapALegalRowEnd
import Anderson3D.GapCFormSharp

/-!
# The first reset from the lag bounds of the row sweep

`rootEps t = t^(s/2) log(2/t)`, `s = sPar`: the budget of `Buf0.multiscale_all_rooms` with
`α = rootExp = s/2`, at `t = t_{s+1}`.

* `first_reset_inputs_of_lag`: `FirstResetInputs`, with the ball radius `1/(K log(2/t_{s+1}))`,
  `θ₁ = 2 C_inv Λ`, `ψ₁ = 2 C_inv (B₊ bound)`, from the two lag bounds `RowSweep.Ends.lag_pow` and
  `RowSweep.Ends.bPlus_pow` (in the entering clock) and the one condition `C_b · rootEps t ≤ 1`.
* `first_reset_room_survives`: the fourth-moment and shifted-norm rooms after the reset.
* `first_reset_sharp_room`: the sharp comparison form after the reset, with explicit coefficient.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools
open scoped Matrix

noncomputable section

/-! ## 1. Scalars -/

/-- Exponent of the reset budget: half the lag exponent. -/
def rootExp : ℝ := lagExp / 2
/-- The reset budget `t^(s/2) log(2/t)`. -/
def rootEps (t : ℝ) : ℝ := t ^ rootExp * Real.log (2 / t)
/-- Exponent of the lag in `B₊`. -/
def psiExp : ℝ := Freedman.deltaPar / 4 + Freedman.etaPar / 16

lemma rootExp_pos : 0 < rootExp := by unfold rootExp lagExp Freedman.sPar; positivity
lemma lagExp_pos : 0 < lagExp := by unfold lagExp Freedman.sPar; positivity
lemma lagExp_le_one : lagExp ≤ 1 := by unfold lagExp Freedman.sPar; norm_num
lemma rootExp_le_one : rootExp ≤ 1 := by unfold rootExp lagExp Freedman.sPar; norm_num
lemma rootExp_le_eta : rootExp ≤ Freedman.etaPar / 16 := by
  unfold rootExp lagExp Freedman.sPar Freedman.etaPar; norm_num
lemma psiExp_pos : 0 < psiExp := by unfold psiExp Freedman.deltaPar Freedman.etaPar; positivity
lemma psiExp_le_half : psiExp ≤ 1 / 2 := by
  unfold psiExp Freedman.deltaPar Freedman.etaPar; norm_num

lemma psiExp_le_bPlusExp (P : ScaleParams) : psiExp ≤ bPlusExp P := by
  refine bPlusExp_lower P ?_
  have h1 := P.hd_col_ub.trans_le (min_le_right _ _)
  have hN : (0 : ℝ) < P.Nc := by exact_mod_cast P.hNc_pos
  rw [lt_div_iff₀ (by positivity)] at h1
  have : 0 < Freedman.etaPar := by unfold Freedman.etaPar; positivity
  linarith

section Scalar

variable {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
include ht ht1

lemma rootEps_pos : 0 < rootEps t := by
  have := log_two_div_ge ht ht1
  have := Real.rpow_pos_of_pos ht rootExp
  unfold rootEps; positivity

lemma rpow_le_two_rootEps {e : ℝ} (he : rootExp ≤ e) : t ^ e ≤ 2 * rootEps t := by
  have h1 := log_two_div_ge ht ht1
  have h2 := Real.rpow_le_rpow_of_exponent_ge ht ht1 he
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le rootExp)
  unfold rootEps; linarith

lemma le_two_rootEps : t ≤ 2 * rootEps t := by
  have h := rpow_le_two_rootEps ht ht1 rootExp_le_one
  rwa [Real.rpow_one] at h

lemma rpow_mul_log_le_rootEps {e : ℝ} (he : rootExp ≤ e) :
    t ^ e * Real.log (2 / t) ≤ rootEps t :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht ht1 he)
    (by linarith [log_two_div_ge ht ht1])

omit ht1 in
lemma lag_mul_log_sq : t ^ lagExp * Real.log (2 / t) ^ 2 = rootEps t ^ 2 := by
  unfold rootEps
  rw [mul_pow, ← Real.rpow_natCast (t ^ rootExp), ← Real.rpow_mul ht.le]
  congr 2; unfold rootExp; push_cast; ring

lemma psi_mul_log_le :
    t ^ psiExp * Real.log (2 / t) ≤ t ^ (Freedman.deltaPar / 4) * rootEps t := by
  unfold psiExp
  rw [Real.rpow_add ht, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_mul_log_le_rootEps ht ht1 rootExp_le_eta)
    (Real.rpow_nonneg ht.le _)

omit ht1 in
/-- Conversion from the entering clock `T` to `t = q T`. -/
lemma entering_rpow_le {q T e : ℝ} (hq : 3 / 4 < q) (hT : 0 < T) (h : t = q * T) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) : T ^ e ≤ 2 * t ^ e := by
  have h1 : T ≤ 2 * t := by rw [h]; nlinarith
  calc T ^ e ≤ (2 * t) ^ e := Real.rpow_le_rpow hT.le h1 he0
    _ = 2 ^ e * t ^ e := Real.mul_rpow (by norm_num) ht.le
    _ ≤ 2 * t ^ e := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) he1).trans_eq (Real.rpow_one 2))
        (Real.rpow_nonneg ht.le _)

/-- The condition `C · rootEps t ≤ 1` contains `t ≤ t₀` once `C ≥ 2 t₀^(-rootExp)`. -/
lemma le_of_rootEps_small {C t₀ : ℝ} (ht₀ : 0 < t₀) (hC : 2 * t₀ ^ (-rootExp) ≤ C)
    (h : C * rootEps t ≤ 1) : t ≤ t₀ := by
  by_contra hlt
  push Not at hlt
  have h1 := Real.rpow_lt_rpow ht₀.le hlt rootExp_pos
  have h2 := rpow_le_two_rootEps ht ht1 (le_refl rootExp)
  have h3 := mul_le_mul_of_nonneg_right hC (rootEps_pos ht ht1).le
  have h4 : 0 < t₀ ^ rootExp := Real.rpow_pos_of_pos ht₀ _
  rw [Real.rpow_neg ht₀.le] at h3
  have h5 : t ^ rootExp / t₀ ^ rootExp ≤ 1 := by
    calc t ^ rootExp / t₀ ^ rootExp ≤ 2 * rootEps t / t₀ ^ rootExp := by gcongr
      _ = 2 * (t₀ ^ rootExp)⁻¹ * rootEps t := by ring
      _ ≤ 1 := h3.trans h
  rw [div_le_one h4] at h5; linarith

end Scalar

/-! ## 2. The reset inputs -/

/-- **`FirstResetInputs` from the lag bounds.** All constants depend only on numeric parameter
bounds; `M₀` is any factor the user needs in front of `θ₁`. `Λ T^lagExp` and the `B₊` bound are
those of `RowSweep.Ends.lag_pow`, `RowSweep.Ends.bPlus_pow` in the entering clock `T = H.clock s`.
The smallness conditions are `C_b · rootEps t ≤ 1` and the two `κ` rooms for `ε = C_b · rootEps t`,
`t = H.clock (s + 1)`. -/
theorem first_reset_inputs_of_lag (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ M₀ : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hcell : 0 < c_ell) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀) (hM₀ : 0 ≤ M₀) :
    ∃ C₀ R_F K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 ≤ R_F ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (st : GlobalStageState H.L)
        (C : PreResetCore P H s st), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A → P.M_aux ≤ M_aux →
        P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → C.M_G ≤ M_G → c_ell ≤ P.c_ell →
        (∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ) →
        (∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux) →
        ∀ Λ C_ρ : ℝ, 0 ≤ Λ → Λ ≤ Λ₀ → 0 ≤ C_ρ → C_ρ ≤ C_ρ₀ →
        (∀ i ∈ st.activeSet, ‖st.siteU i‖ ≤ Λ * H.clock s ^ lagExp) →
        ResetGeom.ResetParams.weightedBPlus st.activeF st.t
            (fun i : {x // x ∈ st.activeSet} => st.siteU i.1) ≤
          H.clock s ^ bPlusExp P + Real.sqrt (H.clock s) *
            ((Λ * H.clock s ^ lagExp + C_ρ + 1) * (Λ * H.clock s ^ lagExp)) →
        C.θ₁ = 2 * resetCinv C₀ st.t * (Λ * H.clock s ^ lagExp) →
        C.ψ₁ = 2 * resetCinv C₀ st.t * (H.clock s ^ bPlusExp P + Real.sqrt (H.clock s) *
            ((Λ * H.clock s ^ lagExp + C_ρ + 1) * (Λ * H.clock s ^ lagExp))) →
        C_D * C.θ₁ ≤ C.M_diag →
        C_b * rootEps st.t ≤ 1 →
        ∀ c_κ₀ C_κ₀ : ℝ,
        (∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
          let κ := ((st.site i).a : ℂ) + ((st.site i).rExact)⁻¹
          c_κ₀ ≤ -κ.im ∧ -κ.im ≤ C_κ₀ ∧ ‖κ‖ ≤ C_κ₀) →
        P.c_κ ≤ c_κ₀ - C_b * rootEps st.t → C_κ₀ + C_b * rootEps st.t ≤ P.C_κ →
        FirstResetInputs C R_F (1 / (K * Real.log (2 / st.t))) (resetCinv C₀ st.t) c_κ₀ C_κ₀ ∧
          C.θ₁ ≤ C_b * (st.t ^ lagExp * Real.log (2 / st.t)) ∧
          C.θ₁ ≤ C_b * rootEps st.t ∧ M₀ * C.θ₁ ≤ C_b * rootEps st.t ∧
          C.ψ₁ ≤ C_b * (st.t ^ psiExp * Real.log (2 / st.t)) := by
  obtain ⟨C₀, R_F, K, t₀, hC₀, hRF, hK, ht₀, ht₀1, H'⟩ :=
    first_reset_inputs_uniform c_r c_A M_G C_A M_aux C_r ρ C_met hcr hcA hCA hMa hCr hρ0 hρ1
  let B₀ : ℝ := 4 * C₀ * Λ₀
  let Cψ : ℝ := 4 * C₀ * (1 + (Λ₀ + C_ρ₀ + 1) * Λ₀)
  have hB₀ : 0 ≤ B₀ := by positivity
  have hCψ : 0 ≤ Cψ := by positivity
  have hr₀ : 0 < t₀ ^ (-rootExp) := Real.rpow_pos_of_pos ht₀ _
  let C_b : ℝ := 1 + 2 * t₀ ^ (-rootExp) + 2 * K ^ 2 * Λ₀ + B₀ + M₀ * B₀ + 2 / c_r ^ 2 * B₀ + Cψ
  have n1 : 0 ≤ 2 * K ^ 2 * Λ₀ := by positivity
  have n2 : 0 ≤ M₀ * B₀ := by positivity
  have n3 : 0 ≤ 2 / c_r ^ 2 * B₀ := by positivity
  have hCb1 : 1 ≤ C_b := by simp only [C_b]; linarith
  have m1 : 2 * t₀ ^ (-rootExp) ≤ C_b := by simp only [C_b]; linarith
  have m2 : 2 * K ^ 2 * Λ₀ ≤ C_b := by simp only [C_b]; linarith
  have m3 : B₀ ≤ C_b := by simp only [C_b]; linarith
  have m4 : M₀ * B₀ ≤ C_b := by simp only [C_b]; linarith
  have m5 : 2 / c_r ^ 2 * B₀ ≤ C_b := by simp only [C_b]; linarith
  have m6 : Cψ ≤ C_b := by simp only [C_b]; linarith
  clear_value C_b
  let C_D : ℝ := (1 / c_ell + 1) * ((2 * C_r + 1) / c_ell + 1)
  refine ⟨C₀, R_F, K, C_b, C_D, hC₀, hRF, hK, hCb1, by positivity, ?_⟩
  intro P H s st C g1 g2 g3 g4 g5 g6 g7 g8 g9 hell ha Λ C_ρ hΛ hΛle hCρ hCρle hU hB hθeq hψeq hMd
    hsmall c_κ₀ C_κ₀ hκ₀ hκlo hκhi
  have hts : st.t = P.q * H.clock s := by rw [C.ht_sw, H.clock_succ]
  have hT : 0 < H.clock s := H.clock_pos s
  have hT1 : H.clock s ≤ 1 := H.clock_le_one s
  have ht : 0 < st.t := by rw [C.ht_sw]; exact H.clock_pos _
  have ht1 : st.t ≤ 1 := by rw [C.ht_sw]; exact H.clock_le_one _
  have hx := rootEps_pos ht ht1
  have hℓ := log_two_div_ge ht ht1
  have hℓ0 : 0 < Real.log (2 / st.t) := by linarith
  have htt : st.t ≤ t₀ := le_of_rootEps_small ht ht1 ht₀ m1 hsmall
  have hTl := entering_rpow_le ht P.hq_lo hT hts lagExp_pos.le lagExp_le_one
  have hTp := entering_rpow_le ht P.hq_lo hT hts psiExp_pos.le (psiExp_le_half.trans (by norm_num))
  have hTl0 : 0 < H.clock s ^ lagExp := Real.rpow_pos_of_pos hT _
  have hTl1 : H.clock s ^ lagExp ≤ 1 := Real.rpow_le_one hT.le hT1 lagExp_pos.le
  have hCi : resetCinv C₀ st.t = C₀ * Real.log (2 / st.t) := rfl
  have hCi1 : 1 ≤ 2 * resetCinv C₀ st.t := by
    rw [hCi]
    have := mul_le_mul hC₀ hℓ (by norm_num) (by linarith)
    linarith
  have hΛT : 0 ≤ Λ * H.clock s ^ lagExp := by positivity
  let u : ℝ := ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖
  have hu0 : 0 ≤ u := norm_nonneg _
  have hu : u ≤ Λ * H.clock s ^ lagExp :=
    (pi_norm_le_iff_of_nonneg hΛT).2 fun i => hU i.1 i.2
  -- sizes of `θ₁`, `ψ₁`
  have hroot : rootExp ≤ lagExp := by have := lagExp_pos; unfold rootExp; linarith
  have hθL : C.θ₁ ≤ B₀ * (st.t ^ lagExp * Real.log (2 / st.t)) := by
    rw [hθeq, hCi]
    calc 2 * (C₀ * Real.log (2 / st.t)) * (Λ * H.clock s ^ lagExp)
        ≤ 2 * (C₀ * Real.log (2 / st.t)) * (Λ₀ * (2 * st.t ^ lagExp)) := by gcongr
      _ = B₀ * (st.t ^ lagExp * Real.log (2 / st.t)) := by simp only [B₀]; ring
  have hθB : C.θ₁ ≤ B₀ * rootEps st.t :=
    hθL.trans (mul_le_mul_of_nonneg_left (rpow_mul_log_le_rootEps ht ht1 hroot) hB₀)
  have hθL' : C.θ₁ ≤ C_b * (st.t ^ lagExp * Real.log (2 / st.t)) :=
    hθL.trans (mul_le_mul_of_nonneg_right m3 (mul_nonneg (Real.rpow_nonneg ht.le _) hℓ0.le))
  have hscale : ∀ a : ℝ, a ≤ C_b → a * rootEps st.t ≤ C_b * rootEps st.t := fun a h =>
    mul_le_mul_of_nonneg_right h hx.le
  have hθε : C.θ₁ ≤ C_b * rootEps st.t := hθB.trans (hscale _ m3)
  have hθ1 : C.θ₁ ≤ 1 := hθε.trans hsmall
  have hθM : M₀ * C.θ₁ ≤ C_b * rootEps st.t := by
    refine (mul_le_mul_of_nonneg_left hθB hM₀).trans ?_
    rw [← mul_assoc]; exact hscale _ m4
  have hψB : C.ψ₁ ≤ C_b * (st.t ^ psiExp * Real.log (2 / st.t)) := by
    have k1 : H.clock s ^ bPlusExp P ≤ H.clock s ^ psiExp :=
      Real.rpow_le_rpow_of_exponent_ge hT hT1 (psiExp_le_bPlusExp P)
    have k2 : Real.sqrt (H.clock s) ≤ H.clock s ^ psiExp := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hT hT1 psiExp_le_half
    have k3 : Λ * H.clock s ^ lagExp ≤ Λ₀ := by
      calc _ ≤ Λ₀ * 1 := by gcongr
        _ = Λ₀ := mul_one _
    have k4 : 0 ≤ st.t ^ psiExp * Real.log (2 / st.t) :=
      mul_nonneg (Real.rpow_nonneg ht.le _) hℓ0.le
    rw [hψeq, hCi]
    calc 2 * (C₀ * Real.log (2 / st.t)) * (H.clock s ^ bPlusExp P + Real.sqrt (H.clock s) *
            ((Λ * H.clock s ^ lagExp + C_ρ + 1) * (Λ * H.clock s ^ lagExp)))
        ≤ 2 * (C₀ * Real.log (2 / st.t)) * (H.clock s ^ psiExp + H.clock s ^ psiExp *
            ((Λ₀ + C_ρ₀ + 1) * Λ₀)) := by gcongr
      _ = 2 * (C₀ * Real.log (2 / st.t)) * (1 + (Λ₀ + C_ρ₀ + 1) * Λ₀) * H.clock s ^ psiExp := by
          ring
      _ ≤ 2 * (C₀ * Real.log (2 / st.t)) * (1 + (Λ₀ + C_ρ₀ + 1) * Λ₀) * (2 * st.t ^ psiExp) := by
          gcongr
      _ = Cψ * (st.t ^ psiExp * Real.log (2 / st.t)) := by simp only [Cψ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right m6 k4
  -- the fixed-point inputs
  have hKℓ : 0 < K * Real.log (2 / st.t) := by positivity
  have hI := H' P H s st C g1 g2 g3 g4 g5 g6 g7 g8 htt hell ha (1 / (K * Real.log (2 / st.t)))
    (by positivity) (by rw [mul_one_div, div_self hKℓ.ne'])
    (by
      rw [le_div_iff₀ hKℓ]
      change K * Real.log (2 / st.t) * u * (K * Real.log (2 / st.t)) ≤ 1
      have k5 : u ≤ Λ₀ * (2 * st.t ^ lagExp) :=
        hu.trans (mul_le_mul hΛle hTl hTl0.le hΛ₀)
      calc K * Real.log (2 / st.t) * u * (K * Real.log (2 / st.t))
          ≤ K * Real.log (2 / st.t) * (Λ₀ * (2 * st.t ^ lagExp)) *
              (K * Real.log (2 / st.t)) := by gcongr
        _ = 2 * K ^ 2 * Λ₀ * (st.t ^ lagExp * Real.log (2 / st.t) ^ 2) := by ring
        _ = 2 * K ^ 2 * Λ₀ * rootEps st.t ^ 2 := by rw [lag_mul_log_sq ht]
        _ ≤ C_b ^ 2 * rootEps st.t ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact m2.trans (by rw [sq]; exact le_mul_of_one_le_left (by linarith) hCb1)
        _ = (C_b * rootEps st.t) ^ 2 := by ring
        _ ≤ 1 := pow_le_one₀ (by positivity) hsmall)
  have hcp := C.hcr_pos
  have hθ0 := C.hθ0
  have hrm := C.hr_margin
  have hκθ : 2 * C.θ₁ / C.c_r_pre ^ 2 ≤ C_b * rootEps st.t := by
    have k7 : c_r ≤ C.c_r_pre := by linarith [hrm.1]
    calc 2 * C.θ₁ / C.c_r_pre ^ 2 ≤ 2 * C.θ₁ / c_r ^ 2 := by gcongr
      _ = 2 / c_r ^ 2 * C.θ₁ := by ring
      _ ≤ 2 / c_r ^ 2 * (B₀ * rootEps st.t) := by gcongr
      _ = 2 / c_r ^ 2 * B₀ * rootEps st.t := by ring
      _ ≤ _ := hscale _ m5
  refine ⟨{
    inputs := hI
    hθ := by rw [hθeq]; exact mul_le_mul_of_nonneg_left hu (by linarith)
    hψ := by rw [hψeq]; exact mul_le_mul_of_nonneg_left hB (by linarith)
    hMd := ?_
    hκ₀ := hκ₀
    hκ_lo := by linarith
    hκ_hi := by linarith }, hθL', hθε, hθM, hψB⟩
  -- the third condition
  change (C.θ₁ / P.c_ell + u) * ((2 * C.C_r_pre + C.θ₁) / P.c_ell + u) ≤ C.M_diag
  have huθ : u ≤ C.θ₁ := by
    rw [hθeq]; exact hu.trans (le_mul_of_one_le_left hΛT hCi1)
  have hCrp : C.C_r_pre ≤ C_r := by linarith [hrm.2]
  have hCrp0 : 0 ≤ C.C_r_pre := by linarith [C.hcr_le]
  have hPc : 0 < P.c_ell := P.hcell_pos
  refine le_trans ?_ hMd
  calc (C.θ₁ / P.c_ell + u) * ((2 * C.C_r_pre + C.θ₁) / P.c_ell + u)
      ≤ (C.θ₁ / c_ell + C.θ₁) * ((2 * C_r + 1) / c_ell + 1) := by
        have e1 : C.θ₁ / P.c_ell ≤ C.θ₁ / c_ell := by gcongr
        have e2 : (2 * C.C_r_pre + C.θ₁) / P.c_ell ≤ (2 * C_r + 1) / c_ell := by gcongr
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = C_D * C.θ₁ := by simp only [C_D]; ring

/-! ## 3. Survival of the rooms -/

/-- **The fourth-moment and shifted-norm rooms survive the first reset.** If `θ₁ ≤ C₁ rootEps t`,
`ψ₁ ≤ C₁ t^psiExp log(2/t)`, `M_diag ≤ C₁`, and before the reset the fourth sums are at most
`κ_sw t^(1+δ)` and the shifted norm at most `ρ_sw`, then after it they are at most `κ_mid t^(1+δ)`
and `ρ_mid`, once `C_b · rootEps t ≤ 1`. The constant `C_b` depends only on numeric bounds. -/
theorem first_reset_room_survives (c_r c_A M_G C_A M_aux C_r C₁ κ_sw κ_mid ρ_sw ρ_mid : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hMG : 0 ≤ M_G) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hC₁ : 0 ≤ C₁) (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < κ_mid) (hρ : ρ_sw < ρ_mid) :
    ∃ C_b : ℝ, 1 ≤ C_b ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (st : GlobalStageState H.L)
        (z₁ rStored₁ : {i // i ∈ st.activeSet} → ℂ) (An : PreResetAnalytic P H s st z₁ rStored₁),
        c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A → P.M_aux ≤ M_aux → P.C_r ≤ C_r → An.M_G ≤ M_G →
        (∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ) →
        (∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux) →
        An.θ₁ ≤ C₁ * rootEps st.t → An.ψ₁ ≤ C₁ * (st.t ^ psiExp * Real.log (2 / st.t)) →
        An.M_diag ≤ C₁ → C_b * rootEps st.t ≤ 1 →
        (∀ i : {x // x ∈ st.activeSet},
          st.activeRowFourthSum i ≤ κ_sw * st.t ^ (1 + Freedman.deltaPar)) →
        Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st.activeK)) ρ_sw →
        let st' := updateActiveR st (fun i => (st.site i.1).rExact + z₁ i) rStored₁
        (∀ i : {x // x ∈ st'.activeSet},
          st'.activeRowFourthSum i ≤ κ_mid * st'.t ^ (1 + Freedman.deltaPar)) ∧
        Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st'.activeK)) ρ_mid := by
  let La : ℝ := 2 * M_aux + 2 * C_r + C_r
  let CG : ℝ := Real.sqrt (M_G / c_r)
  let Cw : ℝ := max (1 / c_A) M_G
  let C4 : ℝ := C_A * Real.sqrt (4 * CG * Cw ^ 2 / c_r)
  have hLa : 0 ≤ La := by positivity
  have hCw : 0 ≤ Cw := hMG.trans (le_max_right _ _)
  let D₁ : ℝ := 2 * C₁ + (4 * (C_A + C_A) * La * CG ^ 2 + 6 * C_A ^ 2 * CG ^ 2 / c_r) * C₁
  have hD₁ : 0 ≤ D₁ := by positivity
  let kq : ℝ := κ_mid ^ (1 / 4 : ℝ) - κ_sw ^ (1 / 4 : ℝ)
  have hkq : 0 < kq := sub_pos.2 (Real.rpow_lt_rpow hκ0 hκ (by norm_num))
  have hks : 0 ≤ κ_sw ^ (1 / 4 : ℝ) := Real.rpow_nonneg hκ0 _
  let D₂ : ℝ := La / c_A * C₁ * κ_sw ^ (1 / 4 : ℝ) + C4 * C₁
  have hD₂ : 0 ≤ D₂ := by positivity
  have hρd : 0 < ρ_mid - ρ_sw := sub_pos.2 hρ
  refine ⟨1 + D₁ / (ρ_mid - ρ_sw) + D₂ / kq, by
    have := div_nonneg hD₁ hρd.le
    have := div_nonneg hD₂ hkq.le
    linarith, ?_⟩
  intro P H s st z₁ rStored₁ An g1 g2 g3 g4 g5 g6 hell ha hθs hψs hMs hsmall hH hB st'
  have ht : 0 < st.t := by rw [An.ht_sw]; exact H.clock_pos _
  have ht1 : st.t ≤ 1 := by rw [An.ht_sw]; exact H.clock_le_one _
  have hx := rootEps_pos ht ht1
  have hx2 := le_two_rootEps ht ht1
  have hq1 : 0 ≤ D₁ / (ρ_mid - ρ_sw) := div_nonneg hD₁ hρd.le
  have hq2 : 0 ≤ D₂ / kq := div_nonneg hD₂ hkq.le
  have e1 : D₁ * rootEps st.t ≤ ρ_mid - ρ_sw := by
    have := mul_le_mul_of_nonneg_right
      (show D₁ / (ρ_mid - ρ_sw) ≤ 1 + D₁ / (ρ_mid - ρ_sw) + D₂ / kq by linarith) hx.le
    have h1 := this.trans hsmall
    rwa [div_mul_eq_mul_div, div_le_one hρd] at h1
  have e2 : D₂ * rootEps st.t ≤ kq := by
    have := mul_le_mul_of_nonneg_right
      (show D₂ / kq ≤ 1 + D₁ / (ρ_mid - ρ_sw) + D₂ / kq by linarith) hx.le
    have h1 := this.trans hsmall
    rwa [div_mul_eq_mul_div, div_le_one hkq] at h1
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ := fun i hi =>
    lt_of_lt_of_le P.hcell_pos (hell i hi)
  have hTT := An.hTT_sw
  let P_r := stageResetParams st ht hℓ hTT
  let r : {x // x ∈ st.activeSet} → ℂ := fun k => (st.site k.1).rExact
  have hPt : P_r.t = st.t := rfl
  -- parameter comparisons
  have hcp := An.hcr_pos
  have hθ0 := An.hθ0
  have hψ0 := An.hψ0
  have hMp := P.hMaux_pos
  have hAp0 := An.hAmin
  have hrm := An.hr_margin
  have hAm := An.hA_margin
  dsimp only at hAm
  have hcC := An.hcr_le
  have hCrp0 : 0 ≤ An.C_r_pre := by linarith
  have hLAnn : 0 ≤ 2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁ := by positivity
  have hLθ : 0 ≤ (2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁) * An.θ₁ :=
    mul_nonneg hLAnn hθ0
  have c1 : c_r ≤ An.c_r_pre := by linarith [hrm.1]
  have c2 : An.C_r_pre ≤ C_r := by linarith [hrm.2]
  have c3 : c_A ≤ An.A_min := by linarith [hAm.2.1]
  have c4 : An.M_A' ≤ C_A := by linarith [hAm.2.2.2]
  have c5 : An.M_A ≤ C_A := by linarith [hAm.2.2.1]
  have hθ4 : An.θ₁ ≤ An.c_r_pre / 4 := by
    have := (div_le_iff₀ hcp).1 An.hθ4; linarith
  have hθCr : An.θ₁ ≤ C_r := by linarith
  have c6 : 2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁ ≤ La := by
    have a1 : st.t * An.C_r_pre ≤ 1 * C_r := mul_le_mul ht1 c2 hCrp0 zero_le_one
    have a2 : st.t * An.θ₁ ≤ 1 * C_r := mul_le_mul ht1 hθCr hθ0 zero_le_one
    simp only [La]; linarith
  have hθc : An.θ₁ ≤ An.c_r_pre / 2 := by linarith
  have hz := An.hz₁
  have hr_post_pos : ∀ i : {x // x ∈ st.activeSet}, 0 < ((r + z₁) i).im := fun i => by
    simp only [r, Pi.add_apply, Complex.add_im]
    linarith [(An.hr_pre i.1 i.2).1, (abs_le.1 (Complex.abs_im_le_norm (z₁ i))).1,
      (norm_le_pi_norm z₁ i).trans hz]
  have hbr := stage_schur_bridge hL3 st ht hℓ hTT
    (fun i hi => lt_of_lt_of_le hcp (An.hr_pre i hi).1)
  have hbr' := updateActiveR_schur_bridge hL3 st ht hℓ hTT (r + z₁) rStored₁ hr_post_pos
  have hAp := resetParams_siteA_pVec_perturb P_r r z₁ hcp hAp0 hMp.le (by linarith)
    hθ0 hz (fun i => (An.hr_pre i.1 i.2).1) (fun i => (An.hr_pre i.1 i.2).2.2)
    (fun i => ha i.1 i.2)
    (fun i => by rw [← hbr.2.2.2.1 i]; exact (An.hA_pre i.1 i.2).1) hAm.1
  have hAp1 : ∀ i, ‖P_r.siteA (r + z₁) i - P_r.siteA r i‖ ≤
      (2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁) * An.θ₁ := hAp.1
  have hAhi : ∀ i, ‖P_r.siteA r i‖ ≤ An.M_A := fun i => by
    rw [← hbr.2.2.2.1 i]; exact (An.hA_pre i.1 i.2).2.1
  have hA'hi : ∀ i, ‖P_r.siteA (r + z₁) i‖ ≤ An.M_A' := fun i => by
    have htri := norm_add_le (P_r.siteA r i) (P_r.siteA (r + z₁) i - P_r.siteA r i)
    rw [add_sub_cancel] at htri
    linarith [hAp1 i, hAhi i, hAm.2.2.1]
  have hGd : ∀ i, ‖P_r.matG r i i‖ ≤ An.M_G := fun i => by
    rw [← hbr.2.2.1 i i]; exact An.hGdiag i.1 i.2
  have hMGp := An.hMG
  have hMAp := An.hMA
  have hMAp' := An.hMA'
  have hMdp := An.hMdiag
  have hCGle : Real.sqrt (An.M_G / An.c_r_pre) ≤ CG :=
    Real.sqrt_le_sqrt (div_le_div₀ hMG g6 hcr c1)
  have hCwle : max (1 / An.A_min) An.M_G ≤ Cw := max_le_max (one_div_le_one_div_of_le hcA c3) g6
  have hCw0 : 0 ≤ max (1 / An.A_min) An.M_G := hMGp.trans (le_max_right _ _)
  constructor
  · -- fourth sums
    suffices key : ∀ i : {x // x ∈ st.activeSet},
        st'.activeRowFourthSum i ≤ κ_mid * st.t ^ (1 + Freedman.deltaPar) from key
    intro i
    have hpt : 0 ≤ st.t ^ (1 + Freedman.deltaPar) := Real.rpow_nonneg ht.le _
    have h4 := postReset_fourth_cap P_r r z₁ (H_pre := κ_sw * st.t ^ (1 + Freedman.deltaPar))
      hcp hAp0 hMGp hMAp' hLAnn hθ0 hθc hψ0 (mul_nonneg hκ0 hpt) hz
      (by rw [← hbr.2.2.2.2.2.2.2.1, hPt]; exact An.hBP₁)
      (fun i => (An.hr_pre i.1 i.2).1)
      (fun i => by rw [← hbr.2.2.2.1 i]; exact (An.hA_pre i.1 i.2).1) hA'hi hAp1 hGd
      (fun i => by
        have hi := hH i
        unfold GlobalStageState.activeRowFourthSum at hi
        rwa [hbr.2.2.2.2.2.2.2.1] at hi) i
    have hsum0 : 0 ≤ ∑ j : {x // x ∈ st.activeSet},
        if j = i then (0 : ℝ) else (P_r.matF (r + z₁) i j) ^ 2 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    have hpow : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 4 : ℝ)) ^ 4 = y := fun y hy => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
    have hquart : st.t ^ (1 / 4 : ℝ) * st.t ^ (Freedman.deltaPar / 4) =
        (st.t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add ht, ← Real.rpow_mul ht.le]; congr 1; ring
    let w : ℝ := (st.t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ)
    have hw : 0 ≤ w := Real.rpow_nonneg hpt _
    have hψw : st.t ^ (1 / 4 : ℝ) * An.ψ₁ ≤ w * (C₁ * rootEps st.t) := by
      calc st.t ^ (1 / 4 : ℝ) * An.ψ₁
          ≤ st.t ^ (1 / 4 : ℝ) * (C₁ * (st.t ^ (Freedman.deltaPar / 4) * rootEps st.t)) := by
            refine mul_le_mul_of_nonneg_left (hψs.trans ?_) (Real.rpow_nonneg ht.le _)
            exact mul_le_mul_of_nonneg_left (psi_mul_log_le ht ht1) hC₁
        _ = st.t ^ (1 / 4 : ℝ) * st.t ^ (Freedman.deltaPar / 4) * (C₁ * rootEps st.t) := by ring
        _ = _ := by rw [hquart]
    have hbound : (∑ j : {x // x ∈ st.activeSet},
        if j = i then (0 : ℝ) else (P_r.matF (r + z₁) i j) ^ 2) ^ (1 / 4 : ℝ) ≤
          κ_mid ^ (1 / 4 : ℝ) * w := by
      refine h4.trans ?_
      rw [Real.mul_rpow hκ0 hpt, mul_assoc (An.M_A' * _), hPt]
      have b1 : (2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁) / An.A_min * An.θ₁ ≤
          La / c_A * (C₁ * rootEps st.t) := by gcongr
      have b2 : An.M_A' * Real.sqrt (4 * Real.sqrt (An.M_G / An.c_r_pre) *
          max (1 / An.A_min) An.M_G ^ 2 / An.c_r_pre) ≤ C4 := by
        simp only [C4]; gcongr
      calc _ ≤ (1 + La / c_A * (C₁ * rootEps st.t)) * (κ_sw ^ (1 / 4 : ℝ) * w) +
            C4 * (w * (C₁ * rootEps st.t)) := by
              refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ?_
              exact mul_le_mul b2 hψw (by positivity) (by positivity)
        _ = (κ_sw ^ (1 / 4 : ℝ) + D₂ * rootEps st.t) * w := by simp only [D₂]; ring
        _ ≤ κ_mid ^ (1 / 4 : ℝ) * w := by
            refine mul_le_mul_of_nonneg_right ?_ hw
            simp only [kq] at e2; linarith
    have h4eq : st'.activeRowFourthSum i = ∑ j : {x // x ∈ st.activeSet},
        if j = i then (0 : ℝ) else (P_r.matF (r + z₁) i j) ^ 2 := by
      have hF : st'.activeF = P_r.matF (r + z₁) := hbr'.2.2.2.2.2.2.2.1
      unfold GlobalStageState.activeRowFourthSum; rw [hF]; rfl
    rw [h4eq, ← hpow _ hsum0]
    refine (pow_le_pow_left₀ (Real.rpow_nonneg hsum0 _) hbound 4).trans_eq ?_
    rw [mul_pow, hpow _ (hκ0.trans hκ.le), hpow _ hpt]
  · -- shifted norm
    have hBpre : Traces.OpNormLe (P_r.matB r) ρ_sw := by
      have h := hB
      rw [hbr.2.2.2.2.2.2.1] at h; exact h
    have hs := (postReset_shifted_cap P_r r z₁ hcp hMGp hMAp hMAp' hLAnn hMdp hθ0 hθc hz
      (fun i => (An.hr_pre i.1 i.2).1) hGd hAhi hA'hi hAp1 (An.hWdiag ht hℓ hTT) hBpre).2
    have hBpost : (((1 : ℂ) / 2) • (1 + st'.activeK)) = P_r.matB (r + z₁) := by
      have hK : st'.activeK = P_r.matK (r + z₁) := hbr'.2.2.2.2.2.2.1
      rw [hK]; rfl
    rw [hBpost]
    refine Traces.opNormLe_mono hs ?_
    have d1 : st.t * An.M_diag ≤ 2 * rootEps st.t * C₁ := mul_le_mul hx2 hMs hMdp (by positivity)
    have d2 : (4 * (An.M_A + An.M_A') * (2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁) *
        Real.sqrt (An.M_G / An.c_r_pre) ^ 2 +
        6 * An.M_A ^ 2 * Real.sqrt (An.M_G / An.c_r_pre) ^ 2 / An.c_r_pre) * An.θ₁ ≤
        (4 * (C_A + C_A) * La * CG ^ 2 + 6 * C_A ^ 2 * CG ^ 2 / c_r) * (C₁ * rootEps st.t) := by
      gcongr
    have d3 : D₁ * rootEps st.t = 2 * rootEps st.t * C₁ +
        (4 * (C_A + C_A) * La * CG ^ 2 + 6 * C_A ^ 2 * CG ^ 2 / c_r) * (C₁ * rootEps st.t) := by
      simp only [D₁]; ring
    have d4 : 0 ≤ D₁ * rootEps st.t := by positivity
    rw [hPt]
    linarith

/-! ## 4. The sharp comparison form -/

/-- `(1 - ε)⁻¹ ≤ 1 + 2 ε` for `ε ≤ 1/2`. -/
lemma inv_one_sub_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith

/-- Relative size of the sharp coefficient after the reset. -/
lemma sharp_factor_le {ε e : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) (h2 : 0 ≤ e) (h3 : e ≤ 1) :
    (1 - ε)⁻¹ * (1 + e) ^ 2 ≤ 1 + (2 * ε + 6 * e) := by
  have h4 : (1 + e) ^ 2 ≤ 1 + 3 * e := by nlinarith
  calc (1 - ε)⁻¹ * (1 + e) ^ 2 ≤ (1 + 2 * ε) * (1 + 3 * e) :=
        mul_le_mul (inv_one_sub_le h0 h1) h4 (by positivity) (by linarith)
    _ ≤ _ := by nlinarith [mul_nonneg h0 h2, mul_le_mul_of_nonneg_right h1 h2]

/-- Sharp upper bound after a relative change of the form and of the weights `p`. -/
lemma sharp_transfer {A : Type*} [Fintype A] {X_pre X_post lap D C ε e : ℝ} (p p' : A → ℝ)
    (u : A → ℂ) (hε : ε < 1) (hD : 0 ≤ D) (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hpp : ∀ i, p' i ≤ (1 + e) * p i) (hX : X_post ≤ (1 - ε)⁻¹ * X_pre)
    (hs : X_pre ≤ D * (∑ i, (p i)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C * lap) :
    X_post ≤ (1 - ε)⁻¹ * (1 + e) ^ 2 * D * (∑ i, (p' i)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
      (1 - ε)⁻¹ * C * lap := by
  have h1 : 0 < 1 - ε := by linarith
  have h2 : ∑ i, (p i)⁻¹ ^ 2 * ‖u i‖ ^ 2 ≤ (1 + e) ^ 2 * ∑ i, (p' i)⁻¹ ^ 2 * ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : (p i)⁻¹ ≤ (1 + e) * (p' i)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hp' i), inv_mul_le_iff₀ (hp i)]
      linarith [hpp i]
    calc (p i)⁻¹ ^ 2 * ‖u i‖ ^ 2 ≤ ((1 + e) * (p' i)⁻¹) ^ 2 * ‖u i‖ ^ 2 := by
          have := (inv_pos.2 (hp i)).le
          gcongr
      _ = _ := by ring
  calc X_post ≤ (1 - ε)⁻¹ * X_pre := hX
    _ ≤ (1 - ε)⁻¹ * (D * ((1 + e) ^ 2 * ∑ i, (p' i)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C * lap) := by
        refine mul_le_mul_of_nonneg_left (hs.trans ?_) (inv_pos.2 h1).le
        exact add_le_add (mul_le_mul_of_nonneg_left h2 hD) le_rfl
    _ = _ := by ring

/-- **The sharp form after the first reset.** If before the reset the sharp form holds with
`D ≤ 1 + q t_s^k + C₁ t_s^(a*/2)` and constant `C_s`, and `θ₁ ≤ C₂ t^lagExp log(2/t)`, then
after it the sharp form holds with explicit `D' = (1 - ε)⁻¹ (1 + ε_p)² D` and
`C_s' = (1 - ε)⁻¹ C_s`, and `D' ≤ 1 + q t_s^k + C₁' t_s^(a*/2)`, `C_s' ≤ (1 + C_b rootEps t) C_s`,
for any fixed `C₁' > C₁`, once `C_b · rootEps t ≤ 1`. The loss in `C_s` is summable over stages. -/
theorem first_reset_sharp_room (c_r c_A M_aux C_r C₂ C₁ C₁' : ℝ) (hcr : 0 < c_r) (hcA : 0 < c_A)
    (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r) (hC₂ : 0 ≤ C₂) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C_b : ℝ, 1 ≤ C_b ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (st : GlobalStageState H.L)
        (z₁ rStored₁ : {i // i ∈ st.activeSet} → ℂ) (An : PreResetAnalytic P H s st z₁ rStored₁),
        c_r ≤ P.c_r → c_A ≤ P.c_A → P.M_aux ≤ M_aux → P.C_r ≤ C_r →
        (∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ) →
        (∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux) →
        An.θ₁ ≤ C₂ * (st.t ^ lagExp * Real.log (2 / st.t)) → C_b * rootEps st.t ≤ 1 →
        ∀ D C_s : ℝ, 0 ≤ D → 0 ≤ C_s → D ≤ 1 + P.q * H.clock s ^ Freedman.kPar +
          C₁ * H.clock s ^ (Freedman.aStarPar / 2) →
        GapCForm.SharpMid st D C_s →
        let st' := updateActiveR st (fun i => (st.site i.1).rExact + z₁ i) rStored₁
        let ε_form := (5 + 12 * (An.C_r_pre / An.c_r_pre) ^ 2) * (An.θ₁ / An.c_r_pre)
        let ε_p := 2 * An.θ₁ / An.c_r_pre +
          2 * (2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁) * An.θ₁ / An.A_min
        let D' := (1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D
        let C_s' := (1 - ε_form)⁻¹ * C_s
        0 ≤ D' ∧ D' ≤ 1 + P.q * H.clock s ^ Freedman.kPar +
          C₁' * H.clock s ^ (Freedman.aStarPar / 2) ∧ C_s' ≤ (1 + C_b * rootEps st.t) * C_s ∧
        GapCForm.SharpMid st' D' C_s' := by
  let La : ℝ := 2 * M_aux + 2 * C_r + C_r
  have hLa : 0 ≤ La := by positivity
  let E₁ : ℝ := (5 + 12 * (C_r / c_r) ^ 2) / c_r
  let E₂ : ℝ := 2 / c_r + 2 * La / c_A
  have hE₁ : 0 ≤ E₁ := by positivity
  have hE₂ : 0 ≤ E₂ := by positivity
  let F : ℝ := (2 * E₁ + 6 * E₂) * C₂
  have hF : 0 ≤ F := by positivity
  have hd : 0 < C₁' - C₁ := sub_pos.2 hC₁'
  let G₁ : ℝ := F * (2 + C₁) / (C₁' - C₁)
  have hG₁ : 0 ≤ G₁ := div_nonneg (by positivity) hd.le
  refine ⟨1 + F + G₁, by linarith, ?_⟩
  intro P H s st z₁ rStored₁ An g1 g2 g3 g4 hell ha hθL hsmall D C_s hD0 hCs0 hD hsharp st' ε_form ε_p
    D' C_s'
  have ht : 0 < st.t := by rw [An.ht_sw]; exact H.clock_pos _
  have ht1 : st.t ≤ 1 := by rw [An.ht_sw]; exact H.clock_le_one _
  have hx := rootEps_pos ht ht1
  have pick : ∀ a : ℝ, a ≤ 1 + F + G₁ → a * rootEps st.t ≤ 1 := fun a h =>
    (mul_le_mul_of_nonneg_right h hx.le).trans hsmall
  have p1 : F * rootEps st.t ≤ 1 := pick _ (by linarith)
  have p2 : F * (2 + C₁) * rootEps st.t ≤ C₁' - C₁ := by
    have := pick G₁ (by linarith)
    simp only [G₁] at this
    rwa [div_mul_eq_mul_div, div_le_one hd] at this
  have p3 : F * rootEps st.t ≤ (1 + F + G₁) * rootEps st.t :=
    mul_le_mul_of_nonneg_right (by linarith) hx.le
  -- parameter comparisons
  have hcp := An.hcr_pos
  have hθ0 := An.hθ0
  have hMp := P.hMaux_pos
  have hAp0 := An.hAmin
  have hrm := An.hr_margin
  have hAm := An.hA_margin
  dsimp only at hAm
  have hcC := An.hcr_le
  have hCrp0 : 0 ≤ An.C_r_pre := by linarith
  have hLAnn : 0 ≤ 2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁ := by positivity
  have hLθ := mul_nonneg hLAnn hθ0
  have c1 : c_r ≤ An.c_r_pre := by linarith [hrm.1]
  have c2 : An.C_r_pre ≤ C_r := by linarith [hrm.2]
  have c3 : c_A ≤ An.A_min := by linarith [hAm.2.1]
  have hθ4 : An.θ₁ ≤ An.c_r_pre / 4 := by
    have := (div_le_iff₀ hcp).1 An.hθ4; linarith
  have hθCr : An.θ₁ ≤ C_r := by linarith
  have c6 : 2 * P.M_aux + 2 * st.t * An.C_r_pre + st.t * An.θ₁ ≤ La := by
    have a1 : st.t * An.C_r_pre ≤ 1 * C_r := mul_le_mul ht1 c2 hCrp0 zero_le_one
    have a2 : st.t * An.θ₁ ≤ 1 * C_r := mul_le_mul ht1 hθCr hθ0 zero_le_one
    simp only [La]; linarith
  -- sizes of the relative errors
  let y : ℝ := st.t ^ lagExp * Real.log (2 / st.t)
  have hεf0 : 0 ≤ ε_form := by positivity
  have hεp0 : 0 ≤ ε_p := by positivity
  have hεf : ε_form ≤ E₁ * An.θ₁ := by
    calc ε_form ≤ (5 + 12 * (C_r / c_r) ^ 2) * (An.θ₁ / c_r) := by simp only [ε_form]; gcongr
      _ = E₁ * An.θ₁ := by simp only [E₁]; ring
  have hεp : ε_p ≤ E₂ * An.θ₁ := by
    calc ε_p ≤ 2 * An.θ₁ / c_r + 2 * La * An.θ₁ / c_A := by simp only [ε_p]; gcongr
      _ = E₂ * An.θ₁ := by simp only [E₂]; ring
  have hsum : 2 * ε_form + 6 * ε_p ≤ F * y := by
    calc 2 * ε_form + 6 * ε_p ≤ (2 * E₁ + 6 * E₂) * An.θ₁ := by linarith
      _ ≤ (2 * E₁ + 6 * E₂) * (C₂ * y) := mul_le_mul_of_nonneg_left hθL (by positivity)
      _ = F * y := by simp only [F]; ring
  have hyx : y ≤ rootEps st.t := rpow_mul_log_le_rootEps ht ht1
    (by have := lagExp_pos; unfold rootExp; linarith)
  have hsum1 : 2 * ε_form + 6 * ε_p ≤ F * rootEps st.t :=
    hsum.trans (mul_le_mul_of_nonneg_left hyx hF)
  have hεf2 : ε_form ≤ 1 / 2 := by linarith
  have hεp1 : ε_p ≤ 1 := by linarith
  have hfac := sharp_factor_le hεf0 hεf2 hεp0 hεp1
  -- `y ≤ t_s^(a*/2) rootEps t`
  have hT : 0 < H.clock s := H.clock_pos s
  have hT1 : H.clock s ≤ 1 := H.clock_le_one s
  have htT : st.t ≤ H.clock s := by
    rw [An.ht_sw, H.clock_succ]; exact mul_le_of_le_one_left hT.le P.hq_lt1.le
  have ha0 : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; positivity
  have hyT : y ≤ H.clock s ^ (Freedman.aStarPar / 2) * rootEps st.t := by
    have h1 : st.t ^ lagExp ≤ st.t ^ (Freedman.aStarPar / 2) * st.t ^ rootExp := by
      rw [← Real.rpow_add ht]
      refine Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_
      unfold rootExp lagExp Freedman.aStarPar Freedman.sPar; norm_num
    have hℓ : 0 ≤ Real.log (2 / st.t) := by linarith [log_two_div_ge ht ht1]
    calc y ≤ st.t ^ (Freedman.aStarPar / 2) * st.t ^ rootExp * Real.log (2 / st.t) :=
          mul_le_mul_of_nonneg_right h1 hℓ
      _ = st.t ^ (Freedman.aStarPar / 2) * rootEps st.t := by unfold rootEps; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le htT (by linarith)) hx.le
  have hTa0 : 0 ≤ H.clock s ^ (Freedman.aStarPar / 2) := Real.rpow_nonneg hT.le _
  have hD2 : D ≤ 2 + C₁ := by
    have h1 : P.q * H.clock s ^ Freedman.kPar ≤ 1 * 1 := by
      refine mul_le_mul P.hq_lt1.le (Real.rpow_le_one hT.le hT1 ?_) (Real.rpow_nonneg hT.le _)
        zero_le_one
      unfold Freedman.kPar; positivity
    have h2 : C₁ * H.clock s ^ (Freedman.aStarPar / 2) ≤ C₁ * 1 :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_one hT.le hT1 (by linarith)) hC₁
    linarith
  have hinv0 : 0 < (1 - ε_form)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have h1 : D' ≤ (1 + (2 * ε_form + 6 * ε_p)) * D := mul_le_mul_of_nonneg_right hfac hD0
    have h2 : (2 * ε_form + 6 * ε_p) * D ≤
        (C₁' - C₁) * H.clock s ^ (Freedman.aStarPar / 2) := by
      calc (2 * ε_form + 6 * ε_p) * D ≤ F * y * (2 + C₁) :=
            mul_le_mul hsum hD2 hD0 ((by positivity : 0 ≤ 2 * ε_form + 6 * ε_p).trans hsum)
        _ ≤ F * (H.clock s ^ (Freedman.aStarPar / 2) * rootEps st.t) * (2 + C₁) := by gcongr
        _ = F * (2 + C₁) * rootEps st.t * H.clock s ^ (Freedman.aStarPar / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right p2 hTa0
    linarith
  · refine mul_le_mul_of_nonneg_right ((inv_one_sub_le hεf0 hεf2).trans ?_) hCs0
    linarith
  -- the form after the reset
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ := fun i hi =>
    lt_of_lt_of_le P.hcell_pos (hell i hi)
  have hTT := An.hTT_sw
  let P_r := stageResetParams st ht hℓ hTT
  let r : {x // x ∈ st.activeSet} → ℂ := fun k => (st.site k.1).rExact
  have hPt : P_r.t = st.t := rfl
  have hz := An.hz₁
  have hr_post_pos : ∀ i : {x // x ∈ st.activeSet}, 0 < ((r + z₁) i).im := fun i => by
    simp only [r, Pi.add_apply, Complex.add_im]
    linarith [(An.hr_pre i.1 i.2).1, (abs_le.1 (Complex.abs_im_le_norm (z₁ i))).1,
      (norm_le_pi_norm z₁ i).trans hz]
  have hbr := stage_schur_bridge hL3 st ht hℓ hTT
    (fun i hi => lt_of_lt_of_le hcp (An.hr_pre i hi).1)
  have hbr' := updateActiveR_schur_bridge hL3 st ht hℓ hTT (r + z₁) rStored₁ hr_post_pos
  have hAlo : ∀ i, An.A_min ≤ ‖P_r.siteA r i‖ := fun i => by
    rw [← hbr.2.2.2.1 i]; exact (An.hA_pre i.1 i.2).1
  have hAp := resetParams_siteA_pVec_perturb P_r r z₁ hcp hAp0 hMp.le hCrp0
    hθ0 hz (fun i => (An.hr_pre i.1 i.2).1) (fun i => (An.hr_pre i.1 i.2).2.2)
    (fun i => ha i.1 i.2) hAlo hAm.1
  have hlap : ∀ u : {x // x ∈ st.activeSet} → ℂ,
      0 ≤ TrialUpdates.torusInvLap H.L (st.zeroPadActive u) := fun u => by
    unfold TrialUpdates.torusInvLap
    exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have ht00 : 0 ≤ st.t0 := by rw [An.ht0_sw]; exact (H.clock_pos 0).le
  have hform_pre : ∀ u : {x // x ∈ st.activeSet} → ℂ, st.activeInvForm u =
      SweepCommit.dualForm (TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r)) u := fun u => by
    unfold GlobalStageState.activeInvForm GlobalStageState.activeDirichlet
    rw [hbr.2.2.2.2.2.2.2.1]; congr 1; funext f; congr 1; funext i
    exact hbr.2.2.2.2.2.2.2.2 i
  have hform_post : ∀ u : {x // x ∈ st'.activeSet} → ℂ, st'.activeInvForm u =
      SweepCommit.dualForm (TrialUpdates.portDirichlet (P_r.pVec (r + z₁)) (P_r.matF (r + z₁))) u :=
    fun u => by
      have hF : st'.activeF = P_r.matF (r + z₁) := hbr'.2.2.2.2.2.2.2.1
      unfold GlobalStageState.activeInvForm GlobalStageState.activeDirichlet
      rw [hF]; congr 1; funext f; congr 1; funext i
      exact hbr'.2.2.2.2.2.2.2.2 i
  have hcmp := (postReset_comparison_form_A P_r r z₁ hcp hcC hθ0 An.hθ4 An.hcb_pre hz
    (fun i => (An.hr_pre i.1 i.2).1) (fun i => (An.hr_pre i.1 i.2).2.1)
    (fun i => norm_pos_iff.1 (lt_of_lt_of_le hAp0 (hAlo i)))
    (fun i => norm_pos_iff.1 (lt_of_lt_of_le (by linarith) (hAp.2.1 i)))
    (show ε_form < 1 by linarith)
    (fun u hu => by
      rw [← hform_pre u]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg ht00 ht.le) (hlap u))) An.hcb_pre.le).trans
          (An.hbroad_pre u hu).1)).2
  intro u hu
  have hX := (hcmp u hu).2
  rw [← hform_pre u, ← hform_post u] at hX
  have hPpos : ∀ i : {x // x ∈ st.activeSet}, 0 < st.siteP i.1 := fun i => by
    rw [hbr.2.2.2.2.2.2.2.2 i]
    exact div_pos (lt_of_lt_of_le hcp (An.hr_pre i.1 i.2).1) (lt_of_lt_of_le hAp0 (hAlo i))
  have hPpos' : ∀ i : {x // x ∈ st.activeSet}, 0 < st'.siteP i.1 := fun i => by
    have h1 : st'.siteP i.1 = P_r.pVec (r + z₁) i := hbr'.2.2.2.2.2.2.2.2 i
    rw [h1]
    exact div_pos (hr_post_pos i) (lt_of_lt_of_le (by linarith) (hAp.2.1 i))
  have hPle : ∀ i : {x // x ∈ st.activeSet}, st'.siteP i.1 ≤ (1 + ε_p) * st.siteP i.1 := fun i => by
    have h1 : st'.siteP i.1 = P_r.pVec (r + z₁) i := hbr'.2.2.2.2.2.2.2.2 i
    have h2 := (abs_le.1 (hAp.2.2 i)).2
    rw [hPt] at h2
    rw [h1, hbr.2.2.2.2.2.2.2.2 i]
    change _ ≤ ε_p * _ at h2
    linarith
  have hs := hsharp u hu
  rw [mul_assoc] at hs
  have hfin := sharp_transfer (fun i : {x // x ∈ st.activeSet} => st.siteP i.1)
    (fun i : {x // x ∈ st.activeSet} => st'.siteP i.1) u (show ε_form < 1 by linarith) hD0
    hPpos hPpos' hPle hX hs
  rw [mul_assoc C_s']
  exact hfin

end

end Anderson3D.GapAReset2
