import Anderson3D.GapAReset2Core
import Anderson3D.GapAReset

/-!
# Part A: the reset root at stage level, for both resets

Compare Lemma 6.1 of the spectral paper.

* `ResetCoords`: coordinate bounds on the pre-reset state (no root mentioned).
* `ResetInputs`: the inverse bounds and smallness inputs of `SweepReset.stage_reset_exists_unique`.
* `stage_reset_ball_spec` (R1): a root of `U(r + z) = 0` exists in the ball `‖z‖ ≤ b`, and **every**
  ball root has the sharp `ℓ∞` and `B₊` bounds.
* `stage_reset_fields`: all reset-root fields (`hz, hBP, hU_zero, hκ_post, hWdiag`) for any ball
  root, on an arbitrary `GlobalStageState`. It serves the first reset (`st = st_sweep`) and the
  second one (`st` = the commit state).
* `preResetAnalytic_of_core` (R3): `PreResetAnalytic` from `PreResetCore` and a ball root.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools
open scoped Matrix

noncomputable section

/-- Coordinate bounds on a pre-reset state. -/
structure ResetCoords {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (c_r A_min M_G M_A M_a M_r ρ : ℝ) : Prop where
  hcr : 0 < c_r
  hAmin : 0 < A_min
  hMG : 0 ≤ M_G
  hMA : 0 ≤ M_A
  hMa : 0 ≤ M_a
  hMr : 0 ≤ M_r
  hρ : ρ < 1
  hr_im : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im
  hA_lo : ∀ i ∈ st.activeSet, A_min ≤ ‖st.siteA i‖
  hA_hi : ∀ i ∈ st.activeSet, ‖st.siteA i‖ ≤ M_A
  hGdiag : ∀ i ∈ st.activeSet, ‖st.fullRes i i‖ ≤ M_G
  ha_hi : ∀ i ∈ st.activeSet, |(st.site i).a| ≤ M_a
  hr_hi : ∀ i ∈ st.activeSet, ‖(st.site i).rExact‖ ≤ M_r
  hB_pre : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st.activeK)) ρ

/-- Inverse bounds and smallness inputs of the reset fixed point
(`SweepReset.stage_reset_exists_unique`), with `R_F` the row-sum bound of `F`, `b` the ball radius
and `C_inv` the bound of `A (1 - K)⁻¹` in `ℓ∞` and `B₊`. -/
structure ResetInputs {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (c_r A_min M_G M_A M_a M_r R_F b C_inv : ℝ) : Prop where
  hRF : 0 ≤ R_F
  hb : 0 < b
  hbc : b ≤ c_r / 2
  hCinv : 0 ≤ C_inv
  hFrow : ∀ i : {x // x ∈ st.activeSet}, ∑ j : {x // x ∈ st.activeSet}, st.activeF i j ≤ R_F
  hP_linf : ∀ v : {x // x ∈ st.activeSet} → ℂ,
    ‖fun i => st.siteA i.1 * ((1 - st.activeK)⁻¹ *ᵥ v) i‖ ≤ C_inv * ‖v‖
  hP_BPlus : ∀ v : {x // x ∈ st.activeSet} → ℂ,
    ResetGeom.ResetParams.weightedBPlus st.activeF st.t
        (fun i => st.siteA i.1 * ((1 - st.activeK)⁻¹ *ᵥ v) i) ≤
      C_inv * ResetGeom.ResetParams.weightedBPlus st.activeF st.t v
  hcontr :
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r); let C_BP := Real.sqrt R_F + Real.sqrt st.t; let M_a2 := 2 * M_a + 2 * st.t * M_r
    let M_G' := M_G + 2 * C_G * C_row * C_BP * (c_r / 2)
    let C_L := max (2 * M_a / A_min)
      (M_A * (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) + M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) + st.t * (2 * M_G' + 4 * C_G ^ 2 * (c_r / 2)))
    C_inv * C_L * (‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ + b) ≤ 1 / 2
  hself : C_inv * ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ ≤ b / 2
  habsorb :
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r); let C_BP := Real.sqrt R_F + Real.sqrt st.t; let M_a2 := 2 * M_a + 2 * st.t * M_r
    let M_G' := M_G + 2 * C_G * C_row * C_BP * (c_r / 2); let C_T := max (2 * M_a / A_min) (C_BP * (M_A * (C_G * (2 / c_r) * C_row) + M_a2 * (2 * C_G * C_row)) + st.t * M_G')
    C_inv * C_T * (‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ + b) ≤ 1 / 2

/-- **R1. Stage-level ball specification of the reset root.** A root exists in the ball, and every
ball root has the sharp displacement bounds. -/
theorem stage_reset_ball_spec {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L)
    (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ)
    (hTT : IsUnit (termBlockReal st).det) {c_r A_min M_G M_A M_a M_r R_F b C_inv ρ : ℝ}
    (hc : ResetCoords st c_r A_min M_G M_A M_a M_r ρ)
    (hi : ResetInputs st c_r A_min M_G M_A M_a M_r R_F b C_inv) :
    (∃ z : {i // i ∈ st.activeSet} → ℂ, ‖z‖ ≤ b ∧
      (stageResetParams st ht hℓ hTT).siteU ((fun i => (st.site i.1).rExact) + z) = 0) ∧
    ∀ z : {i // i ∈ st.activeSet} → ℂ, ‖z‖ ≤ b →
      (stageResetParams st ht hℓ hTT).siteU ((fun i => (st.site i.1).rExact) + z) = 0 →
      ‖z‖ ≤ 2 * C_inv * ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ ∧
      ResetGeom.ResetParams.weightedBPlus st.activeF st.t z ≤
        2 * C_inv * ResetGeom.ResetParams.weightedBPlus st.activeF st.t (fun i => st.siteU i.1) := by
  let P_r := stageResetParams st ht hℓ hTT
  let r_pre : {i // i ∈ st.activeSet} → ℂ := fun i => (st.site i.1).rExact
  let u_pre : {i // i ∈ st.activeSet} → ℂ := fun i => st.siteU i.1
  rcases stage_schur_bridge hL st ht hℓ hTT (fun i hj => lt_of_lt_of_le hc.hcr (hc.hr_im i hj)) with
    ⟨_, _, hG_eq, hA_eq, hU_eq, _, hK_eq, hF_eq, _⟩
  have hU_vec : u_pre = P_r.siteU r_pre := funext hU_eq
  have hPt : P_r.t = st.t := rfl
  have hA_ne : ∀ i, P_r.siteA r_pre i ≠ 0 := fun i =>
    norm_pos_iff.1 (lt_of_lt_of_le hc.hAmin (by rw [← hA_eq i]; exact hc.hA_lo i.1 i.2))
  have hB_pre := hc.hB_pre
  have hρ := hc.hρ
  have hIK : IsUnit (1 - P_r.matK r_pre).det := by
    apply ResetGeom.isUnit_det_of_mulVec_injective; intro v hv
    have hBv : (((1 : ℂ) / 2) • (1 + st.activeK)) *ᵥ v = v := by
      rw [← hK_eq] at hv; funext i; have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have h1 : ∑ j, ((if i = j then (1 : ℂ) else 0) + st.activeK i j) * v j =
          2 * v i - ∑ j, ((if i = j then (1 : ℂ) else 0) - st.activeK i j) * v j := by
        have hsum : ∑ j : {x // x ∈ st.activeSet}, (if i = j then (1 : ℂ) else 0) * v j = v i := by simp [ite_mul]
        have hadd : ∑ j, ((if i = j then (1 : ℂ) else 0) + st.activeK i j) * v j +
            ∑ j, ((if i = j then (1 : ℂ) else 0) - st.activeK i j) * v j = 2 * v i := by
          rw [← Finset.sum_add_distrib]
          calc ∑ j, (((if i = j then (1 : ℂ) else 0) + st.activeK i j) * v j +
                  ((if i = j then (1 : ℂ) else 0) - st.activeK i j) * v j)
              = ∑ j, (2 : ℂ) * ((if i = j then (1 : ℂ) else 0) * v j) := Finset.sum_congr rfl fun _ _ => by ring
            _ = 2 * v i := by rw [← Finset.mul_sum, hsum]
        linear_combination hadd
      calc ∑ j, ((1 : ℂ) / 2 * ((if i = j then (1 : ℂ) else 0) + st.activeK i j)) * v j
          = ((1 : ℂ) / 2) * ∑ j, ((if i = j then (1 : ℂ) else 0) + st.activeK i j) * v j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = v i := by rw [h1, hi]; ring
    have hle : Traces.vecNorm v ≤ ρ * Traces.vecNorm v := by have := hB_pre.2 v; rw [hBv] at this; exact this
    have hv0 : Traces.vecNorm v = 0 := by nlinarith [Traces.vecNorm_nonneg v]
    have hsq0 : Traces.vecNormSq v = 0 := by rw [← Traces.vecNorm_sq, hv0]; norm_num
    funext i; exact norm_eq_zero.1 (sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsq0 i (Finset.mem_univ i)))
  have hT := P_r.resetT_bounds_and_lipschitz r_pre hc.hcr hc.hAmin hc.hMG hc.hMA hc.hMa hc.hMr hi.hRF
    (fun i => hc.hr_im i.1 i.2) (fun i => by rw [← hA_eq i]; exact hc.hA_lo i.1 i.2)
    (fun i => by rw [← hA_eq i]; exact hc.hA_hi i.1 i.2)
    (fun i => by rw [← hG_eq i i]; exact hc.hGdiag i.1 i.2)
    (fun i => hc.ha_hi i.1 i.2) (fun i => hc.hr_hi i.1 i.2)
    (fun i => by rw [← hF_eq]; exact hi.hFrow i)
  obtain ⟨zs, ⟨hzs_b, hzs_U, hzs_inf, hzs_BP⟩, -⟩ := stage_reset_exists_unique hL st ht hℓ hTT
    r_pre hc.hcr hc.hAmin hc.hMG hc.hMA hc.hMa hc.hMr hi.hRF hi.hb hi.hbc hi.hCinv hc.hρ hc.hr_im
    hc.hA_lo hc.hA_hi hc.hGdiag hc.ha_hi hc.hr_hi hi.hFrow hc.hB_pre hi.hP_linf hi.hP_BPlus
    hi.hcontr hi.hself hi.habsorb
  have hrz_pos : ∀ i, 0 < ((r_pre + zs) i).im := fun i => by
    have h1 := hc.hr_im i.1 i.2
    have h2 := (abs_le.1 (Complex.abs_im_le_norm (zs i))).1
    have h3 := (norm_le_pi_norm zs i).trans hzs_b
    have h4 := hi.hbc
    have h5 := hc.hcr
    show 0 < ((st.site i.1).rExact + zs i).im
    rw [Complex.add_im]; linarith
  have hbr := updateActiveR_schur_bridge hL st ht hℓ hTT (r_pre + zs) r_pre hrz_pos
  have hzsU : P_r.siteU (r_pre + zs) = 0 := by
    funext i; rw [← hbr.2.2.2.2.1 i]; exact hzs_U i
  refine ⟨⟨zs, hzs_b, hzsU⟩, fun z hz hzU => ?_⟩
  have hz_eq : z = zs := GapAReset.resetParams_ball_unique P_r r_pre hA_ne hIK hi.hCinv
    (fun v => by
      have hv := hi.hP_linf v; rw [hK_eq] at hv; simpa only [hA_eq] using hv)
    (fun z₁ z₂ h1 h2 => hT.2.2 hi.hb.le hi.hbc z₁ z₂ h1 h2)
    (by rw [hPt, ← hU_vec]; exact hi.hcontr) hz hzs_b hzU hzsU
  subst hz_eq
  exact ⟨hzs_inf, hzs_BP⟩

/-- **All reset-root fields for any ball root**, on an arbitrary state. The `κ` bound is taken from
pre-reset bounds `c_κ₀, C_κ₀` with margin `2 θ / c_r²`. -/
theorem stage_reset_fields {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L)
    (ht : 0 < st.t) (hTT : IsUnit (termBlockReal st).det)
    {c_r A_min M_G M_A M_a M_r R_F b C_inv ρ : ℝ}
    (hc : ResetCoords st c_r A_min M_G M_A M_a M_r ρ)
    (hi : ResetInputs st c_r A_min M_G M_A M_a M_r R_F b C_inv)
    {c_ℓ θ ψ M_diag c_κ C_κ c_κ₀ C_κ₀ : ℝ} (hcℓ : 0 < c_ℓ)
    (hell : ∀ i ∈ st.activeSet, c_ℓ ≤ (st.site i).ℓ) (hθ4 : θ / c_r ≤ 1 / 4)
    (hθ : 2 * C_inv * ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ ≤ θ)
    (hψ : 2 * C_inv * ResetGeom.ResetParams.weightedBPlus st.activeF st.t (fun i => st.siteU i.1) ≤ ψ)
    (hMd : (θ / c_ℓ + ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖) *
      ((2 * M_r + θ) / c_ℓ + ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖) ≤ M_diag)
    (hκ₀ : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
      let κ := ((st.site i).a : ℂ) + ((st.site i).rExact)⁻¹
      c_κ₀ ≤ -κ.im ∧ -κ.im ≤ C_κ₀ ∧ ‖κ‖ ≤ C_κ₀)
    (hκ_lo : c_κ ≤ c_κ₀ - 2 * θ / c_r ^ 2) (hκ_hi : C_κ₀ + 2 * θ / c_r ^ 2 ≤ C_κ)
    (z : {i // i ∈ st.activeSet} → ℂ) (hz : ‖z‖ ≤ b)
    (hU : ∀ (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ)
      (hTT : IsUnit (termBlockReal st).det),
      (stageResetParams st ht hℓ hTT).siteU ((fun i => (st.site i.1).rExact) + z) = 0) :
    ‖z‖ ≤ θ ∧ ResetGeom.ResetParams.weightedBPlus st.activeF st.t z ≤ ψ ∧
    (∀ i : {x // x ∈ st.activeSet}, (st.site i.1).kind = .coupled →
      let κ := ((st.site i.1).a : ℂ) + ((st.site i.1).rExact + z i)⁻¹
      c_κ ≤ -κ.im ∧ -κ.im ≤ C_κ ∧ ‖κ‖ ≤ C_κ) ∧
    (∀ (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ)
      (hTT : IsUnit (termBlockReal st).det) (i : {x // x ∈ st.activeSet}),
      ‖((stageResetParams st ht hℓ hTT).siteWdiag ((fun k => (st.site k.1).rExact) + z) i) ^ 2 -
        ((stageResetParams st ht hℓ hTT).siteWdiag (fun k => (st.site k.1).rExact) i) ^ 2‖ ≤ M_diag) := by
  have hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ := fun i h => lt_of_lt_of_le hcℓ (hell i h)
  obtain ⟨hz_inf, hz_BP⟩ := (stage_reset_ball_spec hL st ht hℓ hTT hc hi).2 z hz (hU ht hℓ hTT)
  have hzθ : ‖z‖ ≤ θ := hz_inf.trans hθ
  refine ⟨hzθ, hz_BP.trans hψ, fun i hk => ?_, fun ht' hℓ' hTT' i => ?_⟩
  · intro κ
    obtain ⟨h1, h2, h3⟩ := hκ₀ i.1 i.2 hk
    have hd := GapAReset.inv_shift_norm_le (st.site i.1).rExact (z i) hc.hcr (hc.hr_im i.1 i.2)
      ((norm_le_pi_norm z i).trans hzθ) hθ4
    have heq : κ = (((st.site i.1).a : ℂ) + ((st.site i.1).rExact)⁻¹) +
        (((st.site i.1).rExact + z i)⁻¹ - ((st.site i.1).rExact)⁻¹) := by
      simp only [κ]; ring
    have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hd)
    have hn := norm_add_le (((st.site i.1).a : ℂ) + ((st.site i.1).rExact)⁻¹)
      (((st.site i.1).rExact + z i)⁻¹ - ((st.site i.1).rExact)⁻¹)
    rw [heq]
    refine ⟨?_, ?_, by linarith⟩ <;> rw [Complex.add_im] <;> linarith [him.1, him.2]
  · have hbr := stage_schur_bridge hL st ht' hℓ' hTT'
      (fun i hj => lt_of_lt_of_le hc.hcr (hc.hr_im i hj))
    have hU_vec : (stageResetParams st ht' hℓ' hTT').siteU (fun k => (st.site k.1).rExact) =
        fun i : {x // x ∈ st.activeSet} => st.siteU i.1 := (funext hbr.2.2.2.2.1).symm
    have h := GapAReset.wdiag_sq_diff_le (stageResetParams st ht' hℓ' hTT')
      (fun k => (st.site k.1).rExact) z hcℓ (fun k => hell k.1 k.2) (fun k => hc.hr_hi k.1 k.2) hzθ
      (hU ht' hℓ' hTT') i
    rw [hU_vec] at h
    exact h.trans hMd

/-! ## The first reset -/

/-- `ρ_pre < 1` follows from the shifted-cap margin. -/
theorem PreResetCore.rho_lt_one {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}
    {st : GlobalStageState H.L} (C : PreResetCore P H s st) : C.ρ_pre < 1 := by
  have hts : 0 < st.t := C.ht_sw ▸ H.clock_pos (s + 1)
  have hm := C.hB_margin
  dsimp only at hm
  have h1 := C.hcr_pos
  have h2 := C.hcr_le
  have h3 := C.hMA
  have h4 := C.hMA'
  have h5 := C.hMdiag
  have h6 := C.hθ0
  have h7 := P.hMaux_pos
  have h8 : 0 < C.C_r_pre := by linarith
  have h9 := P.hρ_lt1
  have hpos : 0 ≤ (st.t * C.M_diag + (4 * (C.M_A + C.M_A') *
      (2 * P.M_aux + 2 * st.t * C.C_r_pre + st.t * C.θ₁) * Real.sqrt (C.M_G / C.c_r_pre) ^ 2 +
      6 * C.M_A ^ 2 * Real.sqrt (C.M_G / C.c_r_pre) ^ 2 / C.c_r_pre) * C.θ₁) / 2 := by positivity
  linarith

/-- The coordinate bounds of the reset, from the core and the auxiliary bound on `a`. -/
theorem PreResetCore.coords {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}
    {st : GlobalStageState H.L} (C : PreResetCore P H s st)
    (ha : ∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux) :
    ResetCoords st C.c_r_pre C.A_min C.M_G C.M_A P.M_aux C.C_r_pre C.ρ_pre where
  hcr := C.hcr_pos
  hAmin := C.hAmin
  hMG := C.hMG
  hMA := C.hMA
  hMa := P.hMaux_pos.le
  hMr := C.hcr_pos.le.trans C.hcr_le
  hρ := C.rho_lt_one
  hr_im := fun i h => (C.hr_pre i h).1
  hA_lo := fun i h => (C.hA_pre i h).1
  hA_hi := fun i h => (C.hA_pre i h).2.1
  hGdiag := C.hGdiag
  ha_hi := ha
  hr_hi := fun i h => (C.hr_pre i h).2.2
  hB_pre := C.hB_pre

/-- The reset inputs of the first reset against a core: the fixed-point inputs, the size of the lag
vector against `θ₁, ψ₁, M_diag`, and a pre-reset `κ` bound with margin `2 θ₁ / c_r_pre²`. No field
mentions the root. -/
structure FirstResetInputs {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}
    {st : GlobalStageState H.L} (C : PreResetCore P H s st) (R_F b C_inv c_κ₀ C_κ₀ : ℝ) : Prop where
  inputs : ResetInputs st C.c_r_pre C.A_min C.M_G C.M_A P.M_aux C.C_r_pre R_F b C_inv
  hθ : 2 * C_inv * ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ ≤ C.θ₁
  hψ : 2 * C_inv * ResetGeom.ResetParams.weightedBPlus st.activeF st.t (fun i => st.siteU i.1) ≤ C.ψ₁
  hMd : (C.θ₁ / P.c_ell + ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖) *
    ((2 * C.C_r_pre + C.θ₁) / P.c_ell + ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖) ≤ C.M_diag
  hκ₀ : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
    let κ := ((st.site i).a : ℂ) + ((st.site i).rExact)⁻¹
    c_κ₀ ≤ -κ.im ∧ -κ.im ≤ C_κ₀ ∧ ‖κ‖ ≤ C_κ₀
  hκ_lo : P.c_κ ≤ c_κ₀ - 2 * C.θ₁ / C.c_r_pre ^ 2
  hκ_hi : C_κ₀ + 2 * C.θ₁ / C.c_r_pre ^ 2 ≤ P.C_κ

/-- **R3. `PreResetAnalytic` from the core, the reset inputs and any ball root.** -/
def preResetAnalytic_of_core {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}
    {st : GlobalStageState H.L} (C : PreResetCore P H s st)
    (hell : ∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ)
    (ha : ∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux) {R_F b C_inv c_κ₀ C_κ₀ : ℝ}
    (I : FirstResetInputs C R_F b C_inv c_κ₀ C_κ₀) (z₁ rStored₁ : {i // i ∈ st.activeSet} → ℂ)
    (hz : ‖z₁‖ ≤ b)
    (hU : ∀ (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ)
      (hTT : IsUnit (termBlockReal st).det),
      (stageResetParams st ht hℓ hTT).siteU ((fun i => (st.site i.1).rExact) + z₁) = 0)
    (hstored : ∀ i : {x // x ∈ st.activeSet},
      ‖rStored₁ i - ((st.site i.1).rExact + z₁ i)‖ ≤ st.t ^ (5000 : ℕ)) :
    GapALegal.PreResetAnalytic P H s st z₁ rStored₁ :=
  have h := stage_reset_fields (by have := H.hL_ge8; omega) st (C.ht_sw ▸ H.clock_pos (s + 1))
    C.hTT_sw (C.coords ha) I.inputs P.hcell_pos hell C.hθ4 I.hθ I.hψ I.hMd I.hκ₀ I.hκ_lo I.hκ_hi
    z₁ hz hU
  C.toAnalytic z₁ rStored₁ h.1 h.2.1 hU hstored h.2.2.1 h.2.2.2

end

end Anderson3D.GapAReset2
