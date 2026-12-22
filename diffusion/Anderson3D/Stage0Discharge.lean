import Anderson3D.StageState
import Anderson3D.RunRules
import Anderson3D.FreeGreen3D

/-!
# Anderson3D Stage-0 Free-Torus Unconditional Discharge (`M0`)

Unconditional bridge between `Anderson3D.GoldenThompson`, `Anderson3D.FreeGreen3D`,
and `Anderson3D.StageState`:

1. **Section 1 (Unconditional Bessel Discharge)**: Proves `FreeStart.bessel1D = Tools.bessel1D`
   and discharges all three Bessel calculus bounds (`C₀ = 10`, `C₁ = 20`, `C_tail = 1664`) of
   `FreeGreen3D` unconditionally from `GoldenThompson`.
2. **Section 2 (Torus Alignment Bridges)**: Proves exact alignment between `FreeStart` and
   `StageState` / `OperatorSpectral` / `ResetAndGeometry` / `TrialUpdates` / `SweepAndCommit`
   (`torusAdj3D`, `torusLinfDist`, `torusL1Dist`, `torusDFT` with exact `L^{-3/2}` factor,
   `torusLapSymbol`, `torusInvLapForm = torusInvLap`, `stage0Op`, `stage0K`, `stage0F`,
   `portDirichlet = startDirichletForm`, and `dualForm = startInverseForm`).
3. **Section 3 (Explicit Stage-0 Constants, Thresholds & Analytic Bounds)**: Proves fixed-point
   existence/uniqueness, energy Lipschitz `‖r₀(E₁) - r₀(E₂)‖ ≤ t₀⁻¹ |E₁ - E₂|`, shifted
   contraction `‖(I + K₀)/2‖ ≤ 9/10`, spatial decay, fourth-moment cap `≤ (3/4) t₀^{1.01}`,
   and both broad and sharp Comparison Form `(A)` bounds unconditionally below `stage0TimeThresh δ > 0`.
4. **Section 4 (Deterministic Energy Mesh & Parametric `Stage0StartData`)**: Constructs the
   deterministic grid `stage0MeshCuts` of polynomial size `≤ t₀^{-5005}`, piecewise-constant
   approximation `r̂₀` with `‖r̂₀(E) - r₀(E)‖ ≤ t₀^{5000}`, and parametric `mkStage0StartData`.
5. **Section 5 (Unconditional Construction on `[a, b] ⊂ (-6, 6)`)**: For any `-6 < a ≤ b < 6`,
   constructs explicit `u, v`, `ScaleParams`, `σ₀ > 0`, `HorizonConfig`, and `Stage0StartData`
   discharging `StageState.initStageState_legal` unconditionally at `s = 0`.
-/

namespace Anderson3D.Stage0Discharge

open scoped BigOperators Matrix
open Filter MeasureTheory Set Topology
open Anderson3D
open AndersonTools

noncomputable section

/-! ## Section 1: Unconditional Bessel Discharge (`FreeGreen3D` ← `GoldenThompson`) -/
section BesselDischarge

/-- Exact equality of the 1D Bessel integrals defined in `FreeGreen3D` and `GoldenThompson`. -/
theorem bessel1D_eq : FreeStart.bessel1D = Tools.bessel1D := rfl

/-- Unconditional zero-mode Bessel decay `C₀ = 10` for `FreeStart.bessel1D`. -/
theorem freeStart_bessel1D_zero_decay (s : ℝ) (hs : 0 ≤ s) :
    ‖FreeStart.bessel1D 0 s‖ ≤ (10 : ℝ) * (1 + s) ^ (-(1 : ℝ) / 2) :=
  Tools.bessel1D_zero_decay s hs

/-- Unconditional uniform-in-`m` Bessel decay `C₁ = 20` for `FreeStart.bessel1D`. -/
theorem freeStart_bessel1D_uniform_decay (m : ℤ) (s : ℝ) (hs : 0 ≤ s) :
    ‖FreeStart.bessel1D m s‖ ≤ (20 : ℝ) * (1 + s) ^ (-(1 : ℝ) / 3) :=
  Tools.bessel1D_uniform_decay m s hs

/-- Unconditional small-time Bessel spatial tail `C_tail = 1664` for `FreeStart.bessel1D`. -/
theorem freeStart_bessel1D_small_time_tail (m : ℤ) (s : ℝ) (hs : 0 ≤ s)
    (hsm : 4 * s ≤ |(m : ℝ)|) :
    ‖FreeStart.bessel1D m s‖ ≤ (1664 : ℝ) * (1 + |(m : ℝ)|) ^ (-3 : ℝ) :=
  Tools.bessel1D_small_time_tail m s hs hsm

/-- Explicit spatial-decay constant `24 * (1000 * 20 + 1664 + 4) + 1 = 520033`. -/
def stage0Cdec : ℝ := 520033

lemma stage0Cdec_eq : stage0Cdec = 24 * (1000 * (20 : ℝ) + 1664 + 4) + 1 := by
  unfold stage0Cdec; norm_num

/-- Unconditional uniform bound `‖g(z)‖ ≤ 2000` on `{Im z ≥ 0}`. -/
theorem freeGreenZero_norm_le_uncond {z : ℂ} (hz : 0 ≤ z.im) :
    ‖FreeStart.freeGreenZero z‖ ≤ 2000 :=
  (FreeStart.freeGreenZero_norm_le freeStart_bessel1D_zero_decay hz).trans (by norm_num)

/-- Unconditional imaginary-part lower bound for `g(u + i v)` up to `v = 0`. -/
theorem freeGreenZero_im_lower_bound_nonneg_uncond {δ u v : ℝ} (hδ0 : 0 < δ)
    (hu : |u| ≤ 6 - δ) (hv0 : 0 ≤ v) (hvr : v ≤ FreeStart.patchR δ) :
    (FreeStart.patchR1 δ) ^ 2 / (4 * Real.pi ^ 3) ≤
      (FreeStart.freeGreenZero ((u : ℂ) + Complex.I * (v : ℂ))).im :=
  FreeStart.freeGreenZero_im_lower_bound_nonneg freeStart_bessel1D_zero_decay hδ0 hu hv0 hvr

/-- Unconditional finite-torus spatial decay with both `-1/4` and `-betaPar` exponents. -/
theorem torusFreeGreen3D_spatial_decay_uncond (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im)
    (hαL : 4 ≤ min (z.im / 36) (1 / 3) * (L : ℝ))
    (htail : (30 / z.im) * Real.exp (-(min (z.im / 36) (1 / 3) * (L : ℝ)) / 2) ≤
      (1 + (L : ℝ)) ^ (-(1 : ℝ) / 4))
    (x : Torus3D L) :
    ‖FreeStart.torusFreeGreen3D L z x‖ ≤
        stage0Cdec * (1 + (FreeStart.torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4) ∧
      ‖FreeStart.torusFreeGreen3D L z x‖ ≤
        stage0Cdec * (1 + (FreeStart.torusLinfDist L x : ℝ)) ^ (-Freedman.betaPar) := by
  have h := FreeStart.torusFreeGreen3D_spatial_decay (C₁ := 20) (C_tail := 1664)
    (by norm_num) (by norm_num) freeStart_bessel1D_uniform_decay freeStart_bessel1D_small_time_tail
    L hz hαL htail x
  rw [← stage0Cdec_eq] at h
  have hbeta : (10 : ℝ) ^ (-5 : ℝ) = Freedman.betaPar := by
    unfold Freedman.betaPar
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  simpa only [hbeta] using h

end BesselDischarge

/-! ## Section 2: Torus Alignment Bridges (`FreeGreen3D` ↔ `StageState` / `TrialUpdates` / `SweepAndCommit`) -/
section TorusAlignment

/-- Exact agreement `FreeStart.torusAdj3D L = Operator.torusAdj3D L` for every `L : ℕ`. -/
theorem torusAdj3D_free_eq_op (L : ℕ) : FreeStart.torusAdj3D L = Operator.torusAdj3D L := by
  ext x y; unfold FreeStart.torusAdj3D Operator.torusAdj3D
  refine (Fintype.sum_equiv Operator.oppStep _ _ fun k => ?_).symm
  have hstep : FreeStart.torusStep3D L (Operator.oppStep k) = -Operator.torusStep L k :=
    Operator.torusStep_oppStep L k
  rw [hstep, ← sub_eq_add_neg]

/-- Exact agreement `FreeStart.torusAdj3D L = ResetGeom.torusAdjMat L` for `L ≥ 3`. -/
theorem torusAdj3D_free_eq_reset (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    FreeStart.torusAdj3D L = ResetGeom.torusAdjMat L := by
  rw [torusAdj3D_free_eq_op, StageState.torusAdj3D_eq_torusAdjMat L hL]

lemma centeredRepZMod_natAbs_eq_zmodAbs {L : ℕ} [NeZero L] (a : ZMod L) :
    (FreeStart.centeredRepZMod L a).natAbs = TrialUpdates.zmodAbs a := by
  unfold FreeStart.centeredRepZMod TrialUpdates.zmodAbs
  have hlt : a.val < L := ZMod.val_lt a
  split_ifs with h
  · rw [Int.natAbs_natCast, min_eq_left (by omega)]
  · rw [show (a.val : ℤ) - (L : ℤ) = -((L - a.val : ℕ) : ℤ) by omega,
      Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (by omega)]

/-- Exact agreement `FreeStart.torusLinfDist L (i - j) = ResetGeom.torusLinfDist L i j`. -/
theorem torusLinfDist_free_eq_reset (L : ℕ) [NeZero L] (i j : Torus3D L) :
    FreeStart.torusLinfDist L (i - j) = ResetGeom.torusLinfDist L i j := by
  rw [StageState.torusLinfDist_eq_linfNorm_sub]
  unfold FreeStart.torusLinfDist linfDist3D FreeStart.torusCenteredRep TrialUpdates.torusLinfNorm
  simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg, centeredRepZMod_natAbs_eq_zmodAbs]

/-- Exact agreement `FreeStart.torusL1Dist L (i - j) = ResetGeom.torusL1Dist L i j`. -/
theorem torusL1Dist_free_eq_reset (L : ℕ) [NeZero L] (i j : Torus3D L) :
    FreeStart.torusL1Dist L (i - j) = ResetGeom.torusL1Dist L i j := by
  unfold FreeStart.torusL1Dist l1Dist3D FreeStart.torusCenteredRep ResetGeom.torusL1Dist
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Pi.zero_apply, zero_sub, Int.natAbs_neg, centeredRepZMod_natAbs_eq_zmodAbs, Pi.sub_apply,
    ← StageState.zmodDist_eq_zmodAbs_sub]

/-- Exact agreement of 3D torus Fourier characters between `FreeStart` and `TrialUpdates`. -/
theorem torusChar_free_eq_trial (L : ℕ) (k x : Torus3D L) :
    FreeStart.torusChar L k x = TrialUpdates.torusChar L k x := by
  unfold FreeStart.torusChar TrialUpdates.torusChar
  refine Finset.prod_congr rfl fun d _ => ?_
  unfold FreeStart.zmodChar TrialUpdates.torusZeta; congr 1; push_cast; ring

/-- Exact `L^{-3/2}` DFT normalization bridge between `TrialUpdates.torusDFT` and `FreeStart.torusDFT`. -/
theorem torusDFT_trial_eq_scaled_free (L : ℕ) [NeZero L] (f : Torus3D L → ℂ) (ξ : Torus3D L) :
    TrialUpdates.torusDFT L f ξ =
      (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * FreeStart.torusDFT L f ξ := by
  unfold TrialUpdates.torusDFT FreeStart.torusDFT; congr 1
  refine Finset.sum_congr rfl fun x _ => by
    rw [← torusChar_free_eq_trial, ← FreeStart.torusChar_neg_left, mul_comm]

/-- Squared-modulus DFT bridge `‖TrialUpdates.torusDFT L f ξ‖² = L⁻³ ‖FreeStart.torusDFT L f ξ‖²`. -/
theorem torusDFT_trial_norm_sq_eq (L : ℕ) [NeZero L] (f : Torus3D L → ℂ) (ξ : Torus3D L) :
    ‖TrialUpdates.torusDFT L f ξ‖ ^ 2 = ((L : ℝ) ^ 3)⁻¹ * ‖FreeStart.torusDFT L f ξ‖ ^ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  rw [torusDFT_trial_eq_scaled_free, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _), mul_pow,
    ← Real.rpow_natCast ((L : ℝ) ^ _) 2, ← Real.rpow_mul hLpos.le,
    show -(3 / 2 : ℝ) * (2 : ℕ) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hLpos.le, Real.rpow_natCast]

/-- Exact equality of the torus Laplacian Fourier symbol between `FreeStart` and `TrialUpdates`. -/
theorem torusLapSymbol_free_eq_trial (L : ℕ) (ξ : Torus3D L) :
    FreeStart.torusLapSymbol L ξ = TrialUpdates.torusLapSymbol L ξ := by
  rw [StageState.torusLapSymbol_eq_six_sub_two_cos]
  unfold FreeStart.torusLapSymbol FreeStart.torusDisp FreeStart.disp3D
    FreeStart.torusAngle FreeStart.torusAngle1D; ring

/-- Exact equality `FreeStart.torusInvLapForm L z = TrialUpdates.torusInvLap L z`. -/
theorem torusInvLapForm_eq_trial (L : ℕ) [NeZero L] (z : Torus3D L → ℂ) :
    FreeStart.torusInvLapForm L z = TrialUpdates.torusInvLap L z := by
  unfold FreeStart.torusInvLapForm TrialUpdates.torusInvLap
  have hset : Finset.univ.erase (0 : Torus3D L) =
      Finset.univ.filter (fun k : Torus3D L => k ≠ 0) := by ext k; simp
  rw [hset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [torusDFT_trial_norm_sq_eq, torusLapSymbol_free_eq_trial, mul_div_assoc]

private lemma torusInvLap_nonneg (L : ℕ) [NeZero L] (z : Torus3D L → ℂ) :
    0 ≤ TrialUpdates.torusInvLap L z := by
  rw [← torusInvLapForm_eq_trial]; unfold FreeStart.torusInvLapForm
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ξ hξ => div_nonneg (sq_nonneg _) ?_)
  have hfn := FreeStart.torusFreqNormSq_pos_of_ne_zero L (Finset.mem_erase.mp hξ).1
  exact le_trans (mul_pos (by positivity) hfn).le (FreeStart.torusLapSymbol_bounds L ξ).1

private lemma A_coupled_zero (t : ℝ) (r : ℂ) :
    Replay.A_coupled 0 t r = 1 - (t : ℂ) * r ^ 2 := by
  simp [Replay.A_coupled]

lemma startA_stage0_eq (t : ℝ) (r : ℂ) :
    FreeStart.startA 1 0 0 t r = Replay.A_coupled 0 t r := by
  rw [A_coupled_zero]; unfold FreeStart.startA; push_cast; ring

lemma startP_stage0_eq (t : ℝ) (r : ℂ) :
    FreeStart.startP 1 0 0 t r = TrialUpdates.pSite r (Replay.A_coupled 0 t r) := by
  unfold FreeStart.startP TrialUpdates.pSite; rw [startA_stage0_eq]

lemma stage0Op_eq_freeOp (L : ℕ) [NeZero L] (t : ℝ) (r : ℂ) (E : ℝ) :
    StageState.stage0Op L t r E =
      -FreeStart.torusAdj3D L - FreeStart.startZ E 0 t r • (1 : Matrix (Torus3D L) (Torus3D L) ℂ) := by
  ext i j; rw [torusAdj3D_free_eq_op]; unfold StageState.stage0Op FreeStart.startZ
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [ite_true]; push_cast; ring
  · simp only [ite_eq_right hij]; ring

/-- Exact matrix inverse alignment: `(stage0Op L t r E)⁻¹ = torusFreeGreenMat L (E + t r)`. -/
theorem stage0Op_inv_eq_torusFreeGreenMat (L : ℕ) [NeZero L] {t : ℝ} {r : ℂ} {E : ℝ}
    (ht : 0 < t) (hrim : 0 < r.im) :
    let M := StageState.stage0Op L t r E
    let G := FreeStart.torusFreeGreenMat L (FreeStart.startZ E 0 t r)
    M * G = 1 ∧ G * M = 1 ∧ M⁻¹ = G ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  intro M G
  have hz : ∀ k : Torus3D L, (FreeStart.torusDisp L k : ℂ) - FreeStart.startZ E 0 t r ≠ 0 := fun k h0 => by
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, FreeStart.startZ, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, Complex.zero_im] at him
    linarith [mul_pos ht hrim]
  have hMG : M * G = 1 := by
    dsimp only [M, G]; rw [stage0Op_eq_freeOp]; exact FreeStart.torusFreeGreenMat_mul_left L hz
  have hinv : M⁻¹ = G := Matrix.inv_eq_right_inv hMG
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr fun h0 => by
    have h1 := congrArg Matrix.det hMG
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hGM : G * M = 1 := by rw [← hinv]; exact Matrix.nonsing_inv_mul M hdet
  exact ⟨hMG, hGM, hinv, by rw [hinv]; exact hMG, by rw [hinv]; exact hGM⟩

lemma stage0U_eq_zero_of_fix (L : ℕ) [NeZero L] {t : ℝ} {r : ℂ} {E : ℝ}
    (ht : 0 < t) (hrim : 0 < r.im) (hfix : FreeStart.startMapL L 1 E 0 0 t r = r) (i : Torus3D L) :
    Replay.U_coupled 0 t r ((StageState.stage0Op L t r E)⁻¹ i i) = 0 := by
  rw [(stage0Op_inv_eq_torusFreeGreenMat L (E := E) ht hrim).2.2.1]
  have hG0 : FreeStart.torusFreeGreenMat L (FreeStart.startZ E 0 t r) i i =
      FreeStart.torusMeanR L (FreeStart.startZ E 0 t r) := by
    simp [FreeStart.torusFreeGreenMat, FreeStart.torusFreeGreen3D, FreeStart.torusMeanR,
      FreeStart.torusChar_zero_right]
  rw [hG0, Replay.U_coupled, ← startA_stage0_eq]; exact sub_eq_zero.mpr hfix

/-- Exact matrix alignment `StageState.stage0K = FreeStart.startKMat` at a fixed point. -/
theorem stage0K_eq_startKMat (L : ℕ) [NeZero L] {t : ℝ} {r : ℂ} {E : ℝ}
    (ht : 0 < t) (hrim : 0 < r.im) (hfix : FreeStart.startMapL L 1 E 0 0 t r = r) :
    StageState.stage0K L t r E = FreeStart.startKMat L 1 E 0 0 t r := by
  have hinv := (stage0Op_inv_eq_torusFreeGreenMat L (E := E) ht hrim).2.2.1
  ext i j
  unfold StageState.stage0K FreeStart.startKMat FreeStart.startKKernel
    FreeStart.startHKernel FreeStart.startWKernel
  rw [Matrix.of_apply, hinv, ← startA_stage0_eq]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, sub_self, ite_eq_left rfl]
    have hG0 : FreeStart.torusFreeGreen3D L (FreeStart.startZ E 0 t r) 0 =
        FreeStart.torusMeanR L (FreeStart.startZ E 0 t r) := by
      simp [FreeStart.torusFreeGreen3D, FreeStart.torusMeanR, FreeStart.torusChar_zero_right]
    rw [hG0, show ((1 : ℝ) : ℂ) * r = r by simp]
    change (0 : ℂ) = ((Real.sqrt t : ℂ) * (FreeStart.startMapL L 1 E 0 0 t r - r)) ^ 2
    rw [hfix, sub_self, mul_zero, zero_pow (by norm_num)]
  · have hne : i - j ≠ 0 := sub_ne_zero.mpr hij
    rw [ite_eq_right hij, ite_eq_right hne, sub_zero, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt ht.le]
    unfold FreeStart.torusFreeGreenMat; ring

/-- Exact entrywise alignment `stage0F L t r E i j = ‖startHKernel L 1 E 0 0 t r (i - j)‖²`. -/
theorem stage0F_eq_norm_sq_startHKernel (L : ℕ) [NeZero L] {t : ℝ} {r : ℂ} {E : ℝ}
    (ht : 0 < t) (hrim : 0 < r.im) (hfix : FreeStart.startMapL L 1 E 0 0 t r = r)
    (i j : Torus3D L) :
    StageState.stage0F L t r E i j = ‖FreeStart.startHKernel L 1 E 0 0 t r (i - j)‖ ^ 2 := by
  unfold StageState.stage0F; rw [stage0K_eq_startKMat L ht hrim hfix]
  simp [FreeStart.startKMat, FreeStart.startKKernel]

/-- Exact Dirichlet-form alignment `TrialUpdates.portDirichlet = FreeStart.startDirichletForm`. -/
theorem stage0Dirichlet_eq_startDirichletForm (L : ℕ) [NeZero L] {t : ℝ} {r : ℂ} {E : ℝ}
    (ht : 0 < t) (hrim : 0 < r.im) (hfix : FreeStart.startMapL L 1 E 0 0 t r = r)
    (f : Torus3D L → ℂ) :
    TrialUpdates.portDirichlet (fun _ => TrialUpdates.pSite r (Replay.A_coupled 0 t r))
        (StageState.stage0F L t r E) f =
      FreeStart.startDirichletForm L 1 E 0 0 t r f := by
  unfold TrialUpdates.portDirichlet FreeStart.startDirichletForm; rw [← startP_stage0_eq]
  have hterm : ∀ x y : Torus3D L,
      FreeStart.startP 1 0 0 t r * FreeStart.startP 1 0 0 t r *
          StageState.stage0F L t r E x y * ‖f x - f y‖ ^ 2 =
        (FreeStart.startP 1 0 0 t r) ^ 2 *
          (‖FreeStart.startHKernel L 1 E 0 0 t r (x - y)‖ ^ 2 * ‖f x - f y‖ ^ 2) := fun x y => by
    rw [stage0F_eq_norm_sq_startHKernel L ht hrim hfix x y]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

private lemma torusDFT_add (L : ℕ) [NeZero L] (f g : Torus3D L → ℂ) (ξ : Torus3D L) :
    FreeStart.torusDFT L (fun x => f x + g x) ξ = FreeStart.torusDFT L f ξ + FreeStart.torusDFT L g ξ := by
  unfold FreeStart.torusDFT; simp_rw [mul_add, Finset.sum_add_distrib]

private lemma torusDFT_sub (L : ℕ) [NeZero L] (f g : Torus3D L → ℂ) (ξ : Torus3D L) :
    FreeStart.torusDFT L (fun x => f x - g x) ξ = FreeStart.torusDFT L f ξ - FreeStart.torusDFT L g ξ := by
  unfold FreeStart.torusDFT; simp_rw [mul_sub, Finset.sum_sub_distrib]

private lemma torusDFT_re_inner_eq (L : ℕ) [NeZero L] (z f : Torus3D L → ℂ) :
    (L : ℝ) ^ 3 * (Traces.cInner z f).re =
      ∑ ξ : Torus3D L, (star (FreeStart.torusDFT L z ξ) * FreeStart.torusDFT L f ξ).re := by
  have hpol : ∀ u v : ℂ, ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * (star u * v).re := fun u v => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hp := FreeStart.torusDFT_parseval L (fun x => z x + f x)
  have hm := FreeStart.torusDFT_parseval L (fun x => z x - f x)
  simp_rw [torusDFT_add, torusDFT_sub] at hp hm
  have hdiff : ∑ ξ : Torus3D L, (‖FreeStart.torusDFT L z ξ + FreeStart.torusDFT L f ξ‖ ^ 2 -
        ‖FreeStart.torusDFT L z ξ - FreeStart.torusDFT L f ξ‖ ^ 2) =
      (L : ℝ) ^ 3 * ∑ x : Torus3D L, (‖z x + f x‖ ^ 2 - ‖z x - f x‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp, hm]; ring
  simp_rw [hpol, ← Finset.mul_sum] at hdiff
  unfold Traces.cInner; rw [Complex.re_sum]; linarith

/-- Exact Legendre-duality equality `SweepCommit.dualForm (startDirichletForm ...) z = startInverseForm ... z`. -/
theorem dualForm_startDirichlet_eq_startInverseForm (L : ℕ) [NeZero L] {χ E a c t : ℝ} {r : ℂ}
    (hχ : χ = 0 ∨ χ = 1) (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : FreeStart.startA χ a c t r ≠ 0)
    (hfix : FreeStart.startMapL L χ E a c t r = r)
    (hpos : ∀ ξ : Torus3D L, ξ ≠ 0 →
      0 < 1 - (FreeStart.torusDFT L (FreeStart.startFKernel L χ E a c t r) ξ).re)
    {z : Torus3D L → ℂ} (hneut : ∑ x : Torus3D L, z x = 0) :
    SweepCommit.dualForm (FreeStart.startDirichletForm L χ E a c t r) z =
      FreeStart.startInverseForm L χ E a c t r z := by
  let D := FreeStart.startDirichletForm L χ E a c t r
  let X := FreeStart.startInverseForm L χ E a c t r z
  have hL3pos : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have hp2 : 0 < (FreeStart.startP χ a c t r) ^ 2 := pow_pos (div_pos hrim (norm_pos_iff.mpr hA0)) 2
  have hD_nn : ∀ f : Torus3D L → ℂ, 0 ≤ D f := fun f => by
    dsimp only [D, FreeStart.startDirichletForm]
    exact mul_nonneg (mul_nonneg (by norm_num) hp2.le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hX_nn : 0 ≤ X := by
    dsimp only [X, FreeStart.startInverseForm]
    exact mul_nonneg (inv_nonneg.mpr hL3pos.le) (Finset.sum_nonneg fun ξ hξ =>
      div_nonneg (sq_nonneg _) (mul_pos hp2 (hpos ξ (Finset.mem_erase.mp hξ).1)).le)
  have hup : ∀ f : Torus3D L → ℂ, 2 * (Traces.cInner z f).re - D f ≤ X := fun f => by
    have hdual := FreeStart.startInverseForm_dual_le L hχ ht0 hrim hA0 hfix hpos hneut (f := f)
    have hre : (Traces.cInner z f).re ≤ Real.sqrt X * Real.sqrt (D f) := by
      rw [← Real.sqrt_mul hX_nn]
      calc (Traces.cInner z f).re ≤ ‖Traces.cInner z f‖ := Complex.re_le_norm _
        _ = Real.sqrt (‖Traces.cInner z f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (X * D f) := Real.sqrt_le_sqrt hdual
    have ham : 2 * (Real.sqrt X * Real.sqrt (D f)) ≤ X + D f := by
      have hsq : 0 ≤ (Real.sqrt X - Real.sqrt (D f)) ^ 2 := sq_nonneg _
      nlinarith [Real.sq_sqrt hX_nn, Real.sq_sqrt (hD_nn f)]
    linarith
  let d : Torus3D L → ℝ := fun ξ =>
    (FreeStart.startP χ a c t r) ^ 2 * (1 - (FreeStart.torusDFT L (FreeStart.startFKernel L χ E a c t r) ξ).re)
  let g : Torus3D L → ℂ := fun ξ => if ξ = 0 then 0 else FreeStart.torusDFT L z ξ / (d ξ : ℂ)
  let fstar : Torus3D L → ℂ := fun x => FreeStart.torusAvg L (fun k => FreeStart.torusChar L k x * g k)
  have hfstar_dft : ∀ ξ : Torus3D L, FreeStart.torusDFT L fstar ξ = g ξ := FreeStart.torusDFT_inv L g
  have hz0 : FreeStart.torusDFT L z 0 = 0 := by
    unfold FreeStart.torusDFT; simp [FreeStart.torusChar_zero_left, hneut]
  have hd_pos : ∀ ξ ∈ Finset.univ.erase (0 : Torus3D L), 0 < d ξ := fun ξ hξ =>
    mul_pos hp2 (hpos ξ (Finset.mem_erase.mp hξ).1)
  have hinner_eq : (Traces.cInner z fstar).re = X := by
    have hpl := torusDFT_re_inner_eq L z fstar
    have hsum : ∑ ξ : Torus3D L, (star (FreeStart.torusDFT L z ξ) * FreeStart.torusDFT L fstar ξ).re =
        ∑ ξ ∈ Finset.univ.erase (0 : Torus3D L), ‖FreeStart.torusDFT L z ξ‖ ^ 2 / d ξ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Torus3D L)), hz0, star_zero,
        zero_mul, Complex.zero_re, zero_add]
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      rw [hfstar_dft ξ]; simp only [g, ite_eq_right (Finset.mem_erase.mp hξ).1]
      have hdiv : star (FreeStart.torusDFT L z ξ) * (FreeStart.torusDFT L z ξ / (d ξ : ℂ)) =
          ((‖FreeStart.torusDFT L z ξ‖ ^ 2 / d ξ : ℝ) : ℂ) := by
        rw [mul_div_assoc', RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [hdiv, Complex.ofReal_re]
    rw [hsum] at hpl
    dsimp only [X, FreeStart.startInverseForm]
    calc (Traces.cInner z fstar).re = ((L : ℝ) ^ 3)⁻¹ * ((L : ℝ) ^ 3 * (Traces.cInner z fstar).re) := by
          rw [inv_mul_cancel_left₀ hL3pos.ne']
      _ = _ := by rw [hpl]
  have hD_eq : D fstar = X := by
    dsimp only [D]; rw [FreeStart.startDirichletForm_eq_fourier L hχ ht0 hrim hA0 hfix fstar]
    dsimp only [X, FreeStart.startInverseForm]; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Torus3D L)), hfstar_dft 0]
    simp only [g, ite_true, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    have hdp := hd_pos ξ hξ
    rw [hfstar_dft ξ]; simp only [g, ite_eq_right (Finset.mem_erase.mp hξ).1, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hdp.le, div_pow]
    change d ξ * (‖FreeStart.torusDFT L z ξ‖ ^ 2 / (d ξ) ^ 2) = ‖FreeStart.torusDFT L z ξ‖ ^ 2 / d ξ
    field_simp [hdp.ne']
  unfold SweepCommit.dualForm; apply le_antisymm
  · refine csSup_le ⟨0, 0, by simp [FreeStart.startDirichletForm, Traces.cInner]⟩ ?_
    rintro _ ⟨f, rfl⟩; exact hup f
  · refine le_csSup ⟨X, by rintro _ ⟨f, rfl⟩; exact hup f⟩ ⟨fstar, ?_⟩
    change X = 2 * (Traces.cInner z fstar).re - D fstar; rw [hinner_eq, hD_eq]; ring

/-- Stage-0 `dualForm` alignment directly for `StageState.Stage0StartData`. -/
theorem stage0_dualForm_eq_startInverseForm (L : ℕ) [NeZero L] {t : ℝ} {r : ℂ} {E : ℝ}
    (ht0 : 0 < t) (hrim : 0 < r.im) (hA0 : FreeStart.startA 1 0 0 t r ≠ 0)
    (hfix : FreeStart.startMapL L 1 E 0 0 t r = r)
    (hpos : ∀ ξ : Torus3D L, ξ ≠ 0 →
      0 < 1 - (FreeStart.torusDFT L (FreeStart.startFKernel L 1 E 0 0 t r) ξ).re)
    {z : Torus3D L → ℂ} (hneut : ∑ x : Torus3D L, z x = 0) :
    SweepCommit.dualForm
        (TrialUpdates.portDirichlet (fun _ => TrialUpdates.pSite r (Replay.A_coupled 0 t r))
          (StageState.stage0F L t r E)) z =
      FreeStart.startInverseForm L 1 E 0 0 t r z := by
  rw [show TrialUpdates.portDirichlet (fun _ => TrialUpdates.pSite r (Replay.A_coupled 0 t r))
      (StageState.stage0F L t r E) = FreeStart.startDirichletForm L 1 E 0 0 t r from
    funext fun f => stage0Dirichlet_eq_startDirichletForm L ht0 hrim hfix f]
  exact dualForm_startDirichlet_eq_startInverseForm L (Or.inr rfl) ht0 hrim hA0 hfix hpos hneut

end TorusAlignment

/-! ## Section 3: Explicit Stage-0 Constants, Thresholds & Analytic Bounds -/
section Stage0Analytic

/-- Band-interior margin `δ = min(u + 6, 6 - v) / 2 > 0` for `(u, v) ⊂ (-6, 6)`. -/
def bandDelta (u v : ℝ) : ℝ := min (u + 6) (6 - v) / 2

lemma bandDelta_pos {u v : ℝ} (hu : -6 < u) (hv : v < 6) : 0 < bandDelta u v :=
  div_pos (lt_min (by linarith) (by linarith)) (by norm_num)

lemma abs_le_six_sub_two_bandDelta {u v E : ℝ} (hE : E ∈ Set.Ioo u v) :
    |E| ≤ 6 - 2 * bandDelta u v := by
  unfold bandDelta
  exact abs_le.mpr ⟨by linarith [hE.1, min_le_left (u + 6) (6 - v)],
    by linarith [hE.2, min_le_right (u + 6) (6 - v)]⟩

def stage0MR : ℝ := 4001
def stage0mR (δ : ℝ) : ℝ := min ((FreeStart.patchR1 δ) ^ 2 / (8 * Real.pi ^ 3)) 1
def stage0Csp : ℝ := 2 * stage0Cdec
def stage0CloRaw (δ : ℝ) : ℝ :=
  (1 / (4 * stage0MR)) *
    ((FreeStart.patchR1 δ) ^ 2 * (FreeStart.patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3))
def stage0Clo (δ : ℝ) : ℝ := min (1 / 2) (stage0CloRaw δ)
def stage0CbroadLo (δ : ℝ) : ℝ := (stage0mR δ) ^ 2 / (32 * Real.pi ^ 2 * stage0MR ^ 2)
def stage0CbroadHi (δ : ℝ) : ℝ := 4 * stage0MR ^ 2 / (stage0Clo δ * (stage0mR δ) ^ 2)
def stage0Csharp (δ : ℝ) : ℝ := 4 * (1 + stage0MR ^ 2) / (stage0CloRaw δ * (stage0mR δ) ^ 2)
def stage0K4 : ℝ := 432 * stage0Cdec ^ 4 + 4 * stage0Cdec ^ 2

/-- Explicit strictly positive clock threshold `stage0TimeThresh δ > 0` below which ALL Stage-0
`FreeGreen3D` hypotheses hold uniformly on `|E| ≤ 6 - 2 δ` and `L ≥ t₀^{-20}`. -/
def stage0TimeThresh (δ : ℝ) : ℝ :=
  min (1 / 2) <| min (δ / (2 * stage0MR)) <| min (FreeStart.patchR δ / (2 * stage0MR)) <|
  min ((FreeStart.patchR δ / 4) ^ 2) <| min (FreeStart.patchR1 δ / (2 * Real.pi)) <|
  min (stage0mR δ / (32016 * stage0MR ^ 2)) <| min (stage0mR δ / (200000 ^ 2)) <|
  min ((stage0mR δ) ^ 3 / 1000000) <| min ((stage0mR δ / 960000) ^ 16) <|
  min (1 / (24 * stage0MR ^ 2) ^ 2) <| (3 / (4 * stage0K4)) ^ 15

lemma stage0mR_pos {δ : ℝ} (hδ : 0 < δ) : 0 < stage0mR δ := by
  unfold stage0mR; have := FreeStart.patchR1_pos hδ; have := Real.pi_pos; exact lt_min (by positivity) (by norm_num)

lemma stage0mR_le_one (δ : ℝ) : stage0mR δ ≤ 1 := min_le_right _ _

lemma stage0CloRaw_pos {δ : ℝ} (hδ : 0 < δ) : 0 < stage0CloRaw δ := by
  unfold stage0CloRaw stage0MR; have := FreeStart.patchR1_pos hδ
  have := FreeStart.patchSMin_pos hδ; have := Real.pi_pos; positivity

lemma stage0Clo_pos {δ : ℝ} (hδ : 0 < δ) : 0 < stage0Clo δ :=
  lt_min (by norm_num) (stage0CloRaw_pos hδ)

lemma stage0CbroadLo_pos {δ : ℝ} (hδ : 0 < δ) : 0 < stage0CbroadLo δ := by
  unfold stage0CbroadLo stage0MR; have := stage0mR_pos hδ; have := Real.pi_pos; positivity

lemma stage0Cbroad_le {δ : ℝ} (hδ : 0 < δ) : stage0CbroadLo δ ≤ stage0CbroadHi δ := by
  unfold stage0CbroadLo stage0CbroadHi
  have hm := stage0mR_pos hδ; have hm1 := stage0mR_le_one δ
  have hclo := stage0Clo_pos hδ; have hclo1 : stage0Clo δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hpi := Real.pi_gt_three; have hm2 : (stage0mR δ) ^ 2 ≤ 1 := by nlinarith
  have h1 : (stage0mR δ) ^ 2 / (32 * Real.pi ^ 2 * stage0MR ^ 2) ≤ 1 := by
    rw [div_le_one (by unfold stage0MR; positivity)]; unfold stage0MR; nlinarith
  have h2 : 1 ≤ 4 * stage0MR ^ 2 / (stage0Clo δ * (stage0mR δ) ^ 2) := by
    rw [one_le_div (by positivity)]; unfold stage0MR; nlinarith
  exact h1.trans h2

lemma stage0Csharp_pos {δ : ℝ} (hδ : 0 < δ) : 0 < stage0Csharp δ := by
  unfold stage0Csharp stage0MR; have := stage0mR_pos hδ; have := stage0CloRaw_pos hδ; positivity

lemma stage0TimeThresh_pos {δ : ℝ} (hδ : 0 < δ) : 0 < stage0TimeThresh δ := by
  unfold stage0TimeThresh stage0K4 stage0Cdec stage0MR
  have := FreeStart.patchR_pos hδ; have := FreeStart.patchR1_pos hδ
  have := stage0mR_pos hδ; have := Real.pi_pos
  repeat' apply lt_min
  all_goals positivity

private lemma stage0TimeThresh_bounds {δ t : ℝ} (ht : t ≤ stage0TimeThresh δ) :
    t ≤ 1 / 2 ∧ t ≤ δ / (2 * stage0MR) ∧ t ≤ FreeStart.patchR δ / (2 * stage0MR) ∧
    t ≤ (FreeStart.patchR δ / 4) ^ 2 ∧ t ≤ FreeStart.patchR1 δ / (2 * Real.pi) ∧
    t ≤ stage0mR δ / (32016 * stage0MR ^ 2) ∧ t ≤ stage0mR δ / (200000 ^ 2) ∧
    t ≤ (stage0mR δ) ^ 3 / 1000000 ∧ t ≤ (stage0mR δ / 960000) ^ 16 ∧
    t ≤ 1 / (24 * stage0MR ^ 2) ^ 2 ∧ t ≤ (3 / (4 * stage0K4)) ^ 15 := by
  unfold stage0TimeThresh at ht
  refine ⟨ht.trans (min_le_left _ _), ?_⟩; replace ht := ht.trans (min_le_right _ _)
  refine ⟨ht.trans (min_le_left _ _), ?_⟩; replace ht := ht.trans (min_le_right _ _)
  refine ⟨ht.trans (min_le_left _ _), ?_⟩; replace ht := ht.trans (min_le_right _ _)
  refine ⟨ht.trans (min_le_left _ _), ?_⟩; replace ht := ht.trans (min_le_right _ _)
  refine ⟨ht.trans (min_le_left _ _), ?_⟩; replace ht := ht.trans (min_le_right _ _)
  refine ⟨ht.trans (min_le_left _ _), ?_⟩; replace ht := ht.trans (min_le_right _ _)
  refine ⟨ht.trans (min_le_left _ _), ?_⟩; replace ht := ht.trans (min_le_right _ _)
  refine ⟨ht.trans (min_le_left _ _), ?_⟩; replace ht := ht.trans (min_le_right _ _)
  refine ⟨ht.trans (min_le_left _ _), ?_⟩; replace ht := ht.trans (min_le_right _ _)
  exact ⟨ht.trans (min_le_left _ _), ht.trans (min_le_right _ _)⟩

private lemma t_pow_le_self {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {n : ℕ} (hn : 1 ≤ n) : t ^ n ≤ t := by
  cases n with
  | zero => omega
  | succ k =>
    calc t ^ (k + 1) = t * t ^ k := by rw [pow_succ']
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1) ht0.le
      _ = t := mul_one _

private lemma inv_L_le_pow20 {L : ℕ} [NeZero L] {t : ℝ} (ht0 : 0 < t)
    (hL : t ^ (-20 : ℝ) ≤ (L : ℝ)) : ((L : ℝ))⁻¹ ≤ t ^ (20 : ℕ) := by
  have h1 : (t ^ (20 : ℕ))⁻¹ ≤ (L : ℝ) := by
    rwa [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast] at hL
  have h2 := inv_anti₀ (inv_pos.mpr (pow_pos ht0 20)) h1
  rwa [inv_inv] at h2

private lemma stage0_grid_bound {δ t : ℝ} {L : ℕ} [NeZero L] (hδ : 0 < δ) (ht0 : 0 < t)
    (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ)) :
    12 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 2) ≤ min (stage0mR δ / 4) (1 / 4) := by
  have hb := stage0TimeThresh_bounds ht; have hm0 := stage0mR_pos hδ
  have hm1 := stage0mR_le_one δ; have hLinv := inv_L_le_pow20 ht0 hL
  have ht18 : t ^ (18 : ℕ) ≤ t := t_pow_le_self ht0 (hb.1.trans (by norm_num)) (by omega)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h1 : 12 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 2) ≤ 48 * stage0mR δ / 1000000 := by
    calc 12 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 2)
        = 12 * Real.pi * ((L : ℝ))⁻¹ / (t ^ 2 * (stage0mR δ) ^ 2) := by field_simp [ht0.ne', hm0.ne']
      _ ≤ 12 * Real.pi * t ^ (20 : ℕ) / (t ^ 2 * (stage0mR δ) ^ 2) := by gcongr
      _ = 12 * Real.pi * t ^ (18 : ℕ) / (stage0mR δ) ^ 2 := by field_simp [ht0.ne', hm0.ne']
      _ ≤ 48 * ((stage0mR δ) ^ 3 / 1000000) / (stage0mR δ) ^ 2 := by
          gcongr; linarith; exact ht18.trans hb.2.2.2.2.2.2.2.1
      _ = 48 * stage0mR δ / 1000000 := by field_simp [hm0.ne']
  exact le_min (by linarith) (by linarith)

private lemma stage0_lip_terms_le {δ t : ℝ} {L : ℕ} [NeZero L] (hδ : 0 < δ) (ht0 : 0 < t)
    (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ)) :
    3000 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) * t ≤ 3 / 200 ∧
    24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3) * t ≤ 1 / 200 ∧
    4 * t * stage0MR * (2 * (10 : ℝ) ^ 3 + 1) ≤ 1 / 100 := by
  have hb := stage0TimeThresh_bounds ht; have hm0 := stage0mR_pos hδ
  have hLinv := inv_L_le_pow20 ht0 hL; have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have ht18 : t ^ (18 : ℕ) ≤ t := t_pow_le_self ht0 (hb.1.trans (by norm_num)) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hrew : (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) * t = Real.sqrt (t / stage0mR δ) := by
      rw [Real.mul_rpow ht0.le hm0.le, mul_right_comm,
        show t ^ (-(1 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add ht0, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show -(1 / 2 : ℝ) = -((1 / 2 : ℝ)) by ring, Real.rpow_neg hm0.le,
        ← div_eq_mul_inv, ← Real.div_rpow ht0.le hm0.le, ← Real.sqrt_eq_rpow]
    rw [mul_assoc, hrew]
    have hsq : Real.sqrt (t / stage0mR δ) ≤ 1 / 200000 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hm0]; linarith [hb.2.2.2.2.2.2.1]
    linarith
  · have h1 : 24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3) * t ≤ 96 / 1000000 := by
      calc 24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3) * t
          = 24 * Real.pi * ((L : ℝ))⁻¹ / (t ^ 2 * (stage0mR δ) ^ 3) := by field_simp [ht0.ne', hm0.ne']
        _ ≤ 24 * Real.pi * t ^ (20 : ℕ) / (t ^ 2 * (stage0mR δ) ^ 3) := by gcongr
        _ = 24 * Real.pi * t ^ (18 : ℕ) / (stage0mR δ) ^ 3 := by field_simp [ht0.ne', hm0.ne']
        _ ≤ 96 * ((stage0mR δ) ^ 3 / 1000000) / (stage0mR δ) ^ 3 := by
            gcongr; linarith; exact ht18.trans hb.2.2.2.2.2.2.2.1
        _ = 96 / 1000000 := by field_simp [hm0.ne']
    linarith
  · have hM := hb.2.2.2.2.2.2.2.2.2.1; unfold stage0MR at hM ⊢; norm_num at hM ⊢; linarith

private lemma stage0_r_A_kappa_bounds {δ t : ℝ} {r : ℂ} (hδ : 0 < δ) (ht0 : 0 < t)
    (ht : t ≤ stage0TimeThresh δ) (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ)) :
    (stage0mR δ ≤ r.im ∧ r.im ≤ 2 * stage0MR ∧ ‖r‖ ≤ 2 * stage0MR) ∧
    (‖Replay.A_coupled 0 t r - 1‖ ≤ 1 / 1000 ∧ 999 / 1000 ≤ ‖Replay.A_coupled 0 t r‖ ∧
      ‖Replay.A_coupled 0 t r‖ ≤ 1001 / 1000 ∧ Replay.A_coupled 0 t r ≠ 0 ∧
      t * ‖r‖ ^ 2 ≤ 1 / 1000) ∧
    (stage0mR δ / (4 * stage0MR ^ 2) ≤ -(r⁻¹).im ∧ -(r⁻¹).im ≤ (stage0mR δ)⁻¹ ∧
      ‖r⁻¹‖ ≤ (stage0mR δ)⁻¹) := by
  have hb := stage0TimeThresh_bounds ht; have hm0 := stage0mR_pos hδ
  have hm1 := stage0mR_le_one δ; have hMpos : (0 : ℝ) < stage0MR := by unfold stage0MR; norm_num
  have hrim : 0 < r.im := lt_of_lt_of_le hm0 hr.2.1
  have hrn : ‖r‖ ≤ 2 * stage0MR := FreeStart.norm_le_of_mem_startRect hMpos.le hm0.le hr
  have htr2 : t * ‖r‖ ^ 2 ≤ 1 / 1000 := by
    have hsq : ‖r‖ ^ 2 ≤ (2 * stage0MR) ^ 2 := pow_le_pow_left₀ (norm_nonneg r) hrn 2
    have h4 : 4 * t * stage0MR ^ 2 ≤ stage0mR δ / 8004 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32016 * stage0MR ^ 2)).mp hb.2.2.2.2.2.1; linarith
    nlinarith
  have hA_diff : ‖Replay.A_coupled 0 t r - 1‖ ≤ 1 / 1000 := by
    rw [A_coupled_zero, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le, norm_pow]; exact htr2
  have hA_lo : 999 / 1000 ≤ ‖Replay.A_coupled 0 t r‖ := by
    have h := norm_add_le (Replay.A_coupled 0 t r) (1 - Replay.A_coupled 0 t r)
    rw [add_sub_cancel, norm_one, norm_sub_rev] at h; linarith
  have hA_hi : ‖Replay.A_coupled 0 t r‖ ≤ 1001 / 1000 := by
    have h := norm_add_le (Replay.A_coupled 0 t r - 1) 1; rw [sub_add_cancel, norm_one] at h; linarith
  have hr_ge : stage0mR δ ≤ ‖r‖ := hr.2.1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm r))
  have hr_pos : 0 < ‖r‖ := lt_of_lt_of_le hm0 hr_ge
  have hrinv_norm : ‖r⁻¹‖ ≤ (stage0mR δ)⁻¹ := by rw [norm_inv]; exact inv_anti₀ hm0 hr_ge
  refine ⟨⟨hr.2.1, by linarith [hr.2.2], hrn⟩,
    ⟨hA_diff, hA_lo, hA_hi, norm_ne_zero_iff.mp (by linarith), htr2⟩, ?_, ?_, hrinv_norm⟩
  · rw [Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div, neg_neg]
    have hsq : ‖r‖ ^ 2 ≤ (2 * stage0MR) ^ 2 := pow_le_pow_left₀ (norm_nonneg r) hrn 2
    calc stage0mR δ / (4 * stage0MR ^ 2) = stage0mR δ / (2 * stage0MR) ^ 2 := by ring
      _ ≤ r.im / ‖r‖ ^ 2 := div_le_div₀ hrim.le hr.2.1 (sq_pos_of_pos hr_pos) hsq
  · exact ((le_abs_self _).trans (by rw [abs_neg]; exact Complex.abs_im_le_norm r⁻¹)).trans hrinv_norm

private lemma stage0_startMapL_contractive {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ)) :
    ∀ r₁ ∈ FreeStart.startRect stage0MR (stage0mR δ),
      ∀ r₂ ∈ FreeStart.startRect stage0MR (stage0mR δ),
      ‖FreeStart.startMapL L 1 E 0 0 t r₁ - FreeStart.startMapL L 1 E 0 0 t r₂‖ ≤
        (1 / 2 : ℝ) * ‖r₁ - r₂‖ := by
  have hm0 := stage0mR_pos hδ; have hMpos : (0 : ℝ) < stage0MR := by unfold stage0MR; norm_num
  have hlip := stage0_lip_terms_le hδ ht0 ht hL
  have hgrid : 12 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 2) ≤ 1 :=
    (stage0_grid_bound hδ ht0 ht hL).trans ((min_le_right _ _).trans (by norm_num))
  have hR_bd : ∀ r ∈ FreeStart.startRect stage0MR (stage0mR δ),
      ‖FreeStart.torusMeanR L (FreeStart.startZ E 0 t r)‖ ≤ 2 * (10 : ℝ) ^ 3 + 1 := fun r hr => by
    have hzim : t * stage0mR δ ≤ (FreeStart.startZ E 0 t r).im := by simp [FreeStart.startZ]; nlinarith [hr.2.1]
    have hzim_pos : 0 < (FreeStart.startZ E 0 t r).im := lt_of_lt_of_le (mul_pos ht0 hm0) hzim
    have hg := freeGreenZero_norm_le_uncond hzim_pos.le
    have hgr := (FreeStart.torusMeanR_sub_freeGreenZero_le L hzim_pos).trans (by
      exact (div_le_div_of_nonneg_left (by positivity)
        (mul_pos (Nat.cast_pos.mpr (NeZero.pos L)) (sq_pos_of_pos (mul_pos ht0 hm0)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ht0 hm0).le hzim 2) (Nat.cast_nonneg L))).trans hgrid)
    have htri := norm_add_le
      (FreeStart.torusMeanR L (FreeStart.startZ E 0 t r) - FreeStart.freeGreenZero (FreeStart.startZ E 0 t r))
      (FreeStart.freeGreenZero (FreeStart.startZ E 0 t r))
    rw [sub_add_cancel] at htri; norm_num at hg ⊢; linarith
  intro r₁ hr₁ r₂ hr₂; unfold FreeStart.startMapL
  rw [show FreeStart.startA 1 0 0 t r₁ * FreeStart.torusMeanR L (FreeStart.startZ E 0 t r₁) -
        FreeStart.startA 1 0 0 t r₂ * FreeStart.torusMeanR L (FreeStart.startZ E 0 t r₂) =
      (FreeStart.startA 1 0 0 t r₁ - FreeStart.startA 1 0 0 t r₂) *
        FreeStart.torusMeanR L (FreeStart.startZ E 0 t r₁) +
      FreeStart.startA 1 0 0 t r₂ *
        (FreeStart.torusMeanR L (FreeStart.startZ E 0 t r₁) -
          FreeStart.torusMeanR L (FreeStart.startZ E 0 t r₂)) by ring]
  have hA_lip : ‖FreeStart.startA 1 0 0 t r₁ - FreeStart.startA 1 0 0 t r₂‖ ≤
      (4 * t * stage0MR) * ‖r₁ - r₂‖ := by
    rw [startA_stage0_eq, startA_stage0_eq, A_coupled_zero, A_coupled_zero,
      show (1 - (t : ℂ) * r₁ ^ 2) - (1 - (t : ℂ) * r₂ ^ 2) = -(t : ℂ) * (r₁ + r₂) * (r₁ - r₂) by ring,
      norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hr12 := (norm_add_le r₁ r₂).trans (add_le_add
      (FreeStart.norm_le_of_mem_startRect hMpos.le hm0.le hr₁)
      (FreeStart.norm_le_of_mem_startRect hMpos.le hm0.le hr₂))
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have hR_lip := FreeStart.torusMeanR_lipschitz L (C₀ := 10) (by norm_num)
    freeStart_bessel1D_zero_decay (mul_pos ht0 hm0)
    (show t * stage0mR δ ≤ (FreeStart.startZ E 0 t r₁).im by simp [FreeStart.startZ]; nlinarith [hr₁.2.1])
    (show t * stage0mR δ ≤ (FreeStart.startZ E 0 t r₂).im by simp [FreeStart.startZ]; nlinarith [hr₂.2.1])
  have hZ_diff : ‖FreeStart.startZ E 0 t r₁ - FreeStart.startZ E 0 t r₂‖ = t * ‖r₁ - r₂‖ := by
    unfold FreeStart.startZ
    rw [show (((E - 0 : ℝ) : ℂ) + (t : ℂ) * r₁) - (((E - 0 : ℝ) : ℂ) + (t : ℂ) * r₂) =
      (t : ℂ) * (r₁ - r₂) by ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  rw [hZ_diff] at hR_lip
  have hA2 : ‖FreeStart.startA 1 0 0 t r₂‖ ≤ 2 := by
    rw [startA_stage0_eq]; exact (stage0_r_A_kappa_bounds hδ ht0 ht hr₂).2.1.2.2.1.trans (by norm_num)
  have ht1' : ‖(FreeStart.startA 1 0 0 t r₁ - FreeStart.startA 1 0 0 t r₂) *
      FreeStart.torusMeanR L (FreeStart.startZ E 0 t r₁)‖ ≤
      (4 * t * stage0MR * (2 * (10 : ℝ) ^ 3 + 1)) * ‖r₁ - r₂‖ := by
    rw [norm_mul]; exact (mul_le_mul hA_lip (hR_bd r₁ hr₁) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2' : ‖FreeStart.startA 1 0 0 t r₂ *
      (FreeStart.torusMeanR L (FreeStart.startZ E 0 t r₁) -
        FreeStart.torusMeanR L (FreeStart.startZ E 0 t r₂))‖ ≤
      (2 * (3000 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) * t +
        24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3) * t)) * ‖r₁ - r₂‖ := by
    rw [norm_mul]
    calc _ ≤ 2 * ((3 * (10 : ℝ) ^ 3 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) +
            24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3)) * (t * ‖r₁ - r₂‖)) :=
          mul_le_mul hA2 hR_lip (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (4 * t * stage0MR * (2 * (10 : ℝ) ^ 3 + 1) +
        2 * (3000 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) * t +
          24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3) * t)) * ‖r₁ - r₂‖ := by linarith
    _ ≤ (1 / 2 : ℝ) * ‖r₁ - r₂‖ := mul_le_mul_of_nonneg_right (by linarith [hlip.1, hlip.2.1, hlip.2.2]) (norm_nonneg _)

/-- Unconditional Stage-0 self-consistent fixed-point existence and uniqueness below `stage0TimeThresh δ`. -/
theorem stage0_fixedPoint_exists_unique {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    (hE : |E| ≤ 6 - 2 * δ) :
    ∃! r : ℂ, r ∈ FreeStart.startRect stage0MR (stage0mR δ) ∧ FreeStart.startMapL L 1 E 0 0 t r = r := by
  have hb := stage0TimeThresh_bounds ht; have hm0 := stage0mR_pos hδ
  have hm1 := stage0mR_le_one δ; have hlip := stage0_lip_terms_le hδ ht0 ht hL
  refine FreeStart.startSelfConsistent_exists_unique (C₀ := 10) (δ := δ) (M_R := stage0MR)
    (m_R := stage0mR δ) (by norm_num) freeStart_bessel1D_zero_decay hδ
    (by unfold stage0MR; norm_num) hm0 ?_ (by unfold stage0MR; linarith) L (Or.inr rfl) ht0 hE ?_ ?_ ?_
    (stage0_grid_bound hδ ht0 ht hL) ?_
  · have h1 : stage0mR δ ≤ (FreeStart.patchR1 δ) ^ 2 / (8 * Real.pi ^ 3) := min_le_left _ _
    have h2 : 2 * ((FreeStart.patchR1 δ) ^ 2 / (8 * Real.pi ^ 3)) = (FreeStart.patchR1 δ) ^ 2 / (4 * Real.pi ^ 3) := by ring
    linarith
  · simp only [abs_zero, zero_add]
    have := (le_div_iff₀ (by unfold stage0MR; norm_num : (0 : ℝ) < 2 * stage0MR)).mp hb.2.1; linarith
  · have := (le_div_iff₀ (by unfold stage0MR; norm_num : (0 : ℝ) < 2 * stage0MR)).mp hb.2.2.1
    linarith [FreeStart.patchR_pos hδ]
  · simp only [sub_self, abs_zero, mul_zero, zero_mul, zero_add]
    have h4 : 4 * t * stage0MR ^ 2 ≤ stage0mR δ / 8004 := by
      have := (le_div_iff₀ (by unfold stage0MR; positivity : (0 : ℝ) < 32016 * stage0MR ^ 2)).mp hb.2.2.2.2.2.1; linarith
    refine le_min ?_ (by linarith); norm_num; linarith
  · simp only [sub_self, abs_zero, mul_zero, zero_add]
    have hrew : 2 * (3 * (10 : ℝ) ^ 3 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) +
        24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3)) * t =
      2 * (3000 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) * t +
        24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3) * t) := by ring
    rw [hrew]; linarith [hlip.1, hlip.2.1, hlip.2.2]

/-- Unconditional energy Lipschitz bound `‖r₁ - r₂‖ ≤ t⁻¹ * |E₁ - E₂|` below `stage0TimeThresh δ`. -/
theorem stage0_fixedPoint_lipschitz_energy {δ t E₁ E₂ : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    {r₁ r₂ : ℂ} (hr₁ : r₁ ∈ FreeStart.startRect stage0MR (stage0mR δ))
    (hr₂ : r₂ ∈ FreeStart.startRect stage0MR (stage0mR δ))
    (hfix₁ : FreeStart.startMapL L 1 E₁ 0 0 t r₁ = r₁)
    (hfix₂ : FreeStart.startMapL L 1 E₂ 0 0 t r₂ = r₂) :
    ‖r₁ - r₂‖ ≤ t⁻¹ * |E₁ - E₂| := by
  have hm0 := stage0mR_pos hδ
  have hA2 : ‖FreeStart.startA 1 0 0 t r₂‖ ≤ 2 := by
    rw [startA_stage0_eq]; exact (stage0_r_A_kappa_bounds hδ ht0 ht hr₂).2.1.2.2.1.trans (by norm_num)
  have hlip := FreeStart.startSelfConsistent_lipschitz_energy (C₀ := 10) (M_R := stage0MR)
    (m_R := stage0mR δ) (by norm_num) freeStart_bessel1D_zero_decay hm0 L ht0 hr₁ hr₂ hfix₁ hfix₂
    hA2 (stage0_startMapL_contractive hδ ht0 ht hL)
  have hlt := stage0_lip_terms_le hδ ht0 ht hL
  have hcoef : 4 * (3 * (10 : ℝ) ^ 3 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) +
      24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3)) ≤ t⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ ht0]
    have hrew : 4 * (3 * (10 : ℝ) ^ 3 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) +
        24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3)) * t =
      4 * (3000 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) * t +
        24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3) * t) := by ring
    rw [hrew]; linarith [hlt.1, hlt.2.1]
  exact hlip.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))

/-- Unconditional Stage-0 shifted contraction `Traces.OpNormLe ((1/2) • (1 + stage0K)) (9 / 10)`. -/
theorem stage0_shifted_cap {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    {r : ℂ} (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ))
    (hfix : FreeStart.startMapL L 1 E 0 0 t r = r) :
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + StageState.stage0K L t r E)) (9 / 10) := by
  have hm0 := stage0mR_pos hδ; have hbd := stage0_r_A_kappa_bounds hδ ht0 ht hr
  have hrim : 0 < r.im := lt_of_lt_of_le hm0 hr.2.1
  have hA0 : FreeStart.startA 1 0 0 t r ≠ 0 := by rw [startA_stage0_eq]; exact hbd.2.1.2.2.2.1
  have hre : ∀ ξ : Torus3D L,
      (FreeStart.torusDFT L (FreeStart.startKKernel L 1 E 0 0 t r) ξ).re ≤ 3 / 5 := fun ξ => by
    have h1 := FreeStart.startK_DFT_re_le L (C₀ := 10) (by norm_num) freeStart_bessel1D_zero_decay
      (Or.inr rfl) ht0 hrim hA0 hfix ξ
    have hlt := stage0_lip_terms_le hδ ht0 ht hL
    have hAn_lo : 999 / 1000 ≤ ‖FreeStart.startA 1 0 0 t r‖ := by rw [startA_stage0_eq]; exact hbd.2.1.2.1
    have hAn_hi : ‖FreeStart.startA 1 0 0 t r‖ ≤ 1001 / 1000 := by rw [startA_stage0_eq]; exact hbd.2.1.2.2.1
    have hAdiff : ‖FreeStart.startA 1 0 0 t r - 1‖ ≤ 1 / 1000 := by rw [startA_stage0_eq]; exact hbd.2.1.1
    have htr2 : t * ‖r‖ ^ 2 ≤ 1 / 1000 := hbd.2.1.2.2.2.2
    have hA2_lo : (99 / 100 : ℝ) ≤ ‖FreeStart.startA 1 0 0 t r‖ ^ 2 := by nlinarith
    have hratio : (1 + (1 : ℝ) * t * ‖r‖ ^ 2) / ‖FreeStart.startA 1 0 0 t r‖ ^ 2 ≤ 102 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hAsq_diff : ‖(FreeStart.startA 1 0 0 t r) ^ 2 - 1‖ ≤ 3 / 1000 := by
      rw [show (FreeStart.startA 1 0 0 t r) ^ 2 - 1 =
        (FreeStart.startA 1 0 0 t r - 1) * (FreeStart.startA 1 0 0 t r + 1) by ring, norm_mul]
      have hadd : ‖FreeStart.startA 1 0 0 t r + 1‖ ≤ 3 :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      nlinarith [norm_nonneg (FreeStart.startA 1 0 0 t r - 1)]
    have htm : t * stage0mR δ ≤ t * r.im := mul_le_mul_of_nonneg_left hr.2.1 ht0.le
    have hterm2 : (1 / 2 : ℝ) * t * (3 * (10 : ℝ) ^ 3 * (t * r.im) ^ (-(1 / 2 : ℝ)) +
        24 * Real.pi / ((L : ℝ) * (t * r.im) ^ 3)) ≤ 1 / 100 := by
      have hp1 := Real.rpow_le_rpow_of_nonpos (mul_pos ht0 hm0) htm (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hp2 : 24 * Real.pi / ((L : ℝ) * (t * r.im) ^ 3) ≤ 24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos (Nat.cast_pos.mpr (NeZero.pos L)) (pow_pos (mul_pos ht0 hm0) 3))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ht0 hm0).le htm 3) (Nat.cast_nonneg L))
      calc (1 / 2 : ℝ) * t * (3 * (10 : ℝ) ^ 3 * (t * r.im) ^ (-(1 / 2 : ℝ)) +
            24 * Real.pi / ((L : ℝ) * (t * r.im) ^ 3))
          ≤ (1 / 2 : ℝ) * (3000 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) * t +
            24 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 3) * t) := by
            have := add_le_add (mul_le_mul_of_nonneg_left hp1 (by norm_num : (0 : ℝ) ≤ 3 * (10 : ℝ) ^ 3)) hp2
            nlinarith
        _ ≤ 1 / 100 := by linarith [hlt.1, hlt.2.1]
    have hterm1 : (1 / 2 : ℝ) * (1 + (1 : ℝ) * t * ‖r‖ ^ 2) / ‖FreeStart.startA 1 0 0 t r‖ ^ 2 ≤ 51 / 100 := by
      rw [mul_div_assoc]; linarith
    have hterm3 : ‖(FreeStart.startA 1 0 0 t r) ^ 2 - 1‖ *
        ((1 + (1 : ℝ) * t * ‖r‖ ^ 2) / ‖FreeStart.startA 1 0 0 t r‖ ^ 2) ≤ 4 / 1000 := by
      have : 0 ≤ (1 + (1 : ℝ) * t * ‖r‖ ^ 2) / ‖FreeStart.startA 1 0 0 t r‖ ^ 2 := by positivity
      nlinarith [norm_nonneg ((FreeStart.startA 1 0 0 t r) ^ 2 - 1)]
    have hterm4 : |(1 : ℝ)| * t * ‖r‖ ^ 2 ≤ 1 / 1000 := by simpa using htr2
    linarith
  refine ⟨by norm_num, fun v => ?_⟩
  rw [stage0K_eq_startKMat L ht0 hrim hfix]
  have h2 := FreeStart.start_half_I_add_K_opNorm_le L (Or.inr rfl) ht0 hrim hA0 hfix hre v
  have h81 : Traces.vecNormSq ((((1 : ℂ) / 2) • (1 + FreeStart.startKMat L 1 E 0 0 t r)) *ᵥ v) ≤
      (9 / 10 : ℝ) ^ 2 * Traces.vecNormSq v := by
    unfold Traces.vecNormSq
    have hnn : 0 ≤ ∑ x : Torus3D L, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  unfold Traces.vecNorm
  calc Real.sqrt (Traces.vecNormSq _) ≤ Real.sqrt ((9 / 10 : ℝ) ^ 2 * Traces.vecNormSq v) := Real.sqrt_le_sqrt h81
    _ = (9 / 10 : ℝ) * Real.sqrt (Traces.vecNormSq v) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Unconditional Stage-0 spatial decay (both `-1/4` and `-betaPar` exponents) below `stage0TimeThresh δ`. -/
theorem stage0_torusFreeGreen3D_spatial_decay {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    {r : ℂ} (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ)) (x : Torus3D L) :
    ‖FreeStart.torusFreeGreen3D L (FreeStart.startZ E 0 t r) x‖ ≤
        stage0Cdec * (1 + (FreeStart.torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4) ∧
      ‖FreeStart.torusFreeGreen3D L (FreeStart.startZ E 0 t r) x‖ ≤
        stage0Cdec * (1 + (FreeStart.torusLinfDist L x : ℝ)) ^ (-Freedman.betaPar) := by
  have hb := stage0TimeThresh_bounds ht; have hm0 := stage0mR_pos hδ
  have hm1 := stage0mR_le_one δ; have ht1 : t ≤ 1 := hb.1.trans (by norm_num)
  set z : ℂ := FreeStart.startZ E 0 t r
  have hzim : z.im = t * r.im := by simp [z, FreeStart.startZ]
  have hzim_ge : t * stage0mR δ ≤ z.im := by rw [hzim]; exact mul_le_mul_of_nonneg_left hr.2.1 ht0.le
  have hzim_pos : 0 < z.im := lt_of_lt_of_le (mul_pos ht0 hm0) hzim_ge
  have hzim_le : z.im ≤ 1 / 4 := by
    rw [hzim]
    have h1 := (le_div_iff₀ (by unfold stage0MR; norm_num : (0 : ℝ) < 2 * stage0MR)).mp hb.2.2.1
    have hR : FreeStart.patchR δ ≤ 1 / 4 := min_le_right _ _; nlinarith [hr.2.2]
  have hmin_eq : min (z.im / 36) (1 / 3) = z.im / 36 := min_eq_left (by linarith)
  have hL_ge_pow : (t ^ (20 : ℕ))⁻¹ ≤ (L : ℝ) := by
    rwa [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast] at hL
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hαL : 4 ≤ min (z.im / 36) (1 / 3) * (L : ℝ) := by
    rw [hmin_eq]
    have h1 : (t * stage0mR δ / 36) * (t ^ (20 : ℕ))⁻¹ ≤ (z.im / 36) * (L : ℝ) :=
      mul_le_mul (by linarith) hL_ge_pow (by positivity) (by positivity)
    have h2 : (t * stage0mR δ / 36) * (t ^ (20 : ℕ))⁻¹ = stage0mR δ / (36 * t ^ (19 : ℕ)) := by
      field_simp [ht0.ne']
    have h3 : (4 : ℝ) ≤ stage0mR δ / (36 * t ^ (19 : ℕ)) := by
      rw [le_div_iff₀ (by positivity)]
      have ht19 := t_pow_le_self ht0 ht1 (n := 19) (by omega)
      have hmt : t ≤ stage0mR δ / 1000000 := by nlinarith [sq_nonneg (stage0mR δ), hb.2.2.2.2.2.2.2.1]
      nlinarith
    linarith
  have htail : (30 / z.im) * Real.exp (-(min (z.im / 36) (1 / 3) * (L : ℝ)) / 2) ≤
      (1 + (L : ℝ)) ^ (-(1 : ℝ) / 4) := by
    rw [hmin_eq]; set u : ℝ := (z.im / 36) * (L : ℝ) / 2
    have hu0 : 0 < u := by positivity
    have hexp_ge : u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.pow_div_factorial_le_exp u hu0.le 2; norm_num [Nat.factorial] at h; exact h
    have hexp_neg : Real.exp (-u) ≤ 2 / u ^ 2 := by
      rw [Real.exp_neg, ← one_div]
      calc 1 / Real.exp u ≤ 1 / (u ^ 2 / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hexp_ge
        _ = 2 / u ^ 2 := by field_simp [hu0.ne']
    have hL14 : 1 / (2 * (L : ℝ)) ≤ (1 + (L : ℝ)) ^ (-(1 : ℝ) / 4) := by
      have h2L : (1 + (L : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 * (L : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans
          (by rw [Real.rpow_one]; linarith)
      rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by linarith), ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) h2L
    have hmain : (30 / z.im) * (2 / u ^ 2) ≤ 1 / (2 * (L : ℝ)) := by
      have hkey : (480 : ℝ) ≤ z.im * (z.im / 36) ^ 2 * (L : ℝ) := by
        have h1 : (t * stage0mR δ) * (t * stage0mR δ / 36) ^ 2 * (t ^ (20 : ℕ))⁻¹ ≤
            z.im * (z.im / 36) ^ 2 * (L : ℝ) :=
          mul_le_mul (mul_le_mul hzim_ge (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            (by positivity) hzim_pos.le) hL_ge_pow (by positivity) (by positivity)
        have h2 : (t * stage0mR δ) * (t * stage0mR δ / 36) ^ 2 * (t ^ (20 : ℕ))⁻¹ =
            (stage0mR δ) ^ 3 / (1296 * t ^ (17 : ℕ)) := by field_simp [ht0.ne']; ring
        have h3 : (480 : ℝ) ≤ (stage0mR δ) ^ 3 / (1296 * t ^ (17 : ℕ)) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [t_pow_le_self ht0 ht1 (n := 17) (by omega), hb.2.2.2.2.2.2.2.1]
        linarith
      have heq : (30 / z.im) * (2 / u ^ 2) = 240 / (z.im * (z.im / 36) ^ 2 * (L : ℝ) ^ 2) := by
        dsimp only [u]; field_simp [hzim_pos.ne', hLpos.ne']; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [show -((z.im / 36) * (L : ℝ)) / 2 = -u by dsimp only [u]; ring]
    exact (mul_le_mul_of_nonneg_left hexp_neg (by positivity)).trans (hmain.trans hL14)
  exact torusFreeGreen3D_spatial_decay_uncond L hzim_pos hαL htail x

/-- Unconditional Stage-0 fourth-moment cap `≤ (3/4) t^{1 + δ}` below `stage0TimeThresh δ`. -/
theorem stage0_fourth_cap {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    {r : ℂ} (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ))
    (hfix : FreeStart.startMapL L 1 E 0 0 t r = r) (i : Torus3D L) :
    ∑ j : Torus3D L, (if j = i then (0 : ℝ) else (StageState.stage0F L t r E i j) ^ 2) ≤
      (3 / 4 : ℝ) * t ^ (1 + Freedman.deltaPar) := by
  have hb := stage0TimeThresh_bounds ht; have ht1 : t ≤ 1 := hb.1.trans (by norm_num)
  have hrim : 0 < r.im := lt_of_lt_of_le (stage0mR_pos hδ) hr.2.1
  have hbd := stage0_r_A_kappa_bounds hδ ht0 ht hr
  have hA0 : FreeStart.startA 1 0 0 t r ≠ 0 := by rw [startA_stage0_eq]; exact hbd.2.1.2.2.2.1
  have hAn2 : ‖FreeStart.startA 1 0 0 t r‖ ≤ 2 := by
    rw [startA_stage0_eq]; exact hbd.2.1.2.2.1.trans (by norm_num)
  have hG_dec : ∀ x : Torus3D L, ‖FreeStart.torusFreeGreen3D L (FreeStart.startZ E 0 t r) x‖ ≤
      stage0Cdec * (1 + (FreeStart.torusLinfDist L x : ℝ)) ^ (-(1 : ℝ) / 4) := fun x =>
    (stage0_torusFreeGreen3D_spatial_decay hδ ht0 ht hL hr x).1
  have hG_unif : ∀ x : Torus3D L,
      ‖FreeStart.torusFreeGreen3D L (FreeStart.startZ E 0 t r) x‖ ≤ stage0Cdec := fun x =>
    (hG_dec x).trans (mul_le_of_le_one_right (by unfold stage0Cdec; norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) (FreeStart.torusLinfDist L x)]) (by norm_num)))
  have hsmall : 27 * ‖FreeStart.startA 1 0 0 t r‖ ^ 4 * stage0Cdec ^ 4 * t ^ ((49 : ℝ) / 100) +
      ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * stage0Cdec ^ 2 * t ^ ((11 : ℝ) / 150) ≤ 3 / 4 := by
    have hK4pos : 0 < stage0K4 := by unfold stage0K4 stage0Cdec; positivity
    have ht15 : t ^ ((1 : ℝ) / 15) ≤ 3 / (4 * stage0K4) := by
      have h1 := Real.rpow_le_rpow ht0.le hb.2.2.2.2.2.2.2.2.2.2 (by norm_num : (0 : ℝ) ≤ 1 / 15)
      rw [← Real.rpow_natCast (3 / (4 * stage0K4)) 15, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    have hp1 := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 : ℝ) / 15 ≤ 49 / 100)
    have hp2 := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 : ℝ) / 15 ≤ 11 / 150)
    have hA4 : ‖FreeStart.startA 1 0 0 t r‖ ^ 4 ≤ 16 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hAn2 4; norm_num at this; exact this
    have hA2 : ‖FreeStart.startA 1 0 0 t r‖ ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hAn2 2; norm_num at this; exact this
    have hC4 : (0 : ℝ) ≤ stage0Cdec ^ 4 := by unfold stage0Cdec; positivity
    have hC2 : (0 : ℝ) ≤ stage0Cdec ^ 2 := by unfold stage0Cdec; positivity
    calc _ ≤ 27 * 16 * stage0Cdec ^ 4 * t ^ ((1 : ℝ) / 15) + 4 * stage0Cdec ^ 2 * t ^ ((1 : ℝ) / 15) := by gcongr
      _ = stage0K4 * t ^ ((1 : ℝ) / 15) := by unfold stage0K4; ring
      _ ≤ stage0K4 * (3 / (4 * stage0K4)) := mul_le_mul_of_nonneg_left ht15 hK4pos.le
      _ = 3 / 4 := by field_simp [hK4pos.ne']
  have hcap := FreeStart.start_fourth_moment_le_cap L (Or.inr rfl) ht0 ht1 hrim hA0 hfix
    (by unfold stage0Cdec; norm_num) hG_unif hG_dec hsmall
  have hbij : ∑ j : Torus3D L, (if j = i then (0 : ℝ) else (StageState.stage0F L t r E i j) ^ 2) =
      ∑ x : Torus3D L, (if x = 0 then (0 : ℝ) else ‖FreeStart.startHKernel L 1 E 0 0 t r x‖ ^ 4) := by
    have h1 : ∀ j : Torus3D L,
        (if j = i then (0 : ℝ) else (StageState.stage0F L t r E i j) ^ 2) =
          (if i - j = 0 then (0 : ℝ) else ‖FreeStart.startHKernel L 1 E 0 0 t r (i - j)‖ ^ 4) := fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right hji, ite_eq_right (sub_ne_zero.mpr (Ne.symm hji)),
          stage0F_eq_norm_sq_startHKernel L ht0 hrim hfix i j]; ring
    simp_rw [h1]
    exact Equiv.sum_comp (Equiv.subLeft i)
      (fun x => if x = 0 then (0 : ℝ) else ‖FreeStart.startHKernel L 1 E 0 0 t r x‖ ^ 4)
  have hsum_eq : ∑ j : Torus3D L, (if j = i then (0 : ℝ) else (StageState.stage0F L t r E i j) ^ 2) =
      ∑ x ∈ Finset.univ.erase (0 : Torus3D L), ‖FreeStart.startHKernel L 1 E 0 0 t r x‖ ^ 4 := by
    rw [hbij, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Torus3D L))]
    simp only [ite_true, zero_add]
    exact Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1
  rw [hsum_eq, show (1 + Freedman.deltaPar : ℝ) = (101 : ℝ) / 100 by unfold Freedman.deltaPar; norm_num]
  exact hcap

private lemma stage0_formA_hf_cap {δ t : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    {r : ℂ} (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ)) :
    40 * (10 : ℝ) ^ 3 * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * t ^ ((1 : ℝ) / 8) +
      24 * Real.pi * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) +
      |(1 : ℝ)| * t * ‖r‖ ^ 2 ≤ min (1 / 2) (t ^ Freedman.kPar / 2) := by
  have hb := stage0TimeThresh_bounds ht; have hm0 := stage0mR_pos hδ
  have hm1 := stage0mR_le_one δ; have ht1 : t ≤ 1 := hb.1.trans (by norm_num)
  have hMpos : (0 : ℝ) < stage0MR := by unfold stage0MR; norm_num
  have hrim : 0 < r.im := lt_of_lt_of_le hm0 hr.2.1
  have hbd := stage0_r_A_kappa_bounds hδ ht0 ht hr
  have hAn2 : ‖FreeStart.startA 1 0 0 t r‖ ≤ 2 := by
    rw [startA_stage0_eq]; exact hbd.2.1.2.2.1.trans (by norm_num)
  have hA2 : ‖FreeStart.startA 1 0 0 t r‖ ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hAn2 2; norm_num at this; exact this
  have hLinv : ((L : ℝ))⁻¹ ≤ t ^ (20 : ℕ) := inv_L_le_pow20 ht0 hL
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hk_pos : 0 < Freedman.kPar := by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num
  have hk_le : Freedman.kPar ≤ 1 / 16 := by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num
  have htk_le1 : t ^ Freedman.kPar ≤ 1 := Real.rpow_le_one ht0.le ht1 hk_pos.le
  rw [min_eq_right (by linarith)]
  have htk_ge16 := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hk_le
  have htk_ge2 := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (hk_le.trans (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2))
  have htk_ge1 : t ≤ t ^ Freedman.kPar := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (hk_le.trans (by norm_num : (1 / 16 : ℝ) ≤ 1))
  have htk_nn : 0 ≤ t ^ Freedman.kPar := Real.rpow_nonneg ht0.le _
  have hT1 : 40 * (10 : ℝ) ^ 3 * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * t ^ ((1 : ℝ) / 8) ≤
      (1 / 6 : ℝ) * t ^ Freedman.kPar := by
    have hrp : r.im ^ (-(3 : ℝ) / 4) ≤ (stage0mR δ)⁻¹ :=
      (Real.rpow_le_rpow_of_nonpos hm0 hr.2.1 (by norm_num)).trans
        (by rw [← Real.rpow_neg_one (stage0mR δ)]; exact Real.rpow_le_rpow_of_exponent_ge hm0 hm1 (by norm_num))
    have ht16 : t ^ ((1 : ℝ) / 16) ≤ stage0mR δ / 960000 := by
      have h1 := Real.rpow_le_rpow ht0.le hb.2.2.2.2.2.2.2.2.1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_natCast (stage0mR δ / 960000) 16, ← Real.rpow_mul (by positivity)] at h1; simpa using h1
    have ht8 : t ^ ((1 : ℝ) / 8) = t ^ ((1 : ℝ) / 16) * t ^ ((1 : ℝ) / 16) := by
      rw [← Real.rpow_add ht0]; congr 1; norm_num
    have hfront : 40 * (10 : ℝ) ^ 3 * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) ≤
        160000 * (stage0mR δ)⁻¹ :=
      mul_le_mul (by linarith) hrp (Real.rpow_nonneg hrim.le _) (by norm_num)
    calc 40 * (10 : ℝ) ^ 3 * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * t ^ ((1 : ℝ) / 8)
        ≤ (160000 * (stage0mR δ)⁻¹) * ((stage0mR δ / 960000) * t ^ Freedman.kPar) := by
          rw [ht8]
          exact mul_le_mul hfront (mul_le_mul ht16 htk_ge16 (Real.rpow_nonneg ht0.le _) (by positivity))
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg ht0.le _)) (by positivity)
      _ = (1 / 6 : ℝ) * t ^ Freedman.kPar := by field_simp [hm0.ne']; ring
  have hT2 : 24 * Real.pi * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) ≤
      (1 / 6 : ℝ) * t ^ Freedman.kPar := by
    have ht17 := t_pow_le_self ht0 ht1 (n := 17) (by omega)
    have hcoef384 : 24 * Real.pi * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 ≤ 384 :=
      (mul_le_mul (by linarith : 24 * Real.pi ≤ 96) hA2 (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
    calc 24 * Real.pi * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3)
        = 24 * Real.pi * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * ((L : ℝ))⁻¹ / (t ^ 2 * r.im ^ 3) := by
          field_simp [ht0.ne', hrim.ne']
      _ ≤ 384 * t ^ (20 : ℕ) / (t ^ 2 * (stage0mR δ) ^ 3) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hcoef384 hLinv (inv_nonneg.mpr (Nat.cast_nonneg L)) (by norm_num))
            (mul_pos (sq_pos_of_pos ht0) (pow_pos hm0 3))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le hr.2.1 3) (sq_nonneg t))
      _ = (384 * t ^ (17 : ℕ) / (stage0mR δ) ^ 3) * t := by field_simp [ht0.ne', hm0.ne']
      _ ≤ (384 * ((stage0mR δ) ^ 3 / 1000000) / (stage0mR δ) ^ 3) * t ^ Freedman.kPar :=
          mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (ht17.trans hb.2.2.2.2.2.2.2.1) (by norm_num)) (pow_nonneg hm0.le 3))
            htk_ge1 ht0.le (by positivity)
      _ ≤ (1 / 6 : ℝ) * t ^ Freedman.kPar := by
          rw [show 384 * ((stage0mR δ) ^ 3 / 1000000) / (stage0mR δ) ^ 3 = 384 / 1000000 by field_simp [hm0.ne']]
          exact mul_le_mul_of_nonneg_right (by norm_num) htk_nn
  have hT3 : |(1 : ℝ)| * t * ‖r‖ ^ 2 ≤ (1 / 6 : ℝ) * t ^ Freedman.kPar := by
    rw [abs_one, one_mul]
    have hsq : ‖r‖ ^ 2 ≤ 4 * stage0MR ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg r) hbd.1.2.2 2
      rw [mul_pow] at h1; norm_num at h1; exact h1
    have hrt : Real.sqrt t ≤ 1 / (24 * stage0MR ^ 2) := by
      rw [Real.sqrt_le_left (by positivity), div_pow, one_pow]; exact hb.2.2.2.2.2.2.2.2.2.1
    have ht_split : t * ‖r‖ ^ 2 = (‖r‖ ^ 2 * Real.sqrt t) * t ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt ht0.le, mul_comm]
    calc t * ‖r‖ ^ 2 = (‖r‖ ^ 2 * Real.sqrt t) * t ^ ((1 : ℝ) / 2) := ht_split
      _ ≤ (4 * stage0MR ^ 2 * (1 / (24 * stage0MR ^ 2))) * t ^ Freedman.kPar :=
          mul_le_mul (mul_le_mul hsq hrt (Real.sqrt_nonneg t) (by positivity))
            htk_ge2 (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = (1 / 6 : ℝ) * t ^ Freedman.kPar := by field_simp [hMpos.ne']; ring
  linarith

private lemma stage0_formA_hyps {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    (hE : |E| ≤ 6 - 2 * δ) {r : ℂ} (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ)) :
    |(FreeStart.startZ E 0 t r).re| ≤ 6 - δ ∧
    t * r.im ≤ FreeStart.patchR δ / 2 ∧
    2 * Real.pi / FreeStart.patchR1 δ ≤ (L : ℝ) ∧
    4 * Real.pi / (t * r.im) ≤ (L : ℝ) ∧
    Real.sqrt t ≤ FreeStart.patchR δ / 4 ∧
    40 * (10 : ℝ) ^ 3 * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) * t ^ ((1 : ℝ) / 8) +
      24 * Real.pi * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) +
      |(1 : ℝ)| * t * ‖r‖ ^ 2 ≤ min (1 / 2) (t ^ Freedman.kPar / 2) := by
  have hb := stage0TimeThresh_bounds ht; have hm0 := stage0mR_pos hδ
  have hm1 := stage0mR_le_one δ; have ht1 : t ≤ 1 := hb.1.trans (by norm_num)
  have hL_ge_pow : (t ^ (20 : ℕ))⁻¹ ≤ (L : ℝ) := by
    rwa [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast] at hL
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hR1pos := FreeStart.patchR1_pos hδ; have hRpos := FreeStart.patchR_pos hδ
  refine ⟨?_, ?_, ?_, ?_, Real.sqrt_le_iff.mpr ⟨by linarith, hb.2.2.2.1⟩, stage0_formA_hf_cap hδ ht0 ht hL hr⟩
  · rw [show (FreeStart.startZ E 0 t r).re = E + t * r.re by simp [FreeStart.startZ]]
    have h1 : |E + t * r.re| ≤ |E| + t * |r.re| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos ht0])
    have h2 := (le_div_iff₀ (by unfold stage0MR; norm_num : (0 : ℝ) < 2 * stage0MR)).mp hb.2.1
    nlinarith [hr.1]
  · have h1 := (le_div_iff₀ (by unfold stage0MR; norm_num : (0 : ℝ) < 2 * stage0MR)).mp hb.2.2.1
    nlinarith [hr.2.2]
  · have h1 : 2 * Real.pi / FreeStart.patchR1 δ ≤ t⁻¹ := by
      rw [le_inv_comm₀ (by positivity) ht0, inv_div]; exact hb.2.2.2.2.1
    have h2 : t⁻¹ ≤ (t ^ (20 : ℕ))⁻¹ := inv_anti₀ (pow_pos ht0 20) (t_pow_le_self ht0 ht1 (by omega))
    linarith
  · have h1 : 4 * Real.pi / (t * r.im) ≤ 4 * Real.pi / (t * stage0mR δ) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos ht0 hm0) (mul_le_mul_of_nonneg_left hr.2.1 ht0.le)
    have h2 : 4 * Real.pi / (t * stage0mR δ) ≤ (t ^ (20 : ℕ))⁻¹ := by
      rw [div_le_iff₀ (mul_pos ht0 hm0), mul_comm (t ^ (20 : ℕ))⁻¹, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos ht0 20)]
      have ht19 := t_pow_le_self ht0 ht1 (n := 19) (by omega)
      have hmt : t ≤ stage0mR δ / 1000000 := by nlinarith [sq_nonneg (stage0mR δ), hb.2.2.2.2.2.2.2.1]
      have h16 : 4 * Real.pi * t ^ (19 : ℕ) ≤ 16 * t :=
        mul_le_mul (by linarith) ht19 (pow_nonneg ht0.le 19) (by norm_num)
      have h16t : 16 * t ≤ stage0mR δ := by linarith
      calc 4 * Real.pi * t ^ (20 : ℕ) = (4 * Real.pi * t ^ (19 : ℕ)) * t := by ring
        _ ≤ (16 * t) * t := mul_le_mul_of_nonneg_right h16 ht0.le
        _ ≤ stage0mR δ * t := mul_le_mul_of_nonneg_right h16t ht0.le
        _ = t * stage0mR δ := mul_comm _ _
    linarith

private lemma stage0_two_sided_F {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    (hE : |E| ≤ 6 - 2 * δ) {r : ℂ} (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ))
    (hfix : FreeStart.startMapL L 1 E 0 0 t r = r) :
    ∀ ξ : Torus3D L, ξ ≠ 0 →
      stage0Clo δ * min 1 (FreeStart.torusFreqNormSq L ξ / (t * r.im) ^ 2) ≤
        1 - (FreeStart.torusDFT L (FreeStart.startFKernel L 1 E 0 0 t r) ξ).re ∧
      1 - (FreeStart.torusDFT L (FreeStart.startFKernel L 1 E 0 0 t r) ξ).re ≤
        (16 : ℝ) * min 1 (FreeStart.torusFreqNormSq L ξ / (t * r.im) ^ 2) := by
  have hm0 := stage0mR_pos hδ; have hrim : 0 < r.im := lt_of_lt_of_le hm0 hr.2.1
  have hbd := stage0_r_A_kappa_bounds hδ ht0 ht hr
  have hA0 : FreeStart.startA 1 0 0 t r ≠ 0 := by rw [startA_stage0_eq]; exact hbd.2.1.2.2.2.1
  have hAn_lo : (1 / 2 : ℝ) ≤ ‖FreeStart.startA 1 0 0 t r‖ := by rw [startA_stage0_eq]; linarith [hbd.2.1.2.1]
  have hfA := stage0_formA_hyps hδ ht0 ht hL hE hr
  have hhf_half : 40 * (10 : ℝ) ^ 3 * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) *
      (4 * t / FreeStart.patchR δ) ^ ((1 : ℝ) / 4) +
      24 * Real.pi * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 / ((L : ℝ) * t ^ 2 * r.im ^ 3) +
      |(1 : ℝ)| * t * ‖r‖ ^ 2 ≤ 1 / 2 := by
    have hpow : (4 * t / FreeStart.patchR δ) ^ ((1 : ℝ) / 4) ≤ t ^ ((1 : ℝ) / 8) := by
      have hle : 4 * t / FreeStart.patchR δ ≤ Real.sqrt t := by
        rw [div_le_iff₀ (FreeStart.patchR_pos hδ)]
        have hmul := mul_le_mul_of_nonneg_left hfA.2.2.2.2.1 (Real.sqrt_nonneg t)
        rw [Real.mul_self_sqrt ht0.le] at hmul; linarith
      calc (4 * t / FreeStart.patchR δ) ^ ((1 : ℝ) / 4)
          ≤ (Real.sqrt t) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (div_nonneg (by positivity) (FreeStart.patchR_pos hδ).le) hle (by norm_num)
        _ = t ^ ((1 : ℝ) / 8) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; norm_num
    have hnn : 0 ≤ 40 * (10 : ℝ) ^ 3 * ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * r.im ^ (-(3 : ℝ) / 4) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hrim.le _)
    have hle1 := mul_le_mul_of_nonneg_left hpow hnn
    linarith [hfA.2.2.2.2.2.trans (min_le_left _ _)]
  intro ξ hξ
  have h2 := FreeStart.startF_one_sub_two_sided L (C₀ := 10) (by norm_num)
    freeStart_bessel1D_zero_decay hδ (Or.inr rfl) ht0 hrim hA0 hfix hfA.1 hfA.2.1
    hfA.2.2.1 hfA.2.2.2.1 hhf_half hξ
  have hclo_le : stage0Clo δ ≤
      min (1 / 2) ((‖FreeStart.startA 1 0 0 t r‖ ^ 2 / r.im) *
        ((FreeStart.patchR1 δ) ^ 2 * (FreeStart.patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3))) := by
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hA4 : (1 / 4 : ℝ) ≤ ‖FreeStart.startA 1 0 0 t r‖ ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by unfold stage0MR; positivity) hrim]; nlinarith [hr.2.2]
  have hChi_le : max 2 (8 * (1 + (1 : ℝ) * t * ‖r‖ ^ 2)) ≤ 16 :=
    max_le (by norm_num) (by linarith [hbd.2.1.2.2.2.2])
  have hmin_nn : 0 ≤ min 1 (FreeStart.torusFreqNormSq L ξ / (t * r.im) ^ 2) :=
    le_min zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  exact ⟨(mul_le_mul_of_nonneg_right hclo_le hmin_nn).trans h2.1,
    h2.2.trans (mul_le_mul_of_nonneg_right hChi_le hmin_nn)⟩

private lemma stage0_one_sub_F_pos {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    (hE : |E| ≤ 6 - 2 * δ) {r : ℂ} (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ))
    (hfix : FreeStart.startMapL L 1 E 0 0 t r = r) :
    ∀ ξ : Torus3D L, ξ ≠ 0 →
      0 < 1 - (FreeStart.torusDFT L (FreeStart.startFKernel L 1 E 0 0 t r) ξ).re := fun ξ hξ => by
  have hrim : 0 < r.im := lt_of_lt_of_le (stage0mR_pos hδ) hr.2.1
  exact lt_of_lt_of_le (mul_pos (stage0Clo_pos hδ)
    (lt_min zero_lt_one (div_pos (FreeStart.torusFreqNormSq_pos_of_ne_zero L hξ) (pow_pos (mul_pos ht0 hrim) 2))))
    (stage0_two_sided_F hδ ht0 ht hL hE hr hfix ξ hξ).1

/-- Unconditional Stage-0 broad Comparison Form `(A)` below `stage0TimeThresh δ`. -/
theorem stage0_form_broad {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    (hE : |E| ≤ 6 - 2 * δ) {r : ℂ} (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ))
    (hfix : FreeStart.startMapL L 1 E 0 0 t r = r) {z : Torus3D L → ℂ} (hneut : ∑ i, z i = 0) :
    let p0 := TrialUpdates.pSite r (Replay.A_coupled 0 t r)
    let X0 := SweepCommit.dualForm (TrialUpdates.portDirichlet (fun _ => p0) (StageState.stage0F L t r E)) z
    stage0CbroadLo δ * (Traces.vecNormSq z + t ^ 2 * TrialUpdates.torusInvLap L z) ≤ X0 ∧
      X0 ≤ stage0CbroadHi δ * (Traces.vecNormSq z + t ^ 2 * TrialUpdates.torusInvLap L z) := by
  intro p0 X0
  have hm0 := stage0mR_pos hδ; have hm1 := stage0mR_le_one δ
  have hMpos : (0 : ℝ) < stage0MR := by unfold stage0MR; norm_num
  have hrim : 0 < r.im := lt_of_lt_of_le hm0 hr.2.1
  have hbd := stage0_r_A_kappa_bounds hδ ht0 ht hr
  have hA0 : FreeStart.startA 1 0 0 t r ≠ 0 := by rw [startA_stage0_eq]; exact hbd.2.1.2.2.2.1
  have hAn_lo : (1 / 2 : ℝ) ≤ ‖FreeStart.startA 1 0 0 t r‖ := by rw [startA_stage0_eq]; linarith [hbd.2.1.2.1]
  have hAn_hi : ‖FreeStart.startA 1 0 0 t r‖ ≤ 2 := by rw [startA_stage0_eq]; linarith [hbd.2.1.2.2.1]
  have hts := stage0_two_sided_F hδ ht0 ht hL hE hr hfix
  have hpos := stage0_one_sub_F_pos hδ ht0 ht hL hE hr hfix
  have hXeq : X0 = FreeStart.startInverseForm L 1 E 0 0 t r z :=
    stage0_dualForm_eq_startInverseForm L ht0 hrim hA0 hfix hpos hneut
  have hbr := FreeStart.start_comparison_broad L ht0 hrim hA0 (stage0Clo_pos hδ) (by norm_num) hts hneut
  rw [torusInvLapForm_eq_trial] at hbr
  change (1 / (2 * (16 : ℝ) * (FreeStart.startP 1 0 0 t r) ^ 2)) *
        (Traces.vecNormSq z + (4 / Real.pi ^ 2) * (t * r.im) ^ 2 * TrialUpdates.torusInvLap L z) ≤ _ ∧
      _ ≤ (1 / (stage0Clo δ * (FreeStart.startP 1 0 0 t r) ^ 2)) *
        (Traces.vecNormSq z + (t * r.im) ^ 2 * TrialUpdates.torusInvLap L z) at hbr
  set p := FreeStart.startP 1 0 0 t r
  have hp_lo : stage0mR δ / 2 ≤ p := div_le_div₀ hrim.le hr.2.1 (by linarith) hAn_hi
  have hp_hi : p ≤ 2 * stage0MR := by
    dsimp only [p, FreeStart.startP]; rw [div_le_iff₀ (by linarith)]; nlinarith [hr.2.2, hAn_lo, hMpos]
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hVnn : 0 ≤ Traces.vecNormSq z := Traces.vecNormSq_nonneg z
  have hLnn : 0 ≤ TrialUpdates.torusInvLap L z := torusInvLap_nonneg L z
  have hsum_nn : 0 ≤ Traces.vecNormSq z + t ^ 2 * TrialUpdates.torusInvLap L z :=
    add_nonneg hVnn (mul_nonneg (sq_nonneg t) hLnn)
  rw [hXeq]
  refine ⟨?_, ?_⟩
  · have hpi3 := Real.pi_gt_three
    have h4pi_nn : 0 ≤ (4 / Real.pi ^ 2 : ℝ) := div_nonneg (by norm_num) (sq_nonneg _)
    have hfac1 : (4 / Real.pi ^ 2) * (stage0mR δ) ^ 2 ≤ 1 := by
      have h1 : (4 / Real.pi ^ 2 : ℝ) ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
      have h2 : (stage0mR δ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (stage0mR δ)]
    have hfac2 : (stage0mR δ) ^ 2 ≤ r.im ^ 2 := pow_le_pow_left₀ hm0.le hr.2.1 2
    have hcoef_lo : stage0CbroadLo δ ≤ (1 / (2 * (16 : ℝ) * p ^ 2)) * ((4 / Real.pi ^ 2) * (stage0mR δ) ^ 2) := by
      unfold stage0CbroadLo
      have hp2 : p ^ 2 ≤ (2 * stage0MR) ^ 2 := pow_le_pow_left₀ hp_pos.le hp_hi 2
      calc (stage0mR δ) ^ 2 / (32 * Real.pi ^ 2 * stage0MR ^ 2)
          = (1 / (2 * (16 : ℝ) * (2 * stage0MR) ^ 2)) * ((4 / Real.pi ^ 2) * (stage0mR δ) ^ 2) := by
            field_simp [Real.pi_pos.ne', hMpos.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
            (mul_nonneg h4pi_nn (sq_nonneg _))
    have hmid : ((4 / Real.pi ^ 2) * (stage0mR δ) ^ 2) * (Traces.vecNormSq z + t ^ 2 * TrialUpdates.torusInvLap L z) ≤
        Traces.vecNormSq z + (4 / Real.pi ^ 2) * (t * r.im) ^ 2 * TrialUpdates.torusInvLap L z := by
      have h1 : (4 / Real.pi ^ 2) * (stage0mR δ) ^ 2 * Traces.vecNormSq z ≤ Traces.vecNormSq z :=
        mul_le_of_le_one_left hVnn hfac1
      have h2 : (4 / Real.pi ^ 2) * (stage0mR δ) ^ 2 * (t ^ 2 * TrialUpdates.torusInvLap L z) ≤
          (4 / Real.pi ^ 2) * (t * r.im) ^ 2 * TrialUpdates.torusInvLap L z := by
        calc (4 / Real.pi ^ 2) * (stage0mR δ) ^ 2 * (t ^ 2 * TrialUpdates.torusInvLap L z)
            = (4 / Real.pi ^ 2) * t ^ 2 * (stage0mR δ) ^ 2 * TrialUpdates.torusInvLap L z := by ring
          _ ≤ (4 / Real.pi ^ 2) * t ^ 2 * r.im ^ 2 * TrialUpdates.torusInvLap L z := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac2 (mul_nonneg h4pi_nn (sq_nonneg t))) hLnn
          _ = (4 / Real.pi ^ 2) * (t * r.im) ^ 2 * TrialUpdates.torusInvLap L z := by ring
      linarith
    calc stage0CbroadLo δ * (Traces.vecNormSq z + t ^ 2 * TrialUpdates.torusInvLap L z)
        ≤ (1 / (2 * (16 : ℝ) * p ^ 2)) * (((4 / Real.pi ^ 2) * (stage0mR δ) ^ 2) *
            (Traces.vecNormSq z + t ^ 2 * TrialUpdates.torusInvLap L z)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef_lo hsum_nn
      _ ≤ (1 / (2 * (16 : ℝ) * p ^ 2)) *
            (Traces.vecNormSq z + (4 / Real.pi ^ 2) * (t * r.im) ^ 2 * TrialUpdates.torusInvLap L z) :=
          mul_le_mul_of_nonneg_left hmid (div_nonneg zero_le_one (by positivity))
      _ ≤ FreeStart.startInverseForm L 1 E 0 0 t r z := hbr.1
  · have hr2 : r.im ^ 2 ≤ stage0MR ^ 2 := pow_le_pow_left₀ hrim.le hr.2.2 2
    have hM2_ge1 : (1 : ℝ) ≤ stage0MR ^ 2 := by unfold stage0MR; norm_num
    have hclo_pos := stage0Clo_pos hδ
    have hp2_lo : (stage0mR δ / 2) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by positivity) hp_lo 2
    have hcoef_hi : (1 / (stage0Clo δ * p ^ 2)) * stage0MR ^ 2 ≤ stage0CbroadHi δ := by
      unfold stage0CbroadHi
      calc (1 / (stage0Clo δ * p ^ 2)) * stage0MR ^ 2
          ≤ (1 / (stage0Clo δ * (stage0mR δ / 2) ^ 2)) * stage0MR ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one
              (mul_pos hclo_pos (by positivity)) (mul_le_mul_of_nonneg_left hp2_lo hclo_pos.le)) (sq_nonneg _)
        _ = 4 * stage0MR ^ 2 / (stage0Clo δ * (stage0mR δ) ^ 2) := by
            field_simp [hclo_pos.ne', hm0.ne']; ring
    have hmid : Traces.vecNormSq z + (t * r.im) ^ 2 * TrialUpdates.torusInvLap L z ≤
        stage0MR ^ 2 * (Traces.vecNormSq z + t ^ 2 * TrialUpdates.torusInvLap L z) := by
      have h1 : Traces.vecNormSq z ≤ stage0MR ^ 2 * Traces.vecNormSq z := le_mul_of_one_le_left hVnn hM2_ge1
      have h2 : (t * r.im) ^ 2 * TrialUpdates.torusInvLap L z ≤
          stage0MR ^ 2 * (t ^ 2 * TrialUpdates.torusInvLap L z) := by
        rw [mul_pow, show stage0MR ^ 2 * (t ^ 2 * TrialUpdates.torusInvLap L z) =
          t ^ 2 * stage0MR ^ 2 * TrialUpdates.torusInvLap L z by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 (sq_nonneg t)) hLnn
      linarith
    calc FreeStart.startInverseForm L 1 E 0 0 t r z
        ≤ (1 / (stage0Clo δ * p ^ 2)) * (Traces.vecNormSq z + (t * r.im) ^ 2 * TrialUpdates.torusInvLap L z) := hbr.2
      _ ≤ (1 / (stage0Clo δ * p ^ 2)) * (stage0MR ^ 2 * (Traces.vecNormSq z + t ^ 2 * TrialUpdates.torusInvLap L z)) :=
          mul_le_mul_of_nonneg_left hmid (div_nonneg zero_le_one (mul_nonneg hclo_pos.le (sq_nonneg p)))
      _ ≤ stage0CbroadHi δ * (Traces.vecNormSq z + t ^ 2 * TrialUpdates.torusInvLap L z) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef_hi hsum_nn

/-- Unconditional Stage-0 sharp Comparison Form `(A)` below `stage0TimeThresh δ`. -/
theorem stage0_form_sharp {δ t E : ℝ} {L : ℕ} [NeZero L]
    (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ) (hL : t ^ (-20 : ℝ) ≤ (L : ℝ))
    (hE : |E| ≤ 6 - 2 * δ) {r : ℂ} (hr : r ∈ FreeStart.startRect stage0MR (stage0mR δ))
    (hfix : FreeStart.startMapL L 1 E 0 0 t r = r) {z : Torus3D L → ℂ} (hneut : ∑ i, z i = 0) :
    let p0 := TrialUpdates.pSite r (Replay.A_coupled 0 t r)
    let X0 := SweepCommit.dualForm (TrialUpdates.portDirichlet (fun _ => p0) (StageState.stage0F L t r E)) z
    X0 ≤ (1 + t ^ Freedman.kPar) * (p0⁻¹ ^ 2 * Traces.vecNormSq z) +
      stage0Csharp δ * t * TrialUpdates.torusInvLap L z := by
  intro p0 X0
  have hb := stage0TimeThresh_bounds ht; have ht1 : t ≤ 1 := hb.1.trans (by norm_num)
  have hm0 := stage0mR_pos hδ; have hrim : 0 < r.im := lt_of_lt_of_le hm0 hr.2.1
  have hbd := stage0_r_A_kappa_bounds hδ ht0 ht hr
  have hA0 : FreeStart.startA 1 0 0 t r ≠ 0 := by rw [startA_stage0_eq]; exact hbd.2.1.2.2.2.1
  have hAn_lo : (1 / 2 : ℝ) ≤ ‖FreeStart.startA 1 0 0 t r‖ := by rw [startA_stage0_eq]; linarith [hbd.2.1.2.1]
  have hAn_hi : ‖FreeStart.startA 1 0 0 t r‖ ≤ 2 := by rw [startA_stage0_eq]; linarith [hbd.2.1.2.2.1]
  have hfA := stage0_formA_hyps hδ ht0 ht hL hE hr
  have hsharp := FreeStart.start_comparison_form_A_complete L (C₀ := 10) (k := Freedman.kPar)
    (by norm_num) freeStart_bessel1D_zero_decay hδ (Or.inr rfl) ht0 ht1 hrim hA0 hfix
    hfA.1 hfA.2.1 hfA.2.2.1 hfA.2.2.2.1 hfA.2.2.2.2.1 hfA.2.2.2.2.2 hneut
  have hXeq : X0 = FreeStart.startInverseForm L 1 E 0 0 t r z :=
    stage0_dualForm_eq_startInverseForm L ht0 hrim hA0 hfix
      (stage0_one_sub_F_pos hδ ht0 ht hL hE hr hfix) hneut
  rw [torusInvLapForm_eq_trial, startP_stage0_eq] at hsharp
  change FreeStart.startInverseForm L 1 E 0 0 t r z ≤
      (1 + t ^ Freedman.kPar) * p0⁻¹ ^ 2 * Traces.vecNormSq z +
        ((1 + r.im ^ 2) /
          (((‖FreeStart.startA 1 0 0 t r‖ ^ 2 / r.im) *
            ((FreeStart.patchR1 δ) ^ 2 * (FreeStart.patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3))) * p0 ^ 2)) *
          t * TrialUpdates.torusInvLap L z at hsharp
  rw [hXeq]
  have hLnn : 0 ≤ TrialUpdates.torusInvLap L z := torusInvLap_nonneg L z
  have hclo_ge : stage0CloRaw δ ≤ (‖FreeStart.startA 1 0 0 t r‖ ^ 2 / r.im) *
      ((FreeStart.patchR1 δ) ^ 2 * (FreeStart.patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3)) := by
    unfold stage0CloRaw
    have hA4 : (1 / 4 : ℝ) ≤ ‖FreeStart.startA 1 0 0 t r‖ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hAn_lo 2; norm_num at this; exact this
    have hdiv : 1 / (4 * stage0MR) ≤ ‖FreeStart.startA 1 0 0 t r‖ ^ 2 / r.im := by
      rw [div_le_div_iff₀ (by unfold stage0MR; norm_num) hrim]
      calc 1 * r.im = r.im := one_mul _
        _ ≤ stage0MR := hr.2.2
        _ = (1 / 4 : ℝ) * (4 * stage0MR) := by ring
        _ ≤ ‖FreeStart.startA 1 0 0 t r‖ ^ 2 * (4 * stage0MR) :=
            mul_le_mul_of_nonneg_right hA4 (by unfold stage0MR; norm_num)
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hp_lo : stage0mR δ / 2 ≤ p0 := by
    dsimp only [p0]; rw [← startP_stage0_eq]; unfold FreeStart.startP
    exact div_le_div₀ hrim.le hr.2.1 (by linarith) hAn_hi
  have hp2_lo : (stage0mR δ / 2) ^ 2 ≤ p0 ^ 2 := pow_le_pow_left₀ (by positivity) hp_lo 2
  have hCsharp_ge : (1 + r.im ^ 2) /
      (((‖FreeStart.startA 1 0 0 t r‖ ^ 2 / r.im) *
        ((FreeStart.patchR1 δ) ^ 2 * (FreeStart.patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3))) * p0 ^ 2) ≤
      stage0Csharp δ := by
    unfold stage0Csharp
    have hr2 : r.im ^ 2 ≤ stage0MR ^ 2 := pow_le_pow_left₀ hrim.le hr.2.2 2
    calc _ ≤ (1 + stage0MR ^ 2) / (stage0CloRaw δ * (stage0mR δ / 2) ^ 2) :=
          div_le_div₀ (by positivity) (by linarith)
            (mul_pos (stage0CloRaw_pos hδ) (by positivity))
            (mul_le_mul hclo_ge hp2_lo (by positivity) (le_trans (stage0CloRaw_pos hδ).le hclo_ge))
      _ = 4 * (1 + stage0MR ^ 2) / (stage0CloRaw δ * (stage0mR δ) ^ 2) := by
          field_simp [(stage0CloRaw_pos hδ).ne', hm0.ne']; ring
  calc FreeStart.startInverseForm L 1 E 0 0 t r z
      ≤ (1 + t ^ Freedman.kPar) * p0⁻¹ ^ 2 * Traces.vecNormSq z +
          ((1 + r.im ^ 2) /
            (((‖FreeStart.startA 1 0 0 t r‖ ^ 2 / r.im) *
              ((FreeStart.patchR1 δ) ^ 2 * (FreeStart.patchSMin δ) ^ 2 / (2048 * Real.pi ^ 3))) * p0 ^ 2)) *
            t * TrialUpdates.torusInvLap L z := hsharp
    _ ≤ (1 + t ^ Freedman.kPar) * (p0⁻¹ ^ 2 * Traces.vecNormSq z) +
          stage0Csharp δ * t * TrialUpdates.torusInvLap L z := by
        rw [mul_assoc (1 + t ^ Freedman.kPar)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsharp_ge ht0.le) hLnn)

end Stage0Analytic

/-! ## Section 4: Deterministic Energy Mesh (`‖r̂₀ - r₀‖ ≤ t₀^{5000}`) & Parametric `Stage0StartData` -/
section EnergyMeshAndConstructor

variable (kf : Factor)

/-- The dyadic mesh of level `n` is fine enough. -/
private def MeshOK (u v t : ℝ) (n : ℕ) : Prop := v - u ≤ kf.val * t ^ (5001 : ℕ) * 2 ^ n

open Classical in
/-- First dyadic level which is fine enough. -/
private def meshLev (u v t : ℝ) : ℕ := if h : ∃ n, MeshOK kf u v t n then Nat.find h else 0

private def meshStep (u v t : ℝ) : ℝ := (v - u) / 2 ^ meshLev kf u v t

private def meshGridPt (u v t : ℝ) (j : ℕ) : ℝ := u + (j : ℝ) * meshStep kf u v t
private def meshSteps (u v t : ℝ) : ℕ := 2 ^ meshLev kf u v t

private lemma exists_meshOK (u v : ℝ) {t : ℝ} (ht : 0 < t) : ∃ n, MeshOK kf u v t n := by
  have h0 : 0 < kf.val * t ^ (5001 : ℕ) := mul_pos kf.pos (pow_pos ht _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((v - u) / (kf.val * t ^ (5001 : ℕ))) (one_lt_two : (1 : ℝ) < 2)
  exact ⟨n, by unfold MeshOK; rw [div_lt_iff₀ h0] at hn; linarith⟩

private lemma meshStep_le (u v : ℝ) {t : ℝ} (ht : 0 < t) : meshStep kf u v t ≤ t ^ (5001 : ℕ) := by
  classical
  have h := exists_meshOK kf u v ht
  have h1 : MeshOK kf u v t (meshLev kf u v t) := by unfold meshLev; rw [dite_eq_left h]; exact Nat.find_spec h
  unfold MeshOK at h1; unfold meshStep
  rw [div_le_iff₀ (by positivity)]
  exact h1.trans (mul_le_mul_of_nonneg_right (kf.mul_le (pow_pos ht _).le) (by positivity))

private lemma meshSteps_le {u v t : ℝ} (hlen : v - u ≤ 12) (ht : 0 < t) (ht1 : t ≤ 1) :
    (meshSteps kf u v t : ℝ) ≤ 26 / t ^ (5001 : ℕ) := by
  classical
  have hp : 0 < t ^ (5001 : ℕ) := pow_pos ht _
  have h := exists_meshOK kf u v ht
  rw [le_div_iff₀ hp]
  unfold meshSteps
  rcases Nat.eq_zero_or_pos (meshLev kf u v t) with h0 | h0
  · rw [h0, pow_zero, Nat.cast_one, one_mul]
    exact (pow_le_one₀ ht.le ht1).trans (by norm_num)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have h1 : ¬ MeshOK kf u v t k := by
      refine Nat.find_min h ?_
      have h2 : meshLev kf u v t = Nat.find h := by unfold meshLev; rw [dite_eq_left h]
      omega
    unfold MeshOK at h1
    rw [hk]; push_cast; rw [pow_succ]
    have h3 : 15 / 16 * (t ^ (5001 : ℕ) * 2 ^ k) ≤ kf.val * (t ^ (5001 : ℕ) * 2 ^ k) :=
      mul_le_mul_of_nonneg_right kf.lo (by positivity)
    rw [← mul_assoc kf.val] at h3
    linarith [not_le.mp h1]

/-- Deterministic Stage-0 energy mesh cut set `initCuts` on `(u, v)`: the first dyadic mesh of spacing
at most `κ t₀^{5001}`. -/
def stage0MeshCuts (u v t : ℝ) : Finset ℝ :=
  (Finset.range (meshSteps kf u v t + 1)).image (meshGridPt kf u v t)

private def meshCellSample (u v t : ℝ) (j : ℕ) : ℝ := meshGridPt kf u v t j + meshStep kf u v t / 2

/-- Deterministic piecewise-constant energy approximation `r̂₀` constant on every cell of `stage0MeshCuts`. -/
def stage0MeshApprox (u v t : ℝ) (r0 : ℝ → ℂ) (E : ℝ) : ℂ :=
  r0 (meshCellSample kf u v t (Replay.cutRank (stage0MeshCuts kf u v t) E - 1))

private lemma finset_eq_range_card_of_downward {S : Finset ℕ}
    (hdown : ∀ a b, b ∈ S → a < b → a ∈ S) : S = Finset.range S.card := by
  by_cases hne : S.Nonempty
  · let m := S.max' hne
    have hS : S = Finset.range (m + 1) := by
      ext a; simp only [Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun ha => Finset.le_max' S a ha, fun ham =>
        (eq_or_lt_of_le ham).elim (fun he => he ▸ Finset.max'_mem S hne)
          (fun hlt => hdown a m (Finset.max'_mem S hne) hlt)⟩
    rw [hS, Finset.card_range]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Exact polynomial cardinality bound on `stage0MeshCuts kf u v t` (`≤ t₀^{-5005}`). -/
theorem stage0MeshCuts_card_le {u v t : ℝ} (hu : -6 < u) (_huv : u < v) (hv : v < 6)
    (ht0 : 0 < t) (ht_half : t ≤ 1 / 3) :
    ((stage0MeshCuts kf u v t).card : ℝ) ≤ t ^ (-5005 : ℝ) := by
  have hΔ : 0 < t ^ (5001 : ℕ) := pow_pos ht0 5001
  have hcard : (stage0MeshCuts kf u v t).card ≤ meshSteps kf u v t + 1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have hcast : ((stage0MeshCuts kf u v t).card : ℝ) ≤ 27 / t ^ (5001 : ℕ) := by
    have h1 : ((stage0MeshCuts kf u v t).card : ℝ) ≤ (meshSteps kf u v t : ℝ) + 1 := by exact_mod_cast hcard
    have h2 := meshSteps_le kf (u := u) (v := v) (by linarith) ht0 (ht_half.trans (by norm_num))
    have h3 : (1 : ℝ) ≤ 1 / t ^ (5001 : ℕ) := by
      rw [le_div_iff₀ hΔ, one_mul]; exact pow_le_one₀ ht0.le (ht_half.trans (by norm_num))
    rw [show (27 : ℝ) / t ^ (5001 : ℕ) = 26 / t ^ (5001 : ℕ) + 1 / t ^ (5001 : ℕ) by ring]; linarith
  have hpow4 : (27 : ℝ) ≤ (t ^ (4 : ℕ))⁻¹ := by
    have ht4 : t ^ (4 : ℕ) ≤ (1 / 3 : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ ht0.le ht_half 4
    rw [le_inv_comm₀ (by norm_num) (pow_pos ht0 4)]; norm_num at ht4 ⊢; linarith
  have hrhs : t ^ (-5005 : ℝ) = (t ^ (4 : ℕ))⁻¹ / t ^ (5001 : ℕ) := by
    rw [show (-5005 : ℝ) = -((5005 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le,
      Real.rpow_natCast, div_eq_inv_mul, ← mul_inv, ← pow_add]
  rw [hrhs]
  exact hcast.trans (div_le_div_of_nonneg_right hpow4 hΔ.le)

/-- `stage0MeshApprox` is identically constant on every cell of `stage0MeshCuts`. -/
theorem stage0MeshApprox_const_on_cells (u v t : ℝ) (r0 : ℝ → ℂ) {E₁ E₂ : ℝ}
    (hsame : Replay.sameCell (stage0MeshCuts kf u v t) E₁ E₂) :
    stage0MeshApprox kf u v t r0 E₁ = stage0MeshApprox kf u v t r0 E₂ := by
  unfold stage0MeshApprox; rw [(Replay.sameCell_iff_cutRank_eq _ _ _).mp hsame]

/-- Uniform `t₀^{5000}` approximation error of `stage0MeshApprox` from `t₀⁻¹`-Lipschitz continuity. -/
theorem stage0MeshApprox_dist_le {u v t : ℝ} (ht0 : 0 < t) {r0 : ℝ → ℂ}
    (hlip : ∀ E₁ ∈ Set.Ioo u v, ∀ E₂ ∈ Set.Ioo u v, ‖r0 E₁ - r0 E₂‖ ≤ t⁻¹ * |E₁ - E₂|)
    {E : ℝ} (hE : E ∈ Set.Ioo u v) :
    ‖stage0MeshApprox kf u v t r0 E - r0 E‖ ≤ t ^ (5000 : ℕ) := by
  have hΔ : 0 < meshStep kf u v t := div_pos (by linarith [hE.1, hE.2]) (by positivity)
  have hmono : StrictMono (meshGridPt kf u v t) := fun a b hab => by
    unfold meshGridPt; have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab; nlinarith
  let N := meshSteps kf u v t
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun j => meshGridPt kf u v t j < E)
  have hflt : (stage0MeshCuts kf u v t).filter (· < E) = S.image (meshGridPt kf u v t) := by
    ext c; simp only [stage0MeshCuts, S, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hlt⟩; exact ⟨j, ⟨hj, hlt⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hlt⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, hlt⟩
  have hrank : Replay.cutRank (stage0MeshCuts kf u v t) E = S.card := by
    unfold Replay.cutRank; rw [hflt, Finset.card_image_of_injective _ hmono.injective]
  have hS_eq : S = Finset.range S.card := finset_eq_range_card_of_downward fun a b hb hab => by
    have hb' := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hab (Finset.mem_range.mp hb'.1)),
      lt_trans (hmono hab) hb'.2⟩
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simpa [meshGridPt] using hE.1⟩
  have hk_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  have hv_le_N : v ≤ meshGridPt kf u v t N := by
    unfold meshGridPt N meshSteps meshStep
    push_cast; rw [mul_div_cancel₀ _ (by positivity)]; linarith
  have hk_le_N : S.card ≤ N := by
    by_contra hgt; push Not at hgt
    have hNS : N ∈ S := by rw [hS_eq]; exact Finset.mem_range.mpr hgt
    have hlt := (Finset.mem_filter.mp hNS).2; linarith [hE.2]
  let j := S.card - 1
  have hjS : j ∈ S := by rw [hS_eq]; exact Finset.mem_range.mpr (by omega)
  have hlo : meshGridPt kf u v t j < E := (Finset.mem_filter.mp hjS).2
  have hhi : E ≤ meshGridPt kf u v t (j + 1) := by
    by_contra hgt; push Not at hgt
    have hmem : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
    rw [hS_eq, Finset.mem_range] at hmem; omega
  let Es := meshCellSample kf u v t j
  have hgj_ge_u : u ≤ meshGridPt kf u v t j := by
    unfold meshGridPt; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hΔ.le]
  have hgj_lt_v : meshGridPt kf u v t j < v := lt_trans hlo hE.2
  have hstep : meshGridPt kf u v t (j + 1) = meshGridPt kf u v t j + meshStep kf u v t := by
    unfold meshGridPt; push_cast; ring
  have hEs_lo : meshGridPt kf u v t j < Es := by change _ < _ + _; linarith
  have hEs_hi : Es < meshGridPt kf u v t (j + 1) := by rw [hstep]; change _ + _ < _; linarith
  have hj_v : meshGridPt kf u v t (j + 1) ≤ v := by
    refine (hmono.monotone (by omega : j + 1 ≤ N)).trans (le_of_eq ?_)
    unfold meshGridPt N meshSteps meshStep
    push_cast; rw [mul_div_cancel₀ _ (by positivity)]; ring
  have hEs_mem : Es ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hdist : |Es - E| ≤ t ^ (5001 : ℕ) := by
    have h5 := meshStep_le kf u v ht0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold stage0MeshApprox; rw [hrank]
  calc ‖r0 Es - r0 E‖ ≤ t⁻¹ * |Es - E| := hlip Es hEs_mem E hE
    _ ≤ t⁻¹ * t ^ (5001 : ℕ) := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr ht0.le)
    _ = t ^ (5000 : ℕ) := by rw [show (5001 : ℕ) = 5000 + 1 by rfl, pow_succ']; field_simp [ht0.ne']

private lemma horizon_L_ge_t0_neg20 {P : StageState.ScaleParams} (H : StageState.HorizonConfig P) :
    (H.clock 0) ^ (-20 : ℝ) ≤ (H.L : ℝ) := by
  have htm_le : H.clock H.m ≤ H.clock 0 := by
    unfold StageState.HorizonConfig.clock Replay.clockM; rw [pow_zero, mul_one]
    exact mul_le_of_le_one_right (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
      (pow_le_one₀ P.hq0.le P.hq_lt1.le)
  exact (Real.rpow_le_rpow_of_nonpos (H.clock_pos H.m) htm_le (by norm_num)).trans H.hL_ge_tm20

private def stage0R0 (P : StageState.ScaleParams) (H : StageState.HorizonConfig P)
    (ht0_le : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v)) (E : ℝ) : ℂ :=
  if hE : E ∈ Set.Ioo P.u P.v then
    Classical.choose (stage0_fixedPoint_exists_unique (L := H.L) (bandDelta_pos P.hu_gt P.hv_lt)
      (H.clock_pos 0) ht0_le (horizon_L_ge_t0_neg20 H) (abs_le_six_sub_two_bandDelta hE)).exists
  else 0

private lemma stage0R0_spec (P : StageState.ScaleParams) (H : StageState.HorizonConfig P)
    (ht0_le : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v)) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) :
    stage0R0 P H ht0_le E ∈ FreeStart.startRect stage0MR (stage0mR (bandDelta P.u P.v)) ∧
      FreeStart.startMapL H.L 1 E 0 0 (H.clock 0) (stage0R0 P H ht0_le E) = stage0R0 P H ht0_le E := by
  unfold stage0R0; rw [dite_eq_left hE]
  exact Classical.choose_spec (stage0_fixedPoint_exists_unique (L := H.L) (bandDelta_pos P.hu_gt P.hv_lt)
    (H.clock_pos 0) ht0_le (horizon_L_ge_t0_neg20 H) (abs_le_six_sub_two_bandDelta hE)).exists

/-- **Parametric Unconditional `Stage0StartData` Constructor**:
Given ANY `P : ScaleParams` and `H : HorizonConfig P` accommodating the Stage-0 free-torus
constants with `H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v)`, builds a concrete
`StageState.Stage0StartData P H` with `initCuts = stage0MeshCuts H.κ P.u P.v (H.clock 0)`. -/
def mkStage0StartData (P : StageState.ScaleParams) (H : StageState.HorizonConfig P)
    (ht0_le : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v))
    (hcr : P.c_r ≤ stage0mR (bandDelta P.u P.v))
    (hCr : 2 * stage0MR ≤ P.C_r)
    (hcA : P.c_A ≤ 999 / 1000)
    (hCA : 1001 / 1000 ≤ P.C_A)
    (hcκ : P.c_κ ≤ stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2))
    (hCκ : (stage0mR (bandDelta P.u P.v))⁻¹ ≤ P.C_κ)
    (hρ : 9 / 10 ≤ P.ρ_shift)
    (hCsp : stage0Csp ≤ P.C_sp)
    (hcbroad : P.c_broad ≤ stage0CbroadLo (bandDelta P.u P.v))
    (hCbroad : stage0CbroadHi (bandDelta P.u P.v) ≤ P.C_broad)
    (hCsharp : stage0Csharp (bandDelta P.u P.v) ≤ P.C_sharp) :
    StageState.Stage0StartData P H where
  r0 := stage0R0 P H ht0_le
  r0Hat := stage0MeshApprox H.κ P.u P.v (H.clock 0) (stage0R0 P H ht0_le)
  initCuts := stage0MeshCuts H.κ P.u P.v (H.clock 0)
  r0Hat_const_on_cells := fun _ _ _ _ hsame =>
    stage0MeshApprox_const_on_cells H.κ P.u P.v (H.clock 0) (stage0R0 P H ht0_le) hsame
  stored_prec := fun E hE =>
    stage0MeshApprox_dist_le H.κ (H.clock_pos 0) (fun E₁ hE₁ E₂ hE₂ =>
      stage0_fixedPoint_lipschitz_energy (bandDelta_pos P.hu_gt P.hv_lt) (H.clock_pos 0) ht0_le
        (horizon_L_ge_t0_neg20 H) (stage0R0_spec P H ht0_le hE₁).1 (stage0R0_spec P H ht0_le hE₂).1
        (stage0R0_spec P H ht0_le hE₁).2 (stage0R0_spec P H ht0_le hE₂).2) hE
  r0_bounds := fun E hE => by
    have h := (stage0_r_A_kappa_bounds (bandDelta_pos P.hu_gt P.hv_lt) (H.clock_pos 0) ht0_le
      (stage0R0_spec P H ht0_le hE).1).1
    exact ⟨hcr.trans h.1, h.2.1.trans hCr, h.2.2.trans hCr⟩
  A0_bounds := fun E hE => by
    have h := (stage0_r_A_kappa_bounds (bandDelta_pos P.hu_gt P.hv_lt) (H.clock_pos 0) ht0_le
      (stage0R0_spec P H ht0_le hE).1).2.1
    exact ⟨hcA.trans h.2.1, h.2.2.1.trans hCA, h.1.trans (by norm_num)⟩
  kappa0_bounds := fun E hE => by
    have h := (stage0_r_A_kappa_bounds (bandDelta_pos P.hu_gt P.hv_lt) (H.clock_pos 0) ht0_le
      (stage0R0_spec P H ht0_le hE).1).2.2
    exact ⟨hcκ.trans h.1, h.2.1.trans hCκ, h.2.2.trans hCκ⟩
  ell0 := P.c_ell
  hell0_bounds := ⟨le_rfl, P.hcell_le⟩
  res_inv := fun E hE => by
    have hr := stage0R0_spec P H ht0_le hE
    have hrim : 0 < (stage0R0 P H ht0_le E).im :=
      lt_of_lt_of_le (stage0mR_pos (bandDelta_pos P.hu_gt P.hv_lt)) hr.1.2.1
    have hinv := stage0Op_inv_eq_torusFreeGreenMat H.L (E := E) (H.clock_pos 0) hrim
    exact ⟨hinv.2.2.2.1, hinv.2.2.2.2, stage0U_eq_zero_of_fix H.L (H.clock_pos 0) hrim hr.2⟩
  shifted_cap := fun E hE => by
    have hr := stage0R0_spec P H ht0_le hE
    have hsh := stage0_shifted_cap (bandDelta_pos P.hu_gt P.hv_lt) (H.clock_pos 0) ht0_le
      (horizon_L_ge_t0_neg20 H) hr.1 hr.2
    exact ⟨le_trans (by norm_num) hρ, fun v =>
      (hsh.2 v).trans (mul_le_mul_of_nonneg_right hρ (Traces.vecNorm_nonneg v))⟩
  fourth_cap := fun E hE i =>
    stage0_fourth_cap (bandDelta_pos P.hu_gt P.hv_lt) (H.clock_pos 0) ht0_le
      (horizon_L_ge_t0_neg20 H) (stage0R0_spec P H ht0_le hE).1 (stage0R0_spec P H ht0_le hE).2 i
  spatial_decay := fun E hE i j _ => by
    have hr := stage0R0_spec P H ht0_le hE
    have hδ := bandDelta_pos P.hu_gt P.hv_lt
    have hrim : 0 < (stage0R0 P H ht0_le E).im := lt_of_lt_of_le (stage0mR_pos hδ) hr.1.2.1
    have hinv := (stage0Op_inv_eq_torusFreeGreenMat H.L (E := E) (H.clock_pos 0) hrim).2.2.1
    have hA2 : ‖Replay.A_coupled 0 (H.clock 0) (stage0R0 P H ht0_le E)‖ ≤ 2 :=
      (stage0_r_A_kappa_bounds hδ (H.clock_pos 0) ht0_le hr.1).2.1.2.2.1.trans (by norm_num)
    have hdec := (stage0_torusFreeGreen3D_spatial_decay (E := E) hδ (H.clock_pos 0) ht0_le
      (horizon_L_ge_t0_neg20 H) hr.1 (i - j)).2
    rw [torusLinfDist_free_eq_reset] at hdec; rw [hinv]
    change ‖Replay.A_coupled 0 (H.clock 0) (stage0R0 P H ht0_le E)‖ *
      ‖FreeStart.torusFreeGreen3D H.L (FreeStart.startZ E 0 (H.clock 0) (stage0R0 P H ht0_le E)) (i - j)‖ ≤ _
    calc _ ≤ 2 * (stage0Cdec * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)) :=
          mul_le_mul hA2 hdec (norm_nonneg _) (by norm_num)
      _ = stage0Csp * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by unfold stage0Csp; ring
      _ ≤ P.C_sp * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) :=
          mul_le_mul_of_nonneg_right hCsp (Real.rpow_nonneg (by positivity) _)
  form_broad := fun E hE z hneut => by
    have hr := stage0R0_spec P H ht0_le hE
    have hbr := stage0_form_broad (bandDelta_pos P.hu_gt P.hv_lt) (H.clock_pos 0) ht0_le
      (horizon_L_ge_t0_neg20 H) (abs_le_six_sub_two_bandDelta hE) hr.1 hr.2 hneut
    have hnn : 0 ≤ Traces.vecNormSq z + (H.clock 0) ^ 2 * TrialUpdates.torusInvLap H.L z :=
      add_nonneg (Traces.vecNormSq_nonneg z) (mul_nonneg (sq_nonneg _) (torusInvLap_nonneg H.L z))
    exact ⟨(mul_le_mul_of_nonneg_right hcbroad hnn).trans hbr.1,
      hbr.2.trans (mul_le_mul_of_nonneg_right hCbroad hnn)⟩
  form_sharp := fun E hE z hneut => by
    have hr := stage0R0_spec P H ht0_le hE
    have hsh := stage0_form_sharp (bandDelta_pos P.hu_gt P.hv_lt) (H.clock_pos 0) ht0_le
      (horizon_L_ge_t0_neg20 H) (abs_le_six_sub_two_bandDelta hE) hr.1 hr.2 hneut
    exact hsh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCsharp (H.clock_pos 0).le) (torusInvLap_nonneg H.L z)))

/-- Polynomial cut-count bound for `mkStage0StartData`. -/
theorem mkStage0StartData_initCuts_card_le (P : StageState.ScaleParams) (H : StageState.HorizonConfig P)
    (ht0_le : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v))
    (hcr : P.c_r ≤ stage0mR (bandDelta P.u P.v)) (hCr : 2 * stage0MR ≤ P.C_r)
    (hcA : P.c_A ≤ 999 / 1000) (hCA : 1001 / 1000 ≤ P.C_A)
    (hcκ : P.c_κ ≤ stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2))
    (hCκ : (stage0mR (bandDelta P.u P.v))⁻¹ ≤ P.C_κ) (hρ : 9 / 10 ≤ P.ρ_shift)
    (hCsp : stage0Csp ≤ P.C_sp) (hcbroad : P.c_broad ≤ stage0CbroadLo (bandDelta P.u P.v))
    (hCbroad : stage0CbroadHi (bandDelta P.u P.v) ≤ P.C_broad)
    (hCsharp : stage0Csharp (bandDelta P.u P.v) ≤ P.C_sharp) :
    (((mkStage0StartData P H ht0_le hcr hCr hcA hCA hcκ hCκ hρ hCsp hcbroad hCbroad hCsharp).initCuts.card : ℝ)) ≤
      (H.clock 0) ^ (-5005 : ℝ) :=
  stage0MeshCuts_card_le H.κ P.hu_gt P.huv P.hv_lt (H.clock_pos 0) (by
    have h1 := (stage0TimeThresh_bounds ht0_le).2.2.2.2.2.2.2.1
    have h2 := pow_le_one₀ (n := 3) (stage0mR_pos (bandDelta_pos P.hu_gt P.hv_lt)).le (stage0mR_le_one (bandDelta P.u P.v))
    linarith)

end EnergyMeshAndConstructor

/-! ## Section 5: Unconditional Construction on ANY `[a, b] ⊂ (-6, 6)` & Stage-0 Legality -/
section UnconditionalStartOnIcc

/-- Enlarged open lower endpoint `u = a - min(a + 6, 6 - b) / 2 ∈ (-6, a)`. -/
def bandU (a b : ℝ) : ℝ := a - min (a + 6) (6 - b) / 2

/-- Enlarged open upper endpoint `v = b + min(a + 6, 6 - b) / 2 ∈ (b, 6)`. -/
def bandV (a b : ℝ) : ℝ := b + min (a + 6) (6 - b) / 2

lemma bandUV_spec {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    -6 < bandU a b ∧ bandU a b < a ∧ b < bandV a b ∧ bandV a b < 6 ∧
      bandU a b < bandV a b ∧ min (a + 6) (6 - b) / 2 ≤ bandU a b + 6 := by
  unfold bandU bandV
  have hm : 0 < min (a + 6) (6 - b) := lt_min (by linarith) (by linarith)
  have hm1 := min_le_left (a + 6) (6 - b); have hm2 := min_le_right (a + 6) (6 - b)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit strictly positive disorder threshold `σ₀(a, b) > 0` for `[a, b] ⊂ (-6, 6)`. -/
def stage0SigmaThresh (a b : ℝ) : ℝ :=
  min (min (a + 6) (6 - b) / 2)
    (Real.sqrt (stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) / 2)

theorem stage0SigmaThresh_pos {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    0 < stage0SigmaThresh a b := by
  have huv := bandUV_spec ha hab hb; unfold stage0SigmaThresh
  refine lt_min (by have := lt_min (by linarith : (0 : ℝ) < a + 6) (by linarith : (0 : ℝ) < 6 - b); linarith) ?_
  have := stage0TimeThresh_pos (bandDelta_pos huv.1 huv.2.2.2.1); positivity

/-- Explicit `StageState.ScaleParams` bundle for any `[a, b] ⊂ (-6, 6)`, `q ∈ (3/4, 1)`, `Nc ≥ 1`,
and `0 < σ < stage0SigmaThresh a b`. -/
def mkStage0ScaleParams {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b) : StageState.ScaleParams where
  u := bandU a b
  v := bandV a b
  hu_gt := (bandUV_spec ha hab hb).1
  huv := (bandUV_spec ha hab hb).2.2.2.2.1
  hv_lt := (bandUV_spec ha hab hb).2.2.2.1
  σ := σ
  hσ0 := hσ0
  hσ6 := by
    have h1 : σ < min (a + 6) (6 - b) / 2 := lt_of_lt_of_le hσ_lt (min_le_left _ _)
    linarith [min_le_left (a + 6) (6 - b), min_le_right (a + 6) (6 - b)]
  hu_spec := by
    have h1 : σ < min (a + 6) (6 - b) / 2 := lt_of_lt_of_le hσ_lt (min_le_left _ _)
    linarith [(bandUV_spec ha hab hb).2.2.2.2.2]
  hv_spec := by linarith [(bandUV_spec ha hab hb).2.2.2.1]
  q := q
  hq_lo := hq_lo
  hq_lt1 := hq_lt1
  Nc := Nc
  hNc_pos := hNc
  d_col := min (1 / (10 : ℝ) ^ 27) (Freedman.etaPar / (100 * (Nc : ℝ))) / 2
  hd_col_pos := by
    have hNcR : (0 : ℝ) < (Nc : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (lt_min (by positivity) (div_pos Freedman.etaPar_pos (mul_pos (by norm_num) hNcR))) (by norm_num)
  hd_col_ub := by
    have hNcR : (0 : ℝ) < (Nc : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm : 0 < min (1 / (10 : ℝ) ^ 27) (Freedman.etaPar / (100 * (Nc : ℝ))) :=
      lt_min (by positivity) (div_pos Freedman.etaPar_pos (mul_pos (by norm_num) hNcR))
    linarith
  c_r := stage0mR (bandDelta (bandU a b) (bandV a b))
  C_r := 2 * stage0MR
  hcr_pos := stage0mR_pos (bandDelta_pos (bandUV_spec ha hab hb).1 (bandUV_spec ha hab hb).2.2.2.1)
  hcr_le := by unfold stage0MR; linarith [stage0mR_le_one (bandDelta (bandU a b) (bandV a b))]
  c_κ := stage0mR (bandDelta (bandU a b) (bandV a b)) / (4 * stage0MR ^ 2)
  C_κ := (stage0mR (bandDelta (bandU a b) (bandV a b)))⁻¹
  hcκ_pos := by
    have := stage0mR_pos (bandDelta_pos (bandUV_spec ha hab hb).1 (bandUV_spec ha hab hb).2.2.2.1)
    unfold stage0MR; positivity
  hcκ_le := by
    have hm0 := stage0mR_pos (bandDelta_pos (bandUV_spec ha hab hb).1 (bandUV_spec ha hab hb).2.2.2.1)
    have hm1 := stage0mR_le_one (bandDelta (bandU a b) (bandV a b))
    rw [div_le_iff₀ (by unfold stage0MR; positivity), ← div_eq_inv_mul, le_div_iff₀ hm0]
    unfold stage0MR; nlinarith
  c_A := 999 / 1000
  C_A := 1001 / 1000
  hcA_pos := by norm_num
  hcA_le := by norm_num
  c_ell := 1 / 2
  C_ell := 2
  hcell_pos := by norm_num
  hcell_le := by norm_num
  M_aux := 12
  hMaux_pos := by norm_num
  ρ_shift := 9 / 10
  hρ_lo := by norm_num
  hρ_lt1 := by norm_num
  C_sp := stage0Csp
  hCsp_ge1 := by unfold stage0Csp stage0Cdec; norm_num
  c_broad := stage0CbroadLo (bandDelta (bandU a b) (bandV a b))
  C_broad := stage0CbroadHi (bandDelta (bandU a b) (bandV a b))
  hcbroad_pos := stage0CbroadLo_pos (bandDelta_pos (bandUV_spec ha hab hb).1 (bandUV_spec ha hab hb).2.2.2.1)
  hcbroad_le := stage0Cbroad_le (bandDelta_pos (bandUV_spec ha hab hb).1 (bandUV_spec ha hab hb).2.2.2.1)
  C_sharp := stage0Csharp (bandDelta (bandU a b) (bandV a b))
  hCsharp_pos := stage0Csharp_pos (bandDelta_pos (bandUV_spec ha hab hb).1 (bandUV_spec ha hab hb).2.2.2.1)
  C_met := 1
  hCmet_pos := by norm_num

private def stage0JClear (P : StageState.ScaleParams) (m : ℕ) : ℕ :=
  Nat.floor ((Replay.logClock (Replay.clockM P.σ P.q m m) / 2 -
    Replay.logClock (Replay.clockM P.σ P.q m 0)) / |Real.log P.q|)

private lemma stage0JClear_spec (P : StageState.ScaleParams) (hσ_sq : 4 * P.σ ^ 2 ≤ 1)
    {m : ℕ} (hm_pos : 0 < m) (hqm : P.q ^ m ≤ min (3 / 4) (P.σ ^ 2)) :
    stage0JClear P m ≤ m ∧
    Replay.logClock (Replay.clockM P.σ P.q m (stage0JClear P m)) ≤
      Replay.logClock (Replay.clockM P.σ P.q m m) / 2 ∧
    Replay.logClock (Replay.clockM P.σ P.q m m) / 2 - |Real.log P.q| ≤
      Replay.logClock (Replay.clockM P.σ P.q m (stage0JClear P m)) := by
  have hqm34 : P.q ^ m ≤ 3 / 4 := hqm.trans (min_le_left _ _)
  have hqm_σ2 : P.q ^ m ≤ P.σ ^ 2 := hqm.trans (min_le_right _ _)
  have h1qm_pos : 0 < 1 - P.q ^ m := by linarith
  let t0 := Replay.clockM P.σ P.q m 0
  have ht0_pos : 0 < t0 := Replay.clockM_pos P.hσ0 P.hq0 P.hq_lt1 hm_pos 0
  have htm_pos : 0 < Replay.clockM P.σ P.q m m := Replay.clockM_pos P.hσ0 P.hq0 P.hq_lt1 hm_pos m
  have ht0_le1 : t0 ≤ 1 := by
    dsimp only [t0]; unfold Replay.clockM Replay.lambdaSq; rw [pow_zero, mul_one, div_le_one h1qm_pos]; linarith
  have habs_logq : |Real.log P.q| = -Real.log P.q := abs_of_neg (Real.log_neg P.hq0 P.hq_lt1)
  have habs_pos : 0 < |Real.log P.q| := by linarith [Real.log_neg P.hq0 P.hq_lt1]
  have hz_eq : ∀ j : ℕ, Replay.logClock (Replay.clockM P.σ P.q m j) =
      Replay.logClock t0 + (j : ℝ) * |Real.log P.q| := fun j => by
    unfold Replay.logClock
    have hrew : 1 / Replay.clockM P.σ P.q m j = (1 / t0) * (P.q ^ j)⁻¹ := by
      dsimp only [t0]; unfold Replay.clockM; rw [pow_zero, mul_one]; field_simp [ht0_pos.ne', (pow_pos P.hq0 j).ne']
    rw [hrew, Real.log_mul (one_div_pos.mpr ht0_pos).ne' (inv_pos.mpr (pow_pos P.hq0 j)).ne',
      Real.log_inv, Real.log_pow, habs_logq]; ring
  have hz0_nn : 0 ≤ Replay.logClock t0 := Real.log_nonneg ((one_le_div ht0_pos).mpr ht0_le1)
  have hqm_le_t0 : P.q ^ m ≤ t0 := by
    dsimp only [t0]; unfold Replay.clockM Replay.lambdaSq; rw [pow_zero, mul_one, le_div_iff₀ h1qm_pos]
    nlinarith [pow_nonneg P.hq0.le m]
  have hz0_le_half : Replay.logClock t0 ≤ Replay.logClock (Replay.clockM P.σ P.q m m) / 2 := by
    have htm_le_sq : Replay.clockM P.σ P.q m m ≤ t0 ^ 2 := by
      rw [show Replay.clockM P.σ P.q m m = t0 * P.q ^ m by dsimp only [t0]; unfold Replay.clockM; rw [pow_zero, mul_one], sq]
      exact mul_le_mul_of_nonneg_left hqm_le_t0 ht0_pos.le
    have hlog := Real.log_le_log (one_div_pos.mpr (sq_pos_of_pos ht0_pos))
      ((one_div_le_one_div (sq_pos_of_pos ht0_pos) htm_pos).mpr htm_le_sq)
    have hsq_log : Real.log (1 / t0 ^ 2) = 2 * Real.log (1 / t0) := by
      rw [show (1 : ℝ) / t0 ^ 2 = (1 / t0) ^ 2 by ring, Real.log_pow]; push_cast; ring
    unfold Replay.logClock; linarith
  let α : ℝ := (Replay.logClock (Replay.clockM P.σ P.q m m) / 2 - Replay.logClock t0) / |Real.log P.q|
  have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.mpr hz0_le_half) habs_pos.le
  have hJ_le_α : (stage0JClear P m : ℝ) ≤ α := Nat.floor_le hα_nn
  have hα_lt_J1 : α < (stage0JClear P m : ℝ) + 1 := Nat.lt_floor_add_one α
  refine ⟨?_, ?_, ?_⟩
  · have hα_le_m : α ≤ (m : ℝ) := by dsimp only [α]; rw [hz_eq m, div_le_iff₀ habs_pos]; nlinarith
    exact_mod_cast hJ_le_α.trans hα_le_m
  · rw [hz_eq (stage0JClear P m)]
    have hmul := mul_le_mul_of_nonneg_right hJ_le_α habs_pos.le
    dsimp only [α] at hmul; rw [div_mul_cancel₀ _ habs_pos.ne'] at hmul; linarith
  · rw [hz_eq (stage0JClear P m)]
    have hmul := mul_le_mul_of_nonneg_right hα_lt_J1.le habs_pos.le
    dsimp only [α] at hmul; rw [div_mul_cancel₀ _ habs_pos.ne'] at hmul; linarith

/-- Explicit `HorizonConfig P` construction for any `m > 0` with `P.q ^ m ≤ min (3/4) (P.σ ^ 2)`
and any `L` with `t_m^{-20} ≤ L` (assuming `4 * P.σ ^ 2 ≤ 1`). -/
def mkStage0HorizonConfig (P : StageState.ScaleParams) (hσ_sq : 4 * P.σ ^ 2 ≤ 1)
    (m : ℕ) (hm_pos : 0 < m) (hqm : P.q ^ m ≤ min (3 / 4) (P.σ ^ 2))
    (L : ℕ) (hL_ge : (Replay.clockM P.σ P.q m m) ^ (-20 : ℝ) ≤ (L : ℝ)) (kf : Factor) :
    StageState.HorizonConfig P where
  m := m
  hm_pos := hm_pos
  L := L
  hL_ne := ⟨by
    have htm_pos := Replay.clockM_pos P.hσ0 P.hq0 P.hq_lt1 hm_pos m
    have hqm34 : P.q ^ m ≤ 3 / 4 := hqm.trans (min_le_left _ _)
    have ht0_le1 : Replay.lambdaSq P.σ P.q m ≤ 1 := by
      unfold Replay.lambdaSq; rw [div_le_one (by linarith)]; linarith
    have htm_le : Replay.clockM P.σ P.q m m ≤ 3 / 4 := by
      unfold Replay.clockM
      nlinarith [Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 hm_pos, pow_nonneg P.hq0.le m]
    have h1 := Real.rpow_le_rpow_of_nonpos htm_pos htm_le (by norm_num : (-20 : ℝ) ≤ 0)
    have h2 : (8 : ℝ) ≤ (3 / 4 : ℝ) ^ (-20 : ℝ) := by
      rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
    have h8 : 8 ≤ L := by exact_mod_cast h2.trans (h1.trans hL_ge)
    omega⟩
  hL_ge8 := by
    have htm_pos := Replay.clockM_pos P.hσ0 P.hq0 P.hq_lt1 hm_pos m
    have hqm34 : P.q ^ m ≤ 3 / 4 := hqm.trans (min_le_left _ _)
    have ht0_le1 : Replay.lambdaSq P.σ P.q m ≤ 1 := by
      unfold Replay.lambdaSq; rw [div_le_one (by linarith)]; linarith
    have htm_le : Replay.clockM P.σ P.q m m ≤ 3 / 4 := by
      unfold Replay.clockM
      nlinarith [Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 hm_pos, pow_nonneg P.hq0.le m]
    have h1 := Real.rpow_le_rpow_of_nonpos htm_pos htm_le (by norm_num : (-20 : ℝ) ≤ 0)
    have h2 : (8 : ℝ) ≤ (3 / 4 : ℝ) ^ (-20 : ℝ) := by
      rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
    exact_mod_cast h2.trans (h1.trans hL_ge)
  hqm_le := hqm.trans (min_le_left _ _)
  ht0_le1 := by
    have hqm34 : P.q ^ m ≤ 3 / 4 := hqm.trans (min_le_left _ _)
    unfold Replay.clockM Replay.lambdaSq; rw [pow_zero, mul_one, div_le_one (by linarith)]; linarith
  hL_ge_tm20 := hL_ge
  J_clear := stage0JClear P m
  hJ_le := (stage0JClear_spec P hσ_sq hm_pos hqm).1
  hJ_z_le := (stage0JClear_spec P hσ_sq hm_pos hqm).2.1
  hJ_z_ge := (stage0JClear_spec P hσ_sq hm_pos hqm).2.2
  κ := kf

/-- Existence of a finite horizon threshold `m₀` above which `0 < m` and `q^m ≤ min (3/4) (σ^2)`. -/
theorem exists_horizon_threshold {q σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hσ0 : 0 < σ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m ∧ q ^ m ≤ min (3 / 4) (σ ^ 2) := by
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (min (3 / 4) (σ ^ 2)) (lt_min (by norm_num) (sq_pos_of_pos hσ0))
  refine ⟨max N 1, fun m hm => ⟨by omega, ?_⟩⟩
  have h1 := hN m (le_trans (le_max_left _ _) hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq0.le m)] at h1; exact h1.le

/-- **Master Unconditional Stage-0 Initialization & Legality Theorem (`M0`)**. -/
theorem stage0_unconditional_legal_on_Icc {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b) :
    let P := mkStage0ScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
    (-6 < P.u ∧ P.u < a ∧ b < P.v ∧ P.v < 6) ∧
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m →
      ∀ (L : ℕ), (Replay.clockM σ q m m) ^ (-20 : ℝ) ≤ (L : ℝ) →
        ∃ (H : StageState.HorizonConfig P) (S0 : StageState.Stage0StartData P H),
          H.m = m ∧ H.L = L ∧
          ((S0.initCuts.card : ℝ) ≤ (H.clock 0) ^ (-5005 : ℝ)) ∧
          ∀ (η : Torus3D H.L → Bool) (E : ℝ), E ∈ Set.Ioo P.u P.v →
            StageState.LegalStageBoundary P H η (StageState.initStageState P H S0 E) := by
  intro P
  have huv := bandUV_spec ha hab hb
  have hδ : 0 < bandDelta P.u P.v := bandDelta_pos P.hu_gt P.hv_lt
  have h4σ2 : 4 * σ ^ 2 ≤ stage0TimeThresh (bandDelta P.u P.v) := by
    have hσ_r : σ < Real.sqrt (stage0TimeThresh (bandDelta P.u P.v)) / 2 :=
      lt_of_lt_of_le hσ_lt (min_le_right _ _)
    have h2σ : 2 * σ < Real.sqrt (stage0TimeThresh (bandDelta P.u P.v)) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) h2σ.le 2
    rw [Real.sq_sqrt (stage0TimeThresh_pos hδ).le] at hsq; linarith
  have h4σ2_le1 : 4 * P.σ ^ 2 ≤ 1 := h4σ2.trans ((stage0TimeThresh_bounds le_rfl).1.trans (by norm_num))
  refine ⟨⟨huv.1, huv.2.1, huv.2.2.1, huv.2.2.2.1⟩, ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_horizon_threshold P.hq0 P.hq_lt1 P.hσ0
  refine ⟨m₀, fun m hm L hL => ?_⟩
  obtain ⟨hm_pos, hqm⟩ := hm₀ m hm
  let H : StageState.HorizonConfig P := mkStage0HorizonConfig P h4σ2_le1 m hm_pos hqm L hL Factor.one
  have ht0_le : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v) := by
    have hqm34 : q ^ m ≤ 3 / 4 := hqm.trans (min_le_left _ _)
    have h1 : H.clock 0 ≤ 4 * σ ^ 2 := by
      change Replay.lambdaSq σ q m * q ^ 0 ≤ 4 * σ ^ 2
      unfold Replay.lambdaSq; rw [pow_zero, mul_one, div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg σ]
    exact h1.trans h4σ2
  let S0 : StageState.Stage0StartData P H :=
    mkStage0StartData P H ht0_le le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl le_rfl
  refine ⟨H, S0, rfl, rfl, ?_, fun η E hE => StageState.initStageState_legal P H S0 η hE⟩
  exact mkStage0StartData_initCuts_card_le P H ht0_le le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl

/-- Default existential form of Stage-0 unconditional initialization on any `[a, b] ⊂ (-6, 6)`
with concrete `q = 7/8`, `Nc = 1`, and even torus side `L = 2 * k ≥ ⌈t_m^{-20}⌉`. -/
theorem stage0_unconditional_even_torus_on_Icc {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ (u v σ₀ : ℝ), -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧ 0 < σ₀ ∧
      ∀ (σ : ℝ), 0 < σ → σ < σ₀ →
        ∃ (P : StageState.ScaleParams) (m₀ : ℕ), P.u = u ∧ P.v = v ∧ P.σ = σ ∧
          ∀ (m : ℕ), m₀ ≤ m →
            ∀ (k : ℕ), Nat.ceil ((Replay.clockM σ P.q m m) ^ (-20 : ℝ)) ≤ 2 * k →
              ∃ (H : StageState.HorizonConfig P) (S0 : StageState.Stage0StartData P H),
                H.m = m ∧ H.L = 2 * k ∧
                ((S0.initCuts.card : ℝ) ≤ (H.clock 0) ^ (-5005 : ℝ)) ∧
                ∀ (η : Torus3D H.L → Bool) (E : ℝ), E ∈ Set.Ioo u v →
                  StageState.LegalStageBoundary P H η (StageState.initStageState P H S0 E) := by
  have huv := bandUV_spec ha hab hb
  refine ⟨bandU a b, bandV a b, stage0SigmaThresh a b,
    huv.1, huv.2.1, huv.2.2.1, huv.2.2.2.1, stage0SigmaThresh_pos ha hab hb, fun σ hσ0 hσ_lt => ?_⟩
  let P := mkStage0ScaleParams ha hab hb (7 / 8) (by norm_num) (by norm_num) 1 le_rfl σ hσ0 hσ_lt
  obtain ⟨_, m₀, hm₀⟩ := stage0_unconditional_legal_on_Icc ha hab hb (7 / 8)
    (by norm_num) (by norm_num) 1 le_rfl σ hσ0 hσ_lt
  refine ⟨P, m₀, rfl, rfl, rfl, fun m hm k hk => ?_⟩
  exact hm₀ m hm (2 * k) ((Nat.le_ceil _).trans (by exact_mod_cast hk))

end UnconditionalStartOnIcc

end

end Anderson3D.Stage0Discharge
