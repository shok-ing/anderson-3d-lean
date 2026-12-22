import Anderson3D.BdryRunRows

/-! The stage errors of the run: `StepErrs` from the fields `ker`, `pstep`, `affine` of `VarStep.FullRows`, with one constant along a
sequence of horizons. -/

namespace Anderson3D.BdryRun

open scoped BigOperators ENNReal Matrix
open Set Filter Topology MeasureTheory ProbabilityTheory
open Anderson3D Anderson3D.StageState Anderson3D.TraceBridge Anderson3D.VarStep Anderson3D.AugSweep Anderson3D.Operator
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.Dens.OmitTail Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Sched Anderson3D.GapC Anderson3D.GapCGlue Anderson3D.GapA.Exec Anderson3D.Buf0 Anderson3D.Bdry Anderson3D.Diffu
open Anderson3D.GapAL Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

lemma StepErrs.mono {c : Consts4 ha hab hb} {V : ViolRows c} {C C' : ℝ} (h : StepErrs V C) (hC : C ≤ C') : StepErrs V C' := by
  have h1 := h.one
  have hi : C'⁻¹ ≤ C⁻¹ := inv_anti₀ (by linarith) hC
  have key : ∀ (z : Hz c.k) (n : ℕ), stepErr C (z.H.clock n) n ≤ stepErr C' (z.H.clock n) n := fun z n =>
    stepErr_mono h1 hC (z.H.clock_pos n) (z.H.clock_le_one n) n
  refine ⟨h1.trans hC, ?_, ?_, ?_⟩
  · intro z _ _ G₀ G n hn hl hcl E hE hx ω
    exact Traces.opNormLe_mono (h.K_small z G₀ G n hn hl (hcl.trans hi) E hE hx ω) (key z n)
  · intro z _ _ G₀ G n hn hl hcl E hE hx ω x hxD
    exact (h.p_step z G₀ G n hn hl (hcl.trans hi) E hE hx ω x hxD).trans (mul_le_mul_of_nonneg_right (key z n) (abs_nonneg _))
  · intro z _ _ G₀ G n hn hl hcl E hE hx ω r r' f hf Z
    obtain ⟨k1, k2⟩ := h.affine z G₀ G n hn hl (hcl.trans hi) E hE hx ω f hf
    have hZ : 0 ≤ Z := add_nonneg (mul_nonneg z.P.hq0.le (inv_nonneg' _ _ _))
      (mul_nonneg z.P.hw_pos.le (Finset.sum_nonneg fun x _ => by positivity))
    have hk := key z n
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hZ).trans k1, k2.trans (mul_le_mul_of_nonneg_right (by linarith) hZ)⟩

/-- The conversion of the three bounds with one number into `StepErrs`. -/
theorem stepErrs_of {c : Consts4 ha hab hb} (V : ViolRows c) {N : ℕ} (h1 : FinKer N c.k) (h2 : FinPstep N c.k) (h3 : FinAffine N c.k) :
    StepErrs V (max ((N : ℝ) + 1) rateExp⁻¹) := by
  set C : ℝ := max ((N : ℝ) + 1) rateExp⁻¹ with hC
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hCN : (N : ℝ) + 1 ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  have hr : C⁻¹ ≤ rateExp := inv_le_of_inv_le₀ rateExp_pos (le_max_right _ _)
  have g0 : (0 : ℝ) ≤ 1 - (C + 1)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
  have e1 : ∀ {t : ℝ} (n : ℕ), 0 < t → (N : ℝ) * (1 - 1 / ((N : ℝ) + 1)) ^ n ≤ stepErr C t n := fun {t} n ht => by
    have k1 : (0 : ℝ) ≤ 1 - 1 / ((N : ℝ) + 1) := by
      rw [one_div]; exact sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
    have k2 : 1 - 1 / ((N : ℝ) + 1) ≤ 1 - (C + 1)⁻¹ := by
      rw [one_div]; exact sub_le_sub_left (inv_anti₀ (by linarith) (by linarith)) _
    exact mul_le_mul (by linarith) ((pow_le_pow_left₀ k1 k2 n).trans (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)))
      (pow_nonneg k1 n) hC0.le
  have e2 : ∀ {t : ℝ} (n : ℕ), 0 < t → t ≤ 1 → (N : ℝ) * t ^ rateExp ≤ stepErr C t n := fun {t} n ht ht1 =>
    mul_le_mul (by linarith) ((Real.rpow_le_rpow_of_exponent_ge ht ht1 hr).trans (le_add_of_nonneg_left (pow_nonneg g0 n)))
      (Real.rpow_nonneg ht.le _) hC0.le
  refine ⟨hC1, ?_, ?_, ?_⟩
  · intro z _ _ G₀ G n hn _ _ E hE hx ω
    exact Traces.opNormLe_mono (h1 z _ _ _ _ _ _ _ G ω n hn E hE (excE_cuts V z G₀ G hx ω n hn)) (e1 n (z.H.clock_pos n))
  · intro z _ _ G₀ G n hn _ _ E hE hx ω x hxD
    have h := h2 z _ _ _ _ _ _ _ G ω n hn E hE (excE_cuts V z G₀ G hx ω (n + 1) hn) x hxD
    exact h.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hN0 (Real.rpow_nonneg (z.H.clock_pos n).le _))).trans
      (mul_le_mul_of_nonneg_right (e2 n (z.H.clock_pos n) (z.H.clock_le_one n)) (abs_nonneg _)))
  · intro z _ _ G₀ G n hn _ hcl E hE hx ω r r' f hf Z
    have hcl' : z.H.clock n ≤ 1 / ((N : ℝ) + 1) := hcl.trans (by rw [one_div]; exact inv_anti₀ (by linarith) hCN)
    obtain ⟨k1, k2⟩ := h3 z _ _ _ _ _ _ _ G ω n hn hcl' E hE (excE_cuts V z G₀ G hx ω (n + 1) hn) f hf
    have hZ : 0 ≤ Z := add_nonneg (mul_nonneg z.P.hq0.le (inv_nonneg' _ _ _))
      (mul_nonneg z.P.hw_pos.le (Finset.sum_nonneg fun x _ => by positivity))
    have h := e2 n (z.H.clock_pos n) (z.H.clock_le_one n)
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hZ).trans k1, k2.trans (mul_le_mul_of_nonneg_right (by linarith) hZ)⟩

/-- **One constant for the stage errors along a sequence.** -/
theorem seq_stepErrs {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ} (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) :
    ∃ A : ℝ, ∀ n, StepErrs (S.extra n).viol A :=
  ⟨_, fun n => stepErrs_of _ (S.extra n).ker (S.extra n).pstep (S.extra n).affine⟩

end

end Anderson3D.BdryRun
