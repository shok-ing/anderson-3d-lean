import Anderson3D.VarStepHorizon

/-!
# Clocks, sides and steps along a sequence of horizons

For a sequence `S : HorSeq …`: `step_eq`, `step_bounds` (the step of each run), `clock_lim` (clock `j` tends to `σ² q*^j`), `side_big`
(`L T^4 → ∞`), `clock_lim_pos`.
-/

namespace Anderson3D.VarStep

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

namespace HorSeq

variable {X : Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ} (S : HorSeq X D N β qs σ t₁ kf M)
include S

/-- The step of run `n` is constant. -/
lemma step_eq (n j : ℕ) : (S.z n).H.clock (j + 1) / (S.z n).H.clock j = (S.c n).k.q := by
  rw [(S.z n).H.clock_succ j, mul_div_assoc, div_self ((S.z n).H.clock_pos j).ne', mul_one]; rfl

lemma step_bounds (n j : ℕ) : 3 / 4 ≤ (S.z n).H.clock (j + 1) / (S.z n).H.clock j ∧
    (S.z n).H.clock (j + 1) / (S.z n).H.clock j ≤ 1 - (1 - β) := by
  rw [S.step_eq n j]; exact ⟨(S.c n).k.hq_lo.le, by linarith [S.q_lt n]⟩

/-- The constants that the rules read, apart from the step, are the same for all members. -/
lemma fixed (n : ℕ) : (S.c n).D = D ∧ RunConst (S.c n) := ⟨S.depth n, (S.unif n).fixed⟩

lemma clock_eq (n j : ℕ) : (S.z n).H.clock j = σ ^ 2 / (1 - (S.c n).k.q ^ (S.z n).H.m) * (S.c n).k.q ^ j := by
  have h : ∀ s : ℝ, (S.z n).σ = s →
      (S.z n).H.clock j = s ^ 2 / (1 - (S.c n).k.q ^ (S.z n).H.m) * (S.c n).k.q ^ j := by
    rintro s rfl; rfl
  exact h σ (S.sigma n)

/-- Clock `j` tends to `σ² q*^j`. -/
theorem clock_lim (hβ : β < 1) (j : ℕ) : Tendsto (fun n => (S.z n).H.clock j) atTop (𝓝 (σ ^ 2 * qs ^ j)) := by
  have hβ0 : 0 < β := by linarith [(S.c 0).k.hq_lo, S.q_lt 0]
  have h1 : Tendsto (fun n => (S.c n).k.q ^ (S.z n).H.m) atTop (𝓝 0) :=
    squeeze_zero (fun n => pow_nonneg (by linarith [(S.c n).k.hq_lo]) _)
      (fun n => pow_le_pow_left₀ (by linarith [(S.c n).k.hq_lo]) (S.q_lt n).le _)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ).comp S.m_lim)
  have h2 : Tendsto (fun n => σ ^ 2 / (1 - (S.c n).k.q ^ (S.z n).H.m) * (S.c n).k.q ^ j) atTop
      (𝓝 (σ ^ 2 / (1 - 0) * qs ^ j)) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.sub h1) (by norm_num)).mul (S.q_lim.pow j)
  rw [sub_zero, div_one] at h2
  exact h2.congr fun n => (S.clock_eq n j).symm

lemma clock_lim_pos (hσ : 0 < σ) (j : ℕ) : 0 < σ ^ 2 * qs ^ j := by
  have h : 3 / 4 ≤ qs := ge_of_tendsto' S.q_lim fun n => (S.c n).k.hq_lo.le
  have : 0 < qs := by linarith
  positivity

/-- The side is large compared with every fixed power up to `T^-19`; here `T^-4`. -/
theorem side_big : Tendsto (fun n => ((S.z n).H.L : ℝ) * (S.z n).H.clock (S.z n).H.m ^ 4) atTop atTop := by
  have h1 : Tendsto (fun n => ((S.z n).H.clock (S.z n).H.m)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨S.T_lim, Eventually.of_forall fun n => (S.z n).H.clock_pos _⟩).inv_tendsto_nhdsGT_zero
  refine tendsto_atTop_mono (fun n => ?_) h1
  set T := (S.z n).H.clock (S.z n).H.m with hT
  have h0 : 0 < T := (S.z n).H.clock_pos _
  have h2 : T ≤ 1 := (S.z n).H.clock_le_one _
  have h3 : T ^ (-20 : ℝ) * T ^ 4 = (T⁻¹) ^ 16 := by
    rw [Real.rpow_neg h0.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  calc T⁻¹ ≤ (T⁻¹) ^ 16 := le_self_pow₀ ((one_le_inv₀ h0).2 h2) (by norm_num)
    _ = T ^ (-20 : ℝ) * T ^ 4 := h3.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (S.L_ge n) (by positivity)

end HorSeq

end

end Anderson3D.VarStep
