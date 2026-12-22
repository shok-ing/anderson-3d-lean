import Anderson3D.DiffuDampSmall
import Anderson3D.DiffuDampProf

/-!
# Removal of the damping: comparison with the constant damping

`RunData.damped_of_small`: if `P B (z - W) B` has small approximate rank at every level, then on `{Im z ≥ γ}` the compression
of `T (H - E - T z)⁻¹` to the final active set is `T g` up to an error of normalized Hilbert-Schmidt norm tending to zero in
first mean, (28) of 09/05.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces Anderson3D.Msd
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

section

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

omit [DecidableEq n] in
lemma hsNorm_neg' (S : Matrix n n ℂ) : hsNorm (-S) = hsNorm S := by
  rw [hsNorm, hsNorm, hsNormSq, hsNormSq]; simp only [Matrix.neg_apply, norm_neg]

/-- Splitting of the difference of two damped resolvents, compressed to the active set. -/
lemma Sys_pair {hH : H.IsHermitian} {E T : ℝ} {D : Finset n} {W : n → ℂ} {c C : ℝ} {B : Matrix n n ℂ} (h : Damp.Sys hH E T D W c C B)
    {W' : n → ℂ} {γ Cz : ℝ} {Q : Matrix n n ℂ} (h' : Damp.Sys hH E T Finset.univ W' γ Cz Q) {a : ℝ} (ha : 0 ≤ a) :
    ∃ Θ S : Matrix n n ℂ, projMat D * Q * projMat D - projMat D * B * projMat D = Θ + S ∧ Θ.rank ≤ 2 * Damp.cnt hH a E ∧
      hsNorm S ≤ ((1 + Cz * γ⁻¹) + (1 + C * c⁻¹)) * hsNorm (Damp.fn hH (Damp.ta a E T)) := by
  obtain ⟨Θ, S, e1, e2, e3⟩ := h.b_split ha
  obtain ⟨Θ', S', f1, f2, f3⟩ := h'.b_split ha
  rw [show projMat (Finset.univ : Finset n) = (1 : Matrix n n ℂ) by simp [projMat], one_mul, mul_one] at f1
  have hP := Damp.projMat_op D
  refine ⟨projMat D * Θ' * projMat D + -Θ, projMat D * S' * projMat D + -S, ?_, ?_, ?_⟩
  · rw [e1, f1]; noncomm_ring
  · refine (rank_add_le' _ _).trans ?_
    have k1 : (projMat D * Θ' * projMat D).rank ≤ Damp.cnt hH a E := (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans f2)
    have k2 : (-Θ).rank ≤ Damp.cnt hH a E := by
      rw [← neg_one_mul]; exact (Matrix.rank_mul_le_right _ _).trans e2
    omega
  · refine (hsNorm_add_le _ _).trans ?_
    rw [hsNorm_neg', add_mul]
    refine add_le_add ?_ e3
    refine le_trans ?_ f3
    have k1 := hs_mul_right (A := projMat D * S') hP
    have k2 := hsNorm_mul_le_opNorm_mul_hsNorm (B := S') hP
    rw [one_mul] at k2
    linarith

end

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ pr : ℕ → ℝ}

/-- **Comparison with the constant damping.** -/
theorem damped_of_small (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) {z : ℝ → ℂ} {Cz : ℝ} (hb : ∀ E, ‖z E‖ ≤ Cz)
    (hs : ∀ ε > 0, R.Neg0 fun n ω E => R.rkT ε n (R.PD n ω E * Bn n ω E * (z E • 1 - R.Wd n ω E) * Bn n ω E)) :
    R.Damped z := fun γ hγ η hη => by
  have hc := h.c0
  have hC := h.C0
  have hCz : 0 ≤ Cz := (norm_nonneg _).trans (hb 0)
  obtain ⟨ε, hε, F, hF, hF0, ht⟩ := tail_pack h.bs (M := γ⁻¹ + c⁻¹) (K1 := (1 + Cz * γ⁻¹) + (1 + C * c⁻¹)) (half_pos hη)
  set M1 := 1 + (Cz + C) * γ⁻¹ with hM1
  have hM : 0 < M1 := by positivity
  filter_upwards [(hs (ε / M1) (by positivity)).smul (a := 3 * (γ⁻¹ + c⁻¹) ^ 2) (by positivity) (η / 2) (half_pos hη)] with n hn
  refine (hn.add (hF n) (half_pos hη).le (half_pos hη).le).mono (fun q hq => ?_) (add_halves η).le
  obtain ⟨s1, s2⟩ := sys h hE hq
  have nn : 0 ≤ 3 * (γ⁻¹ + c⁻¹) ^ 2 * R.rkT (ε / M1) n (R.PD n q.1 q.2 * Bn n q.1 q.2 * (z q.2 • 1 - R.Wd n q.1 q.2) * Bn n q.1 q.2) :=
    mul_nonneg (by positivity) (rkT_nonneg h.bs _ _ _)
  split_ifs with hz
  · have s3 : Damp.Sys (hN n q.1) q.2 (R.T n) Finset.univ (fun _ => z q.2) γ Cz (R.Cm z n q.1 q.2) :=
      cm_sys (R.L n) (R.sgn n q.1) (T0 h.bs n) hγ hz (hb q.2)
    have o1 : OpNormLe (R.Cm z n q.1 q.2) γ⁻¹ := by
      have := s3.op_b
      rwa [show projMat (Finset.univ : Finset (Torus3D (R.L n))) = 1 by simp [projMat], one_mul, mul_one] at this
    have hP : OpNormLe (R.PD n q.1 q.2) 1 := Damp.projMat_op _
    have e0 := s2
    have hQ : (R.Hn n q.1 - (q.2 : ℂ) • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ)) * R.Cm z n q.1 q.2 = (R.T n : ℂ) • (1 + z q.2 • R.Cm z n q.1 q.2) := by
      have := s3.eq1
      rwa [show Matrix.diagonal (fun _ : Torus3D (R.L n) => z q.2) = z q.2 • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) from (Matrix.smul_one_eq_diagonal _).symm,
        Matrix.smul_mul, one_mul] at this
    have e1 := s1.cmp hQ
    have o2 : OpNormLe ((1 + (z q.2 • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) - R.Wd n q.1 q.2) * R.Cm z n q.1 q.2) * R.PD n q.1 q.2) M1 := by
      have k1 : OpNormLe (z q.2 • (1 : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) - R.Wd n q.1 q.2) (Cz + C) := by
        have := opNormLe_smul (z q.2) (Damp.one_op (n := Torus3D (R.L n)))
        rw [mul_one] at this
        exact opNormLe_sub (opNormLe_mono this (hb _)) s1.W_op
      have := opNormLe_mul (opNormLe_add Damp.one_op (opNormLe_mul k1 o1)) hP
      rwa [mul_one] at this
    have r1 : Damp.rk ε (R.PD n q.1 q.2 * R.Cm z n q.1 q.2 * R.PD n q.1 q.2 - (R.T n : ℂ) • R.gf n q.1 q.2) ≤
        Damp.rk (ε / M1) (R.PD n q.1 q.2 * Bn n q.1 q.2 * (z q.2 • 1 - R.Wd n q.1 q.2) * Bn n q.1 q.2) := by
      rw [← s2]
      have k := Damp.rk_mul_right (X := R.PD n q.1 q.2 * Bn n q.1 q.2 * (z q.2 • 1 - R.Wd n q.1 q.2) * Bn n q.1 q.2) (ε := ε / M1) (by positivity) o2
      rw [div_mul_cancel₀ _ hM.ne'] at k
      exact (le_of_eq (congrArg (Damp.rk ε) e1)).trans k
    refine (ht n q.1 q.2 _ ?_ fun a ha => ?_).trans (add_le_add (mul_le_mul_of_nonneg_left (rkT_le h.bs r1) (by positivity)) le_rfl)
    · have k := opNormLe_sub (opNormLe_mul (opNormLe_mul hP o1) hP) s1.op_b
      rw [one_mul, mul_one] at k
      rw [← s2]; exact k
    · rw [← s2]; exact Sys_pair s1 s3 (by have := T0 h.bs n; positivity)
  · exact add_nonneg nn (hF0 _ _ _)

end RunData

end

end Anderson3D.Diffu
