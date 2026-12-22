import Anderson3D.DiffuDampRes

/-!
# Removal of the damping: identities for one sample

`Pth` : `1_J = A + L (H - E)` with `A = A P`. With `b = P B P`:
* `Sys.pby`, `Sys.ybp`, `Sys.yby` : `P B 1_J`, `1_J B P`, `1_J B 1_{J'}` through `b`, up to `T` times a bounded matrix.
* `Sys.four` : the split of `P B (ζ - W) B` into the parts outside good sets, the insertion of `ζ Aᵀ A - W`, and `O(T)`.
* `Sys.five` : `b Aᵀ A b` is `P B 1_J B P` up to `O(T)`.
* `Sys.cmp` : `P C P - b = P B (ζ - W) B (1 + (ζ - W) C) P` for the resolvent `C` with constant damping `ζ`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Damp

open Finset Matrix AndersonTools.Traces Anderson3D.Msd
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- Reconstruction of the coordinates in `J` from those in `D`. -/
structure Pth (H : Matrix n n ℂ) (E : ℝ) (D J : Finset n) (A L : Matrix n n ℂ) (K : ℝ) : Prop where
  dec : projMat J = A + L * (H - (E : ℂ) • (1 : Matrix n n ℂ))
  dec' : projMat J = Aᵀ + (H - (E : ℂ) • (1 : Matrix n n ℂ)) * Lᵀ
  act : A * projMat D = A
  act' : projMat D * Aᵀ = Aᵀ
  o1 : OpNormLe A K
  o2 : OpNormLe Aᵀ K
  o3 : OpNormLe L K
  o4 : OpNormLe Lᵀ K

lemma projMat_tr (S : Finset n) : (projMat S)ᵀ = projMat S := by rw [projMat, diagonal_transpose]

lemma Pth.mk' {E : ℝ} {D J : Finset n} {A L : Matrix n n ℂ} {K : ℝ} (hs : Hᵀ = H) (hd : projMat J = A + L * (H - (E : ℂ) • (1 : Matrix n n ℂ)))
    (hA : A * projMat D = A) (o1 : OpNormLe A K) (o2 : OpNormLe Aᵀ K) (o3 : OpNormLe L K) (o4 : OpNormLe Lᵀ K) : Pth H E D J A L K := by
  refine ⟨hd, ?_, hA, ?_, o1, o2, o3, o4⟩
  · have := congrArg transpose hd
    rwa [projMat_tr, transpose_add, transpose_mul, transpose_sub, hs, transpose_smul, transpose_one] at this
  · have := congrArg transpose hA
    rwa [transpose_mul, projMat_tr] at this

lemma smul_op {T M : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) {X : Matrix n n ℂ} (h : OpNormLe X M) : OpNormLe ((T : ℂ) • X) M := by
  have := opNormLe_smul (T : ℂ) h
  rw [Complex.norm_real, Real.norm_of_nonneg hT] at this
  exact opNormLe_mono this (mul_le_of_le_one_left h.1 hT1)

/-- Constants. -/
def k1 (c C K : ℝ) : ℝ := (1 + C * c⁻¹) * K
/-- Constant of `yby`. -/
def k2 (c C K' K : ℝ) : ℝ := K' * k1 c C K + K' * (1 + C * (c⁻¹ * K + k1 c C K))
/-- Constant of `four`. -/
def k4 (c C Z Kl Kr : ℝ) : ℝ :=
  Z * (k1 c C Kl * (Kl * c⁻¹ * Kr + k2 c C Kl Kr) + c⁻¹ * Kl * k2 c C Kl Kr) + c⁻¹ * C * k1 c C Kr
/-- Constant of `five`. -/
def k5 (c C K : ℝ) : ℝ := k1 c C K * (K * c⁻¹ + k1 c C K) + c⁻¹ * K * k1 c C K

section

variable {hH : H.IsHermitian} {E T : ℝ} {D : Finset n} {W : n → ℂ} {c C : ℝ} {B : Matrix n n ℂ} (h : Sys hH E T D W c C B)
include h

lemma Sys.op_BW : OpNormLe (projMat D * (1 + B * diagonal W)) (1 + C * c⁻¹) := by
  have e : projMat D * (1 + B * diagonal W) = projMat D + projMat D * B * projMat D * diagonal W := by
    rw [mul_add, mul_one, mul_assoc (projMat D * B), h.W_left, mul_assoc]
  rw [e, mul_comm C]; exact opNormLe_add (projMat_op _) (opNormLe_mul h.op_b h.W_op)

lemma Sys.pby {J : Finset n} {A L : Matrix n n ℂ} {K : ℝ} (P : Pth H E D J A L K) :
    ∃ X, OpNormLe X (k1 c C K) ∧ projMat D * B * projMat J = projMat D * B * projMat D * Aᵀ + (T : ℂ) • X := by
  refine ⟨projMat D * (1 + B * diagonal W) * Lᵀ, opNormLe_mul h.op_BW P.o4, ?_⟩
  conv_lhs => rw [P.dec']
  rw [mul_add, mul_assoc (projMat D * B) (projMat D), P.act']
  congr 1
  rw [mul_assoc (projMat D) B, ← mul_assoc B, h.eq2, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]

lemma Sys.ybp {J : Finset n} {A L : Matrix n n ℂ} {K : ℝ} (P : Pth H E D J A L K) :
    ∃ X, OpNormLe X (k1 c C K) ∧ projMat J * B * projMat D = A * (projMat D * B * projMat D) + (T : ℂ) • X := by
  refine ⟨L * ((1 + diagonal W * B) * projMat D), by have := opNormLe_mul P.o3 h.op_WB; rwa [mul_comm K] at this, ?_⟩
  conv_lhs => rw [P.dec]
  rw [add_mul, add_mul, ← mul_assoc A, ← mul_assoc A, P.act]
  congr 1
  rw [mul_assoc L, h.eq1, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]

lemma Sys.yby (hT1 : T ≤ 1) {J J' : Finset n} {A L A' L' : Matrix n n ℂ} {K K' : ℝ} (P : Pth H E D J A L K) (P' : Pth H E D J' A' L' K') :
    ∃ X, OpNormLe X (k2 c C K' K) ∧ projMat J' * B * projMat J = A' * (projMat D * B * projMat D) * Aᵀ + (T : ℂ) • X := by
  obtain ⟨X1, o, e⟩ := h.pby P
  have hb := h.op_b
  have o5 : OpNormLe (projMat D * B * projMat J) (c⁻¹ * K + k1 c C K) := by
    rw [e]; exact opNormLe_add (opNormLe_mul hb P.o2) (smul_op h.T0.le hT1 o)
  refine ⟨A' * X1 + L' * (projMat J + diagonal W * (projMat D * B * projMat J)), opNormLe_add (opNormLe_mul P'.o1 o)
    (opNormLe_mul P'.o3 (opNormLe_add (projMat_op _) (opNormLe_mul h.W_op o5))), ?_⟩
  have e1 : projMat J' * B = A' * B + (T : ℂ) • (L' * (1 + diagonal W * B)) := by
    rw [P'.dec, add_mul, mul_assoc, h.eq1, Matrix.mul_smul]
  have e2 : A' * B * projMat J = A' * (projMat D * B * projMat J) := by
    conv_lhs => rw [← P'.act]
    simp only [mul_assoc]
  have e3 : (1 + diagonal W * B) * projMat J = projMat J + diagonal W * (projMat D * B * projMat J) := by
    rw [add_mul, one_mul]; congr 1
    conv_lhs => rw [← h.W_right]
    simp only [mul_assoc]
  rw [e1, add_mul, e2, Matrix.smul_mul, mul_assoc L', e3]
  conv_lhs => rw [show A' * (projMat D * B * projMat J) = A' * (projMat D * B * projMat D * Aᵀ + (T : ℂ) • X1) by rw [← e]]
  rw [mul_add, Matrix.mul_smul, smul_add, ← mul_assoc]; abel

/-- **Split of `P B (ζ - W) B`.** -/
theorem Sys.four (hT1 : T ≤ 1) {Jr Jl : Finset n} {Ar Lr Al Ll : Matrix n n ℂ} {Kr Kl : ℝ} (Pr : Pth H E D Jr Ar Lr Kr) (Pl : Pth H E D Jl Al Ll Kl)
    {ζ : ℂ} {Z : ℝ} (hζ : ‖ζ‖ ≤ Z) : ∃ X, OpNormLe X (k4 c C Z Kl Kr) ∧
      projMat D * B * (ζ • (1 : Matrix n n ℂ) - diagonal W) * B =
        projMat D * B * (ζ • (1 : Matrix n n ℂ) - diagonal W) * (B * (1 - projMat Jr)) +
        ζ • (projMat D * (B * (1 - projMat Jl)) * (B * projMat Jr)) +
        projMat D * B * projMat D * (ζ • (Alᵀ * Al) - diagonal W) * (projMat D * B * projMat D) * Arᵀ + (T : ℂ) • X := by
  obtain ⟨X1, o1, e1⟩ := h.pby Pl
  obtain ⟨X2, o2, e2⟩ := h.yby hT1 Pr Pl
  obtain ⟨X3, o3, e3⟩ := h.pby Pr
  have hb := h.op_b
  have hc : (0 : ℝ) ≤ c⁻¹ := hb.1
  have hZ : 0 ≤ Z := (norm_nonneg _).trans hζ
  set b := projMat D * B * projMat D with hbd
  refine ⟨ζ • (X1 * (Al * b * Arᵀ + (T : ℂ) • X2) + b * Alᵀ * X2) - b * diagonal W * X3, ?_, ?_⟩
  · refine opNormLe_sub ?_ (opNormLe_mul (opNormLe_mul hb h.W_op) o3)
    have o4 : OpNormLe (X1 * (Al * b * Arᵀ + (T : ℂ) • X2) + b * Alᵀ * X2) (k1 c C Kl * (Kl * c⁻¹ * Kr + k2 c C Kl Kr) + c⁻¹ * Kl * k2 c C Kl Kr) :=
      opNormLe_add (opNormLe_mul o1 (opNormLe_add (opNormLe_mul (opNormLe_mul Pl.o1 hb) Pr.o2) (smul_op h.T0.le hT1 o2)))
        (opNormLe_mul (opNormLe_mul hb Pl.o2) o2)
    exact opNormLe_mono (opNormLe_smul ζ o4) (mul_le_mul_of_nonneg_right hζ o4.1)
  · have hY : projMat Jl * projMat Jl = projMat Jl := projMat_mul_self Jl
    -- the part `P B 1_{J_l} B 1_{J_r}`
    have f1 : projMat D * (B * projMat Jl) * (B * projMat Jr) = (b * Alᵀ + (T : ℂ) • X1) * (Al * b * Arᵀ + (T : ℂ) • X2) := by
      rw [← e1, ← e2]
      calc _ = projMat D * B * (projMat Jl * projMat Jl) * B * projMat Jr := by rw [hY]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    -- the part with `W`
    have f2 : projMat D * B * diagonal W * (B * projMat Jr) = b * diagonal W * (b * Arᵀ + (T : ℂ) • X3) := by
      rw [← e3]
      have : diagonal W = projMat D * diagonal W * projMat D := by rw [h.W_left, h.W_right]
      conv_lhs => rw [this]
      simp only [hbd, mul_assoc]
    have f3 : projMat D * B * (ζ • (1 : Matrix n n ℂ) - diagonal W) * B =
        projMat D * B * (ζ • (1 : Matrix n n ℂ) - diagonal W) * (B * (1 - projMat Jr)) +
        ζ • (projMat D * (B * (1 - projMat Jl)) * (B * projMat Jr)) + ζ • (projMat D * (B * projMat Jl) * (B * projMat Jr)) -
          projMat D * B * diagonal W * (B * projMat Jr) := by
      simp only [mul_sub, sub_mul, mul_one, smul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; abel
    rw [f3, f1, f2]
    simp only [mul_sub, sub_mul, mul_add, add_mul, smul_sub, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, smul_smul, mul_comm ζ]
    abel

/-- `b Aᵀ A b` is a compression of `B 1_J B`. -/
theorem Sys.five (hT1 : T ≤ 1) {J : Finset n} {A L : Matrix n n ℂ} {K : ℝ} (P : Pth H E D J A L K) : ∃ X, OpNormLe X (k5 c C K) ∧
    projMat D * B * projMat D * (Aᵀ * A) * (projMat D * B * projMat D) = projMat D * B * projMat J * (B * projMat D) - (T : ℂ) • X := by
  obtain ⟨X1, o1, e1⟩ := h.pby P
  obtain ⟨X2, o2, e2⟩ := h.ybp P
  have hb := h.op_b
  set b := projMat D * B * projMat D with hbd
  refine ⟨X1 * (A * b + (T : ℂ) • X2) + b * Aᵀ * X2, opNormLe_add (opNormLe_mul o1 (opNormLe_add (opNormLe_mul P.o1 hb) (smul_op h.T0.le hT1 o2)))
    (opNormLe_mul (opNormLe_mul hb P.o2) o2), ?_⟩
  have f1 : projMat D * B * projMat J * (B * projMat D) = (b * Aᵀ + (T : ℂ) • X1) * (A * b + (T : ℂ) • X2) := by
    rw [← e1, ← e2]
    calc _ = projMat D * B * (projMat J * projMat J) * B * projMat D := by rw [projMat_mul_self]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  rw [f1]
  simp only [mul_add, add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

/-- **Comparison with a constant damping `ζ`.** -/
theorem Sys.cmp {ζ : ℂ} {Q : Matrix n n ℂ} (hQ : (H - (E : ℂ) • (1 : Matrix n n ℂ)) * Q = (T : ℂ) • (1 + ζ • Q)) :
    projMat D * Q * projMat D - projMat D * B * projMat D =
      projMat D * B * (ζ • (1 : Matrix n n ℂ) - diagonal W) * B * ((1 + (ζ • (1 : Matrix n n ℂ) - diagonal W) * Q) * projMat D) := by
  have hT : (T : ℂ) ≠ 0 := by exact_mod_cast h.T0.ne'
  have h1 : (T : ℂ) • (B * (1 + ζ • Q)) = (T : ℂ) • ((1 + B * diagonal W) * Q) := by
    rw [← Matrix.mul_smul, ← hQ, ← mul_assoc, h.eq2, Matrix.smul_mul]
  have h2 : B * (1 + ζ • Q) = (1 + B * diagonal W) * Q := smul_right_injective _ hT h1
  rw [mul_add, mul_one, add_mul, one_mul, mul_assoc] at h2
  set N := ζ • (1 : Matrix n n ℂ) - diagonal W with hN
  have h3 : Q = B + B * (N * Q) := by
    rw [hN, sub_mul, mul_sub, Matrix.smul_mul, one_mul, ← add_sub_assoc, h2, add_sub_cancel_right]
  have h4 : B * (1 + N * Q) = Q := by rw [mul_add, mul_one, ← h3]
  have h5 : projMat D * B * N * B * ((1 + N * Q) * projMat D) = projMat D * (B * (N * Q)) * projMat D := by
    calc _ = projMat D * B * N * (B * (1 + N * Q)) * projMat D := by simp only [mul_assoc]
      _ = _ := by rw [h4]; simp only [mul_assoc]
  rw [h5, ← sub_mul, ← mul_sub]
  congr 2
  rw [sub_eq_iff_eq_add, add_comm]; exact h3

end

end

end Anderson3D.Damp
