import Anderson3D.MsdLocReset

/-!
# Two resets and a new diagonal, for the weighted potential

Moment proof, steps 13 and 14, for abstract data.

* `pot_two`: the exact change of the potential when the kernel and the diagonal both change. It uses the resolvents of the two ends only.
* **`pass_abs`**: two small diagonal changes of the operator and a small change of the diagonal change the weighted sum of the potential by a
  small multiple of itself and of the number of sites. The constants are powers of the constant of the weight and of the gap.

The weighted sum of the last potential is not assumed to be bounded: it is absorbed.
-/

namespace Anderson3D.Msd

open Finset
open AndersonTools
open AndersonTools.Traces (OpNormLe)
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

section Class

variable {ρ : V → V → ℝ} {D C K K' : ℝ} {X Y : Matrix V V ℝ}

lemma Cls.of_le (h : Cls ρ D K Y) (hρ : ∀ i j, 0 ≤ ρ i j) (h0 : ∀ i j, 0 ≤ X i j) (hle : ∀ i j, X i j ≤ Y i j) : Cls ρ D K X :=
  ⟨h.K0, h0, fun i => (sum_le_sum fun j _ => hle i j).trans (h.row i), fun j => (sum_le_sum fun i _ => hle i j).trans (h.col j),
    (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle i j) (hρ i j)).trans h.wt⟩

lemma Cls.of_symm (hK : 0 ≤ K) (h0 : ∀ i j, 0 ≤ X i j) (hs : Xᵀ = X) (hr : ∀ i, ∑ j, X i j ≤ K) (hw : wsum ρ X ≤ K * D) : Cls ρ D K X :=
  ⟨hK, h0, hr, fun j =>
    (sum_congr rfl fun i _ => (congrFun (congrFun hs i) j).symm.trans (Matrix.transpose_apply X i j)).trans_le (hr j), hw⟩

lemma Cls.one (hw : WOk ρ D C) (hD : (Fintype.card V : ℝ) ≤ D) : Cls ρ D C (1 : Matrix V V ℝ) := by
  have h := Cls.proj hw (univ : Finset V) (by rwa [card_univ])
  simpa using h

lemma Cls.mul_diag {b : V → ℝ} {B : ℝ} (h : Cls ρ D K X) (hρ : ∀ i j, 0 ≤ ρ i j) (hb : ∀ i, 0 ≤ b i) (hB : ∀ i, b i ≤ B)
    (hB0 : 0 ≤ B) : Cls ρ D (K * B) (X * Matrix.diagonal b) := by
  have h1 : Cls ρ D (K * B) (fun i j => X i j * B) := by
    refine ⟨mul_nonneg h.K0 hB0, fun i j => mul_nonneg (h.nn i j) hB0, fun i => ?_, fun j => ?_, ?_⟩
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.row i) hB0
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.col j) hB0
    · have e : ∑ i, ∑ j, ρ i j * (X i j * B) = (∑ i, ∑ j, ρ i j * X i j) * B := by
        simp only [sum_mul]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [e]
      exact (mul_le_mul_of_nonneg_right h.wt hB0).trans (le_of_eq (by ring))
  refine h1.of_le hρ (fun i j => ?_) fun i j => ?_
  · rw [Matrix.mul_diagonal]; exact mul_nonneg (h.nn i j) (hb j)
  · rw [Matrix.mul_diagonal]; exact mul_le_mul_of_nonneg_left (hB j) (h.nn i j)

end Class

/-- **The change of the potential when the kernel and the diagonal change.** -/
lemma pot_two {M M' : Matrix V V ℝ} {b b' : V → ℝ} (hM : Mᵀ = M) (h : IsUnit (1 - M * Matrix.diagonal b))
    (h' : IsUnit (1 - M' * Matrix.diagonal b')) :
    pot M' b' - pot M b = res (M' * Matrix.diagonal b') * (M' - M) * (res (M * Matrix.diagonal b))ᵀ +
      pot M' b' * (Matrix.diagonal b' - Matrix.diagonal b) * pot M b := by
  rw [res_transpose h hM]
  set P := pot M b with hP
  have e1 : M + M * Matrix.diagonal b * P = P := (pot_eq h).symm
  have e2 : res (M' * Matrix.diagonal b') * M' = pot M' b' := rfl
  have e3 : res (M' * Matrix.diagonal b') = 1 + pot M' b' * Matrix.diagonal b' := by
    conv_lhs => rw [res_eq' h']
    rw [← Matrix.mul_assoc]; rfl
  have e4 : res (M' * Matrix.diagonal b') * (M' - M) * (1 + Matrix.diagonal b * P) =
      pot M' b' * (1 + Matrix.diagonal b * P) - res (M' * Matrix.diagonal b') * P := by
    rw [Matrix.mul_sub, e2, Matrix.sub_mul]
    congr 1
    conv_rhs => rw [← e1]
    noncomm_ring
  rw [e4, e3]
  noncomm_ring

/-- A potential of a contraction is nonnegative and at least its kernel. -/
lemma Con.pot_ge {M : Matrix V V ℝ} {b v : V → ℝ} {η : ℝ} (h : Con (M * Matrix.diagonal b) v η) (hM : ∀ i j, 0 ≤ M i j) (i j : V) :
    M i j ≤ pot M b i j := by
  have hp : 0 ≤ (M * Matrix.diagonal b * pot M b) i j := by
    rw [Matrix.mul_apply]
    refine sum_nonneg fun k _ => mul_nonneg (h.nn i k) ?_
    unfold pot
    rw [Matrix.mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (h.res_nn k l) (hM l j)
  have e := congrFun (congrFun (pot_eq h.unit) i) j
  rw [Matrix.add_apply] at e
  linarith

/-- Rows of the potential from rows of the resolvent and of the kernel. -/
lemma Con.pot_row {M : Matrix V V ℝ} {b v : V → ℝ} {η lo up R : ℝ} (h : Con (M * Matrix.diagonal b) v η) (hlo : 0 < lo)
    (h1 : ∀ i, lo ≤ v i) (h2 : ∀ i, v i ≤ up) (hR : ∀ i, ∑ j, M i j ≤ R) (hR0 : 0 ≤ R) (i : V) :
    ∑ j, pot M b i j ≤ η⁻¹ * (up / lo) * R := by
  unfold pot
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  calc _ = ∑ k, res (M * Matrix.diagonal b) i k * ∑ j, M k j := sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    _ ≤ ∑ k, res (M * Matrix.diagonal b) i k * R := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hR k) (h.res_nn i k)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.res_row hlo h1 h2 i) hR0

variable {h₁ h₂ h₃ : Matrix V V ℂ} {y y' : V → ℂ} {N e ε : ℝ} {ρ : V → V → ℝ} {D C K : ℝ} {Q : CutSys V E}

lemma sqM_transpose {h : Matrix V V ℂ} (hs : ∀ i j, h i j = h j i) : (sqM h)ᵀ = sqM h := by
  ext i j; rw [Matrix.transpose_apply]; unfold sqM; rw [hs]

/-- **Two small resets of the kernel**, in the class. -/
theorem two_cls (hρ : Cuts ρ C) (hw : WOk ρ D C) (hs₁ : ∀ i j, h₁ i j = h₁ j i) (hs₂ : ∀ i j, h₂ i j = h₂ j i)
    (hs₃ : ∀ i j, h₃ i j = h₃ j i) (hN₁ : OpNormLe h₁ N) (hN₂ : OpNormLe h₂ N) (hN₃ : OpNormLe h₃ N) (he0 : 0 ≤ e) (hy : ∀ x, ‖y x‖ ≤ e)
    (hy' : ∀ x, ‖y' x‖ ≤ e) (hF : ∀ a b, h₂ a b = h₁ a b + mid h₁ h₂ y a b) (hF' : ∀ a b, h₃ a b = h₂ a b + mid h₂ h₃ y' a b)
    (hM : Cls ρ D K (sqM h₁)) (he : N * e ≤ ε) (h0 : 0 < ε) (h1 : 17 * C ^ 3 * ε ≤ 1) :
    Cls ρ D (4 * K) (sqM h₃) ∧ Cls ρ D (51 * C ^ 3 * ε * K) (dK (sqM h₁) (sqM h₃)) := by
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hw.C1
  have hε : ε ≤ 1 := by nlinarith
  have h1' : 16 * C ^ 3 * ε ^ 2 ≤ 1 := by
    have : C ^ 3 * ε * ε ≤ C ^ 3 * ε * 1 := mul_le_mul_of_nonneg_left hε (by positivity)
    nlinarith
  have grow : ∀ {K' : ℝ} {g g' : Matrix V V ℂ}, Cls ρ D K' (sqM g) → Cls ρ D (17 * C ^ 3 * ε * K') (dK (sqM g) (sqM g')) →
      Cls ρ D (2 * K') (sqM g') := fun {K' g g'} a c => by
    have b := (a.add c).of_le (X := sqM g') hw.nn (fun i j => sqM_nn i j) fun i j => by
      have := le_abs_self (sqM g' i j - sqM g i j)
      rw [Matrix.add_apply]; unfold dK; linarith
    exact b.mono hw.D0 (by have := mul_le_mul_of_nonneg_right h1 a.K0; linarith)
  have a1 := (reset_cls hρ hw hs₁ hs₂ hN₁ hN₂ he0 hy hF hM he h0 h1').2
  have a2 := grow hM a1
  have a3 := (reset_cls hρ hw hs₂ hs₃ hN₂ hN₃ he0 hy' hF' a2 he h0 h1').2
  have a4 := grow a2 a3
  refine ⟨a4.mono hw.D0 (by linarith), ?_⟩
  refine ((a1.add a3).mono hw.D0 (le_of_eq (by ring))).of_le hw.nn (fun i j => abs_nonneg _) fun i j => ?_
  rw [Matrix.add_apply]; unfold dK
  have := abs_add_le (sqM h₃ i j - sqM h₂ i j) (sqM h₂ i j - sqM h₁ i j)
  rw [sub_add_sub_cancel] at this
  linarith

/-- **Two small resets and a new diagonal.** The weighted sum of the last potential is absorbed. -/
theorem pass_abs {b b' v v' : V → ℝ} {η δ : ℝ} (hQ : Q.Ok ρ C) (hρ : Cuts ρ C) (hl : ∀ i j, ρ i j ≤ C * Q.tot i j) (hw : WOk ρ D C)
    (hD : (Fintype.card V : ℝ) ≤ D) (hs₁ : ∀ i j, h₁ i j = h₁ j i) (hs₂ : ∀ i j, h₂ i j = h₂ j i)
    (hs₃ : ∀ i j, h₃ i j = h₃ j i) (hN₁ : OpNormLe h₁ N) (hN₂ : OpNormLe h₂ N) (hN₃ : OpNormLe h₃ N) (he0 : 0 ≤ e) (hy : ∀ x, ‖y x‖ ≤ e)
    (hy' : ∀ x, ‖y' x‖ ≤ e) (hF : ∀ a b, h₂ a b = h₁ a b + mid h₁ h₂ y a b) (hF' : ∀ a b, h₃ a b = h₂ a b + mid h₂ h₃ y' a b)
    (hK : 1 ≤ K) (hr : ∀ i, ∑ j, sqM h₁ i j ≤ K) (hb : ∀ i, 0 ≤ b i) (hbK : ∀ i, b i ≤ K) (hb' : ∀ i, 0 ≤ b' i) (hbK' : ∀ i, b' i ≤ K)
    (hδ : ∀ i, |b' i - b i| ≤ δ) (hδ0 : 0 ≤ δ) (hη1 : η ≤ 1)
    (hc : Con (sqM h₁ * Matrix.diagonal b) v η) (hc' : Con (sqM h₃ * Matrix.diagonal b') v' η)
    (hv : ∀ i, C⁻¹ ≤ v i ∧ v i ≤ C) (hv' : ∀ i, C⁻¹ ≤ v' i ∧ v' i ≤ C) (he : N * e ≤ ε) (h0 : 0 < ε)
    (hsm : 26112 * C ^ 12 * K ^ 5 * (η⁻¹) ^ 2 * (ε + δ) ≤ 1) :
    wsum Q.tot (pot (sqM h₃) b') ≤ wsum Q.tot (pot (sqM h₁) b) +
      52224 * C ^ 14 * K ^ 5 * (η⁻¹) ^ 2 * (ε + δ) * (wsum Q.tot (pot (sqM h₁) b) + D) := by
  have hC1 := hw.C1
  have hC0 := hw.C0
  have hCp : 0 < C := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hη := hc.η0
  set θ := η⁻¹ with hθ
  have hθ1 : 1 ≤ θ := (one_le_inv₀ hη).2 hη1
  have hθ0 : 0 ≤ θ := by linarith
  have hρ0 := hw.nn
  have hQ0 : ∀ a b, 0 ≤ Q.tot a b := fun a b => sum_nonneg fun e _ => mul_nonneg (hQ.w0 e) (mul_nonneg (hQ.φ0 e a) (hQ.ψ0 e b))
  have toQ : ∀ {X : Matrix V V ℝ}, (∀ i j, 0 ≤ X i j) → wsum ρ X ≤ C * wsum Q.tot X := fun {X} h => by
    unfold wsum
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hl i j) (h i j)
  set P := pot (sqM h₁) b with hP
  set P' := pot (sqM h₃) b' with hP'
  have g1 := hc.pot_ge (M := sqM h₁) fun i j => sqM_nn i j
  have g3 := hc'.pot_ge (M := sqM h₃) fun i j => sqM_nn i j
  have P0 : ∀ i j, 0 ≤ P i j := fun i j => (sqM_nn i j).trans (g1 i j)
  have P0' : ∀ i j, 0 ≤ P' i j := fun i j => (sqM_nn i j).trans (g3 i j)
  set X := wsum Q.tot P with hX
  have X0 : 0 ≤ X := wsum_nn hQ0 P0
  set w := wsum ρ P' with hwd
  have w0 : 0 ≤ w := wsum_nn hρ0 P0'
  set D' := D + X + w with hD'
  have hDD : D ≤ D' := by linarith
  have hD0 : 0 ≤ D' := hw.D0.trans hDD
  have hw' : WOk ρ D' C := ⟨hw.C1, hw.one, hw.symm, hw.tri, hw.diag, hD0⟩
  have hXD : X ≤ D' := by linarith [hw.D0]
  have hwD : w ≤ D' := by linarith [hw.D0]
  -- smallness
  have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK
  have hsmε : 17 * C ^ 3 * ε ≤ 1 := by
    refine le_trans ?_ hsm
    have a1 : C ^ 3 ≤ C ^ 12 := pow_le_pow_right₀ hC1 (by norm_num)
    have a2 : 1 ≤ θ ^ 2 := one_le_pow₀ hθ1
    calc 17 * C ^ 3 * ε = 17 * C ^ 3 * 1 * 1 * ε := by ring
      _ ≤ 26112 * C ^ 12 * K ^ 5 * θ ^ 2 * (ε + δ) := by gcongr <;> linarith
  -- the kernels
  have m1 : Cls ρ D' (C * K) (sqM h₁) := by
    refine Cls.of_symm (by positivity) (fun i j => sqM_nn i j) (sqM_transpose hs₁)
      (fun i => (hr i).trans (le_mul_of_one_le_left hK0 hC1)) ?_
    refine (toQ fun i j => sqM_nn i j).trans ?_
    have a1 : wsum Q.tot (sqM h₁) ≤ X := wsum_mono hQ0 g1
    calc _ ≤ C * D' := mul_le_mul_of_nonneg_left (a1.trans hXD) hC0
      _ ≤ C * K * D' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0 hK) hD0
  obtain ⟨m3, md⟩ := two_cls hρ hw' hs₁ hs₂ hs₃ hN₁ hN₂ hN₃ he0 hy hy' hF hF' m1 he h0 hsmε
  have hvr : C / C⁻¹ = C ^ 2 := by field_simp
  have hlo : 0 < C⁻¹ := inv_pos.2 hCp
  set S := 4 * C ^ 3 * K * θ with hS
  have hS0 : 0 ≤ S := by positivity
  have hCS : C ≤ S := by
    have a1 : C ≤ C ^ 3 := le_self_pow₀ hC1 (by norm_num)
    calc C = 1 * C * 1 * 1 := by ring
      _ ≤ 4 * C ^ 3 * K * θ := by gcongr; norm_num
  -- the potentials
  have p1 : Cls ρ D' S P := by
    refine Cls.of_symm hS0 P0 (pot_symm hc.unit (sqM_transpose hs₁)) (fun i => ?_) ?_
    · refine (hc.pot_row hlo (fun i => (hv i).1) (fun i => (hv i).2) hr hK0 i).trans ?_
      rw [hvr]
      have a1 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC1 (by norm_num)
      calc θ * C ^ 2 * K = 1 * C ^ 2 * K * θ := by ring
        _ ≤ 4 * C ^ 3 * K * θ := by gcongr; norm_num
    · exact (toQ P0).trans (mul_le_mul hCS hXD X0 hS0)
  have p3 : Cls ρ D' S P' := by
    refine Cls.of_symm hS0 P0' (pot_symm hc'.unit (sqM_transpose hs₃)) (fun i => ?_) ?_
    · refine (hc'.pot_row hlo (fun i => (hv' i).1) (fun i => (hv' i).2) m3.row m3.K0 i).trans (le_of_eq ?_)
      rw [hvr, hS]; ring
    · exact hwD.trans (le_mul_of_one_le_left hD0 (hC1.trans hCS))
  -- the resolvents
  have one := Cls.one hw' (hD.trans hDD)
  have hSK : C + S * K ≤ 2 * (S * K) := by
    have : C ≤ S * K := hCS.trans (le_mul_of_one_le_right hS0 hK)
    linarith
  have rr : ∀ {M : Matrix V V ℝ} {c : V → ℝ}, IsUnit (1 - M * Matrix.diagonal c) → Cls ρ D' S (pot M c) → (∀ i, 0 ≤ c i) → (∀ i, c i ≤ K) →
      Cls ρ D' (2 * (S * K)) (res (M * Matrix.diagonal c)) := fun {M c} u hp c0 cK => by
    have a1 := (one.add (hp.mul_diag hρ0 c0 cK hK0)).mono hD0 hSK
    have a2 : res (M * Matrix.diagonal c) = 1 + pot M c * Matrix.diagonal c := by
      conv_lhs => rw [res_eq' u]
      rw [← Matrix.mul_assoc]; rfl
    rw [a2]; exact a1
  have r1 := rr hc.unit p1 hb hbK
  have r3 := rr hc'.unit p3 hb' hbK'
  -- the two terms
  have T1 := (r3.mul hw' md).mul hw' (r1.transpose hw.symm)
  have T2 : Cls ρ D' (2 * C * (S * δ) * S) (P' * Matrix.diagonal (fun i => |b' i - b i|) * P) :=
    (p3.mul_diag hρ0 (fun i => abs_nonneg _) hδ hδ0).mul hw' p1
  have T := T1.add T2
  set κ := 2 * C * (2 * C * (2 * (S * K)) * (51 * C ^ 3 * ε * (C * K))) * (2 * (S * K)) + 2 * C * (S * δ) * S with hκ
  have hκle : κ ≤ 13056 * C ^ 12 * K ^ 5 * θ ^ 2 * (ε + δ) := by
    have e1 : κ = 13056 * C ^ 12 * K ^ 5 * θ ^ 2 * ε + 32 * C ^ 7 * K ^ 2 * θ ^ 2 * δ := by rw [hκ, hS]; ring
    have a1 : 32 * C ^ 7 * K ^ 2 * θ ^ 2 * δ ≤ 13056 * C ^ 12 * K ^ 5 * θ ^ 2 * δ := by
      gcongr <;> first | exact hC1 | exact hK | norm_num
    rw [e1, mul_add]; linarith
  have hdiff : ∀ i j, |P' i j - P i j| ≤ (res (sqM h₃ * Matrix.diagonal b') * dK (sqM h₁) (sqM h₃) * (res (sqM h₁ * Matrix.diagonal b))ᵀ +
      P' * Matrix.diagonal (fun i => |b' i - b i|) * P) i j := fun i j => by
    have e1 := congrFun (congrFun (pot_two (sqM_transpose hs₁) hc.unit hc'.unit) i) j
    rw [Matrix.sub_apply, Matrix.add_apply] at e1
    rw [Matrix.add_apply, hP', hP, e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul, Matrix.transpose_apply, abs_of_nonneg (r1.nn j k), Matrix.mul_apply, Matrix.mul_apply]
      refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)) (r1.nn j k)
      rw [abs_mul, abs_of_nonneg (r3.nn i l)]
      exact le_rfl
    · rw [Matrix.diagonal_sub, Matrix.mul_apply, Matrix.mul_apply]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, abs_mul, abs_mul]
      have a1 : |pot (sqM h₃) b' i k| = P' i k := abs_of_nonneg (P0' i k)
      have a2 : |pot (sqM h₁) b k j| = P k j := abs_of_nonneg (P0 k j)
      rw [a1, a2]
  -- absorption
  have hκ2 : κ ≤ 1 / 2 := by linarith
  have w1 : w ≤ C * X + κ * D' := by
    have a1 : w ≤ wsum ρ P + κ * D' := by
      refine le_trans ?_ (add_le_add le_rfl T.wt)
      rw [hwd]; unfold wsum
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hρ0 i j)
      linarith [(le_abs_self _).trans (hdiff i j)]
    exact a1.trans (add_le_add (toQ P0) le_rfl)
  have hD'le : D' ≤ 4 * C * (X + D) := by
    have a1 := mul_le_mul_of_nonneg_right hκ2 hD0
    have a2 : D ≤ C * D := le_mul_of_one_le_left hw.D0 hC1
    have a3 : X ≤ C * X := le_mul_of_one_le_left X0 hC1
    have a4 : w ≤ 2 * (C * X) + D + X := by linarith
    linarith
  have fin := tot_change hQ hC0 T hdiff
  refine fin.trans (add_le_add le_rfl ?_)
  have hXD0 : 0 ≤ X + D := add_nonneg X0 hw.D0
  calc C * (κ * D') ≤ C * (13056 * C ^ 12 * K ^ 5 * θ ^ 2 * (ε + δ) * (4 * C * (X + D))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hκle hD'le hD0 (by positivity)) hC0
    _ = _ := by ring

end

end Anderson3D.Msd
