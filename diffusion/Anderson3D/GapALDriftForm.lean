import Anderson3D.GapALDrift
import Anderson3D.GapALCascMain

/-!
# Part A, channel `L`: forms of the averaged cascade errors

* `linForm_le`: the form of `P_a P_b (-2 Re(conj T_ab (T M T)_ab))` for a matrix `M` dominated by a
  nonnegative kernel `N` with small row and column sums. It uses the edge sum of `f` and the
  differences of `f` over the support of `N`, and no cancellation in `M`.
* `psi_form_le`, `bdry_lin_form_le`, `bdry_quad_form_le`: the remaining parts of one cascade, by the
  local energy.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.GapAL
open AndersonTools

noncomputable section

/-- Weighted Cauchy inequality for a matrix dominated by a kernel. -/
lemma amgm_kernel_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {N : β → γ → ℝ}
    {M : β → γ → ℂ} (hMN : ∀ b c, ‖M b c‖ ≤ N b c) {κ τ : ℝ} (hcol : ∀ c, ∑ b, N b c ≤ κ)
    (hτ : 0 < τ) (x : α → β → γ → ℂ) (z : α → γ → ℂ) :
    ‖∑ a, ∑ b, ∑ c, x a b c * M b c * z a c‖ ≤
      τ / 2 * ∑ a, ∑ b, ∑ c, N b c * ‖x a b c‖ ^ 2 + κ / (2 * τ) * ∑ a, ∑ c, ‖z a c‖ ^ 2 := by
  have hN : ∀ b c, 0 ≤ N b c := fun b c => (norm_nonneg _).trans (hMN b c)
  have h1 : ∀ a b c, ‖x a b c * M b c * z a c‖ ≤
      τ / 2 * (N b c * ‖x a b c‖ ^ 2) + 1 / (2 * τ) * (N b c * ‖z a c‖ ^ 2) := fun a b c => by
    rw [norm_mul, norm_mul]
    have h2 : ‖x a b c‖ * ‖z a c‖ ≤ τ / 2 * ‖x a b c‖ ^ 2 + 1 / (2 * τ) * ‖z a c‖ ^ 2 := by
      have h3 : τ / 2 * ‖x a b c‖ ^ 2 + 1 / (2 * τ) * ‖z a c‖ ^ 2 - ‖x a b c‖ * ‖z a c‖ =
          (τ * ‖x a b c‖ - ‖z a c‖) ^ 2 / (2 * τ) := by field_simp; ring
      have h4 : 0 ≤ (τ * ‖x a b c‖ - ‖z a c‖) ^ 2 / (2 * τ) := by positivity
      linarith
    calc ‖x a b c‖ * ‖M b c‖ * ‖z a c‖ = ‖M b c‖ * (‖x a b c‖ * ‖z a c‖) := by ring
      _ ≤ N b c * (τ / 2 * ‖x a b c‖ ^ 2 + 1 / (2 * τ) * ‖z a c‖ ^ 2) :=
          mul_le_mul (hMN b c) h2 (by positivity) (hN b c)
      _ = _ := by ring
  have h5 : ‖∑ a, ∑ b, ∑ c, x a b c * M b c * z a c‖ ≤
      ∑ a, ∑ b, ∑ c, (τ / 2 * (N b c * ‖x a b c‖ ^ 2) + 1 / (2 * τ) * (N b c * ‖z a c‖ ^ 2)) :=
    norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => norm_sum_le_of_le _ fun c _ => h1 a b c
  refine h5.trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h6 : ∑ a, ∑ b, ∑ c, N b c * ‖z a c‖ ^ 2 ≤ κ * ∑ a, ∑ c, ‖z a c‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol c) (sq_nonneg _)
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 1 / (2 * τ))
  have h8 : 1 / (2 * τ) * (κ * ∑ a, ∑ c, ‖z a c‖ ^ 2) = κ / (2 * τ) * ∑ a, ∑ c, ‖z a c‖ ^ 2 := by
    ring
  linarith

section Abstract

variable {D : ℕ} {T0 : Matrix (Fin D) (Fin D) ℂ} {P0 : Fin D → ℝ} {Pm A R : ℝ}

/-- Edge weights with the port factors. -/
private def eW (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (f : Fin D → ℂ) (a b : Fin D) : ℂ :=
  star (f a - f b) * star (T0 a b) * ((P0 a * P0 b : ℝ) : ℂ)

/-- Weight of the linear part. -/
def linW (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (M : Matrix (Fin D) (Fin D) ℂ)
    (a b : Fin D) : ℝ :=
  P0 a * P0 b * (-2 * (star (T0 a b) * ∑ q, ∑ q', T0 a q * M q q' * T0 q' b).re)

private lemma eW_sq_le (h : PortBd T0 P0 Pm A R) (f : Fin D → ℂ) (a b : Fin D) :
    ‖eW T0 P0 f a b‖ ^ 2 ≤ (Pm ^ 2) ^ 2 * (‖T0 a b‖ ^ 2 * ‖f a - f b‖ ^ 2) := by
  have hPP : P0 a * P0 b ≤ Pm ^ 2 := by
    rw [sq]; exact mul_le_mul (h.P_le a) (h.P_le b) (h.P_nn b) h.Pm_nn
  have hPP0 : 0 ≤ P0 a * P0 b := mul_nonneg (h.P_nn a) (h.P_nn b)
  unfold eW
  rw [norm_mul, norm_mul, norm_star, norm_star, Complex.norm_real, Real.norm_of_nonneg hPP0]
  calc _ = (P0 a * P0 b) ^ 2 * (‖T0 a b‖ ^ 2 * ‖f a - f b‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hPP0 hPP 2) (by positivity)

private lemma opsq {M : Matrix (Fin D) (Fin D) ℂ} {C : ℝ} (hM : Traces.OpNormLe M C)
    (x : Fin D → ℂ) : ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖x i‖ ^ 2 :=
  (Traces.opNormLe_iff_sq _ hM.1).mp hM x

/-- **Form of the averaged linear part.** -/
theorem linForm_le (h : PortBd T0 P0 Pm A R) (hPm : 0 < Pm) {τ κ : ℝ} (hτ : 0 < τ)
    (hop : Traces.OpNormLe T0 τ) {M : Matrix (Fin D) (Fin D) ℂ} {N : Fin D → Fin D → ℝ}
    (hMN : ∀ q q', ‖M q q'‖ ≤ N q q') (hcol : ∀ q', ∑ q, N q q' ≤ κ)
    (hrow : ∀ q, ∑ q', N q q' ≤ κ) (f : Fin D → ℂ) :
    |∑ a, ∑ b, linW T0 P0 M a b * ‖f a - f b‖ ^ 2| ≤
      Pm ^ 2 * τ * (6 * κ * edgeSum T0 f + R * ∑ q, ∑ q', N q q' * ‖f q - f q'‖ ^ 2) := by
  have hN : ∀ q q', 0 ≤ N q q' := fun q q' => (norm_nonneg _).trans (hMN q q')
  set e := eW T0 P0 f with he
  set E := edgeSum T0 f with hE
  set ND := ∑ q, ∑ q', N q q' * ‖f q - f q'‖ ^ 2 with hND
  set θ := Pm ^ 2 * τ with hθ
  have hθ0 : 0 < θ := by positivity
  have hE0 : 0 ≤ E := edgeSum_nonneg _ _
  by_cases hD : Nonempty (Fin D)
  swap
  · have : IsEmpty (Fin D) := not_nonempty_iff.mp hD
    simp [hE, hND, edgeSum]
  have hκ : 0 ≤ κ := (Finset.sum_nonneg fun q _ => hN q hD.some).trans (hcol hD.some)
  let Z : Fin D → Fin D → ℂ := fun a q' => ∑ b, e a b * T0 q' b
  let Z' : Fin D → Fin D → ℂ := fun b q => ∑ a, e a b * T0 a q
  have heE : ∑ a, ∑ b, ‖e a b‖ ^ 2 ≤ (Pm ^ 2) ^ 2 * E := by
    rw [hE]; unfold edgeSum; simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => eW_sq_le h f a b
  have hZ : ∑ a, ∑ q', ‖Z a q'‖ ^ 2 ≤ θ ^ 2 * E := by
    have h1 : ∀ a, ∑ q', ‖Z a q'‖ ^ 2 ≤ τ ^ 2 * ∑ b, ‖e a b‖ ^ 2 := fun a => by
      refine le_trans (le_of_eq ?_) (opsq hop (e a))
      refine Finset.sum_congr rfl fun q' _ => ?_
      congr 2
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left heE (sq_nonneg τ)).trans_eq ?_
    rw [hθ]; ring
  have hZ' : ∑ b, ∑ q, ‖Z' b q‖ ^ 2 ≤ θ ^ 2 * E := by
    have h1 : ∀ b, ∑ q, ‖Z' b q‖ ^ 2 ≤ τ ^ 2 * ∑ a, ‖e a b‖ ^ 2 := fun b => by
      refine le_trans (le_of_eq ?_) (opsq hop fun a => e a b)
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 2
      exact Finset.sum_congr rfl fun a _ => by rw [h.sym q a]; exact mul_comm _ _
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left heE (sq_nonneg τ)).trans_eq ?_
    rw [hθ]; ring
  let S1 : ℂ := ∑ a, ∑ q, ∑ q', ((f a - f q) * T0 a q) * M q q' * Z a q'
  let S2 : ℂ := ∑ a, ∑ q, ∑ q', ((f q - f q') * T0 a q) * M q q' * Z a q'
  let S3 : ℂ := ∑ b, ∑ q', ∑ q, ((f q' - f b) * T0 q' b) * M q q' * Z' b q
  have hsplit : ∑ a, ∑ b, e a b * (f a - f b) * ∑ q, ∑ q', T0 a q * M q q' * T0 q' b =
      S1 + S2 + S3 := by
    have e1 : S1 = ∑ a, ∑ b, ∑ q, ∑ q', e a b * (f a - f q) * (T0 a q * M q q' * T0 q' b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin D)))
        (f := fun b q => ∑ q', e a b * (f a - f q) * (T0 a q * M q q' * T0 q' b))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have e2 : S2 = ∑ a, ∑ b, ∑ q, ∑ q', e a b * (f q - f q') * (T0 a q * M q q' * T0 q' b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin D)))
        (f := fun b q => ∑ q', e a b * (f q - f q') * (T0 a q * M q q' * T0 q' b))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have e3 : S3 = ∑ a, ∑ b, ∑ q, ∑ q', e a b * (f q' - f b) * (T0 a q * M q q' * T0 q' b) := by
      rw [Finset.sum_comm (f := fun a b => ∑ q, ∑ q', e a b * (f q' - f b) * (T0 a q * M q q' * T0 q' b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_comm (f := fun a q => ∑ q', e a b * (f q' - f b) * (T0 a q * M q q' * T0 q' b))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e1, e2, e3]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring
  have hκθ : 0 ≤ κ / (2 * θ) := by positivity
  have hsimp : κ / (2 * θ) * (θ ^ 2 * E) = θ / 2 * (κ * E) := by field_simp
  have hS1 : ‖S1‖ ≤ θ * (κ * E) := by
    refine (amgm_kernel_le hMN hcol hθ0 (fun a q _ => (f a - f q) * T0 a q) Z).trans ?_
    have h1 : ∑ a, ∑ q, ∑ q', N q q' * ‖(f a - f q) * T0 a q‖ ^ 2 ≤ κ * E := by
      rw [hE]; unfold edgeSum; simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q _ => ?_
      rw [← Finset.sum_mul, norm_mul, mul_pow, mul_comm (‖f a - f q‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hrow q) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ / 2)
    have h3 := mul_le_mul_of_nonneg_left hZ hκθ
    rw [hsimp] at h3
    linarith
  have hS2 : ‖S2‖ ≤ θ / 2 * (R * ND) + θ / 2 * (κ * E) := by
    refine (amgm_kernel_le hMN hcol hθ0 (fun a q q' => (f q - f q') * T0 a q) Z).trans ?_
    have h1 : ∑ a, ∑ q, ∑ q', N q q' * ‖(f q - f q') * T0 a q‖ ^ 2 ≤ R * ND := by
      rw [Finset.sum_comm, hND, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have h2 : ∀ a, ∑ q', N q q' * ‖(f q - f q') * T0 a q‖ ^ 2 =
          ‖T0 a q‖ ^ 2 * ∑ q', N q q' * ‖f q - f q'‖ ^ 2 := fun a => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q' _ => by rw [norm_mul]; ring
      rw [Finset.sum_congr rfl fun a _ => h2 a, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h.col q)
        (Finset.sum_nonneg fun q' _ => mul_nonneg (hN q q') (sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ / 2)
    have h3 := mul_le_mul_of_nonneg_left hZ hκθ
    rw [hsimp] at h3
    linarith
  have hS3 : ‖S3‖ ≤ θ * (κ * E) := by
    refine (amgm_kernel_le (M := fun q' q => M q q') (N := fun q' q => N q q')
      (fun q' q => hMN q q') hrow hθ0 (fun b q' _ => (f q' - f b) * T0 q' b) Z').trans ?_
    have h1 : ∑ b, ∑ q', ∑ q, N q q' * ‖(f q' - f b) * T0 q' b‖ ^ 2 ≤ κ * E := by
      rw [hE]; unfold edgeSum; simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun q' _ => Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.sum_mul, norm_mul, mul_pow, mul_comm (‖f q' - f b‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hcol q') (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ / 2)
    have h3 := mul_le_mul_of_nonneg_left hZ' hκθ
    rw [hsimp] at h3
    linarith
  have hre : ∑ a, ∑ b, linW T0 P0 M a b * ‖f a - f b‖ ^ 2 = -2 * (S1 + S2 + S3).re := by
    rw [← hsplit]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    set X := ∑ q, ∑ q', T0 a q * M q q' * T0 q' b with hX
    have h1 : e a b * (f a - f b) * X =
        ((P0 a * P0 b * ‖f a - f b‖ ^ 2 : ℝ) : ℂ) * (star (T0 a b) * X) := by
      have h2 : star (f a - f b) * (f a - f b) = ((‖f a - f b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [he]; unfold eW
      calc _ = (star (f a - f b) * (f a - f b)) * ((P0 a * P0 b : ℝ) : ℂ) * (star (T0 a b) * X) := by
            ring
        _ = _ := by rw [h2]; push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
    unfold linW
    rw [← hX]; ring
  rw [hre, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  have h1 : |(S1 + S2 + S3).re| ≤ ‖S1‖ + ‖S2‖ + ‖S3‖ :=
    (Complex.abs_re_le_norm _).trans (norm_add₃_le)
  have h2 : 0 ≤ θ * (κ * E) := by positivity
  linarith

/-! ### Kernels of the remaining parts -/

/-- One-norm over the deleted ports. -/
def vPhi (T0 : Matrix (Fin D) (Fin D) ℂ) (V : Finset (Fin D)) (a : Fin D) : ℝ := ∑ q ∈ V, ‖T0 a q‖

/-- Square norm over the deleted ports. -/
def vPsi (T0 : Matrix (Fin D) (Fin D) ℂ) (V : Finset (Fin D)) (a : Fin D) : ℝ := ∑ q ∈ V, ‖T0 a q‖ ^ 2

lemma vPhi_nonneg (V : Finset (Fin D)) (a : Fin D) : 0 ≤ vPhi T0 V a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma vPsi_nonneg (V : Finset (Fin D)) (a : Fin D) : 0 ≤ vPsi T0 V a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vPhi_sq_le (V : Finset (Fin D)) (a : Fin D) : vPhi T0 V a ^ 2 ≤ V.card * vPsi T0 V a := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ)) (fun q => ‖T0 a q‖)
  simpa [vPhi, vPsi] using h

/-- Local energy over `V`. -/
abbrev locB (T0 : Matrix (Fin D) (Fin D) ℂ) (V : Finset (Fin D)) (f : Fin D → ℂ) : ℝ :=
  TrialUpdates.localEnergyB (TrialUpdates.entryF T0) V f

private lemma locB_eq (V : Finset (Fin D)) (f : Fin D → ℂ) :
    locB T0 V f = ∑ z ∈ V, edgeE T0 f z + ∑ z ∈ V, ∑ z' ∈ V, ‖f z - f z'‖ ^ 2 := rfl

private lemma nsq3 (x y z : ℂ) : ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := x) (b := y) (c := z)) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

private lemma nsq2 (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Two-step sum through `q` and `q'`. -/
private lemma two_point_le (h : PortBd T0 P0 Pm A R) (f : Fin D → ℂ) (q q' : Fin D) :
    ∑ a, ∑ j, ‖T0 a q‖ ^ 2 * ‖T0 j q'‖ ^ 2 * ‖f a - f j‖ ^ 2 ≤
      3 * R * (edgeE T0 f q + edgeE T0 f q') + 3 * R ^ 2 * ‖f q - f q'‖ ^ 2 := by
  have hpt : ∀ a j, ‖T0 a q‖ ^ 2 * ‖T0 j q'‖ ^ 2 * ‖f a - f j‖ ^ 2 ≤
      3 * ((‖T0 a q‖ ^ 2 * ‖f a - f q‖ ^ 2) * ‖T0 j q'‖ ^ 2) +
        3 * (‖T0 a q‖ ^ 2 * (‖T0 j q'‖ ^ 2 * ‖f j - f q'‖ ^ 2)) +
        3 * ‖f q - f q'‖ ^ 2 * (‖T0 a q‖ ^ 2 * ‖T0 j q'‖ ^ 2) := fun a j => by
    have h1 := nsq3 (f a - f q) (f q - f q') (f q' - f j)
    rw [show f a - f q + (f q - f q') + (f q' - f j) = f a - f j by ring, norm_sub_rev (f q') (f j)] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => hpt a j).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hq := h.col q
  have hq' := h.col q'
  have h0 : 0 ≤ ∑ a, ‖T0 a q‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0' : 0 ≤ ∑ a, ‖T0 a q'‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e1 : (∑ a, ‖T0 a q‖ ^ 2 * ‖f a - f q‖ ^ 2) * ∑ j, ‖T0 j q'‖ ^ 2 ≤ edgeE T0 f q * R :=
    mul_le_mul_of_nonneg_left hq' (edgeE_nonneg _ _ _)
  have e2 : (∑ a, ‖T0 a q‖ ^ 2) * ∑ j, ‖T0 j q'‖ ^ 2 * ‖f j - f q'‖ ^ 2 ≤ R * edgeE T0 f q' :=
    mul_le_mul_of_nonneg_right hq (edgeE_nonneg _ _ _)
  have e3 := mul_le_mul_of_nonneg_left (mul_le_mul hq hq' h0' h.R_nn)
    (by positivity : 0 ≤ 3 * ‖f q - f q'‖ ^ 2)
  have e4 : 3 * ‖f q - f q'‖ ^ 2 * (R * R) = 3 * R ^ 2 * ‖f q - f q'‖ ^ 2 := by ring
  linarith

private lemma sum_VV_const (V : Finset (Fin D)) (e : Fin D → ℝ) :
    ∑ _q ∈ V, ∑ q' ∈ V, e q' = V.card * ∑ q' ∈ V, e q' := by
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Form of the square kernel. -/
lemma psi_form_le (h : PortBd T0 P0 Pm A R) (V : Finset (Fin D)) {n : ℝ} (hn : (V.card : ℝ) ≤ n)
    (hn1 : 1 ≤ n) (f : Fin D → ℂ) :
    ∑ a, ∑ j, vPsi T0 V a * vPsi T0 V j * ‖f a - f j‖ ^ 2 ≤
      n * (6 * R + 3 * R ^ 2) * locB T0 V f := by
  have h1 : ∑ a, ∑ j, vPsi T0 V a * vPsi T0 V j * ‖f a - f j‖ ^ 2 =
      ∑ q ∈ V, ∑ q' ∈ V, ∑ a, ∑ j, ‖T0 a q‖ ^ 2 * ‖T0 j q'‖ ^ 2 * ‖f a - f j‖ ^ 2 := by
    have e1 : ∀ a j, vPsi T0 V a * vPsi T0 V j * ‖f a - f j‖ ^ 2 =
        ∑ q ∈ V, ∑ q' ∈ V, ‖T0 a q‖ ^ 2 * ‖T0 j q'‖ ^ 2 * ‖f a - f j‖ ^ 2 := fun a j => by
      unfold vPsi; rw [Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_mul _ _ _
    simp only [e1]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  rw [h1]
  refine (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => two_point_le h f q q').trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_VV_const, Finset.sum_congr rfl fun q _ => Finset.sum_const (edgeE T0 f q), locB_eq]
  simp only [nsmul_eq_mul, ← Finset.mul_sum]
  set E := ∑ z ∈ V, edgeE T0 f z
  set G := ∑ z ∈ V, ∑ z' ∈ V, ‖f z - f z'‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun z _ => edgeE_nonneg _ _ _
  have hG : 0 ≤ G := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => sq_nonneg _
  have hR := h.R_nn
  have e1 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 6 * R * E)
  have e2 := mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ 3 * R ^ 2 * G)
  have e3 : 0 ≤ n * (6 * R * G) := by positivity
  have e4 : 0 ≤ n * (3 * R ^ 2 * E) := by positivity
  linarith

private lemma star_point_le (h : PortBd T0 P0 Pm A R) (f : Fin D → ℂ) (a q' : Fin D) :
    ∑ j, ‖T0 j q'‖ ^ 2 * ‖f a - f j‖ ^ 2 ≤ 2 * edgeE T0 f q' + 2 * R * ‖f a - f q'‖ ^ 2 := by
  have hpt : ∀ j, ‖T0 j q'‖ ^ 2 * ‖f a - f j‖ ^ 2 ≤
      2 * (‖T0 j q'‖ ^ 2 * ‖f j - f q'‖ ^ 2) + 2 * ‖f a - f q'‖ ^ 2 * ‖T0 j q'‖ ^ 2 := fun j => by
    have h1 := nsq2 (f a - f q') (f q' - f j)
    rw [show f a - f q' + (f q' - f j) = f a - f j by ring, norm_sub_rev (f q') (f j)] at h1
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun j _ => hpt j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (h.col q') (by positivity : 0 ≤ 2 * ‖f a - f q'‖ ^ 2)
  unfold edgeE
  linarith

open Classical in
private lemma bdry_sym_le (V : Finset (Fin D)) (K : Fin D → Fin D → ℝ) (hK : ∀ a j, 0 ≤ K a j)
    (hs : ∀ a j, K j a = K a j) (f : Fin D → ℂ) :
    ∑ a, ∑ j, (if a ∈ V ∨ j ∈ V then K a j else 0) * ‖f a - f j‖ ^ 2 ≤
      2 * ∑ a ∈ V, ∑ j, K a j * ‖f a - f j‖ ^ 2 := by
  have h0 : ∀ a j, 0 ≤ K a j * ‖f a - f j‖ ^ 2 := fun a j => mul_nonneg (hK a j) (sq_nonneg _)
  have h1 : ∀ a j, (if a ∈ V ∨ j ∈ V then K a j else 0) * ‖f a - f j‖ ^ 2 ≤
      (if a ∈ V then K a j * ‖f a - f j‖ ^ 2 else 0) + (if j ∈ V then K a j * ‖f a - f j‖ ^ 2 else 0) :=
    fun a j => by
      have := h0 a j
      by_cases ha : a ∈ V <;> by_cases hj : j ∈ V <;> simp [ha, hj]
      exact this
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => h1 a j).trans ?_
  simp only [Finset.sum_add_distrib]
  have h2 : ∑ a, ∑ j, (if a ∈ V then K a j * ‖f a - f j‖ ^ 2 else 0) =
      ∑ a ∈ V, ∑ j, K a j * ‖f a - f j‖ ^ 2 := by
    have e : ∀ a, ∑ j, (if a ∈ V then K a j * ‖f a - f j‖ ^ 2 else 0) =
        if a ∈ V then ∑ j, K a j * ‖f a - f j‖ ^ 2 else 0 := fun a => by split_ifs <;> simp
    simp only [e, Finset.sum_ite_mem, Finset.univ_inter]
  have h3 : ∑ a, ∑ j, (if j ∈ V then K a j * ‖f a - f j‖ ^ 2 else 0) =
      ∑ a ∈ V, ∑ j, K a j * ‖f a - f j‖ ^ 2 := by
    rw [Finset.sum_comm, ← h2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs, norm_sub_rev]
  rw [h2, h3]; linarith

open Classical in
/-- Form of the square kernel with an end in `V`. -/
lemma bdry_quad_form_le (h : PortBd T0 P0 Pm A R) (V : Finset (Fin D)) {n : ℝ}
    (hn : (V.card : ℝ) ≤ n) (hn1 : 1 ≤ n) (f : Fin D → ℂ) :
    ∑ a, ∑ j, (if a ∈ V ∨ j ∈ V then vPsi T0 V a * vPsi T0 V j else 0) * ‖f a - f j‖ ^ 2 ≤
      n ^ 2 * (A * (4 + 4 * R)) * locB T0 V f := by
  have hR := h.R_nn
  have hA := h.A_nn
  refine (bdry_sym_le V (fun a j => vPsi T0 V a * vPsi T0 V j)
    (fun a j => mul_nonneg (vPsi_nonneg V a) (vPsi_nonneg V j)) (fun a j => mul_comm _ _) f).trans ?_
  have h1 : ∀ a, ∑ j, vPsi T0 V a * vPsi T0 V j * ‖f a - f j‖ ^ 2 ≤
      n * A * (2 * ∑ q' ∈ V, edgeE T0 f q' + 2 * R * ∑ q' ∈ V, ‖f a - f q'‖ ^ 2) := fun a => by
    have e1 : ∑ j, vPsi T0 V a * vPsi T0 V j * ‖f a - f j‖ ^ 2 =
        vPsi T0 V a * ∑ q' ∈ V, ∑ j, ‖T0 j q'‖ ^ 2 * ‖f a - f j‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc]; congr 1
      unfold vPsi; rw [Finset.sum_mul]
    have e2 : vPsi T0 V a ≤ n * A := by
      refine (Finset.sum_le_card_nsmul V _ A fun q _ => h.ent a q).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hn hA
    have e3 := Finset.sum_le_sum fun q' (_ : q' ∈ V) => star_point_le h f a q'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e3
    rw [e1]
    exact mul_le_mul e2 e3 (Finset.sum_nonneg fun q' _ => Finset.sum_nonneg fun j _ => by positivity)
      (by positivity)
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ V) => h1 a
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2
  rw [locB_eq]
  set E := ∑ z ∈ V, edgeE T0 f z
  set G := ∑ z ∈ V, ∑ z' ∈ V, ‖f z - f z'‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun z _ => edgeE_nonneg _ _ _
  have hG : 0 ≤ G := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => sq_nonneg _
  have e1 : (V.card : ℝ) * (2 * E) + 2 * R * G ≤ n * (2 * E + 2 * R * G) := by
    have a1 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 * E)
    have a2 := mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ 2 * R * G)
    linarith
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ n * A)
  have e3 : 0 ≤ n ^ 2 * A * (4 * G + 4 * R * E) := by positivity
  linarith

open Classical in
/-- Form of the linear kernel with an end in `V`. -/
lemma bdry_lin_form_le (h : PortBd T0 P0 Pm A R) (V : Finset (Fin D)) {n : ℝ}
    (hn : (V.card : ℝ) ≤ n) (hn1 : 1 ≤ n) (f : Fin D → ℂ) :
    ∑ a, ∑ j, (if a ∈ V ∨ j ∈ V then ‖T0 a j‖ * (vPhi T0 V a * vPhi T0 V j) else 0) *
        ‖f a - f j‖ ^ 2 ≤ n ^ 2 * (Real.sqrt A * (4 + 2 * R)) * locB T0 V f := by
  have hR := h.R_nn
  have hsA := Real.sqrt_nonneg A
  refine (bdry_sym_le V (fun a j => ‖T0 a j‖ * (vPhi T0 V a * vPhi T0 V j))
    (fun a j => mul_nonneg (norm_nonneg _) (mul_nonneg (vPhi_nonneg V a) (vPhi_nonneg V j)))
    (fun a j => by rw [h.sym a j, mul_comm (vPhi T0 V a)]) f).trans ?_
  have hfin : ∀ a, ∑ j, ‖T0 a j‖ ^ 2 * ‖f a - f j‖ ^ 2 = edgeE T0 f a := fun a =>
    Finset.sum_congr rfl fun j _ => by rw [h.sym j a, norm_sub_rev]
  have h1 : ∀ a, ∑ j, ‖T0 a j‖ * (vPhi T0 V a * vPhi T0 V j) * ‖f a - f j‖ ^ 2 ≤
      n * Real.sqrt A * (n * edgeE T0 f a + ∑ q' ∈ V, edgeE T0 f q' +
        R * ∑ q' ∈ V, ‖f a - f q'‖ ^ 2) := fun a => by
    have e0 : ∀ j, ‖T0 a j‖ * vPhi T0 V j * ‖f a - f j‖ ^ 2 =
        ∑ q' ∈ V, ‖T0 a j‖ * ‖T0 j q'‖ * ‖f a - f j‖ ^ 2 := fun j => by
      unfold vPhi; rw [Finset.mul_sum, Finset.sum_mul]
    have e1 : ∑ j, ‖T0 a j‖ * (vPhi T0 V a * vPhi T0 V j) * ‖f a - f j‖ ^ 2 =
        vPhi T0 V a * ∑ q' ∈ V, ∑ j, ‖T0 a j‖ * ‖T0 j q'‖ * ‖f a - f j‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← e0]; ring
    have e2 : vPhi T0 V a ≤ n * Real.sqrt A := by
      refine (Finset.sum_le_card_nsmul V _ (Real.sqrt A)
        fun q _ => Real.le_sqrt_of_sq_le (h.ent a q)).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hn hsA
    have e3 : ∀ q', ∑ j, ‖T0 a j‖ * ‖T0 j q'‖ * ‖f a - f j‖ ^ 2 ≤
        edgeE T0 f a + (edgeE T0 f q' + R * ‖f a - f q'‖ ^ 2) := fun q' => by
      have a1 : ∀ j, ‖T0 a j‖ * ‖T0 j q'‖ * ‖f a - f j‖ ^ 2 ≤
          1 / 2 * (‖T0 a j‖ ^ 2 * ‖f a - f j‖ ^ 2) + 1 / 2 * (‖T0 j q'‖ ^ 2 * ‖f a - f j‖ ^ 2) :=
        fun j => by nlinarith [mul_nonneg (sq_nonneg (‖T0 a j‖ - ‖T0 j q'‖)) (sq_nonneg ‖f a - f j‖)]
      refine (Finset.sum_le_sum fun j _ => a1 j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfin]
      have a2 := star_point_le h f a q'
      have a3 := edgeE_nonneg T0 f a
      linarith
    have e4 := Finset.sum_le_sum fun q' (_ : q' ∈ V) => e3 q'
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul] at e4
    have e5 := mul_le_mul_of_nonneg_right hn (edgeE_nonneg T0 f a)
    rw [e1]
    exact mul_le_mul e2 (by linarith) (Finset.sum_nonneg fun q' _ => Finset.sum_nonneg fun j _ => by
      positivity) (by positivity)
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ V) => h1 a
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  rw [locB_eq]
  set E := ∑ z ∈ V, edgeE T0 f z
  set G := ∑ z ∈ V, ∑ z' ∈ V, ‖f z - f z'‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun z _ => edgeE_nonneg _ _ _
  have hG : 0 ≤ G := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => sq_nonneg _
  have e1 : n * E + (V.card : ℝ) * E + R * G ≤ n * (2 * E + R * G) := by
    have a1 := mul_le_mul_of_nonneg_right hn hE
    have a2 := mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ R * G)
    linarith
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ n * Real.sqrt A)
  have e3 : 0 ≤ n ^ 2 * Real.sqrt A * (4 * G + 2 * R * E) := by positivity
  linarith

/-- Three-factor sum through `V`. -/
private lemma tri_norm_le {V : Finset (Fin D)} {M : Matrix (Fin D) (Fin D) ℂ} {ξ : ℝ}
    (hsym : ∀ a b, T0 b a = T0 a b) (hs : ∀ q q', (q ∉ V ∨ q' ∉ V) → M q q' = 0)
    (hM : ∀ q q', ‖M q q'‖ ≤ ξ) (a j : Fin D) :
    ‖∑ q, ∑ q', T0 a q * M q q' * T0 q' j‖ ≤ ξ * (vPhi T0 V a * vPhi T0 V j) := by
  have h1 : ∑ q, ∑ q', T0 a q * M q q' * T0 q' j =
      ∑ q ∈ V, ∑ q' ∈ V, T0 a q * M q q' * T0 q' j := by
    rw [← Finset.sum_subset (Finset.subset_univ V) fun q _ hq => Finset.sum_eq_zero fun q' _ => by
      rw [hs q q' (Or.inl hq)]; ring]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (Finset.sum_subset (Finset.subset_univ V) fun q' _ hq' => by
      rw [hs q q' (Or.inr hq')]; ring).symm
  rw [h1]
  unfold vPhi
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun q _ => ?_
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun q' _ => ?_
  rw [norm_mul, norm_mul, hsym j q']
  calc _ = ‖M q q'‖ * (‖T0 a q‖ * ‖T0 j q'‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM q q') (by positivity)

/-- Weight of a finished cascade, with an abstract Schur kernel. -/
def cascW (T0 : Matrix (Fin D) (Fin D) ℂ) (P0 : Fin D → ℝ) (S : Finset (Fin D))
    (M : Matrix (Fin D) (Fin D) ℂ) (Q : Fin D → Fin D → ℝ) (a j : Fin D) : ℝ :=
  if a ∈ S ∧ j ∈ S then linW T0 P0 M a j +
    P0 a * P0 j * ‖∑ q, ∑ q', T0 a q * M q q' * T0 q' j‖ ^ 2 + Q a j else 0

/-- Coefficient matrix minus the single slot. -/
def dM (M : Matrix (Fin D) (Fin D) ℂ) (p : Fin D) (c : ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  fun q q' => M q q' - if q = p ∧ q' = p then c else 0

open Classical in
/-- **One cascade minus its single slot**, pointwise. -/
theorem cascW_err_le (h : PortBd T0 P0 Pm A R) {V S : Finset (Fin D)} {p : Fin D} (hpV : p ∈ V)
    (hSV : ∀ a ∈ S, a ∉ V) (hS : ∀ a j, T0 a j ≠ 0 → a ∉ S → a ∈ V)
    {M : Matrix (Fin D) (Fin D) ℂ} (hs : ∀ q q', (q ∉ V ∨ q' ∉ V) → M q q' = 0) {c : ℂ}
    {ζ η k d0 n : ℝ} (hc : ‖c‖ ≤ ζ) (hη : ∀ q q', ‖dM M p c q q'‖ ≤ η)
    (hη2 : η ≤ 2 * ζ) (hd0 : |d0| ≤ 2) {Q : Fin D → Fin D → ℝ} (hk : 0 ≤ k)
    (hQ : ∀ a j, |Q a j| ≤ k * (vPsi T0 V a * vPsi T0 V j)) (hn : (V.card : ℝ) ≤ n) (a j : Fin D) :
    |cascW T0 P0 S M Q a j - slotW T0 P0 p c (‖c‖ ^ 2 - d0) a j - linW T0 P0 (dM M p c) a j| ≤
      6 * Pm ^ 2 * ζ * (if a ∈ V ∨ j ∈ V then ‖T0 a j‖ * (vPhi T0 V a * vPhi T0 V j) else 0) +
      Pm ^ 2 * ζ ^ 2 * (if a ∈ V ∨ j ∈ V then vPsi T0 V a * vPsi T0 V j else 0) +
      (Pm ^ 2 * (n ^ 2 * (η ^ 2 + 2 * ζ * η) + 2) + k) * (vPsi T0 V a * vPsi T0 V j) := by
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans hc
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη p p)
  have hn0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have hPP : P0 a * P0 j ≤ Pm ^ 2 := by
    rw [sq]; exact mul_le_mul (h.P_le a) (h.P_le j) (h.P_nn j) h.Pm_nn
  have hPP0 : 0 ≤ P0 a * P0 j := mul_nonneg (h.P_nn a) (h.P_nn j)
  set Φ := vPhi T0 V a * vPhi T0 V j with hΦ
  set Ψ := vPsi T0 V a * vPsi T0 V j with hΨ
  have hΦ0 : 0 ≤ Φ := mul_nonneg (vPhi_nonneg V a) (vPhi_nonneg V j)
  have hΨ0 : 0 ≤ Ψ := mul_nonneg (vPsi_nonneg V a) (vPsi_nonneg V j)
  have hΦΨ : Φ ^ 2 ≤ n ^ 2 * Ψ := by
    have h1 : ∀ a, vPhi T0 V a ^ 2 ≤ n * vPsi T0 V a := fun a =>
      (vPhi_sq_le V a).trans (mul_le_mul_of_nonneg_right hn (vPsi_nonneg V a))
    rw [hΦ, mul_pow]
    refine (mul_le_mul (h1 a) (h1 j) (sq_nonneg _) (mul_nonneg hn0 (vPsi_nonneg V a))).trans_eq ?_
    rw [hΨ]; ring
  have hF : ‖T0 a p‖ ^ 2 * ‖T0 p j‖ ^ 2 ≤ Ψ := by
    rw [h.sym j p, hΨ]
    exact mul_le_mul (Finset.single_le_sum (f := fun q => ‖T0 a q‖ ^ 2) (fun _ _ => sq_nonneg _) hpV)
      (Finset.single_le_sum (f := fun q => ‖T0 j q‖ ^ 2) (fun _ _ => sq_nonneg _) hpV)
      (sq_nonneg _) (vPsi_nonneg V a)
  have hT2 : ‖T0 a p‖ * ‖T0 p j‖ ≤ Φ := by
    rw [h.sym j p, hΦ]
    exact mul_le_mul (Finset.single_le_sum (f := fun q => ‖T0 a q‖) (fun _ _ => norm_nonneg _) hpV)
      (Finset.single_le_sum (f := fun q => ‖T0 j q‖) (fun _ _ => norm_nonneg _) hpV)
      (norm_nonneg _) (vPhi_nonneg V a)
  have hds : ∀ q q', (q ∉ V ∨ q' ∉ V) → dM M p c q q' = 0 := fun q q' hq => by
    unfold dM
    rw [hs q q' hq, ite_eq_right, sub_zero]
    rintro ⟨rfl, rfl⟩
    rcases hq with hq | hq <;> exact hq hpV
  set Sc := ∑ q, ∑ q', T0 a q * M q q' * T0 q' j with hSc
  set Er := ∑ q, ∑ q', T0 a q * dM M p c q q' * T0 q' j with hEr
  have hErb : ‖Er‖ ≤ η * Φ := tri_norm_le h.sym hds hη a j
  have hEreq : Sc = c * (T0 a p * T0 p j) + Er := by
    have h1 : ∑ q, ∑ q', T0 a q * (if q = p ∧ q' = p then c else 0) * T0 q' j =
        c * (T0 a p * T0 p j) := by
      rw [Finset.sum_eq_single p, Finset.sum_eq_single p]
      · simp only [and_self, ite_true]; ring
      · intro q' _ hq'; simp [hq']
      · intro hp; exact absurd (Finset.mem_univ _) hp
      · intro q _ hq; simp [hq]
      · intro hp; exact absurd (Finset.mem_univ _) hp
    rw [← h1, hSc, hEr]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    unfold dM; ring
  have hlinD : linW T0 P0 (dM M p c) a j = P0 a * P0 j * (-2 * (star (T0 a j) * Er).re) := rfl
  have hKq : 0 ≤ Pm ^ 2 * (n ^ 2 * (η ^ 2 + 2 * ζ * η) + 2) + k := by positivity
  by_cases hab : a ∈ S ∧ j ∈ S
  · have hap : a ≠ p := fun e => hSV a hab.1 (e ▸ hpV)
    have hjp : j ≠ p := fun e => hSV j hab.2 (e ▸ hpV)
    have hW : cascW T0 P0 S M Q a j - slotW T0 P0 p c (‖c‖ ^ 2 - d0) a j -
        linW T0 P0 (dM M p c) a j =
        P0 a * P0 j * (‖Sc‖ ^ 2 - ‖c * (T0 a p * T0 p j)‖ ^ 2) +
          P0 a * P0 j * (d0 * (‖T0 a p‖ ^ 2 * ‖T0 p j‖ ^ 2)) + Q a j := by
      unfold cascW slotW
      rw [ite_eq_left hab, ite_eq_left ⟨hap, hjp⟩, hlinD, ← hSc]
      have h1 : linW T0 P0 M a j = P0 a * P0 j * (-2 * (star (T0 a j) * Sc).re) := rfl
      have h2 : (star (T0 a j) * Sc).re =
          (c * star (T0 a j) * T0 a p * T0 p j).re + (star (T0 a j) * Er).re := by
        rw [← Complex.add_re, hEreq]; congr 1; ring
      rw [h1, h2, norm_mul, norm_mul]; ring
    have h1 : |‖Sc‖ ^ 2 - ‖c * (T0 a p * T0 p j)‖ ^ 2| ≤ (η ^ 2 + 2 * ζ * η) * Φ ^ 2 := by
      set X := c * (T0 a p * T0 p j) with hX
      have hXb : ‖X‖ ≤ ζ * Φ := by
        rw [hX, norm_mul, norm_mul]; exact mul_le_mul hc hT2 (by positivity) hζ
      have a1 : |‖Sc‖ - ‖X‖| ≤ ‖Er‖ := by
        have := abs_norm_sub_norm_le Sc X
        rwa [hEreq, add_sub_cancel_left, ← hEreq] at this
      have a2 : ‖Sc‖ + ‖X‖ ≤ η * Φ + 2 * (ζ * Φ) := by
        have := norm_add_le X Er
        rw [← hEreq] at this; linarith
      have a3 : |‖Sc‖ ^ 2 - ‖X‖ ^ 2| = |‖Sc‖ - ‖X‖| * (‖Sc‖ + ‖X‖) := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖Sc‖ + ‖X‖), mul_comm]
      rw [a3]
      refine (mul_le_mul (a1.trans hErb) a2 (by positivity) (by positivity)).trans_eq ?_
      ring
    have h2 : |d0 * (‖T0 a p‖ ^ 2 * ‖T0 p j‖ ^ 2)| ≤ 2 * Ψ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖T0 a p‖ ^ 2 * ‖T0 p j‖ ^ 2)]
      exact mul_le_mul hd0 hF (by positivity) (by norm_num)
    have h3 : (η ^ 2 + 2 * ζ * η) * Φ ^ 2 ≤ (η ^ 2 + 2 * ζ * η) * (n ^ 2 * Ψ) :=
      mul_le_mul_of_nonneg_left hΦΨ (by positivity)
    have h4 : |P0 a * P0 j * (‖Sc‖ ^ 2 - ‖c * (T0 a p * T0 p j)‖ ^ 2)| ≤
        Pm ^ 2 * ((η ^ 2 + 2 * ζ * η) * (n ^ 2 * Ψ)) := by
      rw [abs_mul, abs_of_nonneg hPP0]
      exact mul_le_mul hPP (h1.trans h3) (abs_nonneg _) (sq_nonneg _)
    have h5 : |P0 a * P0 j * (d0 * (‖T0 a p‖ ^ 2 * ‖T0 p j‖ ^ 2))| ≤ Pm ^ 2 * (2 * Ψ) := by
      rw [abs_mul, abs_of_nonneg hPP0]
      exact mul_le_mul hPP h2 (abs_nonneg _) (sq_nonneg _)
    have h6 := hQ a j
    have h7 : a ∉ V := hSV a hab.1
    have h8 : j ∉ V := hSV j hab.2
    rw [hW, ite_eq_right (by tauto), ite_eq_right (by tauto)]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  · have hW : cascW T0 P0 S M Q a j = 0 := by unfold cascW; exact ite_eq_right hab
    by_cases hbd : a ∈ V ∨ j ∈ V
    · rw [hW, ite_eq_left hbd, ite_eq_left hbd]
      have hx : ∀ (z : ℂ) (y : ℝ), ‖z‖ ≤ y * Φ →
          |P0 a * P0 j * (-2 * (star (T0 a j) * z).re)| ≤ 2 * Pm ^ 2 * y * (‖T0 a j‖ * Φ) :=
        fun z y hz => by
          have a1 : |(star (T0 a j) * z).re| ≤ ‖T0 a j‖ * (y * Φ) := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
          rw [abs_mul, abs_of_nonneg hPP0, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
          refine (mul_le_mul hPP (mul_le_mul_of_nonneg_left a1 (by norm_num)) (by positivity)
            (sq_nonneg _)).trans_eq ?_
          ring
      have h1 : |linW T0 P0 (dM M p c) a j| ≤ 2 * Pm ^ 2 * (2 * ζ) * (‖T0 a j‖ * Φ) := by
        rw [hlinD]
        exact hx Er _ (hErb.trans (mul_le_mul_of_nonneg_right hη2 hΦ0))
      have h2 : |slotW T0 P0 p c (‖c‖ ^ 2 - d0) a j| ≤
          2 * Pm ^ 2 * ζ * (‖T0 a j‖ * Φ) + Pm ^ 2 * ((ζ ^ 2 + 2) * Ψ) := by
        unfold slotW
        split_ifs with hne
        · have a1 : P0 a * P0 j * (-2 * (c * star (T0 a j) * T0 a p * T0 p j).re +
              (‖c‖ ^ 2 - d0) * ‖T0 a p‖ ^ 2 * ‖T0 p j‖ ^ 2) =
              P0 a * P0 j * (-2 * (star (T0 a j) * (c * (T0 a p * T0 p j))).re) +
                P0 a * P0 j * ((‖c‖ ^ 2 - d0) * (‖T0 a p‖ ^ 2 * ‖T0 p j‖ ^ 2)) := by
            rw [show c * star (T0 a j) * T0 a p * T0 p j =
              star (T0 a j) * (c * (T0 a p * T0 p j)) by ring]
            ring
          rw [a1]
          refine (abs_add_le _ _).trans (add_le_add (hx _ ζ ?_) ?_)
          · rw [norm_mul, norm_mul]; exact mul_le_mul hc hT2 (by positivity) hζ
          · rw [abs_mul, abs_of_nonneg hPP0]
            refine mul_le_mul hPP ?_ (abs_nonneg _) (sq_nonneg _)
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖T0 a p‖ ^ 2 * ‖T0 p j‖ ^ 2)]
            refine mul_le_mul ?_ hF (by positivity) (by positivity)
            refine (abs_sub _ _).trans (add_le_add ?_ hd0)
            rw [abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) hc 2
        · rw [abs_zero]; positivity
      have h3 : 0 ≤ (Pm ^ 2 * (n ^ 2 * (η ^ 2 + 2 * ζ * η)) + k) * Ψ := by positivity
      rw [zero_sub]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      linarith
    · have hna : a ∉ V := fun h => hbd (Or.inl h)
      have hnj : j ∉ V := fun h => hbd (Or.inr h)
      have hz : T0 a j = 0 ∧ T0 a p * T0 p j = 0 := by
        by_cases ha : a ∈ S
        · have hj : j ∉ S := fun h => hab ⟨ha, h⟩
          have h1 : ∀ x, T0 j x = 0 := fun x => by
            by_contra hne; exact hnj (hS j x hne hj)
          exact ⟨by rw [← h.sym]; exact h1 a, by rw [h.sym j p, h1 p, mul_zero]⟩
        · have h1 : ∀ x, T0 a x = 0 := fun x => by
            by_contra hne; exact hna (hS a x hne ha)
          exact ⟨h1 j, by rw [h1 p, zero_mul]⟩
      have h1 : linW T0 P0 (dM M p c) a j = 0 := by rw [hlinD, hz.1]; simp
      have h2 : slotW T0 P0 p c (‖c‖ ^ 2 - d0) a j = 0 := by
        unfold slotW
        split_ifs with hne
        · rcases mul_eq_zero.mp hz.2 with h0 | h0 <;> rw [hz.1, h0] <;> simp
        · rfl
      rw [hW, h1, h2, ite_eq_right hbd, ite_eq_right hbd]
      simp only [sub_zero, abs_zero, mul_zero, zero_add]
      positivity

/-- **One cascade minus its single slot**, form. -/
theorem cascW_err_form_le (h : PortBd T0 P0 Pm A R) {V S : Finset (Fin D)} {p : Fin D}
    (hpV : p ∈ V)
    (hSV : ∀ a ∈ S, a ∉ V) (hS : ∀ a j, T0 a j ≠ 0 → a ∉ S → a ∈ V)
    {M : Matrix (Fin D) (Fin D) ℂ} (hs : ∀ q q', (q ∉ V ∨ q' ∉ V) → M q q' = 0) {c : ℂ}
    {ζ η k d0 n : ℝ} (hc : ‖c‖ ≤ ζ) (hη : ∀ q q', ‖dM M p c q q'‖ ≤ η)
    (hη2 : η ≤ 2 * ζ) (hd0 : |d0| ≤ 2) {Q : Fin D → Fin D → ℝ} (hk : 0 ≤ k)
    (hQ : ∀ a j, |Q a j| ≤ k * (vPsi T0 V a * vPsi T0 V j)) (hn : (V.card : ℝ) ≤ n) (hn1 : 1 ≤ n)
    (f : Fin D → ℂ) :
    |∑ a, ∑ j, (cascW T0 P0 S M Q a j - slotW T0 P0 p c (‖c‖ ^ 2 - d0) a j -
        linW T0 P0 (dM M p c) a j) * ‖f a - f j‖ ^ 2| ≤
      (6 * Pm ^ 2 * ζ * (n ^ 2 * (Real.sqrt A * (4 + 2 * R))) +
        Pm ^ 2 * ζ ^ 2 * (n ^ 2 * (A * (4 + 4 * R))) +
        (Pm ^ 2 * (n ^ 2 * (η ^ 2 + 2 * ζ * η) + 2) + k) * (n * (6 * R + 3 * R ^ 2))) *
        locB T0 V f := by
  classical
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans hc
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη p p)
  have hpt := cascW_err_le h hpV hSV hS hs hc hη hη2 hd0 hk hQ hn
  have h1 : |∑ a, ∑ j, (cascW T0 P0 S M Q a j - slotW T0 P0 p c (‖c‖ ^ 2 - d0) a j -
        linW T0 P0 (dM M p c) a j) * ‖f a - f j‖ ^ 2| ≤
      ∑ a, ∑ j, (6 * Pm ^ 2 * ζ *
          ((if a ∈ V ∨ j ∈ V then ‖T0 a j‖ * (vPhi T0 V a * vPhi T0 V j) else 0) * ‖f a - f j‖ ^ 2) +
        Pm ^ 2 * ζ ^ 2 *
          ((if a ∈ V ∨ j ∈ V then vPsi T0 V a * vPsi T0 V j else 0) * ‖f a - f j‖ ^ 2) +
        (Pm ^ 2 * (n ^ 2 * (η ^ 2 + 2 * ζ * η) + 2) + k) *
          (vPsi T0 V a * vPsi T0 V j * ‖f a - f j‖ ^ 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f a - f j‖)]
    exact (mul_le_mul_of_nonneg_right (hpt a j) (sq_nonneg _)).trans_eq (by ring)
  refine h1.trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have e1 := mul_le_mul_of_nonneg_left (bdry_lin_form_le h V hn hn1 f)
    (by positivity : 0 ≤ 6 * Pm ^ 2 * ζ)
  have e2 := mul_le_mul_of_nonneg_left (bdry_quad_form_le h V hn hn1 f)
    (by positivity : 0 ≤ Pm ^ 2 * ζ ^ 2)
  have e3 := mul_le_mul_of_nonneg_left (psi_form_le h V hn hn1 f)
    (by positivity : 0 ≤ Pm ^ 2 * (n ^ 2 * (η ^ 2 + 2 * ζ * η) + 2) + k)
  linarith

end Abstract

end

end Anderson3D.GapALCasc
