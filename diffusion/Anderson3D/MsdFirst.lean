import Anderson3D.MsdTwo

/-!
# The first-order term of one slot

Moment proof, step 7, for abstract data. `cutSum Q Λ N = ∑ tot (Λ N Λᵀ)` is a positive linear functional of
the kernel `N`. Its values on the kernels which occur in the mean of a jump:

* `cutSum_quad`: four entries, two at each end.
* `cutSum_lost_lin`, `cutSum_lost_quad`, and their mirror images: one end is a lost site.
-/

namespace Anderson3D.Msd

open Finset Anderson3D.AugSweep
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {h : Matrix V V ℂ} {a R W O : ℝ}
variable {E : Type*} [Fintype E] {ρ : V → V → ℝ} {D C κ K₀ K₁ K₂ : ℝ} {Q : CutSys V E} {Λ : Matrix V V ℝ}

/-- The total weight of `Λ N Λᵀ`. -/
def cutSum (Q : CutSys V E) (Λ N : Matrix V V ℝ) : ℝ := ∑ e, Q.w e * ∑ i, ∑ l, endL Q Λ e i * N i l * endR Q Λ e l

lemma cutSum_eq (N : Matrix V V ℝ) : ∑ a, ∑ b, Q.tot a b * (Λ * N * Λᵀ) a b = cutSum Q Λ N := by
  have e1 : ∀ e, ∑ i, ∑ l, endL Q Λ e i * N i l * endR Q Λ e l = ∑ a, ∑ b, Q.φ e a * Q.ψ e b * (Λ * N * Λᵀ) a b := by
    intro e
    have h1 : ∀ a b, (Λ * N * Λᵀ) a b = ∑ i, ∑ l, Λ a i * N i l * Λ b l := fun a b => by
      rw [Matrix.mul_apply, sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, sum_mul]; rfl
    simp_rw [h1, endL, endR, img, sum_mul, mul_sum]
    calc _ = ∑ i, ∑ a, ∑ l, ∑ b, Q.φ e a * Λ a i * N i l * (Q.ψ e b * Λ b l) := sum_congr rfl fun i _ => sum_comm
      _ = ∑ a, ∑ i, ∑ l, ∑ b, Q.φ e a * Λ a i * N i l * (Q.ψ e b * Λ b l) := sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ l, Q.φ e a * Λ a i * N i l * (Q.ψ e b * Λ b l) :=
          sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_comm
      _ = ∑ a, ∑ b, ∑ i, ∑ l, Q.φ e a * Λ a i * N i l * (Q.ψ e b * Λ b l) := sum_congr rfl fun a _ => sum_comm
      _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  unfold cutSum
  simp_rw [e1, CutSys.tot, mul_sum, sum_mul]
  calc _ = ∑ a, ∑ e, ∑ b, Q.w e * (Q.φ e a * Q.ψ e b) * (Λ * N * Λᵀ) a b := sum_congr rfl fun a _ => sum_comm
    _ = ∑ e, ∑ a, ∑ b, Q.w e * (Q.φ e a * Q.ψ e b) * (Λ * N * Λᵀ) a b := sum_comm
    _ = _ := sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma cutSum_add (N N' : Matrix V V ℝ) : cutSum Q Λ (N + N') = cutSum Q Λ N + cutSum Q Λ N' := by
  unfold cutSum
  simp only [Matrix.add_apply, mul_add, add_mul, sum_add_distrib]

lemma cutSum_smul (c : ℝ) (N : Matrix V V ℝ) : cutSum Q Λ (c • N) = c * cutSum Q Λ N := by
  unfold cutSum
  simp only [Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

lemma cutSum_zero : cutSum Q Λ (0 : Matrix V V ℝ) = 0 := by simp [cutSum]

lemma cutSum_sum {α : Type*} (s : Finset α) (N : α → Matrix V V ℝ) :
    cutSum Q Λ (∑ x ∈ s, N x) = ∑ x ∈ s, cutSum Q Λ (N x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, cutSum_zero]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, cutSum_add, ih]

lemma cutSum_mono (hQ : Q.Ok ρ C) (hΛ : ∀ i j, 0 ≤ Λ i j) {N N' : Matrix V V ℝ} (h : ∀ i l, N i l ≤ N' i l) :
    cutSum Q Λ N ≤ cutSum Q Λ N' :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i l) (img_nn (hQ.φ0 e) hΛ i)) (img_nn (hQ.ψ0 e) hΛ l))
    (hQ.w0 e)

/-! ### Kernels with a product structure at each pivot -/

/-- If at every pivot the two ends are bounded by images at two pairs of sites, the functional is bounded. -/
lemma cutSum_prod (hQ : Q.Ok ρ C) (hw : WOk ρ D C) {X Y : Matrix V V ℝ} {KX KY : ℝ} (hX : Cls ρ D KX X)
    (hY : Cls ρ D KY Y) (hb : 0 ≤ κ) {N : V → Matrix V V ℝ} (σ σ' τ τ' : V ≃ V) (h1 : ∀ x, ρ (σ x) (τ x) ≤ C)
    (h2 : ∀ x, ρ (σ' x) (τ' x) ≤ C)
    (hN : ∀ x e, ∑ i, ∑ l, endL Q Λ e i * N x i l * endR Q Λ e l ≤
      κ * ((img (Q.φ e) X (σ x) * img (Q.ψ e) Y (τ x) + img (Q.φ e) X (σ' x) * img (Q.ψ e) Y (τ' x)) / 2)) :
    cutSum Q Λ (∑ x, N x) ≤ κ * (3 * C ^ 4 * (KX * KY * D)) := by
  rw [cutSum_sum]
  have a1 := hQ.two_sided hw hX hY σ τ h1
  have a2 := hQ.two_sided hw hX hY σ' τ' h2
  calc _ ≤ ∑ x, ∑ e, Q.w e * (κ * ((img (Q.φ e) X (σ x) * img (Q.ψ e) Y (τ x) +
        img (Q.φ e) X (σ' x) * img (Q.ψ e) Y (τ' x)) / 2)) :=
        sum_le_sum fun x _ => sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hN x e) (hQ.w0 e)
    _ = κ * ((∑ x, ∑ e, Q.w e * (img (Q.φ e) X (σ x) * img (Q.ψ e) Y (τ x)) +
        ∑ x, ∑ e, Q.w e * (img (Q.φ e) X (σ' x) * img (Q.ψ e) Y (τ' x))) / 2) := by
        simp only [← sum_add_distrib]
        rw [sum_div, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_div, mul_sum]
        exact sum_congr rfl fun e _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hb

/-- Cauchy-Schwarz at one end. -/
lemma end_cs {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (y z : V) : ∑ i, f i * (‖h i y‖ * ‖h i z‖) ≤
    Real.sqrt (img f (twoM h) y * img f (twoM h) z) := by
  have e2 : ∀ y, ∑ i, (Real.sqrt (f i) * ‖h i y‖) ^ 2 ≤ img f (twoM h) y := fun y =>
    le_trans (le_of_eq (sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hf i)]; rfl)) (img_sqM_le hf y)
  refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) ((sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (f i) * ‖h i y‖)
    (fun i => Real.sqrt (f i) * ‖h i z‖)).trans (mul_le_mul (e2 y) (e2 z) (sum_nonneg fun i _ => sq_nonneg _)
      (img_nn hf (fun _ _ => twoM_nn _ _) y))))
  congr 1
  refine sum_congr rfl fun i _ => ?_
  calc _ = (Real.sqrt (f i) * Real.sqrt (f i)) * (‖h i y‖ * ‖h i z‖) := by rw [Real.mul_self_sqrt (hf i)]
    _ = _ := by ring

lemma sqrt_two {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : Real.sqrt (A * B) ≤ (A + B) / 2 := by
  rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (A - B)]

lemma sqrt_four {A B A' B' : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B') :
    Real.sqrt (A * B) * Real.sqrt (A' * B') ≤ (A * A' + B * B') / 2 := by
  rw [← Real.sqrt_mul (mul_nonneg hA hB), show A * B * (A' * B') = (A * A') * (B * B') by ring]
  exact sqrt_two (mul_nonneg hA hA') (mul_nonneg hB hB')

/-- Four entries, two at each end. -/
theorem cutSum_quad (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hΛ : ∀ i j, 0 ≤ Λ i j) (hK1 : Cls ρ D K₁ (Λ * twoM h))
    (σ σ' τ τ' : V ≃ V) (h1 : ∀ x, ρ (σ x) (τ x) ≤ C) (h2 : ∀ x, ρ (σ' x) (τ' x) ≤ C) :
    cutSum Q Λ (∑ x, fun i l => ‖h i (σ x)‖ * ‖h i (σ' x)‖ * (‖h l (τ x)‖ * ‖h l (τ' x)‖)) ≤
      3 * C ^ 4 * (K₁ * K₁ * D) := by
  refine (cutSum_prod hQ hw hK1 hK1 zero_le_one σ σ' τ τ' h1 h2 fun x e => ?_).trans_eq (one_mul _)
  have hL : ∀ i, 0 ≤ endL Q Λ e i := img_nn (hQ.φ0 e) hΛ
  have hR : ∀ i, 0 ≤ endR Q Λ e i := img_nn (hQ.ψ0 e) hΛ
  have hF : ∀ y, 0 ≤ img (Q.φ e) (Λ * twoM h) y := img_nn (hQ.φ0 e) hK1.nn
  have hG : ∀ y, 0 ≤ img (Q.ψ e) (Λ * twoM h) y := img_nn (hQ.ψ0 e) hK1.nn
  have a1 := end_cs (h := h) hL (σ x) (σ' x)
  have a2 := end_cs (h := h) hR (τ x) (τ' x)
  rw [endL, img_mul] at a1
  rw [endR, img_mul] at a2
  calc _ = (∑ i, endL Q Λ e i * (‖h i (σ x)‖ * ‖h i (σ' x)‖)) * ∑ l, endR Q Λ e l * (‖h l (τ x)‖ * ‖h l (τ' x)‖) := by
        rw [sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    _ ≤ _ := mul_le_mul a1 a2 (sum_nonneg fun l _ => mul_nonneg (hR l) (by positivity)) (Real.sqrt_nonneg _)
    _ ≤ _ := (sqrt_four (hF _) (hF _) (hG _) (hG _)).trans_eq (one_mul _).symm

section Lost

variable (hK : Ker h a R W O) (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hΛ : Cls ρ D K₀ Λ) (hK1 : Cls ρ D K₁ (Λ * twoM h))
include hK hQ hw hΛ hK1

/-- Three entries, the left end is the site `ν x`. -/
theorem cutSum_lost_lin (ν σ τ : V ≃ V) (h1 : ∀ x, ρ (ν x) (τ x) ≤ C) (h2 : ∀ x, ρ (ν x) (ν x) ≤ C) :
    cutSum Q Λ (∑ x, fun i l => if i = ν x then ‖h i (σ x)‖ * ‖h l (τ x)‖ * ‖h i l‖ else 0) ≤
      a * (3 * C ^ 4 * (K₀ * K₁ * D)) := by
  refine cutSum_prod hQ hw hΛ hK1 hK.a0 ν ν τ ν h1 h2 fun x e => ?_
  have hL : ∀ i, 0 ≤ endL Q Λ e i := img_nn (hQ.φ0 e) hΛ.nn
  have hR : ∀ i, 0 ≤ endR Q Λ e i := img_nn (hQ.ψ0 e) hΛ.nn
  have hG : ∀ y, 0 ≤ img (Q.ψ e) (Λ * twoM h) y := img_nn (hQ.ψ0 e) hK1.nn
  have a2 := end_cs (h := h) hR (τ x) (ν x)
  rw [endR, img_mul] at a2
  calc _ = endL Q Λ e (ν x) * ‖h (ν x) (σ x)‖ * ∑ l, endR Q Λ e l * (‖h l (τ x)‖ * ‖h l (ν x)‖) := by
        rw [sum_eq_single_of_mem (ν x) (mem_univ _) fun i _ hi => sum_eq_zero fun l _ => by simp [hi], mul_sum]
        exact sum_congr rfl fun l _ => by rw [ite_eq_left rfl, hK.symm (ν x) l]; ring
    _ ≤ endL Q Λ e (ν x) * a * ((img (Q.ψ e) (Λ * twoM h) (τ x) + img (Q.ψ e) (Λ * twoM h) (ν x)) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hK.entry _ _) (hL _)) (a2.trans (sqrt_two (hG _) (hG _)))
          (sum_nonneg fun l _ => mul_nonneg (hR l) (by positivity)) (mul_nonneg (hL _) hK.a0)
    _ = _ := by unfold endL; ring

/-- Three entries, the right end is the site `ν x`. -/
theorem cutSum_lost_lin' (ν σ τ : V ≃ V) (h1 : ∀ x, ρ (σ x) (ν x) ≤ C) (h2 : ∀ x, ρ (ν x) (ν x) ≤ C) :
    cutSum Q Λ (∑ x, fun i l => if l = ν x then ‖h i (σ x)‖ * ‖h l (τ x)‖ * ‖h i l‖ else 0) ≤
      a * (3 * C ^ 4 * (K₁ * K₀ * D)) := by
  refine cutSum_prod hQ hw hK1 hΛ hK.a0 σ ν ν ν h1 h2 fun x e => ?_
  have hL : ∀ i, 0 ≤ endL Q Λ e i := img_nn (hQ.φ0 e) hΛ.nn
  have hR : ∀ i, 0 ≤ endR Q Λ e i := img_nn (hQ.ψ0 e) hΛ.nn
  have hF : ∀ y, 0 ≤ img (Q.φ e) (Λ * twoM h) y := img_nn (hQ.φ0 e) hK1.nn
  have a2 := end_cs (h := h) hL (σ x) (ν x)
  rw [endL, img_mul] at a2
  calc _ = endR Q Λ e (ν x) * ‖h (ν x) (τ x)‖ * ∑ l, endL Q Λ e l * (‖h l (σ x)‖ * ‖h l (ν x)‖) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single_of_mem (ν x) (mem_univ _) fun l _ hl => by simp [hl], ite_eq_left rfl]; ring
    _ ≤ endR Q Λ e (ν x) * a * ((img (Q.φ e) (Λ * twoM h) (σ x) + img (Q.φ e) (Λ * twoM h) (ν x)) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hK.entry _ _) (hR _)) (a2.trans (sqrt_two (hF _) (hF _)))
          (sum_nonneg fun l _ => mul_nonneg (hL l) (by positivity)) (mul_nonneg (hR _) hK.a0)
    _ = _ := by unfold endR; ring

/-- Four entries, the left end is the site `ν x`. -/
theorem cutSum_lost_quad (ν σ σ' τ τ' : V ≃ V) (h1 : ∀ x, ρ (ν x) (τ x) ≤ C) (h2 : ∀ x, ρ (ν x) (τ' x) ≤ C) :
    cutSum Q Λ (∑ x, fun i l => if i = ν x then ‖h i (σ x)‖ * ‖h i (σ' x)‖ * (‖h l (τ x)‖ * ‖h l (τ' x)‖) else 0) ≤
      a ^ 2 * (3 * C ^ 4 * (K₀ * K₁ * D)) := by
  refine cutSum_prod hQ hw hΛ hK1 (sq_nonneg a) ν ν τ τ' h1 h2 fun x e => ?_
  have hL : ∀ i, 0 ≤ endL Q Λ e i := img_nn (hQ.φ0 e) hΛ.nn
  have hR : ∀ i, 0 ≤ endR Q Λ e i := img_nn (hQ.ψ0 e) hΛ.nn
  have hG : ∀ y, 0 ≤ img (Q.ψ e) (Λ * twoM h) y := img_nn (hQ.ψ0 e) hK1.nn
  have a2 := end_cs (h := h) hR (τ x) (τ' x)
  rw [endR, img_mul] at a2
  have a3 : ‖h (ν x) (σ x)‖ * ‖h (ν x) (σ' x)‖ ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul (hK.entry _ _) (hK.entry _ _) (norm_nonneg _) hK.a0
  calc _ = endL Q Λ e (ν x) * (‖h (ν x) (σ x)‖ * ‖h (ν x) (σ' x)‖) *
          ∑ l, endR Q Λ e l * (‖h l (τ x)‖ * ‖h l (τ' x)‖) := by
        rw [sum_eq_single_of_mem (ν x) (mem_univ _) fun i _ hi => sum_eq_zero fun l _ => by simp [hi], mul_sum]
        exact sum_congr rfl fun l _ => by rw [ite_eq_left rfl]; ring
    _ ≤ endL Q Λ e (ν x) * a ^ 2 * ((img (Q.ψ e) (Λ * twoM h) (τ x) + img (Q.ψ e) (Λ * twoM h) (τ' x)) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left a3 (hL _)) (a2.trans (sqrt_two (hG _) (hG _)))
          (sum_nonneg fun l _ => mul_nonneg (hR l) (by positivity)) (mul_nonneg (hL _) (sq_nonneg _))
    _ = _ := by unfold endL; ring

/-- Four entries, the right end is the site `ν x`. -/
theorem cutSum_lost_quad' (ν σ σ' τ τ' : V ≃ V) (h1 : ∀ x, ρ (σ x) (ν x) ≤ C) (h2 : ∀ x, ρ (σ' x) (ν x) ≤ C) :
    cutSum Q Λ (∑ x, fun i l => if l = ν x then ‖h i (σ x)‖ * ‖h i (σ' x)‖ * (‖h l (τ x)‖ * ‖h l (τ' x)‖) else 0) ≤
      a ^ 2 * (3 * C ^ 4 * (K₁ * K₀ * D)) := by
  refine cutSum_prod hQ hw hK1 hΛ (sq_nonneg a) σ σ' ν ν h1 h2 fun x e => ?_
  have hL : ∀ i, 0 ≤ endL Q Λ e i := img_nn (hQ.φ0 e) hΛ.nn
  have hR : ∀ i, 0 ≤ endR Q Λ e i := img_nn (hQ.ψ0 e) hΛ.nn
  have hF : ∀ y, 0 ≤ img (Q.φ e) (Λ * twoM h) y := img_nn (hQ.φ0 e) hK1.nn
  have a2 := end_cs (h := h) hL (σ x) (σ' x)
  rw [endL, img_mul] at a2
  have a3 : ‖h (ν x) (τ x)‖ * ‖h (ν x) (τ' x)‖ ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul (hK.entry _ _) (hK.entry _ _) (norm_nonneg _) hK.a0
  calc _ = endR Q Λ e (ν x) * (‖h (ν x) (τ x)‖ * ‖h (ν x) (τ' x)‖) *
          ∑ l, endL Q Λ e l * (‖h l (σ x)‖ * ‖h l (σ' x)‖) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single_of_mem (ν x) (mem_univ _) fun l _ hl => by simp [hl], ite_eq_left rfl]; ring
    _ ≤ endR Q Λ e (ν x) * a ^ 2 * ((img (Q.φ e) (Λ * twoM h) (σ x) + img (Q.φ e) (Λ * twoM h) (σ' x)) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left a3 (hR _)) (a2.trans (sqrt_two (hF _) (hF _)))
          (sum_nonneg fun l _ => mul_nonneg (hL l) (by positivity)) (mul_nonneg (hR _) (sq_nonneg _))
    _ = _ := by unfold endR; ring

end Lost

end

end Anderson3D.Msd
