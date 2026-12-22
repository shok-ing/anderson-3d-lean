import Anderson3D.DiffuDampSpec
import Anderson3D.MsdProduct
import Anderson3D.MomTimeDef

/-!
# Time transfer: functions of a Hermitian matrix

For a Hermitian matrix `H`, `fn hH f` is `f(H)` (`DiffuDampSpec`).

* `opNormLe_fn`: `‖f(H)‖ ≤ sup |f|` on the eigenvalues.
* `entry_le`, `opNormLe_of_inner`: entries and the operator norm through the sesquilinear form.
* `ev τ = e^{i τ H}`; `opNormLe_integral`: the operator norm of an entrywise integral `∫ g τ B τ dτ`.
* `fn_integral`: `f(H) = ∫ g τ φ_τ(H) dτ` entrywise if `f = ∫ g τ φ_τ dτ` on the eigenvalues.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix MeasureTheory AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Entries and operator norms -/

lemma entry_le {A : Matrix n n ℂ} {c : ℝ} (h : OpNormLe A c) (a b : n) : ‖A a b‖ ≤ c := by
  have h1 := h.2 (Pi.single b 1)
  have e1 : vecNorm (Pi.single b (1 : ℂ) : n → ℂ) = 1 := by
    rw [vecNorm, vecNormSq, Finset.sum_eq_single b (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have e2 : (A *ᵥ Pi.single b (1 : ℂ)) a = A a b := by simp
  have h2 : ‖A a b‖ ≤ vecNorm (A *ᵥ Pi.single b (1 : ℂ)) := by
    rw [← e2, vecNorm]
    refine Real.le_sqrt_of_sq_le ?_
    unfold vecNormSq
    exact Finset.single_le_sum (f := fun i => ‖(A *ᵥ Pi.single b (1 : ℂ)) i‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ a)
  rw [e1, mul_one] at h1
  exact h2.trans h1

lemma opNormLe_of_inner {A : Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u w : n → ℂ, ‖cInner u (A *ᵥ w)‖ ≤ C * vecNorm u * vecNorm w) : OpNormLe A C := by
  refine ⟨hC, fun w => ?_⟩
  by_cases h0 : vecNorm (A *ᵥ w) = 0
  · rw [h0]; exact mul_nonneg hC (vecNorm_nonneg w)
  · have hpos : 0 < vecNorm (A *ᵥ w) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm h0)
    have h1 := h (A *ᵥ w) w
    rw [cInner_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vecNormSq_nonneg _), ← vecNorm_sq] at h1
    nlinarith

lemma cInner_mulVec_eq (u w : n → ℂ) (A : Matrix n n ℂ) :
    cInner u (A *ᵥ w) = ∑ a, ∑ b, star (u a) * A a b * w b := by
  unfold cInner
  refine sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **Operator norm of an entrywise integral.** -/
lemma opNormLe_integral {A : Matrix n n ℂ} {B : ℝ → Matrix n n ℂ} {g : ℝ → ℂ} {β : ℝ → ℝ}
    (hA : ∀ a b, A a b = ∫ τ, g τ * B τ a b) (hB : ∀ τ, OpNormLe (B τ) (β τ))
    (hg : AEStronglyMeasurable g volume) (hBc : ∀ a b, Continuous fun τ => B τ a b)
    (hint : Integrable fun τ => ‖g τ‖ * β τ) : OpNormLe A (∫ τ, ‖g τ‖ * β τ) := by
  have hβ : ∀ τ, 0 ≤ β τ := fun τ => (hB τ).1
  refine opNormLe_of_inner (integral_nonneg fun τ => mul_nonneg (norm_nonneg _) (hβ τ)) fun u w => ?_
  have hi : ∀ a b, Integrable fun τ => star (u a) * (g τ * B τ a b) * w b := fun a b => by
    have h1 : Integrable fun τ => g τ * B τ a b := by
      refine hint.mono' (hg.mul (hBc a b).aestronglyMeasurable) (Filter.Eventually.of_forall fun τ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (entry_le (hB τ) a b) (norm_nonneg _)
    exact (h1.const_mul _).mul_const _
  have e1 : cInner u (A *ᵥ w) = ∫ τ, g τ * cInner u (B τ *ᵥ w) := by
    rw [cInner_mulVec_eq]
    simp only [hA]
    have e2 : ∀ τ, g τ * cInner u (B τ *ᵥ w) = ∑ a, ∑ b, star (u a) * (g τ * B τ a b) * w b := fun τ => by
      rw [cInner_mulVec_eq, Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun b _ => by ring
    simp only [e2]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hi a b]
    refine sum_congr rfl fun b _ => ?_
    rw [integral_mul_const, integral_const_mul]
  rw [e1]
  calc ‖∫ τ, g τ * cInner u (B τ *ᵥ w)‖ ≤ ∫ τ, ‖g τ‖ * β τ * (vecNorm u * vecNorm w) := by
        refine norm_integral_le_of_norm_le (hint.mul_const _) (Filter.Eventually.of_forall fun τ => ?_)
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_cInner_le _ _).trans ?_
        calc vecNorm u * vecNorm (B τ *ᵥ w) ≤ vecNorm u * (β τ * vecNorm w) :=
              mul_le_mul_of_nonneg_left ((hB τ).2 w) (vecNorm_nonneg u)
          _ = β τ * (vecNorm u * vecNorm w) := by ring
    _ = (∫ τ, ‖g τ‖ * β τ) * vecNorm u * vecNorm w := by rw [integral_mul_const]; ring

/-! ### Functions of a Hermitian matrix -/

variable {H : Matrix n n ℂ} (hH : H.IsHermitian)

lemma fn_apply (f : ℝ → ℂ) (a b : n) :
    fn hH f a b = ∑ k, Um hH a k * f (hH.eigenvalues k) * star (Um hH b k) := by
  rw [fn, mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, conjTranspose_apply]

lemma fn_congr {f g : ℝ → ℂ} (h : ∀ k, f (hH.eigenvalues k) = g (hH.eigenvalues k)) : fn hH f = fn hH g := by
  have e : (fun k => f (hH.eigenvalues k)) = fun k => g (hH.eigenvalues k) := funext h
  unfold fn
  rw [e]

lemma opNormLe_fn {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ k, ‖f (hH.eigenvalues k)‖ ≤ M) :
    OpNormLe (fn hH f) M := by
  have h1 := opNormLe_of_unitary (Um hH) (Um2 hH)
  have h2 := opNormLe_of_unitary (Um hH)ᴴ (by rw [conjTranspose_conjTranspose]; exact Um1 hH)
  have h3 := opNormLe_diagonal (fun k => f (hH.eigenvalues k)) hM h
  have h4 := opNormLe_mul (opNormLe_mul h1 h3) h2
  rw [one_mul, mul_one] at h4
  exact h4

/-- `e^{i τ H}`. -/
def ev (τ : ℝ) : Matrix n n ℂ := fn hH fun x => Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ))

lemma ev_mul (a b : ℝ) : ev hH a * ev hH b = ev hH (a + b) := by
  rw [ev, ev, ev, fn_mul]
  congr 1
  funext x
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ev_zero : ev hH 0 = 1 := by
  rw [ev, ← fn_one hH]
  congr 1
  funext x
  simp

lemma norm_exp_I_mul (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

lemma opNormLe_ev (τ : ℝ) : OpNormLe (ev hH τ) 1 :=
  opNormLe_fn hH zero_le_one fun _ => (norm_exp_I_mul _).le

lemma continuous_fn_entry {φ : ℝ → ℝ → ℂ} (hφ : ∀ k, Continuous fun τ => φ τ (hH.eigenvalues k)) (a b : n) :
    Continuous fun τ => fn hH (φ τ) a b := by
  simp only [fn_apply]
  exact continuous_finsetSum _ fun k _ => ((continuous_const.mul (hφ k)).mul continuous_const)

lemma continuous_ev_entry (a b : n) : Continuous fun τ => ev hH τ a b :=
  continuous_fn_entry hH (φ := fun τ x => Complex.exp (Complex.I * ((τ * x : ℝ) : ℂ)))
    (fun _ => by fun_prop) a b

/-- `f(H) = ∫ g τ φ_τ(H) dτ` entrywise. -/
lemma fn_integral {f : ℝ → ℂ} {g : ℝ → ℂ} {φ : ℝ → ℝ → ℂ}
    (hf : ∀ k, f (hH.eigenvalues k) = ∫ τ, g τ * φ τ (hH.eigenvalues k))
    (hi : ∀ k, Integrable fun τ => g τ * φ τ (hH.eigenvalues k)) (a b : n) :
    fn hH f a b = ∫ τ, g τ * fn hH (φ τ) a b := by
  rw [fn_apply]
  simp only [fn_apply, Finset.mul_sum, hf]
  rw [integral_finsetSum _ fun k _ => ?_]
  · refine sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul, ← integral_mul_const]
    congr 1
    funext τ
    ring
  · have := ((hi k).const_mul (Um hH a k)).mul_const (star (Um hH b k))
    refine this.congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only
    ring

end

end Anderson3D.MomTime
