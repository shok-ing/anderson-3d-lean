import Anderson3D.DiffuDampRes
import Anderson3D.DiffuDampDef
import Anderson3D.DiffuIns2
import Anderson3D.DiffuVolTor
import Anderson3D.BdrySplit
import Anderson3D.HeatScores
import Anderson3D.MsdAbsorb
import Anderson3D.MsdEnergy

/-!
# Removal of the damping: the profile on the torus

`RunData.prof_of_damped` : if the compression of `Cm z = T (H - E - T z)⁻¹` to the active set is `T g` up to small
Hilbert-Schmidt norm (`Damped z`), and the sites without good directed paths carry little of the resolvent at height `T`,
then the columns of the resolvent at the shift `T z(E)` have the profile `1 / (1 + k · A k / μ)` on `{Im z ≥ γ}`, in first
mean and averaged over the source.

* `Sys.cut_err`, `Sys.path_err`, `Sys.total` : one sample; `B` against `A (T g) Aᵀ`.
* `dev_cmp` : change of the profile functional.
* `LocMat.src` : the matrix `Sᵀ A` of a source and a local matrix is local.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Damp

open Finset Matrix AndersonTools.Traces Anderson3D.Msd Anderson3D.HeatScores
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

lemma projMat_univ : projMat (univ : Finset n) = 1 := by simp [projMat]

lemma projMat_symm (S : Finset n) : (projMat S)ᵀ = projMat S := by rw [projMat, diagonal_transpose]

section
variable {hH : H.IsHermitian} {E T γ C : ℝ} {w : ℂ} {B : Matrix n n ℂ} (h : Sys hH E T univ (fun _ => w) γ C B)
include h

lemma Sys.op_full : OpNormLe B γ⁻¹ := by
  have := h.op_b
  rwa [projMat_univ, one_mul, mul_one] at this

/-- Cutting `B` to a set of sites. -/
lemma Sys.cut_err (J : Finset n) : hsNormSq (B - projMat J * B * projMat J) ≤
    2 * (1 + (C + 1) * γ⁻¹) ^ 2 * (hsNormSq ((1 - projMat J) * Rm hH E T) + hsNormSq (Rm hH E T * (1 - projMat J))) := by
  set κ := 1 + (C + 1) * γ⁻¹ with hκ
  have hL : OpNormLe (1 + (diagonal (fun _ => w) - Complex.I • (1 : Matrix n n ℂ)) * B) κ :=
    opNormLe_add one_op (opNormLe_mul h.Wi_op h.op_full)
  have hR : OpNormLe (1 + B * (diagonal (fun _ => w) - Complex.I • (1 : Matrix n n ℂ))) κ := by
    have := opNormLe_add one_op (opNormLe_mul h.op_full h.Wi_op)
    rwa [mul_comm γ⁻¹] at this
  have e : B - projMat J * B * projMat J = (1 - projMat J) * B + projMat J * (B * (1 - projMat J)) := by noncomm_ring
  have h1 : hsNormSq ((1 - projMat J) * B) ≤ hsNormSq ((1 - projMat J) * Rm hH E T) * κ ^ 2 := by
    conv_lhs => rw [h.left, ← mul_assoc]
    exact hsNormSq_mul_le_hsNormSq_mul_opNormSq hL
  have h2 : hsNormSq (projMat J * (B * (1 - projMat J))) ≤ κ ^ 2 * hsNormSq (Rm hH E T * (1 - projMat J)) := by
    refine (hsNormSq_mul_le_opNormSq_mul_hsNormSq (projMat_op J)).trans ?_
    rw [one_pow, one_mul]
    conv_lhs => rw [h.right, mul_assoc]
    exact hsNormSq_mul_le_opNormSq_mul_hsNormSq hR
  rw [e]
  refine (hsNormSq_add_le _ _).trans ?_
  linarith

/-- Reconstruction from the active coordinates. -/
lemma Sys.path_err {J D : Finset n} {A L : Matrix n n ℂ} {K : ℝ} (hs : Hᵀ = H) (hd : projMat J = A + L * (H - (E : ℂ) • 1))
    (hA : A * projMat D = A) (o1 : OpNormLe A K) (o3 : OpNormLe L K) (o4 : OpNormLe Lᵀ K) :
    hsNormSq (projMat J * B * projMat J - A * (projMat D * B * projMat D) * Aᵀ) ≤
      T ^ 2 * (Fintype.card n * (K * ((1 + C * γ⁻¹) * K) + K * ((1 + C * γ⁻¹) * 1)) ^ 2) := by
  have hT := h.T0
  have hd' : projMat J = Aᵀ + (H - (E : ℂ) • 1) * Lᵀ := by
    have := congrArg transpose hd
    rwa [projMat_symm, transpose_add, transpose_mul, transpose_sub, hs, transpose_smul, transpose_one] at this
  have hA' : projMat D * Aᵀ = Aᵀ := by
    have := congrArg transpose hA
    rwa [transpose_mul, projMat_symm] at this
  have m1 : OpNormLe (1 + diagonal (fun _ => w) * B) (1 + C * γ⁻¹) := opNormLe_add one_op (opNormLe_mul h.W_op h.op_full)
  have m2 : OpNormLe (1 + B * diagonal (fun _ => w)) (1 + C * γ⁻¹) := by
    have := opNormLe_add one_op (opNormLe_mul h.op_full h.W_op)
    rwa [mul_comm γ⁻¹] at this
  have e1 : projMat J * B = A * B + (T : ℂ) • (L * (1 + diagonal (fun _ => w) * B)) := by
    rw [hd, add_mul, mul_assoc, h.eq1, Matrix.mul_smul]
  have e2 : B * projMat J = B * Aᵀ + (T : ℂ) • ((1 + B * diagonal (fun _ => w)) * Lᵀ) := by
    rw [hd', mul_add, ← mul_assoc, h.eq2, Matrix.smul_mul]
  have e3 : A * (projMat D * B * projMat D) * Aᵀ = A * B * Aᵀ := by
    calc _ = (A * projMat D) * B * (projMat D * Aᵀ) := by simp only [mul_assoc]
      _ = _ := by rw [hA, hA']
  have e : projMat J * B * projMat J - A * (projMat D * B * projMat D) * Aᵀ =
      (T : ℂ) • (A * ((1 + B * diagonal (fun _ => w)) * Lᵀ) + L * ((1 + diagonal (fun _ => w) * B) * projMat J)) := by
    rw [e3]
    have e4 : projMat J * B * projMat J = A * (B * projMat J) + (T : ℂ) • (L * ((1 + diagonal (fun _ => w) * B) * projMat J)) := by
      rw [e1, add_mul, Matrix.smul_mul]; simp only [mul_assoc]
    rw [e4, e2, mul_add, Matrix.mul_smul, smul_add, ← mul_assoc A B Aᵀ]
    abel
  rw [e, hs_smul, Complex.norm_real, Real.norm_of_nonneg hT.le]
  refine mul_le_mul_of_nonneg_left (hs_le_card ?_) (sq_nonneg _)
  exact opNormLe_add (opNormLe_mul o1 (opNormLe_mul m2 o4)) (opNormLe_mul o3 (opNormLe_mul m1 (projMat_op J)))

/-- **One sample**: `B` against `A G Aᵀ`, where `G` is close to the active part of `B`. -/
theorem Sys.total {J D : Finset n} {A L G : Matrix n n ℂ} {K : ℝ} (hs : Hᵀ = H) (hd : projMat J = A + L * (H - (E : ℂ) • 1))
    (hA : A * projMat D = A) (o1 : OpNormLe A K) (o2 : OpNormLe Aᵀ K) (o3 : OpNormLe L K) (o4 : OpNormLe Lᵀ K) :
    hsNormSq (B - A * G * Aᵀ) ≤
      8 * (1 + (C + 1) * γ⁻¹) ^ 2 * (hsNormSq ((1 - projMat J) * Rm hH E T) + hsNormSq (Rm hH E T * (1 - projMat J))) +
      4 * (T ^ 2 * (Fintype.card n * (K * ((1 + C * γ⁻¹) * K) + K * ((1 + C * γ⁻¹) * 1)) ^ 2)) +
      2 * (K ^ 2 * K ^ 2 * hsNormSq (projMat D * B * projMat D - G)) := by
  have h1 := h.cut_err J
  have h2 := h.path_err hs hd hA o1 o3 o4
  have h3 : hsNormSq (A * (projMat D * B * projMat D - G) * Aᵀ) ≤ K ^ 2 * K ^ 2 * hsNormSq (projMat D * B * projMat D - G) := by
    refine (hsNormSq_mul_le_hsNormSq_mul_opNormSq o2).trans ?_
    have := mul_le_mul_of_nonneg_right (hsNormSq_mul_le_opNormSq_mul_hsNormSq (B := projMat D * B * projMat D - G) o1) (sq_nonneg K)
    linarith
  have e : B - A * G * Aᵀ = ((B - projMat J * B * projMat J) + (projMat J * B * projMat J - A * (projMat D * B * projMat D) * Aᵀ)) +
      A * (projMat D * B * projMat D - G) * Aᵀ := by
    rw [mul_sub, sub_mul]; abel
  rw [e]
  refine (hsNormSq_add_le _ _).trans ?_
  have h4 := hsNormSq_add_le (B - projMat J * B * projMat J) (projMat J * B * projMat J - A * (projMat D * B * projMat D) * Aᵀ)
  linarith

end

/-- `| |a|² - |b|² | ≤ (1 + 1/ε) |b - a|² + ε |a|²`. -/
lemma sq_dev (a b : ℂ) {ε : ℝ} (hε : 0 < ε) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (1 + ε⁻¹) * ‖a - b‖ ^ 2 + ε * ‖a‖ ^ 2 := by
  have h1 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have h2 : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
    have := norm_sub_le a (a - b); rwa [sub_sub_cancel] at this
  have h3 : |‖a‖ ^ 2 - ‖b‖ ^ 2| = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
    rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  have ha := norm_nonneg a
  have hd := norm_nonneg (a - b)
  have h4 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (2 * ‖a‖ + ‖a - b‖) := by
    rw [h3]; exact mul_le_mul h1 (by linarith) (by positivity) hd
  have h5 : 2 * (‖a - b‖ * ‖a‖) ≤ ε⁻¹ * ‖a - b‖ ^ 2 + ε * ‖a‖ ^ 2 := by
    have h6 : 0 ≤ ε⁻¹ * (‖a - b‖ - ε * ‖a‖) ^ 2 := by positivity
    have h7 : ε⁻¹ * (‖a - b‖ - ε * ‖a‖) ^ 2 = ε⁻¹ * ‖a - b‖ ^ 2 - 2 * (‖a - b‖ * ‖a‖) + ε * ‖a‖ ^ 2 := by field_simp; ring
    linarith
  nlinarith

/-- Change of the profile functional of one column. -/
lemma dev_cmp {ψ a b : n → ℂ} {p : ℂ} (hψ : ∀ y, ‖ψ y‖ = 1) (hp : ‖p‖ = 1) {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 < ε) :
    ‖(∑ y, p * ψ y * ((‖a y‖ ^ 2 : ℝ) : ℂ)) - ((q * ∑ y, ‖a y‖ ^ 2 : ℝ) : ℂ)‖ ≤
      ‖(∑ y, p * ψ y * ((‖b y‖ ^ 2 : ℝ) : ℂ)) - ((q * ∑ y, ‖b y‖ ^ 2 : ℝ) : ℂ)‖ +
        2 * ((1 + ε⁻¹) * ∑ y, ‖a y - b y‖ ^ 2 + ε * ∑ y, ‖a y‖ ^ 2) := by
  have h1 : ∑ y, |‖a y‖ ^ 2 - ‖b y‖ ^ 2| ≤ (1 + ε⁻¹) * ∑ y, ‖a y - b y‖ ^ 2 + ε * ∑ y, ‖a y‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => sq_dev _ _ hε
  have e : (∑ y, p * ψ y * ((‖a y‖ ^ 2 : ℝ) : ℂ)) - ((q * ∑ y, ‖a y‖ ^ 2 : ℝ) : ℂ) =
      ((∑ y, p * ψ y * ((‖b y‖ ^ 2 : ℝ) : ℂ)) - ((q * ∑ y, ‖b y‖ ^ 2 : ℝ) : ℂ)) +
      ((∑ y, p * ψ y * ((‖a y‖ ^ 2 - ‖b y‖ ^ 2 : ℝ) : ℂ)) - ((q * ∑ y, (‖a y‖ ^ 2 - ‖b y‖ ^ 2) : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  have h2 : ‖∑ y, p * ψ y * ((‖a y‖ ^ 2 - ‖b y‖ ^ 2 : ℝ) : ℂ)‖ ≤ ∑ y, |‖a y‖ ^ 2 - ‖b y‖ ^ 2| := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
    rw [norm_mul, norm_mul, hp, hψ, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h3 : ‖((q * ∑ y, (‖a y‖ ^ 2 - ‖b y‖ ^ 2) : ℝ) : ℂ)‖ ≤ ∑ y, |‖a y‖ ^ 2 - ‖b y‖ ^ 2| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq1).trans (Finset.abs_sum_le_sum_abs _ _)
  linarith

end

end Anderson3D.Damp

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces Anderson3D.Dens Anderson3D.Bdry Anderson3D.Msd Anderson3D.HeatScores
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

/-! ### Sources -/

/-- The matrix with the columns `srcT L w x`. -/
def srcM (L : ℕ) (w : Site3D →₀ ℂ) : Matrix (Torus3D L) (Torus3D L) ℂ := fun y x => srcT L w x y

/-- Translation matrix. -/
def trM (L : ℕ) (u : Site3D) : Matrix (Torus3D L) (Torus3D L) ℂ := fun y x => if y = x + projTorus L u then 1 else 0

lemma trM_op (L : ℕ) [NeZero L] (u : Site3D) : OpNormLe (trM L u) 1 := by
  refine opNormLe_of_unitary _ ?_
  ext x x'
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + projTorus L u)]
  · simp only [Matrix.conjTranspose_apply, trM, ite_true, star_one, one_mul, add_left_inj, Matrix.one_apply]
  · intro y _ hy
    simp [Matrix.conjTranspose_apply, trM, hy]
  · simp

lemma srcM_eq (L : ℕ) (w : Site3D →₀ ℂ) : srcM L w = ∑ u ∈ w.support, w u • trM L u := by
  ext y x
  rw [srcM, srcT_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [trM]

lemma srcM_op (L : ℕ) [NeZero L] (w : Site3D →₀ ℂ) : OpNormLe (srcM L w) (w1 w) := by
  rw [srcM_eq, w1, Finsupp.sum]
  classical
  induction w.support using Finset.induction_on with
  | empty => simpa using Damp.op_zero (n := Torus3D L) le_rfl
  | insert u s hu ih =>
    rw [Finset.sum_insert hu, Finset.sum_insert hu]
    have := opNormLe_smul (w u) (trM_op L u)
    rw [mul_one] at this
    exact opNormLe_add this ih

lemma srcM_mul (L : ℕ) [NeZero L] (w : Site3D →₀ ℂ) (M : Matrix (Torus3D L) (Torus3D L) ℂ) (x y : Torus3D L) :
    ((srcM L w)ᵀ * M) x y = ∑ u ∈ w.support, w u * M (x + projTorus L u) y := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, srcM, srcT_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp

lemma projT_add (L : ℕ) (a b : Site3D) : projTorus L (a + b) = projTorus L a + projTorus L b := by
  funext i; simp [projTorus]

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ} {pr : ℕ → ℝ} {μ : ℝ → ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-- A source applied to a local matrix is a local matrix. -/
lemma LocMat.src (h : R.Ctx c C θ e δ) {V : R.MatF} (hV : R.LocMat V) (w : Site3D →₀ ℂ) :
    R.LocMat fun n ω E => (srcM (R.L n) w)ᵀ * V n ω E := by
  classical
  obtain ⟨F, β, hβ, hV⟩ := hV
  set P := w.support ×ˢ F with hP
  refine ⟨P.image fun q => q.1 + q.2, fun a n ω E x => ∑ q ∈ P.filter (fun q => q.1 + q.2 = a), w q.1 * β q.2 n ω E (x + projTorus (R.L n) q.1),
    fun a _ => Loc.sum h.bs _ fun q hq => ((hβ q.2 ?_).shift h.pr q.1).smul h.bs (w q.1), hV.mono fun n hV z hz => ?_⟩
  · exact (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2
  · ext x y
    change ((srcM (R.L n) w)ᵀ * V n z.1 z.2) x y = _
    rw [srcM_mul, hV z hz]
    simp only [locMat]
    have h1 : ∀ a, (if y = x + projTorus (R.L n) a then ∑ q ∈ P.filter (fun q => q.1 + q.2 = a), w q.1 * β q.2 n z.1 z.2 (x + projTorus (R.L n) q.1) else 0) =
        ∑ q ∈ P.filter (fun q => q.1 + q.2 = a), if y = x + projTorus (R.L n) q.1 + projTorus (R.L n) q.2 then
          w q.1 * β q.2 n z.1 z.2 (x + projTorus (R.L n) q.1) else 0 := fun a => by
      have h2 : ∀ q ∈ P.filter (fun q => q.1 + q.2 = a), x + projTorus (R.L n) q.1 + projTorus (R.L n) q.2 = x + projTorus (R.L n) a := fun q hq => by
        rw [← (Finset.mem_filter.1 hq).2, projT_add, add_assoc]
      split_ifs with hy
      · exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left (hy.trans (h2 q hq).symm)]
      · exact (Finset.sum_eq_zero fun q hq => ite_eq_right fun h3 => hy (h3.trans (h2 q hq))).symm
    simp only [h1]
    rw [Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq), hP, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp

lemma ActC.src {V : R.MatF} (hV : R.ActC V) (w : Site3D →₀ ℂ) : R.ActC fun n ω E => (srcM (R.L n) w)ᵀ * V n ω E :=
  hV.mono fun n hV z hz x y hy => by
    change ((srcM (R.L n) w)ᵀ * V n z.1 z.2) x y = 0
    rw [srcM_mul]
    exact Finset.sum_eq_zero fun u _ => by rw [hV z hz _ y hy, mul_zero]

/-! ### The resolvent with constant damping -/

omit R in
lemma cm_sys (L : ℕ) [NeZero L] (η : Torus3D L → Bool) {T E γ Cz : ℝ} {ζ : ℂ} (hT : 0 < T) (hγ : 0 < γ) (h1 : γ ≤ ζ.im) (h2 : ‖ζ‖ ≤ Cz) :
    Damp.Sys (torusHam_herm L σ η) E T Finset.univ (fun _ => ζ) γ Cz ((T : ℂ) • torusRes3DOf L σ η (E + T * ζ)) := by
  have ht : 0 < T * ζ.im := mul_pos hT (hγ.trans_le h1)
  have e : zt (T * ζ.im) (E + T * ζ.re) = (E : ℂ) + T * ζ := by
    apply Complex.ext <;> simp [zt]
  have h3 := res_mul σ η ht (E + T * ζ.re)
  rw [e] at h3
  have h4 := mul_eq_one_comm.1 h3
  set X := torusRes3DOf L σ η (E + T * ζ)
  have hd : Matrix.diagonal (fun _ : Torus3D L => ζ) = ζ • (1 : Matrix (Torus3D L) (Torus3D L) ℂ) := (Matrix.smul_one_eq_diagonal ζ).symm
  refine ⟨hT, hγ, (norm_nonneg _).trans h2, fun x hx => absurd (Finset.mem_univ x) hx, fun _ _ => h1, fun _ => h2, ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.smul_mul, one_mul] at h3 ⊢
    rw [hd, Matrix.smul_mul, one_mul, ← h3, Matrix.mul_smul]
    module
  · rw [Matrix.mul_sub, Matrix.mul_smul, mul_one] at h4 ⊢
    rw [hd, Matrix.mul_smul, mul_one, ← h4, Matrix.smul_mul]
    module

lemma hsT_nonneg (hB : R.Basic) (n : ℕ) (X : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) : 0 ≤ R.hsT n X := by
  have := T_pos hB n
  exact mul_nonneg (by positivity) (hsNormSq_nonneg _)

/-- The Hilbert-Schmidt norm as an average over the columns. -/
lemma hsT_col (n : ℕ) (X : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ) :
    avg (R.L n) (fun x => (R.T n)⁻¹ * ∑ y, ‖X y x‖ ^ 2) = R.hsT n X := by
  rw [hsT, avg, ← Finset.mul_sum, hsNormSq, Finset.sum_comm, mul_inv]; ring

/-- `T g` has bounded normalized Hilbert-Schmidt norm. -/
lemma hsT_g (h : R.Ctx c C θ e δ) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) : R.hsT n ((R.T n : ℂ) • R.gf n z.1 z.2) ≤ G2 c C := by
  have hT := T_pos h.bs n
  rw [← hsT_col]
  calc _ ≤ avg (R.L n) fun _ => G2 c C := avg_mono fun x => ?_
    _ = _ := avg_const _
  refine le_trans (le_of_eq ?_) ((h.krec hz).sum_g' x)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le, mul_pow, gf]
  field_simp

/-- Restriction to energies with `Im z ≥ γ`. -/
def cutE (γ : ℝ) (z : ℝ → ℂ) (E a : ℝ) : ℝ := if γ ≤ (z E).im then a else 0

lemma cutE_mono {γ : ℝ} {z : ℝ → ℂ} {E a b : ℝ} (hb : 0 ≤ b) (h : γ ≤ (z E).im → a ≤ b) : cutE γ z E a ≤ b := by
  unfold cutE; split_ifs with h1
  · exact h h1
  · exact hb

/-- The resolvent is reconstructed from the final Green matrix, in the double limit. -/
theorem total_van (h : R.Ctx c C θ e δ) {Ar Lm : ℕ → R.MatF} {K : ℕ → ℝ} (P : R.PathF Ar Lm K) {z : ℝ → ℂ} {Cz : ℝ}
    (hb : ∀ E, ‖z E‖ ≤ Cz) (hD : R.Damped z)
    (o1 : R.Van fun r n ω E => R.hsT n ((1 - R.YJ r n ω E) * Damp.Rm (torusHam_herm (R.L n) σ (R.sgn n ω)) E (R.T n)))
    (o2 : R.Van fun r n ω E => R.hsT n (Damp.Rm (torusHam_herm (R.L n) σ (R.sgn n ω)) E (R.T n) * (1 - R.YJ r n ω E)))
    {γ : ℝ} (hγ : 0 < γ) :
    R.Van fun r n ω E => cutE γ z E (R.hsT n (R.Cm z n ω E - Ar r n ω E * ((R.T n : ℂ) • R.gf n ω E) * (Ar r n ω E)ᵀ)) := by
  have hCz : 0 ≤ Cz := (norm_nonneg _).trans (hb 0)
  set κ := 8 * (1 + (Cz + 1) * γ⁻¹) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set m : ℕ → ℝ := fun r => 4 * (K r * ((1 + Cz * γ⁻¹) * K r) + K r * ((1 + Cz * γ⁻¹) * 1)) ^ 2 with hm
  have t1 : R.Van fun r n _ _ => m r * R.T n := Van.of_det h.bs fun r => by simpa using h.bs.T_lim.const_mul (m r)
  have t2 : R.Van fun r n ω E => 2 * (K r ^ 2 * K r ^ 2) *
      (if γ ≤ (z E).im then R.hsT n (R.PD n ω E * R.Cm z n ω E * R.PD n ω E - (R.T n : ℂ) • R.gf n ω E) else 0) :=
    Van.of_neg0 fun r => (hD γ hγ).smul (by positivity)
  refine ((((o1.add o2).smul hκ0).add t1).add t2).mono (Eventually.of_forall fun r => ?_)
  filter_upwards [P.dec r, P.op r, P.act r] with n p1 p2 p3 w hw
  have hT := T_pos h.bs n
  have hn := fun X => hsT_nonneg h.bs n X
  obtain ⟨q1, q2, q3, q4⟩ := p2 w hw
  refine cutE_mono ?_ fun hE => ?_
  · have := mul_nonneg (sq_nonneg (K r)) (sq_nonneg (K r))
    have : 0 ≤ m r := by rw [hm]; positivity
    refine add_nonneg (add_nonneg (mul_nonneg hκ0 (add_nonneg (hn _) (hn _))) (mul_nonneg this hT.le)) (mul_nonneg (by positivity) ?_)
    split_ifs
    · exact hn _
    · exact le_rfl
  · rw [ite_eq_left hE]
    have hs := cm_sys (σ := σ) (R.L n) (R.sgn n w.1) (E := w.2) hT hγ hE (hb w.2)
    have hA : Ar r n w.1 w.2 * projMat (R.fin n w.1 w.2).D = Ar r n w.1 w.2 := by
      ext x y
      rw [projMat, Matrix.mul_diagonal]
      split_ifs with hy
      · rw [mul_one]
      · rw [p3 w hw x y hy, mul_zero]
    have h1 := hs.total (J := torusGoodSet (R.L n) (R.fin n w.1 w.2).D r) (G := (R.T n : ℂ) • R.gf n w.1 w.2)
      (torusHam_symm (R.L n) σ (R.sgn n w.1)) (p1 w hw) hA q1 q2 q3 q4
    have hN : (Fintype.card (Torus3D (R.L n)) : ℝ) = (R.L n : ℝ) ^ 3 := by rw [card_torus3D]; push_cast; rfl
    have hL : (0 : ℝ) < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (R.T n * (R.L n : ℝ) ^ 3)⁻¹ by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hN]
    have key : ∀ N a b s k t : ℝ, 0 < N → (R.T n * N)⁻¹ * (κ * (a + b) + 4 * (R.T n ^ 2 * (N * s)) + 2 * (k * t)) =
        κ * ((R.T n * N)⁻¹ * a + (R.T n * N)⁻¹ * b) + 4 * s * R.T n + 2 * k * ((R.T n * N)⁻¹ * t) := fun N a b s k t hN0 => by
      field_simp
    exact key _ _ _ _ _ _ hL

/-! ### The profile -/

omit R in
lemma quad_qf (M : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (k : Fin 3 → ℝ) : quad (a • M) k = a * qf M k := by
  rw [quad_eq, qf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring

/-- The error of (21) at a site. -/
def err21 (R : RunData σ u v) (μ : ℝ → ℝ) (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) (ψ : ∀ n, Torus3D (R.L n) → ℂ) (U V : R.MatF)
    (n : ℕ) (ω : R.Ω) (E : ℝ) (x : Torus3D (R.L n)) : ℂ :=
  (R.T n : ℂ) * ∑ y, ψ n y * ((‖(U n ω E * R.gf n ω E * (V n ω E)ᵀ) x y‖ ^ 2 : ℝ) : ℂ) -
    ψ n x * (U n ω E * R.Gf n ω E * (U n ω E)ᴴ) x x * cavg (R.L n) (fun y => (V n ω E * R.Gf n ω E * (V n ω E)ᴴ) y y) * (amp μ A q E : ℂ)

/-- **One sample**: the deviation from the profile. -/
theorem prof_pt (h : R.Ctx c C θ e δ) (H : R.Hom c C θ μ A) {z : ℝ → ℂ} {Cz : ℝ} (hb : ∀ E, ‖z E‖ ≤ Cz) (w : Site3D →₀ ℂ) {k : Fin 3 → ℝ}
    {ψ : ∀ n, Torus3D (R.L n) → ℂ} (hψ : ∀ n x, ‖ψ n x‖ = 1) (V : R.MatF) {n : ℕ} {p : R.Ω × ℝ} (hp : p ∈ R.S n) (hz0 : 0 ≤ (z p.2).im)
    {ε : ℝ} (hε : 0 < ε) :
    avg (R.L n) (fun x => R.T n * (z p.2).im * ‖(∑ y, conj (ψ n x) * ψ n y * ((‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2 : ℝ) : ℂ)) -
      (((1 + quad ((μ p.2)⁻¹ • A p.2) k)⁻¹ * ∑ y, ‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2 : ℝ) : ℂ)‖) ≤
    Cz * (nrm (R.L n) (R.err21 μ A k ψ (fun n ω E => (srcM (R.L n) w)ᵀ * V n ω E) V n p.1 p.2) +
        nrm (R.L n) (R.err21 μ A 0 (fun _ _ => 1) (fun n ω E => (srcM (R.L n) w)ᵀ * V n ω E) V n p.1 p.2) +
      2 * ((1 + ε⁻¹) * (w1 w ^ 2 * R.hsT n (R.Cm z n p.1 p.2 - V n p.1 p.2 * ((R.T n : ℂ) • R.gf n p.1 p.2) * (V n p.1 p.2)ᵀ)) +
        ε * (w1 w ^ 2 * R.hsT n (R.Cm z n p.1 p.2)))) := by
  have hT := T_pos h.bs n
  have hTc : (R.T n : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hCz : (z p.2).im ≤ Cz := (Complex.abs_im_le_norm _ |> (le_abs_self _).trans).trans (hb _)
  have hCz0 : 0 ≤ Cz := hz0.trans hCz
  have hμ : 0 < μ p.2 := h.m0_pos.trans_le (H.μ_mem p.2).1
  have hA := (H.A_nn p.2 k).1
  set S := srcM (R.L n) w with hS
  set B := R.Cm z n p.1 p.2 with hB
  set W := V n p.1 p.2 * ((R.T n : ℂ) • R.gf n p.1 p.2) * (V n p.1 p.2)ᵀ with hW
  set q := (1 + quad ((μ p.2)⁻¹ • A p.2) k)⁻¹ with hq
  have hquad : quad ((μ p.2)⁻¹ • A p.2) k = (μ p.2)⁻¹ * qf (A p.2) k := quad_qf _ _ _
  have hq2 : 1 ≤ 1 + quad ((μ p.2)⁻¹ • A p.2) k := by rw [hquad]; linarith [mul_nonneg (inv_nonneg.2 hμ.le) hA]
  have hq0 : 0 ≤ q := inv_nonneg.2 (zero_le_one.trans hq2)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hq2
  have hamp : q * amp μ A 0 p.2 = amp μ A k p.2 := by
    have h0 : qf (A p.2) 0 = 0 := by simp [qf]
    rw [hq, hquad, amp, amp, h0, add_zero, ← mul_inv]
    congr 1; field_simp
  -- the columns
  have hcol : ∀ x y, ‖(B * S) y x‖ ^ 2 = R.T n ^ 2 * ‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2 := fun x y => by
    have e : (B * S) y x = (R.T n : ℂ) * colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y := by
      rw [hB, Cm, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; rfl
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le, mul_pow]
  set Z := (S)ᵀ * V n p.1 p.2 * R.gf n p.1 p.2 * (V n p.1 p.2)ᵀ with hZ
  have hcol' : ∀ x y, ‖(W * S) y x‖ ^ 2 = R.T n ^ 2 * ‖Z x y‖ ^ 2 := fun x y => by
    have hg : (R.gf n p.1 p.2)ᵀ = R.gf n p.1 p.2 := (h.krec hp).fin.symm
    have e : (W * S)ᵀ = (R.T n : ℂ) • Z := by
      rw [hW, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul, hg,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hZ]
      simp only [Matrix.mul_assoc]
    have e' : (W * S) y x = (R.T n : ℂ) * Z x y := congrFun (congrFun e x) y
    rw [e', norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le, mul_pow]
  set E1 := R.err21 μ A k ψ (fun n ω E => (srcM (R.L n) w)ᵀ * V n ω E) V n p.1 p.2 with hE1
  set E0 := R.err21 μ A 0 (fun _ _ => 1) (fun n ω E => (srcM (R.L n) w)ᵀ * V n ω E) V n p.1 p.2 with hE0
  have hpt : ∀ x, R.T n * (z p.2).im * ‖(∑ y, conj (ψ n x) * ψ n y * ((‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2 : ℝ) : ℂ)) -
      ((q * ∑ y, ‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2 : ℝ) : ℂ)‖ ≤
      Cz * (‖E1 x‖ + ‖E0 x‖ + 2 * ((1 + ε⁻¹) * ((R.T n)⁻¹ * ∑ y, ‖((B - W) * S) y x‖ ^ 2) + ε * ((R.T n)⁻¹ * ∑ y, ‖(B * S) y x‖ ^ 2))) := fun x => by
    have hψx : conj (ψ n x) * ψ n x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ]; simp
    have hψ' : ‖conj (ψ n x)‖ = 1 := by rw [RCLike.norm_conj, hψ]
    have h1 := Damp.dev_cmp (ψ := ψ n) (a := fun y => (B * S) y x) (b := fun y => (W * S) y x) (hψ n) hψ' hq0 hq1 hε
    simp only [hcol, hcol', ← Matrix.sub_apply, ← Matrix.sub_mul] at h1
    have e1 : ∀ f : Torus3D (R.L n) → ℝ, (∑ y, conj (ψ n x) * ψ n y * ((R.T n ^ 2 * f y : ℝ) : ℂ)) - ((q * ∑ y, R.T n ^ 2 * f y : ℝ) : ℂ) =
        ((R.T n ^ 2 : ℝ) : ℂ) * ((∑ y, conj (ψ n x) * ψ n y * ((f y : ℝ) : ℂ)) - ((q * ∑ y, f y : ℝ) : ℂ)) := fun f => by
      rw [← Finset.mul_sum, mul_sub]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by push_cast; ring
      · push_cast; ring
    rw [e1, e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
    have e2 : (R.T n : ℂ) * ((∑ y, conj (ψ n x) * ψ n y * ((‖Z x y‖ ^ 2 : ℝ) : ℂ)) - ((q * ∑ y, ‖Z x y‖ ^ 2 : ℝ) : ℂ)) =
        conj (ψ n x) * E1 x - (q : ℂ) * E0 x := by
      rw [hE1, hE0, err21, err21, ← hamp]
      set g1 := ((S)ᵀ * V n p.1 p.2 * R.Gf n p.1 p.2 * ((S)ᵀ * V n p.1 p.2)ᴴ) x x
      set g2 := cavg (R.L n) fun y => (V n p.1 p.2 * R.Gf n p.1 p.2 * (V n p.1 p.2)ᴴ) y y
      change _ = conj (ψ n x) * ((R.T n : ℂ) * ∑ y, ψ n y * ((‖Z x y‖ ^ 2 : ℝ) : ℂ) - ψ n x * g1 * g2 * ((q * amp μ A 0 p.2 : ℝ) : ℂ)) -
        (q : ℂ) * ((R.T n : ℂ) * ∑ y, 1 * ((‖Z x y‖ ^ 2 : ℝ) : ℂ) - 1 * g1 * g2 * ((amp μ A 0 p.2 : ℝ) : ℂ))
      have e3 : ∑ y, conj (ψ n x) * ψ n y * ((‖Z x y‖ ^ 2 : ℝ) : ℂ) = conj (ψ n x) * ∑ y, ψ n y * ((‖Z x y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
      simp only [one_mul]
      rw [e3, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum]
      linear_combination (g1 * g2 * (q : ℂ) * ((amp μ A 0 p.2 : ℝ) : ℂ)) * hψx
    have e4 : R.T n * ‖(∑ y, conj (ψ n x) * ψ n y * ((‖Z x y‖ ^ 2 : ℝ) : ℂ)) - ((q * ∑ y, ‖Z x y‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖E1 x‖ + ‖E0 x‖ := by
      have := congrArg norm e2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le] at this
      rw [this]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, hψ', one_mul]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0]; exact mul_le_of_le_one_left (norm_nonneg _) hq1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hT.le)
    simp only [hcol]
    set a1 := ‖(∑ y, conj (ψ n x) * ψ n y * ((‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2 : ℝ) : ℂ)) -
      ((q * ∑ y, ‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2 : ℝ) : ℂ)‖
    set a2 := ‖(∑ y, conj (ψ n x) * ψ n y * ((‖Z x y‖ ^ 2 : ℝ) : ℂ)) - ((q * ∑ y, ‖Z x y‖ ^ 2 : ℝ) : ℂ)‖
    set s1 := ∑ y, ‖((B - W) * S) y x‖ ^ 2
    set s2 := ∑ y, R.T n ^ 2 * ‖colT (R.L n) σ w (R.T n) z (R.sgn n p.1) p.2 x y‖ ^ 2
    have h3 : R.T n * a1 ≤ ‖E1 x‖ + ‖E0 x‖ + 2 * ((1 + ε⁻¹) * ((R.T n)⁻¹ * s1) + ε * ((R.T n)⁻¹ * s2)) := by
      have e5 : (R.T n)⁻¹ * (R.T n ^ 2 * a1) = R.T n * a1 := by field_simp
      have e6 : (R.T n)⁻¹ * (R.T n ^ 2 * a2 + 2 * ((1 + ε⁻¹) * s1 + ε * s2)) =
          R.T n * a2 + 2 * ((1 + ε⁻¹) * ((R.T n)⁻¹ * s1) + ε * ((R.T n)⁻¹ * s2)) := by field_simp
      rw [e5, e6] at h2
      linarith
    have h4 : 0 ≤ R.T n * a1 := mul_nonneg hT.le (norm_nonneg _)
    calc R.T n * (z p.2).im * a1 = (z p.2).im * (R.T n * a1) := by ring
      _ ≤ Cz * (R.T n * a1) := mul_le_mul_of_nonneg_right hCz h4
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hCz0
  refine (avg_mono hpt).trans ?_
  have hSop := srcM_op (R.L n) w
  have hbd : ∀ X, R.hsT n (X * S) ≤ w1 w ^ 2 * R.hsT n X := fun X => by
    have h1 := hsNormSq_mul_le_hsNormSq_mul_opNormSq (A := X) hSop
    have h2 : (0 : ℝ) ≤ (R.T n * (R.L n : ℝ) ^ 3)⁻¹ := by positivity
    rw [hsT, hsT]
    calc _ ≤ (R.T n * (R.L n : ℝ) ^ 3)⁻¹ * (hsNormSq X * w1 w ^ 2) := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  have e7 : avg (R.L n) (fun x => Cz * (‖E1 x‖ + ‖E0 x‖ + 2 * ((1 + ε⁻¹) * ((R.T n)⁻¹ * ∑ y, ‖((B - W) * S) y x‖ ^ 2) +
      ε * ((R.T n)⁻¹ * ∑ y, ‖(B * S) y x‖ ^ 2)))) = Cz * (avg (R.L n) (fun x => ‖E1 x‖) + avg (R.L n) (fun x => ‖E0 x‖) +
      2 * ((1 + ε⁻¹) * R.hsT n ((B - W) * S) + ε * R.hsT n (B * S))) := by
    rw [← hsT_col, ← hsT_col]
    simp only [avg_smul, avg_add]
  rw [e7]
  refine mul_le_mul_of_nonneg_left ?_ hCz0
  have i1 := avg_le_nrm E1
  have i2 := avg_le_nrm E0
  have i3 := mul_le_mul_of_nonneg_left (hbd (B - W)) (show 0 ≤ 1 + ε⁻¹ by positivity)
  have i4 := mul_le_mul_of_nonneg_left (hbd B) hε.le
  linarith

/-- **From the removal of the damping to the profile on the torus.** The conclusion is the field `prof` of `TorusProfile`. -/
theorem prof_of_damped (h : R.Ctx c C θ e δ) (hr : R.Rows e) (H : R.Hom c C θ μ A) {Ar Lm : ℕ → R.MatF} {K : ℕ → ℝ}
    (P : R.PathF Ar Lm K) {z : ℝ → ℂ} {Cz : ℝ} (hb : ∀ E, ‖z E‖ ≤ Cz) (hD : R.Damped z)
    (o1 : R.Van fun r n ω E => R.hsT n ((1 - R.YJ r n ω E) * Damp.Rm (torusHam_herm (R.L n) σ (R.sgn n ω)) E (R.T n)))
    (o2 : R.Van fun r n ω E => R.hsT n (Damp.Rm (torusHam_herm (R.L n) σ (R.sgn n ω)) E (R.T n) * (1 - R.YJ r n ω E))) :
    ∀ (k : Fin 3 → ℝ) (ψ : ∀ n, Torus3D (R.L n) → ℂ) (ep : ℕ → Site3D → ℂ), R.PhaseT k ψ ep →
    ∀ (w : Site3D →₀ ℂ), ∀ γ > 0, R.Neg0 fun n ω E => if γ ≤ (z E).im then avg (R.L n) fun x =>
      R.T n * (z E).im * ‖(∑ y, conj (ψ n x) * ψ n y * ((‖colT (R.L n) σ w (R.T n) z (R.sgn n ω) E x y‖ ^ 2 : ℝ) : ℂ)) -
        (((1 + quad ((μ E)⁻¹ • A E) k)⁻¹ * ∑ y, ‖colT (R.L n) σ w (R.T n) z (R.sgn n ω) E x y‖ ^ 2 : ℝ) : ℂ)‖ else 0 := by
  intro k ψ ep hψ w γ hγ ε₀ hε₀
  have hCz : 0 ≤ Cz := (norm_nonneg _).trans (hb 0)
  have hG : 0 ≤ G2 c C := by have := h.c0; unfold G2; positivity
  have hℓ := R.ℓ_nonneg
  have hw := w1_nonneg w
  have hV := total_van h P hb hD o1 o2 hγ
  -- a bound for the resolvent in first mean
  obtain ⟨r₀, hr₀⟩ := (hV 1 one_pos).exists
  set b := 2 * (K r₀ ^ 2 * K r₀ ^ 2 * G2 c C) with hbd
  have hb0 : 0 ≤ b := by positivity
  have hB : ∀ᶠ n in atTop, R.MeanLe n (fun ω E => cutE γ z E (R.hsT n (R.Cm z n ω E))) (2 * 1 + b * R.ℓ) := by
    filter_upwards [hr₀, P.op r₀] with n h1 h2
    refine ((h1.smul zero_le_two).add (MeanLe.const h.bs n hb0) (by norm_num) (mul_nonneg hb0 hℓ)).mono (fun p hp => ?_) le_rfl
    have hT := T_pos h.bs n
    obtain ⟨q1, q2, -, -⟩ := h2 p hp
    refine cutE_mono (add_nonneg (mul_nonneg zero_le_two ?_) hb0) fun hE' => ?_
    · unfold cutE; split_ifs
      · exact hsT_nonneg h.bs n _
      · exact le_rfl
    · rw [cutE, ite_eq_left hE']
      set X := Ar r₀ n p.1 p.2 * ((R.T n : ℂ) • R.gf n p.1 p.2) * (Ar r₀ n p.1 p.2)ᵀ with hX
      have h3 : hsNormSq (R.Cm z n p.1 p.2) ≤ 2 * hsNormSq (R.Cm z n p.1 p.2 - X) + 2 * hsNormSq X := by
        have := hsNormSq_add_le (R.Cm z n p.1 p.2 - X) X
        rwa [sub_add_cancel] at this
      have h4 : hsNormSq X ≤ K r₀ ^ 2 * K r₀ ^ 2 * hsNormSq ((R.T n : ℂ) • R.gf n p.1 p.2) := by
        refine (hsNormSq_mul_le_hsNormSq_mul_opNormSq q2).trans ?_
        have := mul_le_mul_of_nonneg_right (hsNormSq_mul_le_opNormSq_mul_hsNormSq (B := (R.T n : ℂ) • R.gf n p.1 p.2) q1) (sq_nonneg (K r₀))
        linarith
      have h5 := hsT_g h hp
      have h6 : (0 : ℝ) ≤ (R.T n * (R.L n : ℝ) ^ 3)⁻¹ := by positivity
      have h7 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 zero_le_two))) h6
      have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * (K r₀ ^ 2 * K r₀ ^ 2) by positivity)
      rw [hsT] at h8 ⊢
      rw [hsT]
      linarith
  set b' := 2 * 1 + b * R.ℓ with hb'
  have hb'0 : 0 < b' := by positivity
  set ε := ε₀ / (2 * (2 * Cz * w1 w ^ 2 + 1) * b') with hε
  have hε0 : 0 < ε := by positivity
  -- the terms which vanish
  have hN : ∀ r, R.Neg0 fun n ω E => nrm (R.L n) (R.err21 μ A k ψ (fun n ω E => (srcM (R.L n) w)ᵀ * Ar r n ω E) (Ar r) n ω E) := fun r =>
    im21 h hr H k ψ ep hψ _ _ ((P.loc r).src h w) ((P.act r).src w) (P.loc r) (P.act r)
  have hN0 : ∀ r, R.Neg0 fun n ω E => nrm (R.L n) (R.err21 μ A 0 (fun _ _ => 1) (fun n ω E => (srcM (R.L n) w)ᵀ * Ar r n ω E) (Ar r) n ω E) := fun r =>
    im21 h hr H 0 _ _ R.phase_one _ _ ((P.loc r).src h w) ((P.act r).src w) (P.loc r) (P.act r)
  have hS := (((Van.of_neg0 hN).add (Van.of_neg0 hN0)).smul hCz).add (hV.smul (show 0 ≤ Cz * (2 * ((1 + ε⁻¹) * w1 w ^ 2)) by positivity))
  obtain ⟨r, hr1⟩ := (hS (ε₀ / 2) (by positivity)).exists
  filter_upwards [hr1, hB] with n h1 h2
  refine (h1.add (h2.smul (show 0 ≤ Cz * (2 * (ε * w1 w ^ 2)) by positivity)) (by positivity) (by positivity)).mono (fun p hp => ?_) ?_
  · by_cases hE' : γ ≤ (z p.2).im
    · rw [ite_eq_left hE']
      refine (prof_pt h H hb w hψ.norm_one (Ar r) hp (hγ.le.trans hE') hε0).trans (le_of_eq ?_)
      simp only [cutE, ite_eq_left hE']
      ring
    · rw [ite_eq_right hE']
      simp only [cutE, ite_eq_right hE', mul_zero, add_zero]
      exact mul_nonneg hCz (add_nonneg (nrm_nonneg _) (nrm_nonneg _))
  · have h3 : Cz * (2 * (ε * w1 w ^ 2)) * b' ≤ ε₀ / 2 := by
      have e1 : ε * (2 * (2 * Cz * w1 w ^ 2 + 1) * b') = ε₀ := by rw [hε]; field_simp
      nlinarith [mul_pos hε0 hb'0]
    linarith

end RunData

end

end Anderson3D.Diffu
