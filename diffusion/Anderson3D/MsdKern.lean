import Anderson3D.MsdCut
import Anderson3D.AugSweepStack

/-!
# Two jumps of one slot

Moment proof, steps 8 and 9, for abstract data. All kernels of a jump at the pivot `x` are bounded in the
form `ℓ²` norm of `f X` at most the geometric mean of two images of `f`, taken at sites near `x` (`Piece`). A product
`f X Z Y g` is then at most the row bound of `Z` times the two `ℓ²` norms, so no weight has to be carried through `Z`.
For the main term a signed sum over one end gives a gain (`signed_sq`); the cut decides on which side it is taken.
-/

namespace Anderson3D.Msd

open Finset Anderson3D.AugSweep
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V]

/-- The squared moduli of a kernel. -/
def sqM (h : Matrix V V ℂ) : Matrix V V ℝ := fun i j => ‖h i j‖ ^ 2

/-- One or two steps. -/
def twoM (h : Matrix V V ℂ) : Matrix V V ℝ := sqM h + sqM h * sqM h

variable {h : Matrix V V ℂ} {a R W O : ℝ}

lemma sqM_nn (i j : V) : 0 ≤ sqM h i j := sq_nonneg _

lemma sqM_symm (hK : Ker h a R W O) (i j : V) : sqM h i j = sqM h j i := by unfold sqM; rw [hK.symm]

lemma twoM_nn (i j : V) : 0 ≤ twoM h i j := by
  unfold twoM
  rw [Matrix.add_apply, Matrix.mul_apply]
  exact add_nonneg (sqM_nn _ _) (sum_nonneg fun k _ => mul_nonneg (sqM_nn _ _) (sqM_nn _ _))

lemma img_sqM_le {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (x : V) : img f (sqM h) x ≤ img f (twoM h) x :=
  img_mono hf (fun i j => by
    unfold twoM
    rw [Matrix.add_apply, Matrix.mul_apply]
    exact le_add_of_nonneg_right (sum_nonneg fun k _ => mul_nonneg (sqM_nn _ _) (sqM_nn _ _))) x

lemma img_sqM2_le {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (x : V) : img (img f (sqM h)) (sqM h) x ≤ img f (twoM h) x := by
  rw [img_mul]
  exact img_mono hf (fun i j => by
    unfold twoM
    rw [Matrix.add_apply]
    exact le_add_of_nonneg_left (sqM_nn _ _)) x

/-! ### Square sums -/

/-- A linear term. -/
theorem lin_sq {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (y z : V) :
    ∑ l, (∑ i, f i * (‖h i y‖ * ‖h l z‖ * ‖h i l‖)) ^ 2 ≤ img f (twoM h) y * img f (twoM h) z := by
  have h1 : ∀ l, (∑ i, f i * (‖h i y‖ * ‖h l z‖ * ‖h i l‖)) ^ 2 ≤
      img f (sqM h) y * (img f (sqM h) l * sqM h l z) := fun l => by
    have e : ∑ i, f i * (‖h i y‖ * ‖h l z‖ * ‖h i l‖) =
        ‖h l z‖ * ∑ i, (Real.sqrt (f i) * ‖h i y‖) * (Real.sqrt (f i) * ‖h i l‖) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      calc _ = (Real.sqrt (f i) * Real.sqrt (f i)) * (‖h i y‖ * ‖h l z‖ * ‖h i l‖) := by rw [Real.mul_self_sqrt (hf i)]
        _ = _ := by ring
    have e2 : ∀ y, ∑ i, (Real.sqrt (f i) * ‖h i y‖) ^ 2 = img f (sqM h) y := fun y =>
      sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hf i)]; rfl
    have h2 := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (f i) * ‖h i y‖) (fun i => Real.sqrt (f i) * ‖h i l‖)
    rw [e2, e2] at h2
    rw [e, mul_pow]
    exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by unfold sqM; ring)
  calc _ ≤ ∑ l, img f (sqM h) y * (img f (sqM h) l * sqM h l z) := sum_le_sum fun l _ => h1 l
    _ = img f (sqM h) y * img (img f (sqM h)) (sqM h) z := by rw [← mul_sum]; rfl
    _ ≤ _ := mul_le_mul (img_sqM_le hf y) (img_sqM2_le hf z)
        (img_nn (img_nn hf fun _ _ => sqM_nn _ _) (fun _ _ => sqM_nn _ _) z) (img_nn hf (fun _ _ => twoM_nn _ _) y)

/-- A quadratic term. -/
theorem quad_sq' (hK : Ker h a R W O) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (y y' z z' : V) :
    ∑ l, (∑ i, f i * (‖h i y‖ * ‖h i y'‖ * (‖h l z‖ * ‖h l z'‖))) ^ 2 ≤
      a ^ 2 * R * (img f (twoM h) y * img f (twoM h) y') := by
  have e2 : ∀ y, ∑ i, (Real.sqrt (f i) * ‖h i y‖) ^ 2 = img f (sqM h) y := fun y =>
    sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hf i)]; rfl
  have hG : ∀ y, 0 ≤ img f (sqM h) y := fun y => img_nn hf (fun _ _ => sqM_nn _ _) y
  have h0 := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (f i) * ‖h i y‖) (fun i => Real.sqrt (f i) * ‖h i y'‖)
  rw [e2, e2] at h0
  have h1 : ∀ l, (∑ i, f i * (‖h i y‖ * ‖h i y'‖ * (‖h l z‖ * ‖h l z'‖))) ^ 2 ≤
      a ^ 2 * ‖h z l‖ ^ 2 * (img f (sqM h) y * img f (sqM h) y') := fun l => by
    have e : ∑ i, f i * (‖h i y‖ * ‖h i y'‖ * (‖h l z‖ * ‖h l z'‖)) =
        (‖h l z‖ * ‖h l z'‖) * ∑ i, (Real.sqrt (f i) * ‖h i y‖) * (Real.sqrt (f i) * ‖h i y'‖) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      calc _ = (Real.sqrt (f i) * Real.sqrt (f i)) * (‖h i y‖ * ‖h i y'‖ * (‖h l z‖ * ‖h l z'‖)) := by
            rw [Real.mul_self_sqrt (hf i)]
        _ = _ := by ring
    rw [e, mul_pow]
    refine mul_le_mul ?_ h0 (sq_nonneg _) (by positivity)
    rw [mul_pow, hK.symm l z, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hK.entry _ _) 2) (sq_nonneg _)
  calc _ ≤ ∑ l, a ^ 2 * ‖h z l‖ ^ 2 * (img f (sqM h) y * img f (sqM h) y') := sum_le_sum fun l _ => h1 l
    _ = a ^ 2 * (∑ l, ‖h z l‖ ^ 2) * (img f (sqM h) y * img f (sqM h) y') := by rw [mul_sum, sum_mul]
    _ ≤ a ^ 2 * R * (img f (twoM h) y * img f (twoM h) y') :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hK.row z) (sq_nonneg _))
        (mul_le_mul (img_sqM_le hf y) (img_sqM_le hf y') (hG _) (img_nn hf (fun _ _ => twoM_nn _ _) y))
        (mul_nonneg (hG _) (hG _)) (mul_nonneg (sq_nonneg _) hK.R0)

/-- The multiplier bound of a kernel. -/
lemma Ker.mult (hK : Ker h a R W O) (x : V) :
    OpNormLe (fun l i => h x l * h l i) (Real.sqrt (Real.sqrt (W * (O ^ 2 * R)))) := by
  classical
  refine diag_gram h (fun l => h x l) (mul_nonneg (sq_nonneg _) hK.R0) (hK.row4 x) fun i => ?_
  -- the row of `h h*` is the image of a row of `h`
  have h1 : ∀ l, ‖(h * hᴴ) i l‖ = ‖(h *ᵥ fun j => star (h i j)) l‖ := fun l => by
    have e : (h * hᴴ) i l = star ((h *ᵥ fun j => star (h i j)) l) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [e, norm_star]
  simp_rw [h1]
  have h2 := (Traces.opNormLe_iff_sq _ hK.op.1).1 hK.op fun j => star (h i j)
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold vecNormSq
  simp_rw [norm_star]
  exact hK.row i

/-- **The signed sum over one end.** -/
theorem signed_sq {β : ℝ} (hK : Ker h a R W O) (hβ : ∀ x, OpNormLe (fun l i => h x l * h l i) β) {f : V → ℝ} {b : ℝ}
    (hf : ∀ i, |f i| ≤ b) (x : V) (c : ℂ) :
    ∑ l, (∑ i, f i * (-2 * (c * (h i x * h l x * star (h i l))).re)) ^ 2 ≤ 4 * ‖c‖ ^ 2 * (β ^ 2 * (b ^ 2 * R)) := by
  set v : V → ℂ := fun i => star ((f i : ℂ) * h i x) with hv
  have h1 : ∀ l, |∑ i, f i * (-2 * (c * (h i x * h l x * star (h i l))).re)| ≤
      2 * ‖c‖ * ‖((fun l i => h x l * h l i : Matrix V V ℂ) *ᵥ v) l‖ := fun l => by
    have e : ∑ i, f i * (-2 * (c * (h i x * h l x * star (h i l))).re) =
        (-2 * (c * (h l x * ∑ i, (f i : ℂ) * h i x * star (h i l)))).re := by
      rw [mul_sum, mul_sum, mul_sum, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      have e1 : -2 * (c * (h l x * ((f i : ℂ) * h i x * star (h i l)))) =
          ((f i * (-2) : ℝ) : ℂ) * (c * (h i x * h l x * star (h i l))) := by push_cast; ring
      rw [e1, Complex.re_ofReal_mul]; ring
    have e2 : ((fun l i => h x l * h l i : Matrix V V ℂ) *ᵥ v) l = h x l * star (∑ i, (f i : ℂ) * h i x * star (h i l)) := by
      simp only [Matrix.mulVec, dotProduct, hv, star_sum, star_mul', star_star, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hK.symm l i]; ring
    rw [e, e2]
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_neg, hK.symm l x]
    norm_num
    ring
  have h2 := (Traces.opNormLe_iff_sq _ (hβ x).1).1 (hβ x) v
  have h3 : vecNormSq v ≤ b ^ 2 * R := by
    calc _ ≤ ∑ i, b ^ 2 * ‖h x i‖ ^ 2 := sum_le_sum fun i _ => by
          rw [hv]; dsimp only
          rw [norm_star, norm_mul, mul_pow, hK.symm i x, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf i) 2) (sq_nonneg _)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hK.row x) (sq_nonneg _)
  calc _ ≤ ∑ l, (2 * ‖c‖) ^ 2 * ‖((fun l i => h x l * h l i : Matrix V V ℂ) *ᵥ v) l‖ ^ 2 := sum_le_sum fun l _ => by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 l) 2
    _ = (2 * ‖c‖) ^ 2 * vecNormSq ((fun l i => h x l * h l i : Matrix V V ℂ) *ᵥ v) := by rw [← mul_sum]; rfl
    _ ≤ (2 * ‖c‖) ^ 2 * (β ^ 2 * (b ^ 2 * R)) := mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) (sq_nonneg _)
    _ = _ := by ring

/-! ### The middle factor -/

/-- A kernel with absolute rows and columns at most `κ` is bounded on `ℓ²`. -/
lemma schur {Z : Matrix V V ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hr : ∀ i, ∑ j, |Z i j| ≤ κ) (hc : ∀ j, ∑ i, |Z i j| ≤ κ)
    {p q : V → ℝ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∑ l, p l ^ 2 ≤ A ^ 2) (hB : ∑ k, q k ^ 2 ≤ B ^ 2) :
    |∑ l, ∑ k, p l * Z l k * q k| ≤ κ * (A * B) := by
  have h1 : |∑ l, ∑ k, p l * Z l k * q k| ≤
      ∑ z : V × V, (Real.sqrt |Z z.1 z.2| * |p z.1|) * (Real.sqrt |Z z.1 z.2| * |q z.2|) := by
    rw [← sum_product', univ_product_univ]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
    rw [abs_mul, abs_mul]
    calc _ = |p z.1| * (Real.sqrt |Z z.1 z.2| * Real.sqrt |Z z.1 z.2|) * |q z.2| := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have e : ∀ r : V → ℝ, ∀ z : V × V, ∀ v : V, (Real.sqrt |Z z.1 z.2| * |r v|) ^ 2 = |Z z.1 z.2| * r v ^ 2 := fun r z v => by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have h2 : ∑ z : V × V, (Real.sqrt |Z z.1 z.2| * |p z.1|) ^ 2 ≤ (Real.sqrt κ * A) ^ 2 := by
    simp_rw [fun z : V × V => e p z z.1]
    rw [Fintype.sum_prod_type]
    calc _ = ∑ l, (∑ k, |Z l k|) * p l ^ 2 := sum_congr rfl fun l _ => (sum_mul _ _ _).symm
      _ ≤ ∑ l, κ * p l ^ 2 := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hr l) (sq_nonneg _)
      _ ≤ κ * A ^ 2 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hA hκ
      _ = _ := by rw [mul_pow, Real.sq_sqrt hκ]
  have h3 : ∑ z : V × V, (Real.sqrt |Z z.1 z.2| * |q z.2|) ^ 2 ≤ (Real.sqrt κ * B) ^ 2 := by
    simp_rw [fun z : V × V => e q z z.2]
    rw [Fintype.sum_prod_type, sum_comm]
    calc _ = ∑ k, (∑ l, |Z l k|) * q k ^ 2 := sum_congr rfl fun l _ => (sum_mul _ _ _).symm
      _ ≤ ∑ k, κ * q k ^ 2 := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hc l) (sq_nonneg _)
      _ ≤ κ * B ^ 2 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hB hκ
      _ = _ := by rw [mul_pow, Real.sq_sqrt hκ]
  refine h1.trans ((sum_mul_le_of_sq _ _ _ (by positivity) (by positivity) h2 h3).trans_eq ?_)
  calc _ = (Real.sqrt κ * Real.sqrt κ) * (A * B) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hκ]

/-! ### Pieces -/

/-- A nonnegative kernel attached to each pivot `x`, whose `ℓ²` bounds are images at sites near `x`. -/
structure Piece (h : Matrix V V ℂ) (B : V → Matrix V V ℝ) (σ σ' τ τ' : V ≃ V) : Prop where
  nn : ∀ x i l, 0 ≤ B x i l
  left : ∀ x (f : V → ℝ), (∀ i, 0 ≤ f i) →
    ∑ l, (∑ i, f i * B x i l) ^ 2 ≤ img f (twoM h) (σ x) * img f (twoM h) (σ' x)
  right : ∀ x (g : V → ℝ), (∀ i, 0 ≤ g i) →
    ∑ i, (∑ l, B x i l * g l) ^ 2 ≤ img g (twoM h) (τ x) * img g (twoM h) (τ' x)

theorem piece_lin (hK : Ker h a R W O) (σ τ : V ≃ V) :
    Piece h (fun x i l => ‖h i (σ x)‖ * ‖h l (τ x)‖ * ‖h i l‖) σ τ τ σ where
  nn x i l := by positivity
  left x f hf := lin_sq hf _ _
  right x g hg := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (lin_sq hg (τ x) (σ x))
    congr 1
    exact sum_congr rfl fun l _ => by rw [hK.symm i l]; ring

theorem piece_quad (hK : Ker h a R W O) (haR : a ^ 2 * R ≤ 1) (σ σ' τ τ' : V ≃ V) :
    Piece h (fun x i l => ‖h i (σ x)‖ * ‖h i (σ' x)‖ * (‖h l (τ x)‖ * ‖h l (τ' x)‖)) σ σ' τ τ' where
  nn x i l := by positivity
  left x f hf := (quad_sq' hK hf _ _ _ _).trans (mul_le_of_le_one_left
    (mul_nonneg (img_nn hf (fun _ _ => twoM_nn _ _) _) (img_nn hf (fun _ _ => twoM_nn _ _) _)) haR)
  right x g hg := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ((quad_sq' hK hg (τ x) (τ' x) (σ x) (σ' x)).trans
      (mul_le_of_le_one_left (mul_nonneg (img_nn hg (fun _ _ => twoM_nn _ _) _) (img_nn hg (fun _ _ => twoM_nn _ _) _)) haR))
    congr 1
    exact sum_congr rfl fun l _ => by ring

/-- A piece that is used at its left end only. In a product `J Z J` the outer index of both factors is a left end, by symmetry. -/
structure PieceL (h : Matrix V V ℂ) (B : V → Matrix V V ℝ) (σ σ' : V ≃ V) : Prop where
  nn : ∀ x i l, 0 ≤ B x i l
  left : ∀ x (f : V → ℝ), (∀ i, 0 ≤ f i) →
    ∑ l, (∑ i, f i * B x i l) ^ 2 ≤ img f (twoM h) (σ x) * img f (twoM h) (σ' x)

lemma Piece.toL {B : V → Matrix V V ℝ} {σ σ' τ τ' : V ≃ V} (hB : Piece h B σ σ' τ τ') : PieceL h B σ σ' := ⟨hB.nn, hB.left⟩

/-- **Three entries**, two at the outer index. The second entry at the inner index has been used for a gain. -/
theorem piece_three (hK : Ker h a R W O) (hR : 0 < R) (σ σ' τ : V ≃ V) :
    PieceL h (fun x i l => ‖h i (σ x)‖ * ‖h i (σ' x)‖ * ‖h l (τ x)‖ / Real.sqrt R) σ σ' where
  nn x i l := by positivity
  left x f hf := by
    have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
    have e2 : ∀ y, ∑ i, (Real.sqrt (f i) * ‖h i y‖) ^ 2 = img f (sqM h) y := fun y =>
      sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hf i)]; rfl
    have hG : ∀ y, 0 ≤ img f (sqM h) y := fun y => img_nn hf (fun _ _ => sqM_nn _ _) y
    have h0 := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (f i) * ‖h i (σ x)‖) (fun i => Real.sqrt (f i) * ‖h i (σ' x)‖)
    rw [e2, e2] at h0
    have e1 : ∑ i, Real.sqrt (f i) * ‖h i (σ x)‖ * (Real.sqrt (f i) * ‖h i (σ' x)‖) =
        ∑ i, f i * (‖h i (σ x)‖ * ‖h i (σ' x)‖) := sum_congr rfl fun i _ => by
      calc _ = Real.sqrt (f i) * Real.sqrt (f i) * (‖h i (σ x)‖ * ‖h i (σ' x)‖) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (hf i)]
    rw [e1] at h0
    have e3 : ∀ l, (∑ i, f i * (‖h i (σ x)‖ * ‖h i (σ' x)‖ * ‖h l (τ x)‖ / Real.sqrt R)) ^ 2 =
        (∑ i, f i * (‖h i (σ x)‖ * ‖h i (σ' x)‖)) ^ 2 * (‖h (τ x) l‖ ^ 2 / R) := fun l => by
      have e4 : ∑ i, f i * (‖h i (σ x)‖ * ‖h i (σ' x)‖ * ‖h l (τ x)‖ / Real.sqrt R) =
          (∑ i, f i * (‖h i (σ x)‖ * ‖h i (σ' x)‖)) * (‖h (τ x) l‖ / Real.sqrt R) := by
        rw [sum_mul, hK.symm (τ x) l]; exact sum_congr rfl fun i _ => by ring
      rw [e4, mul_pow, div_pow, Real.sq_sqrt hR.le]
    simp_rw [e3]
    rw [← mul_sum, ← sum_div]
    calc _ ≤ (∑ i, f i * (‖h i (σ x)‖ * ‖h i (σ' x)‖)) ^ 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hR).2 (hK.row _)) (sq_nonneg _)
      _ ≤ img f (sqM h) (σ x) * img f (sqM h) (σ' x) := by rw [mul_one]; exact h0
      _ ≤ _ := mul_le_mul (img_sqM_le hf _) (img_sqM_le hf _) (hG _) (img_nn hf (fun _ _ => twoM_nn _ _) _)

end

end Anderson3D.Msd
