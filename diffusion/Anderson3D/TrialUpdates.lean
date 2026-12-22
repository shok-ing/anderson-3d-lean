import Anderson3D.Defs
import AndersonTools.Replay
import AndersonTools.Traces
import AndersonTools.Freedman
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Anderson3D Trial Rank-1 Updates, Simultaneous Deletion & Survivor Forms
Formalization of the updates of one trial
(Sections 5 and 7 of the spectral paper):
1. **Trial Exponents, Coordinates & Gauge Conversion**.
2. **Coupled & Auxiliary Single-Slot Rank-1 Updates & Moments**.
3. **Simultaneous Deletion Woodbury Expansion & Cascade Moments**.
4. **Port Ward Identities & Weighted Gram Operator Norm**.
5. **3D Torus Fourier/Sobolev & Displacement Inequalities**.
6. **Survivor Records `J` and `L`, Idealized Means & Main Squared Sums**.
7. **Simultaneous Deletion Corrections, Single-Step Norms & Form Propagation**.
-/
namespace Anderson3D.TrialUpdates
open scoped BigOperators Matrix ComplexOrder
open Anderson3D
open AndersonTools
noncomputable section

/-! ## Section 1: Trial Exponents, Coordinates & Gauge Conversion -/

section ExponentsAndCoords
/-- Weighted Gram inequality (8) exponent margins: `4 η < 0.2 β` and `δ + 2 η < 0.7`. -/
theorem trial_gram_exponent_margins : 4 * Freedman.etaPar < (2 / 10 : ℝ) * Freedman.betaPar ∧ Freedman.deltaPar + 2 * Freedman.etaPar < (7 / 10 : ℝ) := by
  unfold Freedman.etaPar Freedman.betaPar Freedman.deltaPar; norm_num
/-- All trial-update & survivor-form exponent margins. -/
theorem trial_forms_exponent_margins : Freedman.sPar < 2 * Freedman.betaPar * Freedman.uPar ∧
    Freedman.sPar < Freedman.deltaPar / 4 + Freedman.etaPar / 2 - 12 * Freedman.uPar ∧ Freedman.sPar < (1 / 6 : ℝ) - 9 * Freedman.uPar ∧
    Freedman.aStarPar < (1 / 2 : ℝ) - 4 * Freedman.aPar - 48 * Freedman.uPar ∧ Freedman.aStarPar < 1 - 2 * Freedman.aPar - 72 * Freedman.uPar ∧
    150 * Freedman.uPar < 1 / (10 : ℝ) ^ 15 ∧ Freedman.sPar < 2 * Freedman.aPar ∧ Freedman.sPar < Freedman.deltaPar / 2 + Freedman.etaPar ∧ Freedman.sPar < (1 / 3 : ℝ) ∧
    Freedman.kPar < Freedman.aStarPar / 2 := by
  unfold Freedman.kPar Freedman.aStarPar Freedman.sPar Freedman.betaPar Freedman.uPar Freedman.deltaPar Freedman.etaPar Freedman.aPar; norm_num
/-- Existence of a color buffer `d`. -/
theorem trial_color_buffer_exists (Nc : ℕ) (hNc : 1 ≤ Nc) : ∃ d : ℝ, 0 < d ∧ d < min (1 / (10 : ℝ) ^ 27) (Freedman.etaPar / (100 * (Nc : ℝ))) ∧ ∀ l : ℕ, l ≤ Nc →
    Freedman.deltaPar / 2 + Freedman.etaPar / 8 < Freedman.deltaPar / 2 + Freedman.etaPar / 4 - (l : ℝ) * d :=
  Freedman.exists_color_buffer Nc hNc
/-- Site damping weight `p_i = Im(r_i) / |A_i|`. -/
def pSite (r A : ℂ) : ℝ := r.im / ‖A‖
/-- Physical rescaled Green matrix `W_{ij} = √A_i G_{ij} √A_j - 1_{i=j, i coupled} r_i`. -/
def physW {Ω : Type*} [DecidableEq Ω] (G : Matrix Ω Ω ℂ) (sqrtA r : Ω → ℂ) (isCoupled : Ω → Bool) : Matrix Ω Ω ℂ :=
  fun i j => sqrtA i * G i j * sqrtA j - if i = j ∧ isCoupled i = true then r i else 0
/-- Diagonal defect `U_i = W_{ii}` (coupled) or `W_{ii} - r_i / ℓ_i` (auxiliary). -/
def diagDefect {Ω : Type*} (W : Matrix Ω Ω ℂ) (r : Ω → ℂ) (ell : Ω → ℝ) (isCoupled : Ω → Bool) (i : Ω) : ℂ :=
  if isCoupled i = true then W i i else W i i - r i / (ell i : ℂ)
/-- Physical `h` matrix `h = √t · W`. -/
def physH {Ω : Type*} (t : ℝ) (W : Matrix Ω Ω ℂ) : Matrix Ω Ω ℂ := (Real.sqrt t : ℂ) • W
/-- Off-diagonal squared-modulus matrix `F°_{ij} = |h_{ij}|² 1_{i ≠ j}`. -/
def offDiagF {Ω : Type*} [DecidableEq Ω] (h : Matrix Ω Ω ℂ) : Matrix Ω Ω ℝ :=
  fun i j => if i = j then 0 else ‖h i j‖ ^ 2
/-- Weighted defect sum `S_i = ∑_j F°_{ij} |U_j|²` and fourth sum `H_i = ∑_j (F°_{ij})²`. -/
def weightedDefectS {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (U : Ω → ℂ) (i : Ω) : ℝ :=
  ∑ j : Ω, offDiagF h i j * ‖U j‖ ^ 2
def rowFourthSumH {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (i : Ω) : ℝ :=
  ∑ j : Ω, (offDiagF h i j) ^ 2
/-- Quarter-power `b^{1/4} = √(√b)` for nonnegative port masses `b`. -/
def qrt (b : ℝ) : ℝ := Real.sqrt (Real.sqrt b)
lemma qrt_nonneg (b : ℝ) : 0 ≤ qrt b := Real.sqrt_nonneg _
lemma qrt_sq (b : ℝ) : qrt b ^ 2 = Real.sqrt b := Real.sq_sqrt (Real.sqrt_nonneg b)
lemma qrt_mul_self (b : ℝ) : qrt b * qrt b = Real.sqrt b := Real.mul_self_sqrt (Real.sqrt_nonneg b)
/-- Port weight `P_v = √(b_v) · p_{π(v)}` and port matrix `T_{vz} = b_v^{1/4} b_z^{1/4} h_{π(v),π(z)}`. -/
def portP {Port Ω : Type*} (pi : Port → Ω) (b : Port → ℝ) (p : Ω → ℝ) (v : Port) : ℝ :=
  Real.sqrt (b v) * p (pi v)
def portT {Port Ω : Type*} (pi : Port → Ω) (b : Port → ℝ) (h : Matrix Ω Ω ℂ) : Matrix Port Port ℂ :=
  fun v z => ((qrt (b v) * qrt (b z) : ℝ) : ℂ) * h (pi v) (pi z)
/-- Entrywise squared modulus `F_{vz} = |T_{vz}|²` and entrywise square `K_{vz} = T_{vz}²`. -/
def entryF {Port : Type*} (T : Matrix Port Port ℂ) : Matrix Port Port ℝ := fun v z => ‖T v z‖ ^ 2
def entryK {Port : Type*} (T : Matrix Port Port ℂ) : Matrix Port Port ℂ := fun v z => (T v z) ^ 2
/-- Graph Laplacian matrix `D` with off-diagonal `-w_{vz}` and diagonal `∑_{z ≠ v} w_{vz}`. -/
def graphLaplacian {Port : Type*} [Fintype Port] [DecidableEq Port] (w : Port → Port → ℝ) : Matrix Port Port ℝ :=
  fun v z => if v = z then ∑ u : Port, if u = v then 0 else w v u else -w v z
/-- Port Dirichlet form `D(f) = (1/2) ∑_{v,z} P_v P_z F_{vz} |f_v - f_z|²` and local energy `E_x(f)`. -/
def portDirichlet {Port : Type*} [Fintype Port] (P : Port → ℝ) (F : Matrix Port Port ℝ) (f : Port → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : Port, ∑ z : Port, P v * P z * F v z * ‖f v - f z‖ ^ 2
def localEdgeEnergy {Port : Type*} [Fintype Port] (F : Matrix Port Port ℝ) (f : Port → ℂ) (x : Port) : ℝ :=
  ∑ i : Port, F i x * ‖f i - f x‖ ^ 2
lemma diagDefect_coupled_eq {Ω : Type*} [DecidableEq Ω] (G : Matrix Ω Ω ℂ) (sqrtA r : Ω → ℂ) (ell : Ω → ℝ) (isCoupled : Ω → Bool) {a t : ℝ} {i : Ω}
    (hc : isCoupled i = true) (hA : sqrtA i * sqrtA i = Replay.A_coupled a t (r i)) :
    diagDefect (physW G sqrtA r isCoupled) r ell isCoupled i = Replay.U_coupled a t (r i) (G i i) := by
  simp only [diagDefect, physW, hc, and_self, ↓reduceIte, Replay.U_coupled]; rw [← hA]; ring
lemma diagDefect_aux_eq {Ω : Type*} [DecidableEq Ω] (G : Matrix Ω Ω ℂ) (sqrtA r : Ω → ℂ) (ell : Ω → ℝ) (isCoupled : Ω → Bool) {i : Ω}
    (ha : isCoupled i = false) (hA : sqrtA i * sqrtA i = (ell i : ℂ)) : diagDefect (physW G sqrtA r isCoupled) r ell isCoupled i = Replay.U_aux (ell i) (r i) (G i i) := by
  simp only [diagDefect, physW, ha, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero, Replay.U_aux]; rw [← hA]; ring
lemma graphLaplacian_row_sum_zero {Port : Type*} [Fintype Port] [DecidableEq Port] (w : Port → Port → ℝ) (v : Port) : ∑ z : Port, graphLaplacian w v z = 0 := by
  unfold graphLaplacian; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]; simp only [↓reduceIte]
  have h1 : ∑ z ∈ Finset.univ.erase v, (if v = z then ∑ u : Port, if u = v then 0 else w v u else -w v z) = -(∑ z ∈ Finset.univ.erase v, w v z) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun z hz => by simp [Ne.symm (Finset.mem_erase.mp hz).1]
  have h2 : (∑ u : Port, if u = v then 0 else w v u) = ∑ z ∈ Finset.univ.erase v, w v z := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]; simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_erase.mp hz).1]
  rw [h1, h2]; ring
/-- Exact bilinear-to-Dirichlet form identity for any symmetric graph Laplacian. -/
theorem graphLaplacian_quadForm_eq_dirichlet {Port : Type*} [Fintype Port] [DecidableEq Port] (w : Port → Port → ℝ) (hsym : ∀ u v, w u v = w v u) (f : Port → ℂ) :
    (∑ v : Port, ∑ z : Port, (graphLaplacian w v z : ℂ) * star (f v) * f z).re = (1 / 2 : ℝ) * ∑ v : Port, ∑ z : Port, w v z * ‖f v - f z‖ ^ 2 := by
  have hrow : ∀ v : Port, (∑ z : Port, (graphLaplacian w v z : ℂ) * star (f v) * f z).re = ∑ z : Port, w v z * (‖f v‖ ^ 2 - (star (f v) * f z).re) := by
    intro v; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), Complex.add_re, Complex.re_sum]
    have hdiag : ((graphLaplacian w v v : ℂ) * star (f v) * f v).re = ∑ z ∈ Finset.univ.erase v, w v z * ‖f v‖ ^ 2 := by
      have hff : star (f v) * f v = ((‖f v‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hL : (graphLaplacian w v v : ℂ) * star (f v) * f v = ((graphLaplacian w v v * ‖f v‖ ^ 2 : ℝ) : ℂ) := by rw [mul_assoc, hff]; push_cast; ring
      rw [hL, Complex.ofReal_re, graphLaplacian]; simp only [↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]; simp only [↓reduceIte, zero_add, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_erase.mp hz).1]
    have hoff : ∑ z ∈ Finset.univ.erase v, ((graphLaplacian w v z : ℂ) * star (f v) * f z).re = ∑ z ∈ Finset.univ.erase v, -(w v z * (star (f v) * f z).re) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzv : v ≠ z := Ne.symm (Finset.mem_erase.mp hz).1
      simp only [graphLaplacian, hzv, ↓reduceIte, Complex.ofReal_neg, mul_assoc, neg_mul,
        Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hdiag, hoff, ← Finset.sum_add_distrib]; symm; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    have hself : w v v * (‖f v‖ ^ 2 - (star (f v) * f v).re) = 0 := by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; ring
    rw [hself, zero_add]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [Complex.re_sum]; simp_rw [hrow]
  have hswap : ∑ v : Port, ∑ z : Port, w v z * (‖f v‖ ^ 2 - (star (f v) * f z).re) = ∑ v : Port, ∑ z : Port, w v z * (‖f z‖ ^ 2 - (star (f z) * f v).re) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun v _ => by rw [hsym v z]
  have h2 : 2 * (∑ v : Port, ∑ z : Port, w v z * (‖f v‖ ^ 2 - (star (f v) * f z).re)) = ∑ v : Port, ∑ z : Port, w v z * ‖f v - f z‖ ^ 2 := by
    have hadd : 2 * (∑ v : Port, ∑ z : Port, w v z * (‖f v‖ ^ 2 - (star (f v) * f z).re)) = (∑ v : Port, ∑ z : Port, w v z * (‖f v‖ ^ 2 - (star (f v) * f z).re)) +
        (∑ v : Port, ∑ z : Port, w v z * (‖f z‖ ^ 2 - (star (f z) * f v).re)) := by rw [← hswap]; ring
    rw [hadd, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hns : ‖f v - f z‖ ^ 2 = ‖f v‖ ^ 2 + ‖f z‖ ^ 2 - 2 * (star (f v) * f z).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hre : (f v * starRingEnd ℂ (f z)).re = (star (f v) * f z).re := by rw [← Complex.conj_re (f v * starRingEnd ℂ (f z))]; simp [mul_comm]
      linarith
    have hcj : (star (f z) * f v).re = (star (f v) * f z).re := by rw [← Complex.conj_re (star (f z) * f v)]; simp [mul_comm]
    rw [hns, hcj]; ring
  linarith
/-- **Exact Coupled-to-Auxiliary Gauge Conversion**: `y` and `p = Im(r)/|A|` are preserved identically, and
`U^a = (ℓ / A) U^{old} + i (t_i |r|² Im(r) / ℓ)`. -/
theorem coupled_to_aux_exact_conversion (a t_i : ℝ) (r G_ii : ℂ) (hA : Replay.A_coupled a t_i r ≠ 0) : let A := Replay.A_coupled a t_i r
    let y : ℂ := (a : ℂ) - (t_i : ℂ) * r; let ell : ℝ := ‖A‖; let r_a : ℂ := ⟨ell ^ 2 * (r / A).re, r.im⟩; let a_a : ℝ := y.re + t_i * r_a.re
    ((a_a : ℂ) - (t_i : ℂ) * r_a = y) ∧
    (pSite r_a (ell : ℂ) = pSite r A) ∧
    (pSite r_a (ell : ℂ) * ell = r.im) ∧
    (Replay.U_aux ell r_a G_ii = ((ell : ℂ) / A) * Replay.U_coupled a t_i r G_ii + Complex.I * ((t_i * ‖r‖ ^ 2 * r.im / ell : ℝ) : ℂ)) := by
  intro A y ell r_a a_a; have hell_pos : 0 < ell := norm_pos_iff.mpr hA; have hell_ne : (ell : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hell_pos.ne'
  have hy_eq : (a_a : ℂ) - (t_i : ℂ) * r_a = y := by
    apply Complex.ext
    · simp only [a_a, r_a, y, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    · simp only [a_a, r_a, y, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hp_eq : pSite r_a (ell : ℂ) = pSite r A := by simp [pSite, r_a, ell]
  have hp_mul : pSite r_a (ell : ℂ) * ell = r.im := by rw [hp_eq, pSite, div_mul_cancel₀ _ hell_pos.ne']
  have hsplit : Replay.U_aux ell r_a G_ii - ((ell : ℂ) / A) * Replay.U_coupled a t_i r G_ii = (ell : ℂ) * (r / A) - r_a / (ell : ℂ) := by
    unfold Replay.U_aux Replay.U_coupled; change (ell : ℂ) * G_ii - r_a / (ell : ℂ) - ((ell : ℂ) / A) * (A * G_ii - r) = _
    have hA_ne : A ≠ 0 := hA; field_simp [hA_ne, hell_ne]; ring
  have hrem : (ell : ℂ) * (r / A) - r_a / (ell : ℂ) = Complex.I * ((t_i * ‖r‖ ^ 2 * r.im / ell : ℝ) : ℂ) := by
    have him := Replay.im_div_A_coupled a t_i r; apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.div_ofReal_re, Complex.I_re, Complex.I_im, r_a]
      field_simp [hell_pos.ne']; ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.div_ofReal_im, Complex.I_re, Complex.I_im, one_mul,
        zero_add, r_a]
      rw [him]; change ell * ((1 + t_i * ‖r‖ ^ 2) * r.im / ell ^ 2) - r.im / ell = _; field_simp [hell_pos.ne']; ring
  exact ⟨hy_eq, hp_eq, hp_mul, by linear_combination hsplit + hrem⟩
/-- **Stored-Data Coupled-to-Auxiliary Conversion Stability**. -/
theorem coupled_to_aux_stored_conversion (a t_i ell a_a ε : ℝ) (r : ℂ) (ht : 0 < t_i) (hA : Replay.A_coupled a t_i r ≠ 0) (hell : 0 < ell)
    (hε_ell : |ell - ‖Replay.A_coupled a t_i r‖| ≤ ε) : let A := Replay.A_coupled a t_i r
    let y : ℂ := (a : ℂ) - (t_i : ℂ) * r; let r_a : ℂ := ((a_a : ℂ) - y) / (t_i : ℂ); ((a_a : ℂ) - (t_i : ℂ) * r_a = y) ∧
    (r_a.im = r.im) ∧
    (pSite r_a (ell : ℂ) * ell = r.im) ∧
    (|pSite r_a (ell : ℂ) - pSite r A| ≤ (ε / (ell * ‖A‖)) * |r.im|) := by
  intro A y r_a; have ht_ne : (t_i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA; have hy_eq : (a_a : ℂ) - (t_i : ℂ) * r_a = y := by dsimp [r_a]; rw [mul_div_cancel₀ _ ht_ne]; ring
  have him_eq : r_a.im = r.im := by dsimp [r_a, y]; rw [Complex.div_ofReal_im]; simp [ht.ne']
  have hp_mul : pSite r_a (ell : ℂ) * ell = r.im := by rw [pSite, him_eq, Complex.norm_of_nonneg hell.le, div_mul_cancel₀ _ hell.ne']
  have hp_diff : |pSite r_a (ell : ℂ) - pSite r A| ≤ (ε / (ell * ‖A‖)) * |r.im| := by
    rw [pSite, pSite, him_eq, Complex.norm_of_nonneg hell.le]; rw [show r.im / ell - r.im / ‖A‖ = ((‖A‖ - ell) / (ell * ‖A‖)) * r.im by field_simp [hell.ne', hA_pos.ne']]
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hell hA_pos), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε_ell (mul_pos hell hA_pos).le) (abs_nonneg _)
  exact ⟨hy_eq, him_eq, hp_mul, hp_diff⟩
/-- **Exact Inter-Site Invariance of `D` Edge Weights Under Gauge Conversion**. -/
theorem conversion_intersite_weight_eq {Port Ω : Type*} [DecidableEq Ω] (pi : Port → Ω) (b : Port → ℝ) (hb : ∀ v, 0 ≤ b v)
    (G : Matrix Ω Ω ℂ) (sqrtA r : Ω → ℂ) (isCoupled : Ω → Bool) (hsqrtA_ne : ∀ i, sqrtA i ≠ 0) {t : ℝ} (ht : 0 ≤ t) {v z : Port} (hdiff : pi v ≠ pi z) :
    let A : Ω → ℂ := fun i => sqrtA i * sqrtA i
    let P := portP pi b (fun i => pSite (r i) (A i)); let T := portT pi b (physH t (physW G sqrtA r isCoupled))
    P v * P z * entryF T v z = b v * b z * t * (r (pi v)).im * (r (pi z)).im * ‖G (pi v) (pi z)‖ ^ 2 := by
  intro A P T; have hAv_ne : ‖A (pi v)‖ ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero (hsqrtA_ne _) (hsqrtA_ne _))
  have hAz_ne : ‖A (pi z)‖ ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero (hsqrtA_ne _) (hsqrtA_ne _))
  have hF : entryF T v z = Real.sqrt (b v) * Real.sqrt (b z) * t * ‖A (pi v)‖ * ‖A (pi z)‖ * ‖G (pi v) (pi z)‖ ^ 2 := by
    simp only [entryF, portT, physH, physW, T, hdiff, false_and, ↓reduceIte, sub_zero, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (qrt_nonneg _) (qrt_nonneg _)),
      Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, qrt_sq, Real.sq_sqrt ht, A]
    ring
  simp only [P, portP, pSite, hF]
  rw [show (Real.sqrt (b v) * ((r (pi v)).im / ‖A (pi v)‖)) * (Real.sqrt (b z) * ((r (pi z)).im / ‖A (pi z)‖)) *
      (Real.sqrt (b v) * Real.sqrt (b z) * t * ‖A (pi v)‖ * ‖A (pi z)‖ * ‖G (pi v) (pi z)‖ ^ 2) =
      (Real.sqrt (b v) * Real.sqrt (b v)) * (Real.sqrt (b z) * Real.sqrt (b z)) * t * (r (pi v)).im * (r (pi z)).im * ‖G (pi v) (pi z)‖ ^ 2 by field_simp [hAv_ne, hAz_ne]]
  rw [Real.mul_self_sqrt (hb v), Real.mul_self_sqrt (hb z)]
/-- **Same-Site Potential Difference Bound**: `∑_i |f_bit - f_res|² ≤ 2 ‖α‖₂²`. -/
theorem sum_same_site_diff_sq_le_two_alpha {Ω : Type*} [Fintype Ω] (α : Ω ⊕ Ω → ℂ) (v : Ω → ℂ) : let f : Ω ⊕ Ω → ℂ := fun p => α p + Sum.elim v v p
    ∑ i : Ω, ‖f (Sum.inl i) - f (Sum.inr i)‖ ^ 2 ≤ 2 * ∑ p : Ω ⊕ Ω, ‖α p‖ ^ 2 := by
  intro f; rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
  have hdiff : f (Sum.inl i) - f (Sum.inr i) = α (Sum.inl i) - α (Sum.inr i) := by simp [f]
  rw [hdiff]; have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (α (Sum.inl i)) (α (Sum.inr i))) 2; nlinarith [sq_nonneg (‖α (Sum.inl i)‖ - ‖α (Sum.inr i)‖)]

end ExponentsAndCoords

/-! ## Section 2: Coupled & Auxiliary Single-Slot Rank-1 Updates & Moments -/

section SingleSlotUpdates
/-- **Exact Coupled Slot Parameter Identities**. -/
theorem coupled_slot_scalar_identities (a t w q lam Δ : ℝ) (r G_xx : ℂ) (hwq : w + q = 1) (ha : a ^ 2 + t = lam ^ 2) (ha' : (a + Δ) ^ 2 + q * t = lam ^ 2)
    (h1 : 1 - (Δ : ℂ) * r ≠ 0) : let A := Replay.A_coupled a t r
    let r' := r / (1 - (Δ : ℂ) * r); let A' := Replay.A_coupled (a + Δ) (q * t) r'
    let U_x := Replay.U_coupled a t r G_xx; let xi := ((a + Δ : ℝ) : ℂ) - ((q * t : ℝ) : ℂ) * r' - ((a : ℂ) - (t : ℂ) * r); A' = A / (1 - (Δ : ℂ) * r) ^ 2 ∧
    pSite r' A' = pSite r A ∧
    xi = A * (Δ : ℂ) / (1 - (Δ : ℂ) * r) ∧
    1 + xi * G_xx = (1 + (Δ : ℂ) * U_x) / (1 - (Δ : ℂ) * r) ∧
    (1 + (Δ : ℂ) * U_x ≠ 0 → xi / (1 + xi * G_xx) = A * ((Δ : ℂ) / (1 + (Δ : ℂ) * U_x))) := by
  intro A r' A' U_x xi; have hΔ2c : (Δ : ℂ) ^ 2 + 2 * (a : ℂ) * (Δ : ℂ) = (w : ℂ) * (t : ℂ) := by exact_mod_cast (by nlinarith : Δ ^ 2 + 2 * a * Δ = w * t)
  have hwc : (w : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hwq
  have hA' : A' = A / (1 - (Δ : ℂ) * r) ^ 2 := by
    dsimp only [A', A, r', Replay.A_coupled]; rw [eq_div_iff (pow_ne_zero 2 h1)]; push_cast
    rw [show (1 + 2 * ((a : ℂ) + (Δ : ℂ)) * (r / (1 - (Δ : ℂ) * r)) - (q : ℂ) * (t : ℂ) * (r / (1 - (Δ : ℂ) * r)) ^ 2) * (1 - (Δ : ℂ) * r) ^ 2 =
        (1 - (Δ : ℂ) * r) ^ 2 + 2 * ((a : ℂ) + (Δ : ℂ)) * r * (1 - (Δ : ℂ) * r) - (q : ℂ) * (t : ℂ) * r ^ 2 by field_simp [h1]]
    linear_combination -r ^ 2 * hΔ2c - (t : ℂ) * r ^ 2 * hwc
  have hp' : pSite r' A' = pSite r A := by
    have hr'_im : r'.im = r.im / ‖1 - (Δ : ℂ) * r‖ ^ 2 := by
      dsimp only [r']; rw [Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq]
      congr 1; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [pSite, pSite, hr'_im, hA', norm_div, norm_pow]; field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr h1)]
  have hxi : xi = A * (Δ : ℂ) / (1 - (Δ : ℂ) * r) := by
    dsimp only [xi, A, r', Replay.A_coupled]; rw [eq_div_iff h1]; push_cast
    rw [show ((a : ℂ) + (Δ : ℂ) - (q : ℂ) * (t : ℂ) * (r / (1 - (Δ : ℂ) * r)) - ((a : ℂ) - (t : ℂ) * r)) * (1 - (Δ : ℂ) * r) =
        (Δ : ℂ) * (1 - (Δ : ℂ) * r) - (q : ℂ) * (t : ℂ) * r + (t : ℂ) * r * (1 - (Δ : ℂ) * r) by
      field_simp [h1]; ring]
    linear_combination -r * hΔ2c - (t : ℂ) * r * hwc
  have hden_eq : 1 + xi * G_xx = (1 + (Δ : ℂ) * U_x) / (1 - (Δ : ℂ) * r) := by
    rw [hxi, eq_div_iff h1]; dsimp only [U_x, Replay.U_coupled]
    rw [show (1 + A * (Δ : ℂ) / (1 - (Δ : ℂ) * r) * G_xx) * (1 - (Δ : ℂ) * r) = (1 - (Δ : ℂ) * r) + A * (Δ : ℂ) * G_xx by field_simp [h1]]; ring
  refine ⟨hA', hp', hxi, hden_eq, fun _ => ?_⟩; rw [hden_eq, hxi, div_div_div_cancel_right₀ h1]; ring
/-- **Exact Coupled Single-Slot Matrix Update**: for complex symmetric `G` (`Gᵀ = G`) with `H * G = 1`,
updating coupled site `x` by `ξ = A_x Δ / (1 - Δ r_x)` gives `W'_{ij} = W_{ij} - γ W_{ix} W_{xj}` for ALL `i, j : Ω` and `U'_i - U_i =
-γ W_{ix}²` for ALL `i : Ω`. -/
theorem coupled_single_slot_W_update {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (H G : Matrix Ω Ω ℂ) (hHG : H * G = 1) (hGsym : Gᵀ = G)
    (sqrtA r : Ω → ℂ) (ell : Ω → ℝ) (isCoupled : Ω → Bool) (x : Ω) (hx : isCoupled x = true) (Δ : ℂ) (h1 : 1 - Δ * r x ≠ 0)
    (hUden : 1 + Δ * (sqrtA x * sqrtA x * G x x - r x) ≠ 0) : let A_x := sqrtA x * sqrtA x
    let U_x := A_x * G x x - r x; let xi := A_x * Δ / (1 - Δ * r x)
    let γ := Δ / (1 + Δ * U_x); let E_xx : Matrix Ω Ω ℂ := Matrix.of fun i j => if i = x ∧ j = x then 1 else 0
    let G' : Matrix Ω Ω ℂ := Matrix.of fun i j => G i j - (A_x * γ) * (G i x * G x j)
    let sqrtA' : Ω → ℂ := Function.update sqrtA x (sqrtA x / (1 - Δ * r x)); let r' : Ω → ℂ := Function.update r x (r x / (1 - Δ * r x))
    let W := physW G sqrtA r isCoupled; let W' := physW G' sqrtA' r' isCoupled; (H + xi • E_xx) * G' = 1 ∧
    (∀ i j, W' i j = W i j - γ * (W i x * W x j)) ∧
    (∀ i, diagDefect W' r' ell isCoupled i - diagDefect W r ell isCoupled i = -γ * (W i x) ^ 2) := by
  intro A_x U_x xi γ E_xx G' sqrtA' r' W W'; have hUden' : 1 + Δ * U_x ≠ 0 := hUden
  have hxi_den : 1 + xi * G x x = (1 + Δ * U_x) / (1 - Δ * r x) := by dsimp only [xi, U_x]; rw [eq_div_iff h1]; field_simp [h1]; ring
  have hxi_ratio : xi / (1 + xi * G x x) = A_x * γ := by rw [hxi_den]; dsimp only [xi, γ]; rw [div_div_div_cancel_right₀ h1]; ring
  have hinv : (H + xi • E_xx) * G' = 1 := by
    have hsm := (Traces.sherman_morrison_physical_update H G hHG x xi one_pos (by rw [hxi_den]; exact div_ne_zero hUden' h1)).1
    convert hsm using 2; ext i j; simp only [G', Matrix.of_apply, hxi_ratio]
  have hfac : (1 : ℂ) - A_x * γ * G x x = (1 - Δ * r x) / (1 + Δ * U_x) := by have hU : 1 + Δ * (A_x * G x x - r x) ≠ 0 := hUden; dsimp only [γ, U_x]; field_simp [hU]; ring
  have hWxx : W x x = U_x := by simp only [W, physW, hx, and_self, ↓reduceIte, U_x, A_x]; ring
  have hW_upd : ∀ i j, W' i j = W i j - γ * (W i x * W x j) := by
    intro i j; have hG'ij : G' i j = G i j - A_x * γ * (G i x * G x j) := rfl
    by_cases hix : i = x
    · subst hix
      by_cases hjx : j = i
      · rcases hjx with rfl
        have hG'xx : G' j j = G j j * ((1 - Δ * r j) / (1 + Δ * U_x)) := by rw [hG'ij, show G j j - A_x * γ * (G j j * G j j) = G j j * (1 - A_x * γ * G j j) by ring, hfac]
        have hUden_A : 1 + Δ * (A_x * G j j - r j) ≠ 0 := hUden
        have hsqrtA_sq : sqrtA j / (1 - Δ * r j) * G' j j * (sqrtA j / (1 - Δ * r j)) = A_x * G' j j / (1 - Δ * r j) ^ 2 := by dsimp only [A_x]; field_simp [h1]
        simp only [W', physW, sqrtA', r', Function.update_self, hx, and_self, ↓reduceIte, hWxx]; rw [hsqrtA_sq, hG'xx]; dsimp only [γ, U_x]; field_simp [h1, hUden_A]; ring
      · have hWxj : W i j = sqrtA i * G i j * sqrtA j := by simp [W, physW, Ne.symm hjx]
        have hG'xj : G' i j = G i j * ((1 - Δ * r i) / (1 + Δ * U_x)) := by rw [hG'ij, show G i j - A_x * γ * (G i i * G i j) = G i j * (1 - A_x * γ * G i i) by ring, hfac]
        simp only [W', physW, sqrtA', r', Function.update_self, Function.update_of_ne hjx, Ne.symm hjx, false_and, ↓reduceIte, sub_zero, hWxx, hWxj, hG'xj]
        dsimp only [γ]; field_simp [h1, hUden']; ring
    · by_cases hjx : j = x
      · subst hjx; have hWix : W i j = sqrtA i * G i j * sqrtA j := by simp [W, physW, hix]
        have hG'ix : G' i j = G i j * ((1 - Δ * r j) / (1 + Δ * U_x)) := by rw [hG'ij, show G i j - A_x * γ * (G i j * G j j) = G i j * (1 - A_x * γ * G j j) by ring, hfac]
        simp only [W', physW, sqrtA', r', Function.update_self, Function.update_of_ne hix, hix, false_and, ↓reduceIte, sub_zero, hWxx, hWix, hG'ix]
        dsimp only [γ]; field_simp [h1, hUden']; ring
      · simp only [W', W, physW, sqrtA', r', Function.update_of_ne hix, Function.update_of_ne hjx, hix, Ne.symm hjx, false_and, ↓reduceIte, sub_zero, hG'ij, A_x]; ring
  have hWsym : ∀ i, W x i = W i x := fun i => by
    have hGxi : G x i = G i x := congrFun (congrFun hGsym i) x
    by_cases hix : i = x
    · subst hix; rfl
    · simp only [W, physW, hix, Ne.symm hix, false_and, ↓reduceIte, sub_zero, hGxi]; ring
  refine ⟨hinv, hW_upd, fun i => ?_⟩
  by_cases hix : i = x
  · subst hix; simp only [diagDefect, hx, ↓reduceIte, hW_upd i i]; ring
  · have hri : r' i = r i := Function.update_of_ne hix _ _
    cases hci : isCoupled i <;> simp only [diagDefect, hci, hri, hW_upd i i, hWsym i, Bool.false_eq_true, ↓reduceIte] <;> ring
/-- **Exact Auxiliary Single-Slot Matrix Update**. -/
theorem aux_single_slot_W_update {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (H G : Matrix Ω Ω ℂ) (hHG : H * G = 1) (hGsym : Gᵀ = G)
    (sqrtA r : Ω → ℂ) (ell : Ω → ℝ) (isCoupled : Ω → Bool) (x : Ω) (hx : isCoupled x = false) (hAx : sqrtA x * sqrtA x = (ell x : ℂ))
    (hell_ne : (ell x : ℂ) ≠ 0) (a t w q σ : ℝ) (hwq : w + q = 1) (hden : 1 + ((σ * Real.sqrt (w * t) : ℝ) + ((w * t : ℝ) : ℂ) * r x / (ell x : ℂ)) *
    physW G sqrtA r isCoupled x x ≠ 0) : let v : ℂ := ((σ * Real.sqrt (w * t) : ℝ) : ℂ) + ((w * t : ℝ) : ℂ) * r x / (ell x : ℂ)
    let xi : ℂ := ((a + σ * ell x * Real.sqrt (w * t) : ℝ) : ℂ) - ((q * t : ℝ) : ℂ) * r x - ((a : ℂ) - (t : ℂ) * r x)
    let W := physW G sqrtA r isCoupled; let γ : ℂ := v / (1 + v * W x x); let E_xx : Matrix Ω Ω ℂ := Matrix.of fun i j => if i = x ∧ j = x then 1 else 0
    let G' : Matrix Ω Ω ℂ := Matrix.of fun i j => G i j - ((ell x : ℂ) * γ) * (G i x * G x j)
    let W' := physW G' sqrtA r isCoupled; xi = (ell x : ℂ) * v ∧
    (H + xi • E_xx) * G' = 1 ∧
    (∀ i j, W' i j = W i j - γ * (W i x * W x j)) ∧
    (∀ i, diagDefect W' r ell isCoupled i - diagDefect W r ell isCoupled i = -γ * (W i x) ^ 2) := by
  intro v xi W γ E_xx G' W'; have hwc : (w : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hwq
  have hxi : xi = (ell x : ℂ) * v := by dsimp only [xi, v]; push_cast; rw [mul_add, mul_div_cancel₀ _ hell_ne]; linear_combination -(t : ℂ) * r x * hwc
  have hWxx : W x x = (ell x : ℂ) * G x x := by simp only [W, physW, hx, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero]; rw [← hAx]; ring
  have hxi_den : 1 + xi * G x x = 1 + v * W x x := by rw [hxi, hWxx]; ring
  have hxi_ratio : xi / (1 + xi * G x x) = (ell x : ℂ) * γ := by rw [hxi_den, hxi]; dsimp only [γ]; ring
  have hinv : (H + xi • E_xx) * G' = 1 := by
    have hsm := (Traces.sherman_morrison_physical_update H G hHG x xi one_pos (by rw [hxi_den]; exact hden)).1
    convert hsm using 2; ext i j; simp only [G', Matrix.of_apply, hxi_ratio]
  have hW_upd : ∀ i j, W' i j = W i j - γ * (W i x * W x j) := by
    intro i j
    have hWix : W i x = sqrtA i * G i x * sqrtA x := by
      by_cases hix : i = x
      · subst hix; simp [W, physW, hx]
      · simp [W, physW, hix]
    have hWxj : W x j = sqrtA x * G x j * sqrtA j := by simp [W, physW, hx]
    simp only [W', W, physW, G', Matrix.of_apply, hWix, hWxj]; rw [← hAx]; ring
  have hWsym : ∀ i, W x i = W i x := fun i => by
    have hGxi : G x i = G i x := congrFun (congrFun hGsym i) x
    by_cases hix : i = x
    · subst hix; rfl
    · simp only [W, physW, hix, Ne.symm hix, false_and, ↓reduceIte, sub_zero, hGxi]; ring
  refine ⟨hxi, hinv, hW_upd, fun i => ?_⟩
  cases hci : isCoupled i <;> simp only [diagDefect, hci, hW_upd i i, hWsym i, Bool.false_eq_true, ↓reduceIte] <;> ring

/-! ### 2B. Denominator Lower Bounds & Deterministic Taylor Remainders -/
lemma norm_one_add_ge_of_norm_le {z : ℂ} {c₀ : ℝ} (hz : ‖z‖ ≤ 1 - c₀) : c₀ ≤ ‖1 + z‖ := by
  have htri := norm_add_le (1 + z) (-z); simp only [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith
lemma frac_taylor_1st (z u : ℂ) (h : 1 + z * u ≠ 0) : z / (1 + z * u) - z = -(u * z ^ 2) / (1 + z * u) := by field_simp [h]; ring
lemma frac_taylor_2nd (z u : ℂ) (h : 1 + z * u ≠ 0) : z / (1 + z * u) - (z - z ^ 2 * u) = z ^ 3 * u ^ 2 / (1 + z * u) := by field_simp [h]; ring
lemma frac_taylor_3rd (z u : ℂ) (h : 1 + z * u ≠ 0) : z / (1 + z * u) - (z - z ^ 2 * u + z ^ 3 * u ^ 2) = -(z ^ 4 * u ^ 3) / (1 + z * u) := by field_simp [h]; ring
lemma frac_sq_sub_sq (z u : ℂ) (h : 1 + z * u ≠ 0) : (z / (1 + z * u)) ^ 2 - z ^ 2 = -(z ^ 3 * u * (2 + z * u)) / (1 + z * u) ^ 2 := by field_simp [h]; ring
lemma frac_normSq_sub_normSq (z u : ℂ) (h : 1 + z * u ≠ 0) : ‖z / (1 + z * u)‖ ^ 2 - ‖z‖ ^ 2 = -(‖z‖ ^ 2 * (2 * (z * u).re + ‖z * u‖ ^ 2)) / ‖1 + z * u‖ ^ 2 := by
  have hne : ‖1 + z * u‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have h1 : ‖1 + z * u‖ ^ 2 = 1 + 2 * (z * u).re + ‖z * u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one, Complex.normSq_eq_norm_sq]; simp only [one_mul, Complex.conj_re]; ring
  rw [norm_div, div_pow]; field_simp [hne]; rw [h1]; ring
/-- Deterministic 1st/2nd/3rd-order remainder bounds for `γ = z / (1 + z u)`. -/
theorem gamma_deterministic_taylor_bounds (z u : ℂ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hden : c₀ ≤ ‖1 + z * u‖) : let γ := z / (1 + z * u)
    ‖γ - z‖ ≤ ‖u‖ * ‖z‖ ^ 2 / c₀ ∧
    ‖γ - (z - z ^ 2 * u)‖ ≤ ‖z‖ ^ 3 * ‖u‖ ^ 2 / c₀ ∧
    ‖γ - (z - z ^ 2 * u + z ^ 3 * u ^ 2)‖ ≤ ‖z‖ ^ 4 * ‖u‖ ^ 3 / c₀ := by
  intro γ; have hne : 1 + z * u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc₀ hden); refine ⟨?_, ?_, ?_⟩
  · rw [frac_taylor_1st z u hne, norm_div, norm_neg, norm_mul, norm_pow]; exact div_le_div_of_nonneg_left (by positivity) hc₀ hden
  · rw [frac_taylor_2nd z u hne, norm_div, norm_mul, norm_pow, norm_pow]; exact div_le_div_of_nonneg_left (by positivity) hc₀ hden
  · rw [frac_taylor_3rd z u hne, norm_div, norm_neg, norm_mul, norm_pow, norm_pow]; exact div_le_div_of_nonneg_left (by positivity) hc₀ hden
/-- Helper: pointwise complex & absolute square-perturbation bounds for `γ = z / (1 + z u)`. -/
private lemma gamma_sq_and_normSq_diff_le (z u : ℂ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hden : c₀ ≤ ‖1 + z * u‖) (hprod : ‖z * u‖ ≤ 1) :
    ‖(z / (1 + z * u)) ^ 2 - z ^ 2‖ ≤ 3 * ‖z‖ ^ 3 * ‖u‖ / c₀ ^ 2 ∧ |‖z / (1 + z * u)‖ ^ 2 - ‖z‖ ^ 2| ≤ 3 * ‖z‖ ^ 3 * ‖u‖ / c₀ ^ 2 := by
  have hne : 1 + z * u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc₀ hden); have hden2 : c₀ ^ 2 ≤ ‖1 + z * u‖ ^ 2 := pow_le_pow_left₀ hc₀.le hden 2; constructor
  · rw [frac_sq_sub_sq z u hne, norm_div, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow]
    have h2u : ‖(2 : ℂ) + z * u‖ ≤ 3 := by
      have := norm_add_le (2 : ℂ) (z * u); have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith
    refine div_le_div₀ (by positivity) ?_ (pow_pos hc₀ 2) hden2; have hnn : 0 ≤ ‖z‖ ^ 3 * ‖u‖ := by positivity
    nlinarith
  · rw [frac_normSq_sub_normSq z u hne, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖), abs_of_nonneg (sq_nonneg ‖1 + z * u‖)]
    have hmid : |2 * (z * u).re + ‖z * u‖ ^ 2| ≤ 3 * ‖z‖ * ‖u‖ := by
      have hre : |(z * u).re| ≤ ‖z * u‖ := Complex.abs_re_le_norm _; have hsq : ‖z * u‖ ^ 2 ≤ ‖z * u‖ := by nlinarith [norm_nonneg (z * u)]
      have htri := abs_add_le (2 * (z * u).re) (‖z * u‖ ^ 2); rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg ‖z * u‖)] at htri
      rw [norm_mul] at hre hsq htri ⊢; linarith
    refine div_le_div₀ (by positivity) ?_ (pow_pos hc₀ 2) hden2; have := mul_le_mul_of_nonneg_left hmid (sq_nonneg ‖z‖); linarith

/-! ### 2C. Conditional Moment Bounds -/
/-- **Coupled Slot Moment Bounds (`w`-uniform constants)**. -/
theorem coupled_gamma_moments {ι : Type*} (s : Finset ι) (prob Δ : ι → ℝ) (U_x : ℂ) {w t lam c₀ : ℝ} (hprob_nn : ∀ k ∈ s, 0 ≤ prob k) (hmean : ∑ k ∈ s, prob k * Δ k = 0)
    (hvar : ∑ k ∈ s, prob k * (Δ k) ^ 2 = w * t) (hlam1 : lam ≤ 1) (hΔ_le : ∀ k ∈ s, |Δ k| ≤ 2 * lam) (hc₀ : 0 < c₀) (hden : ∀ k ∈ s, c₀ ≤ ‖1 + (Δ k : ℂ) * U_x‖)
    (hprod : ∀ k ∈ s, ‖(Δ k : ℂ) * U_x‖ ≤ 1) : let γ : ι → ℂ := fun k => (Δ k : ℂ) / (1 + (Δ k : ℂ) * U_x)
    ‖∑ k ∈ s, (prob k : ℂ) * γ k‖ ≤ (1 / c₀) * (w * t) * ‖U_x‖ ∧
    ‖(∑ k ∈ s, (prob k : ℂ) * (γ k) ^ 2) - ((w * t : ℝ) : ℂ)‖ ≤ (6 / c₀ ^ 2) * (w * t) * ‖U_x‖ ∧
    |(∑ k ∈ s, prob k * ‖γ k‖ ^ 2) - w * t| ≤ (6 / c₀ ^ 2) * (w * t) * ‖U_x‖ ∧
    ∀ j : ℕ, 2 ≤ j → ∑ k ∈ s, prob k * ‖γ k‖ ^ j ≤ ((2 : ℝ) ^ (j - 2) / c₀ ^ j) * (w * t) * lam ^ (j - 2) := by
  intro γ
  have h1 : ‖∑ k ∈ s, (prob k : ℂ) * γ k‖ ≤ (1 / c₀) * (w * t) * ‖U_x‖ := by
    have hmc : ∑ k ∈ s, (prob k : ℂ) * (Δ k : ℂ) = 0 := by
      rw [show ∑ k ∈ s, (prob k : ℂ) * (Δ k : ℂ) = ((∑ k ∈ s, prob k * Δ k : ℝ) : ℂ) by push_cast; rfl, hmean, Complex.ofReal_zero]
    rw [show ∑ k ∈ s, (prob k : ℂ) * γ k = ∑ k ∈ s, (prob k : ℂ) * (γ k - (Δ k : ℂ)) by simp_rw [mul_sub, Finset.sum_sub_distrib, hmc, sub_zero]]
    calc ‖∑ k ∈ s, (prob k : ℂ) * (γ k - (Δ k : ℂ))‖
        ≤ ∑ k ∈ s, prob k * (‖U_x‖ * (Δ k) ^ 2 / c₀) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => by
            rw [norm_mul, Complex.norm_of_nonneg (hprob_nn k hk)]; have hrem := (gamma_deterministic_taylor_bounds (Δ k : ℂ) U_x hc₀ (hden k hk)).1
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hrem
            exact mul_le_mul_of_nonneg_left hrem (hprob_nn k hk))
      _ = (1 / c₀) * (∑ k ∈ s, prob k * (Δ k) ^ 2) * ‖U_x‖ := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (1 / c₀) * (w * t) * ‖U_x‖ := by rw [hvar]
  have hsq_pt : ∀ k ∈ s, 3 * ‖(Δ k : ℂ)‖ ^ 3 * ‖U_x‖ / c₀ ^ 2 ≤ (6 / c₀ ^ 2) * (Δ k) ^ 2 * ‖U_x‖ := by
    intro k hk; rw [Complex.norm_real, Real.norm_eq_abs, show |Δ k| ^ 3 = (Δ k) ^ 2 * |Δ k| by rw [pow_succ, sq_abs]]
    have hΔ2 : |Δ k| ≤ 2 := (hΔ_le k hk).trans (by linarith)
    have hnum : 3 * ((Δ k) ^ 2 * |Δ k|) * ‖U_x‖ ≤ 6 * (Δ k) ^ 2 * ‖U_x‖ := by
      have hnn : 0 ≤ (Δ k) ^ 2 * ‖U_x‖ := by positivity
      nlinarith
    calc 3 * ((Δ k) ^ 2 * |Δ k|) * ‖U_x‖ / c₀ ^ 2
        ≤ (6 * (Δ k) ^ 2 * ‖U_x‖) / c₀ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg c₀)
      _ = 6 / c₀ ^ 2 * (Δ k) ^ 2 * ‖U_x‖ := by ring
  have h2 : ‖(∑ k ∈ s, (prob k : ℂ) * (γ k) ^ 2) - ((w * t : ℝ) : ℂ)‖ ≤ (6 / c₀ ^ 2) * (w * t) * ‖U_x‖ := by
    rw [show ((w * t : ℝ) : ℂ) = ∑ k ∈ s, (prob k : ℂ) * (Δ k : ℂ) ^ 2 by rw [← hvar]; push_cast; rfl, ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ s, ((prob k : ℂ) * (γ k) ^ 2 - (prob k : ℂ) * (Δ k : ℂ) ^ 2)‖
        ≤ ∑ k ∈ s, prob k * ((6 / c₀ ^ 2) * (Δ k) ^ 2 * ‖U_x‖) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => by
            rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (hprob_nn k hk)]
            exact mul_le_mul_of_nonneg_left
              ((gamma_sq_and_normSq_diff_le (Δ k : ℂ) U_x hc₀ (hden k hk) (hprod k hk)).1.trans (hsq_pt k hk))
              (hprob_nn k hk))
      _ = (6 / c₀ ^ 2) * (∑ k ∈ s, prob k * (Δ k) ^ 2) * ‖U_x‖ := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (6 / c₀ ^ 2) * (w * t) * ‖U_x‖ := by rw [hvar]
  have h3 : |(∑ k ∈ s, prob k * ‖γ k‖ ^ 2) - w * t| ≤ (6 / c₀ ^ 2) * (w * t) * ‖U_x‖ := by
    conv_lhs => rw [← hvar, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ s, (prob k * ‖γ k‖ ^ 2 - prob k * (Δ k) ^ 2)|
        ≤ ∑ k ∈ s, prob k * ((6 / c₀ ^ 2) * (Δ k) ^ 2 * ‖U_x‖) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hprob_nn k hk)]; have hpt := (gamma_sq_and_normSq_diff_le (Δ k : ℂ) U_x hc₀ (hden k hk) (hprod k hk)).2
            have hsq' := hsq_pt k hk; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hpt; rw [Complex.norm_real, Real.norm_eq_abs] at hsq'
            exact mul_le_mul_of_nonneg_left (hpt.trans hsq') (hprob_nn k hk))
      _ = (6 / c₀ ^ 2) * (∑ k ∈ s, prob k * (Δ k) ^ 2) * ‖U_x‖ := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (6 / c₀ ^ 2) * (w * t) * ‖U_x‖ := by rw [hvar]
  have h4 : ∀ j : ℕ, 2 ≤ j → ∑ k ∈ s, prob k * ‖γ k‖ ^ j ≤ ((2 : ℝ) ^ (j - 2) / c₀ ^ j) * (w * t) * lam ^ (j - 2) := by
    intro j hj; have hpow : ∀ x : ℝ, |x| ^ j = x ^ 2 * |x| ^ (j - 2) := fun x => by conv_lhs => rw [show j = 2 + (j - 2) by omega, pow_add, sq_abs]
    calc ∑ k ∈ s, prob k * ‖γ k‖ ^ j
        ≤ ∑ k ∈ s, prob k * (((2 : ℝ) ^ (j - 2) / c₀ ^ j) * (Δ k) ^ 2 * lam ^ (j - 2)) := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (by
            have hγ : ‖γ k‖ ≤ |Δ k| / c₀ := by
              dsimp only [γ]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs]; exact div_le_div_of_nonneg_left (abs_nonneg _) hc₀ (hden k hk)
            calc ‖γ k‖ ^ j ≤ (|Δ k| / c₀) ^ j := pow_le_pow_left₀ (norm_nonneg _) hγ j
              _ = (Δ k) ^ 2 * |Δ k| ^ (j - 2) / c₀ ^ j := by rw [div_pow, hpow]
              _ ≤ (Δ k) ^ 2 * (2 * lam) ^ (j - 2) / c₀ ^ j := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (abs_nonneg _) (hΔ_le k hk) (j - 2)) (sq_nonneg _)) (pow_nonneg hc₀.le j)
              _ = ((2 : ℝ) ^ (j - 2) / c₀ ^ j) * (Δ k) ^ 2 * lam ^ (j - 2) := by rw [mul_pow]; ring) (hprob_nn k hk)
      _ = ((2 : ℝ) ^ (j - 2) / c₀ ^ j) * (∑ k ∈ s, prob k * (Δ k) ^ 2) * lam ^ (j - 2) := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ((2 : ℝ) ^ (j - 2) / c₀ ^ j) * (w * t) * lam ^ (j - 2) := by rw [hvar]
  exact ⟨h1, h2, h3, h4⟩
/-- **Exact Coupled Replay-Clock Moment Specialization**. -/
theorem coupled_replay_clock_gamma_moments {σ q s_sign c₀ : ℝ} {m n : ℕ} (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 < m)
    (hs : s_sign ^ 2 = 1) (hlam1 : Real.sqrt (Replay.lambdaSq σ q m) ≤ 1) (U_x : ℂ) (hc₀ : 0 < c₀) (hden : ∀ b : Bool,
    c₀ ≤ ‖1 + ((Replay.reportVal σ q m (n + 1) (if b then -s_sign else s_sign) - Replay.reportVal σ q m n s_sign : ℝ) : ℂ) * U_x‖) (hprod : ∀ b : Bool,
    ‖((Replay.reportVal σ q m (n + 1) (if b then -s_sign else s_sign) - Replay.reportVal σ q m n s_sign : ℝ) : ℂ) * U_x‖ ≤ 1) : let w := 1 - q
    let t := Replay.clockM σ q m n; let lam := Real.sqrt (Replay.lambdaSq σ q m); let prob : Bool → ℝ := Replay.flipStepWeight q n
    let Δ : Bool → ℝ := fun b => Replay.reportVal σ q m (n + 1) (if b then -s_sign else s_sign) - Replay.reportVal σ q m n s_sign
    let γ : Bool → ℂ := fun b => (Δ b : ℂ) / (1 + (Δ b : ℂ) * U_x)
    ‖∑ b : Bool, (prob b : ℂ) * γ b‖ ≤ (1 / c₀) * (w * t) * ‖U_x‖ ∧
    ‖(∑ b : Bool, (prob b : ℂ) * (γ b) ^ 2) - ((w * t : ℝ) : ℂ)‖ ≤ (6 / c₀ ^ 2) * (w * t) * ‖U_x‖ ∧
    |(∑ b : Bool, prob b * ‖γ b‖ ^ 2) - w * t| ≤ (6 / c₀ ^ 2) * (w * t) * ‖U_x‖ ∧
    ∀ j : ℕ, 2 ≤ j → ∑ b : Bool, prob b * ‖γ b‖ ^ j ≤ ((2 : ℝ) ^ (j - 2) / c₀ ^ j) * (w * t) * lam ^ (j - 2) := by
  intro w t lam prob Δ γ
  have hmean : ∑ b : Bool, prob b * Δ b = 0 := by
    rw [Fintype.sum_bool]; have hexp := Replay.condExpNext_eq (σ := σ) hq0 hq1 hm n s_sign
    unfold Replay.condExpNext at hexp; simp only [prob, Δ, Replay.flipStepWeight, ↓reduceIte, Bool.false_eq_true]; linarith
  have hvar : ∑ b : Bool, prob b * (Δ b) ^ 2 = w * t := by
    rw [Fintype.sum_bool]; have hv := Replay.condVarNext_eq (σ := σ) hq0 hq1 hm n hs
    unfold Replay.condVarNext at hv; simp only [prob, Δ, Replay.flipStepWeight, ↓reduceIte, Bool.false_eq_true]; linarith
  have hΔ_le : ∀ b : Bool, |Δ b| ≤ 2 * lam := fun b => by
    have hmag : ∀ k (s0 : ℝ), s0 ^ 2 = 1 → |Replay.reportVal σ q m k s0| ≤ lam := fun k s0 hs0 => by
      have hcons := Replay.reportVal_sq_add_clockM (σ := σ) hq0 hq1 hm k hs0; have ht_nn : 0 ≤ Replay.clockM σ q m k := (Replay.clockM_pos hσ hq0 hq1 hm k).le
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hsb : (if b then -s_sign else s_sign) ^ 2 = 1 := by cases b <;> simp [hs]
    linarith [abs_sub (Replay.reportVal σ q m (n + 1) (if b then -s_sign else s_sign)) (Replay.reportVal σ q m n s_sign), hmag (n + 1) _ hsb, hmag n s_sign hs]
  exact coupled_gamma_moments Finset.univ prob Δ U_x
    (fun b _ => Replay.flipStepWeight_nonneg hq0 hq1 n b)
    hmean hvar hlam1 (fun b _ => hΔ_le b) hc₀ (fun b _ => hden b) (fun b _ => hprod b)
/-- **Auxiliary Slot Moment Bounds (`w`-uniform constants)**. -/
theorem aux_gamma_moments (W_xx r : ℂ) {ell w t lam C_r C_W c₀ : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) (ht_lam : t ≤ lam ^ 2) (hlam : 0 ≤ lam)
    (hCr : ‖r / (ell : ℂ)‖ ≤ C_r) (hCr_nn : 0 ≤ C_r) (hCW : ‖W_xx‖ ≤ C_W) (_hCW_nn : 0 ≤ C_W) (hc₀ : 0 < c₀)
    (hden : ∀ b : Bool, let v : ℂ := (((if b then (1 : ℝ) else -1) * Real.sqrt (w * t) : ℝ) : ℂ) + ((w * t : ℝ) : ℂ) * (r / (ell : ℂ)); c₀ ≤ ‖1 + v * W_xx‖)
    (hprod : ∀ b : Bool, let v : ℂ := (((if b then (1 : ℝ) else -1) * Real.sqrt (w * t) : ℝ) : ℂ) + ((w * t : ℝ) : ℂ) * (r / (ell : ℂ)); ‖v * W_xx‖ ≤ 1) :
    let U_x := W_xx - r / (ell : ℂ); let v : Bool → ℂ := fun b => (((if b then (1 : ℝ) else -1) * Real.sqrt (w * t) : ℝ) : ℂ) + ((w * t : ℝ) : ℂ) * (r / (ell : ℂ))
    let γ : Bool → ℂ := fun b => v b / (1 + v b * W_xx)
    let C_v := 1 + C_r; ‖((1 / 2 : ℂ) * (γ true + γ false))‖ ≤ (w * t) * (‖U_x‖ + (C_r ^ 2 * C_W + C_v ^ 3 * C_W ^ 2 / c₀) * Real.sqrt t) ∧
    ‖((1 / 2 : ℂ) * ((γ true) ^ 2 + (γ false) ^ 2)) - ((w * t : ℝ) : ℂ)‖ ≤ (w * t) * (C_r ^ 2 + 3 * C_v ^ 3 * C_W / c₀ ^ 2) * Real.sqrt t ∧
    |((1 / 2 : ℝ) * (‖γ true‖ ^ 2 + ‖γ false‖ ^ 2)) - w * t| ≤ (w * t) * (C_r ^ 2 + 3 * C_v ^ 3 * C_W / c₀ ^ 2) * Real.sqrt t ∧
    ∀ j : ℕ, 2 ≤ j → (1 / 2 : ℝ) * (‖γ true‖ ^ j + ‖γ false‖ ^ j) ≤ (C_v ^ j / c₀ ^ j) * (w * t) * lam ^ (j - 2) := by
  intro U_x v γ C_v; have hwt_pos : 0 < w * t := mul_pos hw0 ht0; have hsqrt_le : Real.sqrt (w * t) ≤ Real.sqrt t := Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_le1 : Real.sqrt (w * t) ≤ 1 := (Real.sqrt_le_sqrt (by nlinarith : w * t ≤ 1)).trans (by rw [Real.sqrt_one])
  have hwt_le_sq : w * t ≤ Real.sqrt (w * t) := by
    calc w * t = Real.sqrt (w * t) * Real.sqrt (w * t) := (Real.mul_self_sqrt hwt_pos.le).symm
      _ ≤ 1 * Real.sqrt (w * t) := mul_le_mul_of_nonneg_right hsqrt_le1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (w * t) := one_mul _
  have hwt2_le : (w * t) ^ 2 ≤ (w * t) * Real.sqrt t := by rw [sq]; exact mul_le_mul_of_nonneg_left (hwt_le_sq.trans hsqrt_le) hwt_pos.le
  have hv_le : ∀ b : Bool, ‖v b‖ ≤ C_v * Real.sqrt (w * t) := fun b => by
    have h1 : ‖(((if b then (1 : ℝ) else -1) * Real.sqrt (w * t) : ℝ) : ℂ)‖ = Real.sqrt (w * t) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; cases b <;> simp
    have h2 : ‖((w * t : ℝ) : ℂ) * (r / (ell : ℂ))‖ ≤ C_r * Real.sqrt (w * t) := by
      rw [norm_mul, Complex.norm_of_nonneg hwt_pos.le]
      calc w * t * ‖r / (ell : ℂ)‖ ≤ Real.sqrt (w * t) * C_r := mul_le_mul hwt_le_sq hCr (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = C_r * Real.sqrt (w * t) := mul_comm _ _
    have htri := norm_add_le (((if b then (1 : ℝ) else -1) * Real.sqrt (w * t) : ℝ) : ℂ) (((w * t : ℝ) : ℂ) * (r / (ell : ℂ))); dsimp only [v, C_v]; linarith
  have hv3_le : ∀ b : Bool, ‖v b‖ ^ 3 ≤ C_v ^ 3 * (w * t) * Real.sqrt t := fun b => by
    have hsq3 : Real.sqrt (w * t) ^ 3 = (w * t) * Real.sqrt (w * t) := by rw [pow_succ, Real.sq_sqrt hwt_pos.le]
    calc ‖v b‖ ^ 3 ≤ (C_v * Real.sqrt (w * t)) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hv_le b) 3
      _ = C_v ^ 3 * (w * t) * Real.sqrt (w * t) := by rw [mul_pow, hsq3]; ring
      _ ≤ C_v ^ 3 * (w * t) * Real.sqrt t := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hsq_c : ((Real.sqrt (w * t) : ℝ) : ℂ) ^ 2 = ((w * t : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hwt_pos.le
  -- 1. First moment (exact cancellation of `w t r / ℓ` against `-v² W_{xx}`)
  have h1 : ‖((1 / 2 : ℂ) * (γ true + γ false))‖ ≤ (w * t) * (‖U_x‖ + (C_r ^ 2 * C_W + C_v ^ 3 * C_W ^ 2 / c₀) * Real.sqrt t) := by
    have hmain : (1 / 2 : ℂ) * ((v true - (v true) ^ 2 * W_xx) + (v false - (v false) ^ 2 * W_xx)) =
        -((w * t : ℝ) : ℂ) * U_x - ((w * t : ℝ) : ℂ) ^ 2 * (r / (ell : ℂ)) ^ 2 * W_xx := by
      dsimp only [v, U_x]; simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, Complex.ofReal_neg]; linear_combination -W_xx * hsq_c
    rw [show (1 / 2 : ℂ) * (γ true + γ false) = (-((w * t : ℝ) : ℂ) * U_x - ((w * t : ℝ) : ℂ) ^ 2 * (r / (ell : ℂ)) ^ 2 * W_xx) +
      (1 / 2 : ℂ) * ((γ true - (v true - (v true) ^ 2 * W_xx)) + (γ false - (v false - (v false) ^ 2 * W_xx))) by rw [← hmain]; ring]
    have hrem_b : ∀ b : Bool, ‖γ b - (v b - (v b) ^ 2 * W_xx)‖ ≤ (w * t) * (C_v ^ 3 * C_W ^ 2 / c₀) * Real.sqrt t :=
      fun b => ((gamma_deterministic_taylor_bounds (v b) W_xx hc₀ (hden b)).2.1).trans (by
        have hnum := mul_le_mul (hv3_le b) (pow_le_pow_left₀ (norm_nonneg _) hCW 2) (sq_nonneg _) (by positivity)
        calc ‖v b‖ ^ 3 * ‖W_xx‖ ^ 2 / c₀ ≤ (C_v ^ 3 * (w * t) * Real.sqrt t * C_W ^ 2) / c₀ := div_le_div_of_nonneg_right hnum hc₀.le
          _ = (w * t) * (C_v ^ 3 * C_W ^ 2 / c₀) * Real.sqrt t := by ring)
    have hq1 : ‖-((w * t : ℝ) : ℂ) * U_x‖ = (w * t) * ‖U_x‖ := by rw [norm_mul, norm_neg, Complex.norm_of_nonneg hwt_pos.le]
    have hq2 : ‖((w * t : ℝ) : ℂ) ^ 2 * (r / (ell : ℂ)) ^ 2 * W_xx‖ ≤ (w * t) * (C_r ^ 2 * C_W) * Real.sqrt t := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg hwt_pos.le]
      have hcrw := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hCr 2) hCW (norm_nonneg _) (sq_nonneg _)
      calc (w * t) ^ 2 * ‖r / (ell : ℂ)‖ ^ 2 * ‖W_xx‖
          = (w * t) ^ 2 * (‖r / (ell : ℂ)‖ ^ 2 * ‖W_xx‖) := by ring
        _ ≤ ((w * t) * Real.sqrt t) * (C_r ^ 2 * C_W) := mul_le_mul hwt2_le hcrw (by positivity) (by positivity)
        _ = (w * t) * (C_r ^ 2 * C_W) * Real.sqrt t := by ring
    have havg : ‖(1 / 2 : ℂ) * ((γ true - (v true - (v true) ^ 2 * W_xx)) +
        (γ false - (v false - (v false) ^ 2 * W_xx)))‖ ≤ (w * t) * (C_v ^ 3 * C_W ^ 2 / c₀) * Real.sqrt t := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      linarith [norm_add_le (γ true - (v true - (v true) ^ 2 * W_xx)) (γ false - (v false - (v false) ^ 2 * W_xx)), hrem_b true, hrem_b false]
    linarith [norm_add_le (-((w * t : ℝ) : ℂ) * U_x - ((w * t : ℝ) : ℂ) ^ 2 * (r / (ell : ℂ)) ^ 2 * W_xx)
      ((1 / 2 : ℂ) * ((γ true - (v true - (v true) ^ 2 * W_xx)) + (γ false - (v false - (v false) ^ 2 * W_xx)))),
      norm_sub_le (-((w * t : ℝ) : ℂ) * U_x) (((w * t : ℝ) : ℂ) ^ 2 * (r / (ell : ℂ)) ^ 2 * W_xx)]
  have hsq_err_b : ∀ b : Bool, 3 * ‖v b‖ ^ 3 * ‖W_xx‖ / c₀ ^ 2 ≤ (w * t) * (3 * C_v ^ 3 * C_W / c₀ ^ 2) * Real.sqrt t := fun b => by
    have hnum := mul_le_mul (hv3_le b) hCW (norm_nonneg _) (by positivity)
    calc 3 * ‖v b‖ ^ 3 * ‖W_xx‖ / c₀ ^ 2
        = 3 * (‖v b‖ ^ 3 * ‖W_xx‖) / c₀ ^ 2 := by ring
      _ ≤ 3 * (C_v ^ 3 * (w * t) * Real.sqrt t * C_W) / c₀ ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg c₀)
      _ = (w * t) * (3 * C_v ^ 3 * C_W / c₀ ^ 2) * Real.sqrt t := by ring
  have hbase_r : (w * t) ^ 2 * ‖r / (ell : ℂ)‖ ^ 2 ≤ (w * t) * C_r ^ 2 * Real.sqrt t := by
    calc (w * t) ^ 2 * ‖r / (ell : ℂ)‖ ^ 2
        ≤ ((w * t) * Real.sqrt t) * C_r ^ 2 := mul_le_mul hwt2_le (pow_le_pow_left₀ (norm_nonneg _) hCr 2) (sq_nonneg _) (by positivity)
      _ = (w * t) * C_r ^ 2 * Real.sqrt t := by ring
  -- 2. Complex second moment
  have h2 : ‖((1 / 2 : ℂ) * ((γ true) ^ 2 + (γ false) ^ 2)) - ((w * t : ℝ) : ℂ)‖ ≤ (w * t) * (C_r ^ 2 + 3 * C_v ^ 3 * C_W / c₀ ^ 2) * Real.sqrt t := by
    have hv_avg : (1 / 2 : ℂ) * ((v true) ^ 2 + (v false) ^ 2) - ((w * t : ℝ) : ℂ) = ((w * t : ℝ) : ℂ) ^ 2 * (r / (ell : ℂ)) ^ 2 := by
      dsimp only [v]; simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, Complex.ofReal_neg]; linear_combination hsq_c
    rw [show (1 / 2 : ℂ) * ((γ true) ^ 2 + (γ false) ^ 2) - ((w * t : ℝ) : ℂ) = ((w * t : ℝ) : ℂ) ^ 2 * (r / (ell : ℂ)) ^ 2 +
      (1 / 2 : ℂ) * (((γ true) ^ 2 - (v true) ^ 2) + ((γ false) ^ 2 - (v false) ^ 2)) by rw [← hv_avg]; ring]
    have hb1 : ‖((w * t : ℝ) : ℂ) ^ 2 * (r / (ell : ℂ)) ^ 2‖ ≤ (w * t) * C_r ^ 2 * Real.sqrt t := by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg hwt_pos.le]; exact hbase_r
    have hb2 : ‖(1 / 2 : ℂ) * (((γ true) ^ 2 - (v true) ^ 2) + ((γ false) ^ 2 - (v false) ^ 2))‖ ≤ (w * t) * (3 * C_v ^ 3 * C_W / c₀ ^ 2) * Real.sqrt t := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      linarith [norm_add_le ((γ true) ^ 2 - (v true) ^ 2) ((γ false) ^ 2 - (v false) ^ 2),
        (gamma_sq_and_normSq_diff_le (v true) W_xx hc₀ (hden true) (hprod true)).1.trans (hsq_err_b true),
        (gamma_sq_and_normSq_diff_le (v false) W_xx hc₀ (hden false) (hprod false)).1.trans (hsq_err_b false)]
    linarith [norm_add_le (((w * t : ℝ) : ℂ) ^ 2 * (r / (ell : ℂ)) ^ 2) ((1 / 2 : ℂ) * (((γ true) ^ 2 - (v true) ^ 2) + ((γ false) ^ 2 - (v false) ^ 2)))]
  -- 3. Absolute second moment
  have h3 : |((1 / 2 : ℝ) * (‖γ true‖ ^ 2 + ‖γ false‖ ^ 2)) - w * t| ≤ (w * t) * (C_r ^ 2 + 3 * C_v ^ 3 * C_W / c₀ ^ 2) * Real.sqrt t := by
    have hv_avg : (1 / 2 : ℝ) * (‖v true‖ ^ 2 + ‖v false‖ ^ 2) - w * t = (w * t) ^ 2 * ‖r / (ell : ℂ)‖ ^ 2 := by
      have hpar : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖-a + b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_neg, neg_mul, Complex.neg_re]; ring
      have hv_eq := hpar ((Real.sqrt (w * t) : ℝ) : ℂ) (((w * t : ℝ) : ℂ) * (r / (ell : ℂ)))
      have hvt : v true = ((Real.sqrt (w * t) : ℝ) : ℂ) + ((w * t : ℝ) : ℂ) * (r / (ell : ℂ)) := by simp [v]
      have hvf : v false = -((Real.sqrt (w * t) : ℝ) : ℂ) + ((w * t : ℝ) : ℂ) * (r / (ell : ℂ)) := by simp [v]
      rw [← hvt, ← hvf, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hwt_pos.le, norm_mul, mul_pow, Complex.norm_of_nonneg hwt_pos.le] at hv_eq; linarith
    rw [show (1 / 2 : ℝ) * (‖γ true‖ ^ 2 + ‖γ false‖ ^ 2) - w * t = (w * t) ^ 2 * ‖r / (ell : ℂ)‖ ^ 2 +
        (1 / 2 : ℝ) * ((‖γ true‖ ^ 2 - ‖v true‖ ^ 2) + (‖γ false‖ ^ 2 - ‖v false‖ ^ 2)) by linarith]
    have hb2 : |(1 / 2 : ℝ) * ((‖γ true‖ ^ 2 - ‖v true‖ ^ 2) + (‖γ false‖ ^ 2 - ‖v false‖ ^ 2))| ≤ (w * t) * (3 * C_v ^ 3 * C_W / c₀ ^ 2) * Real.sqrt t := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [abs_add_le (‖γ true‖ ^ 2 - ‖v true‖ ^ 2) (‖γ false‖ ^ 2 - ‖v false‖ ^ 2),
        (gamma_sq_and_normSq_diff_le (v true) W_xx hc₀ (hden true) (hprod true)).2.trans (hsq_err_b true),
        (gamma_sq_and_normSq_diff_le (v false) W_xx hc₀ (hden false) (hprod false)).2.trans (hsq_err_b false)]
    have hb1 : |(w * t) ^ 2 * ‖r / (ell : ℂ)‖ ^ 2| ≤ (w * t) * C_r ^ 2 * Real.sqrt t := by rw [abs_of_nonneg (by positivity)]; exact hbase_r
    linarith [abs_add_le ((w * t) ^ 2 * ‖r / (ell : ℂ)‖ ^ 2) ((1 / 2 : ℝ) * ((‖γ true‖ ^ 2 - ‖v true‖ ^ 2) + (‖γ false‖ ^ 2 - ‖v false‖ ^ 2)))]
  -- 4. Higher moments `j ≥ 2`
  have h4 : ∀ j : ℕ, 2 ≤ j → (1 / 2 : ℝ) * (‖γ true‖ ^ j + ‖γ false‖ ^ j) ≤ (C_v ^ j / c₀ ^ j) * (w * t) * lam ^ (j - 2) := by
    intro j hj; have hsqrt_lam : Real.sqrt (w * t) ≤ lam := hsqrt_le.trans ((Real.sqrt_le_sqrt ht_lam).trans (by rw [Real.sqrt_sq hlam]))
    have hpow : (Real.sqrt (w * t)) ^ j = (w * t) * (Real.sqrt (w * t)) ^ (j - 2) := by conv_lhs => rw [show j = 2 + (j - 2) by omega, pow_add, Real.sq_sqrt hwt_pos.le]
    have hpt : ∀ b : Bool, ‖γ b‖ ^ j ≤ (C_v ^ j / c₀ ^ j) * (w * t) * lam ^ (j - 2) := fun b => by
      have hγ : ‖γ b‖ ≤ (C_v * Real.sqrt (w * t)) / c₀ := by dsimp only [γ]; rw [norm_div]; exact div_le_div₀ (by positivity) (hv_le b) hc₀ (hden b)
      calc ‖γ b‖ ^ j ≤ ((C_v * Real.sqrt (w * t)) / c₀) ^ j := pow_le_pow_left₀ (norm_nonneg _) hγ j
        _ = (C_v ^ j / c₀ ^ j) * ((w * t) * (Real.sqrt (w * t)) ^ (j - 2)) := by rw [div_pow, mul_pow, hpow]; ring
        _ ≤ (C_v ^ j / c₀ ^ j) * ((w * t) * lam ^ (j - 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_lam (j - 2)) hwt_pos.le) (by positivity)
        _ = (C_v ^ j / c₀ ^ j) * (w * t) * lam ^ (j - 2) := by ring
    linarith [hpt true, hpt false]
  exact ⟨h1, h2, h3, h4⟩
/-- **Normalized Port Coefficient `c = γ / √(wt)` Moment Bounds**. -/
theorem normalized_c_moments {ι : Type*} (s : Finset ι) (prob : ι → ℝ) (γ : ι → ℂ) {w t lam C₁ C₂ C₃ C₄ err : ℝ} (hw : 0 < w) (ht : 0 < t)
    (h1 : ‖∑ k ∈ s, (prob k : ℂ) * γ k‖ ≤ C₁ * (w * t) * err) (h2 : ‖(∑ k ∈ s, (prob k : ℂ) * (γ k) ^ 2) - ((w * t : ℝ) : ℂ)‖ ≤ C₂ * (w * t) * err)
    (h3 : |(∑ k ∈ s, prob k * ‖γ k‖ ^ 2) - w * t| ≤ C₃ * (w * t) * err) (h4 : ∑ k ∈ s, prob k * ‖γ k‖ ^ 4 ≤ C₄ * (w * t) * lam ^ 2) :
    let c : ι → ℂ := fun k => γ k / ((Real.sqrt (w * t) : ℝ) : ℂ)
    ‖∑ k ∈ s, (prob k : ℂ) * c k‖ ≤ C₁ * Real.sqrt (w * t) * err ∧
    ‖(∑ k ∈ s, (prob k : ℂ) * (c k) ^ 2) - 1‖ ≤ C₂ * err ∧
    |(∑ k ∈ s, prob k * ‖c k‖ ^ 2) - 1| ≤ C₃ * err ∧
    ∑ k ∈ s, prob k * ‖c k‖ ^ 4 ≤ C₄ * lam ^ 2 / (w * t) := by
  intro c; have hwt_pos : 0 < w * t := mul_pos hw ht
  have hsq_pos : 0 < Real.sqrt (w * t) := Real.sqrt_pos.mpr hwt_pos; have hwt_ne : ((w * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwt_pos.ne'
  have hsq_sq : ((Real.sqrt (w * t) : ℝ) : ℂ) ^ 2 = ((w * t : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hwt_pos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ∑ k ∈ s, (prob k : ℂ) * c k = (∑ k ∈ s, (prob k : ℂ) * γ k) / ((Real.sqrt (w * t) : ℝ) : ℂ) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [c]; ring]
    rw [norm_div, Complex.norm_of_nonneg hsq_pos.le, div_le_iff₀ hsq_pos]
    have hmul : C₁ * Real.sqrt (w * t) * err * Real.sqrt (w * t) = C₁ * (w * t) * err := by have := Real.mul_self_sqrt hwt_pos.le; linear_combination C₁ * err * this
    linarith
  · rw [show (∑ k ∈ s, (prob k : ℂ) * (c k) ^ 2) - 1 = ((∑ k ∈ s, (prob k : ℂ) * (γ k) ^ 2) - ((w * t : ℝ) : ℂ)) / ((w * t : ℝ) : ℂ) by
      rw [sub_div, div_self hwt_ne, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by dsimp only [c]; rw [div_pow, hsq_sq]; ring]
    rw [norm_div, Complex.norm_of_nonneg hwt_pos.le, div_le_iff₀ hwt_pos]; linarith
  · rw [show (∑ k ∈ s, prob k * ‖c k‖ ^ 2) - 1 = ((∑ k ∈ s, prob k * ‖γ k‖ ^ 2) - w * t) / (w * t) by
      rw [sub_div, div_self hwt_pos.ne', Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by dsimp only [c]; rw [norm_div, Complex.norm_of_nonneg hsq_pos.le, div_pow, Real.sq_sqrt hwt_pos.le]; ring]
    rw [abs_div, abs_of_pos hwt_pos, div_le_iff₀ hwt_pos]; linarith
  · rw [show ∑ k ∈ s, prob k * ‖c k‖ ^ 4 = (∑ k ∈ s, prob k * ‖γ k‖ ^ 4) / (w * t) ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by
        dsimp only [c]; rw [norm_div, Complex.norm_of_nonneg hsq_pos.le, div_pow,
          show Real.sqrt (w * t) ^ 4 = (w * t) ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hwt_pos.le]]; ring]
    rw [div_le_div_iff₀ (pow_pos hwt_pos 2) hwt_pos]; have := mul_le_mul_of_nonneg_right h4 hwt_pos.le; linarith

end SingleSlotUpdates

/-! ## Section 3: Simultaneous Deletion Woodbury Expansion & Cascade Moments -/

section SimultaneousDeletion
abbrev blockSub {Ω : Type*} (A : Matrix Ω Ω ℂ) (Z : Finset Ω) : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ :=
  Traces.submat A Z Z
/-- **Exact Simultaneous Diagonal Deletion Woodbury Identity**: requires no invertibility of `d_Z`. -/
theorem woodbury_simultaneous_deletion {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (H G : Matrix Ω Ω ℂ) (hHG : H * G = 1) (Z : Finset Ω) (d : Ω → ℂ)
    (M_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ) (hMZ : (1 + blockSub G Z * Matrix.diagonal (fun z : {z // z ∈ Z} => d z.1)) * M_Z = 1) :
    let dZ : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal (fun z => d z.1); let B_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := dZ * M_Z
    let D_full : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => if i ∈ Z then d i else 0)
    let G' : Matrix Ω Ω ℂ := Matrix.of fun i j =>
      G i j - ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, B_Z z z' * G i z.1 * G z'.1 j
    (1 + dZ * blockSub G Z) * B_Z = dZ ∧ (H + D_full) * G' = 1 := by
  intro dZ B_Z D_full G'
  have hB_eq : (1 + dZ * blockSub G Z) * B_Z = dZ := by
    calc (1 + dZ * blockSub G Z) * B_Z
        = dZ * ((1 + blockSub G Z * dZ) * M_Z) := by simp only [B_Z, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
      _ = dZ := by rw [hMZ, Matrix.mul_one]
  refine ⟨hB_eq, ?_⟩; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hHG_e : ∀ a b : Ω, ∑ k : Ω, H a k * G k b = if a = b then 1 else 0 := fun a b => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hHG a) b
  have hH_G' : ∑ k : Ω, H i k * G' k j =
      (if i = j then 1 else 0) - if hi : i ∈ Z then ∑ z' : {z // z ∈ Z}, B_Z ⟨i, hi⟩ z' * G z'.1 j else 0 := by
    simp_rw [show ∀ k, H i k * G' k j = H i k * G k j -
      ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (H i k * G k z.1) * (B_Z z z' * G z'.1 j) from fun k => by
        simp only [G', Matrix.of_apply, mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
    rw [Finset.sum_sub_distrib, hHG_e i j]; congr 1; rw [Finset.sum_comm]
    have hinner : ∑ z : {z // z ∈ Z}, ∑ k : Ω, ∑ z' : {z // z ∈ Z}, (H i k * G k z.1) * (B_Z z z' * G z'.1 j) =
        ∑ z : {z // z ∈ Z}, (if i = z.1 then 1 else 0) * (∑ z' : {z // z ∈ Z}, B_Z z z' * G z'.1 j) :=
      Finset.sum_congr rfl fun z _ => by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hHG_e i z.1, ← Finset.mul_sum]
    rw [hinner]
    by_cases hi : i ∈ Z
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun z _ hne => by simp [show i ≠ z.1 from fun h => hne (Subtype.ext h.symm)]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · simp only [hi, ↓reduceDIte]; exact Finset.sum_eq_zero fun z _ => by simp [show i ≠ z.1 from fun h => hi (h ▸ z.2)]
  have hD_G' : ∑ k : Ω, D_full i k * G' k j = if hi : i ∈ Z then d i * G' i j else 0 := by
    simp only [D_full, Matrix.diagonal_apply]
    by_cases hi : i ∈ Z
    · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single i (fun k _ hki => by simp [Ne.symm hki]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · simp only [hi, ↓reduceDIte]; exact Finset.sum_eq_zero fun k _ => by by_cases hik : i = k <;> simp [hik]
  simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib]; rw [hH_G', hD_G']
  by_cases hi : i ∈ Z
  · simp only [hi, ↓reduceDIte, G', Matrix.of_apply]; have hB_exp : B_Z + dZ * blockSub G Z * B_Z = dZ := by simpa [Matrix.add_mul, Matrix.one_mul] using hB_eq
    have hrow : ∀ z' : {z // z ∈ Z}, B_Z ⟨i, hi⟩ z' + d i * ∑ z : {z // z ∈ Z}, G i z.1 * B_Z z z' =
        if ⟨i, hi⟩ = z' then d i else 0 := fun z' => by
      have hent := congrFun (congrFun hB_exp ⟨i, hi⟩) z'; simp only [Matrix.add_apply, Matrix.mul_apply, dZ, blockSub, Traces.submat, Matrix.diagonal_apply] at hent
      have hmul : ∑ x : {z // z ∈ Z},
          (∑ x_1 : {z // z ∈ Z}, (if ⟨i, hi⟩ = x_1 then d i else 0) * G x_1.1 x.1) * B_Z x z' =
          d i * ∑ z : {z // z ∈ Z}, G i z.1 * B_Z z z' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun v _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp [mul_assoc]
      rw [hmul] at hent; exact hent
    have hsum_eq : ∑ z' : {z // z ∈ Z}, B_Z ⟨i, hi⟩ z' * G z'.1 j +
        d i * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, B_Z z z' * G i z.1 * G z'.1 j = d i * G i j := by
      have hrearr : d i * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, B_Z z z' * G i z.1 * G z'.1 j =
          ∑ z' : {z // z ∈ Z}, (d i * ∑ z : {z // z ∈ Z}, G i z.1 * B_Z z z') * G z'.1 j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z' _ => by rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrearr, ← Finset.sum_add_distrib]
      rw [show ∑ z' : {z // z ∈ Z}, (B_Z ⟨i, hi⟩ z' * G z'.1 j +
            (d i * ∑ z : {z // z ∈ Z}, G i z.1 * B_Z z z') * G z'.1 j) =
          ∑ z' : {z // z ∈ Z}, (if ⟨i, hi⟩ = z' then d i else 0) * G z'.1 j from
        Finset.sum_congr rfl fun z' _ => by rw [← add_mul, hrow z']]
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun z' _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    linear_combination -hsum_eq
  · simp [hi]
/-- Exact physical `h`-unit expansion of simultaneous deletion on surviving sites `i, j ∉ Z`. -/
theorem woodbury_survivor_physH_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (G : Matrix Ω Ω ℂ) (Z : Finset Ω) (B_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ)
    (sqrtA r : Ω → ℂ) (isCoupled : Ω → Bool) {t : ℝ} (ht : 0 < t) (hsqrtA_ne : ∀ z ∈ Z, sqrtA z ≠ 0) {i j : Ω} (hi : i ∉ Z) (hj : j ∉ Z) :
    let G' : Matrix Ω Ω ℂ := Matrix.of fun a b =>
      G a b - ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, B_Z z z' * G a z.1 * G z'.1 b
    let h := physH t (physW G sqrtA r isCoupled); let h' := physH t (physW G' sqrtA r isCoupled)
    let C_phys : {z // z ∈ Z} → {z // z ∈ Z} → ℂ := fun z z' =>
      B_Z z z' / ((Real.sqrt t : ℂ) * sqrtA z.1 * sqrtA z'.1)
    h' i j - h i j = -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_phys z z' * h i z.1 * h z'.1 j := by
  intro G' h h' C_phys; have hsqt_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  rw [show h' i j - h i j = (Real.sqrt t : ℂ) * sqrtA i * sqrtA j * (G' i j - G i j) by simp only [h', h, physH, physW, Matrix.smul_apply, smul_eq_mul]; ring]
  rw [show G' i j - G i j = -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, B_Z z z' * G i z.1 * G z'.1 j by
    simp only [G', Matrix.of_apply]; ring, mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  have hhiz : h i z.1 = (Real.sqrt t : ℂ) * (sqrtA i * G i z.1 * sqrtA z.1) := by simp [h, physH, physW, show i ≠ z.1 from fun h => hi (h ▸ z.2)]
  have hhz'j : h z'.1 j = (Real.sqrt t : ℂ) * (sqrtA z'.1 * G z'.1 j * sqrtA j) := by simp [h, physH, physW, show z'.1 ≠ j from fun h => hj (h ▸ z'.2)]
  rw [hhiz, hhz'j]; dsimp only [C_phys]; have hz_ne := hsqrtA_ne z.1 z.2; have hz'_ne := hsqrtA_ne z'.1 z'.2; field_simp [hsqt_ne, hz_ne, hz'_ne]
/-- Exact port `T`-unit expansion on surviving ports. -/
theorem woodbury_survivor_portT_eq {Port Ω : Type*} [Fintype Ω] [DecidableEq Ω] (pi : Port → Ω) (b : Port → ℝ) (rep : Ω → Port)
    (hrep_pi : ∀ z, pi (rep z) = z) (hrep_pos : ∀ z, 0 < b (rep z)) (h h' : Matrix Ω Ω ℂ) (Z : Finset Ω) (C_phys : {z // z ∈ Z} → {z // z ∈ Z} → ℂ) (u v : Port)
    (hh : h' (pi u) (pi v) - h (pi u) (pi v) = -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_phys z z' * h (pi u) z.1 * h z'.1 (pi v)) : let T := portT pi b h
    let T' := portT pi b h'
    let C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ := fun z z' =>
      C_phys z z' / ((qrt (b (rep z.1)) * qrt (b (rep z'.1)) : ℝ) : ℂ)
    T' u v - T u v =
      -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T u (rep z.1) * T (rep z'.1) v := by
  intro T T' C_port
  rw [show T' u v - T u v = ((qrt (b u) * qrt (b v) : ℝ) : ℂ) * (h' (pi u) (pi v) - h (pi u) (pi v)) by simp only [T', T, portT]; ring, hh, mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  have hqz : ((qrt (b (rep z.1)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hrep_pos z.1))).ne'
  have hqz' : ((qrt (b (rep z'.1)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hrep_pos z'.1))).ne'
  simp only [C_port, T, portT, hrep_pi]; push_cast; field_simp [hqz, hqz']

/-! ### 3B. Algebraic Row-Sum / Column-Sum Neumann Invertibility & Perturbation for `B_Z` -/
def RowSumLe {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (θ : ℝ) : Prop := ∀ i : ι, ∑ j : ι, ‖X i j‖ ≤ θ
def ColSumLe {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (θ : ℝ) : Prop := ∀ j : ι, ∑ i : ι, ‖X i j‖ ≤ θ
lemma rowSumLe_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} {θ₁ θ₂ : ℝ}
    (hθ₂ : 0 ≤ θ₂) (hA : RowSumLe A θ₁) (hB : RowSumLe B θ₂) : RowSumLe (A * B) (θ₁ * θ₂) := fun i => by
  calc ∑ j : ι, ‖(A * B) i j‖
      ≤ ∑ j : ι, ∑ k : ι, ‖A i k‖ * ‖B k j‖ := Finset.sum_le_sum fun j _ => by
        rw [Matrix.mul_apply]; exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
    _ = ∑ k : ι, ‖A i k‖ * ∑ j : ι, ‖B k j‖ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k : ι, ‖A i k‖ * θ₂ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
    _ = (∑ k : ι, ‖A i k‖) * θ₂ := (Finset.sum_mul _ _ _).symm
    _ ≤ θ₁ * θ₂ := mul_le_mul_of_nonneg_right (hA i) hθ₂
/-- **Purely Algebraic Row-Sum Neumann Invertibility & Bound**: `RowSumLe X θ` (`θ < 1`) implies `(1 + X)⁻¹` exists with `RowSumLe (1 +
X)⁻¹ (1 - θ)⁻¹`. -/
theorem neumann_inv_of_rowSumLe {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hX : RowSumLe X θ) :
    (1 + X) * (1 + X)⁻¹ = 1 ∧ (1 + X)⁻¹ * (1 + X) = 1 ∧ RowSumLe (1 + X)⁻¹ (1 - θ)⁻¹ := by
  have hdet_ne : (1 + X).det ≠ 0 := by
    intro hdet0; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨i₀, hi₀⟩ : ∃ i : ι, v i ≠ 0 := by by_contra h; push Not at h; exact hv_ne (funext h)
    obtain ⟨im, _, him⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) ⟨i₀, Finset.mem_univ i₀⟩
    have hpos : 0 < ‖v im‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi₀) (him i₀ (Finset.mem_univ _))
    have hvim : v im = -(X *ᵥ v) im := by
      have hr := congrFun hv0 im; simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at hr; linear_combination hr
    have hle : ‖v im‖ ≤ θ * ‖v im‖ := by
      conv_lhs => rw [hvim, norm_neg, Matrix.mulVec, dotProduct]
      calc ‖∑ j : ι, X im j * v j‖
          ≤ ∑ j : ι, ‖X im j‖ * ‖v im‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (him j (Finset.mem_univ _)) (norm_nonneg _))
        _ = (∑ j : ι, ‖X im j‖) * ‖v im‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ θ * ‖v im‖ := mul_le_mul_of_nonneg_right (hX im) (norm_nonneg _)
    nlinarith
  have hunit : IsUnit (1 + X).det := isUnit_iff_ne_zero.mpr hdet_ne; have hR : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hL : (1 + X)⁻¹ * (1 + X) = 1 := Matrix.nonsing_inv_mul _ hunit; refine ⟨hR, hL, fun i => ?_⟩
  obtain ⟨im, _, him⟩ := Finset.exists_max_image Finset.univ (fun r => ∑ j : ι, ‖(1 + X)⁻¹ r j‖) ⟨i, Finset.mem_univ i⟩
  have hM_eq : (1 + X)⁻¹ = 1 - X * (1 + X)⁻¹ := eq_sub_of_add_eq (by simpa [Matrix.add_mul, Matrix.one_mul] using hR); let Rmax : ℝ := ∑ j : ι, ‖(1 + X)⁻¹ im j‖
  have hRmax_le : Rmax ≤ 1 + θ * Rmax := by
    have hstep : Rmax ≤ (∑ j : ι, ‖(1 : Matrix ι ι ℂ) im j‖) + ∑ j : ι, ‖(X * (1 + X)⁻¹) im j‖ := by
      dsimp only [Rmax]; rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ => ?_
      conv_lhs => rw [hM_eq, Matrix.sub_apply]
      exact norm_sub_le _ _
    have hone : ∑ j : ι, ‖(1 : Matrix ι ι ℂ) im j‖ = 1 := by
      rw [Finset.sum_eq_single im (fun j _ hji => by simp [Matrix.one_apply_ne (Ne.symm hji)]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hmul := rowSumLe_mul (Finset.sum_nonneg fun _ _ => norm_nonneg _) hX (fun k => him k (Finset.mem_univ _)) im; linarith
  have hbd : Rmax ≤ (1 - θ)⁻¹ := by have h1 := (le_div_iff₀ (sub_pos.mpr hθ1)).mpr (by linarith : Rmax * (1 - θ) ≤ 1); rwa [one_div] at h1
  exact (him i (Finset.mem_univ _)).trans hbd
/-- Column-sum dual of `neumann_inv_of_rowSumLe`. -/
theorem neumann_inv_of_colSumLe {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hX : ColSumLe X θ) :
    (1 + X) * (1 + X)⁻¹ = 1 ∧ (1 + X)⁻¹ * (1 + X) = 1 ∧ ColSumLe (1 + X)⁻¹ (1 - θ)⁻¹ := by
  obtain ⟨hr, _, hrow⟩ := neumann_inv_of_rowSumLe Xᵀ hθ0 hθ1 (fun i => hX i); have h1Xt : (1 + X)ᵀ = 1 + Xᵀ := by simp
  have hunit : IsUnit (1 + X).det := by rw [← Matrix.det_transpose, h1Xt]; exact Matrix.isUnit_det_of_right_inverse hr
  have hR : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit; have hL : (1 + X)⁻¹ * (1 + X) = 1 := Matrix.nonsing_inv_mul _ hunit
  have hinvT : (1 + Xᵀ)⁻¹ = ((1 + X)⁻¹)ᵀ := Matrix.inv_eq_right_inv (by rw [← h1Xt, ← Matrix.transpose_mul, hL, Matrix.transpose_one])
  exact ⟨hR, hL, fun j => by simpa [hinvT] using hrow j⟩
/-- Exact perturbation identity `B₂ - B₁ = (1 + D₂ G)⁻¹ (D₂ - D₁) (1 + G D₁)⁻¹`. -/
theorem woodbury_B_perturbation_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (G D₁ D₂ M₁ L₂ : Matrix ι ι ℂ) (hM₁ : (1 + G * D₁) * M₁ = 1) (hL₂ : L₂ * (1 + D₂ * G) = 1) :
    L₂ * D₂ - D₁ * M₁ = L₂ * (D₂ - D₁) * M₁ := by
  calc L₂ * D₂ - D₁ * M₁
      = L₂ * D₂ * ((1 + G * D₁) * M₁) - (L₂ * (1 + D₂ * G)) * (D₁ * M₁) := by rw [hM₁, hL₂]; simp
    _ = L₂ * (D₂ - D₁) * M₁ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]; abel
/-- **Cascade Coefficient Deterministic Entry & Perturbation Bounds**. -/
theorem cascade_BZ_entry_and_perturb_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d d₀ : ι → ℂ) {C_G θ : ℝ}
    (hCG : 0 ≤ C_G) (hG : ∀ a b, ‖G a b‖ ≤ C_G) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hd : C_G * ∑ z : ι, ‖d z‖ ≤ θ) (hd₀ : C_G * ∑ z : ι, ‖d₀ z‖ ≤ θ) : let D := Matrix.diagonal d
    let D₀ := Matrix.diagonal d₀; let M := (1 + G * D)⁻¹; let L := (1 + D * G)⁻¹; let M₀ := (1 + G * D₀)⁻¹
    let B := D * M; let B₀ := D₀ * M₀; ((1 + G * D) * M = 1) ∧ (B = L * D) ∧
    (∀ z z', ‖(B - D) z z'‖ ≤ (C_G / (1 - θ)) * ‖d z‖ * ‖d z'‖) ∧
    (∀ z z', ‖(B - B₀) z z'‖ ≤ (1 - θ)⁻¹ ^ 2 * ∑ u : ι, ‖d u - d₀ u‖) := by
  intro D D₀ M L M₀ B B₀
  have hGD : RowSumLe (G * D) θ := fun a => by
    calc ∑ b : ι, ‖(G * D) a b‖ = ∑ b : ι, ‖G a b‖ * ‖d b‖ := Finset.sum_congr rfl fun _ _ => by simp [D, Matrix.mul_diagonal]
      _ ≤ C_G * ∑ b : ι, ‖d b‖ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hG a b) (norm_nonneg _)
      _ ≤ θ := hd
  have hGD₀ : RowSumLe (G * D₀) θ := fun a => by
    calc ∑ b : ι, ‖(G * D₀) a b‖ = ∑ b : ι, ‖G a b‖ * ‖d₀ b‖ := Finset.sum_congr rfl fun _ _ => by simp [D₀, Matrix.mul_diagonal]
      _ ≤ C_G * ∑ b : ι, ‖d₀ b‖ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hG a b) (norm_nonneg _)
      _ ≤ θ := hd₀
  have hDG : ColSumLe (D * G) θ := fun b => by
    calc ∑ a : ι, ‖(D * G) a b‖ = ∑ a : ι, ‖d a‖ * ‖G a b‖ := Finset.sum_congr rfl fun _ _ => by simp [D, Matrix.diagonal_mul]
      _ ≤ C_G * ∑ a : ι, ‖d a‖ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => by rw [mul_comm C_G]; exact mul_le_mul_of_nonneg_left (hG a b) (norm_nonneg _)
      _ ≤ θ := hd
  obtain ⟨hM_r, _, _⟩ := neumann_inv_of_rowSumLe (G * D) hθ0 hθ1 hGD; obtain ⟨hM₀_r, _, hM₀_row⟩ := neumann_inv_of_rowSumLe (G * D₀) hθ0 hθ1 hGD₀
  obtain ⟨hL_r, hL_l, hL_col⟩ := neumann_inv_of_colSumLe (D * G) hθ0 hθ1 hDG
  have hB_LD : B = L * D := by
    calc B = (L * (1 + D * G)) * (D * M) := by rw [hL_l, Matrix.one_mul]
      _ = L * (D * ((1 + G * D) * M)) := by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = L * D := by rw [hM_r, Matrix.mul_one]
  have hB_col : ∀ z', ∑ u : ι, ‖B u z'‖ ≤ (1 - θ)⁻¹ * ‖d z'‖ := fun z' => by
    rw [hB_LD]
    calc ∑ u : ι, ‖(L * D) u z'‖ = (∑ u : ι, ‖L u z'‖) * ‖d z'‖ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by simp [D, Matrix.mul_diagonal]
      _ ≤ (1 - θ)⁻¹ * ‖d z'‖ := mul_le_mul_of_nonneg_right (hL_col z') (norm_nonneg _)
  refine ⟨hM_r, hB_LD, fun z z' => ?_, fun z z' => ?_⟩
  · have hdiff : B - D = -(D * G * B) := by
      have h1 : B + D * G * B = D := by simpa [Matrix.add_mul, Matrix.one_mul] using (show (1 + D * G) * B = D by rw [hB_LD, ← Matrix.mul_assoc, hL_r, Matrix.one_mul])
      calc B - D = B - (B + D * G * B) := by rw [h1]
        _ = -(D * G * B) := by abel
    rw [hdiff, Matrix.neg_apply, norm_neg, show (D * G * B) z z' = d z * ∑ u : ι, G z u * B u z' by
      rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [D, Matrix.diagonal_mul, mul_assoc]]
    rw [norm_mul]
    have hsum_bd : ‖∑ u : ι, G z u * B u z'‖ ≤ C_G * ∑ u : ι, ‖B u z'‖ := by
      refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hG z u) (norm_nonneg _)
    calc ‖d z‖ * ‖∑ u : ι, G z u * B u z'‖
        ≤ ‖d z‖ * (C_G * ∑ u : ι, ‖B u z'‖) := mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)
      _ ≤ ‖d z‖ * (C_G * ((1 - θ)⁻¹ * ‖d z'‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB_col z') hCG) (norm_nonneg _)
      _ = (C_G / (1 - θ)) * ‖d z‖ * ‖d z'‖ := by rw [div_eq_mul_inv]; ring
  · rw [hB_LD, woodbury_B_perturbation_eq G D₀ D M₀ L hM₀_r hL_l]
    have hent : (L * (D - D₀) * M₀) z z' = ∑ u : ι, L z u * (d u - d₀ u) * M₀ u z' := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun u _ => ?_
      have hsub : D - D₀ = Matrix.diagonal (fun a => d a - d₀ a) := by ext a b; by_cases hab : a = b <;> simp [D, D₀, hab]
      rw [hsub, Matrix.mul_diagonal]
    rw [hent]
    have hL_pt : ∀ a b, ‖L a b‖ ≤ (1 - θ)⁻¹ := fun a b => (Finset.single_le_sum (f := fun r => ‖L r b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans (hL_col b)
    have hM₀_pt : ∀ a b, ‖M₀ a b‖ ≤ (1 - θ)⁻¹ := fun a b => (Finset.single_le_sum (f := fun c => ‖M₀ a c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans (hM₀_row a)
    have hden_nn : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθ1).le
    calc ‖∑ u : ι, L z u * (d u - d₀ u) * M₀ u z'‖
        ≤ ∑ u : ι, (1 - θ)⁻¹ * ‖d u - d₀ u‖ * (1 - θ)⁻¹ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
            rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hL_pt z u) (norm_nonneg _)) (hM₀_pt u z') (norm_nonneg _) (mul_nonneg hden_nn (norm_nonneg _)))
      _ = (1 - θ)⁻¹ ^ 2 * ∑ u : ι, ‖d u - d₀ u‖ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### 3C. Horizon Reversal Rate & Cascade Entry/Product Moment Bounds -/
/-- **Conditional Reversal Probability to Horizon**. -/
theorem reversal_prob_to_horizon_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m) : let p_rev := (1 - Real.sqrt ((1 - q ^ n) / (1 - q ^ m))) / 2
    0 ≤ p_rev ∧ p_rev ≤ q ^ n / (2 * (1 - q ^ m)) := by
  intro p_rev; have hqm_pos : 0 < 1 - q ^ m := Replay.one_sub_pow_pos hq0 hq1 hm
  have hqn_nn : 0 ≤ 1 - q ^ n := Replay.one_sub_pow_nonneg hq0.le hq1.le n; have hrat_nn : 0 ≤ (1 - q ^ n) / (1 - q ^ m) := div_nonneg hqn_nn hqm_pos.le
  have hrat_le1 : (1 - q ^ n) / (1 - q ^ m) ≤ 1 := (div_le_one hqm_pos).mpr (by linarith [pow_le_pow_of_le_one hq0.le hq1.le hnm])
  have hsqrt_le1 : Real.sqrt ((1 - q ^ n) / (1 - q ^ m)) ≤ 1 := (Real.sqrt_le_sqrt hrat_le1).trans (by rw [Real.sqrt_one])
  have hrat_le_sqrt : (1 - q ^ n) / (1 - q ^ m) ≤ Real.sqrt ((1 - q ^ n) / (1 - q ^ m)) := by
    calc (1 - q ^ n) / (1 - q ^ m)
        = Real.sqrt (((1 - q ^ n) / (1 - q ^ m)) ^ 2) := (Real.sqrt_sq hrat_nn).symm
      _ ≤ Real.sqrt ((1 - q ^ n) / (1 - q ^ m)) := Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨by dsimp only [p_rev]; linarith, ?_⟩; have h1 : 1 - (1 - q ^ n) / (1 - q ^ m) = (q ^ n - q ^ m) / (1 - q ^ m) := by field_simp [hqm_pos.ne']; ring
  calc p_rev ≤ (1 - (1 - q ^ n) / (1 - q ^ m)) / 2 := by dsimp only [p_rev]; linarith
    _ = (q ^ n - q ^ m) / (2 * (1 - q ^ m)) := by rw [h1, div_div]; ring
    _ ≤ q ^ n / (2 * (1 - q ^ m)) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le m]) (by positivity)
/-- **Cascade Entry & Two-Coefficient Product Moment Bounds**. -/
theorem cascade_coeff_and_product_moments {ι : Type*} [DecidableEq ι] (s E₁ E₂ S : Finset ι) (prob : ι → ℝ) (A B A₀ B₀ : ι → ℂ) {t m a C₀ C₁ C_p : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hm : 1 ≤ m) (ha : 0 ≤ a) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ C_p)
    (hprob_nn : ∀ ω ∈ s, 0 ≤ prob ω) (hE₁_sub : E₁ ⊆ s) (hE₂_sub : E₂ ⊆ s) (hS_sub : S ⊆ s) (hsuppA : ∀ ω ∈ s, ω ∉ E₁ → ω ∉ E₂ → A ω = A₀ ω)
    (hsuppB : ∀ ω ∈ s, ω ∉ E₁ → ω ∉ E₂ → B ω = B₀ ω) (hE₁_prob : ∑ ω ∈ E₁, prob ω ≤ C_p * t ^ (1 - 2 * a)) (hE₂_prob : ∑ ω ∈ E₂, prob ω ≤ C_p * m * t ^ (2 - 4 * a))
    (hE₁_A : ∀ ω ∈ E₁, ‖A ω - A₀ ω‖ ≤ C₁ * m ^ 2) (hE₁_B : ∀ ω ∈ E₁, ‖B ω - B₀ ω‖ ≤ C₁ * m ^ 2) (hmaxA : ∀ ω ∈ s, ‖A ω‖ ≤ C₀ * t ^ (-(1 / 2 : ℝ)))
    (hmaxB : ∀ ω ∈ s, ‖B ω‖ ≤ C₀ * t ^ (-(1 / 2 : ℝ))) (hmaxA₀ : ∀ ω ∈ s, ‖A₀ ω‖ ≤ C₀ * t ^ (-(1 / 2 : ℝ))) (hmaxB₀ : ∀ ω ∈ s, ‖B₀ ω‖ ≤ C₀ * t ^ (-(1 / 2 : ℝ))) :
    let K := C_p * (C₁ + C₁ ^ 2 + 2 * C₀ + 4 * C₀ ^ 2); (∑ ω ∈ S, prob ω * ‖A ω - A₀ ω‖ ≤ K * m ^ 6 * t ^ (1 - 4 * a)) ∧
    (∑ ω ∈ S, prob ω * ‖A ω - A₀ ω‖ ^ 2 ≤ K * m ^ 6 * t ^ (1 - 4 * a)) ∧
    (∑ ω ∈ S, prob ω * ‖A ω * B ω - A₀ ω * B₀ ω‖ ≤ (2 * C₀ * K) * m ^ 6 * t ^ ((1 / 2 : ℝ) - 4 * a)) ∧
    (∑ ω ∈ S, prob ω * ‖A ω * B ω - A₀ ω * B₀ ω‖ ^ 2 ≤ (4 * C₀ ^ 2 * K) * m ^ 6 * t ^ (-(4 * a))) := by
  intro K; have hm_nn : 0 ≤ m := zero_le_one.trans hm; have hm1 : m ≤ m ^ 6 := by nlinarith [one_le_pow₀ hm (n := 5)]
  have hm2 : m ^ 2 ≤ m ^ 6 := by nlinarith [one_le_pow₀ hm (n := 4), sq_nonneg m]
  have hm4 : m ^ 4 ≤ m ^ 6 := by nlinarith [one_le_pow₀ hm (n := 2), pow_nonneg hm_nn 4]
  let th := t ^ (-(1 / 2 : ℝ)); have hth_nn : 0 ≤ th := Real.rpow_nonneg ht0.le _
  have hth2 : th ^ 2 = t ^ (-1 : ℝ) := by dsimp only [th]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; norm_num
  have ht1' : t ^ (1 - 2 * a) ≤ t ^ (1 - 4 * a) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
  have ht2' : th * t ^ (2 - 4 * a) ≤ t ^ (1 - 4 * a) := by dsimp only [th]; rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
  have ht3' : th ^ 2 * t ^ (2 - 4 * a) = t ^ (1 - 4 * a) := by rw [hth2, ← Real.rpow_add ht0]; congr 1; ring
  have hsingle : ∀ (X X₀ : ι → ℂ), (∀ ω ∈ s, ω ∉ E₁ → ω ∉ E₂ → X ω = X₀ ω) → (∀ ω ∈ E₁, ‖X ω - X₀ ω‖ ≤ C₁ * m ^ 2) →
      (∀ ω ∈ s, ‖X ω‖ ≤ C₀ * th) → (∀ ω ∈ s, ‖X₀ ω‖ ≤ C₀ * th) →
      (∑ ω ∈ S, prob ω * ‖X ω - X₀ ω‖ ≤ K * m ^ 6 * t ^ (1 - 4 * a)) ∧
      (∑ ω ∈ S, prob ω * ‖X ω - X₀ ω‖ ^ 2 ≤ K * m ^ 6 * t ^ (1 - 4 * a)) := by
    intro X X₀ hsupp hE₁_X hX hX₀
    have hsplit : ∀ (f : ι → ℝ), (∀ ω ∈ s, 0 ≤ f ω) → (∀ ω ∈ s, ω ∉ E₁ → ω ∉ E₂ → f ω = 0) →
        ∑ ω ∈ S, prob ω * f ω ≤ (∑ ω ∈ E₁, prob ω * f ω) + (∑ ω ∈ E₂, prob ω * f ω) := fun f hf_nn hf0 => by
      have hsub : S.filter (fun ω => f ω ≠ 0) ⊆ E₁ ∪ E₂ := fun ω hω => by
        rcases Finset.mem_filter.mp hω with ⟨hωS, hfne⟩
        by_cases h1 : ω ∈ E₁
        · exact Finset.mem_union_left _ h1
        · by_cases h2 : ω ∈ E₂
          · exact Finset.mem_union_right _ h2
          · exact absurd (hf0 ω (hS_sub hωS) h1 h2) hfne
      have hfilt : ∑ ω ∈ S, prob ω * f ω = ∑ ω ∈ S.filter (fun ω => f ω ≠ 0), prob ω * f ω := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ω _ => by by_cases h : f ω = 0 <;> simp [h]
      have h1 : ∑ ω ∈ S, prob ω * f ω ≤ ∑ ω ∈ E₁ ∪ E₂, prob ω * f ω := by
        rw [hfilt]; refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω hω _ => ?_
        have hωs : ω ∈ s := (Finset.mem_union.mp hω).elim (fun h => hE₁_sub h) (fun h => hE₂_sub h); exact mul_nonneg (hprob_nn ω hωs) (hf_nn ω hωs)
      have h2 := Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := fun ω => prob ω * f ω)
      have hi : 0 ≤ ∑ ω ∈ E₁ ∩ E₂, prob ω * f ω := Finset.sum_nonneg fun ω hω =>
        mul_nonneg (hprob_nn ω (hE₁_sub (Finset.mem_inter.mp hω).1)) (hf_nn ω (hE₁_sub (Finset.mem_inter.mp hω).1))
      linarith
    have hE₂_diff : ∀ ω ∈ E₂, ‖X ω - X₀ ω‖ ≤ 2 * C₀ * th := fun ω hω => by linarith [norm_sub_le (X ω) (X₀ ω), hX ω (hE₂_sub hω), hX₀ ω (hE₂_sub hω)]
    have htr_nn := Real.rpow_nonneg ht0.le (1 - 4 * a); constructor
    · have hsp := hsplit (fun ω => ‖X ω - X₀ ω‖) (fun _ _ => norm_nonneg _)
        (fun ω hωs h1 h2 => by rw [hsupp ω hωs h1 h2, sub_self, norm_zero])
      have h1 : ∑ ω ∈ E₁, prob ω * ‖X ω - X₀ ω‖ ≤ C_p * C₁ * m ^ 6 * t ^ (1 - 4 * a) := by
        calc ∑ ω ∈ E₁, prob ω * ‖X ω - X₀ ω‖
            ≤ (∑ ω ∈ E₁, prob ω) * (C₁ * m ^ 2) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hE₁_X ω hω) (hprob_nn ω (hE₁_sub hω))
          _ ≤ (C_p * t ^ (1 - 2 * a)) * (C₁ * m ^ 2) := mul_le_mul_of_nonneg_right hE₁_prob (by positivity)
          _ = (C_p * C₁) * (m ^ 2 * t ^ (1 - 2 * a)) := by ring
          _ ≤ (C_p * C₁) * (m ^ 6 * t ^ (1 - 4 * a)) := mul_le_mul_of_nonneg_left (mul_le_mul hm2 ht1' (Real.rpow_nonneg ht0.le _) (pow_nonneg hm_nn 6)) (by positivity)
          _ = C_p * C₁ * m ^ 6 * t ^ (1 - 4 * a) := by ring
      have h2 : ∑ ω ∈ E₂, prob ω * ‖X ω - X₀ ω‖ ≤ C_p * (2 * C₀) * m ^ 6 * t ^ (1 - 4 * a) := by
        calc ∑ ω ∈ E₂, prob ω * ‖X ω - X₀ ω‖
            ≤ (∑ ω ∈ E₂, prob ω) * (2 * C₀ * th) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hE₂_diff ω hω) (hprob_nn ω (hE₂_sub hω))
          _ ≤ (C_p * m * t ^ (2 - 4 * a)) * (2 * C₀ * th) := mul_le_mul_of_nonneg_right hE₂_prob (by positivity)
          _ = (C_p * (2 * C₀)) * (m * (th * t ^ (2 - 4 * a))) := by ring
          _ ≤ (C_p * (2 * C₀)) * (m ^ 6 * t ^ (1 - 4 * a)) := mul_le_mul_of_nonneg_left (mul_le_mul hm1 ht2' (by positivity) (pow_nonneg hm_nn 6)) (by positivity)
          _ = C_p * (2 * C₀) * m ^ 6 * t ^ (1 - 4 * a) := by ring
      have hrem : 0 ≤ C_p * (C₁ ^ 2 + 4 * C₀ ^ 2) * m ^ 6 * t ^ (1 - 4 * a) := by positivity
      dsimp only [K]; linarith
    · have hsp := hsplit (fun ω => ‖X ω - X₀ ω‖ ^ 2) (fun _ _ => sq_nonneg _)
        (fun ω hωs h1 h2 => by rw [hsupp ω hωs h1 h2, sub_self, norm_zero, zero_pow two_ne_zero])
      have h1 : ∑ ω ∈ E₁, prob ω * ‖X ω - X₀ ω‖ ^ 2 ≤ C_p * C₁ ^ 2 * m ^ 6 * t ^ (1 - 4 * a) := by
        calc ∑ ω ∈ E₁, prob ω * ‖X ω - X₀ ω‖ ^ 2
            ≤ (∑ ω ∈ E₁, prob ω) * (C₁ * m ^ 2) ^ 2 := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hE₁_X ω hω) 2) (hprob_nn ω (hE₁_sub hω))
          _ ≤ (C_p * t ^ (1 - 2 * a)) * (C₁ * m ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hE₁_prob (sq_nonneg _)
          _ = (C_p * C₁ ^ 2) * (m ^ 4 * t ^ (1 - 2 * a)) := by ring
          _ ≤ (C_p * C₁ ^ 2) * (m ^ 6 * t ^ (1 - 4 * a)) := mul_le_mul_of_nonneg_left (mul_le_mul hm4 ht1' (Real.rpow_nonneg ht0.le _) (pow_nonneg hm_nn 6)) (by positivity)
          _ = C_p * C₁ ^ 2 * m ^ 6 * t ^ (1 - 4 * a) := by ring
      have h2 : ∑ ω ∈ E₂, prob ω * ‖X ω - X₀ ω‖ ^ 2 ≤ C_p * (4 * C₀ ^ 2) * m ^ 6 * t ^ (1 - 4 * a) := by
        calc ∑ ω ∈ E₂, prob ω * ‖X ω - X₀ ω‖ ^ 2
            ≤ (∑ ω ∈ E₂, prob ω) * (2 * C₀ * th) ^ 2 := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun ω hω =>
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hE₂_diff ω hω) 2) (hprob_nn ω (hE₂_sub hω))
          _ ≤ (C_p * m * t ^ (2 - 4 * a)) * (2 * C₀ * th) ^ 2 := mul_le_mul_of_nonneg_right hE₂_prob (sq_nonneg _)
          _ = (C_p * (4 * C₀ ^ 2)) * (m * (th ^ 2 * t ^ (2 - 4 * a))) := by ring
          _ ≤ (C_p * (4 * C₀ ^ 2)) * (m ^ 6 * t ^ (1 - 4 * a)) := by rw [ht3']; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1 htr_nn) (by positivity)
          _ = C_p * (4 * C₀ ^ 2) * m ^ 6 * t ^ (1 - 4 * a) := by ring
      have hrem : 0 ≤ C_p * (C₁ + 2 * C₀) * m ^ 6 * t ^ (1 - 4 * a) := by positivity
      dsimp only [K]; linarith
  have hA := hsingle A A₀ hsuppA hE₁_A hmaxA hmaxA₀; have hB := hsingle B B₀ hsuppB hE₁_B hmaxB hmaxB₀
  have hpt : ∀ ω ∈ S, ‖A ω * B ω - A₀ ω * B₀ ω‖ ≤ (C₀ * th) * (‖A ω - A₀ ω‖ + ‖B ω - B₀ ω‖) := fun ω hω => by
    rw [show A ω * B ω - A₀ ω * B₀ ω = (A ω - A₀ ω) * B ω + A₀ ω * (B ω - B₀ ω) by ring]; have htri := norm_add_le ((A ω - A₀ ω) * B ω) (A₀ ω * (B ω - B₀ ω))
    rw [norm_mul, norm_mul] at htri
    linarith [mul_le_mul_of_nonneg_left (hmaxB ω (hS_sub hω)) (norm_nonneg (A ω - A₀ ω)), mul_le_mul_of_nonneg_right (hmaxA₀ ω (hS_sub hω)) (norm_nonneg (B ω - B₀ ω))]
  refine ⟨hA.1, hA.2, ?_, ?_⟩
  · have hsum : ∑ ω ∈ S, prob ω * ‖A ω * B ω - A₀ ω * B₀ ω‖ ≤ (C₀ * th) * ((∑ ω ∈ S, prob ω * ‖A ω - A₀ ω‖) + (∑ ω ∈ S, prob ω * ‖B ω - B₀ ω‖)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun ω hω => by linarith [mul_le_mul_of_nonneg_left (hpt ω hω) (hprob_nn ω (hS_sub hω))]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hA.1 hB.1) (mul_nonneg hC₀ hth_nn)
    have hth_half : th * t ^ (1 - 4 * a) = t ^ ((1 / 2 : ℝ) - 4 * a) := by dsimp only [th]; rw [← Real.rpow_add ht0]; congr 1; ring
    calc ∑ ω ∈ S, prob ω * ‖A ω * B ω - A₀ ω * B₀ ω‖
        ≤ (C₀ * th) * (K * m ^ 6 * t ^ (1 - 4 * a) + K * m ^ 6 * t ^ (1 - 4 * a)) := hsum.trans hmul
      _ = (2 * C₀ * K) * m ^ 6 * (th * t ^ (1 - 4 * a)) := by ring
      _ = (2 * C₀ * K) * m ^ 6 * t ^ ((1 / 2 : ℝ) - 4 * a) := by rw [hth_half]
  · have hpt2 : ∀ ω ∈ S, ‖A ω * B ω - A₀ ω * B₀ ω‖ ^ 2 ≤ (2 * C₀ ^ 2 * th ^ 2) * (‖A ω - A₀ ω‖ ^ 2 + ‖B ω - B₀ ω‖ ^ 2) := fun ω hω => by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpt ω hω) 2
      have h2ab : (‖A ω - A₀ ω‖ + ‖B ω - B₀ ω‖) ^ 2 ≤ 2 * (‖A ω - A₀ ω‖ ^ 2 + ‖B ω - B₀ ω‖ ^ 2) := by nlinarith [sq_nonneg (‖A ω - A₀ ω‖ - ‖B ω - B₀ ω‖)]
      calc ‖A ω * B ω - A₀ ω * B₀ ω‖ ^ 2
          ≤ (C₀ * th) ^ 2 * (2 * (‖A ω - A₀ ω‖ ^ 2 + ‖B ω - B₀ ω‖ ^ 2)) := hsq.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2ab (sq_nonneg _))
        _ = (2 * C₀ ^ 2 * th ^ 2) * (‖A ω - A₀ ω‖ ^ 2 + ‖B ω - B₀ ω‖ ^ 2) := by ring
    have hsum : ∑ ω ∈ S, prob ω * ‖A ω * B ω - A₀ ω * B₀ ω‖ ^ 2 ≤
        (2 * C₀ ^ 2 * th ^ 2) * ((∑ ω ∈ S, prob ω * ‖A ω - A₀ ω‖ ^ 2) + (∑ ω ∈ S, prob ω * ‖B ω - B₀ ω‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun ω hω => by linarith [mul_le_mul_of_nonneg_left (hpt2 ω hω) (hprob_nn ω (hS_sub hω))]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hA.2 hB.2) (by positivity : 0 ≤ 2 * C₀ ^ 2 * th ^ 2)
    have hth_neg : th ^ 2 * t ^ (1 - 4 * a) = t ^ (-(4 * a)) := by rw [hth2, ← Real.rpow_add ht0]; congr 1; ring
    calc ∑ ω ∈ S, prob ω * ‖A ω * B ω - A₀ ω * B₀ ω‖ ^ 2
        ≤ (2 * C₀ ^ 2 * th ^ 2) * (K * m ^ 6 * t ^ (1 - 4 * a) + K * m ^ 6 * t ^ (1 - 4 * a)) := hsum.trans hmul
      _ = (4 * C₀ ^ 2 * K) * m ^ 6 * (th ^ 2 * t ^ (1 - 4 * a)) := by ring
      _ = (4 * C₀ ^ 2 * K) * m ^ 6 * t ^ (-(4 * a)) := by rw [hth_neg]

end SimultaneousDeletion

/-! ## Section 4: Port Ward Identities & Weighted Gram Operator Norm -/

section WardAndGram
/-- **Exact Complex-Symmetric Entrywise Ward Identity**. -/
theorem ward_complex_symm_entry_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H₀ G : Matrix Ω Ω ℂ} {d : Ω → ℂ} (hH₀ : H₀.IsHermitian) (E : ℝ) (hGsym : Gᵀ = G)
    (hAG : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * G = 1) (hGA : G * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1) (i j : Ω) :
    ((G i j).im : ℂ) = ∑ k : Ω, ((d k).im : ℂ) * star (G i k) * G j k ∧ ((G i j).im : ℂ) = ∑ k : Ω, ((d k).im : ℂ) * G i k * star (G j k) := by
  have hL := Traces.ward_matIm_left hH₀ E hAG; have hR := Traces.ward_matIm_right hH₀ E hGA
  rw [Traces.matIm_diagonal] at hL hR; have hGsym_e : ∀ a b : Ω, G b a = G a b := fun a b => congrFun (congrFun hGsym a) b
  have hmatIm : Traces.matIm G i j = ((G i j).im : ℂ) := by
    unfold Traces.matIm; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul, hGsym_e i j]
    have hsub : G i j - star (G i j) = (2 * Complex.I) * ((G i j).im : ℂ) := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ (by simp [Complex.I_ne_zero]), one_mul]
  constructor
  · have hent := congrFun (congrFun hL i) j; rw [hmatIm] at hent; rw [hent, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hGsym_e i k, hGsym_e j k]; ring
  · have hent := congrFun (congrFun hR i) j; rw [hmatIm] at hent; rw [hent, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; ring
/-- **Exact Raw Port Ward Row-Sum & Cross-Row Identities**. -/
theorem port_raw_ward_identities {Port Ω : Type*} [Fintype Port] [Fintype Ω] [DecidableEq Ω] (pi : Port → Ω) (b : Port → ℝ) (hb : ∀ v, 0 ≤ b v)
    {H₀ G : Matrix Ω Ω ℂ} (hH₀ : H₀.IsHermitian) (E : ℝ) (hGsym : Gᵀ = G) (a t_site : Ω → ℝ) (r sqrtA : Ω → ℂ) (hsqrtA_ne : ∀ i, sqrtA i ≠ 0) {t : ℝ} (ht : 0 < t)
    (hAG : (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => -(a i : ℂ) + (t_site i : ℂ) * r i)) * G = 1)
    (hGA : G * (H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun i => -(a i : ℂ) + (t_site i : ℂ) * r i)) = 1)
    (hmass : ∀ j : Ω, ∑ z ∈ Finset.univ.filter (fun z : Port => pi z = j), b z = t_site j / t) : let A : Ω → ℂ := fun i => sqrtA i * sqrtA i
    let P : Port → ℝ := portP pi b (fun i => pSite (r i) (A i))
    let T_raw : Matrix Port Port ℂ := fun v z => ((qrt (b v) * qrt (b z) * Real.sqrt t : ℝ) : ℂ) * (sqrtA (pi v) * G (pi v) (pi z) * sqrtA (pi z))
    (∀ v : Port, ∑ z : Port, ‖T_raw v z‖ ^ 2 * P z = Real.sqrt (b v) * ‖A (pi v)‖ * (G (pi v) (pi v)).im) ∧
    (∀ v y : Port, ∑ z : Port, (P z : ℂ) * star (T_raw v z) * T_raw y z = ((qrt (b v) * qrt (b y) : ℝ) : ℂ) * star (sqrtA (pi v)) * sqrtA (pi y) *
        ((G (pi v) (pi y)).im : ℂ)) := by
  intro A P T_raw; have hAv_ne : ∀ j : Ω, ‖A j‖ ≠ 0 := fun j => norm_ne_zero_iff.mpr (mul_ne_zero (hsqrtA_ne j) (hsqrtA_ne j))
  have hss : ∀ j : Ω, star (sqrtA j) * sqrtA j = ((‖A j‖ : ℝ) : ℂ) := fun j => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]; congr 1; simp [A, sq]
  have hfiber : ∀ (φ : Ω → ℂ), ∑ z : Port, ((b z : ℝ) : ℂ) * φ (pi z) = ∑ j : Ω, ((t_site j / t : ℝ) : ℂ) * φ j := by
    intro φ; rw [← Finset.sum_fiberwise_of_maps_to (g := pi) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∑ z ∈ Finset.univ.filter (fun z : Port => pi z = j), ((b z : ℝ) : ℂ) * φ (pi z) =
      (∑ z ∈ Finset.univ.filter (fun z : Port => pi z = j), ((b z : ℝ) : ℂ)) * φ j by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]]
    rw [← Complex.ofReal_sum, hmass j]
  have hcross : ∀ v y : Port, ∑ z : Port, (P z : ℂ) * star (T_raw v z) * T_raw y z = ((qrt (b v) * qrt (b y) : ℝ) : ℂ) * star (sqrtA (pi v)) * sqrtA (pi y) *
        ((G (pi v) (pi y)).im : ℂ) := by
    intro v y
    have hterm : ∀ z : Port, (P z : ℂ) * star (T_raw v z) * T_raw y z = ((qrt (b v) * qrt (b y) : ℝ) : ℂ) * star (sqrtA (pi v)) * sqrtA (pi y) *
          (((b z : ℝ) : ℂ) * (((t * (r (pi z)).im : ℝ) : ℂ) * star (G (pi v) (pi z)) * G (pi y) (pi z))) := by
      intro z; have hbz_eq : Real.sqrt (b z) * qrt (b z) * qrt (b z) = b z := by rw [mul_assoc, qrt_mul_self, Real.mul_self_sqrt (hb z)]
      have hAc : (((r (pi z)).im / ‖A (pi z)‖ : ℝ) : ℂ) * ((‖A (pi z)‖ : ℝ) : ℂ) = (((r (pi z)).im : ℝ) : ℂ) := by exact_mod_cast div_mul_cancel₀ _ (hAv_ne (pi z))
      have hstarA : starRingEnd ℂ (sqrtA (pi z)) * sqrtA (pi z) = ((‖A (pi z)‖ : ℝ) : ℂ) := hss (pi z)
      have hpre : (P z : ℂ) * star (T_raw v z) * T_raw y z = ((qrt (b v) * qrt (b y) : ℝ) : ℂ) * starRingEnd ℂ (sqrtA (pi v)) * sqrtA (pi y) *
            (((Real.sqrt (b z) * qrt (b z) * qrt (b z) : ℝ) : ℂ) * ((Real.sqrt t * Real.sqrt t : ℝ) : ℂ) *
              ((((r (pi z)).im / ‖A (pi z)‖ : ℝ) : ℂ) * (starRingEnd ℂ (sqrtA (pi z)) * sqrtA (pi z))) *
              starRingEnd ℂ (G (pi v) (pi z)) * G (pi y) (pi z)) := by
        simp only [P, portP, pSite, T_raw, star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      rw [hpre, hbz_eq, Real.mul_self_sqrt ht.le, hstarA, hAc]; push_cast; simp only [Complex.star_def]; ring
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    rw [hfiber (fun j => ((t * (r j).im : ℝ) : ℂ) * star (G (pi v) j) * G (pi y) j), (ward_complex_symm_entry_eq hH₀ E hGsym hAG hGA (pi v) (pi y)).1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdim : (-(a j : ℂ) + (t_site j : ℂ) * r j).im = t_site j * (r j).im := by simp [Complex.add_im, Complex.mul_im]
    rw [hdim]
    have htc : ((t_site j / t : ℝ) : ℂ) * ((t * (r j).im : ℝ) : ℂ) = ((t_site j * (r j).im : ℝ) : ℂ) := by
      exact_mod_cast (show (t_site j / t) * (t * (r j).im) = t_site j * (r j).im by field_simp [ht.ne'])
    linear_combination star (G (pi v) j) * G (pi y) j * htc
  refine ⟨fun v => ?_, hcross⟩; have hdiag := congrArg Complex.re (hcross v v)
  have hlhs : (∑ z : Port, (P z : ℂ) * star (T_raw v z) * T_raw v z).re = ∑ z : Port, ‖T_raw v z‖ ^ 2 * P z := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    have hn : star (T_raw v z) * T_raw v z = ((‖T_raw v z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [show (P z : ℂ) * star (T_raw v z) * T_raw v z = ((‖T_raw v z‖ ^ 2 * P z : ℝ) : ℂ) by rw [mul_assoc, hn]; push_cast; ring, Complex.ofReal_re]
  have hrhs : (((qrt (b v) * qrt (b v) : ℝ) : ℂ) * star (sqrtA (pi v)) * sqrtA (pi v) *
      ((G (pi v) (pi v)).im : ℂ)).re = Real.sqrt (b v) * ‖A (pi v)‖ * (G (pi v) (pi v)).im := by
    rw [qrt_mul_self, mul_assoc (((Real.sqrt (b v) : ℝ) : ℂ)), hss (pi v)]
    rw [show ((Real.sqrt (b v) : ℝ) : ℂ) * ((‖A (pi v)‖ : ℝ) : ℂ) * ((G (pi v) (pi v)).im : ℂ) =
      ((Real.sqrt (b v) * ‖A (pi v)‖ * (G (pi v) (pi v)).im : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  linarith
/-- **Coupled & Auxiliary `|A_i| Im(G_{ii}) - p_i` Deviation Bounds**. -/
theorem norm_A_im_G_sub_p_le_coupled (a t_i : ℝ) (r G_ii : ℂ) (hA : Replay.A_coupled a t_i r ≠ 0) : let A := Replay.A_coupled a t_i r
    |‖A‖ * G_ii.im - pSite r A| ≤ ‖Replay.U_coupled a t_i r G_ii‖ + |t_i| * ‖r‖ ^ 2 * |pSite r A| := by
  intro A; have hG : G_ii = Replay.U_coupled a t_i r G_ii / A + r / A := by dsimp only [A, Replay.U_coupled]; field_simp [hA]; ring
  have him : G_ii.im = (Replay.U_coupled a t_i r G_ii / A).im + (r / A).im := by conv_lhs => rw [hG]; exact Complex.add_im _ _
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hident : ‖A‖ * G_ii.im - pSite r A = ‖A‖ * (Replay.U_coupled a t_i r G_ii / A).im + t_i * ‖r‖ ^ 2 * pSite r A := by
    rw [him, mul_add, Replay.im_div_A_coupled]
    change ‖A‖ * (Replay.U_coupled a t_i r G_ii / A).im + ‖A‖ * ((1 + t_i * ‖r‖ ^ 2) * r.im / ‖A‖ ^ 2) - r.im / ‖A‖ =
      ‖A‖ * (Replay.U_coupled a t_i r G_ii / A).im + t_i * ‖r‖ ^ 2 * (r.im / ‖A‖)
    field_simp [hApos.ne']; ring
  rw [hident]
  have h1 : |‖A‖ * (Replay.U_coupled a t_i r G_ii / A).im| ≤ ‖Replay.U_coupled a t_i r G_ii‖ := by
    rw [abs_mul, abs_of_pos hApos]
    calc ‖A‖ * |(Replay.U_coupled a t_i r G_ii / A).im|
        ≤ ‖A‖ * (‖Replay.U_coupled a t_i r G_ii‖ / ‖A‖) := mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (le_of_eq (norm_div _ _))) hApos.le
      _ = ‖Replay.U_coupled a t_i r G_ii‖ := mul_div_cancel₀ _ hApos.ne'
  have h2 : |t_i * ‖r‖ ^ 2 * pSite r A| = |t_i| * ‖r‖ ^ 2 * |pSite r A| := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖r‖)]
  linarith [abs_add_le (‖A‖ * (Replay.U_coupled a t_i r G_ii / A).im) (t_i * ‖r‖ ^ 2 * pSite r A)]
theorem norm_A_im_G_sub_p_le_aux {ell : ℝ} (hell : 0 < ell) (r G_ii : ℂ) : |ell * G_ii.im - pSite r (ell : ℂ)| ≤ ‖Replay.U_aux ell r G_ii‖ := by
  have him : ell * G_ii.im - pSite r (ell : ℂ) = (Replay.U_aux ell r G_ii).im := by
    unfold Replay.U_aux pSite
    rw [Complex.norm_of_nonneg hell.le, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.div_ofReal_im]
  rw [him]; exact Complex.abs_im_le_norm _
/-- Gram-HS operator norm lemma: `OpNormLe B (√(hsNorm (B * Bᴴ)))`. -/
theorem opNormLe_sqrt_hsNorm_gram {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℂ) : Traces.OpNormLe B (Real.sqrt (Traces.hsNorm (B * Bᴴ))) := by
  have hgram := Traces.opNormLe_hsNorm (B * Bᴴ)
  have hBc : Traces.OpNormLe Bᴴ (Real.sqrt (Traces.hsNorm (B * Bᴴ))) := by
    rw [Traces.opNormLe_iff_sq _ (Real.sqrt_nonneg _), Real.sq_sqrt (Traces.hsNorm_nonneg _)]; intro u
    rw [← Traces.cInner_self_re, Traces.cInner_mulVec_left, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
    calc (Traces.cInner u ((B * Bᴴ) *ᵥ u)).re
        ≤ Traces.vecNorm u * Traces.vecNorm ((B * Bᴴ) *ᵥ u) := (Complex.re_le_norm _).trans (Traces.norm_cInner_le _ _)
      _ ≤ Traces.vecNorm u * (Traces.hsNorm (B * Bᴴ) * Traces.vecNorm u) := mul_le_mul_of_nonneg_left (hgram.2 u) (Traces.vecNorm_nonneg u)
      _ = Traces.hsNorm (B * Bᴴ) * Traces.vecNormSq u := by rw [← Traces.vecNorm_sq]; ring
  simpa [Matrix.conjTranspose_conjTranspose] using Traces.opNormLe_conjTranspose hBc
/-- **Weighted Gram Operator Norm Bound**: `OpNormLe (diag(w) * T) ((C_T + √C_A) * t^{(δ/2 + η)/2})`. -/
theorem weighted_gram_diag_opNormLe {Port : Type*} [Fintype Port] [DecidableEq Port] (T : Matrix Port Port ℂ) (w : Port → ℂ) (dist : Port → Port → ℝ)
    {t δ η β C_T C_H C_col C_f C_W C_vol : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hβ0 : 0 ≤ β) (hmargin1 : 4 * η ≤ (2 / 10 : ℝ) * β) (hmargin2 : δ + 2 * η ≤ (7 / 10 : ℝ))
    (_hCT : 0 ≤ C_T) (_hCH : 0 ≤ C_H) (hCcol : 0 ≤ C_col) (hCf : 0 ≤ C_f) (_hCW : 0 ≤ C_W) (hCvol : 0 ≤ C_vol) (hT_op : Traces.OpNormLe T (C_T / Real.sqrt t))
    (hw_fourth : ∑ i : Port, ‖w i‖ ^ 4 ≤ C_H * t ^ (1 + δ)) (hw_sq : ∑ i : Port, ‖w i‖ ^ 2 ≤ C_col) (hw_max : ∀ i : Port, ‖w i‖ ^ 2 ≤ C_f * t)
    (hdist_nn : ∀ i j : Port, 0 ≤ dist i j) (hgram_decay : ∀ i j : Port, ‖(T * Tᴴ) i j‖ ≤ C_W * (1 + dist i j) ^ (-β)) (hball_vol : ∀ i : Port,
    ((Finset.univ.filter (fun j : Port => dist i j ≤ t ^ (-(1 / 10 : ℝ)))).card : ℝ) ≤ C_vol * t ^ (-(3 / 10 : ℝ))) :
    let C_A := Real.sqrt (C_W ^ 2 * (C_col * C_vol * C_f + C_H ^ 2))
    Traces.OpNormLe (Matrix.diagonal w * T) ((C_T + Real.sqrt C_A) * t ^ ((δ / 2 + η) / 2)) := by
  intro C_A; let τ : ℝ := t ^ (1 + δ / 2 + η)
  let A : Finset Port := Finset.univ.filter (fun i : Port => τ < ‖w i‖ ^ 2); let w_lo : Port → ℂ := fun i => if i ∈ A then 0 else w i
  let w_hi : Port → ℂ := fun i => if i ∈ A then w i else 0
  have hsplit : Matrix.diagonal w * T = Matrix.diagonal w_lo * T + Matrix.diagonal w_hi * T := by
    rw [← Matrix.add_mul]; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ A <;> simp [w_lo, w_hi, hi]
    · simp [hij]
  have hlo : Traces.OpNormLe (Matrix.diagonal w_lo * T) (C_T * t ^ ((δ / 2 + η) / 2)) := by
    have hdiag : Traces.OpNormLe (Matrix.diagonal w_lo) (Real.sqrt τ) := Traces.opNormLe_diagonal w_lo (Real.sqrt_nonneg _) fun i => by
        by_cases hi : i ∈ A
        · simp [w_lo, hi]
        · simp only [w_lo, hi, ↓reduceIte]; exact Real.le_sqrt_of_sq_le (not_lt.mp (by simpa [A] using hi))
    have hmul := Traces.opNormLe_mul hdiag hT_op
    have hcoeff : Real.sqrt τ * (C_T / Real.sqrt t) = C_T * t ^ ((δ / 2 + η) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
      calc t ^ ((1 + δ / 2 + η) * (1 / 2)) * (C_T / t ^ (1 / 2 : ℝ))
          = C_T * (t ^ ((1 + δ / 2 + η) * (1 / 2)) / t ^ (1 / 2 : ℝ)) := by ring
        _ = C_T * t ^ ((δ / 2 + η) / 2) := by rw [← Real.rpow_sub ht0]; congr 2; ring
    rwa [hcoeff] at hmul
  have hA_mass : ∑ i ∈ A, ‖w i‖ ^ 2 ≤ C_H * t ^ (δ / 2 - η) := by
    have hcheb : τ * ∑ i ∈ A, ‖w i‖ ^ 2 ≤ ∑ i : Port, ‖w i‖ ^ 4 := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ A, τ * ‖w i‖ ^ 2
          ≤ ∑ i ∈ A, ‖w i‖ ^ 4 := Finset.sum_le_sum fun i hi => by have := mul_le_mul_of_nonneg_right ((Finset.mem_filter.mp hi).2.le) (sq_nonneg ‖w i‖); linarith
        _ ≤ ∑ i : Port, ‖w i‖ ^ 4 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => by positivity
    calc ∑ i ∈ A, ‖w i‖ ^ 2 ≤ (C_H * t ^ (1 + δ)) / τ := (le_div_iff₀' (Real.rpow_pos_of_pos ht0 _)).mpr (hcheb.trans hw_fourth)
      _ = C_H * t ^ (δ / 2 - η) := by rw [mul_div_assoc, ← Real.rpow_sub ht0]; congr 2; ring
  have hgram_hsSq : Traces.hsNormSq ((Matrix.diagonal w_hi * T) * (Matrix.diagonal w_hi * T)ᴴ) ≤ (C_W ^ 2 * (C_col * C_vol * C_f + C_H ^ 2)) * t ^ (δ + 2 * η) := by
    have hB_eq : (Matrix.diagonal w_hi * T) * (Matrix.diagonal w_hi * T)ᴴ = Matrix.diagonal w_hi * (T * Tᴴ) * Matrix.diagonal (fun i => star (w_hi i)) := by
      rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc T]; rfl
    rw [hB_eq]
    have hent : ∀ i j : Port, ‖(Matrix.diagonal w_hi * (T * Tᴴ) * Matrix.diagonal (fun k => star (w_hi k))) i j‖ ^ 2 ≤
          C_W ^ 2 * (‖w_hi i‖ ^ 2 * ‖w_hi j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β))) := fun i j => by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, norm_star, mul_pow, mul_pow]; have hd_pos : 0 < 1 + dist i j := by linarith [hdist_nn i j]
      have hsq_dec : ‖(T * Tᴴ) i j‖ ^ 2 ≤ C_W ^ 2 * (1 + dist i j) ^ (-(2 * β)) := by
        calc ‖(T * Tᴴ) i j‖ ^ 2 ≤ (C_W * (1 + dist i j) ^ (-β)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgram_decay i j) 2
          _ = C_W ^ 2 * (1 + dist i j) ^ (-(2 * β)) := by rw [mul_pow, ← Real.rpow_natCast ((1 + dist i j) ^ (-β)) 2, ← Real.rpow_mul hd_pos.le]; congr 2; ring
      have := mul_le_mul_of_nonneg_left hsq_dec (by positivity : 0 ≤ ‖w_hi i‖ ^ 2 * ‖w_hi j‖ ^ 2); linarith
    let R : ℝ := t ^ (-(1 / 10 : ℝ))
    have hsum_A : ∑ i : Port, ∑ j : Port, ‖w_hi i‖ ^ 2 * ‖w_hi j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β)) =
        ∑ i ∈ A, ∑ j ∈ A, ‖w i‖ ^ 2 * ‖w j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β)) := by
      rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [w_hi, hi])]
      exact Finset.sum_congr rfl fun i hi => by
        rw [← Finset.sum_subset (Finset.subset_univ A) (fun j _ hj => by simp [w_hi, hj])]; exact Finset.sum_congr rfl fun j hj => by simp [w_hi, hi, hj]
    have hnear_far : ∑ i ∈ A, ∑ j ∈ A, ‖w i‖ ^ 2 * ‖w j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β)) ≤
        C_col * C_vol * C_f * t ^ (7 / 10 : ℝ) + C_H ^ 2 * t ^ (δ - 2 * η + (2 / 10 : ℝ) * β) := by
      rw [Finset.sum_congr rfl fun i _ => (Finset.sum_filter_add_sum_filter_not A (fun j => dist i j ≤ R) _).symm, Finset.sum_add_distrib]
      have ht7 : t ^ (-(3 / 10 : ℝ)) * t = t ^ (7 / 10 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]; congr 1; norm_num
      have hnear : ∑ i ∈ A, ∑ j ∈ A.filter (fun j => dist i j ≤ R), ‖w i‖ ^ 2 * ‖w j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β)) ≤ C_col * C_vol * C_f * t ^ (7 / 10 : ℝ) := by
        calc ∑ i ∈ A, ∑ j ∈ A.filter (fun j => dist i j ≤ R), ‖w i‖ ^ 2 * ‖w j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β))
            ≤ ∑ i ∈ A, ‖w i‖ ^ 2 * (C_vol * C_f * t ^ (7 / 10 : ℝ)) := Finset.sum_le_sum fun i _ => by
              calc ∑ j ∈ A.filter (fun j => dist i j ≤ R), ‖w i‖ ^ 2 * ‖w j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β))
                  ≤ ∑ _j ∈ A.filter (fun j => dist i j ≤ R), ‖w i‖ ^ 2 * (C_f * t) := Finset.sum_le_sum fun j _ => by
                    have h1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hdist_nn i j] : (1 : ℝ) ≤ 1 + dist i j) (by linarith : -(2 * β) ≤ 0)
                    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hw_max j) (sq_nonneg ‖w i‖)) h1 (Real.rpow_nonneg (by linarith [hdist_nn i j]) _) (by positivity)
                    linarith
                _ = ((A.filter (fun j => dist i j ≤ R)).card : ℝ) * (‖w i‖ ^ 2 * (C_f * t)) := by simp [nsmul_eq_mul]
                _ ≤ (C_vol * t ^ (-(3 / 10 : ℝ))) * (‖w i‖ ^ 2 * (C_f * t)) := mul_le_mul_of_nonneg_right
                    ((Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A)))).trans (hball_vol i))
                    (by positivity)
                _ = ‖w i‖ ^ 2 * (C_vol * C_f * t ^ (7 / 10 : ℝ)) := by linear_combination C_vol * ‖w i‖ ^ 2 * C_f * ht7
          _ = (∑ i ∈ A, ‖w i‖ ^ 2) * (C_vol * C_f * t ^ (7 / 10 : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ C_col * (C_vol * C_f * t ^ (7 / 10 : ℝ)) := mul_le_mul_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => sq_nonneg _).trans hw_sq) (by positivity)
          _ = C_col * C_vol * C_f * t ^ (7 / 10 : ℝ) := by ring
      have hfar : ∑ i ∈ A, ∑ j ∈ A.filter (fun j => ¬ dist i j ≤ R),
          ‖w i‖ ^ 2 * ‖w j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β)) ≤ C_H ^ 2 * t ^ (δ - 2 * η + (2 / 10 : ℝ) * β) := by
        calc ∑ i ∈ A, ∑ j ∈ A.filter (fun j => ¬ dist i j ≤ R), ‖w i‖ ^ 2 * ‖w j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β))
            ≤ ∑ i ∈ A, ∑ j ∈ A, ‖w i‖ ^ 2 * ‖w j‖ ^ 2 * t ^ ((2 / 10 : ℝ) * β) := Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (by
                have hgt : R < dist i j := not_le.mp (Finset.mem_filter.mp hj).2
                calc (1 + dist i j) ^ (-(2 * β)) ≤ R ^ (-(2 * β)) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht0 _) (by linarith) (by linarith)
                  _ = t ^ ((2 / 10 : ℝ) * β) := by dsimp only [R]; rw [← Real.rpow_mul ht0.le]; congr 1; ring) (by positivity)).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A) fun _ _ _ => by positivity)
          _ = (∑ i ∈ A, ‖w i‖ ^ 2) ^ 2 * t ^ ((2 / 10 : ℝ) * β) := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
          _ ≤ (C_H * t ^ (δ / 2 - η)) ^ 2 * t ^ ((2 / 10 : ℝ) * β) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA_mass 2) (Real.rpow_nonneg ht0.le _)
          _ = C_H ^ 2 * t ^ (δ - 2 * η + (2 / 10 : ℝ) * β) := by
              rw [mul_pow, mul_assoc, ← Real.rpow_natCast (t ^ (δ / 2 - η)) 2, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; congr 2; ring
      linarith
    have hdom1 := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hmargin2
    have hdom2 := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith : δ + 2 * η ≤ δ - 2 * η + (2 / 10 : ℝ) * β); unfold Traces.hsNormSq
    calc ∑ i : Port, ∑ j : Port, ‖(Matrix.diagonal w_hi * (T * Tᴴ) * Matrix.diagonal (fun k => star (w_hi k))) i j‖ ^ 2
        ≤ C_W ^ 2 * ∑ i ∈ A, ∑ j ∈ A, ‖w i‖ ^ 2 * ‖w j‖ ^ 2 * (1 + dist i j) ^ (-(2 * β)) := by
          rw [← hsum_A, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hent i j
      _ ≤ C_W ^ 2 * ((C_col * C_vol * C_f + C_H ^ 2) * t ^ (δ + 2 * η)) := mul_le_mul_of_nonneg_left (hnear_far.trans (by
            have := mul_le_mul_of_nonneg_left hdom1 (by positivity : 0 ≤ C_col * C_vol * C_f)
            have := mul_le_mul_of_nonneg_left hdom2 (sq_nonneg C_H); linarith)) (sq_nonneg C_W)
      _ = (C_W ^ 2 * (C_col * C_vol * C_f + C_H ^ 2)) * t ^ (δ + 2 * η) := by ring
  have hhi : Traces.OpNormLe (Matrix.diagonal w_hi * T) (Real.sqrt C_A * t ^ ((δ / 2 + η) / 2)) := by
    refine Traces.opNormLe_mono (opNormLe_sqrt_hsNorm_gram _) ?_
    have hhs : Traces.hsNorm ((Matrix.diagonal w_hi * T) * (Matrix.diagonal w_hi * T)ᴴ) ≤ C_A * t ^ (δ / 2 + η) := by
      unfold Traces.hsNorm
      calc Real.sqrt (Traces.hsNormSq _) ≤ Real.sqrt ((C_W ^ 2 * (C_col * C_vol * C_f + C_H ^ 2)) * t ^ (δ + 2 * η)) := Real.sqrt_le_sqrt hgram_hsSq
        _ = C_A * t ^ (δ / 2 + η) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (t ^ (δ + 2 * η)), ← Real.rpow_mul ht0.le]; congr 2; ring
    calc Real.sqrt (Traces.hsNorm _) ≤ Real.sqrt (C_A * t ^ (δ / 2 + η)) := Real.sqrt_le_sqrt hhs
      _ = Real.sqrt C_A * t ^ ((δ / 2 + η) / 2) := by rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (t ^ (δ / 2 + η)), ← Real.rpow_mul ht0.le]; congr 2; ring
  rw [hsplit]; simpa [add_mul] using Traces.opNormLe_add hlo hhi

end WardAndGram

/-! ## Section 5: 3D Torus Fourier/Sobolev & Displacement Inequalities -/

section TorusSobolev
/-- Cyclic 1D distance to `0` on `ZMod L`. -/
def zmodAbs {L : ℕ} (a : ZMod L) : ℕ := min a.val (L - a.val)
/-- `ℓ∞` norm on `Torus3D L`. -/
def torusLinfNorm {L : ℕ} (k : Torus3D L) : ℕ :=
  max (zmodAbs (k 0)) (max (zmodAbs (k 1)) (zmodAbs (k 2)))
/-- Positive coordinate unit vector `e_d` on `Torus3D L`. -/
def torusBasis (L : ℕ) (d : Fin 3) : Torus3D L := fun j => if j = d then 1 else 0
/-- Primitive `L`-th root of unity power `e^{2πi m / L}`. -/
def torusZeta (L : ℕ) (m : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ))
/-- 3D torus Fourier character `χ_k(x) = ∏_{d=0}^2 e^{2πi k_d x_d / L}`. -/
def torusChar (L : ℕ) (k x : Torus3D L) : ℂ := ∏ d : Fin 3, torusZeta L ((k d).val * (x d).val)
/-- Unitary 3D discrete Fourier transform `f̂(k) = L^{-3/2} ∑_x f(x) conj(χ_k(x))`. -/
def torusDFT (L : ℕ) [NeZero L] (f : Torus3D L → ℂ) (k : Torus3D L) : ℂ := (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ∑ x : Torus3D L, f x * star (torusChar L k x)
/-- Lattice Laplacian Fourier symbol `μ(k) = 4 ∑_{d=0}^2 sin²(π k_d / L)`. -/
def torusLapSymbol (L : ℕ) (k : Torus3D L) : ℝ := 4 * ∑ d : Fin 3, Real.sin (Real.pi * ((k d).val : ℝ) / (L : ℝ)) ^ 2
/-- Discrete gradient squared norm `‖∇v‖₂² = ∑_x ∑_d |v(x + e_d) - v(x)|²`. -/
def torusGradNormSq (L : ℕ) [NeZero L] (v : Torus3D L → ℂ) : ℝ := ∑ x : Torus3D L, ∑ d : Fin 3, ‖v (x + torusBasis L d) - v x‖ ^ 2
/-- Inverse lattice Laplacian form `Λ⁺(g) = ∑_{k ≠ 0} |ĝ(k)|² / μ(k)`. -/
def torusInvLap (L : ℕ) [NeZero L] (g : Torus3D L → ℂ) : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Torus3D L => k ≠ 0), ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k
/-- Vector `ℓ¹` norm `∑_i ‖v i‖`. -/
def vecL1Norm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i : ι, ‖v i‖
private lemma torusZeta_add (L : ℕ) (m n : ℤ) : torusZeta L (m + n) = torusZeta L m * torusZeta L n := by unfold torusZeta; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma torusZeta_zero (L : ℕ) : torusZeta L 0 = 1 := by simp [torusZeta]
private lemma torusZeta_neg (L : ℕ) (m : ℤ) : torusZeta L (-m) = star (torusZeta L m) := by
  unfold torusZeta; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
private lemma norm_torusZeta (L : ℕ) (m : ℤ) : ‖torusZeta L m‖ = 1 := by
  unfold torusZeta; rw [show 2 * ↑Real.pi * Complex.I * (m : ℂ) / (L : ℂ) = (((2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
private lemma torusZeta_mul_L {L : ℕ} [NeZero L] (k : ℤ) : torusZeta L (k * (L : ℤ)) = 1 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L); unfold torusZeta
  rw [show 2 * ↑Real.pi * Complex.I * ((k * (L : ℤ) : ℤ) : ℂ) / (L : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hL]]
  exact Complex.exp_int_mul_two_pi_mul_I k
private lemma torusZeta_mod_eq {L : ℕ} [NeZero L] (m n : ℤ) (h : (L : ℤ) ∣ (m - n)) : torusZeta L m = torusZeta L n := by
  rcases h with ⟨k, hk⟩
  rw [show m = n + k * (L : ℤ) by linarith, torusZeta_add, torusZeta_mul_L, mul_one]
private lemma torusZeta_zmod_add {L : ℕ} [NeZero L] (a x y : ZMod L) : torusZeta L ((a.val : ℤ) * ((x + y).val : ℤ)) =
    torusZeta L ((a.val : ℤ) * (x.val : ℤ)) * torusZeta L ((a.val : ℤ) * (y.val : ℤ)) := by
  rw [← torusZeta_add, ← mul_add]; refine torusZeta_mod_eq _ _ ?_
  have hmod : ((x + y).val : ℤ) % (L : ℤ) = ((x.val : ℤ) + (y.val : ℤ)) % (L : ℤ) := by rw [ZMod.val_add]; push_cast; rw [Int.emod_emod]
  have hdvd : (L : ℤ) ∣ ((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  rcases hdvd with ⟨q, hq⟩
  refine ⟨(a.val : ℤ) * q, ?_⟩; linear_combination (a.val : ℤ) * hq
private lemma torusZeta_ne_one_of_ne_zero {L : ℕ} [NeZero L] {a : ZMod L} (ha : a ≠ 0) : torusZeta L (a.val : ℤ) ≠ 1 := by
  intro heq; have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
  have hlt : a.val < L := ZMod.val_lt a; have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have harg_pos : 0 < 2 * Real.pi * (a.val : ℝ) / (L : ℝ) := by positivity
  have harg_lt : 2 * Real.pi * (a.val : ℝ) / (L : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hLpos]; have hlt_r : (a.val : ℝ) < (L : ℝ) := Nat.cast_lt.mpr hlt; nlinarith [Real.pi_pos]
  unfold torusZeta at heq
  rw [show 2 * ↑Real.pi * Complex.I * ((a.val : ℤ) : ℂ) / (L : ℂ) = (((2 * Real.pi * (a.val : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring] at heq
  rcases Complex.exp_eq_one_iff.mp heq with ⟨n, hn⟩
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : ((2 * Real.pi * (a.val : ℝ) / (L : ℝ) : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi) := by
    have h1 : (((2 * Real.pi * (a.val : ℝ) / (L : ℝ) : ℝ) : ℂ) - (n : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by linear_combination hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero)
  have hreal : 2 * Real.pi * (a.val : ℝ) / (L : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.re hdiv; simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
  have hn0 : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
  have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hn_int0 : (0 : ℤ) < n := Int.cast_pos.mp hn0; have hn_int1 : n < (1 : ℤ) := by exact_mod_cast hn1
  omega
private lemma sum_torusZeta_zmod {L : ℕ} [NeZero L] (a : ZMod L) : ∑ x : ZMod L, torusZeta L ((a.val : ℤ) * (x.val : ℤ)) = if a = 0 then (L : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [torusZeta_zero, ZMod.card]
  · simp only [ha, ↓reduceIte]; let S : ℂ := ∑ x : ZMod L, torusZeta L ((a.val : ℤ) * (x.val : ℤ))
    have hshift : S = torusZeta L ((a.val : ℤ) * ((1 : ZMod L).val : ℤ)) * S := by
      dsimp only [S]; rw [Finset.mul_sum]; symm; refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun x => ?_
      change torusZeta L ((a.val : ℤ) * ((1 : ZMod L).val : ℤ)) * torusZeta L ((a.val : ℤ) * (x.val : ℤ)) = torusZeta L ((a.val : ℤ) * ((x + 1).val : ℤ))
      rw [torusZeta_zmod_add, mul_comm]
    have h1val : torusZeta L ((a.val : ℤ) * ((1 : ZMod L).val : ℤ)) = torusZeta L (a.val : ℤ) := by
      by_cases hL1 : L = 1
      · subst hL1; exfalso; exact ha (Subsingleton.elim a 0)
      · have : Fact (1 < L) := ⟨Nat.lt_of_le_of_ne (NeZero.one_le) (Ne.symm hL1)⟩; simp [ZMod.val_one]
    rw [h1val] at hshift; have hmul : (1 - torusZeta L (a.val : ℤ)) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (torusZeta_ne_one_of_ne_zero ha).symm)
private lemma torusChar_orthog {L : ℕ} [NeZero L] (k l : Torus3D L) : ∑ x : Torus3D L, torusChar L k x * star (torusChar L l x) = if k = l then ((L : ℂ) ^ 3) else 0 := by
  have hprod : ∀ x : Torus3D L, torusChar L k x * star (torusChar L l x) = ∏ d : Fin 3, torusZeta L (((k d - l d).val : ℤ) * ((x d).val : ℤ)) := fun x => by
    simp only [torusChar, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun d _ => ?_
    rw [← Complex.star_def, ← torusZeta_neg, ← torusZeta_add]; refine torusZeta_mod_eq _ _ ?_
    have hmod : ((k d - l d).val : ℤ) % (L : ℤ) = ((k d).val - (l d).val : ℤ) % (L : ℤ) := by
      have hsub : (k d - l d) + l d = k d := sub_add_cancel _ _; have h1 := congrArg ZMod.val hsub; rw [ZMod.val_add] at h1
      have h2 : (((k d - l d).val : ℤ) + ((l d).val : ℤ)) % (L : ℤ) = ((k d).val : ℤ) % (L : ℤ) := by
        have hlt := ZMod.val_lt (k d); rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hlt), ← h1]; push_cast; rfl
      have hd : (L : ℤ) ∣ (((k d - l d).val : ℤ) + ((l d).val : ℤ)) - ((k d).val : ℤ) := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h2, sub_self, Int.zero_emod])
      rcases hd with ⟨q, hq⟩
      have hrew : ((k d - l d).val : ℤ) = ((k d).val - (l d).val : ℤ) + q * (L : ℤ) := by linarith
      rw [hrew, Int.add_mul_emod_self_right]
    have hd : (L : ℤ) ∣ (((k d).val : ℤ) - ((l d).val : ℤ)) - ((k d - l d).val : ℤ) := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    rcases hd with ⟨q, hq⟩
    exact ⟨q * ((x d).val : ℤ), by linear_combination ((x d).val : ℤ) * hq⟩
  simp_rw [hprod]; rw [← Fintype.prod_sum (fun d (a : ZMod L) => torusZeta L (((k d - l d).val : ℤ) * (a.val : ℤ)))]; simp_rw [sum_torusZeta_zmod]
  by_cases hkl : k = l
  · subst hkl; simp [pow_succ]
  · simp only [hkl, ↓reduceIte]; have ⟨d₀, hd₀⟩ : ∃ d : Fin 3, k d ≠ l d := by by_contra h; push Not at h; exact hkl (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [sub_ne_zero.mpr hd₀])
/-- **3D Torus Parseval & Inner Product Identity**. -/
theorem torusDFT_inner_eq {L : ℕ} [NeZero L] (f g : Torus3D L → ℂ) : Traces.cInner (torusDFT L f) (torusDFT L g) = Traces.cInner f g := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L); let s : ℂ := (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
  have hnorm : s * s * ((L : ℂ) ^ 3) = 1 := by
    have hr : (L : ℝ) ^ (-(3 / 2 : ℝ)) * (L : ℝ) ^ (-(3 / 2 : ℝ)) * (L : ℝ) ^ 3 = 1 := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_natCast (L : ℝ) 3, ← Real.rpow_add hLpos]; norm_num
    dsimp only [s]; exact_mod_cast hr
  unfold Traces.cInner torusDFT; simp_rw [Complex.star_def, map_mul, Complex.conj_ofReal, map_sum, map_mul, starRingEnd_self_apply]
  change ∑ k : Torus3D L, s * (∑ x : Torus3D L, starRingEnd ℂ (f x) * torusChar L k x) * (s * ∑ y : Torus3D L, g y * starRingEnd ℂ (torusChar L k y)) = _
  have hexp :
      ∑ k : Torus3D L, s * (∑ x : Torus3D L, starRingEnd ℂ (f x) * torusChar L k x) * (s * ∑ y : Torus3D L, g y * starRingEnd ℂ (torusChar L k y)) =
        (s * s) * ∑ x : Torus3D L, ∑ y : Torus3D L, starRingEnd ℂ (f x) * g y * ∑ k : Torus3D L, torusChar L k x * star (torusChar L k y) := by
    rw [Finset.mul_sum]
    calc ∑ k : Torus3D L, s * (∑ x : Torus3D L, starRingEnd ℂ (f x) * torusChar L k x) * (s * ∑ y : Torus3D L, g y * starRingEnd ℂ (torusChar L k y))
        = ∑ k : Torus3D L, ∑ x : Torus3D L, ∑ y : Torus3D L, (s * s) * (starRingEnd ℂ (f x) * g y * (torusChar L k x * star (torusChar L k y))) :=
          Finset.sum_congr rfl fun k _ => by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by simp only [Complex.star_def]; ring
      _ = ∑ x : Torus3D L, ∑ y : Torus3D L, ∑ k : Torus3D L, (s * s) * (starRingEnd ℂ (f x) * g y * (torusChar L k x * star (torusChar L k y))) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp]; have hchar_sym : ∀ k x : Torus3D L, torusChar L k x = torusChar L x k := fun k x => Finset.prod_congr rfl fun d _ => by simp [mul_comm]
  simp_rw [hchar_sym, torusChar_orthog]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hyx => by simp [Ne.symm hyx]) (fun h => absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte]
  linear_combination starRingEnd ℂ (f x) * g x * hnorm
theorem torusDFT_parseval {L : ℕ} [NeZero L] (f : Torus3D L → ℂ) : Traces.vecNormSq (torusDFT L f) = Traces.vecNormSq f := by
  have h := congrArg Complex.re (torusDFT_inner_eq f f); rwa [Traces.cInner_self_re, Traces.cInner_self_re] at h
/-- **Exact 3D Torus Gradient-Symbol Identity**: `‖∇v‖₂² = ∑_k μ(k) |v̂(k)|²`. -/
theorem torusGradNormSq_eq_fourier {L : ℕ} [NeZero L] (v : Torus3D L → ℂ) : torusGradNormSq L v = ∑ k : Torus3D L, torusLapSymbol L k * ‖torusDFT L v k‖ ^ 2 := by
  have hstep : ∀ d : Fin 3, ∑ x : Torus3D L, ‖v (x + torusBasis L d) - v x‖ ^ 2 =
      ∑ k : Torus3D L, (4 * Real.sin (Real.pi * ((k d).val : ℝ) / (L : ℝ)) ^ 2) * ‖torusDFT L v k‖ ^ 2 := by
    intro d; let w : Torus3D L → ℂ := fun x => v (x + torusBasis L d) - v x
    have hpar := (torusDFT_parseval w).symm; change Traces.vecNormSq w = _; rw [hpar]; unfold Traces.vecNormSq; refine Finset.sum_congr rfl fun k _ => ?_
    have hdft : torusDFT L w k = (torusZeta L ((k d).val : ℤ) - 1) * torusDFT L v k := by
      unfold torusDFT w; let s : ℂ := (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
      change s * ∑ x : Torus3D L, (v (x + torusBasis L d) - v x) * star (torusChar L k x) =
        (torusZeta L ((k d).val : ℤ) - 1) * (s * ∑ x : Torus3D L, v x * star (torusChar L k x))
      rw [show (torusZeta L ((k d).val : ℤ) - 1) * (s * ∑ x : Torus3D L, v x * star (torusChar L k x)) =
          s * ((∑ x : Torus3D L, v x * (torusZeta L ((k d).val : ℤ) * star (torusChar L k x))) - ∑ x : Torus3D L, v x * star (torusChar L k x)) by
        rw [sub_mul, ← mul_assoc, mul_comm (torusZeta _ _) s, mul_assoc, one_mul, ← mul_sub]
        congr 1; rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring]
      congr 1; simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1; refine Fintype.sum_equiv (Equiv.addRight (torusBasis L d)) _ _ fun x => ?_
      change v (x + torusBasis L d) * star (torusChar L k x) = v (x + torusBasis L d) * (torusZeta L ((k d).val : ℤ) * star (torusChar L k (x + torusBasis L d))); congr 1
      have hchar_add : torusChar L k (x + torusBasis L d) = torusZeta L ((k d).val : ℤ) * torusChar L k x := by
        unfold torusChar
        have hprod : ∀ j : Fin 3, torusZeta L (((k j).val : ℤ) * (((x + torusBasis L d) j).val : ℤ)) =
            (if j = d then torusZeta L ((k d).val : ℤ) else 1) * torusZeta L (((k j).val : ℤ) * ((x j).val : ℤ)) := by
          intro j; change torusZeta L (((k j).val : ℤ) * ((x j + torusBasis L d j).val : ℤ)) = _; rw [torusZeta_zmod_add]
          by_cases hjd : j = d
          · subst hjd; simp only [torusBasis, ↓reduceIte]
            by_cases hL1 : L = 1
            · subst hL1; rw [Subsingleton.elim (k j) 0]; simp [torusZeta_zero]
            · have : Fact (1 < L) := ⟨Nat.lt_of_le_of_ne NeZero.one_le (Ne.symm hL1)⟩; simp [ZMod.val_one, mul_comm]
          · simp [torusBasis, hjd, torusZeta_zero]
        simp only [hprod, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hstar : star (torusChar L k (x + torusBasis L d)) = torusZeta L (-((k d).val : ℤ)) * star (torusChar L k x) := by rw [hchar_add, star_mul, torusZeta_neg]; ring
      have hinv : torusZeta L ((k d).val : ℤ) * torusZeta L (-((k d).val : ℤ)) = 1 := by rw [← torusZeta_add, add_neg_cancel, torusZeta_zero]
      rw [hstar, ← mul_assoc, hinv, one_mul]
    rw [hdft, norm_mul, mul_pow]; congr 1; let θ : ℝ := Real.pi * ((k d).val : ℝ) / (L : ℝ)
    have hnorm_z : ‖torusZeta L ((k d).val : ℤ) - 1‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
      unfold torusZeta; have harg : 2 * ↑Real.pi * Complex.I * ((k d).val : ℂ) / (L : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
      rw [Int.cast_natCast, harg, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, Complex.one_re,
        Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
        zero_add, Complex.one_im]
      have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by rw [Real.cos_two_mul, Real.cos_sq']; ring
      have hcs : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _; nlinarith
    exact hnorm_z
  unfold torusGradNormSq torusLapSymbol; rw [Finset.sum_comm]; simp_rw [hstep]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, Finset.mul_sum]
/-- Jordan lower bound on the torus Laplacian symbol: `16 ‖k‖_∞² / L² ≤ μ(k)`. -/
theorem torusLapSymbol_ge {L : ℕ} [NeZero L] (k : Torus3D L) : 16 * (torusLinfNorm k : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ torusLapSymbol L k := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h1d : ∀ d : Fin 3, 4 * (zmodAbs (k d) : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ Real.sin (Real.pi * ((k d).val : ℝ) / (L : ℝ)) ^ 2 := by
    intro d; let a := (k d).val; have ha_lt : a < L := ZMod.val_lt (k d)
    have hz_le : (zmodAbs (k d) : ℝ) ≤ (L : ℝ) / 2 := by
      have h2n : 2 * zmodAbs (k d) ≤ L := by unfold zmodAbs; omega
      have h2r : (2 : ℝ) * (zmodAbs (k d) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2n
      linarith
    have hθ0 : 0 ≤ Real.pi * (zmodAbs (k d) : ℝ) / (L : ℝ) := by positivity
    have hθ_le : Real.pi * (zmodAbs (k d) : ℝ) / (L : ℝ) ≤ Real.pi / 2 := by rw [div_le_iff₀ hLpos]; nlinarith [Real.pi_pos]
    have hjord : 2 * (zmodAbs (k d) : ℝ) / (L : ℝ) ≤ Real.sin (Real.pi * (zmodAbs (k d) : ℝ) / (L : ℝ)) := by
      have h := Real.mul_le_sin hθ0 hθ_le
      have hrew : 2 / Real.pi * (Real.pi * (zmodAbs (k d) : ℝ) / (L : ℝ)) = 2 * (zmodAbs (k d) : ℝ) / (L : ℝ) := by field_simp [Real.pi_ne_zero]
      rwa [hrew] at h
    have hsin_eq : Real.sin (Real.pi * (zmodAbs (k d) : ℝ) / (L : ℝ)) = Real.sin (Real.pi * (a : ℝ) / (L : ℝ)) := by
      unfold zmodAbs
      rcases le_total a (L - a) with hle | hle
      · rw [min_eq_left hle]
      · rw [min_eq_right hle, Nat.cast_sub ha_lt.le]
        rw [show Real.pi * ((L : ℝ) - (a : ℝ)) / (L : ℝ) = Real.pi - Real.pi * (a : ℝ) / (L : ℝ) by field_simp [hLpos.ne'], Real.sin_pi_sub]
    rw [← hsin_eq]; have hsq := pow_le_pow_left₀ (by positivity) hjord 2
    calc 4 * (zmodAbs (k d) : ℝ) ^ 2 / (L : ℝ) ^ 2 = (2 * (zmodAbs (k d) : ℝ) / (L : ℝ)) ^ 2 := by ring
      _ ≤ Real.sin (Real.pi * (zmodAbs (k d) : ℝ) / (L : ℝ)) ^ 2 := hsq
  have hmax : ∃ d : Fin 3, torusLinfNorm k = zmodAbs (k d) := by
    unfold torusLinfNorm
    rcases le_total (zmodAbs (k 1)) (zmodAbs (k 2)) with h12 | h12
    · rw [max_eq_right h12]
      rcases le_total (zmodAbs (k 0)) (zmodAbs (k 2)) with h02 | h02
      · exact ⟨2, max_eq_right h02⟩
      · exact ⟨0, max_eq_left h02⟩
    · rw [max_eq_left h12]
      rcases le_total (zmodAbs (k 0)) (zmodAbs (k 1)) with h01 | h01
      · exact ⟨1, max_eq_right h01⟩
      · exact ⟨0, max_eq_left h01⟩
  rcases hmax with ⟨d₀, hd₀⟩
  rw [hd₀]; unfold torusLapSymbol
  have hsingle := Finset.single_le_sum (f := fun d : Fin 3 => Real.sin (Real.pi * ((k d).val : ℝ) / (L : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ d₀)
  calc 16 * (zmodAbs (k d₀) : ℝ) ^ 2 / (L : ℝ) ^ 2
      = 4 * (4 * (zmodAbs (k d₀) : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
    _ ≤ 4 * Real.sin (Real.pi * ((k d₀).val : ℝ) / (L : ℝ)) ^ 2 := by linarith [h1d d₀]
    _ ≤ 4 * ∑ d : Fin 3, Real.sin (Real.pi * ((k d).val : ℝ) / (L : ℝ)) ^ 2 := by linarith [hsingle]
private lemma torusLinfNorm_pos_of_ne_zero {L : ℕ} [NeZero L] {k : Torus3D L} (hne : k ≠ 0) : 1 ≤ torusLinfNorm k := by
  by_contra h0; push Not at h0
  have hz : torusLinfNorm k = 0 := by omega
  have h00 : zmodAbs (k 0) = 0 := by unfold torusLinfNorm at hz; omega
  have h01 : zmodAbs (k 1) = 0 := by unfold torusLinfNorm at hz; omega
  have h02 : zmodAbs (k 2) = 0 := by unfold torusLinfNorm at hz; omega
  apply hne; funext d
  have hd0 : zmodAbs (k d) = 0 := by
    match d with
    | ⟨0, _⟩ => exact h00
    | ⟨1, _⟩ => exact h01
    | ⟨2, _⟩ => exact h02
  unfold zmodAbs at hd0; have hlt := ZMod.val_lt (k d); exact (ZMod.val_eq_zero _).mp (by omega)
/-- Explicit 3D Fourier shell cardinality bound: `#{k ∈ Torus3D L : ‖k‖_∞ = j} ≤ 54 j²` (`j ≥ 1`). -/
theorem torus_shell_card_le {L : ℕ} [NeZero L] {j : ℕ} (hj : 1 ≤ j) : (Finset.univ.filter (fun k : Torus3D L => torusLinfNorm k = j)).card ≤ 54 * j ^ 2 := by
  have h1d_eq : (Finset.univ.filter (fun a : ZMod L => zmodAbs a = j)).card ≤ 2 := by
    have hsub : Finset.univ.filter (fun a : ZMod L => zmodAbs a = j) ⊆
        ({(j : ZMod L), (-(j : ZMod L))} : Finset (ZMod L)) := by
      intro a ha; have h := (Finset.mem_filter.mp ha).2; unfold zmodAbs at h; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
      · left; rw [← h1, ZMod.natCast_zmod_val]
      · right; have hlt := ZMod.val_lt a; have hsum : a.val + j = L := by omega
        have hcast : ((a.val + j : ℕ) : ZMod L) = 0 := by rw [hsum, ZMod.natCast_self]
        push_cast at hcast; rw [ZMod.natCast_zmod_val] at hcast; exact eq_neg_of_add_eq_zero_left hcast
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have h1d_le : (Finset.univ.filter (fun a : ZMod L => zmodAbs a ≤ j)).card ≤ 2 * j + 1 := by
    have hsub : Finset.univ.filter (fun a : ZMod L => zmodAbs a ≤ j) ⊆
        (Finset.range (j + 1)).image (fun r : ℕ => (r : ZMod L)) ∪
        (Finset.Icc 1 j).image (fun r : ℕ => -(r : ZMod L)) := by
      intro a ha; have h := (Finset.mem_filter.mp ha).2; unfold zmodAbs at h
      rcases le_total a.val (L - a.val) with hle | hle
      · rw [min_eq_left hle] at h; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr (by omega), ZMod.natCast_zmod_val a⟩)
      · rw [min_eq_right hle] at h
        by_cases ha0 : a.val = 0
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by
            rw [Nat.cast_zero, (ZMod.val_eq_zero a).mp ha0]⟩)
        · have hlt := ZMod.val_lt a; refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨L - a.val, Finset.mem_Icc.mpr ⟨by omega, h⟩, ?_⟩)
          have hsum : a.val + (L - a.val) = L := by omega
          have hcast : ((a.val + (L - a.val) : ℕ) : ZMod L) = 0 := by rw [hsum, ZMod.natCast_self]
          push_cast at hcast; rw [ZMod.natCast_zmod_val] at hcast; exact (eq_neg_of_add_eq_zero_left hcast).symm
    calc (Finset.univ.filter (fun a : ZMod L => zmodAbs a ≤ j)).card
        ≤ ((Finset.range (j + 1)).image (fun r : ℕ => (r : ZMod L))).card + ((Finset.Icc 1 j).image (fun r : ℕ => -(r : ZMod L))).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ (Finset.range (j + 1)).card + (Finset.Icc 1 j).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * j + 1 := by simp [Finset.card_range, Nat.card_Icc]; omega
  let S_eq := Finset.univ.filter (fun a : ZMod L => zmodAbs a = j); let S_le := Finset.univ.filter (fun a : ZMod L => zmodAbs a ≤ j)
  let F0 : Finset (Torus3D L) := Finset.univ.filter (fun k : Torus3D L => k 0 ∈ S_eq ∧ k 1 ∈ S_le ∧ k 2 ∈ S_le)
  let F1 : Finset (Torus3D L) := Finset.univ.filter (fun k : Torus3D L => k 0 ∈ S_le ∧ k 1 ∈ S_eq ∧ k 2 ∈ S_le)
  let F2 : Finset (Torus3D L) := Finset.univ.filter (fun k : Torus3D L => k 0 ∈ S_le ∧ k 1 ∈ S_le ∧ k 2 ∈ S_eq)
  have hcov : Finset.univ.filter (fun k : Torus3D L => torusLinfNorm k = j) ⊆ F0 ∪ F1 ∪ F2 := by
    intro k hk; have h := (Finset.mem_filter.mp hk).2; have h0 : k 0 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold torusLinfNorm at h; omega⟩
    have h1 : k 1 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold torusLinfNorm at h; omega⟩
    have h2 : k 2 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold torusLinfNorm at h; omega⟩
    have hor : zmodAbs (k 0) = j ∨ zmodAbs (k 1) = j ∨ zmodAbs (k 2) = j := by unfold torusLinfNorm at h; omega
    rcases hor with e0 | e1 | e2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e0⟩, h1, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e1⟩, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e2⟩⟩)
  have hprod_card : ∀ (A B C : Finset (ZMod L)), (Finset.univ.filter (fun k : Torus3D L => k 0 ∈ A ∧ k 1 ∈ B ∧ k 2 ∈ C)).card = A.card * B.card * C.card := fun A B C => by
    let e : Torus3D L ≃ (ZMod L × ZMod L) × ZMod L :=
      { toFun := fun k => ((k 0, k 1), k 2)
        invFun := fun p => ![p.1.1, p.1.2, p.2]
        left_inv := fun k => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by rfl }
    have himg : (Finset.univ.filter (fun k : Torus3D L => k 0 ∈ A ∧ k 1 ∈ B ∧ k 2 ∈ C)).image e = (A ×ˢ B) ×ˢ C := by
      ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]; constructor
      · rintro ⟨k, ⟨h0, h1, h2⟩, rfl⟩; exact ⟨⟨h0, h1⟩, h2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨e.symm p, ⟨h0, h1, h2⟩, e.apply_symm_apply p⟩
    rw [← Finset.card_image_of_injective _ e.injective, himg, Finset.card_product, Finset.card_product]
  have h3j : S_le.card ≤ 3 * j := h1d_le.trans (by omega)
  have hF0 : F0.card ≤ 18 * j ^ 2 := by
    rw [hprod_card]
    calc S_eq.card * S_le.card * S_le.card ≤ 2 * (3 * j) * (3 * j) := Nat.mul_le_mul (Nat.mul_le_mul h1d_eq h3j) h3j
      _ = 18 * j ^ 2 := by ring
  have hF1 : F1.card ≤ 18 * j ^ 2 := by
    rw [hprod_card]
    calc S_le.card * S_eq.card * S_le.card ≤ (3 * j) * 2 * (3 * j) := Nat.mul_le_mul (Nat.mul_le_mul h3j h1d_eq) h3j
      _ = 18 * j ^ 2 := by ring
  have hF2 : F2.card ≤ 18 * j ^ 2 := by
    rw [hprod_card]
    calc S_le.card * S_le.card * S_eq.card ≤ (3 * j) * (3 * j) * 2 := Nat.mul_le_mul (Nat.mul_le_mul h3j h3j) h1d_eq
      _ = 18 * j ^ 2 := by ring
  calc (Finset.univ.filter (fun k : Torus3D L => torusLinfNorm k = j)).card
      ≤ (F0 ∪ F1 ∪ F2).card := Finset.card_le_card hcov
    _ ≤ F0.card + F1.card + F2.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ 54 * j ^ 2 := by omega
/-- **Unconditional 3D Torus Inverse-Laplacian Sobolev Bound**: `Λ⁺(g) ≤ 4 · ‖g‖₂^{2/3} · ‖g‖₁^{4/3}` for EVERY
charge `g` on `Torus3D L` (`L ≥ 1`). -/
theorem torus_invLaplacian_le_sobolev {L : ℕ} [NeZero L] (g : Torus3D L → ℂ) : torusInvLap L g ≤ 4 * (Traces.vecNorm g) ^ (2 / 3 : ℝ) * (vecL1Norm g) ^ (4 / 3 : ℝ) := by
  by_cases hg0 : Traces.vecNorm g = 0
  · have hzero : g = 0 := by
      have hsq : Traces.vecNormSq g = 0 := by rw [← Traces.vecNorm_sq, hg0]; norm_num
      funext x; have hx := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hsq x (Finset.mem_univ x); exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    subst hzero; simp [torusInvLap, torusDFT, Traces.vecNorm, Traces.vecNormSq, vecL1Norm]
  have hg2_pos : 0 < Traces.vecNorm g := lt_of_le_of_ne (Traces.vecNorm_nonneg g) (Ne.symm hg0)
  have hg2_le_g1 : Traces.vecNorm g ≤ vecL1Norm g := by
    rw [Traces.vecNorm]; refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩; unfold Traces.vecNormSq vecL1Norm
    calc ∑ x : Torus3D L, ‖g x‖ ^ 2
        ≤ ∑ x : Torus3D L, ‖g x‖ * ∑ y : Torus3D L, ‖g y‖ := Finset.sum_le_sum fun x _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) (norm_nonneg _)
      _ = (∑ x : Torus3D L, ‖g x‖) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hg1_pos : 0 < vecL1Norm g := lt_of_lt_of_le hg2_pos hg2_le_g1; have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hcard : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by simp [Torus3D, ZMod.card]
  have hg1_le_L : vecL1Norm g ≤ (L : ℝ) ^ (3 / 2 : ℝ) * Traces.vecNorm g := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus3D L)) (fun _ => (1 : ℝ)) (fun x => ‖g x‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard] at hcs
    have hsq : (vecL1Norm g) ^ 2 ≤ ((L : ℝ) ^ (3 / 2 : ℝ) * Traces.vecNorm g) ^ 2 := by
      rw [mul_pow, Traces.vecNorm_sq, ← Real.rpow_natCast ((L : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul hLpos.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact hcs
    exact le_of_sq_le_sq hsq (by positivity)
  let b : ℝ := (Traces.vecNorm g / vecL1Norm g) ^ (2 / 3 : ℝ); have hb_pos : 0 < b := Real.rpow_pos_of_pos (div_pos hg2_pos hg1_pos) _
  have hb_ge_invL : (L : ℝ)⁻¹ ≤ b := by
    have hrat : (L : ℝ) ^ (-(3 / 2 : ℝ)) ≤ Traces.vecNorm g / vecL1Norm g := by
      rw [le_div_iff₀ hg1_pos, Real.rpow_neg hLpos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]; exact hg1_le_L
    calc (L : ℝ)⁻¹ = ((L : ℝ) ^ (-(3 / 2 : ℝ))) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_mul hLpos.le, show (-(3 / 2 : ℝ)) * (2 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      _ ≤ b := Real.rpow_le_rpow (Real.rpow_nonneg hLpos.le _) hrat (by norm_num)
  let B : ℝ := b * (L : ℝ); have hB1 : 1 ≤ B := by have := mul_le_mul_of_nonneg_right hb_ge_invL hLpos.le; rwa [inv_mul_cancel₀ hLpos.ne'] at this
  let K0 := Finset.univ.filter (fun k : Torus3D L => k ≠ 0)
  have hhat_le : ∀ k : Torus3D L, ‖torusDFT L g k‖ ^ 2 ≤ (L : ℝ) ^ (-3 : ℤ) * (vecL1Norm g) ^ 2 := fun k => by
    unfold torusDFT
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hLpos.le _), mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hLpos.le,
      show (-(3 / 2 : ℝ)) * (2 : ℕ) = (-3 : ℤ) by norm_num, Real.rpow_intCast]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (zpow_nonneg hLpos.le _); refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hchar1 : ‖torusChar L k x‖ = 1 := by unfold torusChar; rw [norm_prod]; exact Finset.prod_eq_one fun d _ => norm_torusZeta L _
    rw [norm_mul, norm_star, hchar1, mul_one]
  -- Split `K0` into `torusLinfNorm k ≤ Nat.floor B` (low) and `Nat.floor B < torusLinfNorm k` (high)
  let N : ℕ := Nat.floor B; rw [torusInvLap, ← Finset.sum_filter_add_sum_filter_not K0 (fun k => torusLinfNorm k ≤ N)]
  have hlow : ∑ k ∈ K0.filter (fun k => torusLinfNorm k ≤ N), ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k ≤ (54 / 16 : ℝ) * b * (vecL1Norm g) ^ 2 := by
    have hby_j : ∑ k ∈ K0.filter (fun k => torusLinfNorm k ≤ N), ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k =
        ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ (K0.filter (fun k => torusLinfNorm k ≤ N)).filter (fun k => torusLinfNorm k = j), ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k := by
      symm; refine Finset.sum_fiberwise_of_maps_to (fun k hk => ?_) _
      rcases Finset.mem_filter.mp hk with ⟨hk0, hkle⟩
      exact Finset.mem_Icc.mpr ⟨torusLinfNorm_pos_of_ne_zero (Finset.mem_filter.mp hk0).2, hkle⟩
    rw [hby_j]
    calc ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ (K0.filter (fun k => torusLinfNorm k ≤ N)).filter (fun k => torusLinfNorm k = j), ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k
        ≤ ∑ _j ∈ Finset.Icc 1 N, (54 / 16 : ℝ) / (L : ℝ) * (vecL1Norm g) ^ 2 := Finset.sum_le_sum fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
          have hterm : ∀ k ∈ (K0.filter (fun k => torusLinfNorm k ≤ N)).filter (fun k => torusLinfNorm k = j), ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k ≤
                (1 / (16 * (j : ℝ) ^ 2)) / (L : ℝ) * (vecL1Norm g) ^ 2 := fun k hk => by
            have hk_eq : torusLinfNorm k = j := (Finset.mem_filter.mp hk).2; have hsym := torusLapSymbol_ge k; rw [hk_eq] at hsym
            have hsym_pos : 0 < 16 * (j : ℝ) ^ 2 / (L : ℝ) ^ 2 := by positivity
            calc ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k
                ≤ ((L : ℝ) ^ (-3 : ℤ) * (vecL1Norm g) ^ 2) / (16 * (j : ℝ) ^ 2 / (L : ℝ) ^ 2) := div_le_div₀ (by positivity) (hhat_le k) hsym_pos hsym
              _ = (1 / (16 * (j : ℝ) ^ 2)) / (L : ℝ) * (vecL1Norm g) ^ 2 := by
                  rw [zpow_neg, show (L : ℝ) ^ (3 : ℤ) = (L : ℝ) ^ 3 by norm_cast]; field_simp [hLpos.ne', hj_pos.ne']
          have hcard_le : (((K0.filter (fun k => torusLinfNorm k ≤ N)).filter (fun k => torusLinfNorm k = j)).card : ℝ) ≤ 54 * (j : ℝ) ^ 2 := by
            have hsub : (K0.filter (fun k => torusLinfNorm k ≤ N)).filter (fun k => torusLinfNorm k = j) ⊆
                Finset.univ.filter (fun k : Torus3D L => torusLinfNorm k = j) :=
              fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
            exact_mod_cast (Finset.card_le_card hsub).trans (torus_shell_card_le hj1)
          calc ∑ k ∈ (K0.filter (fun k => torusLinfNorm k ≤ N)).filter (fun k => torusLinfNorm k = j), ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k
              ≤ (((K0.filter (fun k => torusLinfNorm k ≤ N)).filter (fun k => torusLinfNorm k = j)).card : ℝ) *
                  ((1 / (16 * (j : ℝ) ^ 2)) / (L : ℝ) * (vecL1Norm g) ^ 2) := by
                simpa [nsmul_eq_mul] using Finset.sum_le_sum hterm
            _ ≤ (54 * (j : ℝ) ^ 2) * ((1 / (16 * (j : ℝ) ^ 2)) / (L : ℝ) * (vecL1Norm g) ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = (54 / 16 : ℝ) / (L : ℝ) * (vecL1Norm g) ^ 2 := by field_simp [hj_pos.ne', hLpos.ne']
      _ = (N : ℝ) * ((54 / 16 : ℝ) / (L : ℝ) * (vecL1Norm g) ^ 2) := by simp [Nat.card_Icc, nsmul_eq_mul]
      _ ≤ B * ((54 / 16 : ℝ) / (L : ℝ) * (vecL1Norm g) ^ 2) := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
      _ = (54 / 16 : ℝ) * b * (vecL1Norm g) ^ 2 := by dsimp only [B]; field_simp [hLpos.ne']
  have hhigh : ∑ k ∈ K0.filter (fun k => ¬ torusLinfNorm k ≤ N), ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k ≤ (1 / 16 : ℝ) * b ^ (-2 : ℤ) * (Traces.vecNorm g) ^ 2 := by
    have hsym_hi : ∀ k ∈ K0.filter (fun k => ¬ torusLinfNorm k ≤ N), 16 * b ^ 2 ≤ torusLapSymbol L k := fun k hk => by
      have hgt : B < (torusLinfNorm k : ℝ) := (Nat.floor_lt (by linarith)).mp (not_le.mp (Finset.mem_filter.mp hk).2)
      have hsq : B ^ 2 ≤ (torusLinfNorm k : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hgt.le 2
      have h1 : 16 * b ^ 2 = 16 * B ^ 2 / (L : ℝ) ^ 2 := by dsimp only [B]; field_simp [hLpos.ne']
      rw [h1]; exact (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)).trans (torusLapSymbol_ge k)
    calc ∑ k ∈ K0.filter (fun k => ¬ torusLinfNorm k ≤ N), ‖torusDFT L g k‖ ^ 2 / torusLapSymbol L k
        ≤ ∑ k ∈ K0.filter (fun k => ¬ torusLinfNorm k ≤ N), ‖torusDFT L g k‖ ^ 2 / (16 * b ^ 2) :=
          Finset.sum_le_sum fun k hk => div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hsym_hi k hk)
      _ ≤ ∑ k : Torus3D L, ‖torusDFT L g k‖ ^ 2 / (16 * b ^ 2) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = Traces.vecNormSq (torusDFT L g) / (16 * b ^ 2) := by rw [← Finset.sum_div]; rfl
      _ = (1 / 16 : ℝ) * b ^ (-2 : ℤ) * (Traces.vecNorm g) ^ 2 := by
          rw [torusDFT_parseval, ← Traces.vecNorm_sq, zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by norm_cast]; field_simp [hb_pos.ne']
  have hb_eq1 : b * (vecL1Norm g) ^ 2 = (Traces.vecNorm g) ^ (2 / 3 : ℝ) * (vecL1Norm g) ^ (4 / 3 : ℝ) := by
    dsimp only [b]
    rw [Real.div_rpow hg2_pos.le hg1_pos.le, div_mul_eq_mul_div, show (vecL1Norm g) ^ 2 = (vecL1Norm g) ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
      mul_div_assoc, ← Real.rpow_sub hg1_pos]; congr 2; norm_num
  have hb_eq2 : b ^ (-2 : ℤ) * (Traces.vecNorm g) ^ 2 = (Traces.vecNorm g) ^ (2 / 3 : ℝ) * (vecL1Norm g) ^ (4 / 3 : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (div_nonneg hg2_pos.le hg1_pos.le), show (2 / 3 : ℝ) * ((-2 : ℤ) : ℝ) = -(4 / 3 : ℝ) by norm_num,
      Real.div_rpow hg2_pos.le hg1_pos.le, Real.rpow_neg hg2_pos.le, Real.rpow_neg hg1_pos.le,
      inv_div_inv, show (Traces.vecNorm g) ^ 2 = (Traces.vecNorm g) ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
      div_mul_eq_mul_div, mul_comm ((vecL1Norm g) ^ _), mul_div_right_comm, ← Real.rpow_sub hg2_pos]
    congr 2; norm_num
  have hcomb : (54 / 16 : ℝ) * (b * (vecL1Norm g) ^ 2) + (1 / 16 : ℝ) * (b ^ (-2 : ℤ) * (Traces.vecNorm g) ^ 2) ≤
      4 * ((Traces.vecNorm g) ^ (2 / 3 : ℝ) * (vecL1Norm g) ^ (4 / 3 : ℝ)) := by
    rw [hb_eq1, hb_eq2]; nlinarith [Real.rpow_nonneg hg2_pos.le (2 / 3 : ℝ), Real.rpow_nonneg hg1_pos.le (4 / 3 : ℝ)]
  linarith
/-- **Mean-Zero Pairing & Sup-Norm Sobolev Bounds on `Torus3D L`**: for mean-zero `v` (`∑_x v x = 0`), `|⟨g, v⟩| ≤
2 ‖∇v‖₂ ‖g‖₂^{1/3} ‖g‖₁^{2/3}` and `‖v x‖ ≤ 2 ‖∇v‖₂`. -/
theorem torus_meanZero_pairing_and_sup_le {L : ℕ} [NeZero L] (v : Torus3D L → ℂ) (hv_zero : ∑ x : Torus3D L, v x = 0) : (∀ g : Torus3D L → ℂ, ‖Traces.cInner g v‖ ≤
    2 * Real.sqrt (torusGradNormSq L v) * (Traces.vecNorm g) ^ (1 / 3 : ℝ) * (vecL1Norm g) ^ (2 / 3 : ℝ)) ∧
    (∀ x : Torus3D L, ‖v x‖ ≤ 2 * Real.sqrt (torusGradNormSq L v)) := by
  have hv0 : torusDFT L v 0 = 0 := by
    unfold torusDFT; have hch : ∀ x : Torus3D L, torusChar L 0 x = 1 := fun x => by unfold torusChar; exact Finset.prod_eq_one fun d _ => by simp [torusZeta_zero]
    simp [hch, hv_zero]
  have hpair : ∀ g : Torus3D L → ℂ, ‖Traces.cInner g v‖ ≤ 2 * Real.sqrt (torusGradNormSq L v) * (Traces.vecNorm g) ^ (1 / 3 : ℝ) * (vecL1Norm g) ^ (2 / 3 : ℝ) := by
    intro g; rw [← torusDFT_inner_eq g v]; let K0 := Finset.univ.filter (fun k : Torus3D L => k ≠ 0)
    have hsum_k : Traces.cInner (torusDFT L g) (torusDFT L v) = ∑ k ∈ K0, star (torusDFT L g k) * torusDFT L v k := by
      unfold Traces.cInner; rw [← Finset.sum_subset (Finset.subset_univ K0)]
      intro k _ hk; have hk0 : k = 0 := by by_contra h; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      subst hk0; simp [hv0]
    have hsym_pos : ∀ k ∈ K0, 0 < torusLapSymbol L k := fun k hk => by
      have h1 : 1 ≤ torusLinfNorm k := torusLinfNorm_pos_of_ne_zero (Finset.mem_filter.mp hk).2; have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
      exact lt_of_lt_of_le (by positivity) (torusLapSymbol_ge k)
    have hcs_sq : ‖Traces.cInner (torusDFT L g) (torusDFT L v)‖ ^ 2 ≤ torusInvLap L g * torusGradNormSq L v := by
      rw [hsum_k]
      have htri : ‖∑ k ∈ K0, star (torusDFT L g k) * torusDFT L v k‖ ≤ ∑ k ∈ K0, (‖torusDFT L g k‖ / Real.sqrt (torusLapSymbol L k)) *
            (Real.sqrt (torusLapSymbol L k) * ‖torusDFT L v k‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => by
          have hs := Real.sqrt_pos.mpr (hsym_pos k hk)
          rw [norm_mul, norm_star]; field_simp [hs.ne']; exact le_rfl)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq K0
        (fun k => ‖torusDFT L g k‖ / Real.sqrt (torusLapSymbol L k))
        (fun k => Real.sqrt (torusLapSymbol L k) * ‖torusDFT L v k‖)
      have hlhs : ∑ k ∈ K0, (‖torusDFT L g k‖ / Real.sqrt (torusLapSymbol L k)) ^ 2 = torusInvLap L g :=
        Finset.sum_congr rfl fun k hk => by rw [div_pow, Real.sq_sqrt (hsym_pos k hk).le]
      have hrhs : ∑ k ∈ K0, (Real.sqrt (torusLapSymbol L k) * ‖torusDFT L v k‖) ^ 2 ≤ torusGradNormSq L v := by
        rw [torusGradNormSq_eq_fourier]
        calc ∑ k ∈ K0, (Real.sqrt (torusLapSymbol L k) * ‖torusDFT L v k‖) ^ 2
            = ∑ k ∈ K0, torusLapSymbol L k * ‖torusDFT L v k‖ ^ 2 := Finset.sum_congr rfl fun k hk => by rw [mul_pow, Real.sq_sqrt (hsym_pos k hk).le]
          _ ≤ ∑ k : Torus3D L, torusLapSymbol L k * ‖torusDFT L v k‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K0) fun _ _ _ =>
                mul_nonneg (by unfold torusLapSymbol; positivity) (sq_nonneg _)
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2; rw [hlhs] at hcs
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left hrhs (Finset.sum_nonneg fun k hk => div_nonneg (sq_nonneg _) (hsym_pos k hk).le)))
    have hgrad_nn : 0 ≤ torusGradNormSq L v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsob := torus_invLaplacian_le_sobolev g
    have hsq_le : ‖Traces.cInner (torusDFT L g) (torusDFT L v)‖ ^ 2 ≤
        (2 * Real.sqrt (torusGradNormSq L v) * (Traces.vecNorm g) ^ (1 / 3 : ℝ) * (vecL1Norm g) ^ (2 / 3 : ℝ)) ^ 2 := by
      have hg2_nn := Traces.vecNorm_nonneg g; have hg1_nn : 0 ≤ vecL1Norm g := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hrw : (2 * Real.sqrt (torusGradNormSq L v) * (Traces.vecNorm g) ^ (1 / 3 : ℝ) * (vecL1Norm g) ^ (2 / 3 : ℝ)) ^ 2 =
          (4 * (Traces.vecNorm g) ^ (2 / 3 : ℝ) * (vecL1Norm g) ^ (4 / 3 : ℝ)) * torusGradNormSq L v := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hgrad_nn, ← Real.rpow_natCast ((Traces.vecNorm g) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hg2_nn,
          ← Real.rpow_natCast ((vecL1Norm g) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hg1_nn]
        norm_num; ring
      rw [hrw]; exact hcs_sq.trans (mul_le_mul_of_nonneg_right hsob hgrad_nn)
    have hg1_nn : 0 ≤ vecL1Norm g := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hg2_nn := Traces.vecNorm_nonneg g; rw [← Real.sqrt_sq (norm_nonneg _)]; exact (Real.sqrt_le_sqrt hsq_le).trans (by rw [Real.sqrt_sq (by positivity)])
  refine ⟨hpair, fun x => ?_⟩; let δx : Torus3D L → ℂ := Pi.single x 1; have h1 : Traces.cInner δx v = v x := by simp [Traces.cInner, δx, Pi.single_apply]
  have h2 : Traces.vecNorm δx = 1 := by rw [Traces.vecNorm]; simp [Traces.vecNormSq, δx, Pi.single_apply, apply_ite norm]
  have h3 : vecL1Norm δx = 1 := by simp [vecL1Norm, δx, Pi.single_apply, apply_ite norm]
  simpa [h1, h2, h3] using hpair δx
/-- **Telescoping Displacement Bound on `Torus3D L`**: for any displacement `h` built from `m` unit coordinate
steps, `∑_x ‖v(x + h) - v(x)‖² ≤ m² ‖∇v‖₂²`. -/
theorem torus_displacement_diff_sq_sum_le {L : ℕ} [NeZero L] (v : Torus3D L → ℂ) (steps : List (Fin 3 × Bool)) :
    let disp : Torus3D L := steps.foldl (fun acc s => if s.2 then acc + torusBasis L s.1 else acc - torusBasis L s.1) 0
    ∑ x : Torus3D L, ‖v (x + disp) - v x‖ ^ 2 ≤ (steps.length : ℝ) ^ 2 * torusGradNormSq L v := by
  intro disp
  have hstep1 : ∀ (d : Fin 3) (sgn : Bool), ∑ x : Torus3D L, ‖v (x + if sgn then torusBasis L d else -torusBasis L d) - v x‖ ^ 2 ≤ torusGradNormSq L v := by
    intro d sgn
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      calc ∑ x : Torus3D L, ‖v (x + -torusBasis L d) - v x‖ ^ 2
          = ∑ y : Torus3D L, ‖v (y + torusBasis L d) - v y‖ ^ 2 := by
            refine Fintype.sum_equiv (Equiv.addRight (-torusBasis L d)) _ _ fun x => ?_
            change ‖v (x + -torusBasis L d) - v x‖ ^ 2 = ‖v ((x + -torusBasis L d) + torusBasis L d) - v (x + -torusBasis L d)‖ ^ 2
            rw [add_assoc, neg_add_cancel, add_zero, norm_sub_rev]
        _ ≤ torusGradNormSq L v := Finset.sum_le_sum fun y _ => Finset.single_le_sum (f := fun j : Fin 3 => ‖v (y + torusBasis L j) - v y‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ d)
    · simp only [↓reduceIte]
      exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun j : Fin 3 => ‖v (x + torusBasis L j) - v x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ d)
  have hnorm_ind : ∀ (l : List (Fin 3 × Bool)), Traces.vecNorm (fun x : Torus3D L =>
        v (x + l.foldl (fun acc s => if s.2 then acc + torusBasis L s.1 else acc - torusBasis L s.1) 0) - v x) ≤
      (l.length : ℝ) * Real.sqrt (torusGradNormSq L v) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp [Traces.vecNorm, Traces.vecNormSq]
    | append_singleton l s ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      let p := l.foldl (fun acc s => if s.2 then acc + torusBasis L s.1 else acc - torusBasis L s.1) 0
      let stepVec : Torus3D L := if s.2 then torusBasis L s.1 else -torusBasis L s.1
      have hsum : (fun x : Torus3D L => v (x + (if s.2 then p + torusBasis L s.1 else p - torusBasis L s.1)) - v x) =
          (fun x => v ((x + p) + stepVec) - v (x + p)) + (fun x => v (x + p) - v x) := by
        funext x; simp only [Pi.add_apply, stepVec]; cases s.2 <;> simp [sub_eq_add_neg, add_assoc]
      rw [hsum]; have htri := Traces.vecNorm_add_le (fun x => v ((x + p) + stepVec) - v (x + p)) (fun x => v (x + p) - v x)
      have h1 : Traces.vecNorm (fun x : Torus3D L => v ((x + p) + stepVec) - v (x + p)) ≤ Real.sqrt (torusGradNormSq L v) := by
        rw [Traces.vecNorm]; refine Real.sqrt_le_sqrt ?_
        have hshift : Traces.vecNormSq (fun x : Torus3D L => v ((x + p) + stepVec) - v (x + p)) = ∑ y : Torus3D L, ‖v (y + stepVec) - v y‖ ^ 2 :=
          Fintype.sum_equiv (Equiv.addRight p) _ _ fun _ => rfl
        rw [hshift]; exact hstep1 s.1 s.2
      linarith
  have hgrad_nn : 0 ≤ torusGradNormSq L v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq := pow_le_pow_left₀ (Traces.vecNorm_nonneg _) (hnorm_ind steps) 2; rw [Traces.vecNorm_sq, mul_pow, Real.sq_sqrt hgrad_nn] at hsq; exact hsq
/-- **Neutral Dual Potential Norm Bound (final line)**: for any neutral port charge `g` (`∑_p g p = 0`), `f = α + v
∘ pi` with `‖α‖₂² + (t₀ t)⁻¹ ‖∇v‖₂² ≤ E` and `t₀ ≤ 1`, pushing `g` to `Torus3D L` with at most `2` ports per site gives `|⟨g, f⟩|² ≤ 2
(‖g‖₂² + 8 t ‖g‖₂^{2/3} ‖g‖₁^{4/3}) E`. -/
theorem neutral_dual_potential_bound {Port : Type*} [Fintype Port] {L : ℕ} [NeZero L]
    (pi : Port → Torus3D L) (hdup : ∀ x : Torus3D L, (Finset.univ.filter (fun p : Port => pi p = x)).card ≤ 2) (g α : Port → ℂ) (v : Torus3D L → ℂ) {t₀ t E : ℝ}
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ ≤ 1) (ht : 0 < t) (hneut : ∑ p : Port, g p = 0) (hE : Traces.vecNormSq α + (t₀ * t)⁻¹ * torusGradNormSq L v ≤ E) :
    let f : Port → ℂ := fun p => α p + v (pi p)
    ‖Traces.cInner g f‖ ^ 2 ≤ 2 * (Traces.vecNormSq g + 8 * t * (Traces.vecNorm g) ^ (2 / 3 : ℝ) * (vecL1Norm g) ^ (4 / 3 : ℝ)) * E := by
  intro f; let c : ℂ := ((Fintype.card (Torus3D L) : ℝ) : ℂ)⁻¹ * ∑ x : Torus3D L, v x; let v₀ : Torus3D L → ℂ := fun x => v x - c
  have hv₀_zero : ∑ x : Torus3D L, v₀ x = 0 := by
    simp only [v₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    have hcard_ne : ((Fintype.card (Torus3D L) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by simp [Torus3D, ZMod.card, NeZero.ne L]))
    have : (Fintype.card (Torus3D L) : ℂ) * (((Fintype.card (Torus3D L) : ℝ) : ℂ)⁻¹ * ∑ x : Torus3D L, v x) = ∑ x : Torus3D L, v x := by push_cast; field_simp [hcard_ne]
    linear_combination -this
  have hv₀_grad : torusGradNormSq L v₀ = torusGradNormSq L v := by
    unfold torusGradNormSq; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [v₀]
  let g_push : Torus3D L → ℂ := fun x => ∑ p ∈ Finset.univ.filter (fun p : Port => pi p = x), g p
  have hinner_split : Traces.cInner g f = Traces.cInner g α + Traces.cInner g_push v₀ := by
    have hc_orth : ∑ p : Port, star (g p) * c = 0 := by rw [← Finset.sum_mul, ← star_sum, hneut, star_zero, zero_mul]
    have hpush : Traces.cInner g_push v₀ = ∑ p : Port, star (g p) * v₀ (pi p) := by
      unfold Traces.cInner g_push; rw [← Finset.sum_fiberwise_of_maps_to (g := pi) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hpush]; unfold Traces.cInner; simp_rw [f, mul_add, Finset.sum_add_distrib, v₀, mul_sub, Finset.sum_sub_distrib, hc_orth, sub_zero]
  have hg_l1 : vecL1Norm g_push ≤ vecL1Norm g := by
    unfold vecL1Norm g_push; rw [← Finset.sum_fiberwise_of_maps_to (g := pi) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_le_sum fun x _ => norm_sum_le _ _
  have hg_l2_sq : Traces.vecNormSq g_push ≤ 2 * Traces.vecNormSq g := by
    unfold Traces.vecNormSq g_push; rw [← Finset.sum_fiberwise_of_maps_to (g := pi) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun p : Port => pi p = x)) (fun _ => (1 : ℝ)) (fun p => ‖g p‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.univ.filter (fun p : Port => pi p = x)) g) 2
    have hcard : ((Finset.univ.filter (fun p : Port => pi p = x)).card : ℝ) ≤ 2 := by exact_mod_cast hdup x
    exact htri.trans (hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hg_l2 : Traces.vecNorm g_push ≤ Real.sqrt 2 * Traces.vecNorm g := by
    rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hg_l2_sq
  have h1 : ‖Traces.cInner g α‖ ^ 2 ≤ Traces.vecNormSq g * Traces.vecNormSq α := by
    have := pow_le_pow_left₀ (norm_nonneg _) (Traces.norm_cInner_le g α) 2; rwa [mul_pow, Traces.vecNorm_sq, Traces.vecNorm_sq] at this
  have h2 : ‖Traces.cInner g_push v₀‖ ^ 2 ≤ (8 * t * (Traces.vecNorm g) ^ (2 / 3 : ℝ) * (vecL1Norm g) ^ (4 / 3 : ℝ)) * ((t₀ * t)⁻¹ * torusGradNormSq L v) := by
    have hp := (torus_meanZero_pairing_and_sup_le v₀ hv₀_zero).1 g_push; rw [hv₀_grad] at hp
    have hgrad_nn : 0 ≤ torusGradNormSq L v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2; have hg1p_nn : 0 ≤ vecL1Norm g_push := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hg2p_nn := Traces.vecNorm_nonneg g_push; have hg2_nn := Traces.vecNorm_nonneg g
    have hrew : (2 * Real.sqrt (torusGradNormSq L v) * (Traces.vecNorm g_push) ^ (1 / 3 : ℝ) * (vecL1Norm g_push) ^ (2 / 3 : ℝ)) ^ 2 =
        4 * torusGradNormSq L v * (Traces.vecNorm g_push) ^ (2 / 3 : ℝ) * (vecL1Norm g_push) ^ (4 / 3 : ℝ) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hgrad_nn, ← Real.rpow_natCast ((Traces.vecNorm g_push) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hg2p_nn,
        ← Real.rpow_natCast ((vecL1Norm g_push) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hg1p_nn]
      norm_num
    rw [hrew] at hsq
    have hr1 : (Traces.vecNorm g_push) ^ (2 / 3 : ℝ) ≤ 2 * (Traces.vecNorm g) ^ (2 / 3 : ℝ) := by
      calc (Traces.vecNorm g_push) ^ (2 / 3 : ℝ)
          ≤ (Real.sqrt 2 * Traces.vecNorm g) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hg2p_nn hg_l2 (by norm_num)
        _ = (Real.sqrt 2) ^ (2 / 3 : ℝ) * (Traces.vecNorm g) ^ (2 / 3 : ℝ) := Real.mul_rpow (Real.sqrt_nonneg _) hg2_nn
        _ ≤ 2 * (Traces.vecNorm g) ^ (2 / 3 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hg2_nn _); have hle2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            have hge1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            calc (Real.sqrt 2) ^ (2 / 3 : ℝ) ≤ (Real.sqrt 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
              _ = Real.sqrt 2 := Real.rpow_one _
              _ ≤ 2 := hle2
    have hr2 : (vecL1Norm g_push) ^ (4 / 3 : ℝ) ≤ (vecL1Norm g) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow hg1p_nn hg_l1 (by norm_num)
    have ht_eq : torusGradNormSq L v ≤ t * ((t₀ * t)⁻¹ * torusGradNormSq L v) := by
      have h1' : (1 : ℝ) ≤ t * (t₀ * t)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_comm t t₀⁻¹, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]; exact (one_le_inv₀ ht₀0).mpr ht₀1
      have := mul_le_mul_of_nonneg_right h1' hgrad_nn; linarith
    have hmul1 : 4 * torusGradNormSq L v * (Traces.vecNorm g_push) ^ (2 / 3 : ℝ) ≤ 4 * (t * ((t₀ * t)⁻¹ * torusGradNormSq L v)) * (2 * (Traces.vecNorm g) ^ (2 / 3 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht_eq (by norm_num)) hr1 (Real.rpow_nonneg hg2p_nn _) (by positivity)
    calc ‖Traces.cInner g_push v₀‖ ^ 2
        ≤ 4 * torusGradNormSq L v * (Traces.vecNorm g_push) ^ (2 / 3 : ℝ) * (vecL1Norm g_push) ^ (4 / 3 : ℝ) := hsq
      _ ≤ 4 * (t * ((t₀ * t)⁻¹ * torusGradNormSq L v)) * (2 * (Traces.vecNorm g) ^ (2 / 3 : ℝ)) * (vecL1Norm g) ^ (4 / 3 : ℝ) :=
          mul_le_mul hmul1 hr2 (Real.rpow_nonneg hg1p_nn _) (by positivity)
      _ = (8 * t * (Traces.vecNorm g) ^ (2 / 3 : ℝ) * (vecL1Norm g) ^ (4 / 3 : ℝ)) * ((t₀ * t)⁻¹ * torusGradNormSq L v) := by ring
  have htri2 : ‖Traces.cInner g f‖ ^ 2 ≤ 2 * (‖Traces.cInner g α‖ ^ 2 + ‖Traces.cInner g_push v₀‖ ^ 2) := by
    rw [hinner_split]; have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Traces.cInner g α) (Traces.cInner g_push v₀)) 2
    nlinarith [sq_nonneg (‖Traces.cInner g α‖ - ‖Traces.cInner g_push v₀‖)]
  have hE1 : Traces.vecNormSq α ≤ E := by
    have : 0 ≤ (t₀ * t)⁻¹ * torusGradNormSq L v := mul_nonneg (inv_nonneg.mpr (mul_pos ht₀0 ht).le) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hE2 : (t₀ * t)⁻¹ * torusGradNormSq L v ≤ E := by linarith [Traces.vecNormSq_nonneg α]
  have ha := h1.trans (mul_le_mul_of_nonneg_left hE1 (Traces.vecNormSq_nonneg g))
  have hb := h2.trans (mul_le_mul_of_nonneg_left hE2 (by
    have := Traces.vecNorm_nonneg g; have : 0 ≤ vecL1Norm g := Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity))
  linarith

end TorusSobolev

/-! ## Section 6: Survivor Records `J` and `L`, Idealized Means & Main Squared Sums -/

section RecordsAndMainSums
/-- **Exact Single-Slot Complex Record `J` Formula**: for `T'_{ij} = T_{ij} - c T_{ix} T_{xj}` on survivors `i, j
≠ x` with `K = T^{\circ 2}`, `(Schur_x(I - K) - (I - K'))_{ij} = -2 c T_{ij} T_{ix} T_{xj} + (c² - (1 - K_{xx})⁻¹) K_{ix} K_{xj}`. -/
theorem single_slot_J_entry_eq {Port : Type*} [DecidableEq Port] (T : Matrix Port Port ℂ) (x : Port) (c : ℂ) (i j : Port) : let K := entryK T
    let T' : Matrix Port Port ℂ := fun a b => T a b - c * T a x * T x b
    let K' := entryK T'; let schur_IK : ℂ := ((1 : Matrix Port Port ℂ) i j - K i j) - (-K i x) * (1 - K x x)⁻¹ * (-K x j)
    let new_IK : ℂ := (1 : Matrix Port Port ℂ) i j - K' i j
    schur_IK - new_IK = -2 * c * T i j * T i x * T x j + (c ^ 2 - (1 - K x x)⁻¹) * K i x * K x j := by
  intro K T' K' schur_IK new_IK; simp only [schur_IK, new_IK, K', T', K, entryK]; ring
/-- **Exact Multi-Port Simultaneous Deletion Schur Laplacian Identity**: for ANY symmetric edge weights `w` on
`V ⊕ R` whose deleted Laplacian block `D_{VV}` has inverse `M`, 1. `Schur_V(D)` has zero row sums, 2. `Schur_V(D) = graphLaplacian (fun
i j => w (inr i) (inr j) + ∑ z z', w (inr i) (inl z) * M z z' * w (inl z') (inr j))`. -/
theorem multi_port_schur_laplacian_eq {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] (w : V ⊕ R → V ⊕ R → ℝ) (M : Matrix V V ℝ)
    (hM : Matrix.of (fun z z' : V => graphLaplacian w (Sum.inl z) (Sum.inl z')) * M = 1) : let D := graphLaplacian w
    let D_RV : Matrix R V ℝ := Matrix.of fun i z => D (Sum.inr i) (Sum.inl z)
    let D_VR : Matrix V R ℝ := Matrix.of fun z j => D (Sum.inl z) (Sum.inr j)
    let D_RR : Matrix R R ℝ := Matrix.of fun i j => D (Sum.inr i) (Sum.inr j)
    let S : Matrix R R ℝ := D_RR - D_RV * M * D_VR
    let w_new : R → R → ℝ := fun i j => w (Sum.inr i) (Sum.inr j) + ∑ z : V, ∑ z' : V, w (Sum.inr i) (Sum.inl z) * M z z' * w (Sum.inl z') (Sum.inr j)
    (∀ i : R, ∑ j : R, S i j = 0) ∧ S = graphLaplacian w_new := by
  intro D D_RV D_VR D_RR S w_new; let D_VV : Matrix V V ℝ := Matrix.of fun z z' => D (Sum.inl z) (Sum.inl z')
  have hM_left : M * D_VV = 1 := by
    have hinv : D_VV⁻¹ = M := Matrix.inv_eq_right_inv hM; rw [← hinv]; exact Matrix.nonsing_inv_mul D_VV (Matrix.isUnit_det_of_right_inverse hM)
  have hrow_V : ∀ z : V, ∑ z' : V, D_VV z z' + ∑ j : R, D_VR z j = 0 := fun z => by have h := graphLaplacian_row_sum_zero w (Sum.inl z); rwa [Fintype.sum_sum_type] at h
  have hrow_R : ∀ i : R, ∑ z : V, D_RV i z + ∑ j : R, D_RR i j = 0 := fun i => by have h := graphLaplacian_row_sum_zero w (Sum.inr i); rwa [Fintype.sum_sum_type] at h
  have hM_VR : ∀ z : V, ∑ j : R, (M * D_VR) z j = -1 := fun z => by
    have h1 : ∑ z' : V, (M * D_VV) z z' = 1 := by rw [hM_left]; simp [Matrix.one_apply]
    have h2 : ∑ z' : V, (M * D_VV) z z' + ∑ j : R, (M * D_VR) z j = 0 := by
      calc ∑ z' : V, (M * D_VV) z z' + ∑ j : R, (M * D_VR) z j
          = ∑ u : V, M z u * ∑ z' : V, D_VV u z' + ∑ u : V, M z u * ∑ j : R, D_VR u j := by
            congr 1
            · simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
            · simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ u : V, M z u * (∑ z' : V, D_VV u z' + ∑ j : R, D_VR u j) := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => (mul_add _ _ _).symm
        _ = 0 := Finset.sum_eq_zero fun u _ => by rw [hrow_V u, mul_zero]
    linarith
  have hS_zero : ∀ i : R, ∑ j : R, S i j = 0 := fun i => by
    simp only [S, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.mul_assoc]
    have hmul : ∑ j : R, (D_RV * (M * D_VR)) i j = -(∑ z : V, D_RV i z) := by
      calc ∑ j : R, (D_RV * (M * D_VR)) i j
          = ∑ z : V, D_RV i z * ∑ j : R, (M * D_VR) z j := by
            simp_rw [Matrix.mul_apply (M := D_RV) (N := M * D_VR)]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ = -(∑ z : V, D_RV i z) := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun z _ => by rw [hM_VR z]; ring
    rw [hmul]; linarith [hrow_R i]
  have hoff : ∀ i j : R, i ≠ j → S i j = -w_new i j := fun i j hij => by
    have hDRR : D_RR i j = -w (Sum.inr i) (Sum.inr j) := by simp [D_RR, D, graphLaplacian, hij]
    have hmul : (D_RV * M * D_VR) i j = ∑ z : V, ∑ z' : V, w (Sum.inr i) (Sum.inl z) * M z z' * w (Sum.inl z') (Sum.inr j) := by
      rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, D_RV, D_VR, Matrix.of_apply, D, graphLaplacian, reduceCtorEq, ↓reduceIte]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    change D_RR i j - (D_RV * M * D_VR) i j = -(w (Sum.inr i) (Sum.inr j) + _); rw [hDRR, hmul]; ring
  refine ⟨hS_zero, ?_⟩; ext i j
  by_cases hij : i = j
  · subst hij; have h1 := hS_zero i; have h2 := graphLaplacian_row_sum_zero w_new i; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h1 h2
    have hrest : ∑ u ∈ Finset.univ.erase i, S i u = ∑ u ∈ Finset.univ.erase i, graphLaplacian w_new i u := Finset.sum_congr rfl fun u hu => by
        have hiu : i ≠ u := Ne.symm (Finset.mem_erase.mp hu).1; rw [hoff i u hiu]; simp [graphLaplacian, hiu]
    linarith
  · rw [hoff i j hij]; simp [graphLaplacian, hij]
/-- **Exact Single-Slot Real Record `L` Edge Weight Formula**. -/
theorem single_slot_L_edge_eq (P_i P_j P_x D_xx : ℝ) (T_ij T_ix T_xj c : ℂ) : let F_ij := ‖T_ij‖ ^ 2
    let F_ix := ‖T_ix‖ ^ 2; let F_xj := ‖T_xj‖ ^ 2; let F'_ij := ‖T_ij - c * T_ix * T_xj‖ ^ 2
    P_i * P_j * F'_ij - P_i * P_j * (F_ij + (P_x ^ 2 / D_xx) * F_ix * F_xj) =
      P_i * P_j * (-2 * (c * star T_ij * T_ix * T_xj).re + (‖c‖ ^ 2 - P_x ^ 2 / D_xx) * F_ix * F_xj) := by
  intro F_ij F_ix F_xj F'_ij
  have hexp : F'_ij = F_ij - 2 * (c * star T_ij * T_ix * T_xj).re + ‖c‖ ^ 2 * F_ix * F_xj := by
    dsimp only [F'_ij, F_ij, F_ix, F_xj]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, norm_mul, mul_pow, mul_pow]
    have hre : (T_ij * starRingEnd ℂ (c * T_ix * T_xj)).re = (c * star T_ij * T_ix * T_xj).re := by
      rw [← Complex.conj_re (T_ij * starRingEnd ℂ (c * T_ix * T_xj))]; simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.star_def]; congr 1; ring
    linarith
  rw [hexp]; ring

/-! ### 6B. Schur Test, Commutator Identity & Idealized Signed Means -/
/-- **Schur Test Operator Norm Bound**: `RowSumLe M R → ColSumLe M C → OpNormLe M (√(R * C))`. -/
theorem schur_test_opNormLe {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) {R C : ℝ} (hR0 : 0 ≤ R) (hC0 : 0 ≤ C) (hR : RowSumLe M R) (hC : ColSumLe M C) :
    Traces.OpNormLe M (Real.sqrt (R * C)) := by
  rw [Traces.opNormLe_iff_sq _ (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hR0 hC0)]; intro v; unfold Traces.vecNormSq
  have hrow : ∀ i : ι, ‖(M *ᵥ v) i‖ ^ 2 ≤ R * ∑ j : ι, ‖M i j‖ * ‖v j‖ ^ 2 := fun i => by
    have htri : ‖(M *ᵥ v) i‖ ≤ ∑ j : ι, Real.sqrt ‖M i j‖ * (Real.sqrt ‖M i j‖ * ‖v j‖) := by
      simp only [Matrix.mulVec, dotProduct]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : ι => Real.sqrt ‖M i j‖) (fun j : ι => Real.sqrt ‖M i j‖ * ‖v j‖)
    have h1 : ∑ j : ι, Real.sqrt ‖M i j‖ ^ 2 = ∑ j : ι, ‖M i j‖ := Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (norm_nonneg _)
    have h2 : ∑ j : ι, (Real.sqrt ‖M i j‖ * ‖v j‖) ^ 2 = ∑ j : ι, ‖M i j‖ * ‖v j‖ ^ 2 := Finset.sum_congr rfl fun _ _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [h1, h2] at hcs; exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hcs.trans (mul_le_mul_of_nonneg_right (hR i) (Finset.sum_nonneg fun _ _ => by positivity)))
  calc ∑ i : ι, ‖(M *ᵥ v) i‖ ^ 2
      ≤ ∑ i : ι, R * ∑ j : ι, ‖M i j‖ * ‖v j‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = R * ∑ j : ι, (∑ i : ι, ‖M i j‖) * ‖v j‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ ≤ R * ∑ j : ι, C * ‖v j‖ ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)) hR0
    _ = R * C * ∑ j : ι, ‖v j‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
/-- Entrywise (Hadamard) matrix product `A ∘ B`. -/
def hadamard {ι : Type*} (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ := fun i j => A i j * B i j
/-- Matrix commutator `[A, B] = A B - B A`. -/
def matComm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ := A * B - B * A
/-- Exact commutator Leibniz identity `[A, T M T] = [A, T] M T + T [A, M] T + T M [A, T]`. -/
theorem matComm_TMT_eq {ι : Type*} [Fintype ι] (A T M : Matrix ι ι ℂ) : matComm A (T * M * T) = matComm A T * M * T + T * matComm A M * T + T * M * matComm A T := by
  unfold matComm; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
lemma matComm_diag_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) (B : Matrix ι ι ℂ) (i j : ι) : matComm (Matrix.diagonal f) B i j = (f i - f j) * B i j := by
  unfold matComm; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
lemma matComm_diag_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (f m : ι → ℂ) : matComm (Matrix.diagonal f) (Matrix.diagonal m) = 0 := by
  ext i j; rw [matComm_diag_apply]; by_cases hij : i = j <;> simp [hij]
/-- **Idealized Linear `J` Signed Mean Operator Norm**: `OpNormLe (T ∘ (T M T)) (C_row * C_T * μ / √t)` when `M
= diag(m)` with `‖m x‖ ≤ μ` (or any `OpNormLe M μ`). -/
theorem idealized_J_linear_mean_opNormLe {Port : Type*} [Fintype Port] [DecidableEq Port] (T M : Matrix Port Port ℂ) {C_row C_T μ : ℝ}
    (hCrow : 0 ≤ C_row) (hCT : 0 ≤ C_T) (hμ : 0 ≤ μ) (hT_op : Traces.OpNormLe T C_T) (hM_op : Traces.OpNormLe M μ) (hrow : ∀ i : Port, ∑ j : Port, ‖T i j‖ ^ 2 ≤ C_row)
    (hcol : ∀ j : Port, ∑ i : Port, ‖T i j‖ ^ 2 ≤ C_row) : Traces.OpNormLe (hadamard T (T * M * T)) (C_row * C_T * μ) := by
  have hTMT_op : Traces.OpNormLe (T * M * T) (C_T * μ * C_T) := Traces.opNormLe_mul (Traces.opNormLe_mul hT_op hM_op) hT_op
  have hrow_sum : RowSumLe (hadamard T (T * M * T)) (C_row * C_T * μ) := fun i => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖T i j‖) (fun j => ‖(T * M * T) i j‖)
    have hv_norm : Traces.vecNormSq ((T * M * T)ᴴ *ᵥ Pi.single i 1) = ∑ j : Port, ‖(T * M * T) i j‖ ^ 2 := by
      unfold Traces.vecNormSq; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.conjTranspose_apply, norm_star]
    have hMT_op : Traces.OpNormLe (M * T) (μ * C_T) := Traces.opNormLe_mul hM_op hT_op
    have hTi_norm : Traces.vecNormSq (Tᴴ *ᵥ Pi.single i 1) ≤ C_row := by unfold Traces.vecNormSq; simpa [Matrix.conjTranspose_apply] using hrow i
    have hrow_TMT : ∑ j : Port, ‖(T * M * T) i j‖ ^ 2 ≤ (μ * C_T) ^ 2 * C_row := by
      rw [← hv_norm, Matrix.mul_assoc, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
      have hbd := (Traces.opNormLe_iff_sq (M * T)ᴴ (mul_nonneg hμ hCT)).mp (Traces.opNormLe_conjTranspose hMT_op) (Tᴴ *ᵥ Pi.single i 1)
      exact hbd.trans (mul_le_mul_of_nonneg_left hTi_norm (sq_nonneg _))
    have hsq : (∑ j : Port, ‖hadamard T (T * M * T) i j‖) ^ 2 ≤ (C_row * C_T * μ) ^ 2 := by
      calc (∑ j : Port, ‖hadamard T (T * M * T) i j‖) ^ 2
          = (∑ j : Port, ‖T i j‖ * ‖(T * M * T) i j‖) ^ 2 := by congr 1; exact Finset.sum_congr rfl fun _ _ => norm_mul _ _
        _ ≤ (∑ j : Port, ‖T i j‖ ^ 2) * (∑ j : Port, ‖(T * M * T) i j‖ ^ 2) := hcs
        _ ≤ C_row * ((μ * C_T) ^ 2 * C_row) := mul_le_mul (hrow i) hrow_TMT (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCrow
        _ = (C_row * C_T * μ) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hcol_sum : ColSumLe (hadamard T (T * M * T)) (C_row * C_T * μ) := fun j => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖T i j‖) (fun i => ‖(T * M * T) i j‖)
    have hTM_op : Traces.OpNormLe (T * M) (C_T * μ) := Traces.opNormLe_mul hT_op hM_op
    have hTj_norm : Traces.vecNormSq (T *ᵥ Pi.single j 1) ≤ C_row := by unfold Traces.vecNormSq; simpa using hcol j
    have hcol_TMT : ∑ i : Port, ‖(T * M * T) i j‖ ^ 2 ≤ (C_T * μ) ^ 2 * C_row := by
      have hv : Traces.vecNormSq ((T * M * T) *ᵥ Pi.single j 1) = ∑ i : Port, ‖(T * M * T) i j‖ ^ 2 := by unfold Traces.vecNormSq; simp
      rw [← hv, ← Matrix.mulVec_mulVec]
      exact ((Traces.opNormLe_iff_sq (T * M) (mul_nonneg hCT hμ)).mp hTM_op (T *ᵥ Pi.single j 1)).trans (mul_le_mul_of_nonneg_left hTj_norm (sq_nonneg _))
    have hsq : (∑ i : Port, ‖hadamard T (T * M * T) i j‖) ^ 2 ≤ (C_row * C_T * μ) ^ 2 := by
      calc (∑ i : Port, ‖hadamard T (T * M * T) i j‖) ^ 2
          = (∑ i : Port, ‖T i j‖ * ‖(T * M * T) i j‖) ^ 2 := by congr 1; exact Finset.sum_congr rfl fun _ _ => norm_mul _ _
        _ ≤ (∑ i : Port, ‖T i j‖ ^ 2) * (∑ i : Port, ‖(T * M * T) i j‖ ^ 2) := hcs
        _ ≤ C_row * ((C_T * μ) ^ 2 * C_row) := mul_le_mul (hcol j) hcol_TMT (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCrow
        _ = (C_row * C_T * μ) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hst := schur_test_opNormLe (hadamard T (T * M * T)) (by positivity) (by positivity) hrow_sum hcol_sum; rwa [Real.sqrt_mul_self (by positivity)] at hst
/-- **Idealized Linear `L` Signed Mean Commutator Bound**: for diagonal `M = diag(m)` (`‖m x‖ ≤ μ`),
`OpNormLe T C_T`, and real potential `f`, `|∑_{ij} P_i P_j star(T_{ij}) (T M T)_{ij} (f_i - f_j)²| ≤ 2 P_max² C_T μ ‖[diag f, T]‖_HS²`. -/
theorem idealized_L_linear_mean_form_le {Port : Type*} [Fintype Port] [DecidableEq Port] (T : Matrix Port Port ℂ) (P : Port → ℝ) (m : Port → ℂ) (f : Port → ℝ)
    {P_max C_T μ : ℝ} (hPmax : 0 ≤ P_max) (hCT : 0 ≤ C_T) (hμ : 0 ≤ μ) (hP : ∀ i, |P i| ≤ P_max) (hT_op : Traces.OpNormLe T C_T) (hm : ∀ x, ‖m x‖ ≤ μ) :
    let A : Matrix Port Port ℂ := Matrix.diagonal (fun i => (f i : ℂ)); let M : Matrix Port Port ℂ := Matrix.diagonal m
    ‖∑ i : Port, ∑ j : Port, ((P i * P j : ℝ) : ℂ) * star (T i j) * (T * M * T) i j * ((f i - f j : ℝ) : ℂ) ^ 2‖ ≤
      2 * P_max ^ 2 * C_T * μ * Traces.hsNormSq (matComm A T) := by
  intro A M; have hM_op : Traces.OpNormLe M μ := Traces.opNormLe_diagonal m hμ hm
  have hcomm : matComm A (T * M * T) = matComm A T * (M * T) + (T * M) * matComm A T := by
    rw [matComm_TMT_eq, matComm_diag_diag_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
  have hhs_le : Traces.hsNorm (matComm A (T * M * T)) ≤ 2 * C_T * μ * Traces.hsNorm (matComm A T) := by
    have htri : Traces.hsNorm (matComm A T * (M * T) + (T * M) * matComm A T) ≤ Traces.hsNorm (matComm A T * (M * T)) + Traces.hsNorm ((T * M) * matComm A T) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Port × Port))
        (fun p => ‖(matComm A T * (M * T)) p.1 p.2‖) (fun p => ‖((T * M) * matComm A T) p.1 p.2‖)
      have h1 : Traces.hsNormSq (matComm A T * (M * T) + (T * M) * matComm A T) ≤ (Traces.hsNorm (matComm A T * (M * T)) + Traces.hsNorm ((T * M) * matComm A T)) ^ 2 := by
        rw [add_sq, Traces.hsNorm_sq, Traces.hsNorm_sq]
        have hsum_le : Traces.hsNormSq (matComm A T * (M * T) + (T * M) * matComm A T) ≤ Traces.hsNormSq (matComm A T * (M * T)) + Traces.hsNormSq ((T * M) * matComm A T) +
            2 * ∑ p : Port × Port, ‖(matComm A T * (M * T)) p.1 p.2‖ * ‖((T * M) * matComm A T) p.1 p.2‖ := by
          unfold Traces.hsNormSq; rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ => ?_
          have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((matComm A T * (M * T)) i j) (((T * M) * matComm A T) i j)) 2; simp only [Matrix.add_apply]; linarith
        have hcs' : ∑ p : Port × Port, ‖(matComm A T * (M * T)) p.1 p.2‖ * ‖((T * M) * matComm A T) p.1 p.2‖ ≤
            Traces.hsNorm (matComm A T * (M * T)) * Traces.hsNorm ((T * M) * matComm A T) := by
          rw [Traces.hsNorm, Traces.hsNorm, ← Real.sqrt_mul (Traces.hsNormSq_nonneg _)]; refine Real.le_sqrt_of_sq_le ?_
          simpa [Traces.hsNormSq, Fintype.sum_prod_type] using hcs
        linarith
      exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Traces.hsNorm_nonneg _) (Traces.hsNorm_nonneg _), h1⟩
    have hL : Traces.hsNorm (matComm A T * (M * T)) ≤ (μ * C_T) * Traces.hsNorm (matComm A T) := by
      have hsq := Traces.hsNormSq_mul_le_hsNormSq_mul_opNormSq (Traces.opNormLe_mul hM_op hT_op) (A := matComm A T)
      rw [Traces.hsNorm, Traces.hsNorm, ← Real.sqrt_sq (mul_nonneg hμ hCT), ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)
    have hR : Traces.hsNorm ((T * M) * matComm A T) ≤ (C_T * μ) * Traces.hsNorm (matComm A T) := Traces.hsNorm_mul_le_opNorm_mul_hsNorm (Traces.opNormLe_mul hT_op hM_op)
    rw [hcomm]; linarith
  have hent : ∀ i j : Port, ‖((P i * P j : ℝ) : ℂ) * star (T i j) * (T * M * T) i j * ((f i - f j : ℝ) : ℂ) ^ 2‖ ≤
        P_max ^ 2 * (‖matComm A T i j‖ * ‖matComm A (T * M * T) i j‖) := fun i j => by
    have h1 : ‖matComm A T i j‖ = |f i - f j| * ‖T i j‖ := by rw [matComm_diag_apply, norm_mul]; simp [← Complex.ofReal_sub]
    have h2 : ‖matComm A (T * M * T) i j‖ = |f i - f j| * ‖(T * M * T) i j‖ := by rw [matComm_diag_apply, norm_mul]; simp [← Complex.ofReal_sub]
    rw [h1, h2, norm_mul, norm_mul, norm_mul, norm_star, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hPP : |P i| * |P j| ≤ P_max ^ 2 := by rw [sq]; exact mul_le_mul (hP i) (hP j) (abs_nonneg _) hPmax
    have hrew : |f i - f j| * ‖T i j‖ * (|f i - f j| * ‖(T * M * T) i j‖) = ‖T i j‖ * ‖(T * M * T) i j‖ * |f i - f j| ^ 2 := by ring
    rw [hrew]; have := mul_le_mul_of_nonneg_right hPP (by positivity : 0 ≤ ‖T i j‖ * ‖(T * M * T) i j‖ * |f i - f j| ^ 2); linarith
  have hcs : ∑ p : Port × Port, ‖matComm A T p.1 p.2‖ * ‖matComm A (T * M * T) p.1 p.2‖ ≤ Traces.hsNorm (matComm A T) * Traces.hsNorm (matComm A (T * M * T)) := by
    rw [Traces.hsNorm, Traces.hsNorm, ← Real.sqrt_mul (Traces.hsNormSq_nonneg _)]; refine Real.le_sqrt_of_sq_le ?_
    simpa [Traces.hsNormSq, Fintype.sum_prod_type] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Port × Port)) (fun p => ‖matComm A T p.1 p.2‖) (fun p => ‖matComm A (T * M * T) p.1 p.2‖)
  calc ‖∑ i : Port, ∑ j : Port, ((P i * P j : ℝ) : ℂ) * star (T i j) * (T * M * T) i j * ((f i - f j : ℝ) : ℂ) ^ 2‖
      ≤ P_max ^ 2 * ∑ p : Port × Port, ‖matComm A T p.1 p.2‖ * ‖matComm A (T * M * T) p.1 p.2‖ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hent i j))
    _ ≤ P_max ^ 2 * (Traces.hsNorm (matComm A T) * Traces.hsNorm (matComm A (T * M * T))) := mul_le_mul_of_nonneg_left hcs (sq_nonneg P_max)
    _ ≤ P_max ^ 2 * (Traces.hsNorm (matComm A T) * (2 * C_T * μ * Traces.hsNorm (matComm A T))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhs_le (Traces.hsNorm_nonneg _)) (sq_nonneg P_max)
    _ = 2 * P_max ^ 2 * C_T * μ * Traces.hsNormSq (matComm A T) := by rw [← Traces.hsNorm_sq]; ring

/-! ### 6C. Squared Sums for Principal Linear & Quadratic Terms -/
/-- **Main Linear Term Squared Two-Norm & One-Norm Sums**: for `g x i = T i x * ∑ j, T x j * v i j` with `Tᵀ =
T`, `OpNormLe (diag(T_{:i}) * T) C₈`, `OpNormLe T C_T`, `∑_i ‖T i x‖² ≤ C_col`, and `∑_i ‖v i‖₂² ≤ C_v`: 1. `∑_x ‖g x‖₂² ≤ C₈² * C_v`,
2. `∑_x ‖g x‖₁² ≤ C_col * C_T² * C_v`, 3. Diagonal removal `r x i = T i x * T x x * v i x` costs `≤ C_max² C_v` in 2-norm² and `≤ C_col
C_max C_v` in 1-norm² where `‖T i j‖² ≤ C_max`. -/
theorem main_linear_squared_sums {Port : Type*} [Fintype Port] [DecidableEq Port] (T : Matrix Port Port ℂ) (hTsym : Tᵀ = T) (v : Port → Port → ℂ)
    {C₈ C_T C_col C_max C_v : ℝ} (hC₈ : 0 ≤ C₈) (hCT : 0 ≤ C_T) (hCcol : 0 ≤ C_col) (hCmax : 0 ≤ C_max)
    (hgram : ∀ i : Port, Traces.OpNormLe (Matrix.diagonal (fun x => T x i) * T) C₈) (hT_op : Traces.OpNormLe T C_T) (hcol : ∀ x : Port, ∑ i : Port, ‖T i x‖ ^ 2 ≤ C_col)
    (hmax : ∀ i j : Port, ‖T i j‖ ^ 2 ≤ C_max) (hv : ∑ i : Port, Traces.vecNormSq (v i) ≤ C_v) : let g : Port → Port → ℂ := fun x i => T i x * (T *ᵥ v i) x
    let r : Port → Port → ℂ := fun x i => T i x * T x x * v i x
    (∑ x : Port, Traces.vecNormSq (g x) ≤ C₈ ^ 2 * C_v) ∧
    (∑ x : Port, (vecL1Norm (g x)) ^ 2 ≤ C_col * C_T ^ 2 * C_v) ∧
    (∑ x : Port, Traces.vecNormSq (r x) ≤ C_max ^ 2 * C_v) ∧
    (∑ x : Port, (vecL1Norm (r x)) ^ 2 ≤ C_col * C_max * C_v) := by
  intro g r; have hsym : ∀ a b : Port, T b a = T a b := fun a b => congrFun (congrFun hTsym a) b
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Traces.vecNormSq; rw [Finset.sum_comm]
    calc ∑ i : Port, ∑ x : Port, ‖g x i‖ ^ 2
        = ∑ i : Port, Traces.vecNormSq ((Matrix.diagonal (fun x => T x i) * T) *ᵥ v i) := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by
            simp only [g, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, hsym x i]
      _ ≤ ∑ i : Port, C₈ ^ 2 * Traces.vecNormSq (v i) := Finset.sum_le_sum fun i _ => (Traces.opNormLe_iff_sq _ hC₈).mp (hgram i) (v i)
      _ = C₈ ^ 2 * ∑ i : Port, Traces.vecNormSq (v i) := (Finset.mul_sum _ _ _).symm
      _ ≤ C₈ ^ 2 * C_v := mul_le_mul_of_nonneg_left hv (sq_nonneg C₈)
  · calc ∑ x : Port, (vecL1Norm (g x)) ^ 2
        ≤ ∑ x : Port, C_col * ∑ i : Port, ‖(T *ᵥ v i) x‖ ^ 2 := Finset.sum_le_sum fun x _ => by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖T i x‖) (fun i => ‖(T *ᵥ v i) x‖)
          have hl : vecL1Norm (g x) = ∑ i : Port, ‖T i x‖ * ‖(T *ᵥ v i) x‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
          rw [hl]; exact hcs.trans (mul_le_mul_of_nonneg_right (hcol x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = C_col * ∑ i : Port, Traces.vecNormSq (T *ᵥ v i) := by rw [← Finset.mul_sum, Finset.sum_comm]; rfl
      _ ≤ C_col * ∑ i : Port, C_T ^ 2 * Traces.vecNormSq (v i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (Traces.opNormLe_iff_sq _ hCT).mp hT_op (v i)) hCcol
      _ = C_col * C_T ^ 2 * ∑ i : Port, Traces.vecNormSq (v i) := by rw [← Finset.mul_sum, mul_assoc]
      _ ≤ C_col * C_T ^ 2 * C_v := mul_le_mul_of_nonneg_left hv (by positivity)
  · unfold Traces.vecNormSq; rw [Finset.sum_comm]
    calc ∑ i : Port, ∑ x : Port, ‖r x i‖ ^ 2
        ≤ ∑ i : Port, ∑ x : Port, C_max ^ 2 * ‖v i x‖ ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => by
          simp only [r, norm_mul, mul_pow]; have h12 := mul_le_mul (hmax i x) (hmax x x) (sq_nonneg _) hCmax
          rw [← sq] at h12; exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
      _ = C_max ^ 2 * ∑ i : Port, Traces.vecNormSq (v i) := by simp_rw [← Finset.mul_sum]; rfl
      _ ≤ C_max ^ 2 * C_v := mul_le_mul_of_nonneg_left hv (sq_nonneg C_max)
  · calc ∑ x : Port, (vecL1Norm (r x)) ^ 2
        ≤ ∑ x : Port, C_col * ∑ i : Port, C_max * ‖v i x‖ ^ 2 := Finset.sum_le_sum fun x _ => by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖T i x‖) (fun i => ‖T x x‖ * ‖v i x‖)
          have hl : vecL1Norm (r x) = ∑ i : Port, ‖T i x‖ * (‖T x x‖ * ‖v i x‖) := Finset.sum_congr rfl fun _ _ => by simp only [r, norm_mul, mul_assoc]
          rw [hl]
          refine hcs.trans (mul_le_mul (hcol x) (Finset.sum_le_sum fun i _ => by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hmax x x) (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCcol)
      _ = C_col * C_max * ∑ i : Port, Traces.vecNormSq (v i) := by simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]; ring_nf; rfl
      _ ≤ C_col * C_max * C_v := mul_le_mul_of_nonneg_left hv (mul_nonneg hCcol hCmax)
/-- **Main Quadratic `J` Squared Sum**: `∑_x w_x ‖Q_J^{(x)} b‖₂² ≤ C_H C_row² H (sup w_x) ‖b‖₂²`. -/
theorem main_quadratic_J_squared_sum {Port : Type*} [Fintype Port] (F : Matrix Port Port ℝ) (hF_nn : ∀ i j, 0 ≤ F i j) (hFsym : ∀ i j, F i j = F j i)
    (b : Port → ℂ) (w_mom : Port → ℝ) {H_bd C_row W_max : ℝ} (hH : 0 ≤ H_bd) (hCrow : 0 ≤ C_row) (hW : 0 ≤ W_max) (hfourth : ∀ x, ∑ i : Port, F i x ^ 2 ≤ H_bd)
    (hrow : ∀ x, ∑ j : Port, F x j ≤ C_row) (hmom : ∀ x, 0 ≤ w_mom x ∧ w_mom x ≤ W_max) : ∑ x : Port, w_mom x * ∑ i : Port, (F i x * ∑ j : Port, F j x * ‖b j‖) ^ 2 ≤
    W_max * H_bd * C_row ^ 2 * Traces.vecNormSq b := by
  have hstep : ∀ x : Port, ∑ i : Port, (F i x * ∑ j : Port, F j x * ‖b j‖) ^ 2 ≤ H_bd * C_row * ∑ j : Port, F j x * ‖b j‖ ^ 2 := fun x => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (F j x)) (fun j => Real.sqrt (F j x) * ‖b j‖)
    have hl : ∑ j : Port, F j x * ‖b j‖ = ∑ j : Port, Real.sqrt (F j x) * (Real.sqrt (F j x) * ‖b j‖) :=
      Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hF_nn j x)]
    have h1 : ∑ j : Port, Real.sqrt (F j x) ^ 2 ≤ C_row := by
      calc ∑ j : Port, Real.sqrt (F j x) ^ 2 = ∑ j : Port, F x j := Finset.sum_congr rfl fun j _ => by rw [Real.sq_sqrt (hF_nn j x), hFsym j x]
        _ ≤ C_row := hrow x
    have h2 : ∑ j : Port, (Real.sqrt (F j x) * ‖b j‖) ^ 2 = ∑ j : Port, F j x * ‖b j‖ ^ 2 := Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hF_nn j x)]
    rw [← hl, h2] at hcs
    have hinner : (∑ j : Port, F j x * ‖b j‖) ^ 2 ≤ C_row * ∑ j : Port, F j x * ‖b j‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => mul_nonneg (hF_nn _ _) (sq_nonneg _)))
    calc ∑ i : Port, (F i x * ∑ j : Port, F j x * ‖b j‖) ^ 2
        = (∑ i : Port, F i x ^ 2) * (∑ j : Port, F j x * ‖b j‖) ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ H_bd * (C_row * ∑ j : Port, F j x * ‖b j‖ ^ 2) := mul_le_mul (hfourth x) hinner (sq_nonneg _) hH
      _ = H_bd * C_row * ∑ j : Port, F j x * ‖b j‖ ^ 2 := by ring
  calc ∑ x : Port, w_mom x * ∑ i : Port, (F i x * ∑ j : Port, F j x * ‖b j‖) ^ 2
      ≤ ∑ x : Port, W_max * (H_bd * C_row * ∑ j : Port, F j x * ‖b j‖ ^ 2) := Finset.sum_le_sum fun x _ => mul_le_mul (hmom x).2 (hstep x)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) hW
    _ = W_max * H_bd * C_row * ∑ j : Port, (∑ x : Port, F j x) * ‖b j‖ ^ 2 := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]; rw [Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ ≤ W_max * H_bd * C_row * ∑ j : Port, C_row * ‖b j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)) (by positivity)
    _ = W_max * H_bd * C_row ^ 2 * Traces.vecNormSq b := by rw [← Finset.mul_sum]; unfold Traces.vecNormSq; ring
/-- **Main Quadratic `L` Pointwise Output & Squared-Norm Sums**: 1. For any surviving subset `R`, `‖∑_{j ∈
R} P_i P_j F_{ix} F_{jx} (f_i - f_j)‖ ≤ P_max² F_{ix} (C_row ‖f_i - f_x‖ + √C_row √(E_x f))`, 2. Squared 1-norm of `q_i = F_{ix} (‖f_i
- f_x‖ + √(E_x f))` is `≤ 2 (C_row + C_row²) E_x(f)`, 3. Squared 2-norm on survivors `R` with `sup_{i ∈ R} F_{ix} ≤ F_sup` is `≤ 2
(F_sup + H_bd) E_x(f)`. -/
theorem main_quadratic_L_output_and_norms {Port : Type*} [Fintype Port] (F : Matrix Port Port ℝ) (hF_nn : ∀ i j, 0 ≤ F i j) (P : Port → ℝ) (f : Port → ℂ)
    (R : Finset Port) (x : Port) {P_max C_row H_bd F_sup : ℝ} (hPmax : 0 ≤ P_max) (hCrow : 0 ≤ C_row) (_hH : 0 ≤ H_bd) (hFsup : 0 ≤ F_sup)
    (hP : ∀ i, |P i| ≤ P_max) (hcol : ∑ j : Port, F j x ≤ C_row) (hfourth : ∑ i : Port, F i x ^ 2 ≤ H_bd) (hsup : ∀ i ∈ R, F i x ≤ F_sup) :
    (∀ i : Port, ‖∑ j ∈ R, ((P i * P j * F i x * F j x : ℝ) : ℂ) * (f i - f j)‖ ≤
    P_max ^ 2 * F i x * (C_row * ‖f i - f x‖ + Real.sqrt C_row * Real.sqrt (localEdgeEnergy F f x))) ∧
    (∑ i : Port, F i x * (‖f i - f x‖ + Real.sqrt (localEdgeEnergy F f x))) ^ 2 ≤ 2 * (C_row + C_row ^ 2) * localEdgeEnergy F f x ∧
    ∑ i ∈ R, (F i x * (‖f i - f x‖ + Real.sqrt (localEdgeEnergy F f x))) ^ 2 ≤ 2 * (F_sup + H_bd) * localEdgeEnergy F f x := by
  have hE_nn : 0 ≤ localEdgeEnergy F f x := Finset.sum_nonneg fun _ _ => mul_nonneg (hF_nn _ _) (sq_nonneg _)
  have hF_diff_l1 : ∑ j : Port, F j x * ‖f j - f x‖ ≤ Real.sqrt C_row * Real.sqrt (localEdgeEnergy F f x) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (F j x)) (fun j => Real.sqrt (F j x) * ‖f j - f x‖)
    have hl : ∑ j : Port, F j x * ‖f j - f x‖ = ∑ j : Port, Real.sqrt (F j x) * (Real.sqrt (F j x) * ‖f j - f x‖) :=
      Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hF_nn j x)]
    have h1 : ∑ j : Port, Real.sqrt (F j x) ^ 2 ≤ C_row := by simpa [Real.sq_sqrt (hF_nn _ x)] using hcol
    have h2 : ∑ j : Port, (Real.sqrt (F j x) * ‖f j - f x‖) ^ 2 = localEdgeEnergy F f x := Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hF_nn j x)]
    rw [← hl, h2] at hcs; rw [← Real.sqrt_mul hCrow]; exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_right h1 hE_nn))
  refine ⟨fun i => ?_, ?_, ?_⟩
  · calc ‖∑ j ∈ R, ((P i * P j * F i x * F j x : ℝ) : ℂ) * (f i - f j)‖
        ≤ ∑ j ∈ R, P_max ^ 2 * F i x * (F j x * (‖f i - f x‖ + ‖f j - f x‖)) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hF_nn i x), abs_of_nonneg (hF_nn j x)]
            have hPP : |P i| * |P j| ≤ P_max ^ 2 := by rw [sq]; exact mul_le_mul (hP i) (hP j) (abs_nonneg _) hPmax
            have htri : ‖f i - f j‖ ≤ ‖f i - f x‖ + ‖f j - f x‖ := by have := norm_sub_le (f i - f x) (f j - f x); simpa [sub_sub_sub_cancel_right] using this
            have hFi := hF_nn i x; have hFj := hF_nn j x; have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPP hFi) hFj
            have h2 := mul_le_mul h1 htri (norm_nonneg _) (by positivity)
            linarith)
      _ ≤ ∑ j : Port, P_max ^ 2 * F i x * (F j x * (‖f i - f x‖ + ‖f j - f x‖)) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun j _ _ => by
            have hFi := hF_nn i x; have hFj := hF_nn j x; positivity
      _ = P_max ^ 2 * F i x * ((∑ j : Port, F j x) * ‖f i - f x‖ + ∑ j : Port, F j x * ‖f j - f x‖) := by
          rw [← Finset.mul_sum]; congr 1; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ P_max ^ 2 * F i x * (C_row * ‖f i - f x‖ + Real.sqrt C_row * Real.sqrt (localEdgeEnergy F f x)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hcol (norm_nonneg _)) hF_diff_l1) (mul_nonneg (sq_nonneg P_max) (hF_nn i x))
  · have hlin : ∑ i : Port, F i x * (‖f i - f x‖ + Real.sqrt (localEdgeEnergy F f x)) ≤ (Real.sqrt C_row + C_row) * Real.sqrt (localEdgeEnergy F f x) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; have h2 := mul_le_mul_of_nonneg_right hcol (Real.sqrt_nonneg (localEdgeEnergy F f x)); linarith
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hF_nn i x) (by positivity)) hlin 2
    have h2ab : (Real.sqrt C_row + C_row) ^ 2 ≤ 2 * (C_row + C_row ^ 2) := by nlinarith [sq_nonneg (Real.sqrt C_row - C_row), Real.sq_sqrt hCrow]
    exact hsq.trans (by rw [mul_pow, Real.sq_sqrt hE_nn]; exact mul_le_mul_of_nonneg_right h2ab hE_nn)
  · calc ∑ i ∈ R, (F i x * (‖f i - f x‖ + Real.sqrt (localEdgeEnergy F f x))) ^ 2
        ≤ ∑ i ∈ R, (2 * F i x ^ 2 * ‖f i - f x‖ ^ 2 + 2 * F i x ^ 2 * localEdgeEnergy F f x) := Finset.sum_le_sum fun i _ => by
            rw [mul_pow]
            have h2ab : (‖f i - f x‖ + Real.sqrt (localEdgeEnergy F f x)) ^ 2 ≤ 2 * (‖f i - f x‖ ^ 2 + localEdgeEnergy F f x) := by
              nlinarith [sq_nonneg (‖f i - f x‖ - Real.sqrt (localEdgeEnergy F f x)), Real.sq_sqrt hE_nn]
            have := mul_le_mul_of_nonneg_left h2ab (sq_nonneg (F i x)); linarith
      _ = 2 * (∑ i ∈ R, F i x ^ 2 * ‖f i - f x‖ ^ 2) + 2 * (∑ i ∈ R, F i x ^ 2) * localEdgeEnergy F f x := by
          rw [Finset.sum_add_distrib]; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 2 * (F_sup * localEdgeEnergy F f x) + 2 * H_bd * localEdgeEnergy F f x := by
          have h1 : ∑ i ∈ R, F i x ^ 2 * ‖f i - f x‖ ^ 2 ≤ F_sup * localEdgeEnergy F f x := by
            calc ∑ i ∈ R, F i x ^ 2 * ‖f i - f x‖ ^ 2
                ≤ ∑ i ∈ R, F_sup * (F i x * ‖f i - f x‖ ^ 2) := Finset.sum_le_sum fun i hi => by
                  rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_right (hsup i hi) (mul_nonneg (hF_nn i x) (sq_nonneg _))
              _ = F_sup * ∑ i ∈ R, F i x * ‖f i - f x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
              _ ≤ F_sup * localEdgeEnergy F f x := mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun _ _ _ => mul_nonneg (hF_nn _ _) (sq_nonneg _)) hFsup
          have h2 : ∑ i ∈ R, F i x ^ 2 ≤ H_bd := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun _ _ _ => sq_nonneg _).trans hfourth; nlinarith
      _ = 2 * (F_sup + H_bd) * localEdgeEnergy F f x := by ring

end RecordsAndMainSums

/-! ## Section 7: Simultaneous Deletion Corrections, Single-Step Norms & Propagation (Comparison Form `(A)` & Shifted-Ball Closure) -/

section DeletionCorrectionsAndPropagation
/-- **Diagonally Dominant Inverse Row-Sum Bound**: if `‖M z z‖ ≥ c_D > 0` and off-diagonal row sums are `≤
θ c_D` (`0 ≤ θ < 1`), then `M` is invertible with `RowSumLe M⁻¹ (c_D * (1 - θ))⁻¹` and every entry `‖M⁻¹ z z'‖ ≤ (c_D * (1 - θ))⁻¹`. -/
theorem diag_dom_inv_rowSumLe {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℂ) {c_D θ : ℝ} (hcD : 0 < c_D) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdiag : ∀ z : V, c_D ≤ ‖M z z‖) (hoff : ∀ z : V, ∑ z' ∈ Finset.univ.erase z, ‖M z z'‖ ≤ θ * c_D) : M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ RowSumLe M⁻¹ (c_D * (1 - θ))⁻¹ ∧
    ∀ z z' : V, ‖M⁻¹ z z'‖ ≤ (c_D * (1 - θ))⁻¹ := by
  have hdiag_ne : ∀ z : V, M z z ≠ 0 := fun z h0 => by have := hdiag z; rw [h0, norm_zero] at this; linarith
  let D : Matrix V V ℂ := Matrix.diagonal fun z => M z z
  let Dinv : Matrix V V ℂ := Matrix.diagonal fun z => (M z z)⁻¹
  let E : Matrix V V ℂ := Dinv * M - 1
  have hDDinv : D * Dinv = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, hdiag_ne]
  have hDinvD : Dinv * D = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, hdiag_ne]
  have hE_row : RowSumLe E θ := fun z => by
    have hEz : E z z = 0 := by simp [E, Dinv, Matrix.diagonal_mul, hdiag_ne z]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z), hEz, norm_zero, zero_add]
    have hent : ∀ z' ∈ Finset.univ.erase z, ‖E z z'‖ = ‖M z z‖⁻¹ * ‖M z z'‖ := fun z' hz' => by
      have hne : z ≠ z' := Ne.symm (Finset.mem_erase.mp hz').1; simp [E, Dinv, Matrix.diagonal_mul, hne]
    rw [Finset.sum_congr rfl hent, ← Finset.mul_sum]
    calc ‖M z z‖⁻¹ * ∑ z' ∈ Finset.univ.erase z, ‖M z z'‖
        ≤ c_D⁻¹ * (θ * c_D) := mul_le_mul (inv_anti₀ hcD (hdiag z)) (hoff z) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (inv_nonneg.mpr hcD.le)
      _ = θ := by field_simp [hcD.ne']
  obtain ⟨h1E_R, h1E_L, h1E_row⟩ := neumann_inv_of_rowSumLe E hθ0 hθ1 hE_row
  have hM_eq : M = D * (1 + E) := by
    calc M = (D * Dinv) * M := by rw [hDDinv, Matrix.one_mul]
      _ = D * (1 + E) := by rw [Matrix.mul_assoc]; simp [E]
  have hMinv_eq : M⁻¹ = (1 + E)⁻¹ * Dinv := by
    refine Matrix.inv_eq_right_inv ?_
    calc M * ((1 + E)⁻¹ * Dinv) = D * ((1 + E) * (1 + E)⁻¹) * Dinv := by rw [hM_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1E_R, Matrix.mul_one, hDDinv]
  have hMR : M * M⁻¹ = 1 := by
    rw [hMinv_eq, hM_eq]
    calc D * (1 + E) * ((1 + E)⁻¹ * Dinv) = D * ((1 + E) * (1 + E)⁻¹) * Dinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1E_R, Matrix.mul_one, hDDinv]
  have hML : M⁻¹ * M = 1 := by
    rw [hMinv_eq, hM_eq]
    calc (1 + E)⁻¹ * Dinv * (D * (1 + E)) = (1 + E)⁻¹ * ((Dinv * D) * (1 + E)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.one_mul, h1E_L]
  have hDinv_row : RowSumLe Dinv c_D⁻¹ := fun z => by
    rw [Finset.sum_eq_single z (fun j _ hj => by simp [Dinv, Matrix.diagonal_apply_ne _ hj.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Dinv, Matrix.diagonal_apply_eq, norm_inv]; exact inv_anti₀ hcD (hdiag z)
  have hMinv_row : RowSumLe M⁻¹ (c_D * (1 - θ))⁻¹ := by rw [hMinv_eq, mul_inv, mul_comm]; exact rowSumLe_mul (inv_nonneg.mpr hcD.le) h1E_row hDinv_row
  refine ⟨hMR, hML, hMinv_row, fun z z' => ?_⟩; exact (Finset.single_le_sum (f := fun u => ‖M⁻¹ z u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ z')).trans (hMinv_row z)
/-- Real diagonally dominant matrix inverse bound (for Schur Laplacian blocks `D_{VV}`). -/
theorem diag_dom_inv_real_le {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) {c_D θ : ℝ} (hcD : 0 < c_D) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdiag : ∀ z : V, c_D ≤ |M z z|) (hoff : ∀ z : V, ∑ z' ∈ Finset.univ.erase z, |M z z'| ≤ θ * c_D) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ ∀ z z' : V, |M⁻¹ z z'| ≤ (c_D * (1 - θ))⁻¹ := by
  let Mc : Matrix V V ℂ := M.map (algebraMap ℝ ℂ); have hMc_d : ∀ z : V, c_D ≤ ‖Mc z z‖ := fun z => by simpa [Mc, Complex.norm_real, Real.norm_eq_abs] using hdiag z
  have hMc_o : ∀ z : V, ∑ z' ∈ Finset.univ.erase z, ‖Mc z z'‖ ≤ θ * c_D := fun z => by simpa [Mc, Complex.norm_real, Real.norm_eq_abs] using hoff z
  obtain ⟨hR, _, _, hent⟩ := diag_dom_inv_rowSumLe Mc hcD hθ0 hθ1 hMc_d hMc_o
  have hdet_ne : M.det ≠ 0 := by
    intro h0; have h1 := congrArg Matrix.det hR; rw [Matrix.det_mul, Matrix.det_one] at h1
    have hMc_det : Mc.det = 0 := by change (RingHom.mapMatrix (algebraMap ℝ ℂ) M).det = 0; rw [← RingHom.map_det, h0, map_zero]
    rw [hMc_det, zero_mul] at h1; exact zero_ne_one h1
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne; have hMR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu; have hML : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hmap_inv : M⁻¹.map (algebraMap ℝ ℂ) = Mc⁻¹ := by
    symm; refine Matrix.inv_eq_right_inv ?_; dsimp only [Mc]; rw [← Matrix.map_mul, hMR, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨hMR, hML, fun z z' => ?_⟩; have h := hent z z'; rw [← hmap_inv, Matrix.map_apply] at h; simpa [Complex.norm_real, Real.norm_eq_abs] using h
/-- **Missing-Edge Linear & Quadratic Bounds**: for a lost endpoint `j ∈ V` with inner factors `‖C z z' *
T z' j‖ ≤ C_in`, both the linear and quadratic missing-edge sums are bounded by `C |V|^k ∑_{z ∈ V} F_{iz}`. -/
theorem missing_edge_linear_and_quad_le {Port : Type*} [Fintype Port] [DecidableEq Port] (T : Matrix Port Port ℂ) (C1 C2 : Port → Port → ℂ) (V : Finset Port)
    {i j : Port} (hj : j ∈ V) {C_in : ℝ} (hCin : 0 ≤ C_in) (h1 : ∀ z ∈ V, ∀ z' ∈ V, ‖C1 z z' * T z' j‖ ≤ C_in) (h2 : ∀ z ∈ V, ∀ z' ∈ V, ‖C2 z z' * T z' j‖ ≤ C_in) :
    (∑ z ∈ V, ∑ z' ∈ V, ‖T i j * T i z * (C1 z z' * T z' j)‖ ≤ C_in * (V.card : ℝ) ^ 2 * ∑ z ∈ V, entryF T i z) ∧ (∑ z ∈ V, ∑ z' ∈ V, ∑ v ∈ V, ∑ v' ∈ V,
    ‖T i z * T i v * (C1 z z' * T z' j) * (C2 v v' * T v' j)‖ ≤ C_in ^ 2 * (V.card : ℝ) ^ 3 * ∑ z ∈ V, entryF T i z) := by
  have hF_nn : ∀ a b, 0 ≤ entryF T a b := fun _ _ => sq_nonneg _
  have hV_pos : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩
  have hFj_le : entryF T i j ≤ ∑ z ∈ V, entryF T i z := Finset.single_le_sum (fun z _ => hF_nn i z) hj; refine ⟨?_, ?_⟩
  · calc ∑ z ∈ V, ∑ z' ∈ V, ‖T i j * T i z * (C1 z z' * T z' j)‖
        ≤ ∑ z ∈ V, ∑ _z' ∈ V, (C_in / 2) * (entryF T i j + entryF T i z) := Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => by
            rw [norm_mul, norm_mul]; have ham : 2 * (‖T i j‖ * ‖T i z‖) ≤ entryF T i j + entryF T i z := by unfold entryF; nlinarith [sq_nonneg (‖T i j‖ - ‖T i z‖)]
            have hFj := hF_nn i j; have hFz := hF_nn i z
            have hmul := mul_le_mul (show ‖T i j‖ * ‖T i z‖ ≤ (entryF T i j + entryF T i z) / 2 by linarith) (h1 z hz z' hz') (norm_nonneg _) (by positivity); linarith
      _ = (C_in / 2) * ((V.card : ℝ) ^ 2 * entryF T i j + (V.card : ℝ) * ∑ z ∈ V, entryF T i z) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (C_in / 2) * ((V.card : ℝ) ^ 2 * (∑ z ∈ V, entryF T i z) + (V.card : ℝ) ^ 2 * ∑ z ∈ V, entryF T i z) := by
          have hsum_nn : 0 ≤ ∑ z ∈ V, entryF T i z := Finset.sum_nonneg fun _ _ => hF_nn _ _
          have hVle : (V.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hFj_le (sq_nonneg (V.card : ℝ)), mul_le_mul_of_nonneg_right hVle hsum_nn]
      _ = C_in * (V.card : ℝ) ^ 2 * ∑ z ∈ V, entryF T i z := by ring
  · calc ∑ z ∈ V, ∑ z' ∈ V, ∑ v ∈ V, ∑ v' ∈ V, ‖T i z * T i v * (C1 z z' * T z' j) * (C2 v v' * T v' j)‖
        ≤ ∑ z ∈ V, ∑ _z' ∈ V, ∑ v ∈ V, ∑ _v' ∈ V, (C_in ^ 2 / 2) * (entryF T i z + entryF T i v) := Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' =>
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun v' hv' => by
            rw [norm_mul, norm_mul, norm_mul]
            have ham : ‖T i z‖ * ‖T i v‖ ≤ (entryF T i z + entryF T i v) / 2 := by unfold entryF; nlinarith [sq_nonneg (‖T i z‖ - ‖T i v‖)]
            have hc12 : ‖C1 z z' * T z' j‖ * ‖C2 v v' * T v' j‖ ≤ C_in ^ 2 := by rw [sq]; exact mul_le_mul (h1 z hz z' hz') (h2 v hv v' hv') (norm_nonneg _) hCin
            have hFz := hF_nn i z; have hFv := hF_nn i v; have := mul_le_mul ham hc12 (by positivity) (by positivity); linarith
      _ = C_in ^ 2 * (V.card : ℝ) ^ 3 * ∑ z ∈ V, entryF T i z := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
/-- Local neighborhood energy `B_x(f) = ∑_{z ∈ N} E_z(f) + ∑_{z,z' ∈ N} |f_z - f_{z'}|²`. -/
def localEnergyB {Port : Type*} [Fintype Port] (F : Matrix Port Port ℝ) (N : Finset Port) (f : Port → ℂ) : ℝ :=
  ∑ z ∈ N, localEdgeEnergy F f z + ∑ z ∈ N, ∑ z' ∈ N, ‖f z - f z'‖ ^ 2
private lemma weighted_cs_bilinear {α : Type*} (S : Finset α) (w a b : α → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) : ∑ x ∈ S, w x * a x * b x ≤
    Real.sqrt (∑ x ∈ S, w x * a x ^ 2) * Real.sqrt (∑ x ∈ S, w x * b x ^ 2) := by
  have hl : ∑ x ∈ S, w x * a x * b x = ∑ x ∈ S, (Real.sqrt (w x) * a x) * (Real.sqrt (w x) * b x) := Finset.sum_congr rfl fun x hx => by
      have hsq := Real.mul_self_sqrt (hw x hx); linear_combination -a x * b x * hsq
  have hq : ∀ c : α → ℝ, ∑ x ∈ S, (Real.sqrt (w x) * c x) ^ 2 = ∑ x ∈ S, w x * c x ^ 2 := fun c => Finset.sum_congr rfl fun x hx => by rw [mul_pow, Real.sq_sqrt (hw x hx)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => Real.sqrt (w x) * a x) (fun x => Real.sqrt (w x) * b x); rw [← hl, hq a, hq b] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _))]; exact Real.le_sqrt_of_sq_le hcs
/-- **Bridge & Missing-Edge Absolute Bilinear Bounds via `B_x(f)`**. -/
theorem bridge_and_missing_edge_bilinear_le {Port : Type*} [Fintype Port] (F : Matrix Port Port ℝ) (hF_nn : ∀ i j, 0 ≤ F i j) (N : Finset Port)
    {C_row : ℝ} (hCrow : 0 ≤ C_row) (hcol : ∀ z : Port, ∑ i : Port, F i z ≤ C_row) (f g : Port → ℂ) :
    (∑ i : Port, ∑ j : Port, (∑ z ∈ N, ∑ z' ∈ N, F i z * F j z') * ‖f i - f j‖ * ‖g i - g j‖ ≤ 3 * (2 * (N.card : ℝ) * C_row + C_row ^ 2) *
    Real.sqrt (localEnergyB F N f) * Real.sqrt (localEnergyB F N g)) ∧ (∑ i : Port, ∑ j ∈ N, (∑ z ∈ N, F i z) * ‖f i - f j‖ * ‖g i - g j‖ ≤ 2 * ((N.card : ℝ) + C_row) *
    Real.sqrt (localEnergyB F N f) * Real.sqrt (localEnergyB F N g)) := by
  have hB_nn : ∀ h : Port → ℂ, 0 ≤ localEnergyB F N h := fun h =>
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hF_nn _ _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hbr_q : ∀ h : Port → ℂ, ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h i - h j‖ ^ 2 ≤
        3 * (2 * (N.card : ℝ) * C_row + C_row ^ 2) * localEnergyB F N h := fun h => by
    have hE_nn : ∀ z, 0 ≤ localEdgeEnergy F h z := fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hF_nn _ _) (sq_nonneg _)
    have hT1 : ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h i - h z‖ ^ 2 ≤ (N.card : ℝ) * C_row * ∑ z ∈ N, localEdgeEnergy F h z := by
      have heq : ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h i - h z‖ ^ 2 = (∑ z' ∈ N, ∑ j : Port, F j z') * ∑ z ∈ N, localEdgeEnergy F h z := by
        rw [Finset.sum_mul]
        calc ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h i - h z‖ ^ 2
            = ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, ∑ i : Port, F j z' * (F i z * ‖h i - h z‖ ^ 2) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ z' ∈ N, ∑ j : Port, ∑ z ∈ N, ∑ i : Port, F j z' * (F i z * ‖h i - h z‖ ^ 2) := by
              trans ∑ j : Port, ∑ z' ∈ N, ∑ z ∈ N, ∑ i : Port, F j z' * (F i z * ‖h i - h z‖ ^ 2)
              · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
              · exact Finset.sum_comm
          _ = ∑ z' ∈ N, (∑ j : Port, F j z') * ∑ z ∈ N, localEdgeEnergy F h z := Finset.sum_congr rfl fun z' _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun z _ => hE_nn z)
      calc ∑ z' ∈ N, ∑ j : Port, F j z' ≤ ∑ _z' ∈ N, C_row := Finset.sum_le_sum fun z' _ => hcol z'
        _ = (N.card : ℝ) * C_row := by simp [nsmul_eq_mul]
    have hT2 : ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h z - h z'‖ ^ 2 ≤ C_row ^ 2 * ∑ z ∈ N, ∑ z' ∈ N, ‖h z - h z'‖ ^ 2 := by
      have heq : ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h z - h z'‖ ^ 2 =
          ∑ z ∈ N, ∑ z' ∈ N, (∑ i : Port, F i z) * (∑ j : Port, F j z') * ‖h z - h z'‖ ^ 2 := by
        trans ∑ i : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * (∑ j : Port, F j z') * ‖h z - h z'‖ ^ 2
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z' _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z' _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      rw [heq, Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [sq]; exact mul_le_mul (hcol z) (hcol z') (Finset.sum_nonneg fun _ _ => hF_nn _ _) hCrow
    have hT3 : ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h z' - h j‖ ^ 2 ≤ (N.card : ℝ) * C_row * ∑ z' ∈ N, localEdgeEnergy F h z' := by
      have hsym : ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h z' - h j‖ ^ 2 =
          ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h i - h z‖ ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z _ => ?_
        rw [norm_sub_rev (h z')]; ring
      rw [hsym]; exact hT1
    have hstep : ∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h i - h j‖ ^ 2 ≤
        3 * ((∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h i - h z‖ ^ 2) +
             (∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h z - h z'‖ ^ 2) +
             (∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖h z' - h j‖ ^ 2)) := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => by
          have htri : ‖h i - h j‖ ≤ ‖h i - h z‖ + ‖h z - h z'‖ + ‖h z' - h j‖ := by
            rw [show h i - h j = (h i - h z) + (h z - h z') + (h z' - h j) by abel]
            linarith [norm_add_le ((h i - h z) + (h z - h z')) (h z' - h j), norm_add_le (h i - h z) (h z - h z')]
          have h3 : ‖h i - h j‖ ^ 2 ≤ 3 * (‖h i - h z‖ ^ 2 + ‖h z - h z'‖ ^ 2 + ‖h z' - h j‖ ^ 2) := by
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖h i - h z‖ - ‖h z - h z'‖),
              sq_nonneg (‖h z - h z'‖ - ‖h z' - h j‖), sq_nonneg (‖h i - h z‖ - ‖h z' - h j‖)]
          have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hF_nn i z) (hF_nn j z')); linarith
    have hEsum_nn : 0 ≤ ∑ z ∈ N, localEdgeEnergy F h z := Finset.sum_nonneg fun z _ => hE_nn z
    have hDsum_nn : 0 ≤ ∑ z ∈ N, ∑ z' ∈ N, ‖h z - h z'‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold localEnergyB; nlinarith [mul_nonneg (sq_nonneg C_row) hEsum_nn, mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N.card : ℝ)) hCrow) hDsum_nn]
  have hmis_q : ∀ h : Port → ℂ, ∑ i : Port, ∑ j ∈ N, ∑ z ∈ N, F i z * ‖h i - h j‖ ^ 2 ≤ 2 * ((N.card : ℝ) + C_row) * localEnergyB F N h := fun h => by
    have hM1 : ∑ i : Port, ∑ j ∈ N, ∑ z ∈ N, F i z * ‖h i - h z‖ ^ 2 = (N.card : ℝ) * ∑ z ∈ N, localEdgeEnergy F h z := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [Finset.sum_comm]; rfl
    have hM2 : ∑ i : Port, ∑ j ∈ N, ∑ z ∈ N, F i z * ‖h z - h j‖ ^ 2 ≤ C_row * ∑ z ∈ N, ∑ j ∈ N, ‖h z - h j‖ ^ 2 := by
      have heq : ∑ i : Port, ∑ j ∈ N, ∑ z ∈ N, F i z * ‖h z - h j‖ ^ 2 = ∑ z ∈ N, ∑ j ∈ N, (∑ i : Port, F i z) * ‖h z - h j‖ ^ 2 := by
        rw [Finset.sum_comm]
        trans ∑ j ∈ N, ∑ z ∈ N, (∑ i : Port, F i z) * ‖h z - h j‖ ^ 2
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
        · exact Finset.sum_comm
      rw [heq, Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol z) (sq_nonneg _)
    have hstep : ∑ i : Port, ∑ j ∈ N, ∑ z ∈ N, F i z * ‖h i - h j‖ ^ 2 ≤ 2 * ((∑ i : Port, ∑ j ∈ N, ∑ z ∈ N, F i z * ‖h i - h z‖ ^ 2) +
             (∑ i : Port, ∑ j ∈ N, ∑ z ∈ N, F i z * ‖h z - h j‖ ^ 2)) := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ => by
        have htri : ‖h i - h j‖ ≤ ‖h i - h z‖ + ‖h z - h j‖ := by rw [show h i - h j = (h i - h z) + (h z - h j) by abel]; exact norm_add_le _ _
        have h2 : ‖h i - h j‖ ^ 2 ≤ 2 * (‖h i - h z‖ ^ 2 + ‖h z - h j‖ ^ 2) := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖h i - h z‖ - ‖h z - h j‖)]
        have := mul_le_mul_of_nonneg_left h2 (hF_nn i z); linarith
    have hE_nn : 0 ≤ ∑ z ∈ N, localEdgeEnergy F h z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hF_nn _ _) (sq_nonneg _)
    have hD_nn : 0 ≤ ∑ z ∈ N, ∑ j ∈ N, ‖h z - h j‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold localEnergyB; nlinarith [mul_nonneg hCrow hE_nn, mul_nonneg (Nat.cast_nonneg N.card) hD_nn]
  refine ⟨?_, ?_⟩
  · let S := ((Finset.univ : Finset Port) ×ˢ (Finset.univ : Finset Port)) ×ˢ (N ×ˢ N)
    have hcs := weighted_cs_bilinear S (fun p => F p.1.1 p.2.1 * F p.1.2 p.2.2)
      (fun p => ‖f p.1.1 - f p.1.2‖) (fun p => ‖g p.1.1 - g p.1.2‖)
      (fun p _ => mul_nonneg (hF_nn _ _) (hF_nn _ _))
    simp_rw [S, Finset.sum_product, ← Finset.sum_mul] at hcs; have hK_nn : 0 ≤ 3 * (2 * (N.card : ℝ) * C_row + C_row ^ 2) := by positivity
    have h1 := (Real.sqrt_le_sqrt (hbr_q f)).trans_eq (Real.sqrt_mul hK_nn _); have h2 := (Real.sqrt_le_sqrt (hbr_q g)).trans_eq (Real.sqrt_mul hK_nn _)
    have hsq := Real.mul_self_sqrt hK_nn
    calc ∑ i : Port, ∑ j : Port, (∑ z ∈ N, ∑ z' ∈ N, F i z * F j z') * ‖f i - f j‖ * ‖g i - g j‖
        ≤ Real.sqrt (∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖f i - f j‖ ^ 2) *
          Real.sqrt (∑ i : Port, ∑ j : Port, ∑ z ∈ N, ∑ z' ∈ N, F i z * F j z' * ‖g i - g j‖ ^ 2) := by
          simpa only [Finset.sum_mul] using hcs
      _ ≤ (Real.sqrt (3 * (2 * (N.card : ℝ) * C_row + C_row ^ 2)) * Real.sqrt (localEnergyB F N f)) *
          (Real.sqrt (3 * (2 * (N.card : ℝ) * C_row + C_row ^ 2)) * Real.sqrt (localEnergyB F N g)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = 3 * (2 * (N.card : ℝ) * C_row + C_row ^ 2) * Real.sqrt (localEnergyB F N f) * Real.sqrt (localEnergyB F N g) := by
          linear_combination Real.sqrt (localEnergyB F N f) * Real.sqrt (localEnergyB F N g) * hsq
  · let S := (Finset.univ : Finset Port) ×ˢ (N ×ˢ N)
    have hcs := weighted_cs_bilinear S (fun p => F p.1 p.2.2) (fun p => ‖f p.1 - f p.2.1‖) (fun p => ‖g p.1 - g p.2.1‖) (fun p _ => hF_nn _ _)
    simp_rw [S, Finset.sum_product, ← Finset.sum_mul] at hcs; have hK_nn : 0 ≤ 2 * ((N.card : ℝ) + C_row) := by positivity
    have h1 := (Real.sqrt_le_sqrt (hmis_q f)).trans_eq (Real.sqrt_mul hK_nn _); have h2 := (Real.sqrt_le_sqrt (hmis_q g)).trans_eq (Real.sqrt_mul hK_nn _)
    have hsq := Real.mul_self_sqrt hK_nn
    calc ∑ i : Port, ∑ j ∈ N, (∑ z ∈ N, F i z) * ‖f i - f j‖ * ‖g i - g j‖
        ≤ Real.sqrt (∑ i : Port, ∑ j ∈ N, ∑ z ∈ N, F i z * ‖f i - f j‖ ^ 2) * Real.sqrt (∑ i : Port, ∑ j ∈ N, ∑ z ∈ N, F i z * ‖g i - g j‖ ^ 2) := by
          simpa only [Finset.sum_mul] using hcs
      _ ≤ (Real.sqrt (2 * ((N.card : ℝ) + C_row)) * Real.sqrt (localEnergyB F N f)) * (Real.sqrt (2 * ((N.card : ℝ) + C_row)) * Real.sqrt (localEnergyB F N g)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ((N.card : ℝ) + C_row) * Real.sqrt (localEnergyB F N f) * Real.sqrt (localEnergyB F N g) := by
          linear_combination Real.sqrt (localEnergyB F N f) * Real.sqrt (localEnergyB F N g) * hsq
/-- **Filled Linear Commutator Hilbert–Schmidt Bound**: if each row of `K` has at most `m` nonzero entries,
`OpNormLe T C_T`, and every row of `T` has squared 2-norm `≤ C_row`, then `‖T K T‖_HS ≤ C_T √(m C_row) ‖K‖_HS`. -/
theorem commutator_T_AM_T_hsNorm_le {Port : Type*} [Fintype Port] [DecidableEq Port] (T K : Matrix Port Port ℂ) {C_T C_row : ℝ} {m : ℕ} (hCT : 0 ≤ C_T) (hCrow : 0 ≤ C_row)
    (hT_op : Traces.OpNormLe T C_T) (hrow : ∀ z : Port, ∑ j : Port, ‖T z j‖ ^ 2 ≤ C_row) (hsupp : ∀ i : Port, (Finset.univ.filter (fun z : Port => K i z ≠ 0)).card ≤ m) :
    Traces.hsNorm (T * K * T) ≤ C_T * Real.sqrt ((m : ℝ) * C_row) * Traces.hsNorm K := by
  have hKT_sq : Traces.hsNormSq (K * T) ≤ (m : ℝ) * C_row * Traces.hsNormSq K := by
    unfold Traces.hsNormSq
    calc ∑ i : Port, ∑ j : Port, ‖(K * T) i j‖ ^ 2
        ≤ ∑ i : Port, ∑ j : Port, (m : ℝ) * ∑ z : Port, ‖K i z‖ ^ 2 * ‖T z j‖ ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            let S_i := Finset.univ.filter (fun z : Port => K i z ≠ 0)
            have hsum_eq : (K * T) i j = ∑ z ∈ S_i, K i z * T z j := by
              rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ S_i)]; intro z _ hz
              have h0 : K i z = 0 := by by_contra h; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [h0]
            rw [hsum_eq]; have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S_i (fun z => K i z * T z j)) 2
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_i (fun _ => (1 : ℝ)) (fun z => ‖K i z * T z j‖)
            simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
            have hcs_rhs : ∑ z ∈ S_i, ‖K i z * T z j‖ ^ 2 = ∑ z ∈ S_i, ‖K i z‖ ^ 2 * ‖T z j‖ ^ 2 := Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow]
            rw [hcs_rhs] at hcs; have hm_le : (S_i.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsupp i
            have hsub : ∑ z ∈ S_i, ‖K i z‖ ^ 2 * ‖T z j‖ ^ 2 ≤ ∑ z : Port, ‖K i z‖ ^ 2 * ‖T z j‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_i) fun _ _ _ => by positivity
            exact htri.trans (hcs.trans (mul_le_mul hm_le hsub (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg m)))
      _ = (m : ℝ) * ∑ i : Port, ∑ z : Port, ‖K i z‖ ^ 2 * ∑ j : Port, ‖T z j‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (m : ℝ) * ∑ i : Port, ∑ z : Port, ‖K i z‖ ^ 2 * C_row := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hrow z) (sq_nonneg _)) (Nat.cast_nonneg m)
      _ = (m : ℝ) * C_row * ∑ i : Port, ∑ z : Port, ‖K i z‖ ^ 2 := by simp_rw [← Finset.sum_mul]; ring
  have hKT : Traces.hsNorm (K * T) ≤ Real.sqrt ((m : ℝ) * C_row) * Traces.hsNorm K := by
    rw [Traces.hsNorm, Traces.hsNorm, ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hKT_sq
  calc Traces.hsNorm (T * K * T) = Traces.hsNorm (T * (K * T)) := by rw [Matrix.mul_assoc]
    _ ≤ C_T * Traces.hsNorm (K * T) := Traces.hsNorm_mul_le_opNorm_mul_hsNorm hT_op
    _ ≤ C_T * (Real.sqrt ((m : ℝ) * C_row) * Traces.hsNorm K) := mul_le_mul_of_nonneg_left hKT hCT
    _ = C_T * Real.sqrt ((m : ℝ) * C_row) * Traces.hsNorm K := by ring
/-- **Filled Quadratic AM–GM Majorant**: `‖T_{iz} T_{z'j} T_{iv} T_{v'j}‖ ≤ (1/4) (F_{iz} + F_{iv}) (F_{jz'} + F_{jv'})`. -/
lemma filled_quad_amgm_majorant (a b c d : ℂ) : ‖a * b * c * d‖ ≤ (1 / 4 : ℝ) * (‖a‖ ^ 2 + ‖c‖ ^ 2) * (‖b‖ ^ 2 + ‖d‖ ^ 2) := by
  rw [norm_mul, norm_mul, norm_mul]; have h1 : 2 * (‖a‖ * ‖c‖) ≤ ‖a‖ ^ 2 + ‖c‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖c‖)]
  have h2 : 2 * (‖b‖ * ‖d‖) ≤ ‖b‖ ^ 2 + ‖d‖ ^ 2 := by nlinarith [sq_nonneg (‖b‖ - ‖d‖)]
  have hmul := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
/-- **Hölder Dual Potential Summation**: `∑_x a_x^{1/3} b_x^{2/3} ≤ (∑_x a_x)^{1/3} (∑_x b_x)^{2/3}` for
nonnegative `a, b`. -/
theorem holder_dual_potential_sum_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) : ∑ x : ι, (a x) ^ (1 / 3 : ℝ) * (b x) ^ (2 / 3 : ℝ) ≤
    (∑ x : ι, a x) ^ (1 / 3 : ℝ) * (∑ x : ι, b x) ^ (2 / 3 : ℝ) := by
  let A := ∑ x : ι, a x; let B := ∑ x : ι, b x; have hA_nn : 0 ≤ A := Finset.sum_nonneg fun x _ => ha x
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun x _ => hb x
  by_cases hA0 : A = 0
  · have ha0 : ∀ x, a x = 0 := fun x => (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => ha y)).mp hA0 x (Finset.mem_univ x)
    simp [ha0]
  by_cases hB0 : B = 0
  · have hb0 : ∀ x, b x = 0 := fun x => (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hb y)).mp hB0 x (Finset.mem_univ x)
    simp [hb0]
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0); have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  have hsum : ∑ x : ι, (a x / A) ^ (1 / 3 : ℝ) * (b x / B) ^ (2 / 3 : ℝ) ≤ 1 := by
    calc ∑ x : ι, (a x / A) ^ (1 / 3 : ℝ) * (b x / B) ^ (2 / 3 : ℝ)
        ≤ ∑ x : ι, ((1 / 3 : ℝ) * (a x / A) + (2 / 3 : ℝ) * (b x / B)) := Finset.sum_le_sum fun x _ =>
            Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num) (div_nonneg (ha x) hA_pos.le) (div_nonneg (hb x) hB_pos.le) (by norm_num)
      _ = (1 / 3 : ℝ) * (A / A) + (2 / 3 : ℝ) * (B / B) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
      _ = 1 := by rw [div_self hA_pos.ne', div_self hB_pos.ne']; norm_num
  have hmul := mul_le_mul_of_nonneg_right hsum (mul_nonneg (Real.rpow_nonneg hA_pos.le (1 / 3 : ℝ)) (Real.rpow_nonneg hB_pos.le (2 / 3 : ℝ)))
  rw [one_mul, Finset.sum_mul] at hmul
  have hlhs : ∑ x : ι, (a x / A) ^ (1 / 3 : ℝ) * (b x / B) ^ (2 / 3 : ℝ) * (A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ)) = ∑ x : ι, (a x) ^ (1 / 3 : ℝ) * (b x) ^ (2 / 3 : ℝ) :=
    Finset.sum_congr rfl fun x _ => by
      rw [Real.div_rpow (ha x) hA_pos.le, Real.div_rpow (hb x) hB_pos.le]; have h1 : A ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
      have h2 : B ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'; field_simp [h1, h2]
  rwa [hlhs] at hmul
/-- **Single-Step `J` and `L` Norm Bounds Without Probability Gains**: 1. Linear `J` block `diag(T_{:z}) * T
* diag(T_{z':})` has `OpNormLe (C₈ √C_max)`, 2. Rank-1 quadratic `J` block `(F_{iz} F_{jz'})` has `OpNormLe (√H₁ √H₂)`, 3. Fourth-sum
column product `‖T_{:z} · G_col‖₂ ≤ √(√H_T √H_G)`, 4. Pointwise column-test bound `‖T_{:z} · (α + v)‖₂ ≤ √C_max ‖α‖₂ +
√C_col v_∞`. -/
theorem single_step_J_and_L_norms {Port : Type*} [Fintype Port] [DecidableEq Port] (T : Matrix Port Port ℂ) (F : Matrix Port Port ℝ) (G_col α v : Port → ℂ) (z z' : Port)
    {C₈ C_max C_col H₁ H₂ H_T H_G v_inf : ℝ} (_hC₈ : 0 ≤ C₈) (hCmax : 0 ≤ C_max) (hCcol : 0 ≤ C_col) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hHT : 0 ≤ H_T) (_hHG : 0 ≤ H_G) (hv_inf : 0 ≤ v_inf) (hgram : Traces.OpNormLe (Matrix.diagonal (fun i => T i z) * T) C₈) (hmax : ∀ j : Port, ‖T z' j‖ ^ 2 ≤ C_max)
    (hmax_z : ∀ i : Port, ‖T i z‖ ^ 2 ≤ C_max) (hcol_z : ∑ i : Port, ‖T i z‖ ^ 2 ≤ C_col) (hF1 : ∑ i : Port, F i z ^ 2 ≤ H₁) (hF2 : ∑ j : Port, F j z' ^ 2 ≤ H₂)
    (hT4 : ∑ i : Port, ‖T i z‖ ^ 4 ≤ H_T) (hG4 : ∑ i : Port, ‖G_col i‖ ^ 4 ≤ H_G) (hv : ∀ i : Port, ‖v i‖ ≤ v_inf) :
    Traces.OpNormLe (Matrix.diagonal (fun i => T i z) * T * Matrix.diagonal (fun j => T z' j)) (C₈ * Real.sqrt C_max) ∧
    Traces.OpNormLe (Matrix.of fun i j : Port => ((F i z * F j z' : ℝ) : ℂ)) (Real.sqrt H₁ * Real.sqrt H₂) ∧
    Traces.vecNorm (fun i => T i z * G_col i) ≤ Real.sqrt (Real.sqrt H_T * Real.sqrt H_G) ∧ Traces.vecNorm (fun i => T i z * (α i + v i)) ≤
    Real.sqrt C_max * Traces.vecNorm α + Real.sqrt C_col * v_inf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Traces.opNormLe_mul hgram (Traces.opNormLe_diagonal _ (Real.sqrt_nonneg _) fun j => Real.le_sqrt_of_sq_le (hmax j))
  · rw [Traces.opNormLe_iff_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; intro u; rw [mul_pow, Real.sq_sqrt hH₁, Real.sq_sqrt hH₂]
    have hdot : ‖∑ j : Port, ((F j z' : ℝ) : ℂ) * u j‖ ^ 2 ≤ H₂ * Traces.vecNormSq u := by
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ (fun j => ((F j z' : ℝ) : ℂ) * u j)) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |F j z'|) (fun j => ‖u j‖)
      have h1 : ∑ j : Port, ‖((F j z' : ℝ) : ℂ) * u j‖ = ∑ j : Port, |F j z'| * ‖u j‖ :=
        Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ∑ j : Port, |F j z'| ^ 2 = ∑ j : Port, F j z' ^ 2 := Finset.sum_congr rfl fun _ _ => sq_abs _
      rw [h1] at htri; rw [h2] at hcs; exact htri.trans (hcs.trans (mul_le_mul_of_nonneg_right hF2 (Traces.vecNormSq_nonneg u)))
    unfold Traces.vecNormSq
    calc ∑ i : Port, ‖((Matrix.of fun a b => ((F a z * F b z' : ℝ) : ℂ)) *ᵥ u) i‖ ^ 2
        = (∑ i : Port, F i z ^ 2) * ‖∑ j : Port, ((F j z' : ℝ) : ℂ) * u j‖ ^ 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          have hrow : ((Matrix.of fun a b => ((F a z * F b z' : ℝ) : ℂ)) *ᵥ u) i = ((F i z : ℝ) : ℂ) * ∑ j : Port, ((F j z' : ℝ) : ℂ) * u j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Complex.ofReal_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hrow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ H₁ * (H₂ * Traces.vecNormSq u) := mul_le_mul hF1 hdot (sq_nonneg _) hH₁
      _ = H₁ * H₂ * Traces.vecNormSq u := by ring
  · rw [Traces.vecNorm]; refine Real.sqrt_le_sqrt ?_; have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖T i z‖ ^ 2) (fun i => ‖G_col i‖ ^ 2)
    have hlhs : Traces.vecNormSq (fun i => T i z * G_col i) = ∑ i : Port, ‖T i z‖ ^ 2 * ‖G_col i‖ ^ 2 := Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow]
    have h4 : ∀ (x : Port → ℂ), ∑ i : Port, (‖x i‖ ^ 2) ^ 2 = ∑ i : Port, ‖x i‖ ^ 4 := fun _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hlhs]; rw [h4, h4] at hcs; rw [← Real.sqrt_mul hHT]; exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul hT4 hG4 (Finset.sum_nonneg fun _ _ => by positivity) hHT))
  · have hsplit : (fun i => T i z * (α i + v i)) = (fun i => T i z * α i) + (fun i => T i z * v i) := by
      funext i; simp [mul_add]
    rw [hsplit]
    have h1 : Traces.vecNorm (fun i => T i z * α i) ≤ Real.sqrt C_max * Traces.vecNorm α := by
      rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_mul hCmax]; refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (hmax_z i) (sq_nonneg _)
    have h2 : Traces.vecNorm (fun i => T i z * v i) ≤ Real.sqrt C_col * v_inf := by
      rw [Traces.vecNorm, ← Real.sqrt_sq hv_inf, ← Real.sqrt_mul hCcol]; refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq
      calc ∑ i : Port, ‖T i z * v i‖ ^ 2
          ≤ ∑ i : Port, ‖T i z‖ ^ 2 * v_inf ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2) (sq_nonneg _)
        _ = (∑ i : Port, ‖T i z‖ ^ 2) * v_inf ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ C_col * v_inf ^ 2 := mul_le_mul_of_nonneg_right hcol_z (sq_nonneg _)
    exact (Traces.vecNorm_add_le _ _).trans (add_le_add h1 h2)
private lemma cInner_mulVec_adj {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    Traces.cInner x (A *ᵥ y) = Traces.cInner (Aᴴ *ᵥ x) y := by
  unfold Traces.cInner; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_apply, star_star]; ring
/-- **Variational Schur-Complement Energy Identity & Minimization**: for a Hermitian block matrix `D = [[D_VV,
D_VR], [D_VRᴴ, D_RR]]` with `D_VV` Hermitian PSD and right inverse `M` (`D_VV * M = 1`, `Mᴴ = M`), for ALL `f_V : V → ℂ` and `f_R : R →
ℂ`, `Re ⟨f_R, Schur_V(D) f_R⟩ ≤ Re ⟨(f_V, f_R), D (f_V, f_R)⟩`, with equality at `f_V = -M (D_VR f_R)`. -/
theorem dirichlet_schur_variational_le {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    (D_VV : Matrix V V ℂ) (D_VR : Matrix V R ℂ) (D_RR : Matrix R R ℂ) (M : Matrix V V ℂ) (_hVV_H : D_VVᴴ = D_VV) (hM : D_VV * M = 1) (hM_H : Mᴴ = M)
    (hPSD : ∀ u : V → ℂ, 0 ≤ (Traces.cInner u (D_VV *ᵥ u)).re) (f_V : V → ℂ) (f_R : R → ℂ) : let D := Matrix.fromBlocks D_VV D_VR D_VRᴴ D_RR
    let S := D_RR - D_VRᴴ * M * D_VR; let u := f_V + M *ᵥ (D_VR *ᵥ f_R)
    Traces.cInner (Sum.elim f_V f_R) (D *ᵥ Sum.elim f_V f_R) = Traces.cInner f_R (S *ᵥ f_R) + Traces.cInner u (D_VV *ᵥ u) ∧
    (Traces.cInner f_R (S *ᵥ f_R)).re ≤ (Traces.cInner (Sum.elim f_V f_R) (D *ᵥ Sum.elim f_V f_R)).re ∧
    (Traces.cInner (Sum.elim (-(M *ᵥ (D_VR *ᵥ f_R))) f_R) (D *ᵥ Sum.elim (-(M *ᵥ (D_VR *ᵥ f_R))) f_R)).re = (Traces.cInner f_R (S *ᵥ f_R)).re := by
  intro D S u
  have hD_elim : ∀ a : V → ℂ, Traces.cInner (Sum.elim a f_R) (D *ᵥ Sum.elim a f_R) = Traces.cInner a (D_VV *ᵥ a) + Traces.cInner a (D_VR *ᵥ f_R) +
        Traces.cInner (D_VR *ᵥ f_R) a + Traces.cInner f_R (D_RR *ᵥ f_R) := fun a => by
    unfold Traces.cInner; rw [Fintype.sum_sum_type]
    have hL : ∀ z : V, (D *ᵥ Sum.elim a f_R) (Sum.inl z) = (D_VV *ᵥ a) z + (D_VR *ᵥ f_R) z := fun z => by simp [D, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hR : ∀ i : R, (D *ᵥ Sum.elim a f_R) (Sum.inr i) = (D_VRᴴ *ᵥ a) i + (D_RR *ᵥ f_R) i := fun i => by simp [D, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp_rw [Sum.elim_inl, Sum.elim_inr, hL, hR, mul_add, Finset.sum_add_distrib]
    have hcross : ∑ i : R, star (f_R i) * (D_VRᴴ *ᵥ a) i = Traces.cInner (D_VR *ᵥ f_R) a := by
      change Traces.cInner f_R (D_VRᴴ *ᵥ a) = _; rw [cInner_mulVec_adj, Matrix.conjTranspose_conjTranspose]
    rw [hcross]; unfold Traces.cInner; ring
  have hquad_u : ∀ a : V → ℂ, let w := a + M *ᵥ (D_VR *ᵥ f_R)
      Traces.cInner w (D_VV *ᵥ w) = Traces.cInner a (D_VV *ᵥ a) + Traces.cInner a (D_VR *ᵥ f_R) +
        Traces.cInner (D_VR *ᵥ f_R) a + Traces.cInner f_R ((D_VRᴴ * M * D_VR) *ᵥ f_R) := fun a => by
    intro w; have hlin : D_VV *ᵥ w = D_VV *ᵥ a + D_VR *ᵥ f_R := by dsimp only [w]; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
    have hsplit : Traces.cInner w (D_VV *ᵥ w) = Traces.cInner a (D_VV *ᵥ a) + Traces.cInner a (D_VR *ᵥ f_R) + Traces.cInner (M *ᵥ (D_VR *ᵥ f_R)) (D_VV *ᵥ a) +
        Traces.cInner (M *ᵥ (D_VR *ᵥ f_R)) (D_VR *ᵥ f_R) := by
      rw [hlin]; unfold Traces.cInner w; simp only [Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]; ring
    have ht3 : Traces.cInner (M *ᵥ (D_VR *ᵥ f_R)) (D_VV *ᵥ a) = Traces.cInner (D_VR *ᵥ f_R) a := by
      have hM_left : M * D_VV = 1 := by
        have hinv : D_VV⁻¹ = M := Matrix.inv_eq_right_inv hM; rw [← hinv]; exact Matrix.nonsing_inv_mul D_VV (Matrix.isUnit_det_of_right_inverse hM)
      rw [← hM_H, ← cInner_mulVec_adj, Matrix.mulVec_mulVec, hM_left, Matrix.one_mulVec]
    have ht4 : Traces.cInner (M *ᵥ (D_VR *ᵥ f_R)) (D_VR *ᵥ f_R) = Traces.cInner f_R ((D_VRᴴ * M * D_VR) *ᵥ f_R) := by
      calc Traces.cInner (M *ᵥ (D_VR *ᵥ f_R)) (D_VR *ᵥ f_R)
          = Traces.cInner (Mᴴ *ᵥ (D_VR *ᵥ f_R)) (D_VR *ᵥ f_R) := by rw [hM_H]
        _ = Traces.cInner (D_VR *ᵥ f_R) (M *ᵥ (D_VR *ᵥ f_R)) := (cInner_mulVec_adj M _ _).symm
        _ = Traces.cInner ((D_VRᴴ)ᴴ *ᵥ f_R) ((M * D_VR) *ᵥ f_R) := by rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
        _ = Traces.cInner f_R (D_VRᴴ *ᵥ ((M * D_VR) *ᵥ f_R)) := (cInner_mulVec_adj D_VRᴴ _ _).symm
        _ = Traces.cInner f_R ((D_VRᴴ * M * D_VR) *ᵥ f_R) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hsplit, ht3, ht4]
  have hid : ∀ a : V → ℂ, Traces.cInner (Sum.elim a f_R) (D *ᵥ Sum.elim a f_R) =
        Traces.cInner f_R (S *ᵥ f_R) + Traces.cInner (a + M *ᵥ (D_VR *ᵥ f_R)) (D_VV *ᵥ (a + M *ᵥ (D_VR *ᵥ f_R))) := fun a => by
    have hS : Traces.cInner f_R (S *ᵥ f_R) = Traces.cInner f_R (D_RR *ᵥ f_R) - Traces.cInner f_R ((D_VRᴴ * M * D_VR) *ᵥ f_R) := by
      dsimp only [S]; unfold Traces.cInner; simp only [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hD_elim a, hquad_u a, hS]; ring
  have h1 := hid f_V
  have h2 : (Traces.cInner f_R (S *ᵥ f_R)).re ≤ (Traces.cInner (Sum.elim f_V f_R) (D *ᵥ Sum.elim f_V f_R)).re := by rw [h1, Complex.add_re]; linarith [hPSD u]
  have h3 := congrArg Complex.re (hid (-(M *ᵥ (D_VR *ᵥ f_R)))); have hzero : -(M *ᵥ (D_VR *ᵥ f_R)) + M *ᵥ (D_VR *ᵥ f_R) = 0 := neg_add_cancel _
  rw [hzero, Matrix.mulVec_zero] at h3; have hcz : Traces.cInner (0 : V → ℂ) 0 = 0 := by simp [Traces.cInner]
  rw [hcz, add_zero] at h3; exact ⟨h1, h2, h3⟩
/-- **Comparison Form `(A)` Preservation & Perturbation Drift**: if `D' = S + L` on survivors `R`, the reference
comparison form `E_ref` satisfies `E_ref f ≤ Re ⟨f, S f⟩`, `|Re ⟨f, L f⟩| ≤ δ_L E_ref f` (`0 ≤ δ_L < 1`), and `|⟨z, f⟩|² ≤ Q_old E_ref
f` for all `f`, then: 1. Coercivity persists: `(1 - δ_L) E_ref f ≤ Re ⟨f, D' f⟩`, 2. Dual inverse energy propagates: whenever `D' *ᵥ f
= z`, `Re ⟨f, z⟩ ≤ (1 - δ_L)⁻¹ Q_old`. -/
theorem comparison_form_A_drift_le {R : Type*} [Fintype R] (S L : Matrix R R ℂ) (E_ref : (R → ℂ) → ℝ) (z : R → ℂ) {δ_L Q_old : ℝ} (hδ1 : δ_L < 1) (hQ0 : 0 ≤ Q_old)
    (hE_nn : ∀ f, 0 ≤ E_ref f) (hS_dom : ∀ f, E_ref f ≤ (Traces.cInner f (S *ᵥ f)).re) (hL_bd : ∀ f, |(Traces.cInner f (L *ᵥ f)).re| ≤ δ_L * E_ref f)
    (hA_old : ∀ f, ‖Traces.cInner z f‖ ^ 2 ≤ Q_old * E_ref f) : (∀ f, (1 - δ_L) * E_ref f ≤ (Traces.cInner f ((S + L) *ᵥ f)).re) ∧
    (∀ f, (S + L) *ᵥ f = z → (Traces.cInner f z).re ≤ (1 - δ_L)⁻¹ * Q_old) := by
  have hcoerc : ∀ f, (1 - δ_L) * E_ref f ≤ (Traces.cInner f ((S + L) *ᵥ f)).re := fun f => by
    have hadd : Traces.cInner f ((S + L) *ᵥ f) = Traces.cInner f (S *ᵥ f) + Traces.cInner f (L *ᵥ f) := by
      unfold Traces.cInner; simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hadd, Complex.add_re]; have hL := (abs_le.mp (hL_bd f)).1; linarith [hS_dom f]
  refine ⟨hcoerc, fun f hf => ?_⟩; have h1m_pos : 0 < 1 - δ_L := sub_pos.mpr hδ1
  have hval_nn : 0 ≤ (Traces.cInner f z).re := by rw [← hf]; exact (mul_nonneg h1m_pos.le (hE_nn f)).trans (hcoerc f)
  have hE_le : E_ref f ≤ (1 - δ_L)⁻¹ * (Traces.cInner f z).re := by rw [← hf, le_inv_mul_iff₀ h1m_pos]; exact hcoerc f
  have hre_sq : ((Traces.cInner f z).re) ^ 2 ≤ ‖Traces.cInner z f‖ ^ 2 := by
    have hconj : Traces.cInner f z = star (Traces.cInner z f) := by unfold Traces.cInner; simp only [star_sum, star_mul, star_star]
    rw [hconj, Complex.star_def, Complex.conj_re]
    calc ((Traces.cInner z f).re) ^ 2 = |(Traces.cInner z f).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖Traces.cInner z f‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hsq : ((Traces.cInner f z).re) ^ 2 ≤ ((1 - δ_L)⁻¹ * Q_old) * (Traces.cInner f z).re := by
    calc ((Traces.cInner f z).re) ^ 2 ≤ ‖Traces.cInner z f‖ ^ 2 := hre_sq
      _ ≤ Q_old * E_ref f := hA_old f
      _ ≤ Q_old * ((1 - δ_L)⁻¹ * (Traces.cInner f z).re) := mul_le_mul_of_nonneg_left hE_le hQ0
      _ = ((1 - δ_L)⁻¹ * Q_old) * (Traces.cInner f z).re := by ring
  by_cases h0 : (Traces.cInner f z).re = 0
  · rw [h0]; positivity
  · have hpos : 0 < (Traces.cInner f z).re := lt_of_le_of_ne hval_nn (Ne.symm h0); nlinarith
/-- **Shifted-Ball Propagation Under Survivor Record `J` & Future Conversion**: combining
`Replay.schurElim_shifted_ball_invariance` and `Replay.schurElim_record_pullback` with `OpNormLe J δ_J`: 1. `‖(I + K)/2‖ ≤ ρ₁ ≤ 1` and
`K' = SchurElim(K) + J` imply `‖(I + K')/2‖ ≤ ρ₁ + δ_J / 2`, 2. Under future diagonal conversion `D_S` (`OpNormLe D_S C_D`), the
pulled-back record satisfies `D_S * K' * D_S = SchurElim(D_S-converted K) + D_S * J * D_S` with `OpNormLe (D_S * J * D_S) (C_D² δ_J)`. -/
theorem shifted_ball_J_propagation {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (K_VV : Matrix V V ℂ) (K_VS : Matrix V S ℂ) (K_SV : Matrix S V ℂ) (K_SS : Matrix S S ℂ) (P : Matrix V V ℂ) (hP : (1 - K_VV) * P = 1)
    (J D_S : Matrix S S ℂ) {ρ₁ δ_J C_D : ℝ} (hρ0 : 0 ≤ ρ₁) (hρ1 : ρ₁ ≤ 1) (hδJ : 0 ≤ δ_J) (_hCD : 0 ≤ C_D)
    (hB : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + Matrix.fromBlocks K_VV K_VS K_SV K_SS)) ρ₁) (hJ : Traces.OpNormLe J δ_J) (hDS : Traces.OpNormLe D_S C_D) :
    let K' := Replay.schurElim P K_VS K_SV K_SS + J; Traces.OpNormLe (((1 : ℂ) / 2) • (1 + K')) (ρ₁ + δ_J / 2) ∧
    D_S * K' * D_S = Replay.schurElim P (K_VS * D_S) (D_S * K_SV) (D_S * K_SS * D_S) + D_S * J * D_S ∧
    Traces.OpNormLe (D_S * J * D_S) (C_D ^ 2 * δ_J) := by
  intro K'
  have hschur : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + Replay.schurElim P K_VS K_SV K_SS)) ρ₁ := by
    rw [Traces.opNormLe_iff_sq _ hρ0]; exact Replay.schurElim_shifted_ball_invariance K_VV K_VS K_SV K_SS P hP hρ0 hρ1 ((Traces.opNormLe_iff_sq _ hρ0).mp hB)
  have hJhalf : Traces.OpNormLe (((1 : ℂ) / 2) • J) (δ_J / 2) := by
    rw [Traces.opNormLe_iff_sq _ (by positivity)]; intro v; have hsm : (((1 : ℂ) / 2) • J) *ᵥ v = ((1 : ℂ) / 2) • (J *ᵥ v) := Matrix.smul_mulVec _ _ _; rw [hsm]
    have hvn : Traces.vecNormSq (((1 : ℂ) / 2) • (J *ᵥ v)) = (1 / 4 : ℝ) * Traces.vecNormSq (J *ᵥ v) := by
      unfold Traces.vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; have : ‖(1 : ℂ) / 2‖ = 1 / 2 := by norm_num
      rw [this]; ring
    rw [hvn]; have hJv := (Traces.opNormLe_iff_sq J hδJ).mp hJ v; linarith [show (δ_J / 2) ^ 2 = (1 / 4 : ℝ) * δ_J ^ 2 by ring]
  have hadd_eq : ((1 : ℂ) / 2) • (1 + K') = ((1 : ℂ) / 2) • (1 + Replay.schurElim P K_VS K_SV K_SS) + ((1 : ℂ) / 2) • J := by dsimp only [K']; rw [← add_assoc, smul_add]
  have hDJD : Traces.OpNormLe (D_S * J * D_S) (C_D ^ 2 * δ_J) := by
    have h := Traces.opNormLe_mul (Traces.opNormLe_mul hDS hJ) hDS; rwa [show C_D * δ_J * C_D = C_D ^ 2 * δ_J by ring] at h
  refine ⟨?_, Replay.schurElim_record_pullback D_S P K_VS K_SV K_SS J, hDJD⟩; rw [hadd_eq]; exact Traces.opNormLe_add hschur hJhalf

end DeletionCorrectionsAndPropagation
end
end Anderson3D.TrialUpdates
