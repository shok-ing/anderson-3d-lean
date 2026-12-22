import Anderson3D.DiffuSemi
import Anderson3D.DiffuFinal

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: bounds of the measurement kernels of one record

Row and column sums of `F`, `B`, `C`, `B'`, `C'` are bounded by a constant that depends on `c`, `C` and the number of
shapes; `F p` is close to `p`, so `F` has norm at most `1 + e`.
-/

namespace Anderson3D.Diffu

open Set Filter Topology Anderson3D Anderson3D.Operator AndersonTools
open scoped BigOperators Matrix

noncomputable section

/-- A record with a Green matrix carried by the active set. -/
structure KRec {L : ℕ} [NeZero L] (r : StageRec L) (T c C e : ℝ) : Prop where
  fin : FinRec r T c C e c
  suppg : ∀ x, x ∉ r.D → ∀ y, r.g x y = 0 ∧ r.g y x = 0

/-- Bound of `∑_l t |g_xl|²`. -/
def G2 (c C : ℝ) : ℝ := 2 * (C / c) ^ 2 / c / c

/-- Common bound of the row and column sums, for `k` shapes. -/
def KK (c C : ℝ) (k : ℕ) : ℝ := (C ^ 2 + 4 * C + 16) * (k + 1) * G2 c C

variable {L : ℕ} [NeZero L] {r : StageRec L} {T c C e : ℝ}

lemma sum_two {ι : Type*} (s : Finset ι) (f g : ι → ℝ) : ∑ i ∈ s, (2 * f i + 2 * g i) = 2 * ∑ i ∈ s, f i + 2 * ∑ i ∈ s, g i := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

lemma mulVec_row (r : StageRec L) (o : Shape) (i l : Torus3D L) : (r.g *ᵥ r.row o i) l =
    if i ∈ r.D ∧ i + projTorus L o.1 ∈ r.D then r.g l i + coef o.2 * r.g l (i + projTorus L o.1) else 0 := by
  rw [StageRec.row]
  split_ifs
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [Matrix.mulVec_single]
  · rw [Matrix.mulVec_zero]; rfl

lemma row_dot (r : StageRec L) (o : Shape) (i : Torus3D L) (f : Torus3D L → ℂ) : r.row o i ⬝ᵥ f =
    if i ∈ r.D ∧ i + projTorus L o.1 ∈ r.D then f i + coef o.2 * f (i + projTorus L o.1) else 0 := by
  rw [StageRec.row]
  split_ifs
  · rw [add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, smul_eq_mul]
  · rw [zero_dotProduct]

lemma norm_coef (c : Bool) : ‖coef c‖ = 1 := by cases c <;> simp [coef]

lemma ite_sq_le {P : Prop} [Decidable P] (a b z : ℂ) (hz : ‖z‖ = 1) : ‖if P then a + z * b else 0‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  split_ifs
  · refine (norm_sq_two _ _).trans (le_of_eq ?_)
    rw [norm_mul, hz, one_mul]
  · simp; positivity

namespace KRec

variable (h : KRec r T c C e)
include h

lemma G2_nonneg : 0 ≤ G2 c C := by have := h.fin.c0; unfold G2; positivity

lemma im_le (x : Torus3D L) : (r.g x x).im ≤ 2 * (C / c) ^ 2 / c := by
  have hc := h.fin.c0
  by_cases hx : x ∈ r.D
  · have h1 := (abs_le.1 (h.fin.reset x)).2
    obtain ⟨p1, p2⟩ := h.fin.p_bounds hx
    obtain ⟨-, -, h3, -⟩ := h.fin.bounds x hx
    have hp := h.fin.p_nonneg x
    have h4 : r.p x ^ 2 ≤ (C / c) ^ 2 := pow_le_pow_left₀ hp p2 2
    have h5 : r.d x * (r.g x x).im ≤ 2 * (C / c) ^ 2 := by nlinarith [h.fin.e1, sq_nonneg (r.p x), h.fin.e0]
    rw [le_div_iff₀ hc]
    by_cases h6 : 0 ≤ (r.g x x).im
    · nlinarith
    · have : 0 ≤ (C / c) ^ 2 := sq_nonneg _
      nlinarith
  · rw [(h.suppg x hx x).1]; simp; positivity

lemma sum_g (x : Torus3D L) : ∑ l, T * ‖r.g x l‖ ^ 2 ≤ G2 c C := by
  have hc := h.fin.c0
  have h1 := h.im_le x
  rw [h.fin.ward] at h1
  rw [G2, le_div_iff₀ hc]
  refine le_trans ?_ h1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hl : l ∈ r.D
  · have h3 := (h.fin.bounds l hl).2.2.1
    have h4 : 0 ≤ T * ‖r.g x l‖ ^ 2 := mul_nonneg h.fin.T0.le (sq_nonneg _)
    nlinarith
  · rw [(h.suppg l hl x).2, (h.fin.supp l hl).2]; simp

lemma g_symm (x y : Torus3D L) : r.g x y = r.g y x := by
  conv_lhs => rw [← h.fin.symm]
  rfl

lemma sum_g' (x : Torus3D L) : ∑ l, T * ‖r.g l x‖ ^ 2 ≤ G2 c C := by simpa only [h.g_symm _ x] using h.sum_g x

lemma a_nonneg (x : Torus3D L) : 0 ≤ r.a x := by
  by_cases hx : x ∈ r.D
  · exact h.fin.c0.le.trans (h.fin.bounds x hx).1
  · rw [(h.fin.supp x hx).1]

lemma a_le (x : Torus3D L) : r.a x ≤ C := by
  by_cases hx : x ∈ r.D
  · exact (h.fin.bounds x hx).2.1
  · rw [(h.fin.supp x hx).1]; exact h.fin.C0.le

lemma F_nonneg (x y : Torus3D L) : 0 ≤ r.F T x y := by
  have := h.a_nonneg x; have := h.a_nonneg y; have := h.fin.T0; unfold StageRec.F; positivity

lemma F_symm : (r.F T)ᵀ = r.F T := by
  ext x y; rw [Matrix.transpose_apply, StageRec.F, StageRec.F, h.g_symm y x]; ring

lemma KK_le {a : ℝ} (k : ℕ) (ha : a ≤ (C ^ 2 + 4 * C + 16) * (k + 1)) : a * G2 c C ≤ KK c C k :=
  mul_le_mul_of_nonneg_right ha h.G2_nonneg

lemma KK_nonneg (k : ℕ) : 0 ≤ KK c C k := by
  have := h.G2_nonneg; have := h.fin.C0; unfold KK; positivity

lemma supF (k : ℕ) : SupB (toC (r.F T)) (KK c C k) := by
  refine ⟨h.KK_nonneg k, fun x => ?_⟩
  have hC := h.fin.C0
  have h1 : ∀ y, ‖toC (r.F T) x y‖ ≤ C ^ 2 * (T * ‖r.g x y‖ ^ 2) := fun y => by
    rw [toC, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (h.F_nonneg x y), StageRec.F]
    have h2 : r.a x * r.a y ≤ C ^ 2 := by rw [sq]; exact mul_le_mul (h.a_le x) (h.a_le y) (h.a_nonneg y) hC.le
    have h3 : 0 ≤ T * ‖r.g x y‖ ^ 2 := mul_nonneg h.fin.T0.le (sq_nonneg _)
    calc _ = r.a x * r.a y * (T * ‖r.g x y‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h.sum_g x) (sq_nonneg _)).trans (h.KK_le k ?_)
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) this, mul_nonneg hC.le this]

lemma toC_mulVec {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (f : β → ℂ) (x : α) : (toC M *ᵥ f) x = rapp M f x := rfl

/-- `F p` is close to `p`. -/
lemma F_p (x : Torus3D L) : |∑ y, r.F T x y * r.p y - r.p x| ≤ e * r.p x := by
  by_cases hx : x ∈ r.D
  · have ha : 0 < r.a x := h.fin.c0.trans_le (h.fin.bounds x hx).1
    have hp : 0 < r.p x := (div_pos h.fin.c0 h.fin.C0).trans_le (h.fin.p_bounds hx).1
    have h1 : ∑ y, r.F T x y * r.p y = r.a x * (r.g x x).im := by
      rw [h.fin.ward, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ r.D
      · have : 0 < r.a y := h.fin.c0.trans_le (h.fin.bounds y hy).1
        rw [StageRec.F, StageRec.p]; field_simp
      · rw [StageRec.p, StageRec.F, (h.fin.supp y hy).2, (h.fin.supp y hy).1]; simp
    have h2 := h.fin.reset x
    have h3 : r.d x * (r.g x x).im - r.p x ^ 2 = r.p x * (r.a x * (r.g x x).im - r.p x) := by
      rw [StageRec.p]; field_simp
    rw [h3, abs_mul, abs_of_pos hp] at h2
    rw [h1]
    have : r.p x * |r.a x * (r.g x x).im - r.p x| ≤ r.p x * (e * r.p x) := by nlinarith
    exact le_of_mul_le_mul_left this hp
  · have h1 : ∑ y, r.F T x y * r.p y = 0 := Finset.sum_eq_zero fun y _ => by rw [StageRec.F, (h.fin.supp x hx).1]; ring
    rw [h1, h.fin.p_zero hx]; simp

lemma opF : OpB L (toC (r.F T)) (1 + e) := by
  have he := h.fin.e0
  have h1 : ∀ x, ∑ y, ‖toC (r.F T) x y‖ * r.p y ≤ (1 + e) * r.p x := fun x => by
    have h2 := (abs_le.1 (h.F_p x)).2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (show ∑ y, r.F T x y * r.p y ≤ _ by linarith)
    rw [toC, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (h.F_nonneg x y)]
  have := schur (L := L) (M := toC (r.F T)) (p := r.p) (q := r.p) (a := 1 + e) (b := 1 + e) h.fin.p_nonneg (by linarith) (by linarith)
    (fun x y h0 => ?_) h1 (fun y => ?_)
  · rwa [Real.sqrt_mul_self (by linarith)] at this
  · by_cases hy : y ∈ r.D
    · exact absurd h0 ((div_pos h.fin.c0 h.fin.C0).trans_le (h.fin.p_bounds hy).1).ne'
    · rw [toC, Matrix.map_apply, StageRec.F, (h.fin.supp y hy).1]; simp
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (h1 y)
    rw [toC, Matrix.map_apply, Matrix.map_apply, ← h.F_symm, Matrix.transpose_apply, h.F_symm]

section shapes

variable {k : ℕ} (sh : Fin k → Shape)

/-- Rows of the block before the diagonal factor. -/
lemma sum_label (l : Torus3D L) : ∑ m : Torus3D L × Fin k, T * ‖(r.g *ᵥ r.row (sh m.2) m.1) l‖ ^ 2 ≤ 4 * k * G2 c C := by
  have hT := h.fin.T0.le
  rw [Fintype.sum_prod_type_right]
  have h1 : ∀ o : Fin k, ∑ i, T * ‖(r.g *ᵥ r.row (sh o) i) l‖ ^ 2 ≤ 4 * G2 c C := fun o => by
    have h2 : ∀ i, T * ‖(r.g *ᵥ r.row (sh o) i) l‖ ^ 2 ≤ 2 * (T * ‖r.g l i‖ ^ 2) + 2 * (T * ‖r.g l (i + projTorus L (sh o).1)‖ ^ 2) := fun i => by
      rw [mulVec_row]
      have := mul_le_mul_of_nonneg_left (ite_sq_le (P := i ∈ r.D ∧ i + projTorus L (sh o).1 ∈ r.D) (r.g l i) (r.g l (i + projTorus L (sh o).1)) _ (norm_coef (sh o).2)) hT
      linarith
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    rw [sum_two]
    have e : ∑ i, T * ‖r.g l (i + projTorus L (sh o).1)‖ ^ 2 = ∑ i, T * ‖r.g l i‖ ^ 2 := Equiv.sum_comp (Equiv.addRight (projTorus L (sh o).1)) fun i => T * ‖r.g l i‖ ^ 2
    rw [e]
    linarith [h.sum_g l]
  refine (Finset.sum_le_sum fun o _ => h1 o).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma sum_site (m : Torus3D L × Fin k) : ∑ l, T * ‖(r.g *ᵥ r.row (sh m.2) m.1) l‖ ^ 2 ≤ 4 * G2 c C := by
  have hT := h.fin.T0.le
  have h2 : ∀ l, T * ‖(r.g *ᵥ r.row (sh m.2) m.1) l‖ ^ 2 ≤ 2 * (T * ‖r.g l m.1‖ ^ 2) + 2 * (T * ‖r.g l (m.1 + projTorus L (sh m.2).1)‖ ^ 2) := fun l => by
    rw [mulVec_row]
    have := mul_le_mul_of_nonneg_left (ite_sq_le (P := m.1 ∈ r.D ∧ m.1 + projTorus L (sh m.2).1 ∈ r.D) (r.g l m.1) (r.g l (m.1 + projTorus L (sh m.2).1)) _ (norm_coef (sh m.2).2)) hT
    linarith
  refine (Finset.sum_le_sum fun l _ => h2 l).trans ?_
  rw [sum_two]
  linarith [h.sum_g' m.1, h.sum_g' (m.1 + projTorus L (sh m.2).1)]

lemma B_nonneg (l : Torus3D L) (m : Torus3D L × Fin k) : 0 ≤ r.B sh T l m := by
  have := h.a_nonneg l; have := h.fin.T0; unfold StageRec.B; positivity

lemma normB (l : Torus3D L) (m : Torus3D L × Fin k) : ‖r.B' sh T l m‖ = r.B sh T l m := by
  rw [StageRec.B', StageRec.B, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h.fin.T0.le,
    Real.norm_of_nonneg (h.a_nonneg l)]

lemma B_le (l : Torus3D L) (m : Torus3D L × Fin k) : r.B sh T l m ≤ C * (T * ‖(r.g *ᵥ r.row (sh m.2) m.1) l‖ ^ 2) := by
  have h3 : 0 ≤ T * ‖(r.g *ᵥ r.row (sh m.2) m.1) l‖ ^ 2 := mul_nonneg h.fin.T0.le (sq_nonneg _)
  calc _ = r.a l * (T * ‖(r.g *ᵥ r.row (sh m.2) m.1) l‖ ^ 2) := by rw [StageRec.B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.a_le l) h3

lemma supB' : SupB (r.B' sh T) (KK c C k) ∧ SupB (r.B' sh T)ᵀ (KK c C k) := by
  have hC := h.fin.C0
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨⟨h.KK_nonneg k, fun l => ?_⟩, ⟨h.KK_nonneg k, fun m => ?_⟩⟩
  · refine (Finset.sum_le_sum fun m _ => (h.normB sh l m).le.trans (h.B_le sh l m)).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (h.sum_label sh l) hC.le).trans ?_
    rw [← mul_assoc]
    refine h.KK_le k ?_
    nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) hk, mul_nonneg hC.le hk]
  · refine (Finset.sum_le_sum fun l _ => (h.normB sh l m).le.trans (h.B_le sh l m)).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (h.sum_site sh m) hC.le).trans ?_
    rw [← mul_assoc]
    refine h.KK_le k ?_
    nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) hk, mul_nonneg hC.le hk]

lemma supB : SupB (toC (r.B sh T)) (KK c C k) ∧ SupB (toC (r.B sh T))ᵀ (KK c C k) := by
  have e : ∀ l m, ‖toC (r.B sh T) l m‖ = ‖r.B' sh T l m‖ := fun l m => by
    rw [h.normB, toC, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (h.B_nonneg sh l m)]
  obtain ⟨h1, h2⟩ := h.supB' sh
  exact ⟨⟨h1.1, fun l => (le_of_eq (Finset.sum_congr rfl fun m _ => e l m)).trans (h1.2 l)⟩,
    ⟨h2.1, fun m => (le_of_eq (Finset.sum_congr rfl fun l _ => e l m)).trans (h2.2 m)⟩⟩

lemma C_symm (m m' : Torus3D L × Fin k) : r.row (sh m.2) m.1 ⬝ᵥ (r.g *ᵥ r.row (sh m'.2) m'.1) = r.row (sh m'.2) m'.1 ⬝ᵥ (r.g *ᵥ r.row (sh m.2) m.1) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.fin.symm, dotProduct_comm]

lemma supC' : SupB (r.C' sh T) (KK c C k) ∧ SupB (r.C' sh T)ᵀ (KK c C k) := by
  have hT := h.fin.T0.le
  have hC := h.fin.C0
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0 : ∀ m m', ‖r.C' sh T m m'‖ ≤ 2 * (T * ‖(r.g *ᵥ r.row (sh m'.2) m'.1) m.1‖ ^ 2) +
      2 * (T * ‖(r.g *ᵥ r.row (sh m'.2) m'.1) (m.1 + projTorus L (sh m.2).1)‖ ^ 2) := fun m m' => by
    rw [StageRec.C', norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT, row_dot]
    have := mul_le_mul_of_nonneg_left (ite_sq_le (P := m.1 ∈ r.D ∧ m.1 + projTorus L (sh m.2).1 ∈ r.D) ((r.g *ᵥ r.row (sh m'.2) m'.1) m.1)
      ((r.g *ᵥ r.row (sh m'.2) m'.1) (m.1 + projTorus L (sh m.2).1)) _ (norm_coef (sh m.2).2)) hT
    linarith
  have h1 : ∀ m, ∑ m', ‖r.C' sh T m m'‖ ≤ KK c C k := fun m => by
    refine (Finset.sum_le_sum fun m' _ => h0 m m').trans ?_
    rw [sum_two]
    refine le_trans ?_ (h.KK_le (a := 16 * k) k ?_)
    · linarith [h.sum_label sh m.1, h.sum_label sh (m.1 + projTorus L (sh m.2).1)]
    · nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) hk, mul_nonneg hC.le hk]
  refine ⟨⟨h.KK_nonneg k, h1⟩, ⟨h.KK_nonneg k, fun m => (le_of_eq (Finset.sum_congr rfl fun m' _ => ?_)).trans (h1 m)⟩⟩
  rw [Matrix.transpose_apply, StageRec.C', StageRec.C', h.C_symm sh m' m]

lemma supC : SupB (toC (r.C sh T)) (KK c C k) ∧ SupB (toC (r.C sh T))ᵀ (KK c C k) := by
  have e : ∀ l m, ‖toC (r.C sh T) l m‖ = ‖r.C' sh T l m‖ := fun l m => by
    have hT := h.fin.T0.le
    rw [toC, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (by unfold StageRec.C; positivity), StageRec.C, StageRec.C', norm_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hT]
  obtain ⟨h1, h2⟩ := h.supC' sh
  exact ⟨⟨h1.1, fun l => (le_of_eq (Finset.sum_congr rfl fun m _ => e l m)).trans (h1.2 l)⟩,
    ⟨h2.1, fun m => (le_of_eq (Finset.sum_congr rfl fun l _ => e l m)).trans (h2.2 m)⟩⟩

lemma opBs : OpB L (toC (r.B sh T)) (KK c C k) ∧ OpB L (toC (r.B sh T))ᵀ (KK c C k) := by
  obtain ⟨h1, h2⟩ := h.supB sh
  exact ⟨OpB.of_sup h1 h2, OpB.of_sup h2 (by rwa [Matrix.transpose_transpose])⟩

lemma opB' : OpB L (r.B' sh T) (KK c C k) ∧ OpB L (r.B' sh T)ᵀ (KK c C k) := by
  obtain ⟨h1, h2⟩ := h.supB' sh
  exact ⟨OpB.of_sup h1 h2, OpB.of_sup h2 (by rwa [Matrix.transpose_transpose])⟩

lemma opCs : OpB L (toC (r.C sh T)) (KK c C k) := by
  obtain ⟨h1, h2⟩ := h.supC sh
  exact OpB.of_sup h1 h2

end shapes

end KRec

end

end Anderson3D.Diffu
