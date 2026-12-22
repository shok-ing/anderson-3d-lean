import Anderson3D.DiffuKer

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: one stage of the recursions of the measurement kernels

From the recursions with `T = q (1 - w F)⁻¹` to recursions with the new kernel `F'`, and the propagation of the three
comparisons `B_j ≈ (α + (1-α) F_j) B_s`, `C_j ≈ α C_s + (1-α) B_sᵀ B_j` through one stage.
-/

namespace Anderson3D.Diffu

open Set Filter Topology Anderson3D Anderson3D.Operator AndersonTools
open scoped BigOperators Matrix

noncomputable section

section toC

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma toC_mul (A : Matrix α β ℝ) (B : Matrix β γ ℝ) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

lemma toC_add (A B : Matrix α β ℝ) : toC (A + B) = toC A + toC B := by ext i j; simp [toC]

lemma toC_sub (A B : Matrix α β ℝ) : toC (A - B) = toC A - toC B := by ext i j; simp [toC]

lemma toC_smul (c : ℝ) (A : Matrix α β ℝ) : toC (c • A) = (c : ℂ) • toC A := by ext i j; simp [toC]

lemma toC_transpose (A : Matrix α β ℝ) : toC Aᵀ = (toC A)ᵀ := rfl

lemma toC_one [DecidableEq α] : toC (1 : Matrix α α ℝ) = 1 := by ext i j; simp [toC, Matrix.one_apply, apply_ite]

end toC

variable {L : ℕ} [NeZero L]

lemma nrm_eq_zero {α : Type*} [Fintype α] {f : α → ℂ} (h : nrm L f = 0) : f = 0 := by
  rw [nrm_eq] at h
  have hN : (0 : ℝ) < √(((L : ℝ) ^ 3)⁻¹) := by have := NeZero.pos L; positivity
  have h1 := (mul_eq_zero.1 h).resolve_left hN.ne'
  rw [norm_eq_zero] at h1
  exact congrArg WithLp.ofLp h1

/-- A small perturbation of the identity is invertible, with a bound of the inverse. -/
lemma inv_of_small {A : Matrix (Torus3D L) (Torus3D L) ℂ} {a : ℝ} (hA : OpB L A a) (ha : a < 1) :
    IsUnit (1 - A).det ∧ OpB L (1 - A)⁻¹ (1 - a)⁻¹ := by
  have key : ∀ v, (1 - a) * nrm L v ≤ nrm L ((1 - A) *ᵥ v) := fun v => by
    have h1 : v = (1 - A) *ᵥ v + A *ᵥ v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
    have h2 := nrm_add (L := L) ((1 - A) *ᵥ v) (A *ᵥ v)
    rw [← h1] at h2
    linarith [hA.2 v]
  have hu : IsUnit (1 - A).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have h1 := key (v - w)
    rw [Matrix.mulVec_sub, sub_eq_zero.2 hvw, nrm_zero] at h1
    have h2 : nrm L (v - w) = 0 := le_antisymm (by have := nrm_nonneg (L := L) (v - w); nlinarith) (nrm_nonneg _)
    exact sub_eq_zero.1 (nrm_eq_zero h2)
  refine ⟨hu, inv_nonneg.2 (by linarith), fun f => ?_⟩
  have h1 := key ((1 - A)⁻¹ *ᵥ f)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h1
  rwa [inv_mul_eq_div, le_div_iff₀ (by linarith), mul_comm]

/-- Seminorm of the transpose on inputs below the coordinate `p`. -/
def WLe {β : Type*} [Fintype β] (r : StageRec L) (M : Matrix (Torus3D L) β ℂ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f : Torus3D L → ℂ, (∀ l, ‖f l‖ ≤ r.p l) → nrm L (Mᵀ *ᵥ f) ≤ c

/-- Data of one stage. -/
structure StepH (r r' : StageRec L) (t t' c C e e' q ε : ℝ) {k : ℕ} (sh : Fin k → Shape) : Prop where
  k0 : KRec r t c C e
  k1 : KRec r' t' c C e'
  e14 : e ≤ 1 / 4
  e14' : e' ≤ 1 / 4
  q34 : 3 / 4 ≤ q
  q1 : q ≤ 1
  sub : r'.D ⊆ r.D
  pst : ∀ x ∈ r'.D, |r'.p x - r.p x| ≤ e * r.p x
  n1 : SemiLe L (toC (r'.F t' - sweepT q (r.F t) * r.F t)) ε
  n1t : SemiLe L (toC (r'.F t' - sweepT q (r.F t) * r.F t))ᵀ ε
  n2 : SemiLe L (toC (r'.B sh t' - sweepT q (r.F t) * r.B sh t)) ε
  n2t : SemiLe L (toC (r'.B sh t' - sweepT q (r.F t) * r.B sh t))ᵀ ε
  n3 : SemiLe L (toC (r'.C sh t' - (q • r.C sh t + (1 - q) • ((r.B sh t)ᵀ * sweepT q (r.F t) * r.B sh t)))) ε

namespace StepH

variable {r r' : StageRec L} {t t' c C e e' q ε : ℝ} {k : ℕ} {sh : Fin k → Shape} (h : StepH r r' t t' c C e e' q ε sh)
include h

lemma eps : 0 ≤ ε := h.n1.1

lemma w0 : 0 ≤ 1 - q := by linarith [h.q1]

lemma toC_T : toC (sweepT q (r.F t)) = (q : ℂ) • toC ((1 - (1 - q) • r.F t)⁻¹) := toC_smul _ _

/-- `T (1 - w F) = q`, `(1 - w F) T = q`. -/
lemma T_id : sweepT q (r.F t) * (1 - (1 - q) • r.F t) = q • 1 ∧ (1 - (1 - q) • r.F t) * sweepT q (r.F t) = q • 1 := by
  have hw := h.w0
  have h1 : OpB L (((1 - q : ℝ) : ℂ) • toC (r.F t)) ((1 - q) * (1 + e)) := by
    refine ⟨mul_nonneg hw h.k0.opF.1, fun f => ?_⟩
    rw [Matrix.smul_mulVec, nrm_smul, Complex.norm_real, Real.norm_of_nonneg hw, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.k0.opF.2 f) hw
  have h2 := (inv_of_small h1 (by nlinarith [h.q34, h.e14, h.k0.fin.e0])).1
  have h3 : (1 : Matrix (Torus3D L) (Torus3D L) ℂ) - ((1 - q : ℝ) : ℂ) • toC (r.F t) = toC (1 - (1 - q) • r.F t) := by
    rw [toC_sub, toC_one, toC_smul]
  have h4 : IsUnit (1 - (1 - q) • r.F t).det := by
    rw [h3] at h2
    have e1 : (toC (1 - (1 - q) • r.F t)).det = (((1 - (1 - q) • r.F t).det : ℝ) : ℂ) :=
      (RingHom.map_det Complex.ofRealHom _).symm
    rw [e1, isUnit_iff_ne_zero] at h2
    exact isUnit_iff_ne_zero.2 fun h0 => h2 (by rw [h0, Complex.ofReal_zero])
  constructor
  · rw [sweepT, Matrix.smul_mul, Matrix.nonsing_inv_mul _ h4]
  · rw [sweepT, Matrix.mul_smul, Matrix.mul_nonsing_inv _ h4]

lemma T_eq : sweepT q (r.F t) = q • 1 + (1 - q) • (sweepT q (r.F t) * r.F t) := by
  have := h.T_id.1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_eq_iff_eq_add] at this
  exact this

/-- Error of the recursion of `F`. -/
def E1 (r r' : StageRec L) (t t' q : ℝ) : Matrix (Torus3D L) (Torus3D L) ℝ := r'.F t' - (q • r.F t + (1 - q) • (r'.F t' * r.F t))

/-- Error of the recursion of `B`. -/
def E2 (r r' : StageRec L) (t t' q : ℝ) (sh : Fin k → Shape) : Matrix (Torus3D L) (Torus3D L × Fin k) ℝ :=
  r'.B sh t' - (q • r.B sh t + (1 - q) • (r'.F t' * r.B sh t))

lemma E1_eq : E1 r r' t t' q = (r'.F t' - sweepT q (r.F t) * r.F t) - (1 - q) • ((r'.F t' - sweepT q (r.F t) * r.F t) * r.F t) := by
  have h1 : sweepT q (r.F t) * r.F t = q • r.F t + (1 - q) • (sweepT q (r.F t) * r.F t * r.F t) := by
    conv_lhs => rw [h.T_eq]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [E1, Matrix.sub_mul]
  linear_combination (norm := module) h1

lemma E2_eq : E2 r r' t t' q sh = (r'.B sh t' - sweepT q (r.F t) * r.B sh t) - (1 - q) • ((r'.F t' - sweepT q (r.F t) * r.F t) * r.B sh t) := by
  have h1 : sweepT q (r.F t) * r.B sh t = q • r.B sh t + (1 - q) • (sweepT q (r.F t) * r.F t * r.B sh t) := by
    conv_lhs => rw [h.T_eq]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [E2, Matrix.sub_mul]
  linear_combination (norm := module) h1

lemma nw : ‖((1 - q : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg h.w0]; linarith [h.q34]

/-- Constant of the one-stage errors. -/
lemma E_bounds : SemiLe L (toC (E1 r r' t t' q)) ((1 + KK c C k) * ε) ∧ SemiLe L (toC (E1 r r' t t' q))ᵀ ((1 + KK c C k) * ε) ∧
    SemiLe L (toC (E2 r r' t t' q sh)) ((1 + KK c C k) * ε) ∧ SemiLe L (toC (E2 r r' t t' q sh))ᵀ ((1 + KK c C k) * ε) := by
  have hK := h.k0.KK_nonneg k
  have hε := h.eps
  have hw := h.nw
  have hmono : ∀ {a : ℝ}, 0 ≤ a → a ≤ KK c C k * ε → ε + ‖((1 - q : ℝ) : ℂ)‖ * a ≤ (1 + KK c C k) * ε := fun {a} h0 h1 => by
    have := mul_le_mul hw h1 h0 zero_le_one
    linarith
  have hF : OpB L (toC (r.F t)) (KK c C k) := OpB.of_sup (h.k0.supF k) (by rw [← toC_transpose, h.k0.F_symm]; exact h.k0.supF k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.E1_eq, toC_sub, toC_smul, toC_mul]
    exact (h.n1.sub ((h.n1.mulSup (h.k0.supF k)).smul _)).mono (hmono (mul_nonneg hε hK) (mul_comm _ _).le)
  · rw [h.E1_eq, toC_sub, toC_smul, toC_mul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, ← toC_transpose (r.F t), h.k0.F_symm]
    exact (h.n1t.sub ((h.n1t.opMul hF).smul _)).mono (hmono (mul_nonneg hK hε) le_rfl)
  · rw [h.E2_eq, toC_sub, toC_smul, toC_mul]
    exact (h.n2.sub ((h.n1.mulSup (h.k0.supB sh).1).smul _)).mono (hmono (mul_nonneg hε hK) (mul_comm _ _).le)
  · rw [h.E2_eq, toC_sub, toC_smul, toC_mul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
    exact (h.n2t.sub ((h.n1t.opMul (h.k0.opBs sh).2).smul _)).mono (hmono (mul_nonneg hK hε) le_rfl)

end StepH

/-- Deviation of `B` from the frozen form. -/
def DB (r : StageRec L) (t α : ℝ) {k : ℕ} (sh : Fin k → Shape) (Bs : Matrix (Torus3D L) (Torus3D L × Fin k) ℝ) :
    Matrix (Torus3D L) (Torus3D L × Fin k) ℝ := r.B sh t - (α • 1 + (1 - α) • r.F t) * Bs

/-- Deviation of `C` from the frozen form. -/
def DC (r : StageRec L) (t α : ℝ) {k : ℕ} (sh : Fin k → Shape) (Bs : Matrix (Torus3D L) (Torus3D L × Fin k) ℝ)
    (Cs : Matrix (Torus3D L × Fin k) (Torus3D L × Fin k) ℝ) : Matrix (Torus3D L × Fin k) (Torus3D L × Fin k) ℝ :=
  r.C sh t - (α • Cs + (1 - α) • (Bsᵀ * r.B sh t))

namespace StepH

variable {r r' : StageRec L} {t t' c C e e' q ε : ℝ} {k : ℕ} {sh : Fin k → Shape} (h : StepH r r' t t' c C e e' q ε sh)
include h

omit h in
lemma DB_id (α : ℝ) (Bs : Matrix (Torus3D L) (Torus3D L × Fin k) ℝ) :
    DB r' t' (q * α) sh Bs = (q • 1 + (1 - q) • r'.F t') * DB r t α sh Bs + E2 r r' t t' q sh - (1 - α) • (E1 r r' t t' q * Bs) := by
  simp only [DB, E1, E2, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_assoc]
  module

lemma DC_id (α : ℝ) (Bs : Matrix (Torus3D L) (Torus3D L × Fin k) ℝ) (Cs : Matrix (Torus3D L × Fin k) (Torus3D L × Fin k) ℝ) :
    DC r' t' (q * α) sh Bs Cs = q • DC r t α sh Bs Cs + (1 - q) • ((DB r t α sh Bs)ᵀ * r'.B sh t') -
      (1 - q) • ((r.B sh t)ᵀ * (r'.B sh t' - sweepT q (r.F t) * r.B sh t)) +
      (r'.C sh t' - (q • r.C sh t + (1 - q) • ((r.B sh t)ᵀ * sweepT q (r.F t) * r.B sh t))) -
      (1 - α) • (Bsᵀ * (r'.B sh t' - sweepT q (r.F t) * r.B sh t) - (1 - q) • (Bsᵀ * (r.F t * (r'.B sh t' - sweepT q (r.F t) * r.B sh t)))) := by
  have h1 := congrArg (fun M => Bsᵀ * (M * r.B sh t)) h.T_id.2
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc] at h1
  simp only [DB, DC, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul, h.k0.F_symm,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
  linear_combination (norm := module) (-(1 - α)) • h1

/-- One stage for `B`. -/
lemma DB_step {α a KB : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {Bs : Matrix (Torus3D L) (Torus3D L × Fin k) ℝ} (hBs : SupB (toC Bs) KB)
    (hD : SemiLe L (toC (DB r t α sh Bs)) a) :
    SemiLe L (toC (DB r' t' (q * α) sh Bs)) ((1 + e') * a + (1 + KB) * (1 + KK c C k) * ε) := by
  have hw := h.w0
  have he := h.k1.fin.e0
  have hK := h.k0.KK_nonneg k
  have hε := h.eps
  have hop : OpB L (((q : ℝ) : ℂ) • (1 : Matrix (Torus3D L) (Torus3D L) ℂ) + ((1 - q : ℝ) : ℂ) • toC (r'.F t')) (1 + e') := by
    refine ⟨by linarith, fun f => ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    refine (nrm_add _ _).trans ?_
    rw [nrm_smul, nrm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw, Real.norm_of_nonneg (by linarith [h.q34])]
    have h1 := mul_le_mul_of_nonneg_left (h.k1.opF.2 f) hw
    have h2 := nrm_nonneg (L := L) f
    have h3 : 0 ≤ q * e' * nrm L f := mul_nonneg (mul_nonneg (by linarith [h.q34]) he) h2
    linarith
  rw [DB_id, toC_sub, toC_add, toC_mul, toC_smul, toC_mul, toC_add, toC_smul, toC_smul, toC_one]
  refine (((hD.opMul hop).add h.E_bounds.2.2.1).sub ((h.E_bounds.1.mulSup hBs).smul _)).mono ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : 0 ≤ (1 + KK c C k) * ε * KB := mul_nonneg (by positivity) hBs.1
  nlinarith

/-- One stage for the transpose of `B`, inputs below `p`. -/
lemma DBt_step {α a KB : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {Bs : Matrix (Torus3D L) (Torus3D L × Fin k) ℝ} (hBs : OpB L (toC Bs)ᵀ KB)
    (hD : WLe r (toC (DB r t α sh Bs)) a) :
    WLe r' (toC (DB r' t' (q * α) sh Bs)) ((1 + e') * (1 + e) * a + (1 + KB) * (1 + KK c C k) * ε * (C / c)) := by
  have hw := h.w0
  have he := h.k1.fin.e0
  have he0 := h.k0.fin.e0
  have hK := h.k0.KK_nonneg k
  have hε := h.eps
  have hc := h.k0.fin.c0
  have hC := h.k0.fin.C0
  have ha := hD.1
  have hKB := hBs.1
  refine ⟨by positivity, fun f hf => ?_⟩
  have hfb : ∀ l, ‖f l‖ ≤ C / c := fun l => (hf l).trans (by
    by_cases hl : l ∈ r'.D
    · exact (h.k1.fin.p_bounds hl).2
    · rw [h.k1.fin.p_zero hl]; positivity)
  set g : Torus3D L → ℂ := ((q : ℝ) : ℂ) • f + ((1 - q : ℝ) : ℂ) • (toC (r'.F t') *ᵥ f) with hg
  -- `g` is below a multiple of `p`
  have hgp : ∀ l, ‖g l‖ ≤ (1 + e') * (1 + e) * r.p l := fun l => by
    have h1 : ‖(toC (r'.F t') *ᵥ f) l‖ ≤ (1 + e') * r'.p l := by
      rw [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans (show ∑ y, r'.F t' l y * r'.p y ≤ _ by linarith [(abs_le.1 (h.k1.F_p l)).2]))
      rw [norm_mul, toC, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (h.k1.F_nonneg l y)]
      exact mul_le_mul_of_nonneg_left (hf y) (h.k1.F_nonneg l y)
    have h2 : ‖g l‖ ≤ q * r'.p l + (1 - q) * ((1 + e') * r'.p l) := by
      rw [hg, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith [h.q34])]; exact mul_le_mul_of_nonneg_left (hf l) (by linarith [h.q34])
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]; exact mul_le_mul_of_nonneg_left h1 hw
    have hp' := h.k1.fin.p_nonneg l
    have hp := h.k0.fin.p_nonneg l
    have h3 : r'.p l ≤ (1 + e) * r.p l := by
      by_cases hl : l ∈ r'.D
      · linarith [(abs_le.1 (h.pst l hl)).2]
      · rw [h.k1.fin.p_zero hl]; positivity
    have h4 : q * r'.p l + (1 - q) * ((1 + e') * r'.p l) ≤ (1 + e') * r'.p l := by
      have : 0 ≤ q * e' * r'.p l := mul_nonneg (mul_nonneg (by linarith [h.q34]) he) hp'
      linarith
    calc _ ≤ (1 + e') * r'.p l := h2.trans h4
      _ ≤ (1 + e') * ((1 + e) * r.p l) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by ring
  have hgD : nrm L ((toC (DB r t α sh Bs))ᵀ *ᵥ g) ≤ (1 + e') * (1 + e) * a := by
    have hs : 0 < (1 + e') * (1 + e) := by positivity
    have h1 := hD.2 (((((1 + e') * (1 + e))⁻¹ : ℝ) : ℂ) • g) fun l => by
      rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hs]; exact hgp l
    rw [Matrix.mulVec_smul, nrm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hs] at h1
    exact h1
  have e1 : (toC (DB r' t' (q * α) sh Bs))ᵀ *ᵥ f = (toC (DB r t α sh Bs))ᵀ *ᵥ g + (toC (E2 r r' t t' q sh))ᵀ *ᵥ f -
      ((1 - α : ℝ) : ℂ) • ((toC Bs)ᵀ *ᵥ ((toC (E1 r r' t t' q))ᵀ *ᵥ f)) := by
    have e2 : g = (((q : ℝ) : ℂ) • (1 : Matrix (Torus3D L) (Torus3D L) ℂ) + ((1 - q : ℝ) : ℂ) • toC (r'.F t'))ᵀ *ᵥ f := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, ← toC_transpose, h.k1.F_symm,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [DB_id, toC_sub, toC_add, toC_mul, toC_smul, toC_mul, toC_add, toC_smul, toC_smul, toC_one, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_smul ((1 - α : ℝ) : ℂ), Matrix.transpose_mul, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← e2]
  rw [e1]
  refine (nrm_sub _ _).trans ?_
  have h5 := h.E_bounds.2.2.2.apply (by positivity) hfb
  have h6 : nrm L (((1 - α : ℝ) : ℂ) • ((toC Bs)ᵀ *ᵥ ((toC (E1 r r' t t' q))ᵀ *ᵥ f))) ≤ KB * ((1 + KK c C k) * ε * (C / c)) := by
    rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h7 := (hBs.2 ((toC (E1 r r' t t' q))ᵀ *ᵥ f)).trans (mul_le_mul_of_nonneg_left (h.E_bounds.2.1.apply (by positivity) hfb) hKB)
    have h8 := nrm_nonneg (L := L) ((toC Bs)ᵀ *ᵥ ((toC (E1 r r' t t' q))ᵀ *ᵥ f))
    nlinarith
  refine (add_le_add ((nrm_add _ _).trans (add_le_add hgD h5)) h6).trans (le_of_eq ?_)
  ring

/-- One stage for `C`. -/
lemma DC_step {α a b KB : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {Bs : Matrix (Torus3D L) (Torus3D L × Fin k) ℝ} (hBs : OpB L (toC Bs)ᵀ KB)
    {Cs : Matrix (Torus3D L × Fin k) (Torus3D L × Fin k) ℝ} (hD : WLe r (toC (DB r t α sh Bs)) a) (hG : SemiLe L (toC (DC r t α sh Bs Cs)) b) :
    SemiLe L (toC (DC r' t' (q * α) sh Bs Cs)) (q * b + (1 - q) * (KK c C k * (C / c) * a) + (1 + KK c C k + KB * (1 + KK c C k)) * ε) := by
  have hw := h.w0
  have hq : 0 ≤ q := by linarith [h.q34]
  have hK := h.k0.KK_nonneg k
  have hε := h.eps
  have hc := h.k0.fin.c0
  have hC := h.k0.fin.C0
  have ha := hD.1
  have hKB := hBs.1
  -- the term with the transpose
  have h1 : SemiLe L (toC ((DB r t α sh Bs)ᵀ * r'.B sh t')) (KK c C k * (C / c) * a) := semiLe_iff.2 ⟨by positivity, fun f hf => by
    rw [toC_mul, toC_transpose, ← Matrix.mulVec_mulVec]
    set g := toC (r'.B sh t') *ᵥ f with hg
    have hg1 : ∀ l, ‖g l‖ ≤ KK c C k * (C / c) * r.p l := fun l => by
      by_cases hl : l ∈ r'.D
      · have h2 := (h.k1.supB sh).1.apply zero_le_one hf l
        have h3 := (h.k0.fin.p_bounds (h.sub hl)).1
        have h4 : 1 ≤ C / c * r.p l := by
          calc (1 : ℝ) = C / c * (c / C) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        rw [mul_one] at h2
        refine h2.trans ?_
        rw [mul_assoc]
        exact le_mul_of_one_le_right hK h4
      · have : g l = 0 := by
          rw [hg, Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [toC, Matrix.map_apply, StageRec.B, (h.k1.fin.supp l hl).1]; simp
        rw [this, norm_zero]
        have := h.k0.fin.p_nonneg l
        positivity
    rcases (show 0 ≤ KK c C k * (C / c) by positivity).eq_or_lt with h0 | h0
    · have : g = 0 := funext fun l => norm_le_zero_iff.1 (by have := hg1 l; rwa [← h0, zero_mul] at this)
      rw [this, Matrix.mulVec_zero, nrm_zero, ← h0, zero_mul]
    · have h2 := hD.2 ((((KK c C k * (C / c))⁻¹ : ℝ) : ℂ) • g) fun l => by
        rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ h0]; exact hg1 l
      rwa [Matrix.mulVec_smul, nrm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ h0] at h2⟩
  have h2 : SemiLe L (toC ((r.B sh t)ᵀ * (r'.B sh t' - sweepT q (r.F t) * r.B sh t))) (KK c C k * ε) := by
    rw [toC_mul, toC_transpose]; exact h.n2.opMul (h.k0.opBs sh).2
  have h3 : SemiLe L (toC (Bsᵀ * (r'.B sh t' - sweepT q (r.F t) * r.B sh t))) (KB * ε) := by
    rw [toC_mul, toC_transpose]; exact h.n2.opMul hBs
  have hF : OpB L (toC (r.F t)) (KK c C k) := OpB.of_sup (h.k0.supF k) (by rw [← toC_transpose, h.k0.F_symm]; exact h.k0.supF k)
  have h4 : SemiLe L (toC (Bsᵀ * (r.F t * (r'.B sh t' - sweepT q (r.F t) * r.B sh t)))) (KB * (KK c C k * ε)) := by
    rw [toC_mul, toC_mul, toC_transpose]; exact (h.n2.opMul hF).opMul hBs
  have h5 := h.n3
  rw [h.DC_id]
  generalize r'.C sh t' - (q • r.C sh t + (1 - q) • ((r.B sh t)ᵀ * sweepT q (r.F t) * r.B sh t)) = N3 at h5 ⊢
  rw [toC_sub, toC_add, toC_sub, toC_add, toC_smul, toC_smul, toC_smul, toC_smul, toC_sub, toC_smul]
  refine ((((hG.smul _).add (h1.smul _)).sub (h2.smul _)).add h5 |>.sub ((h3.sub (h4.smul _)).smul _)).mono ?_
  rw [Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw, Real.norm_of_nonneg hq, Real.norm_of_nonneg (by linarith)]
  have a1 : (1 - q) * (KK c C k * ε) ≤ KK c C k * ε := mul_le_of_le_one_left (by positivity) (by linarith)
  have a2 : (1 - q) * (KB * (KK c C k * ε)) ≤ KB * (KK c C k * ε) := mul_le_of_le_one_left (by positivity) (by linarith)
  have a3 : (1 - α) * (KB * ε + (1 - q) * (KB * (KK c C k * ε))) ≤ KB * ε + (1 - q) * (KB * (KK c C k * ε)) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  linarith

end StepH

end

end Anderson3D.Diffu
