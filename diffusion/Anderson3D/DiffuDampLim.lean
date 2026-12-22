import Anderson3D.DiffuDampLimDef
import Anderson3D.DiffuPathF
import Anderson3D.DiffuLim

set_option linter.unusedSectionVars false

/-!
# Removal of the damping: existence of the limits `DLim`

Uses the two insertions (22) (`RunData.im22`) for `Q = ζ A_lᵀ A_l - W` and `Q = ζ A_lᵀ A_l - d`, the limits of local averages
(`RunData.exists_im`) and the trace identity `trace_ins`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

/-! ### Matrices -/

section

variable {n : Type*} [Fintype n] [DecidableEq n] {g : Matrix n n ℂ} {d : n → ℝ} {T : ℝ}

lemma conjT_symm (hs : gᵀ = g) : (gᴴ)ᵀ = gᴴ := by
  ext x y
  have h : g x y = g y x := congrFun (congrFun hs y) x
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, h]

/-- The other form of the Ward identity for a symmetric matrix. -/
lemma ward' (hs : gᵀ = g) (hw : matIm g = (T : ℂ) • (g * Matrix.diagonal (fun x => (d x : ℂ)) * gᴴ)) :
    matIm g = (T : ℂ) • (gᴴ * Matrix.diagonal (fun x => (d x : ℂ)) * g) := by
  have h1 : (matIm g)ᵀ = matIm g := by rw [matIm, Matrix.transpose_smul, Matrix.transpose_sub, conjT_symm hs, hs]
  have h2 := congrArg Matrix.transpose hw
  rwa [h1, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, conjT_symm hs, hs, ← Matrix.mul_assoc] at h2

/-- **Trace with two insertions.** -/
lemma trace_ins (hT : 0 < T) {N : ℝ} (hN : 0 < N) (hs : gᵀ = g) (hw : matIm g = (T : ℂ) • (g * Matrix.diagonal (fun x => (d x : ℂ)) * gᴴ)) (Q : Matrix n n ℂ) :
    T / N * (Matrix.trace (matIm g * Q * matIm g * Qᴴ)).re = (T * N)⁻¹ * ∑ i, ∑ j, d i * d j * ‖((T : ℂ) • g * Q * ((T : ℂ) • g)) i j‖ ^ 2 := by
  set D := Matrix.diagonal (fun x => (d x : ℂ)) with hD
  set Z := g * Q * g with hZ
  have hZh : Zᴴ = gᴴ * (Qᴴ * gᴴ) := by rw [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have h1 : matIm g * Q * matIm g * Qᴴ = ((T : ℂ) * T) • (gᴴ * (D * Z * D * gᴴ * Qᴴ)) := by
    nth_rw 1 [ward' hs hw]
    rw [← hD, hw]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZ, Matrix.mul_assoc]
  have h2 : Matrix.trace (matIm g * Q * matIm g * Qᴴ) = ((T * T * ∑ i, ∑ j, d i * d j * ‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, Matrix.trace_smul, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← hZh, Matrix.trace]
    push_cast
    rw [smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    have : Z i j * star (Z i j) = ((‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
    push_cast at this
    rw [← this]; ring
  have h3 : (T : ℂ) • g * Q * ((T : ℂ) • g) = ((T * T : ℝ) : ℂ) • Z := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZ]; push_cast; rfl
  have h4 : ∀ i j, ‖((T : ℂ) • g * Q * ((T : ℂ) • g)) i j‖ ^ 2 = (T * T) ^ 2 * ‖Z i j‖ ^ 2 := fun i j => by
    rw [h3, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [h2, Complex.ofReal_re]
  have h5 : ∑ i, ∑ j, d i * d j * ‖((T : ℂ) • g * Q * ((T : ℂ) • g)) i j‖ ^ 2 = (T * T) ^ 2 * ∑ i, ∑ j, d i * d j * ‖Z i j‖ ^ 2 := by
    simp only [h4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h5]; field_simp

/-- The local spectral weight is a sum of squares. -/
lemma weight_eq (hw : matIm g = (T : ℂ) • (g * Matrix.diagonal (fun x => (d x : ℂ)) * gᴴ)) (A : Matrix n n ℂ) (x : n) :
    (A * matIm g * Aᴴ) x x = ((T * ∑ j, d j * ‖(A * g) x j‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : A * matIm g * Aᴴ = (T : ℂ) • ((A * g) * Matrix.diagonal (fun x => (d x : ℂ)) * (A * g)ᴴ) := by
    rw [hw, Matrix.conjTranspose_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [h1, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have : (A * g) x j * star ((A * g) x j) = ((‖(A * g) x j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
  push_cast at this
  rw [← this]; ring

lemma matIm_diag (g : Matrix n n ℂ) (x : n) : matIm g x x = ((g x x).im : ℂ) := by
  rw [matIm, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  have : g x x - star (g x x) = 2 * Complex.I * ((g x x).im : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [this, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]

end

lemma cavg_trace {L : ℕ} [NeZero L] (M : Matrix (Torus3D L) (Torus3D L) ℂ) : cavg L (fun x => M x x) = (((L : ℝ) ^ 3)⁻¹ : ℝ) * M.trace := rfl

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ} {pr : ℕ → ℝ} {μ : ℝ → ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-! ### Calculus of local matrices -/

lemma locMat_of' (hB : R.Basic) {V : R.MatF} (F : Finset Site3D) (hF : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x y, V n z.1 z.2 x y ≠ 0 → Near (R.L n) F x y)
    (hV : ∀ w ∈ F, R.Loc fun n ω E x => V n ω E x (x + projTorus (R.L n) w)) : R.LocMat V := by
  refine ⟨F, fun w n ω E x => V n ω E x (x + projTorus (R.L n) w), hV, ?_⟩
  have h1 : ∀ᶠ n in atTop, ∀ p ∈ F ×ˢ F, projTorus (R.L n) p.1 = projTorus (R.L n) p.2 ↔ p.1 = p.2 :=
    (Finset.eventually_all _).2 fun p _ => proj_eq_ev hB p.1 p.2
  filter_upwards [h1, hF] with n hn hF z hz
  ext x y
  rw [locMat]
  by_cases h0 : V n z.1 z.2 x y = 0
  · rw [h0]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    split_ifs with e
    · rw [← e, h0]
    · rfl
  · obtain ⟨w, hw, e⟩ := hF z hz x y h0
    rw [Finset.sum_eq_single w (fun w' hw' hne => ?_) (fun h => absurd hw h), ite_eq_left e, ← e]
    refine ite_eq_right fun e' => hne ?_
    exact (hn (w', w) (Finset.mk_mem_product hw' hw)).1 (add_left_cancel (e'.symm.trans e))

/-- Entries of a local matrix at a fixed displacement are local fields. -/
lemma LocMat.entry (hB : R.Basic) {V : R.MatF} (hV : R.LocMat V) (w : Site3D) : R.Loc fun n ω E x => V n ω E x (x + projTorus (R.L n) w) := by
  obtain ⟨F, β, h1, h2⟩ := hV
  refine (Loc.sum hB F fun w' hw' => (Loc.delta hB w w').mul (h1 w' hw')).congr ?_
  filter_upwards [h2] with n h2 z hz x
  rw [h2 z hz, locMat]
  exact Finset.sum_congr rfl fun w' _ => by split_ifs <;> simp

lemma LocMat.near {V : R.MatF} (hV : R.LocMat V) : ∃ F : Finset Site3D, ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x y, V n z.1 z.2 x y ≠ 0 → Near (R.L n) F x y := by
  obtain ⟨F, β, h1, h2⟩ := hV
  refine ⟨F, ?_⟩
  filter_upwards [h2] with n h2 z hz x y h0
  rw [h2 z hz, locMat] at h0
  obtain ⟨w, hw, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  split_ifs at h3 with e
  · exact ⟨w, hw, e⟩
  · exact absurd rfl h3

lemma LocMat.smulE (hB : R.Basic) {V : R.MatF} (hV : R.LocMat V) {ζ : ℝ → ℂ} (hζ : Measurable ζ) {B : ℝ} (hb : ∀ E, ‖ζ E‖ ≤ B) : R.LocMat fun n ω E => ζ E • V n ω E := by
  obtain ⟨F, hF⟩ := hV.near
  refine locMat_of' hB F (hF.mono fun n hF z hz x y h0 => hF z hz x y fun h1 => h0 ?_) fun w _ => ((Loc.ofE hB hζ hb).mul (hV.entry hB w)).congr (Eventually.of_forall fun n z _ x => ?_)
  · rw [Matrix.smul_apply, h1, smul_zero]
  · rw [Matrix.smul_apply, smul_eq_mul]

lemma LocMat.sub (hB : R.Basic) {V V' : R.MatF} (hV : R.LocMat V) (hV' : R.LocMat V') : R.LocMat fun n ω E => V n ω E - V' n ω E := by
  classical
  obtain ⟨F, hF⟩ := hV.near
  obtain ⟨F', hF'⟩ := hV'.near
  refine locMat_of' hB (F ∪ F') ?_ fun w _ => (Loc.sub hB (hV.entry hB w) (hV'.entry hB w)).congr (Eventually.of_forall fun n z _ x => by rw [Matrix.sub_apply])
  filter_upwards [hF, hF'] with n hF hF' z hz x y h0
  by_cases h1 : V n z.1 z.2 x y = 0
  · have h2 : V' n z.1 z.2 x y ≠ 0 := fun h2 => h0 (by rw [Matrix.sub_apply, h1, h2, sub_zero])
    obtain ⟨w, hw, e⟩ := hF' z hz x y h2
    exact ⟨w, Finset.mem_union_right _ hw, e⟩
  · obtain ⟨w, hw, e⟩ := hF z hz x y h1
    exact ⟨w, Finset.mem_union_left _ hw, e⟩

lemma LocMat.diag {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hβ : R.Loc β) : R.LocMat fun n ω E => Matrix.diagonal (β n ω E) := by
  refine ⟨{0}, fun _ => β, fun _ _ => hβ, Eventually.of_forall fun n z _ => ?_⟩
  ext x y
  rw [locMat, Finset.sum_singleton, projTorus_zero', add_zero]
  change Matrix.diagonal (β n z.1 z.2) x y = _
  rw [Matrix.diagonal_apply]
  exact if_congr eq_comm rfl rfl

/-- `Aᵀ B` is local. -/
lemma LocMat.tmul (h : R.Ctx c C θ e δ) {V V' : R.MatF} (hV : R.LocMat V) (hV' : R.LocMat V') : R.LocMat fun n ω E => (V n ω E)ᵀ * V' n ω E := by
  classical
  obtain ⟨F, β, h1, h2⟩ := id hV
  obtain ⟨F', hF'⟩ := hV'.near
  have key : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x y, ((V n z.1 z.2)ᵀ * V' n z.1 z.2) x y =
      ∑ a ∈ F, β a n z.1 z.2 (x + projTorus (R.L n) (-a)) * V' n z.1 z.2 (x + projTorus (R.L n) (-a)) y := by
    filter_upwards [h2] with n h2 z hz x y
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, h2 z hz, locMat, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h3 : ∀ k : Torus3D (R.L n), x = k + projTorus (R.L n) a ↔ k = x + projTorus (R.L n) (-a) := fun k => by
      have h4 : projTorus (R.L n) (-a) + projTorus (R.L n) a = 0 := by rw [← projTorus_add', neg_add_cancel, projTorus_zero']
      constructor
      · intro h5; rw [h5, add_assoc, add_comm (projTorus (R.L n) a), h4, add_zero]
      · intro h5; rw [h5, add_assoc, h4, add_zero]
    simp only [h3]
    rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
  refine locMat_of' h.bs ((F ×ˢ F').image fun p => -p.1 + p.2) ?_ fun w _ =>
    (Loc.sum h.bs F fun a ha => ((h1 a ha).shift h.pr (-a)).mul ((hV'.entry h.bs (a + w)).shift h.pr (-a))).congr ?_
  · filter_upwards [key, hF'] with n key hF' z hz x y h0
    rw [key z hz] at h0
    obtain ⟨a, ha, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨w, hw, e⟩ := hF' z hz _ _ (right_ne_zero_of_mul h3)
    exact ⟨-a + w, Finset.mem_image.2 ⟨(a, w), Finset.mk_mem_product ha hw, rfl⟩, by rw [e, projTorus_add', add_assoc]⟩
  · filter_upwards [key] with n key z hz x
    rw [key z hz]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [add_assoc x, ← projTorus_add', neg_add_cancel_left]

lemma ActC.of_diag {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (h : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, x ∉ (R.fin n z.1 z.2).D → β n z.1 z.2 x = 0) :
    R.ActC fun n ω E => Matrix.diagonal (β n ω E) := h.mono fun n h z hz x y hy => by
  change Matrix.diagonal (β n z.1 z.2) x y = 0
  rw [Matrix.diagonal_apply]; split_ifs with e
  · rw [e]; exact h z hz y hy
  · rfl

/-! ### Insertions -/

lemma ward_fin (h : R.Ctx c C θ e δ) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) : (R.fin n z.1 z.2).gᵀ = (R.fin n z.1 z.2).g ∧
    matIm (R.fin n z.1 z.2).g = (R.T n : ℂ) • ((R.fin n z.1 z.2).g * Matrix.diagonal (fun x => ((R.fin n z.1 z.2).d x : ℂ)) * (R.fin n z.1 z.2).gᴴ) :=
  ⟨h.rc.symm n _ le_rfl z hz, h.rc.ward n _ le_rfl z hz⟩

lemma fin_d (h : R.Ctx c C θ e δ) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) (x : Torus3D (R.L n)) : 0 ≤ (R.fin n z.1 z.2).d x ∧ (R.fin n z.1 z.2).d x ≤ C ∧
    (x ∈ (R.fin n z.1 z.2).D → c ≤ (R.fin n z.1 z.2).d x) := by
  by_cases hx : x ∈ (R.fin n z.1 z.2).D
  · obtain ⟨-, -, h3, h4⟩ := h.rc.bounds n _ le_rfl z hz x hx
    exact ⟨h.c0.le.trans h3, h4, fun _ => h3⟩
  · have h1 : (R.fin n z.1 z.2).d x = 0 := (h.rc.supp n _ le_rfl z hz x hx).2.1
    exact ⟨h1.ge, h1.le.trans h.C0.le, fun h2 => absurd h2 hx⟩

/-- The trace with two insertions, normalized. -/
def trI (R : RunData σ u v) (Q : R.MatF) (n : ℕ) (ω : R.Ω) (E : ℝ) : ℝ :=
  R.T n / (R.L n : ℝ) ^ 3 * (Matrix.trace (R.Gf n ω E * Q n ω E * R.Gf n ω E * (Q n ω E)ᴴ)).re

lemma hs_tr (h : R.Ctx c C θ e δ) (Q : R.MatF) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) :
    c ^ 2 * R.hsT n (R.Bb n z.1 z.2 * Q n z.1 z.2 * R.Bb n z.1 z.2) ≤ R.trI Q n z.1 z.2 ∧
      R.trI Q n z.1 z.2 ≤ C ^ 2 * R.hsT n (R.Bb n z.1 z.2 * Q n z.1 z.2 * R.Bb n z.1 z.2) := by
  have hT : 0 < R.T n := h.bs.t_pos n _
  have hL : 0 < (R.L n : ℝ) ^ 3 := by have := NeZero.pos (R.L n); positivity
  obtain ⟨hs, hw⟩ := ward_fin h hz
  have e1 : R.trI Q n z.1 z.2 = (R.T n * (R.L n : ℝ) ^ 3)⁻¹ * ∑ i, ∑ j, (R.fin n z.1 z.2).d i * (R.fin n z.1 z.2).d j *
      ‖(R.Bb n z.1 z.2 * Q n z.1 z.2 * R.Bb n z.1 z.2) i j‖ ^ 2 := trace_ins hT hL hs hw (Q n z.1 z.2)
  have hv : 0 ≤ (R.T n * (R.L n : ℝ) ^ 3)⁻¹ := by positivity
  have h0 : ∀ i j, (i ∉ (R.fin n z.1 z.2).D ∨ j ∉ (R.fin n z.1 z.2).D) → (R.Bb n z.1 z.2 * Q n z.1 z.2 * R.Bb n z.1 z.2) i j = 0 := by
    intro i j hij
    have b1 : ∀ x y, (x ∉ (R.fin n z.1 z.2).D ∨ y ∉ (R.fin n z.1 z.2).D) → R.Bb n z.1 z.2 x y = 0 := fun x y hxy => by
      have : (R.fin n z.1 z.2).g x y = 0 := hxy.elim (fun a => ((h.rc.supp n _ le_rfl z hz x a).2.2 y).1) fun a => ((h.rc.supp n _ le_rfl z hz y a).2.2 x).2
      change (R.T n : ℂ) * (R.fin n z.1 z.2).g x y = 0
      rw [this, mul_zero]
    rcases hij with hi | hj
    · rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [b1 i k (Or.inl hi), zero_mul]
    · rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [b1 k j (Or.inr hj), mul_zero]
  rw [e1, hsT, hsNormSq, mul_left_comm, mul_left_comm (C ^ 2)]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hv
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i ∉ (R.fin n z.1 z.2).D ∨ j ∉ (R.fin n z.1 z.2).D
    · rw [h0 i j hij]; simp
    · push Not at hij
      rw [sq c]
      exact mul_le_mul_of_nonneg_right (mul_le_mul ((fin_d h hz i).2.2 hij.1) ((fin_d h hz j).2.2 hij.2) h.c0.le (fin_d h hz i).1) (sq_nonneg _)
  · refine mul_le_mul_of_nonneg_left ?_ hv
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [sq C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (fin_d h hz i).2.1 (fin_d h hz j).2.1 (fin_d h hz j).1 h.C0.le) (sq_nonneg _)

/-- Torus average of the diagonal of `(Im g) Q`. -/
def dgA (R : RunData σ u v) (Q : R.MatF) (n : ℕ) (ω : R.Ω) (E : ℝ) : ℂ := cavg (R.L n) fun x => (R.Gf n ω E * Q n ω E) x x

/-- Eventually bounded on retained pairs. -/
def EvB (R : RunData σ u v) (f : ℕ → R.Ω → ℝ → ℂ) : Prop := ∃ B, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ z ∈ R.S n, ‖f n z.1 z.2‖ ≤ B

lemma sq_diff {x y : ℂ} {B B' : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B') : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (B + B') * ‖x - y‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (add_le_add hx hy) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (add_nonneg ((norm_nonneg _).trans hx) ((norm_nonneg _).trans hy))

/-- The trace against the limit of the average. -/
lemma tr_lim (h : R.Ctx c C θ e δ) (hr : R.Rows e) (H : R.Hom c C θ μ A) {Q : R.MatF} (hQ : R.LocMat Q) (hA : R.ActC Q)
    (hs : ∀ᶠ n in atTop, ∀ z ∈ R.S n, (Q n z.1 z.2)ᵀ = Q n z.1 z.2) {y : ℝ → ℂ} {B' : ℝ} (hy : ∀ E, ‖y E‖ ≤ B')
    (hb : R.EvB (R.dgA Q)) (hl : R.Neg0 fun n ω E => ‖R.dgA Q n ω E - y E‖) : R.Neg0 fun n ω E => |R.trI Q n ω E - ‖y E‖ ^ 2 / (2 * μ E)| := by
  obtain ⟨B, hB, hb⟩ := hb
  have hB' : 0 ≤ B' := (norm_nonneg _).trans (hy 0)
  have hm := h.m0_pos
  refine ((im22 h hr H Q hQ hA hs).add (hl.smul (a := (B + B') * (2 * m0 c C)⁻¹) (by positivity))).mono' ?_
  filter_upwards [hb] with n hb z hz
  have hμ : 0 < μ z.2 := hm.trans_le (H.μ_mem z.2).1
  have h1 := sq_diff (hb z hz) (hy z.2)
  have h2 : |‖R.dgA Q n z.1 z.2‖ ^ 2 / (2 * μ z.2) - ‖y z.2‖ ^ 2 / (2 * μ z.2)| ≤ (B + B') * (2 * m0 c C)⁻¹ * ‖R.dgA Q n z.1 z.2 - y z.2‖ := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * μ z.2), div_eq_mul_inv]
    calc _ ≤ (B + B') * ‖R.dgA Q n z.1 z.2 - y z.2‖ * (2 * m0 c C)⁻¹ :=
          mul_le_mul h1 (inv_anti₀ (by positivity) (by linarith [(H.μ_mem z.2).1])) (by positivity) (by positivity)
      _ = _ := by ring
  exact (abs_sub_le _ (‖R.dgA Q n z.1 z.2‖ ^ 2 / (2 * μ z.2)) _).trans (add_le_add le_rfl h2)

lemma ins_le (h : R.Ctx c C θ e δ) (H : R.Hom c C θ μ A) {Q : R.MatF} {y : ℝ → ℂ}
    (ht : R.Neg0 fun n ω E => |R.trI Q n ω E - ‖y E‖ ^ 2 / (2 * μ E)|) :
    R.Neg0 fun n ω E => max (R.hsT n (R.Bb n ω E * Q n ω E * R.Bb n ω E) - ‖y E‖ ^ 2 / (c ^ 2 * μ E)) 0 := by
  have hc := h.c0
  refine (ht.smul (a := (c ^ 2)⁻¹) (by positivity)).mono' (Eventually.of_forall fun n z hz => ?_)
  have hμ : 0 < μ z.2 := h.m0_pos.trans_le (H.μ_mem z.2).1
  refine max_le ?_ (by positivity)
  have h1 := (hs_tr h Q hz).1
  have h2 := le_abs_self (R.trI Q n z.1 z.2 - ‖y z.2‖ ^ 2 / (2 * μ z.2))
  have h3 : ‖y z.2‖ ^ 2 / (2 * μ z.2) ≤ ‖y z.2‖ ^ 2 / μ z.2 := div_le_div_of_nonneg_left (sq_nonneg _) hμ (by linarith)
  have h4 : ‖y z.2‖ ^ 2 / (c ^ 2 * μ z.2) = (c ^ 2)⁻¹ * (‖y z.2‖ ^ 2 / μ z.2) := by field_simp
  rw [h4, sub_le_iff_le_add, ← mul_add, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  linarith

/-! ### Limits of the averages -/

/-- Limit together with a bound along the runs. -/
lemma lim_b (h : R.Ctx c C θ e δ) (hr : R.Rows e) {U V : R.MatF} (hU : R.LocMat U) (hU' : R.ActC U) (hV : R.LocMat V) (hV' : R.ActC V) :
    ∃ (Y : ℝ → ℂ) (B : ℝ), Measurable Y ∧ (∀ E, ‖Y E‖ ≤ B) ∧
      (R.Neg0 fun n ω E => ‖cavg (R.L n) (fun x => (U n ω E * R.Gf n ω E * (V n ω E)ᴴ) x x) - Y E‖) ∧
      R.EvB fun n ω E => cavg (R.L n) (fun x => (U n ω E * R.Gf n ω E * (V n ω E)ᴴ) x x) := by
  obtain ⟨Y, B, h1, h2, h3⟩ := exists_im h hr hU hU' hV hV'
  obtain ⟨B', g1, g2, -⟩ := Loc.quad h hr hU hU' hV hV'
  refine ⟨Y, B, h1, h2, h3, B', g1, g2.mono fun n g2 z hz => (norm_cavg_le _).trans ((avg_mono fun x => g2 z hz x).trans (avg_const _).le)⟩

/-- `⟨(A_l (Im g) A_l*)_{xx}⟩`. -/
def aC (R : RunData σ u v) (V : R.MatF) (n : ℕ) (ω : R.Ω) (E : ℝ) : ℂ := cavg (R.L n) fun x => (V n ω E * R.Gf n ω E * (V n ω E)ᴴ) x x

lemma fin_p (h : R.Ctx c C θ e δ) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) {x : Torus3D (R.L n)} (hx : x ∉ (R.fin n z.1 z.2).D) : (R.fin n z.1 z.2).p x = 0 := by
  rw [StageRec.p, show (R.fin n z.1 z.2).d x = 0 from (h.rc.supp n _ le_rfl z hz x hx).2.1, zero_div]

/-- `⟨d Im g⟩ → μ`. -/
lemma dd_lim (h : R.Ctx c C θ e δ) (H : R.Hom c C θ μ A) : R.Neg0 fun n ω E => ‖R.dgA R.dd n ω E - μ E‖ := by
  have h0 : Tendsto (fun n => e (R.M n) * (C / c) ^ 2) atTop (𝓝 0) := by simpa using (eM_lim h).mul_const ((C / c) ^ 2)
  refine ((Neg0.det h.bs h0).add H.mass).mono' (Eventually.of_forall fun n z hz => ?_)
  have e1 : R.dgA R.dd n z.1 z.2 = ((avg (R.L n) fun x => (R.fin n z.1 z.2).d x * ((R.fin n z.1 z.2).g x x).im : ℝ) : ℂ) := by
    rw [dgA, ← cavg_ofReal]
    congr 1; funext x
    rw [dd, Matrix.mul_diagonal, Gf, matIm_diag]; push_cast; ring
  rw [e1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_sub_le _ (R.Mn n z.1 z.2) _).trans (add_le_add ?_ le_rfl)
  have e2 : (avg (R.L n) fun x => (R.fin n z.1 z.2).d x * ((R.fin n z.1 z.2).g x x).im) - R.Mn n z.1 z.2 =
      avg (R.L n) fun x => (R.fin n z.1 z.2).d x * ((R.fin n z.1 z.2).g x x).im - (R.fin n z.1 z.2).p x ^ 2 := by
    rw [Mn]; simp only [avg, Finset.sum_sub_distrib, mul_sub]
  have h3 : ∀ x, |(R.fin n z.1 z.2).d x * ((R.fin n z.1 z.2).g x x).im - (R.fin n z.1 z.2).p x ^ 2| ≤ e (R.M n) * (R.fin n z.1 z.2).p x ^ 2 :=
    h.rc.reset n _ le_rfl z hz
  have h4 : e (R.M n) * R.Mn n z.1 z.2 ≤ e (R.M n) * (C / c) ^ 2 := mul_le_mul_of_nonneg_left (Mn_mem h hz).2 (h.e0 _)
  rw [e2]
  refine le_trans (abs_le.2 ⟨?_, ?_⟩) h4
  · rw [Mn, ← avg_smul, neg_le_iff_add_nonneg, ← avg_add]
    exact avg_nonneg fun x => by have := (abs_le.1 (h3 x)).1; linarith
  · rw [Mn, ← avg_smul]
    exact avg_mono fun x => (abs_le.1 (h3 x)).2

section Paths

variable {Ar Lm : ℕ → R.MatF} {K : ℕ → ℝ}

lemma row_only {L : ℕ} [NeZero L] {V V' G : Matrix (Torus3D L) (Torus3D L) ℂ} {x : Torus3D L} (h : ∀ y, V x y = V' x y) : (V * G * Vᴴ) x x = (V' * G * V'ᴴ) x x := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h]

lemma wt_nn (h : R.Ctx c C θ e δ) (V : R.MatF) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) (x : Torus3D (R.L n)) :
    ∃ r : ℝ, 0 ≤ r ∧ (V n z.1 z.2 * R.Gf n z.1 z.2 * (V n z.1 z.2)ᴴ) x x = (r : ℂ) :=
  ⟨_, mul_nonneg (h.bs.t_pos n _).le (Finset.sum_nonneg fun j _ => mul_nonneg (fin_d h hz j).1 (sq_nonneg _)), weight_eq (ward_fin h hz).2 _ x⟩

lemma aC_re (V : R.MatF) (n : ℕ) (ω : R.Ω) (E : ℝ) : (R.aC V n ω E).re = avg (R.L n) fun x => ((V n ω E * R.Gf n ω E * (V n ω E)ᴴ) x x).re := by
  rw [aC, cavg, Complex.re_ofReal_mul, Complex.re_sum, avg]

lemma aC_real (h : R.Ctx c C θ e δ) (V : R.MatF) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) : R.aC V n z.1 z.2 = ((R.aC V n z.1 z.2).re : ℂ) := by
  choose r _ h2 using fun x => wt_nn h V hz x
  rw [aC_re, aC]
  simp only [h2, Complex.ofReal_re, cavg_ofReal]

lemma aC_mono (h : R.Ctx c C θ e δ) (P : R.PathF Ar Lm K) (l : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ R.S n, (R.aC (Ar l) n z.1 z.2).re ≤ (R.aC (Ar (l + 1)) n z.1 z.2).re := by
  filter_upwards [P.mono l (l + 1) (Nat.le_succ l), P.out l] with n h1 h2 z hz
  rw [aC_re, aC_re]
  refine avg_mono fun x => ?_
  by_cases hx : x ∈ torusGoodSet (R.L n) (R.fin n z.1 z.2).D l
  · rw [row_only (h1 z hz x hx)]
  · obtain ⟨r, hr, e1⟩ := wt_nn h (Ar (l + 1)) hz x
    have e2 : (Ar l n z.1 z.2 * R.Gf n z.1 z.2 * (Ar l n z.1 z.2)ᴴ) x x = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h2 z hz x hx, star_zero, mul_zero, Finset.sum_const_zero]
    rw [e1, e2]; exact hr

lemma aC_low (h : R.Ctx c C θ e δ) (P : R.PathF Ar Lm K) (l : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ R.S n, (1 - e (R.M n)) * R.Mn n z.1 z.2 / C ≤ (R.aC (Ar l) n z.1 z.2).re := by
  filter_upwards [P.on l] with n h1 z hz
  have hC := h.C0
  rw [aC_re, Mn, mul_div_right_comm, ← avg_smul]
  refine avg_mono fun x => ?_
  by_cases hx : x ∈ (R.fin n z.1 z.2).D
  · have e1 : (Ar l n z.1 z.2 * R.Gf n z.1 z.2 * (Ar l n z.1 z.2)ᴴ) x x = (((R.fin n z.1 z.2).g x x).im : ℂ) := by
      rw [row_only (V' := 1) fun y => by rw [h1 z hz x hx y, Matrix.one_apply]; exact if_congr eq_comm rfl rfl]
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Gf, matIm_diag]
    rw [e1, Complex.ofReal_re]
    obtain ⟨-, d2, d3⟩ := fin_d h hz x
    have h2 := (abs_le.1 (h.rc.reset n _ le_rfl z hz x)).1
    change -(e (R.M n) * (R.fin n z.1 z.2).p x ^ 2) ≤ (R.fin n z.1 z.2).d x * ((R.fin n z.1 z.2).g x x).im - (R.fin n z.1 z.2).p x ^ 2 at h2
    have h3 : 0 ≤ (1 - e (R.M n)) * (R.fin n z.1 z.2).p x ^ 2 := mul_nonneg (by linarith [h.e4 (R.M n)]) (sq_nonneg _)
    have h4 : 0 ≤ ((R.fin n z.1 z.2).g x x).im := by
      by_contra hc
      have := mul_neg_of_pos_of_neg (h.c0.trans_le (d3 hx)) (not_le.1 hc)
      linarith
    have h5 := mul_le_mul_of_nonneg_right d2 h4
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    linarith
  · obtain ⟨r, hr, e1⟩ := wt_nn h (Ar l) hz x
    rw [fin_p h hz hx, e1]; simpa using hr

lemma max_dev {a a' m y : ℝ} (h : a ≤ a') : |a' - max m y| ≤ |a - m| + |a' - y| := by
  rcases max_cases m y with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [neg_abs_le (a - m), abs_nonneg (a' - y)]
    · linarith [le_abs_self (a' - y), abs_nonneg (a - m)]
  · rw [h1]; linarith [abs_nonneg (a - m)]

/-- Limits of the averages `⟨(A_l (Im g) A_l*)_{xx}⟩`, increasing in `l`. -/
lemma exists_Ms (h : R.Ctx c C θ e δ) (hr : R.Rows e) (H : R.Hom c C θ μ A) (P : R.PathF Ar Lm K) :
    ∃ Ms : ℕ → ℝ → ℝ, (∀ l, Measurable (Ms l)) ∧ (∀ l E, μ E / C ≤ Ms l E) ∧ (∀ l E, Ms l E ≤ Ms (l + 1) E) ∧ (∀ l, ∃ B, ∀ E, Ms l E ≤ B) ∧
      (∀ l, R.EvB (R.aC (Ar l))) ∧ ∀ l, R.Neg0 fun n ω E => ‖R.aC (Ar l) n ω E - Ms l E‖ := by
  choose Y B h1 h2 h3 h4 using fun l => lim_b h hr (P.loc l) (P.act l) (P.loc l) (P.act l)
  have hC := h.C0
  set Ms : ℕ → ℝ → ℝ := fun l => Nat.rec (fun E => max (μ E / C) (Y 0 E).re) (fun k f E => max (f E) (Y (k + 1) E).re) l with hMs
  have s0 : ∀ E, Ms 0 E = max (μ E / C) (Y 0 E).re := fun _ => rfl
  have s1 : ∀ l E, Ms (l + 1) E = max (Ms l E) (Y (l + 1) E).re := fun _ _ => rfl
  have key : ∀ l, R.Neg0 fun n ω E => |(R.aC (Ar l) n ω E).re - Ms l E| := by
    intro l
    have hY : ∀ l n ω E, |(R.aC (Ar l) n ω E).re - (Y l E).re| ≤ ‖R.aC (Ar l) n ω E - Y l E‖ := fun l n ω E => by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    induction l with
    | zero =>
      have h0 : Tendsto (fun n => e (R.M n) * (C / c) ^ 2 * C⁻¹) atTop (𝓝 0) := by simpa using ((eM_lim h).mul_const ((C / c) ^ 2)).mul_const C⁻¹
      refine (((Neg0.det h.bs h0).add (H.mass.smul (inv_nonneg.2 hC.le))).add (h3 0)).mono' ?_
      filter_upwards [aC_low h P 0] with n hl z hz
      have g1 := hl z hz
      have g2 := hY 0 n z.1 z.2
      have g3 := neg_abs_le (R.Mn n z.1 z.2 - μ z.2)
      have g4 := mul_le_mul_of_nonneg_left (Mn_mem h hz).2 (h.e0 (R.M n))
      have g5 : μ z.2 / C - (R.aC (Ar 0) n z.1 z.2).re ≤ e (R.M n) * (C / c) ^ 2 * C⁻¹ + C⁻¹ * |R.Mn n z.1 z.2 - μ z.2| := by
        refine (sub_le_sub_left g1 _).trans ?_
        rw [← sub_div, div_eq_mul_inv]
        have : μ z.2 - (1 - e (R.M n)) * R.Mn n z.1 z.2 ≤ e (R.M n) * (C / c) ^ 2 + |R.Mn n z.1 z.2 - μ z.2| := by linarith
        refine (mul_le_mul_of_nonneg_right this (inv_nonneg.2 hC.le)).trans (le_of_eq (by ring))
      have g6 : 0 ≤ e (R.M n) * (C / c) ^ 2 * C⁻¹ + C⁻¹ * |R.Mn n z.1 z.2 - μ z.2| := by have := h.e0 (R.M n); positivity
      change |(R.aC (Ar 0) n z.1 z.2).re - Ms 0 z.2| ≤ _ + ‖R.aC (Ar 0) n z.1 z.2 - Y 0 z.2‖
      rw [s0]
      have g7 := abs_le.1 g2
      rcases max_cases (μ z.2 / C) (Y 0 z.2).re with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [k1]; exact abs_le.2 ⟨by linarith [norm_nonneg (R.aC (Ar 0) n z.1 z.2 - Y 0 z.2)], by linarith [g7.2]⟩
      · rw [k1]; linarith
    | succ l ih =>
      refine (ih.add (h3 (l + 1))).mono' ?_
      filter_upwards [aC_mono h P l] with n hl z hz
      rw [s1]
      exact (max_dev (hl z hz)).trans (add_le_add le_rfl (hY (l + 1) n z.1 z.2))
  refine ⟨Ms, fun l => ?_, fun l E => ?_, fun l E => le_max_left _ _, fun l => ?_, h4, fun l => ?_⟩
  · induction l with
    | zero => exact (H.μ_meas.div_const C).max (Complex.measurable_re.comp (h1 0))
    | succ l ih => exact ih.max (Complex.measurable_re.comp (h1 (l + 1)))
  · induction l with
    | zero => exact le_max_left _ _
    | succ l ih => exact ih.trans (le_max_left _ _)
  · have hYB : ∀ l E, (Y l E).re ≤ B l := fun l E => (Complex.re_le_norm _).trans (h2 l E)
    induction l with
    | zero => exact ⟨max (max (m0 c C) ((C / c) ^ 2) / C) (B 0), fun E => max_le_max (div_le_div_of_nonneg_right (H.μ_mem E).2 hC.le) (hYB 0 E)⟩
    | succ l ih => obtain ⟨B', hB'⟩ := ih; exact ⟨max B' (B (l + 1)), fun E => max_le_max (hB' E) (hYB (l + 1) E)⟩
  · refine (key l).mono' (Eventually.of_forall fun n z hz => ?_)
    rw [aC_real h _ hz, Complex.ofReal_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Average of the diagonal for `Q = ζ A_lᵀ A_l - V`. -/
lemma dgA_eq (P : R.PathF Ar Lm K) (l : ℕ) (ζ : ℝ → ℂ) (V : R.MatF) : ∀ᶠ n in atTop, ∀ z ∈ R.S n,
    R.dgA (fun n ω E => ζ E • ((Ar l n ω E)ᵀ * Ar l n ω E) - V n ω E) n z.1 z.2 = ζ z.2 * R.aC (Ar l) n z.1 z.2 - R.dgA V n z.1 z.2 := by
  filter_upwards [P.re l] with n h1 z hz
  have e1 : (Ar l n z.1 z.2)ᴴ = (Ar l n z.1 z.2)ᵀ := by
    ext x y; rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]; exact h1 z hz y x
  have e2 : cavg (R.L n) (fun x => (R.Gf n z.1 z.2 * ((Ar l n z.1 z.2)ᵀ * Ar l n z.1 z.2)) x x) = R.aC (Ar l) n z.1 z.2 := by
    rw [aC, cavg_trace, cavg_trace, e1, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [dgA, dgA, ← e2, ← cavg_smul, ← cavg_sub]
  congr 1; funext x
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- **Insertion of `ζ A_lᵀ A_l - V`** for a local diagonal `V`. -/
lemma ins_gen (h : R.Ctx c C θ e δ) (hr : R.Rows e) (H : R.Hom c C θ μ A) (P : R.PathF Ar Lm K) {V : R.MatF} (hV : R.LocMat V) (hV' : R.ActC V)
    (hs : ∀ n ω E, (V n ω E)ᵀ = V n ω E) {y : ℝ → ℂ} {B' : ℝ} (hy : ∀ E, ‖y E‖ ≤ B') (hb : R.EvB (R.dgA V)) (hl : R.Neg0 fun n ω E => ‖R.dgA V n ω E - y E‖)
    {l : ℕ} {M : ℝ → ℝ} (hM : ∃ B, ∀ E, |M E| ≤ B) (ha : R.EvB (R.aC (Ar l))) (hal : R.Neg0 fun n ω E => ‖R.aC (Ar l) n ω E - M E‖)
    {ζ : ℝ → ℂ} (hζ : Measurable ζ) (hζB : ∃ B, ∀ E, ‖ζ E‖ ≤ B) : R.Neg0 fun n ω E =>
      max (R.hsT n (R.Bb n ω E * (ζ E • ((Ar l n ω E)ᵀ * Ar l n ω E) - V n ω E) * R.Bb n ω E) - ‖ζ E * M E - y E‖ ^ 2 / (c ^ 2 * μ E)) 0 := by
  obtain ⟨Bz, hz⟩ := hζB
  obtain ⟨Bm, hm⟩ := hM
  obtain ⟨B1, b1, hb⟩ := hb
  obtain ⟨B2, b2, ha⟩ := ha
  have hz0 : 0 ≤ Bz := (norm_nonneg _).trans (hz 0)
  have hm0 : 0 ≤ Bm := (abs_nonneg _).trans (hm 0)
  refine ins_le h H (Q := fun n ω E => ζ E • ((Ar l n ω E)ᵀ * Ar l n ω E) - V n ω E) (y := fun E => ζ E * M E - y E) ?_
  refine tr_lim h hr H (((LocMat.tmul h (P.loc l) (P.loc l)).smulE h.bs hζ hz).sub h.bs hV) ?_ (Eventually.of_forall fun n z _ => ?_) (B' := Bz * Bm + B') (fun E => ?_) ?_ ?_
  · filter_upwards [P.act l, hV'] with n h1 h2 z hz x y hy
    rw [Matrix.sub_apply, h2 z hz x y hy, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun k _ => by rw [h1 z hz k y hy, mul_zero], smul_zero, sub_zero]
  · rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hs]
  · refine (norm_sub_le _ _).trans (add_le_add ?_ (hy E))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hz E) (hm E) (abs_nonneg _) hz0
  · refine ⟨Bz * B2 + B1, by positivity, ?_⟩
    filter_upwards [dgA_eq P l ζ V, hb, ha] with n h1 h2 h3 z hz'
    rw [h1 z hz']
    refine (norm_sub_le _ _).trans (add_le_add ?_ (h2 z hz'))
    rw [norm_mul]; exact mul_le_mul (hz _) (h3 z hz') (norm_nonneg _) hz0
  · refine ((hal.smul hz0).add hl).mono' ?_
    filter_upwards [dgA_eq P l ζ V] with n h1 z hz'
    rw [h1 z hz']
    have e1 : ζ z.2 * R.aC (Ar l) n z.1 z.2 - R.dgA V n z.1 z.2 - (ζ z.2 * M z.2 - y z.2) =
        ζ z.2 * (R.aC (Ar l) n z.1 z.2 - M z.2) - (R.dgA V n z.1 z.2 - y z.2) := by ring
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hz _) (norm_nonneg _)

/-- Limit of `⟨((Im g) W)_{xx}⟩`. -/
lemma exists_w0 (h : R.Ctx c C θ e δ) (hr : R.Rows e) (hE : R.Endpoint C pr) (H : R.Hom c C θ μ A) :
    ∃ (w0 : ℝ → ℂ) (B : ℝ), Measurable w0 ∧ (∀ E, ‖w0 E‖ ≤ B) ∧ (∀ E, (w0 E).im = μ E) ∧ R.EvB (R.dgA R.Wd) ∧ R.Neg0 fun n ω E => ‖R.dgA R.Wd n ω E - w0 E‖ := by
  have hU : R.LocMat fun n ω E => Matrix.diagonal fun x => if x ∈ (R.fin n ω E).D then (1 : ℂ) else 0 := LocMat.diag (Loc.mask h)
  have hU' : R.ActC fun n ω E => Matrix.diagonal fun x => if x ∈ (R.fin n ω E).D then (1 : ℂ) else 0 :=
    ActC.of_diag (Eventually.of_forall fun n z _ x hx => ite_eq_right hx)
  have hV : R.LocMat fun n ω E => Matrix.diagonal fun x => conj (R.W n ω E x) := LocMat.diag (Loc.W h hE).conj
  have hV' : R.ActC fun n ω E => Matrix.diagonal fun x => conj (R.W n ω E x) :=
    ActC.of_diag (Eventually.of_forall fun n z hz x hx => by rw [hE.W_supp n z hz x hx, map_zero])
  obtain ⟨Y, B, h1, h2, h3, B', h4, h5⟩ := lim_b h hr hU hU' hV hV'
  have e1 : ∀ n, ∀ z ∈ R.S n, cavg (R.L n) (fun x => ((Matrix.diagonal fun x => if x ∈ (R.fin n z.1 z.2).D then (1 : ℂ) else 0) * R.Gf n z.1 z.2 *
      (Matrix.diagonal fun x => conj (R.W n z.1 z.2 x))ᴴ) x x) = R.dgA R.Wd n z.1 z.2 := fun n z hz => by
    rw [dgA]; congr 1; funext x
    have e2 : (Matrix.diagonal fun x => conj (R.W n z.1 z.2 x))ᴴ = R.Wd n z.1 z.2 := by
      rw [Matrix.diagonal_conjTranspose, Wd]; congr 1; funext x; exact Complex.conj_conj _
    rw [e2, Wd, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
    split_ifs with hx
    · rw [one_mul]
    · rw [hE.W_supp n z hz x hx, mul_zero, mul_zero]
  have e3 : ∀ n, ∀ z ∈ R.S n, ((R.dgA R.Wd n z.1 z.2).im : ℂ) = R.dgA R.dd n z.1 z.2 := fun n z hz => by
    have k1 : ∀ x, ((R.Gf n z.1 z.2 * R.Wd n z.1 z.2) x x).im = ((R.fin n z.1 z.2).g x x).im * (R.fin n z.1 z.2).d x := fun x => by
      rw [Wd, Matrix.mul_diagonal, Gf, matIm_diag, Complex.im_ofReal_mul, hE.W_im n z hz]
    have k2 : ∀ x, (R.Gf n z.1 z.2 * R.dd n z.1 z.2) x x = ((((R.fin n z.1 z.2).g x x).im * (R.fin n z.1 z.2).d x : ℝ) : ℂ) := fun x => by
      rw [dd, Matrix.mul_diagonal, Gf, matIm_diag]; push_cast; rfl
    rw [dgA, dgA, cavg, Complex.im_ofReal_mul, Complex.im_sum]
    simp only [k1, k2, cavg_ofReal, avg]
  refine ⟨fun E => ((Y E).re : ℂ) + (μ E : ℂ) * Complex.I, B + max (m0 c C) ((C / c) ^ 2), ?_, fun E => ?_, fun E => by simp, ⟨B', h4, h5.mono fun n h5 z hz => ?_⟩, ?_⟩
  · exact (Complex.measurable_ofReal.comp (Complex.measurable_re.comp h1)).add ((Complex.measurable_ofReal.comp H.μ_meas).mul_const _)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real]; exact (Complex.abs_re_le_norm _).trans (h2 E)
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (h.m0_pos.le.trans (H.μ_mem E).1)]; exact (H.μ_mem E).2
  · rw [← e1 n z hz]; exact h5 z hz
  · refine (h3.add (dd_lim h H)).mono' (Eventually.of_forall fun n z hz => ?_)
    rw [e1 n z hz, ← e3 n z hz]
    set a := R.dgA R.Wd n z.1 z.2
    have k1 : a - (((Y z.2).re : ℂ) + (μ z.2 : ℂ) * Complex.I) = (((a - Y z.2).re : ℝ) : ℂ) + ((a.im : ℂ) - μ z.2) * Complex.I := by
      apply Complex.ext <;> simp
    rw [k1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real]; exact Complex.abs_re_le_norm _
    · rw [norm_mul, Complex.norm_I, mul_one]

/-- `diag d` is a local matrix. -/
lemma dd_loc (h : R.Ctx c C θ e δ) (hE : R.Endpoint C pr) : R.LocMat R.dd := by
  refine LocMat.diag (β := fun n ω E x => ((R.fin n ω E).d x : ℂ)) (((Loc.sub h.bs (Loc.W h hE) (Loc.W h hE).conj).smul h.bs (2 * Complex.I)⁻¹).congr (Eventually.of_forall fun n z hz x => ?_))
  rw [← hE.W_im n z hz x]
  have : R.W n z.1 z.2 x - conj (R.W n z.1 z.2 x) = 2 * Complex.I * ((R.W n z.1 z.2 x).im : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [this, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]

/-- **The limits needed for the removal of the damping exist.** -/
theorem exists_dlim (h : R.Ctx c C θ e δ) (hr : R.Rows e) (hE : R.Endpoint C pr) (H : R.Hom c C θ μ A) (P : R.PathF Ar Lm K) :
    ∃ Ms w0, R.DLim c C μ Ar Ms w0 := by
  obtain ⟨Ms, m1, m2, m3, m4, m5, m6⟩ := exists_Ms h hr H P
  obtain ⟨w0, B, w1, w2, w3, w4, w5⟩ := exists_w0 h hr hE H
  have hC := h.C0
  have hμ : ∀ E, 0 < μ E := fun E => h.m0_pos.trans_le (H.μ_mem E).1
  have hμB : ∀ E, ‖(μ E : ℂ)‖ ≤ max (m0 c C) ((C / c) ^ 2) := fun E => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hμ E).le]; exact (H.μ_mem E).2
  have m7 : ∀ l, ∃ B, ∀ E, |Ms l E| ≤ B := fun l => by
    obtain ⟨B, hB⟩ := m4 l
    exact ⟨B, fun E => by rw [abs_of_nonneg ((div_pos (hμ E) hC).le.trans (m2 l E))]; exact hB E⟩
  have d1 := dd_loc h hE
  have d2 : R.ActC R.dd := ActC.of_diag (β := fun n ω E x => ((R.fin n ω E).d x : ℂ)) (Eventually.of_forall fun n z hz x hx => by
    rw [show (R.fin n z.1 z.2).d x = 0 from (h.rc.supp n _ le_rfl z hz x hx).2.1, Complex.ofReal_zero])
  have d3 := dd_lim h H
  have d4 : R.EvB (R.dgA R.dd) := by
    obtain ⟨B', b1, b2⟩ := w4
    refine ⟨B', b1, b2.mono fun n b2 z hz => ?_⟩
    refine le_trans ?_ (b2 z hz)
    have k1 : ∀ x, ((R.Gf n z.1 z.2 * R.Wd n z.1 z.2) x x).im = ((R.fin n z.1 z.2).g x x).im * (R.fin n z.1 z.2).d x := fun x => by
      rw [Wd, Matrix.mul_diagonal, Gf, matIm_diag, Complex.im_ofReal_mul, hE.W_im n z hz]
    have k2 : ∀ x, (R.Gf n z.1 z.2 * R.dd n z.1 z.2) x x = ((((R.fin n z.1 z.2).g x x).im * (R.fin n z.1 z.2).d x : ℝ) : ℂ) := fun x => by
      rw [dd, Matrix.mul_diagonal, Gf, matIm_diag]; push_cast; rfl
    have k3 : R.dgA R.dd n z.1 z.2 = ((R.dgA R.Wd n z.1 z.2).im : ℂ) := by
      rw [dgA, dgA, cavg, cavg, Complex.im_ofReal_mul, Complex.im_sum]
      simp only [k1, k2]; push_cast; rfl
    rw [k3, Complex.norm_real]; exact Complex.abs_im_le_norm _
  refine ⟨Ms, w0, m1, m2, m3, m4, w1, ⟨B, w2⟩, w3, fun l ζ hζ hζB => ?_, fun l ζ hζ hζB => ?_, ?_⟩
  · exact ins_gen h hr H P (V := R.Wd) (LocMat.diag (Loc.W h hE)) (ActC.of_diag (Eventually.of_forall hE.W_supp)) (fun n ω E => Matrix.diagonal_transpose _) w2 w4 w5 (m7 l) (m5 l) (m6 l) hζ hζB
  · exact ins_gen h hr H P (V := R.dd) d1 d2 (fun n ω E => Matrix.diagonal_transpose _) (y := fun E => (μ E : ℂ)) hμB d4 d3 (m7 l) (m5 l) (m6 l) hζ hζB
  · have t1 := tr_lim h hr H d1 d2 (Eventually.of_forall fun n z _ => Matrix.diagonal_transpose _) (y := fun E => (μ E : ℂ)) hμB d4 d3
    refine (t1.smul (a := (C ^ 2)⁻¹) (by positivity)).mono' (Eventually.of_forall fun n z hz => ?_)
    refine max_le ?_ (by positivity)
    have g1 := (hs_tr h R.dd hz).2
    have g2 := neg_abs_le (R.trI R.dd n z.1 z.2 - ‖(μ z.2 : ℂ)‖ ^ 2 / (2 * μ z.2))
    have g3 : ‖(μ z.2 : ℂ)‖ ^ 2 / (2 * μ z.2) = μ z.2 / 2 := by
      have := hμ z.2
      rw [Complex.norm_real, Real.norm_of_nonneg this.le]; field_simp
    have g4 : μ z.2 / (2 * C ^ 2) = (C ^ 2)⁻¹ * (μ z.2 / 2) := by field_simp
    rw [g4, sub_le_iff_le_add, inv_mul_eq_div, inv_mul_eq_div, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    rw [g3] at g2 ⊢
    linarith

end Paths

end RunData

end

end Anderson3D.Diffu
