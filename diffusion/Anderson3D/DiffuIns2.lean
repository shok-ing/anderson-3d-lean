import Anderson3D.DiffuIns

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: two insertions

`im22`: for a symmetric local matrix `Q` (complex entries allowed) carried by the final active set,
`(T/L³) Tr(G Q G Q*)`, with `G` the imaginary part of the final Green matrix, is `|⟨(G Q)_{xx}⟩|² / (2 μ)` up to an error
that vanishes in first mean. This is the form in which (22) of 09/04 is used.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

/-! ### Monotonicity of the chains in the errors -/

lemma StepH.mono {L : ℕ} [NeZero L] {r r' : StageRec L} {t t' c C e e' q ε ε' : ℝ} {k : ℕ} {sh : Fin k → Shape} (h : StepH r r' t t' c C e e' q ε sh) (hε : ε ≤ ε') :
    StepH r r' t t' c C e e' q ε' sh :=
  ⟨h.k0, h.k1, h.e14, h.e14', h.q34, h.q1, h.sub, h.pst, h.n1.mono hε, h.n1t.mono hε, h.n2.mono hε, h.n2t.mono hε, h.n3.mono hε⟩

lemma Chain.mono {L : ℕ} [NeZero L] {rs : ℕ → StageRec L} {t : ℕ → ℝ} {c C : ℝ} {e ε ε' : ℕ → ℝ} {k : ℕ} {sh : Fin k → Shape} {s m : ℕ} {Y : ℝ}
    (h : Chain rs t c C e ε sh s m Y) (hε : ∀ j, ε j ≤ ε' j) : Chain rs t c C e ε' sh s m Y :=
  ⟨h.le, h.tpos, h.tdec, fun j a b => (h.step j a b).mono (hε j), h.recs, h.recm, h.enn, fun j => (h.εnn j).trans (hε j), h.e14, h.Yb⟩

lemma SqStep.mono {L : ℕ} [NeZero L] {r r' : StageRec L} {t t' q ε ε' : ℝ} {k : ℕ} {sh : Fin k → Shape} {V : Torus3D L → ℂ} (h : SqStep r r' t t' q ε sh V) (hε : ε ≤ ε') :
    SqStep r r' t t' q ε' sh V := ⟨h.V1, h.n2.mono hε, h.n3.mono hε⟩

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ} {k : ℕ} (sh : Fin k → Shape)

/-- **The kernel of squares without conjugation vanishes at the end.** -/
theorem sq_neg0 (h : R.Ctx c C θ e δ) (hr : R.Rows e) (hsh : ∀ i, (sh i).2 = false) {f : ∀ n, R.Ω → ℝ → Torus3D (R.L n) × Fin k → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ l, ‖f n z.1 z.2 l‖ ≤ B) :
    R.Neg0 fun n ω E => nrm (R.L n) ((R.fin n ω E).C' sh (R.T n) *ᵥ f n ω E) := by
  obtain ⟨C₀, h0, h1⟩ := exists_chain h hr sh
  obtain ⟨C₁, h0', h1'⟩ := exists_sq h hr sh hsh
  choose ε a1 a2 using h1
  choose ε' b1 b2 using h1'
  have hM : ∀ n, R.Maj e (C₀ + C₁) fun j z => ε n j z + ε' n j z := fun n => (a1 n).add h0 h0' h.e0 (b1 n)
  have hK := KC_nn (k := k) h
  have hr0 : ∀ s, Tendsto (fun n => √(R.T n / R.t n s)) atTop (𝓝 0) := fun s => by
    have := (Real.continuous_sqrt.tendsto 0).comp (ratio_lim h.bs s)
    rwa [Real.sqrt_zero] at this
  refine (((Van.of_det h.bs hr0).add (ce_van h (add_nonneg h0 h0') (ε := fun n j z => ε n j z + ε' n j z) hM)).smul
    (show 0 ≤ 8 * (1 + k) * KC c C k (Ych e) * B by positivity)).neg0 (Eventually.of_forall fun s => ?_)
  filter_upwards [h.bs.M_lim.eventually_ge_atTop s, hf] with n hs hf z hz
  obtain ⟨V, hV⟩ := b2 n z hz
  have hch := (a2 n z hz s hs).mono (ε' := fun j => ε n j z + ε' n j z) fun j => le_add_of_nonneg_right ((b1 n j).2.1 z)
  have key := fun f => hch.sq_small (f := f) (V := V) (fun j _ hj => (hV j hj).mono (le_add_of_nonneg_left ((a1 n j).2.1 z))) (fun j _ hj => h.rc.K_small n j hj.le z hz)
  have hS : SemiLe (R.L n) ((R.fin n z.1 z.2).C' sh (R.T n)) (8 * (1 + k) * KC c C k (Ych e) * (√(R.T n / R.t n s) + R.ce (fun n j z => ε n j z + ε' n j z) s n z.1 z.2)) := by
    refine semiLe_iff.2 ⟨mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => (hM n j).2.1 z)), fun f hf => key f hf⟩
  exact (hS.apply hB (hf z hz)).trans (le_of_eq (by ring))

/-! ### Symmetric matrices as sums over measurement rows -/

/-- Matrix of the measurement rows. -/
def rowM {L : ℕ} [NeZero L] (r : StageRec L) (sh : Fin k → Shape) : Matrix (Torus3D L) (Torus3D L × Fin k) ℂ := fun a l => r.row (sh l.2) l.1 a

/-- `Q = ∑ b_l row_l rowᵀ_l` with local coefficients and real shapes. -/
def SymF (R : RunData σ u v) (Q : R.MatF) : Prop :=
  ∃ (k : ℕ) (sh : Fin k → Shape) (b : Fin k → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ), (∀ i, (sh i).2 = false) ∧ (∀ m, R.Loc (b m)) ∧
    ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x y, Q n z.1 z.2 x y = ∑ m, ∑ i, b m n z.1 z.2 i * ((R.fin n z.1 z.2).row (sh m) i x * (R.fin n z.1 z.2).row (sh m) i y)

namespace SymF

variable {Q Q' : R.MatF}

lemma zero : R.SymF fun _ _ _ => 0 := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, Eventually.of_forall fun n z _ x y => by simp⟩

lemma congr (h : R.SymF Q) (hg : ∀ᶠ n in atTop, ∀ z ∈ R.S n, Q' n z.1 z.2 = Q n z.1 z.2) : R.SymF Q' := by
  obtain ⟨k, sh, b, h0, h1, h2⟩ := h
  refine ⟨k, sh, b, h0, h1, ?_⟩
  filter_upwards [h2, hg] with n h2 hg z hz x y
  rw [hg z hz, h2 z hz]

lemma single {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hβ : R.Loc β) (w : Site3D) :
    R.SymF fun n ω E => Matrix.of fun x y => ∑ i, β n ω E i * ((R.fin n ω E).row (w, false) i x * (R.fin n ω E).row (w, false) i y) :=
  ⟨1, fun _ => (w, false), fun _ => β, fun _ => rfl, fun _ => hβ, Eventually.of_forall fun n z _ x y => by simp⟩

lemma add (h : R.SymF Q) (g : R.SymF Q') : R.SymF fun n ω E => Q n ω E + Q' n ω E := by
  obtain ⟨k, sh, b, h0, h1, h2⟩ := h
  obtain ⟨k', sh', b', g0, g1, g2⟩ := g
  refine ⟨k + k', Fin.append sh sh', Fin.append b b', fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact h0 i
    · rw [Fin.append_right]; exact g0 i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact g1 i
  · filter_upwards [h2, g2] with n h2 g2 z hz x y
    rw [Matrix.add_apply, Fin.sum_univ_add, h2 z hz, g2 z hz]
    simp only [Fin.append_left, Fin.append_right]

lemma sum {ι : Type*} (t : Finset ι) {Q : ι → R.MatF} (h : ∀ i ∈ t, R.SymF (Q i)) : R.SymF fun n ω E => ∑ i ∈ t, Q i n ω E := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert a t ha ih =>
    have := (h a (Finset.mem_insert_self a t)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using this

end SymF

lemma row_apply {L : ℕ} [NeZero L] (r : StageRec L) (w : Site3D) (i x : Torus3D L) : r.row (w, false) i x =
    if i ∈ r.D ∧ i + projTorus L w ∈ r.D then (if x = i then 1 else 0) + (if x = i + projTorus L w then 1 else 0) else 0 := by
  rw [StageRec.row]
  split_ifs <;> simp_all [coef]

/-- The symmetric matrix of one displacement. -/
lemma symF_pair (h : R.Ctx c C θ e δ) {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hβ : R.Loc β) (w : Site3D) :
    R.SymF fun n ω E => Matrix.of fun x y => ∑ i, (β n ω E i * ((if i ∈ (R.fin n ω E).D then 1 else 0) * (if i + projTorus (R.L n) w ∈ (R.fin n ω E).D then 1 else 0))) *
      ((if x = i then 1 else 0) * (if y = i + projTorus (R.L n) w then 1 else 0) + (if x = i + projTorus (R.L n) w then 1 else 0) * (if y = i then 1 else 0)) := by
  have hγ := hβ.mul ((Loc.mask h).mul ((Loc.mask h).shift h.pr w))
  refine (((SymF.single hγ w).add (SymF.single (hγ.smul h.bs (-(1 / 4))) 0)).add (SymF.single ((hγ.shift h.pr (-w)).smul h.bs (-(1 / 4))) 0)).congr
    (Eventually.of_forall fun n z _ => ?_)
  ext x y
  set r := R.fin n z.1 z.2
  have hsh : ∑ i, (-(1 / 4) * (β n z.1 z.2 (i + projTorus (R.L n) (-w)) * ((if i + projTorus (R.L n) (-w) ∈ r.D then (1 : ℂ) else 0) *
      if i + projTorus (R.L n) (-w) + projTorus (R.L n) w ∈ r.D then 1 else 0))) * (r.row (0, false) i x * r.row (0, false) i y) =
      ∑ i, (-(1 / 4) * (β n z.1 z.2 i * ((if i ∈ r.D then (1 : ℂ) else 0) * if i + projTorus (R.L n) w ∈ r.D then 1 else 0))) *
        (r.row (0, false) (i + projTorus (R.L n) w) x * r.row (0, false) (i + projTorus (R.L n) w) y) := by
    rw [← Equiv.sum_comp (Equiv.addRight (projTorus (R.L n) w))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : i + projTorus (R.L n) w + projTorus (R.L n) (-w) = i := by rw [add_assoc, ← projTorus_add', add_neg_cancel, projTorus_zero', add_zero]
    rw [Equiv.coe_addRight, e]
  simp only [Matrix.add_apply, Matrix.of_apply]
  rw [hsh, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [row_apply, projTorus_zero', add_zero, and_self]
  by_cases h1 : i ∈ r.D
  · by_cases h2 : i + projTorus (R.L n) w ∈ r.D
    · simp only [h1, h2, and_self, ite_true]; ring
    · simp only [h2, ite_false]; ring
  · simp only [h1, ite_false]; ring

/-- **Symmetric local matrices on the active set.** -/
theorem symF_of (h : R.Ctx c C θ e δ) {Q : R.MatF} (hQ : R.LocMat Q) (hA : R.ActC Q) (hs : ∀ᶠ n in atTop, ∀ z ∈ R.S n, (Q n z.1 z.2)ᵀ = Q n z.1 z.2) : R.SymF Q := by
  obtain ⟨F, β, h1, h2⟩ := hQ
  refine (SymF.sum F fun w hw => symF_pair h ((h1 w hw).smul h.bs (1 / 2)) w).congr ?_
  filter_upwards [h2, hA, hs] with n h2 hA hs z hz
  set r := R.fin n z.1 z.2 with hr
  have hsy : ∀ x y, Q n z.1 z.2 x y = Q n z.1 z.2 y x := fun x y => congrFun (congrFun (hs z hz) y) x |>.symm ▸ rfl
  -- the masked form
  have key : ∀ x y, Q n z.1 z.2 x y = ∑ w ∈ F, ∑ i, (β w n z.1 z.2 i * ((if i ∈ r.D then 1 else 0) * (if i + projTorus (R.L n) w ∈ r.D then 1 else 0))) *
      ((if x = i then 1 else 0) * (if y = i + projTorus (R.L n) w then 1 else 0)) := fun x y => by
    have e1 : ∀ w ∈ F, ∑ i, (β w n z.1 z.2 i * ((if i ∈ r.D then (1 : ℂ) else 0) * (if i + projTorus (R.L n) w ∈ r.D then 1 else 0))) *
        ((if x = i then 1 else 0) * (if y = i + projTorus (R.L n) w then 1 else 0)) =
        (β w n z.1 z.2 x * ((if x ∈ r.D then 1 else 0) * (if x + projTorus (R.L n) w ∈ r.D then 1 else 0))) * (if y = x + projTorus (R.L n) w then 1 else 0) := fun w _ => by
      rw [Finset.sum_eq_single x (fun i _ hi => by rw [ite_eq_right (Ne.symm hi)]; ring) (fun hx => absurd (Finset.mem_univ x) hx)]
      rw [ite_eq_left rfl, one_mul]
    rw [Finset.sum_congr rfl e1]
    by_cases hy : y ∈ r.D
    · by_cases hx : x ∈ r.D
      · rw [h2 z hz, locMat]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs with a b b
        · ring
        · exact absurd (a ▸ hy) b
        · ring
        · ring
      · rw [hsy, hA z hz y x hx]
        refine (Finset.sum_eq_zero fun w _ => ?_).symm
        rw [ite_eq_right hx]; ring
    · rw [hA z hz x y hy]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      by_cases a : y = x + projTorus (R.L n) w
      · rw [ite_eq_right (a ▸ hy : x + projTorus (R.L n) w ∉ r.D)]; ring
      · rw [ite_eq_right a]; ring
  ext x y
  have h3 : Q n z.1 z.2 x y = 1 / 2 * Q n z.1 z.2 x y + 1 / 2 * Q n z.1 z.2 y x := by rw [hsy y x]; ring
  rw [h3, key x y, key y x]
  simp only [Matrix.sum_apply, Matrix.of_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end RunData

/-! ### The trace -/

section

variable {L : ℕ} [NeZero L] {k : ℕ} {r : StageRec L} {sh : Fin k → Shape}

/-- Sum over labels, divided by the volume. -/
def lavg (f : Torus3D L × Fin k → ℂ) : ℂ := (((L : ℝ) ^ 3)⁻¹ : ℝ) * ∑ l, f l

lemma lavg_eq (f : Torus3D L × Fin k → ℂ) : lavg f = ∑ m, cavg L fun i => f (i, m) := by
  simp only [lavg, cavg, ← Finset.mul_sum, Fintype.sum_prod_type_right]

lemma norm_lavg_le {f g : Torus3D L × Fin k → ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ l, ‖f l‖ ≤ B) : ‖lavg fun l => f l * g l‖ ≤ k * B * nrm L g := by
  rw [lavg_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B * nrm L g) fun m _ => ?_).trans (le_of_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])))
  exact (RunData.norm_cavg_le_nrm hB fun i => hf (i, m)).trans (mul_le_mul_of_nonneg_left (nrm_slice g m) hB)

lemma row_real (hsh : ∀ i, (sh i).2 = false) (m : Fin k) (i x : Torus3D L) : star (r.row (sh m) i x) = r.row (sh m) i x := by
  have e : sh m = ((sh m).1, false) := by rw [← hsh m]
  rw [e, RunData.row_apply]
  split_ifs <;> simp

/-- `Tr(G Q G Q*)` in terms of the two measurement kernels. -/
theorem ins_id (hs : r.gᵀ = r.g) (hsh : ∀ i, (sh i).2 = false) {Q : Matrix (Torus3D L) (Torus3D L) ℂ} {b : Torus3D L × Fin k → ℂ}
    (hQ : ∀ x y, Q x y = ∑ m, ∑ i, b (i, m) * (r.row (sh m) i x * r.row (sh m) i y)) (T : ℝ) :
    ((T / (L : ℝ) ^ 3 : ℝ) : ℂ) * Matrix.trace (Traces.matIm r.g * Q * Traces.matIm r.g * Qᴴ) =
      1 / 2 * (lavg fun l => conj (b l) * (toC (r.C sh T) *ᵥ b) l) - 1 / 4 * (lavg fun l => conj (b l) * (r.C' sh T *ᵥ b) l) -
        1 / 4 * conj (lavg fun l => b l * (r.C' sh T *ᵥ fun l => conj (b l)) l) := by
  set ρ : Matrix (Torus3D L) (Torus3D L × Fin k) ℂ := fun x l => r.row (sh l.2) l.1 x with hρ
  have hρs : ρᴴ = ρᵀ := by ext l x; exact row_real hsh l.2 l.1 x
  have hQ1 : Q = ρ * Matrix.diagonal b * ρᵀ := by
    ext x y
    rw [hQ, Matrix.mul_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  have hQ2 : Qᴴ = ρ * Matrix.diagonal (star b) * ρᵀ := by
    rw [hQ1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, hρs]
    have : (ρᵀ)ᴴ = ρ := by rw [← hρs, Matrix.conjTranspose_conjTranspose]
    rw [this, Matrix.mul_assoc]
  set K : Matrix (Torus3D L × Fin k) (Torus3D L × Fin k) ℂ := ρᵀ * r.g * ρ with hK
  have hKa : ∀ l' l, K l' l = r.row (sh l'.2) l'.1 ⬝ᵥ (r.g *ᵥ r.row (sh l.2) l.1) := fun l' l => by
    rw [hK, Matrix.mul_assoc]; rfl
  have hKs : ∀ l' l, K l l' = K l' l := fun l' l => by
    have : Kᵀ = K := by rw [hK, Matrix.transpose_mul, Matrix.transpose_mul, hs, Matrix.transpose_transpose, Matrix.mul_assoc]
    exact congrFun (congrFun this l') l
  have hN : ρᵀ * Traces.matIm r.g * ρ = (2 * Complex.I)⁻¹ • (K - Kᴴ) := by
    have e1 : Kᴴ = ρᵀ * r.gᴴ * ρ := by
      have : (ρᵀ)ᴴ = ρ := by rw [← hρs, Matrix.conjTranspose_conjTranspose]
      rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, this, hρs, Matrix.mul_assoc]
    rw [Traces.matIm, e1, hK, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  have hN2 : ∀ l' l, (ρᵀ * Traces.matIm r.g * ρ) l' l = (2 * Complex.I)⁻¹ * (K l' l - conj (K l' l)) := fun l' l => by
    rw [hN, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, hKs, smul_eq_mul]; rfl
  have hT : Matrix.trace (Traces.matIm r.g * Q * Traces.matIm r.g * Qᴴ) = ∑ l', ∑ l, conj (b l') * b l * ((2 * Complex.I)⁻¹ * (K l' l - conj (K l' l))) ^ 2 := by
    have e2 : Traces.matIm r.g * Q * Traces.matIm r.g * Qᴴ = (Traces.matIm r.g * ρ * Matrix.diagonal b * (ρᵀ * Traces.matIm r.g * ρ) * Matrix.diagonal (star b)) * ρᵀ := by
      rw [hQ2, hQ1]; simp only [Matrix.mul_assoc]
    have e3 : ρᵀ * (Traces.matIm r.g * ρ * Matrix.diagonal b * (ρᵀ * Traces.matIm r.g * ρ) * Matrix.diagonal (star b)) =
        ((ρᵀ * Traces.matIm r.g * ρ) * Matrix.diagonal b * (ρᵀ * Traces.matIm r.g * ρ)) * Matrix.diagonal (star b) := by simp only [Matrix.mul_assoc]
    rw [e2, Matrix.trace_mul_comm, e3, Matrix.trace]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, hN2, hN2, hKs, Pi.star_apply]
    change _ * conj (b l') = _
    ring
  have hI : ((2 * Complex.I)⁻¹) ^ 2 = -(1 / 4 : ℂ) := by rw [inv_pow, mul_pow, Complex.I_sq]; norm_num
  have h1 : (lavg fun l => conj (b l) * (toC (r.C sh T) *ᵥ b) l) = (((L : ℝ) ^ 3)⁻¹ : ℝ) * ∑ l', ∑ l, conj (b l') * b l * (T * (K l' l * conj (K l' l))) := by
    rw [lavg]; congr 1
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ * (((T * ‖r.row (sh l'.2) l'.1 ⬝ᵥ (r.g *ᵥ r.row (sh l.2) l.1)‖ ^ 2 : ℝ) : ℂ) * _) = _
    rw [← hKa, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have h2 : (lavg fun l => conj (b l) * (r.C' sh T *ᵥ b) l) = (((L : ℝ) ^ 3)⁻¹ : ℝ) * ∑ l', ∑ l, conj (b l') * b l * (T * (K l' l) ^ 2) := by
    rw [lavg]; congr 1
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ * ((T : ℂ) * (r.row (sh l'.2) l'.1 ⬝ᵥ (r.g *ᵥ r.row (sh l.2) l.1)) ^ 2 * _) = _
    rw [← hKa]; ring
  have h3 : conj (lavg fun l => b l * (r.C' sh T *ᵥ fun l => conj (b l)) l) = (((L : ℝ) ^ 3)⁻¹ : ℝ) * ∑ l', ∑ l, conj (b l') * b l * (T * (conj (K l' l)) ^ 2) := by
    rw [lavg, map_mul, Complex.conj_ofReal, map_sum]; congr 1
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change conj (_ * ((T : ℂ) * (r.row (sh l'.2) l'.1 ⬝ᵥ (r.g *ᵥ r.row (sh l.2) l.1)) ^ 2 * _)) = _
    rw [← hKa]
    simp only [map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]; ring
  rw [h1, h2, h3, hT]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_pow, hI]; push_cast; ring

end

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ} {k : ℕ} (sh : Fin k → Shape)

lemma eta_conj (m : Fin k) (n : ℕ) (ω : R.Ω) (E : ℝ) (i : Torus3D (R.L n)) : conj (R.eta sh m n ω E i) = R.eta sh m n ω E i := by
  rw [eta, Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal]; congr 1; exact Complex.conj_ofReal _

lemma phase_one (R : RunData σ u v) : R.PhaseT 0 (fun _ _ => 1) fun _ _ => 1 where
  norm_one _ _ := by simp
  shift _ _ _ := by simp
  lim w := by simp [dotp]

/-- **Two insertions**, (22). -/
theorem im22 (h : R.Ctx c C θ e δ) (hr : R.Rows e) {μ : ℝ → ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (H : R.Hom c C θ μ A) : R.Im22 μ := by
  intro Q hQ hA hs
  obtain ⟨k, sh, b, hsh, lb, eQ⟩ := symF_of h hQ hA hs
  have hcol := collapse sh h hr H R.phase_one lb
  have lb' := lb
  choose Bb hBb0 hBb _ using lb'
  set B : ℝ := ∑ m, Bb m with hBd
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ => hBb0 m
  have hB : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ m x, ‖b m n z.1 z.2 x‖ ≤ B := by
    filter_upwards [eventually_all.2 hBb] with n hn z hz m x
    exact (hn m z hz x).trans (Finset.single_le_sum (fun m _ => hBb0 m) (Finset.mem_univ m))
  have s1 := sq_neg0 sh h hr hsh (f := fun n ω E l => b l.2 n ω E l.1) hB0 (hB.mono fun n hn z hz l => hn z hz _ _)
  have s2 := sq_neg0 sh h hr hsh (f := fun n ω E l => conj (b l.2 n ω E l.1)) hB0 (hB.mono fun n hn z hz l => by rw [RCLike.norm_conj]; exact hn z hz _ _)
  have hkB : 0 ≤ (k : ℝ) * B := by positivity
  refine (((hcol.smul (show 0 ≤ 1 / 2 * (k * B) by positivity)).add (s1.smul (show 0 ≤ 1 / 4 * (k * B) by positivity))).add (s2.smul (show 0 ≤ 1 / 4 * (k * B) by positivity))).mono' ?_
  filter_upwards [eQ, hB] with n eQ hB z hz
  have hk := h.krec hz
  set r := R.fin n z.1 z.2 with hrd
  set bb : Torus3D (R.L n) × Fin k → ℂ := fun l => b l.2 n z.1 z.2 l.1 with hbb
  have hbB : ∀ l, ‖bb l‖ ≤ B := fun l => hB z hz _ _
  have hcB : ∀ l, ‖conj (bb l)‖ ≤ B := fun l => by rw [RCLike.norm_conj]; exact hbB l
  set S := R.Sb sh b n z.1 z.2 with hS
  set a := amp μ A 0 z.2 with ha
  have ha' : a = (μ z.2)⁻¹ := by rw [ha, amp]; simp [qf]
  have hid := ins_id (T := R.T n) hk.fin.symm hsh (b := bb) (eQ z hz)
  -- the average of `G Q`
  have hSt : cavg (R.L n) (fun x => (R.Gf n z.1 z.2 * Q n z.1 z.2) x x) = S := by
    have e1 : ∀ x, (R.Gf n z.1 z.2 * Q n z.1 z.2) x x = ∑ y, ∑ m, ∑ i, R.Gf n z.1 z.2 x y * (b m n z.1 z.2 i * (r.row (sh m) i y * r.row (sh m) i x)) := fun x => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [eQ z hz, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
    have e2 : ∀ m i, R.eta sh m n z.1 z.2 i * b m n z.1 z.2 i = ∑ x, ∑ y, R.Gf n z.1 z.2 x y * (b m n z.1 z.2 i * (r.row (sh m) i y * r.row (sh m) i x)) := fun m i => by
      rw [eta_eq sh h m hz, pol, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Pi.star_apply, row_real hsh]; ring
    rw [hS, Sb]
    simp only [cavg]
    rw [← Finset.mul_sum]
    congr 1
    simp only [e1, e2]
    calc _ = ∑ x, ∑ m, ∑ y, ∑ i, R.Gf n z.1 z.2 x y * (b m n z.1 z.2 i * (r.row (sh m) i y * r.row (sh m) i x)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ m, ∑ x, ∑ y, ∑ i, R.Gf n z.1 z.2 x y * (b m n z.1 z.2 i * (r.row (sh m) i y * r.row (sh m) i x)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun m _ => (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
  -- the main term
  set Er : Torus3D (R.L n) × Fin k → ℂ := fun l => (toC (r.C sh (R.T n)) *ᵥ fun l' => 1 * b l'.2 n z.1 z.2 l'.1) l - (a : ℂ) * S * (1 * R.eta sh l.2 n z.1 z.2 l.1) with hEr
  have hCb : toC (r.C sh (R.T n)) *ᵥ bb = Er + fun l => (a : ℂ) * S * R.eta sh l.2 n z.1 z.2 l.1 := by
    funext l; rw [hEr, hbb]; simp only [Pi.add_apply, one_mul]; ring
  have hmain : (lavg fun l => conj (bb l) * (toC (r.C sh (R.T n)) *ᵥ bb) l) = (lavg fun l => conj (bb l) * Er l) + ((a * ‖S‖ ^ 2 : ℝ) : ℂ) := by
    have e3 : (lavg fun l => conj (bb l) * ((a : ℂ) * S * R.eta sh l.2 n z.1 z.2 l.1)) = (a : ℂ) * S * conj S := by
      have hcS : conj S = ∑ m, conj (cavg (R.L n) fun i => R.eta sh m n z.1 z.2 i * b m n z.1 z.2 i) := by rw [hS, Sb, map_sum]
      rw [lavg_eq, hcS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← cavg_conj, ← cavg_smul]; congr 1; funext i
      rw [map_mul, eta_conj]; ring
    rw [show ((a * ‖S‖ ^ 2 : ℝ) : ℂ) = (a : ℂ) * S * conj S by rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring, ← e3, hCb]
    simp only [lavg, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hre : R.T n / (R.L n : ℝ) ^ 3 * (Matrix.trace (R.Gf n z.1 z.2 * Q n z.1 z.2 * R.Gf n z.1 z.2 * (Q n z.1 z.2)ᴴ)).re - ‖S‖ ^ 2 / (2 * μ z.2) =
      (1 / 2 * (lavg fun l => conj (bb l) * Er l) - 1 / 4 * (lavg fun l => conj (bb l) * (r.C' sh (R.T n) *ᵥ bb) l) -
        1 / 4 * conj (lavg fun l => bb l * (r.C' sh (R.T n) *ᵥ fun l => conj (bb l)) l)).re := by
    have e4 := congrArg Complex.re hid
    rw [Complex.re_ofReal_mul, hmain] at e4
    change R.T n / (R.L n : ℝ) ^ 3 * (Matrix.trace (Traces.matIm r.g * Q n z.1 z.2 * Traces.matIm r.g * (Q n z.1 z.2)ᴴ)).re - _ = _
    rw [e4, mul_add, show (1 / 2 : ℂ) * ((a * ‖S‖ ^ 2 : ℝ) : ℂ) = ((‖S‖ ^ 2 / (2 * μ z.2) : ℝ) : ℂ) by rw [ha', mul_comm 2 (μ z.2), ← div_div]; push_cast; ring]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]; ring
  rw [hSt, hre]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_))
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul (by norm_num) (norm_lavg_le hB0 hcB) (norm_nonneg _) (by norm_num)
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul (by norm_num) (norm_lavg_le hB0 hcB) (norm_nonneg _) (by norm_num)
  · rw [norm_mul, RCLike.norm_conj, mul_assoc]
    refine mul_le_mul (by norm_num) (norm_lavg_le hB0 hbB) (norm_nonneg _) (by norm_num)

end RunData

end

end Anderson3D.Diffu
