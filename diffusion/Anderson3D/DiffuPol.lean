import Anderson3D.DiffuCollDef

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: polarization

`pol r H o i`: value of the form `H` on the measurement row of shape `o` at `i`. `PolF Φ`: `Φ(H)_x` is a finite sum of
local coefficients times such values, for every `H`. `polF_mat`: this holds for `(U H V*)_{xx}` with local matrices `U`, `V`
whose columns are carried by the active set. `eta_eq`: `pol` of the imaginary part of the Green matrix is `eta`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

section

variable {L : ℕ} [NeZero L]

/-- `row · H · conj row`. -/
def pol (r : StageRec L) (H : Matrix (Torus3D L) (Torus3D L) ℂ) (o : Shape) (i : Torus3D L) : ℂ := r.row o i ⬝ᵥ (H *ᵥ star (r.row o i))

lemma pol_eq {r : StageRec L} (H : Matrix (Torus3D L) (Torus3D L) ℂ) (o : Shape) (i : Torus3D L) : pol r H o i =
    if i ∈ r.D ∧ i + projTorus L o.1 ∈ r.D then H i i + conj (coef o.2) * H i (i + projTorus L o.1) + coef o.2 * H (i + projTorus L o.1) i +
      coef o.2 * conj (coef o.2) * H (i + projTorus L o.1) (i + projTorus L o.1) else 0 := by
  rw [pol, row_dot, StageRec.row]
  split_ifs
  · have : star (Pi.single i 1 + coef o.2 • Pi.single (i + projTorus L o.1) 1 : Torus3D L → ℂ) = Pi.single i 1 + conj (coef o.2) • Pi.single (i + projTorus L o.1) 1 := by
      rw [star_add, star_smul, Pi.star_single, Pi.star_single, star_one]; rfl
    rw [this, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul]
    ring
  · rfl

/-- Polarization at two active sites. -/
lemma pol_id {r : StageRec L} (H : Matrix (Torus3D L) (Torus3D L) ℂ) {a : Torus3D L} {w : Site3D} (ha : a ∈ r.D) (hb : a + projTorus L w ∈ r.D) :
    H a (a + projTorus L w) = 1 / 2 * pol r H (w, false) a + Complex.I / 2 * pol r H (w, true) a - (1 + Complex.I) / 8 * pol r H (0, false) a -
      (1 + Complex.I) / 8 * pol r H (0, false) (a + projTorus L w) := by
  simp only [pol_eq, projTorus_zero', add_zero, ha, hb, and_self, ite_true, coef, Bool.false_eq_true, ite_false, map_one, Complex.conj_I]
  linear_combination (1 / 2 * H a (a + projTorus L w) - 1 / 2 * H (a + projTorus L w) a + Complex.I / 2 * H (a + projTorus L w) (a + projTorus L w)) * Complex.I_sq

end

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

/-- Functionals of a matrix that are finite sums of local coefficients times values on measurement rows. -/
def PolF (R : RunData σ u v) (Φ : ∀ n, R.Ω → ℝ → Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ → Torus3D (R.L n) → ℂ) : Prop :=
  ∃ (k : ℕ) (sh : Fin k → Shape) (sf : Fin k → Site3D) (γ : Fin k → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ), (∀ j, R.Loc (γ j)) ∧
    ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ H x, Φ n z.1 z.2 H x = ∑ j, γ j n z.1 z.2 x * pol (R.fin n z.1 z.2) H (sh j) (x + projTorus (R.L n) (sf j))

namespace PolF

variable {Φ Ψ : ∀ n, R.Ω → ℝ → Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ → Torus3D (R.L n) → ℂ}

lemma zero : R.PolF fun _ _ _ _ _ => 0 := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, Eventually.of_forall fun n z _ H x => by simp⟩

lemma congr (h : R.PolF Φ) (hg : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ H x, Ψ n z.1 z.2 H x = Φ n z.1 z.2 H x) : R.PolF Ψ := by
  obtain ⟨k, sh, sf, γ, h1, h2⟩ := h
  refine ⟨k, sh, sf, γ, h1, ?_⟩
  filter_upwards [h2, hg] with n h2 hg z hz H x
  rw [hg z hz, h2 z hz]

lemma single {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hβ : R.Loc β) (o : Shape) (s : Site3D) :
    R.PolF fun n ω E H x => β n ω E x * pol (R.fin n ω E) H o (x + projTorus (R.L n) s) :=
  ⟨1, fun _ => o, fun _ => s, fun _ => β, fun _ => hβ, Eventually.of_forall fun n z _ H x => by simp⟩

lemma add (h : R.PolF Φ) (g : R.PolF Ψ) : R.PolF fun n ω E H x => Φ n ω E H x + Ψ n ω E H x := by
  obtain ⟨k, sh, sf, γ, h1, h2⟩ := h
  obtain ⟨k', sh', sf', γ', g1, g2⟩ := g
  refine ⟨k + k', Fin.append sh sh', Fin.append sf sf', Fin.append γ γ', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact g1 i
  · filter_upwards [h2, g2] with n h2 g2 z hz H x
    rw [Fin.sum_univ_add, h2 z hz, g2 z hz]
    simp only [Fin.append_left, Fin.append_right]

lemma sum {ι : Type*} (t : Finset ι) {Φ : ι → ∀ n, R.Ω → ℝ → Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ → Torus3D (R.L n) → ℂ} (h : ∀ i ∈ t, R.PolF (Φ i)) :
    R.PolF fun n ω E H x => ∑ i ∈ t, Φ i n ω E H x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert a t ha ih =>
    have := (h a (Finset.mem_insert_self a t)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using this

end PolF

/-- Entry of `H` at displaced sites, with masks. -/
lemma polF_entry (h : R.Ctx c C θ e δ) {β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hβ : R.Loc β) (w w' : Site3D) :
    R.PolF fun n ω E H x => β n ω E x * ((if x + projTorus (R.L n) w ∈ (R.fin n ω E).D then 1 else 0) * (if x + projTorus (R.L n) w' ∈ (R.fin n ω E).D then 1 else 0)) *
      H (x + projTorus (R.L n) w) (x + projTorus (R.L n) w') := by
  have hm := (((Loc.mask h).shift h.pr w).mul ((Loc.mask h).shift h.pr w'))
  have hγ := hβ.mul hm
  refine ((((PolF.single (hγ.smul h.bs (1 / 2)) (w' - w, false) w).add (PolF.single (hγ.smul h.bs (Complex.I / 2)) (w' - w, true) w)).add
    (PolF.single (hγ.smul h.bs (-((1 + Complex.I) / 8))) (0, false) w)).add (PolF.single (hγ.smul h.bs (-((1 + Complex.I) / 8))) (0, false) w')).congr ?_
  refine Eventually.of_forall fun n z _ H x => ?_
  have e : x + projTorus (R.L n) w + projTorus (R.L n) (w' - w) = x + projTorus (R.L n) w' := by rw [add_assoc, ← projTorus_add', add_sub_cancel]
  by_cases h1 : x + projTorus (R.L n) w ∈ (R.fin n z.1 z.2).D
  · by_cases h2 : x + projTorus (R.L n) w' ∈ (R.fin n z.1 z.2).D
    · have := pol_id (r := R.fin n z.1 z.2) H h1 (w := w' - w) (by rw [e]; exact h2)
      rw [e] at this
      rw [this, ite_eq_left h1, ite_eq_left h2]; ring
    · rw [ite_eq_right h2]; ring
  · rw [ite_eq_right h1]; ring

/-- A local matrix with its columns masked. -/
lemma actC_masked {V : R.MatF} {F : Finset Site3D} {β : Site3D → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ}
    (hV : ∀ᶠ n in atTop, ∀ z ∈ R.S n, V n z.1 z.2 = locMat F fun w => β w n z.1 z.2) (hA : R.ActC V) :
    ∀ᶠ n in atTop, ∀ z ∈ R.S n, V n z.1 z.2 = locMat F fun w x => β w n z.1 z.2 x * if x + projTorus (R.L n) w ∈ (R.fin n z.1 z.2).D then 1 else 0 := by
  filter_upwards [hV, hA] with n h1 h2 z hz
  ext x y
  by_cases hy : y ∈ (R.fin n z.1 z.2).D
  · rw [h1 z hz, locMat, locMat]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with a b
    · rw [mul_one]
    · exact absurd (a ▸ hy) b
    · rfl
  · rw [h2 z hz x y hy, locMat]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    split_ifs with a b
    · exact absurd (a ▸ b) hy
    · rw [mul_zero]
    · rfl

lemma locMat_apply {L : ℕ} [NeZero L] (F : Finset Site3D) (β : Site3D → Torus3D L → ℂ) (x : Torus3D L) (f : Torus3D L → ℂ) :
    ∑ y, locMat F β x y * f y = ∑ w ∈ F, β w x * f (x + projTorus L w) := by
  simp only [locMat, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => by rw [Finset.sum_ite_eq' Finset.univ (x + projTorus L w) fun y => β w x * f y, ite_eq_left (Finset.mem_univ _)]

/-- **Polarization of `(U H V*)_{xx}`.** -/
theorem polF_mat (h : R.Ctx c C θ e δ) {U V : R.MatF} (hU : R.LocMat U) (hU' : R.ActC U) (hV : R.LocMat V) (hV' : R.ActC V) :
    R.PolF fun n ω E H x => (U n ω E * H * (V n ω E)ᴴ) x x := by
  obtain ⟨F, β, h1, h2⟩ := hU
  obtain ⟨F', β', h1', h2'⟩ := hV
  refine (PolF.sum F fun w hw => PolF.sum F' fun w' hw' => polF_entry h ((h1 w hw).mul (h1' w' hw').conj) w w').congr ?_
  filter_upwards [actC_masked h2 hU', actC_masked h2' hV'] with n g g' z hz H x
  rw [g z hz, g' z hz, Matrix.mul_assoc, Matrix.mul_apply, locMat_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  have e : ∑ y, H (x + projTorus (R.L n) w) y * star (locMat F' (fun w x => β' w n z.1 z.2 x * if x + projTorus (R.L n) w ∈ (R.fin n z.1 z.2).D then 1 else 0) x y) =
      star (∑ y, locMat F' (fun w x => β' w n z.1 z.2 x * if x + projTorus (R.L n) w ∈ (R.fin n z.1 z.2).D then 1 else 0) x y * star (H (x + projTorus (R.L n) w) y)) := by
    rw [star_sum]; exact Finset.sum_congr rfl fun y _ => by rw [star_mul, star_star]
  rw [e, locMat_apply, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [star_mul, star_star, star_mul]
  have e2 : star (if x + projTorus (R.L n) w' ∈ (R.fin n z.1 z.2).D then (1 : ℂ) else 0) = if x + projTorus (R.L n) w' ∈ (R.fin n z.1 z.2).D then (1 : ℂ) else 0 := by
    split_ifs <;> simp
  rw [e2]
  change _ * (_ * (_ * conj _)) = _
  ring

variable {k : ℕ} (sh : Fin k → Shape)

/-- **The weights are the squared lengths in the imaginary part of the Green matrix.** -/
theorem eta_eq (h : R.Ctx c C θ e δ) (m : Fin k) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) (i : Torus3D (R.L n)) :
    R.eta sh m n z.1 z.2 i = pol (R.fin n z.1 z.2) (R.Gf n z.1 z.2) (sh m) i := by
  have hk := h.krec hz
  have hw : R.Gf n z.1 z.2 = (R.T n : ℂ) • ((R.fin n z.1 z.2).g * Matrix.diagonal (fun x => ((R.fin n z.1 z.2).d x : ℂ)) * (R.fin n z.1 z.2).gᴴ) :=
    h.rc.ward n _ le_rfl z hz
  have hs : (R.fin n z.1 z.2).gᵀ = (R.fin n z.1 z.2).g := hk.fin.symm
  set r := R.fin n z.1 z.2
  set ρ := r.row (sh m) i with hρ
  have e1 : ρ ⬝ᵥ ((r.g * Matrix.diagonal (fun x => (r.d x : ℂ)) * r.gᴴ) *ᵥ star ρ) = ∑ x, (r.d x : ℂ) * ((‖(r.g *ᵥ ρ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]
    have e2 : r.gᴴ *ᵥ star ρ = star (r.g *ᵥ ρ) := by
      funext x
      rw [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, star_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [Matrix.conjTranspose_apply, Pi.star_apply, star_mul, hk.g_symm y x, mul_comm]
    rw [e2, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec_diagonal, Pi.star_apply, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change _ * (_ * conj _) = _
    ring
  rw [pol, hw, Matrix.smul_mulVec, dotProduct_smul, e1, eta, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ((R.T n * r.a x * ‖(r.g *ᵥ ρ) x‖ ^ 2 : ℝ) : ℂ) * (r.p x : ℂ) = _
  have e3 : r.a x * r.p x = r.d x := by
    by_cases hx : x ∈ r.D
    · have := hk.fin.c0.trans_le (hk.fin.bounds x hx).1
      rw [StageRec.p]; field_simp
    · rw [(hk.fin.supp x hx).1, (hk.fin.supp x hx).2, zero_mul]
  rw [← e3]; push_cast; ring

/-- `x ↦ (U G V*)_{xx}` is local. -/
theorem Loc.quad (h : R.Ctx c C θ e δ) (hr : R.Rows e) {U V : R.MatF} (hU : R.LocMat U) (hU' : R.ActC U) (hV : R.LocMat V) (hV' : R.ActC V) :
    R.Loc fun n ω E x => (U n ω E * R.Gf n ω E * (V n ω E)ᴴ) x x := by
  obtain ⟨k, sh, sf, γ, h1, h2⟩ := polF_mat h hU hU' hV hV'
  refine (Loc.sum h.bs Finset.univ fun j _ => (h1 j).mul ((Loc.eta sh h hr j).shift h.pr (sf j))).congr ?_
  filter_upwards [h2] with n h2 z hz x
  rw [h2 z hz]
  exact Finset.sum_congr rfl fun j _ => by rw [eta_eq sh h j hz]

end RunData

end

end Anderson3D.Diffu
