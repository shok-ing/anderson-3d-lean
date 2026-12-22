import Anderson3D.DensMesh

/-!
# Site densities: the difference of the endpoint inverse and the true resolvent at one energy

`wdiff` is the entry `(x, π x)` of `U - R`, cut off to both ends active; `U` has the stored damping. `wdiff_sum_le` :
off finitely many energies, `wdiff` is a combination of entries with constant dampings (the terms with `mesh`), up to an
error whose sum over the torus is bounded by `errE`.
-/

namespace Anderson3D.Dens

open scoped BigOperators Matrix
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator
open AndersonTools

noncomputable section

/-- Energies within `Δ` of a cut. -/
def nearCut (S : Finset ℝ) (Δ : ℝ) : Set ℝ := ⋃ s ∈ S, Icc (s - Δ) (s + Δ)

lemma nearCut_measurable (S : Finset ℝ) (Δ : ℝ) : MeasurableSet (nearCut S Δ) :=
  S.measurableSet_biUnion fun _ _ => measurableSet_Icc

lemma nearCut_volume (S : Finset ℝ) (Δ : ℝ) : volume (nearCut S Δ) ≤ ENNReal.ofReal (S.card * (2 * Δ)) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [Real.volume_Icc]
  rw [Finset.sum_congr rfl fun s _ => by rw [show s + Δ - (s - Δ) = 2 * Δ by ring], Finset.sum_const, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

lemma sameCell_of_notMem {S : Finset ℝ} {Δ E E' : ℝ} (h : E ∉ nearCut S Δ) (hE : |E - E'| < Δ) :
    Replay.sameCell S E E' := fun c hc => by
  have h1 : ¬ (c - Δ ≤ E ∧ E ≤ c + Δ) := fun h2 => h (mem_iUnion₂.mpr ⟨c, hc, h2⟩)
  have h3 := abs_lt.mp hE
  constructor
  · intro h2
    by_contra h4
    exact h1 ⟨by linarith, by linarith⟩
  · intro h2
    by_contra h4
    exact h1 ⟨by linarith, by linarith⟩

/-- Indicator of the bad pairs: site in the mask, or energy near a cut of its frozen record. -/
def badI {ι : Type*} [DecidableEq ι] (M : Finset ι) (S : ι → Finset ℝ) (Δ : ℝ) (i : ι) (E : ℝ) : ℝ :=
  if i ∈ M then 1 else (nearCut (S i) Δ).indicator (fun _ => 1) E

section BadI

variable {ι : Type*} [DecidableEq ι] (M : Finset ι) (S : ι → Finset ℝ) (Δ : ℝ) (i : ι)

lemma badI_nonneg (E : ℝ) : 0 ≤ badI M S Δ i E := by
  unfold badI; split_ifs
  · exact zero_le_one
  · exact indicator_nonneg (fun _ _ => zero_le_one) E

lemma badI_le_one (E : ℝ) : badI M S Δ i E ≤ 1 := by
  unfold badI; split_ifs
  · exact le_rfl
  · exact indicator_le_self' (fun _ _ => zero_le_one) E |>.trans le_rfl

lemma badI_measurable : Measurable (badI M S Δ i) := by
  unfold badI; split_ifs
  · exact measurable_const
  · exact measurable_const.indicator (nearCut_measurable _ _)

lemma badI_cases (E : ℝ) : badI M S Δ i E = 1 ∨ (i ∉ M ∧ E ∉ nearCut (S i) Δ) := by
  unfold badI
  by_cases h : i ∈ M
  · left; rw [ite_eq_left h]
  · by_cases h2 : E ∈ nearCut (S i) Δ
    · left; rw [ite_eq_right h, indicator_of_mem h2]
    · exact Or.inr ⟨h, h2⟩

end BadI

namespace Horizon

variable {L : ℕ} [NeZero L] (Rh : Horizon L)

/-- Entry `(x, π x)` of `U - R` with both ends active. `U` is the inverse with the stored damping. -/
def wdiff (σ t : ℝ) (η : Torus3D L → Bool) (a : Rh.Aux) (π : Torus3D L → Torus3D L) (E : ℝ) (x : Torus3D L) : ℂ :=
  if x ∈ Rh.A η a E ∧ π x ∈ Rh.A η a E then
    (Rh.endOp σ t η a E)⁻¹ x (π x) - torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) x (π x) else 0

/-- Mask of index `n`. -/
def mask (n : ℕ) (η : Torus3D L → Bool) (a : Rh.Aux) : Finset (Torus3D L) := Rh.V n a ∪ Rh.Y n η a

/-- The part of the difference which is lost between `U` and `V`. -/
def uvE (σ t e c_W C_W C_U ε : ℝ) (n : ℕ) (η : Torus3D L → Bool) (a : Rh.Aux) (E : ℝ) : ℝ :=
  Fintype.card (Torus3D L) * (2 * ε * cQ σ e c_W C_W C_U ^ n) +
    18 * (1 + (C_W + 2) * (C_W + 1)) / c_W * ∑ b ∈ Rh.mask n η a, qT L σ t η b E

variable {Rh} {σ t u v c_W C_W C_U ε : ℝ}

lemma qT_nn (ht : 0 < t) (η : Torus3D L → Bool) (i : Torus3D L) (E : ℝ) : 0 ≤ qT L σ t η i E := by
  rw [← qR_eq_qT]; exact qR_nonneg (torusHam_herm L σ η) E ht i

lemma dres_end (η : Torus3D L → Bool) (a : Rh.Aux) (E : ℝ) :
    (Rh.endOp σ t η a E)⁻¹ = dres (torusHam3DOf L σ η) (fun i => (t : ℂ) * Rh.r η a E i) E := rfl

/-- `U` against `V`, summed over the torus. -/
lemma uv_le (hB : Rh.Bounds C_W) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c_W) (hC : 0 ≤ C_W)
    (hCU : 0 ≤ C_U) {e E : ℝ} (hE : |E| ≤ e) {n : ℕ} (hn : 1 ≤ n) {η : Torus3D L → Bool} {a : Rh.Aux}
    (h1 : (∀ i ∈ Rh.A η a E, c_W ≤ (Rh.r η a E i).im) ∧
      ((Rh.A η a E).Nonempty → ∃ U : Matrix (Torus3D L) (Torus3D L) ℂ,
        Rh.endOp σ t η a E * U = 1 ∧ U * Rh.endOp σ t η a E = 1 ∧ ∀ i ∈ Rh.A η a E, (U i i).im ≤ C_U))
    (h2 : (torusGoodSet L (Rh.A η a E) n)ᶜ ⊆ Rh.V n a ∪ Rh.Y n η a) {π : Torus3D L → Torus3D L}
    (hπ : Function.Injective π) :
    ∑ x, (if x ∈ Rh.A η a E ∧ π x ∈ Rh.A η a E then ‖(Rh.endOp σ t η a E)⁻¹ x (π x) -
      dres (torusHam3DOf L σ η) (dV t ε (Rh.r η a E)) E x (π x)‖ else 0) ≤ Rh.uvE σ t e c_W C_W C_U ε n η a E := by
  have hc6 : 0 ≤ 18 * (1 + (C_W + 2) * (C_W + 1)) / c_W := by positivity
  by_cases hA : (Rh.A η a E).Nonempty
  · obtain ⟨U, e1, e2, e3⟩ := h1.2 hA
    have eU : (Rh.endOp σ t η a E)⁻¹ = U := Matrix.inv_eq_right_inv e1
    rw [eU]
    refine (uv_sum_le σ η ht ht1 hε hε1 hc hC hCU hE (hB.r_off η a E) (hB.r_norm η a E) (hB.r_im η a E) h1.1 e1 e2 e3 hn
      hπ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc6))
    exact Finset.sum_le_sum_of_subset_of_nonneg h2 fun b _ _ => qT_nn ht η b E
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have : ∀ x : Torus3D L, ¬ (x ∈ Rh.A η a E ∧ π x ∈ Rh.A η a E) := fun x hx => by simp [hA] at hx
    simp only [this, ↓reduceIte, Finset.sum_const_zero]
    unfold uvE
    have := cQ_nonneg (σ := σ) (e := e) (C_W := C_W) hc hCU
    exact add_nonneg (by positivity) (mul_nonneg hc6 (Finset.sum_nonneg fun b _ => qT_nn ht η b E))

/-- The full error at one energy. -/
def errE (Rh : Horizon L) (σ t e c_W C_W C_U ε Δ : ℝ) (n l : ℕ) (η : Torus3D L → Bool) (a : Rh.Aux)
    (S : Torus3D L → Finset ℝ) (π : Torus3D L → Torus3D L) (E : ℝ) : ℝ :=
  Rh.uvE σ t e c_W C_W C_U ε n η a E +
    (C_W + 2) * (C_W + 1) * ε⁻¹ / 2 * ∑ x, (badI (Rh.mask l η a) S Δ x E + badI (Rh.mask l η a) S Δ (π x) E) *
      (qT L σ t η x E + qT L σ t η (π x) E) +
    ((C_W + 2) * ε⁻¹) ^ 2 * ∑ i, (1 / l + 2 * C_W * badI (Rh.mask l η a) S Δ i E) * qT L σ t η i E

/-- Label of the pair `(x, π x)` in the frozen record of the cell `k`. -/
def labE (Rh : Horizon L) (l : ℕ) (η : Torus3D L → Bool) (a : Rh.Aux) (π : Torus3D L → Torus3D L) (x : Torus3D L)
    (E : ℝ) : ℂ :=
  if x ∈ Rh.Af l η a E ∧ π x ∈ Rh.Af l η a E then 1 else 0

omit [NeZero L] in
lemma labE_norm (l : ℕ) (η : Torus3D L → Bool) (a : Rh.Aux) (π : Torus3D L → Torus3D L) (x : Torus3D L) (E : ℝ) :
    ‖Rh.labE l η a π x E‖ ≤ 1 := by
  unfold labE; split_ifs <;> simp

/-- **Decomposition at one energy.** -/
theorem wdiff_sum_le (hB : Rh.Bounds C_W) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c_W)
    (hC : 0 ≤ C_W) (hCU : 0 ≤ C_U) {e E Δ : ℝ} (hE : |E| ≤ e) (hΔ : 0 < Δ) {N : ℕ} (hE1 : u ≤ E) (hE2 : E ≤ u + N * Δ)
    {n l : ℕ} (hn : 1 ≤ n) {η : Torus3D L → Bool} {a : Rh.Aux}
    (h1 : (∀ i ∈ Rh.A η a E, c_W ≤ (Rh.r η a E i).im) ∧
      ((Rh.A η a E).Nonempty → ∃ U : Matrix (Torus3D L) (Torus3D L) ℂ,
        Rh.endOp σ t η a E * U = 1 ∧ U * Rh.endOp σ t η a E = 1 ∧ ∀ i ∈ Rh.A η a E, (U i i).im ≤ C_U))
    (h2 : (torusGoodSet L (Rh.A η a E) n)ᶜ ⊆ Rh.V n a ∪ Rh.Y n η a)
    (h3 : ∀ i ∉ Rh.V l a ∪ Rh.Y l η a,
      (i ∈ Rh.A η a E ↔ i ∈ Rh.Af l η a E) ∧ ‖Rh.r η a E i - Rh.rf l η a E i‖ ≤ 1 / l)
    {S : Torus3D L → Finset ℝ} (hS : ∀ i E₁ E₂, Replay.sameCell (S i) E₁ E₂ →
      (i ∈ Rh.Af l η a E₁ ↔ i ∈ Rh.Af l η a E₂) ∧ Rh.rf l η a E₁ i = Rh.rf l η a E₂ i)
    {π : Torus3D L → Torus3D L} (hπ : Function.Injective π) :
    ∑ x, ‖Rh.wdiff σ t η a π E x - ∑ k ∈ Finset.range (N + 1), Rh.labE l η a π x (u + k * Δ) * ((mesh u Δ k E : ℂ) *
      (dres (torusHam3DOf L σ η) (dV t ε (Rh.rf l η a (u + k * Δ))) E x (π x) -
        dres (torusHam3DOf L σ η) (fun _ => Complex.I * (t : ℂ)) E x (π x)))‖ ≤
      Rh.errE σ t e c_W C_W C_U ε Δ n l η a S π E := by
  set H := torusHam3DOf L σ η
  have hH : H.IsHermitian := torusHam_herm L σ η
  have hSy : Hᵀ = H := torusHam_symm L σ η
  set M := Rh.mask l η a with hM
  set f : Torus3D L → ℝ := fun i => badI M S Δ i E
  have hf0 : ∀ i, 0 ≤ f i := fun i => badI_nonneg _ _ _ _ _
  set q : Torus3D L → ℝ := fun i => qT L σ t η i E
  have hq0 : ∀ i, 0 ≤ q i := fun i => qT_nn ht η i E
  let U := (Rh.endOp σ t η a E)⁻¹
  let V := dres H (dV t ε (Rh.r η a E)) E
  let Vk : ℕ → Matrix (Torus3D L) (Torus3D L) ℂ := fun k => dres H (dV t ε (Rh.rf l η a (u + k * Δ))) E
  let R := dres H (fun _ => Complex.I * (t : ℂ)) E
  let β : Torus3D L → ℕ → ℂ := fun x k => Rh.labE l η a π x (u + k * Δ)
  let α : Torus3D L → ℂ := fun x => if x ∈ Rh.A η a E ∧ π x ∈ Rh.A η a E then 1 else 0
  have hαn : ∀ x, ‖α x‖ ≤ 1 := fun x => by simp only [α]; split_ifs <;> simp
  have hl0 : (0 : ℝ) ≤ 1 / l := by positivity
  -- records in the cell of the energy
  have good : ∀ k, mesh u Δ k E ≠ 0 → ∀ i, f i = 1 ∨ ((i ∈ Rh.A η a E ↔ i ∈ Rh.Af l η a (u + k * Δ)) ∧
      ‖Rh.r η a E i - Rh.rf l η a (u + k * Δ) i‖ ≤ 1 / l) := fun k hk i => by
    rcases badI_cases M S Δ i E with h | ⟨h, h'⟩
    · exact Or.inl h
    · right
      obtain ⟨g1, g2⟩ := h3 i h
      obtain ⟨g3, g4⟩ := hS i _ _ (sameCell_of_notMem h' (mesh_near hΔ hk))
      exact ⟨g1.trans g3, by rw [← g4]; exact g2⟩
  have hαβ : ∀ k, mesh u Δ k E ≠ 0 → ∀ x, ‖α x - β x k‖ ≤ f x + f (π x) := fun k hk x => by
    have hb : ‖α x - β x k‖ ≤ 1 := by
      simp only [α, β, labE]; split_ifs <;> simp
    rcases good k hk x with h | h
    · linarith [hf0 (π x)]
    · rcases good k hk (π x) with h' | h'
      · linarith [hf0 x]
      · have : α x = β x k := by simp only [α, β, labE, h.1, h'.1]
        rw [this, sub_self, norm_zero]; exact add_nonneg (hf0 _) (hf0 _)
  have hrk : ∀ k, mesh u Δ k E ≠ 0 → ∀ i, ‖Rh.r η a E i - Rh.rf l η a (u + k * Δ) i‖ ≤ 1 / l + 2 * C_W * f i :=
    fun k hk i => by
    rcases good k hk i with h | h
    · have := norm_sub_le (Rh.r η a E i) (Rh.rf l η a (u + k * Δ) i)
      have := hB.r_norm η a E i
      have := hB.rf_norm l η a (u + k * Δ) i
      rw [h]; linarith
    · have := mul_nonneg (mul_nonneg zero_le_two hC) (hf0 i)
      exact h.2.trans (by linarith)
  -- bounds for the matrices
  have hVR : ∀ x, ‖V x (π x) - R x (π x)‖ ≤ (C_W + 2) * (C_W + 1) * ε⁻¹ / 2 * (q x + q (π x)) := fun x => by
    have h := V_sub_R hH E ht hε hε1 hC (hB.r_norm η a E) (hB.r_im η a E) x (π x)
    rw [qR_eq_qT, qR_eq_qT] at h
    refine h.trans (le_of_eq ?_); ring
  have hVk : ∀ k, mesh u Δ k E ≠ 0 → ∑ x, ‖V x (π x) - Vk k x (π x)‖ ≤
      ((C_W + 2) * ε⁻¹) ^ 2 * ∑ i, (1 / l + 2 * C_W * f i) * q i := fun k hk => by
    refine (sum_dres_sub_le hH hSy E ht hε hε1 hC (hB.r_norm η a E) (hB.r_im η a E) (hB.rf_norm l η a _)
      (hB.rf_im l η a _) hπ).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _))
    rw [qR_eq_qT]
    exact mul_le_mul_of_nonneg_right (hrk k hk i) (hq0 i)
  have hsum1 := mesh_sum (u := u) hΔ hE1 hE2
  have hm0 := fun k => mesh_nonneg u Δ k E
  -- one site
  have hx : ∀ x, ‖Rh.wdiff σ t η a π E x -
      ∑ k ∈ Finset.range (N + 1), β x k * ((mesh u Δ k E : ℂ) * (Vk k x (π x) - R x (π x)))‖ ≤
      (if x ∈ Rh.A η a E ∧ π x ∈ Rh.A η a E then ‖U x (π x) - V x (π x)‖ else 0) +
      (C_W + 2) * (C_W + 1) * ε⁻¹ / 2 * ((f x + f (π x)) * (q x + q (π x))) +
      ∑ k ∈ Finset.range (N + 1), mesh u Δ k E * ‖V x (π x) - Vk k x (π x)‖ := fun x => by
    have e1 : Rh.wdiff σ t η a π E x = α x * (U x (π x) - V x (π x)) +
        ∑ k ∈ Finset.range (N + 1), (mesh u Δ k E : ℂ) * (α x * (V x (π x) - R x (π x))) := by
      have hs : (∑ k ∈ Finset.range (N + 1), (mesh u Δ k E : ℂ)) = 1 := by exact_mod_cast hsum1
      rw [← Finset.sum_mul, hs]
      unfold wdiff
      rw [← dres_R_eq]
      simp only [α]
      split_ifs
      · ring
      · ring
    have e2 : Rh.wdiff σ t η a π E x -
        ∑ k ∈ Finset.range (N + 1), β x k * ((mesh u Δ k E : ℂ) * (Vk k x (π x) - R x (π x))) =
        α x * (U x (π x) - V x (π x)) + ∑ k ∈ Finset.range (N + 1), (mesh u Δ k E : ℂ) *
          ((α x - β x k) * (V x (π x) - R x (π x)) + β x k * (V x (π x) - Vk k x (π x))) := by
      rw [e1, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e2]
    have e3 : ‖α x * (U x (π x) - V x (π x))‖ ≤
        (if x ∈ Rh.A η a E ∧ π x ∈ Rh.A η a E then ‖U x (π x) - V x (π x)‖ else 0) := by
      simp only [α]; split_ifs <;> simp
    have e4 : ∀ k ∈ Finset.range (N + 1), ‖(mesh u Δ k E : ℂ) *
        ((α x - β x k) * (V x (π x) - R x (π x)) + β x k * (V x (π x) - Vk k x (π x)))‖ ≤
        mesh u Δ k E * ((C_W + 2) * (C_W + 1) * ε⁻¹ / 2 * ((f x + f (π x)) * (q x + q (π x)))) +
          mesh u Δ k E * ‖V x (π x) - Vk k x (π x)‖ := fun k _ => by
      by_cases hk : mesh u Δ k E = 0
      · simp [hk]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm0 k), ← mul_add]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hm0 k)
        · rw [norm_mul]
          refine (mul_le_mul (hαβ k hk x) (hVR x) (norm_nonneg _) (add_nonneg (hf0 _) (hf0 _))).trans (le_of_eq ?_)
          ring
        · rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (labE_norm _ _ _ _ _ _)
    refine (norm_add_le _ _).trans ?_
    rw [add_assoc]
    refine add_le_add e3 ((norm_sum_le _ _).trans ((Finset.sum_le_sum e4).trans (le_of_eq ?_)))
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  unfold errE
  refine add_le_add (add_le_add (uv_le hB ht ht1 hε hε1 hc hC hCU hE hn h1 h2 hπ) le_rfl) ?_
  have hK : 0 ≤ ((C_W + 2) * ε⁻¹) ^ 2 * ∑ i, (1 / l + 2 * C_W * f i) * q i :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg
      (add_nonneg hl0 (mul_nonneg (mul_nonneg zero_le_two hC) (hf0 i))) (hq0 i))
  calc ∑ k ∈ Finset.range (N + 1), ∑ x, mesh u Δ k E * ‖V x (π x) - Vk k x (π x)‖
      ≤ ∑ k ∈ Finset.range (N + 1), mesh u Δ k E *
          (((C_W + 2) * ε⁻¹) ^ 2 * ∑ i, (1 / l + 2 * C_W * f i) * q i) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.mul_sum]
        by_cases hk : mesh u Δ k E = 0
        · simp [hk]
        · exact mul_le_mul_of_nonneg_left (hVk k hk) (hm0 k)
    _ = _ := by rw [← Finset.sum_mul, hsum1, one_mul]

end Horizon

end

end Anderson3D.Dens
