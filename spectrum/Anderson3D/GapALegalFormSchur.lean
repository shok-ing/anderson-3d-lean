import Anderson3D.SweepAndReset

/-!
# Part A, O2: Schur elimination over a whole sweep in vector form

All kernels live on one fixed port set `Ω`. `SchurRel S R N` says that `1 - N` (on the survivors
`S`) is the Schur complement of `1 - R`: every `v` supported on `S` extends to `u` with
`R u = N v` on `S` and `R u = u` off `S`. In this form deletions with records and conversions
compose with no inverse, which proves the elimination identity.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D
open AndersonTools
open scoped Matrix

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `1 - N` on `S` is the Schur complement of `1 - R` (vector form). -/
def SchurRel (S : Finset Ω) (R N : Matrix Ω Ω ℂ) : Prop :=
  ∀ v : Ω → ℂ, (∀ i ∉ S, v i = 0) → ∃ u : Ω → ℂ, (∀ i ∈ S, u i = v i) ∧
    (∀ i ∈ S, (R *ᵥ u) i = (N *ᵥ v) i) ∧ ∀ i ∉ S, (R *ᵥ u) i = u i

/-- One deletion step `S → S'` with record `J`: `K' = T_{S \ S'}(K) + J` (vector form). -/
def DelStep (S S' : Finset Ω) (K J K' : Matrix Ω Ω ℂ) : Prop :=
  ∀ v : Ω → ℂ, (∀ i ∉ S', v i = 0) → ∃ v₁ : Ω → ℂ, (∀ i ∉ S, v₁ i = 0) ∧ (∀ i ∈ S', v₁ i = v i) ∧
    (∀ i ∈ S', (K' *ᵥ v) i = (K *ᵥ v₁) i + (J *ᵥ v) i) ∧ ∀ i ∈ S, i ∉ S' → (K *ᵥ v₁) i = v₁ i

/-- `J` has rows and columns in `S` only. -/
def SuppOn (S : Finset Ω) (J : Matrix Ω Ω ℂ) : Prop := ∀ i j, J i j ≠ 0 → i ∈ S ∧ j ∈ S

omit [DecidableEq Ω] in
lemma SuppOn.mulVec_congr {S : Finset Ω} {J : Matrix Ω Ω ℂ} (hJ : SuppOn S J) {u v : Ω → ℂ}
    (h : ∀ i ∈ S, u i = v i) : J *ᵥ u = J *ᵥ v := by
  funext i
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : J i j = 0
  · simp [h0]
  · rw [h j (hJ i j h0).2]

omit [DecidableEq Ω] in
lemma SuppOn.mulVec_off {S : Finset Ω} {J : Matrix Ω Ω ℂ} (hJ : SuppOn S J) (u : Ω → ℂ) {i : Ω}
    (hi : i ∉ S) : (J *ᵥ u) i = 0 :=
  Finset.sum_eq_zero fun j _ => by
    by_cases h0 : J i j = 0
    · simp [h0]
    · exact absurd (hJ i j h0).1 hi

omit [Fintype Ω] [DecidableEq Ω] in
lemma SuppOn.mono {S S' : Finset Ω} (h : S ⊆ S') {J : Matrix Ω Ω ℂ} (hJ : SuppOn S J) : SuppOn S' J :=
  fun i j hij => ⟨h (hJ i j hij).1, h (hJ i j hij).2⟩

omit [DecidableEq Ω] in
lemma SchurRel.refl {S : Finset Ω} (hS : ∀ i, i ∈ S) (R : Matrix Ω Ω ℂ) : SchurRel S R R :=
  fun v _ => ⟨v, fun _ _ => rfl, fun _ _ => rfl, fun i hi => absurd (hS i) hi⟩

omit [DecidableEq Ω] in
/-- **Deletion with record.** Records on survivors may be inserted before earlier eliminations. -/
theorem SchurRel.del {S S' : Finset Ω} (hSS : S' ⊆ S) {R K J K' : Matrix Ω Ω ℂ}
    (h : SchurRel S R K) (hJ : SuppOn S' J) (hd : DelStep S S' K J K') : SchurRel S' (R + J) K' := by
  intro v hv
  obtain ⟨v₁, h0, h1, h2, h3⟩ := hd v hv
  obtain ⟨u, hu1, hu2, hu3⟩ := h v₁ h0
  have huv : ∀ i ∈ S', u i = v i := fun i hi => (hu1 i (hSS hi)).trans (h1 i hi)
  refine ⟨u, huv, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Matrix.add_mulVec, Pi.add_apply, hJ.mulVec_congr huv, hu2 i (hSS hi), h2 i hi]
  · rw [Matrix.add_mulVec, Pi.add_apply, hJ.mulVec_off u hi, add_zero]
    by_cases hiS : i ∈ S
    · rw [hu2 i hiS, h3 i hiS hi, hu1 i hiS]
    · exact hu3 i hiS

/-- **Conversion.** `K' = c K c + M` with `c = 1` on already deleted ports. -/
theorem SchurRel.conv {S : Finset Ω} {R K K' M : Matrix Ω Ω ℂ} (h : SchurRel S R K) (c : Ω → ℂ)
    (hc0 : ∀ i, c i ≠ 0) (hc1 : ∀ i ∉ S, c i = 1) (hM : SuppOn S M)
    (hK' : ∀ i ∈ S, ∀ j ∈ S, K' i j = c i * K i j * c j + M i j) :
    SchurRel S (Matrix.diagonal c * R * Matrix.diagonal c + M) K' := by
  intro v hv
  obtain ⟨u, hu1, hu2, hu3⟩ := h (fun i => c i * v i) (fun i hi => by simp [hv i hi])
  have hdiag : ∀ (A : Matrix Ω Ω ℂ) (x : Ω → ℂ) (i : Ω),
      ((Matrix.diagonal c * A * Matrix.diagonal c) *ᵥ x) i = c i * (A *ᵥ fun j => c j * x j) i := by
    intro A x i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    congr 2; funext j; exact Matrix.mulVec_diagonal _ _ _
  have hcu : (fun j => c j * ((c j)⁻¹ * u j)) = u := by
    funext j; rw [← mul_assoc, mul_inv_cancel₀ (hc0 j), one_mul]
  have huv : ∀ i ∈ S, (c i)⁻¹ * u i = v i := fun i hi => by
    rw [hu1 i hi, ← mul_assoc, inv_mul_cancel₀ (hc0 i), one_mul]
  refine ⟨fun j => (c j)⁻¹ * u j, huv, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Matrix.add_mulVec, Pi.add_apply, hdiag, hcu, hu2 i hi, hM.mulVec_congr huv]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · rw [hK' i hi j hj]; ring
    · simp [hv j hj]
  · rw [Matrix.add_mulVec, Pi.add_apply, hdiag, hcu, hu3 i hi, hM.mulVec_off _ hi]; simp [hc1 i hi]

/-! ## Norm bounds on the shifted ball -/

/-- Restriction of a vector to `S`. -/
def mask (S : Finset Ω) (v : Ω → ℂ) : Ω → ℂ := fun i => if i ∈ S then v i else 0

lemma vecNormSq_mask_add (S : Finset Ω) (v : Ω → ℂ) :
    Traces.vecNormSq v = Traces.vecNormSq (mask S v) + Traces.vecNormSq (mask Sᶜ v) := by
  unfold Traces.vecNormSq mask
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

lemma vecNorm_mask_le (S : Finset Ω) (v : Ω → ℂ) : Traces.vecNorm (mask S v) ≤ Traces.vecNorm v := by
  unfold Traces.vecNorm
  exact Real.sqrt_le_sqrt (by
    rw [vecNormSq_mask_add S v]; linarith [Traces.vecNormSq_nonneg (mask Sᶜ v)])

lemma mask_add_compl (S : Finset Ω) (v : Ω → ℂ) : mask S v + mask Sᶜ v = v := by
  funext i; by_cases hi : i ∈ S <;> simp [mask, hi]

/-- Shifted ball of radius `ρ`. -/
def Ball (R : Matrix Ω Ω ℂ) (ρ : ℝ) : Prop := Traces.OpNormLe (((1 : ℂ) / 2) • (1 + R)) ρ

lemma half_shift_mulVec (R : Matrix Ω Ω ℂ) (u : Ω → ℂ) (i : Ω) :
    ((((1 : ℂ) / 2) • (1 + R)) *ᵥ u) i = (1 / 2) * (u i + (R *ᵥ u) i) := by
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]; simp

/-- **Extension bound**: if `R u = u` off `S` then `‖u‖ ≤ ‖u_S‖ / (1 - ρ)`. -/
theorem ext_norm_le {S : Finset Ω} {R : Matrix Ω Ω ℂ} {ρ : ℝ} (hρ1 : ρ < 1) (hB : Ball R ρ)
    {u v : Ω → ℂ} (huv : ∀ i ∈ S, u i = v i) (hu : ∀ i ∉ S, (R *ᵥ u) i = u i) :
    Traces.vecNorm u ≤ (1 - ρ)⁻¹ * Traces.vecNorm v := by
  have hm : mask Sᶜ u = mask Sᶜ ((((1 : ℂ) / 2) • (1 + R)) *ᵥ u) := by
    funext i
    by_cases hi : i ∈ S
    · simp [mask, hi]
    · simp only [mask, Finset.mem_compl, hi, not_false_eq_true, ↓reduceIte]
      rw [half_shift_mulVec, hu i hi]; ring
  have h1 : Traces.vecNorm (mask Sᶜ u) ≤ ρ * Traces.vecNorm u := by
    rw [hm]; exact (vecNorm_mask_le _ _).trans (hB.2 u)
  have h2 : mask S u = mask S v := by
    funext i; by_cases hi : i ∈ S
    · simp [mask, hi, huv i hi]
    · simp [mask, hi]
  have h3 := Traces.vecNorm_add_le (mask S u) (mask Sᶜ u)
  rw [mask_add_compl, h2] at h3
  have h4 := vecNorm_mask_le S v
  rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **Shifted ball under elimination**: `‖(v + N v)_S / 2‖ ≤ ρ ‖v‖`. -/
theorem SchurRel.ball_vec {S : Finset Ω} {R N : Matrix Ω Ω ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hB : Ball R ρ) (h : SchurRel S R N) {v : Ω → ℂ} (hv : ∀ i ∉ S, v i = 0) :
    Traces.vecNormSq (mask S ((((1 : ℂ) / 2) • (1 + N)) *ᵥ v)) ≤ ρ ^ 2 * Traces.vecNormSq v := by
  obtain ⟨u, hu1, hu2, hu3⟩ := h v hv
  have hBu := (Traces.opNormLe_iff_sq _ hρ0).mp hB u
  rw [vecNormSq_mask_add S (_ *ᵥ u), vecNormSq_mask_add S u] at hBu
  have h1 : mask S ((((1 : ℂ) / 2) • (1 + R)) *ᵥ u) = mask S ((((1 : ℂ) / 2) • (1 + N)) *ᵥ v) := by
    funext i; by_cases hi : i ∈ S
    · simp only [mask, hi, ↓reduceIte]; rw [half_shift_mulVec, half_shift_mulVec, hu1 i hi, hu2 i hi]
    · simp [mask, hi]
  have h2 : mask Sᶜ ((((1 : ℂ) / 2) • (1 + R)) *ᵥ u) = mask Sᶜ u := by
    funext i; by_cases hi : i ∈ S
    · simp [mask, hi]
    · simp only [mask, Finset.mem_compl, hi, not_false_eq_true, ↓reduceIte]
      rw [half_shift_mulVec, hu3 i hi]; ring
  have h3 : mask S u = v := by
    funext i; by_cases hi : i ∈ S
    · simp [mask, hi, hu1 i hi]
    · simp [mask, hi, hv i hi]
  rw [h1, h2, h3] at hBu
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
  nlinarith [Traces.vecNormSq_nonneg (mask Sᶜ u)]

/-- Shifted ball of the zero-padded survivor kernel (`ρ ≥ 1/2` absorbs the padding). -/
theorem SchurRel.ball {S : Finset Ω} {R N : Matrix Ω Ω ℂ} {ρ : ℝ} (hρh : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hB : Ball R ρ) (h : SchurRel S R N) (hN : SuppOn S N) : Ball N ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  refine (Traces.opNormLe_iff_sq _ hρ0).mpr fun v => ?_
  have hcongr : N *ᵥ v = N *ᵥ mask S v :=
    hN.mulVec_congr fun i hi => by simp [mask, hi]
  have h1 := h.ball_vec hρ0 hρ1 hB (v := mask S v) (fun i hi => by simp [mask, hi])
  rw [vecNormSq_mask_add S (_ *ᵥ v), vecNormSq_mask_add S v]
  have h2 : mask S ((((1 : ℂ) / 2) • (1 + N)) *ᵥ v) = mask S ((((1 : ℂ) / 2) • (1 + N)) *ᵥ mask S v) := by
    funext i; by_cases hi : i ∈ S
    · simp only [mask, hi, ↓reduceIte]
      rw [half_shift_mulVec, hcongr]
      refine Eq.trans ?_ (half_shift_mulVec N (mask S v) i).symm
      simp [mask, hi]
    · simp [mask, hi]
  have h3 : mask Sᶜ ((((1 : ℂ) / 2) • (1 + N)) *ᵥ v) = ((1 : ℂ) / 2) • mask Sᶜ v := by
    funext i; by_cases hi : i ∈ S
    · simp [mask, hi]
    · simp only [mask, Finset.mem_compl, hi, not_false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      rw [half_shift_mulVec, hN.mulVec_off v hi, add_zero]
  rw [h2, h3, Traces.vecNormSq_smul]
  have h4 : ‖(1 : ℂ) / 2‖ ^ 2 = 1 / 4 := by norm_num
  rw [h4]
  have h5 : (1 / 4 : ℝ) ≤ ρ ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h5 (Traces.vecNormSq_nonneg (mask Sᶜ v))]

/-! ## Pivots -/

/-- Pivot solvability from the shifted ball: extensions with `K v₁ = v₁` on the deleted set. -/
theorem exists_ext {K : Matrix Ω Ω ℂ} {ρ : ℝ} (hρ1 : ρ < 1) (hB : Ball K ρ) (V : Finset Ω)
    (v : Ω → ℂ) : ∃ v₁ : Ω → ℂ, (∀ i ∉ V, v₁ i = v i) ∧ ∀ i ∈ V, (K *ᵥ v₁) i = v₁ i := by
  let A : Matrix Ω Ω ℂ := fun i j => (1 : Matrix Ω Ω ℂ) i j - if i ∈ V then K i j else 0
  have hA : ∀ (w : Ω → ℂ) (i : Ω), (A *ᵥ w) i = w i - if i ∈ V then (K *ᵥ w) i else 0 := by
    intro w i
    simp only [A, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp [Matrix.one_apply]
    · by_cases hi : i ∈ V <;> simp [hi]
  have hinj : ∀ w : Ω → ℂ, A *ᵥ w = 0 → w = 0 := by
    intro w hw
    have hw' : ∀ i, w i = if i ∈ V then (K *ᵥ w) i else 0 := fun i => by
      have := congrFun hw i; rw [hA, Pi.zero_apply] at this; exact sub_eq_zero.mp this
    have h := ext_norm_le (S := Vᶜ) (u := w) (v := 0) hρ1 hB
      (fun i hi => by rw [hw' i, ite_eq_right (Finset.mem_compl.mp hi)]; rfl)
      (fun i hi => by
        have hiV : i ∈ V := by simpa using hi
        have := hw' i; rw [ite_eq_left hiV] at this; exact this.symm)
    rw [Traces.vecNorm_zero, mul_zero] at h
    have h0 : Traces.vecNormSq w = 0 := by
      rw [← Traces.vecNorm_sq, le_antisymm h (Traces.vecNorm_nonneg w)]; norm_num
    exact (Replay.vecNormSq_eq_zero_iff w).mp h0
  have hu : IsUnit A.det := ResetGeom.isUnit_det_of_mulVec_injective hinj
  refine ⟨A⁻¹ *ᵥ fun i => if i ∈ V then 0 else v i, ?_⟩
  have hsol : A *ᵥ (A⁻¹ *ᵥ fun i => if i ∈ V then 0 else v i) = fun i => if i ∈ V then 0 else v i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  constructor
  · intro i hi
    have := congrFun hsol i; rw [hA] at this; simpa [hi] using this
  · intro i hi
    have := congrFun hsol i; rw [hA] at this
    simp only [hi, ↓reduceIte] at this
    exact (sub_eq_zero.mp this).symm

/-- Every shifted-ball kernel has an exact survivor kernel. -/
theorem exists_schurRel {R : Matrix Ω Ω ℂ} {ρ : ℝ} (hρ1 : ρ < 1) (hB : Ball R ρ) (S : Finset Ω) :
    ∃ N : Matrix Ω Ω ℂ, SuppOn S N ∧ SchurRel S R N := by
  choose e he1 he2 using fun j : Ω => exists_ext hρ1 hB Sᶜ (Pi.single j (1 : ℂ))
  let N : Matrix Ω Ω ℂ := fun i j => if i ∈ S ∧ j ∈ S then (R *ᵥ e j) i else 0
  refine ⟨N, fun i j h => by
    by_contra hc; exact h (by simp only [N, hc, ↓reduceIte]), fun v hv => ?_⟩
  have hlin : ∀ i, (R *ᵥ fun k => ∑ j, v j * e j k) i = ∑ j, v j * (R *ᵥ e j) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun k => ∑ j, v j * e j k, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only
    rw [Finset.sum_eq_single i]
    · rw [he1 i i (by simpa using hi)]; simp
    · intro j _ hj; rw [he1 j i (by simpa using hi)]; simp [Ne.symm hj]
    · simp
  · rw [hlin]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · simp only [N, hi, hj, and_self, ↓reduceIte]; ring
    · simp [hv j hj]
  · rw [hlin]
    exact Finset.sum_congr rfl fun j _ => by rw [he2 j i (by simpa using hi)]

/-- **Lipschitz bound for elimination**: two kernels in the shifted ball with
`‖R' - R‖ ≤ ε` have survivor kernels within `ε / (1 - ρ)²`. -/
theorem schur_lipschitz {S : Finset Ω} {R R' N N' : Matrix Ω Ω ℂ} {ρ ε : ℝ} (hρ1 : ρ < 1)
    (hB : Ball R ρ) (hB' : Ball R' ρ) (hsym : Rᵀ = R) (hε : Traces.OpNormLe (R' - R) ε)
    (h : SchurRel S R N) (h' : SchurRel S R' N') (hN : SuppOn S N) (hN' : SuppOn S N') :
    Traces.OpNormLe (N' - N) ((1 - ρ)⁻¹ ^ 2 * ε) := by
  have hC : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨mul_nonneg (sq_nonneg _) hε.1, fun x => ?_⟩
  have hsub : SuppOn S (N' - N) := fun i j hij => by
    by_contra hc
    have h1 : N' i j = 0 := by by_contra h0; exact hc (hN' i j h0)
    have h2 : N i j = 0 := by by_contra h0; exact hc (hN i j h0)
    exact hij (by rw [Matrix.sub_apply, h1, h2, sub_zero])
  set v := mask S x with hv
  have hxv : (N' - N) *ᵥ x = (N' - N) *ᵥ v :=
    hsub.mulVec_congr fun i hi => by simp [hv, mask, hi]
  have hv0 : ∀ i ∉ S, v i = 0 := fun i hi => by simp [hv, mask, hi]
  set y : Ω → ℂ := (N' - N) *ᵥ v with hy
  have hy0 : ∀ i ∉ S, y i = 0 := fun i hi => hsub.mulVec_off v hi
  set yb : Ω → ℂ := fun i => star (y i) with hyb
  obtain ⟨u, hu1, hu2, hu3⟩ := h v hv0
  obtain ⟨u', hu1', hu2', hu3'⟩ := h' v hv0
  obtain ⟨yt, hy1, -, hy3⟩ := h yb (fun i hi => by simp [hyb, hy0 i hi])
  have hself : ∀ a b : Ω → ℂ, a ⬝ᵥ (R *ᵥ b) = b ⬝ᵥ (R *ᵥ a) := fun a b => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
  -- `yt ⬝ (1 - R) w` only sees `w` on the survivors
  have hnull : yt ⬝ᵥ (u' - u - R *ᵥ (u' - u)) = 0 := by
    rw [dotProduct_sub, hself, dotProduct_comm yt, ← dotProduct_sub]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [Pi.sub_apply, hu1 i hi, hu1' i hi]; simp
    · rw [Pi.sub_apply yt, hy3 i hi]; simp
  have hkey : yb ⬝ᵥ y = yt ⬝ᵥ ((R' - R) *ᵥ u') := by
    have h1 : yb ⬝ᵥ y = yt ⬝ᵥ ((R' *ᵥ u' - u') - (R *ᵥ u - u)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [Pi.sub_apply]
        rw [hy1 i hi, hu2' i hi, hu2 i hi, hu1 i hi, hu1' i hi, hy, Matrix.sub_mulVec, Pi.sub_apply]; ring
      · simp only [Pi.sub_apply]
        rw [hy0 i hi, hu3' i hi, hu3 i hi]; ring
    have h2 : (R' - R) *ᵥ u' = ((R' *ᵥ u' - u') - (R *ᵥ u - u)) + (u' - u - R *ᵥ (u' - u)) := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
    rw [h1, h2, dotProduct_add, hnull, add_zero]
  have hyy : yb ⬝ᵥ y = ((Traces.vecNormSq y : ℝ) : ℂ) := by
    unfold Traces.vecNormSq dotProduct
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hyb]; dsimp only
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hybn : Traces.vecNorm yb = Traces.vecNorm y := by
    unfold Traces.vecNorm Traces.vecNormSq; simp [hyb]
  have hcs : ∀ a b : Ω → ℂ, ‖a ⬝ᵥ b‖ ≤ Traces.vecNorm a * Traces.vecNorm b := fun a b => by
    unfold Traces.vecNorm Traces.vecNormSq dotProduct
    calc ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hyt := ext_norm_le hρ1 hB hy1 hy3
  have hu'n := ext_norm_le hρ1 hB' hu1' hu3'
  have hfin : Traces.vecNorm y ^ 2 ≤
      (1 - ρ)⁻¹ * Traces.vecNorm y * (ε * ((1 - ρ)⁻¹ * Traces.vecNorm v)) := by
    have h1 := hcs yt ((R' - R) *ᵥ u')
    rw [← hkey, hyy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Traces.vecNormSq_nonneg y),
      ← Traces.vecNorm_sq] at h1
    rw [hybn] at hyt
    refine h1.trans (mul_le_mul hyt ((hε.2 u').trans (mul_le_mul_of_nonneg_left hu'n hε.1))
      (Traces.vecNorm_nonneg _) (mul_nonneg hC (Traces.vecNorm_nonneg _)))
  rw [hxv]
  have hvx := vecNorm_mask_le S x
  have hrhs : 0 ≤ (1 - ρ)⁻¹ ^ 2 * ε := mul_nonneg (sq_nonneg _) hε.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hvx hrhs)
  rcases (Traces.vecNorm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hrhs (Traces.vecNorm_nonneg _)
  · have : Traces.vecNorm y * Traces.vecNorm y ≤
        Traces.vecNorm y * ((1 - ρ)⁻¹ ^ 2 * ε * Traces.vecNorm v) := by nlinarith
    exact le_of_mul_le_mul_left this h0

end

end Anderson3D.GapALegalForm
