import Anderson3D.DensSmooth

/-!
# Site densities: endpoint inverse against the uniformly damped resolvent, at one energy

`uv_sum_le` : for one sample and one energy, the entries `(x, π x)` with both ends active of `U - V` sum up to at
most `|T| · 2 ε Q + (18 C₃ / c) Σ_{b ∉ G_n} q_b`. No loss in `1/ε`.
-/

namespace Anderson3D.Dens

open scoped BigOperators Matrix
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator
open AndersonTools AndersonTools.Traces

noncomputable section

variable {L : ℕ} [NeZero L]

lemma torusHam_herm (L : ℕ) [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) : (torusHam3DOf L σ η).IsHermitian := by
  rw [torusHam3DOf_eq_torusHam3D]; exact torusHam3D_isHermitian _ _ _

/-- Copy of the private `TraceBridge.torusAdj3D_transpose` and `torusHam3D_transpose`. -/
lemma torusHam_symm (L : ℕ) [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) :
    (torusHam3DOf L σ η)ᵀ = torusHam3DOf L σ η := by
  have hr : ∀ i j, star (torusHam3DOf L σ η i j) = torusHam3DOf L σ η i j := fun i j => by
    have h : torusHam3DOf L σ η i j = -(∑ k : Fin 6, if j = i - torusStep L k then (1 : ℂ) else 0) +
        (σ : ℂ) * Matrix.diagonal (fun u => (signVal (η u) : ℂ)) i j := rfl
    rw [h, Matrix.diagonal_apply]
    simp only [star_add, star_neg, star_sum, star_mul', apply_ite star, star_one, star_zero, Complex.star_def,
      Complex.conj_ofReal]
  ext i j
  rw [Matrix.transpose_apply, ← hr, ← Matrix.conjTranspose_apply, (torusHam_herm L σ η).eq]

lemma dres_R_eq (σ t E : ℝ) (η : Torus3D L → Bool) :
    dres (torusHam3DOf L σ η) (fun _ => Complex.I * (t : ℂ)) E =
      torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) := by
  unfold dres torusRes3DOf
  congr 1
  rw [sub_sub, add_smul, Matrix.smul_one_eq_diagonal (Complex.I * (t : ℂ))]

lemma qR_eq_qT (σ t E : ℝ) (η : Torus3D L → Bool) (i : Torus3D L) :
    qR (torusHam3DOf L σ η) t E i = qT L σ t η i E := by
  unfold qR qT; rw [dres_R_eq]

/-- Growth constant of the path propagation, uniform for `|E| ≤ e`. -/
def cQ (σ e c_W C_W C_U : ℝ) : ℝ := (1 + 12 * (|σ| + e + C_W + 5) ^ 2) * (C_U / c_W + 2)

lemma cQ_nonneg {σ e c_W C_W C_U : ℝ} (hc : 0 < c_W) (hU : 0 ≤ C_U) : 0 ≤ cQ σ e c_W C_W C_U := by
  unfold cQ; positivity

theorem uv_sum_le (σ : ℝ) (η : Torus3D L → Bool) {t ε c_W C_W C_U E e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c_W) (hC : 0 ≤ C_W) (hCU : 0 ≤ C_U) (hE : |E| ≤ e)
    {A : Finset (Torus3D L)} {w : Torus3D L → ℂ} (hw0 : ∀ i ∉ A, w i = 0) (hw : ∀ i, ‖w i‖ ≤ C_W)
    (hwi : ∀ i, 0 ≤ (w i).im) (hwA : ∀ i ∈ A, c_W ≤ (w i).im) {U : Matrix (Torus3D L) (Torus3D L) ℂ}
    (hU1 : (torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal fun i => (t : ℂ) * w i) * U = 1)
    (hU2 : U * (torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal fun i => (t : ℂ) * w i) = 1)
    (hUi : ∀ i ∈ A, (U i i).im ≤ C_U) {n : ℕ} (hn : 1 ≤ n) {π : Torus3D L → Torus3D L}
    (hπ : Function.Injective π) :
    ∑ x, (if x ∈ A ∧ π x ∈ A then ‖U x (π x) - dres (torusHam3DOf L σ η) (dV t ε w) E x (π x)‖ else 0) ≤
      Fintype.card (Torus3D L) * (2 * ε * cQ σ e c_W C_W C_U ^ n) +
        18 * (1 + (C_W + 2) * (C_W + 1)) / c_W *
          ∑ b ∈ (torusGoodSet L A n)ᶜ, qT L σ t η b E := by
  set H := torusHam3DOf L σ η with hHdef
  have hH : H.IsHermitian := torusHam_herm L σ η
  have hS : Hᵀ = H := torusHam_symm L σ η
  set G := torusGoodSet L A n
  have hAG : A ⊆ G := subset_goodSet _ A n
  have hεt := mul_pos hε ht
  -- the intermediate inverse
  obtain ⟨Z, hZ1, hZ2⟩ := exists_inv_of_inv (d' := dZ t ε G w) hH E (S := G) hU2
    (fun i hi => by rw [hw0 i fun h => hi (hAG h), mul_zero])
    (fun i hi => by unfold dZ; rw [hw0 i fun h => hi (hAG h), ite_eq_right hi, mul_zero, add_zero])
    (fun i hi => by rw [dZ_im, ite_eq_left hi]; have := mul_nonneg ht.le (hwi i); linarith)
  obtain ⟨hV1, hV2⟩ := V_inv hH E ht hε hwi
  obtain ⟨hR1, hR2⟩ := R_inv hH E ht
  set V := dres H (dV t ε w) E
  -- column masses of `U`
  have hcol : ∀ x ∈ A, ∑ i ∈ G, ‖U i x‖ ^ 2 ≤ cQ σ e c_W C_W C_U ^ n / t := fun x hx => by
    have h := (torus_active_column_G_bound L σ (extendTorus L η) E A (fun i => (t : ℂ) * w i) U ht ht1 hc hC hCU
      (fun j => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hw j) ht.le)
      (fun j => by simpa using mul_nonneg ht.le (hwi j))
      (fun j hj => by
        have := mul_le_mul_of_nonneg_left (hwA j hj) ht.le
        simpa [mul_comm] using this)
      (by rw [← torusHam3DOf_eq_torusHam3D]; exact hU1) (by rw [← torusHam3DOf_eq_torusHam3D]; exact hU2)
      hUi hn hx).1
    refine h.trans (div_le_div_of_nonneg_right ?_ ht.le)
    have h0 : (0 : ℝ) ≤ (1 + 12 * (|σ| + |E| + C_W + 5) ^ 2) * (C_U / c_W + 2) := by positivity
    rw [pow_mul, Real.sq_sqrt h0]
    refine pow_le_pow_left₀ h0 ?_ n
    unfold cQ
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (|σ| + |E| + C_W + 5) ^ 2 ≤ (|σ| + e + C_W + 5) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  have hQ0 : 0 ≤ cQ σ e c_W C_W C_U ^ n := pow_nonneg (cQ_nonneg hc hCU) n
  -- trace norm part
  have htr := eps_free_traceNorm_bound (V := V) (Z := Z) hH E A G hAG ht hε hε1 hc hC hw hwi hwA hR1 hR2 hV1 hV2 hZ1 hZ2
  dsimp only at htr
  have hZV : ∑ x, (if x ∈ A ∧ π x ∈ A then ‖Z x (π x) - V x (π x)‖ else 0) ≤ traceNorm (submat (Z - V) A A) := by
    classical
    let f : {i // i ∈ A} → {i // i ∈ A} := fun x => if h : π x.1 ∈ A then ⟨π x.1, h⟩ else x
    let S : Finset {i // i ∈ A} := Finset.univ.filter fun x => π x.1 ∈ A
    have hf : ∀ x ∈ S, (f x).1 = π x.1 := fun x hx => by
      simp only [f, (Finset.mem_filter.mp hx).2, ↓reduceDIte]
    have h1 := sum_inj_le_traceNorm (submat (Z - V) A A) S f fun x hx y hy hxy => by
      have h2 := congrArg Subtype.val hxy
      rw [hf x hx, hf y hy] at h2
      exact Subtype.ext (hπ h2)
    refine le_trans (le_of_eq ?_) h1
    calc ∑ x, (if x ∈ A ∧ π x ∈ A then ‖Z x (π x) - V x (π x)‖ else 0)
        = ∑ x, if x ∈ A then (if π x ∈ A then ‖Z x (π x) - V x (π x)‖ else 0) else 0 :=
          Finset.sum_congr rfl fun x _ => by rw [ite_and]
      _ = ∑ x ∈ A, if π x ∈ A then ‖Z x (π x) - V x (π x)‖ else 0 := by simp
      _ = ∑ x : {i // i ∈ A}, if π x.1 ∈ A then ‖Z x.1 (π x.1) - V x.1 (π x.1)‖ else 0 :=
          (Finset.sum_coe_sort A fun x => if π x ∈ A then ‖Z x (π x) - V x (π x)‖ else 0).symm
      _ = ∑ x ∈ S, ‖Z x.1 (π x.1) - V x.1 (π x.1)‖ := (Finset.sum_filter _ _).symm
      _ = _ := Finset.sum_congr rfl fun x hx => by
          simp only [submat, Matrix.sub_apply, hf x hx]
  have hsum : ∑ x, (if x ∈ A ∧ π x ∈ A then ‖U x (π x) - V x (π x)‖ else 0) ≤
      ∑ x, (2 * ε * cQ σ e c_W C_W C_U ^ n + if x ∈ A ∧ π x ∈ A then ‖Z x (π x) - V x (π x)‖ else 0) := by
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · have h1 := sub_onG_le hH hS E ht hε hwi hQ0 hU1 hU2 hZ1 hZ2 (hcol x h.1) (hcol (π x) h.2)
      have h2 := norm_add_le (U x (π x) - Z x (π x)) (Z x (π x) - V x (π x))
      rw [sub_add_sub_cancel] at h2
      linarith
    · positivity
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine add_le_add le_rfl (hZV.trans (htr.trans (le_of_eq ?_)))
  congr 1
  exact Finset.sum_congr rfl fun b _ => qR_eq_qT σ t E η b

end

end Anderson3D.Dens
