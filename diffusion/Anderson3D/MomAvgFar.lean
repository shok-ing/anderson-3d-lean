import Anderson3D.MomAvgRec
import Anderson3D.MomAvgPairs

/-!
# Step 27 on one horizon: the mass at distance more than `4 ρ`

* `ent_cont`, `row_mass`: entries of the resolvent of the torus are continuous in the energy; a row has mass at most `π`.
* `HBound`: what steps 24 to 26 give for all cuts at once.
* `far_set`: two fixed sets of sites at distance more than `ρ`.
* `far_mass`: all pairs at distance more than `4 ρ`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix MeasureTheory AndersonTools.Traces
open Anderson3D.TraceBridge
open scoped BigOperators ComplexOrder

noncomputable section

variable {L : ℕ} [NeZero L] {σ : ℝ}

/-- Resolvent of the torus at height `t`. -/
abbrev rz (σ : ℝ) (η : Torus3D L → Bool) (t E : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  torusRes3DOf L σ η ((E : ℂ) + Complex.I * t)

lemma rz_det (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    (torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • 1).det ≠ 0 := by
  have h := mz_det (ham_herm (σ := σ) η) ∅ ht.le (z := (E : ℂ) + Complex.I * t) (by simpa using ht)
  have e : mz (torusHam3DOf L σ η) ∅ t ((E : ℂ) + Complex.I * t) = torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • 1 := by
    rw [mz, show projMat (∅ : Finset (Torus3D L)) = 0 by ext i j; simp [projMat], smul_zero, sub_zero]
  rw [← e]; exact h.ne_zero

lemma rz_inv (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    (torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • 1) * rz σ η t E = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (rz_det η ht E))

lemma rz_inv' (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    rz σ η t E * (torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • 1) = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (rz_det η ht E))

lemma rz_symm (η : Torus3D L → Bool) (t E : ℝ) : (rz σ η t E)ᵀ = rz σ η t E := by
  unfold rz torusRes3DOf
  rw [transpose_nonsing_inv, transpose_sub, ham_symm, transpose_smul, transpose_one]

lemma ent_cont (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) (x l : Torus3D L) : Continuous fun E : ℝ => rz σ η t E x l := by
  have h1 : Continuous fun E : ℝ => torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • (1 : Matrix (Torus3D L) (Torus3D L) ℂ) := by
    fun_prop
  have h2 : Continuous fun E : ℝ => (torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)).det⁻¹ :=
    h1.matrix_det.inv₀ fun E => rz_det η ht E
  have h3 := (h2.smul h1.matrix_adjugate).matrix_elem x l
  refine h3.congr fun E => ?_
  simp only [rz, torusRes3DOf, Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

/-- Ward's identity. -/
lemma rz_ward (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) (E : ℝ) (x : Torus3D L) :
    ∑ l, t * ‖rz σ η t E x l‖ ^ 2 = (rz σ η t E x x).im := by
  set v : Torus3D L → ℂ := fun j => rz σ η t E j x with hv
  have h1 : (torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • 1) *ᵥ v = Pi.single x 1 := by
    funext i
    have h := congrFun (congrFun (rz_inv (σ := σ) η ht E) i) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Matrix.mulVec, dotProduct, h, Pi.single_apply]
  have h2 : (cInner v ((torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • 1) *ᵥ v)).im = -(t * ∑ l, ‖v l‖ ^ 2) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cInner_sub_right, cInner_smul_right, cInner_self,
      Complex.sub_im, cInner_herm_im (ham_herm η)]
    have e : (((E : ℂ) + Complex.I * t) * ((vecNormSq v : ℝ) : ℂ)).im = t * vecNormSq v := by simp [Complex.mul_im]
    rw [e, zero_sub]; rfl
  rw [h1] at h2
  have h3 : cInner v (Pi.single x 1) = star (v x) := by simp [cInner, Pi.single_apply]
  rw [h3, Complex.star_def, Complex.conj_im] at h2
  have hs : ∀ l, rz σ η t E x l = v l := fun l => congrFun (congrFun (rz_symm (σ := σ) η t E) l) x
  simp only [hs, ← mul_sum]
  have : v x = rz σ η t E x x := rfl
  linarith

lemma rz_op (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) (E : ℝ) : OpNormLe ((t : ℂ) • rz σ η t E) 1 := by
  have h2 : 0 < t / 2 := by positivity
  have h := bz_op (ham_herm (σ := σ) η) univ h2 (z := (E : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) (by simp; exact ht)
  have e1 : projMat (univ : Finset (Torus3D L)) = 1 := by simp [projMat]
  have e : (t : ℂ) • rz σ η t E = (2 : ℂ) • bz (torusHam3DOf L σ η) univ (t / 2) ((E : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) := by
    have e2 : mz (torusHam3DOf L σ η) univ (t / 2) ((E : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) =
        torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • 1 := by
      rw [mz, e1, sub_sub, ← add_smul]; congr 2; push_cast; ring
    rw [bz, e2, e1, Matrix.one_mul, Matrix.mul_one, smul_smul]
    congr 1; push_cast; ring
  rw [e]
  refine opNormLe_mono (opNormLe_smul _ h) (le_of_eq ?_)
  have e3 : ((E : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)).im = t / 2 := by simp
  rw [e3, Complex.norm_ofNat]; field_simp; norm_num

/-- **A row has mass at most `π`.** -/
lemma row_mass (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) {c d : ℝ} (hcd : c ≤ d) (x : Torus3D L) :
    ∑ l, ∫ E in Set.Icc c d, t * ‖rz σ η t E x l‖ ^ 2 ≤ Real.pi := by
  have hc : ∀ l, Continuous fun E : ℝ => t * ‖rz σ η t E x l‖ ^ 2 := fun l => continuous_const.mul ((ent_cont η ht x l).norm.pow 2)
  rw [← integral_finsetSum _ fun l _ => ((hc l).continuousOn.integrableOn_Icc : IntegrableOn _ (Set.Icc c d) volume)]
  simp only [rz_ward η ht]
  rw [integral_Icc_eq_integral_Ioo]
  have h := torusRes3D_diag_im_setIntegral_le_pi L σ (extendTorus L η) ht hcd x
  simp only [rz, torusRes3DOf_eq_torusRes3D]
  exact h

/-- **What steps 24 to 26 give**, for all cuts `Δ` with slope `κ` and all energies of `[c₁, c₂]`. -/
def HBound {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ) (H : Ω → Matrix (Torus3D L) (Torus3D L) ℂ) (P : Ω → Finset (Torus3D L))
    (t c₁ c₂ Sc κ ε : ℝ) : Prop :=
  ∀ E ∈ Set.Icc c₁ c₂, ∀ (Δ : Ω → Torus3D L → ℝ) (I J : Ω → Finset (Torus3D L)),
    (∀ ω a b, |Δ ω a - Δ ω b| ≤ κ * (Real.sqrt t * (torusGeo L).d a b)) → (∀ ω, ∀ x ∈ I ω, Δ ω x ≤ 0) → (∀ ω, ∀ x ∈ J ω, 1 < Δ ω x) →
    ∑ ω ∈ s, q ω * gd ((Sc : ℂ) • (projMat (I ω) * cz (H ω) (P ω) t (E + Complex.I * t) * projMat (J ω))) ≤
      ε * t * Fintype.card (Torus3D L) + ε * ∑ ω ∈ s, q ω * hsNormSq (cz (H ω) (P ω) t (E + Complex.I * t))

open Classical in
/-- **Two fixed sets.** -/
theorem far_set {Ω : Type*} (s : Finset Ω) {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω ∈ s, q ω ≤ 1) (sg : Ω → Torus3D L → Bool)
    {P F : Ω → Finset (Torus3D L)} {t c₁ c₂ Sc κ ε B : ℝ} (ht : 0 < t) (hc : c₁ ≤ c₂) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hBS : B * B ≤ Sc)
    (hHB : HBound s q (fun ω => torusHam3DOf L σ (sg ω)) P t c₁ c₂ Sc κ ε) {ρ w : ℕ} (hρ : 1 ≤ ρ) (hw : 4 * w ≤ ρ)
    (hκ : 2 / ρ ≤ κ * Real.sqrt t)
    (hloc : ∀ ω ∈ s, ∀ E ∈ Set.Icc c₁ c₂, ∃ A, Local (rz σ (sg ω) t E) (P ω) (torusGeo L).d A (F ω) B w)
    {X₁ X₂ : Finset (Torus3D L)} (hX : ∀ x ∈ X₁, ∀ l ∈ X₂, ρ < (torusGeo L).d x l) :
    ∑ ω ∈ s, q ω * ∑ x ∈ X₁ ∩ F ω, ∑ l ∈ X₂ ∩ F ω, ∫ E in Set.Icc c₁ c₂, t * ‖rz σ (sg ω) t E x l‖ ^ 2 ≤
      2 * ε * ((c₂ - c₁) + Real.pi) * Fintype.card (Torus3D L) := by
  set N : ℝ := ((Fintype.card (Torus3D L) : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hc' : ∀ ω x l, Continuous fun E : ℝ => t * ‖rz σ (sg ω) t E x l‖ ^ 2 := fun ω x l =>
    continuous_const.mul ((ent_cont _ ht x l).norm.pow 2)
  have hi : ∀ ω x l, IntegrableOn (fun E : ℝ => t * ‖rz σ (sg ω) t E x l‖ ^ 2) (Set.Icc c₁ c₂) volume := fun ω x l =>
    (hc' ω x l).continuousOn.integrableOn_Icc
  obtain ⟨Δ, d1, d2, d3⟩ := cut_exists (torusGeo L) hρ hw hX
  set I : Ω → Finset (Torus3D L) := fun ω => (P ω).filter fun b => ∃ x ∈ X₁ ∩ F ω, (torusGeo L).d x b ≤ w with hI
  set J : Ω → Finset (Torus3D L) := fun ω => (P ω).filter fun b => ∃ x ∈ X₂ ∩ F ω, (torusGeo L).d x b ≤ w with hJ
  -- one energy
  have key : ∀ E ∈ Set.Icc c₁ c₂, ∑ ω ∈ s, q ω * ∑ x ∈ X₁ ∩ F ω, ∑ l ∈ X₂ ∩ F ω, t * ‖rz σ (sg ω) t E x l‖ ^ 2 ≤
      2 * ε * N + 2 * ε * ∑ ω ∈ s, q ω * ∑ x, ∑ l, t * ‖rz σ (sg ω) t E x l‖ ^ 2 := by
    intro E hE
    have h1 := hHB E hE (fun _ => Δ) I J (fun ω a b => (d1 a b).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)))
      (fun ω x hx => d2 x (by
        obtain ⟨a, ha, h⟩ := (mem_filter.1 hx).2; exact ⟨a, (mem_inter.1 ha).1, h⟩))
      (fun ω x hx => d3 x (by
        obtain ⟨a, ha, h⟩ := (mem_filter.1 hx).2; exact ⟨a, (mem_inter.1 ha).1, h⟩))
    have h2 : ∀ ω ∈ s, t ^ 2 * ∑ x ∈ X₁ ∩ F ω, ∑ l ∈ X₂ ∩ F ω, ‖rz σ (sg ω) t E x l‖ ^ 2 ≤
        2 * gd ((Sc : ℂ) • (projMat (I ω) * cz (torusHam3DOf L σ (sg ω)) (P ω) t (E + Complex.I * t) * projMat (J ω))) := by
      intro ω hω
      obtain ⟨A, hA⟩ := hloc ω hω E hE
      have hop := rz_op (σ := σ) (sg ω) ht E
      have h4 := ends_gd (H := torusHam3DOf L σ (sg ω)) (rz_symm (σ := σ) (sg ω) t E) rfl hop hB hA (X₁ := X₁ ∩ F ω) (X₂ := X₂ ∩ F ω)
        (I := I ω) (J := J ω) inter_subset_right inter_subset_right (filter_subset _ _) (filter_subset _ _)
        (fun x hx b hb h => mem_filter.2 ⟨hb, x, hx, h⟩) (fun x hx b hb h => mem_filter.2 ⟨hb, x, hx, h⟩)
        (fun x hx l hl => by have := hX x (mem_inter.1 hx).1 l (mem_inter.1 hl).1; omega)
        (fun l hl b hb => by
          obtain ⟨x, hx, h5⟩ := (mem_filter.1 hb).2
          have h6 := hX x (mem_inter.1 hx).1 l (mem_inter.1 hl).1
          have h7 := (torusGeo L).tri x b l
          rw [(torusGeo L).symm b l] at h7; omega)
      have h8 := gd_smul_mono (projMat (I ω) * cz (torusHam3DOf L σ (sg ω)) (P ω) t (E + Complex.I * t) * projMat (J ω))
        (mul_nonneg hB hB) hBS
      simp only [mul_sum]
      linarith
    have h3 : ∀ ω, hsNormSq (cz (torusHam3DOf L σ (sg ω)) (P ω) t (E + Complex.I * t)) ≤ t * ∑ x, ∑ l, t * ‖rz σ (sg ω) t E x l‖ ^ 2 := by
      intro ω
      unfold hsNormSq
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      have e : cz (torusHam3DOf L σ (sg ω)) (P ω) t (E + Complex.I * t) x l =
          if x ∈ P ω ∧ l ∈ P ω then (t : ℂ) * rz σ (sg ω) t E x l else 0 := by
        simp only [cz, projMat, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
        by_cases a : x ∈ P ω <;> by_cases b : l ∈ P ω <;> simp [a, b, rz, torusRes3DOf]
      rw [e]
      split_ifs
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact le_of_eq (by ring)
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
    have h4 : t ^ 2 * ∑ ω ∈ s, q ω * ∑ x ∈ X₁ ∩ F ω, ∑ l ∈ X₂ ∩ F ω, ‖rz σ (sg ω) t E x l‖ ^ 2 ≤
        2 * (ε * t * N + ε * (t * ∑ ω ∈ s, q ω * ∑ x, ∑ l, t * ‖rz σ (sg ω) t E x l‖ ^ 2)) := by
      have a1 : t ^ 2 * ∑ ω ∈ s, q ω * ∑ x ∈ X₁ ∩ F ω, ∑ l ∈ X₂ ∩ F ω, ‖rz σ (sg ω) t E x l‖ ^ 2 ≤
          2 * ∑ ω ∈ s, q ω * gd ((Sc : ℂ) • (projMat (I ω) * cz (torusHam3DOf L σ (sg ω)) (P ω) t (E + Complex.I * t) * projMat (J ω))) := by
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun ω hω => ?_
        have := mul_le_mul_of_nonneg_left (h2 ω hω) (hq ω)
        linarith
      have a2 : ∑ ω ∈ s, q ω * hsNormSq (cz (torusHam3DOf L σ (sg ω)) (P ω) t (E + Complex.I * t)) ≤
          t * ∑ ω ∈ s, q ω * ∑ x, ∑ l, t * ‖rz σ (sg ω) t E x l‖ ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun ω _ => ?_
        have := mul_le_mul_of_nonneg_left (h3 ω) (hq ω)
        linarith
      refine a1.trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left a2 hε)
    have e1 : ∑ ω ∈ s, q ω * ∑ x ∈ X₁ ∩ F ω, ∑ l ∈ X₂ ∩ F ω, t * ‖rz σ (sg ω) t E x l‖ ^ 2 =
        t * ∑ ω ∈ s, q ω * ∑ x ∈ X₁ ∩ F ω, ∑ l ∈ X₂ ∩ F ω, ‖rz σ (sg ω) t E x l‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun ω _ => ?_
      simp only [← mul_sum]; ring
    rw [e1]
    refine le_of_mul_le_mul_left ?_ ht
    calc _ = t ^ 2 * ∑ ω ∈ s, q ω * ∑ x ∈ X₁ ∩ F ω, ∑ l ∈ X₂ ∩ F ω, ‖rz σ (sg ω) t E x l‖ ^ 2 := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  -- integrate
  have hcs : ∀ (f : Ω → Finset (Torus3D L)) (g : Ω → Finset (Torus3D L)),
      ∑ ω ∈ s, q ω * ∑ x ∈ f ω, ∑ l ∈ g ω, ∫ E in Set.Icc c₁ c₂, t * ‖rz σ (sg ω) t E x l‖ ^ 2 =
        ∫ E in Set.Icc c₁ c₂, ∑ ω ∈ s, q ω * ∑ x ∈ f ω, ∑ l ∈ g ω, t * ‖rz σ (sg ω) t E x l‖ ^ 2 := by
    intro f g
    rw [integral_finsetSum _ fun ω _ => (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun l _ => hi ω x l).const_mul _]
    refine sum_congr rfl fun ω _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun l _ => hi ω x l]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun l _ => hi ω x l]
  have hcont : ∀ (f : Ω → Finset (Torus3D L)) (g : Ω → Finset (Torus3D L)),
      Continuous fun E : ℝ => ∑ ω ∈ s, q ω * ∑ x ∈ f ω, ∑ l ∈ g ω, t * ‖rz σ (sg ω) t E x l‖ ^ 2 := fun f g =>
    continuous_finsetSum _ fun ω _ => continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun l _ => hc' ω x l)
  rw [hcs]
  have hfull := hcont (fun _ => univ) (fun _ => univ)
  refine (setIntegral_mono_on (hcont _ _).continuousOn.integrableOn_Icc
    ((continuous_const.add (continuous_const.mul hfull)).continuousOn.integrableOn_Icc) measurableSet_Icc key).trans ?_
  change ∫ E in Set.Icc c₁ c₂, (2 * ε * N + 2 * ε * ∑ ω ∈ s, q ω * ∑ x, ∑ l, t * ‖rz σ (sg ω) t E x l‖ ^ 2) ≤ _
  have k1 : IntegrableOn (fun E : ℝ => 2 * ε * ∑ ω ∈ s, q ω * ∑ x, ∑ l, t * ‖rz σ (sg ω) t E x l‖ ^ 2) (Set.Icc c₁ c₂) volume :=
    (continuous_const.mul hfull).continuousOn.integrableOn_Icc
  rw [integral_add (continuous_const.continuousOn.integrableOn_Icc) k1,
    setIntegral_const, Real.volume_real_Icc_of_le hc, smul_eq_mul, integral_const_mul, ← hcs]
  have h9 : ∑ ω ∈ s, q ω * ∑ x, ∑ l, ∫ E in Set.Icc c₁ c₂, t * ‖rz σ (sg ω) t E x l‖ ^ 2 ≤ Real.pi * N := by
    calc _ ≤ ∑ ω ∈ s, q ω * (Real.pi * N) := by
          refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hq ω)
          refine (sum_le_sum fun x _ => row_mass (σ := σ) (sg ω) ht hc x).trans (le_of_eq ?_)
          rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
      _ = (∑ ω ∈ s, q ω) * (Real.pi * N) := by rw [sum_mul]
      _ ≤ 1 * (Real.pi * N) := mul_le_mul_of_nonneg_right hq1 (by have := Real.pi_pos; positivity)
      _ = _ := one_mul _
  have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 2 * ε)
  calc _ ≤ (c₂ - c₁) * (2 * ε * N) + 2 * ε * (Real.pi * N) := add_le_add le_rfl h10
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The mass at distance more than `4 ρ`.** `sg` are the true signs, `y` the seeds. -/
theorem far_mass {Y : Type*} [Fintype Y] {p : (Torus3D L → Bool) → ℝ} {v : Y → ℝ} (hp : ∀ η, 0 ≤ p η) (hp1 : ∑ η, p η = 1)
    (hv : ∀ y, 0 ≤ v y) (hv1 : ∑ y, v y = 1) {Good : (Torus3D L → Bool) × Y → Prop} {P F : (Torus3D L → Bool) × Y → Finset (Torus3D L)}
    {t c₁ c₂ Sc κ ε B ν : ℝ} (ht : 0 < t) (hc : c₁ ≤ c₂) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hBS : B * B ≤ Sc)
    (hHB : HBound (univ.filter Good) (fun ω => p ω.1 * v ω.2) (fun ω => torusHam3DOf L σ ω.1) P t c₁ c₂ Sc κ ε)
    {ρ w : ℕ} (hρ : 1 ≤ ρ) (hw : 4 * w ≤ ρ) (hκ : 2 / ρ ≤ κ * Real.sqrt t)
    (hloc : ∀ ω, Good ω → ∀ E ∈ Set.Icc c₁ c₂, ∃ A, Local (rz σ ω.1 t E) (P ω) (torusGeo L).d A (F ω) B w)
    {Fb : Y → Torus3D L → Prop} {Nb : (Torus3D L → Bool) → Y → Torus3D L → Prop}
    (hFb : ∀ x, ∑ y, v y * (if Fb y x then 1 else 0) ≤ 1 / 4)
    (hNb : ∀ x, ∑ η, ∑ y, p η * v y * (if Nb η y x then 1 else 0) ≤ ν)
    (hGd : ∑ η, ∑ y, p η * v y * (if Good (η, y) then 0 else 1) ≤ ν)
    (hFi : ∀ η y x, Good (η, y) → ¬ Fb y x → ¬ Nb η y x → x ∈ F (η, y)) :
    ∑ η, p η * ∑ x, ∑ l, (if 4 * ρ < (torusGeo L).d x l then ∫ E in Set.Icc c₁ c₂, t * ‖rz σ η t E x l‖ ^ 2 else 0) ≤
      (4 * colC * ((c₂ - c₁) + Real.pi) * ε + 6 * Real.pi * ν) * Fintype.card (Torus3D L) := by
  obtain ⟨nb, n1, n2, n3⟩ := exists_cells (torusGeo L) (ρ := ρ) (M := 1728) fun A hA x => torus_pack L A hA x
  set g : (Torus3D L → Bool) → Torus3D L → Torus3D L → ℝ := fun η x l => ∫ E in Set.Icc c₁ c₂, t * ‖rz σ η t E x l‖ ^ 2 with hg
  have g0 : ∀ η x l, 0 ≤ g η x l := fun η x l => integral_nonneg fun E => by positivity
  have gs : ∀ η x l, g η x l = g η l x := fun η x l => by
    simp only [hg]
    refine integral_congr_ae (ae_of_all _ fun E => ?_)
    have : rz σ η t E x l = rz σ η t E l x := congrFun (congrFun (rz_symm (σ := σ) η t E) l) x
    simp only [this]
  have hN0 : (0 : ℝ) ≤ Fintype.card (Torus3D L) := Nat.cast_nonneg _
  have hq : ∀ ω : (Torus3D L → Bool) × Y, 0 ≤ p ω.1 * v ω.2 := fun ω => mul_nonneg (hp _) (hv _)
  have hqs : ∑ ω ∈ univ.filter Good, p ω.1 * v ω.2 ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hq ω).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hv1, mul_one, hp1]
  have hpa := pair_avg hp hv hv1 g0 gs Real.pi_pos.le (fun η x => row_mass (σ := σ) η ht hc x) (fr := fun x l => 4 * ρ < (torusGeo L).d x l)
    (Good := fun η y => Good (η, y)) (Fi := fun η y x => x ∈ F (η, y)) hFb hNb hGd hFi
  refine le_trans (le_of_eq (sum_congr rfl fun η _ => congrArg _ (sum_congr rfl fun x _ => sum_congr rfl fun l _ => ?_))) (hpa.trans ?_)
  · split_ifs <;> rfl
  have h1 : ∀ ω : (Torus3D L → Bool) × Y, ∑ x, ∑ l, (if 4 * ρ < (torusGeo L).d x l ∧ x ∈ F ω ∧ l ∈ F ω then g ω.1 x l else 0) ≤
      colC * (((2 : ℝ) ^ Fintype.card (Torus3D L))⁻¹ * ∑ c : Torus3D L → Bool, ∑ x ∈ redS nb c ∩ F ω, ∑ l ∈ whiteS nb c ∩ F ω, g ω.1 x l) := by
    intro ω
    have h2 := colour_avg' n1 (fr := fun x l => 4 * ρ < (torusGeo L).d x l) n3
      (h := fun x l => if x ∈ F ω ∧ l ∈ F ω then g ω.1 x l else 0) (fun x l => by split_ifs; exacts [g0 _ _ _, le_rfl])
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · refine sum_congr rfl fun x _ => sum_congr rfl fun l _ => ?_
      by_cases a : 4 * ρ < (torusGeo L).d x l <;> simp [a]
    · congr 2
      refine sum_congr rfl fun c _ => ?_
      rw [← filter_mem_eq_inter, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases a : x ∈ F ω
      · rw [ite_eq_left a, ← filter_mem_eq_inter, sum_filter]
        exact sum_congr rfl fun l _ => by simp [a]
      · simp [a]
  have h2 : ∀ c : Torus3D L → Bool, ∑ ω ∈ univ.filter Good, p ω.1 * v ω.2 * ∑ x ∈ redS nb c ∩ F ω, ∑ l ∈ whiteS nb c ∩ F ω, g ω.1 x l ≤
      2 * ε * ((c₂ - c₁) + Real.pi) * Fintype.card (Torus3D L) := fun c =>
    far_set (univ.filter Good) hq hqs (fun ω => ω.1) ht hc hε hB hBS hHB hρ hw hκ (fun ω hω => hloc ω (mem_filter.1 hω).2)
      fun x hx l hl => not_le.1 fun h => n2 x l h (disjoint_left.2 fun b h3 h4 => by
        have a1 := mem_redS.1 hx b h3
        have a2 := mem_whiteS.1 hl b h4
        rw [a1] at a2; exact absurd a2 (by decide))
  have h3 : ∑ η, ∑ y, p η * v y * (if Good (η, y) then ∑ x, ∑ l, (if 4 * ρ < (torusGeo L).d x l ∧ x ∈ F (η, y) ∧ l ∈ F (η, y) then g η x l else 0) else 0) ≤
      colC * (2 * ε * ((c₂ - c₁) + Real.pi) * Fintype.card (Torus3D L)) := by
    have e1 : ∑ η, ∑ y, p η * v y * (if Good (η, y) then ∑ x, ∑ l, (if 4 * ρ < (torusGeo L).d x l ∧ x ∈ F (η, y) ∧ l ∈ F (η, y) then g η x l else 0) else 0) =
        ∑ ω ∈ univ.filter Good, p ω.1 * v ω.2 * ∑ x, ∑ l, (if 4 * ρ < (torusGeo L).d x l ∧ x ∈ F ω ∧ l ∈ F ω then g ω.1 x l else 0) := by
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun η _ => sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [e1]
    refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h1 ω) (hq ω)).trans ?_
    have e2 : ∑ ω ∈ univ.filter Good, p ω.1 * v ω.2 * (colC * (((2 : ℝ) ^ Fintype.card (Torus3D L))⁻¹ *
        ∑ c : Torus3D L → Bool, ∑ x ∈ redS nb c ∩ F ω, ∑ l ∈ whiteS nb c ∩ F ω, g ω.1 x l)) =
        colC * (((2 : ℝ) ^ Fintype.card (Torus3D L))⁻¹ * ∑ c : Torus3D L → Bool,
          ∑ ω ∈ univ.filter Good, p ω.1 * v ω.2 * ∑ x ∈ redS nb c ∩ F ω, ∑ l ∈ whiteS nb c ∩ F ω, g ω.1 x l) := by
      rw [sum_comm (s := (univ : Finset (Torus3D L → Bool)))]
      simp only [← mul_sum]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun ω _ => ?_
      ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ colC_pos.le
    have h4 := sum_le_sum fun c (_ : c ∈ (univ : Finset (Torus3D L → Bool))) => h2 c
    rw [sum_const, nsmul_eq_mul, card_univ] at h4
    have e3 : ((Fintype.card (Torus3D L → Bool) : ℕ) : ℝ) = 2 ^ Fintype.card (Torus3D L) := by
      rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
    rw [e3] at h4
    have h5 : (0 : ℝ) < 2 ^ Fintype.card (Torus3D L) := by positivity
    rw [inv_mul_le_iff₀ h5]; exact h4
  have h6 : ∀ {A : ℝ}, A = _ → A ≤ _ := fun h => le_trans (le_of_eq h) h3
  calc _ ≤ 2 * (colC * (2 * ε * ((c₂ - c₁) + Real.pi) * Fintype.card (Torus3D L)) + 3 * Real.pi * ν * Fintype.card (Torus3D L)) :=
        mul_le_mul_of_nonneg_left (add_le_add (h6 (by
          refine sum_congr rfl fun η _ => sum_congr rfl fun y _ => congrArg _ ?_
          by_cases a : Good (η, y)
          · rw [ite_eq_left a, ite_eq_left a]
            refine sum_congr rfl fun x _ => sum_congr rfl fun l _ => ?_
            split_ifs <;> rfl
          · rw [ite_eq_right a, ite_eq_right a])) le_rfl) (by norm_num)
    _ = _ := by ring

end

end Anderson3D.Msd
