import Anderson3D.MomTimeIface
import Anderson3D.MsdProduct

/-!
# Time transfer: the Taylor step

For a filter `F` supported in `(c, d)` with difference quotient `q`, `F(H) (H - E - i s)⁻¹` splits as
`F(E) R + Q + i s Q R` with `R = (H - E - i s)⁻¹` and `Q = q(E, H)`. Integrating the second commutators over the energy:

* `taylor_bound`: `∫ ‖[X,[X, F(H) R]]‖₂² dE ≤ K ∫_{[c,d]} ‖[X,[X, R]]‖₂² dE + K θ⁴ N / s³`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix MeasureTheory AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open scoped BigOperators ComplexOrder

noncomputable section

/-- Constant of the second commutator of a resolvent. -/
def cRt (κ : ℝ) : ℝ := 2 * κ ^ 2 + κ

/-- Constant of the second commutator of `F(H) (H - E)⁻¹` far from the spectrum. -/
def cQt (a0 a1 a2 κ : ℝ) : ℝ := a2 + 2 * a1 * κ + a0 * cRt κ

/-- Constant of the difference quotient term. -/
def KQt (a0 a1 a2 b2 κ M : ℝ) : ℝ := b2 ^ 2 * (1 + (M + 1) ^ 2) + cQt a0 a1 a2 κ ^ 2 * (3 + 2 * M ^ 2)

/-- The constant of the Taylor step (it does not use `b1`). -/
def Kt (aI a0 a1 a2 b0 _b1 b2 κ M : ℝ) : ℝ :=
  3 * aI ^ 2 + Real.pi * (48 * b0 ^ 2 * cRt κ ^ 2 + 75 * KQt a0 a1 a2 b2 κ M)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Commutator algebra -/

lemma cmT_add (X : n → ℝ) (A B : Matrix n n ℂ) : cm X (A + B) = cm X A + cm X B := by
  funext a b; simp only [cm, Matrix.add_apply]; ring

lemma cmT_smul (X : n → ℝ) (c : ℂ) (A : Matrix n n ℂ) : cm X (c • A) = c • cm X A := by
  funext a b; simp only [cm, Matrix.smul_apply, smul_eq_mul]; ring

lemma cmT_neg (X : n → ℝ) (A : Matrix n n ℂ) : cm X (-A) = -cm X A := by
  funext a b; simp only [cm, Matrix.neg_apply]; ring

lemma cmT_one (X : n → ℝ) : cm X (1 : Matrix n n ℂ) = 0 := by
  funext a b
  simp only [cm, Matrix.one_apply, Matrix.zero_apply]
  split_ifs with h
  · subst h; simp
  · simp

lemma cmT_shift (X : n → ℝ) (A : Matrix n n ℂ) (z : ℂ) : cm X (A - z • (1 : Matrix n n ℂ)) = cm X A := by
  funext a b
  simp only [cm, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

/-- First commutator of an inverse. -/
lemma cmT_res (X : n → ℝ) {Rz Z D : Matrix n n ℂ} (hL : Rz * Z = 1) (hR : Z * Rz = 1) (hZ : cm X Z = D) :
    cm X Rz = -(Rz * D * Rz) := by
  have h0 : cm X Rz * Z + Rz * D = 0 := by rw [← hZ, ← cm_mul, hL, cmT_one]
  calc cm X Rz = cm X Rz * (Z * Rz) := by rw [hR, mul_one]
    _ = (cm X Rz * Z + Rz * D) * Rz - Rz * D * Rz := by noncomm_ring
    _ = -(Rz * D * Rz) := by rw [h0]; noncomm_ring

/-- Second commutator of an inverse. -/
lemma cmT_res2 (X : n → ℝ) {Rz Z D : Matrix n n ℂ} (hL : Rz * Z = 1) (hR : Z * Rz = 1) (hZ : cm X Z = D) :
    cm X (cm X Rz) = Rz * (D * Rz * (D * Rz) + D * Rz * (D * Rz) - cm X D * Rz) := by
  have h1 := cmT_res X hL hR hZ
  rw [h1, cmT_neg, cm_mul, cm_mul, h1]; noncomm_ring

lemma cmT_res_bd (X : n → ℝ) {Rz Z D : Matrix n n ℂ} {r α β : ℝ} (hL : Rz * Z = 1) (hR : Z * Rz = 1)
    (hZ : cm X Z = D) (hr : OpNormLe Rz r) (hD : OpNormLe D α) (hD2 : OpNormLe (cm X D) β) :
    OpNormLe (cm X Rz) (r * α * r) ∧
    OpNormLe (cm X (cm X Rz)) (r * (α * r * (α * r) + α * r * (α * r) + β * r)) ∧
    hsNorm (cm X (cm X Rz)) ≤ hsNorm Rz * (α * r * (α * r) + α * r * (α * r) + β * r) := by
  have hW : OpNormLe (D * Rz * (D * Rz) + D * Rz * (D * Rz) - cm X D * Rz)
      (α * r * (α * r) + α * r * (α * r) + β * r) :=
    opNormLe_sub (opNormLe_add (opNormLe_mul (opNormLe_mul hD hr) (opNormLe_mul hD hr))
      (opNormLe_mul (opNormLe_mul hD hr) (opNormLe_mul hD hr))) (opNormLe_mul hD2 hr)
  rw [cmT_res2 X hL hR hZ, cmT_res X hL hR hZ]
  exact ⟨opNormLe_neg (opNormLe_mul (opNormLe_mul hr hD) hr), opNormLe_mul hr hW, hs_mul_right hW⟩

/-- Hilbert-Schmidt norm from the operator norm. -/
lemma hsT_le_card {A : Matrix n n ℂ} {C : ℝ} (h : OpNormLe A C) : hsNormSq A ≤ (Fintype.card n : ℝ) * C ^ 2 := by
  rw [hsNormSq_eq_sum_col]
  have e1 : ∀ j : n, vecNormSq (Pi.single j (1 : ℂ) : n → ℂ) = 1 := fun j => by
    rw [vecNormSq, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  calc ∑ j, vecNormSq (A *ᵥ Pi.single j 1) ≤ ∑ _j : n, C ^ 2 := Finset.sum_le_sum fun j _ => by
        have := (opNormLe_iff_sq A h.1).1 h (Pi.single j 1)
        rwa [e1, mul_one] at this
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Resolvents as functions of `H` -/

variable {H : Matrix n n ℂ} (hH : H.IsHermitian)

lemma fnT_inv (z : ℂ) (hz : ∀ k, (hH.eigenvalues k : ℂ) - z ≠ 0) :
    fn hH (fun x => ((x : ℂ) - z)⁻¹) * fn hH (fun x => (x : ℂ) - z) = 1 ∧
    fn hH (fun x => (x : ℂ) - z) * fn hH (fun x => ((x : ℂ) - z)⁻¹) = 1 := by
  rw [fn_mul, fn_mul, ← fn_one hH]
  exact ⟨fn_congr hH fun k => inv_mul_cancel₀ (hz k), fn_congr hH fun k => mul_inv_cancel₀ (hz k)⟩

lemma cmT_fn_shift (X : n → ℝ) (z : ℂ) : cm X (fn hH (fun x => (x : ℂ) - z)) = cm X H := by
  rw [fn_shift, cmT_shift]

lemma resT_bd (X : n → ℝ) {z : ℂ} {r κ θ : ℝ} (hz : ∀ k, (hH.eigenvalues k : ℂ) - z ≠ 0)
    (hr : OpNormLe (fn hH (fun x => ((x : ℂ) - z)⁻¹)) r)
    (h1 : OpNormLe (cm X H) (κ * θ)) (h2 : OpNormLe (cm X (cm X H)) (κ * θ ^ 2)) :
    OpNormLe (cm X (fn hH (fun x => ((x : ℂ) - z)⁻¹))) (r * (κ * θ) * r) ∧
    OpNormLe (cm X (cm X (fn hH (fun x => ((x : ℂ) - z)⁻¹))))
      (r * (κ * θ * r * (κ * θ * r) + κ * θ * r * (κ * θ * r) + κ * θ ^ 2 * r)) ∧
    hsNorm (cm X (cm X (fn hH (fun x => ((x : ℂ) - z)⁻¹)))) ≤
      hsNorm (fn hH (fun x => ((x : ℂ) - z)⁻¹)) * (κ * θ * r * (κ * θ * r) + κ * θ * r * (κ * θ * r) + κ * θ ^ 2 * r) :=
  cmT_res_bd X (fnT_inv hH z hz).1 (fnT_inv hH z hz).2 (cmT_fn_shift hH X z) hr h1 h2

lemma normT_res {s : ℝ} (hs : 0 < s) (E x : ℝ) : ‖((x : ℂ) - (E + s * Complex.I))⁻¹‖ ≤ s⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hs ?_
  have h := Complex.abs_im_le_norm ((x : ℂ) - (E + s * Complex.I))
  have e : ((x : ℂ) - (E + s * Complex.I)).im = -s := by simp
  rw [e, abs_neg, abs_of_pos hs] at h
  exact h

lemma normT_res_sq (s E x : ℝ) : ‖((x : ℂ) - (E + s * Complex.I))⁻¹‖ ^ 2 = 1 / ((x - E) ^ 2 + s ^ 2) := by
  have h : ‖(x : ℂ) - (E + s * Complex.I)‖ ^ 2 = (x - E) ^ 2 + s ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [norm_inv, inv_pow, h, one_div]

lemma hsT_res (s E : ℝ) : hsNormSq (res hH s E) = ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2) := by
  rw [res, hs_fn]
  exact sum_congr rfl fun k _ => normT_res_sq s E _

lemma opT_res {s : ℝ} (hs : 0 < s) (E : ℝ) : OpNormLe (res hH s E) s⁻¹ :=
  opNormLe_fn hH (inv_nonneg.2 hs.le) fun _ => normT_res hs E _

/-- Second commutator of the resolvent in Hilbert-Schmidt norm. -/
lemma resR_hs (X : n → ℝ) {s κ θ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hθ : 0 < θ) (E : ℝ)
    (h1 : OpNormLe (cm X H) (κ * θ)) (h2 : OpNormLe (cm X (cm X H)) (κ * θ ^ 2)) :
    hsNorm (cm X (cm X (res hH s E))) ≤ cRt κ * θ ^ 2 * (s⁻¹) ^ 2 * hsNorm (res hH s E) := by
  have hb := (resT_bd hH X (z := (E : ℂ) + s * Complex.I) (fun _ => den_ne hs E _) (opT_res hH hs E) h1 h2).2.2
  refine hb.trans ?_
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left h1.1 hθ
  set ρ := s⁻¹ with hρ
  have hρ1 : 1 ≤ ρ := one_le_inv₀ hs |>.2 hs1
  have hρ2 : ρ ≤ ρ ^ 2 := by nlinarith
  have hh := hsNorm_nonneg (res hH s E)
  have e : κ * θ * ρ * (κ * θ * ρ) + κ * θ * ρ * (κ * θ * ρ) + κ * θ ^ 2 * ρ ≤ cRt κ * θ ^ 2 * ρ ^ 2 := by
    rw [cRt]
    have := mul_le_mul_of_nonneg_left hρ2 (mul_nonneg hκ (sq_nonneg θ))
    nlinarith
  calc hsNorm (res hH s E) * (κ * θ * ρ * (κ * θ * ρ) + κ * θ * ρ * (κ * θ * ρ) + κ * θ ^ 2 * ρ)
      ≤ hsNorm (res hH s E) * (cRt κ * θ ^ 2 * ρ ^ 2) := mul_le_mul_of_nonneg_left e hh
    _ = _ := by ring

/-! ### The difference quotient term -/

section Quot

variable (X : n → ℝ) {θ κ M c d a0 a1 a2 b2 : ℝ} {F : ℝ → ℂ} {q : ℝ → ℝ → ℂ}

/-- Far from the spectrum. -/
lemma qT_far (hθ : 0 < θ) (heig : ∀ k, |hH.eigenvalues k| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (hFsupp : ∀ x, x ∉ Set.Ioo c d → F x = 0)
    (h1 : OpNormLe (cm X H) (κ * θ)) (h2 : OpNormLe (cm X (cm X H)) (κ * θ ^ 2))
    (hF0 : OpNormLe (fn hH F) a0) (hF1 : OpNormLe (cm X (fn hH F)) (a1 * θ))
    (hF2 : OpNormLe (cm X (cm X (fn hH F))) (a2 * θ ^ 2))
    (hq : ∀ E x, ((x - E : ℝ) : ℂ) * q E x = F x - F E) {E : ℝ} (hE : M + 1 < |E|) :
    OpNormLe (cm X (cm X (fn hH (q E)))) (cQt a0 a1 a2 κ * θ ^ 2 * (|E| - M)⁻¹) := by
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left h1.1 hθ
  have ha0 : 0 ≤ a0 := hF0.1
  have ha1 : 0 ≤ a1 := nonneg_of_mul_nonneg_left hF1.1 hθ
  have he1 : 1 < |E| - M := by linarith
  have he0 : 0 < |E| - M := by linarith
  set r0 := (|E| - M)⁻¹ with hr0
  have hr00 : 0 < r0 := inv_pos.2 he0
  have hr01 : r0 ≤ 1 := inv_le_one_of_one_le₀ he1.le
  have hFE : F E = 0 := hFsupp E fun hmem => by
    have hc' := abs_le.1 hc
    have hd' := abs_le.1 hd
    have : |E| < M + 1 := abs_lt.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    linarith
  have hgap : ∀ k, |E| - M ≤ |hH.eigenvalues k - E| := fun k => by
    have h3 := abs_sub_abs_le_abs_sub E (hH.eigenvalues k)
    rw [abs_sub_comm] at h3
    linarith [heig k]
  have hz : ∀ k, (hH.eigenvalues k : ℂ) - (E : ℂ) ≠ 0 := fun k h0 => by
    have h4 : hH.eigenvalues k - E = 0 := by exact_mod_cast h0
    have := hgap k
    rw [h4, abs_zero] at this
    linarith
  have hr : OpNormLe (fn hH (fun x => ((x : ℂ) - (E : ℂ))⁻¹)) r0 := opNormLe_fn hH hr00.le fun k => by
    rw [norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ he0 (hgap k)
  have hQ : fn hH (q E) = fn hH F * fn hH (fun x => ((x : ℂ) - (E : ℂ))⁻¹) := by
    rw [fn_mul]
    refine fn_congr hH fun k => ?_
    have h5 := hq E (hH.eigenvalues k)
    rw [hFE, sub_zero, Complex.ofReal_sub] at h5
    rw [eq_mul_inv_iff_mul_eq₀ (hz k), mul_comm]
    exact h5
  have hb := resT_bd hH X hz hr h1 h2
  rw [hQ, cm_cm_mul]
  refine opNormLe_mono (opNormLe_add (opNormLe_add (opNormLe_mul hF2 hr)
    (opNormLe_smul (2 : ℂ) (opNormLe_mul hF1 hb.1))) (opNormLe_mul hF0 hb.2.1)) ?_
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hn2, cQt, cRt]
  have h6 : r0 * r0 ≤ r0 := mul_le_of_le_one_left hr00.le hr01
  have h7 : r0 * r0 * r0 ≤ r0 := (mul_le_of_le_one_right (mul_nonneg hr00.le hr00.le) hr01).trans h6
  have h8 := mul_le_mul_of_nonneg_left h6 (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ha1) hκ)
    (sq_nonneg θ)) (mul_nonneg (mul_nonneg ha0 hκ) (sq_nonneg θ)))
  have h9 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ha0) (sq_nonneg κ))
    (sq_nonneg θ))
  nlinarith

/-- The difference quotient term at every energy. -/
lemma qT_hs (hθ : 0 < θ) (hM : 0 ≤ M) (heig : ∀ k, |hH.eigenvalues k| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (hFsupp : ∀ x, x ∉ Set.Ioo c d → F x = 0)
    (h1 : OpNormLe (cm X H) (κ * θ)) (h2 : OpNormLe (cm X (cm X H)) (κ * θ ^ 2))
    (hF0 : OpNormLe (fn hH F) a0) (hF1 : OpNormLe (cm X (fn hH F)) (a1 * θ))
    (hF2 : OpNormLe (cm X (cm X (fn hH F))) (a2 * θ ^ 2))
    (hq : ∀ E x, ((x - E : ℝ) : ℂ) * q E x = F x - F E)
    (hq2 : ∀ E, OpNormLe (cm X (cm X (fn hH (q E)))) (b2 * θ ^ 2)) (E : ℝ) :
    hs2 X (fn hH (q E)) ≤ (Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M / (1 + E ^ 2) := by
  have hpos : 0 < 1 + E ^ 2 := by positivity
  have hN : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hpos]
  by_cases hE : |E| ≤ M + 1
  · have hA := hsT_le_card (hq2 E)
    have hE2 : 1 + E ^ 2 ≤ 1 + (M + 1) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg E) hE 2
      rw [sq_abs] at this
      linarith
    have hK : b2 ^ 2 * (1 + (M + 1) ^ 2) ≤ KQt a0 a1 a2 b2 κ M := by
      rw [KQt]; exact le_add_of_nonneg_right (by positivity)
    calc hs2 X (fn hH (q E)) * (1 + E ^ 2) ≤ (Fintype.card n : ℝ) * (b2 * θ ^ 2) ^ 2 * (1 + (M + 1) ^ 2) :=
          mul_le_mul hA hE2 hpos.le (by positivity)
      _ = (Fintype.card n : ℝ) * θ ^ 4 * (b2 ^ 2 * (1 + (M + 1) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)
  · have hE' : M + 1 < |E| := lt_of_not_ge hE
    have hA := hsT_le_card (qT_far hH X hθ heig hc hd hFsupp h1 h2 hF0 hF1 hF2 hq hE')
    set e := |E| - M with he
    have he1 : 1 ≤ e := by linarith
    have hEe : E ^ 2 = (e + M) ^ 2 := by rw [he, sub_add_cancel, sq_abs]
    have hE2 : 1 + E ^ 2 ≤ (3 + 2 * M ^ 2) * e ^ 2 := by
      rw [hEe]
      nlinarith [sq_nonneg (e - M), mul_nonneg (sq_nonneg M) (sub_nonneg.2 (one_le_pow₀ he1 (n := 2)))]
    have hee : e⁻¹ ^ 2 * e ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by linarith)]; norm_num
    have hK : cQt a0 a1 a2 κ ^ 2 * (3 + 2 * M ^ 2) ≤ KQt a0 a1 a2 b2 κ M := by
      rw [KQt]; exact le_add_of_nonneg_left (by positivity)
    calc hs2 X (fn hH (q E)) * (1 + E ^ 2) ≤ (Fintype.card n : ℝ) * (cQt a0 a1 a2 κ * θ ^ 2 * e⁻¹) ^ 2 *
          ((3 + 2 * M ^ 2) * e ^ 2) := mul_le_mul hA hE2 hpos.le (by positivity)
      _ = (Fintype.card n : ℝ) * θ ^ 4 * (cQt a0 a1 a2 κ ^ 2 * (3 + 2 * M ^ 2)) * (e⁻¹ ^ 2 * e ^ 2) := by ring
      _ = (Fintype.card n : ℝ) * θ ^ 4 * (cQt a0 a1 a2 κ ^ 2 * (3 + 2 * M ^ 2)) := by rw [hee, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)

end Quot

/-! ### The pointwise bound -/

lemma fresT_split {F : ℝ → ℂ} {q : ℝ → ℝ → ℂ} (hq : ∀ E x, ((x - E : ℝ) : ℂ) * q E x = F x - F E)
    {s : ℝ} (hs : 0 < s) (E : ℝ) :
    fres hH F s E = F E • res hH s E + fn hH (q E) + (Complex.I * s) • (fn hH (q E) * res hH s E) := by
  unfold res fres
  rw [fn_mul, ← fn_smul, ← fn_smul, fn_add, fn_add]
  refine fn_congr hH fun k => ?_
  set x := hH.eigenvalues k
  have hw := den_ne hs E x
  have h := hq E x
  push_cast at h
  have h2 : F x = F E + q E x * ((x : ℂ) - (E + s * Complex.I)) + Complex.I * s * q E x := by
    linear_combination (-1 : ℂ) * h
  calc F x * ((x : ℂ) - (E + s * Complex.I))⁻¹
      = (F E + q E x * ((x : ℂ) - (E + s * Complex.I)) + Complex.I * s * q E x) *
        ((x : ℂ) - (E + s * Complex.I))⁻¹ := by rw [← h2]
    _ = F E * ((x : ℂ) - (E + s * Complex.I))⁻¹ + q E x * (((x : ℂ) - (E + s * Complex.I)) *
        ((x : ℂ) - (E + s * Complex.I))⁻¹) + Complex.I * s * (q E x * ((x : ℂ) - (E + s * Complex.I))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hw, mul_one]
/-- The pointwise bound. -/
lemma pointT (X : n → ℝ) {θ κ M s c d a0 a1 a2 b0 b2 : ℝ} {F : ℝ → ℂ} {q : ℝ → ℝ → ℂ}
    (hθ : 0 < θ) (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (heig : ∀ k, |hH.eigenvalues k| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) (hFsupp : ∀ x, x ∉ Set.Ioo c d → F x = 0)
    (h1 : OpNormLe (cm X H) (κ * θ)) (h2 : OpNormLe (cm X (cm X H)) (κ * θ ^ 2))
    (hF0 : OpNormLe (fn hH F) a0) (hF1 : OpNormLe (cm X (fn hH F)) (a1 * θ))
    (hF2 : OpNormLe (cm X (cm X (fn hH F))) (a2 * θ ^ 2))
    (hq : ∀ E x, ((x - E : ℝ) : ℂ) * q E x = F x - F E)
    (hq0 : ∀ E, OpNormLe (fn hH (q E)) b0)
    (hq2 : ∀ E, OpNormLe (cm X (cm X (fn hH (q E)))) (b2 * θ ^ 2)) (E : ℝ) :
    hs2 X (fres hH F s E) ≤ 3 * (‖F E‖ ^ 2 * hs2 X (res hH s E)) +
      48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 * ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2) +
      75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) * (1 / ((0 - E) ^ 2 + 1 ^ 2)) := by
  have hsplit := fresT_split hH hq hs E
  have hb0 : 0 ≤ b0 := (hq0 E).1
  have hu := resR_hs hH X hs hs1 hθ E h1 h2
  have hw := second_mul X (hq0 E) (opT_res hH hs E)
  have hv := qT_hs hH X hθ hM heig hc hd hFsupp h1 h2 hF0 hF1 hF2 hq hq2 E
  have hIs : ‖Complex.I * (s : ℂ)‖ = s := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hT : hsNorm (cm X (cm X (fres hH F s E))) ≤ ‖F E‖ * hsNorm (cm X (cm X (res hH s E))) +
      hsNorm (cm X (cm X (fn hH (q E)))) + s * hsNorm (cm X (cm X (fn hH (q E) * res hH s E))) := by
    rw [hsplit]
    simp only [cmT_add, cmT_smul]
    refine (hsNorm_add_le _ _).trans (add_le_add ((hsNorm_add_le _ _).trans
      (add_le_add (le_of_eq (hsNorm_smul _ _)) le_rfl)) (le_of_eq ?_))
    rw [hsNorm_smul, hIs]
  have hFr : hs2 X (fres hH F s E) = hsNorm (cm X (cm X (fres hH F s E))) ^ 2 := (hsNorm_sq _).symm
  have hRr : hs2 X (res hH s E) = hsNorm (cm X (cm X (res hH s E))) ^ 2 := (hsNorm_sq _).symm
  have hQr : hs2 X (fn hH (q E)) = hsNorm (cm X (cm X (fn hH (q E)))) ^ 2 := (hsNorm_sq _).symm
  have hn2 : hsNorm (res hH s E) ^ 2 = ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2) := by
    rw [hsNorm_sq, hsT_res]
  rw [hFr, hRr]
  rw [hQr] at hv
  set u := hsNorm (cm X (cm X (res hH s E))) with hu_def
  set v := hsNorm (cm X (cm X (fn hH (q E)))) with hv_def
  set w := hsNorm (cm X (cm X (fn hH (q E) * res hH s E))) with hw_def
  set T := hsNorm (cm X (cm X (fres hH F s E))) with hT_def
  set S := ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2) with hS_def
  have hu0 : 0 ≤ u := hsNorm_nonneg _
  have hv0 : 0 ≤ v := hsNorm_nonneg _
  have hT0 : 0 ≤ T := hsNorm_nonneg _
  have hA0 : 0 ≤ ‖F E‖ := norm_nonneg _
  have hsw : s * w ≤ 4 * (s * b0 * u) + 4 * v := by
    have h3 := mul_le_mul_of_nonneg_left hw hs.le
    rw [show s * (4 * (b0 * u + s⁻¹ * v)) = 4 * (s * b0 * u) + 4 * (s * s⁻¹) * v by ring,
      mul_inv_cancel₀ hs.ne', mul_one] at h3
    exact h3
  have hT' : T ≤ ‖F E‖ * u + 4 * (s * b0 * u) + 5 * v := by linarith
  have hT2 : T ^ 2 ≤ 3 * ((‖F E‖ * u) ^ 2 + (4 * (s * b0 * u)) ^ 2 + (5 * v) ^ 2) := by
    have h4 := pow_le_pow_left₀ hT0 hT' 2
    nlinarith [sq_nonneg (‖F E‖ * u - 4 * (s * b0 * u)), sq_nonneg (‖F E‖ * u - 5 * v),
      sq_nonneg (4 * (s * b0 * u) - 5 * v)]
  have hu2 : u ^ 2 ≤ cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 4 * S := by
    have h5 := pow_le_pow_left₀ hu0 hu 2
    calc u ^ 2 ≤ (cRt κ * θ ^ 2 * (s⁻¹) ^ 2 * hsNorm (res hH s E)) ^ 2 := h5
      _ = cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 4 * hsNorm (res hH s E) ^ 2 := by ring
      _ = _ := by rw [hn2]
  have hss : s ^ 2 * (s⁻¹) ^ 4 = (s⁻¹) ^ 2 := by
    rw [show s ^ 2 * (s⁻¹) ^ 4 = (s * s⁻¹) ^ 2 * (s⁻¹) ^ 2 by ring, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
  have hsu : s ^ 2 * u ^ 2 ≤ cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 * S := by
    calc s ^ 2 * u ^ 2 ≤ s ^ 2 * (cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 4 * S) := mul_le_mul_of_nonneg_left hu2 (sq_nonneg s)
      _ = cRt κ ^ 2 * θ ^ 4 * (s ^ 2 * (s⁻¹) ^ 4) * S := by ring
      _ = _ := by rw [hss]
  have e3 : (0 - E) ^ 2 + 1 ^ 2 = 1 + E ^ 2 := by ring
  have hv2 : v ^ 2 ≤ (Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M * (1 / ((0 - E) ^ 2 + 1 ^ 2)) := by
    rw [e3, mul_one_div]; exact hv
  have k1 := mul_le_mul_of_nonneg_left hsu (by positivity : (0 : ℝ) ≤ 48 * b0 ^ 2)
  have k2 := mul_le_mul_of_nonneg_left hv2 (by norm_num : (0 : ℝ) ≤ 75)
  calc T ^ 2 ≤ 3 * ((‖F E‖ * u) ^ 2 + (4 * (s * b0 * u)) ^ 2 + (5 * v) ^ 2) := hT2
    _ = 3 * (‖F E‖ ^ 2 * u ^ 2) + 48 * b0 ^ 2 * (s ^ 2 * u ^ 2) + 75 * v ^ 2 := by ring
    _ ≤ _ := by linarith

/-! ### Energy integrals -/

lemma cauchyT (lam : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫⁻ E, ENNReal.ofReal (η / ((lam - E) ^ 2 + η ^ 2)) ≤ ENNReal.ofReal Real.pi := by
  set g : ℝ → ℝ := fun x => (1 + x ^ 2)⁻¹ with hg
  have e : (fun E => η / ((lam - E) ^ 2 + η ^ 2)) = fun E => η⁻¹ * g ((E - lam) / η) := by
    funext E; rw [hg]; field_simp; ring
  have h1 : Integrable fun E => g (E / η) := integrable_inv_one_add_sq.comp_div hη.ne'
  have h2 : Integrable fun E => η⁻¹ * g ((E - lam) / η) := (h1.comp_sub_right lam).const_mul _
  simp_rw [congrFun e]
  rw [← ofReal_integral_eq_lintegral_ofReal h2
    (Filter.Eventually.of_forall fun E => by simp only [hg, Pi.zero_apply]; positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_const_mul, integral_sub_right_eq_self (fun E => g (E / η)) lam, Measure.integral_comp_div g η, hg,
    integral_univ_inv_one_add_sq, abs_of_pos hη, smul_eq_mul, inv_mul_cancel_left₀ hη.ne']

lemma cauchyT1 (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ E, ENNReal.ofReal (1 / ((lam - E) ^ 2 + s ^ 2)) ≤ ENNReal.ofReal (Real.pi * s⁻¹) := by
  have e : ∀ E, ENNReal.ofReal (1 / ((lam - E) ^ 2 + s ^ 2)) =
      ENNReal.ofReal s⁻¹ * ENNReal.ofReal (s / ((lam - E) ^ 2 + s ^ 2)) := fun E => by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
    congr 1
    rw [← mul_div_assoc, inv_mul_cancel₀ hs.ne']
  rw [lintegral_congr e, lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul Real.pi_pos.le,
    mul_comm (ENNReal.ofReal Real.pi)]
  gcongr
  exact cauchyT lam hs

lemma lintT_sum {s : ℝ} (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ E, ENNReal.ofReal (C * ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2)) ≤
      ENNReal.ofReal (C * ((Fintype.card n : ℝ) * (Real.pi * s⁻¹))) := by
  have e : ∀ E, ENNReal.ofReal (C * ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2)) =
      ENNReal.ofReal C * ∑ k, ENNReal.ofReal (1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2)) := fun E => by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  rw [lintegral_congr e, lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => by fun_prop),
    lintegral_finsetSum _ fun k _ => by fun_prop, ENNReal.ofReal_mul hC]
  gcongr
  calc ∑ k, ∫⁻ E, ENNReal.ofReal (1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2))
      ≤ ∑ _k : n, ENNReal.ofReal (Real.pi * s⁻¹) := Finset.sum_le_sum fun k _ => cauchyT1 _ hs
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

lemma lintT_one {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ E : ℝ, ENNReal.ofReal (C * (1 / ((0 - E) ^ 2 + 1 ^ 2))) ≤ ENNReal.ofReal (C * Real.pi) := by
  have e : ∀ E : ℝ, ENNReal.ofReal (C * (1 / ((0 - E) ^ 2 + 1 ^ 2))) =
      ENNReal.ofReal C * ENNReal.ofReal (1 / ((0 - E) ^ 2 + 1 ^ 2)) := fun E => ENNReal.ofReal_mul hC
  rw [lintegral_congr e, lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul hC]
  gcongr
  have h := cauchyT1 0 one_pos
  rwa [inv_one, mul_one] at h

/-! ### The Taylor step -/

/-- **The Taylor step.** -/
theorem taylor_bound (X : n → ℝ) {θ κ M s c d aI a0 a1 a2 b0 b1 b2 : ℝ} {F : ℝ → ℂ} {q : ℝ → ℝ → ℂ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (heig : ∀ k, |hH.eigenvalues k| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) (hFsupp : ∀ x, x ∉ Set.Ioo c d → F x = 0) (hFsup : ∀ x, ‖F x‖ ≤ aI)
    (h1 : OpNormLe (cm X H) (κ * θ)) (h2 : OpNormLe (cm X (cm X H)) (κ * θ ^ 2))
    (hF0 : OpNormLe (fn hH F) a0) (hF1 : OpNormLe (cm X (fn hH F)) (a1 * θ))
    (hF2 : OpNormLe (cm X (cm X (fn hH F))) (a2 * θ ^ 2))
    (hq : ∀ E x, ((x - E : ℝ) : ℂ) * q E x = F x - F E)
    (hq0 : ∀ E, OpNormLe (fn hH (q E)) b0) (hq1 : ∀ E, OpNormLe (cm X (fn hH (q E))) (b1 * θ))
    (hq2 : ∀ E, OpNormLe (cm X (cm X (fn hH (q E)))) (b2 * θ ^ 2)) :
    ∫⁻ E, ENNReal.ofReal (hs2 X (fres hH F s E)) ≤
      ENNReal.ofReal (Kt aI a0 a1 a2 b0 b1 b2 κ M) * (∫⁻ E in Set.Icc c d, ENNReal.ofReal (hs2 X (res hH s E)))
      + ENNReal.ofReal (Kt aI a0 a1 a2 b0 b1 b2 κ M * θ ^ 4 * (Fintype.card n : ℝ) / s ^ 3) := by
  -- `θ ≤ 1` and the bound on `[X, q(E, H)]` are not needed.
  have _ := hθ1
  have _ := hq1
  have hKQ : 0 ≤ KQt a0 a1 a2 b2 κ M := by rw [KQt]; positivity
  have hN : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
  have hC2 : 0 ≤ 48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 := by positivity
  have hC3 : 0 ≤ 75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) :=
    mul_nonneg (by norm_num) (mul_nonneg (by positivity) hKQ)
  have hpt : ∀ E, ENNReal.ofReal (hs2 X (fres hH F s E)) ≤
      (Set.Icc c d).indicator (fun E => ENNReal.ofReal (3 * aI ^ 2 * hs2 X (res hH s E))) E +
      (ENNReal.ofReal (48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 * ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2)) +
      ENNReal.ofReal (75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) * (1 / ((0 - E) ^ 2 + 1 ^ 2)))) :=
      fun E => by
    have hp := pointT hH X hθ hs hs1 hM heig hc hd hFsupp h1 h2 hF0 hF1 hF2 hq hq0 hq2 E
    have hR0 : 0 ≤ hs2 X (res hH s E) := hsNormSq_nonneg _
    have t1n : 0 ≤ 3 * (‖F E‖ ^ 2 * hs2 X (res hH s E)) := mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hR0)
    have t2n : 0 ≤ 48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 * ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2) :=
      mul_nonneg hC2 (Finset.sum_nonneg fun k _ => by positivity)
    have t3n : 0 ≤ 75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) * (1 / ((0 - E) ^ 2 + 1 ^ 2)) :=
      mul_nonneg hC3 (by positivity)
    refine (ENNReal.ofReal_le_ofReal hp).trans ?_
    rw [ENNReal.ofReal_add (add_nonneg t1n t2n) t3n, ENNReal.ofReal_add t1n t2n, add_assoc]
    refine add_le_add ?_ le_rfl
    by_cases hE : E ∈ Set.Icc c d
    · rw [Set.indicator_of_mem hE]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (hFsup E) 2
      nlinarith [mul_le_mul_of_nonneg_right h3 hR0]
    · rw [Set.indicator_of_notMem hE, hFsupp E fun h => hE (Set.Ioo_subset_Icc_self h)]
      simp
  have hm2 : Measurable fun E : ℝ =>
      ENNReal.ofReal (48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 * ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2)) :=
    (measurable_const.mul (Finset.measurable_sum _ fun k _ => by fun_prop)).ennreal_ofReal
  have hm3 : Measurable fun E : ℝ =>
      ENNReal.ofReal (75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) * (1 / ((0 - E) ^ 2 + 1 ^ 2))) := by
    fun_prop
  have hm23 : Measurable fun E : ℝ =>
      ENNReal.ofReal (48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 * ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2)) +
      ENNReal.ofReal (75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) * (1 / ((0 - E) ^ 2 + 1 ^ 2))) :=
    hm2.add hm3
  have hρ : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  have hρ1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  have hρ3 : 1 ≤ s⁻¹ ^ 3 := one_le_pow₀ hρ1
  have hP : 0 ≤ θ ^ 4 * (Fintype.card n : ℝ) := by positivity
  have h3K : 3 * aI ^ 2 ≤ Kt aI a0 a1 a2 b0 b1 b2 κ M := by
    rw [Kt]
    exact le_add_of_nonneg_right (mul_nonneg Real.pi_pos.le (add_nonneg (by positivity) (mul_nonneg (by norm_num) hKQ)))
  have hfinal : 48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 * ((Fintype.card n : ℝ) * (Real.pi * s⁻¹)) +
      75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) * Real.pi ≤
      Kt aI a0 a1 a2 b0 b1 b2 κ M * θ ^ 4 * (Fintype.card n : ℝ) / s ^ 3 := by
    rw [Kt, div_eq_mul_inv, ← inv_pow]
    have k1 := mul_le_mul_of_nonneg_left hρ3
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 75) hKQ) Real.pi_pos.le) hP)
    have k2 : 0 ≤ 3 * aI ^ 2 * (θ ^ 4 * (Fintype.card n : ℝ)) * s⁻¹ ^ 3 :=
      mul_nonneg (mul_nonneg (by positivity) hP) (pow_nonneg hρ 3)
    nlinarith
  calc ∫⁻ E, ENNReal.ofReal (hs2 X (fres hH F s E))
      ≤ ∫⁻ E, ((Set.Icc c d).indicator (fun E => ENNReal.ofReal (3 * aI ^ 2 * hs2 X (res hH s E))) E +
      (ENNReal.ofReal (48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 * ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2)) +
      ENNReal.ofReal (75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) * (1 / ((0 - E) ^ 2 + 1 ^ 2))))) :=
        lintegral_mono hpt
    _ = (∫⁻ E in Set.Icc c d, ENNReal.ofReal (3 * aI ^ 2 * hs2 X (res hH s E))) +
      ((∫⁻ E, ENNReal.ofReal (48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 *
        ∑ k, 1 / ((hH.eigenvalues k - E) ^ 2 + s ^ 2))) +
      ∫⁻ E, ENNReal.ofReal (75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) * (1 / ((0 - E) ^ 2 + 1 ^ 2)))) := by
        rw [lintegral_add_right _ hm23, lintegral_add_left hm2, lintegral_indicator measurableSet_Icc]
    _ ≤ ENNReal.ofReal (3 * aI ^ 2) * (∫⁻ E in Set.Icc c d, ENNReal.ofReal (hs2 X (res hH s E))) +
      (ENNReal.ofReal (48 * b0 ^ 2 * cRt κ ^ 2 * θ ^ 4 * (s⁻¹) ^ 2 * ((Fintype.card n : ℝ) * (Real.pi * s⁻¹))) +
      ENNReal.ofReal (75 * ((Fintype.card n : ℝ) * θ ^ 4 * KQt a0 a1 a2 b2 κ M) * Real.pi)) := by
        gcongr ?_ + (?_ + ?_)
        · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine le_of_eq (lintegral_congr fun E => ?_)
          rw [ENNReal.ofReal_mul (by positivity)]
        · exact lintT_sum hH hs hC2
        · exact lintT_one hC3
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC2 (by positivity)) (mul_nonneg hC3 Real.pi_pos.le)]
        gcongr ?_ * _ + ?_
        · exact ENNReal.ofReal_le_ofReal h3K
        · exact ENNReal.ofReal_le_ofReal hfinal

end

end Anderson3D.MomTime
