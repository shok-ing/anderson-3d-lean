import Anderson3D.GapTransOps

/-!
# Transfer stored → exact, 4: the coordinates of one site

`SiteIni`: entering coordinates of an active site, exact (`re, qe`) and stored (`rh, qh`), with
`|re - rh| ≤ δ`.  `Crd`: closeness with fixed powers of `X`, valid at entry, after an auxiliary step and
after a flip (the same discrete choices give the same edits up to the error).
-/

namespace Anderson3D.GapTrans

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

/-- Normalisation factor of a site. -/
def sA (k : Prop) [Decidable k] (a ℓ τ : ℝ) (r : ℂ) : ℂ := if k then Replay.A_coupled a τ r else (ℓ : ℂ)

lemma small_of {X δ : ℝ} (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1) {n m : ℕ} (h : n + m ≤ 4900) :
    X ^ n * δ ≤ (X ^ m)⁻¹ := by
  have hXm : 0 < X ^ m := pow_pos (by linarith) m
  rw [← one_div, le_div_iff₀ hXm]
  calc X ^ n * δ * X ^ m = X ^ (n + m) * δ := by rw [pow_add]; ring
    _ ≤ X ^ 4900 * δ := mul_le_mul_of_nonneg_right (pow_le_pow_X hX h) hδ
    _ ≤ 1 := hs

/-- Entering coordinates of one active site. -/
structure SiteIni (X δ : ℝ) (k : Prop) [Decidable k] (a ℓ τ : ℝ) (re rh qe qh : ℂ) : Prop where
  rB : ‖re‖ ≤ X
  im : X⁻¹ ≤ re.im
  aB : |a| ≤ X
  lB : ¬ k → X⁻¹ ≤ ℓ
  lB' : ¬ k → ℓ ≤ X
  τ0 : 0 ≤ τ
  τ1 : τ ≤ 1
  near : ‖re - rh‖ ≤ δ
  reA : k → 1 / 2 ≤ (sA k a ℓ τ re).re
  qE : qe = cSqrt (sA k a ℓ τ re)
  qH : qh = cSqrt (sA k a ℓ τ rh)

/-- Close coordinates of one active site. -/
structure Crd (X δ : ℝ) (k : Prop) [Decidable k] (a ℓ τ : ℝ) (re rh qe qh : ℂ) : Prop where
  rN : Nr X δ 14 re rh
  qN : Nr X δ 22 qe qh
  aB : |a| ≤ X ^ 3
  lB : ¬ k → X⁻¹ ≤ ℓ
  lB' : ¬ k → ℓ ≤ X
  τ0 : 0 ≤ τ
  τ1 : τ ≤ 1
  imE : (X ^ 5)⁻¹ ≤ re.im
  imH : (X ^ 5)⁻¹ ≤ rh.im
  sqE : qe * qe = sA k a ℓ τ re
  sqH : qh * qh = sA k a ℓ τ rh
  qlE : (X ^ 2)⁻¹ ≤ ‖qe‖
  qlH : (X ^ 2)⁻¹ ≤ ‖qh‖

lemma cSqrt_re_nonneg (z : ℂ) : 0 ≤ (cSqrt z).re := by
  unfold cSqrt
  rw [Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · rw [Complex.im_ofReal_mul, Complex.log_im]; linarith [Complex.neg_pi_lt_arg z]
  · rw [Complex.im_ofReal_mul, Complex.log_im]; linarith [Complex.arg_le_pi z]

lemma cSqrt_re_sq {z : ℂ} (hz : 0 < z.re) : z.re ≤ (cSqrt z).re ^ 2 := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h := congrArg Complex.re (cSqrt_mul_self hz0)
  rw [Complex.mul_re] at h
  nlinarith [mul_self_nonneg (cSqrt z).im]

section
variable {X δ : ℝ} (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1)
include hX hδ

lemma nr_const {a : ℝ} {n : ℕ} (h : |a| ≤ X ^ n) : Nr X δ n (a : ℂ) (a : ℂ) :=
  Nr.refl hX hδ (by rw [Complex.norm_real]; exact h)

lemma sA_near {k : Prop} [Decidable k] {a ℓ τ : ℝ} {re rh : ℂ} {n p : ℕ} (hr : Nr X δ n re rh)
    (ha : |a| ≤ X ^ p) (hl : ¬ k → |ℓ| ≤ X) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Nr X δ (2 * n + p + 4) (sA k a ℓ τ re) (sA k a ℓ τ rh) := by
  unfold sA
  refine Nr.ite (fun _ => ?_) (fun hk => ?_)
  · unfold Replay.A_coupled
    have e1 : Nr X δ (p + 1) (2 * (a : ℂ)) (2 * (a : ℂ)) := by
      have := nr_const hX hδ (a := 2 * a) (n := p + 1) (by
        rw [abs_mul, abs_two]; exact (mul_le_mul_of_nonneg_left ha (by norm_num)).trans (two_mul_pow_le hX p))
      push_cast at this; exact this
    have e2 := e1.mul hX hδ hr
    have e3 := (nr_const hX hδ (a := τ) (n := 0) (by rw [abs_of_nonneg h0, pow_zero]; exact h1)).mul hX hδ (hr.sq hX hδ)
    have e4 : Nr X δ (p + 1 + n + 1) (1 : ℂ) 1 := Nr.refl hX hδ (by rw [norm_one]; exact one_le_pow_X hX _)
    exact (((e4.add hX hδ e2).mono hX hδ (m := 2 * n + p + 3) (by omega)).sub hX hδ
      (e3.mono hX hδ (by omega))).mono hX hδ (by omega)
  · exact (nr_const hX hδ (a := ℓ) (n := 1) (by rw [pow_one]; exact hl hk)).mono hX hδ (by omega)

end

/-- Entering facts used by the two updates. -/
structure SiteBase (X δ : ℝ) (k : Prop) [Decidable k] (a ℓ τ : ℝ) (re rh qe qh : ℂ) : Prop where
  rN : Nr X δ 2 re rh
  AN : Nr X δ 9 (sA k a ℓ τ re) (sA k a ℓ τ rh)
  qN : Nr X δ 10 qe qh
  imE : (X ^ 2)⁻¹ ≤ re.im
  imH : (X ^ 2)⁻¹ ≤ rh.im
  sqE : qe * qe = sA k a ℓ τ re
  sqH : qh * qh = sA k a ℓ τ rh
  qlE : X⁻¹ ≤ ‖qe‖
  qlH : X⁻¹ ≤ ‖qh‖
  qkE : k → 1 / 2 ≤ ‖qe‖
  qkH : k → 1 / 2 ≤ ‖qh‖

section
variable {X δ : ℝ} {k : Prop} [Decidable k] {a ℓ τ : ℝ} {re rh qe qh : ℂ}

theorem SiteIni.base (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1)
    (h : SiteIni X δ k a ℓ τ re rh qe qh) : SiteBase X δ k a ℓ τ re rh qe qh := by
  have hX0 : 0 < X := by linarith
  have hδ1 : δ ≤ (X ^ 2)⁻¹ := by simpa using small_of hX hδ hs (n := 0) (m := 2) (by norm_num)
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hinv2 : (X ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow_X hX 2)
  have hrh : ‖rh‖ ≤ X ^ 2 := by
    have : ‖rh‖ ≤ ‖re‖ + ‖re - rh‖ := by
      calc ‖rh‖ = ‖re - (re - rh)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    nlinarith [h.rB, h.near]
  have rN : Nr X δ 2 re rh := ⟨h.rB.trans hX2, hrh, h.near.trans (le_mul_of_one_le_left hδ (one_le_pow_X hX 2))⟩
  have hl : ¬ k → |ℓ| ≤ X := fun hk => abs_le.mpr ⟨by linarith [h.lB hk, inv_pos.mpr hX0], h.lB' hk⟩
  have AN : Nr X δ 9 (sA k a ℓ τ re) (sA k a ℓ τ rh) :=
    sA_near hX hδ rN (p := 1) (by rw [pow_one]; exact h.aB) hl h.τ0 h.τ1
  have imH : (X ^ 2)⁻¹ ≤ rh.im := by
    have h1 := (Complex.abs_im_le_norm (re - rh)).trans h.near
    rw [Complex.sub_im] at h1
    have h2 : 2 * (X ^ 2)⁻¹ ≤ X⁻¹ := by
      rw [pow_two, mul_inv]
      have := inv_pos.mpr hX0
      have h3 : 2 * X⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hX0]; linarith
      nlinarith
    linarith [(abs_le.mp h1).2, h.im]
  have imE : (X ^ 2)⁻¹ ≤ re.im := (inv_anti₀ hX0 hX2).trans h.im
  have nb : ∀ {q A : ℂ}, q * q = A → ‖A‖ ≤ X ^ 9 → ‖q‖ ≤ X ^ 10 := fun {q A} hq hA => by
    have h1 : ‖q‖ * ‖q‖ ≤ X ^ 9 := by rw [← norm_mul, hq]; exact hA
    have h2 := one_le_pow_X hX 9
    have h3 : ‖q‖ ≤ X ^ 9 := by nlinarith [norm_nonneg q]
    exact h3.trans (pow_le_pow_X hX (by norm_num))
  have hXi : X⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hX
  by_cases hk : k
  swap
  · have hℓ := h.lB hk
    have hℓ0 : 0 < ℓ := lt_of_lt_of_le (inv_pos.mpr hX0) hℓ
    have e1 : sA k a ℓ τ re = (ℓ : ℂ) := by unfold sA; rw [ite_eq_right hk]
    have e2 : sA k a ℓ τ rh = (ℓ : ℂ) := by unfold sA; rw [ite_eq_right hk]
    have hq : qh = qe := by rw [h.qE, h.qH, e1, e2]
    have sqE : qe * qe = (ℓ : ℂ) := by rw [h.qE, e1]; exact cSqrt_mul_self (Complex.ofReal_ne_zero.mpr hℓ0.ne')
    have hn : ‖qe‖ * ‖qe‖ = ℓ := by rw [← norm_mul, sqE, Complex.norm_real, Real.norm_of_nonneg hℓ0.le]
    have hql : X⁻¹ ≤ ‖qe‖ := by
      by_contra hc
      push Not at hc
      nlinarith [norm_nonneg qe, inv_pos.mpr hX0]
    refine ⟨rN, AN, ?_, imE, imH, by rw [e1]; exact sqE, by rw [hq, e2]; exact sqE, hql, by rw [hq]; exact hql,
      fun h => absurd h hk, fun h => absurd h hk⟩
    rw [hq]
    refine Nr.refl hX hδ (nb sqE ?_)
    have := AN.1; rwa [e1] at this
  have hA4 : 1 / 4 ≤ (sA k a ℓ τ rh).re := by
    have h1 := (Complex.abs_re_le_norm (sA k a ℓ τ re - sA k a ℓ τ rh)).trans AN.2.2
    rw [Complex.sub_re] at h1
    have h2 := small_of hX hδ hs (n := 9) (m := 2) (by norm_num)
    have h3 : (X ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
    linarith [(abs_le.mp h1).2, h.reA hk]
  have hre : 1 / 2 ≤ (cSqrt (sA k a ℓ τ re)).re := by
    have := cSqrt_re_sq (z := sA k a ℓ τ re) (by linarith [h.reA hk])
    nlinarith [cSqrt_re_nonneg (sA k a ℓ τ re), h.reA hk]
  have hrh' : 1 / 2 ≤ (cSqrt (sA k a ℓ τ rh)).re := by
    have := cSqrt_re_sq (z := sA k a ℓ τ rh) (by linarith)
    nlinarith [cSqrt_re_nonneg (sA k a ℓ τ rh)]
  have ne0 : ∀ {z : ℂ}, 0 < z.re → z ≠ 0 := fun hz h0 => by rw [h0] at hz; simp at hz
  have sqE : qe * qe = sA k a ℓ τ re := by rw [h.qE]; exact cSqrt_mul_self (ne0 (by linarith [h.reA hk]))
  have sqH : qh * qh = sA k a ℓ τ rh := by rw [h.qH]; exact cSqrt_mul_self (ne0 (by linarith))
  rw [← h.qE] at hre
  rw [← h.qH] at hrh'
  have qN : Nr X δ 10 qe qh := by
    refine ⟨nb sqE AN.1, nb sqH AN.2.1, ?_⟩
    have h1 : (qe - qh) * (qe + qh) = sA k a ℓ τ re - sA k a ℓ τ rh := by rw [← sqE, ← sqH]; ring
    have h2 : 1 ≤ ‖qe + qh‖ := by
      refine le_trans ?_ (Complex.re_le_norm _); rw [Complex.add_re]; linarith
    have h3 : ‖qe - qh‖ ≤ X ^ 9 * δ := by
      refine le_trans ?_ AN.2.2
      rw [← h1, norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) h2
    exact h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_X hX (by norm_num)) hδ)
  have q1 := hre.trans (Complex.re_le_norm _)
  have q2 := hrh'.trans (Complex.re_le_norm _)
  exact ⟨rN, AN, qN, imE, imH, sqE, sqH, hXi.trans q1, hXi.trans q2, fun _ => q1, fun _ => q2⟩

lemma half_ge_inv (hX : 2 ≤ X) : (X ^ 2)⁻¹ ≤ 1 / 4 := by
  rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)

theorem SiteIni.crd (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1)
    (h : SiteIni X δ k a ℓ τ re rh qe qh) : Crd X δ k a ℓ τ re rh qe qh := by
  have b := h.base hX hδ hs
  have h5 : (X ^ 5)⁻¹ ≤ (X ^ 2)⁻¹ := inv_anti₀ (pow_pos (by linarith) 2) (pow_le_pow_X hX (by norm_num))
  have hi : (X ^ 2)⁻¹ ≤ X⁻¹ := inv_anti₀ (by linarith) (by nlinarith)
  exact ⟨b.rN.mono hX hδ (by norm_num), b.qN.mono hX hδ (by norm_num),
    h.aB.trans (by simpa using pow_le_pow_X hX (show 1 ≤ 3 by norm_num)), h.lB, h.lB', h.τ0, h.τ1,
    h5.trans b.imE, h5.trans b.imH, b.sqE, b.sqH, hi.trans b.qlE, hi.trans b.qlH⟩

/-- After an auxiliary step: `a' = a + b`, new mass, `r` and `ℓ` kept. -/
theorem SiteIni.crd_aux (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1) (hk : ¬ k)
    (h : SiteIni X δ k a ℓ τ re rh qe qh) {b τ' : ℝ} (hb : |b| ≤ X) (h0 : 0 ≤ τ') (h1 : τ' ≤ 1) :
    Crd X δ k (a + b) ℓ τ' re rh qe qh := by
  have c := h.crd hX hδ hs
  refine ⟨c.rN, c.qN, ?_, h.lB, h.lB', h0, h1, c.imE, c.imH, ?_, ?_, c.qlE, c.qlH⟩
  · have := two_mul_pow_le hX 1
    rw [pow_one] at this
    have h2 : X ^ (1 + 1) ≤ X ^ 3 := pow_le_pow_X hX (by norm_num)
    exact (abs_add_le _ _).trans (by linarith [h.aB])
  · have := c.sqE; unfold sA at this ⊢; rw [ite_eq_right hk] at this ⊢; exact this
  · have := c.sqH; unfold sA at this ⊢; rw [ite_eq_right hk] at this ⊢; exact this

/-- Denominator of a flip. -/
lemma flip_den (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1)
    (h : SiteIni X δ k a ℓ τ re rh qe qh) {Δ : ℝ} (hΔ : |Δ| ≤ X ^ 2) (hΔr : |Δ| * ‖re‖ ≤ 1 / 2) :
    Nr X δ 6 (1 - (Δ : ℂ) * re) (1 - (Δ : ℂ) * rh) ∧ 1 / 4 ≤ ‖1 - (Δ : ℂ) * re‖ ∧
      1 / 4 ≤ ‖1 - (Δ : ℂ) * rh‖ ∧ ‖1 - (Δ : ℂ) * re‖ ≤ 2 ∧ ‖1 - (Δ : ℂ) * rh‖ ≤ 2 := by
  have b := h.base hX hδ hs
  have e1 := (nr_const hX hδ hΔ).mul hX hδ b.rN
  have e2 : Nr X δ (2 + 2 + 1) (1 : ℂ) 1 := Nr.refl hX hδ (by rw [norm_one]; exact one_le_pow_X hX _)
  have e3 : Nr X δ 6 (1 - (Δ : ℂ) * re) (1 - (Δ : ℂ) * rh) := e2.sub hX hδ e1
  have h4 := (small_of hX hδ hs (n := 6) (m := 2) (by norm_num)).trans (half_ge_inv hX)
  have h5 : ‖(Δ : ℂ) * re‖ ≤ 1 / 2 := by rw [norm_mul, Complex.norm_real]; exact hΔr
  have h6 := norm_sub_norm_le (1 : ℂ) ((Δ : ℂ) * re)
  have h7 := norm_sub_le (1 : ℂ) ((Δ : ℂ) * re)
  have h8 := abs_le.mp ((abs_norm_sub_norm_le (1 - (Δ : ℂ) * re) (1 - (Δ : ℂ) * rh)).trans e3.2.2)
  rw [norm_one] at h6 h7
  exact ⟨e3, by linarith, by linarith [h8.2], by linarith, by linarith [h8.1]⟩

/-- After a flip: `a' = a + Δ`, `r' = r / (1 - Δ r)`, `√A' = √A / (1 - Δ r)`. -/
theorem SiteIni.crd_flip (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1) (hk : k)
    (h : SiteIni X δ k a ℓ τ re rh qe qh) {Δ w q lam : ℝ} (hwq : w + q = 1) (hq0 : 0 ≤ q)
    (ha : a ^ 2 + τ = lam ^ 2) (ha' : (a + Δ) ^ 2 + q * τ = lam ^ 2)
    (hΔ : |Δ| ≤ X ^ 2) (hΔr : |Δ| * ‖re‖ ≤ 1 / 2) (haΔ : |a + Δ| ≤ X ^ 3) (hq1 : q ≤ 1) :
    Crd X δ k (a + Δ) ℓ (q * τ) (re / (1 - (Δ : ℂ) * re)) (rh / (1 - (Δ : ℂ) * rh))
      (qe / (1 - (Δ : ℂ) * re)) (qh / (1 - (Δ : ℂ) * rh)) := by
  have b := h.base hX hδ hs
  obtain ⟨dN, d1, d2, d3, d4⟩ := flip_den hX hδ hs h hΔ hΔr
  have h4 := half_ge_inv hX
  have iN := dN.inv hX hδ (k := 2) (h4.trans d1) (h4.trans d2)
  have hX0 : 0 < X := by linarith
  have him : ∀ r : ℂ, (X ^ 2)⁻¹ ≤ r.im → 1 / 4 ≤ ‖1 - (Δ : ℂ) * r‖ → ‖1 - (Δ : ℂ) * r‖ ≤ 2 →
      (X ^ 5)⁻¹ ≤ (r / (1 - (Δ : ℂ) * r)).im := by
    intro r hr h1 h2
    have e : (r / (1 - (Δ : ℂ) * r)).im = r.im / ‖1 - (Δ : ℂ) * r‖ ^ 2 := by
      rw [Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq]
      congr 1
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [e, le_div_iff₀ (by positivity)]
    have h3 : ‖1 - (Δ : ℂ) * r‖ ^ 2 ≤ X ^ 3 := by
      calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ ≤ (2 : ℝ) ^ 3 := by norm_num
        _ ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
    calc (X ^ 5)⁻¹ * ‖1 - (Δ : ℂ) * r‖ ^ 2 ≤ (X ^ 5)⁻¹ * X ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (X ^ 2)⁻¹ := by field_simp
      _ ≤ _ := hr
  have hsq : ∀ (r q0 : ℂ), 1 / 4 ≤ ‖1 - (Δ : ℂ) * r‖ → q0 * q0 = sA k a ℓ τ r →
      q0 / (1 - (Δ : ℂ) * r) * (q0 / (1 - (Δ : ℂ) * r)) = sA k (a + Δ) ℓ (q * τ) (r / (1 - (Δ : ℂ) * r)) := by
    intro r q0 h1 h2
    have hne : 1 - (Δ : ℂ) * r ≠ 0 := norm_pos_iff.mp (by linarith)
    have := (TrialUpdates.coupled_slot_scalar_identities a τ w q lam Δ r 0 hwq ha ha' hne).1
    unfold sA at h2 ⊢
    rw [ite_eq_left hk] at h2 ⊢
    rw [div_mul_div_comm, ← pow_two (1 - (Δ : ℂ) * r), h2]; exact this.symm
  have hql : ∀ (r q0 : ℂ), 1 / 4 ≤ ‖1 - (Δ : ℂ) * r‖ → ‖1 - (Δ : ℂ) * r‖ ≤ 2 → 1 / 2 ≤ ‖q0‖ →
      (X ^ 2)⁻¹ ≤ ‖q0 / (1 - (Δ : ℂ) * r)‖ := by
    intro r q0 h1 h2 h3
    refine h4.trans ?_
    rw [norm_div, le_div_iff₀ (by linarith)]; linarith
  refine ⟨?_, ?_, haΔ, h.lB, h.lB', mul_nonneg hq0 h.τ0, (mul_le_mul hq1 h.τ1 h.τ0 zero_le_one).trans (by norm_num), him _ b.imE d1 d3,
    him _ b.imH d2 d4, hsq _ _ d1 b.sqE, hsq _ _ d2 b.sqH, hql _ _ d1 d3 (b.qkE hk), hql _ _ d2 d4 (b.qkH hk)⟩
  · rw [div_eq_mul_inv, div_eq_mul_inv]; exact (b.rN.mul hX hδ iN).mono hX hδ (by norm_num)
  · have := b.qN.mul hX hδ iN
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact this.mono hX hδ (by norm_num)

/-- Physical increment of a flip. -/
theorem SiteIni.dy_flip (hX : 2 ≤ X) (hδ : 0 ≤ δ) (hs : X ^ 4900 * δ ≤ 1)
    (h : SiteIni X δ k a ℓ τ re rh qe qh) {Δ : ℝ} (hΔ : |Δ| ≤ X ^ 2) (hΔr : |Δ| * ‖re‖ ≤ 1 / 2) :
    Nr X δ 24 (sA k a ℓ τ re * (Δ : ℂ) / (1 - (Δ : ℂ) * re)) (sA k a ℓ τ rh * (Δ : ℂ) / (1 - (Δ : ℂ) * rh)) := by
  have b := h.base hX hδ hs
  obtain ⟨dN, d1, d2, _, _⟩ := flip_den hX hδ hs h hΔ hΔr
  have h4 := half_ge_inv hX
  have iN := dN.inv hX hδ (k := 2) (h4.trans d1) (h4.trans d2)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ((b.AN.mul hX hδ (nr_const hX hδ hΔ)).mul hX hδ iN).mono hX hδ (by norm_num)

/-- Physical diagonal of a site. -/
theorem Crd.diag (hX : 2 ≤ X) (hδ : 0 ≤ δ) (c : Crd X δ k a ℓ τ re rh qe qh) :
    Nr X δ 17 ((a : ℂ) - (τ : ℂ) * re) ((a : ℂ) - (τ : ℂ) * rh) := by
  have e1 := (nr_const hX hδ (a := τ) (n := 0) (by rw [abs_of_nonneg c.τ0, pow_zero]; exact c.τ1)).mul hX hδ c.rN
  have e2 := (nr_const hX hδ c.aB).mono hX hδ (m := 0 + 14 + 1) (by norm_num)
  exact (e2.sub hX hδ e1).mono hX hδ (by norm_num)

end

end

end Anderson3D.GapTrans
