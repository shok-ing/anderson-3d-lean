import Anderson3D.DiffuVol

/-!
# Diffusion, analytic part: the comparison of resolvent columns

`vol_cmp`: for `f = R_L(E + it) w` on the torus and `F = R(E + it) w` on the lattice, with the same signs,
`|∑_y θ_y |f_y|² - ⟪F, U_p F⟫| ≤ volErr w L N t κ`, uniformly in the signs and in `E`, when the phase `θ` on the torus
and the plane wave of frequency `p` differ by at most `κ` on the cube of radius `N`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.TraceBridge
open scoped InnerProductSpace ENNReal ComplexConjugate Matrix BigOperators
open private hermitian_sub_smul_im_quad from Anderson3D.OperatorSpectral

noncomputable section

variable {σ : ℝ}

lemma srcV_eq (w : Site3D →₀ ℂ) : srcV w = ∑ u ∈ w.support, w u • siteBasis u := rfl

lemma colZ (ω : Config3D) (z : ℂ) (w : Site3D →₀ ℂ) (x : Site3D) :
    resolvent3D σ ω z (srcV w) x = ∑ u ∈ w.support, w u * resolvent3D σ ω z (siteBasis u) x := by
  rw [← inner_siteBasis_eq x, srcV_eq, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, inner_smul_right, inner_siteBasis_eq]

lemma srcT_apply (L : ℕ) (w : Site3D →₀ ℂ) (x y : Torus3D L) :
    srcT L w x y = ∑ u ∈ w.support, if y = x + projTorus L u then w u else 0 := by
  rw [srcT, Finsupp.sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun u _ => by rw [Pi.single_apply]

lemma mulVec_srcT (L : ℕ) [NeZero L] (A : Matrix (Torus3D L) (Torus3D L) ℂ) (w : Site3D →₀ ℂ) (x y : Torus3D L) :
    (A *ᵥ srcT L w x) y = ∑ u ∈ w.support, w u * A y (x + projTorus L u) := by
  simp only [Matrix.mulVec, dotProduct, srcT_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Entry error. -/
def entErr (L : ℕ) (t : ℝ) : ℝ := 48 * t⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ))

lemma entErr_nonneg (L : ℕ) (t : ℝ) : 0 ≤ entErr L t := by unfold entErr; positivity

/-- Total error of the comparison. -/
def volErr (w : Site3D →₀ ℂ) (L N : ℕ) (t κ : ℝ) : ℝ :=
  2 * (w1 w ^ 2 * (2 * t⁻¹ * Real.exp (-(t / 24) * ((N - wr w : ℕ) : ℝ))) ^ 2) + t⁻¹ * (w1 w ^ 2 * entErr L t) +
    2 * (((2 * N + 1) ^ 3 : ℕ) * (w1 w * entErr L t * (2 * (w1 w * t⁻¹)))) + κ * (w1 w * t⁻¹) ^ 2

section
variable (L : ℕ) [NeZero L] (ω : Config3D) (E : ℝ) {t : ℝ} (w : Site3D →₀ ℂ)

lemma im_pos (ht0 : 0 < t) : 0 < ((E : ℂ) + t * Complex.I).im := by simpa using ht0

lemma ent_le (hL : 8 ≤ L) (ht0 : 0 < t) (ht1 : t ≤ 1) {x u : Site3D} (hx : linfDist3D x 0 ≤ L / 4)
    (hxu : linfDist3D u x < L / 8) :
    ‖torusRes3D L σ ω (E + t * Complex.I) (projTorus L x) (projTorus L u) -
      resolvent3D σ ω (E + t * Complex.I) (siteBasis u) x‖ ≤ entErr L t := by
  have h := Dens.norm_resolvent3D_sub_torusRes3D_offdiag_le L hL σ ω E ht0 ht1 hx hxu
  dsimp only at h
  rwa [inner_siteBasis_eq, norm_sub_rev, mul_comm Complex.I] at h

lemma dist_le {x u : Site3D} {N : ℕ} (hx : linfDist3D x 0 ≤ N) (hu : u ∈ w.support) : linfDist3D u x ≤ wr w + N := by
  have h1 := linfDist3D_triangle u 0 x
  have h2 := le_wr hu
  rw [linfDist3D_symm 0 x] at h1
  omega

lemma sum_w_le {a : Site3D → ℂ} {b : ℝ} (h : ∀ u ∈ w.support, ‖a u‖ ≤ b) : ‖∑ u ∈ w.support, w u * a u‖ ≤ w1 w * b := by
  refine (norm_sum_le _ _).trans ?_
  rw [w1, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun u hu => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h u hu) (norm_nonneg _)

lemma torus_entry_le (ht0 : 0 < t) (x y : Torus3D L) : ‖torusRes3D L σ ω (E + t * Complex.I) x y‖ ≤ t⁻¹ := by
  have h := torusRes3D_col_l2_le L σ ω (im_pos E ht0) y
  have e : ((E : ℂ) + t * Complex.I).im = t := by simp
  rw [e] at h
  have h2 := (Finset.single_le_sum (f := fun v => ‖torusRes3D L σ ω (E + t * Complex.I) v y‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ x)).trans h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2

lemma norm_srcV_le : ‖srcV w‖ ≤ w1 w := by
  rw [srcV_eq, w1, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [norm_smul, norm_siteBasis, mul_one]

lemma norm_col_le (ht0 : 0 < t) : ‖resolvent3D σ ω (E + t * Complex.I) (srcV w)‖ ≤ w1 w * t⁻¹ := by
  have h := norm_resolvent3D_le σ ω (im_pos E ht0)
  have e : ((E : ℂ) + t * Complex.I).im = t := by simp
  rw [e] at h
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul (norm_srcV_le w) h (norm_nonneg _) (w1_nonneg w)

/-- Total mass on the torus. -/
lemma massT (ht0 : 0 < t) :
    t * ∑ y, ‖(torusRes3D L σ ω (E + t * Complex.I) *ᵥ srcT L w 0) y‖ ^ 2 =
      (∑ u ∈ w.support, conj (w u) * (torusRes3D L σ ω (E + t * Complex.I) *ᵥ srcT L w 0) (projTorus L u)).im := by
  set z : ℂ := E + t * Complex.I
  set f := torusRes3D L σ ω z *ᵥ srcT L w 0 with hf
  have hmul : (torusHam3D L σ ω - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) *ᵥ f = srcT L w 0 := by
    rw [hf, Matrix.mulVec_mulVec, torusHam3D_sub_smul_mul_torusRes3D L σ ω (im_pos E ht0), Matrix.one_mulVec]
  have hq := hermitian_sub_smul_im_quad (torusHam3D_isHermitian L σ ω) z f
  have e : z.im = t := by simp [z]
  change (∑ y, star (f y) * ((torusHam3D L σ ω - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) *ᵥ f) y).im = _ at hq
  rw [hmul, e] at hq
  have e2 : ∑ u ∈ w.support, conj (w u) * f (projTorus L u) = conj (∑ y, star (f y) * srcT L w 0 y) := by
    simp only [srcT_apply, zero_add, Finset.mul_sum]
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, mul_comm]
    exact congrArg (· * conj (w u)) (star_star (f (projTorus L u))).symm
  rw [e2, Complex.conj_im, hq]; ring

/-- Total mass on the lattice. -/
lemma massZ (ht0 : 0 < t) :
    t * ‖resolvent3D σ ω (E + t * Complex.I) (srcV w)‖ ^ 2 =
      (∑ u ∈ w.support, conj (w u) * resolvent3D σ ω (E + t * Complex.I) (srcV w) u).im := by
  set z : ℂ := E + t * Complex.I
  set F := resolvent3D σ ω z (srcV w)
  have h1 : ham3D σ ω F - z • F = srcV w := by
    have h := congrArg (fun B : Op3D => B (srcV w)) (ham3D_sub_smul_mul_resolvent3D σ ω (im_pos E ht0))
    exact h
  have h2 : (⟪F, ham3D σ ω F⟫_ℂ).im = 0 := by
    have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_ham3D σ ω)) F F
    have h3 := inner_conj_symm F (ham3D σ ω F) (𝕜 := ℂ)
    exact Complex.conj_eq_iff_im.1 ((congrArg conj (show ⟪F, ham3D σ ω F⟫_ℂ = _ from hs.symm)).trans h3)
  have h3 : ∑ u ∈ w.support, conj (w u) * F u = ⟪srcV w, F⟫_ℂ := by
    rw [srcV_eq, sum_inner]
    exact Finset.sum_congr rfl fun u _ => by rw [inner_smul_left, inner_siteBasis_eq]
  have e : z.im = t := by simp [z]
  have h4 : (⟪F, srcV w⟫_ℂ).im = -(t * ‖F‖ ^ 2) := by
    rw [← h1, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, h2, ← e]
    have : (((‖F‖ : ℝ) : ℂ)) ^ 2 = ((‖F‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    change 0 - (z * ((‖F‖ : ℝ) : ℂ) ^ 2).im = _
    rw [this, Complex.im_mul_ofReal]; ring
  rw [h3, ← inner_conj_symm, Complex.conj_im, h4]; ring

lemma col_diff (hL : 8 ≤ L) (ht0 : 0 < t) (ht1 : t ≤ 1) {N : ℕ} (hN : wr w + N < L / 8) {x : Site3D}
    (hx : linfDist3D x 0 ≤ N) :
    ‖(torusRes3D L σ ω (E + t * Complex.I) *ᵥ srcT L w 0) (projTorus L x) -
      resolvent3D σ ω (E + t * Complex.I) (srcV w) x‖ ≤ w1 w * entErr L t := by
  rw [mulVec_srcT, colZ, ← Finset.sum_sub_distrib]
  simp only [zero_add, ← mul_sub]
  exact sum_w_le w fun u hu => ent_le L ω E hL ht0 ht1 (by omega) (lt_of_le_of_lt (dist_le w hx hu) hN)

lemma mass_diff_vol (hL : 8 ≤ L) (ht0 : 0 < t) (ht1 : t ≤ 1) {N : ℕ} (hN : wr w + N < L / 8) (hwN : wr w ≤ N) :
    |∑ y, ‖(torusRes3D L σ ω (E + t * Complex.I) *ᵥ srcT L w 0) y‖ ^ 2 -
      ‖resolvent3D σ ω (E + t * Complex.I) (srcV w)‖ ^ 2| ≤ t⁻¹ * (w1 w ^ 2 * entErr L t) := by
  have h1 := massT L ω E w ht0 (σ := σ)
  have h2 := massZ ω E w ht0 (σ := σ)
  have h3 : |t * (∑ y, ‖(torusRes3D L σ ω (E + t * Complex.I) *ᵥ srcT L w 0) y‖ ^ 2 -
      ‖resolvent3D σ ω (E + t * Complex.I) (srcV w)‖ ^ 2)| ≤ w1 w ^ 2 * entErr L t := by
    rw [mul_sub, h1, h2, ← Complex.sub_im, ← Finset.sum_sub_distrib]
    refine (Complex.abs_im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [sq, mul_assoc]
    nth_rw 1 [w1]
    rw [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← mul_sub, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (col_diff L ω E w hL ht0 ht1 hN ((le_wr hu).trans hwN)) (norm_nonneg _)
  rw [abs_mul, abs_of_pos ht0] at h3
  rwa [le_inv_mul_iff₀ ht0]

lemma tail_le (ht0 : 0 < t) (ht1 : t ≤ 1) (N : ℕ) :
    ‖resolvent3D σ ω (E + t * Complex.I) (srcV w)‖ ^ 2 -
      ∑ x ∈ cube3D 0 N, ‖resolvent3D σ ω (E + t * Complex.I) (srcV w) x‖ ^ 2 ≤
      w1 w ^ 2 * (2 * t⁻¹ * Real.exp (-(t / 24) * ((N - wr w : ℕ) : ℝ))) ^ 2 := by
  set z : ℂ := E + t * Complex.I
  set B := cube3D 0 N
  set b := 2 * t⁻¹ * Real.exp (-(t / 24) * ((N - wr w : ℕ) : ℝ)) with hb
  have hs := fun ψ : Hilb3D => summable_norm_sq ψ
  have e : ‖resolvent3D σ ω z (srcV w)‖ ^ 2 - ∑ x ∈ B, ‖resolvent3D σ ω z (srcV w) x‖ ^ 2 =
      ∑' x : {x // x ∉ B}, ‖resolvent3D σ ω z (srcV w) x‖ ^ 2 := by
    rw [norm_sq_eq_tsum, ← (hs _).sum_add_tsum_compl (s := B), add_sub_cancel_left]; rfl
  have h1 : ∀ u ∈ w.support, ∑' x : {x // x ∉ B}, ‖resolvent3D σ ω z (siteBasis u) x‖ ^ 2 ≤ b ^ 2 := fun u hu => by
    have h := col_tail (σ := σ) ω u (N - wr w) E ht0 ht1 B fun y hy => by
      have h1 : N < linfDist3D y 0 := by by_contra hc; exact hy (mem_cube3D.2 (not_lt.1 hc))
      have h2 := linfDist3D_triangle y u 0
      have h3 := le_wr hu
      omega
    exact (Real.sqrt_le_left (by rw [hb]; positivity)).1 h
  have h2 : ∀ x, ‖resolvent3D σ ω z (srcV w) x‖ ^ 2 ≤
      w1 w * ∑ u ∈ w.support, ‖w u‖ * ‖resolvent3D σ ω z (siteBasis u) x‖ ^ 2 := fun x => by
    rw [colZ]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq w.support (fun u => √‖w u‖) fun u => √‖w u‖ * ‖resolvent3D σ ω z (siteBasis u) x‖
    simp only [mul_pow, Real.sq_sqrt (norm_nonneg _), ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)] at h3
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2) h3
    exact Finset.sum_congr rfl fun u _ => norm_mul _ _
  have hss : ∀ u, Summable fun x : {x // x ∉ B} => ‖w u‖ * ‖resolvent3D σ ω z (siteBasis u) x‖ ^ 2 :=
    fun u => ((hs _).subtype _).mul_left _
  rw [e]
  calc _ ≤ ∑' x : {x // x ∉ B}, w1 w * ∑ u ∈ w.support, ‖w u‖ * ‖resolvent3D σ ω z (siteBasis u) x‖ ^ 2 :=
        Summable.tsum_le_tsum (fun x => h2 x) ((hs _).subtype _) ((summable_sum fun u _ => hss u).mul_left _)
    _ = w1 w * ∑ u ∈ w.support, ‖w u‖ * ∑' x : {x // x ∉ B}, ‖resolvent3D σ ω z (siteBasis u) x‖ ^ 2 := by
        rw [tsum_mul_left, Summable.tsum_finsetSum fun u _ => hss u]
        simp only [tsum_mul_left]
    _ ≤ w1 w * ∑ u ∈ w.support, ‖w u‖ * b ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (h1 u hu) (norm_nonneg _)) (w1_nonneg w)
    _ = _ := by rw [← Finset.sum_mul]; change w1 w * (w1 w * b ^ 2) = _; ring

lemma resPhase_eq (φ : Hilb3D) (p : Fin 3 → ℝ) (η : ℝ) :
    resPhase σ ω φ p E η = ∑' x, pw p x * ((‖resolvent3D σ ω (E + η * Complex.I) φ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [resPhase, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [phase_apply]
  change pw p x * _ * conj _ = _
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Torus against lattice** for squared moduli of columns, with a phase. -/
theorem vol_cmp (hL : 8 ≤ L) (ht0 : 0 < t) (ht1 : t ≤ 1) {N : ℕ} (hN : wr w + N < L / 8) (hwN : wr w ≤ N)
    (θ : Torus3D L → ℂ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (p : Fin 3 → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ x, linfDist3D x 0 ≤ N → ‖θ (projTorus L x) - pw p x‖ ≤ κ) :
    ‖∑ y, θ y * ((‖(torusRes3D L σ ω (E + t * Complex.I) *ᵥ srcT L w 0) y‖ ^ 2 : ℝ) : ℂ) -
      resPhase σ ω (srcV w) p E t‖ ≤ volErr w L N t κ := by
  have hw := w1_nonneg w
  have hF := norm_col_le (σ := σ) ω E w ht0
  have hinj : Set.InjOn (projTorus L) (cube3D 0 N : Finset Site3D) := fun x hx y hy hxy => by
    have h1 := mem_cube3D.1 (Finset.mem_coe.1 hx)
    have h2 := mem_cube3D.1 (Finset.mem_coe.1 hy)
    rw [← torusRep_projTorus (L := L) (x := x) (by omega), hxy, torusRep_projTorus (by omega)]
  have h1 := mass_cmp (projTorus L) (cube3D 0 N) hinj (torusRes3D L σ ω (E + t * Complex.I) *ᵥ srcT L w 0)
    (resolvent3D σ ω (E + t * Complex.I) (srcV w)) (M := w1 w * t⁻¹) (mul_nonneg hw (entErr_nonneg L t)) hκ
    (fun x hx => col_diff L ω E w hL ht0 ht1 hN (mem_cube3D.1 hx))
    (fun y => by rw [mulVec_srcT]; exact sum_w_le w fun u _ => torus_entry_le L ω E ht0 _ _)
    (fun x => (lp.norm_apply_le_norm (by norm_num) _ x).trans hF)
    (mass_diff_vol L ω E w hL ht0 ht1 hN hwN) (tail_le ω E w ht0 ht1 N) θ (pw p) hθ (fun x => (norm_pw p x).le)
    fun x hx => h x (mem_cube3D.1 hx)
  rw [resPhase_eq]
  refine h1.trans ?_
  rw [card_cube3D, volErr]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2) hκ
  linarith

end

end

end Anderson3D.Diffu
