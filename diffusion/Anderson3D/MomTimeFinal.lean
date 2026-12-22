import Anderson3D.MomTimeTorus
import Anderson3D.MomTimeTail
import Anderson3D.MomTimeFourier
import Anderson3D.MsdFinalDef

/-!
# Step 28: Theorem C from Theorem B

`moment4_of_resolventFourth`: the fourth moments of the resolvent on the tori along the clocks (`Msd.ResolventFourth σ c d`,
Theorem B) give, for every real smooth filter with compact support in `(c, d)`, mean fourth moments of the position of
`e^{-iTH} F(H) e₀` of order `T²` (`Diffu.Moment4 σ c d`).

Route: on the torus of the clock `t_m ≤ 1/T < Q t_m`, `col_bound` (time average, Plancherel, Taylor division of the
filter, commutators with `cos`, `sin` of the coordinates); then the lattice column at the origin is compared with the torus
column by polynomial approximation of `e^{-iTλ} F(λ)` (`lat_tor`, inside a box of radius `R ≈ T¹²`) and the lattice tail
outside the box is bounded by `lat_far`, `tail_le`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomTime

open Finset Matrix MeasureTheory Filter Topology AndersonTools.Traces Anderson3D.Msd Anderson3D.Damp
open Anderson3D.TraceBridge Anderson3D.Operator
open scoped BigOperators ComplexOrder ENNReal

noncomputable section

/-- The column of the torus at the origin. -/
def colΦ (L : ℕ) [NeZero L] (σ : ℝ) (F : ℝ → ℂ) (T : ℝ) (η : Torus3D L → Bool) : ℝ :=
  ∑ a, (ResetGeom.torusL1Dist L a (projTorus L 0) : ℝ) ^ 4 *
    ‖fn (Dens.torusHam_herm L σ η) (fT T F) a (projTorus L 0)‖ ^ 2

lemma colΦ_nonneg (L : ℕ) [NeZero L] (σ : ℝ) (F : ℝ → ℂ) (T : ℝ) (η : Torus3D L → Bool) : 0 ≤ colΦ L σ F T η :=
  sum_nonneg fun _ _ => by positivity

/-- Error inside the box. -/
def nearE (g : ℝ → ℂ) (M T : ℝ) (R : ℕ) : ℝ := 8 * Ek g M T R ^ 2 * (R : ℝ) ^ 4 * (2 * R + 1) ^ 3

/-- Error outside the box. -/
def tailE (g : ℝ → ℂ) (M T : ℝ) (R : ℕ) : ℝ :=
  Ctail * ((∫ τ, ‖g τ‖) ^ 2 + (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * (2 * Real.exp 2 * M * T) ^ 12 / R)

lemma nearE_nonneg (g : ℝ → ℂ) (M T : ℝ) (R : ℕ) : 0 ≤ nearE g M T R := by unfold nearE; positivity

lemma tailE_nonneg (g : ℝ → ℂ) (M T : ℝ) (R : ℕ) : 0 ≤ tailE g M T R :=
  mul_nonneg Ctail_nonneg (by positivity)

lemma linf_zero : linfDist3D (0 : Site3D) 0 = 0 := by simp [linfDist3D]

/-- **One configuration**: the lattice column at the origin against the torus column. -/
theorem near_far (σ : ℝ) {F gF : ℝ → ℂ} (hF : SRep F gF) (hFc : Continuous F) {T : ℝ} (hT : 1 ≤ T)
    (L : ℕ) [NeZero L] (R : ℕ) (hR1 : 1 ≤ R) (hRL : 2 * R < L) (ω : Config3D) :
    ∑' x, ENNReal.ofReal (‖cfcC (fT T F) (ham3D σ ω) (siteBasis 0) x‖ ^ 2 * Diffu.siteSq x ^ 2) ≤
      ENNReal.ofReal (2 * colΦ L σ F T (restrictTorus L ω) + nearE gF (6 + |σ|) T R + tailE gF (6 + |σ|) T R) := by
  set ψ := cfcC (fT T F) (ham3D σ ω) (siteBasis 0) with hψ
  set E := Ek gF (6 + |σ|) T R with hE
  set f : Site3D → ℝ≥0∞ := fun x => ENNReal.ofReal (‖ψ x‖ ^ 2 * (l1Dist3D x 0 : ℝ) ^ 4) with hf
  have hM : (0 : ℝ) < 6 + |σ| := by positivity
  have hT0 : (0 : ℝ) < T := by linarith
  have s1 : ∑' x, ENNReal.ofReal (‖ψ x‖ ^ 2 * Diffu.siteSq x ^ 2) ≤ ∑' x, f x :=
    ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (siteSq_sq_le x) (sq_nonneg _))
  have s2 := tsum_split f R
  -- outside the box
  have far : ∑' x, (if R < l1Dist3D x 0 then f x else 0) ≤ ENNReal.ofReal (tailE gF (6 + |σ|) T R) := by
    refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) (tail_le gF hM hT0 R hR1)
    split_ifs with h
    · refine ENNReal.ofReal_le_ofReal ?_
      have hk : 1 ≤ l1Dist3D x 0 := by omega
      have h1 := lat_far hF hFc σ ω hT x 0 hk
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity)
    · exact le_rfl
  -- inside the box
  have hE0 : 0 ≤ E := by
    rw [hE, Ek]
    have h0 : 0 ≤ ∫ τ, ‖gF τ‖ := integral_nonneg fun _ => norm_nonneg _
    have h6 : 0 ≤ ∫ τ, (1 + |τ|) ^ 6 * ‖gF τ‖ := integral_nonneg fun _ => by positivity
    positivity
  set tor : Torus3D L → ℝ := fun a => (ResetGeom.torusL1Dist L a (projTorus L 0) : ℝ) ^ 4 *
    ‖fn (torusHam3D_isHermitian L σ ω) (fT T F) a (projTorus L 0)‖ ^ 2 with htor
  have hpt : ∀ x ∈ box R, ‖ψ x‖ ^ 2 * (l1Dist3D x 0 : ℝ) ^ 4 ≤ 2 * tor (projTorus L x) + 8 * E ^ 2 * (R : ℝ) ^ 4 := by
    intro x hx
    have hxR : l1Dist3D x 0 ≤ R := mem_box.1 hx
    have hlin := linf_le_l1 x
    have hxL : 2 * linfDist3D x 0 < L := by omega
    have hyL : 2 * (linfDist3D 0 0 + R) < L := by rw [linf_zero]; omega
    have h1 := lat_tor hF hFc σ ω hT L R hR1 x 0 hyL hxL
    set u := ‖fn (torusHam3D_isHermitian L σ ω) (fT T F) (projTorus L x) (projTorus L 0)‖ with hu
    have h2 : ‖ψ x‖ ≤ u + 2 * E := by
      have := norm_le_norm_add_norm_sub' (ψ x) (fn (torusHam3D_isHermitian L σ ω) (fT T F) (projTorus L x) (projTorus L 0))
      linarith
    have hu0 : 0 ≤ u := norm_nonneg _
    have h3 : ‖ψ x‖ ^ 2 ≤ 2 * u ^ 2 + 8 * E ^ 2 := by
      have h4 : ‖ψ x‖ ^ 2 ≤ (u + 2 * E) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (u - 2 * E)]
    have hd : (ResetGeom.torusL1Dist L (projTorus L x) (projTorus L 0) : ℝ) = (l1Dist3D x 0 : ℝ) := by
      rw [proj_dist L x hxL]
    have hl4 : (l1Dist3D x 0 : ℝ) ^ 4 ≤ (R : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hxR) 4
    have hl0 : 0 ≤ (l1Dist3D x 0 : ℝ) ^ 4 := by positivity
    calc ‖ψ x‖ ^ 2 * (l1Dist3D x 0 : ℝ) ^ 4 ≤ (2 * u ^ 2 + 8 * E ^ 2) * (l1Dist3D x 0 : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right h3 hl0
      _ = 2 * ((l1Dist3D x 0 : ℝ) ^ 4 * u ^ 2) + 8 * E ^ 2 * (l1Dist3D x 0 : ℝ) ^ 4 := by ring
      _ ≤ 2 * tor (projTorus L x) + 8 * E ^ 2 * (R : ℝ) ^ 4 := by
          simp only [htor]
          rw [hd]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl4 (by positivity))
  have near : ∑ x ∈ box R, f x ≤ ENNReal.ofReal (2 * colΦ L σ F T (restrictTorus L ω) + nearE gF (6 + |σ|) T R) := by
    rw [hf, ← ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ((sum_le_sum hpt).trans ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have hbox := box_sum_le L R hRL tor fun a => by rw [htor]; positivity
    have hcol : ∑ a, tor a = colΦ L σ F T (restrictTorus L ω) := rfl
    rw [hcol] at hbox
    have hcard := card_box_le R
    have hE2 : 0 ≤ 8 * E ^ 2 * (R : ℝ) ^ 4 := by positivity
    have : ((box R).card : ℝ) * (8 * E ^ 2 * (R : ℝ) ^ 4) ≤ nearE gF (6 + |σ|) T R := by
      rw [nearE, ← hE]
      calc ((box R).card : ℝ) * (8 * E ^ 2 * (R : ℝ) ^ 4) ≤ (2 * R + 1) ^ 3 * (8 * E ^ 2 * (R : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hcard hE2
        _ = 8 * E ^ 2 * (R : ℝ) ^ 4 * (2 * R + 1) ^ 3 := by ring
    linarith
  calc ∑' x, ENNReal.ofReal (‖ψ x‖ ^ 2 * Diffu.siteSq x ^ 2) ≤ ∑' x, f x := s1
    _ ≤ ∑ x ∈ box R, f x + ∑' x, (if R < l1Dist3D x 0 then f x else 0) := s2
    _ ≤ ENNReal.ofReal (2 * colΦ L σ F T (restrictTorus L ω) + nearE gF (6 + |σ|) T R)
          + ENNReal.ofReal (tailE gF (6 + |σ|) T R) := add_le_add near far
    _ = _ := by
        rw [← ENNReal.ofReal_add (by have := colΦ_nonneg L σ F T (restrictTorus L ω)
                                     have := nearE_nonneg gF (6 + |σ|) T R
                                     positivity) (tailE_nonneg _ _ _ _)]

/-- **The lattice column at the origin**, for one torus of the clocks. -/
theorem lat_bound {σ c d : ℝ} {F G gF gG : ℝ → ℂ} (hF : SRep F gF) (hG : SRep G gG) (hFc : Continuous F)
    (hFs : ∀ x, x ∉ Set.Ioo c d → F x = 0) (hGs : ∀ x, x ∉ Set.Ioo c d → G x = 0) (hGF : ∀ x, G x * F x = F x)
    (L : ℕ) [NeZero L] (hL7 : 7 ≤ L) {T t C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hT : 1 ≤ T) (htT : t * T ≤ 1)
    (hB : torusFourth L σ t c d ≤ C) (R : ℕ) (hR1 : 1 ≤ R) (hRL : 2 * R < L) :
    ∫⁻ ω, ∑' x, ENNReal.ofReal (‖cfcC (fT T F) (ham3D σ ω) (siteBasis 0) x‖ ^ 2 * Diffu.siteSq x ^ 2)
        ∂bernoulliMeasure3D ≤
      ENNReal.ofReal (2 * (Ktor gF gG σ c d / (T * t ^ 3) * (C + 1)) + nearE gF (6 + |σ|) T R
        + tailE gF (6 + |σ|) T R) := by
  set k := nearE gF (6 + |σ|) T R + tailE gF (6 + |σ|) T R with hk
  have hk0 : 0 ≤ k := add_nonneg (nearE_nonneg _ _ _ _) (tailE_nonneg _ _ _ _)
  have h1 : ∀ ω, ∑' x, ENNReal.ofReal (‖cfcC (fT T F) (ham3D σ ω) (siteBasis 0) x‖ ^ 2 * Diffu.siteSq x ^ 2) ≤
      ENNReal.ofReal ((fun η => 2 * colΦ L σ F T η + k) (restrictTorus L ω)) := fun ω => by
    refine (near_far σ hF hFc hT L R hR1 hRL ω).trans (le_of_eq ?_)
    congr 1; rw [hk]; ring
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_ofReal_comp_restrictTorus L (fun η => 2 * colΦ L σ F T η + k)
    (fun η => add_nonneg (mul_nonneg (by norm_num) (colΦ_nonneg _ _ _ _ _)) hk0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcol := col_bound hL7 hF hG hFs hGs hGF ht ht1 hT htT hB (projTorus L 0)
  have hs1 : ∑ η, (torusProductSpace L).prob η = 1 := (torusProductSpace L).sum_prob_eq_one
  have e : ∑ η, (torusProductSpace L).prob η * (2 * colΦ L σ F T η + k) =
      2 * ∑ η, (torusProductSpace L).prob η * colΦ L σ F T η + k := by
    have : ∀ η, (torusProductSpace L).prob η * (2 * colΦ L σ F T η + k) =
        2 * ((torusProductSpace L).prob η * colΦ L σ F T η) + k * (torusProductSpace L).prob η := fun η => by ring
    simp only [this, sum_add_distrib, ← mul_sum, hs1, mul_one]
  rw [e]
  have hc : ∑ η, (torusProductSpace L).prob η * colΦ L σ F T η ≤ Ktor gF gG σ c d / (T * t ^ 3) * (C + 1) := hcol
  rw [hk] at *
  linarith

/-- The error inside the box is bounded once `R ≥ A¹²`. -/
lemma nearE_le (g : ℝ → ℂ) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (R : ℕ) (hR1 : 1 ≤ R)
    (hAR : (2 * Real.exp 2 * M * T) ^ 12 ≤ R) :
    nearE g M T R ≤ 432 * (5040 * (∫ τ, ‖g τ‖) ^ 2 + (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2) := by
  set m0 := ∫ τ, ‖g τ‖ with hm0
  set m6 := ∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖ with hm6
  set A := 2 * Real.exp 2 * M * T with hA
  set r : ℝ := (R : ℝ) with hr
  have hr1 : (1 : ℝ) ≤ r := by rw [hr]; exact_mod_cast hR1
  have hr0 : 0 < r := by linarith
  have hA0 : 0 ≤ A := by positivity
  set a := m0 * Real.exp (-(r : ℝ) / 2) with ha
  set b := m6 * (A / r) ^ 6 with hb
  have hEk : Ek g M T R = a + b := by rw [Ek]
  have ha2 : a ^ 2 = m0 ^ 2 * Real.exp (-r) := by
    rw [ha, mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  have hb2 : b ^ 2 = m6 ^ 2 * A ^ 12 / r ^ 12 := by rw [hb]; ring
  have hab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h27 : (2 * r + 1) ^ 3 ≤ 27 * r ^ 3 := by
    have : 2 * r + 1 ≤ 3 * r := by linarith
    calc (2 * r + 1) ^ 3 ≤ (3 * r) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
      _ = 27 * r ^ 3 := by ring
  have hexp : r ^ 7 * Real.exp (-r) ≤ 5040 := by
    have h := Real.pow_div_factorial_le_exp r hr0.le 7
    rw [show (Nat.factorial 7 : ℝ) = 5040 by norm_num [Nat.factorial]] at h
    rw [Real.exp_neg]
    have hpos := Real.exp_pos r
    rw [div_le_iff₀ (by norm_num)] at h
    rw [mul_inv_le_iff₀ hpos]
    linarith
  have hpow : A ^ 12 / r ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc A ^ 12 ≤ r := hAR
      _ ≤ r ^ 5 := by
        calc r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ 5 := pow_le_pow_right₀ hr1 (by norm_num)
  unfold nearE
  rw [hEk, ← hr]
  have hm00 : 0 ≤ m0 ^ 2 := sq_nonneg _
  have hm60 : 0 ≤ m6 ^ 2 := sq_nonneg _
  have hab0 : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  calc 8 * (a + b) ^ 2 * r ^ 4 * (2 * r + 1) ^ 3 ≤ 8 * (2 * a ^ 2 + 2 * b ^ 2) * r ^ 4 * (27 * r ^ 3) := by
        gcongr
    _ = 432 * (m0 ^ 2 * (r ^ 7 * Real.exp (-r)) + m6 ^ 2 * (A ^ 12 / r ^ 5)) := by
        rw [ha2, hb2]; field_simp; ring
    _ ≤ 432 * (m0 ^ 2 * 5040 + m6 ^ 2 * 1) := by gcongr
    _ = 432 * (5040 * m0 ^ 2 + m6 ^ 2) := by ring

lemma tailE_le (g : ℝ → ℂ) {M T : ℝ} (R : ℕ) (hR1 : 1 ≤ R) (hAR : (2 * Real.exp 2 * M * T) ^ 12 ≤ R) :
    tailE g M T R ≤ Ctail * ((∫ τ, ‖g τ‖) ^ 2 + (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2) := by
  unfold tailE
  have hr0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have h : (2 * Real.exp 2 * M * T) ^ 12 / R ≤ 1 := by rw [div_le_one hr0]; exact hAR
  have h6 : 0 ≤ (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 := sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ Ctail_nonneg
  have : (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * (2 * Real.exp 2 * M * T) ^ 12 / R ≤
      (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 := by
    rw [mul_div_assoc]
    calc (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * ((2 * Real.exp 2 * M * T) ^ 12 / R)
        ≤ (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * 1 := mul_le_mul_of_nonneg_left h h6
      _ = _ := mul_one _
  linarith

/-- `e^{-iTH} F(H) v` as one function of `H`. -/
lemma evol_filt (σ : ℝ) (F : ℝ → ℝ) (hF : Continuous F) (T : ℝ) (ω : Config3D) (v : Hilb3D) :
    Diffu.evol σ ω T (Diffu.filt σ F v ω) = cfcC (fT T fun x => (F x : ℂ)) (ham3D σ ω) v := by
  unfold Diffu.evol Diffu.filt
  have h1 : Continuous fun l : ℝ => Complex.exp (-(Complex.I * (T : ℂ) * (l : ℂ))) := by fun_prop
  have h2 : Continuous fun l : ℝ => (F l : ℂ) := Complex.continuous_ofReal.comp hF
  calc cfcC (fun l : ℝ => Complex.exp (-(Complex.I * (T : ℂ) * (l : ℂ)))) (ham3D σ ω)
        (cfcC (fun t => (F t : ℂ)) (ham3D σ ω) v)
      = (cfcC (fun l : ℝ => Complex.exp (-(Complex.I * (T : ℂ) * (l : ℂ)))) (ham3D σ ω) *
          cfcC (fun t => (F t : ℂ)) (ham3D σ ω)) v := rfl
    _ = cfcC (fun l => Complex.exp (-(Complex.I * (T : ℂ) * (l : ℂ))) * (F l : ℂ)) (ham3D σ ω) v := by
        rw [← cfcC_mul h1.continuousOn h2.continuousOn]
    _ = cfcC (fT T fun x => (F x : ℂ)) (ham3D σ ω) v := rfl

set_option maxHeartbeats 1000000 in
/-- **Step 28 (Theorem C from Theorem B).** -/
theorem moment4_of_resolventFourth {σ c d : ℝ} (hB : ResolventFourth σ c d) : Diffu.Moment4 σ c d := by
  intro F hFd hFc htsF
  obtain ⟨gF, hgF⟩ := sRep_of_contDiff hFd hFc
  obtain ⟨G, hGd, hGc, htsG, hG1, -⟩ := exists_cutoff hFc.isCompact htsF
  obtain ⟨gG, hgG⟩ := sRep_of_contDiff hGd hGc
  obtain ⟨L, hL0, t, C, Q, ht0, ht1, htl, hQ, hLt, hC⟩ := hB
  set F' : ℝ → ℂ := fun x => (F x : ℂ) with hF'
  set G' : ℝ → ℂ := fun x => (G x : ℂ) with hG'
  have hFs : ∀ x, x ∉ Set.Ioo c d → F' x = 0 := fun x hx => by
    simp only [hF', image_eq_zero_of_notMem_tsupport (fun h => hx (htsF h)), Complex.ofReal_zero]
  have hGs : ∀ x, x ∉ Set.Ioo c d → G' x = 0 := fun x hx => by
    simp only [hG', image_eq_zero_of_notMem_tsupport (fun h => hx (htsG h)), Complex.ofReal_zero]
  have hGF : ∀ x, G' x * F' x = F' x := fun x => by
    by_cases hx : x ∈ tsupport F
    · simp only [hG', hG1 x hx, Complex.ofReal_one, one_mul]
    · simp only [hF', image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero]
  have hFcont : Continuous F' := Complex.continuous_ofReal.comp hFd.continuous
  set C₀ := max C 0 with hC₀
  have hQ0 : 0 < Q := by
    have h := hQ 0
    by_contra hq
    have hq' : Q ≤ 0 := not_lt.mp hq
    have := mul_nonpos_of_nonpos_of_nonneg hq' (ht0 1).le
    linarith [ht0 0]
  set M := 6 + |σ| with hM
  set A0 := 2 * Real.exp 2 * M with hA0
  have hA0p : 0 < A0 := by rw [hA0, hM]; positivity
  set m0 := ∫ τ, ‖gF τ‖
  set m6 := ∫ τ, (1 + |τ|) ^ 6 * ‖gF τ‖
  refine ⟨2 * (Ktor gF gG σ c d * (C₀ + 1) * Q ^ 3) + 432 * (5040 * m0 ^ 2 + m6 ^ 2) + Ctail * (m0 ^ 2 + m6 ^ 2), ?_⟩
  filter_upwards [eventually_ge_atTop (max (max 4 (4 * A0 ^ 12 + 4)) (1 / t 0 + 1))] with T hT
  have hT4 : 4 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTA : 4 * A0 ^ 12 + 4 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTt : 1 / t 0 + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  -- the clock
  have hex : ∃ m, t m * T ≤ 1 := by
    have h := (htl.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / T by positivity))).exists
    obtain ⟨m, hm⟩ := h
    exact ⟨m, by rw [lt_div_iff₀ hT0] at hm; linarith⟩
  classical
  set m := Nat.find hex with hmdef
  have hm : t m * T ≤ 1 := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    have h := hm
    rw [h0] at h
    have : 1 / t 0 < T := by linarith
    rw [div_lt_iff₀ (ht0 0)] at this
    linarith
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hprev : ¬ t m' * T ≤ 1 := Nat.find_min hex (by omega)
  have hQm : 1 < Q * t m * T := by
    have h : t m' ≤ Q * t m := by rw [hm']; exact hQ m'
    have hp : 1 < t m' * T := not_le.mp hprev
    have := mul_le_mul_of_nonneg_right h hT0.le
    linarith
  have htm := ht0 m
  -- the torus
  have := hL0 m
  have hLT : T ^ 20 ≤ (L m : ℝ) := by
    refine le_trans ?_ (hLt m)
    rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg htm.le, Real.rpow_natCast, ← inv_pow]
    refine pow_le_pow_left₀ hT0.le ?_ 20
    rw [le_inv_comm₀ hT0 htm]
    rw [inv_eq_one_div, le_div_iff₀ hT0]
    linarith
  set R := ⌈(A0 * T) ^ 12⌉₊ with hR
  have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (by
    rw [hR]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hAR : (2 * Real.exp 2 * M * T) ^ 12 ≤ (R : ℝ) := by
    rw [hR, ← hA0]; exact Nat.le_ceil _
  have hRle : (R : ℝ) < (A0 * T) ^ 12 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hT12 : 1 ≤ T ^ 12 := one_le_pow₀ hT1
  have hT20 : T ^ 20 = T ^ 8 * T ^ 12 := by ring
  have hT8 : T ≤ T ^ 8 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 8 := pow_le_pow_right₀ hT1 (by norm_num)
  have hbig : 2 * ((A0 * T) ^ 12 + 1) < T ^ 20 := by
    rw [hT20, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (hTA.trans hT8) (by positivity : (0 : ℝ) ≤ T ^ 12)]
  have hRL : 2 * R < L m := by
    have : (2 * R : ℝ) < (L m : ℝ) := by linarith
    exact_mod_cast this
  have hL7 : 7 ≤ L m := by
    have h4 : (7 : ℝ) < T ^ 20 := by
      have : (4 : ℝ) ^ 20 ≤ T ^ 20 := pow_le_pow_left₀ (by norm_num) hT4 20
      linarith [show (7 : ℝ) < 4 ^ 20 by norm_num]
    have : (7 : ℝ) < (L m : ℝ) := lt_of_lt_of_le h4 hLT
    exact_mod_cast this.le
  have hB' : torusFourth (L m) σ (t m) c d ≤ C₀ := (hC m).trans (le_max_left _ _)
  have hmain := lat_bound hgF hgG hFcont hFs hGs hGF (L m) hL7 htm (ht1 m) hT1 hm hB' R hR1 hRL
  simp only [evol_filt σ F hFd.continuous T]
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the constants
  have hK : 0 ≤ Ktor gF gG σ c d := by unfold Ktor; have := Kc_nonneg gF gG 6 (Mb σ c d); positivity
  have hC0 : 0 ≤ C₀ + 1 := by have := le_max_right C 0; linarith
  have hclock : 1 / (T * t m ^ 3) ≤ Q ^ 3 * T ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : Q ^ 3 * T ^ 2 * (T * t m ^ 3) = (Q * t m * T) ^ 3 := by ring
    rw [this]
    exact one_le_pow₀ hQm.le
  have h1 : Ktor gF gG σ c d / (T * t m ^ 3) * (C₀ + 1) ≤ Ktor gF gG σ c d * (C₀ + 1) * Q ^ 3 * T ^ 2 := by
    rw [div_eq_mul_one_div]
    have := mul_le_mul_of_nonneg_left hclock hK
    nlinarith
  have h2 := nearE_le gF (by positivity : (0 : ℝ) ≤ M) hT0.le R hR1 hAR
  have h3 := tailE_le gF R hR1 hAR
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
  have hN : 0 ≤ 432 * (5040 * m0 ^ 2 + m6 ^ 2) :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  have hTl : 0 ≤ Ctail * (m0 ^ 2 + m6 ^ 2) := mul_nonneg Ctail_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hNT : 432 * (5040 * m0 ^ 2 + m6 ^ 2) ≤ 432 * (5040 * m0 ^ 2 + m6 ^ 2) * T ^ 2 := le_mul_of_one_le_right hN hT2
  have hTlT : Ctail * (m0 ^ 2 + m6 ^ 2) ≤ Ctail * (m0 ^ 2 + m6 ^ 2) * T ^ 2 := le_mul_of_one_le_right hTl hT2
  calc 2 * (Ktor gF gG σ c d / (T * t m ^ 3) * (C₀ + 1)) + nearE gF (6 + |σ|) T R + tailE gF (6 + |σ|) T R
      ≤ 2 * (Ktor gF gG σ c d * (C₀ + 1) * Q ^ 3 * T ^ 2) + 432 * (5040 * m0 ^ 2 + m6 ^ 2) * T ^ 2
          + Ctail * (m0 ^ 2 + m6 ^ 2) * T ^ 2 := by linarith
    _ = (2 * (Ktor gF gG σ c d * (C₀ + 1) * Q ^ 3) + 432 * (5040 * m0 ^ 2 + m6 ^ 2) + Ctail * (m0 ^ 2 + m6 ^ 2))
          * T ^ 2 := by ring

end

end Anderson3D.MomTime
