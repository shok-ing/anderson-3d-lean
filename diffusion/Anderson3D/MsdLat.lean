import Anderson3D.MsdLatWidth
import Anderson3D.MsdLatCube
import Anderson3D.MomAvgDef
import Anderson3D.DiffuVolRun
import Anderson3D.PrefixRuleSym
import Anderson3D.MsdFinalKubo

/-!
# The fourth moment of the resolvent on the lattice at all small widths

`latticeFourth_of_resolventFourth`: `Msd.ResolventFourth σ u v`, the bound on the tori along the clocks, gives `LatticeFourth σ u v`, the
bound on `ℤ³` for all small widths.

For a width `s` take two consecutive clocks with `t (m+1) ≤ s < t m ≤ Q t (m+1)` and the torus of `t (m+1)`.
* `width_torus` goes from `t (m+1)` up to `s`. It costs `C 23^(2k) s / t (m+1) ≤ C 23^(2k) Q` with `(5/4)^k ≥ Q`. No power of `s` is lost.
* The mean over the signs and the translations of the torus give the column at `0`.
* `res4_le` goes to the lattice at the same width; the side is at least `t (m+1)^(-20) ≥ s^(-20)`.

`growth_and_conductivity_of_resolventFourth` inserts this into the theorem on linear growth and conductivity.
-/

namespace Anderson3D.MsdLat

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.TraceBridge Anderson3D.Diffu
open scoped BigOperators ENNReal

noncomputable section

variable {σ : ℝ}

/-- Fourth moment of the torus resolvent, summed over both sites. -/
def full4 (L : ℕ) [NeZero L] (σ s : ℝ) (η : Torus3D L → Bool) (E : ℝ) : ℝ :=
  ∑ a, ∑ b, s ^ 3 * ‖torusRes3DOf L σ η (E + Complex.I * s) a b‖ ^ 2 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4

/-- Integrand of `Msd.torusFourth`. -/
def itg (L : ℕ) [NeZero L] (σ t : ℝ) (η : Torus3D L → Bool) (E : ℝ) : ℝ :=
  ∑ x, ∑ l, t * ‖torusRes3DOf L σ η (E + Complex.I * t) x l‖ ^ 2 * (1 + Real.sqrt t * ResetGeom.torusL1Dist L x l) ^ 4

section Torus

variable (L : ℕ) [NeZero L]

lemma full4_nonneg {s : ℝ} (hs : 0 < s) (η : Torus3D L → Bool) (E : ℝ) : 0 ≤ full4 L σ s η E :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma colT4_nonneg {s : ℝ} (hs : 0 < s) (η : Torus3D L → Bool) (E : ℝ) : 0 ≤ colT4 L σ s η E :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma full4_le_itg {t : ℝ} (ht : 0 < t) (η : Torus3D L → Bool) (E : ℝ) : full4 L σ t η E ≤ itg L σ t η E := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have h1 : (Real.sqrt t * ResetGeom.torusL1Dist L a b) ^ 4 ≤ (1 + Real.sqrt t * ResetGeom.torusL1Dist L a b) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h2 : Real.sqrt t ^ 4 = t ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht.le]
  rw [mul_pow, h2] at h1
  calc _ = t * ‖torusRes3DOf L σ η (E + Complex.I * t) a b‖ ^ 2 * (t ^ 2 * (ResetGeom.torusL1Dist L a b : ℝ) ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma colT4_shift {s : ℝ} (hs : 0 < s) (η : Torus3D L → Bool) (E : ℝ) (x : Torus3D L) :
    colT4 L σ s (shiftTorusConfig L x η) E =
      ∑ y, s ^ 3 * ‖torusRes3DOf L σ η (E + Complex.I * s) y x‖ ^ 2 * (ResetGeom.torusL1Dist L y x : ℝ) ^ 4 := by
  have hz : 0 < ((E : ℂ) + Complex.I * s).im := by simpa using hs
  unfold colT4
  rw [← Equiv.sum_comp (Equiv.addRight x) fun y => s ^ 3 * ‖torusRes3DOf L σ η (E + Complex.I * s) y x‖ ^ 2 *
    (ResetGeom.torusL1Dist L y x : ℝ) ^ 4]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := PrefixRule.l1_shift x y 0
  rw [zero_add] at h1
  rw [torusRes3DOf_shiftTorusConfig L σ x η hz, zero_add, Equiv.coe_addRight, h1]

/-- **Mean of the column at `0`** as a mean over the volume. -/
lemma mean_col {s : ℝ} (hs : 0 < s) (E : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (colT4 L σ s (restrictTorus L ω) E) ∂bernoulliMeasure3D =
      ENNReal.ofReal ((L : ℝ) ^ 3)⁻¹ * ∑ η : Torus3D L → Bool, ENNReal.ofReal ((torusProductSpace L).prob η) * ENNReal.ofReal (full4 L σ s η E) := by
  rw [shift_avg L (measurable_restrictTorus L) (map_restrictTorus_bernoulliMeasure3D L) fun η => ENNReal.ofReal (colT4 L σ s η E)]
  congr 1
  calc _ = ∑ x : Torus3D L, ∑ η : Torus3D L → Bool, ENNReal.ofReal ((torusProductSpace L).prob η) *
        ENNReal.ofReal (colT4 L σ s (shiftTorusConfig L x η) E) := Finset.sum_congr rfl fun x _ =>
          lintegral_comp_restrictTorus L fun η => ENNReal.ofReal (colT4 L σ s (shiftTorusConfig L x η) E)
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun x _ => colT4_nonneg L hs _ E]
        congr 2
        simp only [colT4_shift L hs]
        exact Finset.sum_comm

lemma cont_entry {t : ℝ} (ht : 0 < t) (η : Torus3D L → Bool) (a b : Torus3D L) :
    Continuous fun E : ℝ => torusRes3DOf L σ η (E + Complex.I * t) a b := by
  have e : (fun E : ℝ => torusRes3DOf L σ η (E + Complex.I * t) a b) = fun E : ℝ => MomTime.res (Dens.torusHam_herm L σ η) t E a b :=
    funext fun E => by rw [MomTime.resOf_eq L σ η ht E]
  rw [e]
  refine MomTime.continuous_fn_entry (Dens.torusHam_herm L σ η) (φ := fun E x => ((x : ℂ) - (E + t * Complex.I))⁻¹) (fun k => ?_) a b
  exact Continuous.inv₀ (by fun_prop) fun E => den_ne ht E _

lemma cont_itg {t : ℝ} (ht : 0 < t) (η : Torus3D L → Bool) : Continuous (itg L σ t η) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_const.mul ((cont_entry L ht η a b).norm.pow 2)).mul continuous_const

lemma itg_nonneg {t : ℝ} (ht : 0 < t) (η : Torus3D L → Bool) (E : ℝ) : 0 ≤ itg L σ t η E :=
  (full4_nonneg L ht η E).trans (full4_le_itg L ht η E)

/-- The mean column at width `s` against the bound at the clock `t`. -/
lemma col_le_torusFourth {t s u v : ℝ} (ht : 0 < t) (k : ℕ) (h1 : t ≤ s) (h2 : s ≤ (5 / 4) ^ k * t) :
    ∫⁻ E in Ioo u v, ∫⁻ ω, ENNReal.ofReal (colT4 L σ s (restrictTorus L ω) E) ∂bernoulliMeasure3D ≤
      ENNReal.ofReal (81 * Real.pi ^ 4 / 4 * (23 ^ k) ^ 2 * (s / t) * Msd.torusFourth L σ t u v) := by
  have hs := ht.trans_le h1
  obtain ⟨A, hA⟩ : ∃ A, A = 81 * Real.pi ^ 4 / 4 * (23 ^ k) ^ 2 * (s / t) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  rw [← hA]
  have hp := (torusProductSpace L).prob_nonneg
  have hm : ∀ η, Measurable fun E => ENNReal.ofReal ((torusProductSpace L).prob η) * ENNReal.ofReal (A * itg L σ t η E) := fun η =>
    ((cont_itg L ht η).measurable.const_mul A).ennreal_ofReal.const_mul _
  calc _ ≤ ∫⁻ E in Ioo u v, ENNReal.ofReal ((L : ℝ) ^ 3)⁻¹ * ∑ η : Torus3D L → Bool, ENNReal.ofReal ((torusProductSpace L).prob η) *
        ENNReal.ofReal (A * itg L σ t η E) := by
        refine lintegral_mono fun E => ?_
        dsimp only
        rw [mean_col L hs E]
        refine mul_le_mul_right (Finset.sum_le_sum fun η _ => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
        have := width_torus L σ η ht E k h1 h2
        rw [← hA] at this
        exact this.trans (mul_le_mul_of_nonneg_left (full4_le_itg L ht η E) hA0)
    _ = ENNReal.ofReal ((L : ℝ) ^ 3)⁻¹ * ∑ η : Torus3D L → Bool, ENNReal.ofReal ((torusProductSpace L).prob η) *
        ∫⁻ E in Ioo u v, ENNReal.ofReal (A * itg L σ t η E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun η _ => hm η]
        congr 1
        exact Finset.sum_congr rfl fun η _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((L : ℝ) ^ 3)⁻¹ * ∑ η : Torus3D L → Bool, ENNReal.ofReal ((torusProductSpace L).prob η) *
        ENNReal.ofReal (A * ∫ E in Icc u v, itg L σ t η E) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun η _ => mul_le_mul_right ?_ _) _
        refine (lintegral_mono_set Ioo_subset_Icc_self).trans (le_of_eq ?_)
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
          (((cont_itg L ht η).const_mul A).continuousOn.integrableOn_compact isCompact_Icc)
          (Eventually.of_forall fun E => mul_nonneg hA0 (itg_nonneg L ht η E))]
    _ = _ := by
        have hi : ∀ η, 0 ≤ ∫ E in Icc u v, itg L σ t η E := fun η => integral_nonneg fun E => itg_nonneg L ht η E
        simp only [← ENNReal.ofReal_mul (hp _)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun η _ => mul_nonneg (hp η) (mul_nonneg hA0 (hi η)), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        change _ = A * (((L : ℝ) ^ 3)⁻¹ * ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η * ∫ E in Icc u v, itg L σ t η E)
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun η _ => by ring

end Torus

/-- **From the clocks on the tori to all small widths on the lattice.** -/
theorem latticeFourth_of_resolventFourth {u v : ℝ} (h : Msd.ResolventFourth σ u v) : LatticeFourth σ u v := by
  obtain ⟨L, hL, t, C, Q, ht0, ht1, htl, hQ, hLt, hC⟩ := h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt Q (show (1 : ℝ) < 5 / 4 by norm_num)
  have hQ0 : 0 < Q := pos_of_mul_pos_left ((ht0 0).trans_le (hQ 0)) (ht0 1).le
  obtain ⟨A, hA⟩ : ∃ A, A = 81 * Real.pi ^ 4 / 4 * (23 ^ k) ^ 2 * Q := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨2 * (A * |C|) + |Klat| * |v - u|, min (t 0 / 2) (1 / 2), lt_min (half_pos (ht0 0)) (by norm_num), fun s hs hs0 => ?_⟩
  have hs1 : s ≤ 1 / 2 := hs0.trans (min_le_right _ _)
  have hs2 : s < t 0 := (hs0.trans (min_le_left _ _)).trans_lt (half_lt_self (ht0 0))
  -- the two clocks
  have hex : ∃ m, t m ≤ s := ((htl.eventually (gt_mem_nhds hs)).exists).imp fun _ hm => le_of_lt hm
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec hex; rw [h0] at this; linarith
  have c1 : t (m + 1) ≤ s := by have := Nat.find_spec hex; rwa [hm] at this
  have c2 : s < t m := not_le.1 (Nat.find_min hex (by omega))
  have hT := ht0 (m + 1)
  have c3 : s ≤ Q * t (m + 1) := c2.le.trans (hQ m)
  have c4 : s ≤ (5 / 4) ^ k * t (m + 1) := c3.trans (mul_le_mul_of_nonneg_right hk.le hT.le)
  have c5 : s / t (m + 1) ≤ Q := (div_le_iff₀ hT).2 c3
  -- the side of the torus
  have c6 : 16 * (s⁻¹) ^ 3 ≤ (L (m + 1) : ℝ) := by
    have a1 := hLt (m + 1)
    have a2 : (t (m + 1)) ^ (-20 : ℝ) = ((t (m + 1))⁻¹) ^ 20 := by
      rw [Real.rpow_neg hT.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
    have a3 : 2 ≤ s⁻¹ := by rw [le_inv_comm₀ (by norm_num) hs]; linarith
    have a4 : (s⁻¹) ^ 20 ≤ ((t (m + 1))⁻¹) ^ 20 := pow_le_pow_left₀ (by positivity) (inv_anti₀ hT c1) 20
    have a5 : (16 : ℝ) ≤ (s⁻¹) ^ 17 := by
      have := pow_le_pow_left₀ (by norm_num) a3 17
      norm_num at this ⊢; linarith
    calc 16 * (s⁻¹) ^ 3 ≤ (s⁻¹) ^ 17 * (s⁻¹) ^ 3 := mul_le_mul_of_nonneg_right a5 (by positivity)
      _ = (s⁻¹) ^ 20 := by ring
      _ ≤ _ := by rw [← a2] at a4; exact a4.trans a1
  have hF0 : 0 ≤ Msd.torusFourth (L (m + 1)) σ (t (m + 1)) u v := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun η _ => mul_nonneg ((torusProductSpace _).prob_nonneg η) ?_)
    exact integral_nonneg fun E => itg_nonneg (L (m + 1)) hT η E
  have hcol := col_le_torusFourth (σ := σ) (L (m + 1)) (u := u) (v := v) hT k c1 c4
  calc ∫⁻ E in Ioo u v, ∫⁻ ω, res4 σ s ω E ∂bernoulliMeasure3D
      ≤ ∫⁻ E in Ioo u v, ((ENNReal.ofReal 2 * ∫⁻ ω, ENNReal.ofReal (colT4 (L (m + 1)) σ s (restrictTorus (L (m + 1)) ω) E) ∂bernoulliMeasure3D) +
          ENNReal.ofReal Klat) := by
        refine lintegral_mono fun E => ?_
        dsimp only
        refine (lintegral_mono fun ω => res4_le (L (m + 1)) ω E hs (by linarith) c6).trans (le_of_eq ?_)
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp only [ENNReal.ofReal_mul (zero_le_two (α := ℝ))]
    _ = ENNReal.ofReal 2 * (∫⁻ E in Ioo u v, ∫⁻ ω, ENNReal.ofReal (colT4 (L (m + 1)) σ s (restrictTorus (L (m + 1)) ω) E) ∂bernoulliMeasure3D) +
          ENNReal.ofReal Klat * ENNReal.ofReal (v - u) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Ioo]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (A * |C|) + ENNReal.ofReal |Klat| * ENNReal.ofReal |v - u| := by
        refine add_le_add (mul_le_mul_right (hcol.trans (ENNReal.ofReal_le_ofReal ?_)) _)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) (ENNReal.ofReal_le_ofReal (le_abs_self _)))
        refine mul_le_mul ?_ ((hC (m + 1)).trans (le_abs_self C)) hF0 hA0
        rw [hA]; exact mul_le_mul_of_nonneg_left c5 (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Linear growth and conductivity in `L¹(dE)` with one coefficient**, at small disorder, from a good run, `Moment4`, and the bound
`ResolventFourth` on the tori. These three hypotheses are proved in other files. -/
theorem growth_and_conductivity_of_resolventFourth {u v : ℝ} (hu : -6 < u) (huv : u ≤ v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → (∃ R : RunData σ u v, R.Good) → Moment4 σ u v → Msd.ResolventFourth σ u v →
      ∃ D : ℝ → ℝ, LinearGrowth σ u v D ∧ ∀ (ℓ : Fin 3 → ℝ) (K : Set ℝ), IsCompact K → K ⊆ Ioo u v →
        Tendsto (fun η : ℝ => ∫⁻ E in K, ‖kubo σ ℓ E η - (((∑ i, ℓ i ^ 2) * (rhoW σ u v E * D E) : ℝ) : ℂ)‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨σ₀, h0, h⟩ := growth_and_conductivity_L1 hu huv hv
  refine ⟨σ₀, h0, fun σ h1 h2 hR hM hF => ?_⟩
  obtain ⟨D, a1, a2⟩ := h σ h1 h2 hR hM
  exact ⟨D, a1, a2 (latticeFourth_of_resolventFourth hF)⟩

end

end Anderson3D.MsdLat
