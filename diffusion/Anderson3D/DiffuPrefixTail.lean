import Anderson3D.DiffuPrefixRem
import Anderson3D.CorollaryEigenfunction

/-!
# Decay of the Green matrix after a fixed stage, uniformly along a sequence of horizons

* `legal_exp_decay` : at a legal state the inverse decays exponentially in the distance, with constants which depend on a lower
  bound of the clock and the constants of the band only (Combes-Thomas in the collapsed metric).
* `exists_tail_run` : the entries of the record of a fixed stage have one square-summable bound, with second moment, for almost all
  horizons, every sample and every energy off the cuts. This is the field `tail` of the prefix data.
-/

open scoped BigOperators Matrix Topology
open Set Filter
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.SweepReset Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.GapC Anderson3D.OrdinaryTile.GapAPre Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.HeatScores
open Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.GapCGlue
open AndersonTools Anderson3D.Operator

namespace Anderson3D.DiffuEx

noncomputable section

/-! ## 1. Distances and weights -/

lemma zmodDist_balRep {L : ℕ} [NeZero L] (x y : ZMod L) : (balRep1D L y).natAbs = zmodDist x (x + y) := by
  rw [zmodDist_comm, zmodDist_eq_zmodAbs_sub, add_sub_cancel_left]
  unfold balRep1D TrialUpdates.zmodAbs
  have hlt : y.val < L := ZMod.val_lt _
  split_ifs with h
  · rw [min_eq_left (by omega), Int.natAbs_natCast]
  · rw [min_eq_right (by omega), show (y.val : ℤ) - (L : ℤ) = -((L - y.val : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]

/-- The length of a representative is the distance on the torus. -/
lemma siteNorm_canon {L : ℕ} [NeZero L] {w : Site3D} (hw : Diffu.Canon L w) (x : Torus3D L) :
    Diffu.siteNorm w = (torusL1Dist L x (x + projTorus L w) : ℝ) := by
  unfold torusL1Dist Diffu.siteNorm
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : balRep1D L (projTorus L w i) = w i := congrFun hw i
  rw [Pi.add_apply, ← zmodDist_balRep, h, Nat.cast_natAbs, Int.cast_abs]

lemma siteNorm_nonneg' (w : Site3D) : 0 ≤ Diffu.siteNorm w := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma one_add_sq_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : 1 + x ^ 2 ≤ (1 + 2 / c ^ 2) * Real.exp (c * x) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le hx)
  have h2 : x ^ 2 = 2 / c ^ 2 * ((c * x) ^ 2 / 2) := by field_simp
  have h3 : 0 < 2 / c ^ 2 := by positivity
  have h4 : 0 ≤ c * x := mul_nonneg hc.le hx
  have h5 : 1 ≤ Real.exp (c * x) := Real.one_le_exp h4
  have h6 : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h6 h3.le]

/-- Exponential weights have second moments on `ℤ³`. -/
lemma summable_exp_weight {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    Summable fun w : Site3D => (1 + Diffu.siteNorm w ^ 2) * (K * Real.exp (-(c * Diffu.siteNorm w))) := by
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + 2 / (c / 2) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine Summable.of_nonneg_of_le (fun w => by positivity) (fun w => ?_) (Corollary.summable_gw.mul_left (K * A ^ 4))
  have h0 := siteNorm_nonneg' w
  have h1 : 1 + Diffu.siteNorm w ^ 2 ≤ A * Real.exp (c / 2 * Diffu.siteNorm w) := by
    rw [hA]; exact one_add_sq_le (by positivity) h0
  have h2 : ∀ i, 1 + (w i : ℝ) ^ 2 ≤ A * Real.exp (c / 2 * |(w i : ℝ)|) := fun i => by
    rw [hA, ← sq_abs]; exact one_add_sq_le (by positivity) (abs_nonneg _)
  have h3 : Corollary.gw w ≤ A ^ 3 * Real.exp (c / 2 * Diffu.siteNorm w) := by
    have e : A ^ 3 * Real.exp (c / 2 * Diffu.siteNorm w) = (A * Real.exp (c / 2 * |(w 0 : ℝ)|)) *
        ((A * Real.exp (c / 2 * |(w 1 : ℝ)|)) * (A * Real.exp (c / 2 * |(w 2 : ℝ)|))) := by
      unfold Diffu.siteNorm
      rw [Fin.sum_univ_three, mul_add, mul_add, Real.exp_add, Real.exp_add]; ring
    rw [e]; unfold Corollary.gw
    exact mul_le_mul (h2 0) (mul_le_mul (h2 1) (h2 2) (by positivity) (by positivity)) (by positivity) (by positivity)
  have hg := Corollary.gw_pos w
  rw [← div_eq_mul_inv, le_div_iff₀ hg]
  have h4 : Real.exp (c / 2 * Diffu.siteNorm w) * Real.exp (c / 2 * Diffu.siteNorm w) *
      Real.exp (-(c * Diffu.siteNorm w)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show c / 2 * Diffu.siteNorm w + c / 2 * Diffu.siteNorm w +
      -(c * Diffu.siteNorm w) = 0 by ring, Real.exp_zero]
  calc (1 + Diffu.siteNorm w ^ 2) * (K * Real.exp (-(c * Diffu.siteNorm w))) * Corollary.gw w
      ≤ (A * Real.exp (c / 2 * Diffu.siteNorm w)) * (K * Real.exp (-(c * Diffu.siteNorm w))) *
          (A ^ 3 * Real.exp (c / 2 * Diffu.siteNorm w)) := by gcongr
    _ = K * A ^ 4 * (Real.exp (c / 2 * Diffu.siteNorm w) * Real.exp (c / 2 * Diffu.siteNorm w) *
          Real.exp (-(c * Diffu.siteNorm w))) := by ring
    _ = K * A ^ 4 := by rw [h4, mul_one]

/-! ## 2. Combes-Thomas for a legal state -/

/-- **Decay of the inverse at a legal state.** `τ` is a lower bound of the clock and `B` one of the metric defect. -/
theorem legal_exp_decay {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {S : GlobalStageState H.L}
    (h : LegalStageBoundary P H η S) {c τ B : ℝ} (hc : 0 < c) (hcr : c ≤ P.c_r) (hτ : 0 < τ) (hτS : τ ≤ S.t)
    (hsmall : c * τ ≤ 1)
    (hmet : ∀ x y : Torus3D H.L, (torusL1Dist H.L x y : ℝ) / 2 - B ≤ collapsedDist H.L S.terminalSet x y)
    {i j : Torus3D H.L} (hi : i ∈ S.activeSet) (hj : j ∈ S.activeSet) :
    ‖S.fullRes i j‖ ≤ 2 * (c * τ)⁻¹ * Real.exp (c * τ / 24 * B) * Real.exp (-(c * τ / 48 * (torusL1Dist H.L i j : ℝ))) := by
  classical
  have hL : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hSt : 0 < S.t := hτ.trans_le hτS
  obtain ⟨p1, -, p3, p4, p5, -⟩ := negTorusAdj3D_props H.L hL
  -- real and imaginary part of the diagonal
  have hterm : ∀ x, x ∉ S.activeSet → (S.physDiag x).im = 0 := fun x hx => by
    have hk : (S.site x).kind = .terminal := by
      by_contra h0; exact hx (Anderson3D.GapA.Exec.mem_active_of_ne h0)
    unfold GlobalStageState.physDiag; rw [hk]; exact Complex.ofReal_im _
  have hact : ∀ x ∈ S.activeSet, c * τ ≤ -(S.physDiag x).im := fun x hx => by
    have hk : (S.site x).kind ≠ .terminal := (Finset.mem_filter.1 hx).2
    have hr := hcr.trans (h.r_bounds x hx).1
    have e : S.physDiag x = ((S.site x).a : ℂ) - (S.t : ℂ) * (S.site x).rExact := by
      unfold GlobalStageState.physDiag
      cases hk' : (S.site x).kind with
      | terminal => exact absurd hk' hk
      | _ => rfl
    rw [e, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul]
    have := mul_le_mul hτS hr hc.le hSt.le
    linarith
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : Matrix (Torus3D H.L) (Torus3D H.L) ℝ,
    H₀ = torusNegAdjReal H.L + Matrix.diagonal fun x => (S.physDiag x).re := ⟨_, rfl⟩
  obtain ⟨Dv, hDv⟩ : ∃ Dv : Torus3D H.L → ℝ, Dv = fun x => -(S.physDiag x).im := ⟨_, rfl⟩
  have hoff : ∀ x y, x ≠ y → H₀ x y = torusNegAdjReal H.L x y := fun x y hxy => by
    rw [hH₀, Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy, add_zero]
  have hadj : ∀ x y, x ≠ y → H₀ x y ≠ 0 → torusAdj H.L x y := fun x y hxy h0 => by
    by_contra hn
    rw [hoff x y hxy] at h0
    exact h0 (ite_eq_right hn)
  have hT : H₀ᵀ = H₀ := by rw [hH₀, Matrix.transpose_add, torusNegAdjReal_sym, Matrix.diagonal_transpose]
  have hop : shiftedDissipativeOp H₀ Dv S.E = S.fullOp := by
    ext x y
    unfold shiftedDissipativeOp GlobalStageState.fullOp
    rw [hH₀, hDv]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Complex.ofReal_add, torusNegAdjReal_cast H.L hL,
      Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have e := Complex.re_add_im (S.physDiag x)
      rw [← e]; push_cast; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.add_im, Complex.mul_im]
      push_cast; ring
    · simp only [hxy, ↓reduceIte, Complex.ofReal_zero]; ring
  have hrow : ∀ x : Torus3D H.L, ∑ y, (if x ≠ y then |H₀ x y| else 0) ≤ ((6 : ℕ) : ℝ) * 1 := fun x => by
    have h1 : ∀ y, (if x ≠ y then |H₀ x y| else 0) ≤ if (-torusAdj3D H.L) x y ≠ 0 then (1 : ℝ) else 0 := fun y => by
      by_cases hxy : x = y
      · rw [ite_eq_right (not_not.2 hxy)]; split_ifs <;> norm_num
      · rw [ite_eq_left hxy, hoff x y hxy]
        by_cases ha : torusAdj H.L x y
        · rw [ite_eq_left ((p4 x y).2 ha)]; unfold torusNegAdjReal; rw [ite_eq_left ha]; norm_num
        · unfold torusNegAdjReal; rw [ite_eq_right ha, abs_zero]; split_ifs <;> norm_num
    refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
    rw [Finset.sum_boole, mul_one]
    exact_mod_cast p5 x
  obtain ⟨ν, hν⟩ : ∃ ν, ν = c * τ / 24 := ⟨_, rfl⟩
  have hcτ : 0 < c * τ := mul_pos hc hτ
  have hν0 : 0 ≤ ν := by rw [hν]; positivity
  obtain ⟨φ, hφ⟩ : ∃ φ : Torus3D H.L → ℝ, φ = fun x => ν * collapsedDist H.L S.terminalSet j x := ⟨_, rfl⟩
  have hstep : ∀ x y, H₀ x y ≠ 0 → |φ x - φ y| ≤ ν := fun x y h0 => by
    by_cases hxy : x = y
    · rw [hxy, sub_self, abs_zero]; exact hν0
    · have hlip := abs_collapsedDist_sub_le_of_adj hL S.terminalSet j (hadj x y hxy h0)
      rw [hφ, ← mul_sub, abs_mul, abs_of_nonneg hν0]
      exact (mul_le_mul_of_nonneg_left (hlip.trans (by split_ifs <;> norm_num)) hν0).trans_eq (mul_one ν)
  have hflat : ∀ x y, (x ∉ S.activeSet ∨ y ∉ S.activeSet) → H₀ x y ≠ 0 → φ x = φ y := fun x y hor h0 => by
    by_cases hxy : x = y
    · rw [hxy]
    · have hor' : x ∈ S.terminalSet ∨ y ∈ S.terminalSet := by
        rw [S.terminalSet_eq_compl_activeSet, Finset.mem_compl, Finset.mem_compl]; exact hor
      have h1 := collapsedDist_eq_zero_of_adj_terminal S.terminalSet (hadj x y hxy h0) hor'
      have h2 := collapsedDist_triangle hL S.terminalSet j x y
      have h3 := collapsedDist_triangle hL S.terminalSet j y x
      rw [collapsedDist_comm hL S.terminalSet y x] at h3
      rw [hφ]
      exact congrArg (ν * ·) (le_antisymm (by linarith) (by linarith))
  have hct := (combes_thomas_active_decay H₀ hT Dv (fun x => ?_) S.activeSet (fun x hx => ?_) S.E S.fullRes
    (by rw [hop]; exact h.inv_right) (by rw [hop]; exact h.inv_left) hc hτ zero_le_one hν0 (by rw [hν]; linarith)
    (fun x hx => ?_) hrow φ hflat hstep ?_).2 i hi j hj
  · refine hct.trans ?_
    have h0 : φ j = 0 := by rw [hφ]; change ν * _ = 0; rw [collapsedDist_self, mul_zero]
    have h1 : ν * ((torusL1Dist H.L i j : ℝ) / 2 - B) ≤ φ i := by
      rw [hφ, torusL1Dist_comm H.L i j]; exact mul_le_mul_of_nonneg_left (hmet j i) hν0
    rw [mul_assoc (2 * (c * τ)⁻¹) (Real.exp _) (Real.exp _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [h0, ← hν, show c * τ / 48 = ν / 2 by rw [hν]; ring]
    linarith
  · rw [hDv]
    by_cases hx : x ∈ S.activeSet
    · exact hcτ.le.trans (hact x hx)
    · change 0 ≤ -(S.physDiag x).im; rw [hterm x hx, neg_zero]
  · rw [hDv]; change -(S.physDiag x).im = 0; rw [hterm x hx, neg_zero]
  · rw [hDv]; exact hact x hx
  · rw [hν]
    have : ((6 : ℕ) : ℝ) * (2 * 1 * (c * τ / 24)) * (c * τ)⁻¹ = 1 / 2 := by field_simp; norm_num
    exact this.le

/-! ## 3. The runs -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **The field `tail` along a sequence of horizons.** -/
theorem exists_tail_run {X : VarStep.Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {Z : Set ℝ}
    (S : VarStep.HorSeq X D N β qs σ t₁ kf Z) (hβ : β < 1) (hσ : 0 < σ) (j : ℕ) :
    ∃ bd : Site3D → ℝ, (∀ w, 0 ≤ bd w) ∧ (Summable fun w => (1 + Diffu.siteNorm w ^ 2) * bd w) ∧
      ∀ᶠ n in atTop, ∀ (hj : j ≤ (S.z n).H.m) (ω : (S.z n).Om) (E : ℝ), E ∈ Ioo (S.z n).P.u (S.z n).P.v →
        E ∉ ((repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω j hj).cuts : Set ℝ) →
        ∀ (x : Torus3D (S.z n).H.L) (w : Site3D), Diffu.Canon (S.z n).H.L w →
          ‖(recOf (finSt (S.R n) (S.z n) ω j hj E)).g x (x + projTorus (S.z n).H.L w)‖ ^ 2 ≤ bd w := by
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ScaleParams, P₀ = bandRef ha hab hb (7 / 8) (by norm_num) (by norm_num) 4096 (by norm_num) :=
    ⟨_, rfl⟩
  have hT := S.clock_lim_pos hσ j
  have hlim := S.clock_lim hβ j
  generalize σ ^ 2 * qs ^ j = T at hT hlim
  have hCm := P₀.hCmet_pos
  obtain ⟨c, hc⟩ : ∃ c, c = min P₀.c_r (1 / (2 / 3 * T)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact lt_min P₀.hcr_pos (by positivity)
  have hcT : c * (2 / 3 * T) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), hc]; exact min_le_right _ _
  obtain ⟨B, hB⟩ : ∃ B, B = P₀.C_met * (2 / 3 * T) ^ (-(103 / 100 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 2 / 3 * T := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  rw [← hτ] at hcT hB
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (c * τ)⁻¹ * Real.exp (c * τ / 24 * B) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨fun w => K ^ 2 * Real.exp (-(c * τ / 24 * Diffu.siteNorm w)), fun w => by positivity,
    summable_exp_weight (by positivity) (by positivity), ?_⟩
  filter_upwards [hlim.eventually_const_le (show τ < T by rw [hτ]; linarith)] with n h1 hj ω E hE hc' x w hw
  obtain ⟨hst, hleg⟩ := VarStep.finSt_legal (S.R n) (S.z n) ω j hj hE hc'
  generalize finSt (S.R n) (S.z n) ω j hj E = Q at hst hleg
  have hQt : Q.t = (S.z n).H.clock j := by rw [hleg.t_eq, hst]
  rw [← hQt] at h1
  have e1 : (S.z n).P.c_r = P₀.c_r := by rw [hP₀]; rfl
  have e7 : (S.z n).P.C_met = P₀.C_met := by rw [hP₀]; rfl
  have hmet : ∀ x y : Torus3D (S.z n).H.L, (torusL1Dist (S.z n).H.L x y : ℝ) / 2 - B ≤
      collapsedDist (S.z n).H.L Q.terminalSet x y := fun x y => by
    refine le_trans ?_ (hleg.collapsed_metric x y)
    have h3 : Q.t ^ (-(103 / 100 : ℝ)) ≤ τ ^ (-(103 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hτ0 h1 (by norm_num)
    rw [hB, e7]; linarith [mul_le_mul_of_nonneg_left h3 hCm.le]
  change ‖if x ∈ Q.activeSet ∧ x + projTorus (S.z n).H.L w ∈ Q.activeSet then
    Q.fullRes x (x + projTorus (S.z n).H.L w) else 0‖ ^ 2 ≤ _
  split_ifs with hx
  · have h2 := legal_exp_decay hleg hc0 (by rw [e1, hc]; exact min_le_left _ _) hτ0 h1 hcT hmet hx.1 hx.2
    rw [← hK, ← siteNorm_canon hw x] at h2
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  · rw [norm_zero, zero_pow two_ne_zero]; positivity

end

end Anderson3D.DiffuEx
