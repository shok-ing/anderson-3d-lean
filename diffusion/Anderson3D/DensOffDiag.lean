import Anderson3D.DensIface

/-!
# From the torus to the lattice, off the diagonal

`norm_resolvent3D_sub_torusRes3D_offdiag_le` : the entries `(x, y₀)` of the resolvent of `ham3D` and of the torus
resolvent differ by at most `48 t⁻² exp (-t L / 192)`, for `x` in the central cube of side `L / 4` and `y₀` closer
than `L / 8` to `x`. The proof is the one of `Operator.norm_resolvent3D_sub_torusRes3D_le`, with the column of `y₀`
in place of the column of `x`; the cutoff stays centred at `x`.

`RunSeq.resolvent_entry_close` : along the horizons of a run, uniformly in the sample and in the energy.
-/

namespace Anderson3D.Dens

open scoped BigOperators Matrix ENNReal NNReal InnerProductSpace
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator

open private hilb3D_finset_sum_apply hilb3D_basis_sum_norm_sq from Anderson3D.OperatorSpectral

noncomputable section

/-- **Torus against lattice, off the diagonal.** -/
theorem norm_resolvent3D_sub_torusRes3D_offdiag_le (L : ℕ) [NeZero L] (hL : 8 ≤ L)
    (σ : ℝ) (ω : Config3D) (E : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {x y₀ : Site3D} (hx : linfDist3D x 0 ≤ L / 4) (hxy : linfDist3D y₀ x < L / 8) :
    let z : ℂ := (E : ℂ) + Complex.I * (t : ℂ)
    ‖⟪siteBasis x, resolvent3D σ ω z (siteBasis y₀)⟫_ℂ -
      torusRes3D L σ ω z (projTorus L x) (projTorus L y₀)‖ ≤
      48 * t⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) := by
  intro z
  have hzim : z.im = t := by simp [z]
  have hzpos : 0 < z.im := by rw [hzim]; exact ht0
  let u : Torus3D L := projTorus L y₀
  let u₁ : Torus3D L := projTorus L x
  let M_cut : ℕ := L / 8
  have hM_pos : 1 ≤ M_cut := by dsimp only [M_cut]; omega
  let N : ℕ := M_cut - 1
  -- Embed column u of torusRes3D into Hilb3D
  let vL : Hilb3D := ∑ v : Torus3D L, (torusRes3D L σ ω z v u) • siteBasis (torusRep L v)
  have hvL_apply_rep : ∀ v : Torus3D L, vL (torusRep L v) = torusRes3D L σ ω z v u := by
    intro v
    dsimp only [vL]
    rw [hilb3D_finset_sum_apply, Finset.sum_eq_single v]
    · simp [siteBasis_apply]
    · intro w _ hwv
      have hne : torusRep L v ≠ torusRep L w := fun h => hwv (torusRep_injective L h).symm
      simp [siteBasis_apply, hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hvL_norm : ‖vL‖ ≤ t⁻¹ := by
    have hsq : ‖vL‖ ^ 2 = ∑ v : Torus3D L, ‖torusRes3D L σ ω z v u‖ ^ 2 :=
      hilb3D_basis_sum_norm_sq Finset.univ (torusRep L) (torusRep_injective L) _
    have hcol := torusRes3D_col_l2_le L σ ω hzpos u
    rw [hzim, ← hsq] at hcol
    nlinarith [norm_nonneg vL, inv_nonneg.mpr ht0.le]
  let PS : Op3D := diagOp3D (fun y => if linfDist3D y x < M_cut then (1 : ℂ) else 0) 1 zero_le_one
    (fun y => by split_ifs <;> simp)
  let Pext : Op3D := diagOp3D (fun y => if N ≤ linfDist3D y x then (1 : ℂ) else 0) 1 zero_le_one
    (fun y => by split_ifs <;> simp)
  have hPS_norm : ‖PS‖ ≤ 1 := norm_diagOp3D_le _ 1 zero_le_one _
  have hPext_sa : IsSelfAdjoint Pext := by
    let fR : Site3D → ℝ := fun y => if N ≤ linfDist3D y x then 1 else 0
    have h : ∀ y, |fR y| ≤ 1 := fun y => by dsimp only [fR]; split_ifs <;> simp
    have heq : Pext = diagOp3D (fun y => (fR y : ℂ)) 1 zero_le_one
        (fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact h y) := by
      ext ψ y; simp only [Pext, fR, diagOp3D_apply]; split_ifs <;> simp
    rw [heq]; exact isSelfAdjoint_diagOp3D_real fR 1 zero_le_one h
  have hx_in_box : 2 * linfDist3D x 0 < L := by omega
  have hy_in_box : 2 * linfDist3D y₀ 0 < L := by
    have ht := linfDist3D_triangle y₀ x 0; omega
  -- Key agreement on S: P_S ((H - z) vL) = siteBasis x
  have hPS_HvL : PS ((ham3D σ ω - z • 1) vL) = siteBasis y₀ := by
    ext y
    simp only [PS, diagOp3D_apply, siteBasis_apply]
    by_cases hyS : linfDist3D y x < M_cut
    · rw [ite_eq_left hyS, one_mul]
      have hy_box : 2 * linfDist3D y 0 < L := by
        have ht := linfDist3D_triangle y x 0; omega
      have h1 : ((ham3D σ ω - z • 1) vL) y =
          ((torusHam3D L σ ω - z • 1).mulVec (fun v => torusRes3D L σ ω z v u)) (projTorus L y) := by
        change (ham3D σ ω vL) y - z * vL y = _
        rw [ham3D_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, torusHam3D_mulVec,
          torusRep_projTorus hy_box, ← hvL_apply_rep (projTorus L y), torusRep_projTorus hy_box]
        congr 3
        refine Finset.sum_congr rfl fun k _ => ?_
        have hstep_box : 2 * linfDist3D (y - unitStep3D k) 0 < L := by
          have ht1 := linfDist3D_triangle (y - unitStep3D k) y 0
          have ht2 := linfDist3D_triangle y x 0
          have hs := linfDist3D_sub_step_le y k; omega
        have hproj : projTorus L (y - unitStep3D k) = projTorus L y - torusStep L k := by
          funext i; simp [projTorus, torusStep]
        rw [← hproj, ← hvL_apply_rep (projTorus L (y - unitStep3D k)), torusRep_projTorus hstep_box]
      rw [h1]
      have h2 := congrFun (congrFun (torusHam3D_sub_smul_mul_torusRes3D L σ ω hzpos) (projTorus L y)) u
      have hiff : projTorus L y = u ↔ y = y₀ := by
        constructor
        · intro hEq; have h3 := congrArg (torusRep L) hEq
          rwa [torusRep_projTorus hy_box, torusRep_projTorus hy_in_box] at h3
        · intro hEq; subst hEq; rfl
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, hiff] using h2
    · rw [ite_eq_right hyS, zero_mul]
      have hne : y ≠ y₀ := by
        intro hEq; subst hEq; exact hyS hxy
      rw [ite_eq_right hne]
  -- Commutator identity: (H - z) (P_S vL) - siteBasis x = -(adj3D P_S - P_S adj3D) vL
  let C : Op3D := adj3D * PS - PS * adj3D
  have hcomm_eq : (ham3D σ ω - z • 1) (PS vL) - siteBasis y₀ = -(C vL) := by
    rw [← hPS_HvL]
    ext y
    have h1 : ((ham3D σ ω - z • 1) (PS vL) - PS ((ham3D σ ω - z • 1) vL)) y =
        ((ham3D σ ω (PS vL)) y - z * (PS vL) y) - (PS ((ham3D σ ω - z • 1) vL)) y := rfl
    have h2 : (-(C vL)) y = -((adj3D (PS vL)) y - (PS (adj3D vL)) y) := rfl
    have h3 : ((ham3D σ ω - z • 1) vL) y = (ham3D σ ω vL) y - z * vL y := rfl
    rw [h1, h2]
    simp only [PS, diagOp3D_apply, h3, ham3D_apply, adj3D_apply]
    ring
  -- Boundary support: Pext (C vL) = C vL
  have hPext_CvL : Pext (C vL) = C vL := by
    ext y
    simp only [Pext, diagOp3D_apply]
    split_ifs with hy
    · rw [one_mul]
    · rw [zero_mul]
      push Not at hy
      have hyS : linfDist3D y x < M_cut := by omega
      have hnbS : ∀ k : Fin 6, linfDist3D (y - unitStep3D k) x < M_cut := fun k => by
        have ht := linfDist3D_triangle (y - unitStep3D k) y x
        have hs := linfDist3D_sub_step_le y k
        omega
      change (0 : ℂ) = (adj3D (PS vL)) y - (PS (adj3D vL)) y
      simp only [adj3D_apply, PS, diagOp3D_apply, ite_eq_left hyS, one_mul]
      symm
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ite_eq_left (hnbS k), one_mul]
  -- Multiply by resolvent3D and pair with siteBasis x
  have hvec_diff : PS vL - resolvent3D σ ω z (siteBasis y₀) = -(resolvent3D σ ω z (C vL)) := by
    calc PS vL - resolvent3D σ ω z (siteBasis y₀)
        = (resolvent3D σ ω z * (ham3D σ ω - z • 1)) (PS vL) - resolvent3D σ ω z (siteBasis y₀) := by
          rw [resolvent3D_mul_ham3D_sub_smul σ ω hzpos]; rfl
      _ = resolvent3D σ ω z ((ham3D σ ω - z • 1) (PS vL) - siteBasis y₀) := by
          change resolvent3D σ ω z ((ham3D σ ω - z • 1) (PS vL)) -
            resolvent3D σ ω z (siteBasis y₀) = _
          rw [← map_sub]
      _ = resolvent3D σ ω z (-(C vL)) := by rw [hcomm_eq]
      _ = -(resolvent3D σ ω z (C vL)) := map_neg _ _
  have hPS_vL_x : (PS vL) x = torusRes3D L σ ω z u₁ u := by
    have hxS : linfDist3D x x < M_cut := by unfold linfDist3D; simp; exact hM_pos
    simp only [PS, diagOp3D_apply, ite_eq_left hxS, one_mul]
    rw [← torusRep_projTorus hx_in_box, hvL_apply_rep]
  have hscalar_diff : ⟪siteBasis x, resolvent3D σ ω z (siteBasis y₀)⟫_ℂ - torusRes3D L σ ω z u₁ u =
      ⟪Pext (star (resolvent3D σ ω z) (siteBasis x)), C vL⟫_ℂ := by
    have h1 : torusRes3D L σ ω z u₁ u - ⟪siteBasis x, resolvent3D σ ω z (siteBasis y₀)⟫_ℂ =
        -⟪siteBasis x, resolvent3D σ ω z (C vL)⟫_ℂ := by
      have := congrArg (fun ψ => ⟪siteBasis x, ψ⟫_ℂ) hvec_diff
      rw [inner_sub_right, inner_neg_right, inner_siteBasis_eq, hPS_vL_x] at this
      exact this
    have h2 : ⟪siteBasis x, resolvent3D σ ω z (C vL)⟫_ℂ =
        ⟪Pext (star (resolvent3D σ ω z) (siteBasis x)), C vL⟫_ℂ := by
      conv_lhs => rw [← hPext_CvL]
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hPext_sa.star_eq]
    linear_combination -h1 + h2
  have hC_norm : ‖C‖ ≤ 12 := by
    calc ‖C‖ = ‖adj3D * PS - PS * adj3D‖ := rfl
      _ ≤ ‖adj3D * PS‖ + ‖PS * adj3D‖ := norm_sub_le _ _
      _ ≤ ‖adj3D‖ * ‖PS‖ + ‖PS‖ * ‖adj3D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 6 * 1 + 1 * 6 := add_le_add
          (mul_le_mul norm_adj3D_le hPS_norm (norm_nonneg _) (by norm_num))
          (mul_le_mul hPS_norm norm_adj3D_le (norm_nonneg _) zero_le_one)
      _ = 12 := by norm_num
  have htail := combes_thomas_tail σ ω x N E ht0 ht1
  have h24 : ‖⟪siteBasis x, resolvent3D σ ω z (siteBasis y₀)⟫_ℂ - torusRes3D L σ ω z u₁ u‖ ≤
      24 * t⁻¹ ^ 2 * Real.exp (-(t / 24) * (N : ℝ)) := by
    rw [hscalar_diff]
    calc ‖⟪Pext (star (resolvent3D σ ω z) (siteBasis x)), C vL⟫_ℂ‖
        ≤ ‖Pext (star (resolvent3D σ ω z) (siteBasis x))‖ * ‖C vL‖ := norm_inner_le_norm _ _
      _ ≤ (2 * t⁻¹ * Real.exp (-(t / 24) * (N : ℝ))) * (12 * t⁻¹) := by
          refine mul_le_mul htail ?_ (norm_nonneg _) (by positivity)
          calc ‖C vL‖ ≤ ‖C‖ * ‖vL‖ := C.le_opNorm vL
            _ ≤ 12 * t⁻¹ := mul_le_mul hC_norm hvL_norm (norm_nonneg _) (by norm_num)
      _ = 24 * t⁻¹ ^ 2 * Real.exp (-(t / 24) * (N : ℝ)) := by ring
  -- Compare exp(-(t/24) * N) ≤ 2 * exp(-(1/192) * t * L)
  have hN_ge : (L : ℝ) / 8 - 2 ≤ (N : ℝ) := by
    have h1 : L ≤ 8 * M_cut + 7 := by dsimp only [M_cut]; omega
    have h2 : M_cut = N + 1 := by dsimp only [N]; omega
    have h3 : (L : ℝ) ≤ 8 * ((N : ℝ) + 1) + 7 := by exact_mod_cast (h2 ▸ h1)
    linarith
  have hexp_12 : Real.exp (1 / 12 : ℝ) ≤ 2 := by
    have h1 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
    have h2 : Real.exp (1 / 12 : ℝ) ≤ (11 / 12 : ℝ)⁻¹ := by
      rw [← inv_inv (Real.exp (1 / 12 : ℝ)), ← Real.exp_neg]
      exact inv_anti₀ (by norm_num) h1
    linarith [show (11 / 12 : ℝ)⁻¹ ≤ 2 by norm_num]
  have hexp_cmp : Real.exp (-(t / 24) * (N : ℝ)) ≤ 2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) := by
    calc Real.exp (-(t / 24) * (N : ℝ))
        ≤ Real.exp (-(t / 24) * ((L : ℝ) / 8 - 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (t / 12) * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (1 / 12 : ℝ) * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_12 (Real.exp_pos _).le
  calc ‖⟪siteBasis x, resolvent3D σ ω z (siteBasis y₀)⟫_ℂ - torusRes3D L σ ω z u₁ u‖
      ≤ 24 * t⁻¹ ^ 2 * Real.exp (-(t / 24) * (N : ℝ)) := h24
    _ ≤ 24 * t⁻¹ ^ 2 * (2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
    _ = 48 * t⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t * (L : ℝ)) := by ring

/-- The side of the tori of a run tends to infinity. -/
lemma RunSeq.L_large {σ u v : ℝ} (F : RunSeq σ u v) (B : ℕ) : ∀ᶠ m in atTop, B < F.L m := by
  have h1 := F.cut_error.eventually_le_const one_pos
  have h2 : ∀ᶠ m in atTop, F.t m < Real.exp (-((B : ℝ) / 192)) :=
    F.t_zero.eventually_lt_const (Real.exp_pos _)
  filter_upwards [h1, h2] with m h1 h2
  by_contra h3
  have h4 : (F.L m : ℝ) ≤ B := by exact_mod_cast not_lt.mp h3
  have ht := F.t_pos m
  have ht1 := F.t_le m
  have h5 : F.t m < Real.exp (-(1 / 192 : ℝ) * F.t m * (F.L m : ℝ)) := by
    refine h2.trans_le (Real.exp_le_exp.mpr ?_)
    have : F.t m * (F.L m : ℝ) ≤ 1 * B := mul_le_mul ht1 h4 (Nat.cast_nonneg _) zero_le_one
    linarith
  have h6 : (1 : ℝ) ≤ (F.t m)⁻¹ := (one_le_inv₀ ht).mpr ht1
  have h7 : (F.t m)⁻¹ ^ 2 * F.t m < (F.t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * F.t m * (F.L m : ℝ)) :=
    mul_lt_mul_of_pos_left h5 (by positivity)
  have h8 : (F.t m)⁻¹ ^ 2 * F.t m = (F.t m)⁻¹ := by field_simp
  linarith

/-- **(L), off the diagonal**: uniformly in the sample and in the energy, for two fixed sites. -/
theorem RunSeq.resolvent_entry_close {σ u v : ℝ} (F : RunSeq σ u v) (x y : Site3D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ (ω : Config3D) (E : ℝ),
      ‖⟪siteBasis x, resolvent3D σ ω ((E : ℂ) + Complex.I * (F.t m : ℂ)) (siteBasis y)⟫_ℂ -
        torusRes3DOf (F.L m) σ (restrictTorus (F.L m) ω) ((E : ℂ) + Complex.I * (F.t m : ℂ))
          (projTorus (F.L m) x) (projTorus (F.L m) y)‖ ≤ δ := by
  have h1 := F.cut_error.const_mul 48
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const hδ, F.L_large (4 * linfDist3D x 0 + 8 * linfDist3D y x + 8)] with m h1 h2 ω E
  rw [← torusRes3D_eq_of_restrictTorus]
  refine (norm_resolvent3D_sub_torusRes3D_offdiag_le (F.L m) (F.L_ge m) σ ω E (F.t_pos m) (F.t_le m)
    (by omega) (by omega)).trans ?_
  rw [mul_assoc]; exact h1

end

end Anderson3D.Dens
