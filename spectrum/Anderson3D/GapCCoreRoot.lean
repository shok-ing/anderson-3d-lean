import Anderson3D.GapCCoreFamily

/-!
# Part C, commit core, part 6: the state at the exact root of the second reset

What the stored layer needs about the committed state after the second reset, before any stored value
is known:

* `RootState` : coordinate bounds, `U = 0`, collapsed metric, invertible terminal block, `ℓ > 0` and the
  distance from the old stored value to the root.
* `rootState_of_core` : `RootState` for `z = secondResetZ b` and ANY stored vector, from the reset core
  at one energy.
* `exists_start_clock` : the distance is at most `κ / log (2/t)` below a clock threshold which depends on
  `Cθ` and `κ` only.
-/

namespace Anderson3D.GapCCore

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.SweepReset
open Anderson3D.Multiscale Anderson3D.GapCLegal Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.FullAssemblyRepaired3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **The state `S` after the second reset at the exact root**, seen from the state `st` before the
commit; `d` bounds the distance from the old stored value to the root. -/
structure RootState (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (st S : GlobalStageState H.L)
    (d : ℝ) : Prop where
  t_eq : S.t = H.clock (s + 1)
  coords : ResetCoords S P.c_r P.c_A (diagC P) P.C_A P.M_aux P.C_r P.ρ_shift
  root : ∀ i ∈ S.activeSet, S.siteU i = 0
  ell : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ
  term : IsUnit (termBlockReal S).det
  met : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
    P.C_met * S.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist H.L S.terminalSet x y
  start : ∀ i ∈ S.activeSet, ‖(st.site i).rStored - (S.site i).rExact‖ ≤ d

/-- Coordinate bounds of a legal state, with the diagonal bound `diagC`. -/
theorem resetCoords_of_legal {η : Torus3D H.L → Bool} {S : GlobalStageState H.L}
    (h : LegalStageBoundary P H η S) :
    ResetCoords S P.c_r P.c_A (diagC P) P.C_A P.M_aux P.C_r P.ρ_shift where
  hcr := P.hcr_pos
  hAmin := P.hcA_pos
  hMG := (diagC_pos P).le
  hMA := P.hcA_pos.le.trans P.hcA_le
  hMa := P.hMaux_pos.le
  hMr := P.hcr_pos.le.trans P.hcr_le
  hρ := P.hρ_lt1
  hr_im := fun i hi => (h.r_bounds i hi).1
  hA_lo := fun i hi => (h.A_bounds i hi).1
  hA_hi := fun i hi => (h.A_bounds i hi).2.1
  hGdiag := fun _ hi => pre_diag_le h hi
  ha_hi := h.a_bound
  hr_hi := fun i hi => (h.r_bounds i hi).2.2
  hB_pre := h.shifted_cap

/-- **`RootState` at one energy from the reset core.** The stored vector `r₂` of the new state is
arbitrary. -/
theorem rootState_of_core {I : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o ε b : ℝ} {s : ℕ}
    {η : Torus3D H.L → Bool} {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)}
    (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (hclear : s + 1 ≤ H.J_clear)
    (hb : BufLegalMMid P H (Buf0.BfMid P H I π) (stdScales H C_ord c_o) (s + 1) η st)
    (hV : ClrInstall H.L (stdScales H C_ord c_o) (s + 1) V) (hR : Buf0.AllRooms P H I π s ε)
    (C : PreCommitCore (bufP (Buf0.Bf P H I π) (Buf0.Bf_ord P H I π) (s + 1))
      (bufH H (Buf0.Bf_ord P H I π) (s + 1)) η s st V F
      ((Buf0.BfMid P H I π).c_r (s + 1)) ((Buf0.BfMid P H I π).C_r (s + 1))
      ((Buf0.BfMid P H I π).c_A (s + 1)) ((Buf0.BfMid P H I π).C_A (s + 1)))
    {R_F C_inv : ℝ} (J : SecondResetInputs C R_F b C_inv ((Buf0.BfMid P H I π).c_κ (s + 1))
      ((Buf0.BfMid P H I π).C_κ (s + 1))) (hθ : C.θ₂ ≤ ε)
    (hA : (2 * (Buf0.Bf P H I π).M_aux (s + 1) + 2 * st.t * (Buf0.BfMid P H I π).C_r (s + 1) +
      st.t * C.θ₂) * C.θ₂ ≤ ε)
    (r₂ : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ) :
    RootState P H s st (nst P.σ η st V F (secondResetZ (P := P) (H := H) b η st V F) r₂)
      (ε + H.clock (s + 1) ^ (5000 : ℕ)) := by
  have ht : st.t = H.clock (s + 1) := by rw [hb.buf.legal.t_eq, hb.buf.stage_eq]
  have ht0 : 0 < st.t := ht ▸ H.clock_pos _
  let An := preCommitAnalytic_of_buffered (Buf0.Bf_ord P H I π) (Buf0.BfMid_ord P H I π)
    (Buf0.BfMid_nested_Bf P H I π (s + 1)) hb.buf C J
    (fun i => ((cst P.σ η st V F).site i.1).rExact + secondResetZ (P := P) (H := H) b η st V F i)
    (fun i => by rw [sub_self, norm_zero]; positivity)
  have hleg := (commit_legal_two_level (Buf0.Bf_ord P H I π) (Buf0.BfMid_ord P H I π) hNum hclear
    (Buf0.BfMid_nested_Bf P H I π (s + 1)) st hb V F hV _ _ An
    ((add_le_add le_rfl hA).trans hR.commit.A1)).2.1
  have hcoords := resetCoords_of_legal hleg
  refine
    { t_eq := ht
      coords := ⟨hcoords.hcr, hcoords.hAmin, hcoords.hMG, hcoords.hMA, hcoords.hMa, hcoords.hMr,
        hcoords.hρ, hcoords.hr_im, hcoords.hA_lo, hcoords.hA_hi, hcoords.hGdiag, hcoords.ha_hi,
        hcoords.hr_hi, hcoords.hB_pre⟩
      root := hleg.exact_reset
      ell := fun i hi => P.hcell_pos.trans_le (hleg.ell_bounds i hi).1
      term := C.hTT_comm
      met := hleg.collapsed_metric
      start := fun i hi => ?_ }
  have hi' : i ∈ (cst P.σ η st V F).activeSet := hi
  have hs := StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi'
  have h1 : ((nst P.σ η st V F (secondResetZ (P := P) (H := H) b η st V F) r₂).site i).rExact =
      ((cst P.σ η st V F).site i).rExact + secondResetZ (P := P) (H := H) b η st V F ⟨i, hi'⟩ := by
    dsimp only [nst, updateActiveR]
    exact dite_eq_left hi'
  rw [h1, hs.2.2.2.2.2.1]
  have h2 := hb.buf.legal.stored_prec i hs.1
  have h3 := (norm_le_pi_norm (secondResetZ (P := P) (H := H) b η st V F) ⟨i, hi'⟩).trans
    (An.hz₂.trans hθ)
  calc _ = ‖((st.site i).rStored - (st.site i).rExact) -
        secondResetZ (P := P) (H := H) b η st V F ⟨i, hi'⟩‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by rw [← ht]; linarith

/-- **The start of the stored iteration is close enough** below a clock which depends on the budget
constant `Cθ` and the radius `κ` only. -/
theorem exists_start_clock {Cθ κ : ℝ} (hCθ : 0 ≤ Cθ) (hκ : 0 < κ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      Cθ * rootEps t + t ^ (5000 : ℕ) ≤ κ / Real.log (2 / t) := by
  have hr : 0 < rootExp := rootExp_pos
  have hr1 : rootExp ≤ 1 := by
    have := lagExp_pos; have := lagExp_le_one; unfold rootExp; linarith
  obtain ⟨t₀, ht₀, -, h⟩ := exists_log_sq_le (K := 1) hr (by positivity : 0 < κ / (Cθ + 2))
  refine ⟨min t₀ (1 / 4), by positivity, min_le_right _ _, fun t ht htt => ?_⟩
  have ht4 := htt.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hℓ := log_two_div_ge ht ht1
  have hx := h t ht (htt.trans (min_le_left _ _))
  rw [one_mul] at hx
  set ℓ := Real.log (2 / t)
  set x := t ^ rootExp with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht.le _
  have h5 : t ^ (5000 : ℕ) ≤ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (hr1.trans (by norm_num))
  have h6 : x * ℓ ≤ 2 * (ℓ ^ 2 * x) := by nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ ℓ)]
  have hℓ0 : 0 < ℓ := by linarith
  rw [le_div_iff₀ hℓ0]
  have hC2 : 0 < Cθ + 2 := by linarith
  calc (Cθ * rootEps t + t ^ (5000 : ℕ)) * ℓ ≤ (Cθ * (x * ℓ) + x) * ℓ :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl h5) hℓ0.le
    _ = Cθ * (ℓ ^ 2 * x) + x * ℓ := by ring
    _ ≤ (Cθ + 2) * (ℓ ^ 2 * x) := by linarith
    _ ≤ (Cθ + 2) * (κ / (Cθ + 2)) := mul_le_mul_of_nonneg_left hx hC2.le
    _ = κ := by field_simp

/-- `CoreConsts` for a larger budget constant and a smaller clock threshold. -/
theorem CoreConsts.mono {P₀ : ScaleParams} {C_out C₁ K Cθ Cθ' t₀ t₀' : ℝ}
    (h : CoreConsts P₀ C_out C₁ K Cθ t₀) (hC : Cθ ≤ Cθ') (ht : t₀' ≤ t₀) :
    CoreConsts P₀ C_out C₁ K Cθ' t₀' :=
  fun P N H I π s η st V F leaf ε₀ hcl R hf hTT hb hr hR hε =>
    h P N H I π s η st V F leaf ε₀ (hcl.trans ht) R hf hTT hb hr hR
      ((mul_le_mul_of_nonneg_right hC (rootEps_pos R.t_pos R.t_le1).le).trans hε)

end

end Anderson3D.GapCCore
