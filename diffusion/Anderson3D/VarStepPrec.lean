import Anderson3D.GapCCorePrecEnd

/-!
# The depth of the stored reset can be any number above a threshold

The only constant which the stored run reads is the depth constant `D` of its resets. The finished
proof gives one value of `D` for each step. Here every larger value works, so one value can serve many steps.

* `pow_bounds_ge`: the power bounds of the linear part at depth `m` give them at every larger depth.
* `storedReset_precision_ge`: copy of `GapLoc.storedReset_precision`, for every depth constant above `D₀`.
* `exists_resetPrecisionC_ge`: the same for the parameters of a stage.
-/

namespace Anderson3D.VarStep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.SweepReset Anderson3D.GapAReset2 Anderson3D.ResetGeom.ResetParams Anderson3D.GapLoc
open AndersonTools

noncomputable section

lemma pow_bounds_ge {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {A : Matrix Ω Ω ℂ} {C t : ℝ} {m m' : ℕ}
    (h : (∀ j ≤ m, ∀ v, ‖A ^ j *ᵥ v‖ ≤ C * ‖v‖) ∧ ∀ v, ‖A ^ m *ᵥ v‖ ≤ t ^ 2 * ‖v‖) (_ : 0 ≤ C)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hCt : C * t ≤ 1) (hm : 0 < m) (hmm : m ≤ m') :
    (∀ j ≤ m', ∀ v, ‖A ^ j *ᵥ v‖ ≤ C * ‖v‖) ∧ ∀ v, ‖A ^ m' *ᵥ v‖ ≤ t ^ 1 * ‖v‖ := by
  obtain ⟨h1, h2⟩ := h
  have key : ∀ j, ∀ v, ‖A ^ j *ᵥ v‖ ≤ C * ‖v‖ := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro v
      rcases le_or_gt j m with hj | hj
      · exact h1 j hj v
      · have e : A ^ j *ᵥ v = A ^ m *ᵥ (A ^ (j - m) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' hj.le]
        rw [e]
        have h3 : t ^ 2 ≤ 1 := pow_le_one₀ ht ht1
        calc _ ≤ t ^ 2 * ‖A ^ (j - m) *ᵥ v‖ := h2 _
          _ ≤ 1 * ‖A ^ (j - m) *ᵥ v‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ ≤ C * ‖v‖ := by rw [one_mul]; exact ih _ (by omega) v
  refine ⟨fun j _ => key j, fun v => ?_⟩
  have e : A ^ m' *ᵥ v = A ^ m *ᵥ (A ^ (m' - m) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' hmm]
  rw [e]
  calc _ ≤ t ^ 2 * ‖A ^ (m' - m) *ᵥ v‖ := h2 _
    _ ≤ t ^ 2 * (C * ‖v‖) := mul_le_mul_of_nonneg_left (key _ v) (by positivity)
    _ = C * t * t * ‖v‖ := by ring
    _ ≤ 1 * t * ‖v‖ := by gcongr
    _ = _ := by ring

/-- **Stored reset with precision `t^5000`, for every depth constant above a threshold.** Copy of
`GapLoc.storedReset_precision` (GapLocPrec.lean); only the power bounds of the linear part are new. -/
theorem storedReset_precision_ge (c_r A_min M_G M_A M_a M_r ρ C_met : ℝ) (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hCmet : 0 ≤ C_met) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ C₁ : ℝ, D₀ ≤ C₁ → ∃ κ t₀ : ℝ, 0 < κ ∧ 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧
      ∀ (kf : Factor) (L : ℕ) [NeZero L] (_ : 3 ≤ L) (S st : GlobalStageState L) (_ : 0 < S.t)
        (_ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (_ : IsUnit (termBlockReal S).det),
        S.t ≤ t₀ → ResetCoords S c_r A_min M_G M_A M_a M_r ρ →
        (∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - C_met * S.t ^ (-(103 / 100 : ℝ)) ≤
          collapsedDist L S.terminalSet x z) →
        4 * (Nat.ceil (2 * (C_met * S.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < L →
        (∀ i ∈ S.activeSet, S.siteU i = 0) → EnvEq S st →
        (∀ i ∈ S.activeSet, ‖(st.site i).rStored - (S.site i).rExact‖ ≤ κ / Real.log (2 / S.t)) →
        ∀ y ∈ S.activeSet, Replay.sameCell (resetCuts kf C₁ c_r st y) S.E st.E →
          S.E ∉ resetCuts kf C₁ c_r st y → st.E ∉ resetCuts kf C₁ c_r st y →
          ‖storedReset (resetBall S.t) (resetDepth C₁ S.t) st y - (S.site y).rExact‖ ≤ S.t ^ (5000 : ℕ) := by
  classical
  obtain ⟨C_L, D₀, t₁', hCL, hD₀, ht₁', ht₁1', H1'⟩ :=
    reset_power_bounds c_r A_min M_G M_A M_r ρ C_met hcr hAmin hMA hMr hρ0 hρ1 2
  refine ⟨D₀, hD₀, fun C₁ hDC => ?_⟩
  have hC₁ : 0 < C₁ := hD₀.trans_le hDC
  obtain ⟨t₁, h₁⟩ : ∃ t₁, t₁ = min t₁' (1 / (C_L + 1)) := ⟨_, rfl⟩
  have ht₁ : 0 < t₁ := by rw [h₁]; positivity
  have ht₁1 : t₁ ≤ 1 := by rw [h₁]; exact (min_le_left _ _).trans ht₁1'
  have hRF := rowC_nonneg (M_G := M_G) hcr hAmin hMA hMr
  obtain ⟨κ, t₂, hκ, ht₂, ht₂4, H2⟩ := iterate_precision C_L
    (quadPhi 1 c_r A_min M_G M_A M_a M_r (rowC c_r A_min M_G M_A M_r)) C₁ (c_r / 2)
    (quadPhi_nonneg zero_le_one hcr hAmin hMG hMA hMa hMr hRF) hC₁ (by positivity)
  obtain ⟨t₃, ht₃, ht₃5, H3⟩ := reset_step_t5500 c_r M_A M_a M_r C_met hcr hMA hMa hMr hCmet
  refine ⟨min κ (c_r / 2), min t₁ (min t₂ t₃), by positivity, by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans ht₃5), ?_⟩
  intro kf L _ hL3 S st ht hℓ hTT htt hco hmet hL hU henv hst y hy hs hE he
  simp only [le_min_iff] at htt
  obtain ⟨htt1, htt2, htt3⟩ := htt
  have ht1 : S.t ≤ 1 := htt1.trans ht₁1
  have hlog : 1 ≤ Real.log (2 / S.t) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h8 : 8 ≤ 2 / S.t := by rw [le_div_iff₀ ht]; linarith
    linarith [Real.exp_one_lt_d9]
  have hst2 : ∀ i ∈ S.activeSet, ‖(st.site i).rStored - (S.site i).rExact‖ ≤ c_r / 2 := fun i hi =>
    (hst i hi).trans ((div_le_self (by positivity) hlog).trans (min_le_right _ _))
  -- the exact map at the root
  have H3' := H3 kf L hL3 S st ht hℓ hTT htt3 henv hL hmet hco.hr_im hco.hr_hi hco.ha_hi (fun i hi hk => by
    have h1 := hco.hA_hi i hi
    unfold GlobalStageState.siteA at h1
    rw [ite_eq_right hk, Complex.norm_real] at h1
    exact (le_abs_self _).trans h1) hst2
  obtain ⟨hp1, hp2⟩ := pow_bounds_ge (H1' L hL3 S ht hℓ hTT M_a (htt1.trans (h₁.trans_le (min_le_left _ _))) hco hmet (by
    have h0 : (fun i : {x // x ∈ S.activeSet} => S.siteU i.1) = 0 := funext fun i => hU i.1 i.2
    rw [h0, norm_zero, zero_mul]; exact zero_le_one)) hCL ht.le ht1 (by
      have h2 : S.t ≤ 1 / (C_L + 1) := htt1.trans (h₁.trans_le (min_le_right _ _))
      rw [le_div_iff₀ (by linarith)] at h2
      nlinarith) (Nat.ceil_pos.2 (mul_pos hD₀ (by linarith)))
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right hDC (by linarith)))
  have hbr := stage_schur_bridge hL3 S ht hℓ hTT (fun i hi => lt_of_lt_of_le hcr (hco.hr_im i hi))
  dsimp only at hbr
  have hah : ∀ i, |(stageResetParams S ht hℓ hTT).a i| ≤ M_a := fun i => hco.ha_hi i.1 i.2
  have hPt : (stageResetParams S ht hℓ hTT).t = S.t := rfl
  generalize stageResetParams S ht hℓ hTT = P at H3' hp1 hp2 hbr hah hPt
  obtain ⟨r, hr⟩ : ∃ r : {i // i ∈ S.activeSet} → ℂ, r = fun i => (S.site i.1).rExact := ⟨_, rfl⟩
  rw [← hr] at hbr hp1 hp2
  obtain ⟨-, -, bG, bA, bU, -, -, -, -⟩ := hbr
  have hU0 : P.siteU r = 0 := funext fun i => by rw [← bU i, hU i.1 i.2]; rfl
  have hrim : ∀ i, c_r ≤ (r i).im := fun i => by rw [hr]; exact hco.hr_im i.1 i.2
  have hrn : ∀ i, ‖r i‖ ≤ M_r := fun i => by rw [hr]; exact hco.hr_hi i.1 i.2
  have hAlo : ∀ i, A_min ≤ ‖P.siteA r i‖ := fun i => by rw [← bA i]; exact hco.hA_lo i.1 i.2
  have hAhi : ∀ i, ‖P.siteA r i‖ ≤ M_A := fun i => by rw [← bA i]; exact hco.hA_hi i.1 i.2
  have hGd : ∀ i, ‖P.matG r i i‖ ≤ M_G := fun i => by rw [← bG i i]; exact hco.hGdiag i.1 i.2
  have hrow := matF_row_le P r hcr hAmin hMG hMA hMr hrim hAlo hAhi hGd hrn
    (by rw [hU0, norm_zero]; norm_num) (by rw [hPt]; exact ht1)
  -- the truncated map
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Torus3D L → ℂ, r₀ = fun i => (st.site i).rStored := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = resetDepth C₁ S.t * resetRad S.t := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = resetBoxMap (resetBall S.t) st := ⟨_, rfl⟩
  obtain ⟨Φhat, hΦ⟩ : ∃ Φhat : ({i // i ∈ S.activeSet} → ℂ) → ({i // i ∈ S.activeSet} → ℂ), Φhat =
    fun w i => if torusL1Dist L y i.1 ≤ R then F (extR S w r₀) i.1 else P.halfStepPhi w i := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (Torus3D L → ℂ) → (Torus3D L → ℂ), G = fun q x =>
    if hx : x ∈ S.activeSet then
      (if torusL1Dist L y x ≤ R then F q x else P.halfStepPhi (fun i => q i.1) ⟨x, hx⟩)
    else q x := ⟨_, rfl⟩
  have hG1 : ∀ q x (hx : x ∈ S.activeSet), G q x =
      if torusL1Dist L y x ≤ R then F q x else P.halfStepPhi (fun i => q i.1) ⟨x, hx⟩ := fun q x hx => by
    rw [hG]; exact dite_eq_left hx
  have hG2 : ∀ q x, x ∉ S.activeSet → G q x = q x := fun q x hx => by rw [hG]; exact dite_eq_right hx
  have hz : (0 : ℝ) ≤ S.t ^ (5500 : ℕ) := (pow_pos ht _).le
  rw [← hr₀, ← hF] at H3'
  have happrox : ∀ e : {i // i ∈ S.activeSet} → ℂ, ‖e‖ ≤ c_r / 2 →
      ‖Φhat (r + e) - P.halfStepPhi (r + e)‖ ≤ S.t ^ (5500 : ℕ) := fun e hen => by
    refine (pi_norm_le_iff_of_nonneg hz).2 fun i => ?_
    rw [Pi.sub_apply, hΦ]
    dsimp only
    by_cases hd : torusL1Dist L y i.1 ≤ R
    · rw [ite_eq_left hd]
      have hsub : oneCuts kf c_r st i.1 ⊆ resetCuts kf C₁ c_r st y :=
        Finset.subset_biUnion_of_mem (oneCuts kf c_r st) (mem_l1B.2 (by rw [henv.t, ← hR]; exact hd))
      exact H3' i.1 i.2 (fun p hp => hs p (hsub hp)) (fun h => hE (hsub h)) (fun h => he (hsub h)) (r + e)
        fun j => by
          have h4 : (r + e) j - (S.site j.1).rExact = e j := by rw [Pi.add_apply, hr]; ring
          rw [h4]; exact (norm_le_pi_norm e j).trans hen
    · rw [ite_eq_right hd, sub_self, norm_zero]; exact hz
  have hmain := H2 S.t ht htt2 P.halfStepPhi Φhat r (halfStepL P r) hp1 hp2
    (fun e hen => (halfStepPhi_quad_at_root P r hcr hAmin hMG hMA hMa hMr hRF hrim hAlo hAhi hGd hah hrn
      hrow hU0 e hen).trans (mul_le_mul_of_nonneg_right
        (quadPhi_mono (by rw [hPt]; exact ht.le) (by rw [hPt]; exact ht1) hcr hAmin hMG hMA hMa hMr hRF)
        (sq_nonneg _)))
    happrox (fun i => r₀ i.1) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Pi.sub_apply, hr₀, hr]
      exact (hst i.1 i.2).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)))
  -- the stored iterate is an iterate of the truncated map
  have hext1 : ∀ w x (hx : x ∈ S.activeSet), extR S w r₀ x = w ⟨x, hx⟩ := fun w x hx => dite_eq_left hx
  have hext2 : ∀ w x, x ∉ S.activeSet → extR S w r₀ x = r₀ x := fun w x hx => dite_eq_right hx
  have hsemi : ∀ w, extR S (Φhat w) r₀ = G (extR S w r₀) := fun w => by
    have hres : (fun i : {i // i ∈ S.activeSet} => extR S w r₀ i.1) = w :=
      funext fun i => hext1 w i.1 i.2
    funext x
    by_cases hx : x ∈ S.activeSet
    · rw [hext1 _ x hx, hG1 _ x hx, hres, hΦ]
    · rw [hext2 _ x hx, hG2 _ x hx, hext2 _ x hx]
  have hit : ∀ k, extR S (Φhat^[k] fun i => r₀ i.1) r₀ = G^[k] r₀ := fun k => by
    induction k with
    | zero =>
      funext x
      by_cases hx : x ∈ S.activeSet
      · exact hext1 _ x hx
      · exact hext2 _ x hx
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsemi, ih]
  have hag := iterate_agree (fun a b : Torus3D L => (torusL1Dist L a b : ℝ))
    (fun a b c => by exact_mod_cast torusL1Dist_triangle L a b c)
    F G y (n := (resetRad S.t : ℝ)) (R := (R : ℝ)) (Nat.cast_nonneg _)
    (fun q q' x h => by
      rw [hF]
      exact resetBoxMap_congr hL3 _ st
        (h x (by rw [torusL1Dist_self, Nat.cast_zero]; exact Nat.cast_nonneg _))
        fun v hv => h v (Nat.cast_le.2 (mem_l1B.1 hv)))
    (fun q x hx => by
      have hx' : torusL1Dist L y x ≤ R := Nat.cast_le.1 hx
      by_cases hxa : x ∈ S.activeSet
      · rw [hG1 _ x hxa, ite_eq_left hx']
      · rw [hG2 _ x hxa, hF, resetBoxMap_terminal _ _ _ (by rw [henv.active]; exact hxa)])
    r₀ (resetDepth C₁ S.t) y
    (by rw [torusL1Dist_self, hR, Nat.cast_mul, Nat.cast_zero, zero_add])
  have hval : storedReset (resetBall S.t) (resetDepth C₁ S.t) st y =
      (Φhat^[resetDepth C₁ S.t] fun i => r₀ i.1) ⟨y, hy⟩ := by
    rw [← hext1 (Φhat^[resetDepth C₁ S.t] fun i => r₀ i.1) y hy, hit, hag, hF, hr₀]; rfl
  have hfin := (norm_le_pi_norm _ (⟨y, hy⟩ : {i // i ∈ S.activeSet})).trans hmain
  rw [Pi.sub_apply, hr] at hfin
  rw [hval]; exact hfin

open Anderson3D.GapCCore Anderson3D.Multiscale in
/-- **The precision row for every depth constant above a threshold.** -/
theorem exists_resetPrecisionC_ge (P : ScaleParams) {c' : ℝ} (hc0 : 0 < c') :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∃ κ t₁ : ℝ, 0 < κ ∧ 0 < t₁ ∧ t₁ ≤ 1 / 5 ∧ ResetPrecisionC P c' κ D t₁ := by
  have hG : 0 ≤ diagC P := by
    have := P.hcr_pos; have := P.hcA_pos; have := P.hcr_pos.trans_le P.hcr_le
    unfold diagC; positivity
  obtain ⟨D₀, hD₀, H⟩ := storedReset_precision_ge c' P.c_A (diagC P) P.C_A P.M_aux
    P.C_r P.ρ_shift P.C_met hc0 P.hcA_pos hG
    (P.hcA_pos.le.trans P.hcA_le) P.hMaux_pos.le (P.hcr_pos.le.trans P.hcr_le)
    (by linarith [P.hρ_lo]) P.hρ_lt1 P.hCmet_pos.le
  refine ⟨D₀, hD₀, fun D hD => ?_⟩
  obtain ⟨κ, t₁, hκ, ht₁, h5, h⟩ := H D hD
  exact ⟨κ, t₁, hκ, ht₁, h5, fun kf L _ hL S st ht htt hℓ hTT hco hmet hsz hU henv hst y hy hs
    hE he => h kf L hL S st ht hℓ hTT htt hco hmet hsz hU henv hst y hy hs hE he⟩

end

end Anderson3D.VarStep
