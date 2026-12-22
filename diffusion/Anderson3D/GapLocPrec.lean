import Anderson3D.GapLocResetLoc
import Anderson3D.GapAReset2Log

/-!
# Stored reset, part 5: precision `t^5000`

One theorem for both resets of a stage.  `S` is the state after the reset
(`rExact` is the root of `U`) at the exact energy, `st` the state built from the stored records before
the reset at the representative energy of the output cell.

* `reset_step_t5500`: one box half-step inside the range of the iteration against the exact one.
* `storedReset_precision`: the stored value at `y` is within `t^5000` of the root at `y`.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.SweepReset Anderson3D.GapAReset2 Anderson3D.ResetGeom.ResetParams
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

lemma A_coupled_le {a t M_a W : ℝ} {r : ℂ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : |a| ≤ M_a) (hr : ‖r‖ ≤ W) :
    ‖Replay.A_coupled a t r‖ ≤ 1 + 2 * M_a * W + W ^ 2 := by
  have hMa : 0 ≤ M_a := (abs_nonneg a).trans ha
  have hW : 0 ≤ W := (norm_nonneg r).trans hr
  unfold Replay.A_coupled
  have h1 : ‖(2 : ℂ) * (a : ℂ) * r‖ ≤ 2 * M_a * W := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
    gcongr
  have h2 : ‖(t : ℂ) * r ^ 2‖ ≤ W ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]
    calc t * ‖r‖ ^ 2 ≤ 1 * W ^ 2 := by gcongr
      _ = _ := one_mul _
  calc ‖1 + 2 * (a : ℂ) * r - (t : ℂ) * r ^ 2‖ ≤ ‖1 + 2 * (a : ℂ) * r‖ + ‖(t : ℂ) * r ^ 2‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖2 * (a : ℂ) * r‖) + ‖(t : ℂ) * r ^ 2‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

lemma resetK_spec {c_r t : ℝ} (ht : 0 < t) :
    6 / (t * (c_r / 2)) ≤ (resetK c_r t : ℝ) * t ^ (6000 : ℕ) := by
  have h : 6 / (t * (c_r / 2)) / t ^ (6000 : ℕ) ≤ (resetK c_r t : ℝ) := Nat.le_ceil _
  rwa [div_le_iff₀ (pow_pos ht _)] at h

/-- **One step.** -/
theorem reset_step_t5500 (c_r M_A M_a M_r C_met : ℝ) (hc : 0 < c_r) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a)
    (hMr : 0 ≤ M_r) (hC : 0 ≤ C_met) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧ ∀ (kf : Factor) (L : ℕ) [NeZero L] (_ : 3 ≤ L) (S st : GlobalStageState L)
      (ht : 0 < S.t) (hℓ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (hTT : IsUnit (termBlockReal S).det),
      S.t ≤ t₀ → EnvEq S st →
      4 * (Nat.ceil (2 * (C_met * S.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < L →
      (∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - C_met * S.t ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist L S.terminalSet x z) →
      (∀ i ∈ S.activeSet, c_r ≤ (S.site i).rExact.im) → (∀ i ∈ S.activeSet, ‖(S.site i).rExact‖ ≤ M_r) →
      (∀ i ∈ S.activeSet, |(S.site i).a| ≤ M_a) →
      (∀ i ∈ S.activeSet, (S.site i).kind ≠ .coupled → (S.site i).ℓ ≤ M_A) →
      (∀ i ∈ S.activeSet, ‖(st.site i).rStored - (S.site i).rExact‖ ≤ c_r / 2) →
      ∀ x (hx : x ∈ S.activeSet), Replay.sameCell (oneCuts kf c_r st x) S.E st.E →
        S.E ∉ oneCuts kf c_r st x → st.E ∉ oneCuts kf c_r st x →
        ∀ w : {i // i ∈ S.activeSet} → ℂ, (∀ i, ‖w i - (S.site i.1).rExact‖ ≤ c_r / 2) →
          ‖resetBoxMap (resetBall S.t) st (extR S w fun i => (st.site i).rStored) x -
            (stageResetParams S ht hℓ hTT).halfStepPhi w ⟨x, hx⟩‖ ≤ S.t ^ (5500 : ℕ) := by
  obtain ⟨M_1, hM1⟩ : ∃ M_1, M_1 = 1 + 2 * M_a * (M_r + c_r / 2) + (M_r + c_r / 2) ^ 2 + M_A := ⟨_, rfl⟩
  have hM10 : 0 ≤ M_1 := by rw [hM1]; positivity
  obtain ⟨t₀, ht₀, ht₀5, H⟩ := reset_err c_r C_met M_1 hc hC
  refine ⟨t₀, ht₀, ht₀5, ?_⟩
  intro kf L _ hL3 S st ht hℓ hTT htt henv hL hmet him hrM haM hℓM hst x hx hs hE he w hw
  obtain ⟨b, hb⟩ : ∃ b, b = C_met * S.t ^ (-(103 / 100 : ℝ)) := ⟨_, rfl⟩
  rw [← hb] at hL hmet
  obtain ⟨g1, g2, g3, g4, g5⟩ := H S.t ht htt b hb
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have ht1 : S.t ≤ 1 := by linarith
  have himc : ∀ {z : ℂ} {i : Torus3D L}, i ∈ S.activeSet → ‖z - (S.site i).rExact‖ ≤ c_r / 2 →
      c_r / 2 ≤ z.im := fun {z i} hi h => by
    have h1 := (Complex.abs_im_le_norm _).trans h
    rw [Complex.sub_im, abs_le] at h1
    linarith [him i hi]
  have hwim : ∀ i, c_r / 2 ≤ (w i).im := fun i => himc i.2 (hw i)
  have hext : ∀ i (hi : i ∈ S.activeSet), extR S w (fun i => (st.site i).rStored) i = w ⟨i, hi⟩ :=
    fun i hi => dite_eq_left hi
  have hcard : ((trimBox (resetBall S.t x) S).card : ℝ) ≤ ((2 * resetRad S.t + 1 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast (Finset.card_le_card (trimBox_sub _ _)).trans (card_torus_l1_ball_le x (resetRad S.t))
  unfold oneCuts at hs hE he
  rw [henv.t] at hs hE he
  have hdiag := box_diag_close hL3 henv ht (c := S.t * (c_r / 2)) (ν := S.t ^ 2)
    (ρ := (resetRad S.t : ℝ) + 1) (δ := S.t ^ (6000 : ℕ)) (v₀ := c_r) (K := resetK c_r S.t) hL hb0
    (by positivity) g1 (by positivity) (pow_le_one₀ ht.le ht1) g2 g3 hmet (pow_pos ht _)
    (resetK_spec ht) hc.le (resetBall S.t x) (fun i => (st.site i).rStored)
    (extR S w fun i => (st.site i).rStored)
    (fun i hi => mul_le_mul_of_nonneg_left (himc hi (hst i hi)) ht.le) hx hs hE he g4
    (fun v hv => by
      unfold resetBall
      rw [mem_l1B]
      unfold dR at hv
      exact Nat.lt_succ_iff.1 (by exact_mod_cast hv))
    (fun i hi => by
      rw [hext i hi]; exact mul_le_mul_of_nonneg_left (hwim ⟨i, hi⟩) ht.le)
    (fun i hi => by
      rw [hext i hi]
      calc ‖w ⟨i, hi⟩ - (st.site i).rStored‖ ≤ ‖w ⟨i, hi⟩ - (S.site i).rExact‖ +
            ‖(S.site i).rExact - (st.site i).rStored‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ c_r / 2 + c_r / 2 := add_le_add (hw ⟨i, hi⟩) (by rw [norm_sub_rev]; exact hst i hi)
        _ = c_r := by ring)
  refine (box_step_close hL3 henv ht hℓ hTT hM10 (resetBall S.t) _ hx w
    (fun i => lt_of_lt_of_le (by positivity) (hwim i)) ?_ ?_ hdiag).trans (g5 _ (Nat.cast_nonneg _) hcard)
  · have hwW : ‖w ⟨x, hx⟩‖ ≤ M_r + c_r / 2 := by
      have h1 := norm_add_le (S.site x).rExact (w ⟨x, hx⟩ - (S.site x).rExact)
      rw [add_sub_cancel] at h1
      exact h1.trans (add_le_add (hrM x hx) (hw ⟨x, hx⟩))
    refine (A_coupled_le ht.le ht1 (haM x hx) hwW).trans ?_
    rw [hM1]; linarith
  · intro hk
    refine (hℓM x hx hk).trans ?_
    rw [hM1]
    have : 0 ≤ 1 + 2 * M_a * (M_r + c_r / 2) + (M_r + c_r / 2) ^ 2 := by positivity
    linarith

/-- **Stored reset with precision `t^5000`**, for both resets of a stage. -/
theorem storedReset_precision (c_r A_min M_G M_A M_a M_r ρ C_met : ℝ) (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hCmet : 0 ≤ C_met) :
    ∃ κ C₁ t₀ : ℝ, 0 < κ ∧ 0 < C₁ ∧ 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧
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
  obtain ⟨C_L, C₁, t₁, hCL, hC₁, ht₁, ht₁1, H1⟩ :=
    reset_power_bounds c_r A_min M_G M_A M_r ρ C_met hcr hAmin hMA hMr hρ0 hρ1 1
  have hRF := rowC_nonneg (M_G := M_G) hcr hAmin hMA hMr
  obtain ⟨κ, t₂, hκ, ht₂, ht₂4, H2⟩ := iterate_precision C_L
    (quadPhi 1 c_r A_min M_G M_A M_a M_r (rowC c_r A_min M_G M_A M_r)) C₁ (c_r / 2)
    (quadPhi_nonneg zero_le_one hcr hAmin hMG hMA hMa hMr hRF) hC₁ (by positivity)
  obtain ⟨t₃, ht₃, ht₃5, H3⟩ := reset_step_t5500 c_r M_A M_a M_r C_met hcr hMA hMa hMr hCmet
  refine ⟨min κ (c_r / 2), C₁, min t₁ (min t₂ t₃), by positivity, hC₁, by positivity,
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
  obtain ⟨hp1, hp2⟩ := H1 L hL3 S ht hℓ hTT M_a htt1 hco hmet (by
    have h0 : (fun i : {x // x ∈ S.activeSet} => S.siteU i.1) = 0 := funext fun i => hU i.1 i.2
    rw [h0, norm_zero, zero_mul]; exact zero_le_one)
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

end

end Anderson3D.GapLoc
