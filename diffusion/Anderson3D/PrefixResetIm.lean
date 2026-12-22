import Anderson3D.VarStepPrec
import Anderson3D.DiffuExactLoc

/-!
# The damping along the levels of the stored reset

The precision theorem `storedReset_precision` bounds the last level of the stored reset.  Here all levels stay within `c_r / 2` of
the root, at the sites which the last level at `y` reads.  So the damping of every level is at least `c_r / 2`.

* `iterate_all`: all iterates of an approximate reset iteration stay near the root;
* `storedReset_mid`: the stored reset at level `k` and an active site `x` with `|y - x| + k rad ≤ depth rad`, off the cuts at `y`;
* `im_ge_half`: the lower bound of the imaginary part.
-/

namespace Anderson3D.PrefixReset

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.SweepReset Anderson3D.GapAReset2 Anderson3D.ResetGeom.ResetParams Anderson3D.GapLoc Anderson3D.VarStep
open AndersonTools

noncomputable section

/-- **All iterates of an approximate reset iteration stay near the root.** -/
theorem iterate_all (C_L C_Q C₁ r_max : ℝ) (hCQ : 0 ≤ C_Q) (hC₁ : 0 < C₁) (hr : 0 < r_max) :
    ∃ κ t₀ : ℝ, 0 < κ ∧ 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Φ Φhat : (Ω → ℂ) → (Ω → ℂ)) (r_star : Ω → ℂ)
        (Lm : Matrix Ω Ω ℂ),
        (∀ j ≤ ⌈C₁ * Real.log (2 / t)⌉₊, ∀ v : Ω → ℂ, ‖(Lm ^ j) *ᵥ v‖ ≤ C_L * ‖v‖) →
        (∀ v : Ω → ℂ, ‖(Lm ^ ⌈C₁ * Real.log (2 / t)⌉₊) *ᵥ v‖ ≤ t ^ 1 * ‖v‖) →
        (∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φ (r_star + e) - r_star - Lm *ᵥ e‖ ≤ C_Q * ‖e‖ ^ 2) →
        (∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φhat (r_star + e) - Φ (r_star + e)‖ ≤ t ^ (5500 : ℕ)) →
        ∀ r_init : Ω → ℂ, ‖r_init - r_star‖ ≤ κ / Real.log (2 / t) →
          ∀ k, ‖(Φhat^[k]) r_init - r_star‖ ≤ r_max := by
  have hC1 : 1 ≤ max C_L 1 := le_max_right _ _
  have hCL : C_L ≤ max C_L 1 := le_max_left _ _
  generalize max C_L 1 = C at hC1 hCL
  have hC0 : 0 < C := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = C₁ + 2 := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = 64 * C ^ 3 * (C_Q + 1) * A := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨F, hF⟩ : ∃ F, F = C * (2 * A) * (8 * C_Q * C ^ 2 * (2 * A) ^ 2 + 1) := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hF]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min 1 (min (r_max / (8 * C)) (1 / D)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by rw [hκ]; exact min_le_left _ _
  have hκr : κ * (8 * C) ≤ r_max := by
    rw [← le_div_iff₀ (by positivity), hκ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hκD : κ * D ≤ 1 := by
    rw [← le_div_iff₀ hD0, hκ]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, min (1 / 4) (min (κ / (4 * A)) (1 / (4 * F))), hκ0, by positivity, min_le_left _ _, ?_⟩
  intro t ht htt Ω _ _ Φ Φhat r_star Lm hLj hLm htaylor happrox r_init hinit
  simp only [le_min_iff] at htt
  obtain ⟨ht4, htκ, htF⟩ := htt
  rw [le_div_iff₀ (by positivity)] at htκ htF
  have ht1 : t ≤ 1 := by linarith
  have hℓ1 := log_two_div_ge ht ht1
  have hε0 : 0 < t ^ (5500 : ℕ) := pow_pos ht _
  have hq0 : 0 < t ^ (5000 : ℕ) := pow_pos ht _
  have hεq := pow_split ht ht1 5000 5500 (by norm_num)
  have hqt : t ^ (5000 : ℕ) ≤ t * t := by
    have := pow_split ht ht1 0 5000 (by norm_num); rwa [pow_zero, mul_one] at this
  have hmℓ : (⌈C₁ * Real.log (2 / t)⌉₊ : ℝ) ≤ A * Real.log (2 / t) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ C₁ * Real.log (2 / t) by positivity)).le
    rw [hA]; linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := reset_numbers hC1 hCQ hA2 hD hκ0 hκ1 hκD hF ht ht1 htκ htF hℓ1
    (mul_log_two_div_le ht) (Nat.cast_nonneg _) hmℓ hε0 hq0 hεq hqt
  have hb0 : 0 < κ / Real.log (2 / t) := by positivity
  have hm : 0 < ⌈C₁ * Real.log (2 / t)⌉₊ := Nat.ceil_pos.2 (mul_pos hC₁ (by linarith))
  generalize t ^ (5500 : ℕ) = ε at hε0 h1 h4 happrox
  generalize κ / Real.log (2 / t) = b₀ at hb0 hinit h1 h2 h3 h5
  generalize ⌈C₁ * Real.log (2 / t)⌉₊ = m at hLj hLm h1 h3 h4 hm
  have hLj' : ∀ j ≤ m, ∀ v : Ω → ℂ, ‖(Lm ^ j) *ᵥ v‖ ≤ C * ‖v‖ := fun j hj v =>
    (hLj j hj v).trans (mul_le_mul_of_nonneg_right hCL (norm_nonneg _))
  have hrb : 4 * C * b₀ ≤ r_max := by nlinarith
  -- a whole block brings the ball of radius `b₀` into itself
  have hstep : ∀ x : Ω → ℂ, ‖x - r_star‖ ≤ b₀ → ‖(Φhat^[m]) x - r_star‖ ≤ b₀ := fun x hx => by
    have h6 := block_step hC1 hCQ hε0.le (by rw [pow_one]; exact ht4) hb0.le h1 hrb h3 Φ Φhat r_star Lm hLj' hLm
      htaylor happrox x hx
    linarith
  have hbl : ∀ j, ‖(Φhat^[j * m]) r_init - r_star‖ ≤ b₀ := fun j => by
    induction j with
    | zero => rw [Nat.zero_mul]; exact hinit
    | succ j ih => rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Function.iterate_add_apply]; exact hstep _ ih
  intro k
  have h7 : k = k % m + k / m * m := by rw [Nat.mul_comm]; exact (Nat.mod_add_div k m).symm
  rw [h7, Function.iterate_add_apply]
  exact (DiffuEx.block_mid hC1 hCQ hε0.le hb0.le h1 hrb h3 Φ Φhat r_star Lm hLj' htaylor happrox _ (hbl _)
    (Nat.mod_lt k hm).le).trans hrb

/-- **One box half-step against the exact one**, for cuts whose number of levels belongs to a smaller lower bound `c' ≤ c_r` of the
damping (there are more levels then). Same proof as `GapLoc.reset_step_t5500`, which is the case `c' = c_r`. -/
theorem reset_step_low (c_r M_A M_a M_r C_met : ℝ) (hc : 0 < c_r) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a)
    (hMr : 0 ≤ M_r) (hC : 0 ≤ C_met) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧ ∀ (c' : ℝ) (_ : 0 < c') (_ : c' ≤ c_r) (kf : Factor) (L : ℕ) [NeZero L] (_ : 3 ≤ L) (S st : GlobalStageState L)
      (ht : 0 < S.t) (hℓ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (hTT : IsUnit (termBlockReal S).det),
      S.t ≤ t₀ → EnvEq S st →
      4 * (Nat.ceil (2 * (C_met * S.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < L →
      (∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - C_met * S.t ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist L S.terminalSet x z) →
      (∀ i ∈ S.activeSet, c_r ≤ (S.site i).rExact.im) → (∀ i ∈ S.activeSet, ‖(S.site i).rExact‖ ≤ M_r) →
      (∀ i ∈ S.activeSet, |(S.site i).a| ≤ M_a) →
      (∀ i ∈ S.activeSet, (S.site i).kind ≠ .coupled → (S.site i).ℓ ≤ M_A) →
      (∀ i ∈ S.activeSet, ‖(st.site i).rStored - (S.site i).rExact‖ ≤ c_r / 2) →
      ∀ x (hx : x ∈ S.activeSet), Replay.sameCell (oneCuts kf c' st x) S.E st.E →
        S.E ∉ oneCuts kf c' st x → st.E ∉ oneCuts kf c' st x →
        ∀ w : {i // i ∈ S.activeSet} → ℂ, (∀ i, ‖w i - (S.site i.1).rExact‖ ≤ c_r / 2) →
          ‖resetBoxMap (resetBall S.t) st (extR S w fun i => (st.site i).rStored) x -
            (stageResetParams S ht hℓ hTT).halfStepPhi w ⟨x, hx⟩‖ ≤ S.t ^ (5500 : ℕ) := by
  obtain ⟨M_1, hM1⟩ : ∃ M_1, M_1 = 1 + 2 * M_a * (M_r + c_r / 2) + (M_r + c_r / 2) ^ 2 + M_A := ⟨_, rfl⟩
  have hM10 : 0 ≤ M_1 := by rw [hM1]; positivity
  obtain ⟨t₀, ht₀, ht₀5, H⟩ := reset_err c_r C_met M_1 hc hC
  refine ⟨t₀, ht₀, ht₀5, ?_⟩
  intro c' hc0 hc' kf L _ hL3 S st ht hℓ hTT htt henv hL hmet him hrM haM hℓM hst x hx hs hE he w hw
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
    (ρ := (resetRad S.t : ℝ) + 1) (δ := S.t ^ (6000 : ℕ)) (v₀ := c_r) (K := resetK c' S.t) hL hb0
    (by positivity) g1 (by positivity) (pow_le_one₀ ht.le ht1) g2 g3 hmet (pow_pos ht _)
    ((div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left (by linarith) ht.le)).trans (resetK_spec ht)) hc.le (resetBall S.t x) (fun i => (st.site i).rStored)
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

/-- **All levels of the stored reset stay near the root**, at the sites which the last level at `y` reads. -/
theorem storedReset_mid (c_r A_min M_G M_A M_a M_r ρ C_met : ℝ) (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hCmet : 0 ≤ C_met) :
    ∃ κ t₀ : ℝ, 0 < κ ∧ 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧
      ∀ (C₁ c' : ℝ) (_ : 0 < c') (_ : c' ≤ c_r) (kf : Factor) (L : ℕ) [NeZero L] (_ : 3 ≤ L) (S st : GlobalStageState L) (_ : 0 < S.t)
        (_ : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ) (_ : IsUnit (termBlockReal S).det),
        S.t ≤ t₀ → ResetCoords S c_r A_min M_G M_A M_a M_r ρ →
        (∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - C_met * S.t ^ (-(103 / 100 : ℝ)) ≤
          collapsedDist L S.terminalSet x z) →
        4 * (Nat.ceil (2 * (C_met * S.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < L →
        (∀ i ∈ S.activeSet, S.siteU i = 0) → EnvEq S st →
        (∀ i ∈ S.activeSet, ‖(st.site i).rStored - (S.site i).rExact‖ ≤ κ / Real.log (2 / S.t)) →
        ∀ y : Torus3D L, Replay.sameCell (resetCuts kf C₁ c' st y) S.E st.E →
          S.E ∉ resetCuts kf C₁ c' st y → st.E ∉ resetCuts kf C₁ c' st y →
          ∀ (k : ℕ), ∀ x ∈ S.activeSet, torusL1Dist L y x + k * resetRad S.t ≤ resetDepth C₁ S.t * resetRad S.t →
            ‖storedReset (resetBall S.t) k st x - (S.site x).rExact‖ ≤ c_r / 2 := by
  classical
  obtain ⟨C_L, D₀, t₁', hCL, hD₀, ht₁', ht₁1', H1'⟩ :=
    reset_power_bounds c_r A_min M_G M_A M_r ρ C_met hcr hAmin hMA hMr hρ0 hρ1 2
  obtain ⟨t₁, h₁⟩ : ∃ t₁, t₁ = min t₁' (1 / (C_L + 1)) := ⟨_, rfl⟩
  have ht₁ : 0 < t₁ := by rw [h₁]; positivity
  have ht₁1 : t₁ ≤ 1 := by rw [h₁]; exact (min_le_left _ _).trans ht₁1'
  have hRF := rowC_nonneg (M_G := M_G) hcr hAmin hMA hMr
  obtain ⟨κ, t₂, hκ, ht₂, ht₂4, H2⟩ := iterate_all C_L
    (quadPhi 1 c_r A_min M_G M_A M_a M_r (rowC c_r A_min M_G M_A M_r)) D₀ (c_r / 2)
    (quadPhi_nonneg zero_le_one hcr hAmin hMG hMA hMa hMr hRF) hD₀ (by positivity)
  obtain ⟨t₃, ht₃, ht₃5, H3⟩ := reset_step_low c_r M_A M_a M_r C_met hcr hMA hMa hMr hCmet
  refine ⟨min κ (c_r / 2), min t₁ (min t₂ t₃), by positivity, by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans ht₃5), ?_⟩
  intro C₁ c' hc0 hc' kf L _ hL3 S st ht hℓ hTT htt hco hmet hL hU henv hst y hs hE he k x hx hkx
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
  have H3' := H3 c' hc0 hc' kf L hL3 S st ht hℓ hTT htt3 henv hL hmet hco.hr_im hco.hr_hi hco.ha_hi (fun i hi hk => by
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
      le_rfl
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
      have hsub : oneCuts kf c' st i.1 ⊆ resetCuts kf C₁ c' st y :=
        Finset.subset_biUnion_of_mem (oneCuts kf c' st) (mem_l1B.2 (by rw [henv.t, ← hR]; exact hd))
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
    r₀ k x (by rw [hR]; exact_mod_cast hkx)
  have hval : storedReset (resetBall S.t) k st x = (Φhat^[k] fun i => r₀ i.1) ⟨x, hx⟩ := by
    rw [← hext1 (Φhat^[k] fun i => r₀ i.1) x hx, hit, hag, hF, hr₀]; rfl
  have hfin := (norm_le_pi_norm _ (⟨x, hx⟩ : {i // i ∈ S.activeSet})).trans (hmain k)
  rw [Pi.sub_apply, hr] at hfin
  rw [hval]; exact hfin

lemma im_ge_half {q r : ℂ} {c : ℝ} (h : ‖q - r‖ ≤ c / 2) (hr : c ≤ r.im) : c / 2 ≤ q.im := by
  have h1 := (Complex.abs_im_le_norm (q - r)).trans h
  rw [Complex.sub_im, abs_le] at h1
  linarith [h1.1]

end

end Anderson3D.PrefixReset
