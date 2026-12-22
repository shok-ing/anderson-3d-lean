import Anderson3D.AugRunEstep
import Anderson3D.AugRunKsum

/-!
# The weights and the energy form along the finished run

For the records `r_n = recOf (state n)` of the run, `x_n = clock n ^ rateExp`, and one natural number `N`:

* `FinPstep N k`: `|p_{n+1} - p_n| ≤ N x_n p_n` at the sites active at stage `n + 1`, at every stage.
* `FinAffine N k`: for neutral charges `f` of stage `n + 1` the inverse form is
  `(1 ± N x_n) (q X_n(f) + (1 - q) ∑ |f|² / p_n²)`, for all stages with `clock n ≤ 1 / (N + 1)`.
* `exists_finPstep`, `exists_finAffine`: both hold for all large `N`, for **every** choice of the constants `k`.
* **`exists_kerEnerRows`**: `exists_fullRows` with `FinKer`, `FinPstep`, `FinAffine` for the same constants.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Multiscale
open Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0 Anderson3D.GapCForm
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-- **The weights through one stage** of the run, with one number `N`. -/
def FinPstep (N : ℕ) (k : Consts3 ha hab hb) : Prop :=
  ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m),
    ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      let r := recOf ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E)
      let r' := recOf ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E)
      ∀ x ∈ r'.D, |r'.p x - r.p x| ≤ N * z.H.clock n ^ rateExp * r.p x

/-- **The energy comparison through one stage** of the run, with one number `N`. -/
def FinAffine (N : ℕ) (k : Consts3 ha hab hb) : Prop :=
  ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m),
    z.H.clock n ≤ 1 / ((N : ℝ) + 1) →
    ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      let r := recOf ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E)
      let r' := recOf ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E)
      ∀ f, r'.Neutral f →
        let Y := z.P.q * r.inv (z.H.clock n) f + (1 - z.P.q) * ∑ x, ‖f x‖ ^ 2 / r.p x ^ 2
        (1 - N * z.H.clock n ^ rateExp) * Y ≤ r'.inv (z.H.clock (n + 1)) f ∧
          r'.inv (z.H.clock (n + 1)) f ≤ (1 + N * z.H.clock n ^ rateExp) * Y

/-- The inverse form of the record of a legal state. -/
lemma legal_inv {z : Hz k} {η : Torus3D z.H.L → Bool} {st : GlobalStageState z.H.L}
    (hleg : LegalStageBoundary z.P z.H η st) {t : ℝ} (ht : st.t = t) {f : Torus3D z.H.L → ℂ}
    (hf : ∀ x, x ∉ st.activeSet → f x = 0) : (recOf st).inv t f = invF st f := by
  subst ht
  exact recOf_inv st (hleg.t_eq ▸ z.H.clock_pos _)
    (fun i hi => norm_pos_iff.1 (z.P.hcA_pos.trans_le (hleg.A_bounds i hi).1)) hf

/-- The affine expression in the notation of the records. -/
lemma affY_rec {z : Hz k} {η : Torus3D z.H.L → Bool} {st : GlobalStageState z.H.L}
    (hleg : LegalStageBoundary z.P z.H η st) {t : ℝ} (ht : st.t = t) {f : Torus3D z.H.L → ℂ}
    (hf : ∀ x, x ∉ st.activeSet → f x = 0) : affY z.P.q z.P.w st f =
      z.P.q * (recOf st).inv t f + (1 - z.P.q) * ∑ x, ‖f x‖ ^ 2 / (recOf st).p x ^ 2 := by
  have hw : z.P.w = 1 - z.P.q := by linarith [z.P.hwq]
  have h : ∑ x, (st.siteP x)⁻¹ ^ 2 * ‖f x‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 / (recOf st).p x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by
      by_cases hx : x ∈ st.activeSet
      · rw [recOf_p st hx, inv_pow, div_eq_mul_inv, mul_comm]
      · rw [hf x hx, norm_zero]; ring
  unfold affY
  rw [legal_inv hleg ht hf, hw, h]

/-- **`FinPstep` for every choice of the constants.** -/
theorem exists_finPstep (k : Consts3 ha hab hb) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → FinPstep N k := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (pstepK k)
  refine ⟨N₀, fun N hN => ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn E hE hc
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  obtain ⟨g1, g2⟩ := V.p_step L h1 h2 h3 h4 hE
  intro r r' x hx
  have e1 : r'.p x = _ := recOf_p _ hx
  have e2 : r.p x = _ := recOf_p _ (g1 hx)
  rw [e1, e2]
  refine (g2 x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hN₀.trans (by exact_mod_cast hN)) (errClk_nn z n)) ?_)
  have hl := (V.in_legal hE).1
  exact div_nonneg (z.P.hcr_pos.le.trans (hl.r_bounds x (g1 hx)).1) (norm_nonneg _)

lemma FinPstep.mono {N N' : ℕ} (hN : FinPstep N k) (h : N ≤ N') : FinPstep N' k := by
  intro z T L h1 h2 h3 h4 h5 G ω n hn E hE hc
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  have g1 := (V.p_step L h1 h2 h3 h4 hE).1
  intro r r' x hx
  have e2 : r.p x = _ := recOf_p _ (g1 hx)
  have hp : 0 ≤ r.p x := by
    rw [e2]
    exact div_nonneg (z.P.hcr_pos.le.trans ((V.in_legal hE).1.r_bounds x (g1 hx)).1) (norm_nonneg _)
  exact (hN z T L h1 h2 h3 h4 h5 G ω n hn E hE hc x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (errClk_nn z n)) hp)

lemma FinAffine.mono {N N' : ℕ} (hN : FinAffine N k) (h : N ≤ N') : FinAffine N' k := by
  have hNN : (N : ℝ) ≤ N' := by exact_mod_cast h
  intro z T L h1 h2 h3 h4 h5 G ω n hn hclk E hE hc
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  have g1 := (V.p_step L h1 h2 h3 h4 hE).1
  obtain ⟨l0, ht0⟩ := V.in_legal hE
  intro r r' f hf Y
  have hf2 : ∀ x, x ∉ ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).activeSet → f x = 0 :=
    fun x hx => hf.1 x fun h => hx (g1 h)
  have e2 : _ = Y := affY_rec l0 ht0 hf2
  have hY : 0 ≤ Y := by
    rw [← e2]
    exact add_nonneg (mul_nonneg z.P.hq0.le (invF_nonneg l0 hf2 hf.2)) (mul_nonneg z.P.hw_pos.le
      (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have q : Cmp (N * errClk z n) Y (r'.inv (z.H.clock (n + 1)) f) :=
    hN z T L h1 h2 h3 h4 h5 G ω n hn
      (hclk.trans (one_div_le_one_div_of_le (by positivity) (by linarith))) E hE hc f hf
  exact q.mono (mul_le_mul_of_nonneg_right hNN (errClk_nn z n)) hY

lemma rpow_small {K : ℝ} (hK : 0 ≤ K) : ∃ t₂ : ℝ, 0 < t₂ ∧ ∀ t : ℝ, 0 < t → t ≤ t₂ → K * t ^ rateExp ≤ 1 := by
  have hr : 0 < rateExp := by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num
  refine ⟨(1 / (K + 1)) ^ rateExp⁻¹, Real.rpow_pos_of_pos (by positivity) _, fun t ht h => ?_⟩
  have h1 := Real.rpow_le_rpow ht.le h hr.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr.ne', Real.rpow_one] at h1
  refine (mul_le_mul_of_nonneg_left h1 hK).trans ?_
  rw [mul_one_div, div_le_one (by positivity)]; linarith

/-- **`FinAffine` for every choice of the constants.** -/
theorem exists_finAffine (k : Consts3 ha hab hb) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → FinAffine N k := by
  have hCo : 0 ≤ GapBIn.cOut (refP k) k.C₅ := le_max_of_le_right (by positivity)
  obtain ⟨Cc, hCc, t₁, ht₁, hcom⟩ := commitEps_le (P := refP k) (C_H := GapCForm.rowC (GapBIn.cOut (refP k) k.C₅))
    (by have := GapCRow.locC_nonneg hCo; unfold GapCForm.rowC; positivity)
  have hK : ComOK k Cc t₁ := ⟨hCc, hcom⟩
  have hT : 0 < comT k Cc t₁ := by
    have := (refP k).hcr_pos
    unfold comT; positivity
  have hA : 0 ≤ affK k Cc := by
    have c1 : 0 < (refP k).c_r := (refP k).hcr_pos
    have c2 : 0 < (refP k).c_A := (refP k).hcA_pos
    have h1 := resetE_nonneg (refP k)
    have h2 := sitC_nonneg k
    have h3 := logK_nonneg k
    have h4 := k.hC_e
    unfold affK; positivity
  obtain ⟨t₂, ht₂, hsm⟩ := rpow_small hA
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (2 * affK k Cc) (max (comT k Cc t₁)⁻¹ t₂⁻¹))
  refine ⟨N₀, fun N hN => ?_⟩
  have hN' : max (2 * affK k Cc) (max (comT k Cc t₁)⁻¹ t₂⁻¹) ≤ N := hN₀.trans (by exact_mod_cast hN)
  have n1 : 2 * affK k Cc ≤ N := (le_max_left _ _).trans hN'
  have n2 : (comT k Cc t₁)⁻¹ ≤ (N : ℝ) + 1 := by
    linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hN']
  have n3 : t₂⁻¹ ≤ (N : ℝ) + 1 := by linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hN']
  intro z T L h1 h2 h3 h4 h5 G ω n hn hclk E hE hc
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  have c1 : z.H.clock (n + 1) ≤ comT k Cc t₁ := by
    refine ((clock_succ_le z.H n).trans hclk).trans ?_
    rw [one_div]; exact inv_le_of_inv_le₀ hT n2
  have c2 : affK k Cc * errClk z n ≤ 1 := hsm _ (z.H.clock_pos n) (hclk.trans (by
    rw [one_div]; exact inv_le_of_inv_le₀ ht₂ n3))
  obtain ⟨g1, -⟩ := V.p_step L h1 h2 h3 h4 hE
  obtain ⟨l0, ht0⟩ := V.in_legal hE
  have ht1 := (V.close_all L h1 h2 h3 h4 hE).1
  intro r r' f hf Y
  have hf1 : ∀ x, x ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E).activeSet → f x = 0 := hf.1
  have hf2 : ∀ x, x ∉ ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).activeSet → f x = 0 :=
    fun x hx => hf1 x fun h => hx (g1 h)
  have q := V.energy hK L h1 h2 h3 h4 hE c1 c2 hf1 hf.2
  have e1 : r'.inv (z.H.clock (n + 1)) f = _ := legal_inv V.legal ht1 hf1
  have e2 : _ = Y := affY_rec l0 ht0 hf2
  rw [e1, ← e2]
  refine q.mono ?_ ?_
  · exact mul_le_mul_of_nonneg_right n1 (errClk_nn z n)
  · exact add_nonneg (mul_nonneg z.P.hq0.le (invF_nonneg l0 hf2 hf.2)) (mul_nonneg z.P.hw_pos.le
      (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- **One choice of constants for all properties of the finished run**, as `exists_fullRows`, with the kernel of squares,
the weights and the energy comparison. `N₀` is chosen after `c`. -/
theorem exists_kerEnerRows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ Ct : ℝ → ℝ, (∀ q, 1 ≤ Ct q) ∧ ∀ {q₁ τ : ℝ}, q₁ < 1 → 0 < τ →
      ∀ (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop), (∀ q x y z w, 0 < ℓ q x y z w) →
        (∀ q x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex q x y z w t) →
        ∃ c : Consts4 ha hab hb, q₁ ≤ c.k.q ∧ c.k.Cin = 2 * stage0Csp ∧ c.C_pre = cPre4 a b 1 (2 * stage0Csp) ∧
          (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
            ∀ s, Ex c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) ∧
          (ViolRows c ∧ FinR2 c.k ∧ FinR8 c.k ∧ FinR9 c.k ∧ FinStored c ∧ FinTail (Ct c.k.q) c.k ∧ FinExact c.k) ∧
          ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → FinKer N c.k ∧ FinPstep N c.k ∧ FinAffine N c.k := by
  have key : ∀ q : ℝ, ∃ (ℓ₀ : ℝ) (Ex₀ : ℝ → Prop), 0 < ℓ₀ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex₀ t) ∧
      ∀ (_ : 3 / 4 < q) (_ : q < 1) (k : Consts3 ha hab hb), k.q = q → k.Cin = 2 * stage0Csp →
        (∀ z : Hz k, z.H.lam ≤ ℓ₀ ∧ ∀ s, Ex₀ (z.H.clock s)) → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → FinKer N k := fun q => by
    by_cases h : 3 / 4 < q ∧ q < 1
    · obtain ⟨ℓ₀, Ex₀, p1, p2, p3⟩ := exists_finKer ha hab hb q h.1 h.2 (mul_nonneg zero_le_two stage0Csp_nn) le_rfl
      exact ⟨ℓ₀, Ex₀, p1, p2, fun _ _ => p3⟩
    · exact ⟨1, fun _ => True, one_pos, Filter.Eventually.of_forall fun _ => trivial, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ℓ₀ Ex₀ p1 p2 p3 using key
  obtain ⟨Ct, hCt, H⟩ := exists_fullRows ha hab hb
  refine ⟨Ct, hCt, fun {q₁ τ} hq₁ hτ ℓ Ex hℓ hEx => ?_⟩
  obtain ⟨c, c1, c2, c3, c4, R⟩ := H hq₁ hτ (fun q x y z w => min (ℓ₀ q) (ℓ q x y z w))
    (fun q x y z w t => Ex₀ q t ∧ Ex q x y z w t) (fun q x y z w => lt_min (p1 q) (hℓ q x y z w))
    fun q x y z w => (p2 q).and (hEx q x y z w)
  obtain ⟨N₁, g1⟩ := p3 c.k.q c.k.hq_lo c.k.hq_lt1 c.k rfl c2 fun z =>
    ⟨(c4 z).1.trans (min_le_left _ _), fun s => ((c4 z).2.2 s).1⟩
  obtain ⟨N₂, g2⟩ := exists_finPstep c.k
  obtain ⟨N₃, g3⟩ := exists_finAffine c.k
  refine ⟨c, c1, c2, c3, fun z => ⟨(c4 z).1.trans (min_le_right _ _), (c4 z).2.1, fun s => ((c4 z).2.2 s).2⟩, R,
    max N₁ (max N₂ N₃), fun N hN => ⟨g1 N ((le_max_left _ _).trans hN),
      g2 N (((le_max_left _ _).trans (le_max_right _ _)).trans hN),
      g3 N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)⟩⟩

end

end Anderson3D.AugSweep
