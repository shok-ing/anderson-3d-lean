import Anderson3D.Buf0Budget
import Anderson3D.GapALegalSweep

/-!
# The `κ⁻¹` clause for coupled sites

A coupled slot update replaces `r` by `r / (1 - Δ r)` with `|Δ| ≤ 2 λ` at EVERY stage, so the box on
`r` alone cannot be propagated with summable increments. The invariant
 is `κ = a + r⁻¹`, unchanged by coupled updates and moved only by resets.

* `coreR a r = (a + r⁻¹)⁻¹` and `CoreAt c C st`: on coupled active sites `c ≤ Im κ⁻¹`, `‖κ⁻¹‖ ≤ C`.
* `r_near_core`: `‖r - κ⁻¹‖ ≤ 2 λ C²`; `coreR_reset`: a reset by `z` moves `κ⁻¹` by at most `4 ‖z‖`.
* `SweepOutcomeK`: per-step facts for a `SweepOutcome` (coupled: `κ` unchanged; auxiliary: `r`
  unchanged or a conversion within `δ`). It REPLACES `GapALegal.SweepOutcomeR`.
* `r_pre_of_core`: REPLACES `GapALegal.r_pre_of_outcome`. It returns every post-sweep `r` to the
  stage-`s` box of the buffers, and the `κ⁻¹` box of the post-sweep state with unchanged constants.
* `CoreMain`, `CoreMid`: the summable `κ⁻¹` buffers, strictly inside the `r` boxes of every stage.
* `core_sweep`, `core_commit`: one-stage propagation; `hbuf0_core`: the clause at stage `0`.
-/

namespace Anderson3D.Buf0

open Anderson3D Anderson3D.StageState Anderson3D.GapALegal Anderson3D.GapCLegal
open Anderson3D.Stage0Discharge Anderson3D.SweepReset AndersonTools

noncomputable section

/-! ## 1. Algebra of `κ⁻¹` -/

/-- `κ⁻¹ = (a + r⁻¹)⁻¹`. -/
def coreR (a : ℝ) (r : ℂ) : ℂ := ((a : ℂ) + r⁻¹)⁻¹

lemma coreR_eq {a : ℝ} {r : ℂ} (hr : r ≠ 0) : coreR a r = r / (1 + (a : ℂ) * r) := by
  unfold coreR
  rw [show (a : ℂ) + r⁻¹ = (1 + (a : ℂ) * r) / r by field_simp; ring, inv_div]

@[simp] lemma coreR_zero (r : ℂ) : coreR 0 r = r := by simp [coreR]

lemma half_le_one_add {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 + w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-w)
  rw [norm_neg, norm_one, sub_neg_eq_add] at h; linarith

lemma norm_real_mul_le {a lam C : ℝ} {x : ℂ} (ha : |a| ≤ lam) (hx : ‖x‖ ≤ C) (h : lam * C ≤ 1 / 2) :
    ‖(a : ℂ) * x‖ ≤ 1 / 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul ha hx (norm_nonneg _) ((abs_nonneg _).trans ha)).trans h

/-- **`r` stays within `2 λ C²` of `κ⁻¹`.** -/
theorem r_near_core {a lam c C : ℝ} {r : ℂ} (hc : 0 < c) (h1 : c ≤ (coreR a r).im)
    (h2 : ‖coreR a r‖ ≤ C) (ha : |a| ≤ lam) (hlC : lam * C ≤ 1 / 2) :
    ‖r - coreR a r‖ ≤ 2 * lam * C ^ 2 := by
  set x := coreR a r with hx
  have hx0 : x ≠ 0 := by
    intro h; rw [h, Complex.zero_im] at h1; linarith
  have hr : r⁻¹ = x⁻¹ - (a : ℂ) := by rw [hx, coreR, inv_inv]; ring
  have hn : 1 / 2 ≤ ‖1 - (a : ℂ) * x‖ := by
    have h := half_le_one_add (w := -((a : ℂ) * x))
      (by rw [norm_neg]; exact norm_real_mul_le ha h2 hlC)
    rwa [← sub_eq_add_neg] at h
  have hn0 : 1 - (a : ℂ) * x ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; norm_num at hn
  have hr2 : r = x / (1 - (a : ℂ) * x) := by
    rw [← inv_inv r, hr, show x⁻¹ - (a : ℂ) = (1 - (a : ℂ) * x) / x by field_simp, inv_div]
  have hdiff : r - x = (a : ℂ) * x ^ 2 / (1 - (a : ℂ) * x) := by
    rw [eq_div_iff hn0, sub_mul, hr2, div_mul_cancel₀ _ hn0]; ring
  have hlam : 0 ≤ lam := (abs_nonneg _).trans ha
  have hnum : ‖(a : ℂ) * x ^ 2‖ ≤ lam * C ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity) hlam
  rw [hdiff, norm_div, div_le_iff₀ (by linarith)]
  have hpos : 0 ≤ lam * C ^ 2 := by positivity
  nlinarith

/-- **A reset by `z` moves `κ⁻¹` by at most `4 ‖z‖`.** -/
theorem coreR_reset {a lam C : ℝ} {r z : ℂ} (hr : r ≠ 0) (hrz : r + z ≠ 0) (ha : |a| ≤ lam)
    (h1 : ‖r‖ ≤ C) (h2 : ‖r + z‖ ≤ C) (hlC : lam * C ≤ 1 / 2) :
    ‖coreR a (r + z) - coreR a r‖ ≤ 4 * ‖z‖ := by
  have hn1 := half_le_one_add (norm_real_mul_le ha h1 hlC)
  have hn2 := half_le_one_add (norm_real_mul_le ha h2 hlC)
  have h10 : 1 + (a : ℂ) * r ≠ 0 := by intro h; rw [h, norm_zero] at hn1; norm_num at hn1
  have h20 : 1 + (a : ℂ) * (r + z) ≠ 0 := by intro h; rw [h, norm_zero] at hn2; norm_num at hn2
  have hd : coreR a (r + z) - coreR a r = z / ((1 + (a : ℂ) * (r + z)) * (1 + (a : ℂ) * r)) := by
    rw [coreR_eq hr, coreR_eq hrz, div_sub_div _ _ h20 h10]; congr 1; ring
  have hprod : 1 / 4 ≤ ‖1 + (a : ℂ) * (r + z)‖ * ‖1 + (a : ℂ) * r‖ := by nlinarith
  rw [hd, norm_div, norm_mul, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg z]

/-- Moving a point by `ε` widens its box by `ε`. -/
lemma box_shift {x y : ℂ} {c C ε : ℝ} (h1 : c ≤ x.im) (h2 : ‖x‖ ≤ C) (h : ‖y - x‖ ≤ ε) :
    c - ε ≤ y.im ∧ y.im ≤ C + ε ∧ ‖y‖ ≤ C + ε := by
  have h3 := Complex.abs_im_le_norm (y - x)
  rw [Complex.sub_im] at h3
  have h4 := neg_abs_le (y.im - x.im)
  have h5 : ‖y‖ ≤ C + ε := by
    have := norm_add_le x (y - x); rw [add_sub_cancel] at this; linarith
  exact ⟨by linarith, (le_abs_self _).trans ((Complex.abs_im_le_norm y).trans h5), h5⟩

/-- **The coupled slot update leaves `κ` unchanged.** -/
theorem coreR_coupledSlotUpdate (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) (sd : SiteData)
    (b f : Bool) (hr : sd.rExact ≠ 0) :
    coreR (OrdinaryTile.coupledSlotUpdate P H s sd b f).1.a
        (OrdinaryTile.coupledSlotUpdate P H s sd b f).1.rExact = coreR sd.a sd.rExact := by
  simp only [OrdinaryTile.coupledSlotUpdate, coreR]
  congr 1
  rw [inv_div, sub_div, mul_div_assoc, div_self hr, one_div]
  push_cast; ring

lemma norm_A_coupled_sub_one_le (a t : ℝ) (r : ℂ) (ht : 0 ≤ t) :
    ‖Replay.A_coupled a t r - 1‖ ≤ 2 * |a| * ‖r‖ + t * ‖r‖ ^ 2 := by
  have h : Replay.A_coupled a t r - 1 = 2 * (a : ℂ) * r - (t : ℂ) * r ^ 2 := by
    unfold Replay.A_coupled; ring
  rw [h]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht]; norm_num

/-- **Conversion moves `r` by at most `‖r̂‖ (2 |a| ‖r̂‖ + t ‖r̂‖²)`**, `r̂` the stored value. -/
theorem preconvertSite_r_le {t : ℝ} (ht : 0 < t) (sd : SiteData) (hk : sd.kind = .coupled) :
    ‖(OrdinaryTile.preconvertSite t sd).rExact - sd.rExact‖ ≤
      ‖sd.rStored‖ * (2 * |sd.a| * ‖sd.rStored‖ + t * ‖sd.rStored‖ ^ 2) := by
  set A := Replay.A_coupled sd.a t sd.rStored with hA
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have h1 : (OrdinaryTile.preconvertSite t sd).rExact - sd.rExact =
      ((‖A‖ ^ 2 * (sd.rStored / A).re - sd.rStored.re : ℝ) : ℂ) := by
    simp only [OrdinaryTile.preconvertSite, hk, ↓reduceIte, ← hA, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
    push_cast; ring
  have h2 : ‖A‖ ^ 2 * (sd.rStored / A).re = (sd.rStored * (starRingEnd ℂ) A).re := by
    by_cases hA0 : A = 0
    · simp [hA0]
    · have hn : ‖A‖ ^ 2 ≠ 0 := by positivity
      rw [Complex.div_re, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      field_simp; ring
  have h3 : (sd.rStored * (starRingEnd ℂ) A).re - sd.rStored.re =
      (sd.rStored * (starRingEnd ℂ) (A - 1)).re := by
    rw [map_sub, map_one, mul_sub, mul_one, Complex.sub_re]
  rw [h1, h2, h3, Complex.norm_real, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (norm_A_coupled_sub_one_le _ _ _ ht.le) (norm_nonneg _)

/-! ## 2. The clause -/

/-- **The `κ⁻¹` clause**: on coupled active sites `c ≤ Im κ⁻¹` and `‖κ⁻¹‖ ≤ C`. -/
def CoreAt {L : ℕ} [NeZero L] (c C : ℝ) (st : GlobalStageState L) : Prop :=
  ∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
    c ≤ (coreR (st.site i).a (st.site i).rExact).im ∧ ‖coreR (st.site i).a (st.site i).rExact‖ ≤ C

lemma CoreAt.mono {L : ℕ} [NeZero L] {c C c' C' : ℝ} {st : GlobalStageState L} (h : CoreAt c C st)
    (hc : c' ≤ c) (hC : C ≤ C') : CoreAt c' C' st := fun i hi hk =>
  ⟨hc.trans (h i hi hk).1, (h i hi hk).2.trans hC⟩

/-- `a² + t = λ²` with `t ≥ 0` gives `|a| ≤ λ`. -/
lemma abs_le_lam {P : ScaleParams} (H : HorizonConfig P) {a t : ℝ} (ht : 0 ≤ t)
    (h : a ^ 2 + t = Replay.lambdaSq P.σ P.q H.m) : |a| ≤ H.lam := by
  refine abs_le_of_sq_le_sq (by rw [H.lam_sq]; linarith) (Real.sqrt_nonneg _)

/-- The clause is kept by the terminal installation of the commit (survivors keep their data). -/
theorem CoreAt.commit {L : ℕ} [NeZero L] {c C : ℝ} {st : GlobalStageState L} (h : CoreAt c C st)
    (σ : ℝ) (η : Torus3D L → Bool) (V F : Finset (Torus3D L)) :
    CoreAt c C (StageTrans.applySimultaneousCommit st σ η V F) := by
  intro i hi hk
  obtain ⟨h1, -, h3, h4, -, h6, -⟩ := StageTrans.applySimultaneousCommit_site_surv st σ η V F hi
  rw [h4, h6]; exact h i h1 (h3 ▸ hk)

/-- **The clause after a reset** (first or second): the box widens by `4 θ`. -/
theorem CoreAt.reset {L : ℕ} [NeZero L] {c C lam c_r C_r θ : ℝ} {st : GlobalStageState L}
    (h : CoreAt c C st) (z rS : {i // i ∈ st.activeSet} → ℂ)
    (ha : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled → |(st.site i).a| ≤ lam)
    (hr : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im ∧ ‖(st.site i).rExact‖ ≤ C_r)
    (hz : ‖z‖ ≤ θ) (hθ : θ < c_r) (hlC : lam * (C_r + θ) ≤ 1 / 2) :
    CoreAt (c - 4 * θ) (C + 4 * θ)
      (updateActiveR st (fun i => (st.site i.1).rExact + z i) rS) := by
  intro i hi hk
  have hi' : i ∈ st.activeSet := hi
  have hk' : (st.site i).kind = .coupled := hk
  have hzi : ‖z ⟨i, hi'⟩‖ ≤ θ := (norm_le_pi_norm z _).trans hz
  obtain ⟨hr1, hr2⟩ := hr i hi'
  have hbox := box_shift (y := (st.site i).rExact + z ⟨i, hi'⟩) (ε := θ) hr1 hr2
    (by rw [add_sub_cancel_left]; exact hzi)
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hzi
  have hne : (st.site i).rExact ≠ 0 := by
    intro h0; rw [h0, Complex.zero_im] at hr1; linarith
  have hne2 : (st.site i).rExact + z ⟨i, hi'⟩ ≠ 0 := by
    intro h0; have := hbox.1; rw [h0, Complex.zero_im] at this; linarith
  have hd := coreR_reset hne hne2 (ha i hi' hk') (hr2.trans (le_add_of_nonneg_right hθ0))
    hbox.2.2 hlC
  obtain ⟨h1, h2⟩ := h i hi' hk'
  have hb := box_shift h1 h2 (hd.trans (mul_le_mul_of_nonneg_left hzi (by norm_num)))
  rw [updateActiveR_rExact st _ rS i hi']
  exact ⟨hb.1, hb.2.2⟩

/-! ## 3. The sweep: replacement of `SweepOutcomeR` and `r_pre_of_outcome` -/

/-- **Per-step facts replacing `GapALegal.SweepOutcomeR`.**
* a site coupled after a step has unchanged `κ⁻¹` (`coreR_coupledSlotUpdate`);
* a site auxiliary after a step was auxiliary with the same `r` (auxiliary updates fix `r`), or was
  coupled and its `r` moved by at most `δ` (conversion, `preconvertSite_r_le`). -/
structure SweepOutcomeK {P : ScaleParams} {H : HorizonConfig P} {B : StageBuffers P H}
    {η : Torus3D H.L → Bool} {s : ℕ} {st_in : GlobalStageState H.L}
    (O : SweepOutcome P H B η s st_in) (δ : ℝ) : Prop where
  hδ : 0 ≤ δ
  kappa_step : ∀ k < O.n, ∀ i, (O.states (k + 1) i).kind = .coupled →
    coreR (O.states (k + 1) i).a (O.states (k + 1) i).rExact =
      coreR (O.states k i).a (O.states k i).rExact
  aux_step : ∀ k < O.n, ∀ i, (O.states (k + 1) i).kind = .auxiliary →
    ((O.states k i).kind = .auxiliary ∧ (O.states (k + 1) i).rExact = (O.states k i).rExact) ∨
      ((O.states k i).kind = .coupled ∧
        ‖(O.states (k + 1) i).rExact - (O.states k i).rExact‖ ≤ δ)

/-- **Replacement of `r_pre_of_outcome`.** If the entering state has the stage-`s` buffers and the
`κ⁻¹` clause with `[c, C]` inside the `r` box by `2 λ C² + δ`, then after the sweep every active `r`
is in the SAME stage-`s` box (`hr_pre` with `c_r_pre = B.c_r s`, `C_r_pre = B.C_r s`), the `κ⁻¹`
clause holds with the SAME constants, and coupled reports satisfy `|a| ≤ λ`. No per-stage room is
used, however many stages have passed. -/
theorem r_pre_of_core {P : ScaleParams} {H : HorizonConfig P} {B : StageBuffers P H}
    {η : Torus3D H.L → Bool} {s : ℕ} {st_in : GlobalStageState H.L}
    (O : SweepOutcome P H B η s st_in) {δ c C : ℝ} (hK : SweepOutcomeK O δ)
    (hbuf : BufferedLegal P H B s η st_in) (hcore : CoreAt c C st_in) (hc : 0 < c)
    (hlC : H.lam * C ≤ 1 / 2) (hlo : B.c_r s + (2 * H.lam * C ^ 2 + δ) ≤ c)
    (hhi : C + (2 * H.lam * C ^ 2 + δ) ≤ B.C_r s)
    (st_sw : GlobalStageState H.L) (hsite : st_sw.site = O.states O.n) :
    (∀ i ∈ st_sw.activeSet, B.c_r s ≤ (st_sw.site i).rExact.im ∧
      (st_sw.site i).rExact.im ≤ B.C_r s ∧ ‖(st_sw.site i).rExact‖ ≤ B.C_r s) ∧
    CoreAt c C st_sw ∧
    (∀ i ∈ st_sw.activeSet, (st_sw.site i).kind = .coupled → |(st_sw.site i).a| ≤ H.lam) := by
  have hδ := hK.hδ
  -- the `r` box from the `κ⁻¹` box, with slack `δ`
  have fromCore : ∀ (a : ℝ) (r r' : ℂ), c ≤ (coreR a r).im → ‖coreR a r‖ ≤ C → |a| ≤ H.lam →
      ‖r' - r‖ ≤ δ → B.c_r s ≤ r'.im ∧ r'.im ≤ B.C_r s ∧ ‖r'‖ ≤ B.C_r s := by
    intro a r r' h1 h2 ha hr'
    have hd := r_near_core hc h1 h2 ha hlC
    have hd' : ‖r' - coreR a r‖ ≤ 2 * H.lam * C ^ 2 + δ := by
      have := norm_add_le (r' - r) (r - coreR a r); rw [sub_add_sub_cancel] at this; linarith
    obtain ⟨b1, b2, b3⟩ := box_shift h1 h2 hd'
    exact ⟨by linarith, b2.trans hhi, b3.trans hhi⟩
  have key : ∀ k ≤ O.n, ∀ i, (O.states k i).kind ≠ .terminal →
      (B.c_r s ≤ (O.states k i).rExact.im ∧ (O.states k i).rExact.im ≤ B.C_r s ∧
        ‖(O.states k i).rExact‖ ≤ B.C_r s) ∧
      ((O.states k i).kind = .coupled →
        (c ≤ (coreR (O.states k i).a (O.states k i).rExact).im ∧
          ‖coreR (O.states k i).a (O.states k i).rExact‖ ≤ C) ∧ |(O.states k i).a| ≤ H.lam) := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      rw [O.init] at hi ⊢
      have hact : i ∈ st_in.activeSet := by simp [GlobalStageState.activeSet, hi]
      refine ⟨hbuf.r_buf i hact, fun hk => ⟨hcore i hact hk, ?_⟩⟩
      exact abs_le_lam H (by rw [hbuf.legal.t_eq]; exact (H.clock_pos _).le)
        (hbuf.legal.coupled_cons i hact hk)
    | succ k ih =>
      intro hk i hi
      have hprev := ih (by omega) i (O.nonterm_prev hk hi)
      cases hkind : (O.states (k + 1) i).kind with
      | terminal => exact absurd hkind hi
      | coupled =>
        obtain ⟨hpk, hpa⟩ := O.coupled_step k hk i hkind
        obtain ⟨hcr, hal⟩ := hprev.2 hpk
        have ha' : |(O.states (k + 1) i).a| ≤ H.lam := by
          rcases hpa with h | h
          · rw [h]; exact hal
          · exact abs_le_lam H (H.clock_pos _).le h.1
        have hcr' := hcr
        rw [← hK.kappa_step k hk i hkind] at hcr'
        exact ⟨fromCore _ _ _ hcr'.1 hcr'.2 ha' (by rw [sub_self, norm_zero]; exact hδ),
          fun _ => ⟨hcr', ha'⟩⟩
      | auxiliary =>
        refine ⟨?_, fun h => absurd h (by simp)⟩
        rcases hK.aux_step k hk i hkind with ⟨-, h⟩ | ⟨hpk, h⟩
        · rw [h]; exact hprev.1
        · obtain ⟨hcr, hal⟩ := hprev.2 hpk
          exact fromCore _ _ _ hcr.1 hcr.2 hal h
  have hact : ∀ i ∈ st_sw.activeSet, (O.states O.n i).kind ≠ .terminal := by
    intro i hi
    simpa only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
      hsite] using hi
  refine ⟨fun i hi => ?_, fun i hi hk => ?_, fun i hi hk => ?_⟩
  · rw [hsite]; exact (key O.n le_rfl i (hact i hi)).1
  · rw [hsite] at hk ⊢; exact ((key O.n le_rfl i (hact i hi)).2 hk).1
  · rw [hsite] at hk ⊢; exact ((key O.n le_rfl i (hact i hi)).2 hk).2

/-! ## 4. Explicit summable buffers for the clause -/

/-- Fraction of the `κ⁻¹` buffers at half-step `n`: from `0` up to `τ / 2`, while the `r` boxes
start at fraction `τ`. -/
def coreFrac (π : Par) (n : ℕ) : ℝ := π.τ / 2 * (1 - π.ρ ^ n)

lemma coreFrac_nonneg (π : Par) (n : ℕ) : 0 ≤ coreFrac π n :=
  mul_nonneg (by linarith [π.hτ0]) (sub_nonneg.2 (pow_le_one₀ π.hρ0.le π.hρ1.le))

lemma coreFrac_le (π : Par) (n : ℕ) : coreFrac π n ≤ π.τ / 2 := by
  have h := mul_nonneg (by linarith [π.hτ0] : 0 ≤ π.τ / 2) (pow_nonneg π.hρ0.le n)
  unfold coreFrac; linarith

lemma coreFrac_sub (π : Par) (n : ℕ) :
    coreFrac π (n + 1) - coreFrac π n = π.τ / 2 * (1 - π.ρ) * π.ρ ^ n := by
  unfold coreFrac; rw [pow_succ]; ring

/-- Lower and upper `κ⁻¹` constants at half-step `n`. -/
def coreLo (P : ScaleParams) (π : Par) (n : ℕ) : ℝ :=
  lin (stage0mR (bandDelta P.u P.v)) P.c_r (coreFrac π n)

def coreHi (P : ScaleParams) (π : Par) (n : ℕ) : ℝ := lin (2 * stage0MR) P.C_r (coreFrac π n)

/-- The clause at the stage boundary `k` (half-step `2 k`). -/
def CoreMain (P : ScaleParams) {L : ℕ} [NeZero L] (π : Par) (k : ℕ) (st : GlobalStageState L) : Prop :=
  CoreAt (coreLo P π (2 * k)) (coreHi P π (2 * k)) st

/-- The clause between sweep and commit (half-step `2 k - 1`). -/
def CoreMid (P : ScaleParams) {L : ℕ} [NeZero L] (π : Par) (k : ℕ) (st : GlobalStageState L) : Prop :=
  CoreAt (coreLo P π (2 * k - 1)) (coreHi P π (2 * k - 1)) st

section CoreFamily

variable {P : ScaleParams}

lemma gapMin_le_r (P : ScaleParams) : gapMin P ≤ stage0mR (bandDelta P.u P.v) - P.c_r :=
  min_le_left _ _

lemma gapMin_le_R (P : ScaleParams) : gapMin P ≤ P.C_r - 2 * stage0MR :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma gapMin_le_one (P : ScaleParams) : gapMin P ≤ 1 := by
  have h : gapMin P ≤ 1 / 3 - 1 / 1000 := (min_le_right _ _).trans <| (min_le_right _ _).trans <|
    (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_left _ _)
  linarith

lemma P_c_r_le_coreLo (I : Incl P) (π : Par) (n : ℕ) : P.c_r ≤ coreLo P π n :=
  le_lin_down I.hcr ((coreFrac_le π n).trans (by linarith [π.hτ1]))

lemma coreHi_le_P (I : Incl P) (π : Par) (n : ℕ) : coreHi P π n ≤ P.C_r :=
  lin_le_up I.hCr ((coreFrac_le π n).trans (by linarith [π.hτ1]))

lemma coreHi_nonneg (I : Incl P) (π : Par) (n : ℕ) : 0 ≤ coreHi P π n :=
  (by unfold stage0MR; norm_num : (0 : ℝ) ≤ 2 * stage0MR).trans
    (le_lin_up I.hCr (coreFrac_nonneg π n))

/-- **Strictly inside**: the `κ⁻¹` box of ANY half-step lies inside the `r` box of ANY stage of the
families `Bf`, `BfMid`, `BfSplice`, at distance at least `(τ/2) · gapMin P`. -/
theorem core_inside (H : HorizonConfig P) (I : Incl P) (π : Par) (idx : ℕ → ℕ)
    (hidx : ∀ k, idx k ≤ idx (k + 1)) (n k : ℕ) :
    (bufOf P H I (π.profile idx hidx)).c_r k + π.τ / 2 * gapMin P ≤ coreLo P π n ∧
      coreHi P π n + π.τ / 2 * gapMin P ≤ (bufOf P H I (π.profile idx hidx)).C_r k := by
  have hf : π.τ / 2 ≤ (π.profile idx hidx).f k - coreFrac π n := by
    have h1 : π.τ ≤ (π.profile idx hidx).f k := π.frac_ge _
    linarith [coreFrac_le π n]
  have hτ : 0 ≤ π.τ / 2 := by linarith [π.hτ0]
  have e1 := lin_sub_down (stage0mR (bandDelta P.u P.v)) P.c_r (coreFrac π n) ((π.profile idx hidx).f k)
  have e2 := lin_sub (2 * stage0MR) P.C_r (coreFrac π n) ((π.profile idx hidx).f k)
  have h1 := (mul_le_mul_of_nonneg_left (gapMin_le_r P) hτ).trans
    (mul_le_mul_of_nonneg_right hf (sub_nonneg.2 I.hcr))
  have h2 := (mul_le_mul_of_nonneg_left (gapMin_le_R P) hτ).trans
    (mul_le_mul_of_nonneg_right hf (sub_nonneg.2 I.hCr))
  constructor
  · change lin _ _ ((π.profile idx hidx).f k) + _ ≤ lin _ _ (coreFrac π n); linarith
  · change lin _ _ (coreFrac π n) + _ ≤ lin _ _ ((π.profile idx hidx).f k); linarith

/-- Increments of the `κ⁻¹` buffers. -/
theorem core_room (π : Par) (n : ℕ) {ε : ℝ}
    (hε : ε ≤ π.τ / 2 * (1 - π.ρ) * π.ρ ^ n * gapMin P) :
    coreLo P π (n + 1) ≤ coreLo P π n - ε ∧ coreHi P π n + ε ≤ coreHi P π (n + 1) := by
  have hx : 0 ≤ π.τ / 2 * (1 - π.ρ) * π.ρ ^ n := by
    have := π.hτ0; have := sub_pos.2 π.hρ1; have := π.hρ0; positivity
  have e1 := lin_sub_down (stage0mR (bandDelta P.u P.v)) P.c_r (coreFrac π n) (coreFrac π (n + 1))
  have e2 := lin_sub (2 * stage0MR) P.C_r (coreFrac π n) (coreFrac π (n + 1))
  rw [coreFrac_sub] at e1 e2
  have h1 := mul_le_mul_of_nonneg_left (gapMin_le_r P) hx
  have h2 := mul_le_mul_of_nonneg_left (gapMin_le_R P) hx
  unfold coreLo coreHi
  constructor <;> linarith

/-- The `κ⁻¹` room of both half-steps of stage `s` from one disorder condition. -/
theorem core_rooms_of_sigma (H : HorizonConfig P) (π : Par) {K α : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hqρ : P.q ^ α ≤ π.ρ ^ 2)
    (hσ : 4 * K * (4 * P.σ ^ 2) ^ α ≤ π.τ / 2 * (1 - π.ρ) * π.ρ * gapMin P) (s : ℕ) :
    (coreLo P π (2 * s + 1) ≤ coreLo P π (2 * s) - 4 * (K * H.clock s ^ α) ∧
      coreHi P π (2 * s) + 4 * (K * H.clock s ^ α) ≤ coreHi P π (2 * s + 1)) ∧
    (coreLo P π (2 * s + 2) ≤ coreLo P π (2 * s + 1) - 4 * (K * H.clock s ^ α) ∧
      coreHi P π (2 * s + 1) + 4 * (K * H.clock s ^ α) ≤ coreHi P π (2 * s + 2)) := by
  have hb := budget_decay H (by positivity : 0 ≤ 4 * K) hα hqρ hσ s
  have hτ := π.hτ0
  have hρ := sub_pos.2 π.hρ1
  have hρ0 := π.hρ0
  have hx : π.τ / 2 * (1 - π.ρ) * π.ρ * gapMin P * π.ρ ^ (2 * s) =
      π.τ / 2 * (1 - π.ρ) * π.ρ ^ (2 * s + 1) * gapMin P := by rw [pow_succ]; ring
  rw [hx, mul_assoc 4 K] at hb
  have hB0 : 0 ≤ K * H.clock s ^ α := mul_nonneg hK (Real.rpow_nonneg (H.clock_pos s).le _)
  have hlt : 0 < π.τ / 2 * (1 - π.ρ) * π.ρ ^ (2 * s + 1) := by positivity
  have hg : 0 ≤ gapMin P := by
    by_contra hneg
    linarith [mul_neg_of_pos_of_neg hlt (not_le.1 hneg)]
  have hle : π.τ / 2 * (1 - π.ρ) * π.ρ ^ (2 * s + 1) ≤ π.τ / 2 * (1 - π.ρ) * π.ρ ^ (2 * s) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le π.hρ1.le (by omega)) (by positivity)
  exact ⟨core_room π _ (hb.trans (mul_le_mul_of_nonneg_right hle hg)), core_room π _ hb⟩

/-- **"λ small" for the clause**: `2 λ C_r² + δ` fits between the `κ⁻¹` box and the `r` box when
`δ ≤ K_c λ`. The bound is linear in `σ` and does not involve the stage. -/
def CoreSmall (P : ScaleParams) (π : Par) (Kc : ℝ) : Prop :=
  (2 * P.C_r ^ 2 + Kc) * (2 * P.σ) ≤ π.τ / 2 * gapMin P

theorem CoreSmall.spec {π : Par} {Kc : ℝ} (hS : CoreSmall P π Kc) (H : HorizonConfig P) (I : Incl P)
    (hKc : 0 ≤ Kc) (n : ℕ) {δ : ℝ} (hδ : δ ≤ Kc * H.lam) :
    H.lam * P.C_r ≤ 1 / 2 ∧ H.lam * coreHi P π n ≤ 1 / 2 ∧
      2 * H.lam * coreHi P π n ^ 2 + δ ≤ π.τ / 2 * gapMin P := by
  unfold CoreSmall at hS
  have hlam0 : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hlam := H.lam_le_two_sigma
  have hCr : (1 : ℝ) ≤ P.C_r :=
    (by unfold stage0MR; norm_num : (1 : ℝ) ≤ 2 * stage0MR).trans I.hCr
  have h0 := coreHi_nonneg I π n
  have h1 := coreHi_le_P I π n
  have hA : (2 * P.C_r ^ 2 + Kc) * H.lam ≤ π.τ / 2 * gapMin P :=
    (mul_le_mul_of_nonneg_left hlam (by positivity)).trans hS
  have hB : π.τ / 2 * gapMin P ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_left (gapMin_le_one P) (by linarith [π.hτ0] : 0 ≤ π.τ / 2)
    linarith [π.hτ1]
  have hsq : coreHi P π n ^ 2 ≤ P.C_r ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hC1 : H.lam * P.C_r ≤ H.lam * P.C_r ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hlam0
  have hC2 := mul_le_mul_of_nonneg_left hsq hlam0
  have hC3 := mul_le_mul_of_nonneg_left h1 hlam0
  have hKl : 0 ≤ Kc * H.lam := mul_nonneg hKc hlam0
  have hC4 : 0 ≤ H.lam * P.C_r ^ 2 := by positivity
  have hle : H.lam * P.C_r ≤ 1 / 2 := by nlinarith
  exact ⟨hle, hC3.trans hle, by nlinarith⟩

/-! ## 5. One-stage propagation -/

variable {H : HorizonConfig P} (I : Incl P) (π : Par)

/-- **Sweep with the clause.** For any of the families (index `idx`), a `CoreMain s` entering state
gives after the sweep the stage-`s` `r` box (`hr_pre`), the clause with unchanged constants, and
`|a| ≤ λ` on coupled sites. Valid at EVERY stage under the single condition `CoreSmall`. -/
theorem sweep_r_and_core {idx : ℕ → ℕ} {hidx : ∀ k, idx k ≤ idx (k + 1)}
    {η : Torus3D H.L → Bool} {s : ℕ} {st_in : GlobalStageState H.L}
    (O : SweepOutcome P H (bufOf P H I (π.profile idx hidx)) η s st_in) {δ Kc : ℝ}
    (hK : SweepOutcomeK O δ) (hKc : 0 ≤ Kc) (hδ : δ ≤ Kc * H.lam) (hS : CoreSmall P π Kc)
    (hbuf : BufferedLegal P H (bufOf P H I (π.profile idx hidx)) s η st_in)
    (hcore : CoreMain P π s st_in)
    (st_sw : GlobalStageState H.L) (hsite : st_sw.site = O.states O.n) :
    (∀ i ∈ st_sw.activeSet,
      (bufOf P H I (π.profile idx hidx)).c_r s ≤ (st_sw.site i).rExact.im ∧
      (st_sw.site i).rExact.im ≤ (bufOf P H I (π.profile idx hidx)).C_r s ∧
      ‖(st_sw.site i).rExact‖ ≤ (bufOf P H I (π.profile idx hidx)).C_r s) ∧
    CoreMain P π s st_sw ∧
    (∀ i ∈ st_sw.activeSet, (st_sw.site i).kind = .coupled → |(st_sw.site i).a| ≤ H.lam) := by
  obtain ⟨-, h1, h2⟩ := hS.spec H I hKc (2 * s) hδ
  obtain ⟨h3, h4⟩ := core_inside H I π idx hidx (2 * s) s
  exact r_pre_of_core O hK hbuf hcore (P.hcr_pos.trans_le (P_c_r_le_coreLo I π _)) h1
    (by linarith) (by linarith) st_sw hsite

/-- **The clause after a reset, one half-step later.** Used with `n = 2 s` (first reset, giving
`CoreMid (s+1)`) and `n = 2 s + 1` (second reset, giving `CoreMain (s+1)`). -/
theorem core_reset_step {L : ℕ} [NeZero L] {n : ℕ} {st : GlobalStageState L} {lam c_r C_r θ : ℝ}
    (hcore : CoreAt (coreLo P π n) (coreHi P π n) st)
    (z rS : {i // i ∈ st.activeSet} → ℂ)
    (ha : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled → |(st.site i).a| ≤ lam)
    (hr : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im ∧ ‖(st.site i).rExact‖ ≤ C_r)
    (hz : ‖z‖ ≤ θ) (hθ : θ < c_r) (hlC : lam * (C_r + θ) ≤ 1 / 2)
    (hroom : coreLo P π (n + 1) ≤ coreLo P π n - 4 * θ ∧
      coreHi P π n + 4 * θ ≤ coreHi P π (n + 1)) :
    CoreAt (coreLo P π (n + 1)) (coreHi P π (n + 1))
      (updateActiveR st (fun i => (st.site i.1).rExact + z i) rS) :=
  (hcore.reset z rS ha hr hz hθ hlC).mono hroom.1 hroom.2

/-- **The commit with the clause**: a `BfMid (s+1)`-buffered state with `CoreMid (s+1)` gives
`CoreMain (s+1)` after terminal installation and the second reset. -/
theorem core_commit {η : Torus3D H.L → Bool} {s : ℕ} {st : GlobalStageState H.L} {Kc ε θ : ℝ}
    (hKc : 0 ≤ Kc) (hS : CoreSmall P π Kc)
    (hb : BufferedLegal P H (BfMid P H I π) (s + 1) η st) (hcore : CoreMid P π (s + 1) st)
    (V F : Finset (Torus3D H.L)) (z₂ rS₂ : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ)
    (hz : ‖z₂‖ ≤ θ) (hθε : θ ≤ ε)
    (hR : RoomGE (BfMid P H I π) (s + 1) (Bf P H I π) (s + 1) ε)
    (hroom : coreLo P π (2 * s + 2) ≤ coreLo P π (2 * s + 1) - 4 * θ ∧
      coreHi P π (2 * s + 1) + 4 * θ ≤ coreHi P π (2 * s + 2)) :
    CoreMain P π (s + 1) (nst P.σ η st V F z₂ rS₂) := by
  have hlam0 : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hsmall := (hS.spec H I hKc 0 (δ := 0) (mul_nonneg hKc hlam0)).1
  have h1 : θ < (BfMid P H I π).c_r (s + 1) := by
    linarith [hR.c_r, (Bf P H I π).hc_r (s + 1), P.hcr_pos]
  have h2 : (BfMid P H I π).C_r (s + 1) + θ ≤ P.C_r := by
    linarith [hR.C_r, (Bf P H I π).hC_r (s + 1)]
  have hcore' : CoreAt (coreLo P π (2 * s + 1)) (coreHi P π (2 * s + 1)) st := hcore
  refine core_reset_step π (n := 2 * s + 1) (hcore'.commit P.σ η V F) z₂ rS₂ (lam := H.lam)
    (c_r := (BfMid P H I π).c_r (s + 1)) (C_r := (BfMid P H I π).C_r (s + 1)) ?_ ?_ hz h1
    ((mul_le_mul_of_nonneg_left h2 hlam0).trans hsmall) hroom
  · intro i hi hk
    obtain ⟨g1, -, g3, g4, -⟩ := StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi
    rw [g4]
    exact abs_le_lam H (by rw [hb.legal.t_eq]; exact (H.clock_pos _).le)
      (hb.legal.coupled_cons i g1 (g3 ▸ hk))
  · intro i hi
    obtain ⟨g1, -, -, -, -, g6, -⟩ := StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi
    rw [g6]; exact ⟨(hb.r_buf i g1).1, (hb.r_buf i g1).2.2⟩

/-- **The sweep and first reset with the clause**, one half-step: `CoreMain s` entering gives
`CoreMid (s+1)` after the first reset. -/
theorem core_sweep {idx : ℕ → ℕ} {hidx : ∀ k, idx k ≤ idx (k + 1)}
    {η : Torus3D H.L → Bool} {s : ℕ} {st_in : GlobalStageState H.L}
    (O : SweepOutcome P H (bufOf P H I (π.profile idx hidx)) η s st_in) {δ Kc ε θ : ℝ}
    (hK : SweepOutcomeK O δ) (hKc : 0 ≤ Kc) (hδ : δ ≤ Kc * H.lam) (hS : CoreSmall P π Kc)
    (hbuf : BufferedLegal P H (bufOf P H I (π.profile idx hidx)) s η st_in)
    (hcore : CoreMain P π s st_in)
    (st_sw : GlobalStageState H.L) (hsite : st_sw.site = O.states O.n)
    (z₁ rS₁ : {i // i ∈ st_sw.activeSet} → ℂ) (hz : ‖z₁‖ ≤ θ) (hθε : θ ≤ ε)
    (hR : RoomGE (bufOf P H I (π.profile idx hidx)) s (bufOf P H I (π.profile idx hidx)) (s + 1) ε)
    (hroom : coreLo P π (2 * s + 1) ≤ coreLo P π (2 * s) - 4 * θ ∧
      coreHi P π (2 * s) + 4 * θ ≤ coreHi P π (2 * s + 1)) :
    CoreMid P π (s + 1) (updateActiveR st_sw (fun i => (st_sw.site i.1).rExact + z₁ i) rS₁) := by
  have hlam0 : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hsmall := (hS.spec H I hKc 0 (δ := 0) (mul_nonneg hKc hlam0)).1
  obtain ⟨hr, hc, ha⟩ := sweep_r_and_core I π O hK hKc hδ hS hbuf hcore st_sw hsite
  set B := bufOf P H I (π.profile idx hidx) with hB
  have h1 : θ < B.c_r s := by linarith [hR.c_r, B.hc_r (s + 1), P.hcr_pos]
  have h2 : B.C_r s + θ ≤ P.C_r := by linarith [hR.C_r, B.hC_r (s + 1)]
  exact core_reset_step π (n := 2 * s) hc z₁ rS₁ ha (fun i hi => ⟨(hr i hi).1, (hr i hi).2.2⟩) hz h1
    ((mul_le_mul_of_nonneg_left h2 hlam0).trans hsmall) hroom

include I in
/-- `CoreMid k` implies `CoreMain k` (non-clearing stages, where no commit follows). -/
theorem CoreMid.toMain {L : ℕ} [NeZero L] {k : ℕ} {st : GlobalStageState L}
    (h : CoreMid P π k st) : CoreMain P π k st := by
  have hle : coreFrac π (2 * k - 1) ≤ coreFrac π (2 * k) := by
    have := pow_le_pow_of_le_one π.hρ0.le π.hρ1.le (by omega : 2 * k - 1 ≤ 2 * k)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [π.hτ0])
  exact CoreAt.mono h (lin_mono_down I.hcr hle) (lin_mono_up I.hCr hle)

/-! ## 6. Stage `0` -/

/-- The clause at stage `0`: `a = 0`, so `κ⁻¹ = r₀(E)` has the exact stage-0 bounds. -/
theorem init_core (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v)) {E : ℝ}
    (hE : E ∈ Set.Ioo P.u P.v) :
    CoreMain P π 0 (initStageState P H (startData P H I ht0) E) := by
  intro i hi _
  obtain ⟨h1, -, h3⟩ := (init_legal_tight I ht0 (fun _ => true) hE).r_bounds i hi
  have ha : ((initStageState P H (startData P H I ht0) E).site i).a = 0 := rfl
  have hf : coreFrac π (2 * 0) = 0 := by simp [coreFrac]
  rw [ha, coreR_zero]
  unfold coreLo coreHi
  rw [hf, lin_zero, lin_zero]
  exact ⟨h1, h3⟩

/-- **`hbuf0` with the clause conjoined.** -/
theorem hbuf0_core (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v))
    (η : Torus3D H.L → Bool) :
    Multiscale.MasterRepair2.BufIn P H
      (fun k η st => BufferedLegal P H (Bf P H I π) k η st ∧ CoreMain P π k st) 0 η
      (initStageState P H (startData P H I ht0)) (startData P H I ht0).initCuts :=
  fun _ hE _ => ⟨init_buffered I ht0 π.main η hE, init_core I π ht0 hE⟩

end CoreFamily

end

end Anderson3D.Buf0
