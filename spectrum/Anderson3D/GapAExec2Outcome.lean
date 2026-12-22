import Anderson3D.GapAExec2Signs
import Anderson3D.Buf0Core

/-!
# Part A: `SweepOutcome` and `SweepOutcomeK` for the mass-aware sweep

`EntryBox R st0`: the entering state has stored variables of size at most `R`, nonzero exact
variables, coupled reports at most `λ`, and scales in range (all consequences of `BufferedLegal`,
`entryBox_of_buffered`).  Under the smallness `R λ ≤ 1/8`, `4 λ ≤ M_aux (s+1)`,
`c_ell ≤ 1/2`, `3/2 ≤ C_ell` and the auxiliary drift room, the sweep has a `SweepOutcome`
(`sweepOutcomeM`) and a `SweepOutcomeK` whose displacement is at most `3 R² λ`
(`sweepOutcomeK_M`): the constant `Kc = 3 R²` does not depend on the stage.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Numerical facts for one conversion -/

lemma lam_nonneg' (H : HorizonConfig P) : 0 ≤ H.lam := Real.sqrt_nonneg _

/-- `t_s ≤ λ²`. -/
lemma clock_le_lam_sq (H : HorizonConfig P) (s : ℕ) : H.clock s ≤ H.lam ^ 2 := by
  rw [H.lam_sq]
  unfold HorizonConfig.clock Replay.clockM
  exact mul_le_of_le_one_right (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
    (pow_le_one₀ P.hq0.le P.hq_lt1.le)

/-- Entering-site facts used by the sweep. -/
structure EntryBox (P : ScaleParams) (H : HorizonConfig P) (R : ℝ) (st0 : GlobalStageState H.L) :
    Prop where
  hR : 1 ≤ R
  hsmall : R * H.lam ≤ 1 / 8
  stored : ∀ v, (st0.site v).kind = .coupled → ‖(st0.site v).rStored‖ ≤ R
  exact_ne : ∀ v, (st0.site v).kind = .coupled → (st0.site v).rExact ≠ 0
  report : ∀ v, (st0.site v).kind = .coupled → |(st0.site v).a| ≤ H.lam

/-- Bounds of the converted data of a coupled site: factor, scale, report and displacement. -/
lemma preconvert_bounds {R : ℝ} (hR : 1 ≤ R) (hsm : R * H.lam ≤ 1 / 8) (s : ℕ) (e : SiteData)
    (hk : e.kind = .coupled) (hr : ‖e.rStored‖ ≤ R) (ha : |e.a| ≤ H.lam) :
    1 / 2 ≤ (preconvertSite (H.clock s) e).ℓ ∧ (preconvertSite (H.clock s) e).ℓ ≤ 3 / 2 ∧
      |(preconvertSite (H.clock s) e).a - e.a| ≤ 5 / 2 * (R * H.clock s) ∧
      ‖(preconvertSite (H.clock s) e).rExact - e.rExact‖ ≤ 3 * R ^ 2 * H.lam := by
  have ht := H.clock_pos s
  have hl := lam_nonneg' H
  have htl := clock_le_lam_sq H s
  have hR0 : 0 ≤ R := by linarith
  have hrn := norm_nonneg e.rStored
  have h1 : 2 * |e.a| * ‖e.rStored‖ + H.clock s * ‖e.rStored‖ ^ 2 ≤ 3 * (R * H.lam) := by
    have ha1 : |e.a| * ‖e.rStored‖ ≤ H.lam * R := mul_le_mul ha hr hrn hl
    have ha2 : H.clock s * ‖e.rStored‖ ^ 2 ≤ H.lam ^ 2 * R ^ 2 :=
      mul_le_mul htl (pow_le_pow_left₀ hrn hr 2) (by positivity) (by positivity)
    have ha3 : (R * H.lam) ^ 2 ≤ R * H.lam := by
      have : 0 ≤ R * H.lam := mul_nonneg hR0 hl
      nlinarith
    nlinarith
  have hA := norm_A_coupled_sub_one_le e.a (H.clock s) e.rStored ht.le
  set A := Replay.A_coupled e.a (H.clock s) e.rStored with hAdef
  have hA' : ‖A - 1‖ ≤ 1 / 2 := by linarith
  have hlo : 1 / 2 ≤ ‖A‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - A)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this; linarith
  have hhi : ‖A‖ ≤ 3 / 2 := by
    have := norm_add_le (A - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  have hell : (preconvertSite (H.clock s) e).ℓ = ‖A‖ := by simp only [preconvertSite, hk, ↓reduceIte, ← hAdef]
  refine ⟨by rw [hell]; exact hlo, by rw [hell]; exact hhi, ?_, ?_⟩
  · have hav : (preconvertSite (H.clock s) e).a - e.a =
        H.clock s * (‖A‖ ^ 2 * (e.rStored / A).re - e.rStored.re) := by
      simp only [preconvertSite, hk, ↓reduceIte, ← hAdef, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hA0 : 0 < ‖A‖ := by linarith
    have hb1 : |‖A‖ ^ 2 * (e.rStored / A).re| ≤ 3 / 2 * R := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖A‖ ^ 2)]
      have hh := Complex.abs_re_le_norm (e.rStored / A)
      rw [norm_div] at hh
      calc ‖A‖ ^ 2 * |(e.rStored / A).re| ≤ ‖A‖ ^ 2 * (‖e.rStored‖ / ‖A‖) :=
            mul_le_mul_of_nonneg_left hh (by positivity)
        _ = ‖A‖ * ‖e.rStored‖ := by field_simp
        _ ≤ 3 / 2 * R := mul_le_mul hhi hr hrn (by norm_num)
    have hb2 := (Complex.abs_re_le_norm e.rStored).trans hr
    rw [hav, abs_mul, abs_of_pos ht]
    have := abs_sub (‖A‖ ^ 2 * (e.rStored / A).re) e.rStored.re
    calc H.clock s * |‖A‖ ^ 2 * (e.rStored / A).re - e.rStored.re| ≤ H.clock s * (5 / 2 * R) :=
          mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ = 5 / 2 * (R * H.clock s) := by ring
  · refine (preconvertSite_r_le ht e hk).trans ?_
    calc ‖e.rStored‖ * (2 * |e.a| * ‖e.rStored‖ + H.clock s * ‖e.rStored‖ ^ 2)
        ≤ R * (3 * (R * H.lam)) := mul_le_mul hr h1 (by positivity) hR0
      _ = 3 * R ^ 2 * H.lam := by ring

lemma auxUpd_a_sub (t : ℝ) (sd : SiteData) (ξ : Bool) (hℓ : 0 ≤ sd.ℓ) :
    |(auxUpd P t sd ξ).a - sd.a| = sd.ℓ * Real.sqrt (P.w * t) := by
  have : (auxUpd P t sd ξ).a - sd.a = Anderson3D.signVal ξ * (sd.ℓ * Real.sqrt (P.w * t)) := by
    change sd.a + Anderson3D.signVal ξ * sd.ℓ * Real.sqrt (P.w * t) - sd.a = _
    ring
  have hsv : |Anderson3D.signVal ξ| = 1 := by cases ξ <;> simp [Anderson3D.signVal]
  rw [this, abs_mul, hsv, one_mul, abs_of_nonneg (mul_nonneg hℓ (Real.sqrt_nonneg _))]

/-- Report of a site converted and updated in the stage. -/
lemma converted_report {R : ℝ} (hR : 1 ≤ R) (hsm : R * H.lam ≤ 1 / 8) (s : ℕ) (e : SiteData)
    (hk : e.kind = .coupled) (hr : ‖e.rStored‖ ≤ R) (ha : |e.a| ≤ H.lam) (ξ : Bool) :
    |(auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).a - e.a| ≤
      5 / 2 * (R * H.clock s) + 3 / 2 * Real.sqrt (P.w * H.clock s) := by
  obtain ⟨h1, h2, h3, _⟩ := preconvert_bounds hR hsm s e hk hr ha
  have h4 := auxUpd_a_sub (P := P) (H.clock s) (preconvertSite (H.clock s) e) ξ (by linarith)
  have h5 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (P.w * H.clock s))
  have h6 := abs_add_le ((auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).a -
    (preconvertSite (H.clock s) e).a) ((preconvertSite (H.clock s) e).a - e.a)
  rw [sub_add_sub_cancel] at h6
  linarith

lemma sqrt_w_clock_le (H : HorizonConfig P) (s : ℕ) : Real.sqrt (P.w * H.clock s) ≤ H.lam := by
  refine Real.sqrt_le_iff.2 ⟨lam_nonneg' H, ?_⟩
  have h1 : P.w * H.clock s ≤ 1 * H.clock s :=
    mul_le_mul_of_nonneg_right (by linarith [P.hw_lt_quarter]) (H.clock_pos s).le
  linarith [clock_le_lam_sq H s]

lemma converted_report_le {R : ℝ} (hR : 1 ≤ R) (hsm : R * H.lam ≤ 1 / 8) (s : ℕ) (e : SiteData)
    (hk : e.kind = .coupled) (hr : ‖e.rStored‖ ≤ R) (ha : |e.a| ≤ H.lam) (ξ : Bool) :
    |(auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).a| ≤ 4 * H.lam := by
  have h1 := converted_report (P := P) hR hsm s e hk hr ha ξ
  have h2 := sqrt_w_clock_le H s
  have h3 : R * H.clock s ≤ 1 / 8 * H.lam := by
    calc R * H.clock s ≤ R * H.lam ^ 2 :=
          mul_le_mul_of_nonneg_left (clock_le_lam_sq H s) (by linarith)
      _ = (R * H.lam) * H.lam := by ring
      _ ≤ 1 / 8 * H.lam := mul_le_mul_of_nonneg_right hsm (lam_nonneg' H)
  have h4 := abs_sub_abs_le_abs_sub (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).a e.a
  have h5 := lam_nonneg' H
  linarith

/-- **Provisional sign.** If the shift of a conversion is smaller than the report, the converted
and updated site still shows its sign. -/
lemma prov_sign {R : ℝ} (hR : 1 ≤ R) (hsm : R * H.lam ≤ 1 / 8) {s : ℕ} (e : SiteData)
    (hk : e.kind = .coupled) (hr : ‖e.rStored‖ ≤ R) (b : Bool)
    (ha : e.a = Anderson3D.signVal b * Replay.reportMag P.σ P.q H.m s) (hal : |e.a| ≤ H.lam)
    (hnum : 5 / 2 * (R * H.clock s) + 3 / 2 * Real.sqrt (P.w * H.clock s) <
      Replay.reportMag P.σ P.q H.m s) (ξ : Bool) :
    decide (0 < (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).a) = b := by
  have h1 := (converted_report (P := P) hR hsm s e hk hr hal ξ).trans_lt hnum
  rw [ha, abs_lt] at h1
  cases b
  · simp only [Anderson3D.signVal, Bool.false_eq_true, ↓reduceIte] at h1
    exact decide_eq_false (by linarith [h1.2])
  · simp only [Anderson3D.signVal, ↓reduceIte] at h1
    exact decide_eq_true (by linarith [h1.1])

/-! ## 2. The refreshed report -/

lemma freshReport_coup {s : ℕ} (η : Torus3D H.L → Bool) (i : Torus3D H.L) (e : SiteData)
    (b b' : Bool) (hlast : s + 1 = H.m → b' = η i) :
    FreshReport P H η s i (coupUpd P H s e b (xor b b')).a := by
  have ha : (coupUpd P H s e b (xor b b')).a = Anderson3D.signVal b' * Replay.reportMag P.σ P.q H.m (s + 1) := by
    change Anderson3D.signVal (xor b (xor b b')) * _ = _
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hsq : Anderson3D.signVal b' ^ 2 = 1 := by cases b' <;> simp [Anderson3D.signVal]
  refine ⟨?_, fun h => ?_⟩
  · rw [ha]
    exact Replay.reportVal_sq_add_clockM P.hq0 P.hq_lt1 H.hm_pos (s + 1) hsq
  · rw [ha, h, Replay.reportMag_terminal P.hσ0.le P.hq0 P.hq_lt1 H.hm_pos, hlast h, mul_comm]

/-! ## 3. The outcome of the sweep -/

section Outcome

variable {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
  (st0 : GlobalStageState H.L) (τ τ' η : Torus3D H.L → Bool)

/-- Site configurations: the prefixes of the sweep, then the sweep end (guards promoted). -/
def execStatesM (k : ℕ) : Torus3D H.L → SiteData :=
  if k ≤ sch.order.length then (prefixAccM sch ω d st0 k).st.site else (sweepEndM sch ω d st0).site

lemma execStatesM_of_le {k : ℕ} (hk : k ≤ sch.order.length) :
    execStatesM sch ω d st0 k = (prefixAccM sch ω d st0 k).st.site := ite_eq_left hk

lemma execStatesM_end : execStatesM sch ω d st0 (sch.order.length + 1) = (sweepEndM sch ω d st0).site :=
  ite_eq_right (by omega)

variable {sch} in
/-- The step relation for every step, the promotion of the guards included. -/
theorem stepSite_execStatesM (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (k : ℕ) (hk : k < sch.order.length + 1) (v : Torus3D H.L) :
    StepSite P H s (st0.site v) (τ v) (τ' v) (η v) (execStatesM sch ω d st0 k v)
      (execStatesM sch ω d st0 (k + 1) v) := by
  by_cases hk' : k < sch.order.length
  · rw [execStatesM_of_le sch ω d st0 hk'.le, execStatesM_of_le sch ω d st0 (by omega)]
    exact stepSite_prefixAccM sch ω d st0 τ τ' η hV hT hC k hk' v
  · obtain rfl : k = sch.order.length := by omega
    rw [execStatesM_of_le sch ω d st0 le_rfl, execStatesM_end, prefixAccM_length]
    change StepSite P H s _ _ _ _ ((sweepRunM sch ω d st0).st.site v)
      ((markPending (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).guards).site v)
    unfold markPending
    dsimp only
    split_ifs with h
    · exact .flag true (fun _ => rfl) (fun h' => absurd h' h.2)
    · exact .flag _ id (fun _ => rfl)

lemma StepSite.kind_nonterm {e : SiteData} {b b' h : Bool} {cur new : SiteData}
    (hS : StepSite P H s e b b' h cur new) (hk : new.kind ≠ .terminal) : cur.kind ≠ .terminal := by
  cases hS with
  | flag p hp hk' => exact hk
  | coup hk' p₀ p h0 => rw [h0]; change e.kind ≠ _; rw [hk']; exact fun h => by cases h
  | aux hk' p₀ h0 ξ p => rw [h0]; exact hk'
  | term hk' sd h1 h3 => exact hk'

variable {sch} in
/-- **The mass-aware sweep has a `SweepOutcome`.** -/
def sweepOutcomeM (Bf : StageBuffers P H) {R : ℝ}
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (hlast : s + 1 = H.m → τ' = η) (hB : EntryBox P H R st0)
    (hell : P.c_ell ≤ 1 / 2 ∧ 3 / 2 ≤ P.C_ell)
    (hM : 4 * H.lam ≤ Bf.M_aux (s + 1))
    (haux : ∀ v, (st0.site v).kind = .auxiliary → ∀ ξ,
      |(auxUpd P (H.clock s) (st0.site v) ξ).a| ≤ Bf.M_aux (s + 1)) :
    SweepOutcome P H Bf η s st0 where
  n := sch.order.length + 1
  states := execStatesM sch ω d st0
  init := by rw [execStatesM_of_le sch ω d st0 (Nat.zero_le _), prefixAccM_zero]; rfl
  term_keep := fun k hk i ht => by
    have hS := stepSite_execStatesM ω d st0 τ τ' η hV hT hC k hk i
    generalize execStatesM sch ω d st0 (k + 1) i = new at hS
    generalize execStatesM sch ω d st0 k i = cur at hS ht
    cases hS with
    | flag p hp hk' => rw [hk' ht]; rfl
    | coup hk' p₀ p h0 =>
      rw [h0] at ht; have : (st0.site i).kind = .terminal := ht
      rw [hk'] at this; cases this
    | aux hk' p₀ h0 ξ p => rw [h0] at ht; exact absurd ht hk'
    | term hk' sd h1 h3 => exact absurd ht hk'
  term_new := fun k hk i ht hn => by
    have hS := stepSite_execStatesM ω d st0 τ τ' η hV hT hC k hk i
    generalize execStatesM sch ω d st0 (k + 1) i = new at hS ht ⊢
    generalize execStatesM sch ω d st0 k i = cur at hS hn
    cases hS with
    | flag p hp hk' => exact absurd ht hn
    | coup hk' p₀ p h0 =>
      have : (st0.site i).kind = .terminal := ht
      rw [hk'] at this; cases this
    | aux hk' p₀ h0 ξ p =>
      have := auxUpd_kind (P := P) (t := H.clock s) (ξ := ξ) hk'
      rw [show (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site i)) ξ) p).kind =
        .auxiliary from this] at ht
      cases ht
    | term hk' sd h1 h3 => exact h3
  coupled_step := fun k hk i hc => by
    have hS := stepSite_execStatesM ω d st0 τ τ' η hV hT hC k hk i
    generalize execStatesM sch ω d st0 (k + 1) i = new at hS hc ⊢
    generalize execStatesM sch ω d st0 k i = cur at hS ⊢
    cases hS with
    | flag p hp hk' => exact ⟨hc, Or.inl rfl⟩
    | coup hk' p₀ p h0 =>
      exact ⟨by rw [h0]; exact hk', Or.inr (freshReport_coup η i (st0.site i) (τ i) (τ' i) fun h => by rw [hlast h])⟩
    | aux hk' p₀ h0 ξ p =>
      have := auxUpd_kind (P := P) (t := H.clock s) (ξ := ξ) hk'
      rw [show (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site i)) ξ) p).kind =
        .auxiliary from this] at hc
      cases hc
    | term hk' sd h1 h3 => rw [h1] at hc; cases hc
  ell_step := fun k hk i hn => by
    have hS := stepSite_execStatesM ω d st0 τ τ' η hV hT hC k hk i
    generalize execStatesM sch ω d st0 (k + 1) i = new at hS hn ⊢
    generalize execStatesM sch ω d st0 k i = cur at hS ⊢
    cases hS with
    | flag p hp hk' => exact Or.inl rfl
    | coup hk' p₀ p h0 => rw [h0]; exact Or.inl rfl
    | aux hk' p₀ h0 ξ p =>
      by_cases hec : (st0.site i).kind = .coupled
      · obtain ⟨h1, h2, _⟩ := preconvert_bounds hB.hR hB.hsmall s _ hec (hB.stored i hec) (hB.report i hec)
        exact Or.inr ⟨hell.1.trans h1, h2.trans hell.2⟩
      · rw [preconvertSite_of_ne _ _ hec, h0]; exact Or.inl rfl
    | term hk' sd h1 h3 => exact absurd h1 hn
  a_step := fun k hk i hn => by
    have hS := stepSite_execStatesM ω d st0 τ τ' η hV hT hC k hk i
    generalize execStatesM sch ω d st0 (k + 1) i = new at hS hn ⊢
    generalize execStatesM sch ω d st0 k i = cur at hS ⊢
    have hl := lam_nonneg' H
    cases hS with
    | flag p hp hk' => exact Or.inl rfl
    | coup hk' p₀ p h0 =>
      refine Or.inr (le_trans ?_ hM)
      have hf := (freshReport_coup η i (st0.site i) (τ i) (τ' i) fun h => by rw [hlast h]).1
      have h2 : (coupUpd P H s (st0.site i) (τ i) (xor (τ i) (τ' i))).a ^ 2 ≤ H.lam ^ 2 := by
        rw [H.lam_sq]; linarith [H.clock_pos (s + 1)]
      have := abs_le_of_sq_le_sq h2 hl
      exact (this : |(coupUpd P H s (st0.site i) (τ i) (xor (τ i) (τ' i))).a| ≤ H.lam).trans (by linarith)
    | aux hk' p₀ h0 ξ p =>
      refine Or.inr ?_
      change |(auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site i)) ξ).a| ≤ _
      cases hek : (st0.site i).kind with
      | terminal => exact absurd hek hk'
      | coupled =>
        exact (converted_report_le hB.hR hB.hsmall s _ hek (hB.stored i hek) (hB.report i hek) ξ).trans hM
      | auxiliary =>
        rw [preconvertSite_of_ne _ _ (by rw [hek]; exact fun h => by cases h)]
        exact haux i hek ξ
    | term hk' sd h1 h3 => exact absurd h1 hn
  coverage := fun i hc => by
    rw [execStatesM_end, sweepEndM_site_kind] at hc
    obtain ⟨tk, htk⟩ := hV.slots_cover i
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hV.order_mem tk)
    refine ⟨j, by omega, fun hc' => ?_⟩
    rw [execStatesM_of_le sch ω d st0 (by omega)] at hc' ⊢
    have hI := swInv_prefixAccM sch ω d st0 τ τ' η hV hT hC (j + 1) (by omega) i
    have hnt := (todoAt_slot hV hj htk).2
    generalize (prefixAccM sch ω d st0 (j + 1)).st.site i = sd at hI hc' ⊢
    generalize (prefixAccM sch ω d st0 (j + 1)).mass i = m at hI
    cases hI with
    | old hk m => rw [hk] at hc'; cases hc'
    | fresh hk ht p hp => exact absurd ht hnt
    | coup hk ht p hl => exact freshReport_coup η i (st0.site i) (τ i) (τ' i) fun h => by rw [hlast h]
    | aux hk ht ξ p hp =>
      have := auxUpd_kind (P := P) (t := H.clock s) (ξ := ξ) hk
      rw [show (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site i)) ξ) p).kind =
        .auxiliary from this] at hc'
      cases hc'
    | term hk sd h1 h3 m => rw [h1] at hc'; cases hc'
  aux_pending := fun _ i hi => by
    rw [execStatesM_end] at hi ⊢
    exact sweepEndM_aux_pending sch ω d st0 τ τ' η hV hT hC i hi

variable {sch} in
/-- **`SweepOutcomeK` with displacement `3 R² λ`**, at every stage. -/
theorem sweepOutcomeK_M (Bf : StageBuffers P H) {R : ℝ}
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (hlast : s + 1 = H.m → τ' = η) (hB : EntryBox P H R st0)
    (hell : P.c_ell ≤ 1 / 2 ∧ 3 / 2 ≤ P.C_ell) (hM : 4 * H.lam ≤ Bf.M_aux (s + 1))
    (haux : ∀ v, (st0.site v).kind = .auxiliary → ∀ ξ,
      |(auxUpd P (H.clock s) (st0.site v) ξ).a| ≤ Bf.M_aux (s + 1)) :
    SweepOutcomeK (sweepOutcomeM ω d st0 τ τ' η Bf hV hT hC hlast hB hell hM haux)
      (3 * R ^ 2 * H.lam) where
  hδ := by have := lam_nonneg' H; positivity
  kappa_step := fun k hk i hc => by
    change coreR (execStatesM sch ω d st0 (k + 1) i).a (execStatesM sch ω d st0 (k + 1) i).rExact =
      coreR (execStatesM sch ω d st0 k i).a (execStatesM sch ω d st0 k i).rExact
    change (execStatesM sch ω d st0 (k + 1) i).kind = .coupled at hc
    have hS := stepSite_execStatesM ω d st0 τ τ' η hV hT hC k hk i
    generalize execStatesM sch ω d st0 (k + 1) i = new at hS hc ⊢
    generalize execStatesM sch ω d st0 k i = cur at hS ⊢
    cases hS with
    | flag p hp hk' => rfl
    | coup hk' p₀ p h0 =>
      rw [h0]
      exact coreR_coupledSlotUpdate P H s (st0.site i) (τ i) (xor (τ i) (τ' i)) (hB.exact_ne i hk')
    | aux hk' p₀ h0 ξ p =>
      have := auxUpd_kind (P := P) (t := H.clock s) (ξ := ξ) hk'
      rw [show (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site i)) ξ) p).kind =
        .auxiliary from this] at hc
      cases hc
    | term hk' sd h1 h3 => rw [h1] at hc; cases hc
  aux_step := fun k hk i hc => by
    change ((execStatesM sch ω d st0 k i).kind = .auxiliary ∧ (execStatesM sch ω d st0 (k + 1) i).rExact =
      (execStatesM sch ω d st0 k i).rExact) ∨ ((execStatesM sch ω d st0 k i).kind = .coupled ∧
        ‖(execStatesM sch ω d st0 (k + 1) i).rExact - (execStatesM sch ω d st0 k i).rExact‖ ≤ _)
    change (execStatesM sch ω d st0 (k + 1) i).kind = .auxiliary at hc
    have hS := stepSite_execStatesM ω d st0 τ τ' η hV hT hC k hk i
    generalize execStatesM sch ω d st0 (k + 1) i = new at hS hc ⊢
    generalize execStatesM sch ω d st0 k i = cur at hS ⊢
    cases hS with
    | flag p hp hk' => exact Or.inl ⟨hc, rfl⟩
    | coup hk' p₀ p h0 =>
      have : (st0.site i).kind = .auxiliary := hc
      rw [hk'] at this; cases this
    | aux hk' p₀ h0 ξ p =>
      rw [h0]
      cases hek : (st0.site i).kind with
      | terminal => exact absurd hek hk'
      | coupled =>
        exact Or.inr ⟨hek, (preconvert_bounds hB.hR hB.hsmall s _ hek (hB.stored i hek)
          (hB.report i hek)).2.2.2⟩
      | auxiliary =>
        rw [preconvertSite_of_ne _ _ (by rw [hek]; exact fun h => by cases h)]
        exact Or.inl ⟨hek, rfl⟩
    | term hk' sd h1 h3 => rw [h1] at hc; cases hc

/-- The final sites of the outcome are those of the sweep end. -/
theorem sweepOutcomeM_final (Bf : StageBuffers P H) {R : ℝ}
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (hlast : s + 1 = H.m → τ' = η) (hB : EntryBox P H R st0)
    (hell : P.c_ell ≤ 1 / 2 ∧ 3 / 2 ≤ P.C_ell) (hM : 4 * H.lam ≤ Bf.M_aux (s + 1))
    (haux : ∀ v, (st0.site v).kind = .auxiliary → ∀ ξ,
      |(auxUpd P (H.clock s) (st0.site v) ξ).a| ≤ Bf.M_aux (s + 1)) :
    (sweepEndM sch ω d st0).site =
      (sweepOutcomeM ω d st0 τ τ' η Bf hV hT hC hlast hB hell hM haux).states
        (sweepOutcomeM ω d st0 τ τ' η Bf hV hT hC hlast hB hell hM haux).n :=
  (execStatesM_end sch ω d st0).symm

end Outcome

end

end Anderson3D.GapA.Exec
