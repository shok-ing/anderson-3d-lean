import Anderson3D.VarStepSweep
import Anderson3D.DiffuIface
import Anderson3D.BdryRunRec

/-! The one-stage recursions of the run from the sweep estimate `SweepAt`, an explicit hypothesis. -/

namespace Anderson3D.BdryRun

open scoped BigOperators ENNReal Matrix
open Set Filter Topology MeasureTheory ProbabilityTheory
open Anderson3D Anderson3D.StageState Anderson3D.TraceBridge Anderson3D.VarStep Anderson3D.AugSweep Anderson3D.Operator
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.Dens.OmitTail Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Sched Anderson3D.GapC Anderson3D.GapCGlue Anderson3D.GapA.Exec Anderson3D.Buf0 Anderson3D.Bdry Anderson3D.Diffu
open AndersonTools

noncomputable section

/-! ## 7. The one-stage recursions of the run, from the sweep estimate -/

/-- A first moment from a second moment. -/
lemma first_of_second {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ} {s : ℝ} (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1) (hs : 0 < s)
    (h2 : ∑ w, p w * X w ^ 2 ≤ s ^ 2 / 2) : ∑ w, p w * |X w| ≤ s := by
  have h3 : ∀ w, p w * |X w| ≤ p w * (s / 2) + p w * X w ^ 2 * (2 * s)⁻¹ := fun w => by
    have h4 : |X w| ≤ s / 2 + X w ^ 2 * (2 * s)⁻¹ := by
      have h5 := sq_nonneg (|X w| - s)
      rw [sub_sq, sq_abs] at h5
      rw [← sub_nonneg]
      have : s / 2 + X w ^ 2 * (2 * s)⁻¹ - |X w| = (X w ^ 2 - 2 * |X w| * s + s ^ 2) * (2 * s)⁻¹ := by field_simp; ring
      rw [this]; positivity
    calc _ ≤ p w * (s / 2 + X w ^ 2 * (2 * s)⁻¹) := mul_le_mul_of_nonneg_left h4 (hp w)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun w _ => h3 w).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h1, one_mul]
  have h6 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (by positivity : 0 ≤ 2 * s))
  have h7 : s ^ 2 / 2 * (2 * s)⁻¹ = s / 4 := by field_simp; ring
  rw [h7] at h6
  linarith

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}
  {S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M} {j₀ : ℕ} {K : Coup S} {Y : EnvD K.Ω (side S)} {law : Kernel ℝ Y.Env}

/-- The majorant of the sweep estimate on the product of samples and energies. -/
def majF (K : Coup S) (n : ℕ) (X : (S.z n).Om → ℝ → ℝ) (z : K.Ω × ℝ) : ℝ := (goodE S n).indicator (fun E => |X (K.π n z.1) E|) z.2

set_option maxHeartbeats 1600000 in
/-- The sweep estimate as a bound for one random majorant in first mean. -/
lemma sweep_maj (hj : ∀ n, j₀ ≤ (S.z n).H.m) (hl : ∀ n j, j₀ ≤ j → Late (S.z n) j) {k : ℕ} {sh : Fin k → Diffu.Shape} {C : ℝ}
    (hC : ∀ n, SweepAt (S.extra n).viol sh C) {n j : ℕ} (hjM : j < (theRun S j₀ K Y law).M n) :
    ∃ X : (S.z n).Om → ℝ → ℝ, Measurable (majF K n X) ∧
      (∀ z ∈ (theRun S j₀ K Y law).S n, StageErr ((theRun S j₀ K Y law).q n j) ((theRun S j₀ K Y law).t n j)
        ((theRun S j₀ K Y law).st n j z.1 z.2) ((theRun S j₀ K Y law).st n (j + 1) z.1 z.2) sh (X (K.π n z.1) z.2)) ∧
      ∫⁻ z, ENNReal.ofReal (majF K n X z) ∂(theRun S j₀ K Y law).Q ≤
        ENNReal.ofReal (24 * C * (S.z n).H.clock (j₀ + j) ^ rateExp) := by
  have hm : j₀ + j + 1 ≤ (S.z n).H.m := le_m (j := j + 1) hj (Nat.succ_le_of_lt hjM)
  have hL := hl n (j₀ + j) (Nat.le_add_right _ _)
  obtain ⟨X, hX, hE⟩ := (hC n).2 (S.z n) (dag0 S n) ((S.R n).dag (S.z n)) (j₀ + j) hm hL.one_le hL.lt_lam
  have hC1 := (hC n).1
  have hC0 : 0 < C := by linarith
  have ht := (S.z n).H.clock_pos (j₀ + j)
  have ht1 := (S.z n).H.clock_le_one (j₀ + j)
  have hmF : Measurable (majF K n X) := K.meas_prod n (g := fun w E => (goodE S n).indicator (fun E => |X w E|) E) fun w =>
    (continuous_abs.measurable.comp (hX w)).indicator (goodE_meas S n)
  refine ⟨X, hmF, fun z hz => ?_, ?_⟩
  · rw [run_st hz, run_st hz, run_eq (i := j₀ + (j + 1)) hm, run_eq (Nat.le_of_succ_le hm),
      show (theRun S j₀ K Y law).q n j = (S.z n).P.q from step_q n j]
    exact (hE z.2 hz.2.1 (by exact_mod_cast hz.2.2)).1 (K.π n z.1)
  · set t := (S.z n).H.clock (j₀ + j) with htdef
    set s : ℝ := 2 * C * t ^ rateExp with hs
    have hs0 : 0 < s := by have := Real.rpow_pos_of_pos ht rateExp; positivity
    have hin : ∀ E, ∫⁻ ω, ENNReal.ofReal (majF K n X (ω, E)) ∂K.P ≤ ENNReal.ofReal s := fun E => by
      by_cases hEg : E ∈ goodE S n
      · have h1 : ∀ ω, majF K n X (ω, E) = |X (K.π n ω) E| := fun ω => indicator_of_mem hEg _
        simp only [h1]
        rw [K.lint n fun w => ENNReal.ofReal |X w E|]
        have hp := fun w => (smpLaw (S.z n)).prob_nonneg w
        simp only [fun w => (ENNReal.ofReal_mul (q := |X w E|) (hp w)).symm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (hp w) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (first_of_second hp (smpLaw (S.z n)).sum_prob_eq_one hs0 ?_)
        have h2 := (hE E hEg.1 (by exact_mod_cast hEg.2)).2 Finset.univ
        have h3 : (smpLaw (S.z n)).eventProb Finset.univ = 1 := (smpLaw (S.z n)).sum_prob_eq_one
        have h4 : t ^ (50 : ℝ) ≤ t ^ (2 * rateExp) :=
          Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [rateExp_le_one])
        have h5 : t ^ (2 * rateExp) = (t ^ rateExp) ^ 2 := by rw [mul_comm, Real.rpow_mul ht.le]; norm_num
        rw [h3, mul_one] at h2
        refine h2.trans ?_
        calc C ^ 2 * t ^ (2 * rateExp) + C * t ^ (50 : ℝ) ≤ C ^ 2 * t ^ (2 * rateExp) + C ^ 2 * t ^ (2 * rateExp) := by
              refine add_le_add le_rfl (mul_le_mul (by nlinarith) h4 (Real.rpow_nonneg ht.le _) (sq_nonneg _))
          _ = s ^ 2 / 2 := by rw [hs, h5]; ring
      · have h1 : ∀ ω, majF K n X (ω, E) = 0 := fun ω => indicator_of_notMem hEg _
        simp only [h1, ENNReal.ofReal_zero, lintegral_zero]
        exact bot_le
    have huv := bandUV_spec ha hab hb
    change ∫⁻ z, ENNReal.ofReal (majF K n X z) ∂(K.P.prod (volume.restrict (Ioo (bandU a b) (bandV a b)))) ≤ _
    rw [lintegral_prod_symm' _ hmF.ennreal_ofReal]
    refine (lintegral_mono hin).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.ofReal_mul hs0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : bandV a b - bandU a b ≤ 12 := by linarith [huv.1, huv.2.2.2.1]
    calc s * (bandV a b - bandU a b) ≤ s * 12 := mul_le_mul_of_nonneg_left h7 hs0.le
      _ = _ := by rw [hs]; ring

lemma semi_of_maj {n : ℕ} {X : (S.z n).Om → ℝ → ℝ} (hX : Measurable (majF K n X)) {c c' : ℝ}
    (hc : ∫⁻ z, ENNReal.ofReal (majF K n X z) ∂(theRun S j₀ K Y law).Q ≤ ENNReal.ofReal c) (hcc : c ≤ c')
    {α γ : Type} [Fintype α] [Fintype γ] {B : K.Ω → ℝ → Matrix α γ ℂ}
    (h : ∀ z ∈ (theRun S j₀ K Y law).S n, SemiLe (side S n) (B z.1 z.2) (X (K.π n z.1) z.2)) :
    (theRun S j₀ K Y law).SemiMean n B c' := by
  refine ⟨majF K n X, hX, fun z => indicator_nonneg (fun _ _ => abs_nonneg _) _, fun z hz => ?_,
    hc.trans (ENNReal.ofReal_le_ofReal hcc)⟩
  have h1 := h z hz
  have h2 : majF K n X z = X (K.π n z.1) z.2 := (indicator_of_mem hz.2 _).trans (abs_of_nonneg h1.1)
  rw [h2]; exact h1

/-- `StageErr` is the list of the fields of `Rows`. -/
theorem rows_match {u v : ℝ} (R : RunData σ u v) (n j : ℕ) (ω : R.Ω) (E : ℝ) {k : ℕ} (sh : Fin k → Diffu.Shape) {X : ℝ}
    (ht : 0 < R.t n j) (h : StageErr (R.q n j) (R.t n j) (R.st n j ω E) (R.st n (j + 1) ω E) sh X) :
    let T := sweepT (R.q n j) ((R.st n j ω E).F (R.t n j))
    let B := fun i => (R.st n i ω E).B sh (R.t n i)
    let N1 := (R.st n (j + 1) ω E).F (R.t n (j + 1)) - T * (R.st n j ω E).F (R.t n j)
    let N2 := B (j + 1) - T * B j
    let N3 := (R.st n (j + 1) ω E).C sh (R.t n (j + 1)) -
      (R.q n j • (R.st n j ω E).C sh (R.t n j) + (1 - R.q n j) • ((B j)ᵀ * T * B j))
    (SemiLe (R.L n) (toC N1) X ∧ SemiLe (R.L n) (toC N1ᵀ) X ∧ SemiLe (R.L n) (toC N2) X ∧
      SemiLe (R.L n) (toC N2ᵀ) X ∧ SemiLe (R.L n) (toC N3) X) ∧
    ∃ V : Torus3D (R.L n) → ℂ, (∀ x, ‖V x‖ ≤ 1) ∧
      let w : ℂ := ((1 - R.q n j : ℝ) : ℂ)
      let T := ((R.q n j : ℝ) : ℂ) • (1 - w • ((R.st n j ω E).K (R.t n j) * Matrix.diagonal V))⁻¹
      let B := fun i => (R.st n i ω E).B' sh (R.t n i)
      let N2 := B (j + 1) - T * B j
      let N3 := (R.st n (j + 1) ω E).C' sh (R.t n (j + 1)) -
        (((R.q n j : ℝ) : ℂ) • (R.st n j ω E).C' sh (R.t n j) + w • ((B j)ᵀ * Matrix.diagonal V * T * B j))
      SemiLe (R.L n) N2 X ∧ SemiLe (R.L n) N2ᵀ X ∧ SemiLe (R.L n) N3 X := by
  have hq : R.t n (j + 1) = R.q n j * R.t n j := by unfold RunData.q; field_simp
  obtain ⟨h1, h2, h3, h4, h5, V, h6, h7⟩ := h
  rw [← hq] at h1 h2 h3 h4 h5
  dsimp only at h7
  rw [← hq] at h7
  exact ⟨⟨h1, h2, h3, h4, h5⟩, V, h6, h7⟩

set_option maxHeartbeats 1600000 in
/-- **The recursions of the run**, from one constant of the sweep estimate for each list of shapes along the sequence. -/
theorem run_rows (hβ : β < 1) (hj : ∀ n, j₀ ≤ (S.z n).H.m) (hl : ∀ n j, j₀ ≤ j → Late (S.z n) j) {A : ℝ} (hA : 1 ≤ A)
    (hsw : ∀ (k : ℕ) (sh : Fin k → Diffu.Shape), ∃ C : ℝ, ∀ n, SweepAt (S.extra n).viol sh C) :
    (theRun S j₀ K Y law).Rows (eSeq A β j₀) := by
  classical
  have hβ0 := beta_pos S
  have key : ∀ {C : ℝ}, 0 ≤ C → ∀ n j, 24 * C * (S.z n).H.clock (j₀ + j) ^ rateExp ≤ 24 * C * eSeq A β j₀ j := fun hC n j => by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := eSeq_ge (B := 1) (x := rateExp) hA hβ0 hβ ((S.z n).H.clock_pos (j₀ + j)) (S.clock_le_pow n _) hA
      (min_le_right _ _) rateExp_pos.le
    rwa [one_mul] at h
  constructor
  · intro k sh
    obtain ⟨C, hC⟩ := hsw k sh
    have hC0 : 0 ≤ C := by linarith [(hC 0).1]
    refine ⟨24 * C, by positivity, fun n j hjM => ?_⟩
    obtain ⟨X, hX, h1, h2⟩ := sweep_maj (K := K) (Y := Y) (law := law) hj hl hC hjM
    have h3 := fun z hz => (rows_match (theRun S j₀ K Y law) n j z.1 z.2 sh ((S.z n).H.clock_pos _) (h1 z hz)).1
    exact ⟨semi_of_maj hX h2 (key hC0 n j) fun z hz => (h3 z hz).1,
      semi_of_maj hX h2 (key hC0 n j) fun z hz => (h3 z hz).2.1,
      semi_of_maj hX h2 (key hC0 n j) fun z hz => (h3 z hz).2.2.1,
      semi_of_maj hX h2 (key hC0 n j) fun z hz => (h3 z hz).2.2.2.1,
      semi_of_maj hX h2 (key hC0 n j) fun z hz => (h3 z hz).2.2.2.2⟩
  · intro k sh _
    obtain ⟨C, hC⟩ := hsw k sh
    have hC0 : 0 ≤ C := by linarith [(hC 0).1]
    refine ⟨24 * C, by positivity, fun n j hjM => ?_⟩
    obtain ⟨X, hX, h1, h2⟩ := sweep_maj (K := K) (Y := Y) (law := law) hj hl hC hjM
    have h3 := fun z hz => (rows_match (theRun S j₀ K Y law) n j z.1 z.2 sh ((S.z n).H.clock_pos _) (h1 z hz)).2
    choose V hV1 hV2 using h3
    let V' : (theRun S j₀ K Y law).Ω → ℝ → Torus3D ((theRun S j₀ K Y law).L n) → ℂ := fun ω E =>
      if h : (ω, E) ∈ (theRun S j₀ K Y law).S n then V (ω, E) h else 0
    have hV' : ∀ z (hz : z ∈ (theRun S j₀ K Y law).S n), V' z.1 z.2 = V z hz := fun z hz => dite_eq_left hz
    refine ⟨V', fun ω E x => ?_, ?_, ?_, ?_⟩
    · by_cases h : (ω, E) ∈ (theRun S j₀ K Y law).S n
      · rw [hV' (ω, E) h]; exact hV1 _ h x
      · rw [show V' ω E = 0 from dite_eq_right h]; exact norm_zero.trans_le zero_le_one
    · refine semi_of_maj hX h2 (key hC0 n j) fun z hz => ?_
      have h := (hV2 z hz).1
      rw [← hV' z hz] at h; exact h
    · refine semi_of_maj hX h2 (key hC0 n j) fun z hz => ?_
      have h := (hV2 z hz).2.1
      rw [← hV' z hz] at h; exact h
    · refine semi_of_maj hX h2 (key hC0 n j) fun z hz => ?_
      have h := (hV2 z hz).2.2
      rw [← hV' z hz] at h; exact h

end Run

end

end Anderson3D.BdryRun
