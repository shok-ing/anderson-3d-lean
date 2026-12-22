import Anderson3D.VarStepSweep
import Anderson3D.DiffuIface
import Anderson3D.BdryRunData

/-! Records, energies and endpoint of the run; the only input is `StepErrs`, proved for the runs in `seq_stepErrs`. -/

namespace Anderson3D.BdryRun

open scoped BigOperators ENNReal Matrix
open Set Filter Topology MeasureTheory ProbabilityTheory
open Anderson3D Anderson3D.StageState Anderson3D.TraceBridge Anderson3D.VarStep Anderson3D.AugSweep Anderson3D.Operator
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.Dens.OmitTail Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Sched Anderson3D.GapC Anderson3D.GapCGlue Anderson3D.GapA.Exec Anderson3D.Buf0 Anderson3D.Bdry Anderson3D.Diffu
open AndersonTools

noncomputable section

/-! ## 6. Records, energies and endpoint of the run -/

section Step

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- The error of stage `n` at clock `t`: a geometric sequence and a power of the clock. It grows with `C`. -/
def stepErr (C t : ℝ) (n : ℕ) : ℝ := C * ((1 - (C + 1)⁻¹) ^ n + t ^ C⁻¹)

/-- **Input S**: the errors of one late stage which hold for every sample, with one constant `C`,
at clocks at most `1/C`. The three fields are `Records.K_small`, `Records.p_step`, `Energy.affine`. -/
structure StepErrs (V : ViolRows c) (C : ℝ) : Prop where
  one : 1 ≤ C
  K_small : ∀ (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G₀ : DagRow z (stdT c.k c.D z) N n₀) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (n : ℕ) (hn : n ≤ z.H.m), Late z n → z.H.clock n ≤ C⁻¹ → ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G → ∀ ω : z.Om,
      Traces.OpNormLe ((recOf ((runOf (V.rows z) G ω n hn).state E)).K (z.H.clock n)) (stepErr C (z.H.clock n) n)
  p_step : ∀ (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G₀ : DagRow z (stdT c.k c.D z) N n₀) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (n : ℕ) (hn : n + 1 ≤ z.H.m), Late z n → z.H.clock n ≤ C⁻¹ → ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G → ∀ ω : z.Om,
      ∀ x ∈ ((runOf (V.rows z) G ω (n + 1) hn).state E).activeSet,
        |(recOf ((runOf (V.rows z) G ω (n + 1) hn).state E)).p x -
          (recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E)).p x| ≤
          stepErr C (z.H.clock n) n * |(recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E)).p x|
  affine : ∀ (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G₀ : DagRow z (stdT c.k c.D z) N n₀) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (n : ℕ) (hn : n + 1 ≤ z.H.m), Late z n → z.H.clock n ≤ C⁻¹ → ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G → ∀ ω : z.Om,
      let r := recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E)
      let r' := recOf ((runOf (V.rows z) G ω (n + 1) hn).state E)
      ∀ f, r'.Neutral f →
        let Z := z.P.q * r.inv (z.H.clock n) f + (1 - z.P.q) * ∑ x, ‖f x‖ ^ 2 / r.p x ^ 2
        (1 - stepErr C (z.H.clock n) n) * Z ≤ r'.inv (z.H.clock (n + 1)) f ∧
          r'.inv (z.H.clock (n + 1)) f ≤ (1 + stepErr C (z.H.clock n) n) * Z

end Step

lemma rateExp_pos : 0 < rateExp := by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num
lemma rateExp_le_one : rateExp ≤ 1 := by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num

/-- The common ratio of the errors. -/
def eRat (A β : ℝ) : ℝ := max (β ^ min A⁻¹ rateExp) (1 - (A + 1)⁻¹)

/-- The errors of the stages. -/
def eSeq (A β : ℝ) (j₀ j : ℕ) : ℝ := 2 * A * eRat A β ^ (j₀ + j)

lemma eRat_bounds {A β : ℝ} (hA : 1 ≤ A) (hβ0 : 0 < β) (hβ : β < 1) : 0 < eRat A β ∧ eRat A β < 1 :=
  ⟨lt_max_of_lt_left (Real.rpow_pos_of_pos hβ0 _), max_lt (Real.rpow_lt_one hβ0.le hβ (lt_min (by positivity) rateExp_pos))
    (sub_lt_self _ (by positivity))⟩

lemma pow_le_eRat {A β t x : ℝ} {i : ℕ} (hβ0 : 0 < β) (hβ : β < 1) (ht : 0 < t) (ht' : t ≤ β ^ i)
    (hx : min A⁻¹ rateExp ≤ x) (hx0 : 0 ≤ x) : t ^ x ≤ eRat A β ^ i := by
  have h0 : 0 < β ^ i := pow_pos hβ0 _
  have h1 : t ^ x ≤ (β ^ i) ^ min A⁻¹ rateExp := (Real.rpow_le_rpow ht.le ht' hx0).trans
    (Real.rpow_le_rpow_of_exponent_ge h0 (pow_le_one₀ hβ0.le hβ.le) hx)
  refine h1.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le, mul_comm, Real.rpow_mul hβ0.le, Real.rpow_natCast]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hβ0.le _) (le_max_left _ _) i

lemma eSeq_ge {A β t x B : ℝ} {j₀ j : ℕ} (hA : 1 ≤ A) (hβ0 : 0 < β) (hβ : β < 1) (ht : 0 < t) (ht' : t ≤ β ^ (j₀ + j))
    (hBA : B ≤ A) (hx : min A⁻¹ rateExp ≤ x) (hx0 : 0 ≤ x) : B * t ^ x ≤ eSeq A β j₀ j := by
  have h1 := pow_le_eRat hβ0 hβ ht ht' hx hx0
  have h2 := Real.rpow_nonneg ht.le x
  calc B * t ^ x ≤ (2 * A) * t ^ x := mul_le_mul_of_nonneg_right (by linarith) h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

lemma stepErr_le {A β t : ℝ} {j₀ j : ℕ} (hA : 1 ≤ A) (hβ0 : 0 < β) (hβ : β < 1) (ht : 0 < t) (ht' : t ≤ β ^ (j₀ + j)) :
    stepErr A t (j₀ + j) ≤ eSeq A β j₀ j := by
  have hA0 : 0 < A := by linarith
  have h1 := pow_le_eRat hβ0 hβ ht ht' (min_le_left A⁻¹ rateExp) (inv_pos.2 hA0).le
  have h3 : (0 : ℝ) ≤ 1 - (A + 1)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
  have h2 : (1 - (A + 1)⁻¹) ^ (j₀ + j) ≤ eRat A β ^ (j₀ + j) := pow_le_pow_left₀ h3 (le_max_right _ _) _
  calc stepErr A t (j₀ + j) ≤ A * (eRat A β ^ (j₀ + j) + eRat A β ^ (j₀ + j)) := mul_le_mul_of_nonneg_left (add_le_add h2 h1) hA0.le
    _ = _ := by rw [eSeq]; ring

lemma stepErr_mono {C C' t : ℝ} (hC : 1 ≤ C) (h : C ≤ C') (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) : stepErr C t n ≤ stepErr C' t n := by
  have h3 : (0 : ℝ) ≤ 1 - (C + 1)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
  have h4 : 1 - (C + 1)⁻¹ ≤ 1 - (C' + 1)⁻¹ := sub_le_sub_left (inv_anti₀ (by linarith) (by linarith)) _
  exact mul_le_mul h (add_le_add (pow_le_pow_left₀ h3 h4 n) (Real.rpow_le_rpow_of_exponent_ge ht ht1 (inv_anti₀ (by linarith) h)))
    (add_nonneg (pow_nonneg h3 n) (Real.rpow_nonneg ht.le _)) (by linarith)

lemma eSeq_nonneg {A β : ℝ} (hA : 1 ≤ A) (hβ0 : 0 < β) (hβ : β < 1) (j₀ j : ℕ) : 0 ≤ eSeq A β j₀ j :=
  mul_nonneg (by linarith) (pow_nonneg (eRat_bounds hA hβ0 hβ).1.le _)

lemma eSeq_summable {A β : ℝ} (hA : 1 ≤ A) (hβ0 : 0 < β) (hβ : β < 1) (j₀ : ℕ) : Summable (eSeq A β j₀) := by
  obtain ⟨h1, h2⟩ := eRat_bounds hA hβ0 hβ
  have h3 : eSeq A β j₀ = fun j => 2 * A * eRat A β ^ j₀ * eRat A β ^ j := by
    funext j; rw [eSeq, pow_add]; ring
  rw [h3]
  exact (summable_geometric_of_lt_one h1.le h2).mul_left _

/-- From some first stage on all errors are at most `1/4`. -/
lemma eSeq_small {A β : ℝ} (hA : 1 ≤ A) (hβ0 : 0 < β) (hβ : β < 1) : ∃ J, ∀ j₀, J ≤ j₀ → ∀ j, eSeq A β j₀ j ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := eRat_bounds hA hβ0 hβ
  have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one h1.le h2).const_mul (2 * A)
  rw [mul_zero] at h3
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h3.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num))
  exact ⟨J, fun j₀ hj j => hJ _ (hj.trans (Nat.le_add_right _ _))⟩

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}
  (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M)

/-- Lower and upper constants of the records; they depend on the band only. -/
def loC : ℝ := min (min (S.z 0).P.c_A (S.z 0).P.c_r) (min (1 / 2) (S.z 0).P.c_broad)

@[inherit_doc loC]
def hiC : ℝ := max (max (S.z 0).P.C_A (S.z 0).P.C_r) (4 * (S.z 0).P.C_broad)

lemma loC_pos : 0 < loC S :=
  lt_min (lt_min (S.z 0).P.hcA_pos (S.z 0).P.hcr_pos) (lt_min (by norm_num) (S.z 0).P.hcbroad_pos)

variable {S} {j₀ : ℕ} {K : Coup S} {Y : EnvD K.Ω (side S)} {law : Kernel ℝ Y.Env}

lemma beta_pos (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) : 0 < β := by linarith [(S.c 0).k.hq_lo, S.q_lt 0]

lemma step_q (n j : ℕ) : (S.z n).H.clock (j₀ + (j + 1)) / (S.z n).H.clock (j₀ + j) = (S.z n).P.q := S.step_eq n (j₀ + j)

lemma inv_nonneg' {L : ℕ} [NeZero L] (r : StageRec L) (t : ℝ) (f : Torus3D L → ℂ) : 0 ≤ r.inv t f := by
  unfold StageRec.inv SweepCommit.dualForm
  by_cases h : BddAbove {y : ℝ | ∃ g : Torus3D L → ℂ, y = 2 * (Traces.cInner f g).re - r.dir t g}
  · refine le_csSup h ⟨0, ?_⟩
    simp [Traces.cInner, StageRec.dir]
  · exact (Real.sSup_of_not_bddAbove h).ge

/-- The part of the run at one retained pair. -/
lemma run_eq {n i : ℕ} (hi : i ≤ (S.z n).H.m) (ω : (S.z n).Om) (E : ℝ) : runS S n ω i E =
    (runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) ω i hi).state E := congrFun (runS_eq S hi ω) E

set_option maxHeartbeats 1600000 in
/-- **Records of the run.** `A` is one constant for the whole sequence. -/
theorem run_records (hβ : β < 1) (hj : ∀ n, j₀ ≤ (S.z n).H.m) (hl : ∀ n j, j₀ ≤ j → Late (S.z n) j) {A : ℝ}
    (hs : ∀ n j, j₀ ≤ j → (S.z n).H.clock j ≤ A⁻¹) (h1 : ∀ n, StepErrs (S.extra n).viol A) (h2 : (S.z 0).P.C_r ^ 2 ≤ A) :
    (theRun S j₀ K Y law).Records (loC S) (hiC S) (eSeq A β j₀) := by
  have hβ0 := beta_pos S
  have key : ∀ n j, stepErr A ((S.z n).H.clock (j₀ + j)) (j₀ + j) ≤ eSeq A β j₀ j := fun n j =>
    stepErr_le (h1 0).one hβ0 hβ ((S.z n).H.clock_pos _) (S.clock_le_pow n _)
  constructor
  · intro n j _ z hz x hx
    rw [run_st hz] at hx ⊢
    exact rec_supp _ hx
  · intro n j hjM z hz x hx
    rw [run_st hz] at hx ⊢
    obtain ⟨k1, k2, k3, k4⟩ := rec_bounds (run_leg hj hjM hz).1 hx
    exact ⟨((min_le_left _ _).trans (min_le_left _ _)).trans k1, k2.trans ((le_max_left _ _).trans (le_max_left _ _)),
      ((min_le_left _ _).trans (min_le_right _ _)).trans k3, k4.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · intro n j hjM z hz
    rw [run_st hz, run_st hz]
    exact run_anti (j := j₀ + j) (le_m (j := j + 1) hj (Nat.succ_le_of_lt hjM)) _ hz.2
  · intro n z hz
    have hL := (run_leg hj le_rfl hz).1.active_frac
    unfold RunData.fin
    rw [run_st hz]
    have h3 : ((side S n : ℕ) : ℝ) ^ 3 ≤ 2 * ((runS S n (K.π n z.1) (j₀ + (theRun S j₀ K Y law).M n) z.2).activeSet.card : ℝ) := by
      exact_mod_cast hL
    have h4 : loC S ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h5 : (0 : ℝ) ≤ ((side S n : ℕ) : ℝ) ^ 3 := by positivity
    calc loC S * ((side S n : ℕ) : ℝ) ^ 3 ≤ 1 / 2 * ((side S n : ℕ) : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h4 h5
      _ ≤ _ := by change _ ≤ ((runS S n (K.π n z.1) (j₀ + (theRun S j₀ K Y law).M n) z.2).activeSet.card : ℝ); linarith
  · intro n j hjM z hz
    rw [run_st hz]
    exact rec_symm (run_leg hj hjM hz).1
  · intro n j hjM z hz
    rw [run_st hz, ← (run_leg hj hjM hz).2]
    exact rec_ward (run_leg hj hjM hz).1
  · intro n j hjM z hz x
    rw [run_st hz]
    refine (rec_reset (run_leg hj hjM hz).1 x).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [(run_leg hj hjM hz).2]
    have h3 := eSeq_ge (x := 1) (h1 0).one hβ0 hβ ((S.z n).H.clock_pos (j₀ + j)) (S.clock_le_pow n (j₀ + j)) h2
      ((min_le_right _ _).trans rateExp_le_one) zero_le_one
    rw [Real.rpow_one] at h3
    exact h3
  · intro n j hjM z hz x hx
    have hm : j₀ + j + 1 ≤ (S.z n).H.m := le_m (j := j + 1) hj (Nat.succ_le_of_lt hjM)
    rw [run_st hz] at hx ⊢
    rw [run_st hz]
    rw [run_eq (i := j₀ + (j + 1)) hm] at hx ⊢
    rw [run_eq (Nat.le_of_succ_le hm)]
    have hp : 0 ≤ (recOf ((runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) (K.π n z.1) (j₀ + j)
        (Nat.le_of_succ_le hm)).state z.2)).p x := by
      by_cases h0 : x ∈ ((runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) (K.π n z.1) (j₀ + j) (Nat.le_of_succ_le hm)).state z.2).activeSet
      · have hleg := (run_leg (j := j) hj hjM.le hz).1
        rw [run_eq (Nat.le_of_succ_le hm)] at hleg
        obtain ⟨k1, -, k3, -⟩ := rec_bounds hleg h0
        exact div_nonneg ((S.z n).P.hcr_pos.le.trans k3) ((S.z n).P.hcA_pos.le.trans k1)
      · obtain ⟨k1, k2, -⟩ := rec_supp _ h0
        unfold StageRec.p; rw [k1, k2, div_zero]
    have h3 := (h1 n).p_step (S.z n) (dag0 S n) _ (j₀ + j) hm (hl n _ (Nat.le_add_right _ _)) (hs n _ (Nat.le_add_right _ _)) z.2 hz.2.1
      (by exact_mod_cast hz.2.2) (K.π n z.1) x hx
    rw [abs_of_nonneg hp] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (key n j) hp)
  · intro n j hjM z hz
    rw [run_st hz, run_eq (le_m hj hjM)]
    exact Traces.opNormLe_mono ((h1 n).K_small (S.z n) (dag0 S n) _ (j₀ + j) (le_m hj hjM) (hl n _ (Nat.le_add_right _ _)) (hs n _ (Nat.le_add_right _ _)) z.2
      hz.2.1 (by exact_mod_cast hz.2.2) (K.π n z.1)) (key n j)

lemma clock_zero (n : ℕ) : σ ^ 2 ≤ (S.z n).H.clock 0 ∧ (S.z n).H.clock 0 ≤ 4 * σ ^ 2 := by
  have h1 := S.clock_eq n 0
  rw [pow_zero, mul_one] at h1
  have h2 : (S.c n).k.q ^ (S.z n).H.m ≤ 3 / 4 := (S.z n).H.hqm_le
  have h3 : 0 < (S.c n).k.q ^ (S.z n).H.m := pow_pos (by linarith [(S.c n).k.hq_lo]) _
  have h4 := sq_nonneg σ
  rw [h1]
  exact ⟨by rw [le_div_iff₀ (by linarith)]; nlinarith, by rw [div_le_iff₀ (by linarith)]; nlinarith⟩

set_option maxHeartbeats 1600000 in
/-- **Energy bounds of the run**, with `θ = σ²`. -/
theorem run_energy (hβ : β < 1) (hj : ∀ n, j₀ ≤ (S.z n).H.m) (hl : ∀ n j, j₀ ≤ j → Late (S.z n) j) {A : ℝ}
    (hs : ∀ n j, j₀ ≤ j → (S.z n).H.clock j ≤ A⁻¹) (h1 : ∀ n, StepErrs (S.extra n).viol A) :
    (theRun S j₀ K Y law).Energy (loC S) (hiC S) (σ ^ 2) (eSeq A β j₀) := by
  have hβ0 := beta_pos S
  have key : ∀ n j, stepErr A ((S.z n).H.clock (j₀ + j)) (j₀ + j) ≤ eSeq A β j₀ j := fun n j =>
    stepErr_le (h1 0).one hβ0 hβ ((S.z n).H.clock_pos _) (S.clock_le_pow n _)
  constructor
  · intro n j hjM z hz f hf
    rw [run_st hz] at hf ⊢
    obtain ⟨g1, g2⟩ := run_leg hj hjM hz
    obtain ⟨k1, k2⟩ := rec_broad g1 (clock_zero n).1 (clock_zero n).2 hf
    rw [g2] at k1 k2
    have hX : 0 ≤ Traces.vecNormSq f + σ ^ 2 * (theRun S j₀ K Y law).t n j * TrialUpdates.torusInvLap (side S n) f :=
      add_nonneg (Traces.vecNormSq_nonneg f) (mul_nonneg (mul_nonneg (sq_nonneg _) ((S.z n).H.clock_pos _).le) (invLap_nonneg _ _))
    exact ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hX).trans k1,
      k2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hX)⟩
  · intro n j hjM z hz f hf
    have hm : j₀ + j + 1 ≤ (S.z n).H.m := le_m (j := j + 1) hj (Nat.succ_le_of_lt hjM)
    have hq : (theRun S j₀ K Y law).q n j = (S.z n).P.q := step_q n j
    rw [run_st hz] at hf ⊢
    rw [run_st hz, hq]
    rw [run_eq (i := j₀ + (j + 1)) hm] at hf ⊢
    rw [run_eq (Nat.le_of_succ_le hm)]
    obtain ⟨k1, k2⟩ := (h1 n).affine (S.z n) (dag0 S n) _ (j₀ + j) hm (hl n _ (Nat.le_add_right _ _)) (hs n _ (Nat.le_add_right _ _)) z.2 hz.2.1
      (by exact_mod_cast hz.2.2) (K.π n z.1) f hf
    have hw : 0 ≤ 1 - (S.z n).P.q := by linarith [(S.z n).P.hq_lt1]
    have hZ : 0 ≤ (S.z n).P.q * (recOf ((runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) (K.π n z.1) (j₀ + j)
        (Nat.le_of_succ_le hm)).state z.2)).inv ((S.z n).H.clock (j₀ + j)) f + (1 - (S.z n).P.q) *
        ∑ x, ‖f x‖ ^ 2 / (recOf ((runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) (K.π n z.1) (j₀ + j)
        (Nat.le_of_succ_le hm)).state z.2)).p x ^ 2 :=
      add_nonneg (mul_nonneg (S.z n).P.hq0.le (inv_nonneg' _ _ _)) (mul_nonneg hw (Finset.sum_nonneg fun x _ => by positivity))
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith [key n j]) hZ).trans k1,
      k2.trans (mul_le_mul_of_nonneg_right (by linarith [key n j]) hZ)⟩

lemma runW_in {n : ℕ} {ω : (S.z n).Om} {E : ℝ} {x : Torus3D (side S n)} (hE : E ∈ goodE S n)
    (hx : x ∈ (runS S n ω (S.z n).H.m E).activeSet) : runW S n ω E x = ((runS S n ω (S.z n).H.m E).site x).rExact :=
  (indicator_of_mem hE _).trans (ite_eq_left hx)

lemma runW_out {n : ℕ} {ω : (S.z n).Om} (E : ℝ) {x : Torus3D (side S n)}
    (hx : x ∉ (runS S n ω (S.z n).H.m E).activeSet) : runW S n ω E x = 0 := by
  by_cases hE : E ∈ goodE S n
  · exact (indicator_of_mem hE _).trans (ite_eq_right hx)
  · exact indicator_of_notMem hE _

set_option maxHeartbeats 1600000 in
/-- **Endpoint of the run.** -/
theorem run_endpoint (hj : ∀ n, j₀ ≤ (S.z n).H.m) : (theRun S j₀ K Y law).Endpoint (hiC S) (seqTail N) := by
  have hM : ∀ n, j₀ + (theRun S j₀ K Y law).M n = (S.z n).H.m := fun n => Nat.add_sub_cancel' (hj n)
  have hfin : ∀ n, ∀ z ∈ (theRun S j₀ K Y law).S n,
      (theRun S j₀ K Y law).fin n z.1 z.2 = recOf (runS S n (K.π n z.1) (S.z n).H.m z.2) := fun n z hz => by
    unfold RunData.fin
    rw [run_st hz, hM]
  have hbad : ∀ n, ∀ z ∈ (theRun S j₀ K Y law).S n, (runS S n (K.π n z.1) (S.z n).H.m z.2).pendingSet = ∅ ∧
      ∀ r : ℕ, 1 ≤ r → 4 * r + 4 < (S.z n).H.L →
        (torusGoodSet (S.z n).H.L (runS S n (K.π n z.1) (S.z n).H.m z.2).activeSet r)ᶜ ⊆
          (S.R n).mV (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut (S.z n) r (fullOmegaFlips (K.π n z.1)) ∪
            (S.R n).mY (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut (S.z n) r (K.π n z.1) := fun n z hz => by
    have h1 := ((S.mask n).bad (K.π n z.1)).resolve_left hz.1 z.2 hz.2.1 ((runS_final S n (K.π n z.1)).2 z.2 hz.2)
    rwa [(runS_final S n (K.π n z.1)).1] at h1
  constructor
  · intro n z hz x hx
    rw [hfin n z hz] at hx
    exact runW_out _ hx
  · intro n z hz x
    rw [hfin n z hz]
    by_cases hx : x ∈ (runS S n (K.π n z.1) (S.z n).H.m z.2).activeSet
    · exact (congrArg Complex.im (runW_in hz.2 hx)).trans (ite_eq_left hx).symm
    · exact (congrArg Complex.im (runW_out _ hx)).trans (ite_eq_right hx).symm
  · intro n z hz x
    change ‖runW S n (K.π n z.1) z.2 x‖ ≤ _
    have h1 := (runS_legal S le_rfl (K.π n z.1) hz.2).2
    by_cases hx : x ∈ (runS S n (K.π n z.1) (S.z n).H.m z.2).activeSet
    · rw [runW_in hz.2 hx]
      exact (h1.r_bounds x hx).2.2.trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [runW_out _ hx, norm_zero]
      exact ((S.z 0).P.hcr_pos.le.trans (S.z 0).P.hcr_le).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro n z hz
    obtain ⟨hs, h1⟩ := runS_legal S le_rfl (K.π n z.1) hz.2
    have hev : (runS S n (K.π n z.1) (S.z n).H.m z.2).E = z.2 := by
      have h := repairedFinal_evalE (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) (K.π n z.1) hz.2.1
        ((runS_final S n (K.π n z.1)).2 z.2 hz.2)
      rwa [(runS_final S n (K.π n z.1)).1] at h
    obtain ⟨-, -, -, -, e5, -, -⟩ := legal_endpoint_implies_realize (S.z n).P (S.z n).H _ _ h1 hs (hbad n z hz).1
    refine ⟨(runS S n (K.π n z.1) (S.z n).H.m z.2).fullRes, ?_, fun x y => ?_⟩
    · have hσ : (S.z n).P.σ = σ := S.sigma n
      rw [hev, hσ, sub_sub] at e5
      refine (congrArg (fun A : Matrix (Torus3D (side S n)) (Torus3D (side S n)) ℂ => A * (runS S n (K.π n z.1) (S.z n).H.m z.2).fullRes) ?_).trans e5
      congr 1
      rw [← Matrix.diagonal_one, Matrix.smul_eq_diagonal_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
      congr 1
      funext x
      rw [run_T hj]
      change (z.2 : ℂ) + ((S.z n).H.clock (S.z n).H.m : ℂ) * runW S n (K.π n z.1) z.2 x = _
      by_cases hx : x ∈ (runS S n (K.π n z.1) (S.z n).H.m z.2).activeSet
      · rw [runW_in hz.2 hx]; exact congrArg₂ (· + ·) (mul_one _).symm (ite_eq_left hx).symm
      · rw [runW_out _ hx]; exact congrArg₂ (· + ·) (mul_one _).symm ((mul_zero _).trans (ite_eq_right hx).symm)
    · rw [hfin n z hz]; rfl
  · intro n r z hz x hx
    rw [hfin n z hz]
    by_contra hc
    refine hx ?_
    change x ∈ seqCover S n r _ _
    unfold seqCover
    split_ifs with h
    · have h2 := (hbad n z hz).2 r h.1 h.2 (Finset.mem_compl.2 hc)
      change x ∈ (S.R n).mV (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut (S.z n) r (fullOmegaFlips (K.π n z.1)) ∪
        (S.R n).mY (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut (S.z n) r
          ((S.R n).smp (S.z n) (Coup.sg n (K.π n z.1)) (Coup.ax n (K.π n z.1)))
      rw [Coup.smp_eq]
      exact h2
    · exact Finset.mem_univ x
  · exact fun r => K.cov_small r
  · exact seqTail_lim S

end Run

end

end Anderson3D.BdryRun
