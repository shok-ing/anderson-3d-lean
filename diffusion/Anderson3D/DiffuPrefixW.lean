import Anderson3D.DiffuPrefixRem

/-!
# Final damping and true signs from the records of a late stage

At a late stage `s` of the finished run, for every sample and every energy off the cuts such that no site is pending at the end:

* `fin_late` : a site active at the end is coupled after stage `s`, its report there has the true sign, and its exact field
  has moved by at most `fieldErr` since then.
* `recW`, `W_avg` : the field at the end is, in the mean over the torus, within `C_r² fieldErr + C_r remTail` of the field of stage `s`.
* `recV`, `V_avg` : the true sign is, in the mean over the torus, within `2 remTail` of the sign of the stored report of stage `s`.
* `pending_of_good` : no site is pending at the end outside the event that all masks are full.
* `exists_WV_run` : both along a sequence of horizons, with one bound `δ s → 0`.
-/

open scoped BigOperators Matrix Topology
open Set Filter
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow Anderson3D.Buf0
open Anderson3D.GapC Anderson3D.OrdinaryTile.GapAPre Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.GapCGlue
open AndersonTools Anderson3D.Operator

namespace Anderson3D.DiffuEx

noncomputable section

/-! ## 1. Algebra -/

/-- The field from the report and `κ⁻¹`. -/
lemma field_close {r r' : ℂ} {α α' Cr Ck e₁ e₂ : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (hk : (α : ℂ) + r⁻¹ ≠ 0)
    (hk' : (α' : ℂ) + r'⁻¹ ≠ 0) (h1 : ‖r‖ ≤ Cr) (h1' : ‖r'‖ ≤ Cr) (h2 : ‖(α : ℂ) + r⁻¹‖ ≤ Ck)
    (h2' : ‖(α' : ℂ) + r'⁻¹‖ ≤ Ck) (he₁ : |α' - α| ≤ e₁) (he₂ : ‖coreR α' r' - coreR α r‖ ≤ e₂) :
    ‖r' - r‖ ≤ Cr ^ 2 * (Ck ^ 2 * e₂ + e₁) := by
  have hC : 0 ≤ Cr := (norm_nonneg _).trans h1
  have hK : 0 ≤ Ck := (norm_nonneg _).trans h2
  unfold coreR at he₂
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (α : ℂ) + r⁻¹ := ⟨_, rfl⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = (α' : ℂ) + r'⁻¹ := ⟨_, rfl⟩
  rw [← hκ] at hk h2 he₂
  rw [← hκ'] at hk' h2' he₂
  have e1 : r' - r = r * r' * (κ * κ' * (κ'⁻¹ - κ⁻¹) + ((α' - α : ℝ) : ℂ)) := by
    have h3 : κ * κ' * (κ'⁻¹ - κ⁻¹) = κ - κ' := by field_simp
    rw [h3, hκ, hκ']; push_cast; field_simp; ring
  have h4 : ‖κ * κ' * (κ'⁻¹ - κ⁻¹) + ((α' - α : ℝ) : ℂ)‖ ≤ Ck ^ 2 * e₂ + e₁ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [Complex.norm_real]; exact he₁))
    rw [norm_mul, norm_mul, sq]
    exact mul_le_mul (mul_le_mul h2 h2' (norm_nonneg _) hK) he₂ (norm_nonneg _) (by positivity)
  rw [e1, norm_mul, norm_mul, sq]
  exact mul_le_mul (mul_le_mul h1 h1' (norm_nonneg _) hC) h4 (norm_nonneg _) (by positivity)

/-- The report at the end and the report of an earlier clock, same sign. -/
lemma report_close {σ R t T l s : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) (hs : |s| = 1) (hT : 0 ≤ T) (hTt : T ≤ t)
    (h1 : (σ * s) ^ 2 + T = l) (h2 : (s * R) ^ 2 + t = l) : |σ * s - s * R| ≤ t / σ := by
  have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have h3 : σ ^ 2 - R ^ 2 = t - T := by
    have e1 : (σ * s) ^ 2 = σ ^ 2 := by rw [mul_pow, hs2, mul_one]
    have e2 : (s * R) ^ 2 = R ^ 2 := by rw [mul_pow, hs2, one_mul]
    linarith
  have h4 : R ≤ σ := by nlinarith
  rw [show σ * s - s * R = s * (σ - R) by ring, abs_mul, hs, one_mul, abs_of_nonneg (by linarith), le_div_iff₀ hσ]
  nlinarith [mul_nonneg (sub_nonneg.2 h4) hR]

/-! ## 2. One late stage and the end -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

section Run

variable {z : Hz k} {T : StoredData z.I} (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

/-- No planned flip between a late stage and a stage at which the site is coupled. -/
theorem run_sign (ω : z.Om) {s : ℕ} (m : ℕ) (hsm : s ≤ m) (hm : m ≤ z.H.m) (hl : Late z s) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω m hm).cuts : Set ℝ)) {i : Torus3D z.H.L}
    (hi : (((run3 L h1 h2 h3 h4 h5 G ω m hm).state E).site i).kind = .coupled) :
    (((run3 L h1 h2 h3 h4 h5 G ω s (hsm.trans hm)).state E).site i).kind = .coupled ∧
      planSign ω s i = planSign ω m i := by
  induction m, hsm using Nat.le_induction with
  | base => exact ⟨hi, rfl⟩
  | succ m hsm ih =>
    have g := ih (Nat.le_of_succ_le hm) (fun h => hc (run_cuts_step L h1 h2 h3 h4 h5 G ω m hm h))
      (run_core_step L h1 h2 h3 h4 h5 G ω m hm hE hc hi).1
    exact ⟨g.1, g.2.trans (run_noflip L h1 h2 h3 h4 h5 G ω m hm (hl.mono hsm) hE hc hi)⟩

/-- The report of a coupled site of the run. -/
lemma run_report (ω : z.Om) (s : ℕ) (hs : s ≤ z.H.m) (hs0 : s ≠ 0) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω s hs).cuts : Set ℝ)) {i : Torus3D z.H.L}
    (hi : (((run3 L h1 h2 h3 h4 h5 G ω s hs).state E).site i).kind = .coupled) :
    (((run3 L h1 h2 h3 h4 h5 G ω s hs).state E).site i).a =
      Anderson3D.signVal (planSign ω s i) * Replay.reportMag z.P.σ z.P.q z.H.m s :=
  ((run3 L h1 h2 h3 h4 h5 G ω s hs).buf.1.2.sign_cons E hE hc i hi).trans
    (stageReportAt_eq_planSign z.P z.H ω i hs0)

end Run

/-- Change of the exact field after stage `s`. -/
def fieldErr (Ck c ρ β σ : ℝ) (s : ℕ) : ℝ := Ck ^ 2 * (c * ρ ^ s) + β ^ s / σ

/-- A site coupled at the end is coupled after stage `s`, and `κ⁻¹` has moved by a geometric tail. -/
lemma fin_core (R : Rows k) (z : Hz k) (ω : z.Om) {s : ℕ} (hs : s ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω z.H.m le_rfl).cuts : Set ℝ)) {i : Torus3D z.H.L}
    (hk : ((finSt R z ω z.H.m le_rfl E).site i).kind = .coupled) :
    ((finSt R z ω s hs E).site i).kind = .coupled ∧
      ‖coreR ((finSt R z ω z.H.m le_rfl E).site i).a ((finSt R z ω z.H.m le_rfl E).site i).rExact -
        coreR ((finSt R z ω s hs E).site i).a ((finSt R z ω s hs E).site i).rExact‖ ≤
        stepK k / (1 - sumRho k) * sumRho k ^ s := by
  have hcore := core_sum (S0 := z.S0) (I := R.inp z) (e := stepBd z) ω (i := i)
    (fun n hn hc hk => fin_core_step (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
      (R.dag z) (R.hDag z).mid ω n hn hE hc hk) hs le_rfl hc hk
  exact ⟨hcore.1, hcore.2.trans (stepBd_sum_le z s z.H.m)⟩

/-- The report after a late stage of a site coupled at the end has the true sign. -/
lemma fin_sign (R : Rows k) (z : Hz k) (ω : z.Om) {s : ℕ} (hs : s ≤ z.H.m) (hl : Late z s) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω z.H.m le_rfl).cuts : Set ℝ))
    (hc' : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω s hs).cuts : Set ℝ)) {i : Torus3D z.H.L}
    (hk : ((finSt R z ω z.H.m le_rfl E).site i).kind = .coupled) :
    ((finSt R z ω s hs E).site i).a =
      Anderson3D.signVal (fullOmegaTrueSign ω i) * Replay.reportMag z.P.σ z.P.q z.H.m s := by
  have e := fun n hn => fin3_eq (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
    (R.dag z) (R.hDag z).mid ω n hn
  have key : ∀ (N : StageExecAcc z.P z.H (fullOmegaTrueSign ω) z.H.m) (M : StageExecAcc z.P z.H (fullOmegaTrueSign ω) s),
      N = (run3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω
        z.H.m le_rfl).toStageExecAcc →
      M = (run3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω
        s hs).toStageExecAcc →
      E ∉ (N.cuts : Set ℝ) → E ∉ (M.cuts : Set ℝ) → ((N.state E).site i).kind = .coupled →
      ((M.state E).site i).a =
        Anderson3D.signVal (fullOmegaTrueSign ω i) * Replay.reportMag z.P.σ z.P.q z.H.m s := by
    rintro _ _ rfl rfl g1 g2 g3
    obtain ⟨f1, f2⟩ := run_sign (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
      (R.dag z) ω z.H.m hs le_rfl hl hE g1 g3
    have f3 := run_report (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
      (R.dag z) ω s hs (by have := hl.one_le; omega) hE g2 f1
    rw [f2, planSign_horizon ω i z.H.hm_pos] at f3
    exact f3
  exact key _ _ (e _ _) (e _ _) hc hc' hk

/-- Comparison of the fields of two legal states at a site coupled in both, with the same sign of the report. -/
lemma legal_field_close {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {Q Q' : GlobalStageState H.L}
    (m2 : LegalStageBoundary P H η Q) (n2 : LegalStageBoundary P H η Q') {s : ℕ} (hs : s ≤ H.m) (m1 : Q.stage = H.m)
    (n1 : Q'.stage = s) {i : Torus3D H.L} (hi : i ∈ Q.activeSet) (hi' : i ∈ Q'.activeSet)
    (hk : (Q.site i).kind = .coupled) (hk' : (Q'.site i).kind = .coupled) {ρ x y : ℝ} (hρ : 0 < ρ)
    (hae : (Q.site i).a = P.σ * Anderson3D.signVal (η i)) (hsign : (Q'.site i).a = Anderson3D.signVal (η i) * ρ)
    (hx : H.clock s ≤ x)
    (hcore : ‖coreR (Q.site i).a (Q.site i).rExact - coreR (Q'.site i).a (Q'.site i).rExact‖ ≤ y) :
    ‖(Q.site i).rExact - (Q'.site i).rExact‖ ≤ P.C_r ^ 2 * (P.C_κ ^ 2 * y + x / P.σ) := by
  have r1 := m2.r_bounds i hi
  have r2 := n2.r_bounds i hi'
  have k1 := m2.kappa_bounds i hi hk
  have k2 := n2.kappa_bounds i hi' hk'
  have hcr := P.hcr_pos
  have hck := P.hcκ_pos
  have ne : ∀ {w : ℂ}, 0 < w.im → w ≠ 0 := fun h h' => by rw [h', Complex.zero_im] at h; exact h.false
  have ne' : ∀ {w : ℂ}, 0 < -w.im → w ≠ 0 := fun h h' => by rw [h', Complex.zero_im, neg_zero] at h; exact h.false
  refine field_close (ne (hcr.trans_le r2.1)) (ne (hcr.trans_le r1.1)) (ne' (hck.trans_le k2.1)) (ne' (hck.trans_le k1.1))
    r2.2.2 r1.2.2 k2.2.2 k1.2.2 (le_trans ?_ (div_le_div_of_nonneg_right hx P.hσ0.le)) hcore
  have t1 := m2.coupled_cons i hi hk
  have t2 := n2.coupled_cons i hi' hk'
  rw [hae, m2.t_eq, m1] at t1
  rw [hsign, n2.t_eq, n1] at t2
  rw [hae, hsign]
  exact report_close P.hσ0 hρ.le (abs_signVal _) (H.clock_pos _).le (GapCLegal.clock_antitone H hs) t1 t2

/-- **A site active at the end, seen from a late stage.** -/
theorem fin_late (R : Rows k) (z : Hz k) {β : ℝ} (hq : k.q ≤ β) (ω : z.Om) {s : ℕ} (hs : s ≤ z.H.m) (hl : Late z s) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω z.H.m le_rfl).cuts : Set ℝ))
    (hpend : (finSt R z ω z.H.m le_rfl E).pendingSet = ∅) {i : Torus3D z.H.L}
    (hi : i ∈ (finSt R z ω z.H.m le_rfl E).activeSet) :
    i ∈ (finSt R z ω s hs E).activeSet ∧
      (((finSt R z ω s hs E).site i).kind ≠ .auxiliary ∧
        ∃ ρ, 0 < ρ ∧ ((finSt R z ω s hs E).site i).a = Anderson3D.signVal (fullOmegaTrueSign ω i) * ρ) ∧
      ‖((finSt R z ω z.H.m le_rfl E).site i).rExact - ((finSt R z ω s hs E).site i).rExact‖ ≤
        z.P.C_r ^ 2 * fieldErr z.P.C_κ (stepK k / (1 - sumRho k)) (sumRho k) β z.P.σ s := by
  have hc' : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω s hs).cuts : Set ℝ) := fun h =>
    hc (run_cuts_mono (P := z.P) (H := z.H) (S0 := z.S0) (I := R.inp z) ω s hs z.H.m hs le_rfl h)
  obtain ⟨m1, m2⟩ : (finSt R z ω z.H.m le_rfl E).stage = z.H.m ∧
      LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) (finSt R z ω z.H.m le_rfl E) :=
    (repairedRun z.P z.H z.S0 (R.inp z) ω z.H.m le_rfl).legal E hE hc
  obtain ⟨n1, n2⟩ : (finSt R z ω s hs E).stage = s ∧
      LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) (finSt R z ω s hs E) :=
    (repairedRun z.P z.H z.S0 (R.inp z) ω s hs).legal E hE hc'
  obtain ⟨hk, hae⟩ := m2.endpoint_clean m1 hpend i hi
  obtain ⟨hk', hcore⟩ := fin_core R z ω hs hE hc hk
  have hsign := fin_sign R z ω hs hl hE hc hc' hk
  have hmag := reportMag_pos z.P z.H hl.one_le
  have hx : z.H.clock s ≤ β ^ s := (clock_le_q_pow z s).trans (pow_le_pow_left₀ (by linarith [k.hq_lo]) hq s)
  have hi' : i ∈ (finSt R z ω s hs E).activeSet :=
    Anderson3D.GapA.Exec.mem_active_of_ne (by rw [hk']; exact fun h => by cases h)
  exact ⟨hi', ⟨(by rw [hk']; exact fun h => by cases h), _, hmag, hsign⟩, legal_field_close m2 n2 hs m1 n1 hi hi' hk hk' hmag hae hsign hx hcore⟩

/-! ## 3. Averages -/

/-- The exact field of a state, zero off the active set. -/
def recW {L : ℕ} [NeZero L] (S : GlobalStageState L) (x : Torus3D L) : ℂ :=
  if x ∈ S.activeSet then (S.site x).rExact else 0

lemma recW_im {L : ℕ} [NeZero L] (S : GlobalStageState L) (x : Torus3D L) : (recW S x).im = (recOf S).d x := by
  change (if x ∈ S.activeSet then (S.site x).rExact else 0).im = if x ∈ S.activeSet then (S.site x).rExact.im else 0
  split_ifs <;> rfl

/-- The sign of the report stored at a site which is not auxiliary; at a terminal site this is the true sign. At an auxiliary site,
where `a` is a real number which can be close to `0`, the value is `-1` by convention: no sign is read there. -/
def recV {L : ℕ} [NeZero L] (S : GlobalStageState L) (x : Torus3D L) : ℝ :=
  Anderson3D.signVal (decide ((S.site x).kind ≠ .auxiliary ∧ 0 < (S.site x).a))

lemma recV_of {L : ℕ} [NeZero L] {S : GlobalStageState L} {x : Torus3D L} {η : Bool} {ρ : ℝ} (hρ : 0 < ρ)
    (hk : (S.site x).kind ≠ .auxiliary) (h : (S.site x).a = Anderson3D.signVal η * ρ) : recV S x = Anderson3D.signVal η := by
  unfold recV
  rw [h]
  cases η
  · have : ¬ 0 < Anderson3D.signVal false * ρ := by simp [Anderson3D.signVal, hρ.le]
    rw [decide_eq_false fun h => this h.2]
  · have : 0 < Anderson3D.signVal true * ρ := by simp [Anderson3D.signVal, hρ]
    rw [decide_eq_true ⟨hk, this⟩]

/-- An average of a function which is at most `c` on `B` and at most `C` on `A \ B`, and zero elsewhere. -/
lemma avg_split {L : ℕ} [NeZero L] {A B : Finset (Torus3D L)} {f : Torus3D L → ℝ} {c C r : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h1 : ∀ x ∈ B, f x ≤ c) (h2 : ∀ x ∈ A, x ∉ B → f x ≤ C) (h3 : ∀ x, x ∉ A → x ∉ B → f x ≤ 0)
    (hr : ((A \ B).card : ℝ) ≤ r * (L : ℝ) ^ 3) : Diffu.avg L f ≤ c + C * r := by
  classical
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  have hp : ∀ x, f x ≤ c + C * (if x ∈ A \ B then 1 else 0) := fun x => by
    by_cases hB : x ∈ B
    · have : x ∉ A \ B := fun h => (Finset.mem_sdiff.1 h).2 hB
      rw [ite_eq_right this, mul_zero, add_zero]; exact h1 x hB
    · by_cases hA : x ∈ A
      · rw [ite_eq_left (Finset.mem_sdiff.2 ⟨hA, hB⟩), mul_one]; linarith [h2 x hA hB]
      · have : x ∉ A \ B := fun h => hA (Finset.mem_sdiff.1 h).1
        rw [ite_eq_right this, mul_zero, add_zero]; exact (h3 x hA hB).trans hc
  have hcard : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by
    simp [Torus3D, ZMod.card]
  unfold Diffu.avg
  rw [inv_mul_le_iff₀ hL]
  refine (Finset.sum_le_sum fun x _ => hp x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    Finset.filter_univ_mem]
  nlinarith [mul_le_mul_of_nonneg_left hr hC]

/-- **The final field from the field of a late stage, in the mean.** -/
theorem W_avg (R : Rows k) (z : Hz k) {β : ℝ} (hq : k.q ≤ β) (hβ : β < 1) (ω : z.Om) {s : ℕ} (hs : s ≤ z.H.m)
    (hl : Late z s) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω z.H.m le_rfl).cuts : Set ℝ))
    (hpend : (finSt R z ω z.H.m le_rfl E).pendingSet = ∅) :
    Diffu.avg z.H.L (fun x => ‖recW (finSt R z ω z.H.m le_rfl E) x - recW (finSt R z ω s hs E) x‖) ≤
      z.P.C_r ^ 2 * fieldErr z.P.C_κ (stepK k / (1 - sumRho k)) (sumRho k) β z.P.σ s + z.P.C_r * remTail β s := by
  have hc' : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω s hs).cuts : Set ℝ) := fun h =>
    hc (run_cuts_mono (P := z.P) (H := z.H) (S0 := z.S0) (I := R.inp z) ω s hs z.H.m hs le_rfl h)
  obtain ⟨n1, n2⟩ := (repairedRun z.P z.H z.S0 (R.inp z) ω s hs).legal E hE hc'
  change LegalStageBoundary _ _ _ (finSt R z ω s hs E) at n2
  have hrem := removed_sum R z hq hβ ω hs le_rfl hE hc
  have hlate := fun i hi => fin_late R z hq ω hs hl hE hc hpend (i := i) hi
  have hCr := z.P.hcr_pos.le.trans z.P.hcr_le
  have hβ0 : 0 < β := by linarith [k.hq_lo]
  have hf : 0 ≤ fieldErr z.P.C_κ (stepK k / (1 - sumRho k)) (sumRho k) β z.P.σ s := by
    have g1 := sumRho_pos k
    have g2 := sub_pos.2 (sumRho_lt_one k)
    have g3 := stepK_nonneg k
    have g4 : 0 < z.P.σ := z.P.hσ0
    unfold fieldErr; positivity
  generalize finSt R z ω z.H.m le_rfl E = Q at *
  generalize finSt R z ω s hs E = Q' at *
  refine avg_split (A := Q'.activeSet) (B := Q.activeSet) (by positivity) hCr (fun x hx => ?_) (fun x hx hx' => ?_)
    (fun x hx hx' => ?_) hrem.2
  · unfold recW
    rw [ite_eq_left hx, ite_eq_left (hrem.1 hx)]
    exact (hlate x hx).2.2
  · unfold recW
    rw [ite_eq_right hx', ite_eq_left hx, zero_sub, norm_neg]
    exact (n2.r_bounds x hx).2.2
  · unfold recW
    rw [ite_eq_right hx', ite_eq_right hx, sub_self, norm_zero]

/-- **The true signs from the reports stored at a late stage, in the mean.** -/
theorem V_avg (R : Rows k) (z : Hz k) {β : ℝ} (hq : k.q ≤ β) (hβ : β < 1) (ω : z.Om) {s : ℕ} (hs : s ≤ z.H.m)
    (hl : Late z s) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω z.H.m le_rfl).cuts : Set ℝ))
    (hpend : (finSt R z ω z.H.m le_rfl E).pendingSet = ∅) :
    Diffu.avg z.H.L (fun x => |Anderson3D.signVal (fullOmegaTrueSign ω x) - recV (finSt R z ω s hs E) x|) ≤
      2 * remTail β s := by
  have hc' : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω s hs).cuts : Set ℝ) := fun h =>
    hc (run_cuts_mono (P := z.P) (H := z.H) (S0 := z.S0) (I := R.inp z) ω s hs z.H.m hs le_rfl h)
  obtain ⟨n1, n2⟩ := (repairedRun z.P z.H z.S0 (R.inp z) ω s hs).legal E hE hc'
  change LegalStageBoundary _ _ _ (finSt R z ω s hs E) at n2
  have hrem := removed_sum R z hq hβ ω hs le_rfl hE hc
  have hlate := fun i hi => fin_late R z hq ω hs hl hE hc hpend (i := i) hi
  generalize finSt R z ω z.H.m le_rfl E = Q at *
  generalize finSt R z ω s hs E = Q' at *
  have hz : ∀ {x ρ}, 0 < ρ → (Q'.site x).kind ≠ .auxiliary → (Q'.site x).a = Anderson3D.signVal (fullOmegaTrueSign ω x) * ρ →
      |Anderson3D.signVal (fullOmegaTrueSign ω x) - recV Q' x| ≤ 0 := fun h0 hk h => by
    rw [recV_of h0 hk h, sub_self, abs_zero]
  refine (avg_split (A := Q'.activeSet) (B := Q.activeSet) le_rfl zero_le_two (fun x hx => ?_) (fun x hx hx' => ?_)
    (fun x hx hx' => ?_) hrem.2).trans_eq (zero_add _)
  · obtain ⟨hk, ρ, h0, h⟩ := (hlate x hx).2.1
    exact hz h0 hk h
  · refine (abs_sub _ _).trans ?_
    unfold recV
    rw [abs_signVal, abs_signVal]; norm_num
  · have h := n2.term_true x (by rw [Q'.terminalSet_eq_compl_activeSet, Finset.mem_compl]; exact hx)
    have hk : (Q'.site x).kind = .terminal := by
      by_contra hk
      exact hx (GapLoc.mem_active_iff.2 hk)
    exact hz z.P.hσ0 (by rw [hk]; exact fun h => by cases h) (h.trans (mul_comm _ _))

/-! ## 4. Along a sequence of horizons -/

/-- Outside the event that all masks are full, no site is pending at the end. -/
theorem pending_of_good {X : VarStep.Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {Z : Set ℝ}
    (S : VarStep.HorSeq X D N β qs σ t₁ kf Z) (n : ℕ) (ω : (S.z n).Om)
    (h : ¬ ∀ l, maskY (S.z n).P (S.z n).H (Multiscale.MasterRepair.coreOfRun ((S.R n).inp (S.z n)) ((S.R n).geo (S.z n))) (S.R n).fam.c_ord_cut
      (S.R n).fam.c_clr_cut l ω = Finset.univ) {E : ℝ} (hE : E ∈ Ioo (S.z n).P.u (S.z n).P.v)
    (hc : E ∉ ((repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω (S.z n).H.m le_rfl).cuts : Set ℝ)) :
    (finSt (S.R n) (S.z n) ω (S.z n).H.m le_rfl E).pendingSet = ∅ :=
  ((((S.mask n).bad ω).resolve_left h) E hE hc).1

/-- **`W_approx` and `V_approx` along a sequence of horizons.**  One bound `δ s → 0`, the same for all horizons, all samples
without pending site at the end, and all energies off the cuts; `s ≥ j₀`. -/
theorem exists_WV_run {X : VarStep.Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {Z : Set ℝ}
    (S : VarStep.HorSeq X D N β qs σ t₁ kf Z) (hβ : β < 1) (hσ : 0 < σ) :
    ∃ (j₀ : ℕ) (δ : ℕ → ℝ), (∀ s, 0 ≤ δ s) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ s, j₀ ≤ s → ∀ n (hs : s ≤ (S.z n).H.m)
      (ω : (S.z n).Om) (E : ℝ), E ∈ Ioo (S.z n).P.u (S.z n).P.v →
      E ∉ ((repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω (S.z n).H.m le_rfl).cuts : Set ℝ) →
      (finSt (S.R n) (S.z n) ω (S.z n).H.m le_rfl E).pendingSet = ∅ →
      Diffu.avg (S.z n).H.L (fun x => if x ∈ (recOf (finSt (S.R n) (S.z n) ω s hs E)).D ∧
        x ∉ (recOf (finSt (S.R n) (S.z n) ω (S.z n).H.m le_rfl E)).D then 1 else 0) ≤ δ s ∧
      Diffu.avg (S.z n).H.L (fun x => ‖recW (finSt (S.R n) (S.z n) ω (S.z n).H.m le_rfl E) x -
        recW (finSt (S.R n) (S.z n) ω s hs E) x‖) ≤ δ s ∧
      Diffu.avg (S.z n).H.L (fun x => |Anderson3D.signVal (fullOmegaTrueSign ω x) -
        recV (finSt (S.R n) (S.z n) ω s hs E) x|) ≤ δ s := by
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ScaleParams, P₀ = bandRef ha hab hb (7 / 8) (by norm_num) (by norm_num) 4096 (by norm_num) :=
    ⟨_, rfl⟩
  have hβ0 : 0 < β := by linarith [(S.c 0).k.hq_lo, S.q_lt 0]
  have hCr : 0 < P₀.C_r := P₀.hcr_pos.trans_le P₀.hcr_le
  have hN : (0 : ℝ) < N := (S.unif 0).N_pos'
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (S.unif 0).N_pos
  have hρ0 : 0 ≤ 1 - (N : ℝ)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hN1)
  have hρ1 : 1 - (N : ℝ)⁻¹ < 1 := by have := inv_pos.2 hN; linarith
  obtain ⟨j₀, hj₀⟩ := S.exists_late hσ hβ one_pos
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun s => P₀.C_r ^ 2 * fieldErr P₀.C_κ ((N : ℝ) * N) (1 - (N : ℝ)⁻¹) β σ s := ⟨_, rfl⟩
  have hA0 : ∀ s, 0 ≤ A s := fun s => by rw [hA]; unfold fieldErr; positivity
  have hAlim : Tendsto A atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul ((N : ℝ) * N)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ).div_const σ
    have h := ((h1.const_mul (P₀.C_κ ^ 2)).add h2).const_mul (P₀.C_r ^ 2)
    rw [mul_zero, mul_zero, zero_div, add_zero, mul_zero] at h
    rw [hA]; exact h
  refine ⟨j₀, fun s => A s + (P₀.C_r + 2) * remTail β s, fun s => ?_, ?_, fun s hs₀ n hs ω E hE hc hpend => ?_⟩
  · have := remTail_nonneg hβ0 hβ s
    have := hA0 s
    positivity
  · have h := hAlim.add ((remTail_lim hβ0 hβ).const_mul (P₀.C_r + 2))
    rwa [mul_zero, add_zero] at h
  · have hr := remTail_nonneg hβ0 hβ s
    have hAs := hA0 s
    have hl := (hj₀ n s hs₀).1
    have U := S.unif n
    refine ⟨(removed_avg (S.R n) (S.z n) (S.q_lt n).le hβ ω hs le_rfl hE hc).trans (by nlinarith),
      (W_avg (S.R n) (S.z n) (S.q_lt n).le hβ ω hs hl hE hc hpend).trans ?_,
      (V_avg (S.R n) (S.z n) (S.q_lt n).le hβ ω hs hl hE hc hpend).trans (by nlinarith)⟩
    have e1 : (S.z n).P.C_r = P₀.C_r := by rw [hP₀]; rfl
    have e2 : (S.z n).P.C_κ = P₀.C_κ := by rw [hP₀]; rfl
    have e3 : (S.z n).P.σ = σ := S.sigma n
    rw [e1, e2, e3]
    have g1 := sumRho_pos (S.c n).k
    have g2 := sub_pos.2 (sumRho_lt_one (S.c n).k)
    have g3 : stepK (S.c n).k ≤ N := U.nums _ (by simp [VarStep.numbers])
    have g4 : (1 - sumRho (S.c n).k)⁻¹ ≤ N := U.nums _ (by simp [VarStep.numbers])
    have g5 : stepK (S.c n).k / (1 - sumRho (S.c n).k) * sumRho (S.c n).k ^ s ≤ (N : ℝ) * N * (1 - (N : ℝ)⁻¹) ^ s := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul g3 g4 (inv_nonneg.2 g2.le) hN.le) (pow_le_pow_left₀ g1.le U.sumRho_le s)
        (pow_nonneg g1.le s) (by positivity)
    have g6 : P₀.C_r ^ 2 * fieldErr P₀.C_κ (stepK (S.c n).k / (1 - sumRho (S.c n).k)) (sumRho (S.c n).k) β σ s ≤ A s := by
      have h : A s = P₀.C_r ^ 2 * fieldErr P₀.C_κ ((N : ℝ) * N) (1 - (N : ℝ)⁻¹) β σ s := by rw [hA]
      rw [h]; unfold fieldErr
      gcongr
    nlinarith

end

end Anderson3D.DiffuEx
