import Anderson3D.DensInstall
import Anderson3D.DensRun

/-!
# Site densities: the frozen damping

* `frozenR` : the active variable which the stored record of stage `n` predicts for the endpoint: the
  inverse of `κ_n - σ η_i`, with the true sign in place of the report. Flips of the report do not matter,
  since the sweep keeps `κ`.
* `freeze_of_step` : off the installation marks of the stages after `n` a site is active at the endpoint
  iff it is coupled at stage `n`, and its stored endpoint variable is `frozenR` up to `freezeK` times the
  sum of the changes of `κ⁻¹` over the later stages (plus the stored precision).
* `run_freeze` : the same for the finished run, with the change `stepBd` of `run_core_step`.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The stored precision is small for the constants of the band. -/
structure PrecSmall (P : ScaleParams) (H : HorizonConfig P) : Prop where
  half : 2 * H.clock 0 ^ (5000 : ℕ) ≤ P.c_r
  kap : 4 * H.clock 0 ^ (5000 : ℕ) ≤ P.c_r ^ 2 * P.c_κ

lemma PrecSmall.at {hp : PrecSmall P H} (n : ℕ) :
    2 * H.clock n ^ (5000 : ℕ) ≤ P.c_r ∧ 4 * H.clock n ^ (5000 : ℕ) ≤ P.c_r ^ 2 * P.c_κ := by
  have h0 : H.clock n ≤ H.clock 0 := by
    unfold HorizonConfig.clock Replay.clockM
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le (Nat.zero_le n))
      (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
  have h1 := pow_le_pow_left₀ (H.clock_pos n).le h0 (5000 : ℕ)
  exact ⟨by linarith [hp.half], by linarith [hp.kap]⟩

/-- `κ` of the stored record. -/
def kapSt (s : SiteData) : ℂ := (s.a : ℂ) + s.rStored⁻¹

/-- Facts on the stored record of a coupled site of a legal state. -/
lemma stored_facts {η : Torus3D H.L → Bool} {st : GlobalStageState H.L} (hl : LegalStageBoundary P H η st)
    {n : ℕ} (hn : st.stage = n) (hp : PrecSmall P H) {i : Torus3D H.L}
    (hk : (st.site i).kind = .coupled) :
    (st.site i).rStored ≠ 0 ∧ ‖(st.site i).rStored‖ ≤ 2 * P.C_r ∧ P.c_κ / 2 ≤ -(kapSt (st.site i)).im ∧
      ‖kapSt (st.site i)‖ ≤ 2 * P.C_κ ∧
      ‖(kapSt (st.site i))⁻¹ - coreR (st.site i).a (st.site i).rExact‖ ≤
        4 * H.clock n ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2) := by
  have hi : i ∈ st.activeSet := by
    simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, hk]
    exact fun h => SiteKind.noConfusion h
  obtain ⟨p1, p2⟩ := PrecSmall.at (hp := hp) n
  have hcr := P.hcr_pos
  have hck := P.hcκ_pos
  have hr := hl.r_bounds i hi
  have hκ := hl.kappa_bounds i hi hk
  have hpr := hl.stored_prec i hi
  rw [hl.t_eq, hn] at hpr
  set δ := H.clock n ^ (5000 : ℕ) with hδ
  have hδ0 : 0 ≤ δ := pow_nonneg (H.clock_pos n).le _
  set r := (st.site i).rExact with hrdef
  set r' := (st.site i).rStored with hr'def
  have hr1 : P.c_r ≤ ‖r‖ := hr.1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm r))
  have hr1' : P.c_r / 2 ≤ ‖r'‖ := by
    have h1 := norm_sub_norm_le r r'
    rw [norm_sub_rev] at h1
    linarith
  have hr0 : r ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr0' : r' ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : ‖kapSt (st.site i) - (((st.site i).a : ℂ) + r⁻¹)‖ ≤ 2 * δ / P.c_r ^ 2 := by
    have e : kapSt (st.site i) - (((st.site i).a : ℂ) + r⁻¹) = (r - r') / (r' * r) := by
      unfold kapSt; rw [← hr'def]; field_simp; ring
    rw [e, norm_div, norm_mul, norm_sub_rev, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : P.c_r ^ 2 ≤ 2 * (‖r'‖ * ‖r‖) := by nlinarith
    calc ‖r' - r‖ * P.c_r ^ 2 ≤ δ * (2 * (‖r'‖ * ‖r‖)) := mul_le_mul hpr h2 (by positivity) hδ0
      _ = 2 * δ * (‖r'‖ * ‖r‖) := by ring
  have hd2 : 2 * δ / P.c_r ^ 2 ≤ P.c_κ / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  set κ := ((st.site i).a : ℂ) + r⁻¹ with hκdef
  set κ' := kapSt (st.site i) with hκ'def
  have him : P.c_κ / 2 ≤ -κ'.im := by
    have h1 := (abs_le.mp ((Complex.abs_im_le_norm (κ' - κ)).trans (hd.trans hd2))).2
    rw [Complex.sub_im] at h1
    linarith [hκ.1]
  have hκ1 : P.c_κ ≤ ‖κ‖ := hκ.1.trans ((neg_le_abs _).trans (Complex.abs_im_le_norm κ))
  have hκ1' : P.c_κ / 2 ≤ ‖κ'‖ := him.trans ((neg_le_abs _).trans (Complex.abs_im_le_norm κ'))
  have hκ0 : κ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hκ0' : κ' ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hr0', ?_, him, ?_, ?_⟩
  · have h1 := norm_sub_norm_le r' r
    linarith [hr.2.2, P.hcr_le]
  · have h1 := norm_sub_norm_le κ' κ
    linarith [hκ.2.2, P.hcκ_le]
  · have e : κ'⁻¹ - coreR (st.site i).a r = (κ - κ') / (κ' * κ) := by
      unfold coreR; rw [← hκdef]; field_simp
    rw [e, norm_div, norm_mul, norm_sub_rev, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : P.c_κ ^ 2 ≤ 2 * (‖κ'‖ * ‖κ‖) := by nlinarith
    have h3 : ‖κ' - κ‖ * P.c_r ^ 2 ≤ 2 * δ := (le_div_iff₀ (by positivity)).mp hd
    calc ‖κ' - κ‖ * (P.c_r ^ 2 * P.c_κ ^ 2) = ‖κ' - κ‖ * P.c_r ^ 2 * P.c_κ ^ 2 := by ring
      _ ≤ 2 * δ * (2 * (‖κ'‖ * ‖κ‖)) := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = 4 * δ * (‖κ'‖ * ‖κ‖) := by ring

open Classical in
/-- **Frozen active variable** of a site record, for the final report `a`; `0` if the site is not coupled or
the record is out of range. It depends on the stored record only, and its imaginary part is `≥ 0`. -/
def frozenR (P : ScaleParams) (a : ℝ) (s : SiteData) : ℂ :=
  if s.kind = .coupled ∧ P.c_κ / 2 ≤ -(kapSt s).im then (kapSt s - (a : ℂ))⁻¹ else 0

lemma frozenR_bounds (P : ScaleParams) (a : ℝ) (s : SiteData) :
    0 ≤ (frozenR P a s).im ∧ ‖frozenR P a s‖ ≤ 2 / P.c_κ := by
  have hck := P.hcκ_pos
  unfold frozenR
  split_ifs with h
  · have him : (kapSt s - (a : ℂ)).im = (kapSt s).im := by simp
    have h1 : P.c_κ / 2 ≤ ‖kapSt s - (a : ℂ)‖ := by
      refine h.2.trans ?_
      rw [← him]
      exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    constructor
    · rw [Complex.inv_im, him]
      exact div_nonneg (by linarith [h.2]) (Complex.normSq_nonneg _)
    · rw [norm_inv, inv_le_comm₀ (by linarith) (by positivity), inv_div]; exact h1
  · simp only [Complex.zero_im, le_refl, norm_zero, true_and]; positivity

lemma frozenR_congr (P : ScaleParams) (a : ℝ) {s s' : SiteData} (h1 : s.kind = s'.kind) (h2 : s.a = s'.a)
    (h3 : s.rStored = s'.rStored) : frozenR P a s = frozenR P a s' := by
  unfold frozenR kapSt; rw [h1, h2, h3]

/-- The final report of the site `i`. -/
def finRep {X : Type} {V : X → Type} (ω : FullOmega H.L H.m X V) (i : Torus3D H.L) : ℝ :=
  P.σ * Anderson3D.signVal (fullOmegaTrueSign ω i)

/-- Constant of the freezing bound. -/
def freezeK (P : ScaleParams) : ℝ := 16 * P.C_κ ^ 2 * P.C_r / P.c_κ

lemma freezeK_nonneg (P : ScaleParams) : 0 ≤ freezeK P := by
  have := P.hcκ_pos
  have := P.hcr_pos.le.trans P.hcr_le
  unfold freezeK; positivity

/-- Comparison of the stored endpoint variable with the frozen one. -/
lemma frozenR_sub_le {η η' : Torus3D H.L → Bool} {st st' : GlobalStageState H.L}
    (hl : LegalStageBoundary P H η st) (hl' : LegalStageBoundary P H η' st') {n n' : ℕ}
    (hn : st.stage = n) (hn' : st'.stage = n') (hp : PrecSmall P H) {i : Torus3D H.L}
    (hk : (st.site i).kind = .coupled) (hk' : (st'.site i).kind = .coupled) {a e : ℝ}
    (ha : (st'.site i).a = a)
    (he : ‖coreR (st'.site i).a (st'.site i).rExact - coreR (st.site i).a (st.site i).rExact‖ ≤ e) :
    ‖(st'.site i).rStored - frozenR P a (st.site i)‖ ≤ freezeK P *
      (e + 4 * H.clock n ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2) +
        4 * H.clock n' ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := stored_facts hl hn hp hk
  obtain ⟨b1, b2, b3, b4, b5⟩ := stored_facts hl' hn' hp hk'
  have hck := P.hcκ_pos
  have hCr := P.hcr_pos.le.trans P.hcr_le
  have hCk := hck.le.trans P.hcκ_le
  have hf : frozenR P a (st.site i) = (kapSt (st.site i) - (a : ℂ))⁻¹ := ite_eq_left ⟨hk, a3⟩
  set κ := kapSt (st.site i)
  set κ' := kapSt (st'.site i) with hκ'
  have hκ0 : κ ≠ 0 := by
    intro h; rw [h, Complex.zero_im] at a3; linarith
  have hκ0' : κ' ≠ 0 := by
    intro h; rw [h, Complex.zero_im] at b3; linarith
  have hx : P.c_κ / 2 ≤ ‖κ - (a : ℂ)‖ := by
    have him : (κ - (a : ℂ)).im = κ.im := by simp
    refine a3.trans ?_
    rw [← him]
    exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  have hx0 : κ - (a : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : (st'.site i).rStored = (κ' - (a : ℂ))⁻¹ := by
    rw [hκ', kapSt, ha, add_sub_cancel_left, inv_inv]
  have hy0 : κ' - (a : ℂ) ≠ 0 := by
    intro h; rw [h, inv_zero] at hr; exact b1 hr
  have hg : ‖κ'⁻¹ - κ⁻¹‖ ≤ e + 4 * H.clock n ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2) +
      4 * H.clock n' ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2) := by
    have e1 : κ'⁻¹ - κ⁻¹ = (κ'⁻¹ - coreR (st'.site i).a (st'.site i).rExact) +
        (coreR (st'.site i).a (st'.site i).rExact - coreR (st.site i).a (st.site i).rExact) -
        (κ⁻¹ - coreR (st.site i).a (st.site i).rExact) := by ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le (κ'⁻¹ - coreR (st'.site i).a (st'.site i).rExact)
      (coreR (st'.site i).a (st'.site i).rExact - coreR (st.site i).a (st.site i).rExact)]
  have hdiff : (st'.site i).rStored - frozenR P a (st.site i) =
      (κ * κ' * (κ'⁻¹ - κ⁻¹)) * (κ - (a : ℂ))⁻¹ * (st'.site i).rStored := by
    rw [hf, hr]; field_simp; ring
  rw [hdiff, norm_mul, norm_mul, norm_mul, norm_mul]
  have hinv : ‖(κ - (a : ℂ))⁻¹‖ ≤ 2 / P.c_κ := by
    rw [norm_inv, inv_le_comm₀ (by linarith) (by positivity), inv_div]; exact hx
  calc ‖κ‖ * ‖κ'‖ * ‖κ'⁻¹ - κ⁻¹‖ * ‖(κ - (a : ℂ))⁻¹‖ * ‖(st'.site i).rStored‖
      ≤ (2 * P.C_κ) * (2 * P.C_κ) * ‖κ'⁻¹ - κ⁻¹‖ * (2 / P.c_κ) * (2 * P.C_r) := by gcongr
    _ = freezeK P * ‖κ'⁻¹ - κ⁻¹‖ := by unfold freezeK; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (freezeK_nonneg P)

variable {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}

/-- The change of `κ⁻¹` over the stages `n₁, ..., n₂ - 1`, from the change over one stage. -/
theorem core_sum {e : ℕ → ℝ} (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {E : ℝ} {i : Torus3D H.L}
    (hstep : ∀ (n : ℕ) (hn : n + 1 ≤ H.m), E ∉ ((repairedRun P H S0 I ω (n + 1) hn).cuts : Set ℝ) →
      (((repairedRun P H S0 I ω (n + 1) hn).state E).site i).kind = .coupled →
      (((repairedRun P H S0 I ω n (Nat.le_of_succ_le hn)).state E).site i).kind = .coupled ∧
        ‖coreR (((repairedRun P H S0 I ω (n + 1) hn).state E).site i).a
            (((repairedRun P H S0 I ω (n + 1) hn).state E).site i).rExact -
          coreR (((repairedRun P H S0 I ω n (Nat.le_of_succ_le hn)).state E).site i).a
            (((repairedRun P H S0 I ω n (Nat.le_of_succ_le hn)).state E).site i).rExact‖ ≤ e n)
    {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (hm : n₂ ≤ H.m) (hnc : E ∉ ((repairedRun P H S0 I ω n₂ hm).cuts : Set ℝ))
    (hk : (((repairedRun P H S0 I ω n₂ hm).state E).site i).kind = .coupled) :
    (((repairedRun P H S0 I ω n₁ (h.trans hm)).state E).site i).kind = .coupled ∧
      ‖coreR (((repairedRun P H S0 I ω n₂ hm).state E).site i).a
          (((repairedRun P H S0 I ω n₂ hm).state E).site i).rExact -
        coreR (((repairedRun P H S0 I ω n₁ (h.trans hm)).state E).site i).a
          (((repairedRun P H S0 I ω n₁ (h.trans hm)).state E).site i).rExact‖ ≤
        ∑ s ∈ Finset.Ico n₁ n₂, e s := by
  induction n₂, h using Nat.le_induction with
  | base => exact ⟨hk, by simp⟩
  | succ n₂ h ih =>
    obtain ⟨g1, g2⟩ := hstep n₂ hm hnc hk
    obtain ⟨g3, g4⟩ := ih (Nat.le_of_succ_le hm) (fun hc => hnc (run_cuts_mono ω n₂ (Nat.le_of_succ_le hm)
      (n₂ + 1) (Nat.le_succ n₂) hm hc)) g1
    refine ⟨g3, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add g2 g4).trans ?_)⟩
    rw [Finset.sum_Ico_succ_top h, add_comm]

/-- **Freezing**, from the change over one stage and the provenance of installations. -/
theorem freeze_of_step {e : ℕ → ℝ} {g gL R4 : ℕ → ℝ} {Rc : ℕ → ℕ} {C_clr_rad : ℝ} (hp : PrecSmall P H)
    (hP1 : RunSweepBirthProvenance P H S0 I g gL Rc) (hT1 : RunSweepInstallProvenance P H S0 I)
    (hT2 : RunCommitInstallSpecSmall P H S0 I R4 Rc)
    (hN5 : ∀ j, 1 ≤ j → j ≤ H.J_clear → R4 j + g j ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ))
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {E : ℝ} (hE : E ∈ Ioo P.u P.v) {i : Torus3D H.L}
    (hstep : ∀ (n : ℕ) (hn : n + 1 ≤ H.m), E ∉ ((repairedRun P H S0 I ω (n + 1) hn).cuts : Set ℝ) →
      (((repairedRun P H S0 I ω (n + 1) hn).state E).site i).kind = .coupled →
      (((repairedRun P H S0 I ω n (Nat.le_of_succ_le hn)).state E).site i).kind = .coupled ∧
        ‖coreR (((repairedRun P H S0 I ω (n + 1) hn).state E).site i).a
            (((repairedRun P H S0 I ω (n + 1) hn).state E).site i).rExact -
          coreR (((repairedRun P H S0 I ω n (Nat.le_of_succ_le hn)).state E).site i).a
            (((repairedRun P H S0 I ω n (Nat.le_of_succ_le hn)).state E).site i).rExact‖ ≤ e n)
    (hnc : E ∉ ((repairedRun P H S0 I ω H.m le_rfl).cuts : Set ℝ))
    (hpend : ((repairedRun P H S0 I ω H.m le_rfl).state E).pendingSet = ∅)
    {n : ℕ} (hn : n ≤ H.m)
    (hmark : ∀ j, n < j → j ≤ H.m → ¬ InstallMark P H S0 I C_clr_rad j i ω) :
    (i ∈ ((repairedRun P H S0 I ω H.m le_rfl).state E).activeSet ↔
      (((repairedRun P H S0 I ω n hn).state E).site i).kind = .coupled) ∧
    (i ∈ ((repairedRun P H S0 I ω H.m le_rfl).state E).activeSet →
      ‖(((repairedRun P H S0 I ω H.m le_rfl).state E).site i).rStored -
        frozenR P (finRep ω i) (((repairedRun P H S0 I ω n hn).state E).site i)‖ ≤ freezeK P *
        ((∑ s ∈ Finset.Ico n H.m, e s) + 8 * H.clock n ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2))) := by
  have hleg := fun (k : ℕ) (hk : k ≤ H.m) => (repairedRun P H S0 I ω k hk).legal E hE
    fun hc => hnc (run_cuts_mono ω k hk H.m hk le_rfl hc)
  have hfin := (hleg H.m le_rfl).2.endpoint_clean (hleg H.m le_rfl).1 hpend i
  have hdown := fun hi => core_sum ω hstep hn le_rfl hnc (hfin hi).1
  refine ⟨⟨fun hi => (hdown hi).1, fun hk => ?_⟩, fun hi => ?_⟩
  · by_contra hi
    have h2 : i ∈ ((repairedRun P H S0 I ω H.m le_rfl).state E).terminalSet := by
      rw [GlobalStageState.terminalSet_eq_compl_activeSet]; exact Finset.mem_compl.mpr hi
    have h1 : i ∉ ((repairedRun P H S0 I ω n hn).state E).terminalSet := by
      simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and, hk]
      exact fun h => SiteKind.noConfusion h
    obtain ⟨j, j1, j2, j3⟩ := terminal_late hP1 hT1 hT2 hN5 ω hn le_rfl hE hnc h2 h1
    exact hmark j j1 j2 j3
  · obtain ⟨g1, g2⟩ := hdown hi
    refine (frozenR_sub_le (hleg n hn).2 (hleg H.m le_rfl).2 (hleg n hn).1 (hleg H.m le_rfl).1 hp g1
      (hfin hi).1 (hfin hi).2 g2).trans (mul_le_mul_of_nonneg_left ?_ (freezeK_nonneg P))
    have h0 : H.clock H.m ≤ H.clock n := by
      unfold HorizonConfig.clock Replay.clockM
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hn)
        (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
    have h1 := pow_le_pow_left₀ (H.clock_pos H.m).le h0 (5000 : ℕ)
    have h2 : 4 * H.clock H.m ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2) ≤
        4 * H.clock n ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2) := by gcongr
    have h3 : 8 * H.clock n ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2) =
        2 * (4 * H.clock n ^ (5000 : ℕ) / (P.c_r ^ 2 * P.c_κ ^ 2)) := by ring
    rw [h3]; linarith

end

end Anderson3D.Dens
