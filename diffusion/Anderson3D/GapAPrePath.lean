import Anderson3D.GapAPreRunK
import Anderson3D.GapAPreBroadEntry
import Anderson3D.GapAPassCond

/-!
# Part A, prefix legality: the step path to a prefix of a trial, and the forms there

* `trial_slot_at`: one slot step of a trial that need not be committed.
* `trial_path`: a step path to the state before a trial, continued to a prefix of the trial.
* `broadN_at`, `sharpFull_at`: `BroadN` and `SharpFull` at a prefix, from the stage boundary and
  the form records (`EnergyRecords`) up to that prefix.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapAL Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

section Trial

variable {c : SiteConst} {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

/-- One slot step (`GapALegalForm.trial_slot`), with the alarm condition at this step only: the trial
need not be committed. -/
theorem trial_slot_at (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma)
    (hS : SlotsFresh c T st0 mass0)
    (k : ℕ) (hal : (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false)
    (hk : k < T.numSlots) (v : Torus3D H.L) {η ε : ℝ} :
    SiteStep η ε (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω))
      (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω)) v := by
  set st := runTileFreeM T st0 mass0 σ₀ A_pass k ω with hst
  have hI := (runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k hk.le hal).1
  rw [← hst] at hI
  set st' := stepTileExec T A_pass ω st with hst'
  have hE : ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) = ofExec T st' := rfl
  rw [hE]
  have hq1 : P.q ≠ 1 := P.hq_lt1.ne
  -- a remaining surviving slot has its data after the preconversion, at mass one
  have hun : v ∈ st.remSlots → (st.curSt.site v).kind ≠ .terminal →
      st.curSt.site v = preSiteM T st0 mass0 v ∧ st.portMass v = 1 ∧
        SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) T.t (st0.site v) ∧
        (st0.site v).kind ≠ .terminal := by
    intro hv hnt
    obtain ⟨h1, h2⟩ := (hI.site v).untouched hv hnt
    have hnt0 : (st0.site v).kind ≠ .terminal := fun h' =>
      hnt (by rw [h1]; exact (preSiteM_terminal T st0 mass0 v).2 h')
    obtain ⟨h3, h4⟩ := hS v (hI.rem_sub v hv) hnt0
    refine ⟨h1, ?_, h4, hnt0⟩
    rw [h2]; unfold preMass
    rw [ite_eq_left (by simpa [GlobalStageState.activeSet] using hnt0), h3]
  rcases step_sites T A_pass ω st v with ⟨h1, h2⟩ | h1 | ⟨hv, hkc, h1, h2⟩ | ⟨hv, hnt, hka, ξ, h1, h2⟩
  · refine .idle ?_ ?_
    · change MassState.CoreEq (st'.curSt.site v) (st.curSt.site v)
      rw [h1]; exact MassState.CoreEq.refl _
    · exact ofAcc_mass_of_eq (by rw [h1]) h2
  · exact .gone h1
  · -- coupled slot
    have hnt : (st.curSt.site v).kind ≠ .terminal := by rw [hkc]; exact fun h => by cases h
    obtain ⟨u1, u2, hD, hnt0⟩ := hun hv hnt
    have hpre : st.curSt.site v = st0.site v := by
      rw [u1]; exact (preSiteM_coupled (by rw [← u1]; exact hkc)).2
    rw [← hpre] at hD
    set e := st.curSt.site v with he
    set a' := Anderson3D.signVal (xor (st.savedSign v) (omegaNextFlip T ω v)) *
      Replay.reportMag P.σ P.q H.m (s + 1) with ha'
    have hk' : (st'.curSt.site v).kind = .coupled := by rw [h1]; exact hkc
    have hsq : a' ^ 2 = Replay.reportMag P.σ P.q H.m (s + 1) ^ 2 := by
      rw [ha', mul_pow]
      have : ∀ b : Bool, Anderson3D.signVal b ^ 2 = 1 := by
        intro b; cases b <;> simp [Anderson3D.signVal]
      rw [this, one_mul]
    have haM : |a'| ≤ c.Ma := by
      rw [← abs_of_nonneg (Replay.reportMag_nonneg P.σ P.q H.m (s + 1))] at hMa
      exact (sq_le_sq.1 hsq.le).trans hMa
    have hcons : a' ^ 2 + P.q * T.t = e.a ^ 2 + T.t := by
      rw [hsq, hD.cons hkc]; exact reportMag_sq P H s
    have hd : 1 - ((a' - e.a : ℝ) : ℂ) * e.rExact ≠ 0 := by
      intro h0
      have h3 : ‖((a' - e.a : ℝ) : ℂ) * e.rExact‖ = 1 := by
        rw [← sub_eq_zero.1 h0, norm_one]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h3
      have h4 : |a' - e.a| ≤ 2 * c.Ma := (abs_sub _ _).trans (by linarith [hD.a_le hkc])
      have h5 := mul_le_mul h4 (hD.r_le hkc) (norm_nonneg _) ((abs_nonneg _).trans h4)
      linarith [c.flip]
    have hA0 : Replay.A_coupled e.a T.t e.rExact ≠ 0 :=
      norm_pos_iff.1 (c.m_pos.trans_le (hD.A_ge hkc))
    obtain ⟨z1, z2⟩ := coup_scalar hcons hd hA0
    have hAold : (ofExec T st).A v = Replay.A_coupled e.a T.t e.rExact := by
      unfold MassState.A
      rw [show (ofExec T st).mass v = 1 from (ofAcc_mass hnt).trans u2]
      change (if e.kind = .coupled then Replay.A_coupled e.a (1 * T.t) e.rExact else _) = _
      rw [ite_eq_left hkc, one_mul]
    have hmn : (ofExec T st').mass v = P.q :=
      (ofAcc_mass (by rw [hk']; exact fun h => by cases h)).trans h2
    have hAnew : (ofExec T st').A v = Replay.A_coupled a' (P.q * T.t)
        (e.rExact / (1 - ((a' - e.a : ℝ) : ℂ) * e.rExact)) := by
      unfold MassState.A
      rw [hmn]
      change (if (st'.curSt.site v).kind = .coupled then
        Replay.A_coupled (st'.curSt.site v).a (P.q * T.t) (st'.curSt.site v).rExact else _) = _
      rw [ite_eq_left hk', h1]; rfl
    refine .slot (hk'.trans hkc.symm) (by rw [hmn]; exact hq1) (by rw [hAnew]; exact z1) ?_
    unfold massP
    rw [hAnew, hAold]
    change pSite (st'.curSt.site v).rExact _ = _
    rw [h1]; exact z2
  · -- auxiliary slot
    obtain ⟨u1, u2, hD, hnt0⟩ := hun hv hnt
    have hkaux : (st.curSt.site v).kind = .auxiliary := by
      rcases hka with h' | h'
      · exact h'
      · cases hkk : (st.curSt.site v).kind with
        | auxiliary => rfl
        | terminal => exact absurd hkk hnt
        | coupled =>
          have := (preSiteM_slot (mass0 := mass0) v (hI.rem_sub v hv) (by rw [← u1]; exact hkk)).1
          rw [h'] at this; cases this
    have hℓ : 0 < (st.curSt.site v).ℓ := by
      rw [u1] at hkaux ⊢
      by_cases hc : (st0.site v).kind = .coupled
      · have hin : v ∈ T.preconvSet st0 := by
          by_contra hn
          unfold preSiteM at hkaux
          rw [ite_eq_right hn, hc] at hkaux; cases hkaux
        unfold preSiteM
        rw [ite_eq_left hin, (hS v (hI.rem_sub v hv) hnt0).1, one_mul]
        exact (conv_scalar hD hc T.t_pos T.t_le_one).2.1
      · have : preSiteM T st0 mass0 v = st0.site v := by
          unfold preSiteM; split_ifs
          · exact preconvertSite_of_ne _ _ hc
          · rfl
        rw [this]; exact hD.ell hc
    have hk' : (st'.curSt.site v).kind = .auxiliary := by rw [h1]; exact hkaux
    have hmn : (ofExec T st').mass v = P.q :=
      (ofAcc_mass (by rw [hk']; exact fun h => by cases h)).trans h2
    have hAnew : (ofExec T st').A v = ((st.curSt.site v).ℓ : ℂ) := by
      unfold MassState.A
      change (if (st'.curSt.site v).kind = .coupled then _ else ((st'.curSt.site v).ℓ : ℂ)) = _
      rw [ite_eq_right (by rw [hk']; exact fun h => by cases h), h1]; rfl
    have hAold : (ofExec T st).A v = ((st.curSt.site v).ℓ : ℂ) := by
      unfold MassState.A
      change (if (st.curSt.site v).kind = .coupled then _ else ((st.curSt.site v).ℓ : ℂ)) = _
      rw [ite_eq_right (by rw [hkaux]; exact fun h => by cases h)]
    refine .slot (hk'.trans hkaux.symm) (by rw [hmn]; exact hq1)
      (by rw [hAnew]; exact Complex.ofReal_ne_zero.2 hℓ.ne') ?_
    unfold massP
    rw [hAnew, hAold]
    change pSite (st'.curSt.site v).rExact _ = pSite (st.curSt.site v).rExact _
    rw [h1]; rfl

end Trial

/-- Two paths joined at step `n₀`. -/
def joinPath {L : ℕ} [NeZero L] (n₀ : ℕ) (M N : ℕ → MassState L) (n : ℕ) : MassState L :=
  if n ≤ n₀ then M n else N (n - n₀)

/-- A shorter path. -/
lemma stepPath_le {L : ℕ} [NeZero L] {A₀ : Finset (Torus3D L)} {n n' : ℕ} {M : ℕ → MassState L}
    {η ε : ℝ} (h : StepPath A₀ n M η ε) (hn : n' ≤ n) : StepPath A₀ n' M η ε :=
  ⟨h.act₀, h.mass₀, h.A₀_ne, h.p₀_nn, fun k hk => h.t_eq k (hk.trans_le hn),
    fun k hk => h.site k (hk.trans_le hn)⟩

/-- **The path to a prefix of a trial**: `n₀` steps before it, the preconversion, `k` slots. -/
theorem trial_path {c : SiteConst} {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
    {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}
    (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma) (hS : SlotsFresh c T st0 mass0)
    {A₀ : Finset (Torus3D H.L)} {n₀ : ℕ} {M : ℕ → MassState H.L}
    (hP : StepPath A₀ n₀ M (c.ηc T.t) c.εc) (hB : (M n₀).Same (ofAcc T.t st0 mass0)) (k : ℕ)
    (hk : k ≤ T.numSlots) (hal : (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false) :
    StepPath A₀ (n₀ + (k + 1))
        (joinPath n₀ M (trialSeq T st0 mass0 σ₀ A_pass ω (M n₀))) (c.ηc T.t) c.εc ∧
      joinPath n₀ M (trialSeq T st0 mass0 σ₀ A_pass ω (M n₀)) (n₀ + (k + 1)) =
        ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
  set N := trialSeq T st0 mass0 σ₀ A_pass ω (M n₀) with hN
  have hall : ∀ j ≤ k, (runTileFreeM T st0 mass0 σ₀ A_pass j ω).spatialAlarm = false := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact hal
    | of_succ j _ ih => exact runTileFreeM_noAlarm_prev T st0 mass0 σ₀ A_pass ω j ih
  have hlo : ∀ j ≤ n₀, joinPath n₀ M N j = M j := fun j hj => ite_eq_left hj
  have hhi : ∀ m, joinPath n₀ M N (n₀ + m) = N m := fun m => by
    unfold joinPath
    split_ifs with h
    · obtain rfl : m = 0 := by omega
      rfl
    · rw [Nat.add_sub_cancel_left]
  have hstep : ∀ m < k + 1, (N (m + 1)).t = (N m).t ∧
      ∀ v, SiteStep (c.ηc T.t) c.εc (N m) (N (m + 1)) v := by
    intro m hm
    cases m with
    | zero => exact ⟨hB.t_eq, trial_first hS hB⟩
    | succ m => exact ⟨rfl, fun v => trial_slot_at hMa hS m (hall m (by omega)) (by omega) v⟩
  have key : ∀ j < n₀ + (k + 1), (joinPath n₀ M N (j + 1)).t = (joinPath n₀ M N j).t ∧
      ∀ v, SiteStep (c.ηc T.t) c.εc (joinPath n₀ M N j) (joinPath n₀ M N (j + 1)) v := by
    intro j hj
    by_cases h : j < n₀
    · rw [hlo j h.le, hlo (j + 1) h]; exact ⟨hP.t_eq j h, hP.site j h⟩
    · obtain ⟨m, rfl⟩ : ∃ m, j = n₀ + m := ⟨j - n₀, by omega⟩
      rw [hhi m, add_assoc, hhi (m + 1)]; exact hstep m (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, fun j hj => (key j hj).1, fun j hj => (key j hj).2⟩, hhi (k + 1)⟩
  all_goals rw [hlo 0 (Nat.zero_le _)]
  · exact hP.act₀
  · exact hP.mass₀
  · exact hP.A₀_ne
  · exact hP.p₀_nn

/-! ### Port data at a prefix -/

/-- What the form comparisons use at a state of a trial. -/
structure PortFacts (T : TileConfig P H s l) (st : TileExecState P H T) : Prop where
  ok : ExecOK T st
  one : ∀ x ∈ st.remSlots, x ∈ st.curSt.activeSet → st.portMass x = 1
  two : ∀ x ∈ st.curSt.activeSet, st.portMass x = 1 ∨ st.portMass x = P.q
  pos : ∀ x ∈ st.curSt.activeSet, 0 < massP (ofExec T st) x
  nn : ∀ a, 0 ≤ tilePortMass2 T st a

theorem portFacts_of_core {T : TileConfig P H s l} {K : RowConst} {A_pass C0 C_e R η C1 : ℝ}
    {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T} {st0 : GlobalStageState H.L}
    {mass0 : Torus3D H.L → ℝ} {b st : TileExecState P H T}
    (h : PrefixCore T K A_pass C0 C_e σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0) b st)
    (hE : EntrySites T R η C1 σ₀ st0 mass0)
    (h2 : ∀ x ∈ st0.activeSet, mass0 x = 1 ∨ mass0 x = P.q) : PortFacts T st := by
  have hmem : ∀ {st : GlobalStageState H.L} {x}, x ∈ st.activeSet ↔ (st.site x).kind ≠ .terminal :=
    fun {st x} => by simp [GlobalStageState.activeSet]
  have hpre : ∀ x, (preSiteM T st0 mass0 x).kind ≠ .terminal → x ∈ st0.activeSet := fun x hx =>
    hmem.2 fun h' => hx ((preSiteM_terminal T st0 mass0 x).2 h')
  refine ⟨⟨h.facts.mat.inv, h.facts.mat.sqA⟩, fun x hx ha => ?_, fun x ha => ?_, fun x ha => ?_,
    tilePortMass2_nonneg T st h.facts.mat.mass_nn⟩
  · obtain ⟨g1, g2⟩ := (h.facts.sites.1.site x).untouched hx (hmem.1 ha)
    have ha0 := hpre x (by rw [← g1]; exact hmem.1 ha)
    rw [g2]; unfold preMass
    rw [ite_eq_left ha0]
    exact (hE.slot x (h.facts.sites.1.rem_sub x hx) (hmem.1 ha0)).1
  · have hs := h.facts.sites.1.site x
    have hk := hmem.1 ha
    revert hs hk
    generalize st.curSt.site x = sd
    generalize st.portMass x = m
    intro hs hk
    cases hs with
    | keep _ =>
      have ha0 := hpre x hk
      unfold preMass; rw [ite_eq_left ha0]; exact h2 x ha0
    | coup _ _ _ _ => exact Or.inr rfl
    | aux _ _ _ _ => exact Or.inr rfl
    | term _ _ _ _ _ _ _ h1 _ _ => exact absurd h1 hk
  · have hs := h.siteOK x (hmem.1 ha)
    rw [massP_exec ha]
    unfold pSite
    refine div_pos (P.hcr_pos.trans_le hs.r_lo) (P.hcA_pos.trans_le ?_)
    rw [tileSiteA_eq_siteAv]; exact hs.A_lo

/-! ### The forms at a state reached by a path -/

section Forms

variable {T : TileConfig P H s l} {st : TileExecState P H T} {st_in : GlobalStageState H.L}
  {hz : Torus3D H.L → Bool} {n : ℕ} {Ms : ℕ → MassState H.L} {ηp εp ε_L : ℝ}

/-- A state of the trial reached by a step path from the entering stage state. -/
structure Reached (T : TileConfig P H s l) (st : TileExecState P H T) (hz : Torus3D H.L → Bool)
    (st_in : GlobalStageState H.L) (n : ℕ) (Ms : ℕ → MassState H.L) (ηp εp : ℝ) : Prop where
  legal : LegalStageBoundary P H hz st_in
  stage : st_in.stage = s
  start : (Ms 0).Matches st_in
  t0 : (Ms 0).t = H.clock s
  path : StepPath st_in.activeSet n Ms ηp εp
  last : Ms n = ofExec T st

lemma Reached.t_eq (h : Reached T st hz st_in n Ms ηp εp) : st_in.t = T.t := by
  rw [h.legal.t_eq, h.stage]; rfl

lemma Reached.sub (h : Reached T st hz st_in n Ms ηp εp) : st.curSt.activeSet ⊆ st_in.activeSet := by
  have h1 := h.path.act_sub n le_rfl
  rw [h.last] at h1
  exact (ofAcc_act _ _ _).symm.subset.trans h1

/-- Constant of the broad comparison. It involves neither `q` nor a clock. -/
def cBroad (P : ScaleParams) : ℝ := 2 * (P.c_broad⁻¹ + (P.C_r / P.c_A) ^ 2)

lemma cBroad_nn (P : ScaleParams) : 0 ≤ cBroad P :=
  mul_nonneg (by norm_num) (add_nonneg (inv_pos.2 P.hcbroad_pos).le (sq_nonneg _))

/-- **`BroadN` at a state reached by a path with small form records.** -/
theorem broadN_at (hL : 3 ≤ H.L) (hr : Reached T st hz st_in n Ms ηp εp) (hp : PortFacts T st)
    (hne : st_in.activeSet.Nonempty)
    (hR : EnergyRecords P st_in n Ms P.C_broad ((P.c_r / P.C_A) ^ 2) ε_L) (h0 : 0 ≤ ε_L)
    (h1 : ε_L ≤ 1) : BroadN T (cBroad P) st := by
  refine broadN_of_global (A₀ := st_in.activeSet) hp.ok hr.sub (cBroad_nn P) hp.one hp.two hp.nn
    hp.pos fun F v => ?_
  have h := broad_path hL hr.legal hne hr.path hr.start (by rw [hr.t0]; exact hr.t_eq) hR h0 h1 F v
  rw [hr.last, hr.legal.t0_eq, hr.t_eq] at h
  exact h

/-- **`SharpFull` at a state reached by a path with small form records.** -/
theorem sharpFull_at {C_pre : ℝ} (hL : 3 ≤ H.L) (hr : Reached T st hz st_in n Ms ηp εp)
    (hp : PortFacts T st) (hne : st_in.activeSet.Nonempty)
    (hR : EnergyRecords P st_in n Ms P.C_broad ((P.c_r / P.C_A) ^ 2) ε_L) (h0 : 0 ≤ ε_L)
    (h1 : ε_L ≤ 1 / 2) (hεp : 0 ≤ εp) (hεL : ε_L ≤ T.t ^ Freedman.kPar)
    (hεp2 : εp ≤ T.t ^ Freedman.kPar) (hC1 : 11 ≤ C_pre) (hC2 : 2 * P.C_sharp ≤ C_pre) :
    SharpFull T C_pre st := by
  have ht := T.t_pos
  have hy0 : 0 ≤ T.t ^ Freedman.kPar := Real.rpow_nonneg ht.le _
  have hy1 : T.t ^ Freedman.kPar ≤ 1 := Real.rpow_le_one ht.le T.t_le_one (by
    unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
  set y := T.t ^ Freedman.kPar with hy
  have hinv0 : 0 ≤ (1 - ε_L)⁻¹ := inv_nonneg.2 (by linarith)
  have hinv : (1 - ε_L)⁻¹ ≤ 1 + 2 * ε_L := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  refine sharpFull_of_global (A₀ := st_in.activeSet)
    (D := (1 - ε_L)⁻¹ * ((1 + εp) * (1 + y))) (C := (1 - ε_L)⁻¹ * (P.C_sharp * T.t))
    hp.ok hr.sub hp.one hp.two hp.pos ?_ ?_ fun z hz' hneut f => ?_
  · have h2 : (1 + εp) * (1 + y) ≤ 1 + 3 * y := by nlinarith
    have h3 : (1 - ε_L)⁻¹ * ((1 + εp) * (1 + y)) ≤ (1 + 2 * y) * (1 + 3 * y) :=
      mul_le_mul (hinv.trans (by linarith)) h2 (by positivity) (by positivity)
    nlinarith
  · have h2 : (1 - ε_L)⁻¹ ≤ 2 := hinv.trans (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg P.hCsharp_pos.le ht.le)
    nlinarith [mul_le_mul_of_nonneg_right hC2 ht.le]
  · have h := sharp_path hL hr.legal hne hr.path hr.start (by rw [hr.t0]; exact hr.t_eq) hεp hR
      (by linarith) (z := z) (by rw [hr.last]; exact hz') hneut f
    rw [hr.last, hr.t_eq] at h
    refine h.trans (le_of_eq ?_)
    rw [← hy]; ring

end Forms

end

end Anderson3D.OrdinaryTile.GapAPre
