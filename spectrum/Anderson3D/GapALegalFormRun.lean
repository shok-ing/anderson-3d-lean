import Anderson3D.GapALegalFormExec
import Anderson3D.GapALegalRowPrefix

/-!
# Part A, O1/O2: the step-level sequence of the real sweep

`tileSeq`: state before the tile, state after the preconversion, state after each slot of the
committed trial.  `sweepSeq`: their concatenation over the processing order; at the tile boundaries
`sweepBd j` it is `runM j`, the sequence of the row sweep (`sweepSeq_bd`).

`sweepSeq_path`: it is a `StepPath`.  Hence (`sweepSeq_ends`) `SweepEnds` holds with the entering
stage state and `sweepEndM` at its ends, and `ConvData`, `WeightPath`, `A_i ≠ 0`, `0 ≤ p_i` hold
along it.  Inputs: `SweepScheduleValid`, `SweepTruth`, `TrialsCommitted` and the entering site data.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

lemma SiteData₀.congr {c : SiteConst} {lam2 t : ℝ} {e e' : SiteData} (h : SiteData₀ c lam2 t e)
    (hc : MassState.CoreEq e' e) (hs : e'.rStored = e.rStored) : SiteData₀ c lam2 t e' := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h1] at * <;>
    first
      | (rw [h4]; exact h.im_nn)
      | (rw [h3]; exact h.ell)
      | (rw [h2]; exact h.cons)
      | (rw [h2]; exact h.a_le)
      | (rw [h4]; exact h.r_le)
      | (rw [hs]; exact h.rS_le)
      | (rw [hs, h4]; exact h.err)
      | (rw [h2, h4]; exact h.A_ge)

/-! ### One slot -/

/-- What one step of the algorithm does at a site. -/
theorem step_sites (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (v : Torus3D H.L) :
    ((stepTileExec T A_pass ω st).curSt.site v = st.curSt.site v ∧
      (stepTileExec T A_pass ω st).portMass v = st.portMass v) ∨
    ((stepTileExec T A_pass ω st).curSt.site v).kind = .terminal ∨
    (v ∈ st.remSlots ∧ (st.curSt.site v).kind = .coupled ∧
      (stepTileExec T A_pass ω st).curSt.site v =
        coupUpd P H s (st.curSt.site v) (st.savedSign v) (omegaNextFlip T ω v) ∧
      (stepTileExec T A_pass ω st).portMass v = P.q) ∨
    (v ∈ st.remSlots ∧ (st.curSt.site v).kind ≠ .terminal ∧
      ((st.curSt.site v).kind = .auxiliary ∨ T.allAux = true) ∧
      ∃ ξ, (stepTileExec T A_pass ω st).curSt.site v = auxUpd P T.t (st.curSt.site v) ξ ∧
      (stepTileExec T A_pass ω st).portMass v = P.q) := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · simp only [hk, ↓reduceDIte]; exact Or.inl ⟨trivial, trivial⟩
  simp only [hk, ↓reduceDIte]
  by_cases hstop : st.stopped = true
  · simp only [hstop, ↓reduceIte]; exact Or.inl ⟨trivial, trivial⟩
  simp only [hstop, Bool.false_eq_true, ↓reduceIte]
  by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · simp only [hrem, ↓reduceDIte]; exact Or.inl ⟨trivial, trivial⟩
  simp only [hrem, ↓reduceDIte]
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hxdef
  have hx : x ∈ st.remSlots := List.getElem_mem hrem
  by_cases hterm : (st.curSt.site x).kind = .terminal
  · simp only [hterm, ↓reduceIte]; exact Or.inl ⟨trivial, trivial⟩
  simp only [hterm, ↓reduceIte]
  by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · simp only [haux, ↓reduceIte]
    by_cases hv : v = x
    · refine Or.inr (Or.inr (Or.inr ⟨hv ▸ hx, hv ▸ hterm, hv ▸ haux, omegaAuxBit T ω ⟨st.stepIdx, hk⟩, ?_⟩))
      constructor
      · change (if v = x then _ else st.curSt.site v) = _
        rw [ite_eq_left hv, hv]; rfl
      · change (if v = x then P.q else st.portMass v) = _
        rw [ite_eq_left hv]
    · left
      constructor
      · change (if v = x then _ else st.curSt.site v) = _
        rw [ite_eq_right hv]
      · change (if v = x then P.q else st.portMass v) = _
        rw [ite_eq_right hv]
  simp only [haux, ↓reduceIte]
  have hkc : (st.curSt.site x).kind = .coupled := by
    cases hkk : (st.curSt.site x).kind with
    | auxiliary => exact absurd (Or.inl hkk) haux
    | terminal => exact absurd hkk hterm
    | coupled => rfl
  by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
  · simp only [hrev, and_self, ↓reduceIte]
    cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) x).aborted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hv : v ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
          st.savedSign (omegaFinalSign T st.savedSign ω) x).queried
      · right; left
        change (if v ∈ _ then _ else st.curSt.site v).kind = _
        rw [ite_eq_left hv]
      · left
        constructor
        · change (if v ∈ _ then _ else st.curSt.site v) = _
          rw [ite_eq_right hv]
        · change (if v ∈ _ then _ else st.portMass v) = _
          rw [ite_eq_right hv]
    · simp only [↓reduceIte]; exact Or.inl ⟨trivial, trivial⟩
  · simp only [hrev, ↓reduceIte]
    by_cases hv : v = x
    · refine Or.inr (Or.inr (Or.inl ⟨hv ▸ hx, hv ▸ hkc, ?_⟩))
      constructor
      · change (if v = x then _ else st.curSt.site v) = _
        rw [ite_eq_left hv, hv]; rfl
      · change (if v = x then P.q else st.portMass v) = _
        rw [ite_eq_left hv]
    · left
      constructor
      · change (if v = x then _ else st.curSt.site v) = _
        rw [ite_eq_right hv]
      · change (if v = x then P.q else st.portMass v) = _
        rw [ite_eq_right hv]

/-! ### One committed trial -/

/-- State before the tile, after the preconversion, after each slot. -/
def trialSeq (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) (B : MassState H.L) :
    ℕ → MassState H.L
  | 0 => B
  | m + 1 => ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω)

/-- The slots of a trial enter untouched: mass one and entering site data. -/
def SlotsFresh (c : SiteConst) (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) : Prop :=
  ∀ v ∈ T.slotList, (st0.site v).kind ≠ .terminal →
    mass0 v = 1 ∧ SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) T.t (st0.site v)

section Trial

variable {c : SiteConst} {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

lemma noAlarm_all (hal : (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).spatialAlarm = false) :
    ∀ k ≤ T.numSlots, (runTileFreeM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact hal
  | of_succ k _ ih => exact runTileFreeM_noAlarm_prev T st0 mass0 σ₀ A_pass ω k ih

lemma ofAcc_mass {L : ℕ} [NeZero L] {t : ℝ} {st : GlobalStageState L} {mass : Torus3D L → ℝ}
    {i : Torus3D L} (hi : (st.site i).kind ≠ .terminal) : (ofAcc t st mass).mass i = mass i := by
  change (if i ∈ st.activeSet then mass i else 0) = _
  rw [ite_eq_left (by simpa [GlobalStageState.activeSet] using hi)]

lemma ofAcc_mass_of_eq {L : ℕ} [NeZero L] {t : ℝ} {st st' : GlobalStageState L}
    {mass mass' : Torus3D L → ℝ} {i : Torus3D L} (hs : (st'.site i).kind = (st.site i).kind)
    (hm : mass' i = mass i) : (ofAcc t st' mass').mass i = (ofAcc t st mass).mass i := by
  change (if i ∈ st'.activeSet then mass' i else 0) = if i ∈ st.activeSet then mass i else 0
  have : i ∈ st'.activeSet ↔ i ∈ st.activeSet := by simp [GlobalStageState.activeSet, hs]
  simp only [this, hm]

/-- **The preconversion step.** -/
theorem trial_first (hS : SlotsFresh c T st0 mass0) {B : MassState H.L}
    (hB : B.Same (ofAcc T.t st0 mass0)) (v : Torus3D H.L) :
    SiteStep (c.ηc T.t) c.εc B (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)) v := by
  have hs1 : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).site v =
      if v ∈ T.preconvSet st0 then preconvertSite (mass0 v * T.t) (st0.site v) else st0.site v := rfl
  have hm1 : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).mass v =
      (ofAcc T.t st0 mass0).mass v := by
    have ha : (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω).curSt.activeSet = st0.activeSet :=
      init_act T st0 mass0 σ₀
    change (if v ∈ (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω).curSt.activeSet then
      (initTileExecStateM T st0 mass0 σ₀).portMass v else 0) = if v ∈ st0.activeSet then mass0 v else 0
    rw [ha, initM_portMass]; split_ifs <;> rfl
  obtain ⟨b1, b2, b3, b4⟩ := hB.core v
  by_cases hc : v ∈ T.preconvSet st0 ∧ (st0.site v).kind = .coupled
  · obtain ⟨hv, hk⟩ := hc
    have hsl : v ∈ T.slotList := by
      have h := hv
      unfold TileConfig.preconvSet at h
      split_ifs at h <;> exact List.mem_toFinset.1 (Finset.mem_inter.1 h).1
    obtain ⟨hm, hD⟩ := hS v hsl (by rw [hk]; exact fun h => by cases h)
    rw [ite_eq_left hv, hm, one_mul] at hs1
    obtain ⟨k1, k2, k3, k4, k5⟩ := conv_scalar hD hk T.t_pos T.t_le_one
    have hBk : (B.site v).kind = .coupled := b1.symm.trans hk
    have hBm : B.mass v = 1 := by
      rw [← hB.mass v, ofAcc_mass (by rw [hk]; exact fun h => by cases h), hm]
    have hBA : B.A v = Replay.A_coupled (st0.site v).a T.t (st0.site v).rExact := by
      rw [← hB.A_eq]
      unfold MassState.A
      rw [ofAcc_mass (by rw [hk]; exact fun h => by cases h), hm]
      change (if (st0.site v).kind = .coupled then
        Replay.A_coupled (st0.site v).a (1 * T.t) (st0.site v).rExact else _) = _
      rw [ite_eq_left hk, one_mul]
    have hBr : (B.site v).rExact = (st0.site v).rExact := b4.symm
    have hA' : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).A v =
        ((preconvertSite T.t (st0.site v)).ℓ : ℂ) := by
      unfold MassState.A
      rw [hs1, ite_eq_right (by rw [k1]; exact fun h => by cases h)]
    refine .conv hBk (by rw [hs1]; exact k1) (hm1.trans (hB.mass v)) ?_ ?_ ?_ ?_
    · rw [hA']; exact Complex.ofReal_ne_zero.2 k2.ne'
    · rw [hA', hBA]; exact k4
    · intro _
      unfold massP pSite
      rw [hs1, k3]; exact div_nonneg hD.im_nn (norm_nonneg _)
    · unfold massP; rw [hA', hBA, hs1, hBr]; exact k5
  · have hs2 : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).site v = st0.site v := by
      rw [hs1]
      split_ifs with hv
      · exact preconvertSite_of_ne _ _ fun h => hc ⟨hv, h⟩
      · rfl
    exact .idle (by rw [hs2]; exact ⟨b1, b2, b3, b4⟩) (hm1.trans (hB.mass v))

/-- **One slot step.** -/
theorem trial_slot (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma)
    (hS : SlotsFresh c T st0 mass0)
    (hal : (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).spatialAlarm = false) (k : ℕ)
    (hk : k < T.numSlots) (v : Torus3D H.L) {η ε : ℝ} :
    SiteStep η ε (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω))
      (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω)) v := by
  set st := runTileFreeM T st0 mass0 σ₀ A_pass k ω with hst
  have hI := (runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k hk.le (noAlarm_all hal k hk.le)).1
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

/-- **Every step of a committed trial is a `SiteStep` at every site.** -/
theorem trialSeq_step (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma)
    (hS : SlotsFresh c T st0 mass0)
    (hal : (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).spatialAlarm = false)
    {B : MassState H.L} (hB : B.Same (ofAcc T.t st0 mass0)) (m : ℕ) (hm : m < T.numSlots + 1) :
    (trialSeq T st0 mass0 σ₀ A_pass ω B (m + 1)).t = (trialSeq T st0 mass0 σ₀ A_pass ω B m).t ∧
    ∀ v, SiteStep (c.ηc T.t) c.εc (trialSeq T st0 mass0 σ₀ A_pass ω B m)
      (trialSeq T st0 mass0 σ₀ A_pass ω B (m + 1)) v := by
  cases m with
  | zero => exact ⟨hB.t_eq, trial_first hS hB⟩
  | succ m => exact ⟨rfl, fun v => trial_slot hMa hS hal m (by omega) v⟩

end Trial

/-! ### One tile -/

section Tile

variable {Ω : Type} (sch : SweepSchedule P H Ω s) (ω : Ω)

/-- Number of steps of a tile. -/
def tileLen (k : Fin sch.nT) (d : TileDecision sch k) : ℕ :=
  if d.accept then (sch.cfg k).numSlots + 1
  else match d.retry with
    | some _ => (sch.retryCfg k).numSlots + 1
    | none => 1

/-- Step-level sequence of a tile, from the state before it. -/
def tileSeq (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k) :
    ℕ → MassState H.L :=
  if d.accept then
    trialSeq (sch.cfg k) acc.st acc.mass (sch.signOf acc.st) sch.A_pass (sch.seed k ω) (accM sch acc)
  else match d.retry with
    | some ω' => trialSeq (sch.retryCfg k) (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) sch.A_pass ω' (accM sch acc)
    | none => fun m => if m = 0 then accM sch acc else accM sch (tileStepM sch ω acc k d)

variable {sch ω}

lemma tileLen_pos (k : Fin sch.nT) (d : TileDecision sch k) : 0 < tileLen sch k d := by
  unfold tileLen; split
  · omega
  · cases d.retry <;> dsimp only <;> omega

lemma tileSeq_zero (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k) :
    tileSeq sch ω acc k d 0 = accM sch acc := by
  unfold tileSeq; split
  · rfl
  · cases d.retry <;> rfl

/-- The last state of the trial is the state of the next accumulator. -/
lemma tileSeq_len (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k) :
    tileSeq sch ω acc k d (tileLen sch k d) = accM sch (tileStepM sch ω acc k d) := by
  cases h : d.accept
  · cases hr : d.retry with
    | none =>
      unfold tileSeq tileLen; rw [h, hr]; rfl
    | some ω' =>
      rw [tileStepM_retry sch ω acc k d h ω' hr]
      have hEq := (tracked_runTileFreeM (sch.retryCfg k) (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) sch.A_pass (sch.retryCfg k).numSlots ω').E_eq
      unfold accM; dsimp only
      rw [ofAcc_run _ (rollbackM sch acc k) (retryEndM sch acc k ω').curSt hEq]
      unfold tileSeq tileLen; rw [h, hr]; rfl
  · rw [tileStepM_accept sch ω acc k d h]
    have hEq := (tracked_runTileFreeM (sch.cfg k) acc.st acc.mass (sch.signOf acc.st) sch.A_pass
      (sch.cfg k).numSlots (sch.seed k ω)).E_eq
    unfold accM; dsimp only
    rw [ofAcc_run _ acc.st (mainEndM sch ω acc k).curSt hEq]
    unfold tileSeq tileLen; rw [h]; rfl

/-- Steps of a tile whose slots enter untouched. -/
theorem tileSeq_step {c : SiteConst} (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma)
    (hV : SweepScheduleValid sch) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT)
    (d : TileDecision sch k)
    (hfr : ∀ v ∈ (sch.cfg k).Q_tile, (acc.st.site v).kind ≠ .terminal →
      acc.mass v = 1 ∧ SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) (H.clock s) (acc.st.site v))
    (hal : d.accept = true → (mainEndM sch ω acc k).spatialAlarm = false)
    (hre : d.accept = false → d.retry ≠ none) (m : ℕ) (hm : m < tileLen sch k d) :
    (tileSeq sch ω acc k d (m + 1)).t = (tileSeq sch ω acc k d m).t ∧
    ∀ v, SiteStep (c.ηc (H.clock s)) c.εc (tileSeq sch ω acc k d m)
      (tileSeq sch ω acc k d (m + 1)) v := by
  cases h : d.accept
  · cases hr : d.retry with
    | none => exact absurd hr (hre h)
    | some ω' =>
      have hS : SlotsFresh c (sch.retryCfg k) (rollbackM sch acc k) acc.mass := fun v hv hnt => by
        have hv' : v ∈ (sch.cfg k).Q_tile := by
          rw [← hV.retry_slots k]; exact List.mem_toFinset.2 hv
        obtain ⟨g1, g2⟩ := markPending_core acc.st (hardAddM sch acc k) v
        have hnt' : (acc.st.site v).kind ≠ .terminal := by rw [← g1.1]; exact hnt
        exact ⟨(hfr v hv' hnt').1, (hfr v hv' hnt').2.congr g1 g2⟩
      have hB : (accM sch acc).Same (ofAcc (sch.retryCfg k).t (rollbackM sch acc k) acc.mass) :=
        same_markPending _ _ _ _
      have hm' : m < (sch.retryCfg k).numSlots + 1 := by
        unfold tileLen at hm; rw [h, hr] at hm; exact hm
      have key := trialSeq_step (σ₀ := sch.signOf (rollbackM sch acc k)) (A_pass := sch.A_pass)
        (ω := ω') hMa hS (runTileFreeM_allAux_noAlarm _ (sch.hretry_aux _) _ _ _ _ _ _) hB m hm'
      unfold tileSeq; rw [h, hr]; exact key
  · have hS : SlotsFresh c (sch.cfg k) acc.st acc.mass := fun v hv hnt =>
      hfr v (List.mem_toFinset.2 hv) hnt
    have hB : (accM sch acc).Same (ofAcc (sch.cfg k).t acc.st acc.mass) :=
      ⟨rfl, rfl, fun i => MassState.CoreEq.refl _, fun _ => rfl⟩
    have hm' : m < (sch.cfg k).numSlots + 1 := by
      unfold tileLen at hm; rw [h] at hm; exact hm
    have key := trialSeq_step (σ₀ := sch.signOf acc.st) (A_pass := sch.A_pass) (ω := sch.seed k ω)
      hMa hS (hal h) hB m hm'
    unfold tileSeq; rw [h]; exact key

end Tile

/-! ### The whole sweep -/

section Sweep

variable {Ω : Type} (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
  (st0 : GlobalStageState H.L)

/-- Length of block `j`. -/
def sweepLen (j : ℕ) : ℕ := if h : j < sch.order.length then tileLen sch sch.order[j] (d sch.order[j]) else 1

/-- Block `j`. -/
def sweepBlk (j : ℕ) : ℕ → MassState H.L :=
  if h : j < sch.order.length then
    tileSeq sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j])
  else fun _ => runM sch ω d st0 sch.order.length

/-- First step of tile `j`. -/
def sweepBd (j : ℕ) : ℕ := glueBd (sweepLen sch d) j

/-- Number of steps of the sweep. -/
def sweepN : ℕ := sweepBd sch d sch.order.length

/-- **Step-level sequence of the real sweep.** -/
def sweepSeq (k : ℕ) : MassState H.L := glueSeq (sweepLen sch d) (sweepBlk sch ω d st0) k

variable {sch ω d st0}

lemma sweepLen_pos (j : ℕ) : 0 < sweepLen sch d j := by
  unfold sweepLen; split
  · exact tileLen_pos _ _
  · exact Nat.one_pos

lemma sweepBd_mono : Monotone (sweepBd sch d) := glueBd_mono _

lemma sweepBlk_zero (j : ℕ) (hj : j ≤ sch.order.length) :
    sweepBlk sch ω d st0 j 0 = runM sch ω d st0 j := by
  unfold sweepBlk
  split
  · exact tileSeq_zero _ _ _
  · rw [show j = sch.order.length by omega]

lemma sweepBlk_glue (j : ℕ) :
    sweepBlk sch ω d st0 j (sweepLen sch d j) = sweepBlk sch ω d st0 (j + 1) 0 := by
  by_cases hj : j < sch.order.length
  · rw [sweepBlk_zero (j + 1) hj, runM_succ hj]
    unfold sweepBlk sweepLen
    rw [dite_eq_left hj, dite_eq_left hj]; exact tileSeq_len _ _ _
  · unfold sweepBlk
    rw [dite_eq_right hj, dite_eq_right (by omega : ¬ j + 1 < sch.order.length)]

/-- Inside tile `j`, both ends included. -/
lemma sweepSeq_in (j : ℕ) (hj : j < sch.order.length) (m : ℕ)
    (hm : m ≤ tileLen sch sch.order[j] (d sch.order[j])) :
    sweepSeq sch ω d st0 (sweepBd sch d j + m) =
      tileSeq sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]) m := by
  have h1 : m ≤ sweepLen sch d j := by unfold sweepLen; rwa [dite_eq_left hj]
  refine (glueSeq_eq sweepLen_pos (sweepBlk_glue (ω := ω) (st0 := st0)) j m h1).trans ?_
  unfold sweepBlk; rw [dite_eq_left hj]

/-- **At the tile boundaries it is the sequence of the row sweep.** -/
theorem sweepSeq_bd (j : ℕ) (hj : j ≤ sch.order.length) :
    sweepSeq sch ω d st0 (sweepBd sch d j) = runM sch ω d st0 j := by
  have h := glueSeq_eq (ℓ := sweepLen sch d) sweepLen_pos (sweepBlk_glue (ω := ω) (st0 := st0)) j 0
    (Nat.zero_le _)
  rw [add_zero, sweepBlk_zero j hj] at h
  exact h

variable (τ τ' ηs : Torus3D H.L → Bool)

/-- **The real sweep is a `StepPath`.** -/
theorem sweepSeq_path {c : SiteConst} (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' ηs)
    (hC : TrialsCommitted sch ω d st0)
    (hD : ∀ v ∈ st0.activeSet, SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) (H.clock s) (st0.site v)) :
    StepPath st0.activeSet (sweepN sch d) (sweepSeq sch ω d st0) (c.ηc (H.clock s)) c.εc := by
  have hstep := glue_step (N := sch.order.length)
    (R := fun M M' : MassState H.L => M'.t = M.t ∧ ∀ v, SiteStep (c.ηc (H.clock s)) c.εc M M' v)
    (sweepLen_pos (sch := sch) (d := d)) (sweepBlk_glue (ω := ω) (st0 := st0)) (fun j hj m hm => by
      unfold sweepLen at hm; rw [dite_eq_left hj] at hm
      unfold sweepBlk; rw [dite_eq_left hj]
      refine tileSeq_step hMa hV _ _ _ (fun v hv hnt => ?_) (hC.no_alarm j hj) (hC.retry _) m hm
      have hS := swInv_prefixAccM sch ω d st0 τ τ' ηs hV hT hC j hj.le v
      obtain ⟨p, h1, -, h2⟩ := hS.fresh_of (todoAt_slot hV hj hv).1 hnt
      have h3 := hD v (by simpa [GlobalStageState.activeSet] using hS.e_nonterm hnt)
      rw [h1]
      exact ⟨h2, h3.congr ⟨rfl, rfl, rfl, rfl⟩ rfl⟩)
  have h0 : sweepSeq sch ω d st0 0 = ofAcc (H.clock s) st0 (fun _ => 1) :=
    sweepSeq_bd 0 (Nat.zero_le _)
  have hA : ∀ i ∈ st0.activeSet, (sweepSeq sch ω d st0 0).A i ≠ 0 := fun i hi => by
    have hk : (st0.site i).kind ≠ .terminal := by simpa [GlobalStageState.activeSet] using hi
    rw [h0]; unfold MassState.A
    rw [ofAcc_mass hk]
    change (if (st0.site i).kind = .coupled then
      Replay.A_coupled (st0.site i).a (1 * H.clock s) (st0.site i).rExact else _) ≠ 0
    split_ifs with hc
    · rw [one_mul]; exact norm_pos_iff.1 (c.m_pos.trans_le ((hD i hi).A_ge hc))
    · exact Complex.ofReal_ne_zero.2 ((hD i hi).ell hc).ne'
  refine ⟨by rw [h0]; exact ofAcc_act _ _ _, fun i hi => ?_, hA, fun i hi => ?_,
    fun k hk => (hstep k hk).1, fun k hk => (hstep k hk).2⟩
  · rw [h0]; exact ofAcc_mass (by simpa [GlobalStageState.activeSet] using hi)
  · unfold massP pSite
    refine div_nonneg ?_ (norm_nonneg _)
    rw [h0]; exact (hD i hi).im_nn

/-- **`SweepEnds` of the real sweep.** -/
theorem sweepSeq_ends {c : SiteConst} (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' ηs)
    (hC : TrialsCommitted sch ω d st0) (ht : st0.t = H.clock s)
    (hD : ∀ v ∈ st0.activeSet, SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) (H.clock s) (st0.site v)) :
    SweepEnds P st0 (sweepEndM sch ω d st0) (sweepN sch d) (sweepSeq sch ω d st0) := by
  have hP := sweepSeq_path τ τ' ηs hMa hV hT hC hD
  have h0 : sweepSeq sch ω d st0 0 = ofAcc (H.clock s) st0 (fun _ => 1) :=
    sweepSeq_bd 0 (Nat.zero_le _)
  have hn : sweepSeq sch ω d st0 (sweepN sch d) = accM sch (sweepRunM sch ω d st0) := by
    unfold sweepN; rw [sweepSeq_bd _ le_rfl]; unfold runM; rw [prefixAccM_length]
  have hq := sweepRunM_mass_q sch ω d st0 τ τ' ηs hV hT hC
  have hact : (sweepEndM sch ω d st0).activeSet = (sweepRunM sch ω d st0).st.activeSet :=
    markPending_active _ _
  have hmass : ∀ i ∈ (sweepEndM sch ω d st0).activeSet,
      (accM sch (sweepRunM sch ω d st0)).mass i = P.q := fun i hi => by
    rw [hact] at hi
    exact (ofAcc_mass (by simpa [GlobalStageState.activeSet] using hi)).trans (hq i hi)
  refine ⟨hP.massPath, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]
    refine ⟨rfl, fun i => MassState.CoreEq.refl _, fun i hi => ?_⟩
    rw [ofAcc_mass (by simpa [GlobalStageState.activeSet] using hi), one_mul, ht]; rfl
  · rw [hn]
    refine ⟨rfl, fun i => ?_, fun i hi => ?_⟩
    · obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := markPending_core (sweepRunM sch ω d st0).st
        (sweepRunM sch ω d st0).guards i
      exact ⟨a1.symm, a2.symm, a3.symm, a4.symm⟩
    · rw [hmass i hi]; exact (H.clock_succ s).symm
  · rw [h0]; exact ht
  · rw [hn]; exact H.clock_succ s
  · intro i hi
    rw [hn, hmass i hi]; exact P.hq_lt1.ne

end Sweep

end

end Anderson3D.GapALegalForm
