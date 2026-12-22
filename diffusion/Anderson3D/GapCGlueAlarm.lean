import Anderson3D.GapASchedSweep
import Anderson3D.GapCGeoMarks

/-!
# Part C glue: a spatial alarm of a tile trial produces the spatial count alarm event

If the mass-aware run of a tile raises its spatial alarm, then more than `B_cap` sites near one site
of `Q_test` have a true flip in the tile sample. With seeds that read true flips, this is the event
`spatialCountAlarmFlipEvent` of stage `s + 1` at that site.
-/

namespace Anderson3D.GapCGlue

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-! ## 1. Flips read by a tile sample -/

/-- Some flip of the site `z` in the tile sample, from stage `s` on, is true. -/
def TileFlip (T : TileConfig P H s l) (ω : TileOmega P H T) (z : Torus3D H.L) : Prop :=
  ∃ (hz : z ∈ T.U_phys) (r : Fin (H.m - s)), ω (.phys ⟨z, hz⟩ r) = true

lemma horizonFlipXor_true {k : ℕ} {f : Fin k → Bool} (h : horizonFlipXor f = true) :
    ∃ r, f r = true := by
  by_contra hcon
  have hf : ∀ r, f r = false := fun r => by
    cases hr : f r
    · rfl
    · exact absurd ⟨r, hr⟩ hcon
  have h0 : ∀ L : List (Fin k), L.foldr (fun r acc => xor (f r) acc) false = false := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.foldr_cons, ih, hf a]; rfl
  unfold horizonFlipXor at h
  rw [h0] at h
  exact Bool.noConfusion h

lemma tileFlip_of_next {T : TileConfig P H s l} {ω : TileOmega P H T} {x : Torus3D H.L}
    (h : omegaNextFlip T ω x = true) : TileFlip T ω x := by
  by_cases hx : x ∈ T.U_phys
  · rw [GapA.Sched.nextFlip_of_mem hx] at h
    exact ⟨hx, _, h⟩
  · rw [GapA.Sched.nextFlip_of_notMem hx] at h
    exact Bool.noConfusion h

lemma tileFlip_of_final {T : TileConfig P H s l} {ω : TileOmega P H T} {σ₀ : Torus3D H.L → Bool}
    {x : Torus3D H.L} (h : omegaFinalSign T σ₀ ω x ≠ σ₀ x) : TileFlip T ω x := by
  unfold omegaFinalSign at h
  by_cases hx : x ∈ T.U_phys
  · rw [dite_eq_left hx] at h
    have h1 : horizonFlipXor (fun r : Fin (H.m - s) => ω (.phys ⟨x, hx⟩ r)) = true := by
      cases hc : horizonFlipXor (fun r : Fin (H.m - s) => ω (.phys ⟨x, hx⟩ r))
      · rw [hc, Bool.xor_false] at h; exact absurd rfl h
      · rfl
    obtain ⟨r, hr⟩ := horizonFlipXor_true h1
    exact ⟨hx, r, hr⟩
  · rw [dite_eq_right hx] at h; exact absurd rfl h

/-! ## 2. Marks of a cascade -/

lemma bfsCascade_marks {L : ℕ} [NeZero L] (B_cap R0 : ℕ) (elig : Finset (Torus3D L))
    (σ₀ fin : Torus3D L → Bool) (x : Torus3D L) :
    (∀ z ∈ (bfsCascade B_cap R0 elig σ₀ fin x).marked, z = x ∨ fin z ≠ σ₀ z) ∧
      ((bfsCascade B_cap R0 elig σ₀ fin x).aborted = true →
        B_cap < (bfsCascade B_cap R0 elig σ₀ fin x).marked.card) := by
  let Good : CascadeState L → Prop := fun cs =>
    (∀ z ∈ cs.marked, z = x ∨ fin z ≠ σ₀ z) ∧ (cs.aborted = true → B_cap < cs.marked.card)
  have hstep : ∀ cs, Good cs → Good (bfsCascadeWave B_cap R0 elig σ₀ fin cs) := by
    intro cs h
    unfold bfsCascadeWave
    dsimp only
    split_ifs with h1 h2
    · exact h
    · refine ⟨fun z hz => ?_, fun _ => h2⟩
      rcases Finset.mem_union.1 hz with hz | hz
      · exact h.1 z hz
      · exact Or.inr (Finset.mem_filter.1 hz).2
    · refine ⟨fun z hz => ?_, fun h' => Bool.noConfusion h'⟩
      rcases Finset.mem_union.1 hz with hz | hz
      · exact h.1 z hz
      · exact Or.inr (Finset.mem_filter.1 hz).2
  have hall : ∀ n : ℕ, Good (Nat.rec (⟨{x}, {x}, {x}, false⟩ : CascadeState L)
      (fun _ prev => bfsCascadeWave B_cap R0 elig σ₀ fin prev) n) := by
    intro n
    induction n with
    | zero => exact ⟨fun z hz => Or.inl (Finset.mem_singleton.1 hz), fun h => Bool.noConfusion h⟩
    | succ n ih => exact hstep _ ih
  exact hall (B_cap + 1)

/-! ## 3. The alarm invariant -/

/-- Radius within which the flips counted by an alarm lie. -/
def alarmRad (T : TileConfig P H s l) : ℕ := max T.Ralarm ((T.B_cap + 1) * T.R0)

/-- More than `B_cap` sites with a true flip near one site of `Q_test`, in the late regime. -/
def AlarmWit (T : TileConfig P H s l) (ω : TileOmega P H T) : Prop :=
  T.isLate = true ∧ 1 ≤ s ∧ ∃ c ∈ T.Q_test, ∃ M : Finset (Torus3D H.L), T.B_cap < M.card ∧
    ∀ z ∈ M, ResetGeom.torusLinfDist H.L c z ≤ alarmRad T ∧ TileFlip T ω z

/-- Invariant of the tile steps. -/
structure AlarmInv (T : TileConfig P H s l) (ω : TileOmega P H T) (st : TileExecState P H T) :
    Prop where
  slots : ∀ x ∈ st.remSlots, x ∈ T.slotList
  marks : ∀ z ∈ st.marksSet, TileFlip T ω z
  alarm : st.spatialAlarm = true → AlarmWit T ω

theorem alarmInv_step (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (hI : AlarmInv T ω st) :
    AlarmInv T ω (stepTileExec T A_pass ω st) := by
  obtain ⟨hsl, hma, hal⟩ := hI
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        have hxs : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.slotList :=
          hsl _ (List.getElem_mem hrem)
        have hsl' : ∀ x ∈ st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val,
            x ∈ T.slotList := fun x hx => hsl x (List.mem_of_mem_eraseIdx hx)
        set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem with hx_def
        by_cases hterm : (st.curSt.site x).kind = .terminal
        · simp only [hterm, ↓reduceIte]
          exact ⟨hsl', hma, hal⟩
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte]
            exact ⟨hsl', hma, hal⟩
          · simp only [haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
            · simp only [hrev, and_self, ↓reduceIte]
              have hbm := bfsCascade_marks T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
                st.savedSign (omegaFinalSign T st.savedSign ω) x
              have hbi := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega)
                (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                (omegaFinalSign T st.savedSign ω) x
              have hmk : ∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
                  st.savedSign (omegaFinalSign T st.savedSign ω) x).marked, TileFlip T ω z := by
                intro z hz
                rcases hbm.1 z hz with h | h
                · rw [h]; exact tileFlip_of_next hrev.2.2
                · exact tileFlip_of_final h
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
                  st.savedSign (omegaFinalSign T st.savedSign ω) x).aborted
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hma' : ∀ z ∈ st.marksSet ∪ (bfsCascade T.B_cap T.R0
                    (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                    (omegaFinalSign T st.savedSign ω) x).marked, TileFlip T ω z := fun z hz =>
                  (Finset.mem_union.1 hz).elim (hma z) (hmk z)
                refine ⟨hsl', hma', fun h => ?_⟩
                obtain ⟨c, hc, hcard⟩ := of_decide_eq_true
                  (show checkSpatialAlarm T (st.marksSet ∪ (bfsCascade T.B_cap T.R0
                    (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                    (omegaFinalSign T st.savedSign ω) x).marked) = true from h)
                refine ⟨hrev.1, hrev.2.1, c, hc, _, hcard, fun z hz => ?_⟩
                obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
                exact ⟨hz2.trans (le_max_left _ _), hma' z hz1⟩
              · simp only [↓reduceIte]
                refine ⟨hsl', hma, fun _ => ⟨hrev.1, hrev.2.1, x,
                  T.hslots_sub_test (List.mem_toFinset.2 hxs), _, hbm.2 hab, fun z hz => ?_⟩⟩
                exact ⟨(hbi.2.1 z (hbi.2.2.1 hz)).trans (le_max_right _ _), hmk z hz⟩
            · simp only [hrev, ↓reduceIte]
              exact ⟨hsl', hma, hal⟩
      · simp only [hrem, ↓reduceDIte]
        exact ⟨hsl, hma, hal⟩
    · simp only [↓reduceIte]
      exact ⟨hsl, hma, hal⟩
  · simp only [hk, ↓reduceDIte]
    exact ⟨hsl, hma, hal⟩

/-- **A spatial alarm of the mass-aware run has a witness.** -/
theorem alarmWit_of_prefixM (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T)
    (h : (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = true) : AlarmWit T ω := by
  have hall : ∀ n, AlarmInv T ω (runTilePrefixM T st0 mass0 σ₀ A_pass n ω) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ hx => hx, fun _ hz => absurd hz (Finset.notMem_empty _),
        fun h => Bool.noConfusion h⟩
    | succ n ih => exact alarmInv_step T A_pass ω _ ih
  exact (hall k).alarm h

/-! ## 4. The count alarm event -/

/-- Flips `f` of the full sample cover the flips read by the tile sample. -/
def ReadsTrueFlips (T : TileConfig P H s l) (ω : TileOmega P H T)
    (f : Torus3D H.L × Fin (H.m - 1) → Bool) : Prop :=
  1 ≤ s → ∀ z, TileFlip T ω z → ∃ i : Fin (H.m - 1), s ≤ i.val + 1 ∧ f (z, i) = true

/-- **The witness gives the count alarm event of stage `s + 1`.** -/
theorem AlarmWit.event {T : TileConfig P H s l} {ω : TileOmega P H T} (h : AlarmWit T ω)
    {f : Torus3D H.L × Fin (H.m - 1) → Bool} (hf : ReadsTrueFlips T ω f) {R : ℕ}
    (hR : 3 * alarmRad T ≤ R) (hB : Freedman.BPar ≤ T.B_cap) :
    ∃ c ∈ T.Q_test, f ∈ spatialCountAlarmFlipEvent H.L H.m (s + 1) R c := by
  obtain ⟨_, hs, c, hc, M, hM, hz⟩ := h
  refine ⟨c, hc, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  refine (Nat.succ_le_of_lt (hB.trans_lt hM)).trans (Finset.card_le_card fun z hzM => ?_)
  obtain ⟨hd, hfl⟩ := hz z hzM
  obtain ⟨i, hi, hfi⟩ := hf hs z hfl
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, i, by simpa using hi, hfi⟩⟩
  exact (torusL1Dist_le_three_mul_linf H.L c z).trans (by omega)

end

section Seeds

open Anderson3D.GapA.Sched Anderson3D.GapAProb Anderson3D.GapA.Exec

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- Every flip of a tile sample cut out of the full sample is a true flip, at every depth. -/
theorem fullEmb_readsTrueFlips {s l : ℕ} {T : TileConfig P H s l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    ReadsTrueFlips T ((fullEmb S).pull ω) (fullOmegaFlips ω) := by
  intro hs z hz
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨hzU, r, hr⟩ := hz
    exact ⟨⟨s + 1 - 1 + r.val, TileSeedEmbedding.flipIdx_lt (Nat.succ_pos s) r⟩,
      by simp only; omega, hr⟩

end Seeds

end Anderson3D.GapCGlue
