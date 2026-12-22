import Anderson3D.GapLocStep

/-!
# Replay locality: what a free run reads

* `stepTileExec_congr`: one step from an arbitrary state is determined by the sample on the coordinates
  read (one-step form of `OrdinaryTile.runTilePrefix_depends_on_readCoords`, whose proof is repeated
  here for an arbitrary state).
* `iterFree_congr`: the same for free runs.
* `iterFree_read_terminal`: in an alarm-free run, a flip later than the next one was read only at sites
  which are terminal.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

private lemma stepTileExec_slot_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false) :
    TileCoord.slot ⟨st.stepIdx, hk⟩ ∈ (stepTileExec T A_pass ω st).readCoords := by
  unfold stepTileExec
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte]
  by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  · simp only [hrem, ↓reduceDIte]
    by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
    · simp only [hterm, ↓reduceIte]; exact Finset.mem_insert_self _ _
    · simp only [hterm, ↓reduceIte]
      by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
      · simp only [haux, ↓reduceIte, advanceTileRecords_readCoords]; exact Finset.mem_insert_self _ _
      · simp only [haux, ↓reduceIte]
        have hmem2 : TileCoord.slot ⟨st.stepIdx, hk⟩ ∈
            if hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys then
              insert (TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
            else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords := by
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_self _ _
        by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
        · simp only [hrev, and_self, ↓reduceIte]
          cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
              (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
          · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords]; exact Finset.mem_union_left _ hmem2
          · simp only [↓reduceIte]; exact Finset.mem_union_left _ hmem2
        · simp only [hrev, ↓reduceIte, advanceTileRecords_readCoords]; exact hmem2
  · simp only [hrem, ↓reduceDIte]; exact Finset.mem_insert_self _ _

private lemma stepTileExec_nextFlip_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
    (hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind ≠ .terminal)
    (haux : ¬((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true))
    (hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys) :
    TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ (stepTileExec T A_pass ω st).readCoords := by
  unfold stepTileExec
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux, hx]
  by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
  · simp only [hrev, and_self, ↓reduceIte]
    cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
    · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · simp only [↓reduceIte]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · simp only [hrev, ↓reduceIte, advanceTileRecords_readCoords]; exact Finset.mem_insert_self _ _

private lemma stepTileExec_cascade_mem_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hk : st.stepIdx < T.numSlots) (hstop : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
    (hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind ≠ .terminal)
    (haux : ¬((st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true))
    (hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true)
    (z : Torus3D H.L) (hzu : z ∈ T.U_phys) (r : Fin (H.m - s))
    (hz : z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).queried) :
    TileCoord.phys ⟨z, hzu⟩ r ∈ (stepTileExec T A_pass ω st).readCoords := by
  unfold stepTileExec
  simp only [hk, ↓reduceDIte, hstop, Bool.false_eq_true, ↓reduceIte, hrem, hterm, haux, hrev, and_self]
  cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
      (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
  · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz]⟩)
  · simp only [↓reduceIte]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz]⟩)

/-- **One step is determined by the coordinates it reads.** -/
theorem stepTileExec_congr {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (A_pass : ℝ) (ω₁ ω₂ : TileOmega P H T) (st : TileExecState P H T)
    (hmem1 : ∀ c, c ∈ (stepTileExec T A_pass ω₁ st).readCoords → ω₁ c = ω₂ c) :
    stepTileExec T A_pass ω₁ st = stepTileExec T A_pass ω₂ st := by
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hslot_eq : ω₁ (.slot ⟨st.stepIdx, hk⟩) = ω₂ (.slot ⟨st.stepIdx, hk⟩) :=
        hmem1 _ (stepTileExec_slot_mem_readCoords T A_pass ω₁ st hk hstop)
      have hleh : omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩ = omegaLehmer T ω₂ ⟨st.stepIdx, hk⟩ := by
        unfold omegaLehmer; rw [hslot_eq]
      have haux : omegaAuxBit T ω₁ ⟨st.stepIdx, hk⟩ = omegaAuxBit T ω₂ ⟨st.stepIdx, hk⟩ := by
        unfold omegaAuxBit; rw [hslot_eq]
      simp only [hleh, haux]
      by_cases hrem : (omegaLehmer T ω₂ ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte]
        set x := st.remSlots[(omegaLehmer T ω₂ ⟨st.stepIdx, hk⟩).val]'hrem
        by_cases hterm : (st.curSt.site x).kind = .terminal
        · simp only [x, hterm, ↓reduceIte]
        · simp only [x, hterm, ↓reduceIte]
          by_cases haux_k : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
          · simp only [x, haux_k, ↓reduceIte]
          · simp only [x, haux_k, ↓reduceIte]
            have hrem1 : (omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val < st.remSlots.length := by rwa [hleh]
            have hx_eq : st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1 = x := by
              simp only [x, hleh]
            have hf_eq : omegaNextFlip T ω₁ x = omegaNextFlip T ω₂ x := by
              unfold omegaNextFlip
              by_cases hx : x ∈ T.U_phys
              · simp only [hx, ↓reduceDIte]
                have hx1 : st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1 ∈ T.U_phys := by rwa [hx_eq]
                have hmemx := stepTileExec_nextFlip_mem_readCoords T A_pass ω₁ st hk hstop hrem1
                  (by rwa [hx_eq]) (by rwa [hx_eq]) hx1
                have hcoord : (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ :
                      TileCoord H.L T.numSlots T.U_phys (H.m - s)) =
                    TileCoord.phys ⟨st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1, hx1⟩
                      ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ := by
                  congr 1; exact Subtype.ext hx_eq.symm
                exact hmem1 _ (hcoord.symm ▸ hmemx)
              · simp only [hx, ↓reduceDIte]
            simp only [x, hf_eq]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω₂ x = true
            · simp only [x, hrev, and_self, ↓reduceIte]
              set elig := st.curSt.activeSet \ st.curSt.pendingSet
              have hrev1 : T.isLate = true ∧ 1 ≤ s ∧
                  omegaNextFlip T ω₁ (st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1) = true := by
                rwa [hx_eq, hf_eq]
              have hq_agree1 : ∀ z ∈ (bfsCascade T.B_cap T.R0 elig st.savedSign
                  (omegaFinalSign T st.savedSign ω₁) x).queried,
                  omegaFinalSign T st.savedSign ω₁ z = omegaFinalSign T st.savedSign ω₂ z := by
                intro z hz
                unfold omegaFinalSign
                by_cases hzu : z ∈ T.U_phys
                · simp only [hzu, ↓reduceDIte]; congr 2; funext r
                  have hz1 : z ∈ (bfsCascade T.B_cap T.R0 elig st.savedSign
                      (omegaFinalSign T st.savedSign ω₁)
                      (st.remSlots[(omegaLehmer T ω₁ ⟨st.stepIdx, hk⟩).val]'hrem1)).queried := by rwa [hx_eq]
                  exact hmem1 _ (stepTileExec_cascade_mem_readCoords T A_pass ω₁ st hk hstop hrem1
                    (by rwa [hx_eq]) (by rwa [hx_eq]) hrev1 z hzu r hz1)
                · simp only [hzu, ↓reduceDIte]
              have hcs_eq : bfsCascade T.B_cap T.R0 elig st.savedSign (omegaFinalSign T st.savedSign ω₁) x =
                  bfsCascade T.B_cap T.R0 elig st.savedSign (omegaFinalSign T st.savedSign ω₂) x := by
                let w1 := bfsCascadeWave T.B_cap T.R0 elig st.savedSign (omegaFinalSign T st.savedSign ω₁)
                let w2 := bfsCascadeWave T.B_cap T.R0 elig st.savedSign (omegaFinalSign T st.savedSign ω₂)
                let it1 : ℕ → CascadeState H.L := Nat.rec
                  { marked := {x}, frontier := {x}, queried := {x}, aborted := false } (fun _ p => w1 p)
                let it2 : ℕ → CascadeState H.L := Nat.rec
                  { marked := {x}, frontier := {x}, queried := {x}, aborted := false } (fun _ p => w2 p)
                have hmono_q : ∀ m n, m ≤ n → (it1 m).queried ⊆ (it1 n).queried := by
                  intro m n hmn; induction hmn with
                  | refl => exact Finset.Subset.refl _
                  | @step k' _ ih =>
                    refine Finset.Subset.trans ih ?_
                    intro z hz
                    have hst : it1 (k' + 1) = w1 (it1 k') := rfl
                    rw [hst]; unfold w1 bfsCascadeWave; dsimp only
                    split_ifs <;> simp [Finset.mem_union, hz]
                have hit_eq : ∀ n ≤ T.B_cap + 1, it1 n = it2 n := by
                  intro n hn; induction n with
                  | zero => rfl
                  | succ n ih =>
                    have hprev := ih (Nat.le_of_succ_le hn)
                    change w1 (it1 n) = w2 (it2 n)
                    rw [← hprev]; unfold w1 w2 bfsCascadeWave; dsimp only
                    by_cases hh : (it1 n).aborted = true ∨ (it1 n).frontier = ∅
                    · simp only [hh, ↓reduceIte]
                    · simp only [hh, ↓reduceIte]
                      have hnm : ∀ z ∈ elig.filter (fun z => z ∉ (it1 n).queried ∧
                          ∃ u ∈ (it1 n).frontier, ResetGeom.torusLinfDist H.L u z ≤ T.R0),
                          omegaFinalSign T st.savedSign ω₁ z = omegaFinalSign T st.savedSign ω₂ z := by
                        intro z hz
                        have hz_succ : z ∈ (it1 (n + 1)).queried := by
                          have hst : it1 (n + 1) = w1 (it1 n) := rfl
                          rw [hst]; unfold w1 bfsCascadeWave; dsimp only
                          simp only [hh, ↓reduceIte]
                          split_ifs <;> exact Finset.mem_union_right _ hz
                        exact hq_agree1 z (hmono_q (n + 1) (T.B_cap + 1) hn hz_succ)
                      have hfilt : (elig.filter (fun z => z ∉ (it1 n).queried ∧
                          ∃ u ∈ (it1 n).frontier, ResetGeom.torusLinfDist H.L u z ≤ T.R0)).filter
                          (fun z => omegaFinalSign T st.savedSign ω₁ z ≠ st.savedSign z) =
                        (elig.filter (fun z => z ∉ (it1 n).queried ∧
                          ∃ u ∈ (it1 n).frontier, ResetGeom.torusLinfDist H.L u z ≤ T.R0)).filter
                          (fun z => omegaFinalSign T st.savedSign ω₂ z ≠ st.savedSign z) :=
                        Finset.filter_congr fun z hz => by rw [hnm z hz]
                      simp only [hfilt]
                exact hit_eq (T.B_cap + 1) le_rfl
              have hq_agree2 : ∀ z ∈ (bfsCascade T.B_cap T.R0 elig st.savedSign
                  (omegaFinalSign T st.savedSign ω₂) x).queried,
                  omegaFinalSign T st.savedSign ω₁ z = omegaFinalSign T st.savedSign ω₂ z :=
                fun z hz => hq_agree1 z (hcs_eq ▸ hz)
              simp only [x, elig, hcs_eq]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω₂) x).aborted
              · simp only [Bool.false_eq_true, ↓reduceIte]
                set Q2 := (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                    (omegaFinalSign T st.savedSign ω₂) x).queried
                have hdZ : (fun z => if z ∈ Q2 then
                    ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₁ z) : ℝ) : ℂ) -
                      tilePhysDiag T st z else 0) =
                  (fun z => if z ∈ Q2 then
                    ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₂ z) : ℝ) : ℂ) -
                      tilePhysDiag T st z else 0) := by
                  funext z; by_cases hz : z ∈ Q2 <;> simp [hz, hq_agree2]
                have hcum : (fun i => st.cumDiagShift i +
                    if i ∈ Q2 then
                      ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₁ i) : ℝ) : ℂ) -
                        tilePhysDiag T st i else 0) =
                  (fun i => st.cumDiagShift i +
                    if i ∈ Q2 then
                      ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₂ i) : ℝ) : ℂ) -
                        tilePhysDiag T st i else 0) := by
                  funext i; by_cases hi : i ∈ Q2 <;> simp [hi, hq_agree2]
                have hsite : (fun i => if i ∈ Q2 then
                    { (st.curSt.site i) with
                      kind := .terminal,
                      a := P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₁ i), clockIdx := H.m }
                    else st.curSt.site i) =
                  (fun i => if i ∈ Q2 then
                    { (st.curSt.site i) with
                      kind := .terminal,
                      a := P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω₂ i), clockIdx := H.m }
                    else st.curSt.site i) := by
                  funext i; by_cases hi : i ∈ Q2 <;> simp [hi, hq_agree2]
                simp only [Q2, x] at hdZ hcum hsite ⊢
                rw [hdZ, hcum, hsite]
              · simp only [↓reduceIte]
            · simp only [x, hrev, ↓reduceIte]
      · simp only [hrem, ↓reduceDIte]
    · simp only [↓reduceIte]
  · simp only [hk, ↓reduceDIte]

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

lemma iterFree_read_mono (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (ini : TileExecState P H T) {k n : ℕ} (h : k ≤ n) :
    (iterFree T A_pass ω ini k).readCoords ⊆ (iterFree T A_pass ω ini n).readCoords := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (stepTileExec_readCoords_subset T A_pass ω _)

/-- **A free run is determined by the coordinates it reads.** -/
theorem iterFree_congr (T : TileConfig P H s l) (A_pass : ℝ) {ω₁ ω₂ : TileOmega P H T}
    (ini : TileExecState P H T) {n : ℕ}
    (h : ∀ c ∈ (iterFree T A_pass ω₁ ini n).readCoords, ω₁ c = ω₂ c) :
    ∀ k ≤ n, iterFree T A_pass ω₁ ini k = iterFree T A_pass ω₂ ini k := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro hk
    rw [iterFree_succ, iterFree_succ, ← ih (by omega)]
    refine congrArg clearStop (stepTileExec_congr T A_pass ω₁ ω₂ _ fun c hc => h c ?_)
    exact iterFree_read_mono T A_pass ω₁ ini hk hc

/-- A flip after the next one is read only in a cascade. -/
lemma step_read_phys (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (z : {z // z ∈ T.U_phys}) (r : Fin (H.m - s)) (hr : r.val ≠ 0)
    (h : TileCoord.phys z r ∈ (stepTileExec T A_pass ω st).readCoords) :
    TileCoord.phys z r ∈ st.readCoords ∨
      ((stepTileExec T A_pass ω st).curSt.site z.1).kind = .terminal ∨
      (stepTileExec T A_pass ω st).spatialAlarm = true := by
  unfold stepTileExec at h ⊢
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte] at h ⊢
    cases hstop : st.stopped
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
      · simp only [hrem, ↓reduceDIte] at h ⊢
        by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
        · simp only [hterm, ↓reduceIte] at h
          exact Or.inl ((Finset.mem_insert.mp h).resolve_left fun h' => by cases h')
        · simp only [hterm, ↓reduceIte] at h ⊢
          by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte, advanceTileRecords_readCoords] at h
            exact Or.inl ((Finset.mem_insert.mp h).resolve_left fun h' => by cases h')
          · simp only [haux, ↓reduceIte] at h ⊢
            have h2 : TileCoord.phys z r ∈ (if hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys then
                  insert (TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                    (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
                else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords) →
                TileCoord.phys z r ∈ st.readCoords := by
              intro h'
              split_ifs at h'
              · rcases Finset.mem_insert.mp h' with h' | h'
                · refine absurd ?_ hr
                  injection h' with _ h''
                  rw [h'']
                · exact (Finset.mem_insert.mp h').resolve_left fun h' => by cases h'
              · exact (Finset.mem_insert.mp h').resolve_left fun h' => by cases h'
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
            · simp only [hrev, and_self, ↓reduceIte] at h ⊢
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
              · simp only [hab, Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords] at h ⊢
                rcases Finset.mem_union.mp h with h | h
                · exact Or.inl (h2 h)
                · have hz := (Finset.mem_filter.mp h).2
                  simp only [decide_eq_true_eq] at hz
                  refine Or.inr (Or.inl ?_)
                  exact congrArg SiteData.kind (ite_eq_left hz)
              · simp only [↓reduceIte]; exact Or.inr (Or.inr trivial)
            · simp only [hrev, ↓reduceIte, advanceTileRecords_readCoords] at h
              exact Or.inl (h2 h)
      · simp only [hrem, ↓reduceDIte] at h
        exact Or.inl ((Finset.mem_insert.mp h).resolve_left fun h' => by cases h')
    · simp only [hstop, ↓reduceIte] at h; exact Or.inl h
  · simp only [hk, ↓reduceDIte] at h; exact Or.inl h

lemma SlotEffect.terminal {T : TileConfig P H s l} {ω : TileOmega P H T} {ξ : Bool}
    {st st' : TileExecState P H T} {x : Torus3D H.L} (h : SlotEffect T ω ξ st st' x) {z : Torus3D H.L}
    (hz : (st.curSt.site z).kind = .terminal) : (st'.curSt.site z).kind = .terminal := by
  cases h with
  | skip _ hsite _ _ _ _ => rw [hsite]; exact hz
  | aux hk _ hsite _ _ _ _ =>
    have hne : z ≠ x := by rintro rfl; exact hk hz
    rw [hsite]; dsimp only; rw [ite_eq_right hne]; exact hz
  | flip hk _ _ hsite _ _ _ _ =>
    have hne : z ≠ x := by rintro rfl; exact SiteKind.noConfusion (hk.symm.trans hz)
    rw [hsite]; dsimp only; rw [ite_eq_right hne]; exact hz
  | cascade _ _ _ _ hsite _ _ _ _ =>
    rw [hsite]; dsimp only; split_ifs
    · rfl
    · exact hz
  | abort _ _ _ _ hsite _ _ _ _ => rw [hsite]; exact hz

/-- **In an alarm-free run the flips after the next one were read only at terminal sites.** -/
theorem iterFree_read_terminal (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (ini : TileExecState P H T) (h0 : ini.stepIdx = 0) (hst : ini.stopped = ini.spatialAlarm)
    (hrs : ini.remSlots = T.slotList) (hrd : ini.readCoords = ∅) (k : ℕ) (hk : k ≤ T.numSlots)
    (hal : (iterFree T A_pass ω ini k).spatialAlarm = false) (z : {z // z ∈ T.U_phys})
    (r : Fin (H.m - s)) (hr : r.val ≠ 0)
    (h : TileCoord.phys z r ∈ (iterFree T A_pass ω ini k).readCoords) :
    ((iterFree T A_pass ω ini k).curSt.site z.1).kind = .terminal := by
  induction k with
  | zero => change _ ∈ ini.readCoords at h; rw [hrd] at h; exact absurd h (Finset.notMem_empty _)
  | succ k ih =>
    have hs := iterFree_stopped T A_pass ω ini hst k
    have hidx := iterFree_stepIdx T A_pass ω ini h0 k
    have hal0 : (iterFree T A_pass ω ini k).spatialAlarm = false :=
      alarm_mono_step T A_pass ω _ hs hal
    have S := slotInv_iterFree T A_pass ω ini h0 hst hrs k (by omega) hal0
    have hkk : (iterFree T A_pass ω ini k).stepIdx < T.numSlots := by omega
    have hrem : (omegaLehmer T ω ⟨(iterFree T A_pass ω ini k).stepIdx, hkk⟩).val <
        (iterFree T A_pass ω ini k).remSlots.length := by
      have h' := (omegaLehmer T ω ⟨(iterFree T A_pass ω ini k).stepIdx, hkk⟩).isLt
      rw [S.len]; dsimp only at h'; omega
    rcases step_read_phys T A_pass ω (iterFree T A_pass ω ini k) z r hr h with h1 | h1 | h1
    · exact (freeStep_cases T A_pass ω _ hkk (hs.trans hal0) hrem).2.terminal (ih (by omega) hal0 h1)
    · exact h1
    · exact absurd (show (stepTileExec T A_pass ω (iterFree T A_pass ω ini k)).spatialAlarm = false
        from hal) (by rw [h1]; decide)

end

end Anderson3D.GapLoc
