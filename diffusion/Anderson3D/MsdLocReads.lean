import Anderson3D.MsdLocLink
import Anderson3D.GapLocRead
import Anderson3D.AugSweepLink

/-!
# The trials before a tile are fixed on the atom of the tile

Moment proof, step 11. The bad event of a first trial is an event of its states. The states of a good trial are a function of
the coordinates which the trial reads. The atom of a later tile fixes these coordinates.

* `stepK_congr`, **`runK_congr`**: the run is determined by the coordinates it reads.
* `not_bad_congr`: a trial which is not bad stays so when the coordinates it reads are kept.
-/

namespace Anderson3D.Msd

open Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open scoped BigOperators
open Anderson3D.AugSweep
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapLoc Anderson3D.GapAL Anderson3D.GapAUniform
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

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

/-- **One step of the stopped run is determined by the coordinates it reads.** The proof is the one of `GapLoc.stepTileExec_congr`. -/
theorem stepK_congr {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass : ℝ) (ω₁ ω₂ : TileOmega P H T) (st : TileExecState P H T)
    (hmem1 : ∀ c, c ∈ (stepTileExec T A_pass ω₁ st).readCoords → ω₁ c = ω₂ c) :
    stepTileExecK T K A_pass ω₁ st = stepTileExecK T K A_pass ω₂ st := by
  unfold stepTileExecK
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

/-- The reads of a step of the stopped run. -/
lemma stepK_reads (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    (stepTileExecK T K A ω st).readCoords = (stepTileExec T A ω st).readCoords := by
  have h := congrArg (fun e : TileExecState P H T => e.readCoords) (clearStop_stepTileExecK T K A ω st)
  exact h

lemma runK_read_mono (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ)
    (σ : Torus3D H.L → Bool) (A : ℝ) (ω : TileOmega P H T) {k n : ℕ} (h : k ≤ n) :
    (runTilePrefixK T K st0 m σ A k ω).readCoords ⊆ (runTilePrefixK T K st0 m σ A n ω).readCoords := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    refine ih.trans ?_
    change _ ⊆ (stepTileExecK T K A ω _).readCoords
    rw [stepK_reads]
    exact stepTileExec_readCoords_subset T A ω _

/-- **The stopped run is determined by the coordinates it reads.** -/
theorem runK_congr (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ)
    (σ : Torus3D H.L → Bool) (A : ℝ) {ω₁ ω₂ : TileOmega P H T} {n : ℕ}
    (h : ∀ c ∈ (runTilePrefixK T K st0 m σ A n ω₁).readCoords, ω₁ c = ω₂ c) :
    ∀ k ≤ n, runTilePrefixK T K st0 m σ A k ω₁ = runTilePrefixK T K st0 m σ A k ω₂ := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro hk
    change stepTileExecK T K A ω₁ (runTilePrefixK T K st0 m σ A k ω₁) = stepTileExecK T K A ω₂ (runTilePrefixK T K st0 m σ A k ω₂)
    rw [← ih (by omega)]
    refine stepK_congr T K A ω₁ ω₂ _ fun c hc => h c ?_
    refine runK_read_mono T K st0 m σ A ω₁ hk ?_
    change c ∈ (stepTileExecK T K A ω₁ _).readCoords
    rw [stepK_reads]
    exact hc

section Sched

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}

/-- **A good trial stays good** when the coordinates it reads and the state before it are kept. -/
theorem not_bad_congr {s : Fin H.m} {j : ℕ} {hj : j < (sched F A_pass signOf s).order.length}
    {acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (hacc : acc ω' = acc ω)
    (hg : goodM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st (acc ω).mass (signOf (acc ω).st) A_pass
      ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]).numSlots
      ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω))
    (hr : ReadAgree (sched F A_pass signOf s) ω ω' (acc ω) (sched F A_pass signOf s).order[j])
    (h : ω ∉ badAt F A_pass signOf s j hj acc) : ω' ∉ badAt F A_pass signOf s j hj acc := by
  have h0 := runTilePrefixK_eq_free ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
    (K := passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
    (signOf (acc ω).st) A_pass ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) hg.1
  have h1 := runK_congr ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
    (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
    (signOf (acc ω).st) A_pass (fun c hc => hr c (by rw [h0] at hc; exact hc))
  intro hb
  refine h ?_
  unfold badAt alarmAt failAt at hb ⊢
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, hacc] at hb
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  refine hb.imp (fun q => ⟨Finset.mem_univ _, ?_⟩) (fun q => ⟨Finset.mem_univ _, ?_⟩)
  · have q2 := q.2
    unfold alarmM at q2 ⊢
    rw [Finset.mem_filter] at q2 ⊢
    exact ⟨Finset.mem_univ _, by rw [h1 _ le_rfl]; exact q2.2⟩
  · have hst : ∀ k, runTilePrefixK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
        (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
        (signOf (acc ω).st) A_pass k ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) =
        runTilePrefixK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
        (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
        (signOf (acc ω).st) A_pass k ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω') := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        by_cases hk : k + 1 ≤ ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]).numSlots
        · exact h1 _ hk
        · change stepTileExecK _ _ A_pass _ (runTilePrefixK _ _ _ _ _ A_pass k _) = stepTileExecK _ _ A_pass _ (runTilePrefixK _ _ _ _ _ A_pass k _)
          rw [← ih]
          have hi := runTilePrefixK_stepIdx ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
            (K := passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
            (signOf (acc ω).st) A_pass ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω) k
          have hn : ¬ (runTilePrefixK ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
            (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
            (signOf (acc ω).st) A_pass k ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)).stepIdx <
              ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]).numSlots := by rw [hi]; omega
          unfold stepTileExecK
          simp only [hn, ↓reduceDIte]
    exact (GapACond.trialFailM_runDet _ _ _ _ _ _ _ hst).2 q.2

end Sched

end

end Anderson3D.Msd
