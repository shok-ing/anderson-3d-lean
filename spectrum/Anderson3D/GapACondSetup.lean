import Anderson3D.GapACondLaw

/-!
# Part A, conditional tile bound: `TileTrialSetup` for the fed tile law

The declarations of `TileTrialSetup` that depend on `tileP`, on the initial tile state or on `TilePrestateCond`, elaborated again with
`tileP` = the fed law and `initTileExecState` = the mass-aware state,
both from `GapACondLaw`, and `TilePrestateCondP` for `TilePrestateCond`.
Every proof is unchanged.
Documentation is at the original declarations.
-/

namespace Anderson3D.OrdinaryTile.GapACond

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools
open private stepTileExec_cascade_mem_readCoords stepTileExec_nextFlip_mem_readCoords stepTileExec_slot_mem_readCoords from Anderson3D.TileTrialSetup

noncomputable section

variable [FeedFam] 

def runTilePrefix {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) : TileExecState P H T :=
  Nat.rec (initTileExecState T st0 initSign)
    (fun _ prev => stepTileExec T A_pass ω prev) k

def prefixTranscript {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) :
    Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c) :=
  fun j c =>
    if c ∈ (runTilePrefix T st0 initSign A_pass j.val ω).readCoords then some (ω c) else none

abbrev tileFiltration {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) : MeasurableSpace (TileOmega P H T) :=
  MeasurableSpace.comap (prefixTranscript T st0 initSign A_pass k) ⊤

lemma tileFiltration_le {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) :
    tileFiltration T st0 initSign A_pass k ≤ ⊤ :=
  comap_top_le_top _

theorem tileFiltration_mono {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) :
    Monotone (tileFiltration T st0 initSign A_pass) := by
  intro k₁ k₂ hle
  refine comap_top_mono_of_factor (proj := fun tr j => tr ⟨j.val, by omega⟩) fun ω => ?_
  funext j c; rfl

lemma runTilePrefix_stepIdx {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    (runTilePrefix T st0 initSign A_pass k ω).stepIdx = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).stepIdx = k + 1
    rw [stepTileExec_stepIdx, ih]

lemma runTilePrefix_remSlots_invariants {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    ((runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      k ≤ T.numSlots → (runTilePrefix T st0 initSign A_pass k ω).remSlots.length = T.numSlots - k) ∧
    (runTilePrefix T st0 initSign A_pass k ω).remSlots.Nodup := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => by simp [runTilePrefix, initTileExecState, TileConfig.numSlots], ?_⟩
    exact T.hslots_nodup
  | succ k ih =>
    rcases ih with ⟨hlen, hnd⟩
    have hstep_idx := runTilePrefix_stepIdx T st0 initSign A_pass k ω
    set st := runTilePrefix T st0 initSign A_pass k ω
    change ((stepTileExec T A_pass ω st).stopped = false → k + 1 ≤ T.numSlots →
        (stepTileExec T A_pass ω st).remSlots.length = T.numSlots - (k + 1)) ∧
      (stepTileExec T A_pass ω st).remSlots.Nodup
    unfold stepTileExec
    by_cases hk : st.stepIdx < T.numSlots
    · simp only [hk, ↓reduceDIte]
      cases hstop : st.stopped
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hk_le : k ≤ T.numSlots := by omega
        have hlen_st : st.remSlots.length = T.numSlots - k := hlen hstop hk_le
        have hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length := by
          have hlt := (omegaLehmer T ω ⟨st.stepIdx, hk⟩).isLt
          dsimp only at hlt; omega
        simp only [hrem, ↓reduceDIte]
        have herase_len : (st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val).length = T.numSlots - (k + 1) := by
          rw [List.length_eraseIdx_of_lt hrem, hlen_st]; omega
        have herase_nd : (st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val).Nodup :=
          hnd.sublist (List.eraseIdx_sublist _ _)
        by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
        · simp only [hterm, ↓reduceIte]; exact ⟨fun _ _ => herase_len, herase_nd⟩
        · simp only [hterm, ↓reduceIte]
          by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
          · simp only [haux, ↓reduceIte, advanceTileRecords_remSlots]; exact ⟨fun _ _ => herase_len, herase_nd⟩
          · simp only [haux, ↓reduceIte]
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
            · simp only [hrev, and_self, ↓reduceIte]
              cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                  (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
              · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_remSlots]
                exact ⟨fun _ _ => herase_len, herase_nd⟩
              · simp only [↓reduceIte]; exact ⟨fun h _ => Bool.noConfusion h, herase_nd⟩
            · simp only [hrev, ↓reduceIte, advanceTileRecords_remSlots]
              exact ⟨fun _ _ => herase_len, herase_nd⟩
      · simp only [↓reduceIte]; exact ⟨fun h _ => Bool.noConfusion h, hnd⟩
    · simp only [hk, ↓reduceDIte]; exact ⟨fun _ hle => by omega, hnd⟩

theorem runTilePrefix_depends_on_readCoords {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω₁ ω₂ : TileOmega P H T)
    (hagree : ∀ c ∈ (runTilePrefix T st0 initSign A_pass k ω₁).readCoords, ω₁ c = ω₂ c) :
    runTilePrefix T st0 initSign A_pass k ω₁ = runTilePrefix T st0 initSign A_pass k ω₂ ∧
    prefixTranscript T st0 initSign A_pass k ω₁ = prefixTranscript T st0 initSign A_pass k ω₂ := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    funext j c
    simp [prefixTranscript, runTilePrefix, initTileExecState]
  | succ k ih =>
    have hsub : (runTilePrefix T st0 initSign A_pass k ω₁).readCoords ⊆
        (runTilePrefix T st0 initSign A_pass (k + 1) ω₁).readCoords :=
      stepTileExec_readCoords_subset T A_pass ω₁ (runTilePrefix T st0 initSign A_pass k ω₁)
    obtain ⟨hrun_k, htr_k⟩ := ih (fun c hc => hagree c (hsub hc))
    have hstep_eq : stepTileExec T A_pass ω₁ (runTilePrefix T st0 initSign A_pass k ω₁) =
        stepTileExec T A_pass ω₂ (runTilePrefix T st0 initSign A_pass k ω₁) := by
      set st := runTilePrefix T st0 initSign A_pass k ω₁
      have hmem1 : ∀ c, c ∈ (stepTileExec T A_pass ω₁ st).readCoords → ω₁ c = ω₂ c := hagree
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
    have hrun_succ : runTilePrefix T st0 initSign A_pass (k + 1) ω₁ =
        runTilePrefix T st0 initSign A_pass (k + 1) ω₂ := by
      change stepTileExec T A_pass ω₁ (runTilePrefix T st0 initSign A_pass k ω₁) =
        stepTileExec T A_pass ω₂ (runTilePrefix T st0 initSign A_pass k ω₂)
      rw [← hrun_k]; exact hstep_eq
    refine ⟨hrun_succ, ?_⟩
    funext j c
    by_cases hj : j.val < k + 1
    · exact congrFun (congrFun htr_k ⟨j.val, hj⟩) c
    · have hjeq : j.val = k + 1 := by have := j.isLt; omega
      simp only [prefixTranscript, hjeq, ← hrun_succ]
      by_cases hc : c ∈ (runTilePrefix T st0 initSign A_pass (k + 1) ω₁).readCoords
      · rw [ite_eq_left hc, ite_eq_left hc, hagree c hc]
      · rw [ite_eq_right hc, ite_eq_right hc]

theorem prefixTranscript_fiber_eq_cylinder {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    Finset.univ.filter (fun ω' => prefixTranscript T st0 initSign A_pass k ω' =
        prefixTranscript T st0 initSign A_pass k ω) =
      Replay.FiniteProductSpace.cylinder (runTilePrefix T st0 initSign A_pass k ω).readCoords ω := by
  ext ω'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Replay.FiniteProductSpace.cylinder]
  constructor
  · intro heq c hc
    have h1 := congrFun (congrFun heq (Fin.last k)) c
    simp only [prefixTranscript, Fin.val_last, ite_eq_left hc] at h1
    split_ifs at h1 with hc'
    · exact Option.some.inj h1
  · intro hcyl
    exact (runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω ω'
      (fun c hc => (hcyl c hc).symm)).2.symm

lemma stronglyMeasurable_runTilePrefix_comp {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) {E : Type*} [TopologicalSpace E] (g : TileExecState P H T → E) :
    StronglyMeasurable[tileFiltration T st0 initSign A_pass k]
      (fun ω => g (runTilePrefix T st0 initSign A_pass k ω)) := by
  classical
  let tr := prefixTranscript T st0 initSign A_pass k
  let gTr : (Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c)) → E := fun t =>
    if h : ∃ ω, tr ω = t then g (runTilePrefix T st0 initSign A_pass k h.choose)
    else g (initTileExecState T st0 initSign)
  have hfac : (fun ω => g (runTilePrefix T st0 initSign A_pass k ω)) = fun ω => gTr (tr ω) := by
    funext ω
    have hex : ∃ ω', tr ω' = tr ω := ⟨ω, rfl⟩
    simp only [gTr, dite_eq_left hex]
    have hcyl : hex.choose ∈ Replay.FiniteProductSpace.cylinder
        (runTilePrefix T st0 initSign A_pass k ω).readCoords ω := by
      rw [← prefixTranscript_fiber_eq_cylinder]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩
    rw [(runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω hex.choose
      (fun c hc => ((Finset.mem_filter.mp hcyl).2 c hc).symm)).1]
  rw [hfac]
  exact stronglyMeasurable_comap_of_factor tr gTr

lemma slot_not_mem_readCoords_before {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) (j : Fin T.numSlots) (hkj : k ≤ j.val) :
    TileCoord.slot j ∉ (runTilePrefix T st0 initSign A_pass k ω).readCoords := by
  induction k with
  | zero => simp [runTilePrefix, initTileExecState]
  | succ k ih =>
    have hidx := runTilePrefix_stepIdx T st0 initSign A_pass k ω
    have hprev := ih (Nat.le_of_succ_le hkj)
    set st := runTilePrefix T st0 initSign A_pass k ω
    change TileCoord.slot j ∉ (stepTileExec T A_pass ω st).readCoords
    unfold stepTileExec
    by_cases hk : st.stepIdx < T.numSlots
    · simp only [hk, ↓reduceDIte]
      have hne : j ≠ ⟨st.stepIdx, hk⟩ := fun heq => by
        have hval := congrArg Fin.val heq; dsimp only at hval; omega
      cases hstop : st.stopped
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
        · simp only [hrem, ↓reduceDIte]
          by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
          · simp only [hterm, ↓reduceIte, Finset.mem_insert, TileCoord.slot.injEq]; push Not; exact ⟨hne, hprev⟩
          · simp only [hterm, ↓reduceIte]
            by_cases haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true
            · simp only [haux, ↓reduceIte, advanceTileRecords_readCoords, Finset.mem_insert, TileCoord.slot.injEq]
              push Not; exact ⟨hne, hprev⟩
            · simp only [haux, ↓reduceIte]
              have hnot2 : TileCoord.slot j ∉
                  if hx : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem ∈ T.U_phys then
                    insert (TileCoord.phys ⟨_, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                      (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
                  else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords := by
                split_ifs
                · simp only [Finset.mem_insert, reduceCtorEq, TileCoord.slot.injEq, false_or]
                  push Not; exact ⟨hne, hprev⟩
                · simp only [Finset.mem_insert, TileCoord.slot.injEq]; push Not; exact ⟨hne, hprev⟩
              by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) = true
              · simp only [hrev, and_self, ↓reduceIte]
                cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
                    (omegaFinalSign T st.savedSign ω) (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).aborted
                · simp only [Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords, Finset.mem_union]
                  push Not; exact ⟨hnot2, by simp⟩
                · simp only [↓reduceIte, Finset.mem_union]; push Not; exact ⟨hnot2, by simp⟩
              · simp only [hrev, ↓reduceIte, advanceTileRecords_readCoords]; exact hnot2
        · simp only [hrem, ↓reduceDIte, Finset.mem_insert, TileCoord.slot.injEq]; push Not; exact ⟨hne, hprev⟩
      · simp only [↓reduceIte]; exact hprev
    · simp only [hk, ↓reduceDIte]; exact hprev

theorem allAux_runTilePrefix_no_phys {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (hall : T.allAux = true)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ)
    (ω : TileOmega P H T) :
    (∀ x r, TileCoord.phys x r ∉ (runTilePrefix T st0 initSign A_pass k ω).readCoords) ∧
    (runTilePrefix T st0 initSign A_pass k ω).marksSet = ∅ ∧
    (runTilePrefix T st0 initSign A_pass k ω).spatialAlarm = false := by
  induction k with
  | zero => simp [runTilePrefix, initTileExecState]
  | succ k ih =>
    rcases ih with ⟨hnp, hm, ha⟩
    have hstep : runTilePrefix T st0 initSign A_pass (k + 1) ω =
        stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω) := rfl
    rw [hstep]; unfold stepTileExec
    set st := runTilePrefix T st0 initSign A_pass k ω
    by_cases hk : st.stepIdx < T.numSlots
    · simp only [hk, ↓reduceDIte]
      cases hstop : st.stopped
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
        · simp only [hrem, ↓reduceDIte]
          by_cases hterm : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .terminal
          · simp only [hterm, ↓reduceIte]
            refine ⟨fun x r hmem => ?_, hm, ha⟩
            rcases Finset.mem_insert.mp hmem with h | h
            · cases h
            · exact hnp x r h
          · simp only [hterm, ↓reduceIte]
            have haux : (st.curSt.site (st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem)).kind = .auxiliary ∨ T.allAux = true := Or.inr hall
            simp only [haux, ↓reduceIte, advanceTileRecords_readCoords, advanceTileRecords_marksSet,
              advanceTileRecords_spatialAlarm]
            refine ⟨fun x r hmem => ?_, hm, ha⟩
            rcases Finset.mem_insert.mp hmem with h | h
            · cases h
            · exact hnp x r h
        · simp only [hrem, ↓reduceDIte]
          refine ⟨fun x r hmem => ?_, hm, ha⟩
          rcases Finset.mem_insert.mp hmem with h | h
          · cases h
          · exact hnp x r h
      · simp only [↓reduceIte]; exact ⟨hnp, hm, ha⟩
    · simp only [hk, ↓reduceDIte]; exact ⟨hnp, hm, ha⟩

end

end Anderson3D.OrdinaryTile.GapACond
