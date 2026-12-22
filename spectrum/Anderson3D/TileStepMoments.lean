import Anderson3D.TileTrialSetup

/-!
# Anderson3D Ordinary Tile Step Conditional Expectations & One-Step Moment Bounds

Concrete step-level conditional expectation factorization, unread physical coordinate
invariant, exact algebraic single-slot / cascade step closures, deterministic passive close-reversal
omission, and unconditional 6-channel one-step conditional moment & jump bounds for `runTilePrefix`.

-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 1: Unread Physical Coordinates, Stopped Increments & Step `condExp`
================================================================================
-/

section StoppedPrestateAndCondExp

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)

/-- Once `st.stopped = true`, `stepTileExec` preserves `stopped = true` and leaves EVERY record
unchanged (`0` increment across all 10 record channels!). -/
theorem stepTileExec_stopped_increments_zero (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (hstop : st.stopped = true) :
    let st' := stepTileExec T A_pass ω st
    st'.stopped = true ∧
    st'.recW = st.recW ∧ st'.recU = st.recU ∧ st'.recH = st.recH ∧ st'.recS = st.recS ∧
    st'.recJ = st.recJ ∧ st'.recL = st.recL ∧
    st'.recPassUnw = st.recPassUnw ∧ st'.recPassWtd = st.recPassWtd ∧
    st'.recPassUnwFar = st.recPassUnwFar ∧ st'.recPassWtdFar = st.recPassWtdFar := by
  intro st'
  have heq : st' = { st with stepIdx := st.stepIdx + 1 } := stepTileExec_stopped_true T A_pass ω st hstop
  simp [heq, hstop]

lemma stepTileExec_stopped_false_of_succ (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (h : (stepTileExec T A_pass ω st).stopped = false) :
    st.stopped = false := by
  cases hs : st.stopped
  · rfl
  · have := (stepTileExec_stopped_increments_zero T A_pass ω st hs).1
    rw [h] at this; exact Bool.noConfusion this

/-- Exact unread-physical-coordinate invariant along `runTilePrefix` whenever `st.stopped = false`:
1. Every remaining non-terminal slot `x ∈ st.remSlots` has ALL physical flip coordinates `(x, r)` unread.
2. Every active site `z ∈ st.curSt.activeSet` has ALL future flip coordinates `(z, r)` with `r ≥ 1`
   unread, and if `(z, 0)` was read in the late regime (`T.isLate ∧ 1 ≤ s`), its value was `false`. -/
theorem tile_readCoords_phys_invariant
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) (hk_le : k ≤ T.numSlots)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    (∀ x ∈ st.remSlots, (st.curSt.site x).kind ≠ .terminal →
      ∀ (hx : x ∈ T.U_phys) (r : Fin (H.m - s)), TileCoord.phys ⟨x, hx⟩ r ∉ st.readCoords) ∧
    (∀ z ∈ st.curSt.activeSet, ∀ (hz : z ∈ T.U_phys),
      (∀ r : Fin (H.m - s), 0 < r.val → TileCoord.phys ⟨z, hz⟩ r ∉ st.readCoords) ∧
      (TileCoord.phys ⟨z, hz⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ st.readCoords →
        T.isLate = true → 1 ≤ s → ω (.phys ⟨z, hz⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) = false)) := by
  induction k with
  | zero =>
    simp [runTilePrefix, initTileExecState]
  | succ k ih =>
    have hprev_stop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false :=
      stepTileExec_stopped_false_of_succ T A_pass ω _ hnotstop
    rcases ih (Nat.le_of_succ_le hk_le) hprev_stop with ⟨hrem_unr, hact_unr⟩
    have hinv_rem := runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω
    have hidx := runTilePrefix_stepIdx T st0 initSign A_pass k ω
    have hnd : (runTilePrefix T st0 initSign A_pass k ω).remSlots.Nodup := hinv_rem.2
    have hlen : (runTilePrefix T st0 initSign A_pass k ω).remSlots.length = T.numSlots - k :=
      hinv_rem.1 hprev_stop (Nat.le_of_succ_le hk_le)
    set st := runTilePrefix T st0 initSign A_pass k ω
    have hk : st.stepIdx < T.numSlots := by omega
    have hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length := by
      have hlt := (omegaLehmer T ω ⟨st.stepIdx, hk⟩).isLt
      dsimp only at hlt; omega
    set x₀ := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
    have hmem_erase : ∀ y ∈ st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val,
        y ∈ st.remSlots ∧ y ≠ x₀ := by
      intro y hy
      refine ⟨(List.eraseIdx_sublist _ _).subset hy, fun heq => ?_⟩
      subst heq
      rcases List.getElem_of_mem hy with ⟨i, hi, hget⟩
      rw [List.getElem_eraseIdx] at hget
      by_cases hlt : i < (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val
      · simp only [dite_eq_left hlt] at hget
        have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
      · simp only [dite_eq_right hlt] at hget
        have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
    have hslot_only : ∀ (c_phys : TileCoord H.L T.numSlots T.U_phys (H.m - s)),
        (∃ u r, c_phys = TileCoord.phys u r) →
        (c_phys ∈ insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords ↔ c_phys ∈ st.readCoords) := by
      rintro c_phys ⟨u, r, rfl⟩; simp [Finset.mem_insert]
    change
      (∀ x ∈ (stepTileExec T A_pass ω st).remSlots, ((stepTileExec T A_pass ω st).curSt.site x).kind ≠ .terminal →
        ∀ (hx : x ∈ T.U_phys) (r : Fin (H.m - s)), TileCoord.phys ⟨x, hx⟩ r ∉ (stepTileExec T A_pass ω st).readCoords) ∧
      (∀ z ∈ (stepTileExec T A_pass ω st).curSt.activeSet, ∀ (hz : z ∈ T.U_phys),
        (∀ r : Fin (H.m - s), 0 < r.val → TileCoord.phys ⟨z, hz⟩ r ∉ (stepTileExec T A_pass ω st).readCoords) ∧
        (TileCoord.phys ⟨z, hz⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ (stepTileExec T A_pass ω st).readCoords →
          T.isLate = true → 1 ≤ s → ω (.phys ⟨z, hz⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) = false))
    have hnotstop' : (stepTileExec T A_pass ω st).stopped = false := hnotstop
    unfold stepTileExec at hnotstop' ⊢
    simp only [hk, ↓reduceDIte, hprev_stop, Bool.false_eq_true, ↓reduceIte, hrem] at hnotstop' ⊢
    by_cases hterm : (st.curSt.site x₀).kind = .terminal
    · simp only [x₀, hterm, ↓reduceIte]
      refine ⟨fun y hy hnt hyu r => ?_, fun z hz hzu => ?_⟩
      · rw [hslot_only _ ⟨_, _, rfl⟩]; exact hrem_unr y (hmem_erase y hy).1 hnt hyu r
      · refine ⟨fun r hr => ?_, fun hmem => ?_⟩
        · rw [hslot_only _ ⟨_, _, rfl⟩]; exact (hact_unr z hz hzu).1 r hr
        · rw [hslot_only _ ⟨_, _, rfl⟩] at hmem; exact (hact_unr z hz hzu).2 hmem
    · simp only [x₀, hterm, ↓reduceIte] at hnotstop' ⊢
      by_cases haux : (st.curSt.site x₀).kind = .auxiliary ∨ T.allAux = true
      · simp only [x₀, haux, ↓reduceIte, advanceTileRecords_readCoords, advanceTileRecords_remSlots]
        have hkind_eq : ∀ y, (if y = x₀ then (auxSlotUpdate P T.t (st.curSt.site x₀)
            (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x₀ x₀)).1 else st.curSt.site y).kind =
            (st.curSt.site y).kind := fun y => by
          by_cases hy : y = x₀
          · subst hy; simp [auxSlotUpdate]
          · simp [hy]
        have hact_eq : { st.curSt with
            site := fun i => if i = x₀ then (auxSlotUpdate P T.t (st.curSt.site x₀)
              (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x₀ x₀)).1 else st.curSt.site i }.activeSet =
            st.curSt.activeSet := by
          ext y; simp [GlobalStageState.activeSet, hkind_eq]
        refine ⟨fun y hy hnt hyu r => ?_, fun z hz hzu => ?_⟩
        · rw [hslot_only _ ⟨_, _, rfl⟩]
          simp only [advanceTileRecords] at hnt
          have hnt' : (st.curSt.site y).kind ≠ .terminal := by
            have := hkind_eq y; simp only [x₀] at this; rwa [← this]
          exact hrem_unr y (hmem_erase y hy).1 hnt' hyu r
        · have hz' : z ∈ st.curSt.activeSet := by
            simp only [advanceTileRecords] at hz; simp only [x₀] at hact_eq; rwa [← hact_eq]
          refine ⟨fun r hr => ?_, fun hmem => ?_⟩
          · rw [hslot_only _ ⟨_, _, rfl⟩]; exact (hact_unr z hz' hzu).1 r hr
          · rw [hslot_only _ ⟨_, _, rfl⟩] at hmem; exact (hact_unr z hz' hzu).2 hmem
      · simp only [x₀, haux, ↓reduceIte] at hnotstop' ⊢
        by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x₀ = true
        · simp only [x₀, hrev, and_self, ↓reduceIte] at hnotstop' ⊢
          set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
            (omegaFinalSign T st.savedSign ω) x₀
          have hx0_mem_q : x₀ ∈ cs.queried := by
            let stepW := bfsCascadeWave T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
              st.savedSign (omegaFinalSign T st.savedSign ω)
            let seq : ℕ → CascadeState H.L :=
              Nat.rec { marked := {x₀}, frontier := {x₀}, queried := {x₀}, aborted := false } (fun _ prev => stepW prev)
            have hbase : ∀ n : ℕ, x₀ ∈ (seq n).queried := fun n => by
              induction n with
              | zero => simp [seq]
              | succ n ihn =>
                change x₀ ∈ (stepW (seq n)).queried
                unfold stepW bfsCascadeWave; dsimp only; split_ifs <;> simp [ihn]
            exact hbase (T.B_cap + 1)
          cases hab : cs.aborted
          · simp only [cs, x₀, Bool.false_eq_true, ↓reduceIte, advanceTileRecords_readCoords,
              advanceTileRecords_remSlots]
            have hnot_in_q : ∀ z, z ∈ ({ st.curSt with
                site := fun i => if i ∈ cs.queried then
                  { (st.curSt.site i) with
                    kind := .terminal,
                    a := P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω i), clockIdx := H.m }
                  else st.curSt.site i }.activeSet) → z ∈ st.curSt.activeSet ∧ z ∉ cs.queried := by
              intro z hz
              simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              by_cases hzq : z ∈ cs.queried
              · simp [hzq] at hz
              · simp only [ite_eq_right hzq] at hz; exact ⟨hz, hzq⟩
            have hread_not_q : ∀ (z : Torus3D H.L) (hzu : z ∈ T.U_phys) (r : Fin (H.m - s)),
                z ∉ cs.queried →
                (TileCoord.phys ⟨z, hzu⟩ r ∈
                  ((if hx : x₀ ∈ T.U_phys then
                      insert (TileCoord.phys ⟨x₀, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
                        (insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords)
                    else insert (TileCoord.slot ⟨st.stepIdx, hk⟩) st.readCoords) ∪
                    Finset.univ.filter fun c : TileCoord H.L T.numSlots T.U_phys (H.m - s) =>
                      (match c with | .slot _ => false | .phys u _ => decide (u.1 ∈ cs.queried)) = true) ↔
                  TileCoord.phys ⟨z, hzu⟩ r ∈ st.readCoords) := by
              intro z hzu r hzq
              have hzx : z ≠ x₀ := fun h => hzq (h ▸ hx0_mem_q)
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                decide_eq_true_eq, hzq, or_false]
              split_ifs with hx
              · simp only [Finset.mem_insert, TileCoord.phys.injEq, Subtype.mk.injEq,
                  hzx, false_and, reduceCtorEq, false_or]
              · simp only [Finset.mem_insert, reduceCtorEq, false_or]
            refine ⟨fun y hy hnt hyu r => ?_, fun z hz hzu => ?_⟩
            · have hy_act : y ∈ ({ st.curSt with
                  site := fun i => if i ∈ cs.queried then
                    { (st.curSt.site i) with
                      kind := .terminal,
                      a := P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω i), clockIdx := H.m }
                    else st.curSt.site i }.activeSet) := by
                simpa [advanceTileRecords, GlobalStageState.activeSet, cs, x₀] using hnt
              obtain ⟨hys, hyq⟩ := hnot_in_q y hy_act
              have hmem_iff := hread_not_q y hyu r hyq
              simp only [cs, x₀] at hmem_iff
              exact fun hmem => hrem_unr y (hmem_erase y hy).1
                (by simpa [GlobalStageState.activeSet] using hys) hyu r (hmem_iff.mp hmem)
            · have hz_act : z ∈ ({ st.curSt with
                  site := fun i => if i ∈ cs.queried then
                    { (st.curSt.site i) with
                      kind := .terminal,
                      a := P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω i), clockIdx := H.m }
                    else st.curSt.site i }.activeSet) := by
                simpa [advanceTileRecords, cs, x₀] using hz
              obtain ⟨hzs, hzq⟩ := hnot_in_q z hz_act
              refine ⟨fun r hr => ?_, fun hmem => ?_⟩
              · have hmem_iff := hread_not_q z hzu r hzq
                simp only [cs, x₀] at hmem_iff
                exact fun hm => (hact_unr z hzs hzu).1 r hr (hmem_iff.mp hm)
              · have hmem_iff := hread_not_q z hzu ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ hzq
                simp only [cs, x₀] at hmem_iff
                exact fun _ _ => (hact_unr z hzs hzu).2 (hmem_iff.mp hmem) hrev.1 hrev.2.1
          · simp only [cs, x₀, hab, ↓reduceIte] at hnotstop'
            exact Bool.noConfusion hnotstop'
        · simp only [x₀, hrev, ↓reduceIte, advanceTileRecords_readCoords, advanceTileRecords_remSlots]
          have hkind_eq : ∀ y, (if y = x₀ then (coupledSlotUpdate P H s (st.curSt.site x₀)
              (st.savedSign x₀) (omegaNextFlip T ω x₀)).1 else st.curSt.site y).kind =
              (st.curSt.site y).kind := fun y => by
            by_cases hy : y = x₀
            · subst hy; simp [coupledSlotUpdate]
            · simp [hy]
          have hact_eq : { st.curSt with
              site := fun i => if i = x₀ then (coupledSlotUpdate P H s (st.curSt.site x₀)
                (st.savedSign x₀) (omegaNextFlip T ω x₀)).1 else st.curSt.site i }.activeSet =
              st.curSt.activeSet := by
            ext y; simp [GlobalStageState.activeSet, hkind_eq]
          refine ⟨fun y hy hnt hyu r => ?_, fun z hz hzu => ?_⟩
          · obtain ⟨hy_in, hy_ne⟩ := hmem_erase y hy
            simp only [advanceTileRecords] at hnt
            have hnt' : (st.curSt.site y).kind ≠ .terminal := by
              have := hkind_eq y; simp only [x₀] at this; rwa [← this]
            have hyn : y ≠ st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem := hy_ne
            split_ifs with hx
            · simp only [Finset.mem_insert, TileCoord.phys.injEq, Subtype.mk.injEq,
                hyn, false_and, reduceCtorEq, false_or]
              exact hrem_unr y hy_in hnt' hyu r
            · simp only [Finset.mem_insert, reduceCtorEq, false_or]
              exact hrem_unr y hy_in hnt' hyu r
          · have hz' : z ∈ st.curSt.activeSet := by
              simp only [advanceTileRecords] at hz; simp only [x₀] at hact_eq; rwa [← hact_eq]
            refine ⟨fun r hr => ?_, fun hmem hlate hs1 => ?_⟩
            · have hr0 : r ≠ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ := fun h => by
                have hv := congrArg Fin.val h; dsimp only at hv; omega
              split_ifs with hx
              · simp only [Finset.mem_insert, TileCoord.phys.injEq, hr0, and_false, reduceCtorEq, false_or]
                exact (hact_unr z hz' hzu).1 r hr
              · simp only [Finset.mem_insert, reduceCtorEq, false_or]
                exact (hact_unr z hz' hzu).1 r hr
            · by_cases hzx : z = x₀
              · subst hzx
                have hnf : omegaNextFlip T ω x₀ ≠ true := fun ht => hrev ⟨hlate, hs1, ht⟩
                have hnf_eq : omegaNextFlip T ω x₀ = ω (.phys ⟨x₀, hzu⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) := by
                  simp only [omegaNextFlip, hzu, ↓reduceDIte]; rfl
                rw [← hnf_eq]; exact Bool.eq_false_iff.mpr hnf
              · have hzn : z ≠ st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem := hzx
                split_ifs at hmem with hx
                · simp only [Finset.mem_insert, TileCoord.phys.injEq, Subtype.mk.injEq,
                    hzn, false_and, reduceCtorEq, false_or] at hmem
                  exact (hact_unr z hz' hzu).2 hmem hlate hs1
                · simp only [Finset.mem_insert, reduceCtorEq, false_or] at hmem
                  exact (hact_unr z hz' hzu).2 hmem hlate hs1

/-- Convenience abbreviation for the full single-tile finite product probability space. -/
abbrev tileP (T : TileConfig P H s l) :=
  tileProbSpace H.L T.numSlots T.U_phys P.q P.hq0 P.hq_lt1 s H.m

/-- Step-`k` unread coordinate set complementing `(runTilePrefix k ω).readCoords` after peeling
out the step-`k` Lehmer+aux coordinate `TileCoord.slot ⟨k, hk⟩`. -/
def stepRestCoords (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T) :
    Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) :=
  (Finset.univ \ (runTilePrefix T st0 initSign A_pass k ω).readCoords).erase (TileCoord.slot ⟨k, hk⟩)

/-- Override `ω` on `slot ⟨k, hk⟩` with `(idx, ξ)` and on `stepRestCoords` with `u`. -/
def stepOverride (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
      TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) : TileOmega P H T :=
  fun c =>
    if hc : c = TileCoord.slot ⟨k, hk⟩ then
      hc ▸ (lehmerDecodeEquiv ⟨k, hk⟩).symm (idx, ξ)
    else if hru : c ∈ stepRestCoords T st0 initSign A_pass k hk ω then
      u ⟨c, hru⟩
    else ω c

/-- **Exact Step-`k` Conditional Expectation Decomposition on `tileProbSpace`**:
For any `k < T.numSlots` and any `Δ : TileOmega P H T → E` vanishing when `(runTilePrefix k ω).stopped = true`:
1. If `(runTilePrefix k ω).stopped = true` or the prefix cylinder has zero probability,
   `finCondExp (tileP T) (prefixTranscript ... k) Δ ω = 0`.
2. Otherwise (`stopped = false` and positive cylinder weight), `finCondExp` equals the EXACT
   average over the `T.numSlots - k` remaining Lehmer indices `idx`, fair auxiliary bit `ξ`,
   and independent unread physical coordinates `u`! -/
theorem step_condExp_avg_over_rem
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (Δ : TileOmega P H T → E)
    (hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0)
    (ω : TileOmega P H T) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let R := st.readCoords
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    (st.stopped = true →
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω = 0) ∧
    (st.stopped = false → 0 < (tileP T).eventProb (Replay.FiniteProductSpace.cylinder R ω) →
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω =
        (((T.numSlots - k : ℕ) : ℝ)⁻¹) •
          ∑ idx : Fin (T.numSlots - k),
            ((2 : ℝ)⁻¹) • ∑ ξ : Bool,
              ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
                (∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)) •
                  Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) := by
  intro st R Srest
  have hfib := prefixTranscript_fiber_eq_cylinder T st0 initSign A_pass k ω
  constructor
  · intro hstop
    unfold finCondExp; dsimp only; rw [hfib]
    split_ifs with hZ
    · rfl
    · have hsum0 : ∑ ω' ∈ Replay.FiniteProductSpace.cylinder R ω, (tileP T).prob ω' • Δ ω' = 0 := by
        refine Finset.sum_eq_zero fun ω' hω' => ?_
        have heq := (runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω ω'
          (fun c hc => ((Finset.mem_filter.mp hω').2 c hc).symm)).1
        rw [hzero_stop ω' (heq ▸ hstop), smul_zero]
      rw [hsum0, smul_zero]
  · intro _ hpos
    set Sunr := Finset.univ \ R
    have hdisj : Disjoint R Sunr := disjoint_sdiff_self_right
    have hdep : ∀ ω₁ ω₂, (∀ c ∈ R ∪ Sunr, ω₁ c = ω₂ c) → Δ ω₁ = Δ ω₂ := fun ω₁ ω₂ h => by
      have heq : ω₁ = ω₂ := funext fun c => h c (by
        by_cases hc : c ∈ R
        · exact Finset.mem_union_left _ hc
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩))
      rw [heq]
    have hfac := finCondExp_cylinder_unread_eq (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω R Sunr
      hdisj hfib hpos hdep
    rw [hfac]
    have hslot_mem : TileCoord.slot ⟨k, hk⟩ ∈ Sunr :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, slot_not_mem_readCoords_before T st0 initSign A_pass k ω ⟨k, hk⟩ le_rfl⟩
    let c0 : {c // c ∈ Sunr} := ⟨TileCoord.slot ⟨k, hk⟩, hslot_mem⟩
    let e_split : (Fin (2 * (T.numSlots - k)) ×
        ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1)) ≃
        ((c : {c // c ∈ Sunr}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :=
      { toFun := fun p c =>
          if hc : c.1 = TileCoord.slot ⟨k, hk⟩ then hc ▸ p.1
          else p.2 ⟨c.1, Finset.mem_erase.mpr ⟨hc, c.2⟩⟩
        invFun := fun u => (u c0, fun c => u ⟨c.1, Finset.mem_of_mem_erase c.2⟩)
        left_inv := fun ⟨v, u⟩ => by
          apply Prod.ext
          · simp [c0]
          · funext ⟨c, hc⟩
            have hne : c ≠ TileCoord.slot ⟨k, hk⟩ := (Finset.mem_erase.mp hc).1
            simp [hne]
        right_inv := fun u => by
          funext ⟨c, hc⟩
          by_cases hce : c = TileCoord.slot ⟨k, hk⟩
          · subst hce; simp [c0]
          · simp [hce] }
    rw [← Fintype.sum_equiv e_split _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hprod_split : ∀ (v : Fin (2 * (T.numSlots - k)))
        (u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1),
        ∏ c : {c // c ∈ Sunr}, (tileP T).margin c.1 (e_split (v, u) c) =
          (((2 * (T.numSlots - k) : ℕ) : ℝ)⁻¹) *
            ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) := fun v u => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
      have hm0 : (tileP T).margin c0.1 (e_split (v, u) c0) = (((2 * (T.numSlots - k) : ℕ) : ℝ)⁻¹) := rfl
      rw [hm0]; congr 1
      let e_idx : {c // c ∈ Srest} ≃ {c : {c // c ∈ Sunr} // c ∈ Finset.univ.erase c0} :=
        { toFun := fun c => ⟨⟨c.1, Finset.mem_of_mem_erase c.2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp c.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
          invFun := fun c => ⟨c.1.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp c.2).1 (Subtype.ext h), c.1.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.prod_coe_sort (Finset.univ.erase c0)]
      exact (Fintype.prod_equiv e_idx _ _ fun c => by
        have hne : c.1 ≠ TileCoord.slot ⟨k, hk⟩ := (Finset.mem_erase.mp c.2).1
        show (tileP T).margin c.1 (u c) = (tileP T).margin c.1 (if hc : c.1 = TileCoord.slot ⟨k, hk⟩ then hc ▸ v else u ⟨c.1, _⟩)
        rw [dite_eq_right hne]).symm
    have hover : ∀ (v : Fin (2 * (T.numSlots - k)))
        (u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1),
        coordOverride ω Sunr (e_split (v, u)) =
          stepOverride T st0 initSign A_pass k hk ω (lehmerPermIdx ⟨k, hk⟩ v) (lehmerAuxBit ⟨k, hk⟩ v) u := fun v u => by
      funext c
      unfold coordOverride stepOverride
      by_cases hce : c = TileCoord.slot ⟨k, hk⟩
      · subst hce
        simp only [dite_eq_left hslot_mem, ↓reduceDIte]
        have he0 : e_split (v, u) ⟨TileCoord.slot ⟨k, hk⟩, hslot_mem⟩ = v := by
          simp [e_split]; rfl
        rw [he0]
        exact ((lehmerDecodeEquiv ⟨k, hk⟩).symm_apply_apply v).symm
      · simp only [dite_eq_right hce]
        by_cases hcs : c ∈ Sunr
        · have hcr : c ∈ Srest := Finset.mem_erase.mpr ⟨hce, hcs⟩
          rw [dite_eq_left hcs, dite_eq_left hcr]
          change (if hc : c = TileCoord.slot ⟨k, hk⟩ then _ else u ⟨c, hcr⟩) = u ⟨c, hcr⟩
          rw [dite_eq_right hce]
        · have hcr : c ∉ Srest := fun h => hcs (Finset.mem_of_mem_erase h)
          rw [dite_eq_right hcs, dite_eq_right hcr]
    have hrewrite :
        ∑ v : Fin (2 * (T.numSlots - k)),
          ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            (∏ c : {c // c ∈ Sunr}, (tileP T).margin c.1 (e_split (v, u) c)) •
              Δ (coordOverride ω Sunr (e_split (v, u))) =
        ∑ v : Fin (2 * (T.numSlots - k)),
          (((2 * (T.numSlots - k) : ℕ) : ℝ)⁻¹) •
            ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
              (∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)) •
                Δ (stepOverride T st0 initSign A_pass k hk ω (lehmerPermIdx ⟨k, hk⟩ v) (lehmerAuxBit ⟨k, hk⟩ v) u) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hprod_split v u, hover v u, mul_smul]
    rw [hrewrite, sum_lehmer_decode ⟨k, hk⟩ (fun idx ξ =>
      ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)) •
          Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u))]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Fintype.sum_bool, smul_add, one_div, add_comm]
    simp only [Finset.smul_sum]

/-- Harmonic-sum bound for the tile slot divisors:
for `T.t ≤ 1/2` and `1 ≤ T.numSlots`, `∑_{k < N} 1 / (N - k) ≤ (22 + Real.log T.C_tile) * Real.log (2 / T.t)`. -/
theorem harmonic_sum_tile_le_log (hN : 1 ≤ T.numSlots) (ht_half : T.t ≤ 1 / 2) :
    ∑ k ∈ Finset.range T.numSlots, (1 : ℝ) / ((T.numSlots - k : ℕ) : ℝ) ≤
      (22 + Real.log T.C_tile) * Real.log (2 / T.t) := by
  have h1 := TrialConc.harmonic_sum_le_one_add_log hN le_rfl
  have ht_pos : 0 < T.t := T.t_pos
  have hN_pos : (0 : ℝ) < (T.numSlots : ℝ) := by exact_mod_cast hN
  have hlog2 : (1 : ℝ) ≤ Real.log (2 / T.t) := by
    have h4 : Real.exp 1 ≤ 2 / T.t := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
      have hexp_half : Real.exp (1 / 2) ≤ 2 := by
        have hmul : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have he : Real.exp 1 ≤ 4 := by
        have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h4le : (4 : ℝ) ≤ 2 / T.t := by rw [le_div_iff₀ ht_pos]; linarith
      exact le_trans he h4le
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hC_pos : 0 < T.C_tile := lt_of_lt_of_le zero_lt_one T.hC_tile_ge1
  have hC_log_nn : 0 ≤ Real.log T.C_tile := Real.log_nonneg T.hC_tile_ge1
  have hlog_N : Real.log (T.numSlots : ℝ) ≤ Real.log T.C_tile + 20 * Real.log (2 / T.t) := by
    have hcard : (T.numSlots : ℝ) ≤ T.C_tile * T.t ^ (-20 : ℝ) := T.hslots_card
    have hle := Real.log_le_log hN_pos hcard
    rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos ht_pos _).ne', Real.log_rpow ht_pos] at hle
    have hlog_inv : -Real.log T.t ≤ Real.log (2 / T.t) := by
      rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) ht_pos.ne']
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    linarith
  calc ∑ k ∈ Finset.range T.numSlots, (1 : ℝ) / ((T.numSlots - k : ℕ) : ℝ)
      ≤ 1 + Real.log (T.numSlots : ℝ) := h1
    _ ≤ 1 + (Real.log T.C_tile + 20 * Real.log (2 / T.t)) := by linarith
    _ ≤ (22 + Real.log T.C_tile) * Real.log (2 / T.t) := by nlinarith

/-- Norm bound corollary of `step_condExp_avg_over_rem`: if for every unstopped state `st`,
the sum of per-slot conditional expectations over `idx : Fin (T.numSlots - k)` has norm `≤ B_sum`,
then `‖finCondExp ... Δ ω‖ ≤ B_sum / (T.numSlots - k)` everywhere! -/
theorem tile_condExp_norm_le_of_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (Δ : TileOmega P H T → E) (B_sum : TileOmega P H T → ℝ)
    (hB_nn : ∀ ω, 0 ≤ B_sum ω)
    (hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0)
    (hsum_bd : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      ‖∑ idx : Fin (T.numSlots - k), ((2 : ℝ)⁻¹) • ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
          TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}, (tileP T).margin c.1 (u c)) •
            Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤ B_sum ω)
    (ω : TileOmega P H T) :
    ‖finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω‖ ≤
      if (runTilePrefix T st0 initSign A_pass k ω).stopped then 0
      else B_sum ω / ((T.numSlots - k : ℕ) : ℝ) := by
  have hdec := step_condExp_avg_over_rem T st0 initSign A_pass k hk Δ hzero_stop ω
  cases hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : 0 < (tileP T).eventProb
        (Replay.FiniteProductSpace.cylinder (runTilePrefix T st0 initSign A_pass k ω).readCoords ω)
    · rw [hdec.2 hstop hpos, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hsum_bd ω hstop) (Nat.cast_nonneg _)
    · have hZ0 : (tileP T).eventProb
          (Replay.FiniteProductSpace.cylinder (runTilePrefix T st0 initSign A_pass k ω).readCoords ω) = 0 :=
        le_antisymm (le_of_not_gt hpos)
          (Finset.sum_nonneg fun _ _ => (tileP T).prob_nonneg _)
      have hfib := prefixTranscript_fiber_eq_cylinder T st0 initSign A_pass k ω
      have hce0 : finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω = 0 := by
        unfold finCondExp; dsimp only; rw [hfib]
        change (if (tileP T).eventProb _ = 0 then 0 else _) = 0
        rw [ite_eq_left hZ0]
      rw [hce0, norm_zero]
      exact div_nonneg (hB_nn ω) (Nat.cast_nonneg _)
  · simp only [↓reduceIte, hdec.1 hstop, norm_zero, le_rfl]

end StoppedPrestateAndCondExp

/-!
================================================================================
## Section 2: Exact Single-Slot / Cascade Step Closures & Passive Close-Reversals
================================================================================
-/

section ExactStepAlgebraAndCloseReversals

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)

/-- Helper: `woodburyUpdateRes` on a singleton `{x}` with shift `δy` equals the exact
Sherman–Morrison formula `G i j - (δy / (1 + δy G x x)) * G i x * G x j`. -/
lemma woodburyUpdateRes_singleton {L : ℕ} [NeZero L]
    (G : Matrix (Torus3D L) (Torus3D L) ℂ) (x : Torus3D L) (δy : ℂ)
    (hden : 1 + δy * G x x ≠ 0) :
    woodburyUpdateRes G {x} (fun z => if z = x then δy else 0) =
      Matrix.of fun i j => G i j - (δy / (1 + δy * G x x)) * (G i x * G x j) := by
  ext i j
  unfold woodburyUpdateRes
  simp only [Matrix.of_apply]
  let x0 : {z : Torus3D L // z ∈ ({x} : Finset (Torus3D L))} := ⟨x, Finset.mem_singleton_self x⟩
  have huniv : (Finset.univ : Finset {z : Torus3D L // z ∈ ({x} : Finset (Torus3D L))}) = {x0} := by
    ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp a.2)
  let Gsub : Matrix {z : Torus3D L // z ∈ ({x} : Finset (Torus3D L))}
      {z : Torus3D L // z ∈ ({x} : Finset (Torus3D L))} ℂ := fun a b => G a.1 b.1
  let Dsub : Matrix {z : Torus3D L // z ∈ ({x} : Finset (Torus3D L))}
      {z : Torus3D L // z ∈ ({x} : Finset (Torus3D L))} ℂ :=
    Matrix.diagonal fun a => if a.1 = x then δy else 0
  have h1x : (1 + Gsub * Dsub) * (Matrix.of fun _ _ => (1 + δy * G x x)⁻¹) = 1 := by
    ext a b
    have ha : a = x0 := Subtype.ext (Finset.mem_singleton.mp a.2)
    have hb : b = x0 := Subtype.ext (Finset.mem_singleton.mp b.2)
    subst ha hb
    rw [Matrix.mul_apply, huniv, Finset.sum_singleton]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.mul_apply]
    rw [huniv, Finset.sum_singleton]
    simp only [Gsub, Dsub, Matrix.diagonal_apply, x0, ↓reduceIte]
    rw [mul_comm (G x x) δy, mul_inv_cancel₀ hden]
  have hinv : (1 + Gsub * Dsub)⁻¹ = Matrix.of fun _ _ => (1 + δy * G x x)⁻¹ :=
    Matrix.inv_eq_right_inv h1x
  change G i j - ∑ a, ∑ b, G i a.1 * (Dsub * (1 + Gsub * Dsub)⁻¹) a b * G b.1 j = _
  rw [hinv, huniv, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, Dsub]
  rw [huniv, Finset.sum_singleton]
  simp only [x0, ↓reduceIte]
  ring

/-- **Exact Coupled Single-Slot Algebraic Closure**:
On any coupled non-reversal single-slot update at `x ∈ st.remSlots ∩ st.curSt.activeSet`,
wires `TrialUpdates.coupled_slot_scalar_identities`, `coupled_single_slot_W_update`,
`single_slot_J_entry_eq`, and `single_slot_L_edge_eq` directly onto `TileExecState`! -/
theorem tile_coupled_step_exact (st : TileExecState P H T) (x : Torus3D H.L)
    (hx_rem : x ∈ st.remSlots) (hnd : st.remSlots.Nodup)
    (hx_act : x ∈ st.curSt.activeSet)
    (hx_coup : (st.curSt.site x).kind = .coupled)
    (hpm_x : st.portMass x = 1)
    (hcons : (st.curSt.site x).a ^ 2 + T.t = Replay.lambdaSq P.σ P.q H.m)
    (hHG : tilePhysOp T st * st.fullG = 1) (hGsym : st.fullGᵀ = st.fullG)
    (hsqA : ∀ i ∈ st.curSt.activeSet, st.sqrtA i * st.sqrtA i = tileSiteA T st i)
    (f_next : Bool)
    (h1_ne : 1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 : ℂ) *
      (st.curSt.site x).rExact ≠ 0)
    (hU_ne : 1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 : ℂ) *
      tileDiagU T st x ≠ 0) :
    let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next
    let sd' := upd.1; let δy := upd.2.1; let Δ := upd.2.2.1; let s' := upd.2.2.2
    let γ : ℂ := (Δ : ℂ) / (1 + (Δ : ℂ) * tileDiagU T st x)
    let c : ℂ := γ / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
    let dZ : Torus3D H.L → ℂ := fun z => if z = x then δy else 0
    let preNext : TileExecState P H T :=
      { st with
        stepIdx := st.stepIdx + 1
        remSlots := st.remSlots.erase x
        curSt := { st.curSt with site := fun i => if i = x then sd' else st.curSt.site i }
        portMass := fun i => if i = x then P.q else st.portMass i
        sqrtA := fun i => if i = x then st.sqrtA x / (1 - (Δ : ℂ) * (st.curSt.site x).rExact) else st.sqrtA i
        savedSign := fun i => if i = x then s' else st.savedSign i
        editedSet := insert x st.editedSet
        cumDiagShift := fun i => st.cumDiagShift i + dZ i
        fullG := woodburyUpdateRes st.fullG {x} dZ }
    tilePhysOp T preNext * preNext.fullG = 1 ∧
    (∀ i ∈ preNext.curSt.activeSet, preNext.sqrtA i * preNext.sqrtA i = tileSiteA T preNext i) ∧
    (∀ i j, tilePhysW T preNext i j = tilePhysW T st i j - γ * (tilePhysW T st i x * tilePhysW T st x j)) ∧
    (∀ i ∈ preNext.curSt.activeSet, tileDiagU T preNext i - tileDiagU T st i = -γ * (tilePhysW T st i x) ^ 2) ∧
    (∀ (p_bit : PortIdx T), portSite T p_bit = x → portIsBit T p_bit = true →
      ∀ u v : PortIdx T, u ≠ p_bit → v ≠ p_bit →
        tilePortT T preNext u v = tilePortT T st u v - c * tilePortT T st u p_bit * tilePortT T st p_bit v) := by
  intro upd sd' δy Δ s' γ c dZ preNext
  have ha' : ((st.curSt.site x).a + Δ) ^ 2 + P.q * T.t = Replay.lambdaSq P.σ P.q H.m := by
    have ha_eq : (st.curSt.site x).a + Δ = Anderson3D.signVal s' * Replay.reportMag P.σ P.q H.m (s + 1) := by
      dsimp only [Δ, upd, coupledSlotUpdate, s']; ring
    rw [ha_eq]
    have hclock : P.q * T.t = Replay.clockM P.σ P.q H.m (s + 1) := by
      unfold TileConfig.t HorizonConfig.clock Replay.clockM; rw [pow_succ]; ring
    rw [hclock]
    have hsv : (Anderson3D.signVal s') ^ 2 = 1 := by cases s' <;> simp [Anderson3D.signVal]
    exact Replay.reportVal_sq_add_clockM P.hq0 P.hq_lt1 H.hm_pos (s + 1) hsv
  have hwq : P.w + P.q = 1 := by unfold ScaleParams.w; ring
  have hsc := TrialUpdates.coupled_slot_scalar_identities (st.curSt.site x).a T.t P.w P.q H.lam Δ
    (st.curSt.site x).rExact (st.fullG x x) hwq (by rwa [H.lam_sq]) (by rwa [H.lam_sq]) h1_ne
  have hAx_eq : st.sqrtA x * st.sqrtA x = Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact := by
    simpa [tileSiteA, hx_coup, hpm_x] using hsqA x hx_act
  have hUx_eq : tileDiagU T st x = st.sqrtA x * st.sqrtA x * st.fullG x x - (st.curSt.site x).rExact := by
    rw [hAx_eq]; simp [tileDiagU, hx_coup, hpm_x, Replay.U_coupled]
  have hden_xi : 1 + δy * st.fullG x x ≠ 0 := by
    have h4 := hsc.2.2.2.1
    rw [hsc.2.2.1] at h4
    change 1 + (Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact * (Δ : ℂ) /
        (1 - (Δ : ℂ) * (st.curSt.site x).rExact)) * st.fullG x x ≠ 0
    rw [h4]
    exact div_ne_zero (by simpa [tileDiagU, hx_coup, hpm_x] using hU_ne) h1_ne
  have hratio : δy / (1 + δy * st.fullG x x) = (st.sqrtA x * st.sqrtA x) * γ := by
    have h5 := hsc.2.2.2.2 (by simpa [tileDiagU, hx_coup, hpm_x] using hU_ne)
    rw [hsc.2.2.1] at h5
    dsimp only [δy, upd, coupledSlotUpdate, γ, tileDiagU]
    rw [ite_eq_left hx_coup, hpm_x, one_mul, hAx_eq]
    exact h5
  have hW_thm := TrialUpdates.coupled_single_slot_W_update (tilePhysOp T st) st.fullG hHG hGsym
    st.sqrtA (fun i => (st.curSt.site i).rExact) (fun i => (st.curSt.site i).ℓ)
    (fun i => decide ((st.curSt.site i).kind = .coupled)) x (by simp [hx_coup]) (Δ : ℂ) h1_ne
    (by rwa [← hUx_eq])
  have hG'_eq : preNext.fullG = Matrix.of fun i j =>
      st.fullG i j - (st.sqrtA x * st.sqrtA x * γ) * (st.fullG i x * st.fullG x j) := by
    change woodburyUpdateRes st.fullG {x} dZ = _
    rw [woodburyUpdateRes_singleton st.fullG x δy hden_xi, hratio]
  have hop_eq : tilePhysOp T preNext =
      tilePhysOp T st + δy • Matrix.of (fun i j : Torus3D H.L => if i = x ∧ j = x then (1 : ℂ) else 0) := by
    ext i j
    simp only [tilePhysOp, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hix : i = x
      · subst hix
        simp only [and_self, ↓reduceIte, mul_one]
        have hdiag_diff : tilePhysDiag T preNext i - tilePhysDiag T st i = δy := by
          have hadd : (st.curSt.site i).a + Δ = Anderson3D.signVal s' * Replay.reportMag P.σ P.q H.m (s + 1) := by
            dsimp only [Δ, upd, coupledSlotUpdate, s']; ring
          have h3 := hsc.2.2.1
          change ((st.curSt.site i).a + Δ : ℝ) - ((P.q * T.t : ℝ) : ℂ) *
              ((st.curSt.site i).rExact / (1 - (Δ : ℂ) * (st.curSt.site i).rExact)) -
              (((st.curSt.site i).a : ℂ) - (T.t : ℂ) * (st.curSt.site i).rExact) = δy at h3
          rw [hadd] at h3
          simpa only [tilePhysDiag, preNext, ↓reduceIte, sd', upd, coupledSlotUpdate, hx_coup, hpm_x, one_mul,
            s', Δ] using h3
        linear_combination hdiag_diff
      · simp only [hix, and_self, ↓reduceIte, mul_zero, add_zero]
        have hdiag_eq : tilePhysDiag T preNext i = tilePhysDiag T st i := by
          simp [tilePhysDiag, preNext, hix]
        rw [hdiag_eq]
    · have hnot : ¬(i = x ∧ j = x) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hij, hnot]
  have hinv' : tilePhysOp T preNext * preNext.fullG = 1 := by
    rw [hop_eq, hG'_eq]
    have hxi_eq : δy = st.sqrtA x * st.sqrtA x * (Δ : ℂ) / (1 - (Δ : ℂ) * (st.curSt.site x).rExact) := by
      rw [hAx_eq]; rfl
    have hγ_eq : γ = (Δ : ℂ) / (1 + (Δ : ℂ) * (st.sqrtA x * st.sqrtA x * st.fullG x x - (st.curSt.site x).rExact)) := by
      rw [← hUx_eq]
    simpa [← hxi_eq, ← hγ_eq] using hW_thm.1
  have hact_eq : preNext.curSt.activeSet = st.curSt.activeSet := by
    ext i; simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, preNext]
    by_cases hix : i = x
    · subst hix; simp only [↓reduceIte, sd', upd, coupledSlotUpdate, hx_coup]
    · simp only [ite_eq_right hix]
  have hsqA' : ∀ i ∈ preNext.curSt.activeSet, preNext.sqrtA i * preNext.sqrtA i = tileSiteA T preNext i := by
    intro i hi
    rw [hact_eq] at hi
    by_cases hix : i = x
    · subst hix
      have hadd : (st.curSt.site i).a + Δ = Anderson3D.signVal s' * Replay.reportMag P.σ P.q H.m (s + 1) := by
        dsimp only [Δ, upd, coupledSlotUpdate, s']; ring
      have hA'_eq : tileSiteA T preNext i =
          Replay.A_coupled (st.curSt.site i).a T.t (st.curSt.site i).rExact / (1 - (Δ : ℂ) * (st.curSt.site i).rExact) ^ 2 := by
        have h1 := hsc.1
        rw [hadd] at h1
        simpa only [tileSiteA, preNext, ↓reduceIte, sd', upd, coupledSlotUpdate, hx_coup, s', Δ] using h1
      rw [hA'_eq, ← hAx_eq]; simp only [preNext, ↓reduceIte]
      rw [div_mul_div_comm, sq]
    · simp only [preNext, hix, ↓reduceIte, tileSiteA]
      exact hsqA i hi
  have hW_eq_pre : tilePhysW T preNext =
      TrialUpdates.physW
        (Matrix.of fun i j => st.fullG i j - (st.sqrtA x * st.sqrtA x * γ) * (st.fullG i x * st.fullG x j))
        (Function.update st.sqrtA x (st.sqrtA x / (1 - (Δ : ℂ) * (st.curSt.site x).rExact)))
        (Function.update (fun i => (st.curSt.site i).rExact) x
          ((st.curSt.site x).rExact / (1 - (Δ : ℂ) * (st.curSt.site x).rExact)))
        (fun i => decide ((st.curSt.site i).kind = .coupled)) := by
    unfold tilePhysW; rw [hG'_eq]
    congr 1
    · funext i; by_cases hix : i = x <;> simp [preNext, hix, Function.update]
    · funext i; by_cases hix : i = x
      · subst hix; simp only [preNext, ↓reduceIte, Function.update_self, sd', upd, coupledSlotUpdate]; rfl
      · simp [preNext, hix, Function.update]
    · funext i; by_cases hix : i = x
      · subst hix; simp only [preNext, ↓reduceIte, sd', upd, coupledSlotUpdate, hx_coup]
      · simp only [preNext, ite_eq_right hix]
  have hW_upd : ∀ i j, tilePhysW T preNext i j =
      tilePhysW T st i j - γ * (tilePhysW T st i x * tilePhysW T st x j) := by
    intro i j; rw [hW_eq_pre]
    have hγ_eq : γ = (Δ : ℂ) / (1 + (Δ : ℂ) * (st.sqrtA x * st.sqrtA x * st.fullG x x - (st.curSt.site x).rExact)) := by
      rw [← hUx_eq]
    simpa [tilePhysW, ← hγ_eq] using hW_thm.2.1 i j
  have hU_upd : ∀ i ∈ preNext.curSt.activeSet,
      tileDiagU T preNext i - tileDiagU T st i = -γ * (tilePhysW T st i x) ^ 2 := by
    intro i hi
    have hdiag_pre : tileDiagU T preNext i =
        TrialUpdates.diagDefect (tilePhysW T preNext)
          (fun j => (preNext.curSt.site j).rExact) (fun j => (preNext.curSt.site j).ℓ)
          (fun j => decide ((preNext.curSt.site j).kind = .coupled)) i := by
      have hAi := hsqA' i hi
      unfold tileDiagU TrialUpdates.diagDefect tilePhysW TrialUpdates.physW
      by_cases hic : (preNext.curSt.site i).kind = .coupled
      · simp only [tileSiteA, hic, ↓reduceIte] at hAi
        simp only [hic, ↓reduceIte, decide_true, and_self, Replay.U_coupled, ← hAi]; ring
      · simp only [tileSiteA, hic, ↓reduceIte] at hAi
        simp only [hic, ↓reduceIte, decide_false, Bool.false_eq_true, and_false, sub_zero, Replay.U_aux]
        rw [mul_right_comm, hAi]
    have hdiag_st : tileDiagU T st i =
        TrialUpdates.diagDefect (tilePhysW T st)
          (fun j => (st.curSt.site j).rExact) (fun j => (st.curSt.site j).ℓ)
          (fun j => decide ((st.curSt.site j).kind = .coupled)) i := by
      rw [hact_eq] at hi
      have hAi := hsqA i hi
      unfold tileDiagU TrialUpdates.diagDefect tilePhysW TrialUpdates.physW
      by_cases hic : (st.curSt.site i).kind = .coupled
      · simp only [tileSiteA, hic, ↓reduceIte] at hAi
        simp only [hic, ↓reduceIte, decide_true, and_self, Replay.U_coupled, ← hAi]; ring
      · simp only [tileSiteA, hic, ↓reduceIte] at hAi
        simp only [hic, ↓reduceIte, decide_false, Bool.false_eq_true, and_false, sub_zero, Replay.U_aux]
        rw [mul_right_comm, hAi]
    rw [hdiag_pre, hdiag_st, hW_eq_pre]
    have h2 := hW_thm.2.2 i
    have hγ_eq : γ = (Δ : ℂ) / (1 + (Δ : ℂ) * (st.sqrtA x * st.sqrtA x * st.fullG x x - (st.curSt.site x).rExact)) := by
      rw [← hUx_eq]
    have hr_fn : (fun j => (preNext.curSt.site j).rExact) =
        Function.update (fun j => (st.curSt.site j).rExact) x
          ((st.curSt.site x).rExact / (1 - (Δ : ℂ) * (st.curSt.site x).rExact)) := by
      funext j; by_cases hj : j = x
      · subst hj; simp only [preNext, ↓reduceIte, Function.update_self, sd', upd, coupledSlotUpdate]; rfl
      · simp [preNext, hj, Function.update]
    have hl_fn : (fun j => (preNext.curSt.site j).ℓ) = (fun j => (st.curSt.site j).ℓ) := by
      funext j; by_cases hj : j = x <;> simp [preNext, hj, sd', upd, coupledSlotUpdate]
    have hc_fn : (fun j => decide ((preNext.curSt.site j).kind = .coupled)) =
        (fun j => decide ((st.curSt.site j).kind = .coupled)) := by
      funext j; by_cases hj : j = x
      · subst hj; simp only [preNext, ↓reduceIte, sd', upd, coupledSlotUpdate, hx_coup]
      · simp only [preNext, ite_eq_right hj]
    rw [hr_fn, hl_fn, hc_fn]
    simpa [tilePhysW, ← hγ_eq] using h2
  refine ⟨hinv', hsqA', hW_upd, hU_upd, fun p_bit hp_site hp_bit u v hu hv => ?_⟩
  have hm_surv : ∀ q : PortIdx T, q ≠ p_bit → tilePortMass2 T preNext q = tilePortMass2 T st q := by
    intro q hq
    unfold tilePortMass2; rw [hact_eq]
    by_cases hqa : portSite T q ∉ st.curSt.activeSet
    · simp [hqa]
    · simp only [hqa, ↓reduceIte]
      by_cases hqx : portSite T q = x
      · have hqb : portIsBit T q = false := by
          cases hb : portIsBit T q
          · rfl
          · exfalso; apply hq
            apply (finSumFinEquiv.symm).injective
            unfold portIsBit at hb hp_bit; unfold portSite at hqx hp_site
            cases hsq : finSumFinEquiv.symm q with
            | inl iq => simp [hsq] at hb
            | inr iq =>
              cases hsp : finSumFinEquiv.symm p_bit with
              | inl ip => simp [hsp] at hp_bit
              | inr ip =>
                simp only [hsq, Sum.elim_inr] at hqx
                simp only [hsp, Sum.elim_inr] at hp_site
                have heq_sub : T.Q_0.equivFin.symm iq = T.Q_0.equivFin.symm ip := Subtype.ext (hqx.trans hp_site.symm)
                rw [T.Q_0.equivFin.symm.injective heq_sub]
        have hnot_er : x ∉ st.remSlots.erase x := hnd.not_mem_erase
        simp [hqx, hx_rem, hnot_er, hqb, preNext]
      · have hmem_er : portSite T q ∈ st.remSlots.erase x ↔ portSite T q ∈ st.remSlots :=
          List.mem_erase_of_ne hqx
        simp [preNext, hmem_er, hqx]
  have hm_bit : tilePortMass2 T st p_bit = P.w := by
    unfold tilePortMass2; simp [hp_site, hx_act, hx_rem, hp_bit]
  have hsqrt_wt : ((Real.sqrt (P.w * T.t) : ℝ) : ℂ) =
      ((TrialUpdates.qrt P.w : ℝ) : ℂ) * ((TrialUpdates.qrt P.w : ℝ) : ℂ) * (Real.sqrt T.t : ℂ) := by
    rw [← Complex.ofReal_mul, TrialUpdates.qrt_mul_self P.w, ← Complex.ofReal_mul, Real.sqrt_mul P.hw_pos.le]
  unfold tilePortT TrialUpdates.portT
  rw [hm_surv u hu, hm_surv v hv, hm_bit, hp_site]
  unfold tilePhysH
  rw [hact_eq]
  by_cases huv_a : portSite T u ∈ st.curSt.activeSet ∧ portSite T v ∈ st.curSt.activeSet
  · simp only [huv_a, hx_act, and_self, ↓reduceIte, hW_upd]
    dsimp only [c]; rw [hsqrt_wt]
    have hq_ne : ((TrialUpdates.qrt P.w : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr P.hw_pos)).ne'
    have ht_ne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr T.t_pos).ne'
    field_simp [hq_ne, ht_ne]; push_cast; ring
  · have hcases : portSite T u ∉ st.curSt.activeSet ∨ portSite T v ∉ st.curSt.activeSet := by tauto
    rcases hcases with hu_na | hv_na
    · simp [hu_na]
    · simp [hv_na]

/-- **Exact Auxiliary Single-Slot Algebraic Closure**:
Wires `TrialUpdates.aux_single_slot_W_update` directly onto the auxiliary branch of `stepTileExec`! -/
theorem tile_aux_step_exact (st : TileExecState P H T) (x : Torus3D H.L)
    (hx_rem : x ∈ st.remSlots) (hnd : st.remSlots.Nodup)
    (hx_act : x ∈ st.curSt.activeSet)
    (hx_aux : (st.curSt.site x).kind = .auxiliary)
    (hpm_x : st.portMass x = 1) (hell_pos : 0 < (st.curSt.site x).ℓ)
    (hHG : tilePhysOp T st * st.fullG = 1) (hGsym : st.fullGᵀ = st.fullG)
    (hsqA : ∀ i ∈ st.curSt.activeSet, st.sqrtA i * st.sqrtA i = tileSiteA T st i)
    (ξ : Bool)
    (hden : 1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) *
      tilePhysW T st x x ≠ 0) :
    let upd := auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)
    let sd' := upd.1; let δy := upd.2.1; let γ := upd.2.2
    let c : ℂ := γ / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
    let dZ : Torus3D H.L → ℂ := fun z => if z = x then δy else 0
    let preNext : TileExecState P H T :=
      { st with
        stepIdx := st.stepIdx + 1
        remSlots := st.remSlots.erase x
        curSt := { st.curSt with site := fun i => if i = x then sd' else st.curSt.site i }
        portMass := fun i => if i = x then P.q else st.portMass i
        editedSet := insert x st.editedSet
        cumDiagShift := fun i => st.cumDiagShift i + dZ i
        fullG := woodburyUpdateRes st.fullG {x} dZ }
    tilePhysOp T preNext * preNext.fullG = 1 ∧
    (∀ i ∈ preNext.curSt.activeSet, preNext.sqrtA i * preNext.sqrtA i = tileSiteA T preNext i) ∧
    (∀ i j, tilePhysW T preNext i j = tilePhysW T st i j - γ * (tilePhysW T st i x * tilePhysW T st x j)) ∧
    (∀ i ∈ preNext.curSt.activeSet, tileDiagU T preNext i - tileDiagU T st i = -γ * (tilePhysW T st i x) ^ 2) ∧
    (∀ (p_bit : PortIdx T), portSite T p_bit = x → portIsBit T p_bit = true →
      ∀ u v : PortIdx T, u ≠ p_bit → v ≠ p_bit →
        tilePortT T preNext u v = tilePortT T st u v - c * tilePortT T st u p_bit * tilePortT T st p_bit v) := by
  intro upd sd' δy γ c dZ preNext
  have hx_not_coup : (st.curSt.site x).kind ≠ .coupled := by rw [hx_aux]; decide
  have hAx_eq : st.sqrtA x * st.sqrtA x = ((st.curSt.site x).ℓ : ℂ) := by
    simpa [tileSiteA, hx_not_coup] using hsqA x hx_act
  have hell_ne : ((st.curSt.site x).ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hell_pos.ne'
  have hwq : P.w + P.q = 1 := by unfold ScaleParams.w; ring
  have hWxx_eq : tilePhysW T st x x = ((st.curSt.site x).ℓ : ℂ) * st.fullG x x := by
    unfold tilePhysW TrialUpdates.physW
    simp only [hx_not_coup, decide_false, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero]
    rw [mul_right_comm, hAx_eq]
  have hW_thm := TrialUpdates.aux_single_slot_W_update (tilePhysOp T st) st.fullG hHG hGsym
    st.sqrtA (fun i => (st.curSt.site i).rExact) (fun i => (st.curSt.site i).ℓ)
    (fun i => decide ((st.curSt.site i).kind = .coupled)) x (by simp [hx_not_coup]) hAx_eq hell_ne
    (st.curSt.site x).a T.t P.w P.q (Anderson3D.signVal ξ) hwq hden
  have hden_xi : 1 + δy * st.fullG x x ≠ 0 := by
    have h1 : 1 + δy * st.fullG x x = 1 +
        (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) *
          tilePhysW T st x x := by
      rw [hWxx_eq]; dsimp only [δy, upd, auxSlotUpdate]; ring
    rwa [h1]
  have hratio : δy / (1 + δy * st.fullG x x) = ((st.curSt.site x).ℓ : ℂ) * γ := by
    have h1 : 1 + δy * st.fullG x x = 1 +
        (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) *
          (((st.curSt.site x).ℓ : ℂ) * st.fullG x x) := by
      dsimp only [δy, upd, auxSlotUpdate]; ring
    rw [h1]; dsimp only [δy, γ, upd, auxSlotUpdate]; ring
  have hG'_eq : preNext.fullG = Matrix.of fun i j =>
      st.fullG i j - (((st.curSt.site x).ℓ : ℂ) * γ) * (st.fullG i x * st.fullG x j) := by
    change woodburyUpdateRes st.fullG {x} dZ = _
    rw [woodburyUpdateRes_singleton st.fullG x δy hden_xi, hratio]
  have hop_eq : tilePhysOp T preNext =
      tilePhysOp T st + δy • Matrix.of (fun i j : Torus3D H.L => if i = x ∧ j = x then (1 : ℂ) else 0) := by
    ext i j
    simp only [tilePhysOp, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hix : i = x
      · subst hix; simp only [and_self, ↓reduceIte, mul_one]
        have hdiag_diff : tilePhysDiag T preNext i - tilePhysDiag T st i = δy := by
          simp only [tilePhysDiag, preNext, ↓reduceIte, sd', upd, auxSlotUpdate, hx_aux, hpm_x, one_mul]
          exact hW_thm.1
        linear_combination hdiag_diff
      · simp only [hix, and_self, ↓reduceIte, mul_zero, add_zero]
        have hdiag_eq : tilePhysDiag T preNext i = tilePhysDiag T st i := by
          simp [tilePhysDiag, preNext, hix]
        rw [hdiag_eq]
    · have hnot : ¬(i = x ∧ j = x) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hij, hnot]
  have hγ_eq : γ = (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) /
      (1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) *
        TrialUpdates.physW st.fullG st.sqrtA (fun i => (st.curSt.site i).rExact)
          (fun i => decide ((st.curSt.site i).kind = .coupled)) x x) := by
    change γ = _ / (1 + _ * tilePhysW T st x x); rw [hWxx_eq]; rfl
  have hinv' : tilePhysOp T preNext * preNext.fullG = 1 := by
    rw [hop_eq, hG'_eq]
    have hxi_eq : ((st.curSt.site x).a + Anderson3D.signVal ξ * (st.curSt.site x).ℓ * Real.sqrt (P.w * T.t) : ℝ) -
        ((P.q * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact -
        (((st.curSt.site x).a : ℂ) - (T.t : ℂ) * (st.curSt.site x).rExact) = δy := hW_thm.1
    have h21 := hW_thm.2.1
    rw [hxi_eq, ← hγ_eq] at h21
    exact h21
  have hact_eq : preNext.curSt.activeSet = st.curSt.activeSet := by
    ext i; simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, preNext]
    by_cases hix : i = x
    · subst hix; simp [sd', upd, auxSlotUpdate, hx_aux]
    · simp [hix]
  have hsqA' : ∀ i ∈ preNext.curSt.activeSet, preNext.sqrtA i * preNext.sqrtA i = tileSiteA T preNext i := by
    intro i hi; rw [hact_eq] at hi
    by_cases hix : i = x
    · subst hix; simp [preNext, tileSiteA, sd', upd, auxSlotUpdate, hx_aux, hAx_eq]
    · simp [preNext, hix, tileSiteA, hsqA i hi]
  have hW_eq_pre : tilePhysW T preNext =
      TrialUpdates.physW
        (Matrix.of fun i j => st.fullG i j - (((st.curSt.site x).ℓ : ℂ) * γ) * (st.fullG i x * st.fullG x j))
        st.sqrtA (fun i => (st.curSt.site i).rExact)
        (fun i => decide ((st.curSt.site i).kind = .coupled)) := by
    unfold tilePhysW; rw [hG'_eq]
    congr 1
    · funext i; by_cases hix : i = x <;> simp [preNext, hix, sd', upd, auxSlotUpdate]
    · funext i; by_cases hix : i = x
      · subst hix; simp [preNext, sd', upd, auxSlotUpdate, hx_aux]
      · simp [preNext, hix]
  have hW_upd : ∀ i j, tilePhysW T preNext i j =
      tilePhysW T st i j - γ * (tilePhysW T st i x * tilePhysW T st x j) := fun i j => by
    rw [hW_eq_pre]
    have h22 := hW_thm.2.2.1 i j
    rw [← hγ_eq] at h22
    exact h22
  have hU_upd : ∀ i ∈ preNext.curSt.activeSet,
      tileDiagU T preNext i - tileDiagU T st i = -γ * (tilePhysW T st i x) ^ 2 := fun i hi => by
    have hdiag_pre : tileDiagU T preNext i =
        TrialUpdates.diagDefect (tilePhysW T preNext)
          (fun j => (preNext.curSt.site j).rExact) (fun j => (preNext.curSt.site j).ℓ)
          (fun j => decide ((preNext.curSt.site j).kind = .coupled)) i := by
      have hAi := hsqA' i hi
      unfold tileDiagU TrialUpdates.diagDefect tilePhysW TrialUpdates.physW
      by_cases hic : (preNext.curSt.site i).kind = .coupled
      · simp only [tileSiteA, hic, ↓reduceIte] at hAi
        simp only [hic, ↓reduceIte, decide_true, and_self, Replay.U_coupled, ← hAi]; ring
      · simp only [tileSiteA, hic, ↓reduceIte] at hAi
        simp only [hic, ↓reduceIte, decide_false, Bool.false_eq_true, and_false, sub_zero, Replay.U_aux]
        rw [mul_right_comm, hAi]
    have hdiag_st : tileDiagU T st i =
        TrialUpdates.diagDefect (tilePhysW T st)
          (fun j => (st.curSt.site j).rExact) (fun j => (st.curSt.site j).ℓ)
          (fun j => decide ((st.curSt.site j).kind = .coupled)) i := by
      rw [hact_eq] at hi
      have hAi := hsqA i hi
      unfold tileDiagU TrialUpdates.diagDefect tilePhysW TrialUpdates.physW
      by_cases hic : (st.curSt.site i).kind = .coupled
      · simp only [tileSiteA, hic, ↓reduceIte] at hAi
        simp only [hic, ↓reduceIte, decide_true, and_self, Replay.U_coupled, ← hAi]; ring
      · simp only [tileSiteA, hic, ↓reduceIte] at hAi
        simp only [hic, ↓reduceIte, decide_false, Bool.false_eq_true, and_false, sub_zero, Replay.U_aux]
        rw [mul_right_comm, hAi]
    rw [hdiag_pre, hdiag_st, hW_eq_pre]
    have hr_fn : (fun j => (preNext.curSt.site j).rExact) = (fun j => (st.curSt.site j).rExact) := by
      funext j; by_cases hj : j = x <;> simp [preNext, hj, sd', upd, auxSlotUpdate]
    have hl_fn : (fun j => (preNext.curSt.site j).ℓ) = (fun j => (st.curSt.site j).ℓ) := by
      funext j; by_cases hj : j = x <;> simp [preNext, hj, sd', upd, auxSlotUpdate]
    have hc_fn : (fun j => decide ((preNext.curSt.site j).kind = .coupled)) =
        (fun j => decide ((st.curSt.site j).kind = .coupled)) := by
      funext j; by_cases hj : j = x
      · subst hj; simp [preNext, sd', upd, auxSlotUpdate, hx_aux]
      · simp [preNext, hj]
    rw [hr_fn, hl_fn, hc_fn]
    have h222 := hW_thm.2.2.2 i
    rw [← hγ_eq] at h222
    exact h222
  refine ⟨hinv', hsqA', hW_upd, hU_upd, fun p_bit hp_site hp_bit u v hu hv => ?_⟩
  have hm_surv : ∀ q : PortIdx T, q ≠ p_bit → tilePortMass2 T preNext q = tilePortMass2 T st q := by
    intro q hq
    unfold tilePortMass2; rw [hact_eq]
    by_cases hqa : portSite T q ∉ st.curSt.activeSet
    · simp [hqa]
    · simp only [hqa, ↓reduceIte]
      by_cases hqx : portSite T q = x
      · have hqb : portIsBit T q = false := by
          cases hb : portIsBit T q
          · rfl
          · exfalso; apply hq; apply (finSumFinEquiv.symm).injective
            unfold portIsBit at hb hp_bit; unfold portSite at hqx hp_site
            cases hsq : finSumFinEquiv.symm q with
            | inl iq => simp [hsq] at hb
            | inr iq =>
              cases hsp : finSumFinEquiv.symm p_bit with
              | inl ip => simp [hsp] at hp_bit
              | inr ip =>
                simp only [hsq, Sum.elim_inr] at hqx
                simp only [hsp, Sum.elim_inr] at hp_site
                have heq_sub : T.Q_0.equivFin.symm iq = T.Q_0.equivFin.symm ip := Subtype.ext (hqx.trans hp_site.symm)
                rw [T.Q_0.equivFin.symm.injective heq_sub]
        have hnot_er : x ∉ st.remSlots.erase x := hnd.not_mem_erase
        simp [hqx, hx_rem, hnot_er, hqb, preNext]
      · have hmem_er : portSite T q ∈ st.remSlots.erase x ↔ portSite T q ∈ st.remSlots :=
          List.mem_erase_of_ne hqx
        simp [preNext, hmem_er, hqx]
  have hm_bit : tilePortMass2 T st p_bit = P.w := by
    unfold tilePortMass2; simp [hp_site, hx_act, hx_rem, hp_bit]
  have hsqrt_wt : ((Real.sqrt (P.w * T.t) : ℝ) : ℂ) =
      ((TrialUpdates.qrt P.w : ℝ) : ℂ) * ((TrialUpdates.qrt P.w : ℝ) : ℂ) * (Real.sqrt T.t : ℂ) := by
    rw [← Complex.ofReal_mul, TrialUpdates.qrt_mul_self P.w, ← Complex.ofReal_mul, Real.sqrt_mul P.hw_pos.le]
  unfold tilePortT TrialUpdates.portT
  rw [hm_surv u hu, hm_surv v hv, hm_bit, hp_site]
  unfold tilePhysH; rw [hact_eq]
  by_cases huv_a : portSite T u ∈ st.curSt.activeSet ∧ portSite T v ∈ st.curSt.activeSet
  · simp only [huv_a, hx_act, and_self, ↓reduceIte, hW_upd]
    dsimp only [c]; rw [hsqrt_wt]
    have hq_ne : ((TrialUpdates.qrt P.w : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr P.hw_pos)).ne'
    have ht_ne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr T.t_pos).ne'
    field_simp [hq_ne, ht_ne]; push_cast; ring
  · have hcases : portSite T u ∉ st.curSt.activeSet ∨ portSite T v ∉ st.curSt.activeSet := by tauto
    rcases hcases with hu_na | hv_na
    · simp [hu_na]
    · simp [hv_na]

/-- **Deterministic Passive Close-Reversal Omission Bound**:
For any finite sequence of `K_close` late-reversal cascade updates (with `K_close ≤ 2 * (T.B_cap + 1)`)
where each cascade `Z` has weighted passive entry bound `w_{ab} ‖G a b‖ ≤ 2 A_pass` and
`2 * A_pass * ∑_{z ∈ Z} ‖dZ z‖ ≤ θ < 1`, EVERY omitted close-reversal jump in unweighted OR weighted
passive `G i j` is bounded by `3^β * (2 A_pass)^2 * (∑_{z ∈ Z} ‖dZ z‖) / (1 - θ)`,
so the total sum of all omitted close-reversal jumps stays `< A_pass / 8` whenever
`K_close * 3^β * 4 * A_pass * (D_max / (1 - θ)) < 1 / 8`! -/
theorem passive_close_reversal_jump_le
    (G : Matrix (Torus3D H.L) (Torus3D H.L) ℂ) (Z : Finset (Torus3D H.L)) (dZ : Torus3D H.L → ℂ)
    {A_pass θ D_sum : ℝ} (hA : 0 < A_pass) (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hG_wtd : ∀ a b, torusSpatialWeight H.L a b * ‖G a b‖ ≤ 2 * A_pass)
    (hd_sum : ∑ z : {z // z ∈ Z}, ‖dZ z.1‖ ≤ D_sum)
    (hsmall : 2 * A_pass * ∑ z : {z // z ∈ Z}, ‖dZ z.1‖ ≤ θ)
    (i j : Torus3D H.L) :
    let G' := woodburyUpdateRes G Z dZ
    ‖G' i j - G i j‖ ≤ (2 * A_pass) ^ 2 * (D_sum / (1 - θ)) ∧
    torusSpatialWeight H.L i j * ‖G' i j - G i j‖ ≤
      3 ^ Freedman.betaPar * (2 * A_pass) ^ 2 * (D_sum / (1 - θ)) := by
  intro G'
  have hβ_nn : (0 : ℝ) ≤ Freedman.betaPar := by unfold Freedman.betaPar; norm_num
  have hd_nn : ∀ a b : Torus3D H.L, (0 : ℝ) ≤ (ResetGeom.torusLinfDist H.L a b : ℝ) :=
    fun _ _ => Nat.cast_nonneg _
  have hd_eq : ∀ a b : Torus3D H.L, ResetGeom.torusLinfDist H.L a b = SweepCommit.torusLinfDist H.L a b :=
    fun _ _ => rfl
  have hd_self : ∀ a : Torus3D H.L, (ResetGeom.torusLinfDist H.L a a : ℝ) = 0 := fun a => by
    rw [hd_eq]; simp [SweepCommit.torusLinfDist_self]
  have hd_tri : ∀ a b c : Torus3D H.L,
      (ResetGeom.torusLinfDist H.L a c : ℝ) ≤
        (ResetGeom.torusLinfDist H.L a b : ℝ) + (ResetGeom.torusLinfDist H.L b c : ℝ) := fun a b c => by
    simp_rw [hd_eq]; exact_mod_cast SweepCommit.torusLinfDist_triangle (L := H.L) a b c
  have hw_ge1 : ∀ a b : Torus3D H.L, 1 ≤ torusSpatialWeight H.L a b := fun a b =>
    Real.one_le_rpow (by linarith [hd_nn a b]) hβ_nn
  have hw_self : ∀ a : Torus3D H.L, torusSpatialWeight H.L a a = 1 := fun a =>
    TrialConc.spatialWeight_self hd_self a
  have hw_sub : ∀ a b c : Torus3D H.L,
      torusSpatialWeight H.L a c ≤ torusSpatialWeight H.L a b * torusSpatialWeight H.L b c := fun a b c =>
    TrialConc.spatialWeight_submul hβ_nn hd_nn hd_tri a b c
  let G_ZZ : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := fun a b => G a.1 b.1
  let d_sub : {z // z ∈ Z} → ℂ := fun a => dZ a.1
  let w_sub : {z // z ∈ Z} → {z // z ∈ Z} → ℝ := fun a b => torusSpatialWeight H.L a.1 b.1
  have hneum := TrialConc.weighted_neumann_divisor_bound G_ZZ d_sub w_sub hA.le
    (fun a b => hw_ge1 a.1 b.1) (fun a => hw_self a.1) (fun a b c => hw_sub a.1 b.1 c.1)
    (fun a b => hG_wtd a.1 b.1) (lt_of_le_of_lt hsmall hθ1)
  set B_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal d_sub * (1 + G_ZZ * Matrix.diagonal d_sub)⁻¹
  have hB_wtd : ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, w_sub z z' * ‖B_Z z z'‖ ≤ D_sum / (1 - θ) := by
    have h1 := hneum.2
    have hnum_le : ∑ z : {z // z ∈ Z}, ‖d_sub z‖ ≤ D_sum := hd_sum
    have hden_ge : 1 - θ ≤ 1 - 2 * A_pass * ∑ z : {z // z ∈ Z}, ‖d_sub z‖ := by linarith
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
    exact le_trans h1 (div_le_div₀ (le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnum_le)
      hnum_le h1θ_pos hden_ge)
  have hdiff_eq : G' i j - G i j = -(∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, G i a.1 * B_Z a b * G b.1 j) := by
    dsimp only [G', woodburyUpdateRes, B_Z, G_ZZ, d_sub]; ring
  have hG_unw : ∀ a b, ‖G a b‖ ≤ 2 * A_pass := fun a b =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right (hw_ge1 a b) (norm_nonneg (G a b))) (hG_wtd a b)
  have hB_unw : ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, ‖B_Z a b‖ ≤ D_sum / (1 - θ) :=
    le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      by simpa using mul_le_mul_of_nonneg_right (hw_ge1 a.1 b.1) (norm_nonneg (B_Z a b))) hB_wtd
  have hunw : ‖G' i j - G i j‖ ≤ (2 * A_pass) ^ 2 * (D_sum / (1 - θ)) := by
    rw [hdiff_eq, norm_neg]
    calc ‖∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, G i a.1 * B_Z a b * G b.1 j‖
        ≤ ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, ‖G i a.1 * B_Z a b * G b.1 j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, (2 * A_pass) ^ 2 * ‖B_Z a b‖ :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            rw [norm_mul, norm_mul]
            have := mul_le_mul (hG_unw i a.1) (hG_unw b.1 j) (norm_nonneg _) (by positivity)
            have := mul_le_mul_of_nonneg_right this (norm_nonneg (B_Z a b))
            linarith
      _ = (2 * A_pass) ^ 2 * ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, ‖B_Z a b‖ := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (2 * A_pass) ^ 2 * (D_sum / (1 - θ)) := mul_le_mul_of_nonneg_left hB_unw (sq_nonneg _)
  have hwtd : torusSpatialWeight H.L i j * ‖G' i j - G i j‖ ≤
      3 ^ Freedman.betaPar * (2 * A_pass) ^ 2 * (D_sum / (1 - θ)) := by
    rw [hdiff_eq, norm_neg]
    have hfar := TrialConc.passive_far_reversal_jump_le G
      (fun a b => if ha : a ∈ Z then if hb : b ∈ Z then B_Z ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0)
      Z (fun a b => (ResetGeom.torusLinfDist H.L a b : ℝ)) i j hβ_nn hA.le le_rfl
      hd_nn hd_tri hG_wtd (fun _ _ => hd_nn _ _) (fun _ _ => hd_nn _ _)
    have hsum1 : ∑ a ∈ Z, ∑ b ∈ Z, G i a *
        (if ha : a ∈ Z then if hb : b ∈ Z then B_Z ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0) * G b j =
        ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, G i a.1 * B_Z a b * G b.1 j := by
      rw [← Finset.sum_attach Z]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_attach Z]; refine Finset.sum_congr rfl fun b _ => ?_
      simp [a.2, b.2]
    have hsum2 : ∑ a ∈ Z, ∑ b ∈ Z, torusSpatialWeight H.L a b *
        ‖if ha : a ∈ Z then if hb : b ∈ Z then B_Z ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0‖ =
        ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, w_sub a b * ‖B_Z a b‖ := by
      rw [← Finset.sum_attach Z]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_attach Z]; refine Finset.sum_congr rfl fun b _ => ?_
      simp [a.2, b.2, w_sub]
    change torusSpatialWeight H.L i j * _ ≤ _
    rw [← hsum1]
    have h10 : (1 + (0 : ℝ)) ^ (-Freedman.betaPar) = 1 := by simp
    rw [h10, mul_one] at hfar
    calc torusSpatialWeight H.L i j * _
        ≤ 3 ^ Freedman.betaPar * (2 * A_pass) ^ 2 * ∑ a ∈ Z, ∑ b ∈ Z,
            torusSpatialWeight H.L a b *
              ‖if ha : a ∈ Z then if hb : b ∈ Z then B_Z ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0‖ := hfar
      _ = 3 ^ Freedman.betaPar * (2 * A_pass) ^ 2 *
            ∑ a : {z // z ∈ Z}, ∑ b : {z // z ∈ Z}, w_sub a b * ‖B_Z a b‖ := by rw [hsum2]
      _ ≤ 3 ^ Freedman.betaPar * (2 * A_pass) ^ 2 * (D_sum / (1 - θ)) :=
          mul_le_mul_of_nonneg_left hB_wtd (by positivity)
  exact ⟨hunw, hwtd⟩

end ExactStepAlgebraAndCloseReversals

/-!
================================================================================
## Section 3: Shared Prestate Invariants, PSD Matrix CondExp, Exact Cascade
## Algebra, Single-Slot Moments & 6-Channel Step Contract
================================================================================
-/

section SharedPrestateAndChannelContract

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Nonnegative real scaling preserves `Matrix.PosSemidef` on `Matrix (Fin D) (Fin D) ℂ`. -/
lemma posSemidef_real_smul {D : ℕ} {M : Matrix (Fin D) (Fin D) ℂ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · change ((c : ℂ) • M)ᴴ = (c : ℂ) • M
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hx := hM.2 x
    rw [Complex.le_def] at hx ⊢
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx ⊢
    exact ⟨mul_nonneg hc hx.1, by rw [← hx.2]; ring⟩

/-- Nonnegative real scalar times identity is `PosSemidef` on `Matrix (Fin D) (Fin D) ℂ`. -/
lemma posSemidef_real_smul_one {D : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosSemidef :=
  posSemidef_real_smul Matrix.PosSemidef.one hc

/-- **Exact Step-`k` PSD Matrix Conditional Second-Moment Reduction**:
reduces `(v • 1 - 𝔼[Δ Δᴴ | ℱ_k]).PosSemidef` (and `Δᴴ Δ`) on `tileP T` directly to the sum
over remaining slots `idx : Fin (T.numSlots - k)` divided by `T.numSlots - k`. -/
theorem tile_condExp_posSemidef_le_of_sum {D : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (Δ : TileOmega P H T → Matrix (Fin D) (Fin D) ℂ)
    (hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0)
    (v_tot : TileOmega P H T → ℝ) (hv_nn : ∀ ω, 0 ≤ v_tot ω)
    (hsumL : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      (((v_tot ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
        ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
          ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
              TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            (∏ c, (tileP T).margin c.1 (u c)) •
              (Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *
                (Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u))ᴴ)).PosSemidef)
    (hsumR : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      (((v_tot ω : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
        ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
          ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
              TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            (∏ c, (tileP T).margin c.1 (u c)) •
              ((Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u))ᴴ *
                Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u))).PosSemidef)
    (ω : TileOmega P H T) :
    ((((v_tot ω / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef ∧
    ((((v_tot ω / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef := by
  have hden_pos : (0 : ℝ) < ((T.numSlots - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hinv_nn : 0 ≤ (((T.numSlots - k : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hden_pos.le
  have hzeroL : ∀ ω', (runTilePrefix T st0 initSign A_pass k ω').stopped = true → Δ ω' * (Δ ω')ᴴ = 0 :=
    fun ω' h => by rw [hzero_stop ω' h, Matrix.zero_mul]
  have hzeroR : ∀ ω', (runTilePrefix T st0 initSign A_pass k ω').stopped = true → (Δ ω')ᴴ * Δ ω' = 0 :=
    fun ω' h => by rw [hzero_stop ω' h, Matrix.mul_zero]
  have hdiv_smul : ∀ (S : Matrix (Fin D) (Fin D) ℂ),
      (((v_tot ω / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
        (((T.numSlots - k : ℕ) : ℝ))⁻¹ • S =
      (((((T.numSlots - k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • (((v_tot ω : ℂ) • 1) - S) := fun S => by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.real_smul, div_eq_mul_inv]
    push_cast; ring
  have hnn : 0 ≤ v_tot ω / ((T.numSlots - k : ℕ) : ℝ) := div_nonneg (hv_nn ω) hden_pos.le
  cases hstop : (runTilePrefix T st0 initSign A_pass k ω).stopped
  · by_cases hpos : 0 < (tileP T).eventProb
        (Replay.FiniteProductSpace.cylinder (runTilePrefix T st0 initSign A_pass k ω).readCoords ω)
    · have hceL := (step_condExp_avg_over_rem T st0 initSign A_pass k hk (fun ω' => Δ ω' * (Δ ω')ᴴ) hzeroL ω).2 hstop hpos
      have hceR := (step_condExp_avg_over_rem T st0 initSign A_pass k hk (fun ω' => (Δ ω')ᴴ * Δ ω') hzeroR ω).2 hstop hpos
      rw [hceL, hceR, hdiv_smul, hdiv_smul]
      exact ⟨posSemidef_real_smul (hsumL ω hstop) hinv_nn, posSemidef_real_smul (hsumR ω hstop) hinv_nn⟩
    · have hfib := prefixTranscript_fiber_eq_cylinder T st0 initSign A_pass k ω
      have hzero_f : ∀ (g : TileOmega P H T → Matrix (Fin D) (Fin D) ℂ),
          finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) g ω = 0 := fun g => by
        unfold finCondExp; dsimp only; rw [hfib]
        have hZ0 : ∑ ω' ∈ Replay.FiniteProductSpace.cylinder
            (runTilePrefix T st0 initSign A_pass k ω).readCoords ω, (tileP T).prob ω' = 0 :=
          le_antisymm (not_lt.mp hpos) ((tileP T).eventProb_nonneg _)
        rw [ite_eq_left hZ0]
      rw [hzero_f, hzero_f, sub_zero]
      exact ⟨posSemidef_real_smul_one hnn, posSemidef_real_smul_one hnn⟩
  · have hceL := (step_condExp_avg_over_rem T st0 initSign A_pass k hk (fun ω' => Δ ω' * (Δ ω')ᴴ) hzeroL ω).1 hstop
    have hceR := (step_condExp_avg_over_rem T st0 initSign A_pass k hk (fun ω' => (Δ ω')ᴴ * Δ ω') hzeroR ω).1 hstop
    rw [hceL, hceR, sub_zero]
    exact ⟨posSemidef_real_smul_one hnn, posSemidef_real_smul_one hnn⟩

/-- **Exact Coupled Port-Weight Invariance**:
under `r' = r / (1 - Δ r)` and `A' = A / (1 - Δ r)^2` with real `Δ`, `pSite r' A' = pSite r A`! -/
theorem tile_pSite_coupled_eq (r A : ℂ) (Δ : ℝ) (h1 : 1 - (Δ : ℂ) * r ≠ 0) :
    TrialUpdates.pSite (r / (1 - (Δ : ℂ) * r)) (A / (1 - (Δ : ℂ) * r) ^ 2) =
      TrialUpdates.pSite r A := by
  unfold TrialUpdates.pSite
  set z : ℂ := 1 - (Δ : ℂ) * r
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
  have hns : (Complex.normSq z : ℂ) = z * starRingEnd ℂ z := (Complex.mul_conj z).symm
  have hdiv : r / z = (r * starRingEnd ℂ z) / (Complex.normSq z : ℂ) := by
    rw [hns]; field_simp [h1, (map_ne_zero (starRingEnd ℂ)).mpr h1]
  have him_num : (r * starRingEnd ℂ z).im = r.im := by
    have hzc : starRingEnd ℂ z = 1 - (Δ : ℂ) * starRingEnd ℂ r := by
      simp [z, map_sub, map_one, map_mul, Complex.conj_ofReal]
    rw [hzc, mul_sub, mul_one, ← mul_assoc, mul_comm r (Δ : ℂ), mul_assoc, Complex.mul_conj]
    simp [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have him : (r / z).im = r.im / ‖z‖ ^ 2 := by
    rw [hdiv, Complex.div_ofReal_im, him_num, Complex.normSq_eq_norm_sq]
  rw [him, norm_div, norm_pow, div_div_div_cancel_right₀ hz_pos.ne']

/-- **Exact Simultaneous-Deletion Cascade Algebraic Closure**:
wires `TrialUpdates.woodbury_simultaneous_deletion`, `woodbury_survivor_physH_eq`,
`woodbury_survivor_portT_eq`, and `cascade_BZ_entry_and_perturb_bounds` directly onto
the non-aborted cascade branch of `stepTileExec`! -/
theorem tile_cascade_step_exact {T : TileConfig P H s l} (st : TileExecState P H T) (Z : Finset (Torus3D H.L))
    (finSign : Torus3D H.L → Bool) {C_G θ : ℝ}
    (hCG : 0 ≤ C_G) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hHG : tilePhysOp T st * st.fullG = 1)
    (hG_Z : ∀ a ∈ Z, ∀ b ∈ Z, ‖st.fullG a b‖ ≤ C_G)
    (hsqA_ne : ∀ z ∈ Z, st.sqrtA z ≠ 0)
    (hZ_sub : Z ⊆ st.curSt.activeSet)
    (hpm_nn : ∀ i, 0 ≤ st.portMass i)
    (hd_small : C_G * ∑ z : {z // z ∈ Z},
      ‖((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤ θ) :
    let dZ : Torus3D H.L → ℂ := fun z =>
      if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
    let G_ZZ := TrialUpdates.blockSub st.fullG Z
    let D_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal fun z => dZ z.1
    let M_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := (1 + G_ZZ * D_Z)⁻¹
    let B_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := D_Z * M_Z
    let C_phys : {z // z ∈ Z} → {z // z ∈ Z} → ℂ := fun z z' =>
      B_Z z z' / ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1)
    let siteNew : Torus3D H.L → SiteData := fun i =>
      if i ∈ Z then
        { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m }
      else st.curSt.site i
    let preNext : TileExecState P H T :=
      { st with
        curSt := { st.curSt with site := siteNew }
        portMass := fun i => if i ∈ Z then 0 else st.portMass i
        editedSet := st.editedSet ∪ Z
        cumDiagShift := fun i => st.cumDiagShift i + dZ i
        fullG := woodburyUpdateRes st.fullG Z dZ }
    (1 + G_ZZ * D_Z) * M_Z = 1 ∧
    tilePhysOp T preNext * preNext.fullG = 1 ∧
    preNext.curSt.activeSet = st.curSt.activeSet \ Z ∧
    (∀ i ∈ st.curSt.activeSet \ Z, ∀ j ∈ st.curSt.activeSet \ Z,
      tilePhysH T preNext i j - tilePhysH T st i j =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_phys z z' * tilePhysH T st i z.1 * tilePhysH T st z'.1 j) ∧
    (∀ (rep : Torus3D H.L → PortIdx T),
      (∀ z ∈ Z, portSite T (rep z) = z ∧ 0 < tilePortMass2 T st (rep z)) →
      ∀ u v : PortIdx T,
        portSite T u ∈ st.curSt.activeSet \ Z → portSite T v ∈ st.curSt.activeSet \ Z →
        tilePortMass2 T preNext u = tilePortMass2 T st u →
        tilePortMass2 T preNext v = tilePortMass2 T st v →
        tilePortT T preNext u v - tilePortT T st u v =
          -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
            (C_phys z z' / ((TrialUpdates.qrt (tilePortMass2 T st (rep z.1)) *
              TrialUpdates.qrt (tilePortMass2 T st (rep z'.1)) : ℝ) : ℂ)) *
              tilePortT T st u (rep z.1) * tilePortT T st (rep z'.1) v) := by
  intro dZ G_ZZ D_Z M_Z B_Z C_phys siteNew preNext
  have hd_sub_eq : ∀ z : {z // z ∈ Z},
      dZ z.1 = ((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1 :=
    fun z => ite_eq_left z.2
  have hBZ_bds := TrialUpdates.cascade_BZ_entry_and_perturb_bounds G_ZZ (fun z => dZ z.1) (fun _ => 0)
    hCG (fun a b => hG_Z a.1 a.2 b.1 b.2) hθ0 hθ1
    (by simpa only [hd_sub_eq] using hd_small) (by simp [hθ0])
  have hMZ : (1 + G_ZZ * D_Z) * M_Z = 1 := hBZ_bds.1
  have hwood := TrialUpdates.woodbury_simultaneous_deletion (tilePhysOp T st) st.fullG hHG Z dZ M_Z hMZ
  have hop_eq : tilePhysOp T preNext = tilePhysOp T st + Matrix.diagonal (fun i => if i ∈ Z then dZ i else 0) := by
    ext i j
    simp only [tilePhysOp, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hi : i ∈ Z
      · have hd' : tilePhysDiag T preNext i = ((P.σ * Anderson3D.signVal (finSign i) : ℝ) : ℂ) := by
          simp [tilePhysDiag, preNext, siteNew, hi]
        rw [hd']; dsimp only [dZ, preNext]; simp only [ite_eq_left hi]; ring
      · have hd' : tilePhysDiag T preNext i = tilePhysDiag T st i := by
          simp [tilePhysDiag, preNext, siteNew, hi]
        rw [hd']; dsimp only [preNext]; simp only [ite_eq_right hi]; ring
    · simp [hij]
  have hG'_eq : preNext.fullG = Matrix.of fun i j =>
      st.fullG i j - ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, B_Z z z' * st.fullG i z.1 * st.fullG z'.1 j := by
    ext i j; simp only [preNext, woodburyUpdateRes, Matrix.of_apply, B_Z, D_Z, M_Z, G_ZZ, TrialUpdates.blockSub]
    congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold Traces.submat; ring
  have hinv' : tilePhysOp T preNext * preNext.fullG = 1 := by rw [hop_eq, hG'_eq]; exact hwood.2
  have hact_eq : preNext.curSt.activeSet = st.curSt.activeSet \ Z := by
    ext i; simp only [GlobalStageState.activeSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      preNext, siteNew]
    by_cases hi : i ∈ Z <;> simp [hi]
  have hH_surv : ∀ i ∈ st.curSt.activeSet \ Z, ∀ j ∈ st.curSt.activeSet \ Z,
      tilePhysH T preNext i j - tilePhysH T st i j =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_phys z z' * tilePhysH T st i z.1 * tilePhysH T st z'.1 j := by
    intro i hi j hj
    obtain ⟨hiA, hiZ⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hjA, hjZ⟩ := Finset.mem_sdiff.mp hj
    have h1 := TrialUpdates.woodbury_survivor_physH_eq st.fullG Z B_Z st.sqrtA
      (fun a => (st.curSt.site a).rExact) (fun a => decide ((st.curSt.site a).kind = .coupled))
      T.t_pos hsqA_ne hiZ hjZ
    have hpreH : tilePhysH T preNext i j =
        TrialUpdates.physH T.t (TrialUpdates.physW preNext.fullG st.sqrtA
          (fun a => (st.curSt.site a).rExact) (fun a => decide ((st.curSt.site a).kind = .coupled))) i j := by
      simp only [tilePhysH, hact_eq, hi, hj, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physH,
        TrialUpdates.physW, Matrix.smul_apply, smul_eq_mul, preNext, siteNew, hiZ]
    have hstH : tilePhysH T st i j =
        TrialUpdates.physH T.t (TrialUpdates.physW st.fullG st.sqrtA
          (fun a => (st.curSt.site a).rExact) (fun a => decide ((st.curSt.site a).kind = .coupled))) i j := by
      simp only [tilePhysH, hiA, hjA, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physH,
        Matrix.smul_apply, smul_eq_mul]
    rw [hpreH, hstH, hG'_eq, h1]
    congr 1; refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    have hzA : z.1 ∈ st.curSt.activeSet := hZ_sub z.2
    have hz'A : z'.1 ∈ st.curSt.activeSet := hZ_sub z'.2
    simp only [tilePhysH, hiA, hjA, hzA, hz'A, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physH,
      Matrix.smul_apply, smul_eq_mul]
    rfl
  refine ⟨hMZ, hinv', hact_eq, hH_surv, fun rep hrep u v hu hv hmu hmv => ?_⟩
  have h1 := hH_surv (portSite T u) hu (portSite T v) hv
  have hpm_u := tilePortMass2_nonneg T st hpm_nn u
  have hpm_v := tilePortMass2_nonneg T st hpm_nn v
  unfold tilePortT TrialUpdates.portT
  rw [hmu, hmv]
  rw [show ((TrialUpdates.qrt (tilePortMass2 T st u) * TrialUpdates.qrt (tilePortMass2 T st v) : ℝ) : ℂ) *
        tilePhysH T preNext (portSite T u) (portSite T v) -
      ((TrialUpdates.qrt (tilePortMass2 T st u) * TrialUpdates.qrt (tilePortMass2 T st v) : ℝ) : ℂ) *
        tilePhysH T st (portSite T u) (portSite T v) =
      ((TrialUpdates.qrt (tilePortMass2 T st u) * TrialUpdates.qrt (tilePortMass2 T st v) : ℝ) : ℂ) *
        (tilePhysH T preNext (portSite T u) (portSite T v) - tilePhysH T st (portSite T u) (portSite T v)) by ring]
  rw [h1, mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  have hqz : ((TrialUpdates.qrt (tilePortMass2 T st (rep z.1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hrep z.1 z.2).2)).ne'
  have hqz' : ((TrialUpdates.qrt (tilePortMass2 T st (rep z'.1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hrep z'.1 z'.2).2)).ne'
  rw [(hrep z.1 z.2).1, (hrep z'.1 z'.2).1]
  push_cast; field_simp [hqz, hqz']

/-- **Concrete Stopped-Prestate Invariant**:
exact algebraic, coordinate, scalar-cap, passive-`K_0`, active-exponential-tail, and
comparison-form `(A)` invariants holding at any unstopped prefix `st` of a tile trial. -/
structure TilePrestateCond (P : ScaleParams) (H : HorizonConfig P) {s l : ℕ}
    (T : TileConfig P H s l) (A_pass C_pre : ℝ) (st : TileExecState P H T) : Prop where
  hC_ge1 : 1 ≤ C_pre
  hA_ge1 : 1 ≤ A_pass
  hHG : tilePhysOp T st * st.fullG = 1
  hGsym : st.fullGᵀ = st.fullG
  hsqA : ∀ i ∈ st.curSt.activeSet, st.sqrtA i * st.sqrtA i = tileSiteA T st i
  hpm_rem : ∀ i ∈ st.remSlots, i ∈ st.curSt.activeSet → st.portMass i = 1
  hpm_act : ∀ i ∈ st.curSt.activeSet, P.q ≤ st.portMass i ∧ st.portMass i ≤ 1
  hpm_term : ∀ i, i ∉ st.curSt.activeSet → st.portMass i = 0
  hrem_sub_Q0 : ∀ i ∈ st.remSlots, i ∈ T.Q_0
  hallAux_kind : T.allAux = true → ∀ i ∈ st.remSlots, i ∈ st.curSt.activeSet → (st.curSt.site i).kind = .auxiliary
  hr_bounds : ∀ i ∈ st.curSt.activeSet, P.c_r ≤ (st.curSt.site i).rExact.im ∧ ‖(st.curSt.site i).rExact‖ ≤ P.C_r
  hA_bounds : ∀ i ∈ st.curSt.activeSet, P.c_A ≤ ‖tileSiteA T st i‖ ∧ ‖tileSiteA T st i‖ ≤ P.C_A
  hell_bounds : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind = .auxiliary →
    P.c_A ≤ (st.curSt.site i).ℓ ∧ (st.curSt.site i).ℓ ≤ P.C_A
  hcoup_cons : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind = .coupled →
    (st.curSt.site i).a ^ 2 + st.portMass i * T.t = Replay.lambdaSq P.σ P.q H.m ∧
    (st.curSt.site i).a = Replay.reportVal P.σ P.q H.m (st.curSt.site i).clockIdx (Anderson3D.signVal (st.savedSign i))
  hclock_rem : ∀ i ∈ st.remSlots, (st.curSt.site i).kind = .coupled → (st.curSt.site i).clockIdx = s
  hclock_act : ∀ i ∈ st.curSt.activeSet,
    (st.curSt.site i).clockIdx = s ∨ (st.curSt.site i).clockIdx = s + 1
  haux_saved : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind = .auxiliary →
    |(st.curSt.site i).a - Replay.reportVal P.σ P.q H.m (st.curSt.site i).clockIdx (Anderson3D.signVal (st.savedSign i))| ≤
      C_pre * Real.sqrt T.t
  hK0_diam : ∀ i ∈ T.K_0, ∀ j ∈ T.K_0,
    (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.C_tile * T.t ^ (-7 : ℝ)
  hactive_vol : (H.L : ℝ) ^ 3 / C_pre ≤ (st.curSt.activeSet.card : ℝ)
  hW_decay : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    torusSpatialWeight H.L i j * ‖tilePhysW T st i j‖ ≤ C_pre
  hU_cap : ∀ i ∈ st.curSt.activeSet, ‖tileDiagU T st i‖ ≤ C_pre * T.t ^ Freedman.aStarPar
  hH_cap : ∀ i ∈ st.curSt.activeSet, TrialUpdates.rowFourthSumH (tilePhysH T st) i ≤ C_pre * T.Hscale
  hS_test : ∀ i ∈ T.Q_test, i ∈ st.curSt.activeSet →
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ T.Mcap
  hS_strip : ∀ i ∈ st.curSt.activeSet, i ∉ T.Q_test →
    (∃ x ∈ T.Q_test, (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ T.t ^ (-3 : ℝ)) →
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ C_pre * T.M0
  hG_pass_unw : ∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ‖st.fullG i j‖ ≤ 2 * A_pass
  hG_pass_wtd : ∀ i ∈ T.K_0, ∀ j ∈ T.K_0, (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
    torusSpatialWeight H.L i j * ‖st.fullG i j‖ ≤ 2 * A_pass
  hG_pass_im : ∀ i ∈ T.K_0, (st.fullG i i).im ≤ 2 * A_pass
  hG_exp : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    ‖st.fullG i j‖ ≤ (C_pre / T.t) *
      Real.exp (-(T.t / C_pre) * max 0 ((ResetGeom.torusL1Dist H.L i j : ℝ) / 2 - C_pre * T.t ^ (-1.03 : ℝ)))
  hQ0_buffer : ∀ x ∈ T.Q_tile, ∀ y : Torus3D H.L, y ∉ T.Q_0 → T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L x y : ℝ)
  hBroad_local : ∀ f : PortIdx T → ℂ,
    (1 / 2 : ℝ) * ∑ u : PortIdx T, ∑ v : PortIdx T,
      tilePortP T st u * tilePortP T st v * TrialUpdates.entryF (tilePortT T st) u v * ‖f u - f v‖ ^ 2 ≤
      C_pre * (Traces.cInner f (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ f)).re
  hSharp_full :
    let Ω := {i : Torus3D H.L // i ∈ st.curSt.activeSet}
    let b2 : Ω ⊕ Ω → ℝ := fun p => match p with
      | .inl i => if i.1 ∈ st.remSlots then P.w else 0
      | .inr i => if i.1 ∈ st.remSlots then P.q else st.portMass i.1
    let p_site : Ω → ℝ := fun i => TrialUpdates.pSite (st.curSt.site i.1).rExact (tileSiteA T st i.1)
    let P2 : Ω ⊕ Ω → ℝ := fun p => Real.sqrt (b2 p) * p_site (Sum.elim id id p)
    let F2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v =>
      Real.sqrt (b2 u) * Real.sqrt (b2 v) * ‖tilePhysH T st (Sum.elim id id u).1 (Sum.elim id id v).1‖ ^ 2
    let A2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v => P2 u * F2 u v * P2 v
    ∀ z : Ω ⊕ Ω → ℂ, ∑ a : Ω ⊕ Ω, z a = 0 →
      let z_push : Torus3D H.L → ℂ := fun x =>
        if hx : x ∈ st.curSt.activeSet then z (.inl ⟨x, hx⟩) + z (.inr ⟨x, hx⟩) else 0
      ∃ X_z : ℝ,
        (∀ f : Ω ⊕ Ω → ℝ,
          2 * (∑ a : Ω ⊕ Ω, (z a).re * f a) - Replay.dirichletForm A2 f ≤ X_z) ∧
        X_z ≤ (1 + C_pre * T.t ^ Freedman.kPar) *
            (∑ a : Ω ⊕ Ω, if P2 a = 0 then 0 else (P2 a)⁻¹ ^ 2 * ‖z a‖ ^ 2) +
          C_pre * T.t * TrialUpdates.torusInvLap H.L z_push
  hmarks_alarm : st.spatialAlarm = false

/-- Exact passive Ward identity derived directly from `hHG` + `hGsym` via
`TrialUpdates.ward_complex_symm_entry_eq`. -/
theorem tilePrestate_passive_ward {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (i : Torus3D H.L) :
    ∑ x ∈ st.curSt.activeSet, (st.portMass x * T.t * (st.curSt.site x).rExact.im) * ‖st.fullG i x‖ ^ 2 ≤
      (st.fullG i i).im := by
  let H₀ : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
    -Operator.torusAdj3D H.L + Matrix.diagonal (fun x => ((st.curSt.site x).a : ℂ))
  let d : Torus3D H.L → ℂ := fun x =>
    match (st.curSt.site x).kind with
    | .terminal => 0
    | _ => ((st.portMass x * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact
  have hH₀_herm : H₀.IsHermitian := by
    have hdiag : (Matrix.diagonal (fun x : Torus3D H.L => ((st.curSt.site x).a : ℂ))).IsHermitian := by
      change (Matrix.diagonal (fun x : Torus3D H.L => ((st.curSt.site x).a : ℂ)))ᴴ = _
      ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv; simp [Complex.conj_ofReal]
      · simp [huv, Ne.symm huv]
    exact (Operator.torusAdj3D_isHermitian H.L).neg.add hdiag
  have hop : tilePhysOp T st = H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d := by
    ext u v
    simp only [tilePhysOp, H₀, d, tilePhysDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp only [ite_true]; cases (st.curSt.site u).kind <;> simp <;> ring
    · simp only [ite_eq_right huv]; ring
  have hHG' : (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) * st.fullG = 1 := by
    rw [← hop]; exact hpre.hHG
  have hinv_eq : (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d)⁻¹ = st.fullG :=
    Matrix.inv_eq_right_inv hHG'
  have hGH' : st.fullG * (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) = 1 := by
    rw [← hinv_eq]
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hHG')
  have hw := (TrialUpdates.ward_complex_symm_entry_eq hH₀_herm st.curSt.E hpre.hGsym hHG' hGH' i i).1
  have hrew : (st.fullG i i).im = ∑ x : Torus3D H.L, (d x).im * ‖st.fullG i x‖ ^ 2 := by
    have h1 := congrArg Complex.re hw
    have hmul_im : ∀ x : Torus3D H.L, ((d x).im : ℂ) * star (st.fullG i x) * st.fullG i x =
        (((d x).im * ‖st.fullG i x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
    have hrhs : (∑ x : Torus3D H.L, ((d x).im : ℂ) * star (st.fullG i x) * st.fullG i x).re =
        ∑ x : Torus3D H.L, (d x).im * ‖st.fullG i x‖ ^ 2 := by
      simp_rw [hmul_im, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [Complex.ofReal_re, hrhs] at h1
    exact h1
  rw [hrew]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := st.curSt.activeSet) fun x => ?_)
  · refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
    have hnot : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx).2
    have hdim : (d x).im = st.portMass x * T.t * (st.curSt.site x).rExact.im := by
      dsimp only [d]; cases hk : (st.curSt.site x).kind with
      | terminal => exact absurd hk hnot
      | coupled => simp
      | auxiliary => simp
    rw [hdim]
  · refine mul_nonneg ?_ (sq_nonneg _)
    dsimp only [d]; cases hk : (st.curSt.site x).kind with
    | terminal => simp
    | coupled =>
      have hx : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hk]⟩
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act x hx).1) T.t_pos.le)
        (le_trans P.hcr_pos.le (hpre.hr_bounds x hx).1)
    | auxiliary =>
      have hx : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hk]⟩
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act x hx).1) T.t_pos.le)
        (le_trans P.hcr_pos.le (hpre.hr_bounds x hx).1)

/-- Running maximum of `recS` across `T.Q_test` enlarged by `C_S0 * T.M0` for the discrete
Gronwall envelope. -/
noncomputable def runningMaxS (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass C_S0 : ℝ) (k : ℕ) (ω : TileOmega P H T) : ℝ :=
  C_S0 * T.M0 +
    if hne : T.Q_test.Nonempty then
      T.Q_test.sup' hne fun i => max 0 ((runTilePrefix T st0 initSign A_pass k ω).recS i)
    else 0

lemma runningMaxS_ge_base (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (A_pass C_S0 : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    C_S0 * T.M0 ≤ runningMaxS T st0 initSign A_pass C_S0 k ω := by
  unfold runningMaxS
  split_ifs with hne
  · rcases hne with ⟨i, hi⟩
    have h0 : (0 : ℝ) ≤ T.Q_test.sup' ⟨i, hi⟩ fun j =>
        max 0 ((runTilePrefix T st0 initSign A_pass k ω).recS j) :=
      le_trans (le_max_left _ _) (Finset.le_sup' (fun j =>
        max 0 ((runTilePrefix T st0 initSign A_pass k ω).recS j)) hi)
    linarith
  · linarith

lemma recS_le_runningMaxS (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    {A_pass C_S0 : ℝ} (hC0 : 0 ≤ C_S0) (k : ℕ) (ω : TileOmega P H T)
    {i : Torus3D H.L} (hi : i ∈ T.Q_test) :
    (runTilePrefix T st0 initSign A_pass k ω).recS i ≤
      runningMaxS T st0 initSign A_pass C_S0 k ω := by
  unfold runningMaxS
  have hne : T.Q_test.Nonempty := ⟨i, hi⟩
  rw [dite_eq_left hne]
  have h1 : (runTilePrefix T st0 initSign A_pass k ω).recS i ≤
      T.Q_test.sup' hne fun j => max 0 ((runTilePrefix T st0 initSign A_pass k ω).recS j) :=
    le_trans (le_max_right _ _) (Finset.le_sup' (fun j =>
      max 0 ((runTilePrefix T st0 initSign A_pass k ω).recS j)) hi)
  have hM0 : 0 ≤ C_S0 * T.M0 := mul_nonneg hC0 (Real.rpow_nonneg T.t_pos.le _)
  linarith

/-- **Concrete 6-Channel One-Step Conditional Moment & Jump Contract**:
the exact per-step drift, conditional variance (scalar & PSD matrix), centered jump, and
deterministic close-reversal passive omission bounds for `runTilePrefix T st0 initSign A_pass`.
`TileScalarMoments` proves the 4 scalar/passive channels (`W/U`, `H`, `S`, `Passive`) and
`TileMatrixMoments` proves the 2 local matrix channels (`J`, `L`), both directly from
`TilePrestateCond`! -/
structure TileChannelStepBounds (P : ScaleParams) (H : HorizonConfig P) {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) where
  -- Channel constants (all positive; `C_wS` uniform in small `P.w`)
  C_mW : ℝ
  C_vW : ℝ
  C_bW : ℝ
  C_mU : ℝ
  C_vU : ℝ
  C_bU : ℝ
  C_mH : ℝ
  C_vH : ℝ
  C_bH : ℝ
  C_S0 : ℝ
  C_wS : ℝ
  C_errS : ℝ
  C_vS : ℝ
  C_bS : ℝ
  C_mP : ℝ
  C_vP : ℝ
  C_bP : ℝ
  C_mJ : ℝ
  C_vJ : ℝ
  C_bJ : ℝ
  C_mL : ℝ
  C_vL : ℝ
  C_bL : ℝ
  hPos : 0 < C_mW ∧ 0 < C_vW ∧ 0 < C_bW ∧
    0 < C_mU ∧ 0 < C_vU ∧ 0 < C_bU ∧
    0 < C_mH ∧ 0 < C_vH ∧ 0 < C_bH ∧
    1 ≤ C_S0 ∧ 0 < C_wS ∧ 0 < C_errS ∧ 0 < C_vS ∧ 0 < C_bS ∧
    0 < C_mP ∧ 0 < C_vP ∧ 0 < C_bP ∧
    0 < C_mJ ∧ 0 < C_vJ ∧ 0 < C_bJ ∧
    0 < C_mL ∧ 0 < C_vL ∧ 0 < C_bL
  hGronwall_w : C_wS * (22 + Real.log T.C_tile) * P.w < P.d_col / 4
  -- Channel 1A: Physical off-diagonal `W`
  hW : ∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ∀ k < T.numSlots,
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i j -
      (runTilePrefix T st0 initSign A_pass k ω).recW i j
    let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
    (∀ ω, ‖μ ω‖ ≤ C_mW * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
    (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bW * T.t ^ (100 * Freedman.sPar)) ∧
    (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
      C_vW * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))
  -- Channel 1B: Physical diagonal defect `U`
  hU : ∀ i ∈ T.Q_test, ∀ k < T.numSlots,
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recU i -
      (runTilePrefix T st0 initSign A_pass k ω).recU i
    let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
    (∀ ω, ‖μ ω‖ ≤ C_mU * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
    (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bU * T.t ^ (100 * Freedman.sPar)) ∧
    (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
      C_vU * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))
  -- Channel 2: Fourth-moment sum `H_i`
  hH : ∀ i ∈ T.Q_test, ∀ k < T.numSlots,
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recH i -
      (runTilePrefix T st0 initSign A_pass k ω).recH i
    let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
    (∀ ω, |μ ω| ≤ C_mH * T.t ^ Freedman.kPar * T.Hscale / ((T.numSlots - k : ℕ) : ℝ)) ∧
    (∀ ω, |Δ ω - μ ω| ≤ C_bH * T.t ^ (100 * Freedman.sPar) * T.Hscale) ∧
    (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω') ^ 2) ω ≤
      C_vH * T.t ^ Freedman.kPar * T.Hscale ^ 2 / ((T.numSlots - k : ℕ) : ℝ))
  -- Channel 3: Running weighted defect `S_i`
  hS : ∀ i ∈ T.Q_test, ∀ k < T.numSlots,
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recS i -
      (runTilePrefix T st0 initSign A_pass k ω).recS i
    let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
    (∀ ω, μ ω ≤ (C_wS * P.w * runningMaxS T st0 initSign A_pass C_S0 k ω +
      C_errS * T.t ^ Freedman.deltaPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
    (∀ ω, |Δ ω - μ ω| ≤ C_bS * T.t ^ (100 * Freedman.sPar) * T.Mcap) ∧
    (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω' - μ ω') ^ 2) ω ≤
      C_vS * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 / ((T.numSlots - k : ℕ) : ℝ))
  -- Channel 4: Passive `K_0 × K_0` probes (far martingale + deterministic close-reversal omission)
  hPass : (∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ∀ k < T.numSlots,
    let Δu := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassUnwFar i j -
      (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j
    let μu := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δu
    let Δw := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassWtdFar i j -
      (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j
    let μw := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δw
    (∀ ω, ‖μu ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
    (∀ ω, ‖Δu ω - μu ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
    (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δu ω'‖ ^ 2) ω ≤
      C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ)) ∧
    (∀ ω, ‖μw ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
    (∀ ω, ‖Δw ω - μw ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
    (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δw ω'‖ ^ 2) ω ≤
      C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ))) ∧
    (∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ∀ k ≤ T.numSlots, ∀ ω,
      ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j -
        (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j‖ < A_pass / 8 ∧
      ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j -
        (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j‖ < A_pass / 8)
  -- Channel 5: Local complex-square matrix `recJ` on `PortIdx T`
  hJ : ∀ k < T.numSlots,
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ -
      (runTilePrefix T st0 initSign A_pass k ω).recJ
    let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
    (∀ ω, ‖μ ω‖ ≤ C_mJ * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
    (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bJ * T.t ^ Freedman.sPar) ∧
    (∀ ω, ((((C_vJ * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef) ∧
    (∀ ω, ((((C_vJ * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef)
  -- Channel 6: Local Riesz-normalized energy-form matrix `recL` on `PortIdx T`
  hL : ∀ k < T.numSlots,
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recL -
      (runTilePrefix T st0 initSign A_pass k ω).recL
    let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
    (∀ ω, ‖μ ω‖ ≤ C_mL * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
    (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bL * T.t ^ Freedman.sPar) ∧
    (∀ ω, ((((C_vL * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef) ∧
    (∀ ω, ((((C_vL * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef)

end SharedPrestateAndChannelContract

end

end Anderson3D.OrdinaryTile
