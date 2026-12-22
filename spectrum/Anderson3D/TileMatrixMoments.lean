import Anderson3D.TileStepMoments

/-!
# Anderson3D Ordinary Tile Local Matrix Channels `J` and `L`

Derivation of the two local matrix one-step conditional moment & jump
channels (`TileChannelStepBounds.hJ` and `TileChannelStepBounds.hL`) directly from
`TilePrestateCond` on `runTilePrefix` / `stepTileExec` / `tileP`.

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
## Section 1: Unconditional Invariants, Port Ward, Weighted Gram & Cutoff Riesz
================================================================================
-/

section AnalyticToolkitAndRiesz

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

lemma list_eraseIdx_eq_erase_of_nodup {α : Type*} [DecidableEq α] :
    ∀ (L : List α), L.Nodup → ∀ (i : ℕ) (hi : i < L.length), L.eraseIdx i = L.erase (L[i]'hi)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => by simp
  | a :: t, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hlt : i < t.length := Nat.lt_of_succ_lt_succ hi
    have hne : t[i]'hlt ≠ a := fun h => hnd.1 (h ▸ List.getElem_mem hlt)
    simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.erase_cons, beq_iff_eq, hne.symm, ↓reduceIte]
    exact congrArg (a :: ·) (list_eraseIdx_eq_erase_of_nodup t hnd.2 i hlt)

/-- Remaining slots along `runTilePrefix` stay inside `T.Q_tile`, and every remaining coupled
slot lies at `L∞`-distance `> 10 * T.B_cap * T.R0` from every site in `st.curSt.pendingSet`. -/
theorem runTilePrefix_slot_and_guard_invariants (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    (∀ x ∈ st.remSlots, x ∈ T.Q_tile) ∧
    (∀ x ∈ st.remSlots, (st.curSt.site x).kind = .coupled →
      ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p) := by
  induction k with
  | zero =>
    change (∀ x ∈ (initTileExecState T st0 initSign).remSlots, x ∈ T.Q_tile) ∧
      (∀ x ∈ (initTileExecState T st0 initSign).remSlots, ((initTileExecState T st0 initSign).curSt.site x).kind = .coupled →
        ∀ p ∈ (initTileExecState T st0 initSign).curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p)
    refine ⟨fun x hx => List.mem_toFinset.mpr hx, fun x hx hkind p hp => ?_⟩
    dsimp only [initTileExecState] at hx hkind hp
    have hx_tile : x ∈ T.Q_tile := List.mem_toFinset.mpr hx
    have hx_nc : x ∉ T.preconvSet st0 := fun hm => by
      dsimp only [preconvertState] at hkind
      rw [ite_eq_left hm] at hkind
      unfold preconvertSite at hkind
      cases hk0 : (st0.site x).kind <;> simp [hk0] at hkind
    have hx_a0 : x ∈ st0.activeSet := by
      dsimp only [preconvertState] at hkind
      rw [ite_eq_right hx_nc] at hkind
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hkind]; decide⟩
    have hp0 : p ∈ st0.pendingSet := by
      simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have ha : p ∈ st0.activeSet := by
        rw [← preconvertState_activeSet st0 (T.preconvSet st0)]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.1⟩
      refine ⟨(Finset.mem_filter.mp ha).2, ?_⟩
      by_cases hpc : p ∈ T.preconvSet st0
      · have hp2 := hp.2
        dsimp only [preconvertState] at hp2
        rw [ite_eq_left hpc] at hp2
        unfold preconvertSite at hp2
        cases hkp : (st0.site p).kind <;> simp [hkp] at hp2 <;> exact hp2
      · have hp2 := hp.2
        dsimp only [preconvertState] at hp2
        rwa [ite_eq_right hpc] at hp2
    by_contra hle; push Not at hle; apply hx_nc; unfold TileConfig.preconvSet; split_ifs
    · exact Finset.mem_inter.mpr ⟨hx_tile, hx_a0⟩
    · exact Finset.mem_inter.mpr ⟨hx_tile, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx_a0, ⟨p, hp0, hle⟩⟩)⟩
  | succ k ih =>
    set st := runTilePrefix T st0 initSign A_pass k ω
    have hstep : (∀ x ∈ (stepTileExec T A_pass ω st).remSlots, x ∈ st.remSlots ∧
          (((stepTileExec T A_pass ω st).curSt.site x).kind = .coupled → (st.curSt.site x).kind = .coupled)) ∧
        (stepTileExec T A_pass ω st).curSt.pendingSet ⊆ st.curSt.pendingSet := by
      unfold stepTileExec
      by_cases hk : st.stepIdx < T.numSlots
      · simp only [hk, ↓reduceDIte]; cases st.stopped
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
          · simp only [hrem, ↓reduceDIte]; set x₀ := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
            by_cases hterm : (st.curSt.site x₀).kind = .terminal
            · simp only [x₀, hterm, ↓reduceIte]
              exact ⟨fun x hx => ⟨(List.eraseIdx_sublist _ _).subset hx, id⟩, Finset.Subset.refl _⟩
            · simp only [x₀, hterm, ↓reduceIte]
              by_cases haux : (st.curSt.site x₀).kind = .auxiliary ∨ T.allAux = true
              · simp only [x₀, haux, ↓reduceIte, advanceTileRecords_remSlots]
                refine ⟨fun x hx => ⟨(List.eraseIdx_sublist _ _).subset hx, fun hc => ?_⟩, fun p hp => ?_⟩
                · simp only [advanceTileRecords] at hc
                  by_cases hxx : x = x₀
                  · subst hxx; simp only [x₀, ↓reduceIte, auxSlotUpdate] at hc; exact hc
                  · simpa [x₀, hxx] using hc
                · simp only [advanceTileRecords, GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                  by_cases hpx : p = x₀
                  · subst hpx; simp only [x₀, ↓reduceIte, auxSlotUpdate] at hp; exact hp
                  · simpa [x₀, hpx] using hp
              · simp only [x₀, haux, ↓reduceIte]
                by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x₀ = true
                · simp only [x₀, hrev, and_self, ↓reduceIte]
                  set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) x₀
                  cases cs.aborted
                  · simp only [cs, x₀, Bool.false_eq_true, ↓reduceIte, advanceTileRecords_remSlots]
                    refine ⟨fun x hx => ⟨(List.eraseIdx_sublist _ _).subset hx, fun hc => ?_⟩, fun p hp => ?_⟩
                    · simp only [advanceTileRecords] at hc
                      by_cases hxq : x ∈ cs.queried
                      · simp [cs, x₀, hxq] at hc
                      · simpa [cs, x₀, hxq] using hc
                    · by_cases hpq : p ∈ cs.queried
                      · exfalso
                        have hp' := Finset.mem_filter.mp hp
                        have h1 := hp'.2.1
                        dsimp only [advanceTileRecords] at h1
                        change (if p ∈ cs.queried then { (st.curSt.site p) with kind := .terminal, a := P.σ * signVal (omegaFinalSign T st.savedSign ω p), clockIdx := H.m } else st.curSt.site p).kind ≠ .terminal at h1
                        rw [ite_eq_left hpq] at h1; exact h1 rfl
                      · have hp' := Finset.mem_filter.mp hp
                        have h1 := hp'.2.1; have h2 := hp'.2.2
                        dsimp only [advanceTileRecords] at h1 h2
                        change (if p ∈ cs.queried then { (st.curSt.site p) with kind := .terminal, a := P.σ * signVal (omegaFinalSign T st.savedSign ω p), clockIdx := H.m } else st.curSt.site p).kind ≠ .terminal at h1
                        change (if p ∈ cs.queried then { (st.curSt.site p) with kind := .terminal, a := P.σ * signVal (omegaFinalSign T st.savedSign ω p), clockIdx := H.m } else st.curSt.site p).pending = true at h2
                        rw [ite_eq_right hpq] at h1 h2
                        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, h1, h2⟩
                  · simp only [cs, x₀, ↓reduceIte]
                    exact ⟨fun x hx => ⟨(List.eraseIdx_sublist _ _).subset hx, id⟩, Finset.Subset.refl _⟩
                · simp only [x₀, hrev, ↓reduceIte, advanceTileRecords_remSlots]
                  refine ⟨fun x hx => ⟨(List.eraseIdx_sublist _ _).subset hx, fun hc => ?_⟩, fun p hp => ?_⟩
                  · simp only [advanceTileRecords] at hc
                    by_cases hxx : x = x₀
                    · subst hxx; simp only [x₀, ↓reduceIte, coupledSlotUpdate] at hc; exact hc
                    · simpa [x₀, hxx] using hc
                  · simp only [advanceTileRecords, GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                    by_cases hpx : p = x₀
                    · subst hpx; simp only [x₀, ↓reduceIte, coupledSlotUpdate] at hp; exact hp
                    · simpa [x₀, hpx] using hp
          · simp only [hrem, ↓reduceDIte]; exact ⟨fun _ hx => ⟨hx, id⟩, Finset.Subset.refl _⟩
        · simp only [↓reduceIte]; exact ⟨fun _ hx => ⟨hx, id⟩, Finset.Subset.refl _⟩
      · simp only [hk, ↓reduceDIte]; exact ⟨fun _ hx => ⟨hx, id⟩, Finset.Subset.refl _⟩
    exact ⟨fun x hx => ih.1 x (hstep.1 x hx).1, fun x hx hc p hp => ih.2 x (hstep.1 x hx).1 ((hstep.1 x hx).2 hc) p (hstep.2 hp)⟩

/-- On any non-aborted cascade from a remaining coupled root `x`, EVERY surviving active site
lies at `L∞`-distance `> T.R0` from EVERY marked site `z ∈ cs.marked`. -/
theorem bfsCascade_marked_dist_survivor (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) (x : Torus3D H.L)
    (hx_rem : x ∈ (runTilePrefix T st0 initSign A_pass k ω).remSlots)
    (hx_coup : ((runTilePrefix T st0 initSign A_pass k ω).curSt.site x).kind = .coupled)
    (finSign : Torus3D H.L → Bool)
    (hnab : (bfsCascade T.B_cap T.R0
      ((runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet \
        (runTilePrefix T st0 initSign A_pass k ω).curSt.pendingSet)
      (runTilePrefix T st0 initSign A_pass k ω).savedSign finSign x).aborted = false) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
    ∀ z ∈ cs.marked, ∀ i ∈ st.curSt.activeSet \ cs.queried, T.R0 < ResetGeom.torusLinfDist H.L z i := by
  intro st cs z hz i hi; obtain ⟨hi_act, hi_nq⟩ := Finset.mem_sdiff.mp hi
  have hinv := bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge)
    (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign x
  by_cases hi_pend : i ∈ st.curSt.pendingSet
  · have hg := (runTilePrefix_slot_and_guard_invariants T st0 initSign A_pass k ω).2 x hx_rem hx_coup i hi_pend
    have hzx := hinv.2.1 z (hinv.2.2.1 hz)
    have htri : ResetGeom.torusLinfDist H.L x i ≤ ResetGeom.torusLinfDist H.L x z + ResetGeom.torusLinfDist H.L z i := by
      simp only [StageState.torusLinfDist_reset_eq_sweep]; exact SweepCommit.torusLinfDist_triangle x z i
    have := T.hB_ge; nlinarith
  · have hi_elig : i ∈ st.curSt.activeSet \ st.curSt.pendingSet := Finset.mem_sdiff.mpr ⟨hi_act, hi_pend⟩
    by_contra hle; push Not at hle
    let stepW := bfsCascadeWave T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign finSign
    let it : ℕ → CascadeState H.L := Nat.rec { marked := {x}, frontier := {x}, queried := {x}, aborted := false } (fun _ p => stepW p)
    have hmon_ab : ∀ m n, m ≤ n → (it m).aborted = true → (it n).aborted = true := fun m n hmn => by
      induction hmn with
      | refl => exact id
      | @step k' _ ih => intro hab; change (stepW (it k')).aborted = true; unfold stepW bfsCascadeWave; simp [ih hab]
    have hnab_all : ∀ n ≤ T.B_cap + 1, (it n).aborted = false := fun n hn => by
      cases h : (it n).aborted
      · rfl
      · exfalso; have := hmon_ab n (T.B_cap + 1) hn h; change cs.aborted = true at this; rw [hnab] at this; exact Bool.noConfusion this
    have hmon_q : ∀ m n, m ≤ n → (it m).queried ⊆ (it n).queried := fun m n hmn => by
      induction hmn with
      | refl => exact Finset.Subset.refl _
      | @step k' _ ih =>
        refine Finset.Subset.trans ih fun u hu => ?_
        change u ∈ (stepW (it k')).queried; unfold stepW bfsCascadeWave; dsimp only; split_ifs <;> simp [Finset.mem_union, hu]
    have hborn : ∀ n ≤ T.B_cap + 1, ∀ u ∈ (it n).marked, ∃ m ≤ n, u ∈ (it m).frontier := fun n => by
      induction n with
      | zero => intro _ u hu; exact ⟨0, le_rfl, hu⟩
      | succ n ihn =>
        intro hn u hu; change u ∈ (stepW (it n)).marked at hu; unfold stepW bfsCascadeWave at hu; dsimp only at hu
        by_cases hh : (it n).aborted = true ∨ (it n).frontier = ∅
        · rw [ite_eq_left hh] at hu; obtain ⟨m, hm, hf⟩ := ihn (Nat.le_of_succ_le hn) u hu; exact ⟨m, Nat.le_succ_of_le hm, hf⟩
        · rw [ite_eq_right hh] at hu
          have hbig_f : ¬(T.B_cap < ((it n).marked ∪ ((st.curSt.activeSet \ st.curSt.pendingSet).filter
              (fun w => w ∉ (it n).queried ∧ ∃ v ∈ (it n).frontier, ResetGeom.torusLinfDist H.L v w ≤ T.R0)).filter
              (fun w => finSign w ≠ st.savedSign w)).card) := fun hbig => by
            have := hnab_all (n + 1) hn; change (stepW (it n)).aborted = false at this; unfold stepW bfsCascadeWave at this; simp [hh, hbig] at this
          rw [ite_eq_right hbig_f] at hu
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · obtain ⟨m, hm, hf⟩ := ihn (Nat.le_of_succ_le hn) u hu1; exact ⟨m, Nat.le_succ_of_le hm, hf⟩
          · exact ⟨n + 1, le_rfl, by change u ∈ (stepW (it n)).frontier; unfold stepW bfsCascadeWave; simp only [hh, hbig_f, ↓reduceIte]; exact hu2⟩
    obtain ⟨m, hm_le, hzf⟩ := hborn (T.B_cap + 1) le_rfl z hz
    have hm_lt : m < T.B_cap + 1 := by
      rcases Nat.lt_or_eq_of_le hm_le with h | rfl
      · exact h
      · have hem : (it (T.B_cap + 1)).frontier = ∅ := (hinv.2.2.2.1 hnab).2; rw [hem] at hzf; exact absurd hzf (Finset.notMem_empty _)
    have hi_q : i ∈ (it (m + 1)).queried := by
      by_cases hin : i ∈ (it m).queried
      · exact hmon_q m (m + 1) (Nat.le_succ m) hin
      · change i ∈ (stepW (it m)).queried; unfold stepW bfsCascadeWave
        have hh : ¬((it m).aborted = true ∨ (it m).frontier = ∅) := by
          simp [hnab_all m hm_le, Finset.nonempty_iff_ne_empty.mp ⟨z, hzf⟩]
        rw [ite_eq_right hh]; dsimp only
        split_ifs <;> exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi_elig, hin, z, hzf, hle⟩)
    exact hi_nq (hmon_q (m + 1) (T.B_cap + 1) hm_lt hi_q)

/-! ### 1B. Port Indexing, Symmetry & Basic Prestate Bounds -/

def resPortOf (T : TileConfig P H s l) (x : Torus3D H.L) (hx : x ∈ T.Q_0) : PortIdx T :=
  finSumFinEquiv (Sum.inl (T.Q_0.equivFin ⟨x, hx⟩))

def bitPortOf (T : TileConfig P H s l) (x : Torus3D H.L) (hx : x ∈ T.Q_0) : PortIdx T :=
  finSumFinEquiv (Sum.inr (T.Q_0.equivFin ⟨x, hx⟩))

@[simp] lemma portSite_resPortOf (T : TileConfig P H s l) (x : Torus3D H.L) (hx : x ∈ T.Q_0) : portSite T (resPortOf T x hx) = x := by
  unfold portSite resPortOf; rw [Equiv.symm_apply_apply]; simp
@[simp] lemma portSite_bitPortOf (T : TileConfig P H s l) (x : Torus3D H.L) (hx : x ∈ T.Q_0) : portSite T (bitPortOf T x hx) = x := by
  unfold portSite bitPortOf; rw [Equiv.symm_apply_apply]; simp
@[simp] lemma portIsBit_resPortOf (T : TileConfig P H s l) (x : Torus3D H.L) (hx : x ∈ T.Q_0) : portIsBit T (resPortOf T x hx) = false := by
  unfold portIsBit resPortOf; rw [Equiv.symm_apply_apply]; simp
@[simp] lemma portIsBit_bitPortOf (T : TileConfig P H s l) (x : Torus3D H.L) (hx : x ∈ T.Q_0) : portIsBit T (bitPortOf T x hx) = true := by
  unfold portIsBit bitPortOf; rw [Equiv.symm_apply_apply]; simp

lemma portSite_mem_Q0 (T : TileConfig P H s l) (p : PortIdx T) : portSite T p ∈ T.Q_0 := by
  unfold portSite; cases finSumFinEquiv.symm p with | inl i => exact (T.Q_0.equivFin.symm i).2 | inr i => exact (T.Q_0.equivFin.symm i).2

lemma portIdx_eq_of_site_bit (T : TileConfig P H s l) {p q : PortIdx T}
    (hs : portSite T p = portSite T q) (hb : portIsBit T p = portIsBit T q) : p = q := by
  apply finSumFinEquiv.symm.injective; unfold portSite at hs; unfold portIsBit at hb
  cases hp : finSumFinEquiv.symm p with
  | inl ip => cases hq : finSumFinEquiv.symm q with
    | inl iq => simp only [hp, hq, Sum.elim_inl] at hs; exact congrArg Sum.inl (T.Q_0.equivFin.symm.injective (Subtype.ext hs))
    | inr iq => simp [hp, hq] at hb
  | inr ip => cases hq : finSumFinEquiv.symm q with
    | inl iq => simp [hp, hq] at hb
    | inr iq => simp only [hp, hq, Sum.elim_inr] at hs; exact congrArg Sum.inr (T.Q_0.equivFin.symm.injective (Subtype.ext hs))

lemma bitPort_filter_eq_singleton (T : TileConfig P H s l) (x : Torus3D H.L) (hx : x ∈ T.Q_0) :
    Finset.univ.filter (fun p : PortIdx T => portSite T p = x ∧ portIsBit T p = true) = {bitPortOf T x hx} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨hs, hb⟩ => portIdx_eq_of_site_bit T (hs.trans (portSite_bitPortOf T x hx).symm)
    (hb.trans (portIsBit_bitPortOf T x hx).symm), fun h => by subst h; simp⟩

lemma portSite_fiber_card_le_two (T : TileConfig P H s l) (x : Torus3D H.L) :
    (Finset.univ.filter fun p : PortIdx T => portSite T p = x).card ≤ 2 := by
  by_cases hx : x ∈ T.Q_0
  · refine le_trans (Finset.card_le_card (t := {resPortOf T x hx, bitPortOf T x hx}) fun p hp => ?_) Finset.card_le_two
    have hs := (Finset.mem_filter.mp hp).2
    cases hb : portIsBit T p
    · exact Finset.mem_insert.mpr (Or.inl (portIdx_eq_of_site_bit T (hs.trans (portSite_resPortOf T x hx).symm) (hb.trans (portIsBit_resPortOf T x hx).symm)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (portIdx_eq_of_site_bit T (hs.trans (portSite_bitPortOf T x hx).symm) (hb.trans (portIsBit_bitPortOf T x hx).symm))))
  · have h0 : Finset.univ.filter (fun p : PortIdx T => portSite T p = x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ hs => hx (hs ▸ portSite_mem_Q0 T p)
    simp [h0]

lemma portSite_sum_eq_sum_res_add_bit {E : Type*} [AddCommMonoid E] (T : TileConfig P H s l) (f : PortIdx T → E) :
    ∑ p : PortIdx T, f p = ∑ x : {x // x ∈ T.Q_0}, (f (resPortOf T x.1 x.2) + f (bitPortOf T x.1 x.2)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Fintype.sum_equiv T.Q_0.equivFin.symm _ _ fun _ => by simp [resPortOf, bitPortOf]

lemma tilePortT_transpose {T : TileConfig P H s l} {st : TileExecState P H T} (hG : st.fullGᵀ = st.fullG) :
    (tilePortT T st)ᵀ = tilePortT T st := by
  ext u v; simp only [Matrix.transpose_apply, tilePortT, TrialUpdates.portT, tilePhysH, tilePhysW, TrialUpdates.physW]
  have hGji : st.fullG (portSite T v) (portSite T u) = st.fullG (portSite T u) (portSite T v) := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hG (portSite T u)) (portSite T v)
  by_cases ha : portSite T u ∈ st.curSt.activeSet ∧ portSite T v ∈ st.curSt.activeSet
  · by_cases heq : portSite T u = portSite T v
    · rw [heq] at ha ⊢; simp only [ha.2, and_self, ↓reduceIte, true_and]; push_cast; ring
    · simp only [ha.1, ha.2, and_self, ↓reduceIte, heq, Ne.symm heq, false_and, sub_zero, hGji]; push_cast; ring
  · have ha' : ¬(portSite T v ∈ st.curSt.activeSet ∧ portSite T u ∈ st.curSt.activeSet) := fun h => ha ⟨h.2, h.1⟩
    simp [ha, ha']

private lemma matrix_inv_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hAT : Aᵀ = A) (hinv : A * A⁻¹ = 1) : (A⁻¹)ᵀ = A⁻¹ := by
  have ht := congrArg Matrix.transpose (Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hinv))
  rw [Matrix.transpose_mul, Matrix.transpose_one, hAT] at ht
  exact (Matrix.inv_eq_right_inv ht).symm

private lemma woodbury_DM_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℂ)
    (hG : Gᵀ = G) (hM : (1 + G * Matrix.diagonal d) * (1 + G * Matrix.diagonal d)⁻¹ = 1) :
    (Matrix.diagonal d * (1 + G * Matrix.diagonal d)⁻¹)ᵀ = Matrix.diagonal d * (1 + G * Matrix.diagonal d)⁻¹ := by
  set D := Matrix.diagonal d; set M := (1 + G * D)⁻¹
  have h1 : Mᵀ * (1 + D * G) = 1 := by
    have ht := congrArg Matrix.transpose hM
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.diagonal_transpose, hG] at ht
    exact ht
  calc (D * M)ᵀ = Mᵀ * D := by rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    _ = Mᵀ * D * ((1 + G * D) * M) := by rw [hM, Matrix.mul_one]
    _ = (Mᵀ * (1 + D * G)) * (D * M) := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    _ = D * M := by rw [h1, Matrix.one_mul]

lemma woodburyUpdateRes_transpose {L : ℕ} [NeZero L] (G : Matrix (Torus3D L) (Torus3D L) ℂ) (hG : Gᵀ = G)
    (Z : Finset (Torus3D L)) (dZ : Torus3D L → ℂ)
    (hMZ : let G_ZZ : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := fun a b => G a.1 b.1
      let D_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal (fun a => dZ a.1)
      (1 + G_ZZ * D_Z) * (1 + G_ZZ * D_Z)⁻¹ = 1) :
    (woodburyUpdateRes G Z dZ)ᵀ = woodburyUpdateRes G Z dZ := by
  let G_ZZ : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := fun a b => G a.1 b.1
  let D_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal (fun a => dZ a.1)
  have hGe : ∀ a b, G b a = G a b := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hG a) b
  have hGT : G_ZZᵀ = G_ZZ := by ext a b; exact hGe a.1 b.1
  have hBT := woodbury_DM_transpose G_ZZ (fun a => dZ a.1) hGT hMZ
  ext i j; rw [Matrix.transpose_apply]; unfold woodburyUpdateRes; rw [hGe i j]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hBba : (D_Z * (1 + G_ZZ * D_Z)⁻¹) b a = (D_Z * (1 + G_ZZ * D_Z)⁻¹) a b := by
    have := congrFun (congrFun hBT a) b; rwa [Matrix.transpose_apply] at this
  change G j b.1 * (D_Z * (1 + G_ZZ * D_Z)⁻¹) b a * G a.1 i =
    G i a.1 * (D_Z * (1 + G_ZZ * D_Z)⁻¹) a b * G b.1 j
  rw [hBba, hGe i a.1, hGe b.1 j]; ring

lemma localJIncrement_transpose {T : TileConfig P H s l} {st st' : TileExecState P H T}
    (hG : st.fullGᵀ = st.fullG) (hG' : st'.fullGᵀ = st'.fullG) (V_del : Finset (PortIdx T))
    (hinv : let K_VV : Matrix {a // a ∈ V_del} {a // a ∈ V_del} ℂ := fun u v => TrialUpdates.entryK (tilePortT T st) u.1 v.1
      (1 - K_VV) * (1 - K_VV)⁻¹ = 1) :
    (localJIncrement T st st' V_del)ᵀ = localJIncrement T st st' V_del := by
  have hK0 : ∀ a b, TrialUpdates.entryK (tilePortT T st) b a = TrialUpdates.entryK (tilePortT T st) a b := fun a b => by
    have hT : tilePortT T st b a = tilePortT T st a b := by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hG) a) b
    unfold TrialUpdates.entryK; rw [hT]
  have hK1 : ∀ a b, TrialUpdates.entryK (tilePortT T st') b a = TrialUpdates.entryK (tilePortT T st') a b := fun a b => by
    have hT : tilePortT T st' b a = tilePortT T st' a b := by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hG') a) b
    unfold TrialUpdates.entryK; rw [hT]
  let K_VV : Matrix {a // a ∈ V_del} {a // a ∈ V_del} ℂ := fun u v => TrialUpdates.entryK (tilePortT T st) u.1 v.1
  have hAT : (1 - K_VV)ᵀ = 1 - K_VV := by
    ext u v; simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply]
    change (if v = u then (1 : ℂ) else 0) - TrialUpdates.entryK (tilePortT T st) v.1 u.1 =
      (if u = v then (1 : ℂ) else 0) - TrialUpdates.entryK (tilePortT T st) u.1 v.1
    rw [hK0 u.1 v.1]; by_cases h : u = v <;> simp [h, Ne.symm]
  have hinvT : ((1 - K_VV)⁻¹)ᵀ = (1 - K_VV)⁻¹ := matrix_inv_transpose (1 - K_VV) hAT hinv
  ext a b; rw [Matrix.transpose_apply]; unfold localJIncrement
  by_cases hc : 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V_del ∧ b ∉ V_del
  · have hc' : 0 < tilePortMass2 T st' b ∧ 0 < tilePortMass2 T st' a ∧ b ∉ V_del ∧ a ∉ V_del := ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
    rw [ite_eq_left hc', ite_eq_left hc, hK1 a b, hK0 a b]
    refine congrArg (fun z => (TrialUpdates.entryK (tilePortT T st') a b - TrialUpdates.entryK (tilePortT T st) a b) - z) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hvu : (1 - K_VV)⁻¹ v u = (1 - K_VV)⁻¹ u v := by
      have := congrFun (congrFun hinvT u) v; rwa [Matrix.transpose_apply] at this
    change TrialUpdates.entryK (tilePortT T st) b v.1 * (1 - K_VV)⁻¹ v u * TrialUpdates.entryK (tilePortT T st) u.1 a =
      TrialUpdates.entryK (tilePortT T st) a u.1 * (1 - K_VV)⁻¹ u v * TrialUpdates.entryK (tilePortT T st) v.1 b
    rw [hvu, hK0 u.1 a, hK0 b v.1]; ring
  · have hc' : ¬(0 < tilePortMass2 T st' b ∧ 0 < tilePortMass2 T st' a ∧ b ∉ V_del ∧ a ∉ V_del) :=
      fun h => hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [ite_eq_right hc', ite_eq_right hc]

lemma localLIncrement_isHermitian {T : TileConfig P H s l} {st st' : TileExecState P H T}
    (hG : st.fullGᵀ = st.fullG) (hG' : st'.fullGᵀ = st'.fullG) (V_del : Finset (PortIdx T))
    (hinv : (Matrix.of fun u v : {a // a ∈ V_del} => TrialUpdates.graphLaplacian
        (fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b) u.1 v.1) *
      (Matrix.of fun u v : {a // a ∈ V_del} => TrialUpdates.graphLaplacian
        (fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b) u.1 v.1)⁻¹ = 1) :
    (localLIncrement T st st' V_del).IsHermitian := by
  have hF0 : ∀ a b, TrialUpdates.entryF (tilePortT T st) b a = TrialUpdates.entryF (tilePortT T st) a b := fun a b => by
    have hT : tilePortT T st b a = tilePortT T st a b := by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hG) a) b
    unfold TrialUpdates.entryF; rw [hT]
  have hF1 : ∀ a b, TrialUpdates.entryF (tilePortT T st') b a = TrialUpdates.entryF (tilePortT T st') a b := fun a b => by
    have hT : tilePortT T st' b a = tilePortT T st' a b := by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hG') a) b
    unfold TrialUpdates.entryF; rw [hT]
  let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
  have hw0 : ∀ a b, w0 b a = w0 a b := fun a b => by dsimp only [w0]; rw [hF0 a b]; ring
  let D_VV : Matrix {a // a ∈ V_del} {a // a ∈ V_del} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
  have hDT : D_VVᵀ = D_VV := by
    ext u v; rw [Matrix.transpose_apply]; change TrialUpdates.graphLaplacian w0 v.1 u.1 = TrialUpdates.graphLaplacian w0 u.1 v.1
    unfold TrialUpdates.graphLaplacian
    by_cases h : u.1 = v.1
    · rw [h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, hw0 u.1 v.1]
  have hDinvT : D_VV⁻¹ᵀ = D_VV⁻¹ := by
    have hinv' : D_VV * D_VV⁻¹ = 1 := hinv
    have ht := congrArg Matrix.transpose (Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hinv'))
    rw [Matrix.transpose_mul, Matrix.transpose_one, hDT] at ht; exact (Matrix.inv_eq_right_inv ht).symm
  let wDiff : PortIdx T → PortIdx T → ℝ := fun a b =>
    if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V_del ∧ b ∉ V_del then
      (if 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V_del ∧ b ∉ V_del then
        tilePortP T st' a * tilePortP T st' b * TrialUpdates.entryF (tilePortT T st') a b else 0) -
        w0 a b - ∑ u : {v // v ∈ V_del}, ∑ v : {v // v ∈ V_del}, w0 a u.1 * D_VV⁻¹ u v * w0 v.1 b
    else 0
  have hwD : ∀ a b, wDiff b a = wDiff a b := fun a b => by
    dsimp only [wDiff]
    by_cases hc : 0 < tilePortMass2 T st' a ∧ 0 < tilePortMass2 T st' b ∧ a ∉ V_del ∧ b ∉ V_del
    · have hc' : 0 < tilePortMass2 T st' b ∧ 0 < tilePortMass2 T st' a ∧ b ∉ V_del ∧ a ∉ V_del := ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
      rw [ite_eq_left hc', ite_eq_left hc', ite_eq_left hc, ite_eq_left hc, hF1 a b, hw0 a b]
      have hsum : ∑ u : {v // v ∈ V_del}, ∑ v : {v // v ∈ V_del}, w0 b u.1 * D_VV⁻¹ u v * w0 v.1 a =
          ∑ u : {v // v ∈ V_del}, ∑ v : {v // v ∈ V_del}, w0 a u.1 * D_VV⁻¹ u v * w0 v.1 b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          have hvu : D_VV⁻¹ v u = D_VV⁻¹ u v := by simpa [Matrix.transpose_apply] using congrFun (congrFun hDinvT u) v
          rw [hvu, hw0 u.1 a, hw0 b v.1]; ring
      rw [hsum]; ring
    · have hc' : ¬(0 < tilePortMass2 T st' b ∧ 0 < tilePortMass2 T st' a ∧ b ∉ V_del ∧ a ∉ V_del) :=
        fun h => hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
      rw [ite_eq_right hc', ite_eq_right hc]
  let Lraw : Matrix (PortIdx T) (PortIdx T) ℂ := Matrix.of fun a b => ((TrialUpdates.graphLaplacian wDiff a b : ℝ) : ℂ)
  have hLH : Lraw.IsHermitian := by
    change Lrawᴴ = Lraw; ext a b
    simp only [Lraw, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    congr 1; unfold TrialUpdates.graphLaplacian
    by_cases h : a = b
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, hwD a b]
  let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
  let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
  change (rieszInvSqrt M_inf hM * Lraw * rieszInvSqrt M_inf hM)ᴴ = rieszInvSqrt M_inf hM * Lraw * rieszInvSqrt M_inf hM
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (rieszInvSqrt_isHermitian M_inf hM).eq, hLH.eq, Matrix.mul_assoc]

lemma tilePrestate_physOp_decomp {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) :
    let H₀ : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := -Operator.torusAdj3D H.L + Matrix.diagonal (fun x => ((st.curSt.site x).a : ℂ))
    let d : Torus3D H.L → ℂ := fun x => if x ∈ st.curSt.activeSet then ((st.portMass x * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact else 0
    H₀.IsHermitian ∧ (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) * st.fullG = 1 ∧
    st.fullG * (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) = 1 ∧ (∀ x, 0 ≤ (d x).im) ∧
    (∀ x ∈ st.curSt.activeSet, P.q * T.t * P.c_r ≤ (d x).im ∧ (d x).im = st.portMass x * T.t * (st.curSt.site x).rExact.im) := by
  intro H₀ d
  have hH₀ : H₀.IsHermitian := (Operator.torusAdj3D_isHermitian H.L).neg.add (by
    change (Matrix.diagonal (fun x : Torus3D H.L => ((st.curSt.site x).a : ℂ)))ᴴ = _
    ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]; by_cases h : u = v <;> simp [h, Ne.symm, Complex.conj_ofReal])
  have hop : tilePhysOp T st = H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d := by
    ext u v; simp only [tilePhysOp, H₀, d, tilePhysDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp only [ite_true]; cases hk : (st.curSt.site u).kind with
      | terminal => simp [GlobalStageState.activeSet, hk]
      | coupled => simp [GlobalStageState.activeSet, hk]; ring
      | auxiliary => simp [GlobalStageState.activeSet, hk]; ring
    · simp only [ite_eq_right huv]; ring
  have hAG := hop ▸ hpre.hHG
  have hGA : st.fullG * (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) = 1 := by
    rw [← Matrix.inv_eq_right_inv hAG]; exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hAG)
  have hda : ∀ x ∈ st.curSt.activeSet, P.q * T.t * P.c_r ≤ (d x).im ∧ (d x).im = st.portMass x * T.t * (st.curSt.site x).rExact.im := fun x hx => by
    have heq : (d x).im = st.portMass x * T.t * (st.curSt.site x).rExact.im := by simp [d, hx]
    exact ⟨heq ▸ mul_le_mul (mul_le_mul_of_nonneg_right (hpre.hpm_act x hx).1 T.t_pos.le) (hpre.hr_bounds x hx).1 P.hcr_pos.le
      (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act x hx).1) T.t_pos.le), heq⟩
  refine ⟨hH₀, hAG, hGA, fun x => ?_, hda⟩
  by_cases hx : x ∈ st.curSt.activeSet
  · exact le_trans (by have := P.hq0; have := T.t_pos; have := P.hcr_pos; positivity) (hda x hx).1
  · simp [d, hx]

lemma tilePrestate_portP_bounds {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (p : PortIdx T) :
    0 ≤ tilePortMass2 T st p ∧ tilePortMass2 T st p ≤ 1 ∧ 0 ≤ tilePortP T st p ∧ tilePortP T st p ≤ P.C_r / P.c_A ∧
    (0 < tilePortMass2 T st p → Real.sqrt (min P.w P.q) * (P.c_r / P.C_A) ≤ tilePortP T st p ∧ portSite T p ∈ st.curSt.activeSet) := by
  have hpm_nn : ∀ i, 0 ≤ st.portMass i := fun i => by
    by_cases hi : i ∈ st.curSt.activeSet
    · exact le_trans P.hq0.le (hpre.hpm_act i hi).1
    · rw [hpre.hpm_term i hi]
  have hm0 : 0 ≤ tilePortMass2 T st p := tilePortMass2_nonneg T st hpm_nn p
  have hm1 : tilePortMass2 T st p ≤ 1 := by
    unfold tilePortMass2
    by_cases h1 : portSite T p ∉ st.curSt.activeSet
    · rw [ite_eq_left h1]; norm_num
    · rw [ite_eq_right h1]; push Not at h1
      by_cases h2 : portSite T p ∈ st.remSlots
      · rw [ite_eq_left h2]; cases portIsBit T p
        · simp [P.hq_lt1.le]
        · simp [le_trans P.hw_lt_quarter.le (by norm_num : (1 / 4 : ℝ) ≤ 1)]
      · rw [ite_eq_right h2]; cases portIsBit T p
        · simp [(hpre.hpm_act _ h1).2]
        · simp
  have hp_act : ∀ i ∈ st.curSt.activeSet, P.c_r / P.C_A ≤ TrialUpdates.pSite (st.curSt.site i).rExact (tileSiteA T st i) ∧
      TrialUpdates.pSite (st.curSt.site i).rExact (tileSiteA T st i) ≤ P.C_r / P.c_A := fun i hi => by
    unfold TrialUpdates.pSite; have hri := hpre.hr_bounds i hi; have hAi := hpre.hA_bounds i hi
    exact ⟨div_le_div₀ (le_trans P.hcr_pos.le hri.1) hri.1 (lt_of_lt_of_le P.hcA_pos hAi.1) hAi.2,
      div_le_div₀ (le_trans P.hcr_pos.le P.hcr_le) (le_trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) hri.2) P.hcA_pos hAi.1⟩
  have hPub : 0 ≤ tilePortP T st p ∧ tilePortP T st p ≤ P.C_r / P.c_A := by
    unfold tilePortP TrialUpdates.portP
    by_cases ha : portSite T p ∈ st.curSt.activeSet
    · have hps := hp_act _ ha; have hnn := le_trans (div_nonneg P.hcr_pos.le (le_trans P.hcA_pos.le P.hcA_le)) hps.1
      exact ⟨mul_nonneg (Real.sqrt_nonneg _) hnn, by simpa using mul_le_mul (by simpa using Real.sqrt_le_sqrt hm1) hps.2 hnn zero_le_one⟩
    · simp [tilePortMass2, ha]; exact div_nonneg (le_trans P.hcr_pos.le P.hcr_le) P.hcA_pos.le
  refine ⟨hm0, hm1, hPub.1, hPub.2, fun hpos => ?_⟩
  have ha : portSite T p ∈ st.curSt.activeSet := by by_contra hna; simp [tilePortMass2, hna] at hpos
  have hmg : min P.w P.q ≤ tilePortMass2 T st p := by
    unfold tilePortMass2 at hpos ⊢; simp only [ha, not_true_eq_false, ↓reduceIte] at hpos ⊢
    by_cases h2 : portSite T p ∈ st.remSlots
    · rw [ite_eq_left h2]; cases portIsBit T p
      · exact min_le_right _ _
      · exact min_le_left _ _
    · rw [ite_eq_right h2] at hpos ⊢; cases hb : portIsBit T p
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_trans (min_le_right _ _) (hpre.hpm_act _ ha).1
      · simp [hb] at hpos
  exact ⟨mul_le_mul (Real.sqrt_le_sqrt hmg) (hp_act _ ha).1 (div_nonneg P.hcr_pos.le (le_trans P.hcA_pos.le P.hcA_le)) (Real.sqrt_nonneg _), ha⟩

/-! ### 1C. Entry/Row/4th-Moment, Dissipative OpNorm, Exponential Shell Tail, Ward & Weighted Gram (8) -/

theorem tilePrestate_portT_entry_row_fourth {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    {st : TileExecState P H T} (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) :
    let C_f : ℝ := C_pre ^ 2
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    (∀ u v : PortIdx T, TrialUpdates.entryF (tilePortT T st) u v ≤ C_f * T.t) ∧
    (∀ i : Torus3D H.L, ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 ≤ C_row / 2) ∧
    (∀ u : PortIdx T, ∑ v : PortIdx T, TrialUpdates.entryF (tilePortT T st) u v ≤ C_row) ∧
    (∀ u : PortIdx T, ∑ v : PortIdx T, TrialUpdates.entryF (tilePortT T st) u v ^ 2 ≤ C_H * T.Hscale) := by
  intro C_f C_row C_H
  have hht_nn := T.t_pos.le; have hCA_pos := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr_pos := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hsqA : ∀ i ∈ st.curSt.activeSet, ‖st.sqrtA i‖ ^ 2 ≤ P.C_A ∧ P.c_A ≤ ‖st.sqrtA i‖ ^ 2 := fun i hi => by
    have hsq := congrArg norm (hpre.hsqA i hi); rw [norm_mul, ← sq] at hsq; exact ⟨hsq ▸ (hpre.hA_bounds i hi).2, hsq ▸ (hpre.hA_bounds i hi).1⟩
  have hH_pt : ∀ i j, ‖tilePhysH T st i j‖ ^ 2 ≤ C_f * T.t := fun i j => by
    unfold tilePhysH; split_ifs with h
    · rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hht_nn, mul_comm]
      have hw1 : ‖tilePhysW T st i j‖ ≤ C_pre := by
        have := hpre.hW_decay i h.1 j h.2
        have h1 : (1 : ℝ) ≤ torusSpatialWeight H.L i j := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i j)]) (by unfold Freedman.betaPar; norm_num)
        nlinarith [norm_nonneg (tilePhysW T st i j)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw1 2) hht_nn
    · simp; positivity
  have hF_le : ∀ u v : PortIdx T, TrialUpdates.entryF (tilePortT T st) u v ≤ ‖tilePhysH T st (portSite T u) (portSite T v)‖ ^ 2 := fun u v => by
    unfold TrialUpdates.entryF tilePortT TrialUpdates.portT
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, TrialUpdates.qrt_sq, TrialUpdates.qrt_sq]
    have h1 : Real.sqrt (tilePortMass2 T st u) ≤ 1 := by simpa using Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre u).2.1
    have h2 : Real.sqrt (tilePortMass2 T st v) ≤ 1 := by simpa using Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre v).2.1
    have h12 : Real.sqrt (tilePortMass2 T st u) * Real.sqrt (tilePortMass2 T st v) ≤ 1 := by
      nlinarith [Real.sqrt_nonneg (tilePortMass2 T st u), Real.sqrt_nonneg (tilePortMass2 T st v)]
    nlinarith [sq_nonneg ‖tilePhysH T st (portSite T u) (portSite T v)‖]
  have hH_row : ∀ i : Torus3D H.L, ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 ≤ C_row / 2 := fun i => by
    by_cases hi : i ∈ st.curSt.activeSet
    · have hGii : (st.fullG i i).im ≤ (C_pre + P.C_r) / P.c_A := by
        have hW : ‖tilePhysW T st i i‖ ≤ C_pre := by
          have hw := hpre.hW_decay i hi i hi
          have hself : torusSpatialWeight H.L i i = 1 := by
            unfold torusSpatialWeight
            exact TrialConc.spatialWeight_self (fun a => by simp [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self]) i
          rwa [hself, one_mul] at hw
        have hAG : st.sqrtA i * st.fullG i i * st.sqrtA i = tilePhysW T st i i + if (st.curSt.site i).kind = .coupled then (st.curSt.site i).rExact else 0 := by
          simp only [tilePhysW, TrialUpdates.physW, true_and, decide_eq_true_eq]; split_ifs <;> ring
        have hn : ‖st.sqrtA i‖ ^ 2 * ‖st.fullG i i‖ ≤ C_pre + P.C_r := by
          rw [show ‖st.sqrtA i‖ ^ 2 * ‖st.fullG i i‖ = ‖st.sqrtA i * st.fullG i i * st.sqrtA i‖ by rw [norm_mul, norm_mul]; ring, hAG]
          refine (norm_add_le _ _).trans (add_le_add hW ?_)
          by_cases hc : (st.curSt.site i).kind = .coupled
          · rw [ite_eq_left hc]; exact (hpre.hr_bounds i hi).2
          · rw [ite_eq_right hc, norm_zero]; exact hCr_pos.le
        have hGn : ‖st.fullG i i‖ ≤ (C_pre + P.C_r) / P.c_A :=
          (le_div_iff₀ P.hcA_pos).mpr (by
            have h1 := mul_le_mul_of_nonneg_right (hsqA i hi).2 (norm_nonneg (st.fullG i i))
            linarith)
        exact le_trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) hGn
      have hsumG : T.t * ∑ j ∈ st.curSt.activeSet, ‖st.fullG i j‖ ^ 2 ≤ (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) := by
        have h1 : (P.q * P.c_r) * (T.t * ∑ j ∈ st.curSt.activeSet, ‖st.fullG i j‖ ^ 2) ≤ (st.fullG i i).im := by
          rw [← mul_assoc, Finset.mul_sum]; refine (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (tilePrestate_passive_ward hpre i)
          have := mul_le_mul (hpre.hpm_act j hj).1 (hpre.hr_bounds j hj).1 P.hcr_pos.le (le_trans P.hq0.le (hpre.hpm_act j hj).1)
          nlinarith [T.t_pos]
        rw [le_div_iff₀ (mul_pos (mul_pos P.hq0 P.hcr_pos) P.hcA_pos)]; have h2 := (le_div_iff₀ P.hcA_pos).mp hGii; nlinarith [P.hcA_pos]
      rw [← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun j _ hj => by simp [tilePhysH, hj])]
      calc ∑ j ∈ st.curSt.activeSet, ‖tilePhysH T st i j‖ ^ 2
          ≤ ∑ j ∈ st.curSt.activeSet, (2 * P.C_A ^ 2 * T.t * ‖st.fullG i j‖ ^ 2 + if j = i then 2 * T.t * P.C_r ^ 2 else 0) :=
            Finset.sum_le_sum fun j hj => by
              simp only [tilePhysH, hi, hj, and_self, ↓reduceIte, tilePhysW, TrialUpdates.physW, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hht_nn]
              have hp : ‖st.sqrtA i * st.fullG i j * st.sqrtA j‖ ^ 2 ≤ P.C_A ^ 2 * ‖st.fullG i j‖ ^ 2 := by
                rw [norm_mul, norm_mul, mul_pow, mul_pow]
                have h12 := mul_le_mul (hsqA i hi).1 (hsqA j hj).1 (sq_nonneg _) hCA_pos.le; rw [← sq] at h12
                linarith [mul_le_mul_of_nonneg_right h12 (sq_nonneg ‖st.fullG i j‖)]
              by_cases hji : j = i
              · subst hji; simp only [ite_true, true_and]; split_ifs
                · have h2 := (TrialConc.norm_add_sq_and_pow_four_le (st.sqrtA j * st.fullG j j * st.sqrtA j) (-(st.curSt.site j).rExact)).1
                  rw [norm_neg, ← sub_eq_add_neg] at h2; have := pow_le_pow_left₀ (norm_nonneg _) (hpre.hr_bounds j hi).2 2; nlinarith
                · rw [sub_zero]; nlinarith [sq_nonneg P.C_r]
              · simp only [Ne.symm hji, hji, false_and, ↓reduceIte, sub_zero, add_zero]; nlinarith [sq_nonneg P.C_A, sq_nonneg ‖st.fullG i j‖]
        _ = 2 * P.C_A ^ 2 * (T.t * ∑ j ∈ st.curSt.activeSet, ‖st.fullG i j‖ ^ 2) + 2 * T.t * P.C_r ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' st.curSt.activeSet i, ite_eq_left hi, Finset.mul_sum, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * P.C_A ^ 2 * ((C_pre + P.C_r) / (P.q * P.c_r * P.c_A)) + 2 * 1 * P.C_r ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hsumG (by positivity)) (by nlinarith [sq_nonneg P.C_r])
        _ ≤ C_row / 2 := by
            dsimp only [C_row]
            have hnn1 : 0 ≤ 2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) := by
              have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; have := hpre.hC_ge1; positivity
            have hnn2 : 0 ≤ 2 * P.C_r ^ 2 := by positivity
            linarith [show 2 * P.C_A ^ 2 * ((C_pre + P.C_r) / (P.q * P.c_r * P.c_A)) = 2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) by ring]
    · simp only [tilePhysH, hi, false_and, ↓reduceIte, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
      dsimp only [C_row]; have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; have := hpre.hC_ge1; positivity
  refine ⟨fun u v => (hF_le u v).trans (hH_pt _ _), hH_row, fun u => ?_, fun u => ?_⟩
  · rw [portSite_sum_eq_sum_res_add_bit]
    calc ∑ x : {x // x ∈ T.Q_0}, (TrialUpdates.entryF (tilePortT T st) u (resPortOf T x.1 x.2) + TrialUpdates.entryF (tilePortT T st) u (bitPortOf T x.1 x.2))
        ≤ 2 * ∑ x ∈ T.Q_0, ‖tilePhysH T st (portSite T u) x‖ ^ 2 := by
          rw [← Finset.sum_coe_sort T.Q_0, Finset.mul_sum]
          exact Finset.sum_le_sum fun x _ => by
            have h1 := hF_le u (resPortOf T x.1 x.2); have h2 := hF_le u (bitPortOf T x.1 x.2)
            rw [portSite_resPortOf] at h1; rw [portSite_bitPortOf] at h2; linarith
      _ ≤ 2 * (C_row / 2) := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans (hH_row _)) (by norm_num)
      _ = C_row := by ring
  · have hHt2 : T.t ^ 2 ≤ T.Hscale := by
      unfold TileConfig.Hscale; rw [← Real.rpow_natCast T.t 2]; exact Real.rpow_le_rpow_of_exponent_ge T.t_pos ht1 (by unfold Freedman.deltaPar; norm_num)
    by_cases ha : portSite T u ∈ st.curSt.activeSet
    · have hH4 : ∑ x : Torus3D H.L, ‖tilePhysH T st (portSite T u) x‖ ^ 4 ≤ (C_pre + C_pre ^ 4) * T.Hscale := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (portSite T u))]
        have hoff : ∑ x ∈ Finset.univ.erase (portSite T u), ‖tilePhysH T st (portSite T u) x‖ ^ 4 = TrialUpdates.rowFourthSumH (tilePhysH T st) (portSite T u) := by
          unfold TrialUpdates.rowFourthSumH TrialUpdates.offDiagF
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (portSite T u))]; simp only [ite_true, zero_pow two_ne_zero, zero_add]
          exact Finset.sum_congr rfl fun x hx => by simp [Ne.symm (Finset.mem_erase.mp hx).1]; ring
        have hdiag : ‖tilePhysH T st (portSite T u) (portSite T u)‖ ^ 4 ≤ C_pre ^ 4 * T.Hscale := by
          have h1 := pow_le_pow_left₀ (sq_nonneg _) (hH_pt (portSite T u) (portSite T u)) 2
          rw [← pow_mul, mul_pow, show C_f ^ 2 = C_pre ^ 4 by dsimp only [C_f]; ring] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hHt2 (by positivity))
        rw [hoff]; linarith [hpre.hH_cap (portSite T u) ha]
      rw [portSite_sum_eq_sum_res_add_bit]
      calc ∑ x : {x // x ∈ T.Q_0}, (TrialUpdates.entryF (tilePortT T st) u (resPortOf T x.1 x.2) ^ 2 + TrialUpdates.entryF (tilePortT T st) u (bitPortOf T x.1 x.2) ^ 2)
          ≤ 2 * ∑ x ∈ T.Q_0, ‖tilePhysH T st (portSite T u) x‖ ^ 4 := by
            rw [← Finset.sum_coe_sort T.Q_0, Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => ?_
            have h1 := pow_le_pow_left₀ (sq_nonneg _) (hF_le u (resPortOf T x.1 x.2)) 2
            have h2 := pow_le_pow_left₀ (sq_nonneg _) (hF_le u (bitPortOf T x.1 x.2)) 2
            rw [portSite_resPortOf, ← pow_mul] at h1; rw [portSite_bitPortOf, ← pow_mul] at h2
            norm_num at h1 h2; linarith
        _ ≤ 2 * ((C_pre + C_pre ^ 4) * T.Hscale) := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity).trans hH4) (by norm_num)
        _ ≤ C_H * T.Hscale := by
            have hHs_nn : 0 ≤ T.Hscale := Real.rpow_nonneg hht_nn _
            have hC_nn : 0 ≤ C_pre + C_pre ^ 4 := by have := hpre.hC_ge1; positivity
            dsimp only [C_H]; nlinarith [mul_nonneg hC_nn hHs_nn]
    · simp only [TrialUpdates.entryF, tilePortT, TrialUpdates.portT, tilePhysH, ha, false_and, ↓reduceIte, mul_zero, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
      have := Real.rpow_nonneg hht_nn (1 + Freedman.deltaPar); have := hpre.hC_ge1; dsimp only [C_H]; positivity

theorem tilePrestate_portT_opNormLe {A_pass C_pre : ℝ} {T : TileConfig P H s l}
    {st : TileExecState P H T} (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) :
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    Traces.OpNormLe (tilePhysH T st) (C_T / (2 * Real.sqrt T.t)) ∧
    Traces.OpNormLe (tilePortT T st) (C_T / Real.sqrt T.t) := by
  intro C_T
  obtain ⟨hH₀, hAG, hGA, hd_nn, hda⟩ := tilePrestate_physOp_decomp hpre
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hsqt := Real.sqrt_pos.mpr T.t_pos; have hc := mul_pos (mul_pos P.hq0 T.t_pos) P.hcr_pos
  have hsub := Traces.opNormLe_submat_of_dissipative hH₀ st.curSt.E hd_nn hAG hGA st.curSt.activeSet st.curSt.activeSet hc hc (fun i hi => (hda i hi).1) (fun j hj => (hda j hj).1)
  rw [Real.sqrt_mul_self hc.le] at hsub
  have hsqA : ∀ i ∈ st.curSt.activeSet, ‖st.sqrtA i‖ ^ 2 ≤ P.C_A := fun i hi => by
    have hsq := congrArg norm (hpre.hsqA i hi); rw [norm_mul, ← sq] at hsq; exact hsq ▸ (hpre.hA_bounds i hi).2
  have hH_op : Traces.OpNormLe (tilePhysH T st) (C_T / (2 * Real.sqrt T.t)) := by
    let H1 : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := fun i j => if i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet then (Real.sqrt T.t : ℂ) * (st.sqrtA i * st.fullG i j * st.sqrtA j) else 0
    let H2 : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := Matrix.diagonal fun i => if i ∈ st.curSt.activeSet ∧ (st.curSt.site i).kind = .coupled then -((Real.sqrt T.t : ℂ) * (st.curSt.site i).rExact) else 0
    have hsp : tilePhysH T st = H1 + H2 := by
      ext i j
      change tilePhysH T st i j = H1 i j + H2 i j
      unfold tilePhysH tilePhysW TrialUpdates.physW
      dsimp only [H1, H2, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ st.curSt.activeSet
        · by_cases hc' : (st.curSt.site i).kind = .coupled
          · simp [hi, hc']; ring
          · simp [hi, hc']
        · simp [hi]
      · by_cases ha : i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet
        · simp [ha.1, ha.2, hij]
        · simp [ha, hij]
    have hH1 : Traces.OpNormLe H1 (P.C_A / (P.q * P.c_r * Real.sqrt T.t)) := by
      rw [Traces.opNormLe_iff_sq _ (by have := P.hq0; have := P.hcr_pos; positivity)]; intro v
      let vA : {x // x ∈ st.curSt.activeSet} → ℂ := fun j => st.sqrtA j.1 * v j.1
      have hvA : Traces.vecNormSq vA ≤ P.C_A * Traces.vecNormSq v := by
        unfold Traces.vecNormSq
        calc ∑ j : {x // x ∈ st.curSt.activeSet}, ‖st.sqrtA j.1 * v j.1‖ ^ 2
            ≤ P.C_A * ∑ j ∈ st.curSt.activeSet, ‖v j‖ ^ 2 := by
              rw [← Finset.sum_coe_sort st.curSt.activeSet, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => by rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (hsqA j.1 j.2) (sq_nonneg _)
          _ ≤ P.C_A * Traces.vecNormSq v := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) hCA.le
      have hlhs : Traces.vecNormSq (H1 *ᵥ v) ≤ T.t * P.C_A * Traces.vecNormSq (Traces.submat st.fullG st.curSt.activeSet st.curSt.activeSet *ᵥ vA) := by
        unfold Traces.vecNormSq
        rw [← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun i _ hi => by simp [show (H1 *ᵥ v) i = 0 from Finset.sum_eq_zero fun _ _ => by simp [H1, hi]]), ← Finset.sum_coe_sort, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hr : (H1 *ᵥ v) i.1 = (Real.sqrt T.t : ℂ) * st.sqrtA i.1 * (Traces.submat st.fullG st.curSt.activeSet st.curSt.activeSet *ᵥ vA) i := by
          simp only [Matrix.mulVec, dotProduct, H1, i.2, true_and, Traces.submat, vA, Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun _ _ hj => by simp [hj]), ← Finset.sum_coe_sort]
          exact Finset.sum_congr rfl fun j _ => by simp [j.2]; ring
        rw [hr, norm_mul, norm_mul, Complex.norm_of_nonneg hsqt.le, mul_pow, mul_pow, Real.sq_sqrt T.t_pos.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsqA i.1 i.2) T.t_pos.le) (sq_nonneg _)
      calc Traces.vecNormSq (H1 *ᵥ v) ≤ T.t * P.C_A * ((P.q * T.t * P.c_r)⁻¹ ^ 2 * (P.C_A * Traces.vecNormSq v)) :=
            hlhs.trans (mul_le_mul_of_nonneg_left (((Traces.opNormLe_iff_sq _ (inv_nonneg.mpr hc.le)).mp hsub vA).trans (mul_le_mul_of_nonneg_left hvA (sq_nonneg _))) (mul_nonneg T.t_pos.le hCA.le))
        _ = (P.C_A / (P.q * P.c_r * Real.sqrt T.t)) ^ 2 * Traces.vecNormSq v := by
            have hts := Real.sq_sqrt T.t_pos.le; field_simp [P.hq0.ne', P.hcr_pos.ne', hsqt.ne', T.t_pos.ne']; rw [hts]; ring
    have hH2 : Traces.OpNormLe H2 (P.C_r * Real.sqrt T.t) := Traces.opNormLe_diagonal _ (by positivity) fun i => by
      split_ifs with h
      · rw [norm_neg, norm_mul, Complex.norm_of_nonneg hsqt.le, mul_comm]; exact mul_le_mul_of_nonneg_right (hpre.hr_bounds i h.1).2 hsqt.le
      · rw [norm_zero]; positivity
    rw [hsp]; refine Traces.opNormLe_mono (Traces.opNormLe_add hH1 hH2) ?_
    have h1 : P.C_r * Real.sqrt T.t ≤ P.C_r / Real.sqrt T.t := (le_div_iff₀ hsqt).mpr (by rw [mul_assoc, Real.mul_self_sqrt T.t_pos.le]; nlinarith)
    have h2 : P.C_A / (P.q * P.c_r * Real.sqrt T.t) + P.C_r / Real.sqrt T.t = C_T / (2 * Real.sqrt T.t) := by dsimp only [C_T]; field_simp [P.hq0.ne', P.hcr_pos.ne', hsqt.ne']
    linarith
  refine ⟨hH_op, ?_⟩
  rw [Traces.opNormLe_iff_sq _ (by dsimp only [C_T]; have := P.hq0; have := P.hcr_pos; positivity)]; intro u
  let u_push : Torus3D H.L → ℂ := fun x => if hx : x ∈ T.Q_0 then
    (TrialUpdates.qrt (tilePortMass2 T st (resPortOf T x hx)) : ℂ) * u (resPortOf T x hx) +
    (TrialUpdates.qrt (tilePortMass2 T st (bitPortOf T x hx)) : ℂ) * u (bitPortOf T x hx) else 0
  have hq1 : ∀ p : PortIdx T, TrialUpdates.qrt (tilePortMass2 T st p) ^ 2 ≤ 1 := fun p => by
    rw [TrialUpdates.qrt_sq]; simpa using Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre p).2.1
  have hpush : Traces.vecNormSq u_push ≤ 2 * Traces.vecNormSq u := by
    unfold Traces.vecNormSq; rw [← Finset.sum_subset (Finset.subset_univ T.Q_0) (fun _ _ hx => by simp [u_push, hx]), ← Finset.sum_coe_sort, portSite_sum_eq_sum_res_add_bit, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_; simp only [u_push, x.2, ↓reduceDIte]
    have h2 := (TrialConc.norm_add_sq_and_pow_four_le ((TrialUpdates.qrt (tilePortMass2 T st (resPortOf T x.1 x.2)) : ℂ) * u (resPortOf T x.1 x.2))
      ((TrialUpdates.qrt (tilePortMass2 T st (bitPortOf T x.1 x.2)) : ℂ) * u (bitPortOf T x.1 x.2))).1
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (TrialUpdates.qrt_nonneg _), Complex.norm_of_nonneg (TrialUpdates.qrt_nonneg _), mul_pow, mul_pow] at h2
    nlinarith [hq1 (resPortOf T x.1 x.2), hq1 (bitPortOf T x.1 x.2), sq_nonneg ‖u (resPortOf T x.1 x.2)‖, sq_nonneg ‖u (bitPortOf T x.1 x.2)‖]
  have hTu : ∀ p, (tilePortT T st *ᵥ u) p = (TrialUpdates.qrt (tilePortMass2 T st p) : ℂ) * (tilePhysH T st *ᵥ u_push) (portSite T p) := fun p => by
    have hrhs : (tilePhysH T st *ᵥ u_push) (portSite T p) = ∑ x : {x // x ∈ T.Q_0}, tilePhysH T st (portSite T p) x.1 * u_push x.1 := by
      simp only [Matrix.mulVec, dotProduct]; rw [← Finset.sum_subset (Finset.subset_univ T.Q_0) (fun _ _ hx => by simp [u_push, hx]), ← Finset.sum_coe_sort]
    rw [hrhs, Finset.mul_sum]; simp only [Matrix.mulVec, dotProduct, tilePortT, TrialUpdates.portT]; rw [portSite_sum_eq_sum_res_add_bit]
    exact Finset.sum_congr rfl fun x _ => by simp only [u_push, x.2, ↓reduceDIte, portSite_resPortOf, portSite_bitPortOf]; push_cast; ring
  have hTusq : Traces.vecNormSq (tilePortT T st *ᵥ u) ≤ 2 * Traces.vecNormSq (tilePhysH T st *ᵥ u_push) := by
    unfold Traces.vecNormSq; rw [portSite_sum_eq_sum_res_add_bit]
    calc _ ≤ 2 * ∑ x ∈ T.Q_0, ‖(tilePhysH T st *ᵥ u_push) x‖ ^ 2 := by
          rw [← Finset.sum_coe_sort T.Q_0, Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => ?_
          rw [hTu, hTu, portSite_resPortOf, portSite_bitPortOf, norm_mul, norm_mul, Complex.norm_of_nonneg (TrialUpdates.qrt_nonneg _),
            Complex.norm_of_nonneg (TrialUpdates.qrt_nonneg _), mul_pow, mul_pow]
          nlinarith [hq1 (resPortOf T x.1 x.2), hq1 (bitPortOf T x.1 x.2), sq_nonneg ‖(tilePhysH T st *ᵥ u_push) x.1‖]
      _ ≤ 2 * Traces.vecNormSq (tilePhysH T st *ᵥ u_push) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (by norm_num)
  calc Traces.vecNormSq (tilePortT T st *ᵥ u)
      ≤ 2 * ((C_T / (2 * Real.sqrt T.t)) ^ 2 * (2 * Traces.vecNormSq u)) :=
        hTusq.trans (mul_le_mul_of_nonneg_left (((Traces.opNormLe_iff_sq _ (by dsimp only [C_T]; have := P.hq0; have := P.hcr_pos; positivity)).mp hH_op u_push).trans (mul_le_mul_of_nonneg_left hpush (sq_nonneg _))) (by norm_num))
    _ = (C_T / Real.sqrt T.t) ^ 2 * Traces.vecNormSq u := by ring

/-- Volume-independent exponential `L¹`-shell tail bound on `Torus3D L`. -/
theorem torus_exp_shell_sum_le (L : ℕ) [NeZero L] (x : Torus3D L) {α : ℝ} (hα : 0 < α) {R : ℕ} (hR : 1 ≤ R) :
    ∑ y ∈ Finset.univ.filter (fun y : Torus3D L => R ≤ ResetGeom.torusL1Dist L x y),
        Real.exp (-α * (ResetGeom.torusL1Dist L x y : ℝ)) ≤
      46656 * α⁻¹ ^ 3 * (1 + 2 * α⁻¹) * Real.exp (-(α / 2) * (R : ℝ)) := by
  have hlinf : ∀ y, ResetGeom.torusLinfDist L x y ≤ ResetGeom.torusL1Dist L x y := fun y => by unfold ResetGeom.torusLinfDist ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]; omega
  have hl1 : ∀ y, ResetGeom.torusL1Dist L x y ≤ 3 * L := fun y => by
    unfold ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]
    have h1 : ∀ a b : ZMod L, ResetGeom.zmodDist a b ≤ L := fun _ _ => le_trans (min_le_left _ _) (ZMod.val_lt _).le
    linarith [h1 (x 0) (y 0), h1 (x 1) (y 1), h1 (x 2) (y 2)]
  set S := Finset.univ.filter (fun y : Torus3D L => R ≤ ResetGeom.torusL1Dist L x y)
  rw [← Finset.sum_fiberwise_of_maps_to (g := ResetGeom.torusL1Dist L x) (t := Finset.Icc R (3 * L)) (fun y hy => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hy).2, hl1 y⟩)]
  have hterm : ∀ r ∈ Finset.Icc R (3 * L), ∑ y ∈ S.filter (fun y => ResetGeom.torusL1Dist L x y = r),
      Real.exp (-α * (ResetGeom.torusL1Dist L x y : ℝ)) ≤ 46656 * α⁻¹ ^ 3 * (Real.exp (-(α / 2))) ^ r := fun r hr => by
    have hr1 : 1 ≤ r := le_trans hR (Finset.mem_Icc.mp hr).1
    have hcard : ((S.filter (fun y => ResetGeom.torusL1Dist L x y = r)).card : ℝ) ≤ 27 * (r : ℝ) ^ 3 := by
      have hsub_r : S.filter (fun y => ResetGeom.torusL1Dist L x y = r) ⊆
          Finset.univ.filter (fun y : Torus3D L => ResetGeom.torusLinfDist L x y ≤ r) := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (hlinf y) (le_of_eq (Finset.mem_filter.mp hy).2)⟩
      have h1 := le_trans (Finset.card_le_card hsub_r) (card_torusLinfBall_le L x r)
      exact_mod_cast (le_trans h1 (Nat.pow_le_pow_left (by omega : 2 * r + 1 ≤ 3 * r) 3)).trans_eq (by ring)
    have hr3 : (r : ℝ) ^ 3 ≤ 1728 * α⁻¹ ^ 3 * Real.exp ((α / 2) * (r : ℝ)) := by
      have hle : (α / 6) * (r : ℝ) ≤ Real.exp ((α / 6) * (r : ℝ)) := by linarith [Real.add_one_le_exp ((α / 6) * (r : ℝ))]
      have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ (α / 6) * (r : ℝ)) hle 3
      rw [← Real.exp_nat_mul, show (3 : ℕ) * ((α / 6) * (r : ℝ)) = (α / 2) * (r : ℝ) by push_cast; ring, mul_pow] at h3
      have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1728 * α⁻¹ ^ 3)
      rw [show 1728 * α⁻¹ ^ 3 * ((α / 6) ^ 3 * (r : ℝ) ^ 3) = 8 * (r : ℝ) ^ 3 by field_simp [hα.ne']; ring] at h3'
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3, Real.exp_pos ((α / 2) * (r : ℝ))]
    calc _ = ((S.filter (fun y => ResetGeom.torusL1Dist L x y = r)).card : ℝ) * Real.exp (-α * (r : ℝ)) := by
            rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.sum_const, nsmul_eq_mul]
      _ ≤ (27 * (1728 * α⁻¹ ^ 3 * Real.exp ((α / 2) * (r : ℝ)))) * Real.exp (-α * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul_of_nonneg_left hr3 (by norm_num))) (Real.exp_pos _).le
      _ = 46656 * α⁻¹ ^ 3 * (Real.exp (-(α / 2))) ^ r := by
            rw [show (27 : ℝ) * (1728 * α⁻¹ ^ 3 * Real.exp ((α / 2) * (r : ℝ))) * Real.exp (-α * (r : ℝ)) =
              46656 * α⁻¹ ^ 3 * (Real.exp ((α / 2) * (r : ℝ)) * Real.exp (-α * (r : ℝ))) by ring,
              ← Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
  have hgeom : ∑ r ∈ Finset.Icc R (3 * L), (Real.exp (-(α / 2))) ^ r ≤ (1 + 2 * α⁻¹) * Real.exp (-(α / 2) * (R : ℝ)) := by
    set ρ := Real.exp (-(α / 2)); have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hinv : (1 - ρ)⁻¹ ≤ 1 + 2 * α⁻¹ := by
      have hle : ρ ≤ (1 + α / 2)⁻¹ := by dsimp only [ρ]; rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (α / 2)])
      have hge : (α / 2) / (1 + α / 2) ≤ 1 - ρ := by
        have hpos : (0 : ℝ) < 1 + α / 2 := by linarith
        linarith [show 1 - (1 + α / 2)⁻¹ = (α / 2) / (1 + α / 2) by field_simp [hpos.ne']; ring]
      exact (inv_anti₀ (div_pos (by linarith) (by linarith)) hge).trans_eq (by field_simp [hα.ne']; ring)
    by_cases hle : R ≤ 3 * L
    · have hsum : ∑ r ∈ Finset.Icc R (3 * L), ρ ^ r = ρ ^ R * ∑ j ∈ Finset.range (3 * L + 1 - R), ρ ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_nbij (· - R)
          (fun r hr => Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hr with ⟨_, _⟩; omega))
          (fun r₁ h₁ r₂ h₂ (h : r₁ - R = r₂ - R) => by
            rcases Finset.mem_Icc.mp (Finset.mem_coe.mp h₁) with ⟨h1l, _⟩
            rcases Finset.mem_Icc.mp (Finset.mem_coe.mp h₂) with ⟨h2l, _⟩; omega)
          (fun j hj => ⟨R + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.le_add_right R j, by have := Finset.mem_range.mp (Finset.mem_coe.mp hj); omega⟩), Nat.add_sub_cancel_left R j⟩)
          (fun r hr => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hr).1])
      rw [hsum, geom_sum_eq hρ1.ne, show (ρ ^ (3 * L + 1 - R) - 1) / (ρ - 1) = (1 - ρ ^ (3 * L + 1 - R)) / (1 - ρ) by
        field_simp [(sub_pos.mpr hρ1).ne', (sub_ne_zero.mpr hρ1.ne)]; ring, div_eq_mul_inv, mul_comm]
      have h1 : (1 - ρ ^ (3 * L + 1 - R)) * (1 - ρ)⁻¹ ≤ (1 - ρ)⁻¹ :=
        (mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-(α / 2))).le (3 * L + 1 - R)] : 1 - ρ ^ (3 * L + 1 - R) ≤ 1)
          (inv_nonneg.mpr (sub_pos.mpr hρ1).le)).trans_eq (one_mul _)
      rw [show ρ ^ R = Real.exp (-(α / 2) * (R : ℝ)) by dsimp only [ρ]; rw [← Real.exp_nat_mul]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right (h1.trans hinv) (Real.exp_pos _).le
    · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity
  exact (Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring))

private lemma tilePrestate_port_ward_raw_diff {P : ScaleParams} {C_pre : ℝ} (hC_pre : 1 ≤ C_pre)
    {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (ht_le : T.t ≤ min (min ((1 / (8 * C_pre)) ^ (1 / 3.97 : ℝ))
      (Real.sqrt ((1 / (32 * C_pre)) ^ 2 / (4 * (2 * (P.C_r / P.c_A) * P.C_A ^ 2 * C_pre ^ 2 * 46656 * (4 * C_pre) ^ 3 * (1 + 8 * C_pre)))))) (1 / 2))
    (p : PortIdx T) (hp_pos : 0 < tilePortMass2 T st p)
    (hbuf : ∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) :
    let P_max : ℝ := P.C_r / P.c_A
    |(∑ q : PortIdx T, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q) -
      Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im| ≤
      (4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + 1) * T.t ∧
    ∀ u : PortIdx T,
      ‖∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ ≤
        P.C_A * ‖st.fullG (portSite T u) (portSite T p)‖ + (4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + 1) * T.t := by
  have hC_pos := lt_of_lt_of_le zero_lt_one hC_pre; have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let P_max : ℝ := P.C_r / P.c_A
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  let K_tail : ℝ := 2 * P_max * P.C_A ^ 2 * C_pre ^ 2 * 46656 * (4 * C_pre) ^ 3 * (1 + 8 * C_pre)
  have hKt : 0 < K_tail := by positivity
  let t1 : ℝ := (1 / (8 * C_pre)) ^ (1 / 3.97 : ℝ)
  let c_exp : ℝ := 1 / (32 * C_pre)
  have hcexp_pos : 0 < c_exp := by positivity
  let t2 : ℝ := Real.sqrt (c_exp ^ 2 / (4 * K_tail))
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _)
  have ht1_le : T.t ≤ 1 := by linarith
  have ht_pos := T.t_pos
  have hpa := (tilePrestate_portP_bounds hpre p).2.2.2.2 hp_pos |>.2
  have hsqA : ∀ x ∈ st.curSt.activeSet, ‖st.sqrtA x‖ ^ 2 ≤ P.C_A := fun x hx => by
    have hsq := congrArg norm (hpre.hsqA x hx); rw [norm_mul, ← sq] at hsq; exact hsq ▸ (hpre.hA_bounds x hx).2
  have hsqA_le : ∀ x ∈ st.curSt.activeSet, ‖st.sqrtA x‖ ≤ Real.sqrt P.C_A := fun x hx => Real.le_sqrt_of_sq_le (hsqA x hx)
  let bFull : Torus3D H.L ⊕ Torus3D H.L → ℝ := fun q => match q with
    | .inl x => if x ∉ st.curSt.activeSet then 0 else if x ∈ st.remSlots then P.q else st.portMass x
    | .inr x => if x ∉ st.curSt.activeSet then 0 else if x ∈ st.remSlots then P.w else 0
  have hbFull_nn : ∀ q, 0 ≤ bFull q := fun q => by
    cases q with
    | inl x =>
      dsimp only [bFull]; by_cases h1 : x ∉ st.curSt.activeSet
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]; push Not at h1; by_cases h2 : x ∈ st.remSlots
        · rw [ite_eq_left h2]; exact P.hq0.le
        · rw [ite_eq_right h2]; exact le_trans P.hq0.le (hpre.hpm_act x h1).1
    | inr x =>
      dsimp only [bFull]; by_cases h1 : x ∉ st.curSt.activeSet
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]; by_cases h2 : x ∈ st.remSlots
        · rw [ite_eq_left h2]; exact P.hw_pos.le
        · rw [ite_eq_right h2]
  have hbFull_le1 : ∀ q, bFull q ≤ 1 := fun q => by
    cases q with
    | inl x =>
      dsimp only [bFull]; by_cases h1 : x ∉ st.curSt.activeSet
      · rw [ite_eq_left h1]; norm_num
      · rw [ite_eq_right h1]; push Not at h1; by_cases h2 : x ∈ st.remSlots
        · rw [ite_eq_left h2]; exact P.hq_lt1.le
        · rw [ite_eq_right h2]; exact (hpre.hpm_act x h1).2
    | inr x =>
      dsimp only [bFull]; by_cases h1 : x ∉ st.curSt.activeSet
      · rw [ite_eq_left h1]; norm_num
      · rw [ite_eq_right h1]; by_cases h2 : x ∈ st.remSlots
        · rw [ite_eq_left h2]; exact le_trans P.hw_lt_quarter.le (by norm_num)
        · rw [ite_eq_right h2]; norm_num
  let tSite : Torus3D H.L → ℝ := fun x => if x ∈ st.curSt.activeSet then st.portMass x * T.t else 0
  have hmass_full : ∀ j : Torus3D H.L, ∑ q ∈ Finset.univ.filter (fun q : Torus3D H.L ⊕ Torus3D H.L => Sum.elim id id q = j), bFull q = tSite j / T.t := fun j => by
    have hf : Finset.univ.filter (fun q : Torus3D H.L ⊕ Torus3D H.L => Sum.elim id id q = j) = {Sum.inl j, Sum.inr j} := by ext q; cases q <;> simp
    rw [hf, Finset.sum_pair (by simp)]
    by_cases hj : j ∈ st.curSt.activeSet
    · simp only [bFull, tSite, hj, not_true_eq_false, ↓reduceIte, mul_div_cancel_right₀ _ ht_pos.ne']
      by_cases hr : j ∈ st.remSlots
      · rw [ite_eq_left hr, ite_eq_left hr, hpre.hpm_rem j hr hj]; unfold ScaleParams.w; ring
      · rw [ite_eq_right hr, ite_eq_right hr, add_zero]
    · simp [bFull, tSite, hj]
  let sqrtA' : Torus3D H.L → ℂ := fun x => if x ∈ st.curSt.activeSet then st.sqrtA x else 1
  have hsqA'_ne : ∀ x, sqrtA' x ≠ 0 := fun x => by
    dsimp only [sqrtA']; split_ifs with hx
    · intro h0; have h1 := hpre.hsqA x hx; rw [h0, zero_mul] at h1; have h2 := (hpre.hA_bounds x hx).1; rw [← h1, norm_zero] at h2; linarith [P.hcA_pos]
    · exact one_ne_zero
  have hop_m : (-Operator.torusAdj3D H.L) - (st.curSt.E : ℂ) • 1 - Matrix.diagonal (fun i => -((st.curSt.site i).a : ℂ) + (tSite i : ℂ) * (st.curSt.site i).rExact) = tilePhysOp T st := by
    ext i j; simp only [tilePhysOp, tilePhysDiag, tSite, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; cases hk : (st.curSt.site i).kind <;> (simp [GlobalStageState.activeSet, hk]; try ring)
    · simp [hij]
  have hAG' := hop_m.symm ▸ hpre.hHG
  have hGA' : st.fullG * ((-Operator.torusAdj3D H.L) - (st.curSt.E : ℂ) • 1 - Matrix.diagonal (fun i => -((st.curSt.site i).a : ℂ) + (tSite i : ℂ) * (st.curSt.site i).rExact)) = 1 := by
    rw [← Matrix.inv_eq_right_inv hAG']; exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hAG')
  have hraw := TrialUpdates.port_raw_ward_identities (Sum.elim id id) bFull hbFull_nn (Operator.torusAdj3D_isHermitian H.L).neg st.curSt.E hpre.hGsym
    (fun i => (st.curSt.site i).a) tSite (fun i => (st.curSt.site i).rExact) sqrtA' hsqA'_ne ht_pos hAG' hGA' hmass_full
  let emb : PortIdx T ↪ Torus3D H.L ⊕ Torus3D H.L :=
    ⟨fun q => Sum.elim (fun i => Sum.inl (T.Q_0.equivFin.symm i).1) (fun i => Sum.inr (T.Q_0.equivFin.symm i).1) (finSumFinEquiv.symm q),
     fun a b hab => by
       apply finSumFinEquiv.symm.injective
       cases ha' : finSumFinEquiv.symm a with
       | inl ia => cases hb' : finSumFinEquiv.symm b with | inl ib => simp only [ha', hb', Sum.elim_inl, Sum.inl.injEq] at hab; exact congrArg Sum.inl (T.Q_0.equivFin.symm.injective (Subtype.ext hab)) | inr _ => simp [ha', hb'] at hab
       | inr ia => cases hb' : finSumFinEquiv.symm b with | inl _ => simp [ha', hb'] at hab | inr ib => simp only [ha', hb', Sum.elim_inr, Sum.inr.injEq] at hab; exact congrArg Sum.inr (T.Q_0.equivFin.symm.injective (Subtype.ext hab))⟩
  have hemb_pi : ∀ q, Sum.elim id id (emb q) = portSite T q := fun q => by
    change Sum.elim id id (Sum.elim (fun i => Sum.inl (T.Q_0.equivFin.symm i).1) (fun i => Sum.inr (T.Q_0.equivFin.symm i).1) (finSumFinEquiv.symm q)) = portSite T q
    unfold portSite; cases finSumFinEquiv.symm q <;> rfl
  have hemb_b : ∀ q, bFull (emb q) = tilePortMass2 T st q := fun q => by
    change bFull (Sum.elim (fun i => Sum.inl (T.Q_0.equivFin.symm i).1) (fun i => Sum.inr (T.Q_0.equivFin.symm i).1) (finSumFinEquiv.symm q)) = tilePortMass2 T st q
    unfold tilePortMass2 portSite portIsBit; cases finSumFinEquiv.symm q <;> simp [bFull]
  let P_full : Torus3D H.L ⊕ Torus3D H.L → ℝ := TrialUpdates.portP (Sum.elim id id) bFull (fun i => TrialUpdates.pSite (st.curSt.site i).rExact (sqrtA' i * sqrtA' i))
  let T_raw : Matrix (Torus3D H.L ⊕ Torus3D H.L) (Torus3D H.L ⊕ Torus3D H.L) ℂ := fun v z =>
    ((TrialUpdates.qrt (bFull v) * TrialUpdates.qrt (bFull z) * Real.sqrt T.t : ℝ) : ℂ) * (sqrtA' (Sum.elim id id v) * st.fullG (Sum.elim id id v) (Sum.elim id id z) * sqrtA' (Sum.elim id id z))
  have hemb_P : ∀ q, P_full (emb q) = tilePortP T st q := fun q => by
    unfold P_full tilePortP TrialUpdates.portP; rw [hemb_pi, hemb_b]
    by_cases hqa : portSite T q ∈ st.curSt.activeSet
    · simp only [sqrtA', ite_eq_left hqa, hpre.hsqA _ hqa]
    · simp [tilePortMass2, hqa]
  have hTdiff : ∀ a b : PortIdx T, tilePortT T st a b - T_raw (emb a) (emb b) =
      if portSite T a ∈ st.curSt.activeSet ∧ portSite T a = portSite T b ∧ (st.curSt.site (portSite T a)).kind = .coupled then
        -((TrialUpdates.qrt (tilePortMass2 T st a) * TrialUpdates.qrt (tilePortMass2 T st b) * Real.sqrt T.t : ℝ) : ℂ) * (st.curSt.site (portSite T a)).rExact
      else 0 := fun a b => by
    unfold tilePortT TrialUpdates.portT tilePhysH tilePhysW TrialUpdates.physW T_raw; rw [hemb_pi, hemb_pi, hemb_b, hemb_b]
    by_cases haa : portSite T a ∈ st.curSt.activeSet
    · by_cases hba : portSite T b ∈ st.curSt.activeSet
      · simp only [haa, hba, and_self, ↓reduceIte, sqrtA']
        by_cases heq : portSite T a = portSite T b
        · rw [heq]; by_cases hc : (st.curSt.site (portSite T b)).kind = .coupled <;> (simp [hc]; try ring)
        · simp [heq]; ring
      · have hmb : tilePortMass2 T st b = 0 := by simp [tilePortMass2, hba]
        simp [hba, hmb, TrialUpdates.qrt, show portSite T a ≠ portSite T b from fun h => hba (h ▸ haa)]
    · simp [haa, show tilePortMass2 T st a = 0 by simp [tilePortMass2, haa], TrialUpdates.qrt]
  have hT_pt : ∀ a b : PortIdx T, ‖tilePortT T st a b‖ ≤ C_pre * Real.sqrt T.t := fun a b => by
    have h1 := (tilePrestate_portT_entry_row_fourth hpre ht1_le).1 a b
    unfold TrialUpdates.entryF at h1; rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hTraw_diff_bd : ∀ a b : PortIdx T, ‖tilePortT T st a b - T_raw (emb a) (emb b)‖ ≤
      if portSite T a = portSite T b then P.C_r * Real.sqrt T.t else 0 := fun a b => by
    rw [hTdiff]
    by_cases h1 : portSite T a ∈ st.curSt.activeSet ∧ portSite T a = portSite T b ∧ (st.curSt.site (portSite T a)).kind = .coupled
    · rw [ite_eq_left h1, ite_eq_left h1.2.1, norm_mul, norm_neg,
        Complex.norm_of_nonneg (mul_nonneg (mul_nonneg (TrialUpdates.qrt_nonneg _) (TrialUpdates.qrt_nonneg _)) (Real.sqrt_nonneg _))]
      have hq1 : ∀ x : PortIdx T, TrialUpdates.qrt (tilePortMass2 T st x) ≤ 1 := fun x => by
        unfold TrialUpdates.qrt
        calc Real.sqrt (Real.sqrt (tilePortMass2 T st x)) ≤ Real.sqrt (Real.sqrt 1) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre x).2.1)
          _ = 1 := by simp
      have hm1 : TrialUpdates.qrt (tilePortMass2 T st a) * TrialUpdates.qrt (tilePortMass2 T st b) ≤ 1 := by
        nlinarith [TrialUpdates.qrt_nonneg (tilePortMass2 T st a), TrialUpdates.qrt_nonneg (tilePortMass2 T st b), hq1 a, hq1 b]
      calc _ ≤ 1 * Real.sqrt T.t * P.C_r := mul_le_mul (mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg _)) (hpre.hr_bounds _ h1.1).2 (norm_nonneg _) (by positivity)
        _ = P.C_r * Real.sqrt T.t := by ring
    · rw [ite_eq_right h1, norm_zero]; split_ifs <;> positivity
  have htail : ∀ (u : PortIdx T), ∑ q ∈ (Finset.univ.map emb)ᶜ, P_full q * ‖T_raw (emb u) q‖ * ‖T_raw (emb p) q‖ ≤ T.t := by
    intro u
    have hnotQ0 : ∀ q ∈ (Finset.univ.map emb)ᶜ, Sum.elim id id q ∉ T.Q_0 := fun q hq hm => by
      apply Finset.mem_compl.mp hq; cases q with
      | inl x =>
        refine Finset.mem_map.mpr ⟨resPortOf T x hm, Finset.mem_univ _, ?_⟩
        change Sum.elim (fun i => Sum.inl (T.Q_0.equivFin.symm i).1) (fun i => Sum.inr (T.Q_0.equivFin.symm i).1)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl (T.Q_0.equivFin ⟨x, hm⟩)))) = Sum.inl x
        rw [Equiv.symm_apply_apply]; simp
      | inr x =>
        refine Finset.mem_map.mpr ⟨bitPortOf T x hm, Finset.mem_univ _, ?_⟩
        change Sum.elim (fun i => Sum.inl (T.Q_0.equivFin.symm i).1) (fun i => Sum.inr (T.Q_0.equivFin.symm i).1)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr (T.Q_0.equivFin ⟨x, hm⟩)))) = Sum.inr x
        rw [Equiv.symm_apply_apply]; simp
    let R_buf : ℕ := Nat.floor ((1 / 2 : ℝ) * T.t ^ (-5 : ℝ))
    have h5 : (32 : ℝ) ≤ T.t ^ (-5 : ℝ) := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
      linarith [inv_anti₀ (pow_pos ht_pos 5) (pow_le_pow_left₀ ht_pos.le ht_half 5), show ((1 / 2 : ℝ) ^ 5)⁻¹ = 32 by norm_num]
    have hR1 : 1 ≤ R_buf := Nat.le_floor (by linarith)
    have hRq : (1 / 4 : ℝ) * T.t ^ (-5 : ℝ) ≤ (R_buf : ℝ) := by linarith [Nat.lt_floor_add_one ((1 / 2 : ℝ) * T.t ^ (-5 : ℝ))]
    have hpt : ∀ q ∈ (Finset.univ.map emb)ᶜ, P_full q * ‖T_raw (emb u) q‖ * ‖T_raw (emb p) q‖ ≤
        P_max * P.C_A ^ 2 * C_pre ^ 2 * T.t⁻¹ * Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) (Sum.elim id id q) : ℝ)) := fun q hq => by
      set y := Sum.elim id id q
      by_cases hy : y ∈ st.curSt.activeSet
      · by_cases hu : portSite T u ∈ st.curSt.activeSet
        · have hd := hbuf y (hnotQ0 q hq)
          have hsh : C_pre * T.t ^ (-1.03 : ℝ) ≤ (1 / 4 : ℝ) * (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ) := by
            have h397 : T.t ^ (3.97 : ℝ) ≤ 1 / (8 * C_pre) := by
              have h1 := Real.rpow_le_rpow ht_pos.le (le_trans ht_le (le_trans (min_le_left _ _) (min_le_left _ _))) (by norm_num : (0 : ℝ) ≤ 3.97)
              rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (8 * C_pre)), show (1 / 3.97 : ℝ) * 3.97 = 1 by norm_num, Real.rpow_one] at h1
            have hmul : T.t ^ (-1.03 : ℝ) = T.t ^ (3.97 : ℝ) * T.t ^ (-5 : ℝ) := by rw [← Real.rpow_add ht_pos]; congr 1; norm_num
            rw [hmul]; have := mul_le_mul_of_nonneg_left h397 hC_pos.le; rw [show C_pre * (1 / (8 * C_pre)) = 1 / 8 by field_simp [hC_pos.ne']] at this
            nlinarith [Real.rpow_pos_of_pos ht_pos (-5 : ℝ)]
          have hGp : ‖st.fullG (portSite T p) y‖ ≤ (C_pre / T.t) * Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) := by
            refine (hpre.hG_exp (portSite T p) hpa y hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
            have hmx : (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ) / 4 ≤ max 0 ((ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ) / 2 - C_pre * T.t ^ (-1.03 : ℝ)) := le_trans (by linarith) (le_max_right _ _)
            have hmul := mul_le_mul_of_nonneg_left hmx (show 0 ≤ T.t / C_pre by positivity)
            linarith [show (T.t / C_pre) * ((ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ) / 4) = (T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ) by ring]
          have hGu : ‖st.fullG (portSite T u) y‖ ≤ C_pre / T.t := by
            have hex1 : Real.exp (-(T.t / C_pre) * max 0 ((ResetGeom.torusL1Dist H.L (portSite T u) y : ℝ) / 2 - C_pre * T.t ^ (-1.03 : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                have htc : 0 ≤ T.t / C_pre := by positivity
                have hm0 : (0 : ℝ) ≤ max 0 ((ResetGeom.torusL1Dist H.L (portSite T u) y : ℝ) / 2 - C_pre * T.t ^ (-1.03 : ℝ)) := le_max_left _ _
                nlinarith)
            exact (hpre.hG_exp (portSite T u) hu y hy).trans ((mul_le_mul_of_nonneg_left hex1 (by positivity)).trans_eq (mul_one _))
          have hPq : P_full q ≤ P_max := by
            unfold P_full TrialUpdates.portP TrialUpdates.pSite
            change Real.sqrt (bFull q) * ((st.curSt.site y).rExact.im / ‖sqrtA' y * sqrtA' y‖) ≤ P_max
            rw [show sqrtA' y = st.sqrtA y from ite_eq_left hy, hpre.hsqA y hy]
            have h1 : Real.sqrt (bFull q) ≤ 1 := by simpa using Real.sqrt_le_sqrt (hbFull_le1 q)
            have h2 : (st.curSt.site y).rExact.im / ‖tileSiteA T st y‖ ≤ P_max :=
              div_le_div₀ hCr.le (le_trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) (hpre.hr_bounds y hy).2) P.hcA_pos (hpre.hA_bounds y hy).1
            exact (mul_le_mul h1 h2 (div_nonneg (le_trans P.hcr_pos.le (hpre.hr_bounds y hy).1) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)
          have hqle1 : ∀ v, TrialUpdates.qrt (bFull v) ≤ 1 := fun v => by
            unfold TrialUpdates.qrt
            calc Real.sqrt (Real.sqrt (bFull v)) ≤ Real.sqrt (Real.sqrt 1) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hbFull_le1 v))
              _ = 1 := by simp
          have hTru : ‖T_raw (emb u) q‖ ≤ Real.sqrt T.t * P.C_A * (C_pre / T.t) := by
            change ‖((TrialUpdates.qrt (bFull (emb u)) * TrialUpdates.qrt (bFull q) * Real.sqrt T.t : ℝ) : ℂ) *
              (sqrtA' (Sum.elim id id (emb u)) * st.fullG (Sum.elim id id (emb u)) y * sqrtA' y)‖ ≤ _
            rw [hemb_pi, norm_mul, norm_mul, norm_mul,
              Complex.norm_of_nonneg (mul_nonneg (mul_nonneg (TrialUpdates.qrt_nonneg _) (TrialUpdates.qrt_nonneg _)) (Real.sqrt_nonneg _)),
              show sqrtA' (portSite T u) = st.sqrtA (portSite T u) from ite_eq_left hu,
              show sqrtA' y = st.sqrtA y from ite_eq_left hy]
            have h12 : TrialUpdates.qrt (bFull (emb u)) * TrialUpdates.qrt (bFull q) ≤ 1 := by nlinarith [TrialUpdates.qrt_nonneg (bFull (emb u)), TrialUpdates.qrt_nonneg (bFull q), hqle1 (emb u), hqle1 q]
            have hAA : ‖st.sqrtA (portSite T u)‖ * ‖st.sqrtA y‖ ≤ P.C_A := by simpa [Real.mul_self_sqrt hCA.le] using mul_le_mul (hsqA_le _ hu) (hsqA_le _ hy) (norm_nonneg _) (Real.sqrt_nonneg _)
            have hm1 := (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg T.t)).trans_eq (one_mul _)
            calc _ = (TrialUpdates.qrt (bFull (emb u)) * TrialUpdates.qrt (bFull q) * Real.sqrt T.t) * ((‖st.sqrtA (portSite T u)‖ * ‖st.sqrtA y‖) * ‖st.fullG (portSite T u) y‖) := by ring
              _ ≤ Real.sqrt T.t * (P.C_A * (C_pre / T.t)) := mul_le_mul hm1 (mul_le_mul hAA hGu (norm_nonneg _) hCA.le) (by positivity) (Real.sqrt_nonneg _)
              _ = _ := by ring
          have hTrp : ‖T_raw (emb p) q‖ ≤ Real.sqrt T.t * P.C_A * ((C_pre / T.t) * Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ))) := by
            change ‖((TrialUpdates.qrt (bFull (emb p)) * TrialUpdates.qrt (bFull q) * Real.sqrt T.t : ℝ) : ℂ) *
              (sqrtA' (Sum.elim id id (emb p)) * st.fullG (Sum.elim id id (emb p)) y * sqrtA' y)‖ ≤ _
            rw [hemb_pi, norm_mul, norm_mul, norm_mul,
              Complex.norm_of_nonneg (mul_nonneg (mul_nonneg (TrialUpdates.qrt_nonneg _) (TrialUpdates.qrt_nonneg _)) (Real.sqrt_nonneg _)),
              show sqrtA' (portSite T p) = st.sqrtA (portSite T p) from ite_eq_left hpa,
              show sqrtA' y = st.sqrtA y from ite_eq_left hy]
            have h12 : TrialUpdates.qrt (bFull (emb p)) * TrialUpdates.qrt (bFull q) ≤ 1 := by nlinarith [TrialUpdates.qrt_nonneg (bFull (emb p)), TrialUpdates.qrt_nonneg (bFull q), hqle1 (emb p), hqle1 q]
            have hAA : ‖st.sqrtA (portSite T p)‖ * ‖st.sqrtA y‖ ≤ P.C_A := by simpa [Real.mul_self_sqrt hCA.le] using mul_le_mul (hsqA_le _ hpa) (hsqA_le _ hy) (norm_nonneg _) (Real.sqrt_nonneg _)
            have hm1 := (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg T.t)).trans_eq (one_mul _)
            calc _ = (TrialUpdates.qrt (bFull (emb p)) * TrialUpdates.qrt (bFull q) * Real.sqrt T.t) * ((‖st.sqrtA (portSite T p)‖ * ‖st.sqrtA y‖) * ‖st.fullG (portSite T p) y‖) := by ring
              _ ≤ Real.sqrt T.t * (P.C_A * ((C_pre / T.t) * Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)))) :=
                mul_le_mul hm1 (mul_le_mul hAA hGp (norm_nonneg _) hCA.le) (by positivity) (Real.sqrt_nonneg _)
              _ = _ := by ring
          have hprod := mul_le_mul (mul_le_mul hPq hTru (norm_nonneg _) hPmax_pos.le) hTrp (norm_nonneg _) (by positivity)
          refine hprod.trans_eq ?_
          have hts : Real.sqrt T.t * Real.sqrt T.t = T.t := Real.mul_self_sqrt ht_pos.le
          calc P_max * (Real.sqrt T.t * P.C_A * (C_pre / T.t)) * (Real.sqrt T.t * P.C_A * ((C_pre / T.t) * Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ))))
              = P_max * P.C_A ^ 2 * C_pre ^ 2 * ((Real.sqrt T.t * Real.sqrt T.t) / T.t ^ 2) * Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) := by ring
            _ = P_max * P.C_A ^ 2 * C_pre ^ 2 * T.t⁻¹ * Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) := by
                rw [hts]; field_simp [ht_pos.ne']
        · have hb0 : bFull (emb u) = 0 := by rw [hemb_b]; simp [tilePortMass2, hu]
          have hT0 : T_raw (emb u) q = 0 := by dsimp only [T_raw]; rw [hb0]; simp [TrialUpdates.qrt]
          rw [hT0, norm_zero, mul_zero, zero_mul]; positivity
      · have hb0 : bFull q = 0 := by cases q with | inl a => exact ite_eq_left hy | inr a => exact ite_eq_left hy
        have hT0 : T_raw (emb u) q = 0 := by dsimp only [T_raw]; rw [hb0]; simp [TrialUpdates.qrt]
        rw [hT0, norm_zero, mul_zero, zero_mul]; positivity
    have hsum_2 : ∑ q ∈ (Finset.univ.map emb)ᶜ, Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) (Sum.elim id id q) : ℝ)) ≤
        2 * ∑ y ∈ Finset.univ.filter (fun y : Torus3D H.L => R_buf ≤ ResetGeom.torusL1Dist H.L (portSite T p) y),
          Real.exp (-(T.t / (4 * C_pre)) * (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) := by
      have hsub : (Finset.univ.map emb)ᶜ ⊆ Finset.univ.filter (fun q : Torus3D H.L ⊕ Torus3D H.L => R_buf ≤ ResetGeom.torusL1Dist H.L (portSite T p) (Sum.elim id id q)) := fun q hq =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.floor_le_of_le (hbuf _ (hnotQ0 q hq))⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans_eq ?_
      rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq]; ring
    have hsh := torus_exp_shell_sum_le H.L (portSite T p) (α := T.t / (4 * C_pre)) (by positivity) hR1
    have hαinv : (T.t / (4 * C_pre))⁻¹ = 4 * C_pre * T.t⁻¹ := by field_simp [ht_pos.ne', hC_pos.ne']
    have h12a : 1 + 2 * (T.t / (4 * C_pre))⁻¹ ≤ (1 + 8 * C_pre) * T.t⁻¹ := by
      rw [hαinv]; have : 1 ≤ T.t⁻¹ := (one_le_inv₀ ht_pos).mpr ht1_le; nlinarith
    have hexp_bd : Real.exp (-(T.t / (4 * C_pre) / 2) * (R_buf : ℝ)) ≤ 4 / c_exp ^ 2 * T.t ^ 8 := by
      have harg : c_exp * T.t ^ (-4 : ℝ) ≤ (T.t / (4 * C_pre) / 2) * (R_buf : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hRq (show 0 ≤ T.t / (4 * C_pre) / 2 by positivity)
        have hmul : T.t * T.t ^ (-5 : ℝ) = T.t ^ (-4 : ℝ) := by
          calc T.t * T.t ^ (-5 : ℝ) = T.t ^ (1 : ℝ) * T.t ^ (-5 : ℝ) := by rw [Real.rpow_one]
            _ = T.t ^ ((1 : ℝ) + (-5 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
            _ = T.t ^ (-4 : ℝ) := by norm_num
        have h3 : (T.t / (4 * C_pre) / 2) * ((1 / 4 : ℝ) * T.t ^ (-5 : ℝ)) = c_exp * T.t ^ (-4 : ℝ) := by
          dsimp only [c_exp]; rw [← hmul]; ring
        linarith
      have h0 : (c_exp / 2) * T.t ^ (-4 : ℝ) ≤ Real.exp ((c_exp / 2) * T.t ^ (-4 : ℝ)) := by
        linarith [Real.add_one_le_exp ((c_exp / 2) * T.t ^ (-4 : ℝ))]
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (c_exp / 2) * T.t ^ (-4 : ℝ)) h0 2
      rw [← Real.exp_nat_mul, show (2 : ℕ) * ((c_exp / 2) * T.t ^ (-4 : ℝ)) = c_exp * T.t ^ (-4 : ℝ) by push_cast; ring,
        mul_pow, ← Real.rpow_natCast (T.t ^ (-4 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        show (-4 : ℝ) * ((2 : ℕ) : ℝ) = (-8 : ℝ) by push_cast; norm_num] at h2
      have hinv := inv_anti₀ (by positivity : 0 < (c_exp / 2) ^ 2 * T.t ^ (-8 : ℝ)) h2
      rw [← Real.exp_neg] at hinv
      have hrw : ((c_exp / 2) ^ 2 * T.t ^ (-8 : ℝ))⁻¹ = 4 / c_exp ^ 2 * T.t ^ 8 := by
        rw [mul_inv, show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast, inv_inv]; field_simp [show c_exp ≠ 0 by dsimp only [c_exp]; positivity]; ring
      exact (Real.exp_le_exp.mpr (by linarith)).trans (hinv.trans_eq hrw)
    calc ∑ q ∈ (Finset.univ.map emb)ᶜ, P_full q * ‖T_raw (emb u) q‖ * ‖T_raw (emb p) q‖
        ≤ (P_max * P.C_A ^ 2 * C_pre ^ 2 * T.t⁻¹) * (2 * (46656 * (4 * C_pre * T.t⁻¹) ^ 3 * ((1 + 8 * C_pre) * T.t⁻¹) * (4 / c_exp ^ 2 * T.t ^ 8))) := by
          refine (Finset.sum_le_sum hpt).trans ?_; rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (hsum_2.trans (mul_le_mul_of_nonneg_left (hsh.trans ?_) (by norm_num))) (by positivity)
          have h12a' : 1 + 2 * (4 * C_pre * T.t⁻¹) ≤ (1 + 8 * C_pre) * T.t⁻¹ := hαinv ▸ h12a
          rw [hαinv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h12a' (by positivity)) hexp_bd (Real.exp_pos _).le (by positivity)
      _ = (4 * K_tail / c_exp ^ 2 * T.t ^ 2) * T.t := by dsimp only [K_tail]; field_simp [ht_pos.ne', show c_exp ≠ 0 by dsimp only [c_exp]; positivity]
      _ ≤ 1 * T.t := mul_le_mul_of_nonneg_right (by
          have ht2 : T.t ≤ t2 := le_trans ht_le (le_trans (min_le_left _ _) (min_le_right _ _))
          have hsq := pow_le_pow_left₀ ht_pos.le ht2 2; rw [Real.sq_sqrt (by positivity)] at hsq
          rw [div_mul_eq_mul_div, div_le_one (by positivity : 0 < c_exp ^ 2)]
          have h1 := (le_div_iff₀ (by positivity : 0 < 4 * K_tail)).mp hsq; linarith) ht_pos.le
      _ = T.t := one_mul _
  -- Difference between `PortIdx T` sum using `tilePortT` and full-torus sum using `T_raw`
  have hdiff_sum : ∀ u : PortIdx T,
      ‖(∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q) -
       (∑ q : Torus3D H.L ⊕ Torus3D H.L, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q)‖ ≤
        (4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + 1) * T.t := fun u => by
    rw [show ∑ q : Torus3D H.L ⊕ Torus3D H.L, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q =
        (∑ q ∈ Finset.univ.map emb, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q) +
        (∑ q ∈ (Finset.univ.map emb)ᶜ, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q) from
      (Finset.sum_add_sum_compl _ _).symm]
    rw [Finset.sum_map]; simp_rw [hemb_P]
    have hPfull_nn : ∀ q, 0 ≤ P_full q := fun q => by
      dsimp only [P_full, TrialUpdates.portP, TrialUpdates.pSite]
      by_cases hy : Sum.elim id id q ∈ st.curSt.activeSet
      · simp only [sqrtA', ite_eq_left hy, hpre.hsqA _ hy]
        exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (le_trans P.hcr_pos.le (hpre.hr_bounds _ hy).1) (norm_nonneg _))
      · have hb0 : bFull q = 0 := by cases q with | inl a => exact ite_eq_left hy | inr a => exact ite_eq_left hy
        simp [hb0]
    rw [show (∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q) -
          ((∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (T_raw (emb u) (emb q)) * T_raw (emb p) (emb q)) +
           ∑ q ∈ (Finset.univ.map emb)ᶜ, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q) =
        (∑ q : PortIdx T, (tilePortP T st q : ℂ) * (star (tilePortT T st u q) * tilePortT T st p q -
          star (T_raw (emb u) (emb q)) * T_raw (emb p) (emb q))) -
        ∑ q ∈ (Finset.univ.map emb)ᶜ, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q by
      rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring]
    have hq_norm : ∀ q, ‖(P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q‖ =
        P_full q * ‖T_raw (emb u) q‖ * ‖T_raw (emb p) q‖ := fun q => by
      rw [norm_mul ((P_full q : ℂ) * star (T_raw (emb u) q)) (T_raw (emb p) q),
        norm_mul (P_full q : ℂ) (star (T_raw (emb u) q)), Complex.norm_of_nonneg (hPfull_nn q), norm_star]
    rw [add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun q _ => le_of_eq (hq_norm q)).trans (htail u))))
    let S_diag : Finset (PortIdx T) := Finset.univ.filter fun q => portSite T q = portSite T u ∨ portSite T q = portSite T p
    have hcard_d : (S_diag.card : ℝ) ≤ 4 := by
      have hsub : S_diag ⊆ Finset.univ.filter (fun q => portSite T q = portSite T u) ∪ Finset.univ.filter (fun q => portSite T q = portSite T p) := by
        intro q hq
        rcases (Finset.mem_filter.mp hq).2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (portSite_fiber_card_le_two T _) (portSite_fiber_card_le_two T _)))
    rw [← Finset.sum_subset (Finset.subset_univ S_diag) fun q _ hq => by
      have hne : portSite T u ≠ portSite T q ∧ portSite T p ≠ portSite T q := by
        simp only [S_diag, Finset.mem_filter, Finset.mem_univ, true_and] at hq; push Not at hq; exact ⟨hq.1.symm, hq.2.symm⟩
      have h1 : tilePortT T st u q = T_raw (emb u) (emb q) := sub_eq_zero.mp (by rw [hTdiff]; simp [hne.1])
      have h2 : tilePortT T st p q = T_raw (emb p) (emb q) := sub_eq_zero.mp (by rw [hTdiff]; simp [hne.2])
      simp [h1, h2]]
    calc ‖∑ q ∈ S_diag, (tilePortP T st q : ℂ) * (star (tilePortT T st u q) * tilePortT T st p q -
            star (T_raw (emb u) (emb q)) * T_raw (emb p) (emb q))‖
        ≤ ∑ q ∈ S_diag, ‖(tilePortP T st q : ℂ) * (star (tilePortT T st u q) * tilePortT T st p q -
            star (T_raw (emb u) (emb q)) * T_raw (emb p) (emb q))‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ S_diag, P_max * ((2 * C_pre * P.C_r + P.C_r ^ 2) * T.t) := Finset.sum_le_sum fun q _ => by
          rw [norm_mul, Complex.norm_of_nonneg (tilePrestate_portP_bounds hpre q).2.2.1]
          have hd1 : ‖tilePortT T st u q - T_raw (emb u) (emb q)‖ ≤ P.C_r * Real.sqrt T.t :=
            (hTraw_diff_bd u q).trans (by split_ifs <;> first | exact le_rfl | positivity)
          have hd2 : ‖tilePortT T st p q - T_raw (emb p) (emb q)‖ ≤ P.C_r * Real.sqrt T.t :=
            (hTraw_diff_bd p q).trans (by split_ifs <;> first | exact le_rfl | positivity)
          have hTraw_p : ‖T_raw (emb p) (emb q)‖ ≤ (C_pre + P.C_r) * Real.sqrt T.t := by
            have := norm_sub_le (tilePortT T st p q) (tilePortT T st p q - T_raw (emb p) (emb q)); rw [sub_sub_cancel] at this; linarith [hT_pt p q]
          have hsplit : star (tilePortT T st u q) * tilePortT T st p q - star (T_raw (emb u) (emb q)) * T_raw (emb p) (emb q) =
              star (tilePortT T st u q) * (tilePortT T st p q - T_raw (emb p) (emb q)) +
              star (tilePortT T st u q - T_raw (emb u) (emb q)) * T_raw (emb p) (emb q) := by rw [star_sub]; ring
          rw [hsplit]
          have hbd : ‖star (tilePortT T st u q) * (tilePortT T st p q - T_raw (emb p) (emb q)) +
                star (tilePortT T st u q - T_raw (emb u) (emb q)) * T_raw (emb p) (emb q)‖ ≤ (2 * C_pre * P.C_r + P.C_r ^ 2) * T.t := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_star, norm_star]
            have h1 := mul_le_mul (hT_pt u q) hd2 (norm_nonneg _) (by positivity)
            have h2 := mul_le_mul hd1 hTraw_p (norm_nonneg _) (by positivity)
            have hts := Real.mul_self_sqrt ht_pos.le
            have hsum : C_pre * Real.sqrt T.t * (P.C_r * Real.sqrt T.t) + P.C_r * Real.sqrt T.t * ((C_pre + P.C_r) * Real.sqrt T.t) =
                (2 * C_pre * P.C_r + P.C_r ^ 2) * T.t := by linear_combination (2 * C_pre * P.C_r + P.C_r ^ 2) * hts
            linarith
          exact mul_le_mul (tilePrestate_portP_bounds hpre q).2.2.2.1 hbd (norm_nonneg _) (by positivity)
      _ ≤ 4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) * T.t := by
          rw [Finset.sum_const, nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hcard_d (by positivity)).trans_eq (by ring)
  constructor
  · have hdiag_raw := hraw.1 (emb p); rw [hemb_b, hemb_pi] at hdiag_raw; dsimp only at hdiag_raw
    have hA_eq : sqrtA' (portSite T p) * sqrtA' (portSite T p) = tileSiteA T st (portSite T p) := by simp [sqrtA', hpa, hpre.hsqA _ hpa]
    rw [hA_eq] at hdiag_raw
    have hsum_re : (∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st p q) * tilePortT T st p q).re =
        ∑ q : PortIdx T, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]; rfl
    have hraw_re : (∑ q : Torus3D H.L ⊕ Torus3D H.L, (P_full q : ℂ) * star (T_raw (emb p) q) * T_raw (emb p) q).re =
        Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im := by
      rw [← hdiag_raw, Complex.re_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    rw [← hsum_re, ← hraw_re, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hdiff_sum p)
  · intro u
    have hcross_raw := hraw.2 (emb u) (emb p); rw [hemb_pi, hemb_pi, hemb_b, hemb_b] at hcross_raw
    have hraw_bd : ‖∑ q : Torus3D H.L ⊕ Torus3D H.L, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q‖ ≤
        P.C_A * ‖st.fullG (portSite T u) (portSite T p)‖ := by
      rw [hcross_raw]
      by_cases hu : portSite T u ∈ st.curSt.activeSet
      · rw [norm_mul, norm_mul, norm_mul,
          Complex.norm_of_nonneg (mul_nonneg (TrialUpdates.qrt_nonneg _) (TrialUpdates.qrt_nonneg _)),
          norm_star, Complex.norm_real, Real.norm_eq_abs]
        dsimp only [sqrtA']; rw [ite_eq_left hu, ite_eq_left hpa]
        have hq1 : ∀ x : PortIdx T, TrialUpdates.qrt (tilePortMass2 T st x) ≤ 1 := fun x => by
          unfold TrialUpdates.qrt
          calc Real.sqrt (Real.sqrt (tilePortMass2 T st x)) ≤ Real.sqrt (Real.sqrt 1) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre x).2.1)
            _ = 1 := by simp
        have h12 : TrialUpdates.qrt (tilePortMass2 T st u) * TrialUpdates.qrt (tilePortMass2 T st p) ≤ 1 :=
          (mul_le_mul (hq1 u) (hq1 p) (TrialUpdates.qrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hAA : ‖st.sqrtA (portSite T u)‖ * ‖st.sqrtA (portSite T p)‖ ≤ P.C_A := by
          simpa [Real.mul_self_sqrt hCA.le] using mul_le_mul (hsqA_le _ hu) (hsqA_le _ hpa) (norm_nonneg _) (Real.sqrt_nonneg _)
        have h1 : TrialUpdates.qrt (tilePortMass2 T st u) * TrialUpdates.qrt (tilePortMass2 T st p) *
            ‖st.sqrtA (portSite T u)‖ * ‖st.sqrtA (portSite T p)‖ ≤ P.C_A := by
          rw [mul_assoc (TrialUpdates.qrt (tilePortMass2 T st u) * TrialUpdates.qrt (tilePortMass2 T st p))]
          exact (mul_le_mul h12 hAA (by positivity) zero_le_one).trans_eq (one_mul _)
        exact mul_le_mul h1 (Complex.abs_im_le_norm (st.fullG (portSite T u) (portSite T p))) (abs_nonneg _) hCA.le
      · have h0 : tilePortMass2 T st u = 0 := by simp [tilePortMass2, hu]
        rw [h0, show TrialUpdates.qrt 0 = 0 by simp [TrialUpdates.qrt], zero_mul, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul, norm_zero]
        positivity
    have hsp : ∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q =
        ((∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q) -
          (∑ q : Torus3D H.L ⊕ Torus3D H.L, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q)) +
        ∑ q : Torus3D H.L ⊕ Torus3D H.L, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q := by ring
    rw [hsp]
    have htri := norm_add_le
      ((∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q) -
        (∑ q : Torus3D H.L ⊕ Torus3D H.L, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q))
      (∑ q : Torus3D H.L ⊕ Torus3D H.L, (P_full q : ℂ) * star (T_raw (emb u) q) * T_raw (emb p) q)
    linarith [hdiff_sum u]

/-- Local Port Ward Identities on `PortIdx T`. -/
theorem tilePrestate_port_ward_local (P : ScaleParams) (C_pre : ℝ) (hC_pre : 1 ≤ C_pre) :
    ∃ (C_ward C_cross t_ward : ℝ), 0 < C_ward ∧ 0 < C_cross ∧ 0 < t_ward ∧ t_ward ≤ 1 / 2 ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T},
        TilePrestateCond P H T A_pass C_pre st → T.t ≤ t_ward →
        ∀ p : PortIdx T, 0 < tilePortMass2 T st p →
          (∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) →
          (|(∑ q ∈ Finset.univ.erase p, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q) - tilePortP T st p| ≤ C_ward * T.t ^ Freedman.aStarPar) ∧
          (∀ (u : PortIdx T) (V_del : Finset (PortIdx T)),
            ‖∑ q ∈ Finset.univ \ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ ≤
              C_cross * (‖st.fullG (portSite T u) (portSite T p)‖ + ((V_del.card : ℝ) + 1) * T.t)) := by
  have hC_pos := lt_of_lt_of_le zero_lt_one hC_pre; have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let P_max : ℝ := P.C_r / P.c_A; have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  let C_d : ℝ := 4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + P_max * C_pre ^ 2
  have hCd_pos : 0 < C_d := by positivity
  let C_ward : ℝ := C_pre + P.C_r ^ 2 * P_max + C_d + 1
  let C_cross : ℝ := P.C_A + C_d + 1
  let K_tail : ℝ := 2 * P_max * P.C_A ^ 2 * C_pre ^ 2 * 46656 * (4 * C_pre) ^ 3 * (1 + 8 * C_pre)
  have hKt : 0 < K_tail := by positivity
  let t1 : ℝ := (1 / (8 * C_pre)) ^ (1 / 3.97 : ℝ)
  let c_exp : ℝ := 1 / (32 * C_pre); have hcexp_pos : 0 < c_exp := by positivity
  let t2 : ℝ := Real.sqrt (c_exp ^ 2 / (4 * K_tail))
  let t_ward : ℝ := min (min t1 t2) (1 / 2)
  refine ⟨C_ward, C_cross, t_ward, by positivity, by positivity, lt_min (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))) (by norm_num), min_le_right _ _, ?_⟩
  intro H s l T A_pass st hpre ht_le p hp_pos hbuf
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _); have ht1_le : T.t ≤ 1 := by linarith
  have ht_pos := T.t_pos; have hpa := (tilePrestate_portP_bounds hpre p).2.2.2.2 hp_pos |>.2
  obtain ⟨hdiag_diff, hcross_full⟩ := tilePrestate_port_ward_raw_diff hC_pre hpre ht_le p hp_pos hbuf
  constructor
  · have hta : T.t ≤ T.t ^ Freedman.aStarPar := by
      conv_lhs => rw [← Real.rpow_one T.t]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1_le (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    have h2 : |Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im - tilePortP T st p| ≤
        (C_pre + P.C_r ^ 2 * P_max) * T.t ^ Freedman.aStarPar := by
      unfold tilePortP TrialUpdates.portP; rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq1 : Real.sqrt (tilePortMass2 T st p) ≤ 1 := by simpa using Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre p).2.1
      have hsite : |‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im -
          TrialUpdates.pSite (st.curSt.site (portSite T p)).rExact (tileSiteA T st (portSite T p))| ≤ (C_pre + P.C_r ^ 2 * P_max) * T.t ^ Freedman.aStarPar := by
        by_cases hc : (st.curSt.site (portSite T p)).kind = .coupled
        · have hAne : Replay.A_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t) (st.curSt.site (portSite T p)).rExact ≠ 0 := by
            intro h0; have := (hpre.hA_bounds _ hpa).1; simp [tileSiteA, hc, h0] at this; linarith [P.hcA_pos]
          have hnc := TrialUpdates.norm_A_im_G_sub_p_le_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t)
            (st.curSt.site (portSite T p)).rExact (st.fullG (portSite T p) (portSite T p)) hAne
          have hU : ‖Replay.U_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t) (st.curSt.site (portSite T p)).rExact (st.fullG (portSite T p) (portSite T p))‖ ≤ C_pre * T.t ^ Freedman.aStarPar := by
            simpa [tileDiagU, hc] using hpre.hU_cap _ hpa
          have hpm1 : |st.portMass (portSite T p) * T.t| ≤ T.t := by
            rw [abs_of_nonneg (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act _ hpa).1) ht_pos.le)]; nlinarith [(hpre.hpm_act _ hpa).2]
          have hr2 : ‖(st.curSt.site (portSite T p)).rExact‖ ^ 2 ≤ P.C_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpre.hr_bounds _ hpa).2 2
          have hpbd : |TrialUpdates.pSite (st.curSt.site (portSite T p)).rExact (Replay.A_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t) (st.curSt.site (portSite T p)).rExact)| ≤ P_max := by
            unfold TrialUpdates.pSite; rw [abs_of_nonneg (div_nonneg (le_trans P.hcr_pos.le (hpre.hr_bounds _ hpa).1) (norm_nonneg _))]
            exact div_le_div₀ hCr.le (le_trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) (hpre.hr_bounds _ hpa).2) P.hcA_pos (by simpa [tileSiteA, hc] using (hpre.hA_bounds _ hpa).1)
          have h2nd : |st.portMass (portSite T p) * T.t| * ‖(st.curSt.site (portSite T p)).rExact‖ ^ 2 *
              |TrialUpdates.pSite (st.curSt.site (portSite T p)).rExact (Replay.A_coupled (st.curSt.site (portSite T p)).a (st.portMass (portSite T p) * T.t) (st.curSt.site (portSite T p)).rExact)| ≤
              P.C_r ^ 2 * P_max * T.t ^ Freedman.aStarPar := by
            have := mul_le_mul (mul_le_mul hpm1 hr2 (sq_nonneg _) ht_pos.le) hpbd (abs_nonneg _) (by positivity)
            nlinarith [hta, show 0 ≤ P.C_r ^ 2 * P_max by positivity]
          simpa [tileSiteA, hc] using hnc.trans (by linarith)
        · have haux : (st.curSt.site (portSite T p)).kind = .auxiliary := by
            have hnt : (st.curSt.site (portSite T p)).kind ≠ .terminal := (Finset.mem_filter.mp hpa).2
            cases hk : (st.curSt.site (portSite T p)).kind with | terminal => exact absurd hk hnt | coupled => exact absurd hk hc | auxiliary => rfl
          have hell := lt_of_lt_of_le P.hcA_pos (hpre.hell_bounds _ hpa haux).1
          have hna := TrialUpdates.norm_A_im_G_sub_p_le_aux hell (st.curSt.site (portSite T p)).rExact (st.fullG (portSite T p) (portSite T p))
          have hU : ‖Replay.U_aux (st.curSt.site (portSite T p)).ℓ (st.curSt.site (portSite T p)).rExact (st.fullG (portSite T p) (portSite T p))‖ ≤ C_pre * T.t ^ Freedman.aStarPar := by
            simpa [tileDiagU, hc] using hpre.hU_cap _ hpa
          simp only [tileSiteA, hc, ↓reduceIte, Complex.norm_of_nonneg hell.le]
          exact hna.trans (by linarith [show 0 ≤ P.C_r ^ 2 * P_max * T.t ^ Freedman.aStarPar by positivity])
      exact (mul_le_mul hsq1 hsite (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h3 : |tilePortP T st p * TrialUpdates.entryF (tilePortT T st) p p| ≤ P_max * C_pre ^ 2 * T.t := by
      have hF_nn : 0 ≤ TrialUpdates.entryF (tilePortT T st) p p := sq_nonneg _
      rw [abs_of_nonneg (mul_nonneg (tilePrestate_portP_bounds hpre p).2.2.1 hF_nn)]
      exact (mul_le_mul (tilePrestate_portP_bounds hpre p).2.2.2.1 ((tilePrestate_portT_entry_row_fourth hpre ht1_le).1 p p) hF_nn (by positivity)).trans_eq (by ring)
    have hsplit : (∑ q ∈ Finset.univ.erase p, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q) - tilePortP T st p =
        ((∑ q : PortIdx T, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q) -
          Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im) +
        (Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im - tilePortP T st p) -
        tilePortP T st p * TrialUpdates.entryF (tilePortT T st) p p := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]; ring
    rw [hsplit]
    set X1 : ℝ := (∑ q : PortIdx T, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p q) -
      Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im
    set X2 : ℝ := Real.sqrt (tilePortMass2 T st p) * ‖tileSiteA T st (portSite T p)‖ * (st.fullG (portSite T p) (portSite T p)).im - tilePortP T st p
    set X3 : ℝ := tilePortP T st p * TrialUpdates.entryF (tilePortT T st) p p
    have htri : |X1 + X2 - X3| ≤ |X1| + |X2| + |X3| := (abs_sub (X1 + X2) X3).trans (add_le_add (abs_add_le X1 X2) le_rfl)
    have h1a : |X1| ≤ (4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + 1) * T.t ^ Freedman.aStarPar :=
      hdiag_diff.trans (mul_le_mul_of_nonneg_left hta (by positivity))
    have h3a : |X3| ≤ P_max * C_pre ^ 2 * T.t ^ Freedman.aStarPar :=
      h3.trans (mul_le_mul_of_nonneg_left hta (by positivity))
    dsimp only [C_ward, C_d]; linarith
  · intro u V_del
    have hT_pt : ∀ a b : PortIdx T, ‖tilePortT T st a b‖ ≤ C_pre * Real.sqrt T.t := fun a b => by
      have hF := (tilePrestate_portT_entry_row_fourth hpre ht1_le).1 a b
      rw [TrialUpdates.entryF] at hF
      exact (Real.le_sqrt_of_sq_le hF).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
    have hV_bd : ‖∑ q ∈ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ ≤
        (P_max * C_pre ^ 2) * (V_del.card : ℝ) * T.t := by
      calc ‖∑ q ∈ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖
          ≤ ∑ q ∈ V_del, ‖(tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ := norm_sum_le _ _
        _ ≤ ∑ _q ∈ V_del, P_max * C_pre ^ 2 * T.t := Finset.sum_le_sum fun q _ => by
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg (tilePrestate_portP_bounds hpre q).2.2.1, norm_star]
            have h12 := mul_le_mul (hT_pt u q) (hT_pt p q) (norm_nonneg _) (by positivity)
            have h12' : ‖tilePortT T st u q‖ * ‖tilePortT T st p q‖ ≤ C_pre ^ 2 * T.t :=
              h12.trans_eq (by linear_combination C_pre ^ 2 * Real.mul_self_sqrt ht_pos.le)
            rw [mul_assoc]
            exact (mul_le_mul (tilePrestate_portP_bounds hpre q).2.2.2.1 h12' (by positivity) (by positivity)).trans_eq (by ring)
        _ = (P_max * C_pre ^ 2) * (V_del.card : ℝ) * T.t := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsp : ∑ q ∈ Finset.univ \ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q =
        (∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q) -
        ∑ q ∈ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q := by
      have hs := Finset.sum_sdiff (Finset.subset_univ V_del) (f := fun q => (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q)
      linear_combination hs
    rw [hsp]
    have htri := norm_sub_le (∑ q : PortIdx T, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q)
      (∑ q ∈ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q)
    have hCf := hcross_full u
    have hC1 : P.C_A ≤ C_cross := by dsimp only [C_cross]; linarith
    have hC2 : P_max * C_pre ^ 2 ≤ C_cross := by dsimp only [C_cross, C_d]; linarith [show 0 ≤ 4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) by positivity]
    have hC3 : 4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + 1 ≤ C_cross := by dsimp only [C_cross, C_d]; linarith [show 0 ≤ P_max * C_pre ^ 2 by positivity]
    calc _ ≤ (P.C_A * ‖st.fullG (portSite T u) (portSite T p)‖ + (4 * P_max * (2 * C_pre * P.C_r + P.C_r ^ 2) + 1) * T.t) +
            (P_max * C_pre ^ 2) * ((V_del.card : ℝ) * T.t) := by linarith
      _ ≤ (C_cross * ‖st.fullG (portSite T u) (portSite T p)‖ + C_cross * T.t) + C_cross * ((V_del.card : ℝ) * T.t) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)) (mul_le_mul_of_nonneg_right hC3 ht_pos.le))
            (mul_le_mul_of_nonneg_right hC2 (mul_nonneg (Nat.cast_nonneg _) ht_pos.le))
      _ = C_cross * (‖st.fullG (portSite T u) (portSite T p)‖ + ((V_del.card : ℝ) + 1) * T.t) := by ring

/-- Weighted Gram Operator Norm Bound on `PortIdx T`:
both `diag(T_{:p}) * T` and `diag(T_{:p}) * star(T)` have operator norm `≤ C_8 * T.t ^ ((δ/2 + η)/2)`. -/
theorem tilePrestate_portT_weighted_gram_opNormLe (P : ScaleParams) (C_pre : ℝ) (hC_pre : 1 ≤ C_pre) :
    ∃ C_8 : ℝ, 0 < C_8 ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T},
        TilePrestateCond P H T A_pass C_pre st → T.t ≤ 1 →
        ∀ p : PortIdx T,
          Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st)
            (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ∧
          Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * (tilePortT T st).map (starRingEnd ℂ))
            (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) := by
  have hC_pos := lt_of_lt_of_le zero_lt_one hC_pre; have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let C_T_full : ℝ := Real.sqrt (P.C_A / (P.q * P.c_r))
  let C_H_full : ℝ := C_pre + C_pre ^ 4
  let C_col_full : ℝ := 2 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
  let C_f_full : ℝ := C_pre ^ 2
  let C_W_full : ℝ := C_pre + P.C_r
  let C_A_gram : ℝ := Real.sqrt (C_W_full ^ 2 * (C_col_full * 27 * C_f_full + C_H_full ^ 2))
  let C_right : ℝ := Real.sqrt (P.C_A / (P.q * P.c_r))
  let C_8 : ℝ := 2 * (C_T_full + Real.sqrt C_A_gram) * C_right + 2 * C_pre * P.C_r
  refine ⟨C_8, by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity, ?_⟩
  intro H s l T A_pass st hpre ht1 p
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  obtain ⟨hH₀, hAG, hGA, hd_nn, hda⟩ := tilePrestate_physOp_decomp hpre
  have hcontr := Traces.dissipative_contraction hH₀ st.curSt.E hd_nn hAG hGA
  have hsqA_bd : ∀ i ∈ st.curSt.activeSet, ‖st.sqrtA i‖ ^ 2 ≤ P.C_A := fun i hi => by
    have hsq := congrArg norm (hpre.hsqA i hi); rw [norm_mul, ← sq] at hsq; exact hsq ▸ (hpre.hA_bounds i hi).2
  -- Full-torus Ward-weighted matrix `T_full i j = 1_{i,j ∈ active} √t sqrtA_i G_{ij} √(portMass_j Im r_j)`
  let T_full : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := fun i j =>
    if i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet then
      (Real.sqrt T.t : ℂ) * st.sqrtA i * st.fullG i j * (Real.sqrt (st.portMass j * (st.curSt.site j).rExact.im) : ℂ)
    else 0
  have hTfull_op : Traces.OpNormLe T_full (C_T_full / Real.sqrt T.t) := by
    let d : Torus3D H.L → ℂ := fun x => if x ∈ st.curSt.activeSet then ((st.portMass x * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact else 0
    let W : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := Matrix.diagonal fun i => (Real.sqrt (d i).im : ℂ)
    let L_diag : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := Matrix.diagonal fun i =>
      if i ∈ st.curSt.activeSet then st.sqrtA i / (Real.sqrt (st.portMass i * (st.curSt.site i).rExact.im) : ℂ) else 0
    have hfac : T_full = ((Real.sqrt T.t)⁻¹ : ℂ) • (L_diag * (W * st.fullG * W)) := by
      ext i j; simp only [T_full, L_diag, W, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
      by_cases hi : i ∈ st.curSt.activeSet
      · by_cases hj : j ∈ st.curSt.activeSet
        · simp only [hi, hj, and_self, ↓reduceIte]
          have hdi : (d i).im = st.portMass i * (st.curSt.site i).rExact.im * T.t := by rw [(hda i hi).2]; ring
          have hdj : (d j).im = st.portMass j * (st.curSt.site j).rExact.im * T.t := by rw [(hda j hj).2]; ring
          have hpi : 0 < st.portMass i * (st.curSt.site i).rExact.im := mul_pos (lt_of_lt_of_le P.hq0 (hpre.hpm_act i hi).1) (lt_of_lt_of_le P.hcr_pos (hpre.hr_bounds i hi).1)
          have hpj : 0 ≤ st.portMass j * (st.curSt.site j).rExact.im := (mul_pos (lt_of_lt_of_le P.hq0 (hpre.hpm_act j hj).1) (lt_of_lt_of_le P.hcr_pos (hpre.hr_bounds j hj).1)).le
          rw [hdi, hdj, Real.sqrt_mul hpi.le, Real.sqrt_mul hpj]
          have hne : (Real.sqrt (st.portMass i * (st.curSt.site i).rExact.im) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi).ne'
          have htn : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqt.ne'
          push_cast; field_simp [hne, htn]
        · have hdj : (d j).im = 0 := by simp [d, hj]
          simp [hi, hj, hdj]
      · simp [hi]
    have hL_op : Traces.OpNormLe L_diag C_T_full := Traces.opNormLe_diagonal _ (Real.sqrt_nonneg _) fun i => by
      split_ifs with hi
      · rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_div (sq_nonneg _)]
        have h1 : P.q * P.c_r ≤ st.portMass i * (st.curSt.site i).rExact.im := mul_le_mul (hpre.hpm_act i hi).1 (hpre.hr_bounds i hi).1 P.hcr_pos.le (le_trans P.hq0.le (hpre.hpm_act i hi).1)
        exact Real.sqrt_le_sqrt (div_le_div₀ hCA.le (hsqA_bd i hi) (mul_pos P.hq0 P.hcr_pos) h1)
      · rw [norm_zero]; exact Real.sqrt_nonneg _
    rw [hfac]
    have hsm := Traces.opNormLe_smul ((Real.sqrt T.t : ℂ)⁻¹) (Traces.opNormLe_mul hL_op hcontr)
    rw [mul_one, norm_inv, Complex.norm_of_nonneg hsqt.le, inv_mul_eq_div] at hsm; exact hsm
  have hTfull_gram : ∀ i j : Torus3D H.L, ‖(T_full * T_fullᴴ) i j‖ ≤ C_W_full * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := fun i j => by
    by_cases hij_a : i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet
    · have hmul : (T_full * T_fullᴴ) i j = st.sqrtA i * star (st.sqrtA j) * ((st.fullG i j).im : ℂ) := by
        rw [Matrix.mul_apply, (TrialUpdates.ward_complex_symm_entry_eq hH₀ st.curSt.E hpre.hGsym hAG hGA i j).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ st.curSt.activeSet
        · have hd_im := (hda k hk).2
          simp only [hk, ↓reduceIte] at hd_im
          have hT_ik : T_full i k = (Real.sqrt T.t : ℂ) * st.sqrtA i * st.fullG i k * (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) := by
            simp [T_full, hij_a.1, hk]
          have hT_jk : T_fullᴴ k j = (Real.sqrt T.t : ℂ) * star (st.sqrtA j) * star (st.fullG j k) * (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) := by
            rw [Matrix.conjTranspose_apply]
            have hjk : T_full j k = (Real.sqrt T.t : ℂ) * st.sqrtA j * st.fullG j k * (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) := by
              simp [T_full, hij_a.2, hk]
            rw [hjk]; simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
          rw [hT_ik, hT_jk]; simp only [hk, ↓reduceIte]; rw [hd_im]
          have hts : (Real.sqrt T.t : ℂ) * (Real.sqrt T.t : ℂ) = (T.t : ℂ) := by exact_mod_cast Real.mul_self_sqrt ht_pos.le
          have hpk : (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) * (Real.sqrt (st.portMass k * (st.curSt.site k).rExact.im) : ℂ) =
              ((st.portMass k : ℝ) : ℂ) * (((st.curSt.site k).rExact.im : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act k hk).1) (le_trans P.hcr_pos.le (hpre.hr_bounds k hk).1))]
          push_cast
          linear_combination st.sqrtA i * star (st.sqrtA j) * st.fullG i k * star (st.fullG j k) * (st.portMass k * (st.curSt.site k).rExact.im : ℂ) * hts +
            st.sqrtA i * star (st.sqrtA j) * st.fullG i k * star (st.fullG j k) * (Real.sqrt T.t : ℂ) ^ 2 * hpk
        · simp [T_full, hk]
      rw [hmul, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      have hG_le : ‖st.sqrtA i‖ * ‖st.sqrtA j‖ * |(st.fullG i j).im| ≤ ‖st.sqrtA i * st.fullG i j * st.sqrtA j‖ := by
        rw [norm_mul, norm_mul]; have := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (st.fullG i j)) (mul_nonneg (norm_nonneg (st.sqrtA i)) (norm_nonneg (st.sqrtA j))); linarith
      have hW_le : ‖st.sqrtA i * st.fullG i j * st.sqrtA j‖ ≤ C_W_full * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by
        have hW := hpre.hW_decay i hij_a.1 j hij_a.2
        have hW_bd : ‖tilePhysW T st i j‖ ≤ C_pre * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by
          unfold torusSpatialWeight TrialConc.spatialWeight at hW
          rw [Real.rpow_neg (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i j)]), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i j)]) _)]
          linarith
        by_cases heq : i = j
        · subst heq; simp only [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self, Nat.cast_zero, add_zero, Real.one_rpow, mul_one] at hW_bd ⊢
          have hAG : st.sqrtA i * st.fullG i i * st.sqrtA i = tilePhysW T st i i + if (st.curSt.site i).kind = .coupled then (st.curSt.site i).rExact else 0 := by
            simp only [tilePhysW, TrialUpdates.physW, true_and, decide_eq_true_eq]; split_ifs <;> ring
          rw [hAG]; refine (norm_add_le _ _).trans (add_le_add hW_bd ?_)
          by_cases hc : (st.curSt.site i).kind = .coupled
          · rw [ite_eq_left hc]; exact (hpre.hr_bounds i hij_a.1).2
          · rw [ite_eq_right hc, norm_zero]; exact hCr.le
        · have hAG : st.sqrtA i * st.fullG i j * st.sqrtA j = tilePhysW T st i j := by simp [tilePhysW, TrialUpdates.physW, heq]
          rw [hAG]; exact hW_bd.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_W_full]; linarith) (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i j)]) _))
      exact hG_le.trans hW_le
    · have h0 : (T_full * T_fullᴴ) i j = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
          by_cases hi : i ∈ st.curSt.activeSet
          · have hj : j ∉ st.curSt.activeSet := fun h => hij_a ⟨hi, h⟩
            rw [Matrix.conjTranspose_apply]; simp [T_full, hj]
          · simp [T_full, hi]
      rw [h0, norm_zero]; positivity
  -- Apply `TrialUpdates.weighted_gram_diag_opNormLe` to `T_full` with `w_site i = tilePhysH T st i (portSite T p)`!
  let w_site : Torus3D H.L → ℂ := fun i => tilePhysH T st i (portSite T p)
  have hbase := tilePrestate_portT_entry_row_fourth hpre ht1
  have hw4 : ∑ i : Torus3D H.L, ‖w_site i‖ ^ 4 ≤ C_H_full * T.t ^ (1 + Freedman.deltaPar) := by
    by_cases ha : portSite T p ∈ st.curSt.activeSet
    · have hsym : ∀ i, w_site i = tilePhysH T st (portSite T p) i := fun i => by
        dsimp only [w_site]; have hG : st.fullG i (portSite T p) = st.fullG (portSite T p) i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym (portSite T p)) i
        simp only [tilePhysH, tilePhysW, TrialUpdates.physW]
        by_cases hi : i ∈ st.curSt.activeSet
        · by_cases heq : i = portSite T p
          · subst heq; simp [hi]
          · simp only [hi, ha, and_self, ↓reduceIte, heq, Ne.symm heq, false_and, sub_zero, hG]; ring
        · simp [hi]
      simp_rw [hsym]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (portSite T p))]
      have hoff : ∑ i ∈ Finset.univ.erase (portSite T p), ‖tilePhysH T st (portSite T p) i‖ ^ 4 = TrialUpdates.rowFourthSumH (tilePhysH T st) (portSite T p) := by
        unfold TrialUpdates.rowFourthSumH TrialUpdates.offDiagF; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (portSite T p))]
        simp only [ite_true, zero_pow two_ne_zero, zero_add]; exact Finset.sum_congr rfl fun i hi => by simp [Ne.symm (Finset.mem_erase.mp hi).1]; ring
      have hdiag : ‖tilePhysH T st (portSite T p) (portSite T p)‖ ^ 4 ≤ C_pre ^ 4 * T.t ^ (1 + Freedman.deltaPar) := by
        have hW : ‖tilePhysW T st (portSite T p) (portSite T p)‖ ≤ C_pre := by
          have hw := hpre.hW_decay _ ha _ ha
          have hself : torusSpatialWeight H.L (portSite T p) (portSite T p) = 1 := by
            unfold torusSpatialWeight
            exact TrialConc.spatialWeight_self (fun a => by simp [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self]) _
          rwa [hself, one_mul] at hw
        have h1 : ‖tilePhysH T st (portSite T p) (portSite T p)‖ ^ 4 ≤ C_pre ^ 4 * T.t ^ 2 := by
          simp only [tilePhysH, ha, and_self, ↓reduceIte, norm_mul, Complex.norm_of_nonneg hsqt.le, mul_pow]
          have ht2 : Real.sqrt T.t ^ 4 = T.t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht_pos.le]
          rw [ht2, mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hW 4) (sq_nonneg _)
        have h2 : T.t ^ 2 ≤ T.t ^ (1 + Freedman.deltaPar) := by rw [← Real.rpow_natCast T.t 2]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar; norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hHc := hpre.hH_cap (portSite T p) ha; unfold TileConfig.Hscale at hHc
      rw [hoff]; dsimp only [C_H_full]; linarith
    · simp [w_site, tilePhysH, ha]; positivity
  have hw2 : ∑ i : Torus3D H.L, ‖w_site i‖ ^ 2 ≤ C_col_full := by
    have hsym : ∀ i, ‖w_site i‖ ^ 2 = ‖tilePhysH T st (portSite T p) i‖ ^ 2 := fun i => by
      dsimp only [w_site]; have hG : st.fullG i (portSite T p) = st.fullG (portSite T p) i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym (portSite T p)) i
      simp only [tilePhysH, tilePhysW, TrialUpdates.physW]
      by_cases hi : i ∈ st.curSt.activeSet
      · by_cases ha : portSite T p ∈ st.curSt.activeSet
        · by_cases heq : i = portSite T p
          · subst heq; simp [hi]
          · simp only [hi, ha, and_self, ↓reduceIte, heq, Ne.symm heq, false_and, sub_zero, hG]; congr 1; ring
        · simp [ha]
      · simp [hi]
    simp_rw [hsym]; exact (hbase.2.1 (portSite T p)).trans_eq (by dsimp only [C_col_full]; ring)
  have hwmax : ∀ i : Torus3D H.L, ‖w_site i‖ ^ 2 ≤ C_f_full * T.t := fun i => by
    dsimp only [w_site, tilePhysH]; split_ifs with h
    · rw [norm_mul, Complex.norm_of_nonneg hsqt.le, mul_pow, Real.sq_sqrt ht_pos.le, mul_comm]
      have hw1 : ‖tilePhysW T st i (portSite T p)‖ ≤ C_pre := by
        have := hpre.hW_decay i h.1 (portSite T p) h.2
        have hge1 : (1 : ℝ) ≤ torusSpatialWeight H.L i (portSite T p) := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (ResetGeom.torusLinfDist H.L i (portSite T p))]) (by unfold Freedman.betaPar; norm_num)
        nlinarith [norm_nonneg (tilePhysW T st i (portSite T p))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw1 2) ht_pos.le
    · simp; positivity
  have hball : ∀ i : Torus3D H.L, ((Finset.univ.filter (fun j : Torus3D H.L => (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)))).card : ℝ) ≤ 27 * T.t ^ (-(3 / 10 : ℝ)) := fun i => by
    let R := Nat.floor (T.t ^ (-(1 / 10 : ℝ)))
    have hge1 : (1 : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg ht_pos.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos ht_pos _)).mpr (Real.rpow_le_one ht_pos.le ht1 (by norm_num))
    have hsub : Finset.univ.filter (fun j : Torus3D H.L => (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ))) ⊆
        Finset.univ.filter (fun j : Torus3D H.L => ResetGeom.torusLinfDist H.L i j ≤ R) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor (Finset.mem_filter.mp hj).2⟩
    have hcard : ((Finset.univ.filter (fun j : Torus3D H.L => (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)))).card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 3 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (card_torusLinfBall_le H.L i R)
    have hRle : (R : ℝ) ≤ T.t ^ (-(1 / 10 : ℝ)) := Nat.floor_le (by positivity)
    have h3 : (2 * (R : ℝ) + 1) ^ 3 ≤ (3 * T.t ^ (-(1 / 10 : ℝ))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-(1 / 10 : ℝ))) 3, ← Real.rpow_mul ht_pos.le] at h3
    rw [show (3 : ℝ) ^ 3 = 27 by norm_num, show -(1 / 10 : ℝ) * ((3 : ℕ) : ℝ) = -(3 / 10 : ℝ) by push_cast; ring] at h3
    exact hcard.trans h3
  have hgram_full := TrialUpdates.weighted_gram_diag_opNormLe T_full w_site (fun i j => (ResetGeom.torusLinfDist H.L i j : ℝ))
    (η := Freedman.etaPar) ht_pos ht1 (by unfold Freedman.betaPar; norm_num) (le_of_lt TrialUpdates.trial_gram_exponent_margins.1)
    (by unfold Freedman.deltaPar Freedman.etaPar; norm_num) (by positivity) (by positivity) (by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity)
    (by positivity) (by positivity) (by norm_num) hTfull_op hw4 hw2 hwmax (fun _ _ => Nat.cast_nonneg _) hTfull_gram hball
  -- Lift `OpNormLe (diag(w_site) * T_full)` to `diag(T_{:p}) * tilePortT` AND its conjugate!
  let M_port : Matrix (PortIdx T) (PortIdx T) ℂ :=
    Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st
  have hC8_nn : 0 ≤ C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) := by
    have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have h_unconj : Traces.OpNormLe M_port
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) := by
    refine ⟨hC8_nn, fun u => ?_⟩
    let d_right : Torus3D H.L → ℂ := fun j =>
      if j ∈ st.curSt.activeSet then st.sqrtA j / (Real.sqrt (st.portMass j * (st.curSt.site j).rExact.im) : ℂ) else 0
    have hd_right_bd : ∀ j, ‖d_right j‖ ≤ C_right := fun j => by
      dsimp only [d_right]; split_ifs with hj
      · rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_div (sq_nonneg _)]
        exact Real.sqrt_le_sqrt (div_le_div₀ hCA.le (hsqA_bd j hj) (mul_pos P.hq0 P.hcr_pos)
          (mul_le_mul (hpre.hpm_act j hj).1 (hpre.hr_bounds j hj).1 P.hcr_pos.le (le_trans P.hq0.le (hpre.hpm_act j hj).1)))
      · rw [norm_zero]; exact Real.sqrt_nonneg _
    let u_push : Torus3D H.L → ℂ := fun j => if hj : j ∈ T.Q_0 then
      (TrialUpdates.qrt (tilePortMass2 T st (resPortOf T j hj)) : ℂ) * u (resPortOf T j hj) +
      (TrialUpdates.qrt (tilePortMass2 T st (bitPortOf T j hj)) : ℂ) * u (bitPortOf T j hj) else 0
    have hq1 : ∀ q : PortIdx T, TrialUpdates.qrt (tilePortMass2 T st q) ^ 2 ≤ 1 := fun q => by
      rw [TrialUpdates.qrt_sq]; simpa using Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre q).2.1
    have hq1_lin : ∀ q : PortIdx T, TrialUpdates.qrt (tilePortMass2 T st q) ≤ 1 := fun q => by
      have hsq := hq1 q; nlinarith [TrialUpdates.qrt_nonneg (tilePortMass2 T st q)]
    have hpush_sq : Traces.vecNormSq u_push ≤ 2 * Traces.vecNormSq u := by
      unfold Traces.vecNormSq; rw [← Finset.sum_subset (Finset.subset_univ T.Q_0) (fun _ _ hj => by simp [u_push, hj]), ← Finset.sum_coe_sort, portSite_sum_eq_sum_res_add_bit, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_; simp only [u_push, x.2, ↓reduceDIte]
      have h2 := (TrialConc.norm_add_sq_and_pow_four_le
        ((TrialUpdates.qrt (tilePortMass2 T st (resPortOf T x.1 x.2)) : ℂ) * u (resPortOf T x.1 x.2))
        ((TrialUpdates.qrt (tilePortMass2 T st (bitPortOf T x.1 x.2)) : ℂ) * u (bitPortOf T x.1 x.2))).1
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (TrialUpdates.qrt_nonneg _), Complex.norm_of_nonneg (TrialUpdates.qrt_nonneg _), mul_pow, mul_pow] at h2
      nlinarith [hq1 (resPortOf T x.1 x.2), hq1 (bitPortOf T x.1 x.2), sq_nonneg ‖u (resPortOf T x.1 x.2)‖, sq_nonneg ‖u (bitPortOf T x.1 x.2)‖]
    have hpush_n : Traces.vecNorm u_push ≤ Real.sqrt 2 * Traces.vecNorm u := by
      rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hpush_sq
    let y1 : Torus3D H.L → ℂ := (Matrix.diagonal w_site * T_full) *ᵥ (fun j => d_right j * u_push j)
    let y2 : Torus3D H.L → ℂ := fun i =>
      if i ∈ st.curSt.activeSet ∧ (st.curSt.site i).kind = .coupled then
        w_site i * (-((Real.sqrt T.t : ℂ) * (st.curSt.site i).rExact) * u_push i) else 0
    have hphys_decomp : ∀ x j : Torus3D H.L,
        tilePhysH T st x j = T_full x j * d_right j +
          (if x = j ∧ x ∈ st.curSt.activeSet ∧ (st.curSt.site x).kind = .coupled then
            -((Real.sqrt T.t : ℂ) * (st.curSt.site x).rExact) else 0) := fun x j => by
      by_cases hx : x ∈ st.curSt.activeSet
      · by_cases hj : j ∈ st.curSt.activeSet
        · have hpj : 0 < st.portMass j * (st.curSt.site j).rExact.im :=
            mul_pos (lt_of_lt_of_le P.hq0 (hpre.hpm_act j hj).1) (lt_of_lt_of_le P.hcr_pos (hpre.hr_bounds j hj).1)
          have hne : (Real.sqrt (st.portMass j * (st.curSt.site j).rExact.im) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpj).ne'
          have hTmul : T_full x j * d_right j = (Real.sqrt T.t : ℂ) * (st.sqrtA x * st.fullG x j * st.sqrtA j) := by
            simp only [T_full, d_right, hx, hj, and_self, ↓reduceIte]; field_simp [hne]
          rw [hTmul]; simp only [tilePhysH, tilePhysW, TrialUpdates.physW, hx, hj, and_self, ↓reduceIte]
          by_cases hxj : x = j
          · subst hxj; by_cases hkc : (st.curSt.site x).kind = .coupled
            · simp [hkc]; ring
            · simp [hkc]
          · simp [hxj]
        · have hne : x ≠ j := fun h => hj (h ▸ hx)
          simp [tilePhysH, T_full, d_right, hj, hne]
      · simp [tilePhysH, T_full, hx]
    have hpt_mv : ∀ i : PortIdx T, ‖(M_port *ᵥ u) i‖ ≤ ‖y1 (portSite T i)‖ + ‖y2 (portSite T i)‖ := fun i => by
      have hrow : (M_port *ᵥ u) i =
          (((TrialUpdates.qrt (tilePortMass2 T st i) ^ 2 * TrialUpdates.qrt (tilePortMass2 T st p) : ℝ) : ℂ)) *
            (y1 (portSite T i) + y2 (portSite T i)) := by
        have hsum_q : (tilePortT T st *ᵥ u) i =
            (TrialUpdates.qrt (tilePortMass2 T st i) : ℂ) * (tilePhysH T st *ᵥ u_push) (portSite T i) := by
          simp only [Matrix.mulVec, dotProduct, tilePortT, TrialUpdates.portT]
          rw [portSite_sum_eq_sum_res_add_bit,
            ← Finset.sum_subset (Finset.subset_univ T.Q_0) (fun _ _ hj => by simp [u_push, hj]),
            ← Finset.sum_coe_sort T.Q_0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [u_push, x.2, ↓reduceDIte, portSite_resPortOf, portSite_bitPortOf, Complex.ofReal_mul]; ring
        have hsite_mv : w_site (portSite T i) * (tilePhysH T st *ᵥ u_push) (portSite T i) =
            y1 (portSite T i) + y2 (portSite T i) := by
          have hy1 : y1 (portSite T i) = w_site (portSite T i) * ∑ j : Torus3D H.L, T_full (portSite T i) j * (d_right j * u_push j) := by
            simp [y1, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]
          have hy2 : y2 (portSite T i) = w_site (portSite T i) * ∑ j : Torus3D H.L,
              (if portSite T i = j ∧ portSite T i ∈ st.curSt.activeSet ∧ (st.curSt.site (portSite T i)).kind = .coupled then
                -((Real.sqrt T.t : ℂ) * (st.curSt.site (portSite T i)).rExact) else 0) * u_push j := by
            rw [Finset.sum_eq_single (portSite T i)]
            · dsimp only [y2]; by_cases h : portSite T i ∈ st.curSt.activeSet ∧ (st.curSt.site (portSite T i)).kind = .coupled <;> simp [h]
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hy1, hy2, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ => by rw [hphys_decomp (portSite T i) j]; ring
        rw [show (M_port *ᵥ u) i = tilePortT T st i p * (tilePortT T st *ᵥ u) i by
          simp [M_port, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]]
        rw [hsum_q]; simp only [tilePortT, TrialUpdates.portT, Complex.ofReal_mul, Complex.ofReal_pow]
        rw [← hsite_mv]; dsimp only [w_site]; ring
      rw [hrow, norm_mul, Complex.norm_of_nonneg (mul_nonneg (sq_nonneg _) (TrialUpdates.qrt_nonneg _))]
      have hfac1 : TrialUpdates.qrt (tilePortMass2 T st i) ^ 2 * TrialUpdates.qrt (tilePortMass2 T st p) ≤ 1 := by
        nlinarith [hq1 i, hq1_lin p, TrialUpdates.qrt_nonneg (tilePortMass2 T st p)]
      exact (mul_le_mul_of_nonneg_right hfac1 (norm_nonneg _)).trans (by rw [one_mul]; exact norm_add_le _ _)
    have hlift_sq : ∀ (g : Torus3D H.L → ℂ), Traces.vecNorm (fun i : PortIdx T => g (portSite T i)) ≤ Real.sqrt 2 * Traces.vecNorm g := fun g => by
      rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.sqrt_le_sqrt ?_
      unfold Traces.vecNormSq; rw [portSite_sum_eq_sum_res_add_bit]
      simp_rw [portSite_resPortOf, portSite_bitPortOf, ← two_mul, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort T.Q_0 (fun x => ‖g x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by norm_num)
    have hM_le_add : Traces.vecNorm (M_port *ᵥ u) ≤
        Traces.vecNorm (fun i : PortIdx T => y1 (portSite T i)) + Traces.vecNorm (fun i : PortIdx T => y2 (portSite T i)) := by
      have hle_norm : Traces.vecNorm (M_port *ᵥ u) ≤ Traces.vecNorm (fun i : PortIdx T => ((‖y1 (portSite T i)‖ + ‖y2 (portSite T i)‖ : ℝ) : ℂ)) := by
        rw [Traces.vecNorm, Traces.vecNorm]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        rw [Complex.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpt_mv i) 2
      have htri := Traces.vecNorm_add_le (fun i : PortIdx T => (‖y1 (portSite T i)‖ : ℂ)) (fun i : PortIdx T => (‖y2 (portSite T i)‖ : ℂ))
      have h1 : Traces.vecNorm (fun i : PortIdx T => (‖y1 (portSite T i)‖ : ℂ)) = Traces.vecNorm (fun i : PortIdx T => y1 (portSite T i)) := by
        simp [Traces.vecNorm, Traces.vecNormSq]
      have h2 : Traces.vecNorm (fun i : PortIdx T => (‖y2 (portSite T i)‖ : ℂ)) = Traces.vecNorm (fun i : PortIdx T => y2 (portSite T i)) := by
        simp [Traces.vecNorm, Traces.vecNormSq]
      have hfun : (fun i : PortIdx T => ((‖y1 (portSite T i)‖ + ‖y2 (portSite T i)‖ : ℝ) : ℂ)) =
          (fun i : PortIdx T => (‖y1 (portSite T i)‖ : ℂ)) + (fun i : PortIdx T => (‖y2 (portSite T i)‖ : ℂ)) :=
        funext fun i => by simp
      rw [h1, h2] at htri; rw [hfun] at hle_norm; exact hle_norm.trans htri
    have hy1_bd : Traces.vecNorm y1 ≤ (C_T_full + Real.sqrt C_A_gram) * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) *
        (C_right * Traces.vecNorm u_push) := by
      have h1 := hgram_full.2 (fun j => d_right j * u_push j)
      have hCright_nn : 0 ≤ C_right := Real.sqrt_nonneg _
      have hdu : Traces.vecNorm (fun j => d_right j * u_push j) ≤ C_right * Traces.vecNorm u_push := by
        rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq hCright_nn, ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd_right_bd j) 2) (sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left hdu (by positivity))
    have hy2_bd : Traces.vecNorm y2 ≤ C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u_push := by
      have hte : T.t ≤ T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) := by
        conv_lhs => rw [← Real.rpow_one T.t]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.etaPar; norm_num)
      rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq (by positivity : 0 ≤ C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)),
        ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [y2]; split_ifs with hi
      · rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_of_nonneg hsqt.le]
        have hw_i : ‖w_site i‖ ≤ C_pre * Real.sqrt T.t := by
          have := hwmax i; rw [← Real.sqrt_sq (norm_nonneg _)]; exact (Real.sqrt_le_sqrt this).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
        have hfac : ‖w_site i‖ * (Real.sqrt T.t * ‖(st.curSt.site i).rExact‖) ≤ C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) := by
          have h1 := mul_le_mul hw_i (mul_le_mul_of_nonneg_left (hpre.hr_bounds i hi.1).2 hsqt.le) (by positivity) (by positivity)
          have hts := Real.mul_self_sqrt ht_pos.le
          have h2 : C_pre * Real.sqrt T.t * (Real.sqrt T.t * P.C_r) = C_pre * P.C_r * T.t := by
            linear_combination C_pre * P.C_r * hts
          rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hte (by positivity))
        rw [show (‖w_site i‖ * (Real.sqrt T.t * ‖(st.curSt.site i).rExact‖ * ‖u_push i‖)) ^ 2 =
          (‖w_site i‖ * (Real.sqrt T.t * ‖(st.curSt.site i).rExact‖)) ^ 2 * ‖u_push i‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfac 2) (sq_nonneg _)
      · simp; positivity
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hb1 : Traces.vecNorm (fun i : PortIdx T => y1 (portSite T i)) ≤
        2 * (C_T_full + Real.sqrt C_A_gram) * C_right * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u := by
      have h1 := (hlift_sq y1).trans (mul_le_mul_of_nonneg_left (hy1_bd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpush_n (Real.sqrt_nonneg _)) (by positivity))) (Real.sqrt_nonneg _))
      have heq : Real.sqrt 2 * ((C_T_full + Real.sqrt C_A_gram) * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * (C_right * (Real.sqrt 2 * Traces.vecNorm u))) =
          2 * (C_T_full + Real.sqrt C_A_gram) * C_right * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u := by
        linear_combination (C_T_full + Real.sqrt C_A_gram) * C_right * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u * h2sq
      linarith
    have hb2 : Traces.vecNorm (fun i : PortIdx T => y2 (portSite T i)) ≤
        2 * C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u := by
      have h2 := (hlift_sq y2).trans (mul_le_mul_of_nonneg_left (hy2_bd.trans (mul_le_mul_of_nonneg_left hpush_n (by positivity))) (Real.sqrt_nonneg _))
      have heq : Real.sqrt 2 * (C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * (Real.sqrt 2 * Traces.vecNorm u)) =
          2 * C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u := by
        linear_combination C_pre * P.C_r * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Traces.vecNorm u * h2sq
      linarith
    exact hM_le_add.trans (by dsimp only [C_8]; linarith)
  refine ⟨h_unconj, ⟨hC8_nn, fun u => ?_⟩⟩
  let u_conj : PortIdx T → ℂ := fun q => star (u q)
  have hu_eq : Traces.vecNorm u_conj = Traces.vecNorm u := by
    simp [Traces.vecNorm, Traces.vecNormSq, u_conj]
  have hmv_eq : Traces.vecNorm ((Matrix.diagonal (fun i => tilePortT T st i p) * (tilePortT T st).map (starRingEnd ℂ)) *ᵥ u) =
      Traces.vecNorm (M_port *ᵥ u_conj) := by
    unfold Traces.vecNorm; congr 1; unfold Traces.vecNormSq; refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (((tilePortT T st).map (starRingEnd ℂ)) *ᵥ u) i = star ((tilePortT T st *ᵥ u_conj) i) := by
      simp [Matrix.mulVec, dotProduct, u_conj]
    rw [show ((Matrix.diagonal (fun i => tilePortT T st i p) * (tilePortT T st).map (starRingEnd ℂ)) *ᵥ u) i =
        tilePortT T st i p * (((tilePortT T st).map (starRingEnd ℂ)) *ᵥ u) i by
      simp [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]]
    rw [show (M_port *ᵥ u_conj) i = tilePortT T st i p * (tilePortT T st *ᵥ u_conj) i by
      simp [M_port, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]]
    rw [hc, norm_mul, norm_mul, norm_star]
  rw [hmv_eq, ← hu_eq]; exact h_unconj.2 u_conj

/-! ### 1D. Local Riesz Coercivity, Broad Energy Comparison & Hermitian Spectral Helpers -/

/-- Exact coercivity of `localPortEnergyGram`: `‖f‖₂² ≤ 4 E_f` and `OpNormLe (rieszInvSqrt M_inf hM) 2`!
Follows immediately from `localEnergyGram = 1 + L_graph` and `localPortEnergyGram_posDef_and_decomp`. -/
theorem tile_local_energy_coercive (T : TileConfig P H s l) :
    let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    (∀ f : PortIdx T → ℂ, Traces.vecNormSq f ≤ 4 * (Traces.cInner f (M_inf *ᵥ f)).re) ∧
    Traces.OpNormLe (rieszInvSqrt M_inf hM) 2 ∧
    (∀ i j : PortIdx T, star (M_inf i j) = M_inf i j) := by
  intro M_inf hM
  have hdec := localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos
  have hcoerc : ∀ f : PortIdx T → ℂ, Traces.vecNormSq f ≤ 4 * (Traces.cInner f (M_inf *ᵥ f)).re := fun f => by
    obtain ⟨α, v, hf_eq, hval⟩ := hdec.2.2 f
    have hAv_ge : Traces.vecNormSq v ≤ (Traces.cInner v (localEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ v)).re := by
      unfold localEnergyGram
      have h1 : (Traces.cInner v ((1 : Matrix (Fin T.Q_0.card) (Fin T.Q_0.card) ℂ) *ᵥ v)).re = Traces.vecNormSq v := by
        simp only [Matrix.one_mulVec, Traces.cInner, Traces.vecNormSq, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      let w_loc : Fin T.Q_0.card → Fin T.Q_0.card → ℝ := fun a b =>
        if ResetGeom.torusAdj H.L (T.Q_0.equivFin.symm a).1 (T.Q_0.equivFin.symm b).1 then (H.clock 0 * T.t)⁻¹ else 0
      have hsym : ∀ a b : Fin T.Q_0.card, w_loc a b = w_loc b a := fun a b => by
        dsimp only [w_loc]
        have hs : ResetGeom.torusAdj H.L (T.Q_0.equivFin.symm a).1 (T.Q_0.equivFin.symm b).1 ↔
            ResetGeom.torusAdj H.L (T.Q_0.equivFin.symm b).1 (T.Q_0.equivFin.symm a).1 := by
          unfold ResetGeom.torusAdj ResetGeom.torusL1Dist ResetGeom.zmodDist; simp only [Fin.sum_univ_three]
          simp_rw [fun u v : ZMod H.L => min_comm (u - v).val (v - u).val]
        by_cases h : ResetGeom.torusAdj H.L (T.Q_0.equivFin.symm a).1 (T.Q_0.equivFin.symm b).1
        · rw [ite_eq_left h, ite_eq_left (hs.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hs.mpr h)]
      have hL_nn : 0 ≤ (Traces.cInner v ((Matrix.of fun i j => ((TrialUpdates.graphLaplacian w_loc i j : ℝ) : ℂ)) *ᵥ v)).re := by
        have hq := TrialUpdates.graphLaplacian_quadForm_eq_dirichlet w_loc hsym v
        have heq : Traces.cInner v ((Matrix.of fun i j => ((TrialUpdates.graphLaplacian w_loc i j : ℝ) : ℂ)) *ᵥ v) =
            ∑ i, ∑ j, ((TrialUpdates.graphLaplacian w_loc i j : ℝ) : ℂ) * star (v i) * v j := by
          simp only [Traces.cInner, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [heq, hq]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (by dsimp only [w_loc]; have := H.clock_pos 0; have := T.t_pos; split_ifs <;> positivity) (sq_nonneg _))
      have hadd : Traces.cInner v (((1 : Matrix _ _ ℂ) + Matrix.of fun i j => ((TrialUpdates.graphLaplacian w_loc i j : ℝ) : ℂ)) *ᵥ v) =
          Traces.cInner v ((1 : Matrix _ _ ℂ) *ᵥ v) + Traces.cInner v ((Matrix.of fun i j => ((TrialUpdates.graphLaplacian w_loc i j : ℝ) : ℂ)) *ᵥ v) := by
        simp only [Traces.cInner, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      change Traces.vecNormSq v ≤ (Traces.cInner v (((1 : Matrix _ _ ℂ) + Matrix.of fun i j => ((TrialUpdates.graphLaplacian w_loc i j : ℝ) : ℂ)) *ᵥ v)).re
      rw [hadd, Complex.add_re, h1]; linarith
    have hPv_sq : Traces.vecNormSq (portPullbackMat T.Q_0.card *ᵥ v) = 2 * Traces.vecNormSq v := by
      unfold Traces.vecNormSq; rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [portPullbackMat_mulVec, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, id_eq]; ring
    have hf_sq : Traces.vecNormSq f ≤ 2 * Traces.vecNormSq α + 2 * Traces.vecNormSq (portPullbackMat T.Q_0.card *ᵥ v) := by
      rw [hf_eq]; unfold Traces.vecNormSq; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ => (TrialConc.norm_add_sq_and_pow_four_le (α p) ((portPullbackMat T.Q_0.card *ᵥ v) p)).1
    linarith [Traces.vecNormSq_nonneg α, Traces.vecNormSq_nonneg v]
  have hop2 : Traces.OpNormLe (rieszInvSqrt M_inf hM) 2 := by
    rw [Traces.opNormLe_iff_sq _ (by norm_num)]; intro u
    have hq := congrArg Complex.re ((riesz_quadForm_and_bound M_inf M_inf hM (C := 0) le_rfl).1 u)
    rw [Complex.ofReal_re] at hq
    have hc := hcoerc (rieszInvSqrt M_inf hM *ᵥ u)
    rw [hq] at hc; linarith
  have hreal : ∀ i j : PortIdx T, star (M_inf i j) = M_inf i j := by
    let A := localEnergyGram T.Q_0 (H.clock 0) T.t
    let B := (2 : ℂ) • (1 : Matrix (Fin T.Q_0.card) (Fin T.Q_0.card) ℂ) + A
    let Pmat := portPullbackMat T.Q_0.card
    let mc {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin n) (Fin m) ℂ := X.map (starRingEnd ℂ)
    have hA_conj : mc A = A := by
      ext i j; simp only [mc, A, localEnergyGram, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, map_add, Complex.conj_ofReal]
      by_cases hij : i = j <;> simp [hij]
    have hB_conj : mc B = B := by
      ext i j; simp only [mc, B, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_mul, map_ofNat]
      have hAij := congrFun (congrFun hA_conj i) j; simp only [mc, Matrix.map_apply] at hAij
      rw [hAij]; by_cases hij : i = j <;> simp [hij]
    have hB_pos : B.PosDef := by
      have hA_pos := localEnergyGram_posDef T.Q_0 (H.clock_pos 0) T.t_pos
      rw [Matrix.posDef_iff_dotProduct_mulVec] at hA_pos ⊢
      refine ⟨(by change ((2 : ℂ) • (1 : Matrix _ _ ℂ))ᴴ = _; ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm] : ((2 : ℂ) • (1 : Matrix (Fin T.Q_0.card) (Fin T.Q_0.card) ℂ)).IsHermitian).add hA_pos.1, fun v hv => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]
      have h2v : (0 : ℂ) ≤ star v ⬝ᵥ (((2 : ℂ) • (1 : Matrix (Fin T.Q_0.card) (Fin T.Q_0.card) ℂ)) *ᵥ v) := by
        have heq : star v ⬝ᵥ (((2 : ℂ) • (1 : Matrix (Fin T.Q_0.card) (Fin T.Q_0.card) ℂ)) *ᵥ v) = ((2 * Traces.vecNormSq v : ℝ) : ℂ) := by
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Traces.vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, mul_comm (star (v i)) (2 : ℂ), mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow, Complex.ofReal_ofNat]
        rw [heq]; exact Complex.zero_le_real.mpr (mul_nonneg (by norm_num) (Traces.vecNormSq_nonneg v))
      exact add_pos_of_nonneg_of_pos h2v (hA_pos.2 hv)
    have hBBinv : B * B⁻¹ = 1 := by
      let Binv := rieszInvSqrt B hB_pos * rieszInvSqrt B hB_pos
      have hR : B * Binv = 1 := by
        calc B * Binv = (rieszSqrt B hB_pos * rieszInvSqrt B hB_pos) * B * (rieszInvSqrt B hB_pos * rieszInvSqrt B hB_pos) := by
              rw [rieszSqrt_mul_rieszInvSqrt B hB_pos, Matrix.one_mul]
          _ = rieszSqrt B hB_pos * (rieszInvSqrt B hB_pos * B * rieszInvSqrt B hB_pos) * rieszInvSqrt B hB_pos := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [rieszInvSqrt_mul_M_mul_rieszInvSqrt B hB_pos, Matrix.mul_one, rieszSqrt_mul_rieszInvSqrt B hB_pos]
      rw [Matrix.inv_eq_right_inv hR]; exact hR
    have hmc_mul : ∀ {n m k : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (Y : Matrix (Fin m) (Fin k) ℂ), mc (X * Y) = mc X * mc Y := fun X Y => by
      ext i j; simp [mc, Matrix.mul_apply, map_sum, map_mul]
    have hBinv_conj : mc B⁻¹ = B⁻¹ := by
      refine (Matrix.inv_eq_right_inv ?_).symm
      calc B * mc B⁻¹ = mc B * mc B⁻¹ := by rw [hB_conj]
        _ = mc (B * B⁻¹) := (hmc_mul B B⁻¹).symm
        _ = mc 1 := by rw [hBBinv]
        _ = 1 := by ext i j; by_cases h : i = j <;> simp [mc, Matrix.one_apply, h]
    have hP_conj : mc Pmat = Pmat := by
      ext i j; simp only [mc, Pmat, portPullbackMat, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    have hPH_conj : mc Pmatᴴ = Pmatᴴ := by
      ext i j; simp only [mc, Pmat, portPullbackMat, Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.of_apply]; split_ifs <;> simp
    have hM_conj : mc M_inf = M_inf := by
      dsimp only [M_inf, localPortEnergyGram]; change mc (1 - Pmat * B⁻¹ * Pmatᴴ) = 1 - Pmat * B⁻¹ * Pmatᴴ
      have hsub : mc (1 - Pmat * B⁻¹ * Pmatᴴ) = mc (1 : Matrix (PortIdx T) (PortIdx T) ℂ) - mc (Pmat * B⁻¹ * Pmatᴴ) := by
        ext i j; simp only [mc, Matrix.map_apply, Matrix.sub_apply, map_sub]
      rw [hsub, hmc_mul, hmc_mul, hP_conj, hBinv_conj, hPH_conj]
      congr 1; ext i j; by_cases h : i = j <;> simp [mc, Matrix.one_apply, h]
    intro i j; simpa [mc, Matrix.map_apply, Complex.star_def] using congrFun (congrFun hM_conj i) j
  exact ⟨hcoerc, hop2, hreal⟩

/-- Positive lower bound on `tilePortP` for every port with nonzero `tilePortT`, yielding direct
dominance of unweighted `∑_{i,j} F_{ij} ‖f_i - f_j‖²` by `E_f` via `hpre.hBroad_local`! -/
lemma tilePrestate_portP_pos_of_T_ne {T : TileConfig P H s l} {A_pass C_pre : ℝ} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) :
    let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    0 < P_min ∧
    (∀ p : PortIdx T, tilePortMass2 T st p ≠ 0 → P_min ≤ tilePortP T st p) ∧
    (∀ i j : PortIdx T, tilePortT T st i j ≠ 0 → P_min ≤ tilePortP T st i ∧ P_min ≤ tilePortP T st j) ∧
    (∀ f : PortIdx T → ℂ,
      ∑ i : PortIdx T, ∑ j : PortIdx T, TrialUpdates.entryF (tilePortT T st) i j * ‖f i - f j‖ ^ 2 ≤
        (2 * C_pre / P_min ^ 2) * (Traces.cInner f (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ f)).re) := by
  intro P_min
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have hP_ge : ∀ p : PortIdx T, tilePortMass2 T st p ≠ 0 → P_min ≤ tilePortP T st p := fun p hne => by
    have hact : portSite T p ∈ st.curSt.activeSet := by
      by_contra hna; exact hne (by simp [tilePortMass2, hna])
    have hm_ge : min P.q P.w ≤ tilePortMass2 T st p := by
      unfold tilePortMass2 at hne ⊢; simp only [hact, not_true_eq_false, ↓reduceIte] at hne ⊢
      by_cases hrem : portSite T p ∈ st.remSlots
      · simp only [hrem, ↓reduceIte]; cases portIsBit T p
        · exact min_le_left _ _
        · exact min_le_right _ _
      · simp only [hrem, ↓reduceIte] at hne ⊢; cases hb : portIsBit T p
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (min_le_left _ _).trans (hpre.hpm_act _ hact).1
        · simp [hb] at hne
    unfold tilePortP TrialUpdates.portP TrialUpdates.pSite
    exact mul_le_mul (Real.sqrt_le_sqrt hm_ge)
      (div_le_div₀ (le_trans P.hcr_pos.le (hpre.hr_bounds _ hact).1) (hpre.hr_bounds _ hact).1
        (lt_of_lt_of_le P.hcA_pos (hpre.hA_bounds _ hact).1) (hpre.hA_bounds _ hact).2)
      (div_nonneg P.hcr_pos.le hCA.le) (Real.sqrt_nonneg _)
  have hT_ge : ∀ i j : PortIdx T, tilePortT T st i j ≠ 0 → P_min ≤ tilePortP T st i ∧ P_min ≤ tilePortP T st j := fun i j hne => by
    have hmi : tilePortMass2 T st i ≠ 0 := fun h0 => hne (by simp [tilePortT, TrialUpdates.portT, h0, TrialUpdates.qrt])
    have hmj : tilePortMass2 T st j ≠ 0 := fun h0 => hne (by simp [tilePortT, TrialUpdates.portT, h0, TrialUpdates.qrt])
    exact ⟨hP_ge i hmi, hP_ge j hmj⟩
  refine ⟨hPmin_pos, hP_ge, hT_ge, fun f => ?_⟩
  have hbroad := hpre.hBroad_local f
  have hle : P_min ^ 2 * ∑ i : PortIdx T, ∑ j : PortIdx T, TrialUpdates.entryF (tilePortT T st) i j * ‖f i - f j‖ ^ 2 ≤
      ∑ i : PortIdx T, ∑ j : PortIdx T, tilePortP T st i * tilePortP T st j * TrialUpdates.entryF (tilePortT T st) i j * ‖f i - f j‖ ^ 2 := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : tilePortT T st i j = 0
    · simp [TrialUpdates.entryF, h0]
    · obtain ⟨hi, hj⟩ := hT_ge i j h0
      have hPP : P_min ^ 2 ≤ tilePortP T st i * tilePortP T st j := by rw [sq]; exact mul_le_mul hi hj hPmin_pos.le (le_trans hPmin_pos.le hi)
      have := mul_le_mul_of_nonneg_right hPP (mul_nonneg (sq_nonneg ‖tilePortT T st i j‖) (sq_nonneg ‖f i - f j‖))
      unfold TrialUpdates.entryF; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hPmin_pos)]; linarith

/-- Spectral norm bound for any Hermitian matrix from its quadratic form:
if `A.IsHermitian` and `∀ u, |(Traces.cInner u (A *ᵥ u)).re| ≤ B * Traces.vecNormSq u`, then `Traces.OpNormLe A B`. -/
theorem opNormLe_of_herm_quadForm {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hH : A.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (hquad : ∀ u : Fin D → ℂ, |(Traces.cInner u (A *ᵥ u)).re| ≤ B * Traces.vecNormSq u) :
    Traces.OpNormLe A B := by
  have heig : ∀ i : Fin D, |hH.eigenvalues i| ≤ B := fun i => by
    let v : Fin D → ℂ := ⇑(hH.eigenvectorBasis i)
    have hAv : A *ᵥ v = (hH.eigenvalues i : ℂ) • v := hH.mulVec_eigenvectorBasis i
    have hv1 : Traces.vecNormSq v = 1 := by
      have hon := hH.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at hon
      have hsq : ∑ j : Fin D, ‖v j‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) hon; simp only [one_pow] at this
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
      exact hsq
    have hc : Traces.cInner v (A *ᵥ v) = (hH.eigenvalues i : ℂ) := by
      rw [hAv]; unfold Traces.cInner; simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
      have hvv : ∑ j : Fin D, star (v j) * v j = 1 := by
        have h1 : ∑ j : Fin D, star (v j) * v j = ((Traces.vecNormSq v : ℝ) : ℂ) := by
          unfold Traces.vecNormSq; rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [h1, hv1, Complex.ofReal_one]
      rw [hvv, mul_one]
    have hq := hquad v; rw [hc, Complex.ofReal_re, hv1, mul_one] at hq; exact hq
  rw [Traces.opNormLe_iff_sq _ hB]; intro u
  have hspec := hH.spectral_theorem
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hU_mul' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU_iso : ∀ w : Fin D → ℂ, Traces.vecNormSq (U *ᵥ w) = Traces.vecNormSq w := fun w => by
    have heq : Traces.cInner (U *ᵥ w) (U *ᵥ w) = Traces.cInner w w := by
      have h1 : ∀ x y : Fin D → ℂ, Traces.cInner (U *ᵥ x) y = Traces.cInner x (Uᴴ *ᵥ y) := fun x y => by
        unfold Traces.cInner; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by simp only [Matrix.conjTranspose_apply]; ring
      rw [h1 w (U *ᵥ w), Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    have hre := congrArg Complex.re heq
    have hself : ∀ x : Fin D → ℂ, (Traces.cInner x x).re = Traces.vecNormSq x := fun x => by
      unfold Traces.cInner Traces.vecNormSq; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rwa [hself, hself] at hre
  have hUH_iso : ∀ w : Fin D → ℂ, Traces.vecNormSq (Uᴴ *ᵥ w) = Traces.vecNormSq w := fun w => by
    have := hU_iso (Uᴴ *ᵥ w); rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec] at this; exact this.symm
  have hA_eq : A = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
  rw [hA_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hU_iso, ← Matrix.mulVec_mulVec]
  calc Traces.vecNormSq (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ (Uᴴ *ᵥ u))
      = ∑ i : Fin D, ‖(hH.eigenvalues i : ℂ) * (Uᴴ *ᵥ u) i‖ ^ 2 := by
        unfold Traces.vecNormSq; exact Finset.sum_congr rfl fun i _ => by simp [Matrix.mulVec_diagonal]
    _ ≤ ∑ i : Fin D, B ^ 2 * ‖(Uᴴ *ᵥ u) i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (heig i) 2) (sq_nonneg _)
    _ = B ^ 2 * Traces.vecNormSq (Uᴴ *ᵥ u) := (Finset.mul_sum _ _ _).symm
    _ = B ^ 2 * Traces.vecNormSq u := by rw [hUH_iso]

/-- Real-symmetric `graphLaplacian` Riesz operator norm bound from REAL test vectors `f : PortIdx T → ℝ`! -/
theorem riesz_opNormLe_of_real_graphLaplacian_quadForm (T : TileConfig P H s l)
    (w : PortIdx T → PortIdx T → ℝ) (hsym : ∀ i j, w i j = w j i) {B : ℝ} (hB : 0 ≤ B)
    (hreal_bd : ∀ f : PortIdx T → ℝ,
      |(1 / 2 : ℝ) * ∑ i : PortIdx T, ∑ j : PortIdx T, w i j * (f i - f j) ^ 2| ≤
        B * (Traces.cInner (fun i => (f i : ℂ)) (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ (fun i => (f i : ℂ)))).re) :
    let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    let L_raw : Matrix (PortIdx T) (PortIdx T) ℂ := Matrix.of fun i j => ((TrialUpdates.graphLaplacian w i j : ℝ) : ℂ)
    ‖rieszInvSqrt M_inf hM * L_raw * rieszInvSqrt M_inf hM‖ ≤ B := by
  intro M_inf hM L_raw
  have hL_sym : ∀ i j, TrialUpdates.graphLaplacian w i j = TrialUpdates.graphLaplacian w j i := fun i j => by
    unfold TrialUpdates.graphLaplacian; by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), hsym i j]
  have hL_H : L_raw.IsHermitian := by
    change L_rawᴴ = L_raw; ext i j
    simp [L_raw, Matrix.conjTranspose_apply, hL_sym j i]
  have hA_H : (rieszInvSqrt M_inf hM * L_raw * rieszInvSqrt M_inf hM).IsHermitian := by
    change (rieszInvSqrt M_inf hM * L_raw * rieszInvSqrt M_inf hM)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (rieszInvSqrt_isHermitian M_inf hM).eq, hL_H.eq, Matrix.mul_assoc]
  have hM_real := (tile_local_energy_coercive T).2.2
  have hOp : Traces.OpNormLe (rieszInvSqrt M_inf hM * L_raw * rieszInvSqrt M_inf hM) B := by
    refine opNormLe_of_herm_quadForm hA_H hB fun u => ?_
    set f : PortIdx T → ℂ := rieszInvSqrt M_inf hM *ᵥ u
    have hq_L : Traces.cInner u ((rieszInvSqrt M_inf hM * L_raw * rieszInvSqrt M_inf hM) *ᵥ u) = Traces.cInner f (L_raw *ᵥ f) := by
      have hadj : ∀ (X : Matrix (PortIdx T) (PortIdx T) ℂ) (x y : PortIdx T → ℂ), Traces.cInner (X *ᵥ x) y = Traces.cInner x (Xᴴ *ᵥ y) := fun X x y => by
        unfold Traces.cInner; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by simp only [Matrix.conjTranspose_apply]; ring
      dsimp only [f]; rw [hadj, (rieszInvSqrt_isHermitian M_inf hM).eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hq_M : Traces.vecNormSq u = (Traces.cInner f (M_inf *ᵥ f)).re := by
      have h := congrArg Complex.re ((riesz_quadForm_and_bound M_inf L_raw hM (C := 0) le_rfl).1 u)
      simpa [f] using h.symm
    rw [hq_L, hq_M]
    let f_re : PortIdx T → ℝ := fun i => (f i).re
    let f_im : PortIdx T → ℝ := fun i => (f i).im
    have hL_split : (Traces.cInner f (L_raw *ᵥ f)).re =
        (1 / 2 : ℝ) * ∑ i, ∑ j, w i j * (f_re i - f_re j) ^ 2 +
        (1 / 2 : ℝ) * ∑ i, ∑ j, w i j * (f_im i - f_im j) ^ 2 := by
      have heq : Traces.cInner f (L_raw *ᵥ f) = ∑ i, ∑ j, ((TrialUpdates.graphLaplacian w i j : ℝ) : ℂ) * star (f i) * f j := by
        simp only [Traces.cInner, Matrix.mulVec, dotProduct, L_raw, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq, TrialUpdates.graphLaplacian_quadForm_eq_dirichlet w hsym f, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; rw [← mul_add]; congr 1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [f_re, f_im, sq]
    have hM_split : (Traces.cInner f (M_inf *ᵥ f)).re =
        (Traces.cInner (fun i => (f_re i : ℂ)) (M_inf *ᵥ (fun i => (f_re i : ℂ)))).re +
        (Traces.cInner (fun i => (f_im i : ℂ)) (M_inf *ᵥ (fun i => (f_im i : ℂ)))).re := by
      have hM_im0 : ∀ i j, (M_inf i j).im = 0 := fun i j => Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hM_real i j)
      simp only [Traces.cInner, Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
      have h1 : ∀ i j : PortIdx T, (star (f i) * (M_inf i j * f j)).re =
          (M_inf i j).re * (f_re i * f_re j) + (M_inf i j).re * (f_im i * f_im j) := fun i j => by
        simp [Complex.mul_re, Complex.mul_im, hM_im0 i j, f_re, f_im]; ring
      have h2 : ∀ (g : PortIdx T → ℝ) (i j : PortIdx T),
          (star (g i : ℂ) * (M_inf i j * (g j : ℂ))).re = (M_inf i j).re * (g i * g j) := fun g i j => by
        simp [Complex.mul_re, Complex.mul_im, hM_im0 i j]; ring
      simp_rw [h1, h2, Finset.sum_add_distrib]
    rw [hL_split, hM_split]
    exact (abs_add_le _ _).trans (by linarith [hreal_bd f_re, hreal_bd f_im])
  exact (opNormLe_iff_l2_opNorm_le _ hB).mp hOp

/-- PSD reduction from quadratic form upper bound: if `A.IsHermitian` and
`∀ u, (Traces.cInner u (A *ᵥ u)).re ≤ B * Traces.vecNormSq u`, then `((B : ℂ) • 1 - A).PosSemidef`. -/
lemma posSemidef_sub_of_quadForm_le {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hH : A.IsHermitian) {B : ℝ}
    (hquad : ∀ u : Fin D → ℂ, (Traces.cInner u (A *ᵥ u)).re ≤ B * Traces.vecNormSq u) :
    ((B : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - A).PosSemidef := by
  have hB1 : ((B : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).IsHermitian := by
    change ((B : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))ᴴ = _
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hB1.sub hH, fun u => ?_⟩
  have hsub : star u ⬝ᵥ (((B : ℂ) • 1 - A) *ᵥ u) = ((B * Traces.vecNormSq u : ℝ) : ℂ) - Traces.cInner u (A *ᵥ u) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1; unfold Traces.vecNormSq; simp only [dotProduct, Pi.star_apply, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have him_A : (Traces.cInner u (A *ᵥ u)).im = 0 := by
    have hconj : starRingEnd ℂ (Traces.cInner u (A *ᵥ u)) = Traces.cInner u (A *ᵥ u) := by
      simp only [Traces.cInner, Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hAji : (starRingEnd ℂ) (A j i) = A i j := by
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hH.eq i) j
      rw [hAji]; ring
    exact Complex.conj_eq_iff_im.mp hconj
  rw [hsub, Complex.le_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, him_A, sub_zero]
  exact ⟨sub_nonneg.mpr (hquad u), trivial⟩

end AnalyticToolkitAndRiesz

/-!
================================================================================
## Section 2: Exact Single-Slot `J`/`L` & Coefficient / Cascade Moment Bounds
================================================================================
-/

section SingleSlotExactAndMoments

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- **Exact Single-Slot `J` and `L` Record Formula**:
specializes `TrialUpdates.single_slot_J_entry_eq` and `TrialUpdates.single_slot_L_edge_eq` directly
onto `localJIncrement` and `localLIncrement` for any single-slot step deleting `{p_bit}` with
`tilePortT T preNext u v = tilePortT T st u v - c * tilePortT T st u p_bit * tilePortT T st p_bit v`
and invariant surviving port masses `tilePortMass2` and weights `tilePortP`. -/
theorem tile_single_slot_J_L_exact {T : TileConfig P H s l}
    (st preNext : TileExecState P H T) (p_bit : PortIdx T) (c : ℂ)
    (hm_surv : ∀ q : PortIdx T, q ≠ p_bit → tilePortMass2 T preNext q = tilePortMass2 T st q)
    (hP_surv : ∀ q : PortIdx T, q ≠ p_bit → tilePortP T preNext q = tilePortP T st q)
    (hT_upd : ∀ u v : PortIdx T, u ≠ p_bit → v ≠ p_bit →
      tilePortT T preNext u v = tilePortT T st u v - c * tilePortT T st u p_bit * tilePortT T st p_bit v)
    (hK_ne : 1 - TrialUpdates.entryK (tilePortT T st) p_bit p_bit ≠ 0)
    (hD_ne : (∑ q ∈ Finset.univ.erase p_bit,
      tilePortP T st p_bit * tilePortP T st q * TrialUpdates.entryF (tilePortT T st) p_bit q) ≠ 0) :
    let T0 := tilePortT T st
    let K0 := TrialUpdates.entryK T0
    let F0 := TrialUpdates.entryF T0
    let P0 := tilePortP T st
    let D_xx : ℝ := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
    let wDiff : PortIdx T → PortIdx T → ℝ := fun a b =>
      if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit then
        P0 a * P0 b * (-2 * (c * star (T0 a b) * T0 a p_bit * T0 p_bit b).re +
          (‖c‖ ^ 2 - P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b)
      else 0
    let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    (∀ a b : PortIdx T,
      localJIncrement T st preNext {p_bit} a b =
        if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit then
          -2 * c * T0 a b * T0 a p_bit * T0 p_bit b +
            (c ^ 2 - (1 - K0 p_bit p_bit)⁻¹) * K0 a p_bit * K0 p_bit b
        else 0) ∧
    localLIncrement T st preNext {p_bit} =
      rieszInvSqrt M_inf hM *
        (Matrix.of fun a b => ((TrialUpdates.graphLaplacian wDiff a b : ℝ) : ℂ)) *
        rieszInvSqrt M_inf hM := by
  intro T0 K0 F0 P0 D_xx wDiff M_inf hM
  let x0 : {a : PortIdx T // a ∈ ({p_bit} : Finset (PortIdx T))} := ⟨p_bit, Finset.mem_singleton_self p_bit⟩
  have huniv : (Finset.univ : Finset {a // a ∈ ({p_bit} : Finset (PortIdx T))}) = {x0} := by
    ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subtype.ext (Finset.mem_singleton.mp a.2)
  have hcond_iff : ∀ a b : PortIdx T,
      (0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧
        a ∉ ({p_bit} : Finset (PortIdx T)) ∧ b ∉ ({p_bit} : Finset (PortIdx T))) ↔
      (0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit) := fun a b => by
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hb, hna, hnb⟩; exact ⟨hm_surv a hna ▸ ha, hm_surv b hnb ▸ hb, hna, hnb⟩
    · rintro ⟨ha, hb, hna, hnb⟩; exact ⟨(hm_surv a hna).symm ▸ ha, (hm_surv b hnb).symm ▸ hb, hna, hnb⟩
  constructor
  · intro a b
    let K_VV : Matrix {a // a ∈ ({p_bit} : Finset (PortIdx T))} {a // a ∈ ({p_bit} : Finset (PortIdx T))} ℂ :=
      fun u v => K0 u.1 v.1
    have hKinv : (1 - K_VV)⁻¹ = Matrix.of fun _ _ => (1 - K0 p_bit p_bit)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_; ext u v
      have hu : u = x0 := Subtype.ext (Finset.mem_singleton.mp u.2)
      have hv : v = x0 := Subtype.ext (Finset.mem_singleton.mp v.2)
      subst hu hv; rw [Matrix.mul_apply, huniv, Finset.sum_singleton]
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, ↓reduceIte]
      exact mul_inv_cancel₀ hK_ne
    unfold localJIncrement
    by_cases hc : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit
    · have hc' := (hcond_iff a b).mpr hc
      rw [ite_eq_left hc', ite_eq_left hc]
      have hsum : ∑ u : {v // v ∈ ({p_bit} : Finset (PortIdx T))}, ∑ v : {v // v ∈ ({p_bit} : Finset (PortIdx T))},
          K0 a u.1 * (1 - K_VV)⁻¹ u v * K0 v.1 b = K0 a p_bit * (1 - K0 p_bit p_bit)⁻¹ * K0 p_bit b := by
        rw [hKinv, huniv, Finset.sum_singleton, Finset.sum_singleton]; rfl
      change (TrialUpdates.entryK (tilePortT T preNext) a b - K0 a b) -
        ∑ u : {v // v ∈ ({p_bit} : Finset (PortIdx T))}, ∑ v : {v // v ∈ ({p_bit} : Finset (PortIdx T))},
          K0 a u.1 * (1 - K_VV)⁻¹ u v * K0 v.1 b = _
      rw [hsum]
      have hK1 : TrialUpdates.entryK (tilePortT T preNext) a b = (T0 a b - c * T0 a p_bit * T0 p_bit b) ^ 2 := by
        unfold TrialUpdates.entryK; rw [hT_upd a b hc.2.2.1 hc.2.2.2]
      rw [hK1]
      have hss := TrialUpdates.single_slot_J_entry_eq T0 p_bit c a b
      dsimp only [TrialUpdates.entryK] at hss ⊢; dsimp only [K0, TrialUpdates.entryK]
      linear_combination hss
    · have hc' : ¬(0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧
          a ∉ ({p_bit} : Finset (PortIdx T)) ∧ b ∉ ({p_bit} : Finset (PortIdx T))) :=
        mt (hcond_iff a b).mp hc
      rw [ite_eq_right hc', ite_eq_right hc]
  · let w0 : PortIdx T → PortIdx T → ℝ := fun a b => P0 a * P0 b * F0 a b
    let D_VV : Matrix {a // a ∈ ({p_bit} : Finset (PortIdx T))} {a // a ∈ ({p_bit} : Finset (PortIdx T))} ℝ :=
      fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
    have hDval : D_VV x0 x0 = D_xx := by
      dsimp only [D_VV, x0, TrialUpdates.graphLaplacian, D_xx, w0]
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p_bit)]; simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_right (Finset.mem_erase.mp hq).1]
    have hDinv : D_VV⁻¹ = Matrix.of fun _ _ => D_xx⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_; ext u v
      have hu : u = x0 := Subtype.ext (Finset.mem_singleton.mp u.2)
      have hv : v = x0 := Subtype.ext (Finset.mem_singleton.mp v.2)
      subst hu hv; rw [Matrix.mul_apply, huniv, Finset.sum_singleton]
      simp only [Matrix.one_apply, Matrix.of_apply, ↓reduceIte, hDval]
      exact mul_inv_cancel₀ hD_ne
    unfold localLIncrement; dsimp only
    refine congrArg (fun X => rieszInvSqrt M_inf hM * (Matrix.of fun a b => ((TrialUpdates.graphLaplacian X a b : ℝ) : ℂ)) * rieszInvSqrt M_inf hM) ?_
    funext u v; dsimp only [wDiff]
    by_cases hc : 0 < tilePortMass2 T st u ∧ 0 < tilePortMass2 T st v ∧ u ≠ p_bit ∧ v ≠ p_bit
    · have hc' := (hcond_iff u v).mpr hc
      rw [ite_eq_left hc', ite_eq_left hc', ite_eq_left hc]
      rw [hDinv, huniv, Finset.sum_singleton, Finset.sum_singleton]
      simp only [Matrix.of_apply, x0, hP_surv u hc.2.2.1, hP_surv v hc.2.2.2]
      have hF1 : TrialUpdates.entryF (tilePortT T preNext) u v = ‖T0 u v - c * T0 u p_bit * T0 p_bit v‖ ^ 2 := by
        unfold TrialUpdates.entryF; rw [hT_upd u v hc.2.2.1 hc.2.2.2]
      rw [hF1]
      have hss := TrialUpdates.single_slot_L_edge_eq (P0 u) (P0 v) (P0 p_bit) D_xx
        (T0 u v) (T0 u p_bit) (T0 p_bit v) c
      dsimp only [w0, F0, TrialUpdates.entryF] at hss ⊢
      linear_combination hss
    · have hc' : ¬(0 < tilePortMass2 T preNext u ∧ 0 < tilePortMass2 T preNext v ∧
          u ∉ ({p_bit} : Finset (PortIdx T)) ∧ v ∉ ({p_bit} : Finset (PortIdx T))) :=
        mt (hcond_iff u v).mp hc
      rw [ite_eq_right hc', ite_eq_right hc]

/-- Product-space marginalization on `tileP T`: summing over an unread coordinate subset `S`
of a function depending only on a sub-subset `A ⊆ S` integrates out `S \ A` to `1`. -/
lemma rest_sum_subset_factor {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : TileConfig P H s l)
    (S A : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (hA : A ⊆ S)
    (g : ((c : {c // c ∈ A}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → E) :
    ∑ u : (c : {c // c ∈ S}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c : {c // c ∈ S}, (tileP T).margin c.1 (u c)) • g (fun c => u ⟨c.1, hA c.2⟩) =
      ∑ uA : (c : {c // c ∈ A}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c : {c // c ∈ A}, (tileP T).margin c.1 (uA c)) • g uA := by
  let B := S \ A
  let e : (((c : {c // c ∈ A}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) ×
      ((c : {c // c ∈ B}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1)) ≃
      ((c : {c // c ∈ S}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :=
    { toFun := fun p c =>
        if hc : c.1 ∈ A then p.1 ⟨c.1, hc⟩ else p.2 ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩
      invFun := fun u => (fun c => u ⟨c.1, hA c.2⟩, fun c => u ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩)
      left_inv := fun ⟨uA, uB⟩ => Prod.ext
        (funext fun c => by simp [c.2])
        (funext fun c => by simp [(Finset.mem_sdiff.mp c.2).2])
      right_inv := fun u => funext fun c => by by_cases hc : c.1 ∈ A <;> simp [hc] }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hprod : ∀ uA uB,
      ∏ c : {c // c ∈ S}, (tileP T).margin c.1 (e (uA, uB) c) =
        (∏ c : {c // c ∈ A}, (tileP T).margin c.1 (uA c)) *
          (∏ c : {c // c ∈ B}, (tileP T).margin c.1 (uB c)) := fun uA uB => by
    let eS : {c // c ∈ A} ⊕ {c // c ∈ B} ≃ {c // c ∈ S} :=
      { toFun := Sum.elim (fun c => ⟨c.1, hA c.2⟩) (fun c => ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩)
        invFun := fun c => if hc : c.1 ∈ A then Sum.inl ⟨c.1, hc⟩ else Sum.inr ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, hc⟩⟩
        left_inv := fun x => by cases x with | inl c => simp [c.2] | inr c => simp [(Finset.mem_sdiff.mp c.2).2]
        right_inv := fun c => by by_cases hc : c.1 ∈ A <;> simp [hc] }
    rw [← Fintype.prod_equiv eS _ _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun c _ => by simp [e, eS, c.2]
    · exact Finset.prod_congr rfl fun c _ => by simp [e, eS, (Finset.mem_sdiff.mp c.2).2]
  have hsumB : ∑ uB : (c : {c // c ∈ B}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      ∏ c : {c // c ∈ B}, (tileP T).margin c.1 (uB c) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun c _ => (tileP T).margin_sum_one c.1
  refine Finset.sum_congr rfl fun uA _ => ?_
  have hrew : ∀ uB, (∏ c : {c // c ∈ S}, (tileP T).margin c.1 (e (uA, uB) c)) •
      g (fun c => e (uA, uB) ⟨c.1, hA c.2⟩) =
      (∏ c : {c // c ∈ B}, (tileP T).margin c.1 (uB c)) •
        ((∏ c : {c // c ∈ A}, (tileP T).margin c.1 (uA c)) • g uA) := fun uB => by
    rw [hprod uA uB, mul_comm, mul_smul]
    congr 3; funext c; simp [e, c.2]
  simp_rw [hrew, ← Finset.sum_smul, hsumB, one_smul]

lemma rest_sum_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : TileConfig P H s l)
    (S : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : E) :
    ∑ u : (c : {c // c ∈ S}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      (∏ c : {c // c ∈ S}, (tileP T).margin c.1 (u c)) • v = v := by
  have h := rest_sum_subset_factor T S ∅ (Finset.empty_subset S) (fun _ => v)
  rw [h]; simp

lemma rest_sum_single_coord {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : TileConfig P H s l)
    (S : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)))
    {c₀ : TileCoord H.L T.numSlots T.U_phys (H.m - s)} (hc₀ : c₀ ∈ S)
    (g : TileVal H.L T.numSlots T.U_phys (H.m - s) c₀ → E) :
    ∑ u : (c : {c // c ∈ S}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      (∏ c : {c // c ∈ S}, (tileP T).margin c.1 (u c)) • g (u ⟨c₀, hc₀⟩) =
    ∑ b : TileVal H.L T.numSlots T.U_phys (H.m - s) c₀, (tileP T).margin c₀ b • g b := by
  have hsub : ({c₀} : Finset _) ⊆ S := Finset.singleton_subset_iff.mpr hc₀
  let e1 : TileVal H.L T.numSlots T.U_phys (H.m - s) c₀ ≃
      ((c : {c // c ∈ ({c₀} : Finset _)}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :=
    { toFun := fun b c => (Finset.mem_singleton.mp c.2).symm ▸ b
      invFun := fun u => u ⟨c₀, Finset.mem_singleton_self c₀⟩
      left_inv := fun _ => rfl
      right_inv := fun u => funext fun c => by rcases c with ⟨c, hc⟩; obtain rfl := Finset.mem_singleton.mp hc; rfl }
  have h := rest_sum_subset_factor T S {c₀} hsub (fun uA => g (uA ⟨c₀, Finset.mem_singleton_self c₀⟩))
  rw [h, ← Fintype.sum_equiv e1 _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have huniv : (Finset.univ : Finset {c // c ∈ ({c₀} : Finset _)}) = {⟨c₀, Finset.mem_singleton_self c₀⟩} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subtype.ext (Finset.mem_singleton.mp c.2)
  rw [huniv, Finset.prod_singleton]; rfl

/-- Prefix and coordinate extraction identities for `stepOverride`. -/
lemma stepOverride_props (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
      TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :
    let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
    runTilePrefix T st0 initSign A_pass k ω' = runTilePrefix T st0 initSign A_pass k ω ∧
    omegaLehmer T ω' ⟨k, hk⟩ = idx ∧
    omegaAuxBit T ω' ⟨k, hk⟩ = ξ := by
  intro ω'
  have hagree : ∀ c ∈ (runTilePrefix T st0 initSign A_pass k ω).readCoords, ω c = ω' c := fun c hc => by
    dsimp only [ω', stepOverride]
    have hns : c ≠ TileCoord.slot ⟨k, hk⟩ := fun h =>
      slot_not_mem_readCoords_before T st0 initSign A_pass k ω ⟨k, hk⟩ le_rfl (h ▸ hc)
    have hnr : c ∉ stepRestCoords T st0 initSign A_pass k hk ω := fun hr =>
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr)).2 hc
    rw [dite_eq_right hns, dite_eq_right hnr]
  have hpre_eq := (runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω ω' hagree).1.symm
  have hslot : ω' (.slot ⟨k, hk⟩) = (lehmerDecodeEquiv ⟨k, hk⟩).symm (idx, ξ) := by
    dsimp only [ω', stepOverride]; exact dite_eq_left rfl
  have hleh : omegaLehmer T ω' ⟨k, hk⟩ = idx := by
    unfold omegaLehmer; rw [hslot]
    exact congrArg Prod.fst ((lehmerDecodeEquiv ⟨k, hk⟩).apply_symm_apply (idx, ξ))
  have haux : omegaAuxBit T ω' ⟨k, hk⟩ = ξ := by
    unfold omegaAuxBit; rw [hslot]
    exact congrArg Prod.snd ((lehmerDecodeEquiv ⟨k, hk⟩).apply_symm_apply (idx, ξ))
  exact ⟨hpre_eq, hleh, haux⟩

lemma horizonFlipXor_succ {n : ℕ} (f : Fin (n + 1) → Bool) :
    horizonFlipXor f = xor (f 0) (horizonFlipXor (fun r : Fin n => f r.succ)) := by
  unfold horizonFlipXor
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]

lemma horizonFlipXor_cast {a b : ℕ} (h : a = b) (f : Fin a → Bool) :
    horizonFlipXor f = horizonFlipXor (fun r : Fin b => f (Fin.cast h.symm r)) := by
  subst h; rfl

private def restPhysBit (T : TileConfig P H s l)
    {Srest : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))}
    (u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1)
    {x : Torus3D H.L} (hx : x ∈ T.U_phys) (r : Fin (H.m - s))
    (hmem : TileCoord.phys ⟨x, hx⟩ r ∈ Srest) : Bool :=
  u ⟨TileCoord.phys ⟨x, hx⟩ r, hmem⟩

private lemma rest_prob_pair_tail (T : TileConfig P H s l)
    (Srest : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)))
    (hs1 : 1 ≤ s)
    {x y : Torus3D H.L} (hx_U : x ∈ T.U_phys) (hy_U : y ∈ T.U_phys)
    (hx0 : TileCoord.phys ⟨x, hx_U⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ Srest)
    (startOff : ℕ) (hstart : startOff ≤ 1)
    (hdisj : ∀ r : Fin (H.m - (s + startOff)),
      (TileCoord.phys ⟨y, hy_U⟩ ⟨startOff + r.val, by omega⟩ : TileCoord H.L T.numSlots T.U_phys (H.m - s)) ≠
        TileCoord.phys ⟨x, hx_U⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩)
    (hunr_y : ∀ r : Fin (H.m - (s + startOff)),
      (TileCoord.phys ⟨y, hy_U⟩ ⟨startOff + r.val, by omega⟩ : TileCoord H.L T.numSlots T.U_phys (H.m - s)) ∈ Srest) :
    (∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      if restPhysBit T u hx_U ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ hx0 = true ∧
          horizonFlipXor (fun r : Fin (H.m - (s + startOff)) =>
            restPhysBit T u hy_U ⟨startOff + r.val, by omega⟩ (hunr_y r)) = true
      then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) ≤
    4 * (T.t / H.lam ^ 2) ^ 2 := by
  classical
  let r0 : Fin (H.m - s) := ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩
  let k_len := H.m - (s + startOff)
  let c0 : TileCoord H.L T.numSlots T.U_phys (H.m - s) := .phys ⟨x, hx_U⟩ r0
  let cTail : Fin k_len → TileCoord H.L T.numSlots T.U_phys (H.m - s) :=
    fun r => .phys ⟨y, hy_U⟩ ⟨startOff + r.val, by omega⟩
  have hcTail_inj : Function.Injective cTail := fun r₁ r₂ heq => by
    have h1 : (⟨startOff + r₁.val, by omega⟩ : Fin (H.m - s)) = ⟨startOff + r₂.val, by omega⟩ := by injection heq
    exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
  let ATail : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) := Finset.univ.image cTail
  let A : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) := insert c0 ATail
  have hA_sub : A ⊆ Srest := fun c hc => by
    rcases Finset.mem_insert.mp hc with rfl | ht
    · exact hx0
    · rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩; exact hunr_y r
  have hc0_A : c0 ∈ A := Finset.mem_insert_self c0 ATail
  have hcT_A : ∀ r : Fin k_len, cTail r ∈ A := fun r =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem cTail (Finset.mem_univ r))
  have hq_eq : P.q ^ s = T.t / H.lam ^ 2 := by
    rw [H.lam_sq]; unfold TileConfig.t HorizonConfig.clock Replay.clockM
    field_simp [(Replay.lambdaSq_pos P.hσ0 P.hq0 P.hq_lt1 H.hm_pos).ne']
  have hhor_le : ∀ n : ℕ, s ≤ n → n ≤ H.m →
      (1 - Real.sqrt ((1 - P.q ^ n) / (1 - P.q ^ H.m))) / 2 ≤ 2 * (T.t / H.lam ^ 2) := fun n hsn hnm => by
    have h1 := (TrialUpdates.reversal_prob_to_horizon_le P.hq0 P.hq_lt1 hnm H.hm_pos).2
    have hqn : P.q ^ n ≤ P.q ^ s := pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hsn
    calc (1 - Real.sqrt ((1 - P.q ^ n) / (1 - P.q ^ H.m))) / 2
        ≤ P.q ^ n / (2 * (1 - P.q ^ H.m)) := h1
      _ ≤ P.q ^ s / (2 * (1 / 4)) := div_le_div₀ (pow_nonneg P.hq0.le s) hqn (by norm_num) (by linarith [H.hqm_le])
      _ = 2 * P.q ^ s := by ring
      _ = 2 * (T.t / H.lam ^ 2) := by rw [hq_eq]
  have hflip_le : Replay.flipProb P.q s ≤ 2 * (T.t / H.lam ^ 2) := by
    have hstep : Replay.flipProb P.q s ≤ (1 - Real.sqrt ((1 - P.q ^ s) / (1 - P.q ^ H.m))) / 2 := by
      unfold Replay.flipProb
      have hqm : P.q ^ H.m ≤ P.q ^ (s + 1) := pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le T.hs_lt
      have hratio : (1 - P.q ^ s) / (1 - P.q ^ H.m) ≤ (1 - P.q ^ s) / (1 - P.q ^ (s + 1)) :=
        div_le_div_of_nonneg_left (Replay.one_sub_pow_nonneg P.hq0.le P.hq_lt1.le s)
          (Replay.one_sub_pow_pos P.hq0 P.hq_lt1 (Nat.succ_pos s)) (by linarith)
      linarith [Real.sqrt_le_sqrt hratio]
    exact hstep.trans (hhor_le s le_rfl T.hs_lt.le)
  have hrew : (∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      if restPhysBit T u hx_U r0 hx0 = true ∧ horizonFlipXor (fun r : Fin k_len => restPhysBit T u hy_U ⟨startOff + r.val, by omega⟩ (hunr_y r)) = true
      then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) =
      ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)) •
          (if restPhysBit T (fun c : {c // c ∈ A} => u ⟨c.1, hA_sub c.2⟩) hx_U r0 hc0_A = true ∧
              horizonFlipXor (fun r : Fin k_len => restPhysBit T (fun c : {c // c ∈ A} => u ⟨c.1, hA_sub c.2⟩) hy_U ⟨startOff + r.val, by omega⟩ (hcT_A r)) = true
           then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun u _ => by
      have hcond : (restPhysBit T u hx_U r0 hx0 = true ∧
            horizonFlipXor (fun r : Fin k_len => restPhysBit T u hy_U ⟨startOff + r.val, by omega⟩ (hunr_y r)) = true) ↔
          (restPhysBit T (fun c : {c // c ∈ A} => u ⟨c.1, hA_sub c.2⟩) hx_U r0 hc0_A = true ∧
            horizonFlipXor (fun r : Fin k_len => restPhysBit T (fun c : {c // c ∈ A} => u ⟨c.1, hA_sub c.2⟩) hy_U ⟨startOff + r.val, by omega⟩ (hcT_A r)) = true) := Iff.rfl
      by_cases hc : restPhysBit T u hx_U r0 hx0 = true ∧
          horizonFlipXor (fun r : Fin k_len => restPhysBit T u hy_U ⟨startOff + r.val, by omega⟩ (hunr_y r)) = true
      · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), smul_eq_mul, mul_one]
      · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc), smul_eq_mul, mul_zero]
  rw [hrew, rest_sum_subset_factor T Srest A hA_sub (fun uA =>
    if restPhysBit T uA hx_U r0 hc0_A = true ∧
        horizonFlipXor (fun r : Fin k_len => restPhysBit T uA hy_U ⟨startOff + r.val, by omega⟩ (hcT_A r)) = true then (1 : ℝ) else 0)]
  let idxOf : ∀ (c : {c // c ∈ A}), c.1 ≠ c0 → Fin k_len := fun c hc =>
    Classical.choose (Finset.mem_image.mp ((Finset.mem_insert.mp c.2).resolve_left hc))
  have hidx_spec : ∀ (c : {c // c ∈ A}) (hc : c.1 ≠ c0), cTail (idxOf c hc) = c.1 := fun c hc =>
    (Classical.choose_spec (Finset.mem_image.mp ((Finset.mem_insert.mp c.2).resolve_left hc))).2
  let eIdx : Unit ⊕ Fin k_len ≃ {c // c ∈ A} :=
    { toFun := Sum.elim (fun _ => ⟨c0, hc0_A⟩) (fun r => ⟨cTail r, hcT_A r⟩)
      invFun := fun c => if hc : c.1 = c0 then Sum.inl () else Sum.inr (idxOf c hc)
      left_inv := fun z => by
        cases z with
        | inl u => cases u; simp
        | inr r =>
          have hne : cTail r ≠ c0 := hdisj r
          change (if hc : cTail r = c0 then Sum.inl () else Sum.inr (idxOf ⟨cTail r, hcT_A r⟩ hc)) = Sum.inr r
          rw [dite_eq_right hne]; exact congrArg Sum.inr (hcTail_inj (hidx_spec _ hne))
      right_inv := fun c => by
        by_cases hc : c.1 = c0
        · simp only [dite_eq_left hc, Sum.elim_inl]; exact Subtype.ext hc.symm
        · simp only [dite_eq_right hc, Sum.elim_inr]; exact Subtype.ext (hidx_spec c hc) }
  let eA : (Bool × (Fin k_len → Bool)) ≃ ((c : {c // c ∈ A}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) :=
    { toFun := fun p c => if hc : c.1 = c0 then hc ▸ p.1 else (hidx_spec c hc) ▸ p.2 (idxOf c hc)
      invFun := fun uA => (uA ⟨c0, hc0_A⟩, fun r => uA ⟨cTail r, hcT_A r⟩)
      left_inv := fun ⟨b, f⟩ => Prod.ext (by simp) (funext fun r => by
        have hne : cTail r ≠ c0 := hdisj r
        have hreq : idxOf ⟨cTail r, hcT_A r⟩ hne = r := hcTail_inj (hidx_spec ⟨cTail r, hcT_A r⟩ hne)
        dsimp only
        rw [dite_eq_right hne]
        have hcast : ∀ (r' : Fin k_len) (h : cTail r' = cTail r),
            (h ▸ (f r' : TileVal H.L T.numSlots T.U_phys (H.m - s) (cTail r')) : TileVal H.L T.numSlots T.U_phys (H.m - s) (cTail r)) = f r :=
          fun r' h => by cases hcTail_inj h; rfl
        exact hcast (idxOf ⟨cTail r, hcT_A r⟩ hne) (hidx_spec ⟨cTail r, hcT_A r⟩ hne))
      right_inv := fun uA => funext fun c => by
        by_cases hc : c.1 = c0
        · rcases c with ⟨c1, hc1⟩; dsimp only at hc; subst hc; simp
        · rcases c with ⟨c1, hc1⟩; dsimp only at hc ⊢; rw [dite_eq_right hc]
          have hcast : ∀ (r : Fin k_len) (h : cTail r = c1),
              (h ▸ uA ⟨cTail r, hcT_A r⟩ : TileVal H.L T.numSlots T.U_phys (H.m - s) c1) = uA ⟨c1, hc1⟩ :=
            fun r h => by subst h; rfl
          exact hcast (idxOf ⟨c1, hc1⟩ hc) (hidx_spec ⟨c1, hc1⟩ hc) }
  rw [← Fintype.sum_equiv eA _ _ (fun _ => rfl), Fintype.sum_prod_type]
  let P_f : Replay.FiniteProductSpace (Fin k_len) (fun _ => Bool) :=
    { margin := fun r b => Replay.flipStepWeight P.q ((s + startOff) + r.val) b
      margin_nonneg := fun r b => Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 _ b
      margin_sum_one := fun r => Replay.flipStepWeight_sum P.q _ }
  have heA0 : ∀ b f, restPhysBit T (eA (b, f)) hx_U r0 hc0_A = b := fun b f => congrArg Prod.fst (eA.left_inv (b, f))
  have heAT : ∀ b f r, restPhysBit T (eA (b, f)) hy_U ⟨startOff + r.val, by omega⟩ (hcT_A r) = f r :=
    fun b f r => congrFun (congrArg Prod.snd (eA.left_inv (b, f))) r
  have hprod_eA : ∀ (b : Bool) (f : Fin k_len → Bool),
      ∏ c : {c // c ∈ A}, (tileP T).margin c.1 (eA (b, f) c) = Replay.flipStepWeight P.q s b * P_f.prob f := fun b f => by
    rw [← Fintype.prod_equiv eIdx _ _ (fun _ => rfl), Fintype.prod_sum_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
    congr 1
    · change (tileP T).margin c0 (restPhysBit T (eA (b, f)) hx_U r0 hc0_A) = Replay.flipStepWeight P.q s b
      rw [heA0]; change Replay.flipStepWeight P.q (s + 0) b = Replay.flipStepWeight P.q s b; rw [add_zero]
    · unfold Replay.FiniteProductSpace.prob
      refine Finset.prod_congr rfl fun r _ => ?_
      change (tileP T).margin (cTail r) (restPhysBit T (eA (b, f)) hy_U ⟨startOff + r.val, by omega⟩ (hcT_A r)) =
        Replay.flipStepWeight P.q ((s + startOff) + r.val) (f r)
      rw [heAT]; change Replay.flipStepWeight P.q (s + (startOff + r.val)) (f r) = _; rw [add_assoc]
  have hsum_eval : ∑ b : Bool, ∑ f : Fin k_len → Bool,
      (∏ c : {c // c ∈ A}, (tileP T).margin c.1 (eA (b, f) c)) •
        (if restPhysBit T (eA (b, f)) hx_U r0 hc0_A = true ∧
            horizonFlipXor (fun r : Fin k_len => restPhysBit T (eA (b, f)) hy_U ⟨startOff + r.val, by omega⟩ (hcT_A r)) = true
         then (1 : ℝ) else 0) =
      Replay.flipProb P.q s * P_f.eventProb (Finset.univ.filter fun f => horizonFlipXor f = true) := by
    have hterm : ∀ b f, (∏ c : {c // c ∈ A}, (tileP T).margin c.1 (eA (b, f) c)) •
        (if restPhysBit T (eA (b, f)) hx_U r0 hc0_A = true ∧
            horizonFlipXor (fun r : Fin k_len => restPhysBit T (eA (b, f)) hy_U ⟨startOff + r.val, by omega⟩ (hcT_A r)) = true
         then (1 : ℝ) else 0) =
        (if b = true then Replay.flipStepWeight P.q s b else 0) * (if horizonFlipXor f = true then P_f.prob f else 0) := fun b f => by
      rw [hprod_eA b f, heA0 b f]; simp_rw [heAT b f]
      cases b <;> cases horizonFlipXor f <;> simp [smul_eq_mul]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, Replay.flipStepWeight]
    congr 1; unfold Replay.FiniteProductSpace.eventProb; rw [Finset.sum_filter]
  rw [hsum_eval]
  have hPf_le : P_f.eventProb (Finset.univ.filter fun f => horizonFlipXor f = true) ≤ 2 * (T.t / H.lam ^ 2) := by
    have hpeq := horizonFlipXor_prob_eq P.hq0 P.hq_lt1 (s + startOff) k_len (Or.inl (by omega))
    have hadd : (s + startOff) + k_len = H.m := by dsimp only [k_len]; have := T.hs_lt; omega
    rw [hadd] at hpeq; rw [hpeq]
    exact hhor_le (s + startOff) (Nat.le_add_right s startOff) (by have := T.hs_lt; omega)
  have h2nn : 0 ≤ 2 * (T.t / H.lam ^ 2) := mul_nonneg (by norm_num) (div_nonneg T.t_pos.le (sq_nonneg _))
  exact (mul_le_mul hflip_le hPf_le (P_f.eventProb_nonneg _) h2nn).trans_eq (by ring)

/-- Exact single-slot `omegaNextFlip` marginal & late-regime `E_1`/`E_2` event probability bounds
over `stepRestCoords`. -/
theorem rest_prob_phys0_and_late_E2 (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    {x : Torus3D H.L} (hx_rem : x ∈ (runTilePrefix T st0 initSign A_pass k ω).remSlots)
    (hx_act : x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let ωOf := stepOverride T st0 initSign A_pass k hk ω idx ξ
    let isE2 : TileOmega P H T → Prop := fun ω' =>
      omegaNextFlip T ω' x = true ∧
      (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
        ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
          omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)
    (∀ {E : Type} [AddCommGroup E] [Module ℝ E] (g : Bool → E),
      ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)) • g (omegaNextFlip T (ωOf u) x) =
      ∑ b : Bool, Replay.flipStepWeight P.q s b • g b) ∧
    (T.isLate = true → 1 ≤ s →
      Replay.flipProb P.q s ≤ 2 * T.t / H.lam ^ 2 ∧
      (∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        if isE2 (ωOf u) then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) ≤
        4 * ((((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) + 1) * (T.t / H.lam ^ 2) ^ 2 ∧
      ∀ ω' : TileOmega P H T, omegaNextFlip T ω' x = true → ¬ isE2 ω' →
        let cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
          st.savedSign (omegaFinalSign T st.savedSign ω') x
        cs.aborted = false ∧ cs.marked = {x} ∧
        omegaFinalSign T st.savedSign ω' x = !(st.savedSign x) ∧
        ∀ z ∈ cs.queried, z ≠ x → omegaFinalSign T st.savedSign ω' z = st.savedSign z) := by
  intro st Srest ωOf isE2
  classical
  have hx_tile : x ∈ T.Q_tile := (runTilePrefix_slot_and_guard_invariants T st0 initSign A_pass k ω).1 x hx_rem
  have hx_U : x ∈ T.U_phys := T.hK0_sub_U (T.hslots_sub_K0 hx_tile)
  have hinv := tile_readCoords_phys_invariant T st0 initSign A_pass k ω hk.le hnotstop
  have hx_nt : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx_act).2
  have hx_unr : ∀ r : Fin (H.m - s), TileCoord.phys ⟨x, hx_U⟩ r ∈ Srest := fun r =>
    Finset.mem_erase.mpr ⟨by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hinv.1 x hx_rem hx_nt hx_U r⟩⟩
  let r0 : Fin (H.m - s) := ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩
  have hnext_eq : ∀ u, omegaNextFlip T (ωOf u) x = restPhysBit T u hx_U r0 (hx_unr r0) := fun u => by
    simp only [omegaNextFlip, hx_U, ↓reduceDIte, ωOf, stepOverride, reduceCtorEq, restPhysBit]
    exact dite_eq_left (hx_unr r0)
  have hmarg_next : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (g : Bool → E),
      ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c)) • g (omegaNextFlip T (ωOf u) x) =
      ∑ b : Bool, Replay.flipStepWeight P.q s b • g b := by
    intro E _ _ g; simp_rw [hnext_eq]; unfold restPhysBit; rw [rest_sum_single_coord T Srest (hx_unr r0) g]
    refine Finset.sum_congr rfl fun b _ => ?_
    change Replay.flipStepWeight P.q (s + 0) b • g b = Replay.flipStepWeight P.q s b • g b; rw [add_zero]
  refine ⟨@hmarg_next, fun hlate hs1 => ?_⟩
  have hflip_le : Replay.flipProb P.q s ≤ 2 * T.t / H.lam ^ 2 := by
    have hq_eq : P.q ^ s = T.t / H.lam ^ 2 := by
      rw [H.lam_sq]; unfold TileConfig.t HorizonConfig.clock Replay.clockM
      field_simp [(Replay.lambdaSq_pos P.hσ0 P.hq0 P.hq_lt1 H.hm_pos).ne']
    have hstep : Replay.flipProb P.q s ≤ (1 - Real.sqrt ((1 - P.q ^ s) / (1 - P.q ^ H.m))) / 2 := by
      unfold Replay.flipProb
      have hqm : P.q ^ H.m ≤ P.q ^ (s + 1) := pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le T.hs_lt
      have hratio : (1 - P.q ^ s) / (1 - P.q ^ H.m) ≤ (1 - P.q ^ s) / (1 - P.q ^ (s + 1)) :=
        div_le_div_of_nonneg_left (Replay.one_sub_pow_nonneg P.hq0.le P.hq_lt1.le s)
          (Replay.one_sub_pow_pos P.hq0 P.hq_lt1 (Nat.succ_pos s)) (by linarith)
      linarith [Real.sqrt_le_sqrt hratio]
    have h1 := (TrialUpdates.reversal_prob_to_horizon_le P.hq0 P.hq_lt1 T.hs_lt.le H.hm_pos).2
    have h2 : P.q ^ s / (2 * (1 - P.q ^ H.m)) ≤ 2 * P.q ^ s := by
      calc P.q ^ s / (2 * (1 - P.q ^ H.m))
          ≤ P.q ^ s / (2 * (1 / 4)) := div_le_div₀ (pow_nonneg P.hq0.le s) le_rfl (by norm_num) (by linarith [H.hqm_le])
        _ = 2 * P.q ^ s := by ring
    exact (hstep.trans (h1.trans h2)).trans_eq (by rw [hq_eq]; ring)
  refine ⟨hflip_le, ?_, ?_⟩
  · let BallX : Finset (Torus3D H.L) :=
      st.curSt.activeSet.filter fun z => z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0
    have hBall_card : (BallX.card : ℝ) ≤ (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) := by
      have hsub : BallX ⊆ Finset.univ.filter (fun z => ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0) :=
        fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (card_torusLinfBall_le H.L x ((T.B_cap + 1) * T.R0))
    have hpt_union : ∀ u, (if isE2 (ωOf u) then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) ≤
        (if omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) x = st.savedSign x
          then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) +
        ∑ z ∈ BallX, (if omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) z ≠ st.savedSign z
          then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) := fun u => by
      have hw_nn : 0 ≤ ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) :=
        Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 _
      have hsum_nn : 0 ≤ ∑ z ∈ BallX, (if omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) z ≠ st.savedSign z
          then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      have hret_nn : 0 ≤ (if omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) x = st.savedSign x
          then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) := by split_ifs <;> linarith
      by_cases hE2 : isE2 (ωOf u)
      · rw [ite_eq_left hE2]
        rcases hE2 with ⟨hf, hret | ⟨z, hzA, hzx, hzd, hzm⟩⟩
        · rw [ite_eq_left ⟨hf, hret⟩]; linarith
        · have hzB : z ∈ BallX := Finset.mem_filter.mpr ⟨hzA, hzx, hzd⟩
          have h1 := Finset.single_le_sum (f := fun z' => if omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) z' ≠ st.savedSign z'
              then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0)
            (fun _ _ => by split_ifs <;> linarith) hzB
          rw [ite_eq_left ⟨hf, hzm⟩] at h1; linarith
      · rw [ite_eq_right hE2]; linarith
    have hret_bd : (∑ u, if omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) x = st.savedSign x
        then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) ≤ 4 * (T.t / H.lam ^ 2) ^ 2 := by
      have hs_lt := T.hs_lt
      have hlen : H.m - s = (H.m - (s + 1)) + 1 := by omega
      have hiff : ∀ u, (omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) x = st.savedSign x) ↔
          (restPhysBit T u hx_U r0 (hx_unr r0) = true ∧
            horizonFlipXor (fun r : Fin (H.m - (s + 1)) =>
              restPhysBit T u hx_U ⟨1 + r.val, by omega⟩ (hx_unr ⟨1 + r.val, by omega⟩)) = true) := fun u => by
        rw [hnext_eq u]; simp only [omegaFinalSign, hx_U, ↓reduceDIte]
        let fx : Fin (H.m - s) → Bool := fun r => ωOf u (.phys ⟨x, hx_U⟩ r)
        have hsame : horizonFlipXor fx = horizonFlipXor (fun r : Fin ((H.m - (s + 1)) + 1) => fx (Fin.cast hlen.symm r)) :=
          horizonFlipXor_cast hlen fx
        have htail_eq : (fun r : Fin (H.m - (s + 1)) => fx (Fin.cast hlen.symm r.succ)) =
            (fun r : Fin (H.m - (s + 1)) => restPhysBit T u hx_U ⟨1 + r.val, by omega⟩ (hx_unr ⟨1 + r.val, by omega⟩)) := by
          funext r
          have h1 : (Fin.cast hlen.symm r.succ : Fin (H.m - s)) = ⟨1 + r.val, by omega⟩ := Fin.ext (by simp [add_comm])
          dsimp only [fx]; rw [h1]; simp only [ωOf, stepOverride, reduceCtorEq, restPhysBit]; exact dite_eq_left (hx_unr ⟨1 + r.val, by omega⟩)
        have h0_eq : fx (Fin.cast hlen.symm 0) = restPhysBit T u hx_U r0 (hx_unr r0) := by
          have h0 : (Fin.cast hlen.symm 0 : Fin (H.m - s)) = r0 := Fin.ext rfl
          dsimp only [fx]; rw [h0]; simp only [ωOf, stepOverride, reduceCtorEq, restPhysBit]; exact dite_eq_left (hx_unr r0)
        change restPhysBit T u hx_U r0 (hx_unr r0) = true ∧ xor (st.savedSign x) (horizonFlipXor fx) = st.savedSign x ↔ _
        rw [hsame, horizonFlipXor_succ, h0_eq, htail_eq]
        cases restPhysBit T u hx_U r0 (hx_unr r0) <;> cases st.savedSign x <;>
          cases horizonFlipXor (fun r : Fin (H.m - (s + 1)) => restPhysBit T u hx_U ⟨1 + r.val, by omega⟩ (hx_unr ⟨1 + r.val, by omega⟩)) <;> simp
      simp_rw [hiff]
      exact rest_prob_pair_tail T Srest hs1 hx_U hx_U (hx_unr r0) 1 le_rfl (fun r heq => by
        have h1 : (⟨1 + r.val, by omega⟩ : Fin (H.m - s)) = r0 := by injection heq
        have := congrArg Fin.val h1; dsimp only [r0] at this; omega) (fun r => hx_unr ⟨1 + r.val, by omega⟩)
    have hz_bd : ∀ z ∈ BallX,
        (∑ u, if omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) z ≠ st.savedSign z
          then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) ≤ 4 * (T.t / H.lam ^ 2) ^ 2 := fun z hz => by
      have hs_lt := T.hs_lt
      obtain ⟨hzA, hzx, hzd⟩ := Finset.mem_filter.mp hz
      have hz_U : z ∈ T.U_phys := (T.hU_cascade_closed x hx_tile z (by simpa [TileConfig.R0, TileConfig.t] using hzd)).1
      have hz_gt : ∀ r : Fin (H.m - s), 0 < r.val → TileCoord.phys ⟨z, hz_U⟩ r ∈ Srest := fun r hr =>
        Finset.mem_erase.mpr ⟨by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hinv.2 z hzA hz_U).1 r hr⟩⟩
      by_cases hz0 : TileCoord.phys ⟨z, hz_U⟩ r0 ∈ Srest
      · have hz_all : ∀ r : Fin (H.m - s), TileCoord.phys ⟨z, hz_U⟩ r ∈ Srest := fun r =>
          if h0 : r.val = 0 then (Fin.ext h0 : r = r0) ▸ hz0 else hz_gt r (Nat.pos_of_ne_zero h0)
        have hiff : ∀ u, (omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) z ≠ st.savedSign z) ↔
            (restPhysBit T u hx_U r0 (hx_unr r0) = true ∧
              horizonFlipXor (fun r : Fin (H.m - (s + 0)) =>
                restPhysBit T u hz_U ⟨0 + r.val, by omega⟩ (hz_all ⟨0 + r.val, by omega⟩)) = true) := fun u => by
          rw [hnext_eq u]; simp only [omegaFinalSign, hz_U, ↓reduceDIte]
          have hfeq : horizonFlipXor (fun r : Fin (H.m - s) => ωOf u (.phys ⟨z, hz_U⟩ r)) =
              horizonFlipXor (fun r : Fin (H.m - (s + 0)) => restPhysBit T u hz_U ⟨0 + r.val, by omega⟩ (hz_all ⟨0 + r.val, by omega⟩)) := by
            congr 1; funext r
            have hr : (⟨0 + r.val, by omega⟩ : Fin (H.m - s)) = r := Fin.ext (by simp)
            have hstep : ωOf u (.phys ⟨z, hz_U⟩ r) = restPhysBit T u hz_U r (hz_all r) := by
              simp only [ωOf, stepOverride, reduceCtorEq, ↓reduceDIte, restPhysBit]; exact dite_eq_left (hz_all r)
            rw [hstep]
            have hcast : ∀ (r' : Fin (H.m - s)) (hmem : TileCoord.phys ⟨z, hz_U⟩ r' ∈ Srest),
                r' = r → restPhysBit T u hz_U r (hz_all r) = restPhysBit T u hz_U r' hmem := fun r' _ h => by subst h; rfl
            exact hcast ⟨0 + r.val, by omega⟩ (hz_all ⟨0 + r.val, by omega⟩) hr
          rw [hfeq]; cases st.savedSign z <;> cases horizonFlipXor (fun r : Fin (H.m - (s + 0)) =>
            restPhysBit T u hz_U ⟨0 + r.val, by omega⟩ (hz_all ⟨0 + r.val, by omega⟩)) <;> simp
        simp_rw [hiff]
        exact rest_prob_pair_tail T Srest hs1 hx_U hz_U (hx_unr r0) 0 (Nat.zero_le 1)
          (fun r heq => hzx (by injection heq with hsub; exact congrArg Subtype.val hsub)) (fun r => hz_all ⟨0 + r.val, by omega⟩)
      · have hz_read : TileCoord.phys ⟨z, hz_U⟩ r0 ∈ st.readCoords := by
          by_contra hnr; exact hz0 (Finset.mem_erase.mpr ⟨by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnr⟩⟩)
        have hz0_false : ω (.phys ⟨z, hz_U⟩ r0) = false := (hinv.2 z hzA hz_U).2 hz_read hlate hs1
        have hlen : H.m - s = (H.m - (s + 1)) + 1 := by omega
        have hr1_lt : ∀ r : Fin (H.m - (s + 1)), 1 + r.val < H.m - s := fun r => by have := r.isLt; omega
        have hiff : ∀ u, (omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) z ≠ st.savedSign z) ↔
            (restPhysBit T u hx_U r0 (hx_unr r0) = true ∧
              horizonFlipXor (fun r : Fin (H.m - (s + 1)) =>
                restPhysBit T u hz_U ⟨1 + r.val, hr1_lt r⟩ (hz_gt ⟨1 + r.val, hr1_lt r⟩ (by simp))) = true) := fun u => by
          rw [hnext_eq u]; simp only [omegaFinalSign, hz_U, ↓reduceDIte]
          let fz : Fin (H.m - s) → Bool := fun r => ωOf u (.phys ⟨z, hz_U⟩ r)
          have hsame : horizonFlipXor fz = horizonFlipXor (fun r : Fin ((H.m - (s + 1)) + 1) => fz (Fin.cast hlen.symm r)) :=
            horizonFlipXor_cast hlen fz
          have h0 : fz (Fin.cast hlen.symm 0) = false := by
            have heq0 : (Fin.cast hlen.symm 0 : Fin (H.m - s)) = r0 := Fin.ext rfl
            dsimp only [fz]; rw [heq0]; simp only [ωOf, stepOverride, reduceCtorEq]
            rw [dite_eq_right hz0]; exact hz0_false
          have hfeq : (fun r : Fin (H.m - (s + 1)) => fz (Fin.cast hlen.symm r.succ)) =
              (fun r : Fin (H.m - (s + 1)) => restPhysBit T u hz_U ⟨1 + r.val, hr1_lt r⟩ (hz_gt ⟨1 + r.val, hr1_lt r⟩ (by simp))) := by
            funext r
            have h1 : (Fin.cast hlen.symm r.succ : Fin (H.m - s)) = ⟨1 + r.val, hr1_lt r⟩ := Fin.ext (by simp [add_comm])
            dsimp only [fz]; rw [h1]; simp only [ωOf, stepOverride, reduceCtorEq, restPhysBit]
            exact dite_eq_left (hz_gt ⟨1 + r.val, hr1_lt r⟩ (by simp))
          change restPhysBit T u hx_U r0 (hx_unr r0) = true ∧ xor (st.savedSign z) (horizonFlipXor fz) ≠ st.savedSign z ↔ _
          rw [hsame, horizonFlipXor_succ, h0, Bool.false_xor, hfeq]
          cases st.savedSign z <;> cases horizonFlipXor (fun r : Fin (H.m - (s + 1)) =>
            restPhysBit T u hz_U ⟨1 + r.val, hr1_lt r⟩ (hz_gt ⟨1 + r.val, hr1_lt r⟩ (by simp))) <;> simp
        simp_rw [hiff]
        exact rest_prob_pair_tail T Srest hs1 hx_U hz_U (hx_unr r0) 1 le_rfl
          (fun r heq => hzx (by injection heq with hsub; exact congrArg Subtype.val hsub)) (fun r => hz_gt ⟨1 + r.val, hr1_lt r⟩ (by simp))
    calc (∑ u, if isE2 (ωOf u) then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0)
        ≤ (∑ u, if omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) x = st.savedSign x
            then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) +
          ∑ z ∈ BallX, (∑ u, if omegaNextFlip T (ωOf u) x = true ∧ omegaFinalSign T st.savedSign (ωOf u) z ≠ st.savedSign z
            then ∏ c : {c // c ∈ Srest}, (tileP T).margin c.1 (u c) else 0) := by
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun u _ => hpt_union u
      _ ≤ 4 * (T.t / H.lam ^ 2) ^ 2 + ∑ _z ∈ BallX, (4 * (T.t / H.lam ^ 2) ^ 2) :=
          add_le_add hret_bd (Finset.sum_le_sum hz_bd)
      _ = ((BallX.card : ℝ) + 1) * (4 * (T.t / H.lam ^ 2) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) + 1) * (4 * (T.t / H.lam ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * ((((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) + 1) * (T.t / H.lam ^ 2) ^ 2 := by ring
  · intro ω' hf hne2
    have hfin_x : omegaFinalSign T st.savedSign ω' x = !(st.savedSign x) := by
      have hneq : omegaFinalSign T st.savedSign ω' x ≠ st.savedSign x := fun h => hne2 ⟨hf, Or.inl h⟩
      cases h1 : omegaFinalSign T st.savedSign ω' x <;> cases h2 : st.savedSign x <;> simp_all
    have hno_other : ∀ z ∈ st.curSt.activeSet, z ≠ x → ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 →
        omegaFinalSign T st.savedSign ω' z = st.savedSign z := fun z hzA hzx hzd => by
      by_contra hne; exact hne2 ⟨hf, Or.inr ⟨z, hzA, hzx, hzd, hne⟩⟩
    let elig := st.curSt.activeSet \ st.curSt.pendingSet
    let step := bfsCascadeWave T.B_cap T.R0 elig st.savedSign (omegaFinalSign T st.savedSign ω')
    let iter : ℕ → CascadeState H.L := fun n =>
      Nat.rec { marked := {x}, frontier := {x}, queried := {x}, aborted := false } (fun _ prev => step prev) n
    have hwave1 : (iter 1).aborted = false ∧ (iter 1).marked = {x} ∧ (iter 1).frontier = ∅ := by
      change (step { marked := {x}, frontier := {x}, queried := {x}, aborted := false }).aborted = false ∧
        (step { marked := {x}, frontier := {x}, queried := {x}, aborted := false }).marked = {x} ∧
        (step { marked := {x}, frontier := {x}, queried := {x}, aborted := false }).frontier = ∅
      unfold step bfsCascadeWave
      simp only [Bool.false_eq_true, Finset.singleton_ne_empty, or_self, ↓reduceIte]
      have hnm : ((elig.filter fun z => z ∉ ({x} : Finset _) ∧ ∃ u ∈ ({x} : Finset _), ResetGeom.torusLinfDist H.L u z ≤ T.R0).filter
          fun z => omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro ⟨hze, hzx, ⟨u, hux, hdu⟩⟩; subst hux
        exact not_not.mpr (hno_other z (Finset.mem_sdiff.mp hze).1 hzx (hdu.trans (Nat.le_mul_of_pos_left T.R0 (Nat.succ_pos _))))
      have hB_ne : T.B_cap ≠ 0 := by have := T.hB_ge; omega
      simp [hnm, hB_ne]
    have hfix : ∀ n, 1 ≤ n → (iter n).aborted = false ∧ (iter n).marked = {x} ∧ (iter n).frontier = ∅ := fun n hn => by
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; exact hwave1
        · obtain ⟨ha, hmk, hfr⟩ := ih (by omega)
          have heq : iter (m + 1) = iter m := by change step (iter m) = iter m; unfold step bfsCascadeWave; simp [hfr]
          rw [heq]; exact ⟨ha, hmk, hfr⟩
    have hcs_eq := hfix (T.B_cap + 1) (Nat.succ_pos _)
    refine ⟨hcs_eq.1, hcs_eq.2.1, hfin_x, fun z hz hzx => ?_⟩
    have hbi := bfsCascade_invariants T.B_cap T.R0 (by have := T.hB_ge; omega) elig st.savedSign (omegaFinalSign T st.savedSign ω') x
    have hzA : z ∈ st.curSt.activeSet := (hbi.1 z hz).elim (fun h => absurd h hzx) (fun h => (Finset.mem_sdiff.mp h).1)
    exact hno_other z hzA hzx (hbi.2.1 z hz)

/-- Elementary `σ` / `λ_m` / `reportMag` comparison bounds on `HorizonConfig`. -/
lemma sigma_sub_reportMag_le (H : HorizonConfig P) {s : ℕ} (_hs : s < H.m) :
    P.σ ≤ H.lam ∧ H.lam ≤ 1 ∧
    (∀ k ≤ H.m, Replay.reportMag P.σ P.q H.m k ≤ P.σ ∧
      P.σ - Replay.reportMag P.σ P.q H.m k ≤ Real.sqrt (H.clock k)) ∧
    (0 ≤ Replay.reportMag P.σ P.q H.m (s + 1) - Replay.reportMag P.σ P.q H.m s ∧
      Replay.reportMag P.σ P.q H.m (s + 1) - Replay.reportMag P.σ P.q H.m s ≤ Real.sqrt (P.w * H.clock s)) := by
  have hlam_ge : P.σ ≤ H.lam := by
    rw [← Real.sqrt_sq P.hσ0.le]; exact Real.sqrt_le_sqrt (Replay.lambdaSq_ge_sq P.hq0 P.hq_lt1 H.hm_pos)
  have hlam_le1 : H.lam ≤ 1 := by
    have h0 : Replay.lambdaSq P.σ P.q H.m ≤ 1 := by simpa [Replay.clockM_zero] using H.ht0_le1
    exact (Real.sqrt_le_sqrt h0).trans (by rw [Real.sqrt_one])
  have hdiff_sqrt : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → b ^ 2 - a ^ 2 ≤ c → b - a ≤ Real.sqrt c := fun {a b c} ha hab hsq => by
    have h1 : (b - a) ^ 2 ≤ c := by nlinarith
    exact Real.le_sqrt_of_sq_le h1
  have hk_bd : ∀ k ≤ H.m, Replay.reportMag P.σ P.q H.m k ≤ P.σ ∧
      P.σ - Replay.reportMag P.σ P.q H.m k ≤ Real.sqrt (H.clock k) := fun k hkm => by
    have hrm_sq := Replay.reportMag_sq (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos k
    have htm_sq : P.σ ^ 2 = Replay.lambdaSq P.σ P.q H.m * (1 - P.q ^ H.m) := by
      have := Replay.reportMag_sq (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos H.m
      rwa [Replay.reportMag_terminal P.hσ0.le P.hq0 P.hq_lt1 H.hm_pos] at this
    have hqle : P.q ^ H.m ≤ P.q ^ k := pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hkm
    have hlsq_nn := Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos
    have hle_sq : Replay.reportMag P.σ P.q H.m k ^ 2 ≤ P.σ ^ 2 := by rw [hrm_sq, htm_sq]; nlinarith
    have hle : Replay.reportMag P.σ P.q H.m k ≤ P.σ := by
      nlinarith [Replay.reportMag_nonneg P.σ P.q H.m k, P.hσ0]
    refine ⟨hle, hdiff_sqrt (Replay.reportMag_nonneg _ _ _ _) hle ?_⟩
    rw [htm_sq, hrm_sq]; unfold HorizonConfig.clock Replay.clockM
    nlinarith [pow_nonneg P.hq0.le H.m]
  have hstep_sq : Replay.reportMag P.σ P.q H.m (s + 1) ^ 2 - Replay.reportMag P.σ P.q H.m s ^ 2 = P.w * H.clock s := by
    rw [Replay.reportMag_sq P.hq0 P.hq_lt1 H.hm_pos (s + 1), Replay.reportMag_sq P.hq0 P.hq_lt1 H.hm_pos s]
    unfold HorizonConfig.clock Replay.clockM ScaleParams.w; rw [pow_succ]; ring
  have hstep_ge : Replay.reportMag P.σ P.q H.m s ≤ Replay.reportMag P.σ P.q H.m (s + 1) := by
    have hnn := mul_nonneg P.hw_pos.le (H.clock_pos s).le
    nlinarith [Replay.reportMag_nonneg P.σ P.q H.m s, Replay.reportMag_nonneg P.σ P.q H.m (s + 1)]
  exact ⟨hlam_ge, hlam_le1, hk_bd, sub_nonneg.mpr hstep_ge,
    hdiff_sqrt (Replay.reportMag_nonneg _ _ _ _) hstep_ge hstep_sq.le⟩

private lemma tile_aux_c_moments {P : ScaleParams} {C_pre C_c1 C_c2 C_c4 C_cmax : ℝ}
    {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T}
    (hC_pre : 1 ≤ C_pre) (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (htv : Real.sqrt T.t ≤ 1 / (2 * (1 + P.C_r / P.c_A) * (C_pre + P.C_r / P.c_A) + 1))
    (hC1 : C_pre + (P.C_r / P.c_A) ^ 2 * (C_pre + P.C_r / P.c_A) + 2 * (1 + P.C_r / P.c_A) ^ 3 * (C_pre + P.C_r / P.c_A) ^ 2 ≤ C_c1)
    (hC2 : (P.C_r / P.c_A) ^ 2 + 12 * (1 + P.C_r / P.c_A) ^ 3 * (C_pre + P.C_r / P.c_A) ≤ C_c2)
    (hC4 : 16 * (1 + P.C_r / P.c_A) ^ 4 ≤ C_c4) (hCm : 2 * (1 + P.C_r / P.c_A) ≤ C_cmax)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (haux_or : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) :
    let c_aux : Bool → ℂ := fun ξ => (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
    (∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖) ∧
    (∀ ξ : Bool, ‖c_aux ξ‖ ≤ C_cmax) ∧
    ‖((2⁻¹ : ℝ) : ℂ) * (c_aux true + c_aux false)‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
    ‖((2⁻¹ : ℝ) : ℂ) * ((c_aux true) ^ 2 + (c_aux false) ^ 2) - 1‖ ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
    |(2⁻¹ : ℝ) * (‖c_aux true‖ ^ 2 + ‖c_aux false‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
    (2⁻¹ : ℝ) * (‖c_aux true‖ ^ 4 + ‖c_aux false‖ ^ 4) ≤ C_c4 := by
  have ht_pos := T.t_pos; have hwt_pos : 0 < P.w * T.t := mul_pos P.hw_pos ht_pos
  have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_pre
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  set C_re : ℝ := P.C_r / P.c_A; set C_v : ℝ := 1 + C_re; set C_W : ℝ := C_pre + C_re
  have hCre_nn : 0 ≤ C_re := div_nonneg hCr.le P.hcA_pos.le
  have hCv_pos : 0 < C_v := by positivity
  have hCW_pos : 0 < C_W := by positivity
  have hsqt_le : Real.sqrt T.t ≤ T.t ^ Freedman.aStarPar := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have haux : (st.curSt.site x).kind = .auxiliary := haux_or.elim id (fun ha => hpre.hallAux_kind ha x hx_rem hx_act)
  have hnot_coup : (st.curSt.site x).kind ≠ .coupled := by rw [haux]; decide
  have hell_lo : P.c_A ≤ (st.curSt.site x).ℓ := (hpre.hell_bounds x hx_act haux).1
  have hell_pos : 0 < (st.curSt.site x).ℓ := lt_of_lt_of_le P.hcA_pos hell_lo
  have hrl_bd : ‖(st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)‖ ≤ C_re := by
    rw [norm_div, Complex.norm_of_nonneg hell_pos.le]
    exact div_le_div₀ hCr.le (hpre.hr_bounds x hx_act).2 P.hcA_pos hell_lo
  have hWxx_eq : tilePhysW T st x x = ((st.curSt.site x).ℓ : ℂ) * st.fullG x x := by
    have hA_eq : st.sqrtA x * st.sqrtA x = ((st.curSt.site x).ℓ : ℂ) := by simpa [tileSiteA, hnot_coup] using hpre.hsqA x hx_act
    unfold tilePhysW TrialUpdates.physW; simp only [hnot_coup, decide_false, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero]
    rw [mul_right_comm, hA_eq]
  have hU_bd : ‖tilePhysW T st x x - (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)‖ ≤ C_pre * T.t ^ Freedman.aStarPar := by
    simpa [tileDiagU, hnot_coup, Replay.U_aux, hWxx_eq] using hpre.hU_cap x hx_act
  have hW_bd : ‖tilePhysW T st x x‖ ≤ C_W := by
    have ht_a1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    have := norm_sub_norm_le (tilePhysW T st x x) ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))
    nlinarith
  have hv_le : ∀ ξ : Bool, ‖((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))‖ ≤ C_v * Real.sqrt (P.w * T.t) := fun ξ => by
    have h1 : ‖((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ = Real.sqrt (P.w * T.t) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; cases ξ <;> simp [Anderson3D.signVal]
    have hwt_le_sq : P.w * T.t ≤ Real.sqrt (P.w * T.t) := by
      have hle1 : P.w * T.t ≤ 1 := by nlinarith [P.hw_lt_quarter, P.hw_pos, ht1, ht_pos]
      have hsq1 : Real.sqrt (P.w * T.t) ≤ 1 := (Real.sqrt_le_sqrt hle1).trans (by rw [Real.sqrt_one])
      nlinarith [Real.mul_self_sqrt hwt_pos.le, Real.sqrt_nonneg (P.w * T.t)]
    have h2 : ‖((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))‖ ≤ C_re * Real.sqrt (P.w * T.t) := by
      rw [norm_mul, Complex.norm_of_nonneg hwt_pos.le]
      exact (mul_le_mul hwt_le_sq hrl_bd (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
    exact (norm_add_le _ _).trans (by linarith)
  have hsqrt_le : Real.sqrt (P.w * T.t) ≤ Real.sqrt T.t := Real.sqrt_le_sqrt (by nlinarith [P.hw_lt_quarter])
  have hprod_half : ∀ ξ : Bool, ‖(((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖ ≤ 1 / 2 := fun ξ => by
    rw [norm_mul, mul_div_assoc]
    have h1 := mul_le_mul ((hv_le ξ).trans (mul_le_mul_of_nonneg_left (hsqrt_le.trans htv) hCv_pos.le)) hW_bd (norm_nonneg _) (by positivity)
    have h2 : C_v * (1 / (2 * C_v * C_W + 1)) * C_W ≤ 1 / 2 := by
      have hpos : 0 < 2 * C_v * C_W + 1 := by positivity
      rw [show C_v * (1 / (2 * C_v * C_W + 1)) * C_W = (C_v * C_W) / (2 * C_v * C_W + 1) by ring, div_le_iff₀ hpos]; linarith
    exact h1.trans h2
  have hden_half : ∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖ := fun ξ => by
    have := norm_sub_norm_le (1 : ℂ) (-((((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
      ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x))
    rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith [hprod_half ξ]
  have haux_gam := TrialUpdates.aux_gamma_moments (tilePhysW T st x x) (st.curSt.site x).rExact (ell := (st.curSt.site x).ℓ)
    (w := P.w) (t := T.t) (lam := H.lam) (C_r := C_re) (C_W := C_W) (c₀ := 1 / 2)
    P.hw_pos (by linarith [P.hw_lt_quarter]) ht_pos ht1
    (by rw [H.lam_sq]; unfold TileConfig.t HorizonConfig.clock Replay.clockM; nlinarith [pow_le_one₀ P.hq0.le P.hq_lt1.le (n := s), Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos])
    (Real.sqrt_nonneg _) hrl_bd hCre_nn hW_bd hCW_pos.le (by norm_num)
    (fun b => by simpa only [Anderson3D.signVal, mul_div_assoc] using hden_half b)
    (fun b => by simpa only [Anderson3D.signVal, mul_div_assoc] using (hprod_half b).trans (by norm_num))
  have hγ_eq : ∀ ξ : Bool, (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 =
      ((((if ξ then (1 : ℝ) else -1) * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))) /
      (1 + ((((if ξ then (1 : ℝ) else -1) * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))) * tilePhysW T st x x) := fun ξ => by
    dsimp only [auxSlotUpdate]; rw [hWxx_eq, mul_div_assoc]; cases ξ <;> simp [Anderson3D.signVal]
  have hpt2 : ∀ ξ : Bool, ‖(auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ 2 * C_v := fun ξ => by
    rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), hγ_eq ξ, norm_div]
    have hnum : ‖(((if ξ then (1 : ℝ) else -1) * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))‖ ≤ C_v * Real.sqrt (P.w * T.t) := by
      simpa [Anderson3D.signVal] using hv_le ξ
    have hden : 1 / 2 ≤ ‖1 + ((((if ξ then (1 : ℝ) else -1) * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))) * tilePhysW T st x x‖ := by
      simpa [Anderson3D.signVal, mul_div_assoc] using hden_half ξ
    have h1 : ‖(((if ξ then (1 : ℝ) else -1) * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))‖ /
        ‖1 + ((((if ξ then (1 : ℝ) else -1) * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ))) * tilePhysW T st x x‖ ≤
        2 * C_v * Real.sqrt (P.w * T.t) :=
      (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq (mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hwt_pos).ne')
  have hm1_g : ‖∑ b : Bool, ((2⁻¹ : ℝ) : ℂ) * (auxSlotUpdate P T.t (st.curSt.site x) b (st.fullG x x)).2.2‖ ≤
      C_c1 * (P.w * T.t) * T.t ^ Freedman.aStarPar := by
    have hsum : ∑ b : Bool, ((2⁻¹ : ℝ) : ℂ) * (auxSlotUpdate P T.t (st.curSt.site x) b (st.fullG x x)).2.2 =
        (1 / 2 : ℂ) * ((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 +
          (auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2) := by
      rw [Fintype.sum_bool]; push_cast; ring
    rw [hsum]; simp_rw [hγ_eq]
    refine haux_gam.1.trans ?_
    have h1 : ‖tilePhysW T st x x - (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)‖ +
        (C_re ^ 2 * C_W + C_v ^ 3 * C_W ^ 2 / (1 / 2)) * Real.sqrt T.t ≤ C_c1 * T.t ^ Freedman.aStarPar := by
      rw [show C_v ^ 3 * C_W ^ 2 / (1 / 2) = 2 * C_v ^ 3 * C_W ^ 2 by ring]
      have hpos_coef : 0 ≤ C_re ^ 2 * C_W + 2 * C_v ^ 3 * C_W ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hsqt_le hpos_coef
      have h3 := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg ht_pos.le Freedman.aStarPar)
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hwt_pos.le).trans_eq (by ring)
  have hm2_g : ‖(∑ b : Bool, ((2⁻¹ : ℝ) : ℂ) * (auxSlotUpdate P T.t (st.curSt.site x) b (st.fullG x x)).2.2 ^ 2) - ((P.w * T.t : ℝ) : ℂ)‖ ≤
      C_c2 * (P.w * T.t) * T.t ^ Freedman.aStarPar := by
    have hsum : ∑ b : Bool, ((2⁻¹ : ℝ) : ℂ) * (auxSlotUpdate P T.t (st.curSt.site x) b (st.fullG x x)).2.2 ^ 2 =
        (1 / 2 : ℂ) * ((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 ^ 2 +
          (auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 ^ 2) := by
      rw [Fintype.sum_bool]; push_cast; ring
    rw [hsum]; simp_rw [hγ_eq]
    refine haux_gam.2.1.trans ?_
    rw [show C_re ^ 2 + 3 * C_v ^ 3 * C_W / (1 / 2 : ℝ) ^ 2 = C_re ^ 2 + 12 * C_v ^ 3 * C_W by ring]
    have hnn : 0 ≤ C_re ^ 2 + 12 * C_v ^ 3 * C_W := by positivity
    calc P.w * T.t * (C_re ^ 2 + 12 * C_v ^ 3 * C_W) * Real.sqrt T.t
        ≤ P.w * T.t * C_c2 * T.t ^ Freedman.aStarPar :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC2 hwt_pos.le) hsqt_le (Real.sqrt_nonneg _) (mul_nonneg hwt_pos.le (hnn.trans hC2))
      _ = C_c2 * (P.w * T.t) * T.t ^ Freedman.aStarPar := by ring
  have hm3_g : |(∑ b : Bool, (2⁻¹ : ℝ) * ‖(auxSlotUpdate P T.t (st.curSt.site x) b (st.fullG x x)).2.2‖ ^ 2) - P.w * T.t| ≤
      C_c2 * (P.w * T.t) * T.t ^ Freedman.aStarPar := by
    have hsum : ∑ b : Bool, (2⁻¹ : ℝ) * ‖(auxSlotUpdate P T.t (st.curSt.site x) b (st.fullG x x)).2.2‖ ^ 2 =
        (1 / 2 : ℝ) * (‖(auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2‖ ^ 2 +
          ‖(auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2‖ ^ 2) := by
      rw [Fintype.sum_bool]; ring
    rw [hsum]; simp_rw [hγ_eq]
    refine haux_gam.2.2.1.trans ?_
    rw [show C_re ^ 2 + 3 * C_v ^ 3 * C_W / (1 / 2 : ℝ) ^ 2 = C_re ^ 2 + 12 * C_v ^ 3 * C_W by ring]
    have hnn : 0 ≤ C_re ^ 2 + 12 * C_v ^ 3 * C_W := by positivity
    calc P.w * T.t * (C_re ^ 2 + 12 * C_v ^ 3 * C_W) * Real.sqrt T.t
        ≤ P.w * T.t * C_c2 * T.t ^ Freedman.aStarPar :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC2 hwt_pos.le) hsqt_le (Real.sqrt_nonneg _) (mul_nonneg hwt_pos.le (hnn.trans hC2))
      _ = C_c2 * (P.w * T.t) * T.t ^ Freedman.aStarPar := by ring
  have hm4_g : ∑ b : Bool, (2⁻¹ : ℝ) * ‖(auxSlotUpdate P T.t (st.curSt.site x) b (st.fullG x x)).2.2‖ ^ 4 ≤
      (16 * C_v ^ 4) * (P.w * T.t) * H.lam ^ 2 := by
    have hsum : ∑ b : Bool, (2⁻¹ : ℝ) * ‖(auxSlotUpdate P T.t (st.curSt.site x) b (st.fullG x x)).2.2‖ ^ 4 =
        (1 / 2 : ℝ) * (‖(auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2‖ ^ 4 +
          ‖(auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2‖ ^ 4) := by
      rw [Fintype.sum_bool]; ring
    rw [hsum]; simp_rw [hγ_eq]
    exact (haux_gam.2.2.2 4 (by norm_num)).trans_eq (by ring)
  have hnc := TrialUpdates.normalized_c_moments Finset.univ (fun _ : Bool => (2⁻¹ : ℝ))
    (fun b => (auxSlotUpdate P T.t (st.curSt.site x) b (st.fullG x x)).2.2)
    P.hw_pos ht_pos hm1_g hm2_g hm3_g hm4_g
  have h4_pt : (2⁻¹ : ℝ) * (‖(auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 4 +
      ‖(auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 4) ≤ C_c4 := by
    have hp4 : ∀ ξ : Bool, ‖(auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 4 ≤ 16 * C_v ^ 4 := fun ξ =>
      (pow_le_pow_left₀ (norm_nonneg _) (hpt2 ξ) 4).trans_eq (by ring)
    linarith [hp4 true, hp4 false]
  refine ⟨hden_half, fun ξ => (hpt2 ξ).trans hCm, ?_, ?_, ?_, h4_pt⟩
  · have h1 := hnc.1; rw [Fintype.sum_bool] at h1
    rw [mul_add]
    have hC1_nn : 0 ≤ C_c1 := le_trans (by positivity) hC1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hC1_nn) (Real.rpow_nonneg ht_pos.le _))
  · have h2 := hnc.2.1; rw [Fintype.sum_bool] at h2; simpa only [mul_add] using h2
  · have h3 := hnc.2.2.1; rw [Fintype.sum_bool] at h3; simpa only [mul_add] using h3

private lemma tile_coupled_c_moments {P : ScaleParams} {C_pre C_c1 C_c2 C_c4 C_cmax : ℝ}
    {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T}
    (hC_pre : 1 ≤ C_pre) (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (hlam_le : H.lam ≤ 1 / (4 * (P.C_r + C_pre)))
    (hC1 : 2 * C_pre ≤ C_c1) (hC2 : 24 * C_pre ≤ C_c2)
    (hC4 : 64 / P.w ≤ C_c4) (hCm : 4 / Real.sqrt P.w ≤ C_cmax)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hcoup : (st.curSt.site x).kind = .coupled) :
    let Δ : Bool → ℝ := fun b => (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1
    let γ : Bool → ℂ := fun b => (Δ b : ℂ) / (1 + (Δ b : ℂ) * tileDiagU T st x)
    let c_id : Bool → ℂ := fun b => γ b / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
    (∀ b : Bool, 1 / 2 ≤ ‖1 - (Δ b : ℂ) * (st.curSt.site x).rExact‖ ∧ 1 / 2 ≤ ‖1 + (Δ b : ℂ) * tileDiagU T st x‖) ∧
    ‖c_id false‖ ≤ 2 ∧ (∀ b : Bool, ‖c_id b‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) ∧
    (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar) ∧
      ∀ b : Bool, ‖c_id b‖ ≤ C_cmax * T.t ^ (Freedman.aPar - 1 / 2)) ∧
    ‖∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * c_id b‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
    ‖(∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * (c_id b) ^ 2) - 1‖ ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
    |(∑ b : Bool, Replay.flipStepWeight P.q s b * ‖c_id b‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
    ∑ b : Bool, Replay.flipStepWeight P.q s b * ‖c_id b‖ ^ 4 ≤ C_c4 * H.lam ^ 2 / T.t := by
  have ht_pos := T.t_pos; have hwt_pos : 0 < P.w * T.t := mul_pos P.hw_pos ht_pos
  have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_pre
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hclk : (st.curSt.site x).clockIdx = s := hpre.hclock_rem x hx_rem hcoup
  have ha_eq : (st.curSt.site x).a = Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := by
    simpa [hclk] using (hpre.hcoup_cons x hx_act hcoup).2
  have hs_sq : (Anderson3D.signVal (st.savedSign x)) ^ 2 = 1 := by cases st.savedSign x <;> simp [Anderson3D.signVal]
  have hΔ_eq : ∀ b : Bool, (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 =
      Replay.reportVal P.σ P.q H.m (s + 1) (if b then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
      Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := fun b => by
    dsimp only [coupledSlotUpdate]; rw [ha_eq]; unfold Replay.reportVal
    cases st.savedSign x <;> cases b <;> simp [Anderson3D.signVal]
  have hsr := sigma_sub_reportMag_le H T.hs_lt
  have hΔ_le : ∀ b : Bool, |(coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1| ≤ 2 * H.lam := fun b => by
    rw [hΔ_eq b]; unfold Replay.reportVal
    have h1 : |Replay.reportMag P.σ P.q H.m (s + 1)| ≤ H.lam := by
      rw [abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]; exact (hsr.2.2.1 (s + 1) T.hs_lt).1.trans hsr.1
    have h2 : |Replay.reportMag P.σ P.q H.m s| ≤ H.lam := by
      rw [abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]; exact (hsr.2.2.1 s T.hs_lt.le).1.trans hsr.1
    have hsb1 : |if b then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)| = 1 := by
      cases st.savedSign x <;> cases b <;> simp [Anderson3D.signVal]
    have hsb2 : |Anderson3D.signVal (st.savedSign x)| = 1 := by cases st.savedSign x <;> simp [Anderson3D.signVal]
    have htri := abs_sub ((if b then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) * Replay.reportMag P.σ P.q H.m (s + 1))
      (Anderson3D.signVal (st.savedSign x) * Replay.reportMag P.σ P.q H.m s)
    rw [abs_mul, abs_mul, hsb1, hsb2, one_mul, one_mul] at htri; linarith
  have hU_a := hpre.hU_cap x hx_act
  have hU_bd : ‖tileDiagU T st x‖ ≤ C_pre := by
    have hta1 : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    nlinarith
  have hlam_cr : 2 * H.lam * (P.C_r + C_pre) ≤ 1 / 2 := by
    have hpos : 0 < P.C_r + C_pre := by positivity
    calc 2 * H.lam * (P.C_r + C_pre)
        ≤ 2 * (1 / (4 * (P.C_r + C_pre))) * (P.C_r + C_pre) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_le (by norm_num)) hpos.le
      _ = 1 / 2 := by field_simp [hpos.ne']; ring
  have hden_both : ∀ b : Bool,
      1 / 2 ≤ ‖1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
      1 / 2 ≤ ‖1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x‖ := fun b => by
    have hpr : ‖((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hΔ_le b) (hpre.hr_bounds x hx_act).2 (norm_nonneg _) (by positivity)).trans (by nlinarith)
    have hpU : ‖((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hΔ_le b) hU_bd (norm_nonneg _) (by positivity)).trans (by nlinarith)
    constructor
    · have := norm_sub_norm_le (1 : ℂ) (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * (st.curSt.site x).rExact)
      rw [norm_one] at this; linarith
    · have := norm_sub_norm_le (1 : ℂ) (-(((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x))
      rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
  have hc_false : ‖((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) false).2.2.1 : ℂ) /
      (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) false).2.2.1 : ℂ) * tileDiagU T st x) /
      ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ 2 := by
    have hΔf : |(coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) false).2.2.1| ≤ Real.sqrt (P.w * T.t) := by
      rw [hΔ_eq false]; unfold Replay.reportVal; simp only [Bool.false_eq_true, ↓reduceIte, ← mul_sub, abs_mul]
      have hs1 : |Anderson3D.signVal (st.savedSign x)| = 1 := by cases st.savedSign x <;> simp [Anderson3D.signVal]
      rw [hs1, one_mul, abs_of_nonneg hsr.2.2.2.1]; exact hsr.2.2.2.2
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := (div_le_div₀ (Real.sqrt_nonneg _) hΔf (by norm_num) (hden_both false).2).trans_eq (by ring : Real.sqrt (P.w * T.t) / (1 / 2) = 2 * Real.sqrt (P.w * T.t))
    exact (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq (mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hwt_pos).ne')
  have hc_any : ∀ b : Bool, ‖((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) /
      (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x) /
      ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ C_cmax * (H.lam / Real.sqrt T.t) := fun b => by
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul P.hw_pos.le]
    have h1 := (div_le_div₀ (by positivity) (hΔ_le b) (by norm_num) (hden_both b).2).trans_eq (by ring : 2 * H.lam / (1 / 2) = 4 * H.lam)
    have h2 : (4 * H.lam) / (Real.sqrt P.w * Real.sqrt T.t) = (4 / Real.sqrt P.w) * (H.lam / Real.sqrt T.t) := by ring
    exact ((div_le_div_of_nonneg_right h1 (by positivity)).trans_eq h2).trans
      (mul_le_mul_of_nonneg_right hCm (div_nonneg hlam_nn (Real.sqrt_nonneg _)))
  have hnotlate : ¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar) ∧
      ∀ b : Bool, ‖((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) /
        (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x) /
        ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ C_cmax * T.t ^ (Freedman.aPar - 1 / 2) := fun hnl => by
    have hlam_a : H.lam ≤ T.t ^ Freedman.aPar := by
      by_cases hs0 : s = 0
      · have ht_eq : T.t = H.lam ^ 2 := by
          rw [H.lam_sq]; unfold TileConfig.t HorizonConfig.clock; rw [hs0, Replay.clockM_zero]
        have h1 : H.lam = Real.sqrt T.t := by rw [ht_eq, Real.sqrt_sq hlam_nn]
        rw [h1, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar; norm_num)
      · exact le_of_not_gt fun hgt => hnl ⟨by unfold TileConfig.isLate; simp [hgt], Nat.pos_of_ne_zero hs0⟩
    have hsq : H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar) := by
      have h1 := pow_le_pow_left₀ hlam_nn hlam_a 2
      rwa [← Real.rpow_natCast (T.t ^ Freedman.aPar) 2, ← Real.rpow_mul ht_pos.le,
        show Freedman.aPar * ((2 : ℕ) : ℝ) = 2 * Freedman.aPar by push_cast; ring] at h1
    refine ⟨hsq, fun b => (hc_any b).trans (mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) hCm))⟩
    rw [Real.sqrt_eq_rpow, Real.rpow_sub ht_pos]
    exact div_le_div_of_nonneg_right hlam_a (Real.rpow_nonneg ht_pos.le _)
  have hcm := TrialUpdates.coupled_replay_clock_gamma_moments (m := H.m) (n := s) P.hσ0 P.hq0 P.hq_lt1 H.hm_pos hs_sq hsr.2.1
    (tileDiagU T st x) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun b => by rw [← hΔ_eq b]; exact (hden_both b).2)
    (fun b => by
      rw [← hΔ_eq b, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact ((mul_le_mul (hΔ_le b) hU_bd (norm_nonneg _) (by positivity)).trans (show 2 * H.lam * C_pre ≤ 1 / 2 by nlinarith)).trans (by norm_num))
  have hwt_def : (1 - P.q) * Replay.clockM P.σ P.q H.m s = P.w * T.t := rfl
  let γC : Bool → ℂ := fun b =>
    ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) /
      (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x)
  have hγC_eq : ∀ b : Bool,
      ((Replay.reportVal P.σ P.q H.m (s + 1) (if b then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
        Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) : ℝ) : ℂ) /
      (1 + ((Replay.reportVal P.σ P.q H.m (s + 1) (if b then -Anderson3D.signVal (st.savedSign x) else Anderson3D.signVal (st.savedSign x)) -
        Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) : ℝ) : ℂ) * tileDiagU T st x) = γC b := fun b => by
    dsimp only [γC]; rw [hΔ_eq b]
  have hm1 : ‖∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * γC b‖ ≤
      C_c1 * (P.w * T.t) * T.t ^ Freedman.aStarPar := by
    have h1 := hcm.1; dsimp only at h1; rw [hwt_def] at h1
    have hsum : ∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * γC b =
        ∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * _ := Finset.sum_congr rfl fun b _ => by rw [← hγC_eq b]
    rw [hsum]; refine h1.trans ?_
    calc (1 / (1 / 2 : ℝ)) * (P.w * T.t) * ‖tileDiagU T st x‖
        ≤ 2 * (P.w * T.t) * (C_pre * T.t ^ Freedman.aStarPar) :=
          (mul_le_mul_of_nonneg_left hU_a (by positivity)).trans_eq' (by ring)
      _ = (2 * C_pre) * (P.w * T.t) * T.t ^ Freedman.aStarPar := by ring
      _ ≤ C_c1 * (P.w * T.t) * T.t ^ Freedman.aStarPar :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hwt_pos.le) (Real.rpow_nonneg ht_pos.le _)
  have hm2 : ‖(∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * (γC b) ^ 2) - ((P.w * T.t : ℝ) : ℂ)‖ ≤
      C_c2 * (P.w * T.t) * T.t ^ Freedman.aStarPar := by
    have h2 := hcm.2.1; dsimp only at h2; rw [hwt_def] at h2
    have hsum : ∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * (γC b) ^ 2 =
        ∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * _ ^ 2 := Finset.sum_congr rfl fun b _ => by rw [← hγC_eq b]
    rw [hsum]; refine h2.trans ?_
    calc (6 / (1 / 2 : ℝ) ^ 2) * (P.w * T.t) * ‖tileDiagU T st x‖
        ≤ 24 * (P.w * T.t) * (C_pre * T.t ^ Freedman.aStarPar) :=
          (mul_le_mul_of_nonneg_left hU_a (by positivity)).trans_eq' (by ring)
      _ = (24 * C_pre) * (P.w * T.t) * T.t ^ Freedman.aStarPar := by ring
      _ ≤ C_c2 * (P.w * T.t) * T.t ^ Freedman.aStarPar :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hwt_pos.le) (Real.rpow_nonneg ht_pos.le _)
  have hm3 : |(∑ b : Bool, Replay.flipStepWeight P.q s b * ‖γC b‖ ^ 2) - P.w * T.t| ≤
      C_c2 * (P.w * T.t) * T.t ^ Freedman.aStarPar := by
    have h3 := hcm.2.2.1; dsimp only at h3; rw [hwt_def] at h3
    have hsum : ∑ b : Bool, Replay.flipStepWeight P.q s b * ‖γC b‖ ^ 2 =
        ∑ b : Bool, Replay.flipStepWeight P.q s b * ‖_‖ ^ 2 := Finset.sum_congr rfl fun b _ => by rw [← hγC_eq b]
    rw [hsum]; refine h3.trans ?_
    calc (6 / (1 / 2 : ℝ) ^ 2) * (P.w * T.t) * ‖tileDiagU T st x‖
        ≤ 24 * (P.w * T.t) * (C_pre * T.t ^ Freedman.aStarPar) :=
          (mul_le_mul_of_nonneg_left hU_a (by positivity)).trans_eq' (by ring)
      _ = (24 * C_pre) * (P.w * T.t) * T.t ^ Freedman.aStarPar := by ring
      _ ≤ C_c2 * (P.w * T.t) * T.t ^ Freedman.aStarPar :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hwt_pos.le) (Real.rpow_nonneg ht_pos.le _)
  have hm4 : ∑ b : Bool, Replay.flipStepWeight P.q s b * ‖γC b‖ ^ 4 ≤ 64 * (P.w * T.t) * H.lam ^ 2 := by
    have h4 := hcm.2.2.2 4 (by norm_num); dsimp only at h4; rw [hwt_def] at h4
    have hsum : ∑ b : Bool, Replay.flipStepWeight P.q s b * ‖γC b‖ ^ 4 =
        ∑ b : Bool, Replay.flipStepWeight P.q s b * ‖_‖ ^ 4 := Finset.sum_congr rfl fun b _ => by rw [← hγC_eq b]
    rw [hsum]; exact h4.trans_eq (by change ((2 : ℝ) ^ (4 - 2) / (1 / 2 : ℝ) ^ 4) * (P.w * T.t) * H.lam ^ (4 - 2) = _; ring)
  have hnc := TrialUpdates.normalized_c_moments Finset.univ (Replay.flipStepWeight P.q s) γC
    P.hw_pos ht_pos hm1 hm2 hm3 hm4
  have hsqrt_le : Real.sqrt (P.w * T.t) ≤ Real.sqrt T.t := Real.sqrt_le_sqrt (by nlinarith [P.hw_lt_quarter])
  refine ⟨hden_both, hc_false, hc_any, hnotlate,
    hnc.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (le_trans (by positivity) hC1)) (Real.rpow_nonneg ht_pos.le _)),
    hnc.2.1, hnc.2.2.1,
    hnc.2.2.2.trans (by
      rw [show 64 * H.lam ^ 2 / (P.w * T.t) = (64 / P.w) * H.lam ^ 2 / T.t by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC4 (sq_nonneg _)) ht_pos.le)⟩

/-- **Unified Single-Slot Schur Denominator & Normalized `c` Moment Bounds**:
gives `K_0`, `D_xx`, auxiliary `c`, and coupled idealized `c` moment/pointwise bounds directly from `TilePrestateCond`. -/
theorem tile_single_slot_c_moments (P : ScaleParams) (C_pre : ℝ) (hC_pre : 1 ≤ C_pre) :
    ∃ (C_ward C_c1 C_c2 C_c4 C_cmax t_c lam_c : ℝ),
      0 < C_ward ∧ 0 < C_c1 ∧ 0 < C_c2 ∧ 0 < C_c4 ∧ 0 < C_cmax ∧ 0 < t_c ∧ t_c ≤ 1 / 2 ∧ 0 < lam_c ∧ lam_c ≤ 1 ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A_pass : ℝ} {st : TileExecState P H T},
        TilePrestateCond P H T A_pass C_pre st → T.t ≤ t_c → H.lam ≤ lam_c →
        ∀ {x : Torus3D H.L}, x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
        let p_bit := bitPortOf T x hx_Q0
        let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
        let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
        let D_xx : ℝ := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
        (‖K0 p_bit p_bit‖ ≤ 1 / 2 ∧ 1 - K0 p_bit p_bit ≠ 0 ∧
          ‖(1 - K0 p_bit p_bit)⁻¹ - 1‖ ≤ 2 * C_pre ^ 2 * T.t ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2) ∧
        (P_min ^ 2 / 2 ≤ D_xx ∧ D_xx ≠ 0 ∧
          |P0 p_bit ^ 2 / D_xx - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2) ∧
        (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
          let c_aux : Bool → ℂ := fun ξ => (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
          (∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
              ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖) ∧
          (∀ ξ : Bool, ‖c_aux ξ‖ ≤ C_cmax) ∧
          ‖((2⁻¹ : ℝ) : ℂ) * (c_aux true + c_aux false)‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
          ‖((2⁻¹ : ℝ) : ℂ) * ((c_aux true) ^ 2 + (c_aux false) ^ 2) - 1‖ ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
          |(2⁻¹ : ℝ) * (‖c_aux true‖ ^ 2 + ‖c_aux false‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
          (2⁻¹ : ℝ) * (‖c_aux true‖ ^ 4 + ‖c_aux false‖ ^ 4) ≤ C_c4) ∧
        (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
          let Δ : Bool → ℝ := fun b => (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1
          let γ : Bool → ℂ := fun b => (Δ b : ℂ) / (1 + (Δ b : ℂ) * tileDiagU T st x)
          let c_id : Bool → ℂ := fun b => γ b / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
          (∀ b : Bool, 1 / 2 ≤ ‖1 - (Δ b : ℂ) * (st.curSt.site x).rExact‖ ∧ 1 / 2 ≤ ‖1 + (Δ b : ℂ) * tileDiagU T st x‖) ∧
          ‖c_id false‖ ≤ 2 ∧ (∀ b : Bool, ‖c_id b‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) ∧
          (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar) ∧
            ∀ b : Bool, ‖c_id b‖ ≤ C_cmax * T.t ^ (Freedman.aPar - 1 / 2)) ∧
          ‖∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * c_id b‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
          ‖(∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * (c_id b) ^ 2) - 1‖ ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
          |(∑ b : Bool, Replay.flipStepWeight P.q s b * ‖c_id b‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
          ∑ b : Bool, Replay.flipStepWeight P.q s b * ‖c_id b‖ ^ 4 ≤ C_c4 * H.lam ^ 2 / T.t) := by
  obtain ⟨C_ward, C_cross, t_ward, hCw, _, htw, htw_half, hward⟩ := tilePrestate_port_ward_local P C_pre hC_pre
  have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_pre
  have hCA : 0 < P.C_A := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let P_min : ℝ := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  let C_re : ℝ := P.C_r / P.c_A; let C_v : ℝ := 1 + C_re; let C_W : ℝ := C_pre + C_re
  let C_c1 : ℝ := max (2 * C_pre) (C_pre + C_re ^ 2 * C_W + 2 * C_v ^ 3 * C_W ^ 2)
  let C_c2 : ℝ := max (24 * C_pre) (C_re ^ 2 + 12 * C_v ^ 3 * C_W)
  let C_c4 : ℝ := max (64 / P.w) (16 * C_v ^ 4)
  let C_cmax : ℝ := max (4 / Real.sqrt P.w) (2 * C_v)
  let t_K : ℝ := 1 / (2 * C_pre ^ 2)
  let t_D : ℝ := (P_min / (2 * C_ward)) ^ (1 / Freedman.aStarPar)
  let t_v : ℝ := 1 / (2 * C_v * C_W + 1) ^ 2
  let t_c : ℝ := min (min t_ward t_K) (min t_D t_v)
  let lam_c : ℝ := min (1 / (4 * (P.C_r + C_pre))) 1
  have htc_pos : 0 < t_c := by
    have ha : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; norm_num
    have hP0 := P.hcA_pos; have := P.hw_pos
    exact lt_min (lt_min htw (by positivity)) (lt_min (Real.rpow_pos_of_pos (by positivity) _) (by positivity))
  have hlc_pos : 0 < lam_c := lt_min (by positivity) zero_lt_one
  refine ⟨C_ward, C_c1, C_c2, C_c4, C_cmax, t_c, lam_c, hCw,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    lt_of_lt_of_le (div_pos (by norm_num) P.hw_pos) (le_max_left _ _),
    lt_of_lt_of_le (div_pos (by norm_num) (Real.sqrt_pos.mpr P.hw_pos)) (le_max_left _ _),
    htc_pos, (min_le_left _ _).trans ((min_le_left _ _).trans htw_half), hlc_pos, min_le_right _ _, ?_⟩
  intro H s l T A_pass st hpre ht_le hlam_le x hx_rem hx_act hx_tile hx_Q0 p_bit T0 K0 F0 P0 P_min' D_xx
  have ht_pos := T.t_pos; have ht_ward : T.t ≤ t_ward := ht_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : T.t ≤ 1 := (ht_ward.trans htw_half).trans (by norm_num)
  have hta_le : T.t ^ Freedman.aStarPar ≤ P_min / (2 * C_ward) := by
    have h1 := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by unfold Freedman.aStarPar Freedman.sPar; norm_num : (0 : ℝ) ≤ Freedman.aStarPar)
    have ha_ne : Freedman.aStarPar ≠ 0 := by unfold Freedman.aStarPar Freedman.sPar; norm_num
    dsimp only [t_D] at h1; rwa [← Real.rpow_mul (by positivity : 0 ≤ P_min / (2 * C_ward)), one_div_mul_cancel ha_ne, Real.rpow_one] at h1
  have hm_bit : tilePortMass2 T st p_bit = P.w := by
    unfold tilePortMass2; rw [portSite_bitPortOf, portIsBit_bitPortOf]; simp [hx_act, hx_rem]
  have hP_bit_ge : P_min ≤ P0 p_bit := (tilePrestate_portP_pos_of_T_ne hpre).2.1 p_bit (by rw [hm_bit]; exact P.hw_pos.ne')
  have hK_bd : ‖K0 p_bit p_bit‖ ≤ 1 / 2 ∧ 1 - K0 p_bit p_bit ≠ 0 ∧
      ‖(1 - K0 p_bit p_bit)⁻¹ - 1‖ ≤ 2 * C_pre ^ 2 * T.t ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 := by
    have hK_le : ‖K0 p_bit p_bit‖ ≤ C_pre ^ 2 * T.t := by
      simpa [K0, TrialUpdates.entryK, TrialUpdates.entryF] using (tilePrestate_portT_entry_row_fourth hpre ht1).1 p_bit p_bit
    have hK_half : ‖K0 p_bit p_bit‖ ≤ 1 / 2 := hK_le.trans (by
      have h1 : T.t ≤ 1 / (2 * C_pre ^ 2) := ht_le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg C_pre)
      rwa [show C_pre ^ 2 * (1 / (2 * C_pre ^ 2)) = 1 / 2 by field_simp [hC_pos.ne']] at h2)
    have h1K : 1 / 2 ≤ ‖1 - K0 p_bit p_bit‖ := by
      have := norm_sub_norm_le (1 : ℂ) (K0 p_bit p_bit); rw [norm_one] at this; linarith
    have hne : 1 - K0 p_bit p_bit ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdiff : (1 - K0 p_bit p_bit)⁻¹ - 1 = K0 p_bit p_bit / (1 - K0 p_bit p_bit) := by field_simp [hne]; ring
    have hinv_diff : ‖(1 - K0 p_bit p_bit)⁻¹ - 1‖ ≤ 2 * C_pre ^ 2 * T.t := by
      rw [hdiff, norm_div]
      calc ‖K0 p_bit p_bit‖ / ‖1 - K0 p_bit p_bit‖ ≤ (C_pre ^ 2 * T.t) / (1 / 2) :=
            div_le_div₀ (by positivity) hK_le (by norm_num) h1K
        _ = 2 * C_pre ^ 2 * T.t := by ring
    have hinv_le : ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 := by
      rw [norm_inv]; exact (inv_anti₀ (by norm_num) h1K).trans_eq (by norm_num)
    exact ⟨hK_half, hne, hinv_diff, hinv_le⟩
  have hD_bd : P_min ^ 2 / 2 ≤ D_xx ∧ D_xx ≠ 0 ∧
      |P0 p_bit ^ 2 / D_xx - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar ∧ |P0 p_bit ^ 2 / D_xx| ≤ 2 := by
    have hw := (hward hpre ht_ward p_bit (by rw [hm_bit]; exact P.hw_pos) (fun y hy => by
      rw [portSite_bitPortOf]; linarith [hpre.hQ0_buffer x hx_tile y hy, Real.rpow_pos_of_pos ht_pos (-5 : ℝ)])).1
    set S_q := ∑ q ∈ Finset.univ.erase p_bit, P0 q * F0 p_bit q
    have hD_eq : D_xx = P0 p_bit * S_q := by
      dsimp only [D_xx, S_q]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hCw_half : C_ward * T.t ^ Freedman.aStarPar ≤ P_min / 2 := by
      have := mul_le_mul_of_nonneg_left hta_le hCw.le
      rwa [show C_ward * (P_min / (2 * C_ward)) = P_min / 2 by field_simp [hCw.ne']] at this
    have hSq_ge : P0 p_bit / 2 ≤ S_q := by have h1 := (abs_le.mp hw).1; linarith
    have hSq_pos : 0 < S_q := by linarith
    have hD_ge : P_min ^ 2 / 2 ≤ D_xx := by
      rw [hD_eq]; nlinarith [mul_le_mul hP_bit_ge hP_bit_ge hPmin_pos.le (by linarith)]
    have hD_ne : D_xx ≠ 0 := by have := sq_pos_of_pos hPmin_pos; linarith
    have hrat : P0 p_bit ^ 2 / D_xx - 1 = (P0 p_bit - S_q) / S_q := by
      rw [hD_eq]; have hPne : P0 p_bit ≠ 0 := by linarith
      field_simp [hPne, hSq_pos.ne']
    have hrat_bd : |P0 p_bit ^ 2 / D_xx - 1| ≤ (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar := by
      rw [hrat, abs_div, abs_sub_comm, abs_of_pos hSq_pos]
      calc |S_q - P0 p_bit| / S_q ≤ (C_ward * T.t ^ Freedman.aStarPar) / (P_min / 2) :=
            div_le_div₀ (by positivity) hw (by positivity) (by linarith)
        _ = (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar := by ring
    have hrat_le2 : |P0 p_bit ^ 2 / D_xx| ≤ 2 := by
      have h1 : (2 * C_ward / P_min) * T.t ^ Freedman.aStarPar ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hta_le (show 0 ≤ 2 * C_ward / P_min by positivity)
        rwa [show 2 * C_ward / P_min * (P_min / (2 * C_ward)) = 1 by field_simp [hCw.ne', hPmin_pos.ne']] at this
      have := abs_sub_abs_le_abs_sub (P0 p_bit ^ 2 / D_xx) 1; rw [abs_one] at this; linarith
    exact ⟨hD_ge, hD_ne, hrat_bd, hrat_le2⟩
  have htv : Real.sqrt T.t ≤ 1 / (2 * C_v * C_W + 1) := by
    have h1 := Real.sqrt_le_sqrt (ht_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpos : 0 < 2 * C_v * C_W + 1 := by have := P.hcA_pos; positivity
    dsimp only [t_v] at h1; rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le] at h1
  exact ⟨hK_bd, hD_bd,
    fun haux_or => tile_aux_c_moments hC_pre hpre ht1 htv (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hx_rem hx_act haux_or,
    fun ⟨hcoup, _⟩ => tile_coupled_c_moments hC_pre hpre ht1 (hlam_le.trans (min_le_left _ _)) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hx_rem hx_act hcoup⟩

private lemma torusL1Dist_le_three_linf_and_tri {L : ℕ} [NeZero L] (a b c : Torus3D L) :
    ResetGeom.torusL1Dist L a b ≤ 3 * ResetGeom.torusLinfDist L a b ∧
    ResetGeom.torusL1Dist L a c ≤ ResetGeom.torusL1Dist L a b + ResetGeom.torusL1Dist L b c := by
  have hz_tri : ∀ u v w : ZMod L, ResetGeom.zmodDist u w ≤ ResetGeom.zmodDist u v + ResetGeom.zmodDist v w := fun u v w => by
    rw [StageState.zmodDist_eq_zmodAbs_sub, StageState.zmodDist_eq_zmodAbs_sub, StageState.zmodDist_eq_zmodAbs_sub]
    have hsplit : u - w = (u - v) + (v - w) := by ring
    rw [hsplit]
    set x := u - v; set y := v - w
    have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
    have hadd : (x + y).val = (x.val + y.val) % L := ZMod.val_add x y
    unfold TrialUpdates.zmodAbs; rw [hadd]
    by_cases hlt : x.val + y.val < L
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hge : L ≤ x.val + y.val := Nat.le_of_not_lt hlt
      have hmod : (x.val + y.val) % L = x.val + y.val - L := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
  unfold ResetGeom.torusL1Dist ResetGeom.torusLinfDist
  simp only [Fin.sum_univ_three]
  refine ⟨by omega, ?_⟩
  have h0 := hz_tri (a 0) (b 0) (c 0); have h1 := hz_tri (a 1) (b 1) (c 1); have h2 := hz_tri (a 2) (b 2) (c 2)
  omega

private lemma bfsCascade_root_and_unmarked {L : ℕ} [NeZero L] (B_cap R0 : ℕ)
    (elig : Finset (Torus3D L)) (savedSign finalSign : Torus3D L → Bool) (x : Torus3D L) :
    let cs := bfsCascade B_cap R0 elig savedSign finalSign x
    x ∈ cs.marked ∧ x ∈ cs.queried ∧ ∀ z ∈ cs.queried, z ∉ cs.marked → finalSign z = savedSign z := by
  let step := bfsCascadeWave B_cap R0 elig savedSign finalSign
  let iter : ℕ → CascadeState L := fun k =>
    Nat.rec { marked := {x}, frontier := {x}, queried := {x}, aborted := false } (fun _ prev => step prev) k
  have hinv : ∀ k : ℕ, x ∈ (iter k).marked ∧ x ∈ (iter k).queried ∧
      ∀ z ∈ (iter k).queried, z ∉ (iter k).marked → finalSign z = savedSign z := fun k => by
    induction k with
    | zero => exact ⟨Finset.mem_singleton_self x, Finset.mem_singleton_self x, fun z hz hnm => absurd hz hnm⟩
    | succ k ih =>
      rcases ih with ⟨hxm, hxq, hunm⟩
      change x ∈ (step (iter k)).marked ∧ x ∈ (step (iter k)).queried ∧
        ∀ z ∈ (step (iter k)).queried, z ∉ (step (iter k)).marked → finalSign z = savedSign z
      unfold step bfsCascadeWave
      by_cases hhalt : (iter k).aborted ∨ (iter k).frontier = ∅
      · rw [ite_eq_left hhalt]; exact ⟨hxm, hxq, hunm⟩
      · rw [ite_eq_right hhalt]
        set newQ := elig.filter fun z => z ∉ (iter k).queried ∧ ∃ u ∈ (iter k).frontier, ResetGeom.torusLinfDist L u z ≤ R0
        set newMarks := newQ.filter fun z => finalSign z ≠ savedSign z
        have hstep_ok : x ∈ (iter k).marked ∪ newMarks ∧ x ∈ (iter k).queried ∪ newQ ∧
            ∀ z ∈ (iter k).queried ∪ newQ, z ∉ (iter k).marked ∪ newMarks → finalSign z = savedSign z := by
          refine ⟨Finset.mem_union_left _ hxm, Finset.mem_union_left _ hxq, fun z hzq hznm => ?_⟩
          have hz1 : z ∉ (iter k).marked := fun h => hznm (Finset.mem_union_left _ h)
          have hz2 : z ∉ newMarks := fun h => hznm (Finset.mem_union_right _ h)
          rcases Finset.mem_union.mp hzq with hq1 | hq2
          · exact hunm z hq1 hz1
          · by_contra hne; exact hz2 (Finset.mem_filter.mpr ⟨hq2, hne⟩)
        dsimp only; split_ifs <;> exact hstep_ok
  exact hinv (B_cap + 1)

private lemma tile_cascade_B0_perturb {P : ScaleParams} {C_pre A_pass : ℝ}
    {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    {x : Torus3D H.L} {Z : Finset (Torus3D H.L)} {finSign : Torus3D H.L → Bool}
    (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
    (hx_coup : (st.curSt.site x).kind = .coupled) (hxZ : x ∈ Z)
    (hG_Z : ∀ a ∈ Z, ∀ b ∈ Z, ‖st.fullG a b‖ ≤ 2 * A_pass)
    (hd_sum : 2 * A_pass * ∑ z : {z // z ∈ Z}, ‖((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤ 1 / 2)
    (hd0_sum : 2 * A_pass * ‖(coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.1‖ ≤ 1 / 2)
    (h1r : 1 / 2 ≤ ‖1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * (st.curSt.site x).rExact‖)
    (h1U : 1 / 2 ≤ ‖1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x‖)
    (hfin_x : finSign x = !(st.savedSign x))
    (hother : ∀ z ∈ Z, z ≠ x → ‖((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤ (1 + C_pre + P.C_r) * Real.sqrt T.t) :
    let dZ : {z // z ∈ Z} → ℂ := fun z => ((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1
    let G_ZZ := TrialUpdates.blockSub st.fullG Z
    let B_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal dZ * (1 + G_ZZ * Matrix.diagonal dZ)⁻¹
    let Δt := (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1
    let c_id_true : ℂ := ((Δt : ℂ) / (1 + (Δt : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
    ‖B_Z ⟨x, hxZ⟩ ⟨x, hxZ⟩ / ((Real.sqrt T.t : ℂ) * st.sqrtA x * st.sqrtA x) /
        ((TrialUpdates.qrt P.w * TrialUpdates.qrt P.w : ℝ) : ℂ) - c_id_true‖ ≤
      (4 / (P.c_A * Real.sqrt P.w)) * (1 + C_pre + 2 * P.C_r) * (Z.card : ℝ) := by
  intro dZ G_ZZ B_Z Δt c_id_true
  have ht_pos := T.t_pos; have hA_pos : 0 < A_pass := lt_of_lt_of_le zero_lt_one hpre.hA_ge1
  have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  set δy := (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.1
  let d0 : {z // z ∈ Z} → ℂ := fun z => if z.1 = x then δy else 0
  have hd0_tot : 2 * A_pass * ∑ z : {z // z ∈ Z}, ‖d0 z‖ ≤ 1 / 2 := by
    have hsum : ∑ z : {z // z ∈ Z}, ‖d0 z‖ = ‖δy‖ := by
      rw [Finset.sum_eq_single ⟨x, hxZ⟩ (fun z _ hz => by simp [d0, show z.1 ≠ x from fun h => hz (Subtype.ext h)]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [d0]
    rwa [hsum]
  have hpert := TrialUpdates.cascade_BZ_entry_and_perturb_bounds G_ZZ dZ d0 (by positivity : 0 ≤ 2 * A_pass)
    (fun a b => hG_Z a.1 a.2 b.1 b.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hd_sum hd0_tot
  set M0 : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := (1 + G_ZZ * Matrix.diagonal d0)⁻¹
  set B0 : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal d0 * M0
  have hM0_R : (1 + G_ZZ * Matrix.diagonal d0) * M0 = 1 :=
    (TrialUpdates.cascade_BZ_entry_and_perturb_bounds G_ZZ d0 d0 (by positivity : 0 ≤ 2 * A_pass)
      (fun a b => hG_Z a.1 a.2 b.1 b.2) (by norm_num) (by norm_num) hd0_tot hd0_tot).1
  have hx0 : (1 + st.fullG x x * δy) * M0 ⟨x, hxZ⟩ ⟨x, hxZ⟩ = 1 := by
    have hent := congrFun (congrFun hM0_R ⟨x, hxZ⟩) ⟨x, hxZ⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hent
    rw [Finset.sum_eq_single ⟨x, hxZ⟩ (fun u _ hu => by
      have hux : u.1 ≠ x := fun h => hu (Subtype.ext h)
      simp only [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hu), Matrix.mul_diagonal, d0, hux, ↓reduceIte, mul_zero, add_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at hent
    simpa [G_ZZ, TrialUpdates.blockSub, Traces.submat, d0] using hent
  have hpm_x : st.portMass x = 1 := hpre.hpm_rem x hx_rem hx_act
  have hcons_x : (st.curSt.site x).a ^ 2 + T.t = Replay.lambdaSq P.σ P.q H.m := by
    simpa [hpm_x] using (hpre.hcoup_cons x hx_act hx_coup).1
  have ha' : ((st.curSt.site x).a + Δt) ^ 2 + P.q * T.t = Replay.lambdaSq P.σ P.q H.m := by
    have h1 : (st.curSt.site x).a + Δt = Anderson3D.signVal (!(st.savedSign x)) * Replay.reportMag P.σ P.q H.m (s + 1) := by
      dsimp only [Δt, coupledSlotUpdate]; simp only [Bool.xor_true]; ring
    rw [h1, show P.q * T.t = Replay.clockM P.σ P.q H.m (s + 1) by unfold TileConfig.t HorizonConfig.clock Replay.clockM; rw [pow_succ]; ring]
    exact Replay.reportVal_sq_add_clockM P.hq0 P.hq_lt1 H.hm_pos (s + 1) (by cases st.savedSign x <;> simp [Anderson3D.signVal])
  have h1r_ne : 1 - (Δt : ℂ) * (st.curSt.site x).rExact ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1U_ne : 1 + (Δt : ℂ) * tileDiagU T st x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsc := TrialUpdates.coupled_slot_scalar_identities (st.curSt.site x).a T.t P.w P.q H.lam Δt
    (st.curSt.site x).rExact (st.fullG x x) (by unfold ScaleParams.w; ring) (by rwa [H.lam_sq]) (by rwa [H.lam_sq]) h1r_ne
  have hAx_eq : st.sqrtA x * st.sqrtA x = Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact := by
    simpa [tileSiteA, hx_coup, hpm_x] using hpre.hsqA x hx_act
  have hden_ne : 1 + δy * st.fullG x x ≠ 0 := by
    have h4 := hsc.2.2.2.1; rw [hsc.2.2.1] at h4
    change 1 + (Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact * (Δt : ℂ) / (1 - (Δt : ℂ) * (st.curSt.site x).rExact)) * st.fullG x x ≠ 0
    rw [h4]; exact div_ne_zero (by simpa [tileDiagU, hx_coup, hpm_x] using h1U_ne) h1r_ne
  have hδy_def : δy = Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact * (Δt : ℂ) /
      (1 - (Δt : ℂ) * (st.curSt.site x).rExact) := rfl
  have hB0_eq : B0 ⟨x, hxZ⟩ ⟨x, hxZ⟩ = (st.sqrtA x * st.sqrtA x) * ((Δt : ℂ) / (1 + (Δt : ℂ) * tileDiagU T st x)) := by
    have hM0_val : M0 ⟨x, hxZ⟩ ⟨x, hxZ⟩ = (1 + δy * st.fullG x x)⁻¹ := by
      have hcomm : 1 + st.fullG x x * δy = 1 + δy * st.fullG x x := by ring
      rw [hcomm] at hx0; exact eq_inv_of_mul_eq_one_right hx0
    have hB0_val : B0 ⟨x, hxZ⟩ ⟨x, hxZ⟩ = δy / (1 + δy * st.fullG x x) := by
      dsimp only [B0]; rw [Matrix.diagonal_mul]; dsimp only [d0]; rw [ite_eq_left rfl, hM0_val, div_eq_mul_inv]
    rw [hB0_val, hδy_def, ← hsc.2.2.1, hAx_eq]
    simpa [tileDiagU, hx_coup, hpm_x] using hsc.2.2.2.2 (by simpa [tileDiagU, hx_coup, hpm_x] using h1U_ne)
  have hB0_div : B0 ⟨x, hxZ⟩ ⟨x, hxZ⟩ / ((Real.sqrt T.t : ℂ) * st.sqrtA x * st.sqrtA x) /
      ((TrialUpdates.qrt P.w * TrialUpdates.qrt P.w : ℝ) : ℂ) = c_id_true := by
    rw [hB0_eq, TrialUpdates.qrt_mul_self P.w]
    have hsqA_ne : st.sqrtA x ≠ 0 := fun h0 => by
      have := (hpre.hA_bounds x hx_act).1; rw [← hpre.hsqA x hx_act, h0, mul_zero, norm_zero] at this; linarith [P.hcA_pos]
    have hsqt_ne : (Real.sqrt T.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht_pos).ne'
    have hsqw_ne : (Real.sqrt P.w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr P.hw_pos).ne'
    dsimp only [c_id_true]; rw [Real.sqrt_mul P.hw_pos.le, Complex.ofReal_mul]
    field_simp [hsqA_ne, hsqt_ne, hsqw_ne]
  have hdx_diff : ‖dZ ⟨x, hxZ⟩ - d0 ⟨x, hxZ⟩‖ ≤ (1 + 2 * P.C_r) * Real.sqrt T.t := by
    have hδy_eq : δy = ((Anderson3D.signVal (!(st.savedSign x)) * Replay.reportMag P.σ P.q H.m (s + 1) : ℝ) : ℂ) -
        ((P.q * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / (1 - (Δt : ℂ) * (st.curSt.site x).rExact)) - tilePhysDiag T st x := by
      have h3 := hsc.2.2.1
      have hadd : (st.curSt.site x).a + Δt = Anderson3D.signVal (!(st.savedSign x)) * Replay.reportMag P.σ P.q H.m (s + 1) := by
        dsimp only [Δt, coupledSlotUpdate]; simp only [Bool.xor_true]; ring
      rw [hadd] at h3
      have htd : tilePhysDiag T st x = ((st.curSt.site x).a : ℂ) - (T.t : ℂ) * (st.curSt.site x).rExact := by
        simp [tilePhysDiag, hx_coup, hpm_x]
      rw [htd, hδy_def]; exact h3.symm
    have hsub : dZ ⟨x, hxZ⟩ - d0 ⟨x, hxZ⟩ =
        ((Anderson3D.signVal (!(st.savedSign x)) * (P.σ - Replay.reportMag P.σ P.q H.m (s + 1)) : ℝ) : ℂ) +
        ((P.q * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / (1 - (Δt : ℂ) * (st.curSt.site x).rExact)) := by
      dsimp only [dZ, d0]; rw [ite_eq_left rfl, hfin_x, hδy_eq]; push_cast; ring
    rw [hsub]
    have hsr := sigma_sub_reportMag_le H T.hs_lt
    have hclk1 : H.clock (s + 1) ≤ T.t := by
      unfold TileConfig.t HorizonConfig.clock Replay.clockM; rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg P.hq0.le s) P.hq_lt1.le)
        (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
    have h1 : ‖((Anderson3D.signVal (!(st.savedSign x)) * (P.σ - Replay.reportMag P.σ P.q H.m (s + 1)) : ℝ) : ℂ)‖ ≤ Real.sqrt T.t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        show |Anderson3D.signVal (!(st.savedSign x))| = 1 by cases st.savedSign x <;> simp [Anderson3D.signVal], one_mul,
        abs_of_nonneg (sub_nonneg.mpr (hsr.2.2.1 (s + 1) T.hs_lt).1)]
      exact (hsr.2.2.1 (s + 1) T.hs_lt).2.trans (Real.sqrt_le_sqrt hclk1)
    have ht_le_sq : T.t ≤ Real.sqrt T.t := by
      have hsq1 : Real.sqrt T.t ≤ 1 := (Real.sqrt_le_sqrt ht1).trans (by rw [Real.sqrt_one])
      nlinarith [Real.mul_self_sqrt ht_pos.le, Real.sqrt_nonneg T.t]
    have h2 : ‖((P.q * T.t : ℝ) : ℂ) * ((st.curSt.site x).rExact / (1 - (Δt : ℂ) * (st.curSt.site x).rExact))‖ ≤ 2 * P.C_r * Real.sqrt T.t := by
      rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg P.hq0.le ht_pos.le), norm_div]
      have hqt : P.q * T.t ≤ Real.sqrt T.t := by nlinarith [P.hq_lt1, ht_le_sq]
      have hrat : ‖(st.curSt.site x).rExact‖ / ‖1 - (Δt : ℂ) * (st.curSt.site x).rExact‖ ≤ 2 * P.C_r :=
        (div_le_div₀ hCr.le (hpre.hr_bounds x hx_act).2 (by norm_num) h1r).trans_eq (by ring)
      exact (mul_le_mul hqt hrat (by positivity) (Real.sqrt_nonneg _)).trans_eq (by ring)
    exact (norm_add_le _ _).trans (by linarith)
  have hsum_diff : ∑ z : {z // z ∈ Z}, ‖dZ z - d0 z‖ ≤ (1 + C_pre + 2 * P.C_r) * (Z.card : ℝ) * Real.sqrt T.t := by
    calc ∑ z : {z // z ∈ Z}, ‖dZ z - d0 z‖
        ≤ ∑ _z : {z // z ∈ Z}, (1 + C_pre + 2 * P.C_r) * Real.sqrt T.t := Finset.sum_le_sum fun z _ => by
          by_cases hzx : z.1 = x
          · have hz_eq : z = ⟨x, hxZ⟩ := Subtype.ext hzx; rw [hz_eq]
            exact hdx_diff.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
          · dsimp only [d0]; rw [ite_eq_right hzx, sub_zero]
            exact (hother z.1 z.2 hzx).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      _ = (1 + C_pre + 2 * P.C_r) * (Z.card : ℝ) * Real.sqrt T.t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have hBZ_diff : ‖B_Z ⟨x, hxZ⟩ ⟨x, hxZ⟩ - B0 ⟨x, hxZ⟩ ⟨x, hxZ⟩‖ ≤ 4 * (1 + C_pre + 2 * P.C_r) * (Z.card : ℝ) * Real.sqrt T.t := by
    have hp := hpert.2.2.2 ⟨x, hxZ⟩ ⟨x, hxZ⟩
    rw [show (1 - (1 / 2 : ℝ))⁻¹ ^ 2 = 4 by norm_num] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_left hsum_diff (by norm_num)).trans_eq (by ring))
  have hsub_div : B_Z ⟨x, hxZ⟩ ⟨x, hxZ⟩ / ((Real.sqrt T.t : ℂ) * st.sqrtA x * st.sqrtA x) /
      ((TrialUpdates.qrt P.w * TrialUpdates.qrt P.w : ℝ) : ℂ) - c_id_true =
      (B_Z ⟨x, hxZ⟩ ⟨x, hxZ⟩ - B0 ⟨x, hxZ⟩ ⟨x, hxZ⟩) / (((Real.sqrt T.t : ℂ) * st.sqrtA x * st.sqrtA x) * ((Real.sqrt P.w : ℝ) : ℂ)) := by
    rw [← hB0_div, TrialUpdates.qrt_mul_self P.w]; ring
  rw [hsub_div, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hden_ge : Real.sqrt T.t * P.c_A * Real.sqrt P.w ≤ Real.sqrt T.t * ‖st.sqrtA x‖ * ‖st.sqrtA x‖ * Real.sqrt P.w := by
    have hAA : P.c_A ≤ ‖st.sqrtA x‖ * ‖st.sqrtA x‖ := by
      rw [← norm_mul, hpre.hsqA x hx_act]; exact (hpre.hA_bounds x hx_act).1
    have h1 := mul_le_mul_of_nonneg_left hAA (Real.sqrt_nonneg T.t)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg P.w)
    linarith [show Real.sqrt T.t * (‖st.sqrtA x‖ * ‖st.sqrtA x‖) * Real.sqrt P.w = Real.sqrt T.t * ‖st.sqrtA x‖ * ‖st.sqrtA x‖ * Real.sqrt P.w by ring]
  have hden_pos : 0 < Real.sqrt T.t * P.c_A * Real.sqrt P.w := mul_pos (mul_pos (Real.sqrt_pos.mpr ht_pos) P.hcA_pos) (Real.sqrt_pos.mpr P.hw_pos)
  calc ‖B_Z ⟨x, hxZ⟩ ⟨x, hxZ⟩ - B0 ⟨x, hxZ⟩ ⟨x, hxZ⟩‖ / (Real.sqrt T.t * ‖st.sqrtA x‖ * ‖st.sqrtA x‖ * Real.sqrt P.w)
      ≤ (4 * (1 + C_pre + 2 * P.C_r) * (Z.card : ℝ) * Real.sqrt T.t) / (Real.sqrt T.t * P.c_A * Real.sqrt P.w) :=
        div_le_div₀ (by positivity) hBZ_diff hden_pos hden_ge
    _ = (4 / (P.c_A * Real.sqrt P.w)) * (1 + C_pre + 2 * P.C_r) * (Z.card : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr ht_pos).ne', P.hcA_pos.ne', (Real.sqrt_pos.mpr P.hw_pos).ne']

private lemma tile_cascade_dZ_bounds {P : ScaleParams} {B_cap : ℕ} (hB : 100 ≤ B_cap)
    {C_pre A_pass C_B : ℝ} (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hCB_pos : 0 < C_B)
    {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlate : T.isLate = true)
    (ht_dz : T.t ^ ((1 / 2 : ℝ) - 3 * Freedman.uPar) ≤ 1 / (8 * A_pass * C_B * (1 + C_pre + P.C_r)))
    (hlam1 : H.lam ≤ 1 / (8 * A_pass * (B_cap : ℝ) * (2 + C_pre + P.C_r)))
    {Z mk : Finset (Torus3D H.L)} {finSign : Torus3D H.L → Bool}
    (hZ_act : Z ⊆ st.curSt.activeSet) (hmk_sub : mk ⊆ Z) (hmk_card : mk.card ≤ B_cap)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hunm : ∀ z ∈ Z, z ∉ mk → finSign z = st.savedSign z) :
    let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
    (∀ z ∈ Z, z ∉ mk → ‖dZ z‖ ≤ (1 + C_pre + P.C_r) * Real.sqrt T.t) ∧
    (∀ z ∈ Z, ‖dZ z‖ ≤ (2 + C_pre + P.C_r) * H.lam) ∧
    (2 * A_pass * ∑ z : {z // z ∈ Z}, ‖dZ z.1‖ ≤ 1 / 2) := by
  intro dZ
  have ht_pos := T.t_pos; have hA_pos : 0 < A_pass := lt_of_lt_of_le zero_lt_one hA_pass
  have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_pre
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hsr := sigma_sub_reportMag_le H T.hs_lt
  have hsqt_lt_lam : Real.sqrt T.t ≤ H.lam := by
    have hlt : T.t ^ Freedman.aPar < H.lam := by simpa [TileConfig.isLate] using hlate
    have h1 : Real.sqrt T.t ≤ T.t ^ Freedman.aPar := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar; norm_num)
    linarith
  have ht_le_sq : T.t ≤ Real.sqrt T.t := by
    have hsq1 : Real.sqrt T.t ≤ 1 := (Real.sqrt_le_sqrt ht1).trans (by rw [Real.sqrt_one])
    nlinarith [Real.mul_self_sqrt ht_pos.le, Real.sqrt_nonneg T.t]
  have hdZ_unm : ∀ z ∈ Z, z ∉ mk → ‖dZ z‖ ≤ (1 + C_pre + P.C_r) * Real.sqrt T.t := fun z hz hnm => by
    have hzA : z ∈ st.curSt.activeSet := hZ_act hz
    have hfeq : finSign z = st.savedSign z := hunm z hz hnm
    have hnt : (st.curSt.site z).kind ≠ .terminal := (Finset.mem_filter.mp hzA).2
    have hdiag : tilePhysDiag T st z = ((st.curSt.site z).a : ℂ) - ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact := by
      unfold tilePhysDiag; cases hk : (st.curSt.site z).kind with | terminal => exact absurd hk hnt | coupled => rfl | auxiliary => rfl
    have hclk := hpre.hclock_act z hzA
    have hk_le : (st.curSt.site z).clockIdx ≤ H.m := hclk.elim (fun h => by rw [h]; exact T.hs_lt.le) (fun h => by rw [h]; exact T.hs_lt)
    have hclk_t : H.clock (st.curSt.site z).clockIdx ≤ T.t := hclk.elim (fun h => by rw [h]; rfl) (fun h => by
      rw [h]; unfold TileConfig.t HorizonConfig.clock Replay.clockM; rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg P.hq0.le s) P.hq_lt1.le)
        (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos))
    have ha_diff : |P.σ * Anderson3D.signVal (finSign z) - (st.curSt.site z).a| ≤ (1 + C_pre) * Real.sqrt T.t := by
      have h1 : |P.σ * Anderson3D.signVal (st.savedSign z) - Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))| ≤ Real.sqrt T.t := by
        unfold Replay.reportVal
        rw [show P.σ * Anderson3D.signVal (st.savedSign z) - Anderson3D.signVal (st.savedSign z) * Replay.reportMag P.σ P.q H.m (st.curSt.site z).clockIdx =
          Anderson3D.signVal (st.savedSign z) * (P.σ - Replay.reportMag P.σ P.q H.m (st.curSt.site z).clockIdx) by ring,
          abs_mul, show |Anderson3D.signVal (st.savedSign z)| = 1 by cases st.savedSign z <;> simp [Anderson3D.signVal], one_mul,
          abs_of_nonneg (sub_nonneg.mpr (hsr.2.2.1 _ hk_le).1)]
        exact (hsr.2.2.1 _ hk_le).2.trans (Real.sqrt_le_sqrt hclk_t)
      rw [hfeq]
      cases hk : (st.curSt.site z).kind with
      | terminal => exact absurd hk hnt
      | coupled => rw [(hpre.hcoup_cons z hzA hk).2]; exact h1.trans (by nlinarith [Real.sqrt_nonneg T.t, hC_pre])
      | auxiliary =>
        have haux := hpre.haux_saved z hzA hk
        have htri := abs_sub_le (P.σ * Anderson3D.signVal (st.savedSign z))
          (Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))) (st.curSt.site z).a
        rw [abs_sub_comm (Replay.reportVal _ _ _ _ _) _] at htri; linarith
    have hr_term : ‖((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact‖ ≤ P.C_r * Real.sqrt T.t := by
      rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act z hzA).1) ht_pos.le)]
      exact (mul_le_mul (by nlinarith [(hpre.hpm_act z hzA).2, ht_le_sq]) (hpre.hr_bounds z hzA).2 (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
    dsimp only [dZ]; rw [ite_eq_left hz, hdiag, show ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) -
        (((st.curSt.site z).a : ℂ) - ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact) =
      ((P.σ * Anderson3D.signVal (finSign z) - (st.curSt.site z).a : ℝ) : ℂ) +
        ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact by push_cast; ring]
    exact (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  have hdZ_any : ∀ z ∈ Z, ‖dZ z‖ ≤ (2 + C_pre + P.C_r) * H.lam := fun z hz => by
    have hzA : z ∈ st.curSt.activeSet := hZ_act hz
    have hnt : (st.curSt.site z).kind ≠ .terminal := (Finset.mem_filter.mp hzA).2
    have hdiag : tilePhysDiag T st z = ((st.curSt.site z).a : ℂ) - ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact := by
      unfold tilePhysDiag; cases hk : (st.curSt.site z).kind with | terminal => exact absurd hk hnt | coupled => rfl | auxiliary => rfl
    have hk_le : (st.curSt.site z).clockIdx ≤ H.m := (hpre.hclock_act z hzA).elim (fun h => by rw [h]; exact T.hs_lt.le) (fun h => by rw [h]; exact T.hs_lt)
    have hrep_le : |Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z))| ≤ H.lam := by
      unfold Replay.reportVal; rw [abs_mul, show |Anderson3D.signVal (st.savedSign z)| = 1 by cases st.savedSign z <;> simp [Anderson3D.signVal],
        one_mul, abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]
      exact (hsr.2.2.1 _ hk_le).1.trans hsr.1
    have ha_le : |(st.curSt.site z).a| ≤ H.lam + C_pre * Real.sqrt T.t := by
      cases hk : (st.curSt.site z).kind with
      | terminal => exact absurd hk hnt
      | coupled => rw [(hpre.hcoup_cons z hzA hk).2]; exact hrep_le.trans (by nlinarith [Real.sqrt_nonneg T.t, hC_pre])
      | auxiliary =>
        have haux := hpre.haux_saved z hzA hk
        have := abs_sub_abs_le_abs_sub (st.curSt.site z).a (Replay.reportVal P.σ P.q H.m (st.curSt.site z).clockIdx (Anderson3D.signVal (st.savedSign z)))
        linarith
    have hsig_le : |P.σ * Anderson3D.signVal (finSign z)| ≤ H.lam := by
      rw [abs_mul, abs_of_pos P.hσ0, show |Anderson3D.signVal (finSign z)| = 1 by cases finSign z <;> simp [Anderson3D.signVal], mul_one]; exact hsr.1
    have hr_term : ‖((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact‖ ≤ P.C_r * H.lam := by
      rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg (le_trans P.hq0.le (hpre.hpm_act z hzA).1) ht_pos.le)]
      have hmt : st.portMass z * T.t ≤ H.lam :=
        (mul_le_mul (hpre.hpm_act z hzA).2 (ht_le_sq.trans hsqt_lt_lam) ht_pos.le zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul hmt (hpre.hr_bounds z hzA).2 (norm_nonneg _) (P.hσ0.le.trans hsr.1)).trans_eq (mul_comm _ _)
    dsimp only [dZ]; rw [ite_eq_left hz, hdiag, show ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) -
        (((st.curSt.site z).a : ℂ) - ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact) =
      ((P.σ * Anderson3D.signVal (finSign z) - (st.curSt.site z).a : ℝ) : ℂ) +
        ((st.portMass z * T.t : ℝ) : ℂ) * (st.curSt.site z).rExact by push_cast; ring]
    refine (norm_add_le _ _).trans ?_; rw [Complex.norm_real, Real.norm_eq_abs]
    have := abs_sub (P.σ * Anderson3D.signVal (finSign z)) (st.curSt.site z).a
    nlinarith [hsqt_lt_lam]
  have hd_sum : 2 * A_pass * ∑ z : {z // z ∈ Z}, ‖dZ z.1‖ ≤ 1 / 2 := by
    have hsplit : ∑ z : {z // z ∈ Z}, ‖dZ z.1‖ = (∑ z ∈ mk, ‖dZ z‖) + ∑ z ∈ Z \ mk, ‖dZ z‖ := by
      rw [Finset.univ_eq_attach, Finset.sum_attach Z (fun z => ‖dZ z‖), add_comm, Finset.sum_sdiff hmk_sub]
    have h1 : 2 * A_pass * ∑ z ∈ mk, ‖dZ z‖ ≤ 1 / 4 := by
      have hmk_r : (mk.card : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hmk_card
      have hB_pos : (0 : ℝ) < (B_cap : ℝ) := by exact_mod_cast (by omega : 0 < B_cap)
      have hden_ne : 2 + C_pre + P.C_r ≠ 0 := by linarith
      have hlam_nn : 0 ≤ H.lam := P.hσ0.le.trans hsr.1
      have hs : ∑ z ∈ mk, ‖dZ z‖ ≤ (B_cap : ℝ) * ((2 + C_pre + P.C_r) * H.lam) :=
        (Finset.sum_le_sum fun z hz => hdZ_any z (hmk_sub hz)).trans (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hmk_r (mul_nonneg (by linarith) hlam_nn))
      calc 2 * A_pass * ∑ z ∈ mk, ‖dZ z‖
          ≤ 2 * A_pass * ((B_cap : ℝ) * ((2 + C_pre + P.C_r) * (1 / (8 * A_pass * (B_cap : ℝ) * (2 + C_pre + P.C_r))))) :=
            mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam1 (by positivity)) hB_pos.le)) (by positivity)
        _ = 1 / 4 := by field_simp [hA_pos.ne', hB_pos.ne', hden_ne]; ring
    have h2 : 2 * A_pass * ∑ z ∈ Z \ mk, ‖dZ z‖ ≤ 1 / 4 := by
      have hsz : ((Z \ mk).card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hZ_card
      have hden_ne : 1 + C_pre + P.C_r ≠ 0 := by linarith
      have hs : ∑ z ∈ Z \ mk, ‖dZ z‖ ≤ C_B * (1 + C_pre + P.C_r) * T.t ^ ((1 / 2 : ℝ) - 3 * Freedman.uPar) := by
        calc ∑ z ∈ Z \ mk, ‖dZ z‖
            ≤ ∑ _z ∈ Z \ mk, (1 + C_pre + P.C_r) * Real.sqrt T.t := Finset.sum_le_sum fun z hz => hdZ_unm z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2
          _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) * ((1 + C_pre + P.C_r) * Real.sqrt T.t) := by
              rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hsz (by positivity)
          _ = C_B * (1 + C_pre + P.C_r) * T.t ^ ((1 / 2 : ℝ) - 3 * Freedman.uPar) := by
              rw [Real.sqrt_eq_rpow, show C_B * T.t ^ (-3 * Freedman.uPar) * ((1 + C_pre + P.C_r) * T.t ^ (1 / 2 : ℝ)) =
                C_B * (1 + C_pre + P.C_r) * (T.t ^ (1 / 2 : ℝ) * T.t ^ (-3 * Freedman.uPar)) by ring, ← Real.rpow_add ht_pos]; congr 2; ring
      calc 2 * A_pass * ∑ z ∈ Z \ mk, ‖dZ z‖
          ≤ 2 * A_pass * (C_B * (1 + C_pre + P.C_r) * (1 / (8 * A_pass * C_B * (1 + C_pre + P.C_r)))) :=
            mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left ht_dz (by positivity))) (by positivity)
        _ = 1 / 4 := by field_simp [hA_pos.ne', hCB_pos.ne', hden_ne]; ring
    rw [hsplit, mul_add]; linarith
  exact ⟨hdZ_unm, hdZ_any, hd_sum⟩

private lemma tile_cascade_schur_invs {P : ScaleParams} {C_pre A_pass C_B C_ward : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB_pos : 0 < C_B) (hCw : 0 < C_ward)
    {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    {Z : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)}
    (hVZ_mem : ∀ u ∈ V_Z, portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u)
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (htK1 : T.t ≤ 1 / (4 * C_pre ^ 2))
    (htK2 : T.t ^ (1 - 3 * Freedman.uPar) ≤ 1 / (8 * C_B * C_pre ^ 2))
    (htD1 : T.t ^ Freedman.aStarPar ≤ (Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)) / (2 * C_ward))
    (htD2 : T.t ^ (1 - 3 * Freedman.uPar) ≤ (Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)) ^ 2 / (8 * C_B * (P.C_r / P.c_A) ^ 2 * C_pre ^ 2))
    (hward_Z : ∀ u : PortIdx T, portSite T u ∈ Z → 0 < tilePortMass2 T st u →
      |(∑ q ∈ Finset.univ.erase u, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) u q) - tilePortP T st u| ≤
        C_ward * T.t ^ Freedman.aStarPar) :
    let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
    let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v => TrialUpdates.entryK (tilePortT T st) u.1 v.1
    let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
    (MK * MK⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, ‖MK⁻¹ a b‖ ≤ 2) ∧
    (MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2) := by
  intro P_min w0 MK MD
  have ht_pos := T.t_pos; have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_pre
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hmqw : 0 < min P.q P.w := lt_min P.hq0 P.hw_pos
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr hmqw) (div_pos P.hcr_pos hCA)
  let P_max : ℝ := P.C_r / P.c_A; have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  have hmul : T.t ^ (-3 * Freedman.uPar) * T.t = T.t ^ (1 - 3 * Freedman.uPar) := by
    conv_lhs => rhs; rw [← Real.rpow_one T.t]
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  constructor
  · have hK_pt : ∀ p q : PortIdx T, ‖TrialUpdates.entryK (tilePortT T st) p q‖ ≤ C_pre ^ 2 * T.t := fun p q => by
      simpa [TrialUpdates.entryK, TrialUpdates.entryF] using (tilePrestate_portT_entry_row_fourth hpre ht1).1 p q
    have hdiag : ∀ u : {v // v ∈ V_Z}, (3 / 4 : ℝ) ≤ ‖MK u u‖ := fun u => by
      have hK4 : ‖TrialUpdates.entryK (tilePortT T st) u.1 u.1‖ ≤ 1 / 4 := (hK_pt u.1 u.1).trans (by
        calc C_pre ^ 2 * T.t ≤ C_pre ^ 2 * (1 / (4 * C_pre ^ 2)) := mul_le_mul_of_nonneg_left htK1 (sq_nonneg _)
          _ = 1 / 4 := by field_simp [hC_pos.ne'])
      have hMuu : MK u u = (1 : ℂ) - TrialUpdates.entryK (tilePortT T st) u.1 u.1 := by
        dsimp only [MK]; rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]
      have htri := norm_sub_norm_le (1 : ℂ) (TrialUpdates.entryK (tilePortT T st) u.1 u.1)
      rw [norm_one] at htri; rw [hMuu]; linarith
    have hoff : ∀ u : {v // v ∈ V_Z}, ∑ v ∈ Finset.univ.erase u, ‖MK u v‖ ≤ (1 / 3 : ℝ) * (3 / 4) := fun u => by
      calc ∑ v ∈ Finset.univ.erase u, ‖MK u v‖
          ≤ ∑ _v ∈ Finset.univ.erase u, C_pre ^ 2 * T.t := Finset.sum_le_sum fun v hv => by
            have hne : u ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
            have hMuv : MK u v = -TrialUpdates.entryK (tilePortT T st) u.1 v.1 := by
              dsimp only [MK]; rw [Matrix.sub_apply, Matrix.one_apply_ne hne, Matrix.of_apply, zero_sub]
            rw [hMuv, norm_neg]; exact hK_pt u.1 v.1
        _ ≤ (V_Z.card : ℝ) * (C_pre ^ 2 * T.t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.erase_subset u _)).trans_eq (by rw [Finset.card_univ, Fintype.card_coe])) (by positivity)
        _ ≤ (2 * C_B * T.t ^ (-3 * Freedman.uPar)) * (C_pre ^ 2 * T.t) := mul_le_mul_of_nonneg_right hVZ_card (by positivity)
        _ = 2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar) := by rw [← hmul]; ring
        _ ≤ 2 * C_B * C_pre ^ 2 * (1 / (8 * C_B * C_pre ^ 2)) := mul_le_mul_of_nonneg_left htK2 (by positivity)
        _ = (1 / 3 : ℝ) * (3 / 4) := by field_simp [hCB_pos.ne', hC_pos.ne']; ring
    have hinv := TrialUpdates.diag_dom_inv_rowSumLe MK (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) hdiag hoff
    exact ⟨hinv.1, fun a b => (hinv.2.2.2 a b).trans (by norm_num)⟩
  · have hdiag : ∀ u : {v // v ∈ V_Z}, P_min ^ 2 / 2 ≤ |MD u u| := fun u => by
      obtain ⟨huZ, hu_pos⟩ := hVZ_mem u.1 u.2
      have hP_ge : P_min ≤ tilePortP T st u.1 := (tilePrestate_portP_pos_of_T_ne hpre).2.1 u.1 hu_pos.ne'
      have hw := hward_Z u.1 huZ hu_pos
      have hCw_half : C_ward * T.t ^ Freedman.aStarPar ≤ P_min / 2 :=
        (mul_le_mul_of_nonneg_left htD1 hCw.le).trans_eq (by dsimp only [P_min]; field_simp [hCw.ne'])
      set S_q := ∑ q ∈ Finset.univ.erase u.1, tilePortP T st q * TrialUpdates.entryF (tilePortT T st) u.1 q
      have hSq_ge : P_min / 2 ≤ S_q := by linarith [(abs_le.mp hw).1]
      have hMu : MD u u = tilePortP T st u.1 * S_q := by
        dsimp only [MD, TrialUpdates.graphLaplacian, w0, S_q]
        rw [ite_eq_left rfl, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u.1), ite_eq_left rfl, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_right (Finset.mem_erase.mp hq).1]; ring
      have hge : P_min ^ 2 / 2 ≤ MD u u := by
        rw [hMu]; nlinarith [mul_le_mul hP_ge hSq_ge (by positivity) (by linarith)]
      exact hge.trans (le_abs_self _)
    have hoff : ∀ u : {v // v ∈ V_Z}, ∑ v ∈ Finset.univ.erase u, |MD u v| ≤ (1 / 2 : ℝ) * (P_min ^ 2 / 2) := fun u => by
      have hw_pt : ∀ a b : PortIdx T, |w0 a b| ≤ P_max ^ 2 * C_pre ^ 2 * T.t := fun a b => by
        dsimp only [w0]
        have hF_nn : 0 ≤ TrialUpdates.entryF (tilePortT T st) a b := sq_nonneg _
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (tilePrestate_portP_bounds hpre a).2.2.1 (tilePrestate_portP_bounds hpre b).2.2.1) hF_nn)]
        have hPP := mul_le_mul (tilePrestate_portP_bounds hpre a).2.2.2.1 (tilePrestate_portP_bounds hpre b).2.2.2.1 (tilePrestate_portP_bounds hpre b).2.2.1 hPmax_pos.le
        have hF := (tilePrestate_portT_entry_row_fourth hpre ht1).1 a b
        exact (mul_le_mul hPP hF hF_nn (by positivity)).trans_eq (by ring)
      calc ∑ v ∈ Finset.univ.erase u, |MD u v|
          ≤ ∑ _v ∈ Finset.univ.erase u, P_max ^ 2 * C_pre ^ 2 * T.t := Finset.sum_le_sum fun v hv => by
            have hne : u.1 ≠ v.1 := fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h.symm)
            dsimp only [MD, TrialUpdates.graphLaplacian]; rw [ite_eq_right hne, abs_neg]; exact hw_pt u.1 v.1
        _ ≤ (V_Z.card : ℝ) * (P_max ^ 2 * C_pre ^ 2 * T.t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.erase_subset u _)).trans_eq (by rw [Finset.card_univ, Fintype.card_coe])) (by positivity)
        _ ≤ (2 * C_B * T.t ^ (-3 * Freedman.uPar)) * (P_max ^ 2 * C_pre ^ 2 * T.t) := mul_le_mul_of_nonneg_right hVZ_card (by positivity)
        _ = 2 * C_B * P_max ^ 2 * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar) := by rw [← hmul]; ring
        _ ≤ 2 * C_B * P_max ^ 2 * C_pre ^ 2 * (P_min ^ 2 / (8 * C_B * P_max ^ 2 * C_pre ^ 2)) := mul_le_mul_of_nonneg_left htD2 (by positivity)
        _ = (1 / 2 : ℝ) * (P_min ^ 2 / 2) := by field_simp [hCB_pos.ne', hPmax_pos.ne', hC_pos.ne']; ring
    have hinv := TrialUpdates.diag_dom_inv_real_le MD (by positivity : 0 < P_min ^ 2 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hdiag hoff
    exact ⟨hinv.1, fun a b => (hinv.2.2 a b).trans_eq (by rw [show (P_min ^ 2 / 2 * (1 - (1 / 2 : ℝ))) = P_min ^ 2 / 4 by ring, inv_div])⟩

private lemma tile_cascade_pert_and_decay {P : ScaleParams} {C_pre A_pass C_casc : ℝ}
    (_hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (hlam2 : H.lam ≤ 1 / (16 * A_pass * P.C_A))
    (hCc_ge : (4 / (P.c_A * Real.sqrt P.w)) * (1 + C_pre + 2 * P.C_r) ≤ C_casc)
    {x : Torus3D H.L} {ω' : TileOmega P H T}
    (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet) (hx_coup : (st.curSt.site x).kind = .coupled)
    (hdist_surv : ∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).marked,
      ∀ i ∈ st.curSt.activeSet \ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried,
        T.R0 < ResetGeom.torusLinfDist H.L z i)
    (h1r : 1 / 2 ≤ ‖1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * (st.curSt.site x).rExact‖)
    (h1U : 1 / 2 ≤ ‖1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x‖)
    {rep : Torus3D H.L → PortIdx T}
    (hrep_site : ∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried, portSite T (rep z) = z)
    (hmp_x : tilePortMass2 T st (rep x) = P.w)
    (hZ_act : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried ⊆ st.curSt.activeSet)
    (hZ_K0 : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried ⊆ T.K_0)
    (hd_sum : 2 * A_pass * ∑ z : {z // z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried},
      ‖((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω' z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤ 1 / 2)
    (hdZ_unm : ∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried,
      z ∉ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).marked →
      ‖((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω' z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤ (1 + C_pre + P.C_r) * Real.sqrt T.t) :
    let cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
    let Z := cs.queried
    let G_ZZ := TrialUpdates.blockSub st.fullG Z
    let D_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal fun z => ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω' z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1
    let B_Z := D_Z * (1 + G_ZZ * D_Z)⁻¹
    let C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ := fun z z' =>
      (B_Z z z' / ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1)) /
        ((TrialUpdates.qrt (tilePortMass2 T st (rep z.1)) * TrialUpdates.qrt (tilePortMass2 T st (rep z'.1)) : ℝ) : ℂ)
    ((cs.marked = {x} ∧ omegaFinalSign T st.savedSign ω' x = !(st.savedSign x) ∧ ∀ z ∈ Z, z ≠ x → omegaFinalSign T st.savedSign ω' z = st.savedSign z) →
      ∀ hxZ' : x ∈ Z,
        let Δt := (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1
        let c_id_true : ℂ := ((Δt : ℂ) / (1 + (Δt : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        ‖C_port ⟨x, hxZ'⟩ ⟨x, hxZ'⟩ - c_id_true‖ ≤ C_casc * (Z.card : ℝ)) ∧
    (∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ cs.marked,
      ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) := by
  intro cs Z G_ZZ D_Z B_Z C_port
  have ht_pos := T.t_pos; have hA_pos : 0 < A_pass := lt_of_lt_of_le zero_lt_one hA_pass
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hB1 : 1 ≤ T.B_cap := by have := T.hB_ge; omega
  have hbi := bfsCascade_invariants T.B_cap T.R0 hB1 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
  have hsr := sigma_sub_reportMag_le H T.hs_lt
  have hlam_nn : 0 ≤ H.lam := P.hσ0.le.trans hsr.1
  constructor
  · rintro ⟨hmk_eq, hfx, _⟩ hxZ' Δt c_id_true
    have hΔt_le : |Δt| ≤ 2 * H.lam := by
      have hclk : (st.curSt.site x).clockIdx = s := hpre.hclock_rem x hx_rem hx_coup
      have ha_x : (st.curSt.site x).a = Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (st.savedSign x)) := by
        simpa [hclk] using (hpre.hcoup_cons x hx_act hx_coup).2
      dsimp only [Δt, coupledSlotUpdate]; rw [ha_x]; unfold Replay.reportVal
      have h1 : |Anderson3D.signVal (st.savedSign x ^^ true) * Replay.reportMag P.σ P.q H.m (s + 1)| ≤ H.lam := by
        rw [abs_mul, show |Anderson3D.signVal (st.savedSign x ^^ true)| = 1 by cases st.savedSign x <;> simp [Anderson3D.signVal],
          one_mul, abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]; exact (hsr.2.2.1 (s + 1) T.hs_lt).1.trans hsr.1
      have h2 : |Anderson3D.signVal (st.savedSign x) * Replay.reportMag P.σ P.q H.m s| ≤ H.lam := by
        rw [abs_mul, show |Anderson3D.signVal (st.savedSign x)| = 1 by cases st.savedSign x <;> simp [Anderson3D.signVal],
          one_mul, abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]; exact (hsr.2.2.1 s T.hs_lt.le).1.trans hsr.1
      linarith [abs_sub (Anderson3D.signVal (st.savedSign x ^^ true) * Replay.reportMag P.σ P.q H.m (s + 1))
        (Anderson3D.signVal (st.savedSign x) * Replay.reportMag P.σ P.q H.m s)]
    have hd0_sum : 2 * A_pass * ‖(coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.1‖ ≤ 1 / 2 := by
      have hA_le : ‖Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact‖ ≤ P.C_A := by
        simpa [tileSiteA, hx_coup, hpre.hpm_rem x hx_rem hx_act] using (hpre.hA_bounds x hx_act).2
      have hδ_le : ‖(coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.1‖ ≤ 4 * P.C_A * H.lam := by
        dsimp only [coupledSlotUpdate]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnum : ‖Replay.A_coupled (st.curSt.site x).a T.t (st.curSt.site x).rExact‖ * |Δt| ≤ P.C_A * (2 * H.lam) :=
          mul_le_mul hA_le hΔt_le (abs_nonneg _) hCA.le
        exact (div_le_div₀ (mul_nonneg hCA.le (mul_nonneg (by norm_num) hlam_nn)) hnum (by norm_num) h1r).trans_eq (by ring)
      calc 2 * A_pass * ‖(coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.1‖
          ≤ 2 * A_pass * (4 * P.C_A * (1 / (16 * A_pass * P.C_A))) :=
            mul_le_mul_of_nonneg_left (hδ_le.trans (mul_le_mul_of_nonneg_left hlam2 (by positivity))) (by positivity)
        _ = 1 / 2 := by field_simp [hA_pos.ne', hCA.ne']; ring
    have hpb := tile_cascade_B0_perturb hpre ht1 hx_rem hx_act hx_coup hxZ'
      (fun a ha b hb => hpre.hG_pass_unw a (hZ_K0 ha) b (hZ_K0 hb))
      hd_sum hd0_sum h1r h1U hfx
      (fun z hz hzx => hdZ_unm z hz (by rw [hmk_eq, Finset.mem_singleton]; exact hzx))
    have hCp_eq : C_port ⟨x, hxZ'⟩ ⟨x, hxZ'⟩ =
        B_Z ⟨x, hxZ'⟩ ⟨x, hxZ'⟩ / ((Real.sqrt T.t : ℂ) * st.sqrtA x * st.sqrtA x) /
          ((TrialUpdates.qrt P.w * TrialUpdates.qrt P.w : ℝ) : ℂ) := by
      dsimp only [C_port]; rw [hmp_x]
    rw [hCp_eq]
    exact hpb.trans (mul_le_mul_of_nonneg_right hCc_ge (Nat.cast_nonneg _))
  · intro u hu z hz
    obtain ⟨huA, huZ⟩ := Finset.mem_sdiff.mp hu
    have hdist_gt : T.R0 < ResetGeom.torusLinfDist H.L z (portSite T u) := hdist_surv z hz (portSite T u) hu
    have hW := hpre.hW_decay (portSite T u) huA z (hZ_act (hbi.2.2.1 hz))
    have hsym_d : ResetGeom.torusLinfDist H.L (portSite T u) z = ResetGeom.torusLinfDist H.L z (portSite T u) := by
      simp only [StageState.torusLinfDist_reset_eq_sweep]; exact SweepCommit.torusLinfDist_symm H.L _ _
    have htu_lt : T.t ^ (-Freedman.uPar) ≤ 1 + (ResetGeom.torusLinfDist H.L (portSite T u) z : ℝ) := by
      rw [hsym_d]
      have h1 : T.t ^ (-Freedman.uPar) ≤ (T.R0 : ℝ) := Nat.le_ceil _
      have h2 : (T.R0 : ℝ) < (ResetGeom.torusLinfDist H.L z (portSite T u) : ℝ) := by exact_mod_cast hdist_gt
      linarith
    have hw_ge : T.t ^ (-Freedman.betaPar * Freedman.uPar) ≤ torusSpatialWeight H.L (portSite T u) z := by
      unfold torusSpatialWeight TrialConc.spatialWeight
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) htu_lt (by unfold Freedman.betaPar; norm_num : (0 : ℝ) ≤ Freedman.betaPar)
      rwa [← Real.rpow_mul ht_pos.le, show -Freedman.uPar * Freedman.betaPar = -Freedman.betaPar * Freedman.uPar by ring] at h1
    have hW_le : ‖tilePhysW T st (portSite T u) z‖ ≤ C_pre * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
      have hpos : 0 < T.t ^ (-Freedman.betaPar * Freedman.uPar) := Real.rpow_pos_of_pos ht_pos _
      have hmul := (mul_le_mul_of_nonneg_right hw_ge (norm_nonneg (tilePhysW T st (portSite T u) z))).trans hW
      exact ((le_div_iff₀' hpos).mpr hmul).trans_eq (by rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]; congr 2; ring)
    have hT_le : ‖tilePortT T st u (rep z)‖ ≤ Real.sqrt T.t * ‖tilePhysW T st (portSite T u) z‖ := by
      unfold tilePortT TrialUpdates.portT tilePhysH
      rw [hrep_site z (hbi.2.2.1 hz), ite_eq_left ⟨huA, hZ_act (hbi.2.2.1 hz)⟩, norm_mul, norm_mul,
        Complex.norm_of_nonneg (mul_nonneg (TrialUpdates.qrt_nonneg _) (TrialUpdates.qrt_nonneg _)),
        Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hq1 : ∀ p : PortIdx T, TrialUpdates.qrt (tilePortMass2 T st p) ≤ 1 := fun p =>
        (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (tilePrestate_portP_bounds hpre p).2.1)).trans (by simp)
      have hqq : TrialUpdates.qrt (tilePortMass2 T st u) * TrialUpdates.qrt (tilePortMass2 T st (rep z)) ≤ 1 :=
        (mul_le_mul (hq1 u) (hq1 (rep z)) (TrialUpdates.qrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul_of_nonneg_right hqq (by positivity)).trans_eq (one_mul _)
    exact hT_le.trans ((mul_le_mul_of_nonneg_left hW_le (Real.sqrt_nonneg _)).trans_eq (by ring))

private lemma tile_cascade_woodbury_and_C {P : ScaleParams} {C_pre A_pass C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st)
    (hCc_def : C_casc = (4 / (P.c_A * Real.sqrt (min P.q P.w))) * (2 + C_pre + 2 * P.C_r))
    {Z mk : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)} {finSign : Torus3D H.L → Bool}
    {rep : Torus3D H.L → PortIdx T}
    (hZ_act : Z ⊆ st.curSt.activeSet) (hZ_K0 : Z ⊆ T.K_0)
    (hrep_prop : ∀ z ∈ Z, portSite T (rep z) = z ∧ min P.q P.w ≤ tilePortMass2 T st (rep z))
    (hsurv_iff : ∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z))
    (hsurv_pm : ∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → tilePortMass2 T preNext u = tilePortMass2 T st u ∧ tilePortP T preNext u = tilePortP T st u)
    (hpre_st : preNext.curSt = { st.curSt with site := fun i => if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i })
    (_hpre_pm : preNext.portMass = fun i => if i ∈ Z then 0 else st.portMass i)
    (hpre_sqA : preNext.sqrtA = st.sqrtA)
    (hpre_G : preNext.fullG = woodburyUpdateRes st.fullG Z (fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0))
    (hdZ_unm : ∀ z ∈ Z, z ∉ mk → ‖((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤ (1 + C_pre + P.C_r) * Real.sqrt T.t)
    (hdZ_any : ∀ z ∈ Z, ‖((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤ (2 + C_pre + P.C_r) * H.lam)
    (hd_sum : 2 * A_pass * ∑ z : {z // z ∈ Z}, ‖((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤ 1 / 2) :
    let G_ZZ := TrialUpdates.blockSub st.fullG Z
    let D_Z : Matrix {z // z ∈ Z} {z // z ∈ Z} ℂ := Matrix.diagonal fun z => ((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1
    let B_Z := D_Z * (1 + G_ZZ * D_Z)⁻¹
    let C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ := fun z z' =>
      (B_Z z z' / ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1)) /
        ((TrialUpdates.qrt (tilePortMass2 T st (rep z.1)) * TrialUpdates.qrt (tilePortMass2 T st (rep z'.1)) : ℝ) : ℂ)
    (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
    preNext.fullGᵀ = preNext.fullG ∧
    (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z') ∧
    (∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t)) ∧
    (∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc) := by
  intro G_ZZ D_Z B_Z C_port
  have ht_pos := T.t_pos; have hA_pos : 0 < A_pass := lt_of_lt_of_le zero_lt_one hA_pass
  have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_pre
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hmqw : 0 < min P.q P.w := lt_min P.hq0 P.hw_pos
  have hlam_nn : 0 ≤ H.lam := P.hσ0.le.trans (sigma_sub_reportMag_le H T.hs_lt).1
  let dZ_raw : {z // z ∈ Z} → ℂ := fun z => ((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1
  let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
  have hpm_nn : ∀ i, 0 ≤ st.portMass i := fun i => by
    by_cases hi : i ∈ st.curSt.activeSet
    · exact P.hq0.le.trans (hpre.hpm_act i hi).1
    · rw [hpre.hpm_term i hi]
  have hsqA_ne : ∀ z ∈ Z, st.sqrtA z ≠ 0 := fun z hz h0 => by
    have := (hpre.hA_bounds z (hZ_act hz)).1; rw [← hpre.hsqA z (hZ_act hz), h0, mul_zero, norm_zero] at this; linarith [P.hcA_pos]
  have hex := tile_cascade_step_exact st Z finSign (by positivity : 0 ≤ 2 * A_pass) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hpre.hHG (fun a ha b hb => hpre.hG_pass_unw a (hZ_K0 ha) b (hZ_K0 hb))
    hsqA_ne hZ_act hpm_nn hd_sum
  have hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b := fun a b ha hb haV hbV => by
    have haS := ((hsurv_iff a).mp ⟨ha, haV⟩).2; have hbS := ((hsurv_iff b).mp ⟨hb, hbV⟩).2
    have hH_eq : tilePhysH T preNext (portSite T a) (portSite T b) - tilePhysH T st (portSite T a) (portSite T b) =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
          (B_Z z z' / ((Real.sqrt T.t : ℂ) * st.sqrtA z.1 * st.sqrtA z'.1)) *
            tilePhysH T st (portSite T a) z.1 * tilePhysH T st z'.1 (portSite T b) := by
      have h1 := hex.2.2.2.1 (portSite T a) haS (portSite T b) hbS
      have hDZ_eq : (Matrix.diagonal fun z : {z // z ∈ Z} =>
          if z.1 ∈ Z then ((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1 else 0) = D_Z := by
        congr 1; funext z; exact ite_eq_left z.2
      dsimp only at h1; rw [hDZ_eq] at h1
      unfold tilePhysH tilePhysW at h1 ⊢
      rw [hpre_st, hpre_sqA, hpre_G]
      exact h1
    unfold tilePortT TrialUpdates.portT
    rw [(hsurv_pm a haS).1, (hsurv_pm b hbS).1, ← mul_sub, hH_eq, mul_neg, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    have hqz : ((TrialUpdates.qrt (tilePortMass2 T st (rep z.1)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le hmqw (hrep_prop z.1 z.2).2))).ne'
    have hqz' : ((TrialUpdates.qrt (tilePortMass2 T st (rep z'.1)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le hmqw (hrep_prop z'.1 z'.2).2))).ne'
    dsimp only [C_port]; rw [(hrep_prop z.1 z.2).1, (hrep_prop z'.1 z'.2).1]; push_cast; field_simp [hqz, hqz']
  have hBZ_bds := TrialUpdates.cascade_BZ_entry_and_perturb_bounds G_ZZ dZ_raw (fun _ => 0)
    (by positivity : 0 ≤ 2 * A_pass) (fun a b => hpre.hG_pass_unw a.1 (hZ_K0 a.2) b.1 (hZ_K0 b.2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hd_sum (by simp)
  have hBZ_le : ∀ z z' : {z // z ∈ Z}, ‖B_Z z z'‖ ≤ 2 * min ‖dZ_raw z‖ ‖dZ_raw z'‖ := fun z z' => by
    have h4a : ∀ u : {z // z ∈ Z}, 4 * A_pass * ‖dZ_raw u‖ ≤ 1 := fun u => by
      have hs := Finset.single_le_sum (f := fun a : {z // z ∈ Z} => ‖dZ_raw a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ u)
      linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * A_pass)]
    have hdiff := hBZ_bds.2.2.1 z z'
    rw [show 2 * A_pass / (1 - (1 / 2 : ℝ)) = 4 * A_pass by ring] at hdiff
    have hoff_l : ‖(B_Z - D_Z) z z'‖ ≤ ‖dZ_raw z‖ := by
      calc ‖(B_Z - D_Z) z z'‖ ≤ ‖dZ_raw z‖ * (4 * A_pass * ‖dZ_raw z'‖) := by linarith
        _ ≤ ‖dZ_raw z‖ * 1 := mul_le_mul_of_nonneg_left (h4a z') (norm_nonneg _)
        _ = ‖dZ_raw z‖ := mul_one _
    have hoff_r : ‖(B_Z - D_Z) z z'‖ ≤ ‖dZ_raw z'‖ := by
      calc ‖(B_Z - D_Z) z z'‖ ≤ (4 * A_pass * ‖dZ_raw z‖) * ‖dZ_raw z'‖ := by linarith
        _ ≤ 1 * ‖dZ_raw z'‖ := mul_le_mul_of_nonneg_right (h4a z) (norm_nonneg _)
        _ = ‖dZ_raw z'‖ := one_mul _
    by_cases hzz : z = z'
    · subst hzz
      have htri := norm_add_le ((B_Z - D_Z) z z) (D_Z z z)
      rw [show (B_Z - D_Z) z z + D_Z z z = B_Z z z by simp] at htri
      dsimp only [D_Z] at htri; rw [Matrix.diagonal_apply_eq] at htri; rw [min_self]; linarith
    · have h0 : D_Z z z' = 0 := Matrix.diagonal_apply_ne _ hzz
      rw [Matrix.sub_apply, h0, sub_zero] at hoff_l hoff_r
      exact (le_min hoff_l hoff_r).trans (by linarith [le_min (norm_nonneg (dZ_raw z)) (norm_nonneg (dZ_raw z'))])
  have hCport_div : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ (2 / (P.c_A * Real.sqrt (min P.q P.w))) * (min ‖dZ_raw z‖ ‖dZ_raw z'‖ / Real.sqrt T.t) := fun z z' => by
    dsimp only [C_port]
    rw [norm_div, norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg (mul_nonneg (TrialUpdates.qrt_nonneg _) (TrialUpdates.qrt_nonneg _)), div_div]
    have hsqA_ge : ∀ u : {z // z ∈ Z}, Real.sqrt P.c_A ≤ ‖st.sqrtA u.1‖ := fun u => by
      have h1 := (hpre.hA_bounds u.1 (hZ_act u.2)).1
      rw [← hpre.hsqA u.1 (hZ_act u.2), norm_mul, ← sq] at h1
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h1⟩
    have hq_ge : ∀ u : {z // z ∈ Z}, TrialUpdates.qrt (min P.q P.w) ≤ TrialUpdates.qrt (tilePortMass2 T st (rep u.1)) := fun u =>
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hrep_prop u.1 u.2).2)
    have hden_ge : Real.sqrt T.t * P.c_A * Real.sqrt (min P.q P.w) ≤
        Real.sqrt T.t * ‖st.sqrtA z.1‖ * ‖st.sqrtA z'.1‖ *
          (TrialUpdates.qrt (tilePortMass2 T st (rep z.1)) * TrialUpdates.qrt (tilePortMass2 T st (rep z'.1))) := by
      have hAA : P.c_A ≤ ‖st.sqrtA z.1‖ * ‖st.sqrtA z'.1‖ :=
        (mul_le_mul (hsqA_ge z) (hsqA_ge z') (Real.sqrt_nonneg _) (norm_nonneg _)).trans_eq' (Real.mul_self_sqrt P.hcA_pos.le)
      have hqq : Real.sqrt (min P.q P.w) ≤ TrialUpdates.qrt (tilePortMass2 T st (rep z.1)) * TrialUpdates.qrt (tilePortMass2 T st (rep z'.1)) :=
        (mul_le_mul (hq_ge z) (hq_ge z') (TrialUpdates.qrt_nonneg _) (TrialUpdates.qrt_nonneg _)).trans_eq' (TrialUpdates.qrt_mul_self _)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hAA (Real.sqrt_nonneg T.t)) hqq (Real.sqrt_nonneg _) (by positivity)
      linarith [show Real.sqrt T.t * (‖st.sqrtA z.1‖ * ‖st.sqrtA z'.1‖) *
          (TrialUpdates.qrt (tilePortMass2 T st (rep z.1)) * TrialUpdates.qrt (tilePortMass2 T st (rep z'.1))) =
        Real.sqrt T.t * ‖st.sqrtA z.1‖ * ‖st.sqrtA z'.1‖ *
          (TrialUpdates.qrt (tilePortMass2 T st (rep z.1)) * TrialUpdates.qrt (tilePortMass2 T st (rep z'.1))) by ring]
    have hden_pos : 0 < Real.sqrt T.t * P.c_A * Real.sqrt (min P.q P.w) :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr ht_pos) P.hcA_pos) (Real.sqrt_pos.mpr hmqw)
    calc ‖B_Z z z'‖ / _ ≤ (2 * min ‖dZ_raw z‖ ‖dZ_raw z'‖) / (Real.sqrt T.t * P.c_A * Real.sqrt (min P.q P.w)) :=
          div_le_div₀ (by positivity) (hBZ_le z z') hden_pos hden_ge
      _ = (2 / (P.c_A * Real.sqrt (min P.q P.w))) * (min ‖dZ_raw z‖ ‖dZ_raw z'‖ / Real.sqrt T.t) := by ring
  have hG'_sym : preNext.fullGᵀ = preNext.fullG := by
    rw [hpre_G]; exact woodburyUpdateRes_transpose st.fullG hpre.hGsym Z dZ hex.1
  have hC_sym : ∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z' := fun z z' => by
    have hGT : G_ZZᵀ = G_ZZ := by ext a b; simpa [G_ZZ, TrialUpdates.blockSub, Traces.submat, Matrix.transpose_apply] using congrFun (congrFun hpre.hGsym a.1) b.1
    have hDZ_eq : (Matrix.diagonal fun a : {z // z ∈ Z} => dZ a.1) = D_Z := by congr 1; funext a; exact ite_eq_left a.2
    have hMZ : (1 + G_ZZ * D_Z) * (1 + G_ZZ * D_Z)⁻¹ = 1 := by have h1 := hex.1; dsimp only at h1; rwa [hDZ_eq] at h1
    have hBT := woodbury_DM_transpose G_ZZ dZ_raw hGT hMZ
    have hBsym : B_Z z' z = B_Z z z' := by have h := congrFun (congrFun hBT z) z'; rw [Matrix.transpose_apply] at h; exact h
    dsimp only [C_port]; rw [hBsym]; ring
  have hAq_pos : 0 < P.c_A * Real.sqrt (min P.q P.w) := mul_pos P.hcA_pos (Real.sqrt_pos.mpr hmqw)
  have h2Aq_nn : 0 ≤ 2 / (P.c_A * Real.sqrt (min P.q P.w)) := div_nonneg (by norm_num) hAq_pos.le
  have hCr_nn : 0 ≤ P.C_r := le_trans P.hcr_pos.le P.hcr_le
  refine ⟨hT_eq, hG'_sym, hC_sym, fun z z' => ?_, fun z z' hor => ?_⟩
  · refine (hCport_div z z').trans ?_
    have hm : min ‖dZ_raw z‖ ‖dZ_raw z'‖ ≤ (2 + C_pre + P.C_r) * H.lam := (min_le_left _ _).trans (hdZ_any z.1 z.2)
    have h1 : (2 / (P.c_A * Real.sqrt (min P.q P.w))) * (min ‖dZ_raw z‖ ‖dZ_raw z'‖ / Real.sqrt T.t) ≤
        (2 / (P.c_A * Real.sqrt (min P.q P.w)) * (2 + C_pre + P.C_r)) * (H.lam / Real.sqrt T.t) :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg T.t)) h2Aq_nn).trans_eq (by ring)
    have h2 : 2 / (P.c_A * Real.sqrt (min P.q P.w)) * (2 + C_pre + P.C_r) ≤ C_casc := by
      rw [hCc_def]
      exact mul_le_mul (div_le_div_of_nonneg_right (by norm_num) hAq_pos.le) (by linarith) (by linarith) (div_nonneg (by norm_num) hAq_pos.le)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (div_nonneg hlam_nn (Real.sqrt_nonneg _)))
  · refine (hCport_div z z').trans ?_
    have hm : min ‖dZ_raw z‖ ‖dZ_raw z'‖ ≤ (1 + C_pre + P.C_r) * Real.sqrt T.t :=
      hor.elim (fun h => (min_le_left _ _).trans (hdZ_unm z.1 z.2 h)) (fun h => (min_le_right _ _).trans (hdZ_unm z'.1 z'.2 h))
    have hdiv : min ‖dZ_raw z‖ ‖dZ_raw z'‖ / Real.sqrt T.t ≤ 1 + C_pre + P.C_r :=
      (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg T.t)).trans_eq (mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr ht_pos).ne')
    refine (mul_le_mul_of_nonneg_left hdiv h2Aq_nn).trans ?_
    rw [hCc_def]
    exact mul_le_mul (div_le_div_of_nonneg_right (by norm_num) hAq_pos.le) (by linarith) (by linarith) (div_nonneg (by norm_num) hAq_pos.le)

/-- **Unified Non-Aborted Cascade Port Algebra & Coefficient Bounds**:
provides exact `rep`, `C_port`, Woodbury transfer, unmarked `O(1)` and marked `O(λ_m / √t)` coefficient bounds,
`E_1 \ E_2` perturbation to `c_id true`, marked-to-survivor decay, and `V_Z` Schur inverse bounds. -/
theorem tile_cascade_port_bounds (P : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) :
    ∃ (C_B C_casc t_casc lam_casc : ℝ),
      0 < C_B ∧ 0 < C_casc ∧ 0 < t_casc ∧ t_casc ≤ 1 / 2 ∧ 0 < lam_casc ∧ lam_casc ≤ 1 ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T},
        TilePrestateCond P H T A_pass C_pre st → T.B_cap ≤ B_cap → T.t ≤ t_casc → H.lam ≤ lam_casc →
        T.isLate = true → 1 ≤ s → T.allAux = false →
        ∀ {x : Torus3D H.L} {ω' : TileOmega P H T},
          x ∈ st.remSlots → x ∈ st.curSt.activeSet → (st.curSt.site x).kind = .coupled →
          x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
          (∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).marked,
            ∀ i ∈ st.curSt.activeSet \ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried,
              T.R0 < ResetGeom.torusLinfDist H.L z i) →
          let elig := st.curSt.activeSet \ st.curSt.pendingSet
          let finSign := omegaFinalSign T st.savedSign ω'
          let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
          cs.aborted = false →
          let Z := cs.queried
          let dZ : Torus3D H.L → ℂ := fun z =>
            if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
          let siteNew : Torus3D H.L → SiteData := fun i =>
            if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m }
            else st.curSt.site i
          let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
          ∀ (preNext : TileExecState P H T),
            preNext.curSt = { st.curSt with site := siteNew } →
            preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
            preNext.sqrtA = st.sqrtA →
            preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
            (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
            ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
              (x ∈ Z ∧ Z ⊆ st.curSt.activeSet ∧ Z ⊆ T.Q_0 ∧ cs.marked ⊆ Z ∧ cs.marked.card ≤ B_cap ∧
                (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar)) ∧
              (rep x = bitPortOf T x hx_Q0 ∧ ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
              ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
               (∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z →
                 tilePortMass2 T preNext u = tilePortMass2 T st u ∧ tilePortP T preNext u = tilePortP T st u) ∧
               (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
                 tilePortT T preNext a b - tilePortT T st a b =
                   -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
                preNext.fullGᵀ = preNext.fullG ∧
                (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
              ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t)) ∧
               (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc) ∧
               ((cs.marked = {x} ∧ finSign x = !(st.savedSign x) ∧ ∀ z ∈ Z, z ≠ x → finSign z = st.savedSign z) →
                 ∀ hxZ : x ∈ Z,
                   let Δt := (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1
                   let c_id_true : ℂ := ((Δt : ℂ) / (1 + (Δt : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
                   ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_id_true‖ ≤ C_casc * (Z.card : ℝ))) ∧
              ((∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ cs.marked,
                  ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) ∧
               (let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1
                MK * MK⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, ‖MK⁻¹ a b‖ ≤ 2) ∧
               (let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
                let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v : {v // v ∈ V_Z} => TrialUpdates.graphLaplacian w0 u.1 v.1
                let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
                MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)) := by
  obtain ⟨C_ward, _, t_ward, hCw, _, htw, htw_half, hward⟩ := tilePrestate_port_ward_local P C_pre hC_pre
  obtain ⟨_, _, _, _, _, t_c, lam_c, _, _, _, _, _, htc_pos, htc_half, hlc_pos, hlc_le1, hcm_all⟩ := tile_single_slot_c_moments P C_pre hC_pre
  have hC_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hC_pre
  have hA_pos : 0 < A_pass := lt_of_lt_of_le zero_lt_one hA_pass
  have hCA : 0 < P.C_A := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hmqw : 0 < min P.q P.w := lt_min P.hq0 P.hw_pos
  let P_min : ℝ := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
  let P_max : ℝ := P.C_r / P.c_A
  have hPmin_pos : 0 < P_min := mul_pos (Real.sqrt_pos.mpr hmqw) (div_pos P.hcr_pos hCA)
  have hPmax_pos : 0 < P_max := div_pos hCr P.hcA_pos
  let C_B : ℝ := (4 * (B_cap : ℝ) + 5) ^ 3
  let C_casc : ℝ := (4 / (P.c_A * Real.sqrt (min P.q P.w))) * (2 + C_pre + 2 * P.C_r)
  let t_q0 : ℝ := (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar))
  let t_dz : ℝ := (1 / (8 * A_pass * C_B * (1 + C_pre + P.C_r))) ^ (1 / ((1 / 2 : ℝ) - 3 * Freedman.uPar))
  let t_K : ℝ := min (1 / (4 * C_pre ^ 2)) ((1 / (8 * C_B * C_pre ^ 2)) ^ (1 / (1 - 3 * Freedman.uPar)))
  let t_D : ℝ := min ((P_min / (2 * C_ward)) ^ (1 / Freedman.aStarPar))
    ((P_min ^ 2 / (8 * C_B * P_max ^ 2 * C_pre ^ 2)) ^ (1 / (1 - 3 * Freedman.uPar)))
  let t_casc : ℝ := min (min (min t_ward t_c) (min t_q0 t_dz)) (min t_K t_D)
  let lam_casc : ℝ := min lam_c (min (1 / (8 * A_pass * (B_cap : ℝ) * (2 + C_pre + P.C_r))) (1 / (16 * A_pass * P.C_A)))
  have hCB_pos : 0 < C_B := by positivity
  have hCc_pos : 0 < C_casc := mul_pos (div_pos (by norm_num) (mul_pos P.hcA_pos (Real.sqrt_pos.mpr hmqw))) (by linarith)
  have ht_casc_pos : 0 < t_casc := by
    have hB_pos : (0 : ℝ) < (B_cap : ℝ) := by exact_mod_cast (by omega : 0 < B_cap)
    have h1 : 0 < t_q0 := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < t_dz := Real.rpow_pos_of_pos (by positivity) _
    have h3 : 0 < t_K := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    have h4 : 0 < t_D := lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
    exact lt_min (lt_min (lt_min htw htc_pos) (lt_min h1 h2)) (lt_min h3 h4)
  have hlam_casc_pos : 0 < lam_casc := by
    have hB_pos : (0 : ℝ) < (B_cap : ℝ) := by exact_mod_cast (by omega : 0 < B_cap)
    exact lt_min hlc_pos (lt_min (by positivity) (by positivity))
  refine ⟨C_B, C_casc, t_casc, lam_casc, hCB_pos, hCc_pos, ht_casc_pos,
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans htw_half)),
    hlam_casc_pos, (min_le_left _ _).trans hlc_le1, ?_⟩
  intro H s l T st hpre hB_le ht_le hlam_le hlate hs1 hallAux x ω' hx_rem hx_act hx_coup hx_tile hx_Q0 hguard elig finSign cs hab Z dZ siteNew V_Z preNext hpre_st hpre_pm hpre_sqA hpre_G hpre_rem
  have ht_pos := T.t_pos; have ht_ward : T.t ≤ t_ward := ht_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ht_c : T.t ≤ t_c := ht_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ht1 : T.t ≤ 1 := (ht_ward.trans htw_half).trans (by norm_num)
  have hlam_c : H.lam ≤ lam_c := hlam_le.trans (min_le_left _ _)
  have hB_r : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB_le
  have hB1 : 1 ≤ T.B_cap := by have := T.hB_ge; omega
  have hbi := bfsCascade_invariants T.B_cap T.R0 hB1 elig st.savedSign finSign x
  have hru := bfsCascade_root_and_unmarked T.B_cap T.R0 elig st.savedSign finSign x
  have hxZ : x ∈ Z := hru.2.1
  have hZ_act : Z ⊆ st.curSt.activeSet := fun z hz => (hbi.1 z hz).elim (fun h => h ▸ hx_act) (fun h => (Finset.mem_sdiff.mp h).1)
  have hZ_K0 : Z ⊆ T.K_0 := fun z hz => (T.hU_cascade_closed x hx_tile z (by simpa [TileConfig.R0, TileConfig.t] using hbi.2.1 z hz)).2
  have hmk_card : cs.marked.card ≤ B_cap := (hbi.2.2.2.1 hab).1.trans hB_le
  have hR0_le : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
    have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hcl : (T.R0 : ℝ) < T.t ^ (-Freedman.uPar) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le _)
    linarith
  have hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by
    have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar) := by nlinarith
    have hc : (Z.card : ℝ) ≤ (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 := by exact_mod_cast hbi.2.2.2.2
    calc (Z.card : ℝ) ≤ ((4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar)) ^ 3 := hc.trans (pow_le_pow_left₀ (by positivity) hlin 3)
      _ = C_B * (T.t ^ (-Freedman.uPar)) ^ 3 := by rw [mul_pow]
      _ = C_B * T.t ^ (-3 * Freedman.uPar) := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
  have hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar) := by
    have hsub : V_Z ⊆ Z.biUnion (fun z => Finset.univ.filter fun p : PortIdx T => portSite T p = z) := fun p hp =>
      Finset.mem_biUnion.mpr ⟨portSite T p, (Finset.mem_filter.mp hp).2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hc : V_Z.card ≤ 2 * Z.card := by
      calc V_Z.card ≤ (Z.biUnion (fun z => Finset.univ.filter fun p : PortIdx T => portSite T p = z)).card := Finset.card_le_card hsub
        _ ≤ ∑ z ∈ Z, (Finset.univ.filter fun p : PortIdx T => portSite T p = z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Z, 2 := Finset.sum_le_sum fun z _ => portSite_fiber_card_le_two T z
        _ = 2 * Z.card := by simp [mul_comm]
    have hcr : (V_Z.card : ℝ) ≤ 2 * (Z.card : ℝ) := by exact_mod_cast hc
    linarith
  have hZ_buf : ∀ z ∈ Z, (ResetGeom.torusL1Dist H.L x z : ℝ) ≤ (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) := fun z hz => by
    have h1 : (ResetGeom.torusL1Dist H.L x z : ℝ) ≤ 3 * (((T.B_cap + 1) * T.R0 : ℕ) : ℝ) := by
      exact_mod_cast (torusL1Dist_le_three_linf_and_tri x z z).1.trans (Nat.mul_le_mul_left 3 (hbi.2.1 z hz))
    have h2 : 3 * (((T.B_cap + 1) * T.R0 : ℕ) : ℝ) ≤ 6 * ((B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar) := by
      push_cast; nlinarith [hR0_le, hB_r]
    have h3 : T.t ^ (5 - Freedman.uPar) ≤ 1 / (12 * ((B_cap : ℝ) + 1)) := by
      have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        (by unfold Freedman.uPar; norm_num : (0 : ℝ) ≤ 5 - Freedman.uPar)
      dsimp only [t_q0] at hp
      rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (12 * ((B_cap : ℝ) + 1))),
        one_div_mul_cancel (by unfold Freedman.uPar; norm_num), Real.rpow_one] at hp
    have hmul : T.t ^ (-Freedman.uPar) = T.t ^ (5 - Freedman.uPar) * T.t ^ (-5 : ℝ) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
    have h4 : 6 * ((B_cap : ℝ) + 1) * T.t ^ (5 - Freedman.uPar) ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < 12 * ((B_cap : ℝ) + 1) := by positivity
      calc 6 * ((B_cap : ℝ) + 1) * T.t ^ (5 - Freedman.uPar)
          ≤ 6 * ((B_cap : ℝ) + 1) * (1 / (12 * ((B_cap : ℝ) + 1))) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1 / 2 := by field_simp [hpos.ne']; ring
    calc (ResetGeom.torusL1Dist H.L x z : ℝ) ≤ 6 * ((B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar) := h1.trans h2
      _ = (6 * ((B_cap : ℝ) + 1) * T.t ^ (5 - Freedman.uPar)) * T.t ^ (-5 : ℝ) := by rw [hmul]; ring
      _ ≤ (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ht_pos.le _)
  have hZ_Q0 : Z ⊆ T.Q_0 := fun z hz => by
    by_contra hnot
    have hge := hpre.hQ0_buffer x hx_tile z hnot
    linarith [hZ_buf z hz, Real.rpow_pos_of_pos ht_pos (-5 : ℝ)]
  have hZ_far_Q0 : ∀ z ∈ Z, ∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L z y : ℝ) := fun z hz y hy => by
    have htri : (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (ResetGeom.torusL1Dist H.L x z : ℝ) + (ResetGeom.torusL1Dist H.L z y : ℝ) := by
      exact_mod_cast (torusL1Dist_le_three_linf_and_tri x z y).2
    linarith [hpre.hQ0_buffer x hx_tile y hy, hZ_buf z hz]
  -- Pointwise dZ bounds and Neumann condition via helper
  have ht_dz_le : T.t ^ ((1 / 2 : ℝ) - 3 * Freedman.uPar) ≤ 1 / (8 * A_pass * C_B * (1 + C_pre + P.C_r)) := by
    have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      (by unfold Freedman.uPar; norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) - 3 * Freedman.uPar)
    dsimp only [t_dz] at hp
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (8 * A_pass * C_B * (1 + C_pre + P.C_r))),
      one_div_mul_cancel (by unfold Freedman.uPar; norm_num), Real.rpow_one] at hp
  obtain ⟨hdZ_unm, hdZ_any, hd_sum⟩ := tile_cascade_dZ_bounds hB hC_pre hA_pass hCB_pos hpre ht1 hlate ht_dz_le
    (hlam_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hZ_act hbi.2.2.1 hmk_card hZ_card hru.2.2
  have hsr := sigma_sub_reportMag_le H T.hs_lt
  -- Representative port map & exact Woodbury transfer
  let rep : Torus3D H.L → PortIdx T := fun z =>
    if hz : z ∈ Z then if z = x then bitPortOf T z (hZ_Q0 hz) else resPortOf T z (hZ_Q0 hz) else bitPortOf T x hx_Q0
  have hrep_x : rep x = bitPortOf T x hx_Q0 := by
    dsimp only [rep]; rw [dite_eq_left hxZ, ite_eq_left rfl]
  have hrep_prop : ∀ z ∈ Z, portSite T (rep z) = z ∧ min P.q P.w ≤ tilePortMass2 T st (rep z) := fun z hz => by
    dsimp only [rep]; rw [dite_eq_left hz]
    by_cases hzx : z = x
    · rw [ite_eq_left hzx]; subst hzx
      refine ⟨portSite_bitPortOf T z _, ?_⟩
      unfold tilePortMass2; rw [portSite_bitPortOf, portIsBit_bitPortOf]; simp only [hx_act, hx_rem, not_true_eq_false, ↓reduceIte]; exact min_le_right _ _
    · rw [ite_eq_right hzx]
      refine ⟨portSite_resPortOf T z _, ?_⟩
      unfold tilePortMass2; rw [portSite_resPortOf, portIsBit_resPortOf]
      simp only [hZ_act hz, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
      by_cases hr : z ∈ st.remSlots
      · rw [ite_eq_left hr]; exact min_le_left _ _
      · rw [ite_eq_right hr]; exact (min_le_left _ _).trans (hpre.hpm_act z (hZ_act hz)).1
  have hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z := fun z hz =>
    ⟨(hrep_prop z hz).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hrep_prop z hz).1]; exact hz, lt_of_lt_of_le hmqw (hrep_prop z hz).2⟩⟩
  have hact_pre : preNext.curSt.activeSet = st.curSt.activeSet \ Z := by
    ext i; simp only [GlobalStageState.activeSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hpre_st, siteNew]
    by_cases hi : i ∈ Z <;> simp [hi]
  have hsurv_pm : ∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z →
      tilePortMass2 T preNext u = tilePortMass2 T st u ∧ tilePortP T preNext u = tilePortP T st u := fun u hu => by
    obtain ⟨huA, huZ⟩ := Finset.mem_sdiff.mp hu
    have hux : portSite T u ≠ x := fun h => huZ (h ▸ hxZ)
    have hpm_eq : tilePortMass2 T preNext u = tilePortMass2 T st u := by
      simp only [tilePortMass2, hact_pre, hu, huA, hpre_pm, ite_eq_right huZ, hpre_rem _ hux, not_true_eq_false, ↓reduceIte]
    refine ⟨hpm_eq, ?_⟩
    unfold tilePortP TrialUpdates.portP tileSiteA
    rw [hpm_eq, hpre_st, hpre_pm]; simp only [siteNew, huZ, ↓reduceIte]
  have hsurv_iff : ∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔
      (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z) := fun u => by
    constructor
    · rintro ⟨hpos, hnV⟩
      have huA : portSite T u ∈ preNext.curSt.activeSet := by
        by_contra hna; simp [tilePortMass2, hna] at hpos
      rw [hact_pre] at huA; rw [(hsurv_pm u huA).1] at hpos; exact ⟨hpos, huA⟩
    · rintro ⟨hpos, hu⟩
      rw [← (hsurv_pm u hu).1] at hpos
      exact ⟨hpos, fun hV => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mp hV).2.1⟩
  have hd_sum_raw : 2 * A_pass * ∑ z : {z // z ∈ Z}, ‖((P.σ * Anderson3D.signVal (finSign z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1‖ ≤ 1 / 2 := by
    simpa [dZ, ite_eq_left] using hd_sum
  have hdZ_unm_raw : ∀ z ∈ Z, z ∉ cs.marked → ‖((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤ (1 + C_pre + P.C_r) * Real.sqrt T.t :=
    fun z hz hnm => by simpa [dZ, ite_eq_left hz] using hdZ_unm z hz hnm
  have hdZ_any_raw : ∀ z ∈ Z, ‖((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z‖ ≤ (2 + C_pre + P.C_r) * H.lam :=
    fun z hz => by simpa [dZ, ite_eq_left hz] using hdZ_any z hz
  obtain ⟨hT_eq, hG'_sym, hC_sym, hC_any, hC_unm⟩ := tile_cascade_woodbury_and_C hC_pre hA_pass hpre rfl hZ_act hZ_K0 hrep_prop
    hsurv_iff hsurv_pm hpre_st hpre_pm hpre_sqA hpre_G hdZ_unm_raw hdZ_any_raw hd_sum_raw
  have hcm_x := (hcm_all hpre ht_c hlam_c hx_rem hx_act hx_tile hx_Q0).2.2.2 ⟨hx_coup, hallAux⟩
  have hCc_ge : (4 / (P.c_A * Real.sqrt P.w)) * (1 + C_pre + 2 * P.C_r) ≤ C_casc := by
    dsimp only [C_casc]
    have h1 : 4 / (P.c_A * Real.sqrt P.w) ≤ 4 / (P.c_A * Real.sqrt (min P.q P.w)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos P.hcA_pos (Real.sqrt_pos.mpr hmqw))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) P.hcA_pos.le)
    exact mul_le_mul h1 (by linarith) (by linarith) (div_nonneg (by norm_num) (mul_nonneg P.hcA_pos.le (Real.sqrt_nonneg _)))
  have hmp_x : tilePortMass2 T st (rep x) = P.w := by
    rw [hrep_x]; unfold tilePortMass2; rw [portSite_bitPortOf, portIsBit_bitPortOf]; simp [hx_act, hx_rem]
  obtain ⟨hC_pert, hmk_decay⟩ := tile_cascade_pert_and_decay hC_pre hA_pass hpre ht1
    (hlam_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hCc_ge hx_rem hx_act hx_coup hguard
    (hcm_x.1 true).1 (hcm_x.1 true).2 (fun z hz => (hrep_prop z hz).1) hmp_x hZ_act hZ_K0 hd_sum_raw hdZ_unm_raw
  have htK2_le : T.t ^ (1 - 3 * Freedman.uPar) ≤ 1 / (8 * C_B * C_pre ^ 2) := by
    have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      (by unfold Freedman.uPar; norm_num : (0 : ℝ) ≤ 1 - 3 * Freedman.uPar)
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (8 * C_B * C_pre ^ 2)),
      one_div_mul_cancel (by unfold Freedman.uPar; norm_num), Real.rpow_one] at hp
  have htD1_le : T.t ^ Freedman.aStarPar ≤ P_min / (2 * C_ward) := by
    have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (by unfold Freedman.aStarPar Freedman.sPar; norm_num : (0 : ℝ) ≤ Freedman.aStarPar)
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ P_min / (2 * C_ward)),
      one_div_mul_cancel (by unfold Freedman.aStarPar Freedman.sPar; norm_num), Real.rpow_one] at hp
  have htD2_le : T.t ^ (1 - 3 * Freedman.uPar) ≤ P_min ^ 2 / (8 * C_B * P_max ^ 2 * C_pre ^ 2) := by
    have hp := Real.rpow_le_rpow ht_pos.le (ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      (by unfold Freedman.uPar; norm_num : (0 : ℝ) ≤ 1 - 3 * Freedman.uPar)
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ P_min ^ 2 / (8 * C_B * P_max ^ 2 * C_pre ^ 2)),
      one_div_mul_cancel (by unfold Freedman.uPar; norm_num), Real.rpow_one] at hp
  obtain ⟨hK_inv, hD_inv⟩ := tile_cascade_schur_invs hC_pre hCB_pos hCw hpre ht1 (fun u hu => (Finset.mem_filter.mp hu).2) hVZ_card
    (ht_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) htK2_le htD1_le htD2_le
    (fun u huZ hu_pos => (hward hpre ht_ward u hu_pos (hZ_far_Q0 (portSite T u) huZ)).1)
  exact ⟨rep, _, ⟨hxZ, hZ_act, hZ_Q0, hbi.2.2.1, hmk_card, hZ_card, hVZ_card⟩, ⟨hrep_x, hrep_VZ⟩,
    ⟨hsurv_iff, fun u h1 h2 => hsurv_pm u ((hsurv_iff u).mp ⟨h1, h2⟩).2, hT_eq, hG'_sym, hC_sym⟩,
    ⟨hC_any, hC_unm, hC_pert⟩, ⟨hmk_decay, hK_inv, hD_inv⟩⟩

/-- **Exact Step-Increment Classifier (`ΔJ`, `ΔL`)** on `stepOverride`:
gives `ΔJ = 0, ΔL = 0` when stopped, and at unstopped `st` identifies the exact branch (`terminal`,
`auxiliary`, `coupled` single-slot, `aborted` cascade, or non-aborted `cascade`). -/
theorem tile_step_increment_cases {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T) :
    ((runTilePrefix T st0 initSign A_pass k ω).stopped = true →
      (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ - (runTilePrefix T st0 initSign A_pass k ω).recJ = 0 ∧
      (runTilePrefix T st0 initSign A_pass (k + 1) ω).recL - (runTilePrefix T st0 initSign A_pass k ω).recL = 0) ∧
    ∀ (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
      (idx : Fin (T.numSlots - k)) (ξ : Bool)
      (u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1),
      let st := runTilePrefix T st0 initSign A_pass k ω
      let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let hrem : idx.val < st.remSlots.length := by
        rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      let ΔJ := (runTilePrefix T st0 initSign A_pass (k + 1) ω').recJ - (runTilePrefix T st0 initSign A_pass k ω').recJ
      let ΔL := (runTilePrefix T st0 initSign A_pass (k + 1) ω').recL - (runTilePrefix T st0 initSign A_pass k ω').recL
      (x ∈ st.remSlots ∧ x ∈ T.Q_tile ∧ x ∈ T.Q_0) ∧
      ((st.curSt.site x).kind = .terminal → ΔJ = 0 ∧ ΔL = 0) ∧
      (∀ (hx_Q0 : x ∈ T.Q_0), (st.curSt.site x).kind ≠ .terminal → ((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
        let upd := auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)
        let dZ : Torus3D H.L → ℂ := fun z => if z = x then upd.2.1 else 0
        let preNext : TileExecState P H T :=
          { st with
            stepIdx := st.stepIdx + 1
            remSlots := st.remSlots.erase x
            curSt := { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i }
            portMass := fun i => if i = x then P.q else st.portMass i
            editedSet := insert x st.editedSet
            cumDiagShift := fun i => st.cumDiagShift i + dZ i
            fullG := woodburyUpdateRes st.fullG {x} dZ
            readCoords := insert (TileCoord.slot ⟨k, hk⟩) st.readCoords }
        ΔJ = localJIncrement T st preNext {bitPortOf T x hx_Q0} ∧
        ΔL = localLIncrement T st preNext {bitPortOf T x hx_Q0}) ∧
      (∀ (hx_Q0 : x ∈ T.Q_0), (st.curSt.site x).kind = .coupled → T.allAux = false →
        ¬(T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true) →
        let f_next := omegaNextFlip T ω' x
        let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next
        let dZ : Torus3D H.L → ℂ := fun z => if z = x then upd.2.1 else 0
        let preNext : TileExecState P H T :=
          { st with
            stepIdx := st.stepIdx + 1
            remSlots := st.remSlots.erase x
            curSt := { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i }
            portMass := fun i => if i = x then P.q else st.portMass i
            sqrtA := fun i => if i = x then st.sqrtA x / (1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact) else st.sqrtA i
            savedSign := fun i => if i = x then upd.2.2.2 else st.savedSign i
            editedSet := insert x st.editedSet
            cumDiagShift := fun i => st.cumDiagShift i + dZ i
            fullG := woodburyUpdateRes st.fullG {x} dZ
            readCoords := if hx : x ∈ T.U_phys then insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) (insert (TileCoord.slot ⟨k, hk⟩) st.readCoords) else insert (TileCoord.slot ⟨k, hk⟩) st.readCoords }
        ΔJ = localJIncrement T st preNext {bitPortOf T x hx_Q0} ∧
        ΔL = localLIncrement T st preNext {bitPortOf T x hx_Q0}) ∧
      ((st.curSt.site x).kind = .coupled → T.allAux = false → T.isLate = true → 1 ≤ s → omegaNextFlip T ω' x = true →
        let elig := st.curSt.activeSet \ st.curSt.pendingSet
        let finSign := omegaFinalSign T st.savedSign ω'
        let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
        (cs.aborted = true → ΔJ = 0 ∧ ΔL = 0) ∧
        (cs.aborted = false →
          let Z := cs.queried
          let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
          let siteNew : Torus3D H.L → SiteData := fun i =>
            if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
          let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
          ∃ preNext : TileExecState P H T,
            preNext.curSt = { st.curSt with site := siteNew } ∧
            preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) ∧
            preNext.sqrtA = st.sqrtA ∧
            preNext.fullG = woodburyUpdateRes st.fullG Z dZ ∧
            (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) ∧
            ΔJ = localJIncrement T st preNext V_Z ∧
            ΔL = localLIncrement T st preNext V_Z)) := by
  constructor
  · intro hstop
    change (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recJ - _ = 0 ∧
      (stepTileExec T A_pass ω (runTilePrefix T st0 initSign A_pass k ω)).recL - _ = 0
    rw [stepTileExec_stopped_true T A_pass ω _ hstop]; simp
  · intro hnotstop idx ξ u st ω' hrem x ΔJ ΔL
    have hsp := stepOverride_props T st0 initSign A_pass k hk ω idx ξ u
    have hst_eq : runTilePrefix T st0 initSign A_pass k ω' = st := hsp.1
    have hstep_idx : st.stepIdx = k := runTilePrefix_stepIdx T st0 initSign A_pass k ω
    have hk' : st.stepIdx < T.numSlots := hstep_idx ▸ hk
    have hk_eq : (⟨st.stepIdx, hk'⟩ : Fin T.numSlots) = ⟨k, hk⟩ := Fin.ext hstep_idx
    have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
    have herase : st.remSlots.eraseIdx idx.val = st.remSlots.erase x := list_eraseIdx_eq_erase_of_nodup st.remSlots hnd idx.val hrem
    have hx_rem : x ∈ st.remSlots := List.getElem_mem hrem
    have hx_tile : x ∈ T.Q_tile := (runTilePrefix_slot_and_guard_invariants T st0 initSign A_pass k ω).1 x hx_rem
    have hx_Q0 : x ∈ T.Q_0 := T.htest_sub_Q0 (T.hslots_sub_test hx_tile)
    have hstep_rec : ΔJ = (stepTileExec T A_pass ω' st).recJ - st.recJ ∧
        ΔL = (stepTileExec T A_pass ω' st).recL - st.recL := by
      dsimp only [ΔJ, ΔL]; change (stepTileExec T A_pass ω' (runTilePrefix T st0 initSign A_pass k ω')).recJ - _ = _ ∧
        (stepTileExec T A_pass ω' (runTilePrefix T st0 initSign A_pass k ω')).recL - _ = _
      rw [hst_eq]; exact ⟨rfl, rfl⟩
    have hleh_val : (omegaLehmer T ω' ⟨st.stepIdx, hk'⟩).val = idx.val := by
      have h1 : (omegaLehmer T ω' ⟨st.stepIdx, hk'⟩).val = (omegaLehmer T ω' ⟨k, hk⟩).val := by rw [hk_eq]
      rw [h1, hsp.2.1]
    have haux_b : omegaAuxBit T ω' ⟨st.stepIdx, hk'⟩ = ξ := by rw [hk_eq, hsp.2.2]
    have hrem' : (omegaLehmer T ω' ⟨st.stepIdx, hk'⟩).val < st.remSlots.length := by rw [hleh_val]; exact hrem
    have hx' : st.remSlots[(omegaLehmer T ω' ⟨st.stepIdx, hk'⟩).val]'hrem' = x := by simp only [x, hleh_val]
    have hrem_erase : st.remSlots.eraseIdx (omegaLehmer T ω' ⟨st.stepIdx, hk'⟩).val = st.remSlots.erase x := by
      rw [hleh_val, herase]
    refine ⟨⟨hx_rem, hx_tile, hx_Q0⟩, ?_, ?_, ?_, ?_⟩
    · intro ht; rw [hstep_rec.1, hstep_rec.2]; unfold stepTileExec; dsimp only
      rw [dite_eq_left hk', ite_eq_right (by rw [hnotstop]; decide), dite_eq_left hrem', hx', ite_eq_left ht]; simp
    · intro hx0 hnt haux; rw [hstep_rec.1, hstep_rec.2]; unfold stepTileExec; dsimp only
      rw [dite_eq_left hk', ite_eq_right (by rw [hnotstop]; decide), dite_eq_left hrem', hx', ite_eq_right hnt, ite_eq_left haux,
        hrem_erase, haux_b, hk_eq, bitPort_filter_eq_singleton T x hx0]
      simp [advanceTileRecords]
    · intro hx0 hc ha hnrev; rw [hstep_rec.1, hstep_rec.2]; unfold stepTileExec; dsimp only
      have hnt : (st.curSt.site x).kind ≠ .terminal := by rw [hc]; decide
      have hna : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) := by simp [hc, ha]
      rw [dite_eq_left hk', ite_eq_right (by rw [hnotstop]; decide), dite_eq_left hrem', hx', ite_eq_right hnt, ite_eq_right hna,
        ite_eq_right hnrev, hrem_erase, hk_eq, bitPort_filter_eq_singleton T x hx0]
      simp [advanceTileRecords]
    · intro hc ha hlat hs1 hf
      have hnt : (st.curSt.site x).kind ≠ .terminal := by rw [hc]; decide
      have hna : ¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) := by simp [hc, ha]
      have hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true := ⟨hlat, hs1, hf⟩
      constructor
      · intro hab; rw [hstep_rec.1, hstep_rec.2]; unfold stepTileExec; dsimp only
        rw [dite_eq_left hk', ite_eq_right (by rw [hnotstop]; decide), dite_eq_left hrem', hx', ite_eq_right hnt, ite_eq_right hna,
          ite_eq_left hrev, ite_eq_left hab]; simp
      · intro hab
        set elig := st.curSt.activeSet \ st.curSt.pendingSet
        set finSign := omegaFinalSign T st.savedSign ω'
        set cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
        set Z := cs.queried
        set dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
        set siteNew : Torus3D H.L → SiteData := fun i =>
          if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
        set read1 := insert (TileCoord.slot ⟨k, hk⟩) st.readCoords
        set read2 := if hx : x ∈ T.U_phys then insert (TileCoord.phys ⟨x, hx⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) read1 else read1
        set physReads : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) :=
          Finset.univ.filter fun c => (match c with | .slot _ => false | .phys z _ => decide (z.1 ∈ cs.queried)) = true
        set preN : TileExecState P H T :=
          { st with
            stepIdx := st.stepIdx + 1, remSlots := st.remSlots.erase x
            curSt := { st.curSt with site := siteNew }
            portMass := fun i => if i ∈ Z then 0 else st.portMass i
            editedSet := st.editedSet ∪ Z
            cumDiagShift := fun i => st.cumDiagShift i + dZ i
            fullG := woodburyUpdateRes st.fullG Z dZ
            marksSet := st.marksSet ∪ cs.marked
            spatialAlarm := checkSpatialAlarm T (st.marksSet ∪ cs.marked)
            readCoords := read2 ∪ physReads }
        refine ⟨preN, rfl, rfl, rfl, rfl, fun i hix => List.mem_erase_of_ne hix, ?_, ?_⟩
        · rw [hstep_rec.1]; unfold stepTileExec; dsimp only
          rw [dite_eq_left hk', ite_eq_right (by rw [hnotstop]; decide), dite_eq_left hrem', hx', ite_eq_right hnt, ite_eq_right hna,
            ite_eq_left hrev, ite_eq_right (by rw [hab]; decide), hrem_erase, hk_eq]
          simp only [advanceTileRecords, add_sub_cancel_left]; rfl
        · rw [hstep_rec.2]; unfold stepTileExec; dsimp only
          rw [dite_eq_left hk', ite_eq_right (by rw [hnotstop]; decide), dite_eq_left hrem', hx', ite_eq_right hnt, ite_eq_right hna,
            ite_eq_left hrev, ite_eq_right (by rw [hab]; decide), hrem_erase, hk_eq]
          simp only [advanceTileRecords, add_sub_cancel_left]; rfl

end SingleSlotExactAndMoments

/-!
================================================================================
## Section 3: Shared Channel Helpers & Local Complex-Square Channel `J` (`step_J_moments`)
================================================================================
-/

section ChannelJAndSharedHelpers

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

lemma tilePortT_eq_zero_of_mass_zero {T : TileConfig P H s l} {st : TileExecState P H T}
    {a b : PortIdx T} (h : tilePortMass2 T st a = 0 ∨ tilePortMass2 T st b = 0) :
    tilePortT T st a b = 0 := by
  unfold tilePortT TrialUpdates.portT
  rcases h with h0 | h0 <;> simp [h0, TrialUpdates.qrt]

lemma tilePortP_eq_zero_of_mass_zero {T : TileConfig P H s l} {st : TileExecState P H T}
    {a : PortIdx T} (h : tilePortMass2 T st a = 0) : tilePortP T st a = 0 := by
  unfold tilePortP TrialUpdates.portP; simp [h]

lemma finCondExp_norm_le_of_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (Δ : TileOmega P H T → E) {B : ℝ} (hB : 0 ≤ B) (hpt : ∀ ω, ‖Δ ω‖ ≤ B) (ω : TileOmega P H T) :
    ‖finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω‖ ≤ B := by
  unfold finCondExp; dsimp only; split_ifs with hZ
  · rw [norm_zero]; exact hB
  · set S := Finset.univ.filter (fun ω' => prefixTranscript T st0 initSign A_pass k ω' = prefixTranscript T st0 initSign A_pass k ω)
    set Z := (tileP T).eventProb S
    have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ => (tileP T).prob_nonneg _
    have hZ_pos : 0 < Z := lt_of_le_of_ne hZ_nn (Ne.symm hZ)
    change ‖Z⁻¹ • ∑ ω' ∈ S, (tileP T).prob ω' • Δ ω'‖ ≤ B
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hZ_pos.le)]
    calc Z⁻¹ * ‖∑ ω' ∈ S, (tileP T).prob ω' • Δ ω'‖
        ≤ Z⁻¹ * ∑ ω' ∈ S, (tileP T).prob ω' * B := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ω' _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((tileP T).prob_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hpt ω') ((tileP T).prob_nonneg _))) (inv_nonneg.mpr hZ_pos.le)
      _ = Z⁻¹ * (Z * B) := by rw [← Finset.sum_mul]; rfl
      _ = B := by field_simp [hZ_pos.ne']

lemma centered_jump_le_of_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (Δ : TileOmega P H T → E) {B : ℝ} (hB : 0 ≤ B) (hpt : ∀ ω, ‖Δ ω‖ ≤ B / 2) (ω : TileOmega P H T) :
    ‖Δ ω - finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω‖ ≤ B := by
  have h1 := hpt ω; have h2 := finCondExp_norm_le_of_pt T st0 initSign A_pass k Δ (by linarith) hpt ω
  linarith [norm_sub_le (Δ ω) (finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ ω)]

lemma opNormLe_restrict_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (M : Matrix ι ι ℂ) {C : ℝ} (hM : Traces.OpNormLe M C) :
    Traces.OpNormLe (Matrix.of fun i j => if i ∈ S ∧ j ∈ S then M i j else 0) C := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0
  have hD : Traces.OpNormLe D 1 := Traces.opNormLe_diagonal _ zero_le_one fun i => by by_cases hi : i ∈ S <;> simp [hi]
  have heq : D * M * D = Matrix.of fun i j => if i ∈ S ∧ j ∈ S then M i j else 0 := by
    ext i j; simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  rw [← heq]; simpa only [one_mul, mul_one] using Traces.opNormLe_mul (Traces.opNormLe_mul hD hM) hD

lemma opNormLe_rank1 {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Traces.OpNormLe (Matrix.of fun i j => u i * v j) (Traces.vecNorm u * Traces.vecNorm v) := by
  rw [Traces.opNormLe_iff_sq _ (mul_nonneg (Traces.vecNorm_nonneg _) (Traces.vecNorm_nonneg _))]
  intro x; rw [mul_pow, Traces.vecNorm_sq, Traces.vecNorm_sq]
  have hdot : ‖∑ j : ι, v j * x j‖ ^ 2 ≤ Traces.vecNormSq v * Traces.vecNormSq x := by
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun j => v j * x j) 2
    have hl : ∑ j : ι, ‖v j * x j‖ = ∑ j : ι, ‖v j‖ * ‖x j‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
    rw [hl] at htri
    exact htri.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖x j‖))
  have hrow : ∀ i : ι, ‖((Matrix.of fun a b => u a * v b) *ᵥ x) i‖ ^ 2 = ‖u i‖ ^ 2 * ‖∑ j : ι, v j * x j‖ ^ 2 := fun i => by
    have h1 : ((Matrix.of fun a b => u a * v b) *ᵥ x) i = u i * ∑ j : ι, v j * x j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    rw [h1, norm_mul, mul_pow]
  have hsum_eq : Traces.vecNormSq ((Matrix.of fun a b => u a * v b) *ᵥ x) = Traces.vecNormSq u * ‖∑ j : ι, v j * x j‖ ^ 2 := by
    unfold Traces.vecNormSq; simp_rw [hrow, ← Finset.sum_mul]
  rw [hsum_eq]; exact (mul_le_mul_of_nonneg_left hdot (Traces.vecNormSq_nonneg u)).trans_eq (by ring)

lemma vecNormSq_conjTranspose_eq_of_transpose {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hAT : Aᵀ = A) (u : Fin D → ℂ) :
    Traces.vecNormSq (Aᴴ *ᵥ u) = Traces.vecNormSq (A *ᵥ fun i => star (u i)) := by
  unfold Traces.vecNormSq; refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (Aᴴ *ᵥ u) i = star ((A *ᵥ fun j => star (u j)) i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : A j i = A i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hAT i) j
    rw [hji, mul_comm]
  rw [h1, norm_star]

lemma cInner_re_smul_sum {D : ℕ} (b : Fin D → ℂ) :
    (∀ (r : ℝ) (M : Matrix (Fin D) (Fin D) ℂ), (Traces.cInner b ((r • M) *ᵥ b)).re = r * (Traces.cInner b (M *ᵥ b)).re) ∧
    (∀ {ι : Type*} (S : Finset ι) (g : ι → Matrix (Fin D) (Fin D) ℂ),
      (Traces.cInner b ((∑ i ∈ S, g i) *ᵥ b)).re = ∑ i ∈ S, (Traces.cInner b (g i *ᵥ b)).re) := by
  refine ⟨fun r M => ?_, fun S g => ?_⟩
  · have h1 : Traces.cInner b ((r • M) *ᵥ b) = (r : ℂ) * Traces.cInner b (M *ᵥ b) := by
      rw [show r • M = (r : ℂ) • M by rfl, Matrix.smul_mulVec]
      unfold Traces.cInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [mul_left_comm]
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · have h1 : Traces.cInner b ((∑ i ∈ S, g i) *ᵥ b) = ∑ i ∈ S, Traces.cInner b (g i *ᵥ b) := by
      unfold Traces.cInner; simp only [Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [h1, Complex.re_sum]

lemma step_PSD_of_quad_sum {D : ℕ} (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (Δ : TileOmega P H T → Matrix (Fin D) (Fin D) ℂ)
    {v : ℝ} (hv : 0 ≤ v)
    (hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0)
    (hL : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false → ∀ b : Fin D → ℂ,
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
          TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) *
            Traces.vecNormSq ((Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u))ᴴ *ᵥ b) ≤
        v * Traces.vecNormSq b)
    (hR : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = false → ∀ b : Fin D → ℂ,
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
          TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) *
            Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b) ≤
        v * Traces.vecNormSq b)
    (ω : TileOmega P H T) :
    ((((v / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef ∧
    ((((v / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
      finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef := by
  have hreal_smul_H : ∀ (r : ℝ) (M : Matrix (Fin D) (Fin D) ℂ), M.IsHermitian → (r • M).IsHermitian := fun r M hM => by
    change (r • M)ᴴ = r • M; rw [show r • M = (r : ℂ) • M by rfl, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
  have hsum_H : ∀ {ι : Type} (S : Finset ι) (f : ι → Matrix (Fin D) (Fin D) ℂ),
      (∀ i ∈ S, (f i).IsHermitian) → (∑ i ∈ S, f i).IsHermitian := fun S f hf => by
    change (∑ i ∈ S, f i)ᴴ = _; rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun i hi => (hf i hi).eq
  have hquad_lin : ∀ (F : TileOmega P H T → Matrix (Fin D) (Fin D) ℂ) (ω : TileOmega P H T) (b : Fin D → ℂ),
      (Traces.cInner b ((∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
          TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) • F (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) *ᵥ b)).re =
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) →
          TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) * (Traces.cInner b (F (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b)).re := by
    intro F ω b
    obtain ⟨hsm, hsum⟩ := cInner_re_smul_sum b
    rw [hsum Finset.univ]; refine Finset.sum_congr rfl fun idx _ => ?_
    rw [hsm, hsum Finset.univ]; refine congrArg _ (Finset.sum_congr rfl fun ξ _ => ?_)
    rw [hsum Finset.univ]; exact Finset.sum_congr rfl fun u _ => hsm _ _
  have hcInner_AAh : ∀ (A : Matrix (Fin D) (Fin D) ℂ) (b : Fin D → ℂ),
      (Traces.cInner b ((A * Aᴴ) *ᵥ b)).re = Traces.vecNormSq (Aᴴ *ᵥ b) ∧
      (Traces.cInner b ((Aᴴ * A) *ᵥ b)).re = Traces.vecNormSq (A *ᵥ b) := fun A b => by
    have hadj : ∀ (X : Matrix (Fin D) (Fin D) ℂ) (x y : Fin D → ℂ), Traces.cInner x (X *ᵥ y) = Traces.cInner (Xᴴ *ᵥ x) y := fun X x y => by
      unfold Traces.cInner; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by simp [Matrix.conjTranspose_apply]; ring
    have hself : ∀ x : Fin D → ℂ, (Traces.cInner x x).re = Traces.vecNormSq x := fun x => by
      unfold Traces.cInner Traces.vecNormSq; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact ⟨by rw [← Matrix.mulVec_mulVec, hadj, hself], by rw [← Matrix.mulVec_mulVec, hadj, Matrix.conjTranspose_conjTranspose, hself]⟩
  have hAAh_H : ∀ A : Matrix (Fin D) (Fin D) ℂ, (A * Aᴴ).IsHermitian := fun A => by
    change (A * Aᴴ)ᴴ = A * Aᴴ; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hAhA_H : ∀ A : Matrix (Fin D) (Fin D) ℂ, (Aᴴ * A).IsHermitian := fun A => by
    change (Aᴴ * A)ᴴ = Aᴴ * A; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine tile_condExp_posSemidef_le_of_sum T st0 initSign A_pass k hk Δ hzero_stop (fun _ => v) (fun _ => hv) ?_ ?_ ω
  · intro ω' hns
    refine posSemidef_sub_of_quadForm_le ?_ (fun b => ?_)
    · apply hsum_H; intro _ _; apply hreal_smul_H; apply hsum_H; intro _ _; apply hsum_H; intro _ _; apply hreal_smul_H; exact hAAh_H _
    · rw [hquad_lin (fun ω1 => Δ ω1 * (Δ ω1)ᴴ) ω' b]
      have hrew : ∀ idx ξ u, (Traces.cInner b ((Δ (stepOverride T st0 initSign A_pass k hk ω' idx ξ u) *
            (Δ (stepOverride T st0 initSign A_pass k hk ω' idx ξ u))ᴴ) *ᵥ b)).re =
          Traces.vecNormSq ((Δ (stepOverride T st0 initSign A_pass k hk ω' idx ξ u))ᴴ *ᵥ b) := fun _ _ _ => (hcInner_AAh _ b).1
      simp_rw [hrew]; exact hL ω' hns b
  · intro ω' hns
    refine posSemidef_sub_of_quadForm_le ?_ (fun b => ?_)
    · apply hsum_H; intro _ _; apply hreal_smul_H; apply hsum_H; intro _ _; apply hsum_H; intro _ _; apply hreal_smul_H; exact hAhA_H _
    · rw [hquad_lin (fun ω1 => (Δ ω1)ᴴ * Δ ω1) ω' b]
      have hrew : ∀ idx ξ u, (Traces.cInner b (((Δ (stepOverride T st0 initSign A_pass k hk ω' idx ξ u))ᴴ *
            Δ (stepOverride T st0 initSign A_pass k hk ω' idx ξ u)) *ᵥ b)).re =
          Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω' idx ξ u) *ᵥ b) := fun _ _ _ => (hcInner_AAh _ b).2
      simp_rw [hrew]; exact hR ω' hns b

lemma tile_cascade_ball_hit_count {T : TileConfig P H s l} {st : TileExecState P H T}
    {k : ℕ} (hnd : st.remSlots.Nodup) (hlen : st.remSlots.length = T.numSlots - k)
    {B_cap : ℕ} (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1) (z : Torus3D H.L) :
    ((Finset.univ.filter fun idx : Fin (T.numSlots - k) =>
      ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) z ≤ (T.B_cap + 1) * T.R0).card : ℝ) ≤
      (4 * (B_cap : ℝ) + 5) ^ 3 * T.t ^ (-3 * Freedman.uPar) := by
  let f : Fin (T.numSlots - k) → Torus3D H.L := fun idx => st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
  have hf_inj : Function.Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  let S := Finset.univ.filter fun idx : Fin (T.numSlots - k) => ResetGeom.torusLinfDist H.L (f idx) z ≤ (T.B_cap + 1) * T.R0
  have hsub : S.image f ⊆ Finset.univ.filter fun y : Torus3D H.L => ResetGeom.torusLinfDist H.L z y ≤ (T.B_cap + 1) * T.R0 := by
    intro y hy; obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsym : ResetGeom.torusLinfDist H.L z (f idx) = ResetGeom.torusLinfDist H.L (f idx) z := by
      simp only [StageState.torusLinfDist_reset_eq_sweep]; exact SweepCommit.torusLinfDist_symm H.L _ _
    rw [hsym]; exact (Finset.mem_filter.mp hidx).2
  have hc_nat : S.card ≤ (2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 := by
    rw [← Finset.card_image_of_injective S hf_inj]
    exact (Finset.card_le_card hsub).trans (card_torusLinfBall_le H.L z ((T.B_cap + 1) * T.R0))
  have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos T.t_pos ht1 (by unfold Freedman.uPar; norm_num)
  have hR0 : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
    have hcl : (T.R0 : ℝ) < T.t ^ (-Freedman.uPar) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg T.t_pos.le _)
    linarith
  have hB_r : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB_le
  have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar) := by nlinarith
  have hcr : (S.card : ℝ) ≤ (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 := by exact_mod_cast hc_nat
  calc (S.card : ℝ) ≤ ((4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar)) ^ 3 := hcr.trans (pow_le_pow_left₀ (by positivity) hlin 3)
    _ = (4 * (B_cap : ℝ) + 5) ^ 3 * T.t ^ (-3 * Freedman.uPar) := by
      rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-Freedman.uPar)) 3, ← Real.rpow_mul T.t_pos.le]; congr 2; push_cast; ring

lemma tile_rem_bitPort_inj {T : TileConfig P H s l} {st : TileExecState P H T} {k : ℕ}
    (hnd : st.remSlots.Nodup) (hlen : st.remSlots.length = T.numSlots - k)
    (hQ0 : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_0) :
    Function.Injective fun idx : Fin (T.numSlots - k) => bitPortOf T (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (hQ0 idx) := by
  intro i j hij
  have hs := congrArg (portSite T) hij
  rw [portSite_bitPortOf, portSite_bitPortOf] at hs
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hs)

lemma rest_prob_E1_eq (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    {x : Torus3D H.L} (hx_rem : x ∈ (runTilePrefix T st0 initSign A_pass k ω).remSlots)
    (hx_act : x ∈ (runTilePrefix T st0 initSign A_pass k ω).curSt.activeSet) :
    ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      (if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then
        ∏ c, (tileP T).margin c.1 (u c) else 0) = Replay.flipProb P.q s := by
  have h1 := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω hnotstop idx ξ hx_rem hx_act).1
    (fun b : Bool => if b then (1 : ℝ) else 0)
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero] at h1
  simpa only [Replay.flipStepWeight, ↓reduceIte] using h1

lemma rest_prob_sum_one (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T) :
    ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      ∏ c, (tileP T).margin c.1 (u c) = 1 := by
  simpa using rest_sum_const T (stepRestCoords T st0 initSign A_pass k hk ω) (1 : ℝ)

lemma tile_isLate_t_div_lamSq {T : TileConfig P H s l} (hlate : T.isLate = true) :
    T.t ^ (2 * Freedman.aPar) ≤ H.lam ^ 2 ∧ T.t / H.lam ^ 2 ≤ T.t ^ (1 - 2 * Freedman.aPar) := by
  have hlt : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hsq : T.t ^ (2 * Freedman.aPar) ≤ H.lam ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg T.t_pos.le _) hlt.le 2
    rw [← Real.rpow_natCast (T.t ^ Freedman.aPar) 2, ← Real.rpow_mul T.t_pos.le] at h1
    push_cast at h1; rwa [mul_comm Freedman.aPar 2] at h1
  have hdiv : T.t / H.lam ^ 2 ≤ T.t ^ (1 - 2 * Freedman.aPar) := by
    calc T.t / H.lam ^ 2 ≤ T.t / T.t ^ (2 * Freedman.aPar) :=
          div_le_div_of_nonneg_left T.t_pos.le (Real.rpow_pos_of_pos T.t_pos _) hsq
      _ = T.t ^ (1 - 2 * Freedman.aPar) := by
          conv_lhs => lhs; rw [← Real.rpow_one T.t]
          rw [← Real.rpow_sub T.t_pos]
  exact ⟨hsq, hdiv⟩

/-- Shared single-slot bridge (`tile_aux_step_exact` / `tile_coupled_step_exact` → `tile_single_slot_J_L_exact`):
used by BOTH `step_J_moments` and `step_L_moments` for aux and non-reversal coupled branches. -/
lemma step_single_slot_J_L_bridge {C_pre A_pass : ℝ} {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (hnd : st.remSlots.Nodup)
    {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet) (hx_Q0 : x ∈ T.Q_0)
    (hK_ne : 1 - TrialUpdates.entryK (tilePortT T st) (bitPortOf T x hx_Q0) (bitPortOf T x hx_Q0) ≠ 0)
    (hD_ne : (∑ q ∈ Finset.univ.erase (bitPortOf T x hx_Q0),
      tilePortP T st (bitPortOf T x hx_Q0) * tilePortP T st q * TrialUpdates.entryF (tilePortT T st) (bitPortOf T x hx_Q0) q) ≠ 0)
    {c : ℂ}
    (hbranch :
      (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧
        ∃ ξ : Bool,
          let upd := auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)
          let dZ : Torus3D H.L → ℂ := fun z => if z = x then upd.2.1 else 0
          c = upd.2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ) ∧
          1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
            ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖ ∧
          preNext.remSlots = st.remSlots.erase x ∧
          preNext.curSt = { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i } ∧
          preNext.portMass = (fun i => if i = x then P.q else st.portMass i) ∧
          preNext.sqrtA = st.sqrtA ∧
          preNext.fullG = woodburyUpdateRes st.fullG {x} dZ) ∨
      ((st.curSt.site x).kind = .coupled ∧
        ∃ f_next : Bool,
          let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next
          let dZ : Torus3D H.L → ℂ := fun z => if z = x then upd.2.1 else 0
          c = ((upd.2.2.1 : ℂ) / (1 + (upd.2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ) ∧
          1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
          1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖ ∧
          preNext.remSlots = st.remSlots.erase x ∧
          preNext.curSt = { st.curSt with site := fun i => if i = x then upd.1 else st.curSt.site i } ∧
          preNext.portMass = (fun i => if i = x then P.q else st.portMass i) ∧
          preNext.sqrtA = (fun i => if i = x then st.sqrtA x / (1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact) else st.sqrtA i) ∧
          preNext.fullG = woodburyUpdateRes st.fullG {x} dZ)) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
    let D_xx : ℝ := ∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q
    let wDiff : PortIdx T → PortIdx T → ℝ := fun a b =>
      if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit then
        P0 a * P0 b * (-2 * (c * star (T0 a b) * T0 a p_bit * T0 p_bit b).re +
          (‖c‖ ^ 2 - P0 p_bit ^ 2 / D_xx) * F0 a p_bit * F0 p_bit b)
      else 0
    let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
    let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
    (∀ a b : PortIdx T, localJIncrement T st preNext {p_bit} a b =
      if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit then
        -2 * c * T0 a b * T0 a p_bit * T0 p_bit b + (c ^ 2 - (1 - K0 p_bit p_bit)⁻¹) * K0 a p_bit * K0 p_bit b
      else 0) ∧
    localLIncrement T st preNext {p_bit} =
      rieszInvSqrt M_inf hM * (Matrix.of fun a b => ((TrialUpdates.graphLaplacian wDiff a b : ℝ) : ℂ)) * rieszInvSqrt M_inf hM := by
  intro p_bit T0 K0 F0 P0 D_xx wDiff M_inf hM
  have hp_site : portSite T p_bit = x := portSite_bitPortOf T x hx_Q0
  have hp_bit : portIsBit T p_bit = true := portIsBit_bitPortOf T x hx_Q0
  have hbit_false : ∀ q : PortIdx T, q ≠ p_bit → portSite T q = x → portIsBit T q = false := fun q hq hqs => by
    cases hb : portIsBit T q
    · rfl
    · exact absurd (portIdx_eq_of_site_bit T (hqs.trans hp_site.symm) (hb.trans hp_bit.symm)) hq
  rcases hbranch with ⟨haux_or, ξ, hc, hden, hrem, hcur, hpm, hsqA, hG⟩ | ⟨hcoup, f_next, hc, h1r, h1U, hrem, hcur, hpm, hsqA, hG⟩
  · have hx_aux : (st.curSt.site x).kind = .auxiliary := haux_or.elim id (fun ha => hpre.hallAux_kind ha x hx_rem hx_act)
    have hell_pos : 0 < (st.curSt.site x).ℓ := lt_of_lt_of_le P.hcA_pos (hpre.hell_bounds x hx_act hx_aux).1
    have hden_ne : 1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x ≠ 0 :=
      norm_pos_iff.mp (by linarith)
    have hex := tile_aux_step_exact T st x hx_rem hnd hx_act hx_aux (hpre.hpm_rem x hx_rem hx_act) hell_pos hpre.hHG hpre.hGsym hpre.hsqA ξ hden_ne
    have hact_eq : preNext.curSt.activeSet = st.curSt.activeSet := by
      ext i; simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, hcur]
      by_cases hi : i = x
      · subst hi; simp [auxSlotUpdate, hx_aux]
      · simp [hi]
    have hm_surv : ∀ q : PortIdx T, q ≠ p_bit → tilePortMass2 T preNext q = tilePortMass2 T st q := fun q hq => by
      unfold tilePortMass2; rw [hact_eq, hrem, hpm]
      by_cases hqa : portSite T q ∈ st.curSt.activeSet
      · simp only [hqa, not_true_eq_false, ↓reduceIte]
        by_cases hqx : portSite T q = x
        · simp [hqx, hx_rem, hnd.not_mem_erase, hbit_false q hq hqx]
        · simp [List.mem_erase_of_ne hqx, hqx]
      · simp [hqa]
    have hP_surv : ∀ q : PortIdx T, q ≠ p_bit → tilePortP T preNext q = tilePortP T st q := fun q hq => by
      unfold tilePortP TrialUpdates.portP; rw [hm_surv q hq]; congr 1
      unfold tileSiteA; rw [hcur, hpm]
      by_cases hqx : portSite T q = x
      · simp [hqx, auxSlotUpdate, hx_aux]
      · simp [hqx]
    have hT_upd : ∀ u v : PortIdx T, u ≠ p_bit → v ≠ p_bit →
        tilePortT T preNext u v = tilePortT T st u v - c * tilePortT T st u p_bit * tilePortT T st p_bit v := fun u v hu hv => by
      have h1 := hex.2.2.2.2 p_bit hp_site hp_bit u v hu hv
      have hTeq : tilePortT T preNext u v = tilePortT T { st with
          stepIdx := st.stepIdx + 1, remSlots := st.remSlots.erase x,
          curSt := { st.curSt with site := fun i => if i = x then (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).1 else st.curSt.site i },
          portMass := fun i => if i = x then P.q else st.portMass i,
          editedSet := insert x st.editedSet,
          cumDiagShift := fun i => st.cumDiagShift i + if i = x then (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.1 else 0,
          fullG := woodburyUpdateRes st.fullG {x} (fun z => if z = x then (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.1 else 0) } u v := by
        unfold tilePortT TrialUpdates.portT tilePortMass2 tilePhysH tilePhysW; rw [hcur, hpm, hsqA, hG, hrem]
      rw [hTeq, hc]; exact h1
    exact tile_single_slot_J_L_exact st preNext p_bit c hm_surv hP_surv hT_upd hK_ne hD_ne
  · have h1r_ne : 1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 : ℂ) * (st.curSt.site x).rExact ≠ 0 :=
      norm_pos_iff.mp (by linarith)
    have h1U_ne : 1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 : ℂ) * tileDiagU T st x ≠ 0 :=
      norm_pos_iff.mp (by linarith)
    have hcons : (st.curSt.site x).a ^ 2 + T.t = Replay.lambdaSq P.σ P.q H.m := by
      simpa [hpre.hpm_rem x hx_rem hx_act] using (hpre.hcoup_cons x hx_act hcoup).1
    have hex := tile_coupled_step_exact T st x hx_rem hnd hx_act hcoup (hpre.hpm_rem x hx_rem hx_act) hcons hpre.hHG hpre.hGsym hpre.hsqA f_next h1r_ne h1U_ne
    have hact_eq : preNext.curSt.activeSet = st.curSt.activeSet := by
      ext i; simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, hcur]
      by_cases hi : i = x
      · subst hi; simp [coupledSlotUpdate, hcoup]
      · simp [hi]
    have hm_surv : ∀ q : PortIdx T, q ≠ p_bit → tilePortMass2 T preNext q = tilePortMass2 T st q := fun q hq => by
      unfold tilePortMass2; rw [hact_eq, hrem, hpm]
      by_cases hqa : portSite T q ∈ st.curSt.activeSet
      · simp only [hqa, not_true_eq_false, ↓reduceIte]
        by_cases hqx : portSite T q = x
        · simp [hqx, hx_rem, hnd.not_mem_erase, hbit_false q hq hqx]
        · simp [List.mem_erase_of_ne hqx, hqx]
      · simp [hqa]
    have hP_surv : ∀ q : PortIdx T, q ≠ p_bit → tilePortP T preNext q = tilePortP T st q := fun q hq => by
      unfold tilePortP TrialUpdates.portP; rw [hm_surv q hq]; congr 1
      by_cases hqx : portSite T q = x
      · rw [hqx]
        have ha' : ((st.curSt.site x).a + (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1) ^ 2 + P.q * T.t = Replay.lambdaSq P.σ P.q H.m := by
          have hae : (st.curSt.site x).a + (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 =
              Anderson3D.signVal (st.savedSign x ^^ f_next) * Replay.reportMag P.σ P.q H.m (s + 1) := by dsimp [coupledSlotUpdate]; ring
          rw [hae, show P.q * T.t = Replay.clockM P.σ P.q H.m (s + 1) by unfold TileConfig.t HorizonConfig.clock Replay.clockM; rw [pow_succ]; ring]
          exact Replay.reportVal_sq_add_clockM P.hq0 P.hq_lt1 H.hm_pos (s + 1) (by cases (st.savedSign x ^^ f_next) <;> simp [Anderson3D.signVal])
        have hsc := TrialUpdates.coupled_slot_scalar_identities (st.curSt.site x).a T.t P.w P.q H.lam
          (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 (st.curSt.site x).rExact (st.fullG x x)
          (by unfold ScaleParams.w; ring) (by rwa [H.lam_sq]) (by rwa [H.lam_sq]) h1r_ne
        have hpm1 : st.portMass x = 1 := hpre.hpm_rem x hx_rem hx_act
        simpa only [tileSiteA, hcur, hpm, hcoup, hpm1, one_mul, ↓reduceIte, coupledSlotUpdate, add_sub_cancel] using hsc.2.1
      · unfold tileSiteA; rw [hcur, hpm]; simp [hqx]
    have hT_upd : ∀ u v : PortIdx T, u ≠ p_bit → v ≠ p_bit →
        tilePortT T preNext u v = tilePortT T st u v - c * tilePortT T st u p_bit * tilePortT T st p_bit v := fun u v hu hv => by
      have h1 := hex.2.2.2.2 p_bit hp_site hp_bit u v hu hv
      have hTeq : tilePortT T preNext u v = tilePortT T { st with
          stepIdx := st.stepIdx + 1, remSlots := st.remSlots.erase x,
          curSt := { st.curSt with site := fun i => if i = x then (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).1 else st.curSt.site i },
          portMass := fun i => if i = x then P.q else st.portMass i,
          sqrtA := fun i => if i = x then st.sqrtA x / (1 - ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 : ℂ) * (st.curSt.site x).rExact) else st.sqrtA i,
          savedSign := fun i => if i = x then (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.2 else st.savedSign i,
          editedSet := insert x st.editedSet,
          cumDiagShift := fun i => st.cumDiagShift i + if i = x then (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.1 else 0,
          fullG := woodburyUpdateRes st.fullG {x} (fun z => if z = x then (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.1 else 0) } u v := by
        unfold tilePortT TrialUpdates.portT tilePortMass2 tilePhysH tilePhysW; rw [hcur, hpm, hsqA, hG, hrem]
      rw [hTeq, hc]; exact h1
    exact tile_single_slot_J_L_exact st preNext p_bit c hm_surv hP_surv hT_upd hK_ne hD_ne

/-- Exact entrywise algebraic decomposition of `localJIncrement` on a non-aborted cascade. -/
private lemma localJIncrement_cascade_entry_eq {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    {Z : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (a b : PortIdx T) :
    let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0
    let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v => K0 u.1 v.1
    localJIncrement T st preNext V_Z a b =
      if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z then
        (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a b * T0 a (rep z.1) * T0 (rep z'.1) b) +
        (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
          C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)) -
        (∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, K0 a u.1 * MK⁻¹ u v * K0 v.1 b)
      else 0 := by
  intro T0 K0 MK; unfold localJIncrement
  by_cases hc : 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z
  · rw [ite_eq_left hc, ite_eq_left hc]
    set S : ℂ := ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b
    have hT1 : tilePortT T preNext a b = T0 a b - S := by
      have := hT_eq a b hc.1 hc.2.1 hc.2.2.1 hc.2.2.2; linear_combination this
    have hK_diff : TrialUpdates.entryK (tilePortT T preNext) a b - K0 a b = -2 * (T0 a b * S) + S * S := by
      dsimp only [K0]; unfold TrialUpdates.entryK; rw [hT1]; ring
    have hlin : T0 a b * S = ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a b * T0 a (rep z.1) * T0 (rep z'.1) b := by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z' _ => by ring
    have hquad : S * S = ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
        C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b) := by
      dsimp only [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v' _ => by ring
    dsimp only [T0, K0, MK] at hK_diff hlin hquad ⊢
    rw [hK_diff, hlin, hquad]; rfl
  · rw [ite_eq_right hc, ite_eq_right hc]

private lemma step_J_single_pt_symm {C_pre A_pass C_8 M_c : ℝ} (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hMc : 1 ≤ M_c)
    {T : TileConfig P H s l} {st : TileExecState P H T} (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (hgram : ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st)
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    {p : PortIdx T} {c invK : ℂ} (hc : ‖c‖ ≤ M_c * T.t ^ (Freedman.aPar - 1 / 2)) (hinvK : ‖invK‖ ≤ 2) :
    let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0
    let M : Matrix (PortIdx T) (PortIdx T) ℂ := fun a b =>
      if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
        -2 * c * T0 a b * T0 a p * T0 p b + (c ^ 2 - invK) * K0 a p * K0 p b else 0
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    Mᵀ = M ∧ Traces.OpNormLe M ((2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H) * T.t ^ Freedman.sPar) := by
  intro T0 K0 M C_H
  have ht_pos := T.t_pos; have hC_pos : 0 < C_pre := by linarith
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have hMT : Mᵀ = M := by
    ext a b; rw [Matrix.transpose_apply]; dsimp only [M]
    by_cases h : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p
    · rw [ite_eq_left ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩, ite_eq_left h]
      simp only [K0, TrialUpdates.entryK, hTsym a b, hTsym a p, hTsym p b]; ring
    · have h' : ¬(0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p ∧ a ≠ p) := fun x => h ⟨x.2.1, x.1, x.2.2.2, x.2.2.1⟩
      rw [ite_eq_right h', ite_eq_right h]
  refine ⟨hMT, ?_⟩
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  set S : Finset (PortIdx T) := Finset.univ.filter fun a => 0 < tilePortMass2 T st a ∧ a ≠ p
  let A1 : Matrix (PortIdx T) (PortIdx T) ℂ := (-2 * c) • (Matrix.diagonal (fun a => T0 a p) * T0 * Matrix.diagonal (fun b => T0 p b))
  let A2 : Matrix (PortIdx T) (PortIdx T) ℂ := (c ^ 2 - invK) • Matrix.of fun a b => K0 a p * K0 p b
  have hM_eq : M = Matrix.of fun a b => if a ∈ S ∧ b ∈ S then (A1 + A2) a b else 0 := by
    ext a b; dsimp only [M, S, A1, A2]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p
    · rw [ite_eq_left h, ite_eq_left ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2⟩⟩]; ring
    · have h' : ¬((0 < tilePortMass2 T st a ∧ a ≠ p) ∧ (0 < tilePortMass2 T st b ∧ b ≠ p)) :=
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => h ⟨h1, h3, h2, h4⟩
      rw [ite_eq_right h, ite_eq_right h']
  have hT_pt : ∀ b, ‖T0 p b‖ ≤ C_pre * Real.sqrt T.t := fun b => by
    have h1 := her.1 p b; rw [← Real.sqrt_sq (norm_nonneg (T0 p b))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hA1 : Traces.OpNormLe A1 (2 * M_c * C_8 * C_pre * T.t ^ Freedman.sPar) := by
    have hcore := Traces.opNormLe_mul (hgram p) (Traces.opNormLe_diagonal _ (by positivity) hT_pt)
    have hsm := Traces.opNormLe_smul (-2 * c) hcore
    refine Traces.opNormLe_mono hsm ?_
    rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hmul : T.t ^ (Freedman.aPar - 1 / 2) * (T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Real.sqrt T.t) =
        T.t ^ (Freedman.aPar + (Freedman.deltaPar / 2 + Freedman.etaPar) / 2) := by
      rw [Real.sqrt_eq_rpow, ← mul_assoc, mul_comm (T.t ^ (Freedman.aPar - 1 / 2)), mul_assoc, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
    have hexp : T.t ^ (Freedman.aPar + (Freedman.deltaPar / 2 + Freedman.etaPar) / 2) ≤ T.t ^ Freedman.sPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.deltaPar Freedman.etaPar Freedman.sPar; norm_num)
    calc 2 * ‖c‖ * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * (C_pre * Real.sqrt T.t))
        ≤ 2 * (M_c * T.t ^ (Freedman.aPar - 1 / 2)) * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * (C_pre * Real.sqrt T.t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)
      _ = 2 * M_c * C_8 * C_pre * (T.t ^ (Freedman.aPar - 1 / 2) * (T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * Real.sqrt T.t)) := by ring
      _ ≤ 2 * M_c * C_8 * C_pre * T.t ^ Freedman.sPar := by rw [hmul]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hA2 : Traces.OpNormLe A2 ((M_c ^ 2 + 2) * C_H * T.t ^ Freedman.sPar) := by
    have hK_vn : Traces.vecNorm (fun a => K0 a p) * Traces.vecNorm (fun b => K0 p b) ≤ C_H * T.t ^ (1 + Freedman.deltaPar) := by
      have hsq : ∀ (f : PortIdx T → ℂ), (∀ a, ‖f a‖ = TrialUpdates.entryF T0 p a) → Traces.vecNormSq f ≤ C_H * T.t ^ (1 + Freedman.deltaPar) := fun f hf => by
        have h1 : Traces.vecNormSq f = ∑ a, TrialUpdates.entryF T0 p a ^ 2 := Finset.sum_congr rfl fun a _ => by rw [hf a]
        rw [h1]; exact her.2.2.2 p
      have h1 := hsq (fun a => K0 a p) (fun a => by simp [K0, TrialUpdates.entryK, TrialUpdates.entryF, hTsym a p])
      have h2 := hsq (fun b => K0 p b) (fun b => by simp [K0, TrialUpdates.entryK, TrialUpdates.entryF])
      calc Traces.vecNorm (fun a => K0 a p) * Traces.vecNorm (fun b => K0 p b)
          ≤ Real.sqrt (C_H * T.t ^ (1 + Freedman.deltaPar)) * Real.sqrt (C_H * T.t ^ (1 + Freedman.deltaPar)) :=
            mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Traces.vecNorm_nonneg _) (Real.sqrt_nonneg _)
        _ = C_H * T.t ^ (1 + Freedman.deltaPar) := Real.mul_self_sqrt (by positivity)
    have hcoeff : ‖c ^ 2 - invK‖ ≤ (M_c ^ 2 + 2) * T.t ^ (2 * Freedman.aPar - 1) := by
      have hge1 : (1 : ℝ) ≤ T.t ^ (2 * Freedman.aPar - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
      have hc2 : ‖c‖ ^ 2 ≤ M_c ^ 2 * T.t ^ (2 * Freedman.aPar - 1) := by
        calc ‖c‖ ^ 2 ≤ (M_c * T.t ^ (Freedman.aPar - 1 / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
          _ = M_c ^ 2 * T.t ^ (2 * Freedman.aPar - 1) := by
            rw [mul_pow, ← Real.rpow_natCast (T.t ^ (Freedman.aPar - 1 / 2)) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
      have hc2' : ‖c ^ 2‖ ≤ M_c ^ 2 * T.t ^ (2 * Freedman.aPar - 1) := by rw [norm_pow]; exact hc2
      have := (norm_sub_le (c ^ 2) invK).trans (add_le_add hc2' hinvK)
      nlinarith
    have hsm := Traces.opNormLe_smul (c ^ 2 - invK) (Traces.opNormLe_mono (opNormLe_rank1 (fun a => K0 a p) (fun b => K0 p b)) hK_vn)
    refine Traces.opNormLe_mono hsm ?_
    have hmul : T.t ^ (2 * Freedman.aPar - 1) * T.t ^ (1 + Freedman.deltaPar) = T.t ^ (2 * Freedman.aPar + Freedman.deltaPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hexp : T.t ^ (2 * Freedman.aPar + Freedman.deltaPar) ≤ T.t ^ Freedman.sPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.deltaPar Freedman.sPar; norm_num)
    calc ‖c ^ 2 - invK‖ * (C_H * T.t ^ (1 + Freedman.deltaPar))
        ≤ ((M_c ^ 2 + 2) * T.t ^ (2 * Freedman.aPar - 1)) * (C_H * T.t ^ (1 + Freedman.deltaPar)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (M_c ^ 2 + 2) * C_H * (T.t ^ (2 * Freedman.aPar - 1) * T.t ^ (1 + Freedman.deltaPar)) := by ring
      _ ≤ (M_c ^ 2 + 2) * C_H * T.t ^ Freedman.sPar := by rw [hmul]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  rw [hM_eq]; exact opNormLe_restrict_indicator S (A1 + A2) (by simpa [add_mul] using Traces.opNormLe_add hA1 hA2)

private lemma opNormLe_finset_sum {ι : Type} {D : ℕ} (I : Finset ι)
    (f : ι → Matrix (Fin D) (Fin D) ℂ) (B : ℝ) (_hB : 0 ≤ B)
    (hf : ∀ i ∈ I, Traces.OpNormLe (f i) B) :
    Traces.OpNormLe (∑ i ∈ I, f i) ((I.card : ℝ) * B) := by
  classical induction I using Finset.induction_on with
  | empty => exact ⟨by simp, fun u => by simp [Traces.vecNorm, Traces.vecNormSq]⟩
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    simpa [add_comm] using Traces.opNormLe_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma step_J_cascade_pt_symm {C_pre A_pass C_8 C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCB : 0 < C_B) (hCc : 0 < C_casc)
    {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (hgram : ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st)
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    {Z : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hG'_sym : preNext.fullGᵀ = preNext.fullG)
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hK_inv : let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v => TrialUpdates.entryK (tilePortT T st) u.1 v.1
      MK * MK⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, ‖MK⁻¹ a b‖ ≤ 2) :
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    (localJIncrement T st preNext V_Z)ᵀ = localJIncrement T st preNext V_Z ∧
    Traces.OpNormLe (localJIncrement T st preNext V_Z)
      ((2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H) * T.t ^ Freedman.sPar) := by
  intro C_H
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hsqt := Real.sqrt_pos.mpr ht_pos
  have hsym := localJIncrement_transpose hpre.hGsym hG'_sym V_Z hK_inv.1
  refine ⟨hsym, ?_⟩
  set T0 := tilePortT T st; set K0 := TrialUpdates.entryK T0
  set MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v => K0 u.1 v.1
  set S : Finset (PortIdx T) := Finset.univ.filter fun a => 0 < tilePortMass2 T preNext a ∧ a ∉ V_Z
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have hC_inv : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc / Real.sqrt T.t := fun z z' =>
    (hC_any z z').trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlam1 hsqt.le) hCc.le |>.trans_eq (by ring))
  have hT_pt : ∀ p b, ‖T0 p b‖ ≤ C_pre * Real.sqrt T.t := fun p b => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 p b))]
    exact (Real.sqrt_le_sqrt (her.1 p b)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  let M_lin : Matrix (PortIdx T) (PortIdx T) ℂ :=
    ∑ p : {z // z ∈ Z} × {z // z ∈ Z}, (-2 * C_port p.1 p.2) •
      (Matrix.diagonal (fun a => T0 a (rep p.1.1)) * T0 * Matrix.diagonal (fun b => T0 (rep p.2.1) b))
  let M_quad : Matrix (PortIdx T) (PortIdx T) ℂ :=
    ∑ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}),
      (C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2) •
        Matrix.of fun a b => (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) * (T0 (rep p.1.2.1) b * T0 (rep p.2.2.1) b)
  let M_sch : Matrix (PortIdx T) (PortIdx T) ℂ :=
    ∑ p : {v // v ∈ V_Z} × {v // v ∈ V_Z}, (-(MK⁻¹ p.1 p.2)) • Matrix.of fun a b => K0 a p.1.1 * K0 p.2.1 b
  have hM_eq : localJIncrement T st preNext V_Z = Matrix.of fun a b => if a ∈ S ∧ b ∈ S then (M_lin + M_quad + M_sch) a b else 0 := by
    ext a b; rw [localJIncrement_cascade_entry_eq hT_eq a b]
    dsimp only [S, M_lin, M_quad, M_sch]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, Fintype.sum_prod_type]
    by_cases h : 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z
    · rw [ite_eq_left h, ite_eq_left ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2⟩⟩]
      rw [sub_eq_add_neg, Finset.mul_sum]; congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z' _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
    · have h' : ¬((0 < tilePortMass2 T preNext a ∧ a ∉ V_Z) ∧ (0 < tilePortMass2 T preNext b ∧ b ∉ V_Z)) :=
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => h ⟨h1, h3, h2, h4⟩
      rw [ite_eq_right h, ite_eq_right h']
  have hlin_op : Traces.OpNormLe M_lin (2 * C_B ^ 2 * C_casc * C_8 * C_pre * T.t ^ Freedman.sPar) := by
    have hB_nn : 0 ≤ 2 * C_casc * C_8 * C_pre * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc.le) hC8.le) hC_pos.le) (Real.rpow_nonneg ht_pos.le _)
    have hpt : ∀ p : {z // z ∈ Z} × {z // z ∈ Z}, Traces.OpNormLe
        ((-2 * C_port p.1 p.2) • (Matrix.diagonal (fun a => T0 a (rep p.1.1)) * T0 * Matrix.diagonal (fun b => T0 (rep p.2.1) b)))
        (2 * C_casc * C_8 * C_pre * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) := fun p => by
      have hcore := Traces.opNormLe_mul (hgram (rep p.1.1)) (Traces.opNormLe_diagonal _ (mul_nonneg hC_pos.le hsqt.le) (hT_pt (rep p.2.1)))
      refine Traces.opNormLe_mono (Traces.opNormLe_smul _ hcore) ?_
      rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc 2 * ‖C_port p.1 p.2‖ * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * (C_pre * Real.sqrt T.t))
          ≤ 2 * (C_casc / Real.sqrt T.t) * (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) * (C_pre * Real.sqrt T.t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC_inv p.1 p.2) (by norm_num)) (by positivity)
        _ = 2 * C_casc * C_8 * C_pre * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) := by field_simp [hsqt.ne']
    have hsum1 := opNormLe_finset_sum Finset.univ (fun p : {z // z ∈ Z} × {z // z ∈ Z} =>
      (-2 * C_port p.1 p.2) • (Matrix.diagonal (fun a => T0 a (rep p.1.1)) * T0 * Matrix.diagonal (fun b => T0 (rep p.2.1) b)))
      _ hB_nn (fun p _ => hpt p)
    dsimp only [M_lin]; refine Traces.opNormLe_mono hsum1 ?_
    have hcard : ((Finset.univ : Finset ({z // z ∈ Z} × {z // z ∈ Z})).card : ℝ) ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, ← sq]
      calc (Z.card : ℝ) ^ 2 ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2
        _ = C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
            rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
    have hmul : T.t ^ (-6 * Freedman.uPar) * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2) =
        T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2 - 6 * Freedman.uPar) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hexp : T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2 - 6 * Freedman.uPar) ≤ T.t ^ Freedman.sPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.etaPar Freedman.uPar Freedman.sPar; norm_num)
    calc _ ≤ (C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * (2 * C_casc * C_8 * C_pre * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) :=
          mul_le_mul_of_nonneg_right hcard hB_nn
      _ = 2 * C_B ^ 2 * C_casc * C_8 * C_pre * (T.t ^ (-6 * Freedman.uPar) * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) := by ring
      _ ≤ 2 * C_B ^ 2 * C_casc * C_8 * C_pre * T.t ^ Freedman.sPar := by rw [hmul]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hcol4 : ∀ u : PortIdx T, ∑ a : PortIdx T, ‖T0 a u‖ ^ 4 ≤ C_H * T.t ^ (1 + Freedman.deltaPar) := fun u => by
    have h1 := her.2.2.2 u
    refine (Finset.sum_congr rfl fun a _ => ?_).trans_le h1
    unfold TrialUpdates.entryF; rw [hTsym u a]; ring
  have hquad_op : Traces.OpNormLe M_quad (C_B ^ 4 * C_casc ^ 2 * C_H * T.t ^ Freedman.sPar) := by
    have hCH_nn : 0 ≤ C_H := by positivity
    have hB_nn : 0 ≤ C_casc ^ 2 * C_H * T.t ^ Freedman.deltaPar := mul_nonneg (mul_nonneg (sq_nonneg _) hCH_nn) (Real.rpow_nonneg ht_pos.le _)
    have hvn2 : ∀ u v : PortIdx T, Traces.vecNorm (fun a => T0 a u * T0 a v) ≤ Real.sqrt (C_H * T.t ^ (1 + Freedman.deltaPar)) := fun u v => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖T0 a u‖ ^ 2) (fun a => ‖T0 a v‖ ^ 2)
      have hl : Traces.vecNormSq (fun a => T0 a u * T0 a v) = ∑ a, ‖T0 a u‖ ^ 2 * ‖T0 a v‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by rw [norm_mul, mul_pow]
      have hsq : Traces.vecNormSq (fun a => T0 a u * T0 a v) ≤ C_H * T.t ^ (1 + Freedman.deltaPar) := by
        rw [hl]; refine le_of_sq_le_sq ?_ (mul_nonneg hCH_nn (Real.rpow_nonneg ht_pos.le _))
        have h4 : ∀ w : PortIdx T, ∑ a, (‖T0 a w‖ ^ 2) ^ 2 ≤ C_H * T.t ^ (1 + Freedman.deltaPar) := fun w =>
          (Finset.sum_congr rfl fun _ _ => by ring).trans_le (hcol4 w)
        exact hcs.trans (by rw [sq]; exact mul_le_mul (h4 u) (h4 v) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hCH_nn (Real.rpow_nonneg ht_pos.le _)))
      exact Real.sqrt_le_sqrt hsq
    have hpt : ∀ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}),
        Traces.OpNormLe ((C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2) •
          Matrix.of fun a b => (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) * (T0 (rep p.1.2.1) b * T0 (rep p.2.2.1) b))
          (C_casc ^ 2 * C_H * T.t ^ Freedman.deltaPar) := fun p => by
      have hrk := Traces.opNormLe_mono (opNormLe_rank1 (fun a => T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1))
        (fun b => T0 (rep p.1.2.1) b * T0 (rep p.2.2.1) b)) (by
          have h1 := hvn2 (rep p.1.1.1) (rep p.2.1.1)
          have h2 : Traces.vecNorm (fun b => T0 (rep p.1.2.1) b * T0 (rep p.2.2.1) b) ≤ Real.sqrt (C_H * T.t ^ (1 + Freedman.deltaPar)) := by
            simpa only [hTsym _ (rep p.1.2.1), hTsym _ (rep p.2.2.1)] using hvn2 (rep p.1.2.1) (rep p.2.2.1)
          exact (mul_le_mul h1 h2 (Traces.vecNorm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (mul_nonneg hCH_nn (Real.rpow_nonneg ht_pos.le _))))
      refine Traces.opNormLe_mono (Traces.opNormLe_smul _ hrk) ?_
      rw [norm_mul]
      have hcc : ‖C_port p.1.1 p.1.2‖ * ‖C_port p.2.1 p.2.2‖ ≤ C_casc ^ 2 / T.t := by
        calc ‖C_port p.1.1 p.1.2‖ * ‖C_port p.2.1 p.2.2‖ ≤ (C_casc / Real.sqrt T.t) * (C_casc / Real.sqrt T.t) :=
              mul_le_mul (hC_inv _ _) (hC_inv _ _) (norm_nonneg _) (div_nonneg hCc.le hsqt.le)
          _ = C_casc ^ 2 / T.t := by rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt ht_pos.le]
      have ht_add : T.t ^ (1 + Freedman.deltaPar) = T.t * T.t ^ Freedman.deltaPar := by rw [Real.rpow_add ht_pos, Real.rpow_one]
      calc ‖C_port p.1.1 p.1.2‖ * ‖C_port p.2.1 p.2.2‖ * (C_H * T.t ^ (1 + Freedman.deltaPar))
          ≤ (C_casc ^ 2 / T.t) * (C_H * (T.t * T.t ^ Freedman.deltaPar)) := by
            rw [← ht_add]; exact mul_le_mul_of_nonneg_right hcc (mul_nonneg hCH_nn (Real.rpow_nonneg ht_pos.le _))
        _ = C_casc ^ 2 * C_H * T.t ^ Freedman.deltaPar := by field_simp [ht_pos.ne']
    have hsum2 := opNormLe_finset_sum Finset.univ (fun p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}) =>
      (C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2) •
        Matrix.of fun a b => (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) * (T0 (rep p.1.2.1) b * T0 (rep p.2.2.1) b))
      _ hB_nn (fun p _ => hpt p)
    dsimp only [M_quad]; refine Traces.opNormLe_mono hsum2 ?_
    have hcard : ((Finset.univ : Finset (({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}))).card : ℝ) ≤
        C_B ^ 4 * T.t ^ (-12 * Freedman.uPar) := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
      rw [show (Z.card : ℝ) * (Z.card : ℝ) * ((Z.card : ℝ) * (Z.card : ℝ)) = (Z.card : ℝ) ^ 4 by ring]
      calc (Z.card : ℝ) ^ 4 ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 4
        _ = C_B ^ 4 * T.t ^ (-12 * Freedman.uPar) := by
            rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 4, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
    have hmul : T.t ^ (-12 * Freedman.uPar) * T.t ^ Freedman.deltaPar = T.t ^ (Freedman.deltaPar - 12 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hexp : T.t ^ (Freedman.deltaPar - 12 * Freedman.uPar) ≤ T.t ^ Freedman.sPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.uPar Freedman.sPar; norm_num)
    calc _ ≤ (C_B ^ 4 * T.t ^ (-12 * Freedman.uPar)) * (C_casc ^ 2 * C_H * T.t ^ Freedman.deltaPar) :=
          mul_le_mul_of_nonneg_right hcard hB_nn
      _ = C_B ^ 4 * C_casc ^ 2 * C_H * (T.t ^ (-12 * Freedman.uPar) * T.t ^ Freedman.deltaPar) := by ring
      _ ≤ C_B ^ 4 * C_casc ^ 2 * C_H * T.t ^ Freedman.sPar := by rw [hmul]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsch_op : Traces.OpNormLe M_sch (8 * C_B ^ 2 * C_H * T.t ^ Freedman.sPar) := by
    have hCH_nn : 0 ≤ C_H := by positivity
    have hB_nn : 0 ≤ 2 * C_H * T.t ^ (1 + Freedman.deltaPar) := mul_nonneg (mul_nonneg (by norm_num) hCH_nn) (Real.rpow_nonneg ht_pos.le _)
    have hpt : ∀ p : {v // v ∈ V_Z} × {v // v ∈ V_Z},
        Traces.OpNormLe ((-(MK⁻¹ p.1 p.2)) • Matrix.of fun a b => K0 a p.1.1 * K0 p.2.1 b) (2 * C_H * T.t ^ (1 + Freedman.deltaPar)) := fun p => by
      have hvn : ∀ u : PortIdx T, Traces.vecNormSq (fun a => K0 a u) ≤ C_H * T.t ^ (1 + Freedman.deltaPar) := fun u => by
        unfold Traces.vecNormSq
        exact (Finset.sum_congr rfl fun a _ => by simp only [K0, TrialUpdates.entryK, norm_pow]; ring).trans_le (hcol4 u)
      have hrk := Traces.opNormLe_mono (opNormLe_rank1 (fun a => K0 a p.1.1) (fun b => K0 p.2.1 b)) (by
        have h1 := Real.sqrt_le_sqrt (hvn p.1.1)
        have h2 : Traces.vecNorm (fun b => K0 p.2.1 b) ≤ Real.sqrt (C_H * T.t ^ (1 + Freedman.deltaPar)) := by
          unfold Traces.vecNorm; refine Real.sqrt_le_sqrt ?_
          have hEq : Traces.vecNormSq (fun b => K0 p.2.1 b) = Traces.vecNormSq (fun b => K0 b p.2.1) :=
            Finset.sum_congr rfl fun b _ => by simp only [K0, TrialUpdates.entryK, hTsym b p.2.1]
          rw [hEq]; exact hvn p.2.1
        exact (mul_le_mul h1 h2 (Traces.vecNorm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (mul_nonneg hCH_nn (Real.rpow_nonneg ht_pos.le _))))
      refine Traces.opNormLe_mono (Traces.opNormLe_smul _ hrk) ?_
      rw [norm_neg]; exact (mul_le_mul_of_nonneg_right (hK_inv.2 p.1 p.2) (mul_nonneg hCH_nn (Real.rpow_nonneg ht_pos.le _))).trans_eq (by ring)
    have hsum3 := opNormLe_finset_sum Finset.univ (fun p : {v // v ∈ V_Z} × {v // v ∈ V_Z} =>
      (-(MK⁻¹ p.1 p.2)) • Matrix.of fun a b => K0 a p.1.1 * K0 p.2.1 b)
      _ hB_nn (fun p _ => hpt p)
    dsimp only [M_sch]; refine Traces.opNormLe_mono hsum3 ?_
    have hcard : ((Finset.univ : Finset ({v // v ∈ V_Z} × {v // v ∈ V_Z})).card : ℝ) ≤ 4 * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, ← sq]
      calc (V_Z.card : ℝ) ^ 2 ≤ (2 * C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVZ_card 2
        _ = 4 * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 2, ← Real.rpow_mul ht_pos.le]
            push_cast; rw [show (-3 * Freedman.uPar : ℝ) * 2 = -6 * Freedman.uPar by ring]; norm_num
    have hmul : T.t ^ (-6 * Freedman.uPar) * T.t ^ (1 + Freedman.deltaPar) = T.t ^ (1 + Freedman.deltaPar - 6 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hexp : T.t ^ (1 + Freedman.deltaPar - 6 * Freedman.uPar) ≤ T.t ^ Freedman.sPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.uPar Freedman.sPar; norm_num)
    calc _ ≤ (4 * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * (2 * C_H * T.t ^ (1 + Freedman.deltaPar)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 * C_B ^ 2 * C_H * (T.t ^ (-6 * Freedman.uPar) * T.t ^ (1 + Freedman.deltaPar)) := by ring
      _ ≤ 8 * C_B ^ 2 * C_H * T.t ^ Freedman.sPar := by rw [hmul]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  rw [hM_eq]; exact opNormLe_restrict_indicator S _ (by simpa [add_mul] using Traces.opNormLe_add (Traces.opNormLe_add hlin_op hquad_op) hsch_op)

/-- Idealized single-slot `J` mean operator norm bound (linear + missing-diagonal + quadratic). -/
private lemma step_J_drift_ideal_le {C_pre A_pass M1 M2 : ℝ} (hC_pre : 1 ≤ C_pre) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    {T : TileConfig P H s l} {st : TileExecState P H T} (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (m1 m2 : PortIdx T → ℂ)
    (hm1 : ∀ p, ‖m1 p‖ ≤ M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar)
    (hm2 : ∀ p, ‖m2 p‖ ≤ M2 * T.t ^ Freedman.aStarPar) :
    let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    Traces.OpNormLe (Matrix.of fun a b : PortIdx T =>
      ∑ p : PortIdx T, if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
        m1 p * T0 a b * T0 a p * T0 p b + m2 p * K0 a p * K0 p b else 0)
      ((C_row * C_T * M1 + 3 * C_row * C_pre * M1 + C_row ^ 2 * M2) * T.t ^ Freedman.aStarPar) := by
  intro T0 K0 C_row C_T
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hsqt := Real.sqrt_pos.mpr ht_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_nn : 0 ≤ C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTop := (tilePrestate_portT_opNormLe hpre ht1).2
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have hT_pt : ∀ a b, ‖T0 a b‖ ≤ C_pre * Real.sqrt T.t := fun a b => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 a b))]
    exact (Real.sqrt_le_sqrt (her.1 a b)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hdrop : ∀ a b p : PortIdx T,
      (if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
        m1 p * T0 a b * T0 a p * T0 p b + m2 p * K0 a p * K0 p b else 0) =
      (if a ≠ p ∧ b ≠ p then m1 p * T0 a b * T0 a p * T0 p b + m2 p * K0 a p * K0 p b else 0) := fun a b p => by
    by_cases ha : 0 < tilePortMass2 T st a
    · by_cases hb : 0 < tilePortMass2 T st b
      · simp [ha, hb]
      · have h0 : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb) (tilePrestate_portP_bounds hpre b).1
        have hT0 : ∀ u, T0 u b = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inr h0)
        simp [hb, hT0, K0, TrialUpdates.entryK]
    · have h0 : tilePortMass2 T st a = 0 := le_antisymm (not_lt.mp ha) (tilePrestate_portP_bounds hpre a).1
      have hT0 : ∀ u, T0 a u = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inl h0)
      simp [ha, hT0, K0, TrialUpdates.entryK]
  let A_full : Matrix (PortIdx T) (PortIdx T) ℂ := TrialUpdates.hadamard T0 (T0 * Matrix.diagonal m1 * T0)
  let A_row : Matrix (PortIdx T) (PortIdx T) ℂ := Matrix.of fun a b => -(m1 a * T0 a b * T0 a a * T0 a b)
  let A_col : Matrix (PortIdx T) (PortIdx T) ℂ := Matrix.of fun a b => -(m1 b * T0 a b * T0 a b * T0 b b)
  let A_diag : Matrix (PortIdx T) (PortIdx T) ℂ := Matrix.of fun a b => if a = b then m1 a * T0 a a * T0 a a * T0 a a else 0
  let A_quad : Matrix (PortIdx T) (PortIdx T) ℂ := Matrix.of fun a b => ∑ p : PortIdx T, if a ≠ p ∧ b ≠ p then m2 p * K0 a p * K0 p b else 0
  have hdecomp : (Matrix.of fun a b : PortIdx T => ∑ p : PortIdx T, if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
        m1 p * T0 a b * T0 a p * T0 p b + m2 p * K0 a p * K0 p b else 0) = A_full + A_row + A_col + A_diag + A_quad := by
    ext a b; simp only [Matrix.of_apply, Matrix.add_apply, hdrop, A_full, A_row, A_col, A_diag, A_quad, TrialUpdates.hadamard]
    have hTMT : (T0 * Matrix.diagonal m1 * T0) a b = ∑ p : PortIdx T, m1 p * T0 a p * T0 p b := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hTMT, Finset.mul_sum]
    have h1 : ∀ p : PortIdx T, (if a ≠ p ∧ b ≠ p then m1 p * T0 a b * T0 a p * T0 p b + m2 p * K0 a p * K0 p b else 0) =
        (if a ≠ p ∧ b ≠ p then m1 p * T0 a b * T0 a p * T0 p b else 0) + (if a ≠ p ∧ b ≠ p then m2 p * K0 a p * K0 p b else 0) :=
      fun p => by split_ifs <;> simp
    simp_rw [h1, Finset.sum_add_distrib]; congr 1
    have hind : ∀ p : PortIdx T, (if a ≠ p ∧ b ≠ p then m1 p * T0 a b * T0 a p * T0 p b else 0) =
        T0 a b * (m1 p * T0 a p * T0 p b) - (if p = a then m1 a * T0 a b * T0 a a * T0 a b else 0) -
        (if p = b then m1 b * T0 a b * T0 a b * T0 b b else 0) + (if p = a ∧ p = b then m1 a * T0 a a * T0 a a * T0 a a else 0) := by
      intro p; by_cases ha : a = p <;> by_cases hb : b = p
      · subst ha; subst hb; simp; ring
      · subst ha; simp [hb, Ne.symm hb]; ring
      · subst hb; simp [ha, Ne.symm ha]; ring
      · simp [ha, hb, Ne.symm ha, Ne.symm hb]; ring
    simp only [hind, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdiag_sum : ∑ p : PortIdx T, (if p = a ∧ p = b then m1 a * T0 a a * T0 a a * T0 a a else 0) =
        if a = b then m1 a * T0 a a * T0 a a * T0 a a else 0 := by
      by_cases hab : a = b
      · subst hab; simp [Finset.sum_ite_eq']
      · rw [ite_eq_right hab]; exact Finset.sum_eq_zero fun p _ => by simp [show ¬(p = a ∧ p = b) from fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)]
    rw [hdiag_sum]; ring
  have hfull : Traces.OpNormLe A_full (C_row * C_T * M1 * T.t ^ Freedman.aStarPar) := by
    have hM1_op : Traces.OpNormLe (Matrix.diagonal m1) (M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar) :=
      Traces.opNormLe_diagonal m1 (by positivity) hm1
    have h1 := TrialUpdates.idealized_J_linear_mean_opNormLe T0 (Matrix.diagonal m1) hCrow_nn (by positivity) (by positivity)
      hTop hM1_op (fun i => her.2.2.1 i) (fun j => (Finset.sum_congr rfl fun i _ => by unfold TrialUpdates.entryF; rw [hTsym j i]).trans_le (her.2.2.1 j))
    refine Traces.opNormLe_mono h1 ?_
    calc C_row * (C_T / Real.sqrt T.t) * (M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar)
        = C_row * C_T * M1 * T.t ^ Freedman.aStarPar := by field_simp [hsqt.ne']
      _ ≤ _ := le_rfl
  have hmiss_bd : ∀ (M : Matrix (PortIdx T) (PortIdx T) ℂ),
      (∀ a b, ‖M a b‖ ≤ (C_pre * M1 * T.t ^ Freedman.aStarPar) * TrialUpdates.entryF T0 a b) →
      Traces.OpNormLe M (C_row * C_pre * M1 * T.t ^ Freedman.aStarPar) := fun M hM => by
    have hR : TrialUpdates.RowSumLe M (C_row * C_pre * M1 * T.t ^ Freedman.aStarPar) := fun a => by
      calc ∑ b, ‖M a b‖ ≤ ∑ b, (C_pre * M1 * T.t ^ Freedman.aStarPar) * TrialUpdates.entryF T0 a b := Finset.sum_le_sum fun b _ => hM a b
        _ = (C_pre * M1 * T.t ^ Freedman.aStarPar) * ∑ b, TrialUpdates.entryF T0 a b := (Finset.mul_sum _ _ _).symm
        _ ≤ (C_pre * M1 * T.t ^ Freedman.aStarPar) * C_row := mul_le_mul_of_nonneg_left (her.2.2.1 a) (by positivity)
        _ = C_row * C_pre * M1 * T.t ^ Freedman.aStarPar := by ring
    have hC : TrialUpdates.ColSumLe M (C_row * C_pre * M1 * T.t ^ Freedman.aStarPar) := fun b => by
      calc ∑ a, ‖M a b‖ ≤ ∑ a, (C_pre * M1 * T.t ^ Freedman.aStarPar) * TrialUpdates.entryF T0 b a :=
            Finset.sum_le_sum fun a _ => (hM a b).trans_eq (by simp [TrialUpdates.entryF, hTsym a b])
        _ = (C_pre * M1 * T.t ^ Freedman.aStarPar) * ∑ a, TrialUpdates.entryF T0 b a := (Finset.mul_sum _ _ _).symm
        _ ≤ (C_pre * M1 * T.t ^ Freedman.aStarPar) * C_row := mul_le_mul_of_nonneg_left (her.2.2.1 b) (by positivity)
        _ = C_row * C_pre * M1 * T.t ^ Freedman.aStarPar := by ring
    simpa [Real.sqrt_mul_self (by positivity : 0 ≤ C_row * C_pre * M1 * T.t ^ Freedman.aStarPar)] using
      TrialUpdates.schur_test_opNormLe M (by positivity) (by positivity) hR hC
  have hpt_rc : ∀ p a b, ‖m1 p * T0 a b * T0 p p * T0 a b‖ ≤ (C_pre * M1 * T.t ^ Freedman.aStarPar) * TrialUpdates.entryF T0 a b := fun p a b => by
    rw [norm_mul, norm_mul, norm_mul]
    have h1 := mul_le_mul (hm1 p) (hT_pt p p) (norm_nonneg _) (by positivity)
    have h2 : M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar * (C_pre * Real.sqrt T.t) ≤ C_pre * M1 * T.t ^ Freedman.aStarPar := by
      have hsq : Real.sqrt T.t * Real.sqrt T.t = T.t := Real.mul_self_sqrt ht_pos.le
      have heq : M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar * (C_pre * Real.sqrt T.t) = C_pre * M1 * T.t ^ Freedman.aStarPar * T.t := by
        linear_combination C_pre * M1 * T.t ^ Freedman.aStarPar * hsq
      rw [heq]; exact mul_le_of_le_one_right (by positivity) ht1
    have hF : ‖T0 a b‖ * ‖T0 a b‖ = TrialUpdates.entryF T0 a b := by unfold TrialUpdates.entryF; ring
    have := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg ‖T0 a b‖); unfold TrialUpdates.entryF; nlinarith
  have hrow_op : Traces.OpNormLe A_row (C_row * C_pre * M1 * T.t ^ Freedman.aStarPar) := hmiss_bd A_row fun a b => by
    dsimp only [A_row]; rw [Matrix.of_apply, norm_neg]; exact hpt_rc a a b
  have hcol_op : Traces.OpNormLe A_col (C_row * C_pre * M1 * T.t ^ Freedman.aStarPar) := hmiss_bd A_col fun a b => by
    dsimp only [A_col]; rw [Matrix.of_apply, norm_neg, show m1 b * T0 a b * T0 a b * T0 b b = m1 b * T0 a b * T0 b b * T0 a b by ring]
    exact hpt_rc b a b
  have hdiag_op : Traces.OpNormLe A_diag (C_row * C_pre * M1 * T.t ^ Freedman.aStarPar) := hmiss_bd A_diag fun a b => by
    dsimp only [A_diag]; rw [Matrix.of_apply]; split_ifs with hab
    · subst hab; exact hpt_rc a a a
    · rw [norm_zero]; exact mul_nonneg (by positivity) (sq_nonneg _)
  have hquad_op : Traces.OpNormLe A_quad (C_row ^ 2 * M2 * T.t ^ Freedman.aStarPar) := by
    have hent : ∀ a b, ‖A_quad a b‖ ≤ (M2 * T.t ^ Freedman.aStarPar) * ∑ p, TrialUpdates.entryF T0 a p * TrialUpdates.entryF T0 p b := fun a b => by
      dsimp only [A_quad]; rw [Matrix.of_apply, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      split_ifs
      · rw [norm_mul, norm_mul, show ‖K0 a p‖ = TrialUpdates.entryF T0 a p by simp [K0, TrialUpdates.entryK, TrialUpdates.entryF],
          show ‖K0 p b‖ = TrialUpdates.entryF T0 p b by simp [K0, TrialUpdates.entryK, TrialUpdates.entryF]]
        have hf1 : 0 ≤ TrialUpdates.entryF T0 a p := sq_nonneg _
        have hf2 : 0 ≤ TrialUpdates.entryF T0 p b := sq_nonneg _
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm2 p) hf1) hf2).trans_eq (by ring)
      · rw [norm_zero]; exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hR : TrialUpdates.RowSumLe A_quad (C_row ^ 2 * M2 * T.t ^ Freedman.aStarPar) := fun a => by
      calc ∑ b, ‖A_quad a b‖ ≤ (M2 * T.t ^ Freedman.aStarPar) * ∑ b, ∑ p, TrialUpdates.entryF T0 a p * TrialUpdates.entryF T0 p b := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => hent a b
        _ = (M2 * T.t ^ Freedman.aStarPar) * ∑ p, TrialUpdates.entryF T0 a p * ∑ b, TrialUpdates.entryF T0 p b := by
            congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (M2 * T.t ^ Freedman.aStarPar) * ∑ p, TrialUpdates.entryF T0 a p * C_row :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (her.2.2.1 p) (sq_nonneg _)) (by positivity)
        _ ≤ (M2 * T.t ^ Freedman.aStarPar) * (C_row * C_row) := by
            rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (her.2.2.1 a) hCrow_nn) (by positivity)
        _ = C_row ^ 2 * M2 * T.t ^ Freedman.aStarPar := by ring
    have hC : TrialUpdates.ColSumLe A_quad (C_row ^ 2 * M2 * T.t ^ Freedman.aStarPar) := fun b => by
      calc ∑ a, ‖A_quad a b‖ ≤ (M2 * T.t ^ Freedman.aStarPar) * ∑ a, ∑ p, TrialUpdates.entryF T0 a p * TrialUpdates.entryF T0 p b := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => hent a b
        _ = (M2 * T.t ^ Freedman.aStarPar) * ∑ p, (∑ a, TrialUpdates.entryF T0 p a) * TrialUpdates.entryF T0 b p := by
            congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by simp [TrialUpdates.entryF, hTsym a p, hTsym b p]
        _ ≤ (M2 * T.t ^ Freedman.aStarPar) * ∑ p, C_row * TrialUpdates.entryF T0 b p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (her.2.2.1 p) (sq_nonneg _)) (by positivity)
        _ ≤ (M2 * T.t ^ Freedman.aStarPar) * (C_row * C_row) := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (her.2.2.1 b) hCrow_nn) (by positivity)
        _ = C_row ^ 2 * M2 * T.t ^ Freedman.aStarPar := by ring
    simpa [Real.sqrt_mul_self (by positivity : 0 ≤ C_row ^ 2 * M2 * T.t ^ Freedman.aStarPar)] using
      TrialUpdates.schur_test_opNormLe A_quad (by positivity) (by positivity) hR hC
  rw [hdecomp]
  exact Traces.opNormLe_mono (Traces.opNormLe_add (Traces.opNormLe_add (Traces.opNormLe_add (Traces.opNormLe_add hfull hrow_op) hcol_op) hdiag_op) hquad_op)
    (by linarith)

private def singleSlotJMat (T : TileConfig P H s l) (st : TileExecState P H T) (p : PortIdx T) (c invK : ℂ) :
    Matrix (PortIdx T) (PortIdx T) ℂ :=
  let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0
  fun a b =>
    if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
      -2 * c * T0 a b * T0 a p * T0 p b + (c ^ 2 - invK) * K0 a p * K0 p b else 0

/-- Late-cascade linear error matrix `M_casc` operator norm bound via `idealized_J_linear_mean_opNormLe`. -/
private lemma step_J_drift_casc_lin_le {B_cap : ℕ} {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 0 < C_casc) (hCm : 0 < C_cmax)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hB_le : T.B_cap ≤ B_cap) (hCB_ge : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (ht1 : T.t ≤ 1) (hlate : T.isLate = true) (hs1 : 1 ≤ s) (_hallAux : T.allAux = false) (ξ : Bool)
    (M_slot : Fin (T.numSlots - k) →
      ((c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) →
      Matrix (PortIdx T) (PortIdx T) ℂ)
    (hM_supp : ∀ (idx : Fin (T.numSlots - k)) u p q, M_slot idx u p q ≠ 0 →
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      (st.curSt.site x).kind = .coupled ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true ∧
      ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
      ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0)
    (hM_rc : ∀ (idx : Fin (T.numSlots - k)) u,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let isE2 := omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
        ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
          omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)
      (¬ isE2 → TrialUpdates.RowSumLe (M_slot idx u) (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) ∧
        TrialUpdates.ColSumLe (M_slot idx u) (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar))) ∧
      (TrialUpdates.RowSumLe (M_slot idx u) (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) ∧
        TrialUpdates.ColSumLe (M_slot idx u) (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)))) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let T0 := tilePortT T st
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    let M_casc : Matrix (PortIdx T) (PortIdx T) ℂ :=
      ∑ idx : Fin (T.numSlots - k), ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • M_slot idx u
    Traces.OpNormLe (TrialUpdates.hadamard T0 (T0 * M_casc * T0))
      (C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + C_cmax) * C_B ^ 3) * T.t ^ Freedman.aStarPar) := by
  intro st T0 Srest C_row C_T M_casc
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_nn : 0 ≤ C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have ht_lam := tile_isLate_t_div_lamSq hlate
  have hsq_lam : Real.sqrt T.t / H.lam ≤ T.t ^ ((1 / 2 : ℝ) - Freedman.aPar) := by
    rw [Real.sqrt_eq_rpow]
    calc T.t ^ (1 / 2 : ℝ) / H.lam ≤ T.t ^ (1 / 2 : ℝ) / T.t ^ Freedman.aPar :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg ht_pos.le _) (Real.rpow_pos_of_pos ht_pos _) hlt_lam.le
      _ = T.t ^ ((1 / 2 : ℝ) - Freedman.aPar) := (Real.rpow_sub ht_pos _ _).symm
  have hball_plus1 : ((((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) + 1) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar) := by
    have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hge1_3 : (1 : ℝ) ≤ T.t ^ (-3 * Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hR0 : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
      have hcl : (T.R0 : ℝ) < T.t ^ (-Freedman.uPar) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le _)
      linarith
    have hB_r : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB_le
    have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar) := by nlinarith
    have h3 : (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by
      calc (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) = (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 := by push_cast; rfl
        _ ≤ ((4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
        _ = (4 * (B_cap : ℝ) + 5) ^ 3 * T.t ^ (-3 * Freedman.uPar) := by
          rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-Freedman.uPar)) 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
        _ ≤ C_B * T.t ^ (-3 * Freedman.uPar) := mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg ht_pos.le _)
    nlinarith
  set B_rc : ℝ := (8 * C_casc * C_B ^ 2 + 16 * (C_casc + C_cmax) * C_B ^ 3) * T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar)
  have hslot_bd : ∀ (idx : Fin (T.numSlots - k)) (f : ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → ℝ),
      let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      (∀ u, 0 ≤ f u) →
      (∀ u, f u ≠ 0 → (st.curSt.site x).kind = .coupled ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true) →
      (∀ u, ¬ (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true ∧
        (omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = st.savedSign x ∨
          ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
            omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) z ≠ st.savedSign z)) →
        f u ≤ 4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) →
      (∀ u, f u ≤ 2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) →
      ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) * f u ≤
        (8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
    intro idx f x hf_nn hf_supp hf_e1 hf_e2
    by_cases hkc : (st.curSt.site x).kind = .coupled
    · have hx_rem : x ∈ st.remSlots := List.getElem_mem (by rw [hlen]; exact idx.isLt)
      have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkc]; decide⟩
      have hpr := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω hnotstop idx ξ hx_rem hx_act).2 hlate hs1
      have hE1 := rest_prob_E1_eq T st0 initSign A_pass k hk ω hnotstop idx ξ hx_rem hx_act
      let isE2 := fun u => omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true ∧
        (omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = st.savedSign x ∨
          ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
            omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) z ≠ st.savedSign z)
      have hpt : ∀ u, (∏ c, (tileP T).margin c.1 (u c)) * f u ≤
          (if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) *
            (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) +
          (if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) *
            (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) := fun u => by
        have hw_nn : 0 ≤ ∏ c, (tileP T).margin c.1 (u c) := Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _
        by_cases hnf : omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true
        · by_cases he2 : isE2 u
          · rw [ite_eq_left hnf, ite_eq_left he2]
            have := mul_le_mul_of_nonneg_left (hf_e2 u) hw_nn; have : 0 ≤ (∏ c, (tileP T).margin c.1 (u c)) * (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) := by positivity
            linarith
          · rw [ite_eq_left hnf, ite_eq_right he2, zero_mul, add_zero]; exact mul_le_mul_of_nonneg_left (hf_e1 u he2) hw_nn
        · have hf0 : f u = 0 := by by_contra hne; exact hnf (hf_supp u hne).2
          rw [hf0, mul_zero]; positivity
      have h1 : (∑ u, if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) *
          (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) ≤ 8 * C_casc * C_B * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
        rw [hE1]
        have hp1 : Replay.flipProb P.q s ≤ 2 * T.t ^ (1 - 2 * Freedman.aPar) :=
          hpr.1.trans (by have := mul_le_mul_of_nonneg_left ht_lam.2 (by norm_num : (0 : ℝ) ≤ 2); linarith [show 2 * T.t / H.lam ^ 2 = 2 * (T.t / H.lam ^ 2) by ring])
        have hmul : T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ (-3 * Freedman.uPar) = T.t ^ (1 - 2 * Freedman.aPar - 3 * Freedman.uPar) := by
          rw [← Real.rpow_add ht_pos]; congr 1; ring
        have hexp : T.t ^ (1 - 2 * Freedman.aPar - 3 * Freedman.uPar) ≤ T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) :=
          Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.uPar; linarith)
        calc Replay.flipProb P.q s * (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar))
            ≤ (2 * T.t ^ (1 - 2 * Freedman.aPar)) * (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) := mul_le_mul_of_nonneg_right hp1 (by positivity)
          _ = 8 * C_casc * C_B * (T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ (-3 * Freedman.uPar)) := by ring
          _ ≤ 8 * C_casc * C_B * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by rw [hmul]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
      have h2 : (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) *
          (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) ≤
          16 * (C_casc + C_cmax) * C_B ^ 2 * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
        have hp2 : (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) ≤
            8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2 :=
          hpr.2.1.trans (by linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hball_plus1 (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (T.t / H.lam ^ 2))])
        have htl : (T.t / H.lam ^ 2) ^ 2 * (H.lam / Real.sqrt T.t) ≤ T.t ^ (1 - 2 * Freedman.aPar) := by
          have heq : (T.t / H.lam ^ 2) ^ 2 * (H.lam / Real.sqrt T.t) = (T.t / H.lam ^ 2) * (Real.sqrt T.t / H.lam) := by
            have hsq : Real.sqrt T.t * Real.sqrt T.t = T.t := Real.mul_self_sqrt ht_pos.le
            field_simp [hlam_pos.ne', hsqt.ne']; linarith [show T.t ^ 2 = T.t * (Real.sqrt T.t * Real.sqrt T.t) by rw [hsq, sq]]
          have h12 : T.t ^ (1 - 2 * Freedman.aPar) * T.t ^ ((1 / 2 : ℝ) - Freedman.aPar) ≤ T.t ^ (1 - 2 * Freedman.aPar) :=
            mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) (Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.aPar; norm_num))
          rw [heq]; exact (mul_le_mul ht_lam.2 hsq_lam (by positivity) (Real.rpow_nonneg ht_pos.le _)).trans h12
        have hmul : T.t ^ (-3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) * T.t ^ (1 - 2 * Freedman.aPar) =
            T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
        calc _ ≤ (8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2) *
              (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) :=
              mul_le_mul_of_nonneg_right hp2 (by positivity)
          _ = 16 * (C_casc + C_cmax) * C_B ^ 2 * (T.t ^ (-3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) * ((T.t / H.lam ^ 2) ^ 2 * (H.lam / Real.sqrt T.t))) := by ring
          _ ≤ 16 * (C_casc + C_cmax) * C_B ^ 2 * (T.t ^ (-3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) * T.t ^ (1 - 2 * Freedman.aPar)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htl (by positivity)) (by positivity)
          _ = 16 * (C_casc + C_cmax) * C_B ^ 2 * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by rw [hmul]
      calc ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * f u
          ≤ (∑ u, if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) *
              (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) +
            (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) *
              (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun u _ => hpt u
        _ ≤ _ := by linarith
    · have h0 : ∀ u, f u = 0 := fun u => by by_contra hne; exact hkc (hf_supp u hne).1
      simp only [h0, mul_zero, Finset.sum_const_zero]; positivity
  have hhit_le : ∀ z : Torus3D H.L, ((Finset.univ.filter fun idx : Fin (T.numSlots - k) =>
      ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) z ≤ (T.B_cap + 1) * T.R0).card : ℝ) ≤
      C_B * T.t ^ (-3 * Freedman.uPar) := fun z =>
    (tile_cascade_ball_hit_count hnd hlen hB_le ht1 z).trans (mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg ht_pos.le _))
  have hmul_u : T.t ^ (-3 * Freedman.uPar) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) =
      T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hRow : TrialUpdates.RowSumLe M_casc B_rc := fun p => by
    let S_p := Finset.univ.filter fun idx : Fin (T.numSlots - k) =>
      ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0
    have htri : ∑ q, ‖M_casc p q‖ ≤ ∑ idx ∈ S_p, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ q, ‖M_slot idx u p q‖ := by
      calc ∑ q, ‖M_casc p q‖
          ≤ ∑ q, ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ‖M_slot idx u p q‖ := Finset.sum_le_sum fun q _ => by
            dsimp only [M_casc]; simp only [Matrix.sum_apply, Matrix.smul_apply]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _)]))
        _ = ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ q, ‖M_slot idx u p q‖ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ idx ∈ S_p, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ q, ‖M_slot idx u p q‖ := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => Finset.sum_eq_zero fun u _ => ?_
            have h0 : ∑ q, ‖M_slot idx u p q‖ = 0 := Finset.sum_eq_zero fun q _ => by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hM_supp idx u p q (norm_ne_zero_iff.mp hne)).2.2.1⟩)
            rw [h0, mul_zero]
    refine htri.trans ?_
    calc ∑ idx ∈ S_p, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ q, ‖M_slot idx u p q‖
        ≤ ∑ _idx ∈ S_p, (8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) :=
          Finset.sum_le_sum fun idx _ => hslot_bd idx (fun u => ∑ q, ‖M_slot idx u p q‖)
            (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (fun u hne => by
              obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
              have hs := hM_supp idx u p q (norm_ne_zero_iff.mp hq); exact ⟨hs.1, hs.2.1⟩)
            (fun u he2 => ((hM_rc idx u).1 he2).1 p) (fun u => (hM_rc idx u).2.1 p)
      _ = (S_p.card : ℝ) * ((8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) := by
          simp [nsmul_eq_mul]
      _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) * ((8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) :=
          mul_le_mul_of_nonneg_right (hhit_le (portSite T p)) (by positivity)
      _ = B_rc := by dsimp only [B_rc]; rw [← hmul_u]; ring
  have hCol : TrialUpdates.ColSumLe M_casc B_rc := fun q => by
    let S_q := Finset.univ.filter fun idx : Fin (T.numSlots - k) =>
      ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T q) ≤ (T.B_cap + 1) * T.R0
    have htri : ∑ p, ‖M_casc p q‖ ≤ ∑ idx ∈ S_q, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ p, ‖M_slot idx u p q‖ := by
      calc ∑ p, ‖M_casc p q‖
          ≤ ∑ p, ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ‖M_slot idx u p q‖ := Finset.sum_le_sum fun p _ => by
            dsimp only [M_casc]; simp only [Matrix.sum_apply, Matrix.smul_apply]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _)]))
        _ = ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ p, ‖M_slot idx u p q‖ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ idx ∈ S_q, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ p, ‖M_slot idx u p q‖ := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => Finset.sum_eq_zero fun u _ => ?_
            have h0 : ∑ p, ‖M_slot idx u p q‖ = 0 := Finset.sum_eq_zero fun p _ => by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hM_supp idx u p q (norm_ne_zero_iff.mp hne)).2.2.2⟩)
            rw [h0, mul_zero]
    refine htri.trans ?_
    calc ∑ idx ∈ S_q, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ p, ‖M_slot idx u p q‖
        ≤ ∑ _idx ∈ S_q, (8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) :=
          Finset.sum_le_sum fun idx _ => hslot_bd idx (fun u => ∑ p, ‖M_slot idx u p q‖)
            (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (fun u hne => by
              obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
              have hs := hM_supp idx u p q (norm_ne_zero_iff.mp hp); exact ⟨hs.1, hs.2.1⟩)
            (fun u he2 => ((hM_rc idx u).1 he2).2 q) (fun u => (hM_rc idx u).2.2 q)
      _ = (S_q.card : ℝ) * ((8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) := by
          simp [nsmul_eq_mul]
      _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) * ((8 * C_casc * C_B + 16 * (C_casc + C_cmax) * C_B ^ 2) * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) :=
          mul_le_mul_of_nonneg_right (hhit_le (portSite T q)) (by positivity)
      _ = B_rc := by dsimp only [B_rc]; rw [← hmul_u]; ring
  have hM_op : Traces.OpNormLe M_casc B_rc := by
    have hnn : 0 ≤ B_rc := by dsimp only [B_rc]; positivity
    simpa [Real.sqrt_mul_self hnn] using TrialUpdates.schur_test_opNormLe M_casc hnn hnn hRow hCol
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have hT_op := (tilePrestate_portT_opNormLe hpre ht1).2
  have hres := TrialUpdates.idealized_J_linear_mean_opNormLe T0 M_casc hCrow_nn (by positivity) (by dsimp only [B_rc]; positivity)
    hT_op hM_op (fun i => her.2.2.1 i) (fun j => (Finset.sum_congr rfl fun i _ => by change ‖T0 i j‖ ^ 2 = TrialUpdates.entryF (tilePortT T st) j i; unfold TrialUpdates.entryF; rw [hTsym j i]).trans_le (her.2.2.1 j))
  refine Traces.opNormLe_mono hres ?_
  have hdiv : T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar) / Real.sqrt T.t = T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 9 * Freedman.uPar) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ht_pos]; congr 1; ring
  have hexp : T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 9 * Freedman.uPar) ≤ T.t ^ Freedman.aStarPar :=
    Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num)
  dsimp only [B_rc]
  calc C_row * (C_T / Real.sqrt T.t) * ((8 * C_casc * C_B ^ 2 + 16 * (C_casc + C_cmax) * C_B ^ 3) * T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar))
      = C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + C_cmax) * C_B ^ 3) * (T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar) / Real.sqrt T.t) := by ring
    _ ≤ _ := by rw [hdiv]; exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Scalar weight bound 1 (`A_hit`) extracted from `step_J_drift_casc_rem_le`. -/
private lemma step_J_drift_casc_rem_w1 {C_pre C_B C_casc C_cmax C_row t lam pE1 : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax) (hCrow_nn : 0 ≤ C_row)
    (ht_pos : 0 < t) (ht1 : t ≤ 1) (hlam_pos : 0 < lam)
    (ht_lam2 : t / lam ^ 2 ≤ t ^ (1 - 2 * Freedman.aPar))
    (_hpE1_nn : 0 ≤ pE1) (hpE1 : pE1 ≤ 2 * t / lam ^ 2) :
    pE1 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) * C_row +
      (C_cmax ^ 2 + 2) * (lam ^ 2 / t) * C_pre ^ 2 * t * C_row) ≤
      12 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row * t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
  have hpE1_t : pE1 ≤ 2 * t ^ (1 - 2 * Freedman.aPar) :=
    hpE1.trans (by have := mul_le_mul_of_nonneg_left ht_lam2 (by norm_num : (0 : ℝ) ≤ 2); linarith [show 2 * t / lam ^ 2 = 2 * (t / lam ^ 2) by ring])
  rw [mul_add]
  have ht12 : t ^ (1 - 2 * Freedman.aPar) * t ^ (-6 * Freedman.uPar) = t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  have h1 : pE1 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) * C_row) ≤
      8 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row * t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
    have hcc : C_casc + C_cmax ≤ (C_casc + C_cmax) ^ 2 := by nlinarith
    have hcp : C_pre ≤ C_pre ^ 2 := by nlinarith
    calc _ ≤ (2 * t ^ (1 - 2 * Freedman.aPar)) * (4 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * t ^ (-6 * Freedman.uPar) * C_row) :=
          mul_le_mul hpE1_t (by gcongr) (by positivity) (by positivity)
      _ = _ := by rw [← ht12]; ring
  have h2 : pE1 * ((C_cmax ^ 2 + 2) * (lam ^ 2 / t) * C_pre ^ 2 * t * C_row) ≤
      4 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row * t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
    have hcm : C_cmax ^ 2 + 2 ≤ 2 * (C_casc + C_cmax) ^ 2 := by nlinarith
    have hB1 : (1 : ℝ) ≤ C_B ^ 2 := by nlinarith
    have hstep : pE1 * ((C_cmax ^ 2 + 2) * (lam ^ 2 / t) * C_pre ^ 2 * t * C_row) =
        (pE1 * lam ^ 2) * ((C_cmax ^ 2 + 2) * C_pre ^ 2 * C_row) := by field_simp [ht_pos.ne']
    have hp_lam : pE1 * lam ^ 2 ≤ 2 * t := by
      calc pE1 * lam ^ 2 ≤ (2 * t / lam ^ 2) * lam ^ 2 := mul_le_mul_of_nonneg_right hpE1 (sq_nonneg _)
        _ = 2 * t := div_mul_cancel₀ _ (sq_pos_of_pos hlam_pos).ne'
    have htt : t ≤ t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
      conv_lhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.uPar; norm_num)
    have hr1 : (C_cmax ^ 2 + 2) * C_pre ^ 2 * C_row ≤ 2 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row := by
      have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcm (sq_nonneg C_pre)) hCrow_nn
      have h2' := mul_le_mul_of_nonneg_left hB1 (by positivity : 0 ≤ 2 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_row)
      linarith
    rw [hstep]
    calc _ ≤ (2 * t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) * (2 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row) :=
          mul_le_mul (hp_lam.trans (mul_le_mul_of_nonneg_left htt (by norm_num))) hr1 (by positivity) (by positivity)
      _ = _ := by ring
  linarith

/-- Scalar weight bound 2 (`B_e1, B_e2`) extracted from `step_J_drift_casc_rem_le`. -/
private lemma step_J_drift_casc_rem_w2 {C_pre C_B C_casc C_cmax C_row t lam pE1 : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax) (hCrow_nn : 0 ≤ C_row)
    (ht_pos : 0 < t) (ht1 : t ≤ 1) (hlam_pos : 0 < lam)
    (ht_lam2 : t / lam ^ 2 ≤ t ^ (1 - 2 * Freedman.aPar))
    (hsq_lam : Real.sqrt t / lam ≤ t ^ ((1 / 2 : ℝ) - Freedman.aPar))
    (_hpE1_nn : 0 ≤ pE1) (hpE1 : pE1 ≤ 2 * t / lam ^ 2) :
    pE1 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) +
      (C_cmax ^ 2 + 2) * (lam ^ 2 / t) * (2 * C_B * C_pre ^ 2 * t ^ (1 - 3 * Freedman.uPar)) +
      4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t) * C_row +
      (8 * C_B + 2) * t ^ (-3 * Freedman.uPar) * C_row) +
    (8 * C_B * t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2) *
      (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam ^ 2 / t) * C_row) ≤
      60 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) * t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar) := by
  have hsqt := Real.sqrt_pos.mpr ht_pos
  have hpE1_t : pE1 ≤ 2 * t ^ (1 - 2 * Freedman.aPar) :=
    hpE1.trans (by have := mul_le_mul_of_nonneg_left ht_lam2 (by norm_num : (0 : ℝ) ≤ 2); linarith [show 2 * t / lam ^ 2 = 2 * (t / lam ^ 2) by ring])
  have hexp_ge : ∀ e : ℝ, (1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar ≤ e →
      t ^ e ≤ t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar) := fun e he =>
    Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 he
  have hCB_le4 : C_B ≤ C_B ^ 4 := (pow_one C_B).symm.trans_le (pow_le_pow_right₀ hCB (by norm_num : 1 ≤ 4))
  have hCB2_le4 : C_B ^ 2 ≤ C_B ^ 4 := pow_le_pow_right₀ hCB (by norm_num : 2 ≤ 4)
  have hCB3_le4 : C_B ^ 3 ≤ C_B ^ 4 := pow_le_pow_right₀ hCB (by norm_num : 3 ≤ 4)
  have hK_ge : ∀ (a1 a2 a3 a4 : ℝ), 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 →
      a1 ≤ (C_casc + C_cmax) ^ 2 → a2 ≤ C_pre ^ 2 → a3 ≤ C_B ^ 4 → a4 ≤ C_row + 1 →
      a1 * a2 * a3 * a4 ≤ (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) := by
    intro a1 a2 a3 a4 h1 h2 h3 h4 g1 g2 g3 g4; gcongr
  set K := (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1)
  set E := t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar)
  have hK_nn : 0 ≤ K := by positivity
  have hE_nn : 0 ≤ E := Real.rpow_nonneg ht_pos.le _
  have h1 : pE1 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar)) ≤ 4 * K * E := by
    have ha := hK_ge (2 * (C_casc + C_cmax)) C_pre (C_B ^ 2) 1 (by linarith) (by linarith) (by positivity) zero_le_one
      (by nlinarith) (by nlinarith) hCB2_le4 (by linarith)
    have ht_eq : t ^ (1 - 2 * Freedman.aPar) * t ^ (-6 * Freedman.uPar) = t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc _ ≤ (2 * t ^ (1 - 2 * Freedman.aPar)) * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar)) :=
          mul_le_mul_of_nonneg_right hpE1_t (by positivity)
      _ = 4 * ((2 * (C_casc + C_cmax)) * C_pre * C_B ^ 2 * 1) * t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) := by rw [← ht_eq]; ring
      _ ≤ 4 * K * E := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) (hexp_ge _ (by unfold Freedman.aPar Freedman.uPar; norm_num)) (Real.rpow_nonneg ht_pos.le _) (by positivity)
  have h2 : pE1 * ((C_cmax ^ 2 + 2) * (lam ^ 2 / t) * (2 * C_B * C_pre ^ 2 * t ^ (1 - 3 * Freedman.uPar))) ≤ 4 * K * E := by
    have hpr_c : pE1 * (lam ^ 2 / t) ≤ 2 := by
      calc pE1 * (lam ^ 2 / t) ≤ (2 * t / lam ^ 2) * (lam ^ 2 / t) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
        _ = 2 := by field_simp [ht_pos.ne', hlam_pos.ne']
    have hcm : C_cmax ^ 2 + 2 ≤ (C_casc + C_cmax) ^ 2 := by nlinarith
    have ha := hK_ge ((C_casc + C_cmax) ^ 2) (C_pre ^ 2) C_B 1 (by positivity) (by positivity) (by linarith) zero_le_one
      le_rfl le_rfl hCB_le4 (by linarith)
    calc _ = (pE1 * (lam ^ 2 / t)) * ((C_cmax ^ 2 + 2) * (2 * C_B * C_pre ^ 2) * t ^ (1 - 3 * Freedman.uPar)) := by ring
      _ ≤ 2 * (((C_casc + C_cmax) ^ 2) * (2 * C_B * C_pre ^ 2) * E) :=
          mul_le_mul hpr_c (mul_le_mul (mul_le_mul_of_nonneg_right hcm (by positivity))
            (hexp_ge _ (by unfold Freedman.aPar Freedman.uPar; norm_num)) (Real.rpow_nonneg ht_pos.le _) (by positivity)) (by positivity) (by norm_num)
      _ = 4 * ((C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B * 1) * E := by ring
      _ ≤ 4 * K * E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hE_nn
  have h3 : pE1 * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t) * C_row) ≤ 8 * K * E := by
    have hpr_c : pE1 * (lam / Real.sqrt t) ≤ 2 * t ^ ((1 / 2 : ℝ) - Freedman.aPar) := by
      have h1' : (2 * t / lam ^ 2) * (lam / Real.sqrt t) = 2 * (Real.sqrt t / lam) := by
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        field_simp [hlam_pos.ne', hsqt.ne']; linarith
      calc pE1 * (lam / Real.sqrt t) ≤ (2 * t / lam ^ 2) * (lam / Real.sqrt t) := mul_le_mul_of_nonneg_right hpE1 (by positivity)
        _ = 2 * (Real.sqrt t / lam) := h1'
        _ ≤ 2 * t ^ ((1 / 2 : ℝ) - Freedman.aPar) := mul_le_mul_of_nonneg_left hsq_lam (by norm_num)
    have ht_eq : t ^ ((1 / 2 : ℝ) - Freedman.aPar) * t ^ (-9 * Freedman.uPar) = t ^ ((1 / 2 : ℝ) - Freedman.aPar - 9 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have ha := hK_ge ((C_casc + C_cmax) ^ 2) 1 (C_B ^ 3) C_row (by positivity) zero_le_one (by positivity) hCrow_nn
      le_rfl (by nlinarith) hCB3_le4 (by linarith)
    calc _ = (pE1 * (lam / Real.sqrt t)) * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * C_row * t ^ (-9 * Freedman.uPar)) := by ring
      _ ≤ (2 * t ^ ((1 / 2 : ℝ) - Freedman.aPar)) * (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * C_row * t ^ (-9 * Freedman.uPar)) :=
          mul_le_mul_of_nonneg_right hpr_c (by positivity)
      _ = 8 * ((C_casc + C_cmax) ^ 2 * 1 * C_B ^ 3 * C_row) * t ^ ((1 / 2 : ℝ) - Freedman.aPar - 9 * Freedman.uPar) := by rw [← ht_eq]; ring
      _ ≤ 8 * K * E := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) (hexp_ge _ (by unfold Freedman.aPar Freedman.uPar; norm_num)) (Real.rpow_nonneg ht_pos.le _) (by positivity)
  have h4 : pE1 * ((8 * C_B + 2) * t ^ (-3 * Freedman.uPar) * C_row) ≤ 5 * K * E := by
    have h82 : 8 * C_B + 2 ≤ 10 * C_B ^ 4 := by linarith [hCB_le4, hCB]
    have ha := hK_ge 4 1 (C_B ^ 4) C_row (by norm_num) zero_le_one (by positivity) hCrow_nn
      (by nlinarith) (by nlinarith) le_rfl (by linarith)
    have ht_eq : t ^ (1 - 2 * Freedman.aPar) * t ^ (-3 * Freedman.uPar) = t ^ (1 - 2 * Freedman.aPar - 3 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc _ ≤ (2 * t ^ (1 - 2 * Freedman.aPar)) * ((10 * C_B ^ 4) * t ^ (-3 * Freedman.uPar) * C_row) :=
          mul_le_mul hpE1_t (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h82 (Real.rpow_nonneg ht_pos.le _)) hCrow_nn) (by positivity) (by positivity)
      _ = 5 * (4 * 1 * C_B ^ 4 * C_row) * t ^ (1 - 2 * Freedman.aPar - 3 * Freedman.uPar) := by rw [← ht_eq]; ring
      _ ≤ 5 * K * E := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) (hexp_ge _ (by unfold Freedman.aPar Freedman.uPar; norm_num)) (Real.rpow_nonneg ht_pos.le _) (by positivity)
  have h5 : (8 * C_B * t ^ (-3 * Freedman.uPar) * (t / lam ^ 2) ^ 2) *
      (4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam ^ 2 / t) * C_row) ≤ 32 * K * E := by
    have hcancel : (t / lam ^ 2) ^ 2 * (lam ^ 2 / t) = t / lam ^ 2 := by field_simp [ht_pos.ne', hlam_pos.ne']
    have ht_eq : t ^ (-3 * Freedman.uPar) * t ^ (-9 * Freedman.uPar) * t ^ (1 - 2 * Freedman.aPar) =
        t ^ (1 - 2 * Freedman.aPar - 12 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
    have ha := hK_ge ((C_casc + C_cmax) ^ 2) 1 (C_B ^ 4) C_row (by positivity) zero_le_one (by positivity) hCrow_nn
      le_rfl (by nlinarith) le_rfl (by linarith)
    calc _ = 32 * ((C_casc + C_cmax) ^ 2 * 1 * C_B ^ 4 * C_row) * (t ^ (-3 * Freedman.uPar) * t ^ (-9 * Freedman.uPar) * ((t / lam ^ 2) ^ 2 * (lam ^ 2 / t))) := by ring
      _ ≤ 32 * ((C_casc + C_cmax) ^ 2 * 1 * C_B ^ 4 * C_row) * (t ^ (-3 * Freedman.uPar) * t ^ (-9 * Freedman.uPar) * t ^ (1 - 2 * Freedman.aPar)) := by
          rw [hcancel]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_lam2 (by positivity)) (by positivity)
      _ ≤ 32 * K * E := by rw [ht_eq]; exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) (hexp_ge _ (by unfold Freedman.aPar Freedman.uPar; norm_num)) (Real.rpow_nonneg ht_pos.le _) (by positivity)
  have h14 : pE1 * (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * t ^ (-6 * Freedman.uPar) +
      (C_cmax ^ 2 + 2) * (lam ^ 2 / t) * (2 * C_B * C_pre ^ 2 * t ^ (1 - 3 * Freedman.uPar)) +
      4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * t ^ (-9 * Freedman.uPar) * (lam / Real.sqrt t) * C_row +
      (8 * C_B + 2) * t ^ (-3 * Freedman.uPar) * C_row) ≤ 21 * K * E := by
    rw [mul_add, mul_add, mul_add]
    exact (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq (by ring)
  have hKE_nn : 0 ≤ K * E := mul_nonneg hK_nn hE_nn
  exact (add_le_add h14 h5).trans (by dsimp only [K, E] at hKE_nn ⊢; linarith)

/-- Single-slot `u`-expectation helper for `step_J_drift_casc_rem_le`. -/
private lemma step_J_drift_casc_rem_slot {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hball_plus1 : ((((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) + 1) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (ht1 : T.t ≤ 1) (hlate : T.isLate = true) (hs1 : 1 ≤ s) (ξ : Bool)
    (idx : Fin (T.numSlots - k)) (a : PortIdx T)
    (R_u : ((c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) →
      Matrix (PortIdx T) (PortIdx T) ℂ)
    (hR_supp : ∀ u,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      (¬ ((st.curSt.site x).kind = .coupled ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true)) → R_u u = 0)
    (hR_e1 : ∀ u,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let isE2 := omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
        ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
          omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)
      let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
      let F0 := TrialUpdates.entryF (tilePortT T st)
      let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
      (st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true → ¬ isE2 →
      ∑ b : PortIdx T, ‖R_u u a b‖ ≤
        (if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
        (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row +
          (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p)
    (hR_e2 : ∀ u,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
      let F0 := TrialUpdates.entryF (tilePortT T st)
      let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
      (st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true →
      ∑ b : PortIdx T, ‖R_u u a b‖ ≤
        (if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
        (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row +
          (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
    let x := st.remSlots[idx.val]'hrem
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let F0 := TrialUpdates.entryF (tilePortT T st)
    let hitA : ℝ := if ResetGeom.torusLinfDist H.L x (portSite T a) ≤ (T.B_cap + 1) * T.R0 then 1 else 0
    let Fball : ℝ := ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0), F0 a p
    ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      (∏ c, (tileP T).margin c.1 (u c)) * ∑ b : PortIdx T, ‖R_u u a b‖ ≤
      (12 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) * hitA +
      (60 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) * T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar)) * Fball := by
  intro st hrem x C_row F0 hitA Fball
  classical
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have ht_lam := tile_isLate_t_div_lamSq hlate
  have hsq_lam : Real.sqrt T.t / H.lam ≤ T.t ^ ((1 / 2 : ℝ) - Freedman.aPar) := by
    rw [Real.sqrt_eq_rpow]
    calc T.t ^ (1 / 2 : ℝ) / H.lam ≤ T.t ^ (1 / 2 : ℝ) / T.t ^ Freedman.aPar :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg ht_pos.le _) (Real.rpow_pos_of_pos ht_pos _) hlt_lam.le
      _ = T.t ^ ((1 / 2 : ℝ) - Freedman.aPar) := (Real.rpow_sub ht_pos _ _).symm
  have hhit_nn : 0 ≤ hitA := by dsimp only [hitA]; split_ifs <;> norm_num
  have hF_nn : 0 ≤ Fball := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hkc : (st.curSt.site x).kind = .coupled
  · have hx_rem : x ∈ st.remSlots := List.getElem_mem hrem
    have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkc]; decide⟩
    have hpr := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω hnotstop idx ξ hx_rem hx_act).2 hlate hs1
    have hE1 := rest_prob_E1_eq T st0 initSign A_pass k hk ω hnotstop idx ξ hx_rem hx_act
    let isE2 := fun u => omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true ∧
      (omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = st.savedSign x ∨
        ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
          omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u) z ≠ st.savedSign z)
    set A_hit : ℝ := 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
      (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row
    set B_e1 : ℝ := 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
      (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
      4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row +
      (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row
    set B_e2 : ℝ := 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row
    have hA_nn : 0 ≤ A_hit :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hCrow_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)) ht_pos.le) hCrow_nn)
    have hBe1_t3 : 0 ≤ 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith) 3))
        (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le (Real.sqrt_nonneg _))) hCrow_nn
    have hBe1_nn : 0 ≤ B_e1 :=
      add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))
        (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) ht_pos.le))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))))
        hBe1_t3)
        (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _)) hCrow_nn)
    have hBe2_nn : 0 ≤ B_e2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith) 3))
        (Real.rpow_nonneg ht_pos.le _)) (div_nonneg (sq_nonneg _) ht_pos.le)) hCrow_nn
    have hBe12_eq : B_e1 + B_e2 =
        (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row +
          (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) +
        4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row := by
      dsimp only [B_e1, B_e2]; ring
    have hpt : ∀ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ b, ‖R_u u a b‖ ≤
        (if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) *
          (A_hit * hitA + B_e1 * Fball) +
        (if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) * (B_e2 * Fball) := fun u => by
      have hw_nn : 0 ≤ ∏ c, (tileP T).margin c.1 (u c) := Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _
      by_cases hnf : omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true
      · have hhit_eq : (if a ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0) then A_hit else 0) = A_hit * hitA := by
          dsimp only [hitA]; by_cases ha : ResetGeom.torusLinfDist H.L x (portSite T a) ≤ (T.B_cap + 1) * T.R0 <;> simp [ha]
        by_cases he2 : isE2 u
        · rw [ite_eq_left hnf, ite_eq_left he2]
          have h2 := hR_e2 u hkc hnf
          have hle : ∑ b, ‖R_u u a b‖ ≤ A_hit * hitA + (B_e1 + B_e2) * Fball := by
            rw [← hhit_eq]
            refine h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hF_nn))
            rw [hBe12_eq]; exact le_add_of_nonneg_right hBe1_t3
          have hmul := mul_le_mul_of_nonneg_left hle hw_nn
          linarith [show (∏ c, (tileP T).margin c.1 (u c)) * (A_hit * hitA + (B_e1 + B_e2) * Fball) =
            (∏ c, (tileP T).margin c.1 (u c)) * (A_hit * hitA + B_e1 * Fball) + (∏ c, (tileP T).margin c.1 (u c)) * (B_e2 * Fball) by ring]
        · rw [ite_eq_left hnf, ite_eq_right he2, zero_mul, add_zero]
          have h1 := hR_e1 u hkc hnf he2; rw [hhit_eq] at h1
          exact mul_le_mul_of_nonneg_left h1 hw_nn
      · have h0 : R_u u = 0 := hR_supp u (fun h => hnf h.2)
        simp only [h0, Matrix.zero_apply, norm_zero, Finset.sum_const_zero, mul_zero]
        exact add_nonneg (mul_nonneg (by rw [ite_eq_right hnf]) (add_nonneg (mul_nonneg hA_nn hhit_nn) (mul_nonneg hBe1_nn hF_nn)))
          (mul_nonneg (by split_ifs <;> first | exact hw_nn | exact le_rfl) (mul_nonneg hBe2_nn hF_nn))
    have hpE1 : Replay.flipProb P.q s ≤ 2 * T.t / H.lam ^ 2 := hpr.1
    have hpE1_nn : 0 ≤ Replay.flipProb P.q s := by
      rw [← hE1]; exact Finset.sum_nonneg fun u _ => by
        split_ifs
        · exact Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _
        · exact le_rfl
    have hpE2 : (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) ≤
        8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2 :=
      hpr.2.1.trans (by linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hball_plus1 (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (T.t / H.lam ^ 2))])
    have hAhit_bd := step_J_drift_casc_rem_w1 hC_pre hCB hCc hCm hCrow_nn ht_pos ht1 hlam_pos ht_lam.2 hpE1_nn hpE1
    have hBe1_bd := step_J_drift_casc_rem_w2 hC_pre hCB hCc hCm hCrow_nn ht_pos ht1 hlam_pos ht_lam.2 hsq_lam hpE1_nn hpE1
    have hsum_step : ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ b, ‖R_u u a b‖ ≤
        Replay.flipProb P.q s * (A_hit * hitA + B_e1 * Fball) +
        (8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2) * (B_e2 * Fball) := by
      have hE1' : (∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) =
          Replay.flipProb P.q s := hE1
      calc _ ≤ (∑ u, if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) * (A_hit * hitA + B_e1 * Fball) +
            (∑ u, if isE2 u then ∏ c, (tileP T).margin c.1 (u c) else 0) * (B_e2 * Fball) := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun u _ => hpt u
        _ ≤ _ := by rw [hE1']; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hpE2 (mul_nonneg hBe2_nn hF_nn))
    have h1' := mul_le_mul_of_nonneg_right hAhit_bd hhit_nn
    have h2' := mul_le_mul_of_nonneg_right hBe1_bd hF_nn
    refine hsum_step.trans ?_
    have hrew : Replay.flipProb P.q s * (A_hit * hitA + B_e1 * Fball) +
          (8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2) * (B_e2 * Fball) =
        (Replay.flipProb P.q s * A_hit) * hitA +
        (Replay.flipProb P.q s * B_e1 + (8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2) * B_e2) * Fball := by ring
    rw [hrew]; exact add_le_add h1' h2'
  · have h0 : ∀ u, R_u u = 0 := fun u => hR_supp u (fun h => hkc h.1)
    simp only [h0, Matrix.zero_apply, norm_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero]
    positivity

/-- Schur-test row/col bound for the non-linear/missing-edge cascade drift remainder `R_slot` on `E_1`. -/
private lemma step_J_drift_casc_rem_le {B_cap : ℕ} {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (hnotstop : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hB_le : T.B_cap ≤ B_cap) (hCB_ge : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (ht1 : T.t ≤ 1) (_hlam1 : H.lam ≤ 1) (hlate : T.isLate = true) (hs1 : 1 ≤ s) (ξ : Bool)
    (R_slot : Fin (T.numSlots - k) →
      ((c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) →
      Matrix (PortIdx T) (PortIdx T) ℂ)
    (hR_sym : ∀ idx u a b, ‖R_slot idx u b a‖ = ‖R_slot idx u a b‖)
    (hR_supp : ∀ (idx : Fin (T.numSlots - k)) u,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      (¬ ((st.curSt.site x).kind = .coupled ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u) x = true)) → R_slot idx u = 0)
    (hR_e1 : ∀ (idx : Fin (T.numSlots - k)) u a,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let isE2 := omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
        ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
          omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)
      let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
      let F0 := TrialUpdates.entryF (tilePortT T st)
      let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
      (st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true → ¬ isE2 →
      ∑ b : PortIdx T, ‖R_slot idx u a b‖ ≤
        (if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
        (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row +
          (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p)
    (hR_e2 : ∀ (idx : Fin (T.numSlots - k)) u a,
      let st := runTilePrefix T st0 initSign A_pass k ω
      let hrem : idx.val < st.remSlots.length := by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le]; exact idx.isLt
      let x := st.remSlots[idx.val]'hrem
      let ω' := stepOverride T st0 initSign A_pass k hk ω idx ξ u
      let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
      let F0 := TrialUpdates.entryF (tilePortT T st)
      let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
      (st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true →
      ∑ b : PortIdx T, ‖R_slot idx u a b‖ ≤
        (if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
        (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row +
          (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p) :
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let R_tot : Matrix (PortIdx T) (PortIdx T) ℂ :=
      ∑ idx : Fin (T.numSlots - k), ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • R_slot idx u
    Traces.OpNormLe R_tot
      ((72 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)) * T.t ^ Freedman.aStarPar) := by
  intro Srest C_row R_tot
  set st := runTilePrefix T st0 initSign A_pass k ω
  classical
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlen : st.remSlots.length = T.numSlots - k := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hnotstop hk.le
  have hnd : st.remSlots.Nodup := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have hball_plus1 : ((((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) + 1) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar) := by
    have hge1 : (1 : ℝ) ≤ T.t ^ (-Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hge1_3 : (1 : ℝ) ≤ T.t ^ (-3 * Freedman.uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hR0 : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
      have hcl : (T.R0 : ℝ) < T.t ^ (-Freedman.uPar) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le _)
      linarith
    have hB_r : (T.B_cap : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hB_le
    have hlin : (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ≤ (4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar) := by nlinarith
    have h3 : (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by
      calc (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) = (2 * ((T.B_cap + 1) * T.R0) + 1 : ℝ) ^ 3 := by push_cast; rfl
        _ ≤ ((4 * (B_cap : ℝ) + 5) * T.t ^ (-Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
        _ = (4 * (B_cap : ℝ) + 5) ^ 3 * T.t ^ (-3 * Freedman.uPar) := by
          rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-Freedman.uPar)) 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
        _ ≤ C_B * T.t ^ (-3 * Freedman.uPar) := mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg ht_pos.le _)
    nlinarith
  have hhit_le : ∀ z : Torus3D H.L, ((Finset.univ.filter fun idx : Fin (T.numSlots - k) =>
      ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) z ≤ (T.B_cap + 1) * T.R0).card : ℝ) ≤
      C_B * T.t ^ (-3 * Freedman.uPar) := fun z =>
    (tile_cascade_ball_hit_count hnd hlen hB_le ht1 z).trans (mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg ht_pos.le _))
  set B_tot : ℝ := 72 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar
  set F0 := TrialUpdates.entryF (tilePortT T st)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hK_a : ∀ a : PortIdx T,
      ∑ idx : Fin (T.numSlots - k), ∑ u : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) * ∑ b : PortIdx T, ‖R_slot idx u a b‖ ≤ B_tot := fun a => by
    let hitA : Fin (T.numSlots - k) → ℝ := fun idx =>
      if ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T a) ≤ (T.B_cap + 1) * T.R0 then 1 else 0
    let Fball : Fin (T.numSlots - k) → ℝ := fun idx =>
      ∑ p ∈ Finset.univ.filter (fun p : PortIdx T => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0), F0 a p
    have hsum_hit : ∑ idx : Fin (T.numSlots - k), hitA idx ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by
      simpa [hitA] using hhit_le (portSite T a)
    have hsum_Fball : ∑ idx : Fin (T.numSlots - k), Fball idx ≤ C_B * C_row * T.t ^ (-3 * Freedman.uPar) := by
      have heq : ∑ idx, Fball idx = ∑ p : PortIdx T,
          ((Finset.univ.filter fun idx : Fin (T.numSlots - k) => ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0).card : ℝ) * F0 a p := by
        dsimp only [Fball]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      calc _ ≤ ∑ p : PortIdx T, (C_B * T.t ^ (-3 * Freedman.uPar)) * F0 a p :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hhit_le (portSite T p)) (sq_nonneg _)
        _ = C_B * T.t ^ (-3 * Freedman.uPar) * ∑ p, F0 a p := (Finset.mul_sum _ _ _).symm
        _ ≤ C_B * T.t ^ (-3 * Freedman.uPar) * C_row := mul_le_mul_of_nonneg_left (her.2.2.1 a) (by positivity)
        _ = C_B * C_row * T.t ^ (-3 * Freedman.uPar) := by ring
    have hslot_le : ∀ idx : Fin (T.numSlots - k),
        ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ b, ‖R_slot idx u a b‖ ≤
          (12 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) * hitA idx +
          (60 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) * T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar)) * Fball idx := fun idx =>
      step_J_drift_casc_rem_slot hC_pre hCB hCc hCm st0 initSign k hk ω hnotstop hball_plus1 ht1 hlate hs1 ξ idx a (R_slot idx)
        (hR_supp idx) (fun u => hR_e1 idx u a) (fun u => hR_e2 idx u a)
    have hmul1 : T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) = T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hmul2 : T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) = T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 15 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hex1 : T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar) ≤ T.t ^ Freedman.aStarPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num)
    have hex2 : T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 15 * Freedman.uPar) ≤ T.t ^ Freedman.aStarPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.uPar Freedman.aStarPar Freedman.sPar; norm_num)
    have hsum1 : ∑ idx, (12 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) * hitA idx ≤
        12 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar := by
      rw [← Finset.mul_sum]
      calc _ ≤ (12 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) * (C_B * T.t ^ (-3 * Freedman.uPar)) :=
            mul_le_mul_of_nonneg_left hsum_hit (by positivity)
        _ = 12 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 3 * C_row * T.t ^ (1 - 2 * Freedman.aPar - 9 * Freedman.uPar) := by rw [← hmul1]; ring
        _ ≤ _ := by
          have hB3 : C_B ^ 3 ≤ C_B ^ 5 := pow_le_pow_right₀ hCB (by norm_num : 3 ≤ 5)
          have hCr1 : C_row ≤ C_row ^ 2 + C_row + 1 := by nlinarith
          gcongr
    have hsum2 : ∑ idx, (60 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) * T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar)) * Fball idx ≤
        60 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar := by
      rw [← Finset.mul_sum]
      calc _ ≤ (60 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) * T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar)) * (C_B * C_row * T.t ^ (-3 * Freedman.uPar)) :=
            mul_le_mul_of_nonneg_left hsum_Fball (by positivity)
        _ = 60 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * ((C_row + 1) * C_row) * T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 15 * Freedman.uPar) := by rw [← hmul2]; ring
        _ ≤ _ := by
          have hCr2 : (C_row + 1) * C_row ≤ C_row ^ 2 + C_row + 1 := by nlinarith
          gcongr
    -- Note 12 + 60 = 72 > 64; let's check our constant: 12 + 60 = 72, wait use 72 in conclusion!
    calc ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ b, ‖R_slot idx u a b‖
        ≤ (∑ idx, (12 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 2 * C_row * T.t ^ (1 - 2 * Freedman.aPar - 6 * Freedman.uPar)) * hitA idx) +
          (∑ idx, (60 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 4 * (C_row + 1) * T.t ^ ((1 / 2 : ℝ) - 2 * Freedman.aPar - 12 * Freedman.uPar)) * Fball idx) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun idx _ => hslot_le idx
      _ ≤ 72 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar := by linarith
  have hRow : TrialUpdates.RowSumLe R_tot (72 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar) := fun a => by
    calc ∑ b, ‖R_tot a b‖
        ≤ ∑ b, ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ‖R_slot idx u a b‖ := Finset.sum_le_sum fun b _ => by
          dsimp only [R_tot]; simp only [Matrix.sum_apply, Matrix.smul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _)]))
      _ = ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ b, ‖R_slot idx u a b‖ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ ≤ _ := hK_a a
  have hCol : TrialUpdates.ColSumLe R_tot (72 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar) := fun b => by
    calc ∑ a, ‖R_tot a b‖
        ≤ ∑ a, ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ‖R_slot idx u b a‖ := Finset.sum_le_sum fun a _ => by
          dsimp only [R_tot]; simp only [Matrix.sum_apply, Matrix.smul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => (tileP T).margin_nonneg _ _), hR_sym idx u a b]))
      _ = ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * ∑ a, ‖R_slot idx u b a‖ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ ≤ _ := hK_a b
  have hnn : 0 ≤ 72 * (C_casc + C_cmax) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1) * T.t ^ Freedman.aStarPar := by positivity
  simpa [Real.sqrt_mul_self hnn] using TrialUpdates.schur_test_opNormLe R_tot hnn hnn hRow hCol

/-- Single-slot `J` variance quadratic-sum bound (`main_linear_squared_sums` + `main_quadratic_J_squared_sum`). -/
private lemma step_J_var_single_le {C_pre A_pass C_8 W1 W2 : ℝ} (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2)
    {T : TileConfig P H s l} {st : TileExecState P H T} (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1)
    (hgram : ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st)
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (w1 w2 : PortIdx T → ℝ) (hw1 : ∀ p, 0 ≤ w1 p ∧ w1 p ≤ W1)
    (hw2 : ∀ p, 0 ≤ w2 p ∧ w2 p ≤ W2 * T.t ^ (2 * Freedman.aPar - 1)) (b : PortIdx T → ℂ) :
    let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    ∑ p : PortIdx T,
      (w1 p * Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then -2 * T0 a j * T0 a p * T0 p j else 0) *ᵥ b) +
       w2 p * Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then K0 a p * K0 p j else 0) *ᵥ b)) ≤
      (8 * W1 * (C_8 ^ 2 + C_pre ^ 4) * C_row + W2 * C_H * C_row ^ 2) * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
  intro T0 K0 C_row C_H
  set F0 := TrialUpdates.entryF T0
  have ht_pos := T.t_pos; have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCH_nn : 0 ≤ C_H := by positivity
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTop := (tilePrestate_portT_opNormLe hpre ht1).2
  have hTsym_mat : T0ᵀ = T0 := tilePortT_transpose hpre.hGsym
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun hTsym_mat a) j
  have hFsym : ∀ a j, F0 a j = F0 j a := fun a j => by simp [F0, TrialUpdates.entryF, hTsym a j]
  let v : PortIdx T → PortIdx T → ℂ := fun a j => T0 a j * b j
  have hv_sum : ∑ a : PortIdx T, Traces.vecNormSq (v a) ≤ C_row * Traces.vecNormSq b := by
    unfold Traces.vecNormSq; simp_rw [v, norm_mul, mul_pow]; rw [Finset.sum_comm]
    calc ∑ j, ∑ a, ‖T0 a j‖ ^ 2 * ‖b j‖ ^ 2 = ∑ j, (∑ a, F0 j a) * ‖b j‖ ^ 2 := Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by simp [F0, TrialUpdates.entryF, hTsym a j]
      _ ≤ ∑ j, C_row * ‖b j‖ ^ 2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (her.2.2.1 j) (sq_nonneg _)
      _ = C_row * ∑ j, ‖b j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  have hml := TrialUpdates.main_linear_squared_sums T0 hTsym_mat v (by positivity) (by have := P.hq0; have := P.hcr_pos; positivity)
    hCrow_nn (by positivity) (fun i => hgram i) hTop (fun x => (Finset.sum_congr rfl fun i _ => by unfold TrialUpdates.entryF; rw [hTsym x i]).trans_le (her.2.2.1 x))
    (fun i j => her.1 i j) hv_sum
  have hlin_pt : ∀ p : PortIdx T,
      Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then -2 * T0 a j * T0 a p * T0 p j else 0) *ᵥ b) ≤
      8 * (Traces.vecNormSq (fun a => T0 a p * (T0 *ᵥ v a) p) + Traces.vecNormSq (fun a => T0 a p * T0 p p * v a p)) := fun p => by
    unfold Traces.vecNormSq; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hrow : ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then -2 * T0 a j * T0 a p * T0 p j else 0) *ᵥ b) a =
        if 0 < tilePortMass2 T st a ∧ a ≠ p then (-2 : ℂ) * (T0 a p * (T0 *ᵥ v a) p - T0 a p * T0 p p * v a p) else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      by_cases ha : 0 < tilePortMass2 T st a ∧ a ≠ p
      · rw [ite_eq_left ha]
        have hdrop : ∀ j : PortIdx T, (if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then -2 * T0 a j * T0 a p * T0 p j else 0) * b j =
            if j ≠ p then (-2 : ℂ) * (T0 a p * (T0 p j * v a j)) else 0 := fun j => by
          by_cases hjp : j ≠ p
          · by_cases hj : 0 < tilePortMass2 T st j
            · rw [ite_eq_left ⟨ha.1, hj, ha.2, hjp⟩, ite_eq_left hjp]; dsimp only [v]; ring
            · have h0 : tilePortMass2 T st j = 0 := le_antisymm (not_lt.mp hj) (tilePrestate_portP_bounds hpre j).1
              have hT0 : T0 p j = 0 := tilePortT_eq_zero_of_mass_zero (Or.inr h0)
              simp [hj, hjp, hT0]
          · simp [hjp]
        simp_rw [hdrop]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), ite_eq_right (by simp), zero_add]
        have hfull : ∑ j : PortIdx T, T0 p j * v a j = T0 p p * v a p + ∑ j ∈ Finset.univ.erase p, T0 p j * v a j :=
          (Finset.add_sum_erase Finset.univ (fun j => T0 p j * v a j) (Finset.mem_univ p)).symm
        rw [hfull, show T0 a p * (T0 p p * v a p + ∑ j ∈ Finset.univ.erase p, T0 p j * v a j) - T0 a p * T0 p p * v a p =
          T0 a p * ∑ j ∈ Finset.univ.erase p, T0 p j * v a j by ring, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_erase.mp hj).1]
      · rw [ite_eq_right ha]; exact Finset.sum_eq_zero fun j _ => by
          have : ¬(0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p) := fun h => ha ⟨h.1, h.2.2.1⟩
          rw [ite_eq_right this, zero_mul]
    rw [hrow]; split_ifs
    · rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, mul_pow]
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (T0 a p * (T0 *ᵥ v a) p) (T0 a p * T0 p p * v a p)) 2
      nlinarith [sq_nonneg (‖T0 a p * (T0 *ᵥ v a) p‖ - ‖T0 a p * T0 p p * v a p‖)]
    · rw [norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlin_sum : ∑ p : PortIdx T, w1 p * Traces.vecNormSq ((Matrix.of fun a j =>
        if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then -2 * T0 a j * T0 a p * T0 p j else 0) *ᵥ b) ≤
      8 * W1 * (C_8 ^ 2 + C_pre ^ 4) * C_row * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    have h1 := hml.1; have h3 := hml.2.2.1
    have hpow1 : (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ^ 2 = C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar) := by
      rw [mul_pow, ← Real.rpow_natCast (T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
    have hpow2 : (C_pre ^ 2 * T.t) ^ 2 = C_pre ^ 4 * T.t ^ (2 : ℝ) := by rw [mul_pow, ← pow_mul, Real.rpow_two]
    have hex1 : T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar) ≤ T.t ^ Freedman.sPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.etaPar Freedman.sPar; norm_num)
    have hex2 : T.t ^ (2 : ℝ) ≤ T.t ^ Freedman.sPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.sPar; norm_num)
    calc _ ≤ ∑ p, W1 * (8 * (Traces.vecNormSq (fun a => T0 a p * (T0 *ᵥ v a) p) + Traces.vecNormSq (fun a => T0 a p * T0 p p * v a p))) :=
          Finset.sum_le_sum fun p _ => mul_le_mul (hw1 p).2 (hlin_pt p) (Traces.vecNormSq_nonneg _) hW1
      _ = 8 * W1 * ((∑ p, Traces.vecNormSq (fun a => T0 a p * (T0 *ᵥ v a) p)) + ∑ p, Traces.vecNormSq (fun a => T0 a p * T0 p p * v a p)) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ ≤ 8 * W1 * ((C_8 ^ 2 * T.t ^ Freedman.sPar + C_pre ^ 4 * T.t ^ Freedman.sPar) * (C_row * Traces.vecNormSq b)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hpow1] at h1; rw [hpow2] at h3
          have h1' : (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar)) * (C_row * Traces.vecNormSq b) ≤
              (C_8 ^ 2 * T.t ^ Freedman.sPar) * (C_row * Traces.vecNormSq b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex1 (sq_nonneg _)) (mul_nonneg hCrow_nn (Traces.vecNormSq_nonneg _))
          have h3' : (C_pre ^ 4 * T.t ^ (2 : ℝ)) * (C_row * Traces.vecNormSq b) ≤
              (C_pre ^ 4 * T.t ^ Freedman.sPar) * (C_row * Traces.vecNormSq b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex2 (by positivity)) (mul_nonneg hCrow_nn (Traces.vecNormSq_nonneg _))
          linarith
      _ = 8 * W1 * (C_8 ^ 2 + C_pre ^ 4) * C_row * T.t ^ Freedman.sPar * Traces.vecNormSq b := by ring
  have hquad_pt : ∀ p : PortIdx T,
      Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then K0 a p * K0 p j else 0) *ᵥ b) ≤
      ∑ a, (F0 a p * ∑ j, F0 j p * ‖b j‖) ^ 2 := fun p => Finset.sum_le_sum fun a _ => by
    have htri : ‖((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then K0 a p * K0 p j else 0) *ᵥ b) a‖ ≤
        F0 a p * ∑ j, F0 j p * ‖b j‖ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      split_ifs
      · rw [norm_mul, norm_mul, show ‖K0 a p‖ = F0 a p by simp [K0, F0, TrialUpdates.entryK, TrialUpdates.entryF],
          show ‖K0 p j‖ = F0 j p by simp [K0, F0, TrialUpdates.entryK, TrialUpdates.entryF, hTsym j p], mul_assoc]
      · rw [zero_mul, norm_zero]; exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hquad_sum : ∑ p : PortIdx T, w2 p * Traces.vecNormSq ((Matrix.of fun a j =>
        if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then K0 a p * K0 p j else 0) *ᵥ b) ≤
      W2 * C_H * C_row ^ 2 * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    have hmq := TrialUpdates.main_quadratic_J_squared_sum F0 (fun _ _ => sq_nonneg _) hFsym b w2
      (H_bd := C_H * T.t ^ (1 + Freedman.deltaPar)) (C_row := C_row) (W_max := W2 * T.t ^ (2 * Freedman.aPar - 1))
      (by positivity) hCrow_nn (by positivity)
      (fun x => by simp_rw [hFsym _ x]; simpa only [TileConfig.Hscale] using her.2.2.2 x)
      (fun x => her.2.2.1 x) hw2
    have hmul : T.t ^ (2 * Freedman.aPar - 1) * T.t ^ (1 + Freedman.deltaPar) = T.t ^ (2 * Freedman.aPar + Freedman.deltaPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hexp : T.t ^ (2 * Freedman.aPar + Freedman.deltaPar) ≤ T.t ^ Freedman.sPar :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar Freedman.deltaPar Freedman.sPar; norm_num)
    calc _ ≤ ∑ p, w2 p * ∑ a, (F0 a p * ∑ j, F0 j p * ‖b j‖) ^ 2 := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hquad_pt p) (hw2 p).1
      _ ≤ (W2 * T.t ^ (2 * Freedman.aPar - 1)) * (C_H * T.t ^ (1 + Freedman.deltaPar)) * C_row ^ 2 * Traces.vecNormSq b := hmq
      _ = W2 * C_H * C_row ^ 2 * (T.t ^ (2 * Freedman.aPar - 1) * T.t ^ (1 + Freedman.deltaPar)) * Traces.vecNormSq b := by ring
      _ ≤ W2 * C_H * C_row ^ 2 * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
        rw [hmul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (Traces.vecNormSq_nonneg _)
  rw [Finset.sum_add_distrib]; linarith

lemma vecNormSq_sum_le_card_mul_sum {ι : Type} [Fintype ι] {Port : Type*} [Fintype Port] (f : ι → Port → ℂ) :
    Traces.vecNormSq (fun a => ∑ i : ι, f i a) ≤ (Fintype.card ι : ℝ) * ∑ i : ι, Traces.vecNormSq (f i) := by
  unfold Traces.vecNormSq; conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun i : ι => f i a) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) (fun i => ‖f i a‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  exact htri.trans hcs

/-- Split helper for `step_J_var_casc_pt`: decomposes `localJIncrement *ᵥ b` into `L_vec + Q_vec + S_vec`. -/
private lemma step_J_var_casc_pt_split {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    {Z : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (b : PortIdx T → ℂ) :
    let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0
    let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v => K0 u.1 v.1
    let bS : PortIdx T → ℂ := fun j => if 0 < tilePortMass2 T preNext j ∧ j ∉ V_Z then b j else 0
    let L_vec : PortIdx T → ℂ := fun a => ∑ p : {z // z ∈ Z} × {z // z ∈ Z},
      (-2 * C_port p.1 p.2) * ((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0) *ᵥ (fun j => T0 (rep p.2.1) j * bS j)) a
    let Q_vec : PortIdx T → ℂ := fun a => ∑ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}),
      (C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2) * (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) *
        ∑ j, T0 (rep p.1.2.1) j * T0 (rep p.2.2.1) j * bS j
    let S_vec : PortIdx T → ℂ := fun a => ∑ p : {v // v ∈ V_Z} × {v // v ∈ V_Z},
      (-(MK⁻¹ p.1 p.2)) * K0 a p.1.1 * ∑ j, K0 p.2.1 j * bS j
    Traces.vecNormSq (localJIncrement T st preNext V_Z *ᵥ b) ≤
      3 * (Traces.vecNormSq L_vec + Traces.vecNormSq Q_vec + Traces.vecNormSq S_vec) := by
  intro T0 K0 MK bS L_vec Q_vec S_vec
  unfold Traces.vecNormSq; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hrow : (localJIncrement T st preNext V_Z *ᵥ b) a =
      if 0 < tilePortMass2 T preNext a ∧ a ∉ V_Z then L_vec a + Q_vec a + S_vec a else 0 := by
    simp only [Matrix.mulVec, dotProduct]
    have hsub_sum : ∑ j : PortIdx T, localJIncrement T st preNext V_Z a j * b j =
        ∑ j : PortIdx T, (if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext j ∧ a ∉ V_Z ∧ j ∉ V_Z then
          (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a j * T0 a (rep z.1) * T0 (rep z'.1) j) +
          (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
            C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) j * T0 (rep v'.1) j)) -
          (∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, K0 a u.1 * MK⁻¹ u v * K0 v.1 j) else 0) * b j :=
      Finset.sum_congr rfl fun j _ => congrArg (· * b j) (localJIncrement_cascade_entry_eq hT_eq a j)
    rw [hsub_sum]
    by_cases ha : 0 < tilePortMass2 T preNext a ∧ a ∉ V_Z
    · rw [ite_eq_left ha]
      have hterm : ∀ j, (if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext j ∧ a ∉ V_Z ∧ j ∉ V_Z then
            (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a j * T0 a (rep z.1) * T0 (rep z'.1) j) +
            (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
              C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) j * T0 (rep v'.1) j)) -
            (∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, K0 a u.1 * MK⁻¹ u v * K0 v.1 j) else 0) * b j =
          ((-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a j * T0 a (rep z.1) * T0 (rep z'.1) j) * bS j +
           (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
              C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) j * T0 (rep v'.1) j)) * bS j) +
          -(∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, K0 a u.1 * MK⁻¹ u v * K0 v.1 j) * bS j := fun j => by
        dsimp only [bS]; by_cases hj : 0 < tilePortMass2 T preNext j ∧ j ∉ V_Z
        · rw [ite_eq_left ⟨ha.1, hj.1, ha.2, hj.2⟩, ite_eq_left hj]; ring
        · have hnot : ¬(0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext j ∧ a ∉ V_Z ∧ j ∉ V_Z) :=
            fun h => hj ⟨h.2.1, h.2.2.2⟩
          rw [ite_eq_right hnot, ite_eq_right hj]; ring
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1
      · congr 1
        · dsimp only [L_vec]; rw [Fintype.sum_prod_type]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z' _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        · dsimp only [Q_vec]; simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun j _ => by ring
      · dsimp only [S_vec]; rw [Fintype.sum_prod_type]
        simp_rw [neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [ite_eq_right ha]; exact Finset.sum_eq_zero fun j _ => by
        have : ¬(0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext j ∧ a ∉ V_Z ∧ j ∉ V_Z) := fun h => ha ⟨h.1, h.2.2.1⟩
        rw [ite_eq_right this, zero_mul]
  rw [hrow]; split_ifs
  · have htri : ‖L_vec a + Q_vec a + S_vec a‖ ≤ ‖L_vec a‖ + ‖Q_vec a‖ + ‖S_vec a‖ := by
      linarith [norm_add_le (L_vec a + Q_vec a) (S_vec a), norm_add_le (L_vec a) (Q_vec a)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖L_vec a‖ - ‖Q_vec a‖),
      sq_nonneg (‖Q_vec a‖ - ‖S_vec a‖), sq_nonneg (‖L_vec a‖ - ‖S_vec a‖)]
  · rw [norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (by norm_num) (by positivity)

/-- Quadratic vector bound helper for `step_J_var_casc_pt`. -/
private lemma step_J_var_casc_pt_Q {C_pre A_pass C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam_nn : 0 ≤ H.lam) (hlam1 : H.lam ≤ 1)
    {x : Torus3D H.L} {Z : Finset (Torus3D H.L)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_site : ∀ z ∈ Z, portSite T (rep z) = z)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (b bS : PortIdx T → ℂ) (hbS_le : ∀ j, ‖bS j‖ ^ 2 ≤ ‖b j‖ ^ 2) :
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    let Q_vec : PortIdx T → ℂ := fun a => ∑ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}),
      (C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2) * (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) *
        ∑ j, T0 (rep p.1.2.1) j * T0 (rep p.2.2.1) j * bS j
    Traces.vecNormSq Q_vec ≤
      (H.lam ^ 2 / T.t) * (C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar)) *
        (∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2) := by
  intro T0 F0 C_row C_H B_x Q_vec
  have ht_pos := T.t_pos; have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCH_nn : 0 ≤ C_H := by positivity
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) j
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun a b h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [hrep_site a.1 a.2, hrep_site b.1 b.2] at hs)
  have hrep_sum : ∀ g : PortIdx T → ℝ, (∀ p, 0 ≤ g p) → ∑ z : {z // z ∈ Z}, g (rep z.1) ≤ ∑ p ∈ B_x, g p := fun g hg => by
    rw [← Finset.sum_image (g := fun z : {z // z ∈ Z} => rep z.1) (fun a _ b _ h => hrep_inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hg p)
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrep_site z.1 z.2]; exact hZ_ball z.1 z.2⟩
  dsimp only [Q_vec]
  refine (vecNormSq_sum_le_card_mul_sum (ι := ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z})) (Port := PortIdx T)
    (fun p a => (C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2) * (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) *
      ∑ j, T0 (rep p.1.2.1) j * T0 (rep p.2.2.1) j * bS j)).trans ?_
  have hcol_sq : ∀ u v : PortIdx T, ∑ a : PortIdx T, ‖T0 a u * T0 a v‖ ^ 2 ≤ C_H * T.t ^ (1 + Freedman.deltaPar) := fun u v => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => F0 a u) (fun a => F0 a v)
    have hl : ∑ a, ‖T0 a u * T0 a v‖ ^ 2 = ∑ a, F0 a u * F0 a v := Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_pow]; rfl
    rw [hl]; refine le_of_sq_le_sq ?_ (by positivity)
    have h4 : ∀ w : PortIdx T, ∑ a, F0 a w ^ 2 ≤ C_H * T.t ^ (1 + Freedman.deltaPar) := fun w => by
      have heq : ∑ a, F0 a w ^ 2 = ∑ a, TrialUpdates.entryF (tilePortT T st) w a ^ 2 :=
        Finset.sum_congr rfl fun a _ => by dsimp only [F0, TrialUpdates.entryF]; rw [hTsym w a]
      rw [heq]; simpa only [TileConfig.Hscale] using her.2.2.2 w
    exact hcs.trans (by rw [sq]; exact mul_le_mul (h4 u) (h4 v) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hdot_sq : ∀ u v : PortIdx T, ‖∑ j, T0 u j * T0 v j * bS j‖ ^ 2 ≤ C_row * ∑ j, F0 v j * ‖b j‖ ^ 2 := fun u v => by
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun j => T0 u j * T0 v j * bS j) 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖T0 u j‖) (fun j => ‖T0 v j‖ * ‖bS j‖)
    have hl : ∑ j, ‖T0 u j * T0 v j * bS j‖ = ∑ j, ‖T0 u j‖ * (‖T0 v j‖ * ‖bS j‖) :=
      Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_mul, mul_assoc]
    rw [hl] at htri
    have h2 : ∑ j, (‖T0 v j‖ * ‖bS j‖) ^ 2 ≤ ∑ j, F0 v j * ‖b j‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hbS_le j) (sq_nonneg _)
    exact htri.trans (hcs.trans (mul_le_mul (her.2.2.1 u) h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCrow_nn))
  have hpt : ∀ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}),
      Traces.vecNormSq (fun a => (C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2) * (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) *
        ∑ j, T0 (rep p.1.2.1) j * T0 (rep p.2.2.1) j * bS j) ≤
      C_casc ^ 4 * (H.lam ^ 2 / T.t) * (C_H * T.t ^ Freedman.deltaPar) * C_row * ∑ j, F0 (rep p.2.2.1) j * ‖b j‖ ^ 2 := fun p => by
    have hsc : Traces.vecNormSq (fun a => (C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2) * (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) *
          ∑ j, T0 (rep p.1.2.1) j * T0 (rep p.2.2.1) j * bS j) =
        (‖C_port p.1.1 p.1.2‖ ^ 2 * ‖C_port p.2.1 p.2.2‖ ^ 2) * (∑ a, ‖T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)‖ ^ 2) *
          ‖∑ j, T0 (rep p.1.2.1) j * T0 (rep p.2.2.1) j * bS j‖ ^ 2 := by
      unfold Traces.vecNormSq; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
    have hC4 : ‖C_port p.1.1 p.1.2‖ ^ 2 * ‖C_port p.2.1 p.2.2‖ ^ 2 ≤ C_casc ^ 4 * (H.lam ^ 2 / T.t ^ 2) := by
      have h1 : ‖C_port p.1.1 p.1.2‖ ^ 2 ≤ C_casc ^ 2 * (H.lam ^ 2 / T.t) := by
        calc _ ≤ (C_casc * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC_any _ _) 2
          _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
      have h2 : ‖C_port p.2.1 p.2.2‖ ^ 2 ≤ C_casc ^ 2 * (1 / T.t) := by
        have hl : H.lam ^ 2 ≤ 1 := by nlinarith
        calc _ ≤ (C_casc * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC_any _ _) 2
          _ = C_casc ^ 2 * (H.lam ^ 2 / T.t) := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
          _ ≤ C_casc ^ 2 * (1 / T.t) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl ht_pos.le) (sq_nonneg _)
      calc _ ≤ (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (C_casc ^ 2 * (1 / T.t)) := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = C_casc ^ 4 * (H.lam ^ 2 / T.t ^ 2) := by ring
    have ht_add : T.t ^ (1 + Freedman.deltaPar) = T.t * T.t ^ Freedman.deltaPar := by rw [Real.rpow_add ht_pos, Real.rpow_one]
    have hC4H : (C_casc ^ 4 * (H.lam ^ 2 / T.t ^ 2)) * (C_H * T.t ^ (1 + Freedman.deltaPar)) =
        C_casc ^ 4 * (H.lam ^ 2 / T.t) * (C_H * T.t ^ Freedman.deltaPar) := by rw [ht_add]; field_simp [ht_pos.ne']
    rw [hsc]
    calc _ ≤ (C_casc ^ 4 * (H.lam ^ 2 / T.t ^ 2)) * (C_H * T.t ^ (1 + Freedman.deltaPar)) * (C_row * ∑ j, F0 (rep p.2.2.1) j * ‖b j‖ ^ 2) :=
          mul_le_mul (mul_le_mul hC4 (hcol_sq _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
            (hdot_sq _ _) (sq_nonneg _) (by positivity)
      _ = _ := by rw [hC4H]; ring
  have hZ7 : (Fintype.card (({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z})) : ℝ) * (Z.card : ℝ) ^ 3 ≤
      C_B ^ 7 * T.t ^ (-21 * Freedman.uPar) := by
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    rw [show (Z.card : ℝ) * (Z.card : ℝ) * ((Z.card : ℝ) * (Z.card : ℝ)) * (Z.card : ℝ) ^ 3 = (Z.card : ℝ) ^ 7 by ring]
    calc (Z.card : ℝ) ^ 7 ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 7
      _ = C_B ^ 7 * T.t ^ (-21 * Freedman.uPar) := by
          rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 7, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
  have hmul : T.t ^ (-21 * Freedman.uPar) * T.t ^ Freedman.deltaPar = T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hrep_b : ∑ v' : {z // z ∈ Z}, ∑ j : PortIdx T, F0 (rep v'.1) j * ‖b j‖ ^ 2 ≤
      ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2 :=
    hrep_sum (fun p => ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hfac_nn : 0 ≤ C_casc ^ 4 * (H.lam ^ 2 / T.t) * (C_H * T.t ^ Freedman.deltaPar) * C_row := by positivity
  calc _ ≤ (Fintype.card (({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z})) : ℝ) * ∑ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}),
          C_casc ^ 4 * (H.lam ^ 2 / T.t) * (C_H * T.t ^ Freedman.deltaPar) * C_row * ∑ j, F0 (rep p.2.2.1) j * ‖b j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hpt p) (Nat.cast_nonneg _)
    _ = ((Fintype.card (({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z})) : ℝ) * (Z.card : ℝ) ^ 3) *
          (C_casc ^ 4 * (H.lam ^ 2 / T.t) * (C_H * T.t ^ Freedman.deltaPar) * C_row) *
          ∑ v' : {z // z ∈ Z}, ∑ j, F0 (rep v'.1) j * ‖b j‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ (C_B ^ 7 * T.t ^ (-21 * Freedman.uPar)) * (C_casc ^ 4 * (H.lam ^ 2 / T.t) * (C_H * T.t ^ Freedman.deltaPar) * C_row) *
          (∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hZ7 hfac_nn) hrep_b
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 7) (Real.rpow_nonneg ht_pos.le _)) hfac_nn)
    _ = _ := by rw [← hmul]; ring

/-- Late-cascade `J` variance quadratic-sum bound on `E_1` (NO `E_2` split needed!). -/
private lemma step_J_var_casc_pt {C_pre A_pass C_8 C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam_nn : 0 ≤ H.lam) (hlam1 : H.lam ≤ 1)
    (hgram : ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st)
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    {x : Torus3D H.L} {Z : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_sub : ∀ v ∈ V_Z, portSite T v ∈ Z)
    (hrep_site : ∀ z ∈ Z, portSite T (rep z) = z)
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hK_inv : ∀ a b : {v // v ∈ V_Z}, ‖((1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1)⁻¹) a b‖ ≤ 2)
    (b : PortIdx T → ℂ) :
    let F0 := TrialUpdates.entryF (tilePortT T st)
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    Traces.vecNormSq (localJIncrement T st preNext V_Z *ᵥ b) ≤
      (H.lam ^ 2 / T.t) * (12 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
        3 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar)) *
        (∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2) +
      (96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar)) *
        (∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2) := by
  intro F0 C_row C_H B_x
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCH_nn : 0 ≤ C_H := by positivity
  set T0 := tilePortT T st; set K0 := TrialUpdates.entryK T0
  set MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v => K0 u.1 v.1
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) j
  let bS : PortIdx T → ℂ := fun j => if 0 < tilePortMass2 T preNext j ∧ j ∉ V_Z then b j else 0
  have hbS_le : ∀ j, ‖bS j‖ ^ 2 ≤ ‖b j‖ ^ 2 := fun j => by dsimp only [bS]; split_ifs <;> simp
  let L_vec : PortIdx T → ℂ := fun a => ∑ p : {z // z ∈ Z} × {z // z ∈ Z},
    (-2 * C_port p.1 p.2) * ((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0) *ᵥ (fun j => T0 (rep p.2.1) j * bS j)) a
  let Q_vec : PortIdx T → ℂ := fun a => ∑ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}),
    (C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2) * (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) *
      ∑ j, T0 (rep p.1.2.1) j * T0 (rep p.2.2.1) j * bS j
  let S_vec : PortIdx T → ℂ := fun a => ∑ p : {v // v ∈ V_Z} × {v // v ∈ V_Z},
    (-(MK⁻¹ p.1 p.2)) * K0 a p.1.1 * ∑ j, K0 p.2.1 j * bS j
  have hsplit := step_J_var_casc_pt_split hT_eq b
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun a b h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [hrep_site a.1 a.2, hrep_site b.1 b.2] at hs)
  have hrep_sum : ∀ g : PortIdx T → ℝ, (∀ p, 0 ≤ g p) → ∑ z : {z // z ∈ Z}, g (rep z.1) ≤ ∑ p ∈ B_x, g p := fun g hg => by
    rw [← Finset.sum_image (g := fun z : {z // z ∈ Z} => rep z.1) (fun a _ b _ h => hrep_inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hg p)
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrep_site z.1 z.2]; exact hZ_ball z.1 z.2⟩
  have hVZ_sum : ∀ g : PortIdx T → ℝ, (∀ p, 0 ≤ g p) → ∑ v : {v // v ∈ V_Z}, g v.1 ≤ ∑ p ∈ B_x, g p := fun g hg => by
    rw [Finset.sum_coe_sort V_Z g]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_ball _ (hVZ_sub p hp)⟩)
      (fun p _ _ => hg p)
  set S_b : ℝ := ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2
  have hL_bd : Traces.vecNormSq L_vec ≤
      (H.lam ^ 2 / T.t) * (4 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar)) * S_b := by
    dsimp only [L_vec]
    refine (vecNormSq_sum_le_card_mul_sum (ι := {z // z ∈ Z} × {z // z ∈ Z}) (Port := PortIdx T)
      (fun p a => (-2 * C_port p.1 p.2) * ((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0) *ᵥ (fun j => T0 (rep p.2.1) j * bS j)) a)).trans ?_
    have hpt : ∀ p : {z // z ∈ Z} × {z // z ∈ Z},
        Traces.vecNormSq (fun a => (-2 * C_port p.1 p.2) * ((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0) *ᵥ (fun j => T0 (rep p.2.1) j * bS j)) a) ≤
        4 * C_casc ^ 2 * (H.lam ^ 2 / T.t) * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar)) *
          ∑ j : PortIdx T, F0 (rep p.2.1) j * ‖b j‖ ^ 2 := fun p => by
      have hsc : Traces.vecNormSq (fun a => (-2 * C_port p.1 p.2) * ((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0) *ᵥ (fun j => T0 (rep p.2.1) j * bS j)) a) =
          4 * ‖C_port p.1 p.2‖ ^ 2 * Traces.vecNormSq ((Matrix.diagonal (fun i => T0 i (rep p.1.1)) * T0) *ᵥ (fun j => T0 (rep p.2.1) j * bS j)) := by
        unfold Traces.vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, mul_pow]; ring
      have hC2 : ‖C_port p.1 p.2‖ ^ 2 ≤ C_casc ^ 2 * (H.lam ^ 2 / T.t) := by
        calc ‖C_port p.1 p.2‖ ^ 2 ≤ (C_casc * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC_any _ _) 2
          _ = C_casc ^ 2 * (H.lam ^ 2 / T.t) := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
      have hgr := (Traces.opNormLe_iff_sq _ (by positivity)).mp (hgram (rep p.1.1)) (fun j => T0 (rep p.2.1) j * bS j)
      have hpow : (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) ^ 2 = C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar) := by
        rw [mul_pow, ← Real.rpow_natCast (T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
      have hvn_b : Traces.vecNormSq (fun j => T0 (rep p.2.1) j * bS j) ≤ ∑ j, F0 (rep p.2.1) j * ‖b j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => by rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_left (hbS_le j) (sq_nonneg _)
      rw [hpow] at hgr; rw [hsc]
      have h1 := hgr.trans (mul_le_mul_of_nonneg_left hvn_b (by positivity))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hC2 (by norm_num)) h1 (Traces.vecNormSq_nonneg _) (by positivity)).trans_eq (by ring)
    have hZ3 : (Fintype.card ({z // z ∈ Z} × {z // z ∈ Z}) : ℝ) * (Z.card : ℝ) ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
      rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, show (Z.card : ℝ) * (Z.card : ℝ) * (Z.card : ℝ) = (Z.card : ℝ) ^ 3 by ring]
      calc (Z.card : ℝ) ^ 3 ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 3
        _ = C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
            rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
    have hmul : T.t ^ (-9 * Freedman.uPar) * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar) =
        T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hrep_b : ∑ z' : {z // z ∈ Z}, ∑ j : PortIdx T, F0 (rep z'.1) j * ‖b j‖ ^ 2 ≤ S_b :=
      hrep_sum (fun p => ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hfac_nn : 0 ≤ 4 * C_casc ^ 2 * (H.lam ^ 2 / T.t) * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar)) := by positivity
    calc _ ≤ (Fintype.card ({z // z ∈ Z} × {z // z ∈ Z}) : ℝ) * ∑ p : {z // z ∈ Z} × {z // z ∈ Z},
            4 * C_casc ^ 2 * (H.lam ^ 2 / T.t) * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar)) *
              ∑ j, F0 (rep p.2.1) j * ‖b j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hpt p) (Nat.cast_nonneg _)
      _ = ((Fintype.card ({z // z ∈ Z} × {z // z ∈ Z}) : ℝ) * (Z.card : ℝ)) *
            (4 * C_casc ^ 2 * (H.lam ^ 2 / T.t) * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar))) *
            ∑ z' : {z // z ∈ Z}, ∑ j, F0 (rep z'.1) j * ‖b j‖ ^ 2 := by
          rw [Fintype.sum_prod_type]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) * (4 * C_casc ^ 2 * (H.lam ^ 2 / T.t) * (C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar))) * S_b :=
          mul_le_mul (mul_le_mul_of_nonneg_right hZ3 hfac_nn) hrep_b
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (Real.rpow_nonneg ht_pos.le _)) hfac_nn)
      _ = _ := by rw [← hmul]; ring
  have hQ_bd := step_J_var_casc_pt_Q hC_pre hCB hCc hpre ht1 hlam_nn hlam1 hZ_ball hZ_card hrep_site hC_any b bS hbS_le
  have hS_bd : Traces.vecNormSq S_vec ≤ (32 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar)) * S_b := by
    dsimp only [S_vec]
    refine (vecNormSq_sum_le_card_mul_sum (ι := {v // v ∈ V_Z} × {v // v ∈ V_Z}) (Port := PortIdx T)
      (fun p a => (-(MK⁻¹ p.1 p.2)) * K0 a p.1.1 * ∑ j, K0 p.2.1 j * bS j)).trans ?_
    have hpt : ∀ p : {v // v ∈ V_Z} × {v // v ∈ V_Z},
        Traces.vecNormSq (fun a => (-(MK⁻¹ p.1 p.2)) * K0 a p.1.1 * ∑ j, K0 p.2.1 j * bS j) ≤
        4 * (C_H * T.t ^ (1 + Freedman.deltaPar)) * C_row * ∑ j, F0 p.2.1 j * ‖b j‖ ^ 2 := fun p => by
      have hKF : ∀ u v, ‖K0 u v‖ = F0 u v := fun u v => by simp [K0, F0, T0, TrialUpdates.entryK, TrialUpdates.entryF]
      have hsc : Traces.vecNormSq (fun a => (-(MK⁻¹ p.1 p.2)) * K0 a p.1.1 * ∑ j, K0 p.2.1 j * bS j) =
          ‖MK⁻¹ p.1 p.2‖ ^ 2 * (∑ a, F0 a p.1.1 ^ 2) * ‖∑ j, K0 p.2.1 j * bS j‖ ^ 2 := by
        unfold Traces.vecNormSq; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul, norm_mul, norm_neg, mul_pow, mul_pow, hKF]
      have hdot : ‖∑ j, K0 p.2.1 j * bS j‖ ^ 2 ≤ C_row * ∑ j, F0 p.2.1 j * ‖b j‖ ^ 2 := by
        have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun j => K0 p.2.1 j * bS j) 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (F0 p.2.1 j)) (fun j => Real.sqrt (F0 p.2.1 j) * ‖bS j‖)
        have hF_nn : ∀ j, 0 ≤ F0 p.2.1 j := fun j => sq_nonneg _
        have hl : ∑ j, ‖K0 p.2.1 j * bS j‖ = ∑ j, Real.sqrt (F0 p.2.1 j) * (Real.sqrt (F0 p.2.1 j) * ‖bS j‖) :=
          Finset.sum_congr rfl fun j _ => by
            rw [norm_mul, hKF, ← mul_assoc, Real.mul_self_sqrt (hF_nn j)]
        have h1 : ∑ j, Real.sqrt (F0 p.2.1 j) ^ 2 ≤ C_row :=
          (Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hF_nn j)).trans_le (her.2.2.1 p.2.1)
        have h2 : ∑ j, (Real.sqrt (F0 p.2.1 j) * ‖bS j‖) ^ 2 ≤ ∑ j, F0 p.2.1 j * ‖b j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => by rw [mul_pow, Real.sq_sqrt (hF_nn j)]; exact mul_le_mul_of_nonneg_left (hbS_le j) (hF_nn j)
        rw [hl] at htri; exact htri.trans (hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCrow_nn))
      have h4 : ∑ a, F0 a p.1.1 ^ 2 ≤ C_H * T.t ^ (1 + Freedman.deltaPar) := by
        have heq : ∑ a, F0 a p.1.1 ^ 2 = ∑ a, TrialUpdates.entryF (tilePortT T st) p.1.1 a ^ 2 :=
          Finset.sum_congr rfl fun a _ => by dsimp only [F0, TrialUpdates.entryF]; rw [show tilePortT T st a p.1.1 = tilePortT T st p.1.1 a from hTsym p.1.1 a]
        rw [heq]; simpa only [TileConfig.Hscale] using her.2.2.2 p.1.1
      have hinv2 : ‖MK⁻¹ p.1 p.2‖ ^ 2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) (hK_inv p.1 p.2) 2).trans_eq (by norm_num)
      rw [hsc]
      exact (mul_le_mul (mul_le_mul hinv2 h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
        hdot (sq_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hCH_nn (Real.rpow_nonneg ht_pos.le _)))).trans_eq (by ring)
    have hV3 : (Fintype.card ({v // v ∈ V_Z} × {v // v ∈ V_Z}) : ℝ) * (V_Z.card : ℝ) ≤ 8 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
      rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, show (V_Z.card : ℝ) * (V_Z.card : ℝ) * (V_Z.card : ℝ) = (V_Z.card : ℝ) ^ 3 by ring]
      calc (V_Z.card : ℝ) ^ 3 ≤ (2 * C_B * T.t ^ (-3 * Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVZ_card 3
        _ = 8 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 3, ← Real.rpow_mul ht_pos.le]
            push_cast; rw [show (-3 * Freedman.uPar : ℝ) * 3 = -9 * Freedman.uPar by ring]; norm_num
    have hmul : T.t ^ (-9 * Freedman.uPar) * T.t ^ (1 + Freedman.deltaPar) = T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hVZ_b : ∑ v : {v // v ∈ V_Z}, ∑ j : PortIdx T, F0 v.1 j * ‖b j‖ ^ 2 ≤ S_b :=
      hVZ_sum (fun p => ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hfac_nn : 0 ≤ 4 * (C_H * T.t ^ (1 + Freedman.deltaPar)) * C_row := by positivity
    calc _ ≤ (Fintype.card ({v // v ∈ V_Z} × {v // v ∈ V_Z}) : ℝ) * ∑ p : {v // v ∈ V_Z} × {v // v ∈ V_Z},
            4 * (C_H * T.t ^ (1 + Freedman.deltaPar)) * C_row * ∑ j, F0 p.2.1 j * ‖b j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hpt p) (Nat.cast_nonneg _)
      _ = ((Fintype.card ({v // v ∈ V_Z} × {v // v ∈ V_Z}) : ℝ) * (V_Z.card : ℝ)) *
            (4 * (C_H * T.t ^ (1 + Freedman.deltaPar)) * C_row) * ∑ v : {v // v ∈ V_Z}, ∑ j, F0 v.1 j * ‖b j‖ ^ 2 := by
          rw [Fintype.sum_prod_type]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ (8 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) * (4 * (C_H * T.t ^ (1 + Freedman.deltaPar)) * C_row) * S_b :=
          mul_le_mul (mul_le_mul_of_nonneg_right hV3 hfac_nn) hVZ_b
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) (Real.rpow_nonneg ht_pos.le _)) hfac_nn)
      _ = _ := by rw [← hmul]; ring
  linarith

/-- Helper for `step_J_cascade_err_M0`: exact entrywise expansion of `T0 * M0 * T0`. -/
private lemma step_J_cascade_err_M0_TMT {T : TileConfig P H s l} {st : TileExecState P H T}
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z : Finset (Torus3D H.L)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t : ℂ}
    (hrep_site : ∀ z ∈ Z, portSite T (rep z) = z) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st
    let M0 : Matrix (PortIdx T) (PortIdx T) ℂ := fun p q =>
      (if hp : portSite T p ∈ Z then if hq : portSite T q ∈ Z then
        if p = rep (portSite T p) ∧ q = rep (portSite T q) then -2 * C_port ⟨portSite T p, hp⟩ ⟨portSite T q, hq⟩ else 0 else 0 else 0) +
      (if p = p_bit ∧ q = p_bit then 2 * c_t else 0)
    ∀ a b : PortIdx T, (T0 * M0 * T0) a b =
      (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b) +
        2 * c_t * T0 a p_bit * T0 p_bit b := by
  intro p_bit T0 M0 a b
  classical
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun u v h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [hrep_site u.1 u.2, hrep_site v.1 v.2] at hs)
  have h1 : (T0 * M0 * T0) a b = ∑ p, ∑ q, T0 a p * M0 p q * T0 q b := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [h1]
  have hsplit : ∑ p, ∑ q, T0 a p * M0 p q * T0 q b =
      (∑ p, ∑ q, T0 a p * (if hp : portSite T p ∈ Z then if hq : portSite T q ∈ Z then
        if p = rep (portSite T p) ∧ q = rep (portSite T q) then -2 * C_port ⟨portSite T p, hp⟩ ⟨portSite T q, hq⟩ else 0 else 0 else 0) * T0 q b) +
      (∑ p, ∑ q, T0 a p * (if p = p_bit ∧ q = p_bit then 2 * c_t else 0) * T0 q b) := by
    simp_rw [M0, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hsplit]; congr 1
  · rw [Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun z : {z // z ∈ Z} => rep z.1)) (fun p _ hnot =>
      Finset.sum_eq_zero fun q _ => by
        have : (if hp : portSite T p ∈ Z then if hq : portSite T q ∈ Z then
          if p = rep (portSite T p) ∧ q = rep (portSite T q) then -2 * C_port ⟨portSite T p, hp⟩ ⟨portSite T q, hq⟩ else 0 else 0 else 0) = 0 := by
          split_ifs with hp hq h2
          · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨portSite T p, hp⟩, Finset.mem_univ _, h2.1.symm⟩)
          · rfl
          · rfl
          · rfl
        rw [this, mul_zero, zero_mul])]
    rw [Finset.sum_image (fun u _ v _ h => hrep_inj h)]
    refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun z' : {z // z ∈ Z} => rep z'.1)) (fun q _ hnot => by
      have : (if hp : portSite T (rep z.1) ∈ Z then if hq : portSite T q ∈ Z then
        if rep z.1 = rep (portSite T (rep z.1)) ∧ q = rep (portSite T q) then -2 * C_port ⟨portSite T (rep z.1), hp⟩ ⟨portSite T q, hq⟩ else 0 else 0 else 0) = 0 := by
        split_ifs with hp hq h2
        · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨portSite T q, hq⟩, Finset.mem_univ _, h2.2.symm⟩)
        · rfl
        · rfl
        · rfl
      rw [this, mul_zero, zero_mul])]
    rw [Finset.sum_image (fun u _ v _ h => hrep_inj h)]
    refine Finset.sum_congr rfl fun z' _ => ?_
    have hpz : portSite T (rep z.1) ∈ Z := by rw [hrep_site z.1 z.2]; exact z.2
    have hqz : portSite T (rep z'.1) ∈ Z := by rw [hrep_site z'.1 z'.2]; exact z'.2
    rw [dite_eq_left hpz, dite_eq_left hqz, ite_eq_left ⟨by rw [hrep_site z.1 z.2], by rw [hrep_site z'.1 z'.2]⟩]
    have hs1 : (⟨portSite T (rep z.1), hpz⟩ : {z // z ∈ Z}) = z := Subtype.ext (hrep_site z.1 z.2)
    have hs2 : (⟨portSite T (rep z'.1), hqz⟩ : {z // z ∈ Z}) = z' := Subtype.ext (hrep_site z'.1 z'.2)
    rw [hs1, hs2]; ring
  · rw [Finset.sum_eq_single p_bit]
    · rw [Finset.sum_eq_single p_bit]
      · rw [ite_eq_left ⟨rfl, rfl⟩]; ring
      · intro q _ hne; rw [ite_eq_right (fun h => hne h.2), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hne; exact Finset.sum_eq_zero fun q _ => by rw [ite_eq_right (fun h => hne h.1), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Pointwise non-aborted cascade error split part 1 (`M_0` support, row/col bounds, `T*M_0*T`, `R_0` symmetry). -/
private lemma step_J_cascade_err_M0 {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (_hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t invK : ℂ}
    (hxZ : x ∈ Z) (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_x : rep x = bitPortOf T x hx_Q0) (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hG'_sym : preNext.fullGᵀ = preNext.fullG) (hC_sym : ∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    {P_e1 : Prop} (hC_pert : P_e1 → mk = {x} ∧ ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_t‖ ≤ C_casc * (Z.card : ℝ))
    (hK_inv : let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v => TrialUpdates.entryK (tilePortT T st) u.1 v.1
      MK * MK⁻¹ = 1)
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st
    let M0 : Matrix (PortIdx T) (PortIdx T) ℂ := fun p q =>
      (if hp : portSite T p ∈ Z then if hq : portSite T q ∈ Z then
        if p = rep (portSite T p) ∧ q = rep (portSite T q) then -2 * C_port ⟨portSite T p, hp⟩ ⟨portSite T q, hq⟩ else 0 else 0 else 0) +
      (if p = p_bit ∧ q = p_bit then 2 * c_t else 0)
    let R0 : Matrix (PortIdx T) (PortIdx T) ℂ :=
      localJIncrement T st preNext V_Z - singleSlotJMat T st p_bit c_t invK - TrialUpdates.hadamard T0 (T0 * M0 * T0)
    (∀ p q, M0 p q ≠ 0 → ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
      ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0) ∧
    (P_e1 → TrialUpdates.RowSumLe M0 (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) ∧
      TrialUpdates.ColSumLe M0 (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar))) ∧
    (TrialUpdates.RowSumLe M0 (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) ∧
      TrialUpdates.ColSumLe M0 (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t))) ∧
    (∀ a b : PortIdx T, (T0 * M0 * T0) a b =
      (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b) +
        2 * c_t * T0 a p_bit * T0 p_bit b) ∧
    (∀ a b, ‖R0 b a‖ = ‖R0 a b‖) := by
  intro p_bit T0 M0 R0
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have hp_site : portSite T p_bit = x := portSite_bitPortOf T x hx_Q0
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun a b h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [(hrep_VZ a.1 a.2).1, (hrep_VZ b.1 b.2).1] at hs)
  have hM0_sym : M0ᵀ = M0 := by
    ext p q; rw [Matrix.transpose_apply]; dsimp only [M0]; congr 1
    · by_cases hp : portSite T p ∈ Z <;> by_cases hq : portSite T q ∈ Z
      · rw [dite_eq_left hq, dite_eq_left hp, dite_eq_left hp, dite_eq_left hq]
        by_cases h1 : p = rep (portSite T p) ∧ q = rep (portSite T q)
        · rw [ite_eq_left ⟨h1.2, h1.1⟩, ite_eq_left h1, hC_sym]
        · have h2 : ¬(q = rep (portSite T q) ∧ p = rep (portSite T p)) := fun h => h1 ⟨h.2, h.1⟩
          rw [ite_eq_right h2, ite_eq_right h1]
      · simp [hp, hq]
      · simp [hp, hq]
      · simp [hp, hq]
    · by_cases h : p = p_bit ∧ q = p_bit
      · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
      · have h' : ¬(q = p_bit ∧ p = p_bit) := fun x => h ⟨x.2, x.1⟩
        rw [ite_eq_right h', ite_eq_right h]
  have hM0_supp : ∀ p q, M0 p q ≠ 0 → ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
      ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0 := fun p q hne => by
    by_cases hp : portSite T p ∈ Z
    · by_cases hq : portSite T q ∈ Z
      · exact ⟨hZ_ball _ hp, hZ_ball _ hq⟩
      · exfalso; apply hne; dsimp only [M0]; rw [dite_eq_left hp, dite_eq_right hq, zero_add]
        have : q ≠ p_bit := fun h => hq (h ▸ hp_site.symm ▸ hxZ)
        simp [this]
    · exfalso; apply hne; dsimp only [M0]; rw [dite_eq_right hp, zero_add]
      have : p ≠ p_bit := fun h => hp (h ▸ hp_site.symm ▸ hxZ)
      simp [this]
  have hsum_z_eq : ∀ p : PortIdx T, portSite T p ∈ Z → p = rep (portSite T p) →
      ∑ q : PortIdx T, ‖M0 p q‖ = ∑ z' : {z // z ∈ Z}, ‖M0 p (rep z'.1)‖ := fun p hp _ => by
    conv_rhs => rw [← Finset.sum_image (f := fun q => ‖M0 p q‖) (g := fun z' : {z // z ∈ Z} => rep z'.1) (fun a _ b _ h => hrep_inj h)]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hnot => ?_
    have h0 : M0 p q = 0 := by
      dsimp only [M0]; rw [dite_eq_left hp]
      have h1 : (if hq : portSite T q ∈ Z then if p = rep (portSite T p) ∧ q = rep (portSite T q) then -2 * C_port ⟨portSite T p, hp⟩ ⟨portSite T q, hq⟩ else 0 else 0) = 0 := by
        split_ifs with hq h2
        · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨portSite T q, hq⟩, Finset.mem_univ _, h2.2.symm⟩)
        · rfl
        · rfl
      have h2 : q ≠ p_bit := fun h => hnot (Finset.mem_image.mpr ⟨⟨x, hxZ⟩, Finset.mem_univ _, by rw [hrep_x, h]⟩)
      rw [h1, zero_add]; simp [h2]
    rw [h0, norm_zero]
  have hzero_not_rep : ∀ p : PortIdx T, portSite T p ∈ Z → p ≠ rep (portSite T p) → ∀ q, M0 p q = 0 := fun p hp hpr q => by
    dsimp only [M0]; rw [dite_eq_left hp]
    have hp_ne : p ≠ p_bit := fun h => hpr (by rw [h, hp_site, hrep_x])
    by_cases hq : portSite T q ∈ Z
    · rw [dite_eq_left hq, ite_eq_right (fun h => hpr h.1), ite_eq_right (fun h => hp_ne h.1), add_zero]
    · rw [dite_eq_right hq, ite_eq_right (fun h => hp_ne h.1), add_zero]
  have hzero_not_Z : ∀ p : PortIdx T, portSite T p ∉ Z → ∀ q, M0 p q = 0 := fun p hp q => by
    dsimp only [M0]; rw [dite_eq_right hp, zero_add]
    have hp_ne : p ≠ p_bit := fun h => hp (by rw [h, hp_site]; exact hxZ)
    exact ite_eq_right fun h => hp_ne h.1
  have hrow_M0_e1 : P_e1 → TrialUpdates.RowSumLe M0 (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) := fun hpe1 p => by
    obtain ⟨hmk, hcp_e1⟩ := hC_pert hpe1
    by_cases hp : portSite T p ∈ Z
    · by_cases hpr : p = rep (portSite T p)
      · rw [hsum_z_eq p hp hpr]
        by_cases hpx : portSite T p = x
        · have hp_eq : p = p_bit := by rw [hpr, hpx, hrep_x]
          set x0 : {z // z ∈ Z} := ⟨x, hxZ⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
          have hdiag : ‖M0 p (rep x0.1)‖ ≤ 2 * C_casc * (Z.card : ℝ) := by
            have heq : M0 p (rep x0.1) = -2 * (C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_t) := by
              dsimp only [M0, x0]; rw [dite_eq_left hp, dite_eq_left (by rw [(hrep_VZ x hxZ).1]; exact hxZ)]
              have h1 : p = rep (portSite T p) ∧ rep x = rep (portSite T (rep x)) := ⟨hpr, by rw [(hrep_VZ x hxZ).1]⟩
              rw [ite_eq_left h1, ite_eq_left ⟨hp_eq, hrep_x⟩]
              have hsub1 : (⟨portSite T p, hp⟩ : {z // z ∈ Z}) = ⟨x, hxZ⟩ := Subtype.ext hpx
              have hsub2 : (⟨portSite T (rep x), (by rw [(hrep_VZ x hxZ).1]; exact hxZ)⟩ : {z // z ∈ Z}) = ⟨x, hxZ⟩ := Subtype.ext (hrep_VZ x hxZ).1
              rw [hsub1, hsub2]; ring
            rw [heq, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [hcp_e1]
          have hoff : ∑ z' ∈ Finset.univ.erase x0, ‖M0 p (rep z'.1)‖ ≤ 2 * C_casc * (Z.card : ℝ) := by
            calc _ ≤ ∑ _z' ∈ Finset.univ.erase x0, 2 * C_casc := Finset.sum_le_sum fun z' hz' => by
                  have hne : z'.1 ≠ x := fun h => (Finset.mem_erase.mp hz').1 (Subtype.ext h)
                  have hq_ne : rep z'.1 ≠ p_bit := fun h => hne (by rw [← (hrep_VZ z'.1 z'.2).1, h, hp_site])
                  have heq : M0 p (rep z'.1) = -2 * C_port ⟨portSite T p, hp⟩ ⟨portSite T (rep z'.1), by rw [(hrep_VZ z'.1 z'.2).1]; exact z'.2⟩ := by
                    dsimp only [M0]; rw [dite_eq_left hp, dite_eq_left (by rw [(hrep_VZ z'.1 z'.2).1]; exact z'.2),
                      ite_eq_left ⟨hpr, by rw [(hrep_VZ z'.1 z'.2).1]⟩, ite_eq_right (fun h => hq_ne h.2), add_zero]
                  rw [heq, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
                  exact mul_le_mul_of_nonneg_left (hC_unm _ _ (Or.inr (by dsimp only; rw [(hrep_VZ z'.1 z'.2).1, hmk, Finset.mem_singleton]; exact hne))) (by norm_num)
              _ ≤ (Z.card : ℝ) * (2 * C_casc) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by rw [Finset.card_univ, Fintype.card_coe])) (by positivity)
              _ = 2 * C_casc * (Z.card : ℝ) := by ring
          calc _ ≤ 4 * C_casc * (Z.card : ℝ) := by linarith
            _ ≤ 4 * C_casc * (C_B * T.t ^ (-3 * Freedman.uPar)) := mul_le_mul_of_nonneg_left hZ_card (by positivity)
            _ = _ := by ring
        · have hp_ne : p ≠ p_bit := fun h => hpx (by rw [h, hp_site])
          calc ∑ z' : {z // z ∈ Z}, ‖M0 p (rep z'.1)‖ ≤ ∑ _z' : {z // z ∈ Z}, 2 * C_casc := Finset.sum_le_sum fun z' _ => by
                have heq : M0 p (rep z'.1) = -2 * C_port ⟨portSite T p, hp⟩ ⟨portSite T (rep z'.1), by rw [(hrep_VZ z'.1 z'.2).1]; exact z'.2⟩ := by
                  dsimp only [M0]; rw [dite_eq_left hp, dite_eq_left (by rw [(hrep_VZ z'.1 z'.2).1]; exact z'.2),
                    ite_eq_left ⟨hpr, by rw [(hrep_VZ z'.1 z'.2).1]⟩, ite_eq_right (fun h => hp_ne h.1), add_zero]
                rw [heq, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
                exact mul_le_mul_of_nonneg_left (hC_unm _ _ (Or.inl (by rw [hmk, Finset.mem_singleton]; exact hpx))) (by norm_num)
            _ = (Z.card : ℝ) * (2 * C_casc) := by simp [nsmul_eq_mul]
            _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) * (2 * C_casc) := mul_le_mul_of_nonneg_right hZ_card (by positivity)
            _ ≤ 4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar) := by nlinarith [Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar)]
      · simp only [hzero_not_rep p hp hpr, norm_zero, Finset.sum_const_zero]; positivity
    · simp only [hzero_not_Z p hp, norm_zero, Finset.sum_const_zero]; positivity
  have hrow_M0_e2 : TrialUpdates.RowSumLe M0 (2 * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) := fun p => by
    by_cases hp : portSite T p ∈ Z
    · by_cases hpr : p = rep (portSite T p)
      · rw [hsum_z_eq p hp hpr]
        calc ∑ z' : {z // z ∈ Z}, ‖M0 p (rep z'.1)‖
            ≤ ∑ z' : {z // z ∈ Z}, (2 * C_casc * (H.lam / Real.sqrt T.t) + if rep z'.1 = p_bit then 2 * C_cmax * (H.lam / Real.sqrt T.t) else 0) :=
              Finset.sum_le_sum fun z' _ => by
                dsimp only [M0]; rw [dite_eq_left hp, dite_eq_left (by rw [(hrep_VZ z'.1 z'.2).1]; exact z'.2),
                  ite_eq_left ⟨hpr, by rw [(hrep_VZ z'.1 z'.2).1]⟩]
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
                  exact (mul_le_mul_of_nonneg_left (hC_any _ _) (by norm_num)).trans_eq (by ring)
                · split_ifs with h1 h2
                  · rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; exact (mul_le_mul_of_nonneg_left hct (by norm_num)).trans_eq (by ring)
                  · exact absurd h1.2 h2
                  · rw [norm_zero]; positivity
                  · simp
          _ ≤ (Z.card : ℝ) * (2 * C_casc * (H.lam / Real.sqrt T.t)) + 2 * C_cmax * (H.lam / Real.sqrt T.t) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
              refine add_le_add le_rfl ?_
              rw [Finset.sum_eq_single (⟨x, hxZ⟩ : {z // z ∈ Z})]
              · dsimp only; rw [hrep_x, ite_eq_left rfl]
              · intro z' _ hne
                have : rep z'.1 ≠ p_bit := fun h => hne (Subtype.ext (by rw [← (hrep_VZ z'.1 z'.2).1, h, hp_site]))
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) * (2 * C_casc * (H.lam / Real.sqrt T.t)) +
              (C_B * T.t ^ (-3 * Freedman.uPar)) * (2 * C_cmax * (H.lam / Real.sqrt T.t)) := by
              have hge1 : 1 ≤ C_B * T.t ^ (-3 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le hCB (hge1_u 3 (by norm_num))
              exact add_le_add (mul_le_mul_of_nonneg_right hZ_card (by positivity))
                (by nlinarith [show 0 ≤ 2 * C_cmax * (H.lam / Real.sqrt T.t) by positivity])
          _ = _ := by ring
      · simp only [hzero_not_rep p hp hpr, norm_zero, Finset.sum_const_zero]; positivity
    · simp only [hzero_not_Z p hp, norm_zero, Finset.sum_const_zero]; positivity
  have hcol_of_row : ∀ B, TrialUpdates.RowSumLe M0 B → TrialUpdates.ColSumLe M0 B := fun B hR q => by
    have heq : ∑ p, ‖M0 p q‖ = ∑ p, ‖M0 q p‖ := Finset.sum_congr rfl fun p _ => by
      have : M0 p q = M0 q p := by simpa [Matrix.transpose_apply] using congrFun (congrFun hM0_sym q) p
      rw [this]
    rw [heq]; exact hR q
  have hTMT_eq : ∀ a b : PortIdx T, (T0 * M0 * T0) a b =
      (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b) +
        2 * c_t * T0 a p_bit * T0 p_bit b :=
    step_J_cascade_err_M0_TMT hx_Q0 (fun z hz => (hrep_VZ z hz).1)
  have hR0_sym : ∀ a b, ‖R0 b a‖ = ‖R0 a b‖ := fun a b => by
    have h1 := localJIncrement_transpose hpre.hGsym hG'_sym V_Z hK_inv
    have hJba : localJIncrement T st preNext V_Z b a = localJIncrement T st preNext V_Z a b := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun h1 a) b
    have hSba : singleSlotJMat T st p_bit c_t invK b a = singleSlotJMat T st p_bit c_t invK a b := by
      dsimp only [singleSlotJMat]
      by_cases h : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit
      · rw [ite_eq_left ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩, ite_eq_left h]
        have hab := hTsym a b; have hap := hTsym a p_bit; have hpb := hTsym p_bit b
        dsimp only [T0] at hab hap hpb; dsimp only [TrialUpdates.entryK]; rw [hab, hap, hpb]; ring
      · have h' : ¬(0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p_bit ∧ a ≠ p_bit) := fun x => h ⟨x.2.1, x.1, x.2.2.2, x.2.2.1⟩
        rw [ite_eq_right h', ite_eq_right h]
    have hTMT_ba : (T0 * M0 * T0) b a = (T0 * M0 * T0) a b := by
      rw [hTMT_eq b a, hTMT_eq a b]
      have h1 : ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 b (rep z.1) * T0 (rep z'.1) a =
          ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
        rw [hC_sym z z', hTsym b (rep z'.1), hTsym (rep z.1) a]; ring
      rw [h1, hTsym a p_bit, hTsym b p_bit]; ring
    have hHba : TrialUpdates.hadamard T0 (T0 * M0 * T0) b a = TrialUpdates.hadamard T0 (T0 * M0 * T0) a b := by
      change T0 b a * (T0 * M0 * T0) b a = T0 a b * (T0 * M0 * T0) a b
      rw [hTsym a b, hTMT_ba]
    have heq : R0 b a = R0 a b := by dsimp only [R0]; simp only [Matrix.sub_apply, hJba, hSba, hHba]
    rw [heq]
  exact ⟨hM0_supp, fun hmk => ⟨hrow_M0_e1 hmk, hcol_of_row _ (hrow_M0_e1 hmk)⟩, ⟨hrow_M0_e2, hcol_of_row _ hrow_M0_e2⟩, hTMT_eq, hR0_sym⟩

/-- Quadratic difference row-sum helper extracted from `step_J_cascade_err_R0`. -/
private lemma step_J_cascade_err_R0_quad {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t : ℂ}
    (hxZ : x ∈ Z) (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_x : rep x = bitPortOf T x hx_Q0)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    {P_e1 : Prop} (hC_pert : P_e1 → mk = {x} ∧ ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_t‖ ≤ C_casc * (Z.card : ℝ))
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t))
    (a : PortIdx T) (Fa_B Q_bd : ℝ)
    (hFp_le : TrialUpdates.entryF (tilePortT T st) a (bitPortOf T x hx_Q0) ≤ Fa_B)
    (hrep_Fa : ∑ z : {z // z ∈ Z}, TrialUpdates.entryF (tilePortT T st) a (rep z.1) ≤ Fa_B)
    (hQcase :
      let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
      (P_e1 ∧ Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) ∨
      (Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row)) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st
    ∑ b : PortIdx T, ‖(∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
        C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)) -
        c_t ^ 2 * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b‖ ≤ Q_bd * Fa_B := by
  intro p_bit T0
  classical
  let F0 := TrialUpdates.entryF T0
  let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hC_pos : 0 < C_pre := by linarith
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hlate)
  have hFa_nn : 0 ≤ Fa_B := (sq_nonneg _).trans hFp_le
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have ham_sum : ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
      ∑ b : PortIdx T, ‖(T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)‖ ≤
      C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B := by
    have hpt : ∀ z z' v v' : {z // z ∈ Z}, ∑ b : PortIdx T, ‖(T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)‖ ≤
        (1 / 2 : ℝ) * C_row * (F0 a (rep z.1) + F0 a (rep v.1)) := fun z z' v v' => by
      calc _ ≤ ∑ b, (1 / 4 : ℝ) * (F0 a (rep z.1) + F0 a (rep v.1)) * (F0 (rep z'.1) b + F0 (rep v'.1) b) := Finset.sum_le_sum fun b _ => by
            rw [show (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b) =
              T0 a (rep z.1) * T0 (rep z'.1) b * T0 a (rep v.1) * T0 (rep v'.1) b by ring]
            exact TrialUpdates.filled_quad_amgm_majorant _ _ _ _
        _ = (1 / 4 : ℝ) * (F0 a (rep z.1) + F0 a (rep v.1)) * ((∑ b, F0 (rep z'.1) b) + ∑ b, F0 (rep v'.1) b) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (1 / 4 : ℝ) * (F0 a (rep z.1) + F0 a (rep v.1)) * (C_row + C_row) :=
            mul_le_mul_of_nonneg_left (add_le_add (her.2.2.1 _) (her.2.2.1 _))
              (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        _ = _ := by ring
    have hZ3 : (Z.card : ℝ) ^ 3 ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
      calc _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 3
        _ = _ := by rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 3, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
    calc _ ≤ ∑ z : {z // z ∈ Z}, ∑ _z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ _v' : {z // z ∈ Z},
          (1 / 2 : ℝ) * C_row * (F0 a (rep z.1) + F0 a (rep v.1)) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => hpt z z' v v'
      _ = (Z.card : ℝ) ^ 3 * C_row * ∑ z : {z // z ∈ Z}, F0 a (rep z.1) := by
          have hinner : ∀ z : {z // z ∈ Z}, ∑ _z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ _v' : {z // z ∈ Z},
              (1 / 2 : ℝ) * C_row * (F0 a (rep z.1) + F0 a (rep v.1)) =
              (1 / 2 : ℝ) * C_row * ((Z.card : ℝ) ^ 3 * F0 a (rep z.1) + (Z.card : ℝ) ^ 2 * ∑ v : {z // z ∈ Z}, F0 a (rep v.1)) := fun z => by
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_add,
              Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]; ring
          simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      _ ≤ (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) * C_row * Fa_B :=
          mul_le_mul (mul_le_mul_of_nonneg_right hZ3 hCrow_nn) hrep_Fa (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  rcases hQcase with ⟨hpe1, hQ1⟩ | hQ2
  · obtain ⟨hmk, hcp_e1⟩ := hC_pert hpe1
    rw [hQ1]
    set x0 : {z // z ∈ Z} := ⟨x, hxZ⟩
    have hdiff_c : ‖C_port x0 x0 ^ 2 - c_t ^ 2‖ ≤ C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t) := by
      rw [show C_port x0 x0 ^ 2 - c_t ^ 2 = (C_port x0 x0 - c_t) * (C_port x0 x0 + c_t) by ring, norm_mul]
      have h1 : ‖C_port x0 x0 - c_t‖ ≤ C_casc * (C_B * T.t ^ (-3 * Freedman.uPar)) := hcp_e1.trans (mul_le_mul_of_nonneg_left hZ_card (by linarith))
      have h2 : ‖C_port x0 x0 + c_t‖ ≤ (C_casc + C_cmax) * (H.lam / Real.sqrt T.t) :=
        (norm_add_le _ _).trans (by linarith [hC_any x0 x0, hct])
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hoff_c : ∀ z z' v v' : {z // z ∈ Z}, ¬(z = x0 ∧ z' = x0 ∧ v = x0 ∧ v' = x0) →
        ‖C_port z z' * C_port v v'‖ ≤ C_casc ^ 2 * (H.lam / Real.sqrt T.t) := fun z z' v v' hne => by
      rw [norm_mul]
      by_cases h1 : z = x0 ∧ z' = x0
      · have h2 : v.1 ∉ mk ∨ v'.1 ∉ mk := by
          rw [hmk, Finset.mem_singleton, Finset.mem_singleton]
          by_contra h; push Not at h; exact hne ⟨h1.1, h1.2, Subtype.ext h.1, Subtype.ext h.2⟩
        exact (mul_le_mul (hC_any z z') (hC_unm v v' h2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · have h2 : z.1 ∉ mk ∨ z'.1 ∉ mk := by
          rw [hmk, Finset.mem_singleton, Finset.mem_singleton]
          by_contra h; push Not at h; exact h1 ⟨Subtype.ext h.1, Subtype.ext h.2⟩
        exact (mul_le_mul (hC_unm z z' h2) (hC_any v v') (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hpt_b : ∀ b, ‖(∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
          C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)) -
          c_t ^ 2 * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b‖ ≤
        ‖C_port x0 x0 ^ 2 - c_t ^ 2‖ * F0 a p_bit * F0 p_bit b +
        (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
          ‖(T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)‖ := fun b => by
      let g : (({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z})) → ℂ := fun p =>
        C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2 * (T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) * (T0 (rep p.1.2.1) b * T0 (rep p.2.2.1) b)
      set p0 := ((x0, x0), (x0, x0))
      have hsum_eq : (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
            C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)) -
            c_t ^ 2 * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b =
          (C_port x0 x0 ^ 2 - c_t ^ 2) * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b +
          ∑ p ∈ Finset.univ.erase p0, g p := by
        have hflat : ∑ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}), g p =
            ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
              C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b) := by
          simp only [g, Fintype.sum_prod_type]
        rw [← hflat, ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ p0)]
        have hp0_eq : g p0 = C_port x0 x0 ^ 2 * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b := by
          dsimp only [g, p0, x0, TrialUpdates.entryK]; rw [hrep_x]; ring
        rw [hp0_eq]; ring
      rw [hsum_eq]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, show ‖TrialUpdates.entryK T0 a p_bit‖ = F0 a p_bit by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF],
          show ‖TrialUpdates.entryK T0 p_bit b‖ = F0 p_bit b by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF]]
      · refine (norm_sum_le _ _).trans ?_
        calc ∑ p ∈ Finset.univ.erase p0, ‖g p‖
            ≤ ∑ p ∈ Finset.univ.erase p0, (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * ‖(T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) * (T0 (rep p.1.2.1) b * T0 (rep p.2.2.1) b)‖ :=
              Finset.sum_le_sum fun p hp => by
                have hne : ¬(p.1.1 = x0 ∧ p.1.2 = x0 ∧ p.2.1 = x0 ∧ p.2.2 = x0) := fun h =>
                  (Finset.mem_erase.mp hp).1 (Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2))
                dsimp only [g]; rw [mul_assoc (C_port p.1.1 p.1.2 * C_port p.2.1 p.2.2), norm_mul]
                exact mul_le_mul_of_nonneg_right (hoff_c _ _ _ _ hne) (norm_nonneg _)
          _ ≤ ∑ p : ({z // z ∈ Z} × {z // z ∈ Z}) × ({z // z ∈ Z} × {z // z ∈ Z}),
                (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * ‖(T0 a (rep p.1.1.1) * T0 a (rep p.2.1.1)) * (T0 (rep p.1.2.1) b * T0 (rep p.2.2.1) b)‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
          _ = _ := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum]
    calc _ ≤ ∑ b, (‖C_port x0 x0 ^ 2 - c_t ^ 2‖ * F0 a p_bit * F0 p_bit b +
          (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
            ‖(T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)‖) := Finset.sum_le_sum fun b _ => hpt_b b
      _ = ‖C_port x0 x0 ^ 2 - c_t ^ 2‖ * F0 a p_bit * (∑ b, F0 p_bit b) +
          (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
            ∑ b, ‖(T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)‖ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; congr 1; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.sum_comm]
      _ ≤ (C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) * Fa_B * C_row +
          (C_casc ^ 2 * (H.lam / Real.sqrt T.t)) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B) :=
          add_le_add (mul_le_mul (mul_le_mul hdiff_c hFp_le (sq_nonneg _) (by positivity)) (her.2.2.1 p_bit) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left ham_sum (by positivity))
      _ ≤ 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B := by
          have htu : T.t ^ (-3 * Freedman.uPar) ≤ T.t ^ (-9 * Freedman.uPar) := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.uPar; norm_num)
          have h1 : C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) ≤ (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
            have hB3 : C_B ≤ C_B ^ 3 := (pow_one C_B).symm.trans_le (pow_le_pow_right₀ hCB (by norm_num : 1 ≤ 3))
            have hcc : C_casc * (C_casc + C_cmax) ≤ (C_casc + C_cmax) ^ 2 := by
              rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            gcongr
          have h2 : C_casc ^ 2 ≤ (C_casc + C_cmax) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          have h1' := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (H.lam / Real.sqrt T.t) * C_row * Fa_B)
          have h2' := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B)
          have hnn : 0 ≤ (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B := by positivity
          linarith [show C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * Fa_B * C_row =
              C_casc * (C_casc + C_cmax) * C_B * T.t ^ (-3 * Freedman.uPar) * ((H.lam / Real.sqrt T.t) * C_row * Fa_B) by ring,
            show C_casc ^ 2 * (H.lam / Real.sqrt T.t) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B) =
              C_casc ^ 2 * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B) by ring,
            show (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * ((H.lam / Real.sqrt T.t) * C_row * Fa_B) =
              (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B by ring,
            show (C_casc + C_cmax) ^ 2 * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B) =
              (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row * Fa_B by ring]
  · rw [hQ2]
    have hpt_b : ∀ b, ‖(∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
          C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)) -
          c_t ^ 2 * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b‖ ≤
        (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
          ‖(T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)‖) +
        (C_cmax ^ 2 * (H.lam ^ 2 / T.t)) * F0 a p_bit * F0 p_bit b := fun b => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))).trans ?_
        simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ =>
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => ?_
        rw [mul_assoc (C_port z z' * C_port v v'), norm_mul, norm_mul]
        have hcc : ‖C_port z z'‖ * ‖C_port v v'‖ ≤ C_casc ^ 2 * (H.lam ^ 2 / T.t) := by
          calc _ ≤ (C_casc * (H.lam / Real.sqrt T.t)) * (C_casc * (H.lam / Real.sqrt T.t)) := mul_le_mul (hC_any _ _) (hC_any _ _) (norm_nonneg _) (by positivity)
            _ = _ := by rw [mul_mul_mul_comm, ← sq, div_mul_div_comm, ← sq, Real.mul_self_sqrt ht_pos.le]
        exact mul_le_mul_of_nonneg_right hcc (norm_nonneg _)
      · rw [norm_mul, norm_mul, norm_pow, show ‖TrialUpdates.entryK T0 a p_bit‖ = F0 a p_bit by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF],
          show ‖TrialUpdates.entryK T0 p_bit b‖ = F0 p_bit b by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF]]
        have hct2 : ‖c_t‖ ^ 2 ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) := by
          calc _ ≤ (C_cmax * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hct 2
            _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hct2 (sq_nonneg _)) (sq_nonneg _)
    calc _ ≤ (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
            ∑ b, ‖(T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)‖) +
          (C_cmax ^ 2 * (H.lam ^ 2 / T.t)) * F0 a p_bit * (∑ b, F0 p_bit b) := by
          refine (Finset.sum_le_sum fun b _ => hpt_b b).trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; congr 1; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.sum_comm]
      _ ≤ (C_casc ^ 2 * (H.lam ^ 2 / T.t)) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B) +
          (C_cmax ^ 2 * (H.lam ^ 2 / T.t)) * Fa_B * C_row :=
          add_le_add (mul_le_mul_of_nonneg_left ham_sum (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hFp_le (by positivity)) (her.2.2.1 p_bit) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ ≤ 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B := by
          have hge : 1 ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 9 (by norm_num))
          have h1 : C_casc ^ 2 + C_cmax ^ 2 ≤ (C_casc + C_cmax) ^ 2 := by
            have : 0 ≤ 2 * C_casc * C_cmax := by positivity
            linarith [show (C_casc + C_cmax) ^ 2 = C_casc ^ 2 + C_cmax ^ 2 + 2 * C_casc * C_cmax by ring]
          have h1' := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) * C_row * Fa_B)
          have h2' := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B)
          have hnn : 0 ≤ (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B := by positivity
          linarith [show C_cmax ^ 2 * (H.lam ^ 2 / T.t) * Fa_B * C_row = C_cmax ^ 2 * (H.lam ^ 2 / T.t) * C_row * Fa_B * 1 by ring,
            show C_cmax ^ 2 * (H.lam ^ 2 / T.t) * C_row * Fa_B * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar)) +
                C_casc ^ 2 * (H.lam ^ 2 / T.t) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * C_row * Fa_B) =
              (C_casc ^ 2 + C_cmax ^ 2) * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B) by ring,
            show (C_casc + C_cmax) ^ 2 * (C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B) =
              (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * Fa_B by ring]

/-- `a ∈ V_Z` row-sum helper extracted from `step_J_cascade_err_R0`. -/
private lemma step_J_cascade_err_R0_aIn {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t invK : ℂ}
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) (hinvK : ‖invK‖ ≤ 2)
    (M0 : Matrix (PortIdx T) (PortIdx T) ℂ)
    (hTMT_eq : ∀ a b : PortIdx T, (tilePortT T st * M0 * tilePortT T st) a b =
      (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) +
        2 * c_t * tilePortT T st a (bitPortOf T x hx_Q0) * tilePortT T st (bitPortOf T x hx_Q0) b)
    (a : PortIdx T) (ha0 : 0 < tilePortMass2 T st a) (haV : a ∈ V_Z)
    (Fa_B Q_bd : ℝ) (hQnn : 0 ≤ Q_bd)
    (hFp_le : TrialUpdates.entryF (tilePortT T st) a (bitPortOf T x hx_Q0) ≤ Fa_B) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let R0 : Matrix (PortIdx T) (PortIdx T) ℂ :=
      localJIncrement T st preNext V_Z - singleSlotJMat T st p_bit c_t invK - TrialUpdates.hadamard T0 (T0 * M0 * T0)
    ∑ b : PortIdx T, ‖R0 a b‖ ≤
      (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
        (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) +
      (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
        (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
        Q_bd + (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B := by
  intro p_bit T0 C_row R0
  classical
  let F0 := TrialUpdates.entryF T0
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hlate)
  have hlam_sq_ge_t : 1 ≤ H.lam ^ 2 / T.t := by
    rw [one_le_div ht_pos]; exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar; norm_num) |>.trans_eq' (Real.rpow_one T.t)).trans (tile_isLate_t_div_lamSq hlate).1
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hFa_nn : 0 ≤ Fa_B := (sq_nonneg _).trans hFp_le
  have hT_pt : ∀ u v, ‖T0 u v‖ ≤ C_pre * Real.sqrt T.t := fun u v => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 u v))]
    exact (Real.sqrt_le_sqrt (her.1 u v)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hCT_le : ∀ z z' : {z // z ∈ Z}, ∀ u v : PortIdx T, ‖C_port z z'‖ * ‖T0 u v‖ ≤ C_casc * C_pre := fun z z' u v => by
    calc ‖C_port z z'‖ * ‖T0 u v‖ ≤ (C_casc * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) :=
          mul_le_mul (hC_any z z') (hT_pt u v) (norm_nonneg _) (by positivity)
      _ = C_casc * C_pre * H.lam := by field_simp [hsqt.ne']
      _ ≤ C_casc * C_pre * 1 := mul_le_mul_of_nonneg_left hlam1 (by positivity)
      _ = C_casc * C_pre := mul_one _
  have hct_T : ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ C_cmax * C_pre := by
    calc ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ (C_cmax * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) :=
          mul_le_mul hct (hT_pt _ _) (norm_nonneg _) (by positivity)
      _ = C_cmax * C_pre * H.lam := by field_simp [hsqt.ne']
      _ ≤ C_cmax * C_pre := (mul_le_mul_of_nonneg_left hlam1 (by positivity)).trans_eq (mul_one _)
  have hct2_inv : ‖c_t ^ 2 - invK‖ ≤ (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) := by
    have h1 : ‖c_t‖ ^ 2 ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) := by
      calc ‖c_t‖ ^ 2 ≤ (C_cmax * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hct 2
        _ = C_cmax ^ 2 * (H.lam ^ 2 / T.t) := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
    have h1' : ‖c_t ^ 2‖ ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) := by rw [norm_pow]; exact h1
    have h2 := (norm_sub_le (c_t ^ 2) invK).trans (add_le_add h1' hinvK)
    nlinarith
  have hcs_row : ∀ u : PortIdx T, ∑ b, ‖T0 a b‖ * ‖T0 u b‖ ≤ C_row := fun u => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖T0 a b‖) (fun b => ‖T0 u b‖)
    exact le_of_sq_le_sq (hcs.trans (by rw [sq]; exact mul_le_mul (her.2.2.1 a) (her.2.2.1 u) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCrow_nn)) hCrow_nn
  have hmul_sum_T : ∀ b, T0 a b * (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b) =
      -(2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a b * T0 a (rep z.1) * T0 (rep z'.1) b) := fun b => by
    rw [show T0 a b * (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b) =
        -(2 * (T0 a b * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)) by ring]
    congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z' _ => by ring
  have hent : ∀ b, ‖R0 a b‖ ≤
      (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, 2 * (C_casc * C_pre) * (‖T0 a b‖ * ‖T0 (rep z'.1) b‖)) +
      (if a = p_bit then 2 * (C_cmax * C_pre) * F0 a b else if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) +
      ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 p_bit b) := fun b => by
    have hJ0 : localJIncrement T st preNext V_Z a b = 0 := by unfold localJIncrement; simp [haV]
    have hR_eq : R0 a b = (2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a b * T0 a (rep z.1) * T0 (rep z'.1) b) -
        (if a = p_bit ∨ b = p_bit then 2 * c_t * T0 a b * T0 a p_bit * T0 p_bit b else 0) -
        (if 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit then (c_t ^ 2 - invK) * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b else 0) := by
      dsimp only [R0]; rw [Matrix.sub_apply, Matrix.sub_apply]
      dsimp only [singleSlotJMat, TrialUpdates.hadamard]; rw [hJ0, hTMT_eq a b, mul_add, hmul_sum_T b]
      by_cases hb0 : 0 < tilePortMass2 T st b
      · by_cases habp : a = p_bit ∨ b = p_bit
        · have hne : ¬(a ≠ p_bit ∧ b ≠ p_bit) := by tauto
          rw [ite_eq_right (fun h => hne h.2.2), ite_eq_left habp, ite_eq_right (fun h => hne h.2)]; ring
        · push Not at habp
          rw [ite_eq_left ⟨ha0, hb0, habp.1, habp.2⟩, ite_eq_right (by tauto), ite_eq_left ⟨hb0, habp.1, habp.2⟩]; ring
      · have hb_eq : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1
        have hTb : ∀ u, T0 u b = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inr hb_eq)
        simp [hb0, hTb]
    rw [hR_eq]
    have h1 : ‖2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a b * T0 a (rep z.1) * T0 (rep z'.1) b‖ ≤
        ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, 2 * (C_casc * C_pre) * (‖T0 a b‖ * ‖T0 (rep z'.1) b‖) := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)) (by norm_num)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z' _ => ?_
      rw [norm_mul, norm_mul, norm_mul]
      have := mul_le_mul_of_nonneg_right (hCT_le z z' a (rep z.1)) (mul_nonneg (norm_nonneg (T0 a b)) (norm_nonneg (T0 (rep z'.1) b)))
      linarith
    have h2 : ‖if a = p_bit ∨ b = p_bit then 2 * c_t * T0 a b * T0 a p_bit * T0 p_bit b else 0‖ ≤
        if a = p_bit then 2 * (C_cmax * C_pre) * F0 a b else if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0 := by
      by_cases hap : a = p_bit
      · rw [hap, ite_eq_left (Or.inl rfl), ite_eq_left rfl, norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        calc 2 * ‖c_t‖ * ‖T0 p_bit b‖ * ‖T0 p_bit p_bit‖ * ‖T0 p_bit b‖ = 2 * (‖c_t‖ * ‖T0 p_bit p_bit‖) * F0 p_bit b := by unfold F0 TrialUpdates.entryF; ring
          _ ≤ 2 * (C_cmax * C_pre) * F0 p_bit b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hct_T (by norm_num)) (sq_nonneg _)
      · by_cases hbp : b = p_bit
        · rw [hbp, ite_eq_left (Or.inr rfl), ite_eq_right hap, ite_eq_left rfl, norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          calc 2 * ‖c_t‖ * ‖T0 a p_bit‖ * ‖T0 a p_bit‖ * ‖T0 p_bit p_bit‖ = 2 * (‖c_t‖ * ‖T0 p_bit p_bit‖) * F0 a p_bit := by unfold F0 TrialUpdates.entryF; ring
            _ ≤ 2 * (C_cmax * C_pre) * F0 a p_bit := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hct_T (by norm_num)) (sq_nonneg _)
        · rw [ite_eq_right (by tauto), ite_eq_right hap, ite_eq_right hbp, norm_zero]
    have h3 : ‖if 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit then (c_t ^ 2 - invK) * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b else 0‖ ≤
        (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 p_bit b := by
      split_ifs
      · rw [norm_mul, norm_mul, show ‖TrialUpdates.entryK T0 a p_bit‖ = F0 a p_bit by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF],
          show ‖TrialUpdates.entryK T0 p_bit b‖ = F0 p_bit b by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF]]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hct2_inv (her.1 a p_bit) (sq_nonneg _) (by positivity)) (sq_nonneg _)
      · rw [norm_zero]; exact mul_nonneg (by positivity) (sq_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
  have hs1 : ∑ b, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, 2 * (C_casc * C_pre) * (‖T0 a b‖ * ‖T0 (rep z'.1) b‖) ≤
      2 * C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row := by
    rw [Finset.sum_comm]; trans ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, 2 * (C_casc * C_pre) * ∑ b, ‖T0 a b‖ * ‖T0 (rep z'.1) b‖
    · refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_); rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z' _ => (Finset.mul_sum _ _ _).symm
    · calc _ ≤ ∑ _z : {z // z ∈ Z}, ∑ _z' : {z // z ∈ Z}, 2 * (C_casc * C_pre) * C_row :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (hcs_row (rep z'.1)) (by positivity)
        _ = (Z.card : ℝ) ^ 2 * (2 * (C_casc * C_pre) * C_row) := by simp [nsmul_eq_mul, sq]; ring
        _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 * (2 * (C_casc * C_pre) * C_row) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2) (by positivity)
        _ = 2 * C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row := by
            rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 2, ← Real.rpow_mul ht_pos.le]
            push_cast; rw [show (-3 * Freedman.uPar : ℝ) * 2 = -6 * Freedman.uPar by ring]; ring
  have hs2 : ∑ b, (if a = p_bit then 2 * (C_cmax * C_pre) * F0 a b else if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) ≤
      2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row + 2 * C_cmax * C_pre * Fa_B := by
    by_cases hap : a = p_bit
    · simp only [hap, ↓reduceIte, ← Finset.mul_sum]
      have hge : 1 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 6 (by norm_num))
      have h1 := mul_le_mul_of_nonneg_left (her.2.2.1 p_bit) (by positivity : 0 ≤ 2 * (C_cmax * C_pre))
      have h2 := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 2 * C_cmax * C_pre * C_row)
      have h3 : 0 ≤ 2 * C_cmax * C_pre * Fa_B := by positivity
      linarith [show 2 * (C_cmax * C_pre) * C_row = 2 * C_cmax * C_pre * C_row by ring]
    · simp only [hap, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      have h1 := mul_le_mul_of_nonneg_left hFp_le (by positivity : 0 ≤ 2 * (C_cmax * C_pre))
      have h2 : 0 ≤ 2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row := by positivity
      linarith [show 2 * (C_cmax * C_pre) * Fa_B = 2 * C_cmax * C_pre * Fa_B by ring]
  have hs3 : ∑ b, (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 p_bit b ≤
      (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row := by
    rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (her.2.2.1 p_bit) (by positivity)).trans_eq (by ring)
  have htot : ∑ b, ‖R0 a b‖ ≤
      (2 * C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row) +
      (2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row + 2 * C_cmax * C_pre * Fa_B) +
      ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row) := by
    refine (Finset.sum_le_sum fun b _ => hent b).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact add_le_add (add_le_add hs1 hs2) hs3
  have hge2 : 2 * C_cmax * C_pre ≤ 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
    have h1 : 1 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 6 (by norm_num))
    have h2 : 2 * C_cmax * C_pre ≤ 4 * (C_casc + C_cmax) * C_pre := mul_le_mul_of_nonneg_right (by linarith) hC_pos.le
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (C_casc + C_cmax) * C_pre)
    linarith
  have hrest_nn : 0 ≤ ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
      Q_bd + (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B := by positivity
  have h1' := mul_le_mul_of_nonneg_right hge2 hFa_nn
  have h2' : 0 ≤ 2 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row := by positivity
  linarith [show 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row =
    2 * C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
    2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
    2 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row by ring,
    show (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
      (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
      Q_bd + (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B =
    4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B +
    ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
      Q_bd + (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B by ring]

/-- Pointwise non-aborted cascade error split part 2 (`R_0` row-sum bounds on `P_e1` and general). -/
private lemma step_J_cascade_err_R0 {C_pre A_pass C_B C_casc C_cmax : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc) (hCm : 1 ≤ C_cmax)
    {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)} {V_Z : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ} {c_t invK : ℂ}
    (hxZ : x ∈ Z) (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_iff : ∀ u : PortIdx T, u ∈ V_Z ↔ portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u)
    (hrep_x : rep x = bitPortOf T x hx_Q0) (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hsurv_iff : ∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z))
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    {P_e1 : Prop} (hC_pert : P_e1 → mk = {x} ∧ ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_t‖ ≤ C_casc * (Z.card : ℝ))
    (hK_inv : ∀ a b : {v // v ∈ V_Z}, ‖((1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1)⁻¹) a b‖ ≤ 2)
    (hct : ‖c_t‖ ≤ C_cmax * (H.lam / Real.sqrt T.t)) (hinvK : ‖invK‖ ≤ 2)
    (M0 : Matrix (PortIdx T) (PortIdx T) ℂ)
    (hTMT_eq : ∀ a b : PortIdx T, (tilePortT T st * M0 * tilePortT T st) a b =
      (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) +
        2 * c_t * tilePortT T st a (bitPortOf T x hx_Q0) * tilePortT T st (bitPortOf T x hx_Q0) b) :
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st; let F0 := TrialUpdates.entryF T0
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    let R0 : Matrix (PortIdx T) (PortIdx T) ℂ :=
      localJIncrement T st preNext V_Z - singleSlotJMat T st p_bit c_t invK - TrialUpdates.hadamard T0 (T0 * M0 * T0)
    ∀ a : PortIdx T, (P_e1 →
      ∑ b : PortIdx T, ‖R0 a b‖ ≤
        (if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
        (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row +
          (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p) ∧
      (∑ b : PortIdx T, ‖R0 a b‖ ≤
        (if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
        (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row +
          (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p) := by
  intro p_bit T0 F0 C_row B_x R0
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have hlam_sq_ge_t : 1 ≤ H.lam ^ 2 / T.t := by
    rw [one_le_div ht_pos]; exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar; norm_num) |>.trans_eq' (Real.rpow_one T.t)).trans (tile_isLate_t_div_lamSq hlate).1
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hT_pt : ∀ a b, ‖T0 a b‖ ≤ C_pre * Real.sqrt T.t := fun a b => by
    rw [← Real.sqrt_sq (norm_nonneg (T0 a b))]
    exact (Real.sqrt_le_sqrt (her.1 a b)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le])
  have hp_site : portSite T p_bit = x := portSite_bitPortOf T x hx_Q0
  have hp_VZ : p_bit ∈ V_Z := by dsimp only [p_bit]; rw [← hrep_x]; exact (hrep_VZ x hxZ).2
  have hp_Bx : p_bit ∈ B_x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp_site]; exact hZ_ball x hxZ⟩
  have hVZ_Bx : ∀ u ∈ V_Z, u ∈ B_x := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_ball _ ((hVZ_iff u).mp hu).1⟩
  have hrep_Bx : ∀ z ∈ Z, rep z ∈ B_x := fun z hz => hVZ_Bx (rep z) (hrep_VZ z hz).2
  have hrep_inj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun a b h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [(hrep_VZ a.1 a.2).1, (hrep_VZ b.1 b.2).1] at hs)
  have hsurv_drop : ∀ u : PortIdx T, 0 < tilePortMass2 T st u → (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z ↔ u ∉ V_Z) := fun u hu => by
    rw [hsurv_iff u]; constructor
    · rintro ⟨_, hS⟩ hV; exact (Finset.mem_sdiff.mp hS).2 ((hVZ_iff u).mp hV).1
    · intro hV; refine ⟨hu, Finset.mem_sdiff.mpr ⟨(tilePrestate_portP_bounds hpre u).2.2.2.2 hu |>.2, fun hZ => hV ((hVZ_iff u).mpr ⟨hZ, hu⟩)⟩⟩
  have hrep_sum : ∀ g : PortIdx T → ℝ, (∀ p, 0 ≤ g p) → ∑ z : {z // z ∈ Z}, g (rep z.1) ≤ ∑ p ∈ B_x, g p := fun g hg => by
    rw [← Finset.sum_image (g := fun z : {z // z ∈ Z} => rep z.1) (fun a _ b _ h => hrep_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp; exact hrep_Bx z.1 z.2) (fun _ _ _ => hg _)
  have hVZ_sum : ∀ g : PortIdx T → ℝ, (∀ p, 0 ≤ g p) → ∑ u : {v // v ∈ V_Z}, g u.1 ≤ ∑ p ∈ B_x, g p := fun g hg => by
    rw [Finset.sum_coe_sort V_Z g]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => hVZ_Bx p hp) (fun _ _ _ => hg _)
  have hR_bound : ∀ (a : PortIdx T) (Q_bd : ℝ), (0 ≤ Q_bd) →
      (P_e1 ∧ Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row) ∨
      (Q_bd = 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row) →
      ∑ b : PortIdx T, ‖R0 a b‖ ≤
        (if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
        (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          Q_bd + (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, F0 a p := by
    intro a Q_bd hQnn hQcase
    set Fa_B := ∑ p ∈ B_x, F0 a p
    have hFa_nn : 0 ≤ Fa_B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hFp_le : F0 a p_bit ≤ Fa_B := Finset.single_le_sum (f := fun p => F0 a p) (fun _ _ => sq_nonneg _) hp_Bx
    have hCT_le : ∀ z z' : {z // z ∈ Z} , ∀ u v : PortIdx T, ‖C_port z z'‖ * ‖T0 u v‖ ≤ C_casc * C_pre := fun z z' u v => by
      calc ‖C_port z z'‖ * ‖T0 u v‖ ≤ (C_casc * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) :=
            mul_le_mul (hC_any z z') (hT_pt u v) (norm_nonneg _) (by positivity)
        _ = C_casc * C_pre * H.lam := by field_simp [hsqt.ne']
        _ ≤ C_casc * C_pre * 1 := mul_le_mul_of_nonneg_left hlam1 (by positivity)
        _ = C_casc * C_pre := mul_one _
    have hct_T : ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ C_cmax * C_pre := by
      calc ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ (C_cmax * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) :=
            mul_le_mul hct (hT_pt _ _) (norm_nonneg _) (by positivity)
        _ = C_cmax * C_pre * H.lam := by field_simp [hsqt.ne']
        _ ≤ C_cmax * C_pre := (mul_le_mul_of_nonneg_left hlam1 (by positivity)).trans_eq (mul_one _)
    have hct2_inv : ‖c_t ^ 2 - invK‖ ≤ (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) := by
      have h1 : ‖c_t‖ ^ 2 ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) := by
        calc ‖c_t‖ ^ 2 ≤ (C_cmax * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hct 2
          _ = C_cmax ^ 2 * (H.lam ^ 2 / T.t) := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
      have h1' : ‖c_t ^ 2‖ ≤ C_cmax ^ 2 * (H.lam ^ 2 / T.t) := by rw [norm_pow]; exact h1
      have h2 := (norm_sub_le (c_t ^ 2) invK).trans (add_le_add h1' hinvK)
      nlinarith
    have hmul_sum_T : ∀ b, T0 a b * (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b) =
        -(2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a b * T0 a (rep z.1) * T0 (rep z'.1) b) := fun b => by
      rw [show T0 a b * (-2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b) =
          -(2 * (T0 a b * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a (rep z.1) * T0 (rep z'.1) b)) by ring]
      congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z' _ => by ring
    by_cases ha0 : 0 < tilePortMass2 T st a
    · by_cases haV : a ∈ V_Z
      · rw [ite_eq_left (hVZ_Bx a haV)]
        exact step_J_cascade_err_R0_aIn hC_pre hCB hCc hCm hpre ht1 hlam1 hlate hx_Q0 hZ_card hC_any hct hinvK M0 hTMT_eq a ha0 haV Fa_B Q_bd hQnn hFp_le
      · -- `a ∉ V_Z` (so `a ≠ p_bit`!)
        have hap : a ≠ p_bit := fun h => haV (h ▸ hp_VZ)
        have haS : 0 < tilePortMass2 T preNext a ∧ a ∉ V_Z := (hsurv_drop a ha0).mpr haV
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ V_Z)]
        have hV_part : ∑ b ∈ Finset.univ.filter (fun b => b ∈ V_Z), ‖R0 a b‖ ≤
            (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
              (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar))) * Fa_B := by
          have hent : ∀ b ∈ V_Z, ‖R0 a b‖ ≤
              (∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_casc * C_pre) * (F0 a b + F0 a (rep z.1))) +
              (if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) +
              ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 a p_bit) := fun b hbV => by
            have hJ0 : localJIncrement T st preNext V_Z a b = 0 := by unfold localJIncrement; simp [hbV]
            have hR_eq : R0 a b = (2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a b * T0 a (rep z.1) * T0 (rep z'.1) b) -
                (if b = p_bit then 2 * c_t * T0 a b * T0 a p_bit * T0 p_bit b else 0) -
                (if 0 < tilePortMass2 T st b ∧ b ≠ p_bit then (c_t ^ 2 - invK) * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b else 0) := by
              dsimp only [R0]; rw [Matrix.sub_apply, Matrix.sub_apply]
              dsimp only [singleSlotJMat, TrialUpdates.hadamard]; rw [hJ0, hTMT_eq a b, mul_add, hmul_sum_T b]
              by_cases hb0 : 0 < tilePortMass2 T st b
              · by_cases hbp : b = p_bit
                · rw [hbp, ite_eq_right (fun h => h.2.2.2 rfl), ite_eq_left rfl, ite_eq_right (fun h => h.2 rfl)]; ring
                · rw [ite_eq_left ⟨ha0, hb0, hap, hbp⟩, ite_eq_right hbp, ite_eq_left ⟨hb0, hbp⟩]; ring
              · have hb_eq : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1
                have hTb : ∀ u, T0 u b = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inr hb_eq)
                simp [hb0, hTb]
            rw [hR_eq]
            have h1 : ‖2 * ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * T0 a b * T0 a (rep z.1) * T0 (rep z'.1) b‖ ≤
                ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_casc * C_pre) * (F0 a b + F0 a (rep z.1)) := by
              rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
              refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)) (by norm_num)).trans ?_
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_; rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun z' _ => ?_
              rw [norm_mul, norm_mul, norm_mul]
              have ham : 2 * (‖T0 a b‖ * ‖T0 a (rep z.1)‖) ≤ F0 a b + F0 a (rep z.1) := by unfold F0 TrialUpdates.entryF; nlinarith [sq_nonneg (‖T0 a b‖ - ‖T0 a (rep z.1)‖)]
              have := mul_le_mul (hCT_le z z' (rep z'.1) b) ham (by positivity) (by positivity); linarith
            have h2 : ‖if b = p_bit then 2 * c_t * T0 a b * T0 a p_bit * T0 p_bit b else 0‖ ≤
                if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0 := by
              split_ifs with hbp
              · rw [hbp, norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
                calc 2 * ‖c_t‖ * ‖T0 a p_bit‖ * ‖T0 a p_bit‖ * ‖T0 p_bit p_bit‖ = 2 * (‖c_t‖ * ‖T0 p_bit p_bit‖) * F0 a p_bit := by unfold F0 TrialUpdates.entryF; ring
                  _ ≤ 2 * (C_cmax * C_pre) * F0 a p_bit := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hct_T (by norm_num)) (sq_nonneg _)
              · simp
            have h3 : ‖if 0 < tilePortMass2 T st b ∧ b ≠ p_bit then (c_t ^ 2 - invK) * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b else 0‖ ≤
                (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 a p_bit := by
              split_ifs
              · rw [norm_mul, norm_mul, show ‖TrialUpdates.entryK T0 a p_bit‖ = F0 a p_bit by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF],
                  show ‖TrialUpdates.entryK T0 p_bit b‖ = F0 p_bit b by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF], mul_assoc]
                have hFa : 0 ≤ F0 a p_bit := sq_nonneg ‖T0 a p_bit‖
                have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (her.1 p_bit b) hFa) (norm_nonneg (c_t ^ 2 - invK))
                have h2 := mul_le_mul_of_nonneg_right hct2_inv (mul_nonneg hFa (mul_nonneg (sq_nonneg C_pre) ht_pos.le))
                exact (h1.trans h2).trans_eq (by ring)
              · rw [norm_zero]; exact mul_nonneg (by positivity) (sq_nonneg _)
            exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
          have hfilt_eq : Finset.univ.filter (fun b : PortIdx T => b ∈ V_Z) = V_Z := by ext b; simp
          rw [hfilt_eq]
          refine (Finset.sum_le_sum fun b hb => hent b hb).trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hs1 : ∑ b ∈ V_Z, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_casc * C_pre) * (F0 a b + F0 a (rep z.1)) ≤
              3 * C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B := by
            have heq : ∑ b ∈ V_Z, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_casc * C_pre) * (F0 a b + F0 a (rep z.1)) =
                (C_casc * C_pre) * ((Z.card : ℝ) ^ 2 * ∑ b ∈ V_Z, F0 a b + (V_Z.card : ℝ) * (Z.card : ℝ) * ∑ z : {z // z ∈ Z}, F0 a (rep z.1)) := by
              have h1 : ∀ b : PortIdx T, ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, (C_casc * C_pre) * (F0 a b + F0 a (rep z.1)) =
                  (C_casc * C_pre) * ((Z.card : ℝ) ^ 2 * F0 a b + (Z.card : ℝ) * ∑ z : {z // z ∈ Z}, F0 a (rep z.1)) := fun b => by
                simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_add, Finset.sum_add_distrib,
                  Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]; ring
              simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
            rw [heq]
            have h1 : ∑ b ∈ V_Z, F0 a b ≤ Fa_B := Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => hVZ_Bx b hb) (fun _ _ _ => sq_nonneg _)
            have h2 : ∑ z : {z // z ∈ Z}, F0 a (rep z.1) ≤ Fa_B := hrep_sum (fun p => F0 a p) (fun _ => sq_nonneg _)
            have hZ2 : (Z.card : ℝ) ^ 2 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
              calc _ ≤ (C_B * T.t ^ (-3 * Freedman.uPar)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_card 2
                _ = _ := by rw [mul_pow, ← Real.rpow_natCast (T.t ^ (-3 * Freedman.uPar)) 2, ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
            have hVZ : (V_Z.card : ℝ) * (Z.card : ℝ) ≤ 2 * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by
              calc _ ≤ (2 * C_B * T.t ^ (-3 * Freedman.uPar)) * (C_B * T.t ^ (-3 * Freedman.uPar)) := mul_le_mul hVZ_card hZ_card (Nat.cast_nonneg _) (by positivity)
                _ = 2 * C_B ^ 2 * (T.t ^ (-3 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar)) := by ring
                _ = 2 * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by rw [← Real.rpow_add ht_pos]; congr 2; ring
            have hsum_le : (Z.card : ℝ) ^ 2 * ∑ b ∈ V_Z, F0 a b + (V_Z.card : ℝ) * (Z.card : ℝ) * ∑ z : {z // z ∈ Z}, F0 a (rep z.1) ≤
                3 * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B := by
              have := mul_le_mul hZ2 h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              have := mul_le_mul hVZ h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              linarith
            exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
          have hs2 : ∑ b ∈ V_Z, (if b = p_bit then 2 * (C_cmax * C_pre) * F0 a p_bit else 0) ≤
              2 * C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B := by
            rw [Finset.sum_ite_eq', ite_eq_left hp_VZ]
            have h1 : 1 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) (hge1_u 6 (by norm_num))
            have h2 := mul_le_mul_of_nonneg_left hFp_le (by positivity : 0 ≤ 2 * (C_cmax * C_pre))
            have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_cmax * C_pre * Fa_B)
            linarith [show 2 * (C_cmax * C_pre) * Fa_B = 2 * C_cmax * C_pre * Fa_B by ring]
          have hs3 : ∑ b ∈ V_Z, (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * F0 a p_bit ≤
              (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) * Fa_B := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hmul : T.t ^ (-3 * Freedman.uPar) * T.t = T.t ^ (1 - 3 * Freedman.uPar) := by
              conv_lhs => rhs; rw [← Real.rpow_one T.t]
              rw [← Real.rpow_add ht_pos]; congr 1; ring
            calc _ ≤ (2 * C_B * T.t ^ (-3 * Freedman.uPar)) * ((C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (C_pre ^ 2 * T.t) * Fa_B) :=
                  mul_le_mul hVZ_card (mul_le_mul_of_nonneg_left hFp_le (by positivity)) (mul_nonneg (by positivity) (sq_nonneg ‖T0 a p_bit‖)) (by positivity)
              _ = (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * (T.t ^ (-3 * Freedman.uPar) * T.t)) * Fa_B := by ring
              _ = _ := by rw [hmul]
          have hnn1 : 0 ≤ C_casc * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B := by positivity
          have hnn2 : 0 ≤ C_cmax * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * Fa_B := by positivity
          linarith
        have hS_part : ∑ b ∈ Finset.univ.filter (fun b => ¬ b ∈ V_Z), ‖R0 a b‖ ≤
            (Q_bd + (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B := by
          set MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v => TrialUpdates.entryK T0 u.1 v.1
          have hR_surv : ∀ b, b ∉ V_Z → R0 a b =
              (if 0 < tilePortMass2 T st b then
                ((∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
                  C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)) -
                  c_t ^ 2 * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b) +
                (invK * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b -
                  ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, TrialUpdates.entryK T0 a u.1 * MK⁻¹ u v * TrialUpdates.entryK T0 v.1 b) else 0) := fun b hbV => by
            have hbp : b ≠ p_bit := fun h => hbV (h ▸ hp_VZ)
            dsimp only [R0]; rw [Matrix.sub_apply, Matrix.sub_apply]
            dsimp only [singleSlotJMat, TrialUpdates.hadamard]
            rw [localJIncrement_cascade_entry_eq hT_eq a b, hTMT_eq a b, mul_add, hmul_sum_T b]
            by_cases hb0 : 0 < tilePortMass2 T st b
            · have hbS := (hsurv_drop b hb0).mpr hbV
              rw [ite_eq_left ⟨haS.1, hbS.1, haV, hbV⟩, ite_eq_left ⟨ha0, hb0, hap, hbp⟩, ite_eq_left hb0]; ring
            · have hb_eq : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1
              have hTb : ∀ u, T0 u b = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inr hb_eq)
              have hbS_n : ¬(0 < tilePortMass2 T preNext b ∧ b ∉ V_Z) := fun h => hb0 ((hsurv_iff b).mp h).1
              rw [ite_eq_right (fun h => hbS_n ⟨h.2.1, h.2.2.2⟩), ite_eq_right (fun h => hb0 h.2.1), ite_eq_right hb0]; simp [hTb]
          have hsch_sum : ∑ b : PortIdx T, ‖invK * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b -
                ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, TrialUpdates.entryK T0 a u.1 * MK⁻¹ u v * TrialUpdates.entryK T0 v.1 b‖ ≤
              (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row * Fa_B := by
            have h1 : ∀ b, ‖invK * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b -
                  ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, TrialUpdates.entryK T0 a u.1 * MK⁻¹ u v * TrialUpdates.entryK T0 v.1 b‖ ≤
                2 * F0 a p_bit * F0 p_bit b + ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, 2 * F0 a u.1 * F0 v.1 b := fun b => by
              refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul, norm_mul, show ‖TrialUpdates.entryK T0 a p_bit‖ = F0 a p_bit by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF],
                  show ‖TrialUpdates.entryK T0 p_bit b‖ = F0 p_bit b by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF]]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinvK (sq_nonneg _)) (sq_nonneg _)
              · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_))
                rw [norm_mul, norm_mul, show ‖TrialUpdates.entryK T0 a u.1‖ = F0 a u.1 by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF],
                  show ‖TrialUpdates.entryK T0 v.1 b‖ = F0 v.1 b by simp [F0, TrialUpdates.entryK, TrialUpdates.entryF]]
                have hF1 : 0 ≤ F0 a u.1 := sq_nonneg ‖T0 a u.1‖
                have hF2 : 0 ≤ F0 v.1 b := sq_nonneg ‖T0 v.1 b‖
                exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK_inv u v) hF1) hF2).trans_eq (by ring)
            calc _ ≤ ∑ b, (2 * F0 a p_bit * F0 p_bit b + ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, 2 * F0 a u.1 * F0 v.1 b) :=
                  Finset.sum_le_sum fun b _ => h1 b
              _ = 2 * F0 a p_bit * (∑ b, F0 p_bit b) + ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, 2 * F0 a u.1 * (∑ b, F0 v.1 b) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
              _ ≤ 2 * Fa_B * C_row + 2 * (V_Z.card : ℝ) * C_row * ∑ u : {v // v ∈ V_Z}, F0 a u.1 := by
                  refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hFp_le (by norm_num)) (her.2.2.1 p_bit) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) hFa_nn)) ?_
                  calc _ ≤ ∑ u : {v // v ∈ V_Z}, ∑ _v : {v // v ∈ V_Z}, 2 * F0 a u.1 * C_row :=
                        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (her.2.2.1 v.1) (mul_nonneg (by norm_num) (sq_nonneg ‖T0 a u.1‖))
                    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
              _ ≤ 2 * T.t ^ (-3 * Freedman.uPar) * C_row * Fa_B + 4 * C_B * T.t ^ (-3 * Freedman.uPar) * C_row * Fa_B := by
                  have hge : 1 ≤ T.t ^ (-3 * Freedman.uPar) := hge1_u 3 (by norm_num)
                  have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCrow_nn)) hFa_nn
                  have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVZ_card (by norm_num : (0 : ℝ) ≤ 2)) hCrow_nn)
                    (hVZ_sum (fun p => F0 a p) (fun _ => sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith)) (Real.rpow_nonneg ht_pos.le _))) hCrow_nn)
                  linarith [show 2 * Fa_B * C_row = 2 * C_row * 1 * Fa_B by ring,
                    show 2 * C_row * T.t ^ (-3 * Freedman.uPar) * Fa_B = 2 * T.t ^ (-3 * Freedman.uPar) * C_row * Fa_B by ring,
                    show 2 * (2 * C_B * T.t ^ (-3 * Freedman.uPar)) * C_row * Fa_B = 4 * C_B * T.t ^ (-3 * Freedman.uPar) * C_row * Fa_B by ring]
              _ ≤ (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row * Fa_B := by
                  have hnn : 0 ≤ C_B * T.t ^ (-3 * Freedman.uPar) * C_row * Fa_B :=
                    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _)) hCrow_nn) hFa_nn
                  linarith
          have hquad_sum := step_J_cascade_err_R0_quad hC_pre hCB hCc hCm hpre ht1 hlate hx_Q0 hxZ hZ_card hrep_x
            hC_any hC_unm hC_pert hct a Fa_B Q_bd hFp_le (hrep_sum (fun p => F0 a p) fun _ => sq_nonneg _) hQcase
          calc ∑ b ∈ Finset.univ.filter (fun b => ¬ b ∈ V_Z), ‖R0 a b‖
              ≤ ∑ b : PortIdx T, (‖(∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, ∑ v : {z // z ∈ Z}, ∑ v' : {z // z ∈ Z},
                    C_port z z' * C_port v v' * (T0 a (rep z.1) * T0 a (rep v.1)) * (T0 (rep z'.1) b * T0 (rep v'.1) b)) -
                    c_t ^ 2 * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b‖ +
                  ‖invK * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b -
                    ∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, TrialUpdates.entryK T0 a u.1 * MK⁻¹ u v * TrialUpdates.entryK T0 v.1 b‖) := by
                refine (Finset.sum_le_sum fun b hb => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
                rw [hR_surv b (Finset.mem_filter.mp hb).2]; split_ifs
                · exact norm_add_le _ _
                · rw [norm_zero]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
            _ ≤ (Q_bd + (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B := by rw [Finset.sum_add_distrib]; linarith
        have hif_nn : 0 ≤ if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
            (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0 := by
          split_ifs
          · exact add_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hCrow_nn)
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)) ht_pos.le) hCrow_nn)
          · exact le_rfl
        linarith
    · have ha_eq : tilePortMass2 T st a = 0 := le_antisymm (not_lt.mp ha0) (tilePrestate_portP_bounds hpre a).1
      have hTa : ∀ u, T0 a u = 0 := fun u => tilePortT_eq_zero_of_mass_zero (Or.inl ha_eq)
      have hR0 : ∀ b, R0 a b = 0 := fun b => by
        dsimp only [R0]; rw [Matrix.sub_apply, Matrix.sub_apply]
        dsimp only [singleSlotJMat, TrialUpdates.hadamard]
        have haS_n : ¬(0 < tilePortMass2 T preNext a ∧ a ∉ V_Z) := fun h => ha0 ((hsurv_iff a).mp h).1
        rw [localJIncrement_cascade_entry_eq hT_eq a b,
          ite_eq_right (fun h => haS_n ⟨h.1, h.2.2.1⟩), ite_eq_right (fun h => ha0 h.1), hTa b]; simp
      simp only [hR0, norm_zero, Finset.sum_const_zero]
      have hif_nn : 0 ≤ if a ∈ B_x then 4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0 := by
        split_ifs
        · exact add_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)) hCrow_nn)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le)) (sq_nonneg _)) ht_pos.le) hCrow_nn)
        · exact le_rfl
      have hrest_nn : 0 ≤ (4 * (C_casc + C_cmax) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
          (C_cmax ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
          Q_bd + (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * Fa_B :=
        mul_nonneg (add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_pos.le) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))
          (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) ht_pos.le))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _))))
          hQnn) (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _)) hCrow_nn)) hFa_nn
      exact add_nonneg hif_nn hrest_nn
  have hQ1_nn : 0 ≤ 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith) 3)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg hlam_pos.le hsqt.le)) hCrow_nn
  have hQ2_nn : 0 ≤ 4 * (C_casc + C_cmax) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith) 3)) (Real.rpow_nonneg ht_pos.le _)) (div_nonneg (sq_nonneg _) ht_pos.le)) hCrow_nn
  exact fun a => ⟨fun hmk => hR_bound a _ hQ1_nn (Or.inl ⟨hmk, rfl⟩), hR_bound a _ hQ2_nn (Or.inr rfl)⟩

/-- Helper A for `step_J_moments`: pointwise symmetry `Δᵀ = Δ` and operator norm bound `‖Δ‖ ≤ (C_bJ / 2) * t^s`. -/
private lemma step_J_pt_symm_all {B_cap : ℕ} {C_pre A_pass C_8 C_cmax C_B0 C_casc0 C_B C_casc M_c t_c lam_c t_casc lam_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc)
    (hMc1 : 1 ≤ M_c) (hMc2 : 2 ≤ M_c) (hMc_ge : C_cmax ≤ M_c)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB_le : T.B_cap ≤ B_cap) (ht_c : T.t ≤ t_c) (ht_cs : T.t ≤ t_casc) (ht1 : T.t ≤ 1)
    (hlam_c : H.lam ≤ lam_c) (hlam_cs : H.lam ≤ lam_casc) (hlam1 : H.lam ≤ 1)
    (hpre_all : ∀ k < T.numSlots, ∀ ω : TileOmega P H T,
      (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hgram_all : ∀ {st : TileExecState P H T}, TilePrestateCond P H T A_pass C_pre st → T.t ≤ 1 →
      ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i p) * tilePortT T st)
        (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (hcm_all : ∀ {st : TileExecState P H T}, TilePrestateCond P H T A_pass C_pre st → T.t ≤ t_c → H.lam ≤ lam_c →
      ∀ {x : Torus3D H.L}, x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → ∀ (hx_Q0 : x ∈ T.Q_0),
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      (1 - K0 p_bit p_bit ≠ 0) ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 ∧
      ((∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q) ≠ 0) ∧
      (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) → ∀ ξ : Bool,
        1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖ ∧
        ‖(auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ C_cmax) ∧
      (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
        (∀ fl : Bool,
          let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
          1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
          1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
        ‖(((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) false).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) false).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ 2 ∧
        (¬(T.isLate = true ∧ 1 ≤ s) → ∀ fl : Bool,
          ‖(((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤
            C_cmax * T.t ^ (Freedman.aPar - 1 / 2))))
    (hcp_all : ∀ {st : TileExecState P H T}, TilePrestateCond P H T A_pass C_pre st → T.B_cap ≤ B_cap → T.t ≤ t_casc → H.lam ≤ lam_casc →
      T.isLate = true → 1 ≤ s → T.allAux = false →
      ∀ {x : Torus3D H.L} {ω' : TileOmega P H T} (_hx_rem : x ∈ st.remSlots) (_hx_act : x ∈ st.curSt.activeSet) (_hx_c : (st.curSt.site x).kind = .coupled)
        (_hx_tile : x ∈ T.Q_tile) (_hx_Q0 : x ∈ T.Q_0),
      let elig := st.curSt.activeSet \ st.curSt.pendingSet
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
      let Z := cs.queried
      let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      let siteNew : Torus3D H.L → SiteData := fun i =>
        if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
      let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
      (∀ z ∈ cs.marked, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i) →
      cs.aborted = false →
      ∀ (preNext : TileExecState P H T),
        preNext.curSt = { st.curSt with site := siteNew } →
        preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
        preNext.sqrtA = st.sqrtA →
        preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
        (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
      ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
        ((Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        ((∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
          tilePortT T preNext a b - tilePortT T st a b =
            -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
          preNext.fullGᵀ = preNext.fullG) ∧
        (∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
        (let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1;
          MK * MK⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, ‖MK⁻¹ a b‖ ≤ 2))
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T) :
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let C_bJ : ℝ := 2 * max (2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H)
      (2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H)
    let Δ := (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ - (runTilePrefix T st0 initSign A_pass k ω).recJ
    Δᵀ = Δ ∧ ‖Δ‖ ≤ (C_bJ / 2) * T.t ^ Freedman.sPar := by
  intro C_H C_bJ Δ
  classical
  have ht_pos := T.t_pos
  have hcb_s : 2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H ≤ C_bJ / 2 := by
    dsimp only [C_bJ]; linarith [le_max_left (2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H) (2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H)]
  have hcb_c : 2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H ≤ C_bJ / 2 := by
    dsimp only [C_bJ]; linarith [le_max_right (2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H) (2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H)]
  have hCbJ_half_pos : 0 < C_bJ / 2 := lt_of_lt_of_le (by positivity) hcb_s
  cases hst : (runTilePrefix T st0 initSign A_pass k ω).stopped
  · have hpre := hpre_all k hk ω hst
    set st := runTilePrefix T st0 initSign A_pass k ω
    set Srest := stepRestCoords T st0 initSign A_pass k hk ω
    let idx := omegaLehmer T ω ⟨k, hk⟩; let ξ := omegaAuxBit T ω ⟨k, hk⟩
    let u0 : (c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1 := fun c => ω c.1
    have hω_eq : stepOverride T st0 initSign A_pass k hk ω idx ξ u0 = ω := by
      funext c; unfold stepOverride; by_cases hc : c = TileCoord.slot ⟨k, hk⟩
      · subst hc; simp only [↓reduceDIte, idx, ξ, omegaLehmer, omegaAuxBit]; exact (lehmerDecodeEquiv ⟨k, hk⟩).symm_apply_apply _
      · rw [dite_eq_right hc]; by_cases hr : c ∈ Srest
        · rw [dite_eq_left hr]
        · rw [dite_eq_right hr]
    have hΔ_eq : Δ = (runTilePrefix T st0 initSign A_pass (k + 1) (stepOverride T st0 initSign A_pass k hk ω idx ξ u0)).recJ -
        (runTilePrefix T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u0)).recJ := by dsimp only [Δ]; rw [hω_eq]
    rw [hΔ_eq]
    have hcases := (tile_step_increment_cases T st0 initSign A_pass k hk ω).2 hst idx ξ u0
    obtain ⟨⟨hx_rem, hx_tile, hx_Q0⟩, hterm, haux_br, hcoup_br, hrev_br⟩ := hcases
    have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
    have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hst hk.le
    set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    have hgram := hgram_all hpre ht1
    have hge1_a : (1 : ℝ) ≤ T.t ^ (Freedman.aPar - 1 / 2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
    by_cases hkt : (st.curSt.site x).kind = .terminal
    · rw [(hterm hkt).1]; exact ⟨Matrix.transpose_zero, by rw [norm_zero]; exact mul_nonneg hCbJ_half_pos.le (Real.rpow_nonneg ht_pos.le _)⟩
    · have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
      have hcm := hcm_all hpre ht_c hlam_c hx_rem hx_act hx_tile hx_Q0
      by_cases hka : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
      · have hmeq : (runTilePrefix T st0 initSign A_pass (k + 1) (stepOverride T st0 initSign A_pass k hk ω idx ξ u0)).recJ -
            (runTilePrefix T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u0)).recJ =
            singleSlotJMat T st (bitPortOf T x hx_Q0) ((auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))
              (1 - TrialUpdates.entryK (tilePortT T st) (bitPortOf T x hx_Q0) (bitPortOf T x hx_Q0))⁻¹ := by
          ext a b; rw [(haux_br hx_Q0 hkt hka).1]
          refine (step_single_slot_J_L_bridge hpre hnd hx_rem hx_act hx_Q0 hcm.1 hcm.2.2.1 ?_).1 a b
          exact Or.inl ⟨hka, ξ, rfl, (hcm.2.2.2.1 hka ξ).1, rfl, rfl, rfl, rfl, rfl⟩
        have hceq : ‖(auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ M_c * T.t ^ (Freedman.aPar - 1 / 2) :=
          (hcm.2.2.2.1 hka ξ).2.trans (hMc_ge.trans (le_mul_of_one_le_right (by linarith) hge1_a))
        have hpt := step_J_single_pt_symm (p := bitPortOf T x hx_Q0) hC_pre hC8 hMc1 hpre ht1 hgram hceq hcm.2.1
        rw [hmeq]; exact ⟨hpt.1, (opNormLe_iff_l2_opNorm_le _ (by positivity)).mp (Traces.opNormLe_mono hpt.2 (mul_le_mul_of_nonneg_right hcb_s (Real.rpow_nonneg ht_pos.le _)))⟩
      · have hkc : (st.curSt.site x).kind = .coupled := by
          cases hk_x : (st.curSt.site x).kind with
          | terminal => exact absurd hk_x hkt
          | auxiliary => exact absurd (Or.inl hk_x) hka
          | coupled => rfl
        have ha_f : T.allAux = false := Bool.eq_false_iff.mpr fun h => hka (Or.inr h)
        have hcmc := hcm.2.2.2.2 ⟨hkc, ha_f⟩
        by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u0) x = true
        · obtain ⟨hab_t, hab_f⟩ := hrev_br hkc ha_f hrev.1 hrev.2.1 hrev.2.2
          cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign (stepOverride T st0 initSign A_pass k hk ω idx ξ u0)) x).aborted
          · obtain ⟨preN, h1, h2, h3, h4, h5, hJeq, _⟩ := hab_f hab
            rw [hJeq]
            have hdist := bfsCascade_marked_dist_survivor T st0 initSign A_pass k ω x hx_rem hkc _ hab
            obtain ⟨rep, C_port, ⟨hZc, hVZc⟩, ⟨hTeq, hG's⟩, hCany, hKinv⟩ :=
              hcp_all hpre hB_le ht_cs hlam_cs hrev.1 hrev.2.1 ha_f hx_rem hx_act hkc hx_tile hx_Q0 hdist hab preN h1 h2 h3 h4 h5
            have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hrev.1)
            have hpt := step_J_cascade_pt_symm hC_pre hC8 (by linarith) (by linarith) hpre ht1 hlam1 hgram
              (hZc.trans (mul_le_mul_of_nonneg_right hCB_ge0 (Real.rpow_nonneg ht_pos.le _)))
              (hVZc.trans (by nlinarith [Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar)]))
              hG's hTeq (fun z z' => (hCany z z').trans (mul_le_mul_of_nonneg_right hCc_ge0 (by positivity))) hKinv
            exact ⟨hpt.1, (opNormLe_iff_l2_opNorm_le _ (by positivity)).mp (Traces.opNormLe_mono hpt.2 (mul_le_mul_of_nonneg_right hcb_c (Real.rpow_nonneg ht_pos.le _)))⟩
          · rw [(hab_t hab).1]; exact ⟨Matrix.transpose_zero, by rw [norm_zero]; exact mul_nonneg hCbJ_half_pos.le (Real.rpow_nonneg ht_pos.le _)⟩
        · set f_next := omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω idx ξ u0) x
          have hmeq : (runTilePrefix T st0 initSign A_pass (k + 1) (stepOverride T st0 initSign A_pass k hk ω idx ξ u0)).recJ -
              (runTilePrefix T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u0)).recJ =
              singleSlotJMat T st (bitPortOf T x hx_Q0)
                ((((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 : ℂ) /
                  (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))
                (1 - TrialUpdates.entryK (tilePortT T st) (bitPortOf T x hx_Q0) (bitPortOf T x hx_Q0))⁻¹ := by
            ext a b; rw [(hcoup_br hx_Q0 hkc ha_f hrev).1]
            refine (step_single_slot_J_L_bridge hpre hnd hx_rem hx_act hx_Q0 hcm.1 hcm.2.2.1 ?_).1 a b
            exact Or.inr ⟨hkc, f_next, rfl, (hcmc.1 f_next).1, (hcmc.1 f_next).2, rfl, rfl, rfl, rfl, rfl⟩
          have hceq : ‖(((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) f_next).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤
              M_c * T.t ^ (Freedman.aPar - 1 / 2) := by
            by_cases hl : T.isLate = true ∧ 1 ≤ s
            · have hf0 : f_next = false := Bool.eq_false_iff.mpr fun h => hrev ⟨hl.1, hl.2, h⟩
              rw [hf0]; exact hcmc.2.1.trans (by nlinarith)
            · exact (hcmc.2.2 hl f_next).trans (mul_le_mul_of_nonneg_right hMc_ge (Real.rpow_nonneg ht_pos.le _))
          have hpt := step_J_single_pt_symm (p := bitPortOf T x hx_Q0) hC_pre hC8 hMc1 hpre ht1 hgram hceq hcm.2.1
          rw [hmeq]; exact ⟨hpt.1, (opNormLe_iff_l2_opNorm_le _ (by positivity)).mp (Traces.opNormLe_mono hpt.2 (mul_le_mul_of_nonneg_right hcb_s (Real.rpow_nonneg ht_pos.le _)))⟩
  · have h0 := ((tile_step_increment_cases T st0 initSign A_pass k hk ω).1 hst).1
    dsimp only [Δ]; rw [h0]; exact ⟨Matrix.transpose_zero, by rw [norm_zero]; exact mul_nonneg hCbJ_half_pos.le (Real.rpow_nonneg ht_pos.le _)⟩

/-- Helper B1 for `step_J_moments`: aborted late-cascade `M_0, R_0` witness (when `Δ = 0` and `isE2` holds). -/
private lemma step_J_drift_aborted_ok {C_pre A_pass C_B C_casc M_c : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCB1 : 1 ≤ C_B) (hCc1' : 1 ≤ C_casc) (hMc1 : 1 ≤ M_c)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCond P H T A_pass C_pre st) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1) (hlate : T.isLate = true)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {c_t invK : ℂ}
    (hct_le : ‖c_t‖ ≤ M_c * (H.lam / Real.sqrt T.t)) (hinvK : ‖invK‖ ≤ 2) :
    let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    let M0 : Matrix (PortIdx T) (PortIdx T) ℂ := fun p q => if p = p_bit ∧ q = p_bit then 2 * c_t else 0
    let R0 : Matrix (PortIdx T) (PortIdx T) ℂ := (0 - singleSlotJMat T st p_bit c_t invK) - TrialUpdates.hadamard T0 (T0 * M0 * T0)
    (∀ p q, M0 p q ≠ 0 → ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
      ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0) ∧
    (TrialUpdates.RowSumLe M0 (2 * (C_casc + M_c) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) ∧
      TrialUpdates.ColSumLe M0 (2 * (C_casc + M_c) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t))) ∧
    (∀ a b, ‖R0 b a‖ = ‖R0 a b‖) ∧
    (∀ a : PortIdx T, ∑ b : PortIdx T, ‖R0 a b‖ ≤
      (if a ∈ B_x then 4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
        (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
      (4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
        (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
        4 * (C_casc + M_c) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row +
        (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, TrialUpdates.entryF T0 a p) := by
  intro p_bit T0 C_row B_x M0 R0
  classical
  have ht_pos := T.t_pos; have hsqt := Real.sqrt_pos.mpr ht_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_nn : 0 ≤ C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hdist0 : ResetGeom.torusLinfDist H.L x (portSite T p_bit) ≤ (T.B_cap + 1) * T.R0 := by
    rw [portSite_bitPortOf]; simp [StageState.torusLinfDist_reset_eq_sweep, SweepCommit.torusLinfDist_self]
  have hpB : p_bit ∈ B_x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist0⟩
  have hge1_u : ∀ m : ℝ, 0 ≤ m → (1 : ℝ) ≤ T.t ^ (-m * Freedman.uPar) := fun m hm =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; nlinarith)
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have hlam_sq_ge_t : 1 ≤ H.lam ^ 2 / T.t := by
    rw [one_le_div ht_pos]; exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aPar; norm_num) |>.trans_eq' (Real.rpow_one T.t)).trans (tile_isLate_t_div_lamSq hlate).1
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a b, T0 b a = T0 a b := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have hTMT : ∀ a b, (T0 * M0 * T0) a b = 2 * c_t * T0 a p_bit * T0 p_bit b := fun a b => by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, M0, Finset.sum_mul]
    rw [Finset.sum_eq_single p_bit]
    · rw [Finset.sum_eq_single p_bit]
      · rw [ite_eq_left ⟨rfl, rfl⟩]; ring
      · intro p _ hp; rw [ite_eq_right (fun h => hp h.1), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (fun h => hq h.2), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hct_T : ‖c_t‖ * ‖T0 p_bit p_bit‖ ≤ M_c * C_pre := by
    have hTp : ‖T0 p_bit p_bit‖ ≤ C_pre * Real.sqrt T.t := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact (Real.sqrt_le_sqrt (her.1 _ _)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)])
    calc _ ≤ (M_c * (H.lam / Real.sqrt T.t)) * (C_pre * Real.sqrt T.t) := mul_le_mul hct_le hTp (norm_nonneg _) (by positivity)
      _ = M_c * C_pre * H.lam := by field_simp [hsqt.ne']
      _ ≤ M_c * C_pre := (mul_le_mul_of_nonneg_left hlam1 (by positivity)).trans_eq (mul_one _)
  have hct2_inv : ‖c_t ^ 2 - invK‖ ≤ (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) := by
    have h1 : ‖c_t‖ ^ 2 ≤ M_c ^ 2 * (H.lam ^ 2 / T.t) := by
      calc _ ≤ (M_c * (H.lam / Real.sqrt T.t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hct_le 2
        _ = M_c ^ 2 * (H.lam ^ 2 / T.t) := by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]
    have h1' : ‖c_t ^ 2‖ ≤ M_c ^ 2 * (H.lam ^ 2 / T.t) := by rw [norm_pow]; exact h1
    have h2 := (norm_sub_le (c_t ^ 2) invK).trans (add_le_add h1' hinvK)
    nlinarith
  refine ⟨fun p q hne => ?_, ⟨fun p => ?_, fun q => ?_⟩, fun a b => ?_, fun a => ?_⟩
  · have hpq : p = p_bit ∧ q = p_bit := by by_contra h; exact hne (by simp [M0, h])
    rw [hpq.1, hpq.2]; exact ⟨hdist0, hdist0⟩
  · rw [Finset.sum_eq_single p_bit (fun q _ hq => by simp [M0, hq]) (fun h => absurd (Finset.mem_univ _) h)]
    dsimp only [M0]; split_ifs
    · rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hge : 1 ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by nlinarith [hge1_u 3 (by norm_num)]
      have h2 : 2 * ‖c_t‖ ≤ 2 * (C_casc + M_c) * (H.lam / Real.sqrt T.t) := by
        nlinarith [hct_le, show 0 ≤ H.lam / Real.sqrt T.t by positivity]
      nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 2 * (C_casc + M_c) * (H.lam / Real.sqrt T.t))]
    · rw [norm_zero]; positivity
  · rw [Finset.sum_eq_single p_bit (fun p _ hp => by simp [M0, hp]) (fun h => absurd (Finset.mem_univ _) h)]
    dsimp only [M0]; split_ifs
    · rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hge : 1 ≤ C_B * T.t ^ (-3 * Freedman.uPar) := by nlinarith [hge1_u 3 (by norm_num)]
      have h2 : 2 * ‖c_t‖ ≤ 2 * (C_casc + M_c) * (H.lam / Real.sqrt T.t) := by
        nlinarith [hct_le, show 0 ≤ H.lam / Real.sqrt T.t by positivity]
      nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 2 * (C_casc + M_c) * (H.lam / Real.sqrt T.t))]
    · rw [norm_zero]; positivity
  · have heq : R0 b a = R0 a b := by
      dsimp only [R0]
      simp only [Matrix.sub_apply, zero_sub, Matrix.neg_apply]
      dsimp only [singleSlotJMat, TrialUpdates.hadamard]
      rw [hTMT b a, hTMT a b, hTsym a b, hTsym a p_bit, hTsym p_bit b]
      by_cases h : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p_bit ∧ b ≠ p_bit
      · rw [ite_eq_left ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩, ite_eq_left h]
        have hTsym' : ∀ u v, tilePortT T st v u = tilePortT T st u v := hTsym
        dsimp only [TrialUpdates.entryK]; rw [hTsym' a b, hTsym' a p_bit, hTsym' p_bit b]; ring
      · have h' : ¬(0 < tilePortMass2 T st b ∧ 0 < tilePortMass2 T st a ∧ b ≠ p_bit ∧ a ≠ p_bit) := fun y => h ⟨y.2.1, y.1, y.2.2.2, y.2.2.1⟩
        rw [ite_eq_right h', ite_eq_right h]; ring
    rw [heq]
  · have hFp_le : TrialUpdates.entryF T0 a p_bit ≤ ∑ p ∈ B_x, TrialUpdates.entryF T0 a p :=
      Finset.single_le_sum (f := fun p => TrialUpdates.entryF T0 a p) (fun _ _ => sq_nonneg _) hpB
    have hent : ∀ b, ‖R0 a b‖ ≤
        (if a = p_bit then 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a b else if b = p_bit then 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a p_bit else 0) +
        (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * TrialUpdates.entryF T0 a p_bit * TrialUpdates.entryF T0 p_bit b := fun b => by
      dsimp only [R0]; simp only [Matrix.sub_apply, zero_sub, Matrix.neg_apply]
      dsimp only [singleSlotJMat, TrialUpdates.hadamard]; rw [hTMT a b]
      by_cases ha0 : 0 < tilePortMass2 T st a
      · by_cases hb0 : 0 < tilePortMass2 T st b
        · by_cases hap : a = p_bit
          · rw [hap, ite_eq_right (fun h => h.2.2.1 rfl), ite_eq_left rfl, neg_zero, zero_sub, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
            have h1 : ‖T0 p_bit b‖ * (2 * ‖c_t‖ * ‖T0 p_bit p_bit‖ * ‖T0 p_bit b‖) ≤ 2 * (M_c * C_pre) * TrialUpdates.entryF T0 p_bit b := by
              calc ‖T0 p_bit b‖ * (2 * ‖c_t‖ * ‖T0 p_bit p_bit‖ * ‖T0 p_bit b‖) = 2 * (‖c_t‖ * ‖T0 p_bit p_bit‖) * TrialUpdates.entryF T0 p_bit b := by unfold TrialUpdates.entryF; ring
                _ ≤ 2 * (M_c * C_pre) * TrialUpdates.entryF T0 p_bit b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hct_T (by norm_num)) (sq_nonneg _)
            have hnn : 0 ≤ (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * TrialUpdates.entryF T0 p_bit p_bit * TrialUpdates.entryF T0 p_bit b :=
              mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)
            linarith
          · by_cases hbp : b = p_bit
            · rw [hbp, ite_eq_right (fun h => h.2.2.2 rfl), ite_eq_right hap, ite_eq_left rfl, neg_zero, zero_sub, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
              have h1 : ‖T0 a p_bit‖ * (2 * ‖c_t‖ * ‖T0 a p_bit‖ * ‖T0 p_bit p_bit‖) ≤ 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a p_bit := by
                calc ‖T0 a p_bit‖ * (2 * ‖c_t‖ * ‖T0 a p_bit‖ * ‖T0 p_bit p_bit‖) = 2 * (‖c_t‖ * ‖T0 p_bit p_bit‖) * TrialUpdates.entryF T0 a p_bit := by unfold TrialUpdates.entryF; ring
                  _ ≤ 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a p_bit := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hct_T (by norm_num)) (sq_nonneg _)
              have hnn : 0 ≤ (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * TrialUpdates.entryF T0 a p_bit * TrialUpdates.entryF T0 p_bit p_bit :=
                mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)
              linarith
            · rw [ite_eq_left ⟨ha0, hb0, hap, hbp⟩, ite_eq_right hap, ite_eq_right hbp, zero_add]
              rw [show -(-2 * c_t * T0 a b * T0 a p_bit * T0 p_bit b + (c_t ^ 2 - invK) * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b) -
                  T0 a b * (2 * c_t * T0 a p_bit * T0 p_bit b) = -((c_t ^ 2 - invK) * TrialUpdates.entryK T0 a p_bit * TrialUpdates.entryK T0 p_bit b) by ring,
                norm_neg, norm_mul, norm_mul,
                show ‖TrialUpdates.entryK T0 a p_bit‖ = TrialUpdates.entryF T0 a p_bit by simp [TrialUpdates.entryK, TrialUpdates.entryF],
                show ‖TrialUpdates.entryK T0 p_bit b‖ = TrialUpdates.entryF T0 p_bit b by simp [TrialUpdates.entryK, TrialUpdates.entryF]]
              have hf1 : 0 ≤ TrialUpdates.entryF T0 a p_bit := sq_nonneg _
              have hf2 : 0 ≤ TrialUpdates.entryF T0 p_bit b := sq_nonneg _
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hct2_inv hf1) hf2
        · have hb_eq : tilePortMass2 T st b = 0 := le_antisymm (not_lt.mp hb0) (tilePrestate_portP_bounds hpre b).1
          have hTb : T0 a b = 0 := tilePortT_eq_zero_of_mass_zero (Or.inr hb_eq)
          rw [ite_eq_right (fun h => hb0 h.2.1), neg_zero, zero_sub, hTb, zero_mul, norm_neg, norm_zero]
          have h1 : 0 ≤ if a = p_bit then 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a b else if b = p_bit then 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a p_bit else 0 := by
            split_ifs <;> first | exact mul_nonneg (by positivity) (sq_nonneg _) | exact le_rfl
          have h2 : 0 ≤ (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * TrialUpdates.entryF T0 a p_bit * TrialUpdates.entryF T0 p_bit b :=
            mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)
          linarith
      · have ha_eq : tilePortMass2 T st a = 0 := le_antisymm (not_lt.mp ha0) (tilePrestate_portP_bounds hpre a).1
        have hTa : T0 a b = 0 := tilePortT_eq_zero_of_mass_zero (Or.inl ha_eq)
        rw [ite_eq_right (fun h => ha0 h.1), neg_zero, zero_sub, hTa, zero_mul, norm_neg, norm_zero]
        have h1 : 0 ≤ if a = p_bit then 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a b else if b = p_bit then 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a p_bit else 0 := by
          split_ifs <;> first | exact mul_nonneg (by positivity) (sq_nonneg _) | exact le_rfl
        have h2 : 0 ≤ (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * TrialUpdates.entryF T0 a p_bit * TrialUpdates.entryF T0 p_bit b :=
          mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)
        linarith
    refine (Finset.sum_le_sum fun b _ => hent b).trans ?_; rw [Finset.sum_add_distrib]
    have hsum1 : ∑ b, (if a = p_bit then 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a b else if b = p_bit then 2 * (M_c * C_pre) * TrialUpdates.entryF T0 a p_bit else 0) ≤
        (if a ∈ B_x then 4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row else 0) +
        (4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * ∑ p ∈ B_x, TrialUpdates.entryF T0 a p := by
      have hge6 : 1 ≤ C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by nlinarith [hge1_u 6 (by norm_num)]
      by_cases hap : a = p_bit
      · rw [hap]; simp only [↓reduceIte, hpB, ← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left (her.2.2.1 p_bit) (by positivity : 0 ≤ 2 * (M_c * C_pre))
        have h2a : 2 * M_c * C_pre * C_row ≤ 4 * (C_casc + M_c) * C_pre * C_row := by
          have : 2 * M_c ≤ 4 * (C_casc + M_c) := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by linarith)) hCrow_nn
        have h2b := mul_le_mul_of_nonneg_left hge6 (by positivity : 0 ≤ 4 * (C_casc + M_c) * C_pre * C_row)
        have h3 : 0 ≤ (4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) * ∑ p ∈ B_x, TrialUpdates.entryF T0 p_bit p :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith [show 2 * (M_c * C_pre) * C_row = 2 * M_c * C_pre * C_row by ring,
          show 4 * (C_casc + M_c) * C_pre * C_row * (C_B ^ 2 * T.t ^ (-6 * Freedman.uPar)) =
            4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row by ring]
      · simp only [hap, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        have h1 : 0 ≤ if a ∈ B_x then 4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row else 0 := by split_ifs <;> positivity
        have h2a : 2 * (M_c * C_pre) ≤ 4 * (C_casc + M_c) * C_pre := by nlinarith
        have h2b := mul_le_mul_of_nonneg_left hge6 (by positivity : 0 ≤ 4 * (C_casc + M_c) * C_pre)
        have h2 : 2 * (M_c * C_pre) ≤ 4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) := by linarith
        have h3 := mul_le_mul h2 hFp_le (sq_nonneg _) (by positivity)
        linarith
    have hsum2 : ∑ b, (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * TrialUpdates.entryF T0 a p_bit * TrialUpdates.entryF T0 p_bit b ≤
        4 * (C_casc + M_c) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * ∑ p ∈ B_x, TrialUpdates.entryF T0 a p := by
      rw [← Finset.mul_sum]
      have hS_nn : 0 ≤ ∑ p ∈ B_x, TrialUpdates.entryF T0 a p := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hrow_p : ∑ b, TrialUpdates.entryF T0 p_bit b ≤ C_row := her.2.2.1 p_bit
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hFp_le (by positivity : 0 ≤ (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t))) hrow_p
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by positivity) hS_nn)
      have hge9 : 1 ≤ C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB1) (hge1_u 9 (by norm_num))
      have hcm : M_c ^ 2 + 2 ≤ 4 * (C_casc + M_c) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) := by
        have h0 : M_c ^ 2 + 2 ≤ 4 * (C_casc + M_c) ^ 2 := by nlinarith
        have h9 := mul_le_mul_of_nonneg_left hge9 (by positivity : 0 ≤ 4 * (C_casc + M_c) ^ 2)
        linarith
      have h2 := mul_le_mul_of_nonneg_right hcm (mul_nonneg (by positivity : 0 ≤ (H.lam ^ 2 / T.t) * C_row) hS_nn)
      linarith [show (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * (∑ p ∈ B_x, TrialUpdates.entryF T0 a p) * C_row =
          (M_c ^ 2 + 2) * ((H.lam ^ 2 / T.t) * C_row * ∑ p ∈ B_x, TrialUpdates.entryF T0 a p) by ring,
        show 4 * (C_casc + M_c) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * ((H.lam ^ 2 / T.t) * C_row * ∑ p ∈ B_x, TrialUpdates.entryF T0 a p) =
          4 * (C_casc + M_c) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row * ∑ p ∈ B_x, TrialUpdates.entryF T0 a p by ring]
    have hrest1 : 0 ≤ if a ∈ B_x then (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0 := by split_ifs <;> positivity
    have hrest2 : 0 ≤ ((M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
        (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, TrialUpdates.entryF T0 a p :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hif_add : (if a ∈ B_x then 4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
          (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) =
        (if a ∈ B_x then 4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row else 0) +
        (if a ∈ B_x then (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) := by split_ifs <;> ring
    rw [hif_add]; linarith

/-- Helper B2a for `step_J_drift_unstopped`: late-cascade error operator norm bound for fixed `ξ`. -/
private lemma step_J_drift_unstopped_E {B_cap : ℕ} {C_pre A_pass C_cmax C_B0 C_casc0 C_B C_casc M_c : ℝ}
    (hC_pre : 1 ≤ C_pre)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc) (hMc1 : 1 ≤ M_c) (hMc_ge : C_cmax ≤ M_c)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (hcm_E : ∀ {x : Torus3D H.L}, let st := runTilePrefix T st0 initSign A_pass k ω0
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → ∀ (hx_Q0 : x ∈ T.Q_0),
      let p_bit := bitPortOf T x hx_Q0; let K0 := TrialUpdates.entryK (tilePortT T st)
      ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 ∧
      (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
        ‖(((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤
          C_cmax * (H.lam / Real.sqrt T.t)))
    (hcp_all : T.isLate = true → 1 ≤ s → T.allAux = false →
      ∀ {x : Torus3D H.L} {ω' : TileOmega P H T},
      let st := runTilePrefix T st0 initSign A_pass k ω0
      (_hx_rem : x ∈ st.remSlots) → (_hx_act : x ∈ st.curSt.activeSet) → (_hx_c : (st.curSt.site x).kind = .coupled) →
      (_hx_tile : x ∈ T.Q_tile) → (hx_Q0 : x ∈ T.Q_0) →
      let elig := st.curSt.activeSet \ st.curSt.pendingSet
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
      let Z := cs.queried
      let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      let siteNew : Torus3D H.L → SiteData := fun i =>
        if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
      let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
      (∀ z ∈ cs.marked, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i) →
      cs.aborted = false →
      ∀ (preNext : TileExecState P H T),
        preNext.curSt = { st.curSt with site := siteNew } →
        preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
        preNext.sqrtA = st.sqrtA →
        preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
        (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
      ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
        (x ∈ Z ∧ (Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        (rep x = bitPortOf T x hx_Q0 ∧ ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
        ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
          (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
            tilePortT T preNext a b - tilePortT T st a b =
              -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
          preNext.fullGᵀ = preNext.fullG ∧ (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
        ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
          (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc0) ∧
          ((cs.marked = {x} ∧ finSign x = !(st.savedSign x) ∧ ∀ z ∈ Z, z ≠ x → finSign z = st.savedSign z) →
            ∀ (hxZ : x ∈ Z), ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤
              C_casc0 * (Z.card : ℝ))) ∧
        (let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1;
          MK * MK⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, ‖MK⁻¹ a b‖ ≤ 2))
    (ξ : Bool) :
    let st := runTilePrefix T st0 initSign A_pass k ω0
    let hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
    let hQ0_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_0 := fun idx =>
      ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx true (fun c => ω0 c.1)).1.2.2
    let pOf : Fin (T.numSlots - k) → PortIdx T := fun idx => bitPortOf T (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (hQ0_all idx)
    let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ - (runTilePrefix T st0 initSign A_pass k ω).recJ
    let Srest := stepRestCoords T st0 initSign A_pass k hk ω0
    let E_slot : Fin (T.numSlots - k) →
        ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → Matrix (PortIdx T) (PortIdx T) ℂ :=
      fun idx u =>
        let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        if (st.curSt.site x).kind = .coupled ∧ T.allAux = false ∧ T.isLate = true ∧ 1 ≤ s ∧
            omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true then
          let c_t := (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
          Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) - singleSlotJMat T st (pOf idx) c_t (1 - K0 (pOf idx) (pOf idx))⁻¹
        else 0
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    Traces.OpNormLe
      (∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot idx u)
      ((C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
        72 * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)) * T.t ^ Freedman.aStarPar) := by
  intro st hlen hQ0_all pOf T0 K0 Δ Srest E_slot C_row C_T
  classical
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_pos : 0 < C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have htile_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_tile := fun idx =>
    ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx true (fun c => ω0 c.1)).1.2.1
  by_cases hlt_all : T.isLate = true ∧ 1 ≤ s ∧ T.allAux = false
  · obtain ⟨hlate, hs1, ha_f⟩ := hlt_all
    have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) (of_decide_eq_true hlate)
    have hdata : ∀ (idx : Fin (T.numSlots - k)) u, ∃ M0 : Matrix (PortIdx T) (PortIdx T) ℂ,
        let R0 := E_slot idx u - TrialUpdates.hadamard T0 (T0 * M0 * T0)
        let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
        let ω' := stepOverride T st0 initSign A_pass k hk ω0 idx ξ u
        let isE2 := omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
          ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
            omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)
        let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
        (∀ p q, M0 p q ≠ 0 → (st.curSt.site x).kind = .coupled ∧ omegaNextFlip T ω' x = true ∧
          ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0 ∧
          ResetGeom.torusLinfDist H.L x (portSite T q) ≤ (T.B_cap + 1) * T.R0) ∧
        ((¬ isE2 → TrialUpdates.RowSumLe M0 (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar)) ∧
          TrialUpdates.ColSumLe M0 (4 * C_casc * C_B * T.t ^ (-3 * Freedman.uPar))) ∧
         (TrialUpdates.RowSumLe M0 (2 * (C_casc + M_c) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)) ∧
          TrialUpdates.ColSumLe M0 (2 * (C_casc + M_c) * C_B * T.t ^ (-3 * Freedman.uPar) * (H.lam / Real.sqrt T.t)))) ∧
        (∀ a b, ‖R0 b a‖ = ‖R0 a b‖) ∧
        (¬ ((st.curSt.site x).kind = .coupled ∧ omegaNextFlip T ω' x = true) → R0 = 0) ∧
        (∀ a, ((st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true → ¬ isE2 →
          ∑ b : PortIdx T, ‖R0 a b‖ ≤
            (if a ∈ B_x then 4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
              (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
            (4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
              (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
              4 * (C_casc + M_c) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam / Real.sqrt T.t) * C_row +
              (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, TrialUpdates.entryF T0 a p) ∧
          ((st.curSt.site x).kind = .coupled → omegaNextFlip T ω' x = true →
          ∑ b : PortIdx T, ‖R0 a b‖ ≤
            (if a ∈ B_x then 4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) * C_row +
              (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * C_pre ^ 2 * T.t * C_row else 0) +
            (4 * (C_casc + M_c) * C_pre * C_B ^ 2 * T.t ^ (-6 * Freedman.uPar) +
              (M_c ^ 2 + 2) * (H.lam ^ 2 / T.t) * (2 * C_B * C_pre ^ 2 * T.t ^ (1 - 3 * Freedman.uPar)) +
              4 * (C_casc + M_c) ^ 2 * C_B ^ 3 * T.t ^ (-9 * Freedman.uPar) * (H.lam ^ 2 / T.t) * C_row +
              (8 * C_B + 2) * T.t ^ (-3 * Freedman.uPar) * C_row) * ∑ p ∈ B_x, TrialUpdates.entryF T0 a p)) := by
      intro idx u
      set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      set ω' := stepOverride T st0 initSign A_pass k hk ω0 idx ξ u
      by_cases hc : (st.curSt.site x).kind = .coupled ∧ omegaNextFlip T ω' x = true
      · have hx_rem := List.getElem_mem (by rw [hlen]; exact idx.isLt)
        have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hc.1]; decide⟩
        have hcm := hcm_E hx_rem hx_act (htile_all idx) (hQ0_all idx)
        have hct_bd := hcm.2 ⟨hc.1, ha_f⟩
        have hE_eq : E_slot idx u = Δ ω' - singleSlotJMat T st (pOf idx)
            ((((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))
            (1 - K0 (pOf idx) (pOf idx))⁻¹ := by
          dsimp only [E_slot]; exact ite_eq_left ⟨hc.1, ha_f, hlate, hs1, hc.2⟩
        have hrev_br := ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.2 hc.1 ha_f hlate hs1 hc.2
        have hpr2 := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω0 hns idx ξ hx_rem hx_act).2 hlate hs1
        set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
        cases hab : cs.aborted
        · obtain ⟨preN, h1, h2, h3, h4, h5, hJeq, _⟩ := hrev_br.2 hab
          have hdist := bfsCascade_marked_dist_survivor T st0 initSign A_pass k ω0 x hx_rem hc.1 _ hab
          obtain ⟨rep, C_port, ⟨hxZ, hZc, hVZc⟩, ⟨hrepx, hrepV⟩, ⟨hsurv, hTeq, hG's, hCsym⟩, ⟨hCany, hCunm, hCpert⟩, hKinv⟩ :=
            hcp_all hlate hs1 ha_f hx_rem hx_act hc.1 (htile_all idx) (hQ0_all idx) hdist hab preN h1 h2 h3 h4 h5
          have hbi := bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
          have hpert' : ¬ (omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
              ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
                omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z)) →
              cs.marked = {x} ∧ ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
                (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤ C_casc * (cs.queried.card : ℝ) := fun hne2 =>
            let hne := hpr2.2.2 ω' hc.2 hne2
            ⟨hne.2.1, (hCpert ⟨hne.2.1, hne.2.2.1, hne.2.2.2⟩ hxZ).trans (mul_le_mul_of_nonneg_right hCc_ge0 (Nat.cast_nonneg _))⟩
          have hM0_ok := step_J_cascade_err_M0 (invK := (1 - K0 (pOf idx) (pOf idx))⁻¹) hC_pre hCB1 hCc1' hMc1 hpre ht1 hlate (hQ0_all idx) hxZ hbi.2.1
            (hZc.trans (mul_le_mul_of_nonneg_right hCB_ge0 (Real.rpow_nonneg ht_pos.le _))) hrepx hrepV hG's hCsym
            (fun z z' => (hCany z z').trans (mul_le_mul_of_nonneg_right hCc_ge0 (by positivity)))
            (fun z z' hor => (hCunm z z' hor).trans hCc_ge0) hpert' hKinv.1
            (hct_bd.trans (mul_le_mul_of_nonneg_right hMc_ge (by positivity)))
          have hR0_ok := step_J_cascade_err_R0 hC_pre hCB1 hCc1' hMc1 hpre ht1 hlam1 hlate (hQ0_all idx) hxZ hbi.2.1
            (hZc.trans (mul_le_mul_of_nonneg_right hCB_ge0 (Real.rpow_nonneg ht_pos.le _)))
            (hVZc.trans (by nlinarith [Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar)]))
            (fun u => by simp) hrepx hrepV hsurv hTeq
            (fun z z' => (hCany z z').trans (mul_le_mul_of_nonneg_right hCc_ge0 (by positivity)))
            (fun z z' hor => (hCunm z z' hor).trans hCc_ge0) hpert' hKinv.2
            (hct_bd.trans (mul_le_mul_of_nonneg_right hMc_ge (by positivity))) hcm.1 _ hM0_ok.2.2.2.1
          have hΔ_eq_J : Δ ω' = localJIncrement T st preN (Finset.univ.filter fun p : PortIdx T => portSite T p ∈ cs.queried ∧ 0 < tilePortMass2 T st p) := hJeq
          refine ⟨_, fun p q hne => ⟨hc.1, hc.2, (hM0_ok.1 p q hne).1, (hM0_ok.1 p q hne).2⟩, ⟨hM0_ok.2.1, hM0_ok.2.2.1⟩, ?_, fun hn => absurd hc hn, ?_⟩
          · intro a b; rw [hE_eq, hΔ_eq_J]; exact hM0_ok.2.2.2.2 a b
          · intro a; rw [hE_eq, hΔ_eq_J]; exact ⟨fun _ _ hne2 => (hR0_ok a).1 hne2, fun _ _ => (hR0_ok a).2⟩
        · have hJ0 : Δ ω' = 0 := (hrev_br.1 hab).1
          have hisE2 : omegaNextFlip T ω' x = true ∧ (omegaFinalSign T st.savedSign ω' x = st.savedSign x ∨
              ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
                omegaFinalSign T st.savedSign ω' z ≠ st.savedSign z) := by
            by_contra hne2; have := (hpr2.2.2 ω' hc.2 hne2).1; rw [hab] at this; exact Bool.noConfusion this
          have hab_ok := step_J_drift_aborted_ok hC_pre hCB1 hCc1' hMc1 hpre ht1 hlam1 hlate (hQ0_all idx)
            (hct_bd.trans (mul_le_mul_of_nonneg_right hMc_ge (by positivity))) hcm.1
          refine ⟨_, fun p q hne => ⟨hc.1, hc.2, (hab_ok.1 p q hne).1, (hab_ok.1 p q hne).2⟩,
            ⟨fun hne2 => absurd hisE2 hne2, hab_ok.2.1⟩,
            fun a b => by rw [hE_eq, hJ0]; exact hab_ok.2.2.1 a b,
            fun hn => absurd hc hn,
            fun a => ⟨fun _ _ hne2 => absurd hisE2 hne2, fun _ _ => by rw [hE_eq, hJ0]; exact hab_ok.2.2.2 a⟩⟩
      · refine ⟨0, ?_, ⟨fun _ => ⟨fun _ => by simp; positivity, fun _ => by simp; positivity⟩,
          fun _ => by simp; positivity, fun _ => by simp; positivity⟩, ?_, fun _ => by
            dsimp only [E_slot]; rw [ite_eq_right (fun h => hc ⟨h.1, h.2.2.2.2⟩)]; ext a b; simp [TrialUpdates.hadamard],
          fun a => ⟨fun h1 h2 => absurd ⟨h1, h2⟩ hc, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩⟩
        · intro p q hne; simp at hne
        · intro a b; dsimp only [E_slot]; rw [ite_eq_right (fun h => hc ⟨h.1, h.2.2.2.2⟩)]; simp [TrialUpdates.hadamard]
    let M_slot := fun idx u => (hdata idx u).choose
    have hM_lin := step_J_drift_casc_lin_le hC_pre hCB1 (by linarith) (by linarith) st0 initSign k hk ω0 hns hpre hB_le hCB_ge3 ht1 hlate hs1 ha_f ξ M_slot
      (fun idx u p q hne => (hdata idx u).choose_spec.1 p q hne)
      (fun idx u => (hdata idx u).choose_spec.2.1)
    let R_slot := fun idx u => E_slot idx u - TrialUpdates.hadamard T0 (T0 * M_slot idx u * T0)
    have hR_rem := step_J_drift_casc_rem_le hC_pre hCB1 hCc1' hMc1 st0 initSign k hk ω0 hns hpre hB_le hCB_ge3 ht1 hlam1 hlate hs1 ξ R_slot
      (fun idx u a b => (hdata idx u).choose_spec.2.2.1 a b)
      (fun idx u h => (hdata idx u).choose_spec.2.2.2.1 h)
      (fun idx u a h1 h2 h3 => ((hdata idx u).choose_spec.2.2.2.2 a).1 h1 h2 h3)
      (fun idx u a h1 h2 => ((hdata idx u).choose_spec.2.2.2.2 a).2 h1 h2)
    have hsum_eq : ∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot idx u =
        TrialUpdates.hadamard T0 (T0 * (∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • M_slot idx u) * T0) +
        ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • R_slot idx u := by
      have hlin_h : TrialUpdates.hadamard T0 (T0 * (∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • M_slot idx u) * T0) =
          ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • TrialUpdates.hadamard T0 (T0 * M_slot idx u * T0) := by
        ext a b; simp only [TrialUpdates.hadamard, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum, Complex.real_smul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hlin_h, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← smul_add]; dsimp only [R_slot]; congr 1; abel
    rw [hsum_eq]; simpa only [add_mul] using Traces.opNormLe_add hM_lin hR_rem
  · have hE0 : ∀ idx u, E_slot idx u = 0 := fun idx u => by dsimp only [E_slot]; exact ite_eq_right fun h => hlt_all ⟨h.2.2.1, h.2.2.2.1, h.2.1⟩
    simp only [hE0, smul_zero, Finset.sum_const_zero]
    have hB_nn : 0 ≤ (C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
        72 * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)) * T.t ^ Freedman.aStarPar :=
      mul_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg hCrow_pos.le hCT_pos.le)
          (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (pow_nonneg (by linarith) 3))))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg (by linarith) 5))
          (add_nonneg (add_nonneg (sq_nonneg _) hCrow_pos.le) zero_le_one)))
        (Real.rpow_nonneg ht_pos.le _)
    exact ⟨hB_nn, fun u => by
      rw [Matrix.zero_mulVec, show Traces.vecNorm (0 : PortIdx T → ℂ) = 0 by simp [Traces.vecNorm, Traces.vecNormSq]]
      exact mul_nonneg hB_nn (Traces.vecNorm_nonneg u)⟩

/-- Helper B2 for `step_J_moments`: unstopped one-step `J` drift sum bound. -/
private lemma step_J_drift_unstopped {B_cap : ℕ} {C_pre A_pass C_c1 C_c2 C_cmax C_B0 C_casc0 C_B C_casc M_c t_c lam_c t_casc lam_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCc1 : 0 < C_c1) (hCc2 : 0 < C_c2)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc) (hMc1 : 1 ≤ M_c) (hMc_ge : C_cmax ≤ M_c)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB_le : T.B_cap ≤ B_cap) (_ht_c : T.t ≤ t_c) (_ht_cs : T.t ≤ t_casc) (ht1 : T.t ≤ 1)
    (_hlam_c : H.lam ≤ lam_c) (_hlam_cs : H.lam ≤ lam_casc) (hlam1 : H.lam ≤ 1)
    (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (hcm_all : ∀ {x : Torus3D H.L}, let st := runTilePrefix T st0 initSign A_pass k ω0
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → ∀ (hx_Q0 : x ∈ T.Q_0),
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      (1 - K0 p_bit p_bit ≠ 0) ∧ ‖(1 - K0 p_bit p_bit)⁻¹ - 1‖ ≤ 2 * C_pre ^ 2 * T.t ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 ∧
      ((∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q) ≠ 0) ∧
      (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
        (∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖) ∧
        ‖((2⁻¹ : ℝ) : ℂ) * ((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          (auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))‖ ≤
          C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
        ‖((2⁻¹ : ℝ) : ℂ) * (((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) ^ 2 +
          ((auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) ^ 2) - 1‖ ≤
          C_c2 * T.t ^ Freedman.aStarPar) ∧
      (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
        let c_id : Bool → ℂ := fun fl =>
          (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        (∀ fl : Bool,
          let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
          1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
          1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
        ‖c_id true‖ ≤ C_cmax * (H.lam / Real.sqrt T.t) ∧
        ‖∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * c_id fl‖ ≤ C_c1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧
        ‖(∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * (c_id fl) ^ 2) - 1‖ ≤ C_c2 * T.t ^ Freedman.aStarPar))
    (hcp_all : T.isLate = true → 1 ≤ s → T.allAux = false →
      ∀ {x : Torus3D H.L} {ω' : TileOmega P H T},
      let st := runTilePrefix T st0 initSign A_pass k ω0
      (_hx_rem : x ∈ st.remSlots) → (_hx_act : x ∈ st.curSt.activeSet) → (_hx_c : (st.curSt.site x).kind = .coupled) →
      (_hx_tile : x ∈ T.Q_tile) → (hx_Q0 : x ∈ T.Q_0) →
      let elig := st.curSt.activeSet \ st.curSt.pendingSet
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
      let Z := cs.queried
      let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      let siteNew : Torus3D H.L → SiteData := fun i =>
        if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
      let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
      (∀ z ∈ cs.marked, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i) →
      cs.aborted = false →
      ∀ (preNext : TileExecState P H T),
        preNext.curSt = { st.curSt with site := siteNew } →
        preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
        preNext.sqrtA = st.sqrtA →
        preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
        (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
      ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
        (x ∈ Z ∧ (Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        (rep x = bitPortOf T x hx_Q0 ∧ ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
        ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
          (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
            tilePortT T preNext a b - tilePortT T st a b =
              -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
          preNext.fullGᵀ = preNext.fullG ∧ (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
        ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
          (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc0) ∧
          ((cs.marked = {x} ∧ finSign x = !(st.savedSign x) ∧ ∀ z ∈ Z, z ≠ x → finSign z = st.savedSign z) →
            ∀ (hxZ : x ∈ Z), ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ≤
              C_casc0 * (Z.card : ℝ))) ∧
        (let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1;
          MK * MK⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, ‖MK⁻¹ a b‖ ≤ 2)) :
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    let M1 : ℝ := 2 * C_c1; let M2 : ℝ := C_c2 + 2 * C_pre ^ 2
    let C_mJ : ℝ := (C_row * C_T * M1 + 3 * C_row * C_pre * M1 + C_row ^ 2 * M2) +
      C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
      72 * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ - (runTilePrefix T st0 initSign A_pass k ω).recJ
    ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u)‖ ≤
      C_mJ * T.t ^ Freedman.aStarPar := by
  intro C_row C_T M1 M2 C_mJ Δ
  classical
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_pos : 0 < C_T := by have := P.hq0; have := P.hcr_pos; positivity
  set st := runTilePrefix T st0 initSign A_pass k ω0
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω0
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).2
  have hQ0_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_0 := fun idx =>
    hpre.hrem_sub_Q0 _ (List.getElem_mem (by rw [hlen]; exact idx.isLt))
  have htile_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_tile := fun idx =>
    (runTilePrefix_slot_and_guard_invariants T st0 initSign A_pass k ω0).1 _ (List.getElem_mem (by rw [hlen]; exact idx.isLt))
  let pOf : Fin (T.numSlots - k) → PortIdx T := fun idx => bitPortOf T (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (hQ0_all idx)
  have hpOf_inj : Function.Injective pOf := tile_rem_bitPort_inj hnd hlen hQ0_all
  set T0 := tilePortT T st; set K0 := TrialUpdates.entryK T0
  let m1_slot : Fin (T.numSlots - k) → ℂ := fun idx =>
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    if (st.curSt.site x).kind = .terminal then 0
    else if (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true then
      -2 * (((2⁻¹ : ℝ) : ℂ) * ((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
        (auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)))
    else -2 * ∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) *
      ((((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) /
        (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ))
  let m2_slot : Fin (T.numSlots - k) → ℂ := fun idx =>
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    if (st.curSt.site x).kind = .terminal then 0
    else if (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true then
      ((2⁻¹ : ℝ) : ℂ) * (((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) ^ 2 +
        ((auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) ^ 2) - (1 - K0 (pOf idx) (pOf idx))⁻¹
    else (∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) *
      ((((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) /
        (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) ^ 2) -
      (1 - K0 (pOf idx) (pOf idx))⁻¹
  let m1_p : PortIdx T → ℂ := fun p => if h : ∃ idx, pOf idx = p then m1_slot h.choose else 0
  let m2_p : PortIdx T → ℂ := fun p => if h : ∃ idx, pOf idx = p then m2_slot h.choose else 0
  let IdealMat : Matrix (PortIdx T) (PortIdx T) ℂ := Matrix.of fun a b =>
    ∑ p : PortIdx T, if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ p ∧ b ≠ p then
      m1_p p * T0 a b * T0 a p * T0 p b + m2_p p * K0 a p * K0 p b else 0
  have hm12_bd : (∀ p, ‖m1_p p‖ ≤ M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar) ∧ (∀ p, ‖m2_p p‖ ≤ M2 * T.t ^ Freedman.aStarPar) := by
    have hslot : ∀ idx, ‖m1_slot idx‖ ≤ M1 * Real.sqrt T.t * T.t ^ Freedman.aStarPar ∧ ‖m2_slot idx‖ ≤ M2 * T.t ^ Freedman.aStarPar := fun idx => by
      set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      by_cases hkt : (st.curSt.site x).kind = .terminal
      · simp [m1_slot, m2_slot, x, hkt]; constructor <;> positivity
      · have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
        have hcm := hcm_all (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act (htile_all idx) (hQ0_all idx)
        have ht_a : T.t ≤ T.t ^ Freedman.aStarPar := by
          conv_lhs => rw [← Real.rpow_one T.t]
          exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
        by_cases hka : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
        · have haux := hcm.2.2.2.2.1 hka
          dsimp only [m1_slot, m2_slot]; rw [ite_eq_right hkt, ite_eq_left hka, ite_eq_right hkt, ite_eq_left hka]
          refine ⟨?_, ?_⟩
          · rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]; dsimp only [M1]; linarith [haux.2.1]
          · set s2 : ℂ := ((2⁻¹ : ℝ) : ℂ) * (((auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) ^ 2 +
              ((auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) ^ 2)
            rw [show s2 - (1 - K0 (pOf idx) (pOf idx))⁻¹ = (s2 - 1) - ((1 - K0 (pOf idx) (pOf idx))⁻¹ - 1) by ring]
            have h1 := (norm_sub_le (s2 - 1) ((1 - K0 (pOf idx) (pOf idx))⁻¹ - 1)).trans (add_le_add haux.2.2 hcm.2.1)
            dsimp only [M2]; nlinarith [mul_le_mul_of_nonneg_left ht_a (by positivity : 0 ≤ 2 * C_pre ^ 2)]
        · have hkc : (st.curSt.site x).kind = .coupled := by
            cases hk_x : (st.curSt.site x).kind with
            | terminal => exact absurd hk_x hkt
            | auxiliary => exact absurd (Or.inl hk_x) hka
            | coupled => rfl
          have ha_f : T.allAux = false := Bool.eq_false_iff.mpr fun h => hka (Or.inr h)
          have hcoup := hcm.2.2.2.2.2 ⟨hkc, ha_f⟩
          dsimp only [m1_slot, m2_slot]; rw [ite_eq_right hkt, ite_eq_right hka, ite_eq_right hkt, ite_eq_right hka]
          refine ⟨?_, ?_⟩
          · rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]; dsimp only [M1]; linarith [hcoup.2.2.1]
          · set s2 : ℂ := ∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) *
              ((((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) /
                (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) ^ 2
            rw [show s2 - (1 - K0 (pOf idx) (pOf idx))⁻¹ = (s2 - 1) - ((1 - K0 (pOf idx) (pOf idx))⁻¹ - 1) by ring]
            have h1 := (norm_sub_le (s2 - 1) ((1 - K0 (pOf idx) (pOf idx))⁻¹ - 1)).trans (add_le_add hcoup.2.2.2 hcm.2.1)
            dsimp only [M2]; nlinarith [mul_le_mul_of_nonneg_left ht_a (by positivity : 0 ≤ 2 * C_pre ^ 2)]
    exact ⟨fun p => by dsimp only [m1_p]; split_ifs with h; exact (hslot h.choose).1; rw [norm_zero]; positivity,
      fun p => by dsimp only [m2_p]; split_ifs with h; exact (hslot h.choose).2; rw [norm_zero]; positivity⟩
  have hIdeal_op := step_J_drift_ideal_le hC_pre (by positivity) (by positivity) hpre ht1 m1_p m2_p hm12_bd.1 hm12_bd.2
  let E_slot : Bool → Fin (T.numSlots - k) →
      ((c : {c // c ∈ Srest}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) → Matrix (PortIdx T) (PortIdx T) ℂ :=
    fun ξ idx u =>
      let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
      if (st.curSt.site x).kind = .coupled ∧ T.allAux = false ∧ T.isLate = true ∧ 1 ≤ s ∧
          omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true then
        let c_t := (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) - singleSlotJMat T st (pOf idx) c_t (1 - K0 (pOf idx) (pOf idx))⁻¹
      else 0
  have hsplit_sum :
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
      IdealMat + (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u := by
    have hIdeal_idx : IdealMat = ∑ idx : Fin (T.numSlots - k), Matrix.of fun a b =>
        if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx then
          m1_slot idx * T0 a b * T0 a (pOf idx) * T0 (pOf idx) b + m2_slot idx * K0 a (pOf idx) * K0 (pOf idx) b else 0 := by
      ext a b; simp only [IdealMat, Matrix.of_apply, Matrix.sum_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pOf)) (fun p _ hnot => by
        have hne : ¬∃ idx, pOf idx = p := fun ⟨idx, h⟩ => hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, h⟩)
        simp [m1_p, m2_p, hne])]
      rw [Finset.sum_image (fun i _ j _ h => hpOf_inj h)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hex : ∃ i, pOf i = pOf idx := ⟨idx, rfl⟩
      have hch : hex.choose = idx := hpOf_inj hex.choose_spec
      simp only [m1_p, m2_p, dite_eq_left hex, hch]
    rw [hIdeal_idx, Finset.sum_comm (s := (Finset.univ : Finset Bool)), Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    have hslot_eq : (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
        (Matrix.of fun a b => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx then
          m1_slot idx * T0 a b * T0 a (pOf idx) * T0 (pOf idx) b + m2_slot idx * K0 a (pOf idx) * K0 (pOf idx) b else 0) +
        (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u := by
      by_cases hkt : (st.curSt.site x).kind = .terminal
      · have hΔ0 : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) = 0 := fun ξ u =>
          ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.1 hkt |>.1
        have hE0 : ∀ ξ u, E_slot ξ idx u = 0 := fun ξ u => by dsimp only [E_slot]; rw [ite_eq_right (fun h => by rw [hkt] at h; exact absurd h.1 (by decide))]
        ext a b; simp [hΔ0, hE0, m1_slot, m2_slot, x, hkt]
      · have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
        have hcm := hcm_all (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act (htile_all idx) (hQ0_all idx)
        by_cases hka : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
        · have hE0 : ∀ ξ u, E_slot ξ idx u = 0 := fun ξ u => by
            dsimp only [E_slot]; refine ite_eq_right fun h => ?_
            rcases hka with ha1 | ha2
            · rw [ha1] at h; exact absurd h.1 (by decide)
            · rw [ha2] at h; exact absurd h.2.1 (by decide)
          have hΔ_s : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
              singleSlotJMat T st (pOf idx) ((auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)) (1 - K0 (pOf idx) (pOf idx))⁻¹ := fun ξ u => by
            ext a b; dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.1 (hQ0_all idx) hkt hka |>.1]
            refine (step_single_slot_J_L_bridge hpre hnd (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act (hQ0_all idx) hcm.1 hcm.2.2.2.1 ?_).1 a b
            exact Or.inl ⟨hka, ξ, rfl, (hcm.2.2.2.2.1 hka).1 ξ, rfl, rfl, rfl, rfl, rfl⟩
          have hrc : ∀ (M : Matrix (PortIdx T) (PortIdx T) ℂ),
              ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1, (∏ c, (tileP T).margin c.1 (u c)) • M = M := fun M => by
            rw [← Finset.sum_smul, rest_prob_sum_one T st0 initSign A_pass k hk ω0, one_smul]
          simp_rw [hE0, smul_zero, Finset.sum_const_zero, smul_zero, add_zero, hΔ_s, hrc]
          ext a b
          rw [Matrix.smul_apply, Matrix.sum_apply, Fintype.sum_bool]
          dsimp only [singleSlotJMat, Matrix.of_apply]
          by_cases hc : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx
          · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
            dsimp only [m1_slot, m2_slot]
            rw [ite_eq_right hkt, ite_eq_left hka, ite_eq_right hkt, ite_eq_left hka]
            simp [Complex.real_smul]; ring
          · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero, smul_zero]
        · have hkc : (st.curSt.site x).kind = .coupled := by
            cases hk_x : (st.curSt.site x).kind with
            | terminal => exact absurd hk_x hkt
            | auxiliary => exact absurd (Or.inl hk_x) hka
            | coupled => rfl
          have ha_f : T.allAux = false := Bool.eq_false_iff.mpr fun h => hka (Or.inr h)
          have hcmc := hcm.2.2.2.2.2 ⟨hkc, ha_f⟩
          let c_of : Bool → ℂ := fun b =>
            (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) /
              (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) b).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
          have hΔ_decomp : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
              singleSlotJMat T st (pOf idx) (c_of (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x)) (1 - K0 (pOf idx) (pOf idx))⁻¹ +
              E_slot ξ idx u := fun ξ u => by
            by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true
            · dsimp only [E_slot]; rw [ite_eq_left ⟨hkc, ha_f, hrev.1, hrev.2.1, hrev.2.2⟩, hrev.2.2]; abel
            · dsimp only [E_slot]; rw [ite_eq_right (fun h => hrev ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩), add_zero]
              ext a b; dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.1 (hQ0_all idx) hkc ha_f hrev |>.1]
              set f_n := omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x
              refine (step_single_slot_J_L_bridge hpre hnd (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act (hQ0_all idx) hcm.1 hcm.2.2.2.1 ?_).1 a b
              exact Or.inr ⟨hkc, f_n, rfl, (hcmc.1 f_n).1, (hcmc.1 f_n).2, rfl, rfl, rfl, rfl, rfl⟩
          have hm1_eq : m1_slot idx = -2 * ∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * c_of b := by
            dsimp only [m1_slot, c_of]; rw [ite_eq_right hkt, ite_eq_right hka]
          have hm2_eq : m2_slot idx = (∑ b : Bool, (Replay.flipStepWeight P.q s b : ℂ) * c_of b ^ 2) - (1 - K0 (pOf idx) (pOf idx))⁻¹ := by
            dsimp only [m2_slot, c_of]; rw [ite_eq_right hkt, ite_eq_right hka]
          have hξ_eq : ∀ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
              (Matrix.of fun a b => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx then
                m1_slot idx * T0 a b * T0 a (pOf idx) * T0 (pOf idx) b + m2_slot idx * K0 a (pOf idx) * K0 (pOf idx) b else 0) +
              ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u := fun ξ => by
            simp_rw [hΔ_decomp ξ, smul_add, Finset.sum_add_distrib]; congr 1
            rw [(rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω0 hns idx ξ (List.getElem_mem (by rw [hlen]; exact idx.isLt)) hx_act).1
              (fun b => singleSlotJMat T st (pOf idx) (c_of b) (1 - K0 (pOf idx) (pOf idx))⁻¹)]
            ext a b
            have hL : (∑ fl : Bool, Replay.flipStepWeight P.q s fl • singleSlotJMat T st (pOf idx) (c_of fl) (1 - K0 (pOf idx) (pOf idx))⁻¹) a b =
                ∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * singleSlotJMat T st (pOf idx) (c_of fl) (1 - K0 (pOf idx) (pOf idx))⁻¹ a b := by
              simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
            rw [hL, Matrix.of_apply, hm1_eq, hm2_eq]; dsimp only [singleSlotJMat]
            by_cases hc : 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st b ∧ a ≠ pOf idx ∧ b ≠ pOf idx
            · simp only [ite_eq_left hc]
              have hsum1 : ∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) = 1 := by
                have h1 : ∑ fl : Bool, Replay.flipStepWeight P.q s fl = 1 := by rw [Fintype.sum_bool]; simp [Replay.flipStepWeight]
                exact_mod_cast h1
              simp_rw [mul_add, Finset.sum_add_distrib]
              have hl : ∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * (-2 * c_of fl * T0 a b * T0 a (pOf idx) * T0 (pOf idx) b) =
                  (-2 * ∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * c_of fl) * T0 a b * T0 a (pOf idx) * T0 (pOf idx) b := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
              have hr : ∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * ((c_of fl ^ 2 - (1 - K0 (pOf idx) (pOf idx))⁻¹) * K0 a (pOf idx) * K0 (pOf idx) b) =
                  ((∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * c_of fl ^ 2) - (1 - K0 (pOf idx) (pOf idx))⁻¹) * K0 a (pOf idx) * K0 (pOf idx) b := by
                have hsub : ∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * (c_of fl ^ 2 - (1 - K0 (pOf idx) (pOf idx))⁻¹) =
                    (∑ fl : Bool, (Replay.flipStepWeight P.q s fl : ℂ) * c_of fl ^ 2) - (1 - K0 (pOf idx) (pOf idx))⁻¹ := by
                  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
                rw [← hsub, Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
              rw [hl, hr]
            · simp only [ite_eq_right hc, mul_zero, Finset.sum_const_zero]
          simp_rw [hξ_eq, Finset.sum_add_distrib, smul_add, Fintype.sum_bool, ← two_smul ℝ, smul_smul]; norm_num
    exact hslot_eq
  have hE_op : ∀ ξ : Bool, Traces.OpNormLe
      (∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u)
      ((C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
        72 * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)) * T.t ^ Freedman.aStarPar) := fun ξ =>
    step_J_drift_unstopped_E hC_pre hCB1 hCB_ge0 hCB_ge3 hCc1' hCc_ge0 hMc1 hMc_ge st0 initSign
      hB_le ht1 hlam1 k hk ω0 hns hpre
      (fun hxr hxa hxt hx0 =>
        let h := hcm_all hxr hxa hxt hx0
        ⟨h.2.2.1, fun hc => (h.2.2.2.2.2 hc).2.1⟩)
      hcp_all ξ
  rw [hsplit_sum]
  have havg : Traces.OpNormLe ((2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u)
      ((C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
        72 * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)) * T.t ^ Freedman.aStarPar) := by
    rw [Fintype.sum_bool]
    have h1 := Traces.opNormLe_add (hE_op true) (hE_op false)
    have h2 := Traces.opNormLe_smul ((2⁻¹ : ℝ) : ℂ) h1
    have hsm_eq : (2⁻¹ : ℝ) • (∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot true idx u +
        ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot false idx u) =
        ((2⁻¹ : ℝ) : ℂ) • (∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot true idx u +
        ∑ idx, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot false idx u) := by
      ext a b; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hsm_eq]; refine Traces.opNormLe_mono h2 ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; linarith
  have htot : Traces.OpNormLe (IdealMat + (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ idx : Fin (T.numSlots - k), ∑ u, (∏ c, (tileP T).margin c.1 (u c)) • E_slot ξ idx u)
      (C_mJ * T.t ^ Freedman.aStarPar) :=
    Traces.opNormLe_mono (Traces.opNormLe_add hIdeal_op havg) (by dsimp only [C_mJ]; linarith)
  exact (opNormLe_iff_l2_opNorm_le _ htot.1).mp htot

/-- Non-late branch helper extracted from `step_J_var_coupled_slot`. -/
private lemma step_J_var_coupled_nonlate {C_pre A_pass C_c2 C_c4 : ℝ}
    (hCc2 : 0 < C_c2) (hCc4 : 0 < C_c4)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (ht1 : T.t ≤ 1) (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (hx_Q0 : (runTilePrefix T st0 initSign A_pass k ω0).remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt) ∈ T.Q_0)
    (hkc : ((runTilePrefix T st0 initSign A_pass k ω0).curSt.site ((runTilePrefix T st0 initSign A_pass k ω0).remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt))).kind = .coupled)
    (ha_f : T.allAux = false) (hlate_s : ¬(T.isLate = true ∧ 1 ≤ s))
    (hcm_slot :
      let st := runTilePrefix T st0 initSign A_pass k ω0
      let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let c_id : Bool → ℂ := fun fl =>
        (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
      (1 - K0 p_bit p_bit ≠ 0) ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 ∧
      ((∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q) ≠ 0) ∧
      (∀ fl : Bool,
        let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
        1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
        1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
      ‖c_id false‖ ≤ 2 ∧
      (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar)) ∧
      |(∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
      (∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) ≤ C_c4 * H.lam ^ 2 / T.t)
    (b : PortIdx T → ℂ)
    (hsingle_vec :
      let st := runTilePrefix T st0 initSign A_pass k ω0
      let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0
      let L_b := Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then -2 * T0 a j * T0 a p_bit * T0 p_bit j else 0) *ᵥ b)
      let Q_b := Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then K0 a p_bit * K0 p_bit j else 0) *ᵥ b)
      ∀ (c_val invK : ℂ), Traces.vecNormSq (singleSlotJMat T st p_bit c_val invK *ᵥ b) ≤
        2 * ‖c_val‖ ^ 2 * L_b + 2 * ‖c_val ^ 2 - invK‖ ^ 2 * Q_b) :
    let st := runTilePrefix T st0 initSign A_pass k ω0
    let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
    let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0
    let W1 : ℝ := 2 * (1 + C_c2) + 8; let W2 : ℝ := 4 * (C_c4 + 20)
    let L_b := Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then -2 * T0 a j * T0 a p_bit * T0 p_bit j else 0) *ᵥ b)
    let Q_b := Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then K0 a p_bit * K0 p_bit j else 0) *ᵥ b)
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ - (runTilePrefix T st0 initSign A_pass k ω).recJ
    ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
      W1 * L_b + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b := by
  intro st x p_bit T0 K0 W1 W2 L_b Q_b Δ
  have ht_pos := T.t_pos
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).2
  have hx_rem : x ∈ st.remSlots := List.getElem_mem (by rw [hlen]; exact idx.isLt)
  have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkc]; decide⟩
  have hge1_a : (1 : ℝ) ≤ T.t ^ (2 * Freedman.aPar - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
  have hL_nn : 0 ≤ L_b := Traces.vecNormSq_nonneg _
  have hQ_nn : 0 ≤ Q_b := Traces.vecNormSq_nonneg _
  let c_id : Bool → ℂ := fun fl =>
    (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
      (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
  have hΔ_s : ∀ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) =
      singleSlotJMat T st p_bit (c_id (omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x)) (1 - K0 p_bit p_bit)⁻¹ := fun u => by
    ext a j; dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.1 hx_Q0 hkc ha_f (fun h => hlate_s ⟨h.1, h.2.1⟩) |>.1]
    set fl := omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x
    refine (step_single_slot_J_L_bridge hpre hnd hx_rem hx_act hx_Q0 hcm_slot.1 hcm_slot.2.2.1 ?_).1 a j
    exact Or.inr ⟨hkc, fl, rfl, (hcm_slot.2.2.2.1 fl).1, (hcm_slot.2.2.2.1 fl).2, rfl, rfl, rfl, rfl, rfl⟩
  simp_rw [hΔ_s]
  have hmarg := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω0 hns idx ξ hx_rem hx_act).1
    (fun fl => Traces.vecNormSq (singleSlotJMat T st p_bit (c_id fl) (1 - K0 p_bit p_bit)⁻¹ *ᵥ b))
  simp only [smul_eq_mul] at hmarg; rw [hmarg]
  have hsum1 : ∑ fl : Bool, Replay.flipStepWeight P.q s fl = 1 := by rw [Fintype.sum_bool]; simp [Replay.flipStepWeight]
  have h2c : ∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2 ≤ 1 + C_c2 := by
    have hta : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    have hmul := mul_le_mul_of_nonneg_left hta hCc2.le
    linarith [(abs_le.mp hcm_slot.2.2.2.2.2.2.1).2]
  have h4c : ∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4 ≤ C_c4 * T.t ^ (2 * Freedman.aPar - 1) := by
    have hhl := hcm_slot.2.2.2.2.2.1 hlate_s
    calc _ ≤ C_c4 * H.lam ^ 2 / T.t := hcm_slot.2.2.2.2.2.2.2
      _ ≤ C_c4 * T.t ^ (2 * Freedman.aPar) / T.t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhl hCc4.le) ht_pos.le
      _ = C_c4 * T.t ^ (2 * Freedman.aPar - 1) := by
          rw [mul_div_assoc]; congr 1
          conv_lhs => rhs; rw [← Real.rpow_one T.t]
          exact (Real.rpow_sub ht_pos _ _).symm
  have hpt_fl : ∀ fl : Bool, Traces.vecNormSq (singleSlotJMat T st p_bit (c_id fl) (1 - K0 p_bit p_bit)⁻¹ *ᵥ b) ≤
      2 * ‖c_id fl‖ ^ 2 * L_b + 4 * (‖c_id fl‖ ^ 4 + 4) * Q_b := fun fl => by
    refine (hsingle_vec _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hQ_nn))
    have h1 : ‖c_id fl ^ 2 - (1 - K0 p_bit p_bit)⁻¹‖ ≤ ‖c_id fl‖ ^ 2 + 2 :=
      (norm_sub_le (c_id fl ^ 2) _).trans (add_le_add (by rw [norm_pow]) hcm_slot.2.1)
    have h2 : ‖c_id fl ^ 2 - (1 - K0 p_bit p_bit)⁻¹‖ ^ 2 ≤ (‖c_id fl‖ ^ 2 + 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4eq : ‖c_id fl‖ ^ 4 = (‖c_id fl‖ ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (‖c_id fl‖ ^ 2 - 2)]
  calc ∑ fl : Bool, Replay.flipStepWeight P.q s fl * Traces.vecNormSq (singleSlotJMat T st p_bit (c_id fl) (1 - K0 p_bit p_bit)⁻¹ *ᵥ b)
      ≤ ∑ fl : Bool, Replay.flipStepWeight P.q s fl * (2 * ‖c_id fl‖ ^ 2 * L_b + 4 * (‖c_id fl‖ ^ 4 + 4) * Q_b) :=
        Finset.sum_le_sum fun fl _ => mul_le_mul_of_nonneg_left (hpt_fl fl) (Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 s fl)
    _ = (2 * ∑ fl, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) * L_b +
        (4 * (∑ fl, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) + 16 * ∑ fl, Replay.flipStepWeight P.q s fl) * Q_b := by
        simp only [Fintype.sum_bool]; ring
    _ ≤ _ := by
        rw [hsum1, mul_one]
        have h1 : 2 * ∑ fl, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2 ≤ W1 := by dsimp only [W1]; linarith
        have h2 : 4 * (∑ fl, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) + 16 ≤ W2 * T.t ^ (2 * Freedman.aPar - 1) := by
          dsimp only [W2]
          have h2a := mul_le_mul_of_nonneg_left h4c (by norm_num : (0 : ℝ) ≤ 4)
          have h2b := mul_le_mul_of_nonneg_left hge1_a (by norm_num : (0 : ℝ) ≤ 16)
          have h64 : (0 : ℝ) ≤ 64 * T.t ^ (2 * Freedman.aPar - 1) := mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _)
          linarith [show 4 * (C_c4 + 20) * T.t ^ (2 * Freedman.aPar - 1) =
            4 * (C_c4 * T.t ^ (2 * Freedman.aPar - 1)) + 16 * T.t ^ (2 * Freedman.aPar - 1) + 64 * T.t ^ (2 * Freedman.aPar - 1) by ring]
        linarith [mul_le_mul_of_nonneg_right h1 hL_nn, mul_le_mul_of_nonneg_right h2 hQ_nn]

/-- Coupled-slot variance helper extracted from `step_J_var_unstopped`. -/
private lemma step_J_var_coupled_slot {C_pre A_pass C_8 C_c2 C_c4 C_B0 C_casc0 C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCc2 : 0 < C_c2) (hCc4 : 0 < C_c4)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (hgram : ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T (runTilePrefix T st0 initSign A_pass k ω0) i p) * tilePortT T (runTilePrefix T st0 initSign A_pass k ω0))
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (idx : Fin (T.numSlots - k)) (ξ : Bool)
    (hx_Q0 : (runTilePrefix T st0 initSign A_pass k ω0).remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt) ∈ T.Q_0)
    (hkc : ((runTilePrefix T st0 initSign A_pass k ω0).curSt.site ((runTilePrefix T st0 initSign A_pass k ω0).remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt))).kind = .coupled)
    (ha_f : T.allAux = false)
    (hcm_slot :
      let st := runTilePrefix T st0 initSign A_pass k ω0
      let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      let c_id : Bool → ℂ := fun fl =>
        (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
          (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
      (1 - K0 p_bit p_bit ≠ 0) ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 ∧
      ((∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q) ≠ 0) ∧
      (∀ fl : Bool,
        let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
        1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
        1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
      ‖c_id false‖ ≤ 2 ∧
      (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar)) ∧
      |(∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
      (∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) ≤ C_c4 * H.lam ^ 2 / T.t)
    (hcp_slot : T.isLate = true → 1 ≤ s →
      ∀ {ω' : TileOmega P H T},
      let st := runTilePrefix T st0 initSign A_pass k ω0
      let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
      let elig := st.curSt.activeSet \ st.curSt.pendingSet
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
      let Z := cs.queried
      let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      let siteNew : Torus3D H.L → SiteData := fun i =>
        if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
      let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
      (∀ z ∈ cs.marked, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i) →
      cs.aborted = false →
      ∀ (preNext : TileExecState P H T),
        preNext.curSt = { st.curSt with site := siteNew } →
        preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
        preNext.sqrtA = st.sqrtA →
        preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
        (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
      ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
        ((Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        (∀ z ∈ Z, portSite T (rep z) = z) ∧
        (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
          tilePortT T preNext a b - tilePortT T st a b =
            -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
        (∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
        (∀ a b : {v // v ∈ V_Z}, ‖((1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1)⁻¹) a b‖ ≤ 2))
    (b : PortIdx T → ℂ) :
    let st := runTilePrefix T st0 initSign A_pass k ω0
    let x := st.remSlots[idx.val]'(by rw [(runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le]; exact idx.isLt)
    let p_bit := bitPortOf T x hx_Q0
    let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let W1 : ℝ := 2 * (1 + C_c2) + 8; let W2 : ℝ := 4 * (C_c4 + 20)
    let L_b := Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then -2 * T0 a j * T0 a p_bit * T0 p_bit j else 0) *ᵥ b)
    let Q_b := Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then K0 a p_bit * K0 p_bit j else 0) *ᵥ b)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ - (runTilePrefix T st0 initSign A_pass k ω).recJ
    ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
      (W1 * L_b + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b) +
      (24 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
        6 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) +
        96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar)) *
      ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2 := by
  intro st x p_bit T0 K0 F0 C_row C_H W1 W2 L_b Q_b B_x Δ
  classical
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).2
  have hx_rem : x ∈ st.remSlots := List.getElem_mem (by rw [hlen]; exact idx.isLt)
  have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkc]; decide⟩
  have hge1_a : (1 : ℝ) ≤ T.t ^ (2 * Freedman.aPar - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
  have hL_nn : 0 ≤ L_b := Traces.vecNormSq_nonneg _
  have hQ_nn : 0 ≤ Q_b := Traces.vecNormSq_nonneg _
  have hSb_nn : 0 ≤ ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB_nn : 0 ≤ (24 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
      6 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) +
      96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar)) *
      ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2 := mul_nonneg (by positivity) hSb_nn
  have hsingle_vec : ∀ (c invK : ℂ), Traces.vecNormSq (singleSlotJMat T st p_bit c invK *ᵥ b) ≤ 2 * ‖c‖ ^ 2 * L_b + 2 * ‖c ^ 2 - invK‖ ^ 2 * Q_b := fun c invK => by
    have hmat : singleSlotJMat T st p_bit c invK = c • (Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then -2 * T0 a j * T0 a p_bit * T0 p_bit j else 0) +
        (c ^ 2 - invK) • (Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then K0 a p_bit * K0 p_bit j else 0) := by
      ext a b'; simp only [singleSlotJMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> ring
    rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    dsimp only [L_b, Q_b]; unfold Traces.vecNormSq; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set v1 : ℂ := ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then -2 * T0 a j * T0 a p_bit * T0 p_bit j else 0) *ᵥ b) a
    set v2 : ℂ := ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p_bit ∧ j ≠ p_bit then K0 a p_bit * K0 p_bit j else 0) *ᵥ b) a
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c * v1) ((c ^ 2 - invK) * v2)) 2
    rw [norm_mul, norm_mul] at htri
    nlinarith [sq_nonneg (‖c‖ * ‖v1‖ - ‖c ^ 2 - invK‖ * ‖v2‖), mul_pow ‖c‖ ‖v1‖ 2, mul_pow ‖c ^ 2 - invK‖ ‖v2‖ 2]
  let c_id : Bool → ℂ := fun fl =>
    (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
      (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
  by_cases hlate_s : T.isLate = true ∧ 1 ≤ s
  · have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate_s.1
    have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
    have hpr := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω0 hns idx ξ hx_rem hx_act).2 hlate_s.1 hlate_s.2
    have hE1 := rest_prob_E1_eq T st0 initSign A_pass k hk ω0 hns idx ξ hx_rem hx_act
    set Sb := ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2
    have hpt_u : ∀ u, Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
        (W1 * L_b + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b) +
        (if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true then
          ((H.lam ^ 2 / T.t) * (12 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
            3 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar)) +
          (96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar))) * Sb else 0) := fun u => by
      set ω' := stepOverride T st0 initSign A_pass k hk ω0 idx ξ u
      by_cases hnf : omegaNextFlip T ω' x = true
      · rw [ite_eq_left hnf]
        have hrev_br := ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.2 hkc ha_f hlate_s.1 hlate_s.2 hnf
        cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).aborted
        · obtain ⟨preN, h1, h2, h3, h4, h5, hJeq, _⟩ := hrev_br.2 hab
          dsimp only [Δ]; rw [hJeq]
          have hdist := bfsCascade_marked_dist_survivor T st0 initSign A_pass k ω0 x hx_rem hkc _ hab
          obtain ⟨rep, C_port, ⟨hZc, hVZc⟩, hrepS, hTeq, hCany, hKinv2⟩ := hcp_slot hlate_s.1 hlate_s.2 hdist hab preN h1 h2 h3 h4 h5
          have hbi := bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge) (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x
          have hcv := step_J_var_casc_pt hC_pre hC8 hCB1 hCc1' hpre ht1 hlam_pos.le hlam1 hgram hbi.2.1
            (hZc.trans (mul_le_mul_of_nonneg_right hCB_ge0 (Real.rpow_nonneg ht_pos.le _)))
            (hVZc.trans (by nlinarith [Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar)]))
            (fun v hv => (Finset.mem_filter.mp hv).2.1) hrepS
            hTeq (fun z z' => (hCany z z').trans (mul_le_mul_of_nonneg_right hCc_ge0 (by positivity))) hKinv2 b
          have hnn : 0 ≤ W1 * L_b + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b :=
            add_nonneg (mul_nonneg (by dsimp only [W1]; positivity) hL_nn) (mul_nonneg (mul_nonneg (by dsimp only [W2]; positivity) (Real.rpow_nonneg ht_pos.le _)) hQ_nn)
          linarith
        · dsimp only [Δ]; rw [(hrev_br.1 hab).1, Matrix.zero_mulVec]; simp only [Traces.vecNormSq, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
          have hnn1 : 0 ≤ W1 * L_b + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b :=
            add_nonneg (mul_nonneg (by dsimp only [W1]; positivity) hL_nn) (mul_nonneg (mul_nonneg (by dsimp only [W2]; positivity) (Real.rpow_nonneg ht_pos.le _)) hQ_nn)
          have hCH_nn : 0 ≤ C_H := by dsimp only [C_H]; positivity
          have hnn2 : 0 ≤ ((H.lam ^ 2 / T.t) * (12 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
              3 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar)) +
              96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar)) * Sb :=
            mul_nonneg (add_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) ht_pos.le) (add_nonneg (by positivity) (by positivity))) (by positivity)) hSb_nn
          exact add_nonneg hnn1 hnn2
      · rw [ite_eq_right hnf, add_zero]
        have hf0 : omegaNextFlip T ω' x = false := Bool.eq_false_iff.mpr hnf
        have hΔs : Δ ω' = singleSlotJMat T st p_bit (c_id false) (1 - K0 p_bit p_bit)⁻¹ := by
          ext a j; dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.2.1 hx_Q0 hkc ha_f (fun h => hnf h.2.2) |>.1, hf0]
          refine (step_single_slot_J_L_bridge hpre hnd hx_rem hx_act hx_Q0 hcm_slot.1 hcm_slot.2.2.1 ?_).1 a j
          exact Or.inr ⟨hkc, false, rfl, (hcm_slot.2.2.2.1 false).1, (hcm_slot.2.2.2.1 false).2, rfl, rfl, rfl, rfl, rfl⟩
        rw [hΔs]; refine (hsingle_vec _ _).trans ?_
        have hcf : ‖c_id false‖ ≤ 2 := hcm_slot.2.2.2.2.1
        have hc2 : 2 * ‖c_id false‖ ^ 2 ≤ W1 := by
          have hsq : ‖c_id false‖ ^ 2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) hcf 2).trans_eq (by norm_num)
          dsimp only [W1]; linarith
        have hc4 : 2 * ‖c_id false ^ 2 - (1 - K0 p_bit p_bit)⁻¹‖ ^ 2 ≤ W2 * T.t ^ (2 * Freedman.aPar - 1) := by
          have h1a : ‖c_id false ^ 2‖ ≤ 4 := by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hcf 2).trans_eq (by norm_num)
          have h1 : ‖c_id false ^ 2 - (1 - K0 p_bit p_bit)⁻¹‖ ≤ 6 := (norm_sub_le (c_id false ^ 2) _).trans (by linarith [hcm_slot.2.1])
          have h2 : ‖c_id false ^ 2 - (1 - K0 p_bit p_bit)⁻¹‖ ^ 2 ≤ 36 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
          have h3 : 2 * ‖c_id false ^ 2 - (1 - K0 p_bit p_bit)⁻¹‖ ^ 2 ≤ W2 := by dsimp only [W2]; linarith
          exact h3.trans (le_mul_of_one_le_right (by dsimp only [W2]; positivity) hge1_a)
        exact add_le_add (mul_le_mul_of_nonneg_right hc2 hL_nn) (mul_le_mul_of_nonneg_right hc4 hQ_nn)
    have hpE1 : Replay.flipProb P.q s ≤ 2 * T.t / H.lam ^ 2 := hpr.1
    have hp1 : Replay.flipProb P.q s ≤ 1 := by
      rw [← hE1, ← rest_prob_sum_one T st0 initSign A_pass k hk ω0]
      exact Finset.sum_le_sum fun u _ => by
        split_ifs
        · exact le_rfl
        · exact Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
    have hcancel : Replay.flipProb P.q s * (H.lam ^ 2 / T.t) ≤ 2 := by
      calc _ ≤ (2 * T.t / H.lam ^ 2) * (H.lam ^ 2 / T.t) := mul_le_mul_of_nonneg_right hpE1 (div_nonneg (sq_nonneg _) ht_pos.le)
        _ = 2 := by field_simp [ht_pos.ne', hlam_pos.ne']
    have hCH_nn : 0 ≤ C_H := mul_nonneg (by norm_num) (add_nonneg (by linarith) (pow_nonneg (by linarith) 4))
    have ht1_nn : 0 ≤ 12 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)
    have ht2_nn : 0 ≤ 3 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 7)) (pow_nonneg (by linarith) 4)) hCH_nn) hCrow_pos.le) (Real.rpow_nonneg ht_pos.le _)
    have ht3_nn : 0 ≤ 96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) hCH_nn) hCrow_pos.le) (Real.rpow_nonneg ht_pos.le _)
    calc _ ≤ (∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            ∏ c, (tileP T).margin c.1 (u c)) * (W1 * L_b + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b) +
          (∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            if omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true then ∏ c, (tileP T).margin c.1 (u c) else 0) *
            (((H.lam ^ 2 / T.t) * (12 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
              3 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar)) +
              96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar)) * Sb) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun u _ => ?_
          have hw : 0 ≤ ∏ c, (tileP T).margin c.1 (u c) := Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)
          have hmu := mul_le_mul_of_nonneg_left (hpt_u u) hw
          by_cases hnf : omegaNextFlip T (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) x = true
          · simp only [ite_eq_left hnf] at hmu ⊢; rwa [mul_add] at hmu
          · simp only [ite_eq_right hnf, add_zero, zero_mul] at hmu ⊢; exact hmu
      _ ≤ _ := by
          rw [rest_prob_sum_one T st0 initSign A_pass k hk ω0, one_mul, hE1]
          have hmul1 : Replay.flipProb P.q s * ((H.lam ^ 2 / T.t) * (12 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
                3 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar))) ≤
              2 * (12 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
                3 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcancel (add_nonneg ht1_nn ht2_nn)
          have hmul2 : Replay.flipProb P.q s * (96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar)) ≤
              96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar) :=
            mul_le_of_le_one_left ht3_nn hp1
          have hmul_sum : Replay.flipProb P.q s * (((H.lam ^ 2 / T.t) * (12 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
                3 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar)) +
                96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar))) ≤
              24 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
                6 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) +
                96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar) := by
            rw [mul_add]; linarith
          rw [← mul_assoc]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hmul_sum hSb_nn)
  · refine (step_J_var_coupled_nonlate hCc2 hCc4 st0 initSign ht1 k hk ω0 hns hpre idx ξ hx_Q0 hkc ha_f hlate_s hcm_slot b hsingle_vec).trans ?_
    have hCH_nn : 0 ≤ C_H := mul_nonneg (by norm_num) (add_nonneg (by linarith) (pow_nonneg (by linarith) 4))
    have ht1_nn : 0 ≤ 24 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)
    have ht2_nn : 0 ≤ 6 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 7)) (pow_nonneg (by linarith) 4)) hCH_nn) hCrow_pos.le) (Real.rpow_nonneg ht_pos.le _)
    have ht3_nn : 0 ≤ 96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) hCH_nn) hCrow_pos.le) (Real.rpow_nonneg ht_pos.le _)
    exact le_add_of_nonneg_right (mul_nonneg (add_nonneg (add_nonneg ht1_nn ht2_nn) ht3_nn) hSb_nn)

/-- Helper C for `step_J_moments`: unstopped one-step `J` variance quadratic-sum bound. -/
private lemma step_J_var_unstopped {B_cap : ℕ} {C_pre A_pass C_8 C_c2 C_c4 C_B0 C_casc0 C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCc2 : 0 < C_c2) (hCc4 : 0 < C_c4)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B)
    (hCc1' : 1 ≤ C_casc) (hCc_ge0 : C_casc0 ≤ C_casc)
    {T : TileConfig P H s l} (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (k : ℕ) (hk : k < T.numSlots) (ω0 : TileOmega P H T)
    (hns : (runTilePrefix T st0 initSign A_pass k ω0).stopped = false)
    (hpre : TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω0))
    (hgram : ∀ p : PortIdx T, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T (runTilePrefix T st0 initSign A_pass k ω0) i p) * tilePortT T (runTilePrefix T st0 initSign A_pass k ω0))
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (hcm_all : ∀ {x : Torus3D H.L}, let st := runTilePrefix T st0 initSign A_pass k ω0
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → ∀ (hx_Q0 : x ∈ T.Q_0),
      let p_bit := bitPortOf T x hx_Q0; let T0 := tilePortT T st; let K0 := TrialUpdates.entryK T0; let F0 := TrialUpdates.entryF T0; let P0 := tilePortP T st
      (1 - K0 p_bit p_bit ≠ 0) ∧ ‖(1 - K0 p_bit p_bit)⁻¹‖ ≤ 2 ∧
      ((∑ q ∈ Finset.univ.erase p_bit, P0 p_bit * P0 q * F0 p_bit q) ≠ 0) ∧
      (((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) →
        (∀ ξ : Bool, 1 / 2 ≤ ‖1 + (((Anderson3D.signVal ξ * Real.sqrt (P.w * T.t) : ℝ) : ℂ) +
          ((P.w * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact / ((st.curSt.site x).ℓ : ℂ)) * tilePhysW T st x x‖) ∧
        |(2⁻¹ : ℝ) * (‖(auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2 +
          ‖(auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 2) - 1| ≤
          C_c2 * T.t ^ Freedman.aStarPar ∧
        (2⁻¹ : ℝ) * (‖(auxSlotUpdate P T.t (st.curSt.site x) true (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 4 +
          ‖(auxSlotUpdate P T.t (st.curSt.site x) false (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)‖ ^ 4) ≤ C_c4) ∧
      (((st.curSt.site x).kind = .coupled ∧ T.allAux = false) →
        let c_id : Bool → ℂ := fun fl =>
          (((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) /
            (1 + ((coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl).2.2.1 : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        (∀ fl : Bool,
          let upd := coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) fl
          1 / 2 ≤ ‖1 - (upd.2.2.1 : ℂ) * (st.curSt.site x).rExact‖ ∧
          1 / 2 ≤ ‖1 + (upd.2.2.1 : ℂ) * tileDiagU T st x‖) ∧
        ‖c_id false‖ ≤ 2 ∧
        (¬(T.isLate = true ∧ 1 ≤ s) → H.lam ^ 2 ≤ T.t ^ (2 * Freedman.aPar)) ∧
        |(∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 2) - 1| ≤ C_c2 * T.t ^ Freedman.aStarPar ∧
        (∑ fl : Bool, Replay.flipStepWeight P.q s fl * ‖c_id fl‖ ^ 4) ≤ C_c4 * H.lam ^ 2 / T.t))
    (hcp_all : T.isLate = true → 1 ≤ s → T.allAux = false →
      ∀ {x : Torus3D H.L} {ω' : TileOmega P H T},
      let st := runTilePrefix T st0 initSign A_pass k ω0
      (_hx_rem : x ∈ st.remSlots) → (_hx_act : x ∈ st.curSt.activeSet) → (_hx_c : (st.curSt.site x).kind = .coupled) →
      (_hx_tile : x ∈ T.Q_tile) → (_hx_Q0 : x ∈ T.Q_0) →
      let elig := st.curSt.activeSet \ st.curSt.pendingSet
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
      let Z := cs.queried
      let dZ : Torus3D H.L → ℂ := fun z => if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      let siteNew : Torus3D H.L → SiteData := fun i =>
        if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m } else st.curSt.site i
      let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
      (∀ z ∈ cs.marked, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i) →
      cs.aborted = false →
      ∀ (preNext : TileExecState P H T),
        preNext.curSt = { st.curSt with site := siteNew } →
        preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
        preNext.sqrtA = st.sqrtA →
        preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
        (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
      ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
        ((Z.card : ℝ) ≤ C_B0 * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B0 * T.t ^ (-3 * Freedman.uPar)) ∧
        (∀ z ∈ Z, portSite T (rep z) = z) ∧
        (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
          tilePortT T preNext a b - tilePortT T st a b =
            -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
        (∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc0 * (H.lam / Real.sqrt T.t)) ∧
        (∀ a b : {v // v ∈ V_Z}, ‖((1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1)⁻¹) a b‖ ≤ 2))
    (b : PortIdx T → ℂ) :
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    let W1 : ℝ := 2 * (1 + C_c2) + 8; let W2 : ℝ := 4 * (C_c4 + 20)
    let C_vJ : ℝ := (8 * W1 * (C_8 ^ 2 + C_pre ^ 4) * C_row + W2 * C_H * C_row ^ 2) +
      (24 * C_B ^ 4 * C_casc ^ 2 * C_8 ^ 2 * C_row + 6 * C_B ^ 8 * C_casc ^ 4 * C_H * C_row ^ 2 + 96 * C_B ^ 4 * C_H * C_row ^ 2)
    let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recJ - (runTilePrefix T st0 initSign A_pass k ω).recJ
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
      ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
        (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
      C_vJ * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
  intro C_row C_H W1 W2 C_vJ Δ
  classical
  have ht_pos := T.t_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  set st := runTilePrefix T st0 initSign A_pass k ω0
  set Srest := stepRestCoords T st0 initSign A_pass k hk ω0
  have hlen := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).1 hns hk.le
  have hnd := (runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω0).2
  have hQ0_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_0 := fun idx =>
    hpre.hrem_sub_Q0 _ (List.getElem_mem (by rw [hlen]; exact idx.isLt))
  have htile_all : ∀ idx : Fin (T.numSlots - k), st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt) ∈ T.Q_tile := fun idx =>
    (runTilePrefix_slot_and_guard_invariants T st0 initSign A_pass k ω0).1 _ (List.getElem_mem (by rw [hlen]; exact idx.isLt))
  let pOf : Fin (T.numSlots - k) → PortIdx T := fun idx => bitPortOf T (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (hQ0_all idx)
  have hpOf_inj : Function.Injective pOf := tile_rem_bitPort_inj hnd hlen hQ0_all
  set T0 := tilePortT T st; set K0 := TrialUpdates.entryK T0; set F0 := TrialUpdates.entryF T0
  have her := tilePrestate_portT_entry_row_fourth hpre ht1
  have hTsym : ∀ a j, T0 j a = T0 a j := fun a j => by simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) j
  have hge1_a : (1 : ℝ) ≤ T.t ^ (2 * Freedman.aPar - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.aPar; norm_num)
  let L_b : PortIdx T → ℝ := fun p => Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then -2 * T0 a j * T0 a p * T0 p j else 0) *ᵥ b)
  let Q_b : PortIdx T → ℝ := fun p => Traces.vecNormSq ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then K0 a p * K0 p j else 0) *ᵥ b)
  have hsingle_vec : ∀ (p : PortIdx T) (c invK : ℂ),
      Traces.vecNormSq (singleSlotJMat T st p c invK *ᵥ b) ≤ 2 * ‖c‖ ^ 2 * L_b p + 2 * ‖c ^ 2 - invK‖ ^ 2 * Q_b p := fun p c invK => by
    have hmat : singleSlotJMat T st p c invK = c • (Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then -2 * T0 a j * T0 a p * T0 p j else 0) +
        (c ^ 2 - invK) • (Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then K0 a p * K0 p j else 0) := by
      ext a b'; simp only [singleSlotJMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> ring
    rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    dsimp only [L_b, Q_b]; unfold Traces.vecNormSq; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set v1 : ℂ := ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then -2 * T0 a j * T0 a p * T0 p j else 0) *ᵥ b) a
    set v2 : ℂ := ((Matrix.of fun a j => if 0 < tilePortMass2 T st a ∧ 0 < tilePortMass2 T st j ∧ a ≠ p ∧ j ≠ p then K0 a p * K0 p j else 0) *ᵥ b) a
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c * v1) ((c ^ 2 - invK) * v2)) 2
    rw [norm_mul, norm_mul] at htri
    nlinarith [sq_nonneg (‖c‖ * ‖v1‖ - ‖c ^ 2 - invK‖ * ‖v2‖), mul_pow ‖c‖ ‖v1‖ 2, mul_pow ‖c ^ 2 - invK‖ ‖v2‖ 2]
  let B_casc_slot : Fin (T.numSlots - k) → ℝ := fun idx =>
    let x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    let B_x := Finset.univ.filter fun p : PortIdx T => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0
    (24 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
      6 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) +
      96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar)) *
    ∑ p ∈ B_x, ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2
  have hslot_var : ∀ idx : Fin (T.numSlots - k),
      (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
      (W1 * L_b (pOf idx) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b (pOf idx)) + B_casc_slot idx := fun idx => by
    set x := st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)
    have hB_nn : 0 ≤ B_casc_slot idx := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    by_cases hkt : (st.curSt.site x).kind = .terminal
    · have hΔ0 : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) = 0 := fun ξ u =>
        ((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.1 hkt |>.1
      simp only [hΔ0, Matrix.zero_mulVec, Traces.vecNormSq, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero]
      exact add_nonneg (add_nonneg (mul_nonneg (by dsimp only [W1]; positivity) (Traces.vecNormSq_nonneg _))
        (mul_nonneg (mul_nonneg (by dsimp only [W2]; positivity) (Real.rpow_nonneg ht_pos.le _)) (Traces.vecNormSq_nonneg _))) hB_nn
    · have hx_rem := List.getElem_mem (by rw [hlen]; exact idx.isLt)
      have hx_act : x ∈ st.curSt.activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
      have hcm := hcm_all hx_rem hx_act (htile_all idx) (hQ0_all idx)
      by_cases hka : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
      · have haux := hcm.2.2.2.1 hka
        let c_a : Bool → ℂ := fun ξ => (auxSlotUpdate P T.t (st.curSt.site x) ξ (st.fullG x x)).2.2 / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
        have hΔ_s : ∀ ξ u, Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) = singleSlotJMat T st (pOf idx) (c_a ξ) (1 - K0 (pOf idx) (pOf idx))⁻¹ := fun ξ u => by
          ext a j; dsimp only [Δ]; rw [((tile_step_increment_cases T st0 initSign A_pass k hk ω0).2 hns idx ξ u).2.2.1 (hQ0_all idx) hkt hka |>.1]
          refine (step_single_slot_J_L_bridge hpre hnd hx_rem hx_act (hQ0_all idx) hcm.1 hcm.2.2.1 ?_).1 a j
          exact Or.inl ⟨hka, ξ, rfl, haux.1 ξ, rfl, rfl, rfl, rfl, rfl⟩
        have h2a : (2⁻¹ : ℝ) * (‖c_a true‖ ^ 2 + ‖c_a false‖ ^ 2) ≤ 1 + C_c2 := by
          have := (abs_le.mp haux.2.1).2; have hta : T.t ^ Freedman.aStarPar ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
          nlinarith
        have h4a : ∀ ξ, ‖(c_a ξ) ^ 2 - (1 - K0 (pOf idx) (pOf idx))⁻¹‖ ^ 2 ≤ 2 * (‖c_a ξ‖ ^ 4 + 4) := fun ξ => by
          have h1 := (norm_sub_le ((c_a ξ) ^ 2) _).trans (add_le_add (by rw [norm_pow]) hcm.2.1)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖c_a ξ‖ ^ 2 - 2)]
        have hξ_s : ∀ ξ : Bool, ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
            (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) =
            Traces.vecNormSq (singleSlotJMat T st (pOf idx) (c_a ξ) (1 - K0 (pOf idx) (pOf idx))⁻¹ *ᵥ b) := fun ξ => by
          simp_rw [hΔ_s ξ, ← Finset.sum_mul, rest_prob_sum_one T st0 initSign A_pass k hk ω0, one_mul]
        calc _ = (2⁻¹ : ℝ) * ∑ ξ : Bool, Traces.vecNormSq (singleSlotJMat T st (pOf idx) (c_a ξ) (1 - K0 (pOf idx) (pOf idx))⁻¹ *ᵥ b) := by
              rw [Finset.sum_congr rfl fun ξ _ => hξ_s ξ]
          _ ≤ (2⁻¹ : ℝ) * ∑ ξ : Bool, (2 * ‖c_a ξ‖ ^ 2 * L_b (pOf idx) + 4 * (‖c_a ξ‖ ^ 4 + 4) * Q_b (pOf idx)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => (hsingle_vec _ _ _).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [h4a ξ]) (Traces.vecNormSq_nonneg _ : 0 ≤ Q_b (pOf idx))))) (by norm_num)
          _ = (2 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 2 + ‖c_a false‖ ^ 2))) * L_b (pOf idx) +
              (4 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 4 + ‖c_a false‖ ^ 4) + 4)) * Q_b (pOf idx) := by rw [Fintype.sum_bool]; ring
          _ ≤ (W1 * L_b (pOf idx) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b (pOf idx)) + B_casc_slot idx := by
              have hL_nn : 0 ≤ L_b (pOf idx) := Traces.vecNormSq_nonneg _
              have hQ_nn : 0 ≤ Q_b (pOf idx) := Traces.vecNormSq_nonneg _
              have h1 : 2 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 2 + ‖c_a false‖ ^ 2)) ≤ W1 := by dsimp only [W1]; linarith
              have h2 : 4 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 4 + ‖c_a false‖ ^ 4) + 4) ≤ W2 * T.t ^ (2 * Freedman.aPar - 1) := by
                have := haux.2.2; dsimp only [W2]
                have h2a : 4 * ((2⁻¹ : ℝ) * (‖c_a true‖ ^ 4 + ‖c_a false‖ ^ 4) + 4) ≤ 4 * (C_c4 + 20) := by linarith
                have h2b := mul_le_mul_of_nonneg_left hge1_a (by positivity : 0 ≤ 4 * (C_c4 + 20))
                linarith
              exact (add_le_add (mul_le_mul_of_nonneg_right h1 hL_nn) (mul_le_mul_of_nonneg_right h2 hQ_nn)).trans (le_add_of_nonneg_right hB_nn)
      · have hkc : (st.curSt.site x).kind = .coupled := by
          cases hk_x : (st.curSt.site x).kind with
          | terminal => exact absurd hk_x hkt
          | auxiliary => exact absurd (Or.inl hk_x) hka
          | coupled => rfl
        have ha_f : T.allAux = false := Bool.eq_false_iff.mpr fun h => hka (Or.inr h)
        have hcmc := hcm.2.2.2.2 ⟨hkc, ha_f⟩
        have hξ_var : ∀ ξ : Bool, ∑ u, (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
            (W1 * L_b (pOf idx) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b (pOf idx)) + B_casc_slot idx := fun ξ =>
          step_J_var_coupled_slot hC_pre hC8 hCc2 hCc4 hCB1 hCB_ge0 hCc1' hCc_ge0 st0 initSign ht1 hlam1 k hk ω0 hns hpre hgram idx ξ (hQ0_all idx) hkc ha_f
            ⟨hcm.1, hcm.2.1, hcm.2.2.1, hcmc.1, hcmc.2.1, hcmc.2.2.1, hcmc.2.2.2.1, hcmc.2.2.2.2⟩
            (fun hlat hs1 {ω'} hd hab preN h1 h2 h3 h4 h5 => hcp_all hlat hs1 ha_f hx_rem hx_act hkc (htile_all idx) (hQ0_all idx) hd hab preN h1 h2 h3 h4 h5) b
        rw [Fintype.sum_bool]; linarith [hξ_var true, hξ_var false]
  have hsum_s : ∑ idx : Fin (T.numSlots - k), (W1 * L_b (pOf idx) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b (pOf idx)) ≤
      (8 * W1 * (C_8 ^ 2 + C_pre ^ 4) * C_row + W2 * C_H * C_row ^ 2) * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image pOf))
      (f := fun p => W1 * L_b p + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b p)
      (fun p _ _ => add_nonneg (mul_nonneg (by positivity) (Traces.vecNormSq_nonneg _)) (mul_nonneg (by positivity) (Traces.vecNormSq_nonneg _)))
    rw [Finset.sum_image (fun i _ j _ h => hpOf_inj h)] at hsub
    exact hsub.trans (step_J_var_single_le hC_pre hC8 (by positivity) (by positivity) hpre ht1 hgram
      (fun _ => W1) (fun _ => W2 * T.t ^ (2 * Freedman.aPar - 1)) (fun _ => ⟨by positivity, le_rfl⟩) (fun _ => ⟨by positivity, le_rfl⟩) b)
  have hsum_c : ∑ idx : Fin (T.numSlots - k), B_casc_slot idx ≤
      (24 * C_B ^ 4 * C_casc ^ 2 * C_8 ^ 2 * C_row + 6 * C_B ^ 8 * C_casc ^ 4 * C_H * C_row ^ 2 + 96 * C_B ^ 4 * C_H * C_row ^ 2) *
        T.t ^ Freedman.sPar * Traces.vecNormSq b := by
    dsimp only [B_casc_slot]; rw [← Finset.mul_sum]
    have hhit : ∑ idx : Fin (T.numSlots - k), ∑ p ∈ Finset.univ.filter (fun p : PortIdx T =>
        ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0),
        ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2 ≤ C_B * C_row * T.t ^ (-3 * Freedman.uPar) * Traces.vecNormSq b := by
      have hswap : ∑ idx : Fin (T.numSlots - k), ∑ p ∈ Finset.univ.filter (fun p : PortIdx T =>
          ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0),
          ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2 =
        ∑ p : PortIdx T, ((Finset.univ.filter fun idx : Fin (T.numSlots - k) =>
          ResetGeom.torusLinfDist H.L (st.remSlots[idx.val]'(by rw [hlen]; exact idx.isLt)) (portSite T p) ≤ (T.B_cap + 1) * T.R0).card : ℝ) *
          ∑ j : PortIdx T, F0 p j * ‖b j‖ ^ 2 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      calc _ ≤ ∑ p : PortIdx T, (C_B * T.t ^ (-3 * Freedman.uPar)) * ∑ j, F0 p j * ‖b j‖ ^ 2 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ((tile_cascade_ball_hit_count hnd hlen hB_le ht1 (portSite T p)).trans
              (mul_le_mul_of_nonneg_right hCB_ge3 (Real.rpow_nonneg ht_pos.le _))) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = C_B * T.t ^ (-3 * Freedman.uPar) * ∑ j, (∑ p, F0 j p) * ‖b j‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by simp [F0, TrialUpdates.entryF, hTsym p j]
        _ ≤ C_B * T.t ^ (-3 * Freedman.uPar) * ∑ j, C_row * ‖b j‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (her.2.2.1 j) (sq_nonneg _)) (by positivity)
        _ = C_B * C_row * T.t ^ (-3 * Freedman.uPar) * Traces.vecNormSq b := by rw [← Finset.mul_sum]; unfold Traces.vecNormSq; ring
    have he1 : T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) ≤ T.t ^ Freedman.sPar := by
      rw [← Real.rpow_add ht_pos]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.etaPar Freedman.uPar Freedman.sPar; norm_num)
    have he2 : T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) ≤ T.t ^ Freedman.sPar := by
      rw [← Real.rpow_add ht_pos]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.uPar Freedman.sPar; norm_num)
    have he3 : T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar) ≤ T.t ^ Freedman.sPar := by
      rw [← Real.rpow_add ht_pos]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.deltaPar Freedman.uPar Freedman.sPar; norm_num)
    refine (mul_le_mul_of_nonneg_left hhit (by positivity)).trans ?_
    have hrew : (24 * C_B ^ 3 * C_casc ^ 2 * C_8 ^ 2 * T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) +
          6 * C_B ^ 7 * C_casc ^ 4 * C_H * C_row * T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) +
          96 * C_B ^ 3 * C_H * C_row * T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar)) *
          (C_B * C_row * T.t ^ (-3 * Freedman.uPar) * Traces.vecNormSq b) =
        (24 * C_B ^ 4 * C_casc ^ 2 * C_8 ^ 2 * C_row * (T.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar - 9 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar)) +
         6 * C_B ^ 8 * C_casc ^ 4 * C_H * C_row ^ 2 * (T.t ^ (Freedman.deltaPar - 21 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar)) +
         96 * C_B ^ 4 * C_H * C_row ^ 2 * (T.t ^ (1 + Freedman.deltaPar - 9 * Freedman.uPar) * T.t ^ (-3 * Freedman.uPar))) * Traces.vecNormSq b := by ring
    rw [hrew]; refine mul_le_mul_of_nonneg_right ?_ (Traces.vecNormSq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 24 * C_B ^ 4 * C_casc ^ 2 * C_8 ^ 2 * C_row)
    have h2 := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 6 * C_B ^ 8 * C_casc ^ 4 * C_H * C_row ^ 2)
    have h3 := mul_le_mul_of_nonneg_left he3 (by positivity : 0 ≤ 96 * C_B ^ 4 * C_H * C_row ^ 2)
    linarith
  calc _ ≤ (∑ idx, (W1 * L_b (pOf idx) + (W2 * T.t ^ (2 * Freedman.aPar - 1)) * Q_b (pOf idx))) + ∑ idx, B_casc_slot idx := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun idx _ => hslot_var idx
    _ ≤ _ := by dsimp only [C_vJ]; linarith

/-- **Channel 5 One-Step Matrix Moments (`recJ`)**:
proves the complete 4-part `TileChannelStepBounds.hJ` contract (operator-norm drift, centered jump,
and both PSD conditional variance bounds) directly from `TilePrestateCond`. -/
theorem step_J_moments (P : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) :
    ∃ (C_mJ C_vJ C_bJ t_J lam_J : ℝ),
      0 < C_mJ ∧ 0 < C_vJ ∧ 0 < C_bJ ∧ 0 < t_J ∧ t_J ≤ 1 / 2 ∧ 0 < lam_J ∧ lam_J ≤ 1 ∧
      ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.t ≤ t_J → H.lam ≤ lam_J →
        (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCond P H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        ∀ k < T.numSlots,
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
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef) := by
  classical
  obtain ⟨C_8, hC8, hgram_all⟩ := tilePrestate_portT_weighted_gram_opNormLe P C_pre hC_pre
  obtain ⟨_, C_c1, C_c2, C_c4, C_cmax, t_c, lam_c, _, hCc1, hCc2, hCc4, hCcm, htc, htc_half, hlc, hlc1, hcm_all⟩ :=
    tile_single_slot_c_moments P C_pre hC_pre
  obtain ⟨C_B0, C_casc0, t_casc, lam_casc, hCB0, hCc0, ht_casc, ht_casc_half, hlcasc, hlcasc1, hcp_all⟩ :=
    tile_cascade_port_bounds P B_cap hB C_pre A_pass hC_pre hA_pass
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le; have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
  let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
  let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
  have hCrow_pos : 0 < C_row := by have := P.hq0; have := P.hcr_pos; have := P.hcA_pos; positivity
  have hCT_pos : 0 < C_T := by have := P.hq0; have := P.hcr_pos; positivity
  have hCH_pos : 0 < C_H := by positivity
  let C_B : ℝ := max C_B0 (max 1 ((4 * (B_cap : ℝ) + 5) ^ 3))
  let C_casc : ℝ := max C_casc0 1
  let M_c : ℝ := max C_cmax 2
  have hCB1 : 1 ≤ C_B := (le_max_left _ _).trans (le_max_right _ _)
  have hCB_ge0 : C_B0 ≤ C_B := le_max_left _ _
  have hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B := (le_max_right _ _).trans (le_max_right _ _)
  have hCc1' : 1 ≤ C_casc := le_max_right _ _
  have hCc_ge0 : C_casc0 ≤ C_casc := le_max_left _ _
  have hMc2 : 2 ≤ M_c := le_max_right _ _
  have hMc1 : 1 ≤ M_c := by linarith
  have hMc_ge : C_cmax ≤ M_c := le_max_left _ _
  let M1 : ℝ := 2 * C_c1; let M2 : ℝ := C_c2 + 2 * C_pre ^ 2
  let C_mJ : ℝ := (C_row * C_T * M1 + 3 * C_row * C_pre * M1 + C_row ^ 2 * M2) +
    C_row * C_T * (8 * C_casc * C_B ^ 2 + 16 * (C_casc + M_c) * C_B ^ 3) +
    72 * (C_casc + M_c) ^ 2 * C_pre ^ 2 * C_B ^ 5 * (C_row ^ 2 + C_row + 1)
  let C_bJ : ℝ := 2 * max (2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H)
    (2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H)
  let W1 : ℝ := 2 * (1 + C_c2) + 8; let W2 : ℝ := 4 * (C_c4 + 20)
  let C_vJ : ℝ := (8 * W1 * (C_8 ^ 2 + C_pre ^ 4) * C_row + W2 * C_H * C_row ^ 2) +
    (24 * C_B ^ 4 * C_casc ^ 2 * C_8 ^ 2 * C_row + 6 * C_B ^ 8 * C_casc ^ 4 * C_H * C_row ^ 2 + 96 * C_B ^ 4 * C_H * C_row ^ 2)
  let t_J : ℝ := min t_c t_casc
  let lam_J : ℝ := min lam_c lam_casc
  have hCbJ_pos : 0 < C_bJ := by
    have h1 : 0 < 2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H := by positivity
    dsimp only [C_bJ]
    linarith [le_max_left (2 * M_c * C_8 * C_pre + (M_c ^ 2 + 2) * C_H)
      (2 * C_B ^ 2 * C_casc * C_8 * C_pre + C_B ^ 4 * C_casc ^ 2 * C_H + 8 * C_B ^ 2 * C_H)]
  refine ⟨C_mJ, C_vJ, C_bJ, t_J, lam_J, by positivity, by positivity, hCbJ_pos,
    lt_min htc ht_casc, (min_le_left _ _).trans htc_half, lt_min hlc hlcasc, (min_le_left _ _).trans hlc1, ?_⟩
  intro H s l T st0 initSign hB_le ht_le hlam_le hpre_all k hk Δ μ
  have ht_pos := T.t_pos; have ht_c : T.t ≤ t_c := ht_le.trans (min_le_left _ _); have ht_cs : T.t ≤ t_casc := ht_le.trans (min_le_right _ _)
  have ht1 : T.t ≤ 1 := (ht_c.trans htc_half).trans (by norm_num)
  have hlam_c : H.lam ≤ lam_c := hlam_le.trans (min_le_left _ _); have hlam_cs : H.lam ≤ lam_casc := hlam_le.trans (min_le_right _ _)
  have hlam1 : H.lam ≤ 1 := hlam_c.trans hlc1
  have hzero_stop : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true → Δ ω = 0 := fun ω hstop =>
    ((tile_step_increment_cases T st0 initSign A_pass k hk ω).1 hstop).1
  have hpt_symm : ∀ ω : TileOmega P H T, (Δ ω)ᵀ = Δ ω ∧ ‖Δ ω‖ ≤ (C_bJ / 2) * T.t ^ Freedman.sPar := fun ω =>
    step_J_pt_symm_all hC_pre hC8 hCB1 hCB_ge0 hCc1' hCc_ge0 hMc1 hMc2 hMc_ge st0 initSign hB_le ht_c ht_cs ht1 hlam_c hlam_cs hlam1 hpre_all
      (fun hpr ht p => (hgram_all hpr ht p).1)
      (fun {st} hpr ht hl {x} hxr hxa hxt hx0 =>
        let h := hcm_all hpr ht hl hxr hxa hxt hx0
        ⟨h.1.2.1, h.1.2.2.2, h.2.1.2.1, fun ha ξ => ⟨(h.2.2.1 ha).1 ξ, (h.2.2.1 ha).2.1 ξ⟩,
          fun hc => ⟨(h.2.2.2 hc).1, (h.2.2.2 hc).2.1, fun hnl => ((h.2.2.2 hc).2.2.2.1 hnl).2⟩⟩)
      (fun {st} hpr hBl ht hl hlat hs1 ha {x} {ω'} hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5 =>
        let ⟨rep, Cp, hA, _, hC, hD, hE⟩ := hcp_all hpr hBl ht hl hlat hs1 ha hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5
        ⟨rep, Cp, ⟨hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩, ⟨hC.2.2.1, hC.2.2.2.1⟩, hD.1, hE.2.1⟩)
      k hk ω
  have hjump : ∀ ω, ‖Δ ω - μ ω‖ ≤ C_bJ * T.t ^ Freedman.sPar := fun ω =>
    centered_jump_le_of_pt T st0 initSign A_pass k Δ (by positivity)
      (fun ω' => (hpt_symm ω').2.trans_eq (by ring)) ω
  have hdrift : ∀ ω, ‖μ ω‖ ≤ C_mJ * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ) := fun ω => by
    have hce := tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk Δ (fun _ => C_mJ * T.t ^ Freedman.aStarPar)
      (fun _ => by positivity) hzero_stop (fun ω0 hns =>
        step_J_drift_unstopped hC_pre hCc1 hCc2 hCB1 hCB_ge0 hCB_ge3 hCc1' hCc_ge0 hMc1 hMc_ge st0 initSign
          hB_le ht_c ht_cs ht1 hlam_c hlam_cs hlam1 k hk ω0 hns (hpre_all k hk ω0 hns)
          (fun hxr hxa hxt hx0 =>
            let h := hcm_all (hpre_all k hk ω0 hns) ht_c hlam_c hxr hxa hxt hx0
            ⟨h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1.2.1,
              fun ha => ⟨(h.2.2.1 ha).1, (h.2.2.1 ha).2.2.1, (h.2.2.1 ha).2.2.2.1⟩,
              fun hc => ⟨(h.2.2.2 hc).1, (h.2.2.2 hc).2.2.1 true, (h.2.2.2 hc).2.2.2.2.1, (h.2.2.2 hc).2.2.2.2.2.1⟩⟩)
          (fun hlat hs1 ha {x} {ω'} hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5 =>
            let ⟨rep, Cp, hA, hB', hC, hD, hE⟩ := hcp_all (hpre_all k hk ω0 hns) hB_le ht_cs hlam_cs hlat hs1 ha hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5
            ⟨rep, Cp, ⟨hA.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩, hB', ⟨hC.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩, hD, hE.2.1⟩)) ω
    refine hce.trans ?_; split_ifs
    · exact div_nonneg (by positivity) (Nat.cast_nonneg _)
    · exact le_rfl
  have hvar_R : ∀ ω0, (runTilePrefix T st0 initSign A_pass k ω0).stopped = false → ∀ b : PortIdx T → ℂ,
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ b) ≤
        C_vJ * T.t ^ Freedman.sPar * Traces.vecNormSq b := fun ω0 hns b =>
    step_J_var_unstopped hC_pre hC8 hCc2 hCc4 hCB1 hCB_ge0 hCB_ge3 hCc1' hCc_ge0 st0 initSign
      hB_le ht1 hlam1 k hk ω0 hns (hpre_all k hk ω0 hns) (fun p => (hgram_all (hpre_all k hk ω0 hns) ht1 p).1)
      (fun hxr hxa hxt hx0 =>
        let h := hcm_all (hpre_all k hk ω0 hns) ht_c hlam_c hxr hxa hxt hx0
        ⟨h.1.2.1, h.1.2.2.2, h.2.1.2.1,
          fun ha => ⟨(h.2.2.1 ha).1, (h.2.2.1 ha).2.2.2.2.1, (h.2.2.1 ha).2.2.2.2.2⟩,
          fun hc => ⟨(h.2.2.2 hc).1, (h.2.2.2 hc).2.1, fun hnl => ((h.2.2.2 hc).2.2.2.1 hnl).1, (h.2.2.2 hc).2.2.2.2.2.2.1, (h.2.2.2 hc).2.2.2.2.2.2.2⟩⟩)
      (fun hlat hs1 ha {x} {ω'} hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5 =>
        let ⟨rep, Cp, hA, hB', hC, hD, hE⟩ := hcp_all (hpre_all k hk ω0 hns) hB_le ht_cs hlam_cs hlat hs1 ha hxr hxa hxc hxt hx0 hd hab preN h1 h2 h3 h4 h5
        ⟨rep, Cp, ⟨hA.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩, fun z hz => (hB'.2 z hz).1, hC.2.2.1, hD.1, hE.2.1.2⟩) b
  have hvar_L : ∀ ω0, (runTilePrefix T st0 initSign A_pass k ω0).stopped = false → ∀ b : PortIdx T → ℂ,
      ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool,
        ∑ u : (c : {c // c ∈ stepRestCoords T st0 initSign A_pass k hk ω0}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
          (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq ((Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u))ᴴ *ᵥ b) ≤
        C_vJ * T.t ^ Freedman.sPar * Traces.vecNormSq b := fun ω0 hns b => by
    have hst_eq : Traces.vecNormSq (fun i => star (b i)) = Traces.vecNormSq b :=
      Finset.sum_congr rfl fun i _ => by rw [norm_star]
    have hrew : ∀ idx ξ u, Traces.vecNormSq ((Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u))ᴴ *ᵥ b) =
        Traces.vecNormSq (Δ (stepOverride T st0 initSign A_pass k hk ω0 idx ξ u) *ᵥ fun i => star (b i)) := fun idx ξ u =>
      vecNormSq_conjTranspose_eq_of_transpose (hpt_symm _).1 b
    simp_rw [hrew]; rw [← hst_eq]; exact hvar_R ω0 hns (fun i => star (b i))
  have hpsd := fun ω => step_PSD_of_quad_sum T st0 initSign A_pass k hk Δ (by positivity) hzero_stop hvar_L hvar_R ω
  exact ⟨hdrift, hjump, fun ω => (hpsd ω).1, fun ω => (hpsd ω).2⟩

end ChannelJAndSharedHelpers

end

end Anderson3D.OrdinaryTile
