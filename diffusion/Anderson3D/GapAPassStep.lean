import Anderson3D.GapAPassSetup
import Anderson3D.TileStepMoments
import Anderson3D.GapACondStep

/-!
# Part A: `GapACondStep` for the run over a passive set

The declarations of `GapACondStep` that depend on the run, on the step or on the prestate condition, for the run
`runTilePrefixK` over the passive set `KP T` of `GapAPassLaw`. The proofs are the original ones; passive
entries are taken only at sites of `KP T`. Generated from `GapACondStep`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator

open Filter MeasureTheory Set Topology

open Anderson3D

open Anderson3D.StageState

open AndersonTools

noncomputable section

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

section

variable (T : TileConfig P H s l)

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
      stepTileExecK_stopped_false_of_succ T (K := KP T) A_pass ω _ hnotstop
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
      (∀ x ∈ (stepTileExecK T (KP T) A_pass ω st).remSlots, ((stepTileExecK T (KP T) A_pass ω st).curSt.site x).kind ≠ .terminal →
        ∀ (hx : x ∈ T.U_phys) (r : Fin (H.m - s)), TileCoord.phys ⟨x, hx⟩ r ∉ (stepTileExecK T (KP T) A_pass ω st).readCoords) ∧
      (∀ z ∈ (stepTileExecK T (KP T) A_pass ω st).curSt.activeSet, ∀ (hz : z ∈ T.U_phys),
        (∀ r : Fin (H.m - s), 0 < r.val → TileCoord.phys ⟨z, hz⟩ r ∉ (stepTileExecK T (KP T) A_pass ω st).readCoords) ∧
        (TileCoord.phys ⟨z, hz⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩ ∈ (stepTileExecK T (KP T) A_pass ω st).readCoords →
          T.isLate = true → 1 ≤ s → ω (.phys ⟨z, hz⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) = false))
    have hnotstop' : (stepTileExecK T (KP T) A_pass ω st).stopped = false := hnotstop
    unfold stepTileExecK at hnotstop' ⊢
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
      · simp only [x₀, haux, ↓reduceIte, advanceTileRecordsK_readCoords, advanceTileRecordsK_remSlots]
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
          simp only [advanceTileRecordsK] at hnt
          have hnt' : (st.curSt.site y).kind ≠ .terminal := by
            have := hkind_eq y; simp only [x₀] at this; rwa [← this]
          exact hrem_unr y (hmem_erase y hy).1 hnt' hyu r
        · have hz' : z ∈ st.curSt.activeSet := by
            simp only [advanceTileRecordsK] at hz; simp only [x₀] at hact_eq; rwa [← hact_eq]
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
          · simp only [cs, x₀, Bool.false_eq_true, ↓reduceIte, advanceTileRecordsK_readCoords,
              advanceTileRecordsK_remSlots]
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
                simpa [advanceTileRecordsK, GlobalStageState.activeSet, cs, x₀] using hnt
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
                simpa [advanceTileRecordsK, cs, x₀] using hz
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
        · simp only [x₀, hrev, ↓reduceIte, advanceTileRecordsK_readCoords, advanceTileRecordsK_remSlots]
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
            simp only [advanceTileRecordsK] at hnt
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
              simp only [advanceTileRecordsK] at hz; simp only [x₀] at hact_eq; rwa [← hact_eq]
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

def stepRestCoords (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T) :
    Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) :=
  (Finset.univ \ (runTilePrefix T st0 initSign A_pass k ω).readCoords).erase (TileCoord.slot ⟨k, hk⟩)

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

end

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

theorem tilePrestate_passive_ward {A_pass C_pre : ℝ} {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre st) (i : Torus3D H.L) :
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
  hPass : (∀ i ∈ KP T, ∀ j ∈ KP T, ∀ k < T.numSlots,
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
    (∀ i ∈ KP T, ∀ j ∈ KP T, ∀ k ≤ T.numSlots, ∀ ω,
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

end

end Anderson3D.OrdinaryTile.GapAPass
