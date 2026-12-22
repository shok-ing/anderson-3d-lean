import Anderson3D.GapATileMass

/-!
# Part A: stage execution on the mass-aware, decision-driven sweep

Port of the structural part of `GapAExec` to `sweepRunM` (`GapATileMass`): kinds, pending flags,
guard and installation provenance, and the stage-level families.  Accept / retry decisions, the cut
set and the stored first-reset vector are given data (`ExecDataM`); nothing here tests the exact
state.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Kinds and pending flags of the free run -/

section TileFacts

variable {s l : ℕ}

lemma kindPendOK_preconvertM (T : TileConfig P H s l) (ω : TileOmega P H T) (t : ℝ)
    (st : GlobalStageState H.L) (mass : Torus3D H.L → ℝ) (S : Finset (Torus3D H.L)) :
    KindPendOK T ω st.site (preconvertStateM t st mass S).site := by
  intro v
  have hsite : (preconvertStateM t st mass S).site v =
      if v ∈ S then preconvertSite (mass v * t) (st.site v) else st.site v := rfl
  rw [hsite]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    exact ⟨preconvertSite_pending _ _, (preconvertSite_kind_terminal_iff _ _).2,
      fun h => Or.inl ((preconvertSite_kind_terminal_iff _ _).1 h)⟩
  · simp only [hv, ↓reduceIte]; exact ⟨trivial, id, Or.inl⟩

theorem kindPendOK_runTileFreeM (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    KindPendOK T ω st0.site (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site := by
  induction k with
  | zero => exact kindPendOK_preconvertM T ω T.t st0 mass0 _
  | succ k ih => exact ih.trans (kindPendOK_step T A_pass ω _)

end TileFacts

/-! ## 2. One tile step -/

section Sweep

variable {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)

lemma tileStepM_accept (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k)
    (h : d.accept = true) : tileStepM sch ω acc k d =
      ⟨⟨{ acc.st with site := (mainEndM sch ω acc k).curSt.site },
        acc.guards ∪ (sch.cfg k).preconvSet acc.st, acc.births, acc.failed, acc.retryFailed⟩,
        (mainEndM sch ω acc k).portMass⟩ := by
  unfold tileStepM; rw [ite_eq_left h]

lemma tileStepM_retry (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k)
    (h : d.accept = false) (ω' : TileOmega P H (sch.retryCfg k)) (hr : d.retry = some ω') :
    tileStepM sch ω acc k d =
      ⟨⟨{ rollbackM sch acc k with site := (retryEndM sch acc k ω').curSt.site }, acc.guards,
        acc.births ∪ hardAddM sch acc k, insert k acc.failed, acc.retryFailed⟩,
        (retryEndM sch acc k ω').portMass⟩ := by
  unfold tileStepM; rw [h, hr]; rfl

lemma tileStepM_none (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k)
    (h : d.accept = false) (hr : d.retry = none) :
    tileStepM sch ω acc k d =
      ⟨⟨rollbackM sch acc k, acc.guards, acc.births ∪ hardAddM sch acc k,
        insert k acc.failed, insert k acc.retryFailed⟩, acc.mass⟩ := by
  unfold tileStepM; rw [h, hr]; rfl

/-- Case analysis of one tile step (kinds, flags, guards, births). -/
theorem tileStepM_cases (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k) :
    SameMeta (tileStepM sch ω acc k d).st acc.st ∧ acc.births ⊆ (tileStepM sch ω acc k d).births ∧
    acc.failed ⊆ (tileStepM sch ω acc k d).failed ∧
    ((d.accept = true ∧
        KindPendOK (sch.cfg k) (sch.seed k ω) acc.st.site (tileStepM sch ω acc k d).st.site ∧
        (tileStepM sch ω acc k d).guards = acc.guards ∪ (sch.cfg k).preconvSet acc.st ∧
        (tileStepM sch ω acc k d).births = acc.births ∧
        (tileStepM sch ω acc k d).failed = acc.failed) ∨
     (d.accept = false ∧ (tileStepM sch ω acc k d).guards = acc.guards ∧
        (tileStepM sch ω acc k d).births = acc.births ∪ hardAddM sch acc k ∧
        (tileStepM sch ω acc k d).failed = insert k acc.failed ∧
        ∃ ω' : TileOmega P H (sch.retryCfg k),
          KindPendOK (sch.retryCfg k) ω' (rollbackM sch acc k).site (tileStepM sch ω acc k d).st.site)) := by
  cases h : d.accept
  · cases hr : d.retry with
    | none =>
      rw [tileStepM_none sch ω acc k d h hr]
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, Finset.subset_union_left, Finset.subset_insert _ _, Or.inr
        ⟨rfl, rfl, rfl, rfl, auxSeedToTileOmega _ (fun j => ⟨0, by have := j.isLt; omega⟩),
          KindPendOK.refl _ _ _⟩⟩
    | some ω' =>
      rw [tileStepM_retry sch ω acc k d h ω' hr]
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, Finset.subset_union_left, Finset.subset_insert _ _, Or.inr
        ⟨rfl, rfl, rfl, rfl, ω', kindPendOK_runTileFreeM _ _ _ _ _ _ ω'⟩⟩
  · rw [tileStepM_accept sch ω acc k d h]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, le_rfl, le_rfl, Or.inl
      ⟨rfl, kindPendOK_runTileFreeM _ _ _ _ _ _ _, rfl, rfl, rfl⟩⟩

/-- **One tile step preserves the sweep invariant `AccInv`** (whatever the decision). -/
theorem accInv_tileStepM (st0 : GlobalStageState H.L) (R : ℕ)
    (hR : ∀ k, 10 * (sch.cfg k).B_cap * (sch.cfg k).R0 ≤ R)
    (acc : SweepAccM H.L sch.nT) (hI : AccInv sch ω st0 R acc.toSweepAcc) (k : Fin sch.nT)
    (d : TileDecision sch k) : AccInv sch ω st0 R (tileStepM sch ω acc k d).toSweepAcc := by
  obtain ⟨hmeta, hbirths, hfailed, hcase⟩ := tileStepM_cases sch ω acc k d
  set res := tileStepM sch ω acc k d with hres
  have hmeta' : SameMeta res.st st0 :=
    ⟨hmeta.1.trans hI.same.1, hmeta.2.1.trans hI.same.2.1, hmeta.2.2.1.trans hI.same.2.2.1,
      hmeta.2.2.2.trans hI.same.2.2.2⟩
  have hbsub : ∀ v ∈ acc.births, ∃ k' ∈ res.failed, v ∈ (sch.cfg k').Q_test := fun v hv => by
    obtain ⟨k', hk', hq⟩ := hI.births_sub v hv; exact ⟨k', hfailed hk', hq⟩
  have hgold : ∀ x ∈ acc.guards, ∃ p, (p ∈ st0.pendingSet ∨ p ∈ res.births) ∧
      ResetGeom.torusLinfDist H.L x p ≤ R := fun x hx => by
    obtain ⟨p, hp, hd⟩ := hI.guards x hx
    exact ⟨p, hp.imp_right (fun h => hbirths h), hd⟩
  rcases hcase with ⟨_hf, hKP, hguards, hbirth_eq, _⟩ | ⟨_hf, hguards, hbirth_eq, hkmem, ω', hKP⟩
  · refine ⟨hmeta', fun v hv => (hKP v).2.1 (hI.term_keep v hv), fun v hv => ?_, fun v hv => ?_,
      fun v hv => ?_, fun x hx => ?_⟩
    · rcases (hKP v).2.2 hv with h | h
      · exact hI.term_new v h
      · exact Or.inr ⟨k, h⟩
    · rw [(hKP v).1] at hv; rw [hbirth_eq]; exact hI.pend v hv
    · rw [hbirth_eq] at hv; exact hbsub v hv
    · rw [hguards] at hx
      rcases Finset.mem_union.mp hx with hx | hx'
      · exact hgold x hx
      · unfold TileConfig.preconvSet at hx'
        rw [sch.hmain_ord k] at hx'
        simp only [Bool.false_eq_true, ↓reduceIte] at hx'
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hx').2 with hp | hg
        · refine ⟨x, ?_, by rw [linf_self]; exact Nat.zero_le _⟩
          rw [hbirth_eq]; exact hI.mem_pendingSet hp
        · unfold TileConfig.guardSet at hg
          obtain ⟨p, hp, hd⟩ := (Finset.mem_filter.mp hg).2
          refine ⟨p, ?_, hd.trans (hR k)⟩
          rw [hbirth_eq]; exact hI.mem_pendingSet hp
  · refine ⟨hmeta', fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun x hx => ?_⟩
    · exact (hKP v).2.1 (by rw [rollbackM, markPending_kind]; exact hI.term_keep v hv)
    · rcases (hKP v).2.2 hv with h | h
      · rw [rollbackM, markPending_kind] at h; exact hI.term_new v h
      · exact absurd h (not_installWit_of_allAux _ (sch.hretry_aux k) ω' v)
    · rw [(hKP v).1] at hv
      replace hv := markPending_pending _ _ v hv
      rw [hbirth_eq]
      rcases hv with h | h
      · exact Or.inr (Finset.mem_union_right _ h)
      · exact (hI.pend v h).imp_right (fun h' => Finset.mem_union_left _ h')
    · rw [hbirth_eq] at hv
      rcases Finset.mem_union.mp hv with h | h
      · exact hbsub v h
      · exact ⟨k, hkmem ▸ Finset.mem_insert_self _ _, (Finset.mem_inter.mp h).1⟩
    · rw [hguards] at hx; exact hgold x hx

variable (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L)

/-- Induction over the prefixes of the mass-aware sweep. -/
theorem prefixAccM_induction (Q : ℕ → SweepAccM H.L sch.nT → Prop)
    (h0 : Q 0 (SweepAccM.init sch.nT st0))
    (hstep : ∀ j (hj : j < sch.order.length), Q j (prefixAccM sch ω d st0 j) →
      Q (j + 1) (tileStepM sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j])))
    (j : ℕ) (hj : j ≤ sch.order.length) : Q j (prefixAccM sch ω d st0 j) := by
  induction j with
  | zero => exact h0
  | succ j ih => rw [prefixAccM_succ sch ω d st0 j hj]; exact hstep j hj (ih (by omega))

theorem accInv_prefixAccM (R : ℕ) (hR : ∀ k, 10 * (sch.cfg k).B_cap * (sch.cfg k).R0 ≤ R)
    (j : ℕ) (hj : j ≤ sch.order.length) :
    AccInv sch ω st0 R (prefixAccM sch ω d st0 j).toSweepAcc :=
  prefixAccM_induction sch ω d st0 (fun _ acc => AccInv sch ω st0 R acc.toSweepAcc)
    (accInv_init sch ω st0 R) (fun _ _ h => accInv_tileStepM sch ω st0 R hR _ h _ _) j hj

theorem accInv_sweepRunM (R : ℕ) (hR : ∀ k, 10 * (sch.cfg k).B_cap * (sch.cfg k).R0 ≤ R) :
    AccInv sch ω st0 R (sweepRunM sch ω d st0).toSweepAcc := by
  rw [← prefixAccM_length]; exact accInv_prefixAccM sch ω d st0 R hR _ le_rfl

/-- **The failed tiles are exactly those rejected by the decision data** (all in the order). -/
theorem sweepRunM_failed (k : Fin sch.nT) (hk : k ∈ (sweepRunM sch ω d st0).failed) :
    (d k).accept = false ∧ ∃ j, ∃ hj : j < sch.order.length, sch.order[j] = k := by
  rw [← prefixAccM_length] at hk
  revert hk
  refine prefixAccM_induction sch ω d st0 (fun _ acc => k ∈ acc.failed →
    (d k).accept = false ∧ ∃ j, ∃ hj : j < sch.order.length, sch.order[j] = k)
    (fun h => absurd h (Finset.notMem_empty _)) (fun j hj ih h => ?_) _ le_rfl
  rcases (tileStepM_cases sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j])).2.2.2 with
    ⟨_, _, _, _, hf⟩ | ⟨ha, _, _, hf, _⟩
  · rw [hf] at h; exact ih h
  · rw [hf] at h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨ha, j, hj, rfl⟩
    · exact ih h

/-- If every rejected tile has a committed retry, `retryFailed` stays empty. -/
theorem sweepRunM_retryFailed (hd : ∀ k, (d k).accept = false → (d k).retry ≠ none) :
    (sweepRunM sch ω d st0).retryFailed = ∅ := by
  rw [← prefixAccM_length]
  refine prefixAccM_induction sch ω d st0 (fun _ acc => acc.retryFailed = ∅) rfl
    (fun j hj ih => ?_) _ le_rfl
  cases h : (d sch.order[j]).accept
  · cases hr : (d sch.order[j]).retry with
    | none => exact absurd hr (hd _ h)
    | some ω' => rw [tileStepM_retry sch ω _ _ _ h ω' hr]; exact ih
  · rw [tileStepM_accept sch ω _ _ _ h]; exact ih

/-! ## 3. Post-sweep state -/

theorem sweepEndM_E : (sweepEndM sch ω d st0).E = st0.E :=
  (accInv_sweepRunM sch ω d st0 (gRad sch) (le_gRad sch)).same.1
theorem sweepEndM_t0 : (sweepEndM sch ω d st0).t0 = st0.t0 :=
  (accInv_sweepRunM sch ω d st0 (gRad sch) (le_gRad sch)).same.2.1

lemma sweepEndM_site_kind (v : Torus3D H.L) :
    ((sweepEndM sch ω d st0).site v).kind = ((sweepRunM sch ω d st0).st.site v).kind :=
  markPending_kind _ _ v

theorem terminalSet_subset_sweepEndM : st0.terminalSet ⊆ (sweepEndM sch ω d st0).terminalSet := by
  intro v hv
  simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rw [sweepEndM_site_kind]
  exact (accInv_sweepRunM sch ω d st0 (gRad sch) (le_gRad sch)).term_keep v hv

theorem activeSet_sweepEndM_subset : (sweepEndM sch ω d st0).activeSet ⊆ st0.activeSet := by
  intro v hv
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  intro h0; apply hv
  rw [sweepEndM_site_kind]
  exact (accInv_sweepRunM sch ω d st0 (gRad sch) (le_gRad sch)).term_keep v h0

/-- **Installation provenance (raw).** -/
theorem sweepEndM_install_prov (v : Torus3D H.L) (hv : v ∈ (sweepEndM sch ω d st0).terminalSet)
    (hv0 : v ∉ st0.terminalSet) : ∃ k, InstallWit (sch.cfg k) (sch.seed k ω) v := by
  simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv0
  rw [sweepEndM_site_kind] at hv
  exact ((accInv_sweepRunM sch ω d st0 (gRad sch) (le_gRad sch)).term_new v hv).resolve_left hv0

/-- **Pending provenance (raw, `L∞` form).** -/
theorem sweepEndM_pending_prov (R : ℕ) (hR : ∀ k, 10 * (sch.cfg k).B_cap * (sch.cfg k).R0 ≤ R)
    (y : Torus3D H.L) (hy : y ∈ (sweepEndM sch ω d st0).pendingSet) :
    y ∈ st0.pendingSet ∨
    (∃ k ∈ (sweepRunM sch ω d st0).failed, y ∈ (sch.cfg k).Q_test) ∨
    ∃ p, (p ∈ st0.pendingSet ∨ ∃ k ∈ (sweepRunM sch ω d st0).failed, p ∈ (sch.cfg k).Q_test) ∧
      ResetGeom.torusLinfDist H.L y p ≤ R := by
  have hI := accInv_sweepRunM sch ω d st0 R hR
  simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨hk, hp⟩ := hy
  rw [sweepEndM_site_kind] at hk
  have hp' : y ∈ (sweepRunM sch ω d st0).guards ∨ ((sweepRunM sch ω d st0).st.site y).pending = true :=
    markPending_pending _ _ y hp
  rcases hp' with hg | hf
  · obtain ⟨p, hp0, hd⟩ := hI.guards y hg
    exact Or.inr (Or.inr ⟨p, hp0.imp_right (fun h => hI.births_sub p h), hd⟩)
  · rcases hI.mem_pendingSet (p := y) (by
        simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hk, hf⟩) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hI.births_sub y h))

end Sweep

/-! ## 4. Stage-level families -/

section Exec

open Multiscale

/-- **Stage execution data.** Schedules, reset radius per stage, and, for each sample, stage and input family:
the tile decisions at each energy, the stored first-reset vector (read on the active set only) and
the cuts added at the stage. -/
structure ExecDataM (P : ScaleParams) (H : HorizonConfig P) (PrivCoord : Type)
    (PrivVal : PrivCoord → Type) where
  sched : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val
  resetRad : Fin H.m → ℝ
  dec : FullOmega H.L H.m PrivCoord PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) → ℝ →
    ∀ k, TileDecision (sched s) k
  stored : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → ℝ →
    Torus3D H.L → ℂ
  extraCuts : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → Finset ℝ

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type} (D : ExecDataM P H PrivCoord PrivVal)
  (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)

/-- Post-sweep, pre-reset state family. -/
def execSweepStateM : ℝ → GlobalStageState H.L :=
  fun E => sweepEndM (D.sched s) ω (D.dec ω s st_in E) (st_in E)

/-- First-reset displacement family (exact root). -/
def execZM (E : ℝ) : {i // i ∈ (execSweepStateM D ω s st_in E).activeSet} → ℂ :=
  firstResetZ (D.resetRad s) (execSweepStateM D ω s st_in E)

/-- Stored post-reset vector (given data). -/
def execRStoredM (E : ℝ) : {i // i ∈ (execSweepStateM D ω s st_in E).activeSet} → ℂ :=
  fun i => D.stored ω s st_in E i.1

/-- Stage cut set. -/
def execCutsM (prevCuts : Finset ℝ) : Finset ℝ := prevCuts ∪ D.extraCuts ω s st_in

/-- Post-reset state family with an arbitrary stored vector `rS`. -/
def execNextWith (rS : ℝ → Torus3D H.L → ℂ) (E : ℝ) : GlobalStageState H.L :=
  updateActiveR (execSweepStateM D ω s st_in E)
    (fun i => ((execSweepStateM D ω s st_in E).site i.1).rExact + execZM D ω s st_in E i)
    (fun i => rS E i.1)

/-- Post-reset state family with the stored vector of the data. -/
def execNextM (E : ℝ) : GlobalStageState H.L := execNextWith D ω s st_in (D.stored ω s st_in) E

theorem execCutsM_mono (prevCuts : Finset ℝ) : prevCuts ⊆ execCutsM D ω s st_in prevCuts :=
  Finset.subset_union_left

theorem execM_evalE (prevCuts : Finset ℝ)
    (hE : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) → (st_in E).E = E) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      (execSweepStateM D ω s st_in E).E = E := fun E hEuv hnc => by
  rw [execSweepStateM, sweepEndM_E]
  exact hE E hEuv (fun h => hnc (execCutsM_mono D ω s st_in prevCuts h))

theorem execM_stage (E : ℝ) : (execSweepStateM D ω s st_in E).stage = s.val + 1 := rfl
theorem execM_t (E : ℝ) : (execSweepStateM D ω s st_in E).t = H.clock (s.val + 1) := rfl
theorem execM_t0 (E : ℝ) : (execSweepStateM D ω s st_in E).t0 = (st_in E).t0 := sweepEndM_t0 _ _ _ _
theorem execNextWith_stage (rS : ℝ → Torus3D H.L → ℂ) (E : ℝ) :
    (execNextWith D ω s st_in rS E).stage = s.val + 1 := rfl
theorem execNextWith_E (rS : ℝ → Torus3D H.L → ℂ) (E : ℝ) :
    (execNextWith D ω s st_in rS E).E = (st_in E).E := sweepEndM_E _ _ _ _

theorem execNextWith_pendingSet (rS : ℝ → Torus3D H.L → ℂ) (E : ℝ) :
    (execNextWith D ω s st_in rS E).pendingSet = (execSweepStateM D ω s st_in E).pendingSet := by
  ext x; simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

theorem execNextWith_terminalSet (rS : ℝ → Torus3D H.L → ℂ) (E : ℝ) :
    (execNextWith D ω s st_in rS E).terminalSet = (execSweepStateM D ω s st_in E).terminalSet := by
  ext x; simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-- **Guard provenance (raw `L¹` form, radius `3 gRad`).** -/
theorem execM_pending_guard (E : ℝ) (y : Torus3D H.L)
    (hy : y ∈ (execSweepStateM D ω s st_in E).pendingSet) :
    (∃ y' ∈ (st_in E).pendingSet, ResetGeom.torusL1Dist H.L y y' ≤ 3 * gRad (D.sched s)) ∨
    (∃ k ∈ (sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).failed,
      ∃ p ∈ ((D.sched s).cfg k).Q_test, ResetGeom.torusL1Dist H.L y p ≤ 3 * gRad (D.sched s)) := by
  have hL1 : ∀ p, ResetGeom.torusLinfDist H.L y p ≤ gRad (D.sched s) →
      ResetGeom.torusL1Dist H.L y p ≤ 3 * gRad (D.sched s) := fun p hp =>
    (torusL1Dist_le_three_mul_linf H.L y p).trans (Nat.mul_le_mul_left 3 hp)
  rcases sweepEndM_pending_prov (D.sched s) ω _ (st_in E) _ (le_gRad _) y hy with
    h | ⟨k, hk, hq⟩ | ⟨p, hp, hd⟩
  · exact Or.inl ⟨y, h, by rw [ResetGeom.torusL1Dist_self]; exact Nat.zero_le _⟩
  · exact Or.inr ⟨k, hk, y, hq, by rw [ResetGeom.torusL1Dist_self]; exact Nat.zero_le _⟩
  · rcases hp with h | ⟨k, hk, hq⟩
    · exact Or.inl ⟨p, h, hL1 p hd⟩
    · exact Or.inr ⟨k, hk, p, hq, hL1 p hd⟩

/-- **Installation provenance (`SweepInstallProvenance`) for the mass-aware stage execution.** -/
theorem execM_install (hseed : ∀ k x, 1 ≤ s.val →
      omegaNextFlip ((D.sched s).cfg k) ((D.sched s).seed k ω) x = true →
      ∃ i : Fin (H.m - 1), s.val ≤ i.val + 1 ∧ fullOmegaFlips ω (x, i) = true)
    (R_u : ℕ) (hRu : ∀ k, 3 * (((D.sched s).cfg k).B_cap + 1) * ((D.sched s).cfg k).R0 ≤ R_u)
    (E : ℝ) (v : Torus3D H.L) (hv : v ∈ (execSweepStateM D ω s st_in E).terminalSet)
    (hv0 : v ∉ (st_in E).terminalSet) :
    (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧
      fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m (s.val + 1) R_u v := by
  obtain ⟨k, hlate, hs1, _, x, hflip, hd⟩ := sweepEndM_install_prov (D.sched s) ω _ (st_in E) v hv hv0
  refine ⟨?_, ?_⟩
  · have hl : H.lam > (H.clock s.val) ^ Freedman.aPar := by
      have := hlate; unfold TileConfig.isLate TileConfig.t at this; exact of_decide_eq_true this
    have ha : 0 ≤ Freedman.aPar := by unfold Freedman.aPar; norm_num
    have hle : H.clock (s.val + 1) ≤ H.clock s.val := by
      rw [H.clock_succ]
      exact mul_le_of_le_one_left (H.clock_pos s.val).le P.hq_lt1.le
    exact lt_of_le_of_lt (Real.rpow_le_rpow (H.clock_pos _).le hle ha) hl
  · obtain ⟨i, hi, hfi⟩ := hseed k x hs1 hflip
    unfold Multiscale.ordInstallFlipEvent
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ?_, ?_⟩
    · calc ResetGeom.torusL1Dist H.L v x ≤ 3 * ResetGeom.torusLinfDist H.L v x :=
            torusL1Dist_le_three_mul_linf H.L v x
        _ = 3 * ResetGeom.torusLinfDist H.L x v := by rw [torusLinfDist_comm]
        _ ≤ 3 * ((((D.sched s).cfg k).B_cap + 1) * ((D.sched s).cfg k).R0) := Nat.mul_le_mul_left 3 hd
        _ ≤ R_u := by rw [← Nat.mul_assoc]; exact hRu k
    · unfold StageState.siteFlipTailEvent
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by omega, hfi⟩

/-- Packaging into `StageTransitionOutput` for an arbitrary stored vector. -/
def execTransitionWith (rS : ℝ → Torus3D H.L → ℂ) (η : Torus3D H.L → Bool) (prevCuts : Finset ℝ)
    (cellBound : ℕ)
    (hlegal : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      (execNextWith D ω s st_in rS E).stage = s.val + 1 ∧
        LegalStageBoundary P H η (execNextWith D ω s st_in rS E))
    (hconst : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell (execCutsM D ω s st_in prevCuts) E₁ E₂ →
      (execSweepStateM D ω s st_in E₁).activeSet = (execSweepStateM D ω s st_in E₂).activeSet) :
    StageTransitionOutput P H η s.val :=
  StageTrans.nonClearing_stage_transition P H η s.val (execSweepStateM D ω s st_in)
    (execZM D ω s st_in) (fun E i => rS E i.1) (execCutsM D ω s st_in prevCuts) cellBound
    hlegal hconst

end Exec

end

end Anderson3D.GapA.Exec
