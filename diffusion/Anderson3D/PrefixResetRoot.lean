import Anderson3D.PrefixResetLevel
import Anderson3D.AugRunResetRun
import Anderson3D.AugRunRows

/-!
# The exact state at the root of the two stored resets of the finished run

At every energy of the band off a finite set of cuts the finished run has a legal state with vanishing exact residual, whose discrete
fields are those of the stored records, and the stored values are close to it. This is the hypothesis `ResetRoot` of `exists_resetGood`.

* `first_resetRoot` : the first reset; the state is the one after the first reset;
* `second_resetRoot` : the second reset; the state is the one after the commit and the exact second reset (`GapCCore.RootState`);
* `run_firstRoot`, `run_secondRoot` : both for the stored run of a horizon, for every sample and stage, with the rows of `ViolRows`.
-/

namespace Anderson3D.PrefixReset

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans Anderson3D.OrdinaryTile
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.GapCRow Anderson3D.GapBIn Anderson3D.GapCCore
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0 Anderson3D.AugSweep
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAcc)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

/-- The sweep end carries the stored records, for an abstract stored run. -/
lemma hasRec_exec {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val} {RL : RunLoc sch} {rad : Fin H.m → ℝ}
    (hD : RunLocOK RL P.u P.v) {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ}
    (hrQ : RecQ RL s.val ω st cuts) {E : ℝ} (hE : E ∈ Ioo P.u P.v) (hn : E ∉ (cuts : Set ℝ)) :
    HasRec (execSweepStateM (storedExec RL rad) ω s st E) (sweepRec RL ω s E) := hasRec_sweepEnd hD s E (hrQ.1 E hE hn)

/-- The state after an exact first reset, for an abstract stored run. -/
lemma resetRoot_of_next {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} {D : ExecDataM P H X V}
    {ω : FullOmega H.L H.m X V} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E : ℝ} {r : Torus3D H.L → SRec}
    (hrec : HasRec (execSweepStateM D ω s st E) r) (hTT : IsUnit (termBlockReal (execSweepStateM D ω s st E)).det)
    (hleg : LegalStageBoundary P H (fullOmegaTrueSign ω) (execNextM D ω s st E)) (hs : (execNextM D ω s st E).stage = s.val + 1)
    (hE : (execNextM D ω s st E).E = E) {e₁ e₂ d : ℝ}
    (h₁ : ∀ i ∈ (execSweepStateM D ω s st E).activeSet,
      ‖((execSweepStateM D ω s st E).site i).rStored - ((execSweepStateM D ω s st E).site i).rExact‖ ≤ e₁)
    (h₂ : ∀ i, ‖execZM D ω s st E i‖ ≤ e₂) (hd : e₂ + e₁ ≤ d) :
    ResetRoot P.c_r P.c_A (diagC P) P.C_A P.M_aux P.C_r P.ρ_shift P.C_met P.c_ell d (H.clock (s.val + 1)) r E
      (execNextM D ω s st E) := by
  have ht : (execNextM D ω s st E).t = H.clock (s.val + 1) := by rw [hleg.t_eq, hs]
  have hg : ∀ x, ((r x).site.kind = ((execNextM D ω s st E).site x).kind ∧ (r x).site.a = ((execNextM D ω s st E).site x).a ∧
      (r x).site.ℓ = ((execNextM D ω s st E).site x).ℓ) ∧ (r x).site.rStored = ((execSweepStateM D ω s st E).site x).rStored := fun x => by
    obtain ⟨g1, g2, g3, g4, -⟩ := eraseExact_eq_iff.mp (hrec x)
    exact ⟨⟨g1.symm, g2.symm, g3.symm⟩, g4.symm⟩
  refine
    { t_eq := ht
      E_eq := hE
      coords := resetCoords_of_legal hleg
      root := hleg.exact_reset
      ell := fun i hi => (hleg.ell_bounds i hi).1
      term := hTT
      met := fun x y => ?_
      env := ⟨ht.symm, fun x => (hg x).1.1, fun x => (hg x).1.2.1, fun x => (hg x).1.2.2⟩
      start := fun i hi => ?_ }
  · have h := hleg.collapsed_metric x y
    rwa [ht] at h
  · have hi' : i ∈ (execSweepStateM D ω s st E).activeSet := hi
    have hrE : ((execNextM D ω s st E).site i).rExact = ((execSweepStateM D ω s st E).site i).rExact + execZM D ω s st E ⟨i, hi'⟩ :=
      dite_eq_left hi'
    rw [(hg i).2, hrE]
    refine le_trans ?_ hd
    refine le_trans ?_ (add_le_add (h₂ ⟨i, hi'⟩) (h₁ i hi'))
    rw [← sub_sub, add_comm ‖_‖]
    exact norm_sub_le _ _

/-- Stored against exact active values at the end of the sweep. -/
lemma sweepEnd_near {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} {D : ExecDataM P H X V}
    {ω : FullOmega H.L H.m X V} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} {Ic : Incl P} {π : Par} {C_ord c_o : ℝ}
    {Q : FamPred H X V} (hS : SweepSmall P H) (hO : SchedOK D ω s) (hin : bufC Ic π C_ord c_o (ExtraQ π Q) s ω st cuts) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hn : E ∉ (cuts : Set ℝ)) (hC : TrialsCommitted (D.sched s) ω (D.dec ω s st E) (st E)) :
    ∀ i ∈ (execSweepStateM D ω s st E).activeSet,
      ‖((execSweepStateM D ω s st E).site i).rStored - ((execSweepStateM D ω s st E).site i).rExact‖ ≤ 2 * H.clock s ^ (5000 : ℕ) := by
  intro i hi
  have hF : FamRegular s.val ω st cuts := hin.1.2
  have hb := (hin.1.1 E hE hn).1.buf
  have hB := entryBox_of_buffered hS hb
  have hT := sweepTruth_of_entry (D.sched s) ω hS hb hO.rule hO.seed (hF.sign_cons E hE hn) (hin.2.aux E hE hn)
  have hst : (st E).t = H.clock s := by rw [hb.legal.t_eq, hb.stage_eq]
  have hj : ((execSweepStateM D ω s st E).site i).kind ≠ .terminal := (Finset.mem_filter.mp hi).2
  exact sweepEndM_err (hO.valid) hT hC hB (ε := H.clock s ^ (5000 : ℕ))
    (fun v hk => ((hb.legal.r_bounds v (mem_active_of_ne (by rw [hk]; exact fun h => by cases h))).2.2).trans
      (by linarith)) (fun v hk => by
        have := hb.legal.stored_prec v (mem_active_of_ne hk)
        rwa [hst] at this) i hj

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I}

/-- **The first reset.** -/
theorem first_resetRoot (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    {ω : z.Om} {s : Fin z.H.m} {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} (hin : Buf3 z T s.val ω st cuts) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hn : E ∉ (execCutsM (Ex3 z T) ω s st cuts : Set ℝ)) {d : ℝ}
    (hd : budget3 z.H exp3 k.Cθ s + precBd z.H s + 2 * z.H.clock s ^ (5000 : ℕ) ≤ d) :
    ResetRoot z.P.c_r z.P.c_A (diagC z.P) z.P.C_A z.P.M_aux z.P.C_r z.P.ρ_shift z.P.C_met z.P.c_ell d (z.H.clock (s.val + 1))
      (sweepRec (P := z.P) (H := z.H) (RL3 z T) ω s E) E (execNextM (Ex3 z T) ω s st E) := by
  have hD : RunLocOK (RL3 z T) z.P.u z.P.v := schedRunLocOK _ _ _ _ L.ok z.S0
  have hO : SchedOK (Ex3 z T) ω s := schedOK_stored ω s
  have hn' := mem_execCuts_of_prev hn
  have hF : FamRegular s.val ω st cuts := hin.1.2
  have hCom := (stageInS3 L h1 h2 h3 h4 hin).committed E hE hn
  have hEin : (st E).E = E := hF.energy E hE hn'
  have hmid := stageMap3 L h1 h2 h3 h4 ω s st cuts hin
  have hbm := (hmid.1.1 E hE hn).1.buf
  have hleg := hbm.legal
  have hrec := hasRec_exec (P := z.P) (H := z.H) (RL := RL3 z T) (rad := (stdRad z.H k.Kr ·.val)) (st := st) (cuts := cuts) hD
    hin.2.rest.1 hE hn'
  have hTT := termBlock_storedExec (rad := (stdRad z.H k.Kr ·.val)) hD hin.2.rest.1 hE hEin hn
  have hsm := root_small L h1 h2 h3 h4 hin hE hn
  have hen := hmid.1.2.energy E hE hn
  refine resetRoot_of_next (P := z.P) (H := z.H) (D := Ex3 z T) (ω := ω) (s := s) (st := st) (E := E)
    (r := sweepRec (P := z.P) (H := z.H) (RL3 z T) ω s E) hrec hTT hleg hbm.stage_eq hen (e₁ := 2 * z.H.clock s ^ (5000 : ℕ))
    (e₂ := budget3 z.H exp3 k.Cθ s + precBd z.H s) (sweepEnd_near (P := z.P) (H := z.H) (D := Ex3 z T) z.facts.small.sweep hO hin hE hn' hCom) hsm hd

/-- **The second reset**, for the state before the commit. -/
theorem second_resetRoot (L : LocalRow z T) {ω : z.Om} {s : Fin z.H.m} (hJ : s.val + 1 ≤ z.H.J_clear)
    {pre : StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val}
    (hbm : BufMid3 z T (s.val + 1) ω pre.nextState pre.stageCuts) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ allCuts (RL3 z T) k.B0 k.C₅ ω s pre) {d : ℝ}
    (hd : budget3 z.H exp3 k.Cθ s + z.H.clock (s.val + 1) ^ (5000 : ℕ) ≤ d) :
    ∃ S, ResetRoot z.P.c_r z.P.c_A (diagC z.P) z.P.C_A z.P.M_aux z.P.C_r z.P.ρ_shift z.P.C_met z.P.c_ell d (z.H.clock (s.val + 1))
      (clearRec (P := z.P) (H := z.H) (RL3 z T) ω s E) E S := by
  have hD : RunLocOK (RL3 z T) z.P.u z.P.v := schedRunLocOK _ _ _ _ L.ok z.S0
  have hF : E ∉ pre.stageCuts := fun h => hc (Finset.mem_union_left _ (stageCuts_sub_clrCuts h))
  have hroot := rootState_run (α := exp3) exp3_le k.hCθ.le (k.core z.σ z.hσ0 z.hσ_lt)
    z.coreNum (le_trans (by norm_num) k.h5 : (0 : ℝ) ≤ k.C₅) hD k.B0 hJ hbm hE hc (fun _ => 0)
  obtain ⟨e1, e2⟩ := runNst_env hD (fun _ => rfl) hbm.2.rest.1 hE hc _ hroot
  have hleg := (hbm.1.1 E hE (by exact_mod_cast hF)).1.buf.legal
  refine ⟨_, hroot.t_eq, hbm.1.2.energy E hE (by exact_mod_cast hF), hroot.coords, hroot.root, fun i hi => ?_, hroot.term, fun x y => ?_,
    ⟨hroot.t_eq.symm, fun x => (e1 x).1, fun x => (e1 x).2.1, fun x => (e1 x).2.2⟩, fun i hi => (e2 i hi).trans hd⟩
  · have hs := applySimultaneousCommit_site_surv (pre.nextState E) z.P.σ (fullOmegaTrueSign ω) (runV (RL3 z T) k.B0 k.C₅ ω s pre E)
      (runF (RL3 z T) k.B0 k.C₅ ω s pre E) hi
    refine (hleg.ell_bounds i hs.1).1.trans (le_of_eq ?_)
    exact hs.2.2.2.2.1.symm.trans (updateActiveR_env _ _ _ i).2.2.symm
  · have h := hroot.met x y
    rwa [hroot.t_eq] at h

/-! ## The stored run of a horizon -/

/-- **The first reset of the stored run**, at every energy off a finite set. -/
theorem run_firstRoot {c : Consts4 ha hab hb} (V : ViolRows c) (z : Hz c.k) (ω : z.Om) (s : Fin z.H.m) {d : ℝ}
    (hd : budget3 z.H exp3 c.k.Cθ s + precBd z.H s + 2 * z.H.clock s ^ (5000 : ℕ) ≤ d) :
    ∃ F : Finset ℝ, ∀ E ∈ Ioo z.P.u z.P.v, E ∉ F → ∃ S,
      ResetRoot z.P.c_r z.P.c_A (diagC z.P) z.P.C_A z.P.M_aux z.P.C_r z.P.ρ_shift z.P.C_met z.P.c_ell d (z.H.clock (s.val + 1))
        (sweepRec (P := z.P) (H := z.H) (RL3 z (stdT c.k c.D z)) ω s E) E S := by
  obtain ⟨G, -⟩ := c.dag z
  have R := V.rows z
  let acc := run3 (c.loc z) R.sound R.retry (firstNear_std c z) R.join (c.second z) G ω s.val s.isLt.le
  exact ⟨execCutsM (Ex3 z (stdT c.k c.D z)) ω s acc.state acc.cuts, fun E hE hn => ⟨_, first_resetRoot (c.loc z) R.sound R.retry
    (firstNear_std c z) R.join acc.buf hE (by exact_mod_cast hn) hd⟩⟩

/-- **The second reset of the stored run**, at every energy off a finite set. -/
theorem run_secondRoot {c : Consts4 ha hab hb} (V : ViolRows c) (z : Hz c.k) (ω : z.Om) (s : Fin z.H.m) (hJ : s.val + 1 ≤ z.H.J_clear)
    {d : ℝ} (hd : budget3 z.H exp3 c.k.Cθ s + z.H.clock (s.val + 1) ^ (5000 : ℕ) ≤ d) :
    ∃ F : Finset ℝ, ∀ E ∈ Ioo z.P.u z.P.v, E ∉ F → ∃ S,
      ResetRoot z.P.c_r z.P.c_A (diagC z.P) z.P.C_A z.P.M_aux z.P.C_r z.P.ρ_shift z.P.C_met z.P.c_ell d (z.H.clock (s.val + 1))
        (clearRec (P := z.P) (H := z.H) (RL3 z (stdT c.k c.D z)) ω s E) E S := by
  obtain ⟨G, -⟩ := c.dag z
  have R := V.rows z
  let acc := run3 (c.loc z) R.sound R.retry (firstNear_std c z) R.join (c.second z) G ω s.val s.isLt.le
  exact ⟨_, fun E hE hn => second_resetRoot (c.loc z) hJ
    (preOut_mid (c.loc z) R.sound R.retry (firstNear_std c z) R.join G ω s acc) hE hn hd⟩

end

end Anderson3D.PrefixReset
