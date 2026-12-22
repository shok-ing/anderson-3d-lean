import Anderson3D.MasterRepair3Skeleton

/-!
# Site densities: the first reset of the finished run

The stage map of the finished proof uses that the displacement of the first reset is at most the budget
`budget3`, but its conclusion does not record it. Here the bound is recovered for every choice
`Consts3` of the constants, from the statement of the stage map alone.

* `stageInS3` : the per-stage input of the stage map for the stored run (as in the proof of `stageMap3`).
* `rootAt_cell` : off the cuts, each cell with an active site contains an energy at which the exact root
  is admissible and small (`GapLoc.RootAt`).
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

/-- **The per-stage input of the stage map** for the stored run and any buffered entering family.
Same argument as in `stageMap3`. -/
theorem stageInS3 (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) {ω : z.Om} {s : Fin z.H.m} {st_in : ℝ → GlobalStageState z.H.L}
    {prevCuts : Finset ℝ} (hin : Buf3 z T s.val ω st_in prevCuts) :
    StageInS (Ex3 z T) ω s st_in prevCuts z.Ic k.π
      (GapCLegal.stdScales z.H (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep k.q))
      (GapAJoin.coreMG GapAJoin.joinΛ (1 / 2) CrB) GapAJoin.joinΛ (CrB + CrB / (1 / 2)) (FullAssemblyRepaired3.kappaSw k.q)
      (rhoSw z.P) (10 * k.C_e) k.C₀ k.C_D (budget3 z.H exp3 k.Cθ s) := by
  have hD := schedRunLocOK (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ L.ok z.S0
  obtain ⟨c', κr, D, tr, c0, c1, hP, hrs, hclk⟩ := h3
  refine GapLoc.StoredPre.stageInS (Qf := Pin3 z T) hD z.facts.small.sweep c0 c1 hP
      (hrs s) (z.coreNum.entry (s.val + 1)) (GapLoc.start_of_coreEx s (hclk (s.val + 1))) hin
      ⟨h1 ω s st_in prevCuts hin, h2 ω s st_in prevCuts hin, ?_⟩
  exact k.join z.σ z.hσ0 (z.hσ_lt.trans_le (min_le_right _ _)) z.H (z.facts.extra 0).2.2.1 z.Ic k.π _ _
    exp3 k.Cθ _ _ _ (Ex3 z T) ω s st_in prevCuts le_rfl k.hCj k.h8 z.facts.small (z.facts.rooms s)
    z.facts.install (schedOK_stored ω s) hin
    (fun E hE hn => committed_rows (h1 ω s st_in prevCuts hin E hE hn)
      (h2 ω s st_in prevCuts hin E hE hn))
    (h4 ω s st_in prevCuts hin)

section Spoil

variable {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type}

open Classical in
/-- The execution data `D` with the wrong stored value `g` of the first reset on the energies in `S`, for
one sample, stage and entering family, and with the further cuts `C`. -/
def spoil (D : ExecDataM P H X V) (ω₀ : FullOmega H.L H.m X V) (s₀ : Fin H.m)
    (st₀ : ℝ → GlobalStageState H.L) (S : Set ℝ) (C : Finset ℝ) (g : ℂ) : ExecDataM P H X V where
  sched := D.sched
  resetRad := D.resetRad
  dec := D.dec
  stored := fun ω s st E x => if (ω = ω₀ ∧ s = s₀ ∧ st = st₀) ∧ E ∈ S then g else D.stored ω s st E x
  extraCuts := fun ω s st => D.extraCuts ω s st ∪ C

variable {D : ExecDataM P H X V} {ω ω₀ : FullOmega H.L H.m X V} {s s₀ : Fin H.m}
  {st st₀ : ℝ → GlobalStageState H.L} {S : Set ℝ} {C : Finset ℝ} {g : ℂ} {E : ℝ}

lemma spoil_in (h : (ω = ω₀ ∧ s = s₀ ∧ st = st₀) ∧ E ∈ S) (x : Torus3D H.L) :
    (spoil D ω₀ s₀ st₀ S C g).stored ω s st E x = g := ite_eq_left h

lemma spoil_out (h : ¬((ω = ω₀ ∧ s = s₀ ∧ st = st₀) ∧ E ∈ S)) (x : Torus3D H.L) :
    (spoil D ω₀ s₀ st₀ S C g).stored ω s st E x = D.stored ω s st E x := ite_eq_right h

lemma spoil_next_stored {i : Torus3D H.L} (hi : i ∈ (execSweepStateM D ω s st E).activeSet) :
    ((execNextM (spoil D ω₀ s₀ st₀ S C g) ω s st E).site i).rStored =
      (spoil D ω₀ s₀ st₀ S C g).stored ω s st E i := dite_eq_left hi

lemma spoil_active {i : Torus3D H.L} (hi : i ∈ (execSweepStateM D ω s st E).activeSet) :
    i ∈ (execNextM (spoil D ω₀ s₀ st₀ S C g) ω s st E).activeSet := hi

lemma spoil_cuts (prevCuts : Finset ℝ) :
    execCutsM (spoil D ω₀ s₀ st₀ S C g) ω s st prevCuts = execCutsM D ω s st prevCuts ∪ C :=
  (Finset.union_assoc _ _ _).symm

lemma spoil_ok (h : SchedOK D ω s) : SchedOK (spoil D ω₀ s₀ st₀ S C g) ω s :=
  ⟨h.valid, h.casc, h.rule, h.seed⟩

/-- The per-stage input for the changed data, if no energy of `S` off the cuts `C` is an admissible root. -/
theorem spoil_stageInS {prevCuts : Finset ℝ} {I : Incl P} {π : Par} {Sc : GapCLegal.InstallScales}
    {M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε : ℝ}
    (hS : ∀ e₁ e₂, Replay.sameCell C e₁ e₂ → (e₁ ∈ S ↔ e₂ ∈ S))
    (hno : (ω = ω₀ ∧ s = s₀ ∧ st = st₀) → ∀ e ∈ Ioo P.u P.v, e ∉ C → e ∈ S →
      ¬ RootAt P H I π Sc s (fullOmegaTrueSign ω) ε (execSweepStateM D ω s st e) (execZM D ω s st e))
    (J : StageInS D ω s st prevCuts I π Sc M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε) :
    StageInS (spoil D ω₀ s₀ st₀ S C g) ω s st prevCuts I π Sc M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε := by
  have hsub : execCutsM D ω s st prevCuts ⊆ execCutsM (spoil D ω₀ s₀ st₀ S C g) ω s st prevCuts := by
    rw [spoil_cuts]; exact Finset.subset_union_left
  have hsubC : C ⊆ execCutsM (spoil D ω₀ s₀ st₀ S C g) ω s st prevCuts := by
    rw [spoil_cuts]; exact Finset.subset_union_right
  refine ⟨fun e he hen => J.committed e he fun h => hen (hsub h), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun e₁ he₁ e₂ he₂ hs => J.const.dec e₁ he₁ e₂ he₂ (GapC.sameCell_mono hsub hs)
  · intro e₁ he₁ e₂ he₂ hs x
    have h5 := J.const.stored e₁ he₁ e₂ he₂ (GapC.sameCell_mono hsub hs) x
    have h6 := hS e₁ e₂ (GapC.sameCell_mono hsubC hs)
    by_cases hc : (ω = ω₀ ∧ s = s₀ ∧ st = st₀) ∧ e₁ ∈ S
    · exact (spoil_in hc x).trans (spoil_in ⟨hc.1, h6.1 hc.2⟩ x).symm
    · exact (spoil_out hc x).trans (h5.trans (spoil_out (fun h => hc ⟨h.1, h6.2 h.2⟩) x).symm)
  · intro e he hen hR
    by_cases hc : (ω = ω₀ ∧ s = s₀ ∧ st = st₀) ∧ e ∈ S
    · exact absurd hR (hno hc.1 e he (fun h => hen (hsubC h)) hc.2)
    · intro j
      rw [spoil_out hc]
      exact J.stored e he (fun h => hen (hsub h)) hR j
  · exact fun e he hen => J.sweepEnd e he fun h => hen (hsub h)

end Spoil

/-- **The displacement of the first reset is small somewhere in every cell.** -/
theorem rootAt_cell (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) {ω : z.Om} {s : Fin z.H.m} {st_in : ℝ → GlobalStageState z.H.L}
    {prevCuts : Finset ℝ} (hin : Buf3 z T s.val ω st_in prevCuts) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hn : E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ)) {i : Torus3D z.H.L}
    (hi : i ∈ (execSweepStateM (Ex3 z T) ω s st_in E).activeSet) :
    ∃ e ∈ Ioo z.P.u z.P.v, e ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) ∧
      Replay.sameCell (execCutsM (Ex3 z T) ω s st_in prevCuts) E e ∧
      RootAt z.P z.H z.Ic k.π
        (GapCLegal.stdScales z.H (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep k.q)) s
        (fullOmegaTrueSign ω) (budget3 z.H exp3 k.Cθ s) (execSweepStateM (Ex3 z T) ω s st_in e)
        (execZM (Ex3 z T) ω s st_in e) := by
  by_contra hne
  set C₀ := execCutsM (Ex3 z T) ω s st_in prevCuts with hC₀
  set g : ℂ := ((z.P.C_r + 2 : ℝ) : ℂ) with hg
  have hmap := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.2 _ _ (recAnd (RL3 z T) (Pin3 z T)) (fun _ _ _ _ => True)
    (spoil (Ex3 z T) ω s st_in {e | Replay.sameCell C₀ E e} C₀ g)
    (fun ω' s' => spoil_ok (schedOK_stored ω' s')) (fun _ => rfl) (fun ω' s' st' pc' hb' =>
      ⟨spoil_stageInS (fun e₁ e₂ h => ⟨fun h' => sameCell_trans' h' h,
          fun h' => sameCell_trans' h' (sameCell_symm' h)⟩)
        (fun hc e he hen heS hR => by
          obtain ⟨rfl, rfl, rfl⟩ := hc
          exact hne ⟨e, he, hen, heS, hR⟩)
        (stageInS3 L h1 h2 h3 h4 hb'), trivial⟩) ω s st_in prevCuts hin
  rw [spoil_cuts, ← hC₀, Finset.union_self] at hmap
  have hn' := hn
  have hES : E ∈ {e | Replay.sameCell C₀ E e} := sameCell_refl' C₀ E
  generalize hN : execNextM (spoil (Ex3 z T) ω s st_in {e | Replay.sameCell C₀ E e} C₀ g) ω s st_in = N
    at hmap
  have hB := (hmap.1.1 E hE hn').1.buf
  have hi' : i ∈ (N E).activeSet := by rw [← hN]; exact spoil_active hi
  have h5 := hmap.1.2.stored_prec E hE hn' i hi'
  have h6 : ((N E).site i).rStored = g := by
    rw [← hN]
    exact (spoil_next_stored hi).trans (spoil_in ⟨⟨rfl, rfl, rfl⟩, hES⟩ i)
  have h8 := (hB.legal.r_bounds i hi').2.2
  have ht : (N E).t ^ (5000 : ℕ) ≤ 1 := by
    rw [hB.legal.t_eq]
    exact pow_le_one₀ (z.H.clock_pos _).le (z.H.clock_le_one _)
  have h9 : ‖g‖ = z.P.C_r + 2 := by
    rw [hg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    linarith [z.P.hcr_pos, z.P.hcr_le]
  rw [h6] at h5
  have h10 := norm_sub_norm_le g ((N E).site i).rExact
  linarith

end

end Anderson3D.Dens
