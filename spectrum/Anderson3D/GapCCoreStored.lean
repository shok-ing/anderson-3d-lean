import Anderson3D.GapCCoreRoot
import Anderson3D.GapLocClear

/-!
# Part C, commit core, part 7: the commit along the stored run

`RL` is the stored run whose clearing data are `clearLoc … B0 C`.

* `runNode` : node cuts at a clearing anchor: the cuts after the first reset of the sites it reads.
* `MidRec` : the sweep output carries the stored records (the clause `RecQm RL` of Part A).
* `recConst_of_rec` : `RecConst` from it.
* `clr_eq_clear` : off the cuts, the installed and failed sets of the glue are
  those of the stored run.
* `moreRun` : the cuts of the stored run after the stage.
-/

namespace Anderson3D.GapCCore

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapB Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.GapA.Exec
open Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

/-- Cuts and records after the first reset of stage `s`. -/
abbrev midOf (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) : Pr H :=
  midPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)

/-- **Node cuts at the clearing anchor `y`.** -/
def runNode (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (y : Torus3D H.L) : Finset ℝ := (recBall H s y).biUnion (midOf RL ω s).1

/-- **Cuts of the stored run after stage `s`.** -/
def moreRun (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) : Finset ℝ :=
  Finset.univ.biUnion (stagePair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).1

/-- **The sweep output carries the stored records** off its cuts. -/
def MidRec (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) : Prop :=
  ∀ E ∈ Ioo P.u P.v, E ∉ (pre.stageCuts : Set ℝ) → HasRec (pre.nextState E) ((midOf RL ω s).2 E)

variable {RL : RunLoc sch} {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
  {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}

/-- The heat step reads the stored record. -/
lemma recFull_of_hasRec {st : GlobalStageState H.L} {r : Torus3D H.L → SRec} (h : HasRec st r)
    (x : Torus3D H.L) : recFull st x = toSiteRec (r x) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := eraseExact_eq_iff.mp (h x)
  unfold recFull toSiteRec
  simp only [SiteRec.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption

/-- **`RecConst`** from the record clause after the first reset. -/
theorem recConst_of_rec (hD : RunLocOK RL P.u P.v)
    (h : MidRec RL ω s pre) : RecConst pre (runNode RL ω s) :=
  fun y lo hi hcell E hE hEc E' hE' hEc' x hx => by
    have hs := sameCell_biUnion.mp (sameCell_of_isCell hcell hE hE') x hx
    have h1 := recFull_of_hasRec (h E (hcell.sub hE) (by exact_mod_cast hEc)) x
    have h2 := recFull_of_hasRec (h E' (hcell.sub hE') (by exact_mod_cast hEc')) x
    have h3 : (midOf RL ω s).2 E x = (midOf RL ω s).2 E' x :=
      midPair_const ω hD s (runPair_const ω hD s.val) x E E' hs
    rw [← h3, ← h1] at h2
    unfold recFull at h2
    simp only [SiteRec.mk.injEq] at h2
    exact ⟨h2.1.symm, h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.symm⟩

/-- The cuts of every clearing anchor are among the cuts of the stage. -/
lemma ancCuts_sub_moreRun (hD : RunLocOK RL P.u P.v) (hs : s.val + 1 ≤ H.J_clear) (c : Torus3D H.L) :
    ancCuts (clearLayer (RL.clear s)) ω (midOf RL ω s).1 (midOf RL ω s).2 c ⊆ moreRun RL ω s := by
  intro e he
  refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ?_⟩
  unfold stagePair
  rw [ite_eq_left hs]
  refine input_sub_stepCuts ((hD.reset2 s).reads _ id) ω _ _ (Finset.mem_singleton_self c) ?_
  exact Finset.mem_biUnion.mpr ⟨c, (hD.clear s).self' c, he⟩

section Sets

variable [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)]

/-- **One decision**: the stored one is the one of the glue, off the cuts of the anchor. -/
theorem clrDec_eq_anc (hD : RunLocOK RL P.u P.v) {B0 : ℕ} {C : ℝ}
    (hcl : RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (h : MidRec RL ω s pre) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hF : E ∉ pre.stageCuts) (c : Torus3D H.L)
    (hc : E ∉ ancCuts (clearLayer (RL.clear s)) ω (midOf RL ω s).1 (midOf RL ω s).2 c) :
    (ancDec (clearLayer (RL.clear s)) P.u P.v ω (midOf RL ω s).1 (midOf RL ω s).2 E c).1 =
        (clrDec pre (runNode RL ω s) B0 C E c).V ∧
      (ancDec (clearLayer (RL.clear s)) P.u P.v ω (midOf RL ω s).1 (midOf RL ω s).2 E c).2 =
        (clrDec pre (runNode RL ω s) B0 C E c).F := by
  have hQ := hD.clear s
  have hC : NodeConst (midOf RL ω s).1 (midOf RL ω s).2 :=
    midPair_const ω hD s (runPair_const ω hD s.val)
  have hrec := h E hE (by exact_mod_cast hF)
  change HasRec (pre.nextState E) ((midOf RL ω s).2 E) at hrec
  revert hc hQ
  generalize RL.clear s = Q at hcl ⊢
  subst hcl
  intro hc hQ
  set p := midOf RL ω s with hp
  have hL := clearLayer_reads hQ
  obtain ⟨h1, h2, h3⟩ := ancRep_spec (L := clearLayer (clearLoc P H PrivCoord PrivVal B0 C s)) (ω := ω)
    (C := p.1) (r := p.2) (c := c) hE hc
  set e := ancRep (clearLayer (clearLoc P H PrivCoord PrivVal B0 C s)) P.u P.v ω p.1 p.2 E c with he
  obtain ⟨h4, h5⟩ := (sameCell_ancCuts hL hC c E e).mp h1
  have k1 := notMem_sub_of_ancCuts hL hC h3 h4
  have k2 := notMem_sub_of_ancCuts hL hC hc (sameCell_refl' _ E)
  have hEI : E ∉ runNode RL ω s c := fun hh => hc (sub_ancCuts
    (L := clearLayer (clearLoc P H PrivCoord PrivVal B0 C s)) ω p.1 p.2 c hh)
  have heI : e ∉ runNode RL ω s c := fun hh => h3 (sub_ancCuts
    (L := clearLayer (clearLoc P H PrivCoord PrivVal B0 C s)) ω p.1 p.2 c hh)
  have h4' : Replay.sameCell (runNode RL ω s c) E e := h4
  have c1 := (cell_of_sameCell hE hEI).2
  have c2 := (cell_of_sameCell h2 heI).2
  rw [← cellSet_congr h4'] at c2
  have hR : (fun x => toSiteRec (p.2 E x)) = recFull (pre.nextState E) :=
    funext fun x => (recFull_of_hasRec hrec x).symm
  have q1 : e ∉ decCuts P H B0 s c ω (fun x => toSiteRec (p.2 E x))
      {z | Replay.sameCell (runNode RL ω s c) E z} := k1
  have q2 : E ∉ decCuts P H B0 s c ω (fun x => toSiteRec (p.2 E x))
      {z | Replay.sameCell (runNode RL ω s c) E z} := k2
  have q3 : Replay.sameCell (decCuts P H B0 s c ω (fun x => toSiteRec (p.2 E x))
      {z | Replay.sameCell (runNode RL ω s c) E z}) E e := h5
  have hdec : ancDec (clearLayer (clearLoc P H PrivCoord PrivVal B0 C s)) P.u P.v ω p.1 p.2 E c =
      ((decAt P H B0 C s c ω (fun x => toSiteRec (p.2 E x))
          {z | Replay.sameCell (runNode RL ω s c) E z} e).V,
        (decAt P H B0 C s c ω (fun x => toSiteRec (p.2 E x))
          {z | Replay.sameCell (runNode RL ω s c) E z} e).F) := rfl
  rw [hR] at q1 q2 q3 hdec
  have key := decAt_rep (C := C) c2 c1 q1 q2 q3
  rw [hdec, key]
  exact ⟨rfl, rfl⟩

/-- **Installed and failed sets of the glue and of the stored run agree** off the cuts. -/
theorem clr_eq_clear (hD : RunLocOK RL P.u P.v) {B0 : ℕ} {C : ℝ}
    (hcl : RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s) (hs : s.val + 1 ≤ H.J_clear)
    (h : MidRec RL ω s pre) {U : Finset ℝ}
    (hsub : clrCuts pre (runNode RL ω s) B0 ⊆ U) (hmore : moreRun RL ω s ⊆ U) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hEU : E ∉ U) :
    clrV pre (runNode RL ω s) B0 C U E = clearV RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E ∧
      clrF pre (runNode RL ω s) B0 C U E = clearF RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E := by
  have hrc := recConst_of_rec hD h
  have hF : E ∉ pre.stageCuts := fun hh => hEU (hsub (stageCuts_sub_clrCuts hh))
  have hd := fun c => clrDec_eq_anc hD hcl h hE hF c fun hh => hEU (hmore (ancCuts_sub_moreRun hD hs c hh))
  rw [clrV_eq hrc hsub hE hEU, clrF_eq hrc hsub hE hEU]
  unfold clearV clearF
  exact ⟨congrArg _ (funext fun c => (hd c).1.symm), congrArg _ (funext fun c => (hd c).2.symm)⟩

end Sets

end

end Anderson3D.GapCCore
