import Anderson3D.GapCLegalNextCommit
import Anderson3D.GapCLegalNextNum
import Anderson3D.MasterRepair3FamRegular

/-!
# Part C: the commit on energy families (G6)

`CommitFamData` lists what a commit supplies for one sweep output `pre`: the installed and failed
sets, the second-reset displacement, the stored values, all with their cuts. From it and the
after-sweep predicate on `pre`:

* `CommitFamData.toStep`: `GapC.CommitStepData` (legality from `commit_legal_two_level`);
* `CommitFamData.famRegular`: the family clauses `FamRegular` of the output;
* `CommitFamData.buf_next`: the stage-boundary predicate of the output;
* `famCommitOfData`: the operator `FamCommit` of the two-level run.

The metric clause of the input and output is `InstallCover`; `buf_noclear_of_mid` gives the sweep's
field on stages without a commit.
-/

namespace Anderson3D.GapCLegal

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

/-! ## 1. Site data after the commit and the second reset -/

section Sites

variable {L : ℕ} [NeZero L] (σ : ℝ) (η : Torus3D L → Bool) (st : GlobalStageState L)
  (V F : Finset (Torus3D L)) (z rs : {i // i ∈ (cst σ η st V F).activeSet} → ℂ) (x : Torus3D L)

lemma nst_kind : ((nst σ η st V F z rs).site x).kind =
    if x ∈ V then .terminal else (st.site x).kind := by
  dsimp only [nst, cst, updateActiveR, StageTrans.applySimultaneousCommit]
  split_ifs <;> rfl

lemma nst_a : ((nst σ η st V F z rs).site x).a =
    if x ∈ V then σ * Anderson3D.signVal (η x) else (st.site x).a := by
  dsimp only [nst, cst, updateActiveR, StageTrans.applySimultaneousCommit]
  split_ifs <;> rfl

lemma nst_ell : ((nst σ η st V F z rs).site x).ℓ = (st.site x).ℓ := by
  dsimp only [nst, cst, updateActiveR, StageTrans.applySimultaneousCommit]
  split_ifs <;> rfl

lemma nst_clockIdx : ((nst σ η st V F z rs).site x).clockIdx = (st.site x).clockIdx := by
  dsimp only [nst, cst, updateActiveR, StageTrans.applySimultaneousCommit]
  split_ifs <;> rfl

lemma nst_pending : ((nst σ η st V F z rs).site x).pending =
    if x ∈ V then false else if x ∈ F then true else (st.site x).pending := by
  dsimp only [nst, cst, updateActiveR, StageTrans.applySimultaneousCommit]
  split_ifs <;> rfl

lemma cst_rStored : ((cst σ η st V F).site x).rStored = (st.site x).rStored := by
  dsimp only [cst, StageTrans.applySimultaneousCommit]
  split_ifs <;> rfl

/-- Stored values given by a total function `r`. -/
lemma nst_rStored (r : Torus3D L → ℂ) : ((nst σ η st V F z (fun i => r i.1)).site x).rStored =
    if x ∈ st.activeSet \ V then r x else (st.site x).rStored := by
  have hact := StageTrans.applySimultaneousCommit_activeSet st σ η V F
  by_cases hx : x ∈ st.activeSet \ V
  · rw [ite_eq_left hx]
    exact updateActiveR_rStored (cst σ η st V F) _ _ x (hact ▸ hx)
  · rw [ite_eq_right hx, ← cst_rStored σ η st V F x]
    have hx' : x ∉ (cst σ η st V F).activeSet := by rw [hact]; exact hx
    dsimp only [nst, updateActiveR]
    exact dite_eq_right hx'

end Sites

/-! ## 2. Commit data on a family -/

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]

/-- **What the commit supplies for one sweep output** `pre` at stage `s + 1`. `rs` is a total
function of the site, so that constancy on cells makes sense. -/
structure CommitFamData {Bf : StageBuffers P H} (hO : StageBuffersOrd Bf) (BfMid : StageBuffers P H)
    (Sc : InstallScales) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : ℕ)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s) where
  /-- Installed set. -/
  V : ℝ → Finset (Torus3D H.L)
  /-- Failed sites kept pending. -/
  F : ℝ → Finset (Torus3D H.L)
  /-- Second-reset displacement. -/
  z : (E : ℝ) → {i // i ∈ (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).activeSet} → ℂ
  /-- Stored values of the second reset. -/
  rs : ℝ → Torus3D H.L → ℂ
  cuts : Finset ℝ
  cellBound : ℕ
  cuts_sup : pre.stageCuts ⊆ cuts
  V_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ → V E₁ = V E₂
  F_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ → F E₁ = F E₂
  rs_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    rs E₁ = rs E₂
  /-- The installed set consists of separated clearing groups (`clrInstall_of_rule`). -/
  clr : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → ClrInstall H.L Sc (s + 1) (V E)
  /-- The analytic hypotheses of the second reset, with the increment for `‖A - 1‖`. -/
  an : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    ∃ An : PreCommitAnalytic (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) (fullOmegaTrueSign ω) s
        (pre.nextState E) (V E) (F E) (z E) (fun i => rs E i.1)
        (BfMid.c_r (s + 1)) (BfMid.C_r (s + 1)) (BfMid.c_A (s + 1)) (BfMid.C_A (s + 1)),
      BfMid.A1 (s + 1) + (2 * Bf.M_aux (s + 1) + 2 * (pre.nextState E).t * BfMid.C_r (s + 1) +
        (pre.nextState E).t * An.θ₂) * An.θ₂ ≤ Bf.A1 (s + 1)

namespace CommitFamData

variable {Bf BfMid : StageBuffers P H} {hO : StageBuffersOrd Bf} {Sc : InstallScales}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : ℕ}
  {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s}
  (D : CommitFamData hO BfMid Sc ω s pre)

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- `commit_legal_two_level` at every energy off the cuts. -/
theorem pointwise (hOm : StageBuffersOrd BfMid) (hNum : InstallNumerics P H Sc)
    (hclear : s + 1 ≤ H.J_clear) (hN : BufNested BfMid Bf (s + 1))
    (hb : FamPred.ofPointwise (BufLegalMMid P H BfMid Sc) (s + 1) ω pre.nextState pre.stageCuts) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (D.cuts : Set ℝ) →
      let st' := nst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (D.V E) (D.F E) (D.z E)
        (fun i => D.rs E i.1)
      st'.stage = s + 1 ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) st' ∧
        BufLegalM P H Bf Sc (s + 1) (fullOmegaTrueSign ω) st' := fun E hE hc => by
  obtain ⟨An, hA1⟩ := D.an E hE hc
  exact commit_legal_two_level hO hOm hNum hclear hN (pre.nextState E)
    (hb E hE fun h => hc (D.cuts_sup h)) (D.V E) (D.F E) (D.clr E hE hc) (D.z E) _ An hA1

/-- **G6. The commit step data of Part C.** -/
def toStep (hOm : StageBuffersOrd BfMid) (hNum : InstallNumerics P H Sc)
    (hclear : s + 1 ≤ H.J_clear) (hN : BufNested BfMid Bf (s + 1))
    (hb : FamPred.ofPointwise (BufLegalMMid P H BfMid Sc) (s + 1) ω pre.nextState pre.stageCuts) :
    GapC.CommitStepData P H (fullOmegaTrueSign ω) s pre where
  V_del := D.V
  failPending := D.F
  z₂ := D.z
  rStored₂ := fun E i => D.rs E i.1
  stageCuts := D.cuts
  cellBound := D.cellBound
  cuts_sup := D.cuts_sup
  hlegal := fun E hE hc =>
    ⟨(D.pointwise hOm hNum hclear hN hb E hE hc).1, (D.pointwise hOm hNum hclear hN hb E hE hc).2.1⟩
  hVdel_const := D.V_const

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- **The family clauses through the commit.** -/
theorem famRegular (hr : FamRegular (s + 1) ω pre.nextState pre.stageCuts)
    (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (D.cuts : Set ℝ) →
      LegalStageBoundary P H (fullOmegaTrueSign ω) (nst P.σ (fullOmegaTrueSign ω) (pre.nextState E)
        (D.V E) (D.F E) (D.z E) (fun i => D.rs E i.1))) :
    FamRegular (s + 1) ω (fun E => nst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (D.V E) (D.F E)
      (D.z E) (fun i => D.rs E i.1)) D.cuts where
  energy := fun E hE hc => hr.energy E hE fun h => hc (D.cuts_sup h)
  kind_const := fun E₁ h1 E₂ h2 hs x => by
    rw [nst_kind, nst_kind, D.V_const E₁ h1 E₂ h2 hs,
      hr.kind_const E₁ h1 E₂ h2 (GapC.sameCell_mono D.cuts_sup hs) x]
  pending_const := fun E₁ h1 E₂ h2 hs x => by
    rw [nst_pending, nst_pending, D.V_const E₁ h1 E₂ h2 hs, D.F_const E₁ h1 E₂ h2 hs,
      hr.pending_const E₁ h1 E₂ h2 (GapC.sameCell_mono D.cuts_sup hs) x]
  a_const := fun E₁ h1 E₂ h2 hs x => by
    rw [nst_a, nst_a, D.V_const E₁ h1 E₂ h2 hs,
      hr.a_const E₁ h1 E₂ h2 (GapC.sameCell_mono D.cuts_sup hs) x]
  ell_const := fun E₁ h1 E₂ h2 hs x => by
    rw [nst_ell, nst_ell]
    exact hr.ell_const E₁ h1 E₂ h2 (GapC.sameCell_mono D.cuts_sup hs) x
  clock_const := fun E₁ h1 E₂ h2 hs x => by
    rw [nst_clockIdx, nst_clockIdx]
    exact hr.clock_const E₁ h1 E₂ h2 (GapC.sameCell_mono D.cuts_sup hs) x
  stored_const := fun E₁ h1 E₂ h2 hs x => by
    have hs' := GapC.sameCell_mono D.cuts_sup hs
    rw [nst_rStored, nst_rStored, D.V_const E₁ h1 E₂ h2 hs, D.rs_const E₁ h1 E₂ h2 hs,
      hr.activeSet_const h1 h2 hs', hr.stored_const E₁ h1 E₂ h2 hs' x]
  stored_prec := fun E hE hc x hx => (hleg E hE hc).stored_prec x hx
  clock_eq := fun E hE hc x hx => by
    rw [nst_clockIdx]
    exact hr.clock_eq E hE (fun h => hc (D.cuts_sup h)) x
      (StageTrans.applySimultaneousCommit_site_surv (pre.nextState E) P.σ (fullOmegaTrueSign ω)
        (D.V E) (D.F E) hx).1
  sign_cons := fun E hE hc x hk => by
    rw [nst_kind] at hk
    by_cases hx : x ∈ D.V E
    · rw [ite_eq_left hx] at hk; exact absurd hk (by decide)
    · rw [ite_eq_right hx] at hk
      rw [nst_a, ite_eq_right hx]
      exact hr.sign_cons E hE (fun h => hc (D.cuts_sup h)) x hk

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- **The node clauses through the commit**: `cm` are the node cuts after the first reset, `co` those
after the second reset; the decisions and the stored value at `x` are constant on the cells of
`co (s+1) ω x`. -/
theorem famNode {cm co : ℕ → FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → Finset ℝ}
    (hn : FamNode cm (s + 1) ω pre.nextState pre.stageCuts)
    (hsub : ∀ x, cm (s + 1) ω x ⊆ co (s + 1) ω x) (hco : ∀ x, co (s + 1) ω x ⊆ D.cuts)
    (hdec : ∀ x, ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell (co (s + 1) ω x) E₁ E₂ →
        (x ∈ D.V E₁ ↔ x ∈ D.V E₂) ∧ (x ∈ D.F E₁ ↔ x ∈ D.F E₂) ∧ D.rs E₁ x = D.rs E₂ x) :
    FamNode co (s + 1) ω (fun E => nst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (D.V E) (D.F E)
      (D.z E) (fun i => D.rs E i.1)) D.cuts where
  sub := hco
  site_const := fun x E₁ h1 E₂ h2 hs => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ :=
      hn.site_const x E₁ h1 E₂ h2 (GapC.sameCell_mono (hsub x) hs)
    obtain ⟨k1, k2, k3⟩ := hdec x E₁ h1 E₂ h2 hs
    have hact : x ∈ (pre.nextState E₁).activeSet \ D.V E₁ ↔ x ∈ (pre.nextState E₂).activeSet \ D.V E₂ := by
      simp only [GlobalStageState.activeSet, Finset.mem_sdiff, Finset.mem_filter, g1, k1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [nst_kind, k1, g1]
    · simp only [nst_pending, k1, k2, g2]
    · simp only [nst_a, k1, g3]
    · simp only [nst_ell, g4]
    · simp only [nst_clockIdx, g5]
    · simp only [nst_rStored, hact, k3, g6]

/-- The extra pointwise clause passes from `Qm` to `Q` through this commit. -/
def Carries (Qm Q : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) : Prop :=
  ∀ E ∈ Set.Ioo P.u P.v, E ∉ (D.cuts : Set ℝ) →
    BufLegalMMid P H BfMid Sc (s + 1) (fullOmegaTrueSign ω) (pre.nextState E) →
    Qm (s + 1) (fullOmegaTrueSign ω) (pre.nextState E) →
    Q (s + 1) (fullOmegaTrueSign ω) (nst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (D.V E) (D.F E)
      (D.z E) (fun i => D.rs E i.1))

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- **The stage-boundary predicate of the commit output** (`commit_buf`). `Qm, Q` are further
pointwise clauses (the `κ⁻¹` box of `Buf0Core`). -/
theorem buf_next {Qm Q : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    (hOm : StageBuffersOrd BfMid) (hNum : InstallNumerics P H Sc)
    (hclear : s + 1 ≤ H.J_clear) (hN : BufNested BfMid Bf (s + 1)) (hQ : D.Carries Qm Q)
    (hb : FamPred.regularOf (fun k η st => BufLegalMMid P H BfMid Sc k η st ∧ Qm k η st) (s + 1) ω
      pre.nextState pre.stageCuts) :
    FamPred.regularOf (fun k η st => BufLegalM P H Bf Sc k η st ∧ Q k η st) (s + 1) ω
      (GapC.commitOfData pre (D.toStep hOm hNum hclear hN fun E hE hc => (hb.1 E hE hc).1)).nextState
      (GapC.commitOfData pre (D.toStep hOm hNum hclear hN fun E hE hc => (hb.1 E hE hc).1)).stageCuts :=
  have hp := D.pointwise hOm hNum hclear hN fun E hE hc => (hb.1 E hE hc).1
  ⟨fun E hE hc => ⟨(hp E hE hc).2.2, hQ E hE hc (hb.1 E hE fun h => hc (D.cuts_sup h)).1
      (hb.1 E hE fun h => hc (D.cuts_sup h)).2⟩,
    D.famRegular hb.2 fun E hE hc => (hp E hE hc).2.1⟩

end CommitFamData

/-- **The commit operator of the two-level run**, from commit data on every buffered sweep output. -/
def famCommitOfData {Bf BfMid : StageBuffers P H} (hO : StageBuffersOrd Bf)
    (hOm : StageBuffersOrd BfMid) (hN : ∀ s, s + 1 ≤ H.J_clear → BufNested BfMid Bf (s + 1))
    {Sc : InstallScales} (hNum : InstallNumerics P H Sc)
    (Qm Q : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop)
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      FamPred.regularOf (fun k η st => BufLegalMMid P H BfMid Sc k η st ∧ Qm k η st) (s.val + 1) ω
        pre.nextState pre.stageCuts → CommitFamData hO BfMid Sc ω s.val pre)
    (hQ : ∀ ω s hclear pre hb, (D ω s hclear pre hb).Carries Qm Q) :
    FamCommit P H PrivCoord PrivVal
      (FamPred.regularOf fun k η st => BufLegalM P H Bf Sc k η st ∧ Q k η st)
      (FamPred.regularOf fun k η st => BufLegalMMid P H BfMid Sc k η st ∧ Qm k η st) :=
  FamCommit.ofData _ _
    (fun ω s hclear pre hb => (D ω s hclear pre hb).toStep hOm hNum hclear (hN s hclear)
      fun E hE hc => (hb.1 E hE hc).1)
    (fun ω s hclear pre hb => (D ω s hclear pre hb).buf_next hOm hNum hclear (hN s hclear)
      (hQ ω s hclear pre hb) hb)

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- `buf_noclear` of the sweep, on families: the after-sweep predicate implies the stage-boundary
predicate. -/
theorem buf_noclear_of_mid {Bf BfMid : StageBuffers P H} (hO : StageBuffersOrd Bf)
    {Sc : InstallScales} {k : ℕ} (hN : BufNested BfMid Bf k)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ}
    (h : FamPred.regularOf (BufLegalMMid P H BfMid Sc) k ω st cuts) :
    FamPred.regularOf (BufLegalM P H Bf Sc) k ω st cuts :=
  FamPred.regularOf_mono (fun _ _ => bufLegalM_of_mid hO hN) h

end

end Anderson3D.GapCLegal
