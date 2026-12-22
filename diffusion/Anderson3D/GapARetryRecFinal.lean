import Anderson3D.GapARetryRecPath
import Anderson3D.GapALegalFormTileRho

/-!
# Part A, form records of the path to a trial, at one stage

* `FinBlocks`: the record bounds of the finished tiles before `j`.
* `LastBlock`: the record bound of a trial at `j` at its good prefixes.
* `recStepC`: constant of the form error. It depends on `w, C_broad, c_r, C_A` only.
* **`exists_steps_of_blocks`**: both give `TrialRecordsStep` with error `recStepC P₀ * formClk`, below one
  clock chosen before `σ`, the horizon and the stage.
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapA.Exec
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin Anderson3D.GapA.Sched
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapBIn
open Anderson3D.Multiscale AndersonTools
open Anderson3D.GapAUniform (fld Fld)

noncomputable section

section Concrete

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P : ScaleParams} {H : HorizonConfig P}
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

variable (F : SeedFam P_priv I pSite) (A_pass : ℝ)
  (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
  (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
  (st0 : GlobalStageState H.L) (p : RowPar) (hA0 : 0 ≤ A_pass) (C₀ : ℝ) (j : ℕ)

/-- **Record bounds of the finished tiles before `j`.** -/
def FinBlocks : Prop :=
  ∀ (a : ℕ) (ha : a < (sched F A_pass signOf s).order.length), a < j →
    BlockRec P st0.activeSet (H.clock 0 * H.clock s.val)
      (sweepSeq (sched F A_pass signOf s) ω d st0) (sweepBd (sched F A_pass signOf s) d a)
      (sweepBd (sched F A_pass signOf s) d (a + 1))
      (boxQ st0.activeSet (I.cfg s (sched F A_pass signOf s).order[a] false))
      (boxRa I s (sched F A_pass signOf s).order[a]) (C₀ * formClk (H.clock s.val))
      (tileFar p A_pass hA0 0 zero_lt_one (pCap P) I s (sched F A_pass signOf s).order[a])

/-- **Record bound of a trial at `j`**, first trial or retry, at its good prefixes. The prestate condition
is available at the good prefixes before. -/
def LastBlock (hj : j < (sched F A_pass signOf s).order.length) (aux : Bool) (σ₁ : Torus3D H.L → Bool)
    (st1 : GlobalStageState H.L) (C_pre : ℝ) : Prop :=
  ∀ (ωT : TileOmega P H (I.cfg s (sched F A_pass signOf s).order[j] aux)) (k : ℕ),
    k < (I.cfg s (sched F A_pass signOf s).order[j] aux).numSlots →
    prefixGood (I.cfg s (sched F A_pass signOf s).order[j] aux) (fun i =>
      runTilePrefixK (I.cfg s (sched F A_pass signOf s).order[j] aux)
        (passSet (I.cfg s (sched F A_pass signOf s).order[j] aux) st1) st1
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) k →
    (∀ i < k, prefixGood (I.cfg s (sched F A_pass signOf s).order[j] aux) (fun i =>
        runTilePrefixK (I.cfg s (sched F A_pass signOf s).order[j] aux)
          (passSet (I.cfg s (sched F A_pass signOf s).order[j] aux) st1) st1
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) i →
      TilePrestateCondKS P H (I.cfg s (sched F A_pass signOf s).order[j] aux)
        (passSet (I.cfg s (sched F A_pass signOf s).order[j] aux) st1) A_pass C_pre
        (runTilePrefixK (I.cfg s (sched F A_pass signOf s).order[j] aux)
          (passSet (I.cfg s (sched F A_pass signOf s).order[j] aux) st1) st1
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT)) →
    BlockRec P st0.activeSet (H.clock 0 * H.clock s.val)
      (trialSeq (I.cfg s (sched F A_pass signOf s).order[j] aux) st1
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass ωT
        (sweepSeq (sched F A_pass signOf s) ω d st0 (sweepBd (sched F A_pass signOf s) d j)))
      0 (k + 1) (boxQ st0.activeSet (I.cfg s (sched F A_pass signOf s).order[j] aux))
      (boxRa I s (sched F A_pass signOf s).order[j]) (C₀ * formClk (H.clock s.val))
      (tileFar p A_pass hA0 0 zero_lt_one (pCap P) I s (sched F A_pass signOf s).order[j])

end Concrete

/-- Constant of the form error, for tile factors `C₀ * formClk`. -/
def recStepC (P : ScaleParams) (C₀ : ℝ) : ℝ := recC P C₀ 1 P.C_broad ((P.c_r / P.C_A) ^ 2)

lemma recStepC_pos (P : ScaleParams) {C₀ : ℝ} (hC0 : 0 ≤ C₀) : 0 < recStepC P C₀ := by
  have h1 : 0 < P.C_broad := P.hcbroad_pos.trans_le P.hcbroad_le
  have h2 := P.hw_pos
  have h3 : 0 < P.c_r / P.C_A := div_pos P.hcr_pos (P.hcA_pos.trans_le P.hcA_le)
  unfold recStepC recC
  positivity

lemma recStepC_fld {P₀ P : ScaleParams} (hP : fld P = fld P₀) (hb : P.C_broad = P₀.C_broad) (C₀ : ℝ) :
    recStepC P C₀ = recStepC P₀ C₀ := by
  have e1 : P.c_r = P₀.c_r := congrArg Fld.c_r hP
  have e4 : P.C_A = P₀.C_A := congrArg Fld.C_A hP
  have e5 : P.q = P₀.q := congrArg Fld.q hP
  unfold recStepC recC ScaleParams.w
  rw [e1, e4, e5, hb]

/-- **`TrialRecordsStep` from the record bounds of the tiles**, below one clock chosen before `σ`. -/
theorem exists_steps_of_blocks (P₀ : ScaleParams) (B₀ : ℕ) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) {CD : ℝ}
    (hCD : 0 ≤ CD) {C₀ : ℝ} (hC0 : 0 ≤ C₀) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), fld P = fld P₀ → P.C_met = P₀.C_met →
      P.C_broad = P₀.C_broad → ∀ (CD' : ℝ) (hCD' : 0 ≤ CD'), CD' = CD → ∀ (H : HorizonConfig P)
      (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type)
      [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
      (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
      (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
      (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
      (st0 : GlobalStageState H.L) (ηs : Torus3D H.L → Bool) (hC : 0 ≤ schedC I.B) (j : ℕ)
      (hj : j < (sched F A_pass signOf s).order.length) (aux : Bool) (σ₁ : Torus3D H.L → Bool)
      (st1 : GlobalStageState H.L) (C_pre : ℝ),
      I.B = B₀ → H.clock s.val ≤ t₀ → LegalStageBoundary P H ηs st0 → st0.stage = s.val →
      FinBlocks F A_pass signOf s ω d st0 (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) hA0 C₀ j →
      LastBlock F A_pass signOf s ω d st0 (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) hA0 C₀ j hj
        aux σ₁ st1 C_pre →
      TrialRecordsStep F A_pass signOf s ω d st0 j (I.cfg s (sched F A_pass signOf s).order[j] aux) σ₁
        st1 C_pre (recStepC P₀ C₀ * formClk (H.clock s.val)) := by
  have hPm : 0 ≤ pCap P₀ := div_nonneg (C_r_pos P₀).le P₀.hcA_pos.le
  obtain ⟨t₀, h0, h⟩ := exists_trialRecordsStep
    (rowParOf P₀ (schedC B₀) CD A_pass (zero_le_one.trans (one_le_schedC B₀)) hCD hA0) B₀ rfl A_pass hA0
    0 zero_lt_one hPm hC0
  refine ⟨t₀, h0, ?_⟩
  intro P hP hm hb CD' hCD' eCD H PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf s ω d st0 ηs hC j hj
    aux σ₁ st1 C_pre hB hs hleg hst hfin hlast
  subst hB
  have e2 : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have e3 : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  have e : pCap P = pCap P₀ := by unfold pCap; rw [e2, e3]
  rw [rowParOf_fld hP hm hC hA0 hCD hCD' eCD] at hfin hlast
  unfold FinBlocks at hfin
  unfold LastBlock at hlast
  rw [e] at hfin hlast
  rw [← recStepC_fld hP hb]
  exact h P H PrivCoord PrivVal P_priv I pSite F signOf s ω d st0 ηs j hj aux σ₁ st1 C_pre rfl hs hleg hst
    hfin hlast

end

end Anderson3D.OrdinaryTile.GapARetry
