import Anderson3D.GapARetryLastBlock
import Anderson3D.GapARetryRecFinal

/-!
# Part A, form records: the last block for the first trial and the retry of the sweep

* `prefix_active`: active sites of the accumulator are active in the entering state.
* **`exists_lastBlocks`**: `LastBlock` at the first trial and at the retry of tile `j`, from `StageIn` and
  `BeforeIn` at `j`, below one clock chosen before `σ`.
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
  {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
  {st0 : GlobalStageState H.L}

lemma prefix_active {j : ℕ} (hj : j ≤ (sched F A_pass signOf s).order.length) :
    (prefixAccM (sched F A_pass signOf s) ω d st0 j).st.activeSet ⊆ st0.activeSet := by
  have h1 := runM_act_anti (sch := sched F A_pass signOf s) (ω := ω) (d := d) (st0 := st0)
    (Nat.zero_le j) hj
  unfold runM accM at h1
  rw [ofAcc_act, ofAcc_act] at h1
  exact h1

/-- The rollback and the accumulator give the same matrix data. -/
lemma same_rollback (t : ℝ) (st : GlobalStageState H.L) (S : Finset (Torus3D H.L))
    (mass : Torus3D H.L → ℝ) : (ofAcc t (markPending st S) mass).Same (ofAcc t st mass) :=
  ⟨rfl, rfl, fun i => by
    obtain ⟨c1, c2, c3, c4⟩ := (markPending_core st S i).1
    exact ⟨c1.symm, c2.symm, c3.symm, c4.symm⟩, fun i => ((same_markPending t st S mass).mass i).symm⟩

end Concrete

/-- **The last blocks of the first trial and of the retry.** -/
theorem exists_lastBlocks (P₀ : ScaleParams) (hsp₀ : 0 ≤ P₀.C_sp) {A_pass : ℝ} (hA0 : 0 ≤ A_pass)
    {CD : ℝ} (hCD : 0 ≤ CD) (C_pre : ℝ) (B₀ : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), fld P = fld P₀ → P.C_met = P₀.C_met → P.C_sp = P₀.C_sp →
      ∀ (CD' : ℝ) (hCD' : 0 ≤ CD'), CD' = CD → ∀ (H : HorizonConfig P)
      (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type)
      [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
      (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
      (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
      (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
      (st0 : GlobalStageState H.L) (R₀ Rv η : ℝ) (hC : 0 ≤ schedC I.B) (hCsp : 0 ≤ P.C_sp)
      (ηs τ τ' hz : Torus3D H.L → Bool) (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length),
      I.B = B₀ → H.clock s.val ≤ t₀ →
      StageIn I CD' A_pass R₀ Rv η hC hCD' hA0 hCsp s ηs st0 →
      BeforeIn F A_pass signOf s ω d st0 τ τ' hz j →
      LastBlock F A_pass signOf s ω d st0 (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) hA0 327 j hj
          false (signOf (prefixAccM (sched F A_pass signOf s) ω d st0 j).st)
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).st C_pre ∧
        LastBlock F A_pass signOf s ω d st0 (rowParOf P (schedC I.B) CD' A_pass hC hCD' hA0) hA0 327 j hj
          true (signOf (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
            (sched F A_pass signOf s).order[j]))
          (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
            (sched F A_pass signOf s).order[j]) C_pre := by
  obtain ⟨t₀, h0, h⟩ := exists_last_block P₀ hsp₀ hA0 hCD zero_lt_one C_pre B₀
    (zero_le_one.trans (one_le_schedC B₀))
  refine ⟨t₀, h0, ?_⟩
  intro P hP hm hs CD' hCD' eCD H PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf s ω d st0 R₀ Rv η hC
    hCsp ηs τ τ' hz j hj hB ht hS hbef
  subst hB
  have hbd : sweepSeq (sched F A_pass signOf s) ω d st0 (sweepBd (sched F A_pass signOf s) d j) =
      ofAcc (H.clock s.val) (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass := sweepSeq_bd j hj.le
  have hact := prefix_active (F := F) (A_pass := A_pass) (signOf := signOf) (ω := ω) (d := d) (st0 := st0)
    hj.le
  unfold LastBlock
  rw [hbd]
  constructor
  · intro ωT k hk hg hpre
    exact h P hP hm hs CD' hCD' eCD H I s _ false hC hCsp Rv η _ _ _ _ _ st0.activeSet rfl ht
      (tileEntry_main hS hbef hj)
      ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩ hact ωT k hk.le hg hpre
  · intro ωT k hk hg hpre
    exact h P hP hm hs CD' hCD' eCD H I s _ true hC hCsp Rv η _ _ _ _ _ st0.activeSet rfl ht
      (tileEntry_retry hS hbef hj) (same_rollback _ _ _ _)
      (by unfold rollbackM; rw [markPending_active]; exact hact) ωT k hk.le hg hpre

end

end Anderson3D.OrdinaryTile.GapARetry
