import Anderson3D.GapCLegalNextSharp
import Anderson3D.GapAReset2Commit
import Anderson3D.Buf0Final

/-!
# Part C: commit data from the installation rule and the reset core

`CommitCoreData` replaces the two abstract fields of `CommitFamData`:

* `clr` by the installation rule `GapC.ClearingRule` (for the scales `stdScales`);
* `an` by the root-free bundle `GapAReset2.PreCommitCore` with its reset inputs, the displacement
  being the concrete ball root `GapAReset2.secondResetZ`.

The buffers are the concrete ones of `Buf0Family`, and the `κ⁻¹` box of `Buf0Core` is carried by
`Buf0.core_commit`. `famCommitOfCore` is the commit operator from `Buf0.BufBMid` to `Buf0.BufB`; all
increments come from `Buf0.AllRooms`.

The sharp constant is carried at the stage levels `csLevel`; `CommitCoreData.sharp_next` is the sharp
form of the commit output at `csLevel (s+1)`.
-/

namespace Anderson3D.GapCLegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3 Anderson3D.GapAReset2
open Anderson3D.Buf0 (Incl Par Bf_ord BfMid_ord BfMid_nested_Bf)
open Anderson3D.Stage0Discharge AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The installation rule gives clearing groups at the standard scales. -/
theorem clrInstall_std {C_ord c_o : ℝ} {k : ℕ} {st : GlobalStageState H.L}
    {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop} (Q : GapC.ClearingRule st V F leaf)
    (ht : st.t = H.clock k) (h4 : H.clock 0 ≤ 1 / 4) :
    ClrInstall H.L (stdScales H C_ord c_o) k V :=
  clrInstall_of_rule Q (ht ▸ H.clock_pos k) (ht ▸ (GapC.clock_le_zero H k).trans h4)
    (by rw [ht]; exact Nat.le_ceil _) (by rw [ht]; exact le_rfl)

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]

/-- Constant of the lattice term of the sharp form at the stage boundary `k`: between the stage-0 value
and `P.C_sharp`. -/
def csLevel (P : ScaleParams) (π : Par) (k : ℕ) : ℝ :=
  Buf0.lin (stage0Csharp (bandDelta P.u P.v)) P.C_sharp (π.main.f k)

lemma csLevel_pos (I : Incl P) (π : Par) (k : ℕ) : 0 < csLevel P π k :=
  (stage0Csharp_pos (bandDelta_pos P.hu_gt P.hv_lt)).trans_le
    (Buf0.le_lin_up I.hCsharp (π.main.pos k).le)

/-- **Root-free commit data for one sweep output** `pre` at stage `s + 1`, over the buffers of the
profile `π`; `ε` is the displacement budget of the stage. -/
structure CommitCoreData (I : Incl P) (π : Par) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : ℕ)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s) (leaf : Torus3D H.L → Prop) (ε : ℝ) where
  V : ℝ → Finset (Torus3D H.L)
  F : ℝ → Finset (Torus3D H.L)
  /-- Stored values of the second reset. -/
  rs : ℝ → Torus3D H.L → ℂ
  /-- Ball radius of the reset root. -/
  b : ℝ
  cuts : Finset ℝ
  cellBound : ℕ
  cuts_sup : pre.stageCuts ⊆ cuts
  V_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ → V E₁ = V E₂
  F_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ → F E₁ = F E₂
  rs_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    rs E₁ = rs E₂
  /-- The installation rule. -/
  rule : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    Nonempty (GapC.ClearingRule (pre.nextState E) (V E) (F E) leaf)
  /-- The analytic estimates on the committed state, before the reset is solved, with the
  displacement and its effect on `A` within the budget, and the sharp constant after the reset within
  the level `csLevel (s+1)`. -/
  core : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    ∃ (C : PreCommitCore (bufP (Buf0.Bf P H I π) (Bf_ord P H I π) (s + 1))
        (bufH H (Bf_ord P H I π) (s + 1)) (fullOmegaTrueSign ω) s (pre.nextState E) (V E) (F E)
        ((Buf0.BfMid P H I π).c_r (s + 1)) ((Buf0.BfMid P H I π).C_r (s + 1))
        ((Buf0.BfMid P H I π).c_A (s + 1)) ((Buf0.BfMid P H I π).C_A (s + 1)))
      (R_F C_inv : ℝ),
      SecondResetInputs C R_F b C_inv ((Buf0.BfMid P H I π).c_κ (s + 1))
        ((Buf0.BfMid P H I π).C_κ (s + 1)) ∧
      C.θ₂ ≤ ε ∧
      (2 * (Buf0.Bf P H I π).M_aux (s + 1) +
        2 * (pre.nextState E).t * (Buf0.BfMid P H I π).C_r (s + 1) +
        (pre.nextState E).t * C.θ₂) * C.θ₂ ≤ ε ∧
      (1 - (5 + 12 * ((Buf0.BfMid P H I π).C_r (s + 1) / (Buf0.BfMid P H I π).c_r (s + 1)) ^ 2) *
        (C.θ₂ / (Buf0.BfMid P H I π).c_r (s + 1)))⁻¹ * C.C_sharp_comm ≤ csLevel P π (s + 1)
  /-- The stored values approximate the exact root. -/
  rs_near : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    ∀ i : {x // x ∈ (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).activeSet},
    ‖rs E i.1 - (((cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).site i.1).rExact +
      secondResetZ (P := P) (H := H) b (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E) i)‖ ≤
        (pre.nextState E).t ^ (5000 : ℕ)

namespace CommitCoreData

variable {I : Incl P} {π : Par} {C_ord c_o : ℝ} {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : ℕ}
  {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s} {leaf : Torus3D H.L → Prop} {ε : ℝ}

/-- **Commit data from the rule and the reset core.** -/
def toFam (h4 : H.clock 0 ≤ 1 / 4) (hR : Buf0.AllRooms P H I π s ε)
    (D : CommitCoreData I π ω s pre leaf ε)
    (hb : FamPred.ofPointwise (BufLegalMMid P H (Buf0.BfMid P H I π) (stdScales H C_ord c_o)) (s + 1) ω
      pre.nextState pre.stageCuts) :
    CommitFamData (Bf_ord P H I π) (Buf0.BfMid P H I π) (stdScales H C_ord c_o) ω s pre where
  V := D.V
  F := D.F
  z := fun E => secondResetZ (P := P) (H := H) D.b (fullOmegaTrueSign ω) (pre.nextState E) (D.V E)
    (D.F E)
  rs := D.rs
  cuts := D.cuts
  cellBound := D.cellBound
  cuts_sup := D.cuts_sup
  V_const := D.V_const
  F_const := D.F_const
  rs_const := D.rs_const
  clr := fun E hE hc => by
    obtain ⟨Q⟩ := D.rule E hE hc
    have h := (hb E hE fun h => hc (D.cuts_sup h)).buf
    exact clrInstall_std Q (by rw [h.legal.t_eq, h.stage_eq]) h4
  an := fun E hE hc => by
    obtain ⟨C, R_F, C_inv, J, -, hA, -⟩ := D.core E hE hc
    refine ⟨preCommitAnalytic_of_buffered (Bf_ord P H I π) (BfMid_ord P H I π)
      (BfMid_nested_Bf P H I π (s + 1)) (hb E hE fun h => hc (D.cuts_sup h)).buf C J
      (fun i => D.rs E i.1) (D.rs_near E hE hc), ?_⟩
    have h1 := hR.commit.A1
    refine le_trans (add_le_add le_rfl ?_) h1
    exact hA

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- The `κ⁻¹` box passes through the commit. -/
theorem carries (h4 : H.clock 0 ≤ 1 / 4) (hR : Buf0.AllRooms P H I π s ε) {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hS : Buf0.CoreSmall P π Kc) (D : CommitCoreData I π ω s pre leaf ε)
    (hb : FamPred.ofPointwise (BufLegalMMid P H (Buf0.BfMid P H I π) (stdScales H C_ord c_o)) (s + 1) ω
      pre.nextState pre.stageCuts) :
    (D.toFam h4 hR hb).Carries (fun k _ st => Buf0.CoreMid P π k st)
      (fun k _ st => Buf0.CoreMain P π k st) := fun E hE hc hm hq => by
  obtain ⟨C, R_F, C_inv, J, hθ, -, -⟩ := D.core E hE hc
  have hz := (preCommitAnalytic_of_buffered (Bf_ord P H I π) (BfMid_ord P H I π)
    (BfMid_nested_Bf P H I π (s + 1)) hm.buf C J (fun i => D.rs E i.1) (D.rs_near E hE hc)).hz₂
  exact Buf0.core_commit I π hKc hS hm.buf hq (D.V E) (D.F E) _ _ (hz.trans hθ) le_rfl hR.commit
    hR.core_commit

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- **The sharp clause of the commit output**, at the level `csLevel (s+1)`. -/
theorem sharp_next (h4 : H.clock 0 ≤ 1 / 4) (hR : Buf0.AllRooms P H I π s ε)
    (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (hclear : s + 1 ≤ H.J_clear)
    (D : CommitCoreData I π ω s pre leaf ε)
    (hb : FamPred.ofPointwise (BufLegalMMid P H (Buf0.BfMid P H I π) (stdScales H C_ord c_o)) (s + 1) ω
      pre.nextState pre.stageCuts) :
    let S := (D.toFam h4 hR hb).toStep (BfMid_ord P H I π) hNum hclear
      (BfMid_nested_Bf P H I π (s + 1)) hb
    FamPred.ofPointwise
      (fun k _ st => GapCForm.SharpMid st (1 + st.t ^ Freedman.kPar) (csLevel P π k)) (s + 1) ω
      (GapC.commitOfData pre S).nextState (GapC.commitOfData pre S).stageCuts := by
  intro S E hE hc
  have hc' : E ∉ (D.cuts : Set ℝ) := hc
  have hbE := hb E hE fun h => hc' (D.cuts_sup h)
  obtain ⟨C, R_F, C_inv, J, -, hA, hs⟩ := D.core E hE hc'
  exact commit_sharp_two_level (Bf_ord P H I π) (BfMid_ord P H I π) hNum hclear
    (BfMid_nested_Bf P H I π (s + 1)) (pre.nextState E) hbE (D.V E) (D.F E)
    ((D.toFam h4 hR hb).clr E hE hc') _ _
    (preCommitAnalytic_of_buffered (Bf_ord P H I π) (BfMid_ord P H I π)
      (BfMid_nested_Bf P H I π (s + 1)) hbE.buf C J (fun i => D.rs E i.1) (D.rs_near E hE hc'))
    ((add_le_add le_rfl hA).trans hR.commit.A1) (csLevel_pos I π (s + 1)) hs

end CommitCoreData

/-- **The commit operator of the two-level run from root-free data**: `BufBMid (s+1)` in,
`BufB (s+1)` out, below one clock threshold and with the rooms of `Buf0Final`. -/
def famCommitOfCore (I : Incl P) (π : Par) {C_g C_ord c_o : ℝ} (hCg : 0 ≤ C_g) (hCo : 1 ≤ C_ord)
    (hco : 0 < c_o) (hco1 : c_o ≤ 1) (hsmall : H.clock 0 ≤ installThresh P.q C_g C_ord c_o P.C_met)
    {Kc : ℝ} (hKc : 0 ≤ Kc) (hS : Buf0.CoreSmall P π Kc) (ε : ℕ → ℝ)
    (hR : ∀ s, s + 1 ≤ H.J_clear → Buf0.AllRooms P H I π s (ε s))
    (leaf : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Prop)
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      FamPred.regularOf (Buf0.BufBMid P H I π (stdScales H C_ord c_o)) (s.val + 1) ω pre.nextState
        pre.stageCuts → CommitCoreData I π ω s.val pre (leaf ω s) (ε s.val)) :
    FamCommit P H PrivCoord PrivVal (FamPred.regularOf (Buf0.BufB P H I π (stdScales H C_ord c_o)))
      (FamPred.regularOf (Buf0.BufBMid P H I π (stdScales H C_ord c_o))) :=
  have h4 : H.clock 0 ≤ 1 / 4 := hsmall.trans (((min_le_left _ _).trans (min_le_left _ _)).trans
    (GapC.geoClockNum_le P.hq0 P.hq_lt1 hCg))
  famCommitOfData (Bf_ord P H I π) (BfMid_ord P H I π) (fun s _ => BfMid_nested_Bf P H I π (s + 1))
    (installNumerics_std hCo hco hco1 hsmall) (fun k _ st => Buf0.CoreMid P π k st)
    (fun k _ st => Buf0.CoreMain P π k st)
    (fun ω s hclear pre hb => (D ω s hclear pre hb).toFam h4 (hR s hclear)
      fun E hE hc => (hb.1 E hE hc).1)
    (fun ω s hclear pre hb => (D ω s hclear pre hb).carries h4 (hR s hclear) hKc hS
      fun E hE hc => (hb.1 E hE hc).1)

end

end Anderson3D.GapCLegal
