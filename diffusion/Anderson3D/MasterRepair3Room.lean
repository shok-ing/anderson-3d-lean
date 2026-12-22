import Anderson3D.MasterRepair3Concrete
import Anderson3D.GapALegalFormCap
import Anderson3D.GapCFormSharp

/-!
# Room in the caps at mid stage, and the sharp constant as a stage buffer

`BufBMid` gives the shifted cap, the fourth-sum cap and the sharp form only with the OUTPUT constants
of `LegalStageBoundary`, so the second reset has nothing to spend.  The proof keeps room there:


* `MidRoom κ ρ D C st`: fourth sum `≤ κ t^(1+δ)`, shifted cap `ρ`, sharp form with constants `D`, `C`;
* `midRoom P H π C₁`: the clause of `BufMid`, with `κ = kappaMid q < 3/4`,
  `ρ = rhoMid P < ρ_shift`, `D = 1 + q t_s^k + C₁ t_s^(a*/2)` (`t_s` = clock entering the sweep) and
  `C = csMid`;
* `sharpMain P H π`: the clause of `Buf`: the sharp form with `1 + t^k` and `C = csMain`.

Fixed slack exists for the shifted cap and the fourth sum only.  The constant `C` of the sharp form
grows by a summable amount, so it has stage levels `csMain s ≤ csMid (s+1) ≤ csMain (s+1) ≤ C_sharp`
with the rooms of `cs_rooms`, like the constants in `Buf0.Bf`.

`ExtraQ`, `ExtraQm` collect the standard extra clauses: room, `FamAuxPending`, and one free slot.
-/

namespace Anderson3D.FullAssemblyRepaired3

open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale AndersonTools
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamAuxPending)
open Anderson3D.GapCForm (SharpMid)
open Anderson3D.FullAssemblyRepaired (bandP)

noncomputable section

/-! ## 1. The clauses -/

/-- **Room in the three caps between the first and the second reset.** -/
structure MidRoom {L : ℕ} [NeZero L] (κ ρ D C : ℝ) (st : GlobalStageState L) : Prop where
  fourth : ∀ i : {i // i ∈ st.activeSet},
    st.activeRowFourthSum i ≤ κ * st.t ^ (1 + Freedman.deltaPar)
  shifted : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st.activeK)) ρ
  sharp : SharpMid st D C

/-- Fourth-sum ratio at mid stage. The sweep ends at `3/4 q^(1-δ) + o(1)`; it is asked for the
ratio `3/8 (1 + q^(1-δ))`, and the first reset may use the rest up to `kappaMid`. -/
def kappaMid (q : ℝ) : ℝ := 3 / 16 * (3 + q ^ (1 - Freedman.deltaPar))

private lemma kappa_rpow_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : q ^ (1 - Freedman.deltaPar) < 1 :=
  Real.rpow_lt_one hq0.le hq1 (by unfold Freedman.deltaPar; norm_num)

/-- Room of the first reset above the sweep-end ratio. -/
lemma kappaSw_lt_kappaMid {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    3 / 8 * (1 + q ^ (1 - Freedman.deltaPar)) < kappaMid q := by
  have h := kappa_rpow_lt hq0 hq1; unfold kappaMid; linarith

/-- Room of the commit below the output cap. -/
lemma kappaMid_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : kappaMid q < 3 / 4 := by
  have h := kappa_rpow_lt hq0 hq1; unfold kappaMid; linarith

/-- Shifted cap at mid stage: half of the sweep's gain `capGain` is left to the first reset. -/
def rhoMid (P : ScaleParams) : ℝ := P.ρ_shift - GapALegalForm.capGain P.w P.ρ_shift / 2

/-- Diagonal constant of the sharp form at mid stage `k = s + 1`; `H.clock (k - 1)` is `t_s`. -/
def dMid (P : ScaleParams) (H : HorizonConfig P) (C₁ : ℝ) (k : ℕ) : ℝ :=
  1 + P.q * H.clock (k - 1) ^ Freedman.kPar + C₁ * H.clock (k - 1) ^ (Freedman.aStarPar / 2)

/-- Lattice constant of the sharp form at the stage boundary `k`. -/
def csMain (P : ScaleParams) (π : Buf0.Par) (k : ℕ) : ℝ :=
  Buf0.lin (stage0Csharp (bandDelta P.u P.v)) P.C_sharp (π.main.f k)

/-- Lattice constant of the sharp form between the sweep and the commit. -/
def csMid (P : ScaleParams) (π : Buf0.Par) (k : ℕ) : ℝ :=
  Buf0.lin (stage0Csharp (bandDelta P.u P.v)) P.C_sharp (π.mid.f k)

/-- The room clause of `BufMid`, pointwise. -/
def midRoom (P : ScaleParams) (H : HorizonConfig P) (π : Buf0.Par) (C₁ : ℝ) :
    ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop :=
  fun k _ st => MidRoom (kappaMid P.q) (rhoMid P) (dMid P H C₁ k) (csMid P π k) st

/-- The sharp clause of `Buf`, pointwise. -/
def sharpMain (P : ScaleParams) (H : HorizonConfig P) (π : Buf0.Par) :
    ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop :=
  fun k _ st => SharpMid st (1 + st.t ^ Freedman.kPar) (csMain P π k)

/-! ## 2. The constants -/

lemma kappaMid_pos {q : ℝ} (hq0 : 0 < q) : 0 < kappaMid q := by
  have := Real.rpow_pos_of_pos hq0 (1 - Freedman.deltaPar); unfold kappaMid; positivity

lemma rhoMid_lt (P : ScaleParams) :
    P.ρ_shift - GapALegalForm.capGain P.w P.ρ_shift < rhoMid P ∧ rhoMid P < P.ρ_shift := by
  have hw2 : P.w ≤ 1 / 2 := by have := P.hwq; have := P.hq_lo; linarith
  have h := GapALegalForm.capGain_pos P.hw_pos hw2 P.hρ_lo P.hρ_lt1
  unfold rhoMid; constructor <;> linarith

lemma csMain_le {P : ScaleParams} (I : Buf0.Incl P) (π : Buf0.Par) (k : ℕ) :
    csMain P π k ≤ P.C_sharp := Buf0.lin_le_up I.hCsharp (π.main.le_one k)

/-- **Room of the sharp constant** in the sweep and in the commit, for the displacement bound `ε` of
`Buf0.AllRooms`. -/
theorem cs_rooms {P : ScaleParams} {H : HorizonConfig P} {I : Buf0.Incl P} {π : Buf0.Par} {s : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε) (hR : Buf0.AllRooms P H I π s ε) :
    csMain P π s + 3 * ε * (P.C_sharp - stage0Csharp (bandDelta P.u P.v)) ≤ csMid P π (s + 1) ∧
      csMid P π (s + 1) + 3 * ε * (P.C_sharp - stage0Csharp (bandDelta P.u P.v)) ≤
        csMain P π (s + 1) := by
  have hg : 0 ≤ P.C_sharp - stage0Csharp (bandDelta P.u P.v) := sub_nonneg.2 I.hCsharp
  have h1 := hR.sweep.A1
  have h2 := hR.commit.A1
  change Buf0.lin (1 / 1000) (1 / 3) (π.main.f s) + ε ≤
    Buf0.lin (1 / 1000) (1 / 3) (π.mid.f (s + 1)) at h1
  change Buf0.lin (1 / 1000) (1 / 3) (π.mid.f (s + 1)) + ε ≤
    Buf0.lin (1 / 1000) (1 / 3) (π.main.f (s + 1)) at h2
  have e1 := Buf0.lin_sub (1 / 1000) (1 / 3) (π.main.f s) (π.mid.f (s + 1))
  have e2 := Buf0.lin_sub (1 / 1000) (1 / 3) (π.mid.f (s + 1)) (π.main.f (s + 1))
  have f1 := Buf0.lin_sub (stage0Csharp (bandDelta P.u P.v)) P.C_sharp (π.main.f s) (π.mid.f (s + 1))
  have f2 := Buf0.lin_sub (stage0Csharp (bandDelta P.u P.v)) P.C_sharp (π.mid.f (s + 1))
    (π.main.f (s + 1))
  have k1 : 3 * ε ≤ π.mid.f (s + 1) - π.main.f s := by linarith
  have k2 : 3 * ε ≤ π.main.f (s + 1) - π.mid.f (s + 1) := by linarith
  have g1 := mul_le_mul_of_nonneg_right k1 hg
  have g2 := mul_le_mul_of_nonneg_right k2 hg
  unfold csMain csMid
  constructor <;> linarith

/-! ## 3. Stage `0` -/

/-- `tightP` with the exact stage-0 value of `C_sharp` as well. -/
def tightS (P : ScaleParams) : ScaleParams :=
  { Buf0.tightP P with
    C_sharp := stage0Csharp (bandDelta P.u P.v)
    hCsharp_pos := stage0Csharp_pos (bandDelta_pos P.hu_gt P.hv_lt) }

/-- The same horizon over `tightS`. -/
def tightSH {P : ScaleParams} (H : HorizonConfig P) : HorizonConfig (tightS P) where
  m := H.m
  hm_pos := H.hm_pos
  L := H.L
  hL_ne := H.hL_ne
  hL_ge8 := H.hL_ge8
  hqm_le := H.hqm_le
  ht0_le1 := H.ht0_le1
  hL_ge_tm20 := H.hL_ge_tm20
  J_clear := H.J_clear
  hJ_le := H.hJ_le
  hJ_z_le := H.hJ_z_le
  hJ_z_ge := H.hJ_z_ge
  κ := H.κ

lemma tightS_incl {P : ScaleParams} (I : Buf0.Incl P) : Buf0.Incl (tightS P) where
  hcr := le_rfl
  hCr := le_rfl
  hcA := le_rfl
  hCA := le_rfl
  hcκ := le_rfl
  hCκ := le_rfl
  hρ := I.hρ
  hCsp := le_rfl
  hcbroad := le_rfl
  hCbroad := le_rfl
  hCsharp := le_rfl

/-- **Stage `0`**: the initial state has the sharp form with the level `csMain 0`. -/
theorem sharpMain_zero {P : ScaleParams} {H : HorizonConfig P} (I : Buf0.Incl P) (π : Buf0.Par)
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v)) (η : Torus3D H.L → Bool) {E : ℝ}
    (hE : E ∈ Set.Ioo P.u P.v) :
    sharpMain P H π 0 η (initStageState P H (Buf0.startData P H I ht0) E) := by
  have h : LegalStageBoundary (tightS P) (tightSH H) η
      (initStageState P H (Buf0.startData P H I ht0) E) :=
    initStageState_legal (tightS P) (tightSH H)
      (Buf0.startData (tightS P) (tightSH H) (tightS_incl I) ht0) η hE
  exact SharpMid.mono h.form_sharp le_rfl (Buf0.le_lin_up I.hCsharp (π.main.pos 0).le)
    (H.clock_pos 0).le

/-! ## 4. Without a commit: from `midRoom` to `sharpMain` -/

/-- Clock threshold of the sharp slack (the `ht_sweep` of `PreCommitCore`). -/
def sharpClock (q C₁ : ℝ) : ℝ :=
  (((q ^ Freedman.kPar - q) / 2) / C₁) ^ ((Freedman.aStarPar / 2 - Freedman.kPar)⁻¹)

lemma sharpSlack_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < q ^ Freedman.kPar - q :=
  Freedman.port_duality_slack_pos hq0 hq1
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)

lemma sharpClock_pos {q C₁ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC₁ : 0 < C₁) : 0 < sharpClock q C₁ :=
  Real.rpow_pos_of_pos (div_pos (half_pos (sharpSlack_pos hq0 hq1)) hC₁) _

/-- `σ`-threshold of the sharp slack. -/
def sharpSigma (q C₁ : ℝ) : ℝ := Real.sqrt (sharpClock q C₁) / 2

lemma sharpSigma_pos {q C₁ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC₁ : 0 < C₁) : 0 < sharpSigma q C₁ :=
  half_pos (Real.sqrt_pos.mpr (sharpClock_pos hq0 hq1 hC₁))

lemma clock_le_sharpClock {P : ScaleParams} (H : HorizonConfig P) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hσ : P.σ ≤ sharpSigma P.q C₁) : H.clock 0 ≤ sharpClock P.q C₁ :=
  GapC.clock_zero_le_of_sigma H (sharpClock_pos P.hq0 P.hq_lt1 hC₁).le hσ

/-- On a stage without a commit the room clause gives the boundary clause. -/
theorem midRoom_toSharpMain {P : ScaleParams} {H : HorizonConfig P} (I : Buf0.Incl P) (π : Buf0.Par)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hcl : H.clock 0 ≤ sharpClock P.q C₁) {s : ℕ}
    {η : Torus3D H.L → Bool} {st : GlobalStageState H.L} (ht : st.t = H.clock (s + 1))
    (h : midRoom P H π C₁ (s + 1) η st) : sharpMain P H π (s + 1) η st := by
  have hts := H.clock_pos s
  have h1 := SweepCommit.sweep_sharp_diag_half_slack P.hq0 P.hq_lt1 hC₁ hts
    ((GapC.clock_le_zero H s).trans hcl)
  have h2 : 0 ≤ (P.q ^ Freedman.kPar - P.q) / 2 * H.clock s ^ Freedman.kPar :=
    mul_nonneg (half_pos (sharpSlack_pos P.hq0 P.hq_lt1)).le (Real.rpow_nonneg hts.le _)
  refine SharpMid.mono h.sharp ?_ (Buf0.lin_mono_up I.hCsharp (π.mid_le_main (s + 1)))
    (by rw [ht]; exact (H.clock_pos _).le)
  rw [ht, H.clock_succ]
  change 1 + P.q * H.clock s ^ Freedman.kPar + C₁ * H.clock s ^ (Freedman.aStarPar / 2) ≤ _
  linarith

/-! ## 5. The standard extra clauses -/

section Extra

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- Standard extra clauses of `Buf`; `Qx` is free (for instance `FamStored rec`). -/
structure ExtraQ (π : Buf0.Par) (Qx : FamPred H PrivCoord PrivVal) (k : ℕ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (st : ℝ → GlobalStageState H.L) (cuts : Finset ℝ) :
    Prop where
  sharp : FamPred.ofPointwise (sharpMain P H π) k ω st cuts
  aux : FamAuxPending k ω st cuts
  rest : Qx k ω st cuts

/-- Standard extra clauses of `BufMid`; `Qmx` is free. -/
structure ExtraQm (π : Buf0.Par) (C₁ : ℝ) (Qmx : FamPred H PrivCoord PrivVal) (k : ℕ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (st : ℝ → GlobalStageState H.L) (cuts : Finset ℝ) :
    Prop where
  room : FamPred.ofPointwise (midRoom P H π C₁) k ω st cuts
  aux : FamAuxPending k ω st cuts
  rest : Qmx k ω st cuts

/-- The input `hQ0` of `coreOfConcrete` for the standard clauses. -/
theorem ExtraQ.zero (I : Buf0.Incl P) (π : Buf0.Par) {Qx : FamPred H PrivCoord PrivVal}
    (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v))
    (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (hx : Qx 0 ω (initStageState P H (Buf0.startData P H I ht0)) (Buf0.startData P H I ht0).initCuts) :
    ExtraQ π Qx 0 ω (initStageState P H (Buf0.startData P H I ht0))
      (Buf0.startData P H I ht0).initCuts where
  sharp := fun _ hE _ => sharpMain_zero I π ht0 _ hE
  aux := MasterRepair3.famAuxPending_stage0 _ ω
  rest := hx

/-- `buf_noclear` from `buf_mid` with the standard clauses. -/
theorem bufMid_toBuf_extra {I : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o C₁ : ℝ} (hC₁ : 0 < C₁)
    (hcl : H.clock 0 ≤ sharpClock P.q C₁) {Qx Qmx : FamPred H PrivCoord PrivVal} {s : ℕ}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ}
    (hx : Qmx (s + 1) ω st cuts → Qx (s + 1) ω st cuts)
    (h : bufMidC I π C_ord c_o (ExtraQm π C₁ Qmx) (s + 1) ω st cuts) :
    bufC I π C_ord c_o (ExtraQ π Qx) (s + 1) ω st cuts :=
  ⟨FamPred.regularOf_mono (fun _ _ hy => Buf0.BufBMid.toBufB _ _ _ hy) h.1,
    { sharp := fun E hE hc => midRoom_toSharpMain I π hC₁ hcl
        (by have hb := (h.1.1 E hE hc).1.buf; rw [hb.legal.t_eq, hb.stage_eq]) (h.2.room E hE hc)
      aux := h.2.aux
      rest := hx h.2.rest }⟩

/-- The input `hQc` of `coreOfConcrete` for the standard clauses: the commit's supplier proves the
sharp form at the level `csMain (s+1)` and the free slot. -/
theorem ExtraQ.commit {π : Buf0.Par} {C₁ : ℝ} {Qx Qmx : FamPred H PrivCoord PrivVal}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : ℕ}
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s)
    (D : GapC.CommitStepData P H (fullOmegaTrueSign ω) s pre)
    (hm : ExtraQm π C₁ Qmx (s + 1) ω pre.nextState pre.stageCuts)
    (hsharp : FamPred.ofPointwise (sharpMain P H π) (s + 1) ω (GapC.commitOfData pre D).nextState
      (GapC.commitOfData pre D).stageCuts)
    (hx : Qx (s + 1) ω (GapC.commitOfData pre D).nextState (GapC.commitOfData pre D).stageCuts) :
    ExtraQ π Qx (s + 1) ω (GapC.commitOfData pre D).nextState
      (GapC.commitOfData pre D).stageCuts where
  sharp := hsharp
  aux := famAuxPending_commit pre D hm.aux
  rest := hx

end Extra

/-! ## 6. The core with the standard clauses -/

section Core

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ_exec σ : ℝ) (hσ0 : 0 < σ)
  (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
  (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
  (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b)))

/-- `hQ0` at the canonical datum of the band. -/
theorem extraQ_band_zero {α : ℝ} (hα : 0 < α) {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    {Qx : FamPred H PrivCoord PrivVal} (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (hx : Qx 0 ω (initStageState _ H (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0))
      (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0).initCuts) :
    ExtraQ (profile3 q hq_lo hq_lt1 hα) Qx 0 ω
      (initStageState _ H (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0))
      (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0).initCuts :=
  ExtraQ.zero (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) _ ht0 ω hx

/-- The commit data with the standard mid-stage clauses return the standard boundary clauses, given
the free slot only (the sharp form is `CommitCoreData.sharp_next`). -/
theorem commitStep3_extra {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type}
    {PrivVal : PrivCoord → Type} {I : Buf0.Incl P} {π : Buf0.Par}
    {C_ord c_o C₁ : ℝ} {ε : ℕ → ℝ} {Qx Qmx : FamPred H PrivCoord PrivVal}
    (hNum : GapCLegal.InstallNumerics P H (GapCLegal.stdScales H C_ord c_o))
    (h4 : H.clock 0 ≤ 1 / 4) (hR : ∀ s, Buf0.AllRooms P H I π s (ε s))
    (D : CommitFamily3 I π C_ord c_o (ExtraQm π C₁ Qmx) ε)
    (hx : ∀ ω s hclear pre hb, Qx (s.val + 1) ω
      (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb)).nextState
      (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb)).stageCuts)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o (ExtraQm π C₁ Qmx) (s.val + 1) ω pre.nextState pre.stageCuts) :
    ExtraQ π Qx (s.val + 1) ω
      (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb)).nextState
      (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb)).stageCuts :=
  ExtraQ.commit pre _ hb.2
    ((D ω s hclear pre hb).sharp_next h4 (hR s) hNum hclear fun E hE hc => (hb.1.1 E hE hc).1)
    (hx ω s hclear pre hb)

end Core

end

end Anderson3D.FullAssemblyRepaired3
