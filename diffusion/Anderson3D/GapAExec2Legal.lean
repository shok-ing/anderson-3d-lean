import Anderson3D.GapAExec2Entry
import Anderson3D.GapAReset2Exec

/-!
# Part A: from `BufB s` to `BufBMid (s + 1)` at one energy

`ResetIn C b R_F C_inv ε`: the inputs of the first reset against a `PreResetCore`, without the
pre-reset `κ` bound (`FirstResetInputs.hκ₀`), which is proved here from the sweep outcome.
`firstReset_bufBMid`: a `BufB s` entering state, a `SweepOutcome` / `SweepOutcomeK` for the spliced
buffer, the installation relation, a `PreResetCore` and `ResetIn` give `BufBMid (s + 1)` for the state
after the first reset, for any stored vector within `t^5000`.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapAReset2
open Anderson3D.GapCLegal
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- First-reset inputs against a core, except the pre-reset `κ` bound; `ε` is the room of the stage. -/
structure ResetIn {s : ℕ} {st : GlobalStageState H.L} (C : PreResetCore P H s st)
    (R_F b C_inv ε : ℝ) : Prop where
  inputs : ResetInputs st C.c_r_pre C.A_min C.M_G C.M_A P.M_aux C.C_r_pre R_F b C_inv
  hθ : 2 * C_inv * ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ ≤ C.θ₁
  hψ : 2 * C_inv * ResetGeom.ResetParams.weightedBPlus st.activeF st.t (fun i => st.siteU i.1) ≤ C.ψ₁
  hMd : (C.θ₁ / P.c_ell + ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖) *
    ((2 * C.C_r_pre + C.θ₁) / P.c_ell + ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖) ≤ C.M_diag
  /-- The displacement and its effect on `κ` fit in the room. -/
  room_θ : C.θ₁ ≤ ε
  room_κ : 2 * C.θ₁ / C.c_r_pre ^ 2 ≤ ε

variable {I : Incl P} {π : Par} {Sc : InstallScales} {s : ℕ} {η : Torus3D H.L → Bool}

/-- **Sweep and first reset: `BufB s → BufBMid (s + 1)`** at one energy. -/
theorem firstReset_bufBMid (hs : s < H.m) {st0 sw : GlobalStageState H.L} {ε Kc : ℝ}
    (hin : BufB P H I π Sc s η st0) (hR : AllRooms P H I π s ε) (hKc : 0 ≤ Kc)
    (hSm : CoreSmall P π Kc)
    (O : SweepOutcome P H (BfSplice P H I π s) η s st0) (hK : SweepOutcomeK O (Kc * H.lam))
    (hsite : sw.site = O.states O.n)
    (hOI : OrdInstall H.L Sc (s + 1) st0.terminalSet sw.terminalSet)
    (C : PreResetCore (bufP (BfSplice P H I π s) (BfSplice_ord P H I π s) (s + 1))
      (bufH H (BfSplice_ord P H I π s) (s + 1)) s sw) {R_F b C_inv : ℝ}
    (J : ResetIn C R_F b C_inv ε)
    (hA1 : ∀ i ∈ sw.activeSet, ‖sw.siteA i - 1‖ +
      (2 * (BfSplice P H I π s).M_aux (s + 1) + 2 * sw.t * C.C_r_pre + sw.t * C.θ₁) * C.θ₁ ≤
        (BfSplice P H I π s).A1 (s + 1))
    (rS : {i // i ∈ sw.activeSet} → ℂ)
    (hstored : ∀ i : {x // x ∈ sw.activeSet},
      ‖rS i - ((sw.site i.1).rExact + firstResetZ b sw i)‖ ≤ sw.t ^ (5000 : ℕ)) :
    BufBMid P H I π Sc (s + 1) η
      (updateActiveR sw (fun i => (sw.site i.1).rExact + firstResetZ b sw i) rS) := by
  have hO := BfSplice_ord P H I π s
  have hb : BufferedLegal P H (BfSplice P H I π s) s η st0 := splice_input hin.1.buf
  have hκ := kappa_bounds_of_outcomeK hK hb sw hsite
  have Loc := O.local_of_outcome hb sw hsite C.hstage_sw C.ht_sw
  have ha := O.a_buf_of_outcome hb sw hsite
  have F : FirstResetInputs C R_F b C_inv ((BfSplice P H I π s).c_κ s) ((BfSplice P H I π s).C_κ s) :=
    { inputs := J.inputs
      hθ := J.hθ
      hψ := J.hψ
      hMd := J.hMd
      hκ₀ := hκ
      hκ_lo := by
        have h1 := hR.splice.c_κ; have h2 := J.room_κ
        change (BfSplice P H I π s).c_κ (s + 1) ≤ _; linarith
      hκ_hi := by
        have h1 := hR.splice.C_κ; have h2 := J.room_κ
        change _ ≤ (BfSplice P H I π s).C_κ (s + 1); linarith }
  let An := preResetAnalytic_firstResetZ C (fun i hi => (Loc.hell i hi).1) ha F rS hstored
  have hz : ‖firstResetZ b sw‖ ≤ C.θ₁ := An.hz₁
  have hleg := legal_reset_buffered (BfSplice P H I π s) hO η hs st0 hb O sw hsite
    (firstResetZ b sw) rS An hA1
  refine ⟨sweep_bufLegalMMid hs hin.1 hOI (splice_output hleg), ?_⟩
  exact core_sweep I π (idx := Par.spliceIdx s) (hidx := Par.spliceIdx_mono s) O hK hKc le_rfl hSm hb hin.2 sw hsite _ rS hz J.room_θ hR.splice
    ⟨by linarith [hR.core_sweep.1, J.room_θ], by linarith [hR.core_sweep.2, J.room_θ]⟩

end

end Anderson3D.GapA.Exec
