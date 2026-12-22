import Anderson3D.GapAReset2

/-!
# Part A: the reset fields for the execution's choice of the root

* `resetCinv`: the inverse constant `C₀ log(2/t)` of the reset. `C₀` is meant to be
  fixed before the horizon, the disorder, the energy and the state.
* `firstResetZ_ball_spec` (R4): `GapA.Exec.firstResetZ` is a ball root with the sharp bounds, on any
  state satisfying the reset inputs.
* `execPreResetAnalytic` (R4): `PreResetAnalytic` over `bufP Bf hO (s+1)` for the execution's
  `execSweepState` and `execZ₁`, and any stored vector within `t^5000` of the exact solution
  (hypothesis `hstored`; the exact choice `execRStored₁` is the special case `execRStored₁_exact`).
* `exec_hAn_family`: the `hAn` input of `GapALegal.legal_reset_family`, with `C₀` fixed first.
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

/-- The inverse constant `C₀ log(2/t)` of the reset. -/
def resetCinv (C₀ t : ℝ) : ℝ := C₀ * Real.log (2 / t)

/-- **R4. The chosen root is a ball root with the sharp bounds.** -/
theorem firstResetZ_ball_spec {P : ScaleParams} {H : HorizonConfig P} (st : GlobalStageState H.L)
    (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ)
    (hTT : IsUnit (termBlockReal st).det) {c_r A_min M_G M_A M_a M_r R_F b C_inv ρ : ℝ}
    (hc : ResetCoords st c_r A_min M_G M_A M_a M_r ρ)
    (hi : ResetInputs st c_r A_min M_G M_A M_a M_r R_F b C_inv) :
    ‖firstResetZ b st‖ ≤ b ∧
    (∀ (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ)
      (hTT : IsUnit (termBlockReal st).det),
      (stageResetParams st ht hℓ hTT).siteU
        ((fun i => (st.site i.1).rExact) + firstResetZ b st) = 0) ∧
    ‖firstResetZ b st‖ ≤ 2 * C_inv * ‖fun i : {x // x ∈ st.activeSet} => st.siteU i.1‖ ∧
    ResetGeom.ResetParams.weightedBPlus st.activeF st.t (firstResetZ b st) ≤
      2 * C_inv * ResetGeom.ResetParams.weightedBPlus st.activeF st.t (fun i => st.siteU i.1) := by
  obtain ⟨⟨z, hz, hzU⟩, hall⟩ :=
    stage_reset_ball_spec (by have := H.hL_ge8; omega) st ht hℓ hTT hc hi
  have hs : ResetSol b st ht hℓ hTT (firstResetZ b st) := firstResetZ_spec b st ht hℓ hTT z ⟨hz, hzU⟩
  exact ⟨hs.1, fun _ _ _ => hs.2, hall _ hs.1 hs.2⟩

/-- `PreResetAnalytic` from the core for the chosen root `firstResetZ b st` and **any** stored vector
within `t^5000` of the exact solution (the stored vector is a finite-depth local
iterate, not the exact global solution). -/
def preResetAnalytic_firstResetZ {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}
    {st : GlobalStageState H.L} (C : PreResetCore P H s st)
    (hell : ∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ)
    (ha : ∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux) {R_F b C_inv c_κ₀ C_κ₀ : ℝ}
    (I : FirstResetInputs C R_F b C_inv c_κ₀ C_κ₀) (rStored₁ : {i // i ∈ st.activeSet} → ℂ)
    (hstored : ∀ i : {x // x ∈ st.activeSet},
      ‖rStored₁ i - ((st.site i.1).rExact + firstResetZ b st i)‖ ≤ st.t ^ (5000 : ℕ)) :
    GapALegal.PreResetAnalytic P H s st (firstResetZ b st) rStored₁ :=
  have ht : 0 < st.t := C.ht_sw ▸ H.clock_pos (s + 1)
  have h := firstResetZ_ball_spec st ht
    (fun i hi => lt_of_lt_of_le P.hcell_pos (hell i hi)) C.hTT_sw (C.coords ha) I.inputs
  preResetAnalytic_of_core C hell ha I _ _ h.1 h.2.1 hstored

section Family

open Multiscale

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- **R4. The analytic bundle of the first reset for the execution's root**, for any stored vector
within `t^5000` of the exact solution. -/
def execPreResetAnalytic (Bf : StageBuffers P H) (hO : StageBuffersOrd Bf)
    (D : ExecData P H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (E : ℝ)
    (C : PreResetCore (bufP Bf hO (s.val + 1)) (bufH H hO (s.val + 1)) s.val
      (execSweepState (P := P) (H := H) D ω s st_in E))
    (hell : ∀ i ∈ (execSweepState (P := P) (H := H) D ω s st_in E).activeSet,
      P.c_ell ≤ ((execSweepState (P := P) (H := H) D ω s st_in E).site i).ℓ)
    (ha : ∀ i ∈ (execSweepState (P := P) (H := H) D ω s st_in E).activeSet,
      |((execSweepState (P := P) (H := H) D ω s st_in E).site i).a| ≤ Bf.M_aux (s.val + 1))
    {R_F C_inv c_κ₀ C_κ₀ : ℝ} (I : FirstResetInputs C R_F D.resetRad C_inv c_κ₀ C_κ₀)
    (rStored₁ : {i // i ∈ (execSweepState (P := P) (H := H) D ω s st_in E).activeSet} → ℂ)
    (hstored : ∀ i : {x // x ∈ (execSweepState (P := P) (H := H) D ω s st_in E).activeSet},
      ‖rStored₁ i - (((execSweepState (P := P) (H := H) D ω s st_in E).site i.1).rExact +
        execZ₁ (P := P) (H := H) D ω s st_in E i)‖ ≤ (execSweepState (P := P) (H := H) D ω s st_in E).t ^ (5000 : ℕ)) :
    PreResetAnalytic (bufP Bf hO (s.val + 1)) (bufH H hO (s.val + 1)) s.val
      (execSweepState (P := P) (H := H) D ω s st_in E) (execZ₁ (P := P) (H := H) D ω s st_in E) rStored₁ :=
  have ht : 0 < (execSweepState (P := P) (H := H) D ω s st_in E).t := H.clock_pos (s.val + 1)
  have h := firstResetZ_ball_spec (P := P) (H := H) (execSweepState (P := P) (H := H) D ω s st_in E)
    ht (fun i hi => lt_of_lt_of_le P.hcell_pos (hell i hi)) C.hTT_sw (C.coords ha) I.inputs
  preResetAnalytic_of_core C hell ha I _ _ h.1 h.2.1
    hstored

/-- **The `hAn` input of `GapALegal.legal_reset_family` for the execution.** The inverse constant is
`resetCinv C₀ t_{s+1}`, with `C₀` (and the row-sum bound `R_F`) fixed before the energy and state.
The stored
vector is arbitrary up to the error `t^5000`. The `ℓ` and `a` bounds come from the sweep outcome and the buffered input. -/
theorem exec_hAn_family (C₀ R_F : ℝ) (Bf : StageBuffers P H) (hO : StageBuffersOrd Bf)
    (D : ExecData P H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (η : Torus3D H.L → Bool) (st_in : ℝ → GlobalStageState H.L) (prevCuts sweepCuts : Finset ℝ)
    (rStored₁ : (E : ℝ) → {i // i ∈ (execSweepState (P := P) (H := H) D ω s st_in E).activeSet} → ℂ)
    (hstored : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts : Set ℝ) →
      ∀ i : {x // x ∈ (execSweepState (P := P) (H := H) D ω s st_in E).activeSet},
        ‖rStored₁ E i - (((execSweepState (P := P) (H := H) D ω s st_in E).site i.1).rExact +
          execZ₁ (P := P) (H := H) D ω s st_in E i)‖ ≤ (execSweepState (P := P) (H := H) D ω s st_in E).t ^ (5000 : ℕ))
    (hprev : prevCuts ⊆ sweepCuts) (hbuf : BufferedIn P H Bf s.val η st_in prevCuts)
    (hOut : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts : Set ℝ) →
      ∃ O : SweepOutcome P H Bf η s.val (st_in E),
        (execSweepState (P := P) (H := H) D ω s st_in E).site = O.states O.n)
    (hCore : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts : Set ℝ) →
      ∃ (C : PreResetCore (bufP Bf hO (s.val + 1)) (bufH H hO (s.val + 1)) s.val
          (execSweepState (P := P) (H := H) D ω s st_in E)) (c_κ₀ C_κ₀ : ℝ),
        FirstResetInputs C R_F D.resetRad (resetCinv C₀ (H.clock (s.val + 1))) c_κ₀ C_κ₀ ∧
        ∀ i ∈ (execSweepState (P := P) (H := H) D ω s st_in E).activeSet,
          ‖(execSweepState (P := P) (H := H) D ω s st_in E).siteA i - 1‖ +
            (2 * Bf.M_aux (s.val + 1) + 2 * (execSweepState (P := P) (H := H) D ω s st_in E).t * C.C_r_pre +
              (execSweepState (P := P) (H := H) D ω s st_in E).t * C.θ₁) * C.θ₁ ≤ Bf.A1 (s.val + 1)) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (sweepCuts : Set ℝ) →
      ∃ An : PreResetAnalytic (bufP Bf hO (s.val + 1)) (bufH H hO (s.val + 1)) s.val
          (execSweepState (P := P) (H := H) D ω s st_in E) (execZ₁ (P := P) (H := H) D ω s st_in E) (rStored₁ E),
        ∀ i ∈ (execSweepState (P := P) (H := H) D ω s st_in E).activeSet,
          ‖(execSweepState (P := P) (H := H) D ω s st_in E).siteA i - 1‖ +
            (2 * Bf.M_aux (s.val + 1) + 2 * (execSweepState (P := P) (H := H) D ω s st_in E).t * An.C_r_pre +
              (execSweepState (P := P) (H := H) D ω s st_in E).t * An.θ₁) * An.θ₁ ≤ Bf.A1 (s.val + 1) := by
  intro E hE hc
  have hb := hbuf E hE (fun h => hc (hprev h))
  obtain ⟨O, hsite⟩ := hOut E hE hc
  obtain ⟨C, c_κ₀, C_κ₀, I, hA1⟩ := hCore E hE hc
  have Loc := O.local_of_outcome hb (execSweepState (P := P) (H := H) D ω s st_in E) hsite C.hstage_sw C.ht_sw
  exact ⟨execPreResetAnalytic Bf hO D ω s st_in E C (fun i hi => (Loc.hell i hi).1)
    (O.a_buf_of_outcome hb (execSweepState (P := P) (H := H) D ω s st_in E) hsite) I
    (rStored₁ E) (hstored E hE hc), hA1⟩

end Family

end

end Anderson3D.GapAReset2
