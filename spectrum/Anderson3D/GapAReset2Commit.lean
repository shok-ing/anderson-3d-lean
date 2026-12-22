import Anderson3D.GapAReset2Exec
import Anderson3D.GapAReset2CommitCore

/-!
# Part C: the second-reset solution fields of `PreCommitAnalytic`

The same reset as in `GapAReset2.lean`, on the commit state `cst σ η st V F`.

* `preCommitAnalytic_of_core`: `PreCommitAnalytic` from `PreCommitCore`, the coordinate bounds of
  the pre-commit state on the survivors, the reset inputs, any ball root and any stored vector
  within `t^5000` of it.
* `secondResetZ`: the concrete ball root of the commit state.
* `preCommitAnalytic_of_buffered`: the bundle over `bufP Bf hO (s+1)` for that root, with all
  coordinate and `κ` bounds taken from `BufferedLegal P H BfMid (s+1)`. The stored vector is
  arbitrary up to the error `t^5000` (hypothesis `hstored`).
-/

namespace Anderson3D.GapAReset2

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapCLegal
open AndersonTools

noncomputable section

/-- `ρ_comm < 1` follows from the shifted-cap margin. -/
theorem PreCommitCore.rho_lt_one {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {s : ℕ} {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)}
    {c_r_pre C_r_pre A_min M_A : ℝ} (C : PreCommitCore P H η s st V F c_r_pre C_r_pre A_min M_A)
    (ht : 0 < st.t) (hcr_pos : 0 < c_r_pre) (hcr_le : c_r_pre ≤ C_r_pre) (hMA : 0 ≤ M_A) :
    C.ρ_comm < 1 := by
  have hm := C.hB_margin
  dsimp only at hm
  have h4 := C.hMA'
  have h5 := C.hMdiag
  have h6 := C.hθ0
  have h7 := P.hMaux_pos
  have h8 : 0 < C_r_pre := by linarith
  have h9 := P.hρ_lt1
  have hpos : 0 ≤ (st.t * C.M_diag + (4 * (M_A + C.M_A') *
      (2 * P.M_aux + 2 * st.t * C_r_pre + st.t * C.θ₂) * Real.sqrt (C.M_G / c_r_pre) ^ 2 +
      6 * M_A ^ 2 * Real.sqrt (C.M_G / c_r_pre) ^ 2 / c_r_pre) * C.θ₂) / 2 := by positivity
  linarith

/-- The coordinate bounds of the second reset, on the commit state, from bounds on the pre-commit
state for the survivors. -/
theorem PreCommitCore.coords {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {s : ℕ} {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)}
    {c_r_pre C_r_pre A_min M_A : ℝ} (C : PreCommitCore P H η s st V F c_r_pre C_r_pre A_min M_A)
    (ht : 0 < st.t) (hcr_pos : 0 < c_r_pre) (hcr_le : c_r_pre ≤ C_r_pre) (hAmin : 0 < A_min)
    (hMA : 0 ≤ M_A)
    (hr : ∀ i ∈ (cst P.σ η st V F).activeSet, c_r_pre ≤ (st.site i).rExact.im ∧
      ‖(st.site i).rExact‖ ≤ C_r_pre)
    (hA : ∀ i ∈ (cst P.σ η st V F).activeSet, A_min ≤ ‖st.siteA i‖ ∧ ‖st.siteA i‖ ≤ M_A)
    (ha : ∀ i ∈ (cst P.σ η st V F).activeSet, |(st.site i).a| ≤ P.M_aux) :
    ResetCoords (cst P.σ η st V F) c_r_pre A_min C.M_G M_A P.M_aux C_r_pre C.ρ_comm where
  hcr := hcr_pos
  hAmin := hAmin
  hMG := C.hMG
  hMA := hMA
  hMa := P.hMaux_pos.le
  hMr := hcr_pos.le.trans hcr_le
  hρ := C.rho_lt_one ht hcr_pos hcr_le hMA
  hr_im := fun i hi => by
    rw [(StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).2.2.2.2.2.1]
    exact (hr i hi).1
  hA_lo := fun i hi => by
    rw [StageTrans.applySimultaneousCommit_siteA_surv st P.σ η V F hi]; exact (hA i hi).1
  hA_hi := fun i hi => by
    rw [StageTrans.applySimultaneousCommit_siteA_surv st P.σ η V F hi]; exact (hA i hi).2
  hGdiag := C.hGdiag_comm
  ha_hi := fun i hi => by
    rw [(StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).2.2.2.1]; exact ha i hi
  hr_hi := fun i hi => by
    rw [(StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).2.2.2.2.2.1]
    exact (hr i hi).2
  hB_pre := C.hB_comm

/-- The reset inputs of the second reset against a core: the fixed-point inputs on the commit state,
the size of the commit lag vector against `θ₂, ψ₂, M_diag`, and the `κ` room between the
pre-commit bounds `c_κ₀, C_κ₀` and `P`. No field mentions the root. -/
structure SecondResetInputs {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {s : ℕ} {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)}
    {c_r_pre C_r_pre A_min M_A : ℝ} (C : PreCommitCore P H η s st V F c_r_pre C_r_pre A_min M_A)
    (R_F b C_inv c_κ₀ C_κ₀ : ℝ) : Prop where
  inputs : ResetInputs (cst P.σ η st V F) c_r_pre A_min C.M_G M_A P.M_aux C_r_pre R_F b C_inv
  hθ : 2 * C_inv *
    ‖fun i : {x // x ∈ (cst P.σ η st V F).activeSet} => (cst P.σ η st V F).siteU i.1‖ ≤ C.θ₂
  hψ : 2 * C_inv * ResetGeom.ResetParams.weightedBPlus (cst P.σ η st V F).activeF st.t
    (fun i => (cst P.σ η st V F).siteU i.1) ≤ C.ψ₂
  hMd : (C.θ₂ / P.c_ell +
      ‖fun i : {x // x ∈ (cst P.σ η st V F).activeSet} => (cst P.σ η st V F).siteU i.1‖) *
    ((2 * C_r_pre + C.θ₂) / P.c_ell +
      ‖fun i : {x // x ∈ (cst P.σ η st V F).activeSet} => (cst P.σ η st V F).siteU i.1‖) ≤ C.M_diag
  hκ_lo : P.c_κ ≤ c_κ₀ - 2 * C.θ₂ / c_r_pre ^ 2
  hκ_hi : C_κ₀ + 2 * C.θ₂ / c_r_pre ^ 2 ≤ P.C_κ

/-- **`PreCommitAnalytic` from the core, the reset inputs and any ball root** of the commit state. -/
def preCommitAnalytic_of_core {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {s : ℕ} {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)}
    {c_r_pre C_r_pre A_min M_A : ℝ} (C : PreCommitCore P H η s st V F c_r_pre C_r_pre A_min M_A)
    (ht : 0 < st.t) (hcr_pos : 0 < c_r_pre) (hcr_le : c_r_pre ≤ C_r_pre) (hAmin : 0 < A_min)
    (hMA : 0 ≤ M_A)
    (hr : ∀ i ∈ (cst P.σ η st V F).activeSet, c_r_pre ≤ (st.site i).rExact.im ∧
      ‖(st.site i).rExact‖ ≤ C_r_pre)
    (hA : ∀ i ∈ (cst P.σ η st V F).activeSet, A_min ≤ ‖st.siteA i‖ ∧ ‖st.siteA i‖ ≤ M_A)
    (ha : ∀ i ∈ (cst P.σ η st V F).activeSet, |(st.site i).a| ≤ P.M_aux)
    (hell : ∀ i ∈ (cst P.σ η st V F).activeSet, P.c_ell ≤ (st.site i).ℓ)
    {R_F b C_inv c_κ₀ C_κ₀ : ℝ}
    (hκ₀ : ∀ i ∈ (cst P.σ η st V F).activeSet, (st.site i).kind = .coupled →
      let κ := ((st.site i).a : ℂ) + ((st.site i).rExact)⁻¹
      c_κ₀ ≤ -κ.im ∧ -κ.im ≤ C_κ₀ ∧ ‖κ‖ ≤ C_κ₀)
    (I : SecondResetInputs C R_F b C_inv c_κ₀ C_κ₀)
    (z₂ rStored₂ : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ) (hz : ‖z₂‖ ≤ b)
    (hU : ∀ (ht : 0 < (cst P.σ η st V F).t)
      (hℓ : ∀ i ∈ (cst P.σ η st V F).activeSet, 0 < ((cst P.σ η st V F).site i).ℓ)
      (hTT : IsUnit (termBlockReal (cst P.σ η st V F)).det),
      (stageResetParams (cst P.σ η st V F) ht hℓ hTT).siteU
        ((fun i => ((cst P.σ η st V F).site i.1).rExact) + z₂) = 0)
    (hstored : ∀ i : {x // x ∈ (cst P.σ η st V F).activeSet},
      ‖rStored₂ i - (((cst P.σ η st V F).site i.1).rExact + z₂ i)‖ ≤ st.t ^ (5000 : ℕ)) :
    PreCommitAnalytic P H η s st V F z₂ rStored₂ c_r_pre C_r_pre A_min M_A :=
  have hsurv := fun i hi => StageTrans.applySimultaneousCommit_site_surv st P.σ η V F (x := i) hi
  have h := stage_reset_fields (by have := H.hL_ge8; omega) (cst P.σ η st V F) ht C.hTT_comm
    (C.coords ht hcr_pos hcr_le hAmin hMA hr hA ha) I.inputs P.hcell_pos
    (fun i hi => by rw [(hsurv i hi).2.2.2.2.1]; exact hell i hi) C.hθ4 I.hθ I.hψ I.hMd
    (fun i hi hk => by
      rw [(hsurv i hi).2.2.2.1, (hsurv i hi).2.2.2.2.2.1]
      exact hκ₀ i hi ((hsurv i hi).2.2.1 ▸ hk))
    I.hκ_lo I.hκ_hi z₂ hz hU
  C.toAnalytic z₂ rStored₂ h.1 h.2.1 hU hstored h.2.2.1 h.2.2.2

/-- The concrete second-reset displacement: the ball root of the commit state. -/
def secondResetZ {P : ScaleParams} {H : HorizonConfig P} (b : ℝ) (η : Torus3D H.L → Bool)
    (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L)) :
    {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ :=
  GapA.Exec.firstResetZ (P := P) (H := H) b (cst P.σ η st V F)

/-- **The second-reset bundle for the concrete root, from the mid buffer.** Coordinates, `ℓ`, `a`
and `κ` come from `BufferedLegal P H BfMid (s+1)`. The `κ` room is the increment
`BfMid → Bf` at level `s + 1` (`hκ_lo, hκ_hi` of `SecondResetInputs`). The stored vector is any one
within `t^5000` of the exact solution. -/
def preCommitAnalytic_of_buffered {P : ScaleParams} {H : HorizonConfig P}
    {Bf BfMid : StageBuffers P H} (hO : StageBuffersOrd Bf) (hOm : StageBuffersOrd BfMid) {s : ℕ}
    (hN : BufNested BfMid Bf (s + 1)) {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (hb : BufferedLegal P H BfMid (s + 1) η st) {V F : Finset (Torus3D H.L)}
    (C : PreCommitCore (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) η s st V F
      (BfMid.c_r (s + 1)) (BfMid.C_r (s + 1)) (BfMid.c_A (s + 1)) (BfMid.C_A (s + 1)))
    {R_F b C_inv : ℝ}
    (I : SecondResetInputs C R_F b C_inv (BfMid.c_κ (s + 1)) (BfMid.C_κ (s + 1)))
    (rStored₂ : {i // i ∈ (cst P.σ η st V F).activeSet} → ℂ)
    (hstored : ∀ i : {x // x ∈ (cst P.σ η st V F).activeSet},
      ‖rStored₂ i - (((cst P.σ η st V F).site i.1).rExact +
        secondResetZ (P := P) (H := H) b η st V F i)‖ ≤ st.t ^ (5000 : ℕ)) :
    PreCommitAnalytic (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) η s st V F
      (secondResetZ (P := P) (H := H) b η st V F) rStored₂
      (BfMid.c_r (s + 1)) (BfMid.C_r (s + 1)) (BfMid.c_A (s + 1)) (BfMid.C_A (s + 1)) :=
  have ht : 0 < st.t := by rw [hb.legal.t_eq]; exact H.clock_pos _
  have hcr : 0 < BfMid.c_r (s + 1) := P.hcr_pos.trans_le (BfMid.hc_r _)
  have hAmin : 0 < BfMid.c_A (s + 1) := P.hcA_pos.trans_le (BfMid.hc_A _)
  have hMA : 0 ≤ BfMid.C_A (s + 1) := hAmin.le.trans (hOm.A_le _)
  have hsub : ∀ i ∈ (cst P.σ η st V F).activeSet, i ∈ st.activeSet := fun _ hi =>
    (StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).1
  have hr : ∀ i ∈ (cst P.σ η st V F).activeSet, BfMid.c_r (s + 1) ≤ (st.site i).rExact.im ∧
      ‖(st.site i).rExact‖ ≤ BfMid.C_r (s + 1) := fun i hi =>
    ⟨(hb.r_buf i (hsub i hi)).1, (hb.r_buf i (hsub i hi)).2.2⟩
  have hA : ∀ i ∈ (cst P.σ η st V F).activeSet, BfMid.c_A (s + 1) ≤ ‖st.siteA i‖ ∧
      ‖st.siteA i‖ ≤ BfMid.C_A (s + 1) := fun i hi =>
    ⟨(hb.A_buf i (hsub i hi)).1, (hb.A_buf i (hsub i hi)).2.1⟩
  have ha : ∀ i ∈ (cst P.σ η st V F).activeSet, |(st.site i).a| ≤ Bf.M_aux (s + 1) := fun i hi =>
    (hb.a_buf i (hsub i hi)).trans hN.M_aux
  have hell : ∀ i ∈ (cst P.σ η st V F).activeSet, P.c_ell ≤ (st.site i).ℓ := fun i hi =>
    (hb.legal.ell_bounds i (hsub i hi)).1
  have hspec := firstResetZ_ball_spec (P := P) (H := H) (cst P.σ η st V F) ht
    (fun i hi => by
      rw [(StageTrans.applySimultaneousCommit_site_surv st P.σ η V F hi).2.2.2.2.1]
      exact lt_of_lt_of_le P.hcell_pos (hell i hi))
    C.hTT_comm (C.coords ht hcr (hOm.r_le _) hAmin hMA hr hA ha) I.inputs
  preCommitAnalytic_of_core C ht hcr (hOm.r_le _) hAmin hMA hr hA ha hell
    (fun i hi hk => hb.kappa_buf i (hsub i hi) hk) I _ _ hspec.1 hspec.2.1 hstored

end

end Anderson3D.GapAReset2
