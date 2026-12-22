import Anderson3D.GapCFormState
import Anderson3D.GapCFormSharp

/-!
# Part C: comparison form `(A)` at a commit

`commit_primal`: the four primal bounds for a legal state and its commit, with the constants of `P`.
`commit_forms`: the broad and sharp bounds of the committed state, from those before the commit, with
factors `(1 ± ε)^{±1}`; `ε = commitEps` depends only on the edge constants, `c_broad` and `C_broad`.
-/

namespace Anderson3D.GapCForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapCLegal
open Anderson3D.SweepCommit Anderson3D.StageTrans Anderson3D.GapALegal
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **Primal comparison at a commit**, for all groups at once. -/
theorem commit_primal {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (hleg : LegalStageBoundary P H η st) (V F : Finset (Torus3D H.L))
    (hne : (cst P.σ η st V F).activeSet.Nonempty) {R : ℕ} {M₀ M_α n K₀ M₃ N₃ K₃ c : ℝ}
    (D : EdgeData st.activeSet (cst P.σ η st V F).activeSet (wPre st) (wDiff st (cst P.σ η st V F))
      R M₀ M_α n K₀ M₃ N₃ K₃ c) (hR : 1 ≤ R) (hL : 6 * R < H.L) (hM₀ : 0 ≤ M₀) (hMα : 0 ≤ M_α)
    (hn : 0 ≤ n) (hK₀ : 0 ≤ K₀) (hM₃ : 0 ≤ M₃) (hN₃ : 0 ≤ N₃) (hK₃ : 0 ≤ K₃) (hc : 0 < c)
    (f : {x // x ∈ st.activeSet} → ℂ) :
    let R_sub : Finset {x // x ∈ st.activeSet} :=
      Finset.univ.filter (fun i => i.1 ∈ (cst P.σ η st V F).activeSet)
    let p : {x // x ∈ st.activeSet} → ℝ := fun i => (st.site i.1).rExact.im
    let h₀ : Matrix {x // x ∈ st.activeSet} {x // x ∈ st.activeSet} ℂ :=
      fun i j => (Real.sqrt st.t : ℂ) * st.fullRes i.1 j.1
    let h₁ : Matrix {x // x ∈ st.activeSet} {x // x ∈ st.activeSet} ℂ :=
      fun i j => (Real.sqrt st.t : ℂ) * (cst P.σ η st V F).fullRes i.1 j.1
    ∃ (delMean : {x // x ∈ st.activeSet} → ℂ) (E_b : ℝ), 0 ≤ E_b ∧
      survFormC R_sub (fun i j => p i * p j * ‖h₁ i j - h₀ i j‖ ^ 2) f ≤
        eps3 M₃ N₃ K₃ c (st.t0 * st.t) R * E_b ∧
      incidentFormC R_sub (fun i j => p i * p j * ‖h₀ i j‖ ^ 2)
        (gridCubeMeanExtension R_sub delMean f) ≤ eps4 M_α M₀ n K₀ c (st.t0 * st.t) R * E_b ∧
      traceFormC R_sub (fun i j => p i * p j * ‖h₀ i j‖ ^ 2) f ≤ P.c_broad⁻¹ * E_b ∧
      E_b ≤ P.C_broad * traceFormC R_sub (fun i j => p i * p j * ‖h₀ i j‖ ^ 2) f := by
  intro R_sub p h₀ h₁
  have ht := legal_t_pos hleg
  have ht0 : 0 < st.t0 := hleg.t0_eq ▸ H.clock_pos 0
  have hb : 0 < st.t0 * st.t := mul_pos ht0 ht
  have hsub : (cst P.σ η st V F).activeSet ⊆ st.activeSet := by
    rw [cst, applySimultaneousCommit_activeSet]; exact Finset.sdiff_subset
  have hw0 : (fun i j : {x // x ∈ st.activeSet} => wPre st i.1 j.1) =
      fun i j => p i * p j * ‖h₀ i j‖ ^ 2 := by
    funext i j; simp [wPre, pA, p, h₀, i.2, j.2]
  have hw3 : (fun i j : {x // x ∈ st.activeSet} => wDiff st (cst P.σ η st V F) i.1 j.1) =
      fun i j => p i * p j * ‖h₁ i j - h₀ i j‖ ^ 2 := by
    funext i j; simp [wDiff, pA, p, h₀, h₁, i.2, j.2]
  have hA_ne : ∀ i ∈ st.activeSet, st.siteA i ≠ 0 := fun i hi =>
    norm_pos_iff.mp (lt_of_lt_of_le P.hcA_pos (hleg.A_bounds i hi).1)
  have hDir : st.activeDirichlet =
      dirichletFormC fun i j : {x // x ∈ st.activeSet} => wPre st i.1 j.1 := by
    rw [hw0]; exact funext fun g => activeDirichlet_eq_dirichletFormC st ht hA_ne g
  have hinvF : ∀ z, dualForm (dirichletFormC fun i j : {x // x ∈ st.activeSet} => wPre st i.1 j.1) z =
      st.activeInvForm z := fun z => by rw [← hDir]; rfl
  have hCb : 0 < P.C_broad := P.hcbroad_pos.trans_le P.hcbroad_le
  have h := primal_abs hsub hne D hR hL hM₀ hMα hn hK₀ hM₃ hN₃ hK₃ hc hb P.hcbroad_pos hCb
    (fun z hz => by rw [hinvF]; exact hleg.form_broad z hz)
    (fun z hz => by
      rw [← hDir]
      exact dualForm_bddAbove_of_lower_bound st.activeDirichlet P.hcbroad_pos
        (fun g => by rw [hDir]; exact dirichletFormC_nonneg (fun i j => D.w0_nn _ _) g)
        (fun u hu => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg hb.le (invLap_nonneg H.L _))) P.hcbroad_pos.le).trans (hleg.form_broad u hu).1)
        z hz) f
  rw [hw0, hw3] at h
  exact h

/-- Relative error of the commit in the forms. -/
def commitEps (P : ScaleParams) (ε₃ ε₄ : ℝ) : ℝ :=
  (2 * Real.sqrt (ε₃ * P.c_broad⁻¹) + ε₃ + ε₄) * P.C_broad

/-- **Comparison form `(A)` of the committed state.** -/
theorem commit_forms {Bf : StageBuffers P H} (hO : StageBuffersOrd Bf) {k : ℕ}
    {η : Torus3D H.L → Bool} {st : GlobalStageState H.L} (hb : BufferedLegal P H Bf k η st)
    {D_mid C_mid : ℝ} (hsharp : SharpMid st D_mid C_mid) (V F : Finset (Torus3D H.L))
    (hne : (cst P.σ η st V F).activeSet.Nonempty) {R : ℕ} {M₀ M_α n K₀ M₃ N₃ K₃ c : ℝ}
    (D : EdgeData st.activeSet (cst P.σ η st V F).activeSet (wPre st) (wDiff st (cst P.σ η st V F))
      R M₀ M_α n K₀ M₃ N₃ K₃ c) (hR : 1 ≤ R) (hL : 6 * R < H.L) (hM₀ : 0 ≤ M₀) (hMα : 0 ≤ M_α)
    (hn : 0 ≤ n) (hK₀ : 0 ≤ K₀) (hM₃ : 0 ≤ M₃) (hN₃ : 0 ≤ N₃) (hK₃ : 0 ≤ K₃) (hc : 0 < c)
    (hε : commitEps P (eps3 M₃ N₃ K₃ c (st.t0 * st.t) R) (eps4 M_α M₀ n K₀ c (st.t0 * st.t) R) < 1) :
    let ε := commitEps P (eps3 M₃ N₃ K₃ c (st.t0 * st.t) R) (eps4 M_α M₀ n K₀ c (st.t0 * st.t) R)
    let st' := cst P.σ η st V F
    (∀ z : {i // i ∈ st'.activeSet} → ℂ, (∑ i, z i = 0) →
      (1 + ε)⁻¹ * Bf.c_broad k * (Traces.vecNormSq z + st.t0 * st.t *
          TrialUpdates.torusInvLap H.L (st'.zeroPadActive z)) ≤ st'.activeInvForm z ∧
      st'.activeInvForm z ≤ (1 - ε)⁻¹ * Bf.C_broad k * (Traces.vecNormSq z + st.t0 * st.t *
          TrialUpdates.torusInvLap H.L (st'.zeroPadActive z))) ∧
    SharpMid st' ((1 - ε)⁻¹ * D_mid) ((1 - ε)⁻¹ * C_mid) := by
  intro ε st'
  have hleg := hb.legal
  have ht0 : 0 < st.t0 := hleg.t0_eq ▸ H.clock_pos 0
  have hbp : 0 < st.t0 * st.t := mul_pos ht0 (legal_t_pos hleg)
  have hCb : 0 < P.C_broad := P.hcbroad_pos.trans_le P.hcbroad_le
  have he3 : 0 ≤ eps3 M₃ N₃ K₃ c (st.t0 * st.t) R := by
    have := edgeC_nonneg hM₃ hN₃ hK₃ hc R
    unfold eps3; positivity
  have he4 : 0 ≤ eps4 M_α M₀ n K₀ c (st.t0 * st.t) R := by
    have := edgeC_nonneg hM₀ (by positivity : 0 ≤ 2 * n * M₀) hK₀ hc R
    unfold eps4; positivity
  have hnest : BufNested Bf Bf k := by constructor <;> exact le_rfl
  have hmain := commit_simultaneous_real_form_comparison_A (bufP Bf hO k) (bufH H hO k) η st
    (legal_bufP_of_nested hO hnest hb) V F (inv_nonneg.mpr P.hcbroad_pos.le) he3 he4 hsharp
    (fun f => commit_primal hleg V F hne D hR hL hM₀ hMα hn hK₀ hM₃ hN₃ hK₃ hc f) hε hCb.le
  exact ⟨fun z hz => ⟨(hmain z hz).1, (hmain z hz).2.1⟩, fun z hz => (hmain z hz).2.2⟩

end

end Anderson3D.GapCForm
