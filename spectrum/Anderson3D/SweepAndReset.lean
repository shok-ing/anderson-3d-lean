import Anderson3D.StageState

/-!
# Anderson3D Global Sweep Summation, Stored↔Exact Transfer & Post-Reset Stability (`M2`)

Formalization of:
* the phase conditions and the Schur elimination
* the comparison of the real forms (Section 5 of the spectral paper)
* the sweep over the tiles (Section 8 of the spectral paper)
* the reset (Section 6 of the spectral paper, Lemma 6.1)

Wired directly to the `Anderson3D.StageState` contract (`ScaleParams`, `HorizonConfig`,
`GlobalStageState`, `LegalStageBoundary`, `OrdinaryTileOutcome`, `colorDefectExp`) for
use in `Anderson3D.StageTransition` (`M4`) and `Anderson3D.MultiscaleInduction` (`M5`).
-/

namespace Anderson3D.SweepReset

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 1: Concrete Stored ↔ Exact `< t^{1000}` Record Transfer & Energy Cuts

================================================================================
-/

section StoredExactTransfer

/-! ### 1A. StageState Operator Decomposition, Symmetry, Dissipativity & Exponential Active Tails -/

lemma entry_norm_le_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℂ} {C : ℝ} (hA : Traces.OpNormLe A C) (i : m) (j : n) : ‖A i j‖ ≤ C := by
  let ej : n → ℂ := Pi.single j (1 : ℂ)
  have hej : Traces.vecNorm ej = 1 := by
    unfold Traces.vecNorm Traces.vecNormSq
    have hsum : ∑ k : n, ‖ej k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j (fun k _ hne => by simp [ej, Pi.single_eq_of_ne hne]) (by simp)]
      simp [ej]
    rw [hsum, Real.sqrt_one]
  have hcol := hA.2 ej; rw [hej, mul_one] at hcol
  have hrow : (A *ᵥ ej) i = A i j := by
    simp only [Matrix.mulVec, dotProduct, ej]; rw [Finset.sum_eq_single j (fun k _ hne => by simp [Pi.single_eq_of_ne hne]) (by simp)]
    simp
  have hpt : ‖(A *ᵥ ej) i‖ ≤ Traces.vecNorm (A *ᵥ ej) :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => ‖(A *ᵥ ej) k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [hrow] at hpt; exact hpt.trans hcol

lemma negTorusAdj3D_props (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    let H₀ : Matrix (Torus3D L) (Torus3D L) ℂ := -Operator.torusAdj3D L
    H₀.IsHermitian ∧ H₀ᵀ = H₀ ∧ (∀ i j, ‖H₀ i j‖ ≤ 1) ∧ (∀ i j, H₀ i j ≠ 0 ↔ ResetGeom.torusAdj L i j) ∧ (∀ i, (Finset.univ.filter fun j => H₀ i j ≠ 0).card ≤ 6) ∧
    (∀ j, (Finset.univ.filter fun i => H₀ i j ≠ 0).card ≤ 6) := by
  intro H₀; have hH_eq : H₀ = -ResetGeom.torusAdjMat L := by dsimp only [H₀]; rw [StageState.torusAdj3D_eq_torusAdjMat L hL]
  have hH_herm : H₀.IsHermitian := by dsimp only [H₀]; exact (Operator.torusAdj3D_isHermitian L).neg
  have hH_sym : H₀ᵀ = H₀ := by
    ext i j; rw [Matrix.transpose_apply, hH_eq]; simp only [Matrix.neg_apply, ResetGeom.torusAdjMat]
    by_cases h : ResetGeom.torusAdj L j i
    · have h' := (ResetGeom.torusAdj_comm L j i).1 h; simp [h, h']
    · have h' : ¬ ResetGeom.torusAdj L i j := fun hc => h ((ResetGeom.torusAdj_comm L j i).2 hc)
      simp [h, h']
  have hH_le1 : ∀ i j, ‖H₀ i j‖ ≤ 1 := fun i j => by
    rw [hH_eq]; simp only [Matrix.neg_apply, ResetGeom.torusAdjMat]
    by_cases h : ResetGeom.torusAdj L i j <;> simp [h]
  have hH_nz : ∀ i j, H₀ i j ≠ 0 ↔ ResetGeom.torusAdj L i j := fun i j => by
    rw [hH_eq]; simp only [Matrix.neg_apply, ResetGeom.torusAdjMat]
    by_cases h : ResetGeom.torusAdj L i j <;> simp [h]
  have hdeg_row : ∀ i, (Finset.univ.filter fun j => H₀ i j ≠ 0).card ≤ 6 := fun i => by
    have hsub : (Finset.univ.filter fun j => H₀ i j ≠ 0) ⊆ Finset.univ.image (ResetGeom.torusStep L i) := by
      intro j hj; have hadj := (hH_nz i j).1 (Finset.mem_filter.1 hj).2; obtain ⟨k, rfl⟩ := (ResetGeom.torusAdj_iff_exists_step hL i j).1 hadj; exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hdeg_col : ∀ j, (Finset.univ.filter fun i => H₀ i j ≠ 0).card ≤ 6 := fun j => by
    have heq : (Finset.univ.filter fun i => H₀ i j ≠ 0) = Finset.univ.filter fun i => H₀ j i ≠ 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hH_nz]; exact ResetGeom.torusAdj_comm L i j
    rw [heq]; exact hdeg_row j
  exact ⟨hH_herm, hH_sym, hH_le1, hH_nz, hdeg_row, hdeg_col⟩

lemma fullOp_eq_negAdj_sub_diag {L : ℕ} [NeZero L] (st : GlobalStageState L) : st.fullOp = (-Operator.torusAdj3D L) - (st.E : ℂ) • 1 - Matrix.diagonal (fun i => -st.physDiag i) := by
  ext i j; simp only [GlobalStageState.fullOp, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h]

lemma fullOp_transpose {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) : st.fullOpᵀ = st.fullOp := by
  rw [fullOp_eq_negAdj_sub_diag, Matrix.transpose_sub, Matrix.transpose_sub,
    (negTorusAdj3D_props L hL).2.1, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.diagonal_transpose]

lemma fullRes_transpose {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) (hL_inv : st.fullRes * st.fullOp = 1) : st.fullResᵀ = st.fullRes := by
  have h1 : st.fullOp * st.fullResᵀ = 1 := by
    have := congrArg Matrix.transpose hL_inv; simpa [Matrix.transpose_mul, fullOp_transpose hL st] using this
  calc st.fullResᵀ = (st.fullRes * st.fullOp) * st.fullResᵀ := by rw [hL_inv, Matrix.one_mul]
    _ = st.fullRes := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

lemma neg_physDiag_im_nonneg {L : ℕ} [NeZero L] (st : GlobalStageState L) (ht : 0 ≤ st.t) (hr : ∀ i ∈ st.activeSet, 0 ≤ (st.site i).rExact.im) (i : Torus3D L) : 0 ≤ (-st.physDiag i).im := by
  unfold GlobalStageState.physDiag
  cases hk : (st.site i).kind
  · have hi : i ∈ st.activeSet := Finset.mem_filter.2 ⟨Finset.mem_univ i, by simp [hk]⟩
    simp only [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, zero_sub, neg_neg]; exact mul_nonneg ht (hr i hi)
  · have hi : i ∈ st.activeSet := Finset.mem_filter.2 ⟨Finset.mem_univ i, by simp [hk]⟩
    simp only [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, zero_sub, neg_neg]; exact mul_nonneg ht (hr i hi)
  · simp

lemma neg_physDiag_im_ge_active {L : ℕ} [NeZero L] (st : GlobalStageState L) {c_r : ℝ} (ht : 0 ≤ st.t) (hr : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im)
    (i : Torus3D L) (hi : i ∈ st.activeSet) : st.t * c_r ≤ (-st.physDiag i).im := by
  have hne : (st.site i).kind ≠ .terminal := (Finset.mem_filter.1 hi).2; unfold GlobalStageState.physDiag
  cases hk : (st.site i).kind
  · simp only [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero, zero_sub, neg_neg]
    exact mul_le_mul_of_nonneg_left (hr i hi) ht
  · simp only [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero, zero_sub, neg_neg]
    exact mul_le_mul_of_nonneg_left (hr i hi) ht
  · exact absurd hk hne

/-- Active-subblock dissipative operator norm bound `‖R_{AA}‖_op ≤ (t c_r)⁻¹` on any `GlobalStageState`. -/
theorem globalStageState_active_opNormLe {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) {c_r : ℝ} (ht : 0 < st.t) (hcr : 0 < c_r)
    (hr : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im) (hR : st.fullOp * st.fullRes = 1) (hL_inv : st.fullRes * st.fullOp = 1) :
    Traces.OpNormLe (Traces.submat st.fullRes st.activeSet st.activeSet) (st.t * c_r)⁻¹ := by
  have hH := (negTorusAdj3D_props L hL).1; have hMR : (-Operator.torusAdj3D L - (st.E : ℂ) • 1 - Matrix.diagonal (fun i => -st.physDiag i)) * st.fullRes = 1 := by rwa [← fullOp_eq_negAdj_sub_diag]
  have hRM : st.fullRes * (-Operator.torusAdj3D L - (st.E : ℂ) • 1 - Matrix.diagonal (fun i => -st.physDiag i)) = 1 := by rwa [← fullOp_eq_negAdj_sub_diag]
  have hct : 0 < st.t * c_r := mul_pos ht hcr
  have hsub := Traces.opNormLe_submat_of_dissipative hH st.E
    (neg_physDiag_im_nonneg st ht.le (fun i hi => hcr.le.trans (hr i hi)))
    hMR hRM st.activeSet st.activeSet hct hct
    (neg_physDiag_im_ge_active st ht.le hr) (neg_physDiag_im_ge_active st ht.le hr)
  simpa [Real.sqrt_mul_self hct.le] using hsub

/-- **Global Stage-State Exponential Active Tail**: wires `ResetGeom.exp_active_tail_bound` directly to `GlobalStageState.fullRes` with `ρ = collapsedDist`. -/
theorem globalStageState_exp_active_tail {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) {c_r : ℝ} (ht : 0 < st.t) (hcr : 0 < c_r) (hct12 : st.t * c_r ≤ 12)
    (hr : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im) (hR : st.fullOp * st.fullRes = 1) (hL_inv : st.fullRes * st.fullOp = 1) (x : Torus3D L) :
    let α : ℝ := st.t * c_r / 24
    Traces.vecNorm (fun i : {k // k ∈ st.activeSet} => (Real.exp (α * ResetGeom.collapsedDist L st.terminalSet x i.1) : ℂ) * st.fullRes i.1 x) ≤
      2 * Traces.vecNorm (fun i : {k // k ∈ st.activeSet} => st.fullRes i.1 x) ∧ (x ∈ st.activeSet → ∀ i ∈ st.activeSet, ‖st.fullRes i x‖ ≤ (2 / (st.t * c_r)) *
        Real.exp (-(α * ResetGeom.collapsedDist L st.terminalSet x i))) := by
  have ⟨hH_herm, _, hH_le1, hH_nz, hdeg_r, hdeg_c⟩ := negTorusAdj3D_props L hL
  have hMR : (-Operator.torusAdj3D L - (st.E : ℂ) • 1 - Matrix.diagonal (fun i => -st.physDiag i)) * st.fullRes = 1 := by rwa [← fullOp_eq_negAdj_sub_diag]
  have hRM : st.fullRes * (-Operator.torusAdj3D L - (st.E : ℂ) • 1 - Matrix.diagonal (fun i => -st.physDiag i)) = 1 := by rwa [← fullOp_eq_negAdj_sub_diag]
  refine ResetGeom.exp_active_tail_bound hH_herm st.E st.activeSet (mul_pos ht hcr) hct12
    (neg_physDiag_im_nonneg st ht.le (fun i hi => hcr.le.trans (hr i hi)))
    (neg_physDiag_im_ge_active st ht.le hr) hMR hRM hdeg_r hdeg_c hH_le1
    (fun i => ResetGeom.collapsedDist L st.terminalSet x i)
    (fun i j hne hi hj => by
      have hadj := (hH_nz i j).1 hne; have hlip := ResetGeom.abs_collapsedDist_sub_le_of_adj hL st.terminalSet x hadj
      have hiT : i ∉ st.terminalSet := by rw [st.terminalSet_eq_compl_activeSet]; exact fun h => Finset.mem_compl.1 h hi
      have hjT : j ∉ st.terminalSet := by rw [st.terminalSet_eq_compl_activeSet]; exact fun h => Finset.mem_compl.1 h hj
      simpa [hiT, hjT] using hlip)
    (fun i j hne hor => by
      have hadj := (hH_nz i j).1 hne; have hlip := ResetGeom.abs_collapsedDist_sub_le_of_adj hL st.terminalSet x hadj
      have horT : i ∈ st.terminalSet ∨ j ∈ st.terminalSet := by
        rw [st.terminalSet_eq_compl_activeSet]; exact hor.imp Finset.mem_compl.2 Finset.mem_compl.2
      simp only [horT, ↓reduceIte] at hlip; exact sub_eq_zero.1 (abs_nonpos_iff.1 hlip))
    x (ResetGeom.collapsedDist_self L st.terminalSet x)

/-- **Global Stage-State Cut-Resolvent Active-Row Comparison**: compares `st.fullRes` against any cut-box resolvent `RHat` built from `st.storedDiag` on a box `S` whose cut edges are active-active, using `stored_prec` (`‖r̂ - r‖ ≤ t^{5000}`). -/
theorem globalStageState_cut_row_diff_le {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) (S : Finset (Torus3D L)) (RHat : Matrix {k // k ∈ S} {k // k ∈ S} ℂ)
    {c_r α d_cut : ℝ} (ht : 0 < st.t) (hcr : 0 < c_r) (hα : 0 ≤ α) (hr : ∀ k ∈ st.activeSet, c_r ≤ (st.site k).rExact.im)
    (hprec : ∀ k ∈ st.activeSet, ‖(st.site k).rStored - (st.site k).rExact‖ ≤ st.t ^ (5000 : ℕ)) (hR : st.fullOp * st.fullRes = 1) (hL_inv : st.fullRes * st.fullOp = 1)
    (hRHat : RHat * Traces.submat ((-Operator.torusAdj3D L) - (st.E : ℂ) • 1 - Matrix.diagonal (fun k => -st.storedDiag k)) S S = 1)
    (hcut_active : ∀ k ∈ S, ∀ j ∉ S, ResetGeom.torusAdj L k j → k ∈ st.activeSet ∧ j ∈ st.activeSet) (i : {k // k ∈ S}) (ρ : {k // k ∈ S} → ℝ)
    (hρ_bdy : ∀ k : {u // u ∈ S}, (∃ j ∉ S, ResetGeom.torusAdj L k.1 j) → d_cut ≤ ρ k) (hdecay : Traces.vecNorm (fun k : {u // u ∈ S ∩ st.activeSet} =>
        (Real.exp (α * ρ ⟨k.1, (Finset.mem_inter.1 k.2).1⟩) : ℂ) * RHat i ⟨k.1, (Finset.mem_inter.1 k.2).1⟩) ≤
      2 * Traces.vecNorm (fun k : {u // u ∈ S ∩ st.activeSet} => RHat i ⟨k.1, (Finset.mem_inter.1 k.2).1⟩)) :
    let RHatExt : Torus3D L → ℂ := fun j => if hj : j ∈ S then RHat i ⟨j, hj⟩ else 0
    Traces.vecNorm (fun j : {u // u ∈ st.activeSet} => RHatExt j.1 - st.fullRes i.1 j.1) ≤ (st.t * c_r)⁻¹ * (st.t ^ (5001 : ℕ) + 12 * Real.exp (-(α * d_cut))) *
        Traces.vecNorm (fun j : {u // u ∈ st.activeSet} => RHatExt j.1) := by
  have ⟨hH_herm, _, hH_le1, hH_nz, hdeg_r, hdeg_c⟩ := negTorusAdj3D_props L hL
  have hMR : (-Operator.torusAdj3D L - (st.E : ℂ) • 1 - Matrix.diagonal (fun k => -st.physDiag k)) * st.fullRes = 1 := by rwa [← fullOp_eq_negAdj_sub_diag]
  have hRM : st.fullRes * (-Operator.torusAdj3D L - (st.E : ℂ) • 1 - Matrix.diagonal (fun k => -st.physDiag k)) = 1 := by rwa [← fullOp_eq_negAdj_sub_diag]
  have hdiag_T : ∀ k ∈ S, k ∉ st.activeSet → -st.physDiag k = -st.storedDiag k := fun k _ hkA => by
    have hkT : (st.site k).kind = .terminal := by by_contra hne; exact hkA (Finset.mem_filter.2 ⟨Finset.mem_univ k, hne⟩)
    simp [GlobalStageState.physDiag, GlobalStageState.storedDiag, hkT]
  have hdiag_A : ∀ k ∈ S, k ∈ st.activeSet → ‖-st.physDiag k - (-st.storedDiag k)‖ ≤ st.t ^ (5001 : ℕ) := fun k _ hkA => by
    have hne : (st.site k).kind ≠ .terminal := (Finset.mem_filter.1 hkA).2
    have heq : -st.physDiag k - (-st.storedDiag k) = -((st.t : ℂ) * ((st.site k).rStored - (st.site k).rExact)) := by
      unfold GlobalStageState.physDiag GlobalStageState.storedDiag
      cases hk : (st.site k).kind
      · ring
      · ring
      · exact absurd hk hne
    rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, show st.t ^ (5001 : ℕ) = st.t * st.t ^ (5000 : ℕ) by rw [pow_succ']]
    exact mul_le_mul_of_nonneg_left (hprec k hkA) ht.le
  exact ResetGeom.cut_resolvent_active_row_diff_le hH_herm st.E st.activeSet S RHat
    (mul_pos ht hcr) (pow_nonneg ht.le 5001)
    (neg_physDiag_im_nonneg st ht.le (fun k hk => hcr.le.trans (hr k hk)))
    (neg_physDiag_im_ge_active st ht.le hr) hMR hRM hRHat
    (fun k hkS j hjS hne => hcut_active k hkS j hjS ((hH_nz k j).1 hne))
    hdiag_T hdiag_A hdeg_r hdeg_c hH_le1 i ρ
    (fun k ⟨j, hjS, hne⟩ => hρ_bdy k ⟨j, hjS, (hH_nz k.1 j).1 hne⟩)
    hα hdecay

/-- **Entering Cut-to-Exact `t^{4900}` Block Transfer**: lifts row-wise `ℓ²` comparison `‖(Ĝ₀ - G₀)_{i, Q}‖₂ ≤ ε_row` across a tested active region `Q` to operator-norm comparison `‖(Ĝ₀ - G₀)_{Q, Q}‖_op ≤ √|Q| · ε_row ≤ t^{4900}`. -/
theorem cut_block_opNorm_t4900 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (G₀ G₀Hat : Matrix Ω Ω ℂ) (Q : Finset Ω) {t ε_row : ℝ} (hε : 0 ≤ ε_row)
    (hrow : ∀ i ∈ Q, Traces.vecNorm (fun j : {u // u ∈ Q} => G₀Hat i j.1 - G₀ i j.1) ≤ ε_row) (hsmall : Real.sqrt (Q.card : ℝ) * ε_row ≤ t ^ (4900 : ℕ)) :
    Traces.OpNormLe (Traces.submat (G₀Hat - G₀) Q Q) (t ^ (4900 : ℕ)) := by
  have hhs : Traces.hsNorm (Traces.submat (G₀Hat - G₀) Q Q) ≤ Real.sqrt (Q.card : ℝ) * ε_row := by
    rw [Traces.hsNorm, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hε)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Q.card)]; unfold Traces.hsNormSq
    calc ∑ i : {u // u ∈ Q}, ∑ j : {u // u ∈ Q}, ‖Traces.submat (G₀Hat - G₀) Q Q i j‖ ^ 2
        = ∑ i : {u // u ∈ Q}, Traces.vecNormSq (fun j : {u // u ∈ Q} => G₀Hat i.1 j.1 - G₀ i.1 j.1) := rfl
      _ ≤ ∑ _i : {u // u ∈ Q}, ε_row ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← Traces.vecNorm_sq]; exact pow_le_pow_left₀ (Traces.vecNorm_nonneg _) (hrow i.1 i.2) 2
      _ = (Q.card : ℝ) * ε_row ^ 2 := by simp
  exact Traces.opNormLe_mono (Traces.opNormLe_hsNorm _) (hhs.trans hsmall)

/-! ### 1B. Woodbury `< t^{4500}` Prefix Transfer & `< t^{1000}` Record Comparison -/

/-- **Concrete Woodbury `t^{4500}` Prefix Resolvent Transfer**: wires `SweepCommit.woodbury_green_transfer_bound` with entering Green difference `≤ 2 t^{4900}` (cut error `t^{4900}` + rational oscillation `t^{6000}`), diagonal edit difference `≤ C_D t^{5000}`, entering norm `≤ C_G / t`, edit norm `≤ B_D`, and divisor bound `K ≤ t^{-100}` to produce: 1. Perturbed divisor exists with `‖M̂⁻¹‖ ≤ 2 K`, 2. Current prefix Green blocks agree to `‖Ĝ - G‖_op ≤ t^{4500}` (including at the first crossing!). -/
theorem woodbury_prefix_t4500_transfer {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (G₀ G₀Hat G GHat : Matrix Ω Ω ℂ) (S : Finset Ω) (D_S D_SHat M_inv : Matrix {i // i ∈ S} {i // i ∈ S} ℂ)
    {t C_G B_D C_D K : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hCG : 1 ≤ C_G) (hBD : 1 ≤ B_D) (hCD : 1 ≤ C_D) (hK0 : 1 ≤ K) (hK_ub : K ≤ t ^ (-100 : ℝ))
    (hG₀ : Traces.OpNormLe G₀ (C_G / t)) (hG₀Hat : Traces.OpNormLe G₀Hat (C_G / t)) (hdG : Traces.OpNormLe (G₀Hat - G₀) (2 * t ^ (4900 : ℕ)))
    (hD : Traces.OpNormLe D_S B_D) (hDHat : Traces.OpNormLe D_SHat B_D) (hdD : Traces.OpNormLe (D_SHat - D_S) (C_D * t ^ (5000 : ℕ)))
    (hres : (1 + G₀ * SweepCommit.embedBlock S D_S) * G = G₀) (hresHat : (1 + G₀Hat * SweepCommit.embedBlock S D_SHat) * GHat = G₀Hat) (hM : (1 + Traces.submat G₀ S S * D_S) * M_inv = 1)
    (hK : Traces.OpNormLe M_inv K) (ht_small : 20 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (198 : ℕ) ≤ 1) : ∃ MHat_inv : Matrix {i // i ∈ S} {i // i ∈ S} ℂ,
      (1 + Traces.submat G₀Hat S S * D_SHat) * MHat_inv = 1 ∧ Traces.OpNormLe MHat_inv (2 * K) ∧ Traces.OpNormLe (GHat - G) (t ^ (4500 : ℕ)) := by
  have hK_nat : K ≤ (t ^ (100 : ℕ))⁻¹ := by
    rwa [show t ^ (-100 : ℝ) = (t ^ (100 : ℕ))⁻¹ by
      rw [show (-100 : ℝ) = -((100 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]] at hK_ub
  have hCG_pos : 0 < C_G := by linarith
  have hBD_pos : 0 < B_D := by linarith
  have hCD_pos : 0 < C_D := by linarith
  have hCG3 : 1 ≤ C_G ^ 3 := one_le_pow₀ hCG; have hBD2 : 1 ≤ B_D ^ 2 := one_le_pow₀ hBD; have hpow_le : ∀ {a b : ℕ}, b ≤ a → t ^ a ≤ t ^ b := fun h => pow_le_pow_of_le_one ht0.le ht1 h
  have hcombo : (C_G / t) * (C_D * t ^ (5000 : ℕ)) + (2 * t ^ (4900 : ℕ)) * B_D ≤
      3 * C_G * B_D * C_D * t ^ (4900 : ℕ) := by
    have h1 : (C_G / t) * (C_D * t ^ (5000 : ℕ)) = C_G * C_D * t ^ (4999 : ℕ) := by rw [show t ^ (5000 : ℕ) = t * t ^ (4999 : ℕ) by rw [pow_succ']]; field_simp [ht0.ne']
    have h2 : C_G * C_D * t ^ (4999 : ℕ) ≤ C_G * B_D * C_D * t ^ (4900 : ℕ) :=
      calc C_G * C_D * t ^ (4999 : ℕ)
          ≤ (C_G * C_D * B_D) * t ^ (4900 : ℕ) := mul_le_mul (le_mul_of_one_le_right (by positivity) hBD) (hpow_le (by omega)) (pow_nonneg ht0.le _) (by positivity)
        _ = C_G * B_D * C_D * t ^ (4900 : ℕ) := by ring
    have h3 : (2 * t ^ (4900 : ℕ)) * B_D ≤ 2 * C_G * B_D * C_D * t ^ (4900 : ℕ) :=
      calc (2 * t ^ (4900 : ℕ)) * B_D
          = (2 * B_D * t ^ (4900 : ℕ)) * 1 := by ring
        _ ≤ (2 * B_D * t ^ (4900 : ℕ)) * (C_G * C_D) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hCG hCD) (by positivity)
        _ = 2 * C_G * B_D * C_D * t ^ (4900 : ℕ) := by ring
    linarith
  have hsmall : K * ((C_G / t) * (C_D * t ^ (5000 : ℕ)) + (2 * t ^ (4900 : ℕ)) * B_D) ≤ 1 / 2 := by
    have h1 : K * (3 * C_G * B_D * C_D * t ^ (4900 : ℕ)) ≤ 3 * C_G * B_D * C_D * t ^ (4800 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right hK_nat (by positivity : 0 ≤ 3 * C_G * B_D * C_D * t ^ (4900 : ℕ))
      have hsimp : (t ^ (100 : ℕ))⁻¹ * (3 * C_G * B_D * C_D * t ^ (4900 : ℕ)) =
          3 * C_G * B_D * C_D * t ^ (4800 : ℕ) := by
        rw [show t ^ (4900 : ℕ) = t ^ (100 : ℕ) * t ^ (4800 : ℕ) by rw [← pow_add]]; field_simp [(pow_pos ht0 100).ne']
      linarith
    have h2 : 3 * C_G * B_D * C_D * t ^ (4800 : ℕ) ≤ 1 / 2 := by
      have hge : C_G * B_D * C_D ≤ C_G ^ 3 * B_D ^ 2 * C_D :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (le_self_pow₀ hCG (by omega)) (le_self_pow₀ hBD (by omega)) hBD_pos.le (by positivity))
          hCD_pos.le
      have h3 : 3 * C_G * B_D * C_D * t ^ (4800 : ℕ) ≤ 3 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (198 : ℕ) := mul_le_mul (by linarith) (hpow_le (by omega)) (pow_nonneg ht0.le _) (by positivity); linarith
    exact (mul_le_mul_of_nonneg_left hcombo (by linarith)).trans (h1.trans h2)
  rcases SweepCommit.woodbury_green_transfer_bound G₀ G₀Hat G GHat S D_S D_SHat M_inv
      hG₀ hG₀Hat hdG hD hDHat hdD hres hresHat hM hK hsmall with
    ⟨MHat_inv, hMHat, hMHat_op, hdiff⟩
  refine ⟨MHat_inv, hMHat, hMHat_op, Traces.opNormLe_mono hdiff ?_⟩
  have hK2 : K ^ 2 ≤ (t ^ (200 : ℕ))⁻¹ := by
    have h := pow_le_pow_left₀ (by linarith) hK_nat 2; rwa [inv_pow, ← pow_mul] at h
  have ht100_ne : t ^ (100 : ℕ) ≠ 0 := (pow_pos ht0 100).ne'; have ht200_ne : t ^ (200 : ℕ) ≠ 0 := (pow_pos ht0 200).ne'
  have hCge : 1 ≤ C_G ^ 3 * B_D ^ 2 * C_D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCG3 hBD2) hCD
  have hterm1 : 2 * t ^ (4900 : ℕ) ≤ 2 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (4698 : ℕ) :=
    calc 2 * t ^ (4900 : ℕ)
        = (2 * 1) * t ^ (4900 : ℕ) := by ring
      _ ≤ (2 * (C_G ^ 3 * B_D ^ 2 * C_D)) * t ^ (4698 : ℕ) := mul_le_mul (by linarith) (hpow_le (by omega)) (pow_nonneg ht0.le _) (by positivity)
      _ = 2 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (4698 : ℕ) := by ring
  have hcombo2 : (C_G / t) * (C_D * t ^ (5000 : ℕ)) + 2 * (2 * t ^ (4900 : ℕ)) * B_D ≤
      5 * C_G * B_D * C_D * t ^ (4900 : ℕ) := by
    have h1 : (C_G / t) * (C_D * t ^ (5000 : ℕ)) = C_G * C_D * t ^ (4999 : ℕ) := by rw [show t ^ (5000 : ℕ) = t * t ^ (4999 : ℕ) by rw [pow_succ']]; field_simp [ht0.ne']
    have h2 : C_G * C_D * t ^ (4999 : ℕ) ≤ C_G * B_D * C_D * t ^ (4900 : ℕ) :=
      calc C_G * C_D * t ^ (4999 : ℕ)
          ≤ (C_G * C_D * B_D) * t ^ (4900 : ℕ) := mul_le_mul (le_mul_of_one_le_right (by positivity) hBD) (hpow_le (by omega)) (pow_nonneg ht0.le _) (by positivity)
        _ = C_G * B_D * C_D * t ^ (4900 : ℕ) := by ring
    have h3 : 4 * t ^ (4900 : ℕ) * B_D ≤ 4 * C_G * B_D * C_D * t ^ (4900 : ℕ) :=
      calc 4 * t ^ (4900 : ℕ) * B_D
          = (4 * B_D * t ^ (4900 : ℕ)) * 1 := by ring
        _ ≤ (4 * B_D * t ^ (4900 : ℕ)) * (C_G * C_D) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hCG hCD) (by positivity)
        _ = 4 * C_G * B_D * C_D * t ^ (4900 : ℕ) := by ring
    linarith
  have hterm2 : 2 * K * (C_G / t) * ((C_G / t) * (C_D * t ^ (5000 : ℕ)) + 2 * (2 * t ^ (4900 : ℕ)) * B_D) ≤
      10 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (4698 : ℕ) := by
    calc 2 * K * (C_G / t) * ((C_G / t) * (C_D * t ^ (5000 : ℕ)) + 2 * (2 * t ^ (4900 : ℕ)) * B_D)
        ≤ 2 * (t ^ (100 : ℕ))⁻¹ * (C_G / t) * (5 * C_G * B_D * C_D * t ^ (4900 : ℕ)) := by
          refine mul_le_mul ?_ hcombo2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_nat (by norm_num)) (by positivity)
      _ = 10 * C_G ^ 2 * B_D * C_D * t ^ (4799 : ℕ) := by
          rw [show t ^ (4900 : ℕ) = t ^ (100 : ℕ) * t * t ^ (4799 : ℕ) by rw [← pow_succ, ← pow_add]]; field_simp [ht100_ne, ht0.ne']; ring
      _ ≤ 10 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (4698 : ℕ) := by
          have hcg : C_G ^ 2 * B_D ≤ C_G ^ 3 * B_D ^ 2 := mul_le_mul (pow_le_pow_right₀ hCG (by omega)) (le_self_pow₀ hBD (by omega)) hBD_pos.le (by positivity)
          have hcoef : 10 * C_G ^ 2 * B_D * C_D ≤ 10 * C_G ^ 3 * B_D ^ 2 * C_D := by have := mul_le_mul_of_nonneg_right hcg hCD_pos.le; linarith
          exact mul_le_mul hcoef (hpow_le (by omega)) (pow_nonneg ht0.le _) (by positivity)
  have hterm3 : 2 * K ^ 2 * (C_G / t) ^ 2 * B_D * ((C_G / t) * (C_D * t ^ (5000 : ℕ)) + (2 * t ^ (4900 : ℕ)) * B_D) ≤
      6 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (4698 : ℕ) := by
    calc 2 * K ^ 2 * (C_G / t) ^ 2 * B_D * ((C_G / t) * (C_D * t ^ (5000 : ℕ)) + (2 * t ^ (4900 : ℕ)) * B_D)
        ≤ 2 * (t ^ (200 : ℕ))⁻¹ * (C_G / t) ^ 2 * B_D * (3 * C_G * B_D * C_D * t ^ (4900 : ℕ)) := by
          refine mul_le_mul ?_ hcombo (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK2 (by norm_num)) (by positivity)) hBD_pos.le
      _ = 6 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (4698 : ℕ) := by
          rw [show t ^ (4900 : ℕ) = t ^ (200 : ℕ) * t ^ (2 : ℕ) * t ^ (4698 : ℕ) by rw [← pow_add, ← pow_add]]; field_simp [ht200_ne, ht0.ne']; ring
  have hpow_split : t ^ (4698 : ℕ) = t ^ (198 : ℕ) * t ^ (4500 : ℕ) := by rw [← pow_add]
  have hsum : 2 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (4698 : ℕ) +
      10 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (4698 : ℕ) +
      6 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (4698 : ℕ) ≤
      (20 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (198 : ℕ)) * t ^ (4500 : ℕ) := by
    rw [hpow_split]; have hnn : 0 ≤ C_G ^ 3 * B_D ^ 2 * C_D * (t ^ (198 : ℕ) * t ^ (4500 : ℕ)) := by positivity
    linarith
  linarith [hterm1, hterm2, hterm3, hsum, mul_le_mul_of_nonneg_right ht_small (pow_nonneg ht0.le 4500)]

private lemma prod_le_M_all {C_Q C_G C_A C_A' C_r' M_U C_spw : ℝ} (hCQ : 1 ≤ C_Q) (hCG : 1 ≤ C_G) (hCA : 1 ≤ C_A) (hCA' : 1 ≤ C_A') (hCr' : 1 ≤ C_r') (hMU : 1 ≤ M_U) (hCspw : 1 ≤ C_spw) :
    let M := C_Q * C_G ^ 4 * C_A ^ 5 * C_A' * C_r' * M_U ^ 2 * C_spw
    C_G * C_A * C_A' * C_r' ≤ M ∧ C_G * C_A ^ 2 * C_A' * C_spw ≤ M ∧ C_Q * C_G ^ 4 * C_A ^ 4 * C_A' ≤ M ∧ C_Q * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 ≤ M := by
  intro M; have h1CQ : 1 ≤ C_Q := hCQ; have h1CG4 : 1 ≤ C_G ^ 4 := one_le_pow₀ hCG; have h1CA5 : 1 ≤ C_A ^ 5 := one_le_pow₀ hCA; have h1MU2 : 1 ≤ M_U ^ 2 := one_le_pow₀ hMU
  have hCG_le : C_G ≤ C_G ^ 4 := le_self_pow₀ hCG (by omega); have hCG3_le : C_G ^ 3 ≤ C_G ^ 4 := pow_le_pow_right₀ hCG (by omega); have hCA_le : C_A ≤ C_A ^ 5 := le_self_pow₀ hCA (by omega)
  have hCA2_le : C_A ^ 2 ≤ C_A ^ 5 := pow_le_pow_right₀ hCA (by omega); have hCA3_le : C_A ^ 3 ≤ C_A ^ 5 := pow_le_pow_right₀ hCA (by omega)
  have hCA4_le : C_A ^ 4 ≤ C_A ^ 5 := pow_le_pow_right₀ hCA (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc C_G * C_A * C_A' * C_r'
        = 1 * (C_G * C_A * C_A' * C_r') * 1 * 1 := by ring
      _ ≤ C_Q * (C_G ^ 4 * C_A ^ 5 * C_A' * C_r') * M_U ^ 2 * C_spw := by
          refine mul_le_mul (mul_le_mul (mul_le_mul h1CQ ?_ (by positivity) (by positivity)) h1MU2 zero_le_one (by positivity)) hCspw zero_le_one (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hCG_le hCA_le (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = M := by dsimp only [M]; ring
  · calc C_G * C_A ^ 2 * C_A' * C_spw
        = 1 * (C_G * C_A ^ 2 * C_A') * 1 * 1 * C_spw := by ring
      _ ≤ C_Q * (C_G ^ 4 * C_A ^ 5 * C_A') * C_r' * M_U ^ 2 * C_spw := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul h1CQ ?_ (by positivity) (by positivity)) hCr' zero_le_one (by positivity)) h1MU2 zero_le_one (by positivity)) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hCG_le hCA2_le (by positivity) (by positivity)) (by positivity)
      _ = M := by dsimp only [M]; ring
  · calc C_Q * C_G ^ 4 * C_A ^ 4 * C_A'
        = (C_Q * C_G ^ 4 * C_A ^ 4 * C_A') * 1 * 1 * 1 := by ring
      _ ≤ (C_Q * C_G ^ 4 * C_A ^ 5 * C_A') * C_r' * M_U ^ 2 * C_spw := by
          refine mul_le_mul (mul_le_mul (mul_le_mul ?_ hCr' zero_le_one (by positivity)) h1MU2 zero_le_one (by positivity)) hCspw zero_le_one (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCA4_le (by positivity)) (by positivity)
      _ = M := rfl
  · calc C_Q * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2
        = (C_Q * (C_G ^ 3 * C_A ^ 3) * C_A' * C_r' * M_U ^ 2) * 1 := by ring
      _ ≤ (C_Q * (C_G ^ 4 * C_A ^ 5) * C_A' * C_r' * M_U ^ 2) * C_spw := by
          refine mul_le_mul ?_ hCspw zero_le_one (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul hCG3_le hCA3_le (by positivity) (by positivity)) (by positivity))
            (by positivity)) (by positivity)) (by positivity)
      _ = M := by dsimp only [M]; ring

private lemma stored_exact_U_and_F_pt {Q : Type*} [Fintype Q] [DecidableEq Q] (G GHat : Matrix Q Q ℂ) (r rHat A AHat U UHat : Q → ℂ) {t C_G C_A C_r' C_A' : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hCG : 1 ≤ C_G) (hCA : 1 ≤ C_A) (hCr' : 1 ≤ C_r') (hCA' : 1 ≤ C_A') (hG_bd : ∀ i j, ‖G i j‖ ≤ C_G / t) (hGHat_bd : ∀ i j, ‖GHat i j‖ ≤ C_G / t)
    (hG_diff : Traces.OpNormLe (GHat - G) (t ^ (4500 : ℕ))) (hA_bd : ∀ i, ‖A i‖ ≤ C_A) (hAHat_bd : ∀ i, ‖AHat i‖ ≤ C_A) (hA_diff : ∀ i, ‖AHat i - A i‖ ≤ C_A' * t ^ (5000 : ℕ))
    (hr_diff : ∀ i, ‖rHat i - r i‖ ≤ C_r' * t ^ (5000 : ℕ)) (hU_def : ∀ i, ‖UHat i - U i‖ ≤ ‖AHat i * GHat i i - A i * G i i‖ + ‖rHat i - r i‖) :
    (∀ i : Q, ‖UHat i - U i‖ ≤ 3 * C_G * C_A * C_A' * C_r' * t ^ (4499 : ℕ)) ∧ (∀ i j : Q, |t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2 - t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2| ≤
      6 * C_G ^ 2 * C_A ^ 2 * C_A' * t ^ (4498 : ℕ)) := by
  have hpow : ∀ {a b : ℕ}, b ≤ a → t ^ a ≤ t ^ b := fun h => pow_le_pow_of_le_one ht0.le ht1 h
  have hent : ∀ i j : Q, ‖GHat i j - G i j‖ ≤ t ^ (4500 : ℕ) := fun i j => by simpa [Matrix.sub_apply] using entry_norm_le_opNorm hG_diff i j
  constructor
  · intro i
    have hAG : ‖AHat i * GHat i i - A i * G i i‖ ≤
        C_A * t ^ (4500 : ℕ) + C_A' * C_G * t ^ (4999 : ℕ) := by
      rw [show AHat i * GHat i i - A i * G i i = AHat i * (GHat i i - G i i) + (AHat i - A i) * G i i by ring]
      have h1 : ‖AHat i * (GHat i i - G i i)‖ ≤ C_A * t ^ (4500 : ℕ) := by rw [norm_mul]; exact mul_le_mul (hAHat_bd i) (hent i i) (norm_nonneg _) (by linarith)
      have h2 : ‖(AHat i - A i) * G i i‖ ≤ C_A' * C_G * t ^ (4999 : ℕ) := by
        rw [norm_mul]
        calc ‖AHat i - A i‖ * ‖G i i‖ ≤ (C_A' * t ^ (5000 : ℕ)) * (C_G / t) :=
              mul_le_mul (hA_diff i) (hG_bd i i) (norm_nonneg _) (by positivity)
          _ = C_A' * C_G * t ^ (4999 : ℕ) := by rw [show t ^ (5000 : ℕ) = t * t ^ (4999 : ℕ) by rw [pow_succ']]; field_simp [ht0.ne']
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have h1 : C_A * t ^ (4500 : ℕ) ≤ C_G * C_A * C_A' * C_r' * t ^ (4499 : ℕ) :=
      mul_le_mul
        (calc C_A = C_A * 1 := (mul_one _).symm
          _ ≤ C_A * (C_G * C_A' * C_r') := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCG hCA') hCr') (by positivity)
          _ = C_G * C_A * C_A' * C_r' := by ring)
        (hpow (by omega)) (pow_nonneg ht0.le _) (by positivity)
    have h2 : C_A' * C_G * t ^ (4999 : ℕ) ≤ C_G * C_A * C_A' * C_r' * t ^ (4499 : ℕ) :=
      mul_le_mul
        (calc C_A' * C_G = (C_A' * C_G) * 1 := (mul_one _).symm
          _ ≤ (C_A' * C_G) * (C_A * C_r') := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hCA hCr') (by positivity)
          _ = C_G * C_A * C_A' * C_r' := by ring)
        (hpow (by omega)) (pow_nonneg ht0.le _) (by positivity)
    have h3 : C_r' * t ^ (5000 : ℕ) ≤ C_G * C_A * C_A' * C_r' * t ^ (4499 : ℕ) :=
      mul_le_mul
        (calc C_r' = 1 * C_r' := (one_mul _).symm
          _ ≤ (C_G * C_A * C_A') * C_r' := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCG hCA) hCA') (by positivity))
        (hpow (by omega)) (pow_nonneg ht0.le _) (by positivity)
    linarith [hU_def i, hAG, hr_diff i]
  · intro i j
    rw [show t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2 - t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2 =
        t * (‖AHat i‖ - ‖A i‖) * ‖AHat j‖ * ‖GHat i j‖ ^ 2 +
        t * ‖A i‖ * (‖AHat j‖ - ‖A j‖) * ‖GHat i j‖ ^ 2 +
        t * ‖A i‖ * ‖A j‖ * ((‖GHat i j‖ - ‖G i j‖) * (‖GHat i j‖ + ‖G i j‖)) by ring]
    have hdAi : |‖AHat i‖ - ‖A i‖| ≤ C_A' * t ^ (5000 : ℕ) := (abs_norm_sub_norm_le _ _).trans (hA_diff i)
    have hdAj : |‖AHat j‖ - ‖A j‖| ≤ C_A' * t ^ (5000 : ℕ) := (abs_norm_sub_norm_le _ _).trans (hA_diff j)
    have hdG : |‖GHat i j‖ - ‖G i j‖| ≤ t ^ (4500 : ℕ) := (abs_norm_sub_norm_le _ _).trans (hent i j)
    have hGsq : ‖GHat i j‖ ^ 2 ≤ C_G ^ 2 / t ^ 2 := by have h := pow_le_pow_left₀ (norm_nonneg _) (hGHat_bd i j) 2; rwa [div_pow] at h
    have hb1 : |t * (‖AHat i‖ - ‖A i‖) * ‖AHat j‖ * ‖GHat i j‖ ^ 2| ≤ C_G ^ 2 * C_A * C_A' * t ^ (4999 : ℕ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg (norm_nonneg (AHat j)), abs_of_nonneg (sq_nonneg ‖GHat i j‖)]
      calc t * |‖AHat i‖ - ‖A i‖| * ‖AHat j‖ * ‖GHat i j‖ ^ 2
          ≤ t * (C_A' * t ^ (5000 : ℕ)) * C_A * (C_G ^ 2 / t ^ 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hdAi ht0.le) (hAHat_bd j) (norm_nonneg _) (by positivity)) hGsq (sq_nonneg _) (by positivity)
        _ = C_G ^ 2 * C_A * C_A' * t ^ (4999 : ℕ) := by rw [show t ^ (5000 : ℕ) = t * t ^ (4999 : ℕ) by rw [pow_succ']]; field_simp [ht0.ne']
    have hb2 : |t * ‖A i‖ * (‖AHat j‖ - ‖A j‖) * ‖GHat i j‖ ^ 2| ≤ C_G ^ 2 * C_A * C_A' * t ^ (4999 : ℕ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg (norm_nonneg (A i)), abs_of_nonneg (sq_nonneg ‖GHat i j‖)]
      calc t * ‖A i‖ * |‖AHat j‖ - ‖A j‖| * ‖GHat i j‖ ^ 2
          ≤ t * C_A * (C_A' * t ^ (5000 : ℕ)) * (C_G ^ 2 / t ^ 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hA_bd i) ht0.le) hdAj (abs_nonneg _) (by positivity)) hGsq (sq_nonneg _) (by positivity)
        _ = C_G ^ 2 * C_A * C_A' * t ^ (4999 : ℕ) := by rw [show t ^ (5000 : ℕ) = t * t ^ (4999 : ℕ) by rw [pow_succ']]; field_simp [ht0.ne']
    have hb3 : |t * ‖A i‖ * ‖A j‖ * ((‖GHat i j‖ - ‖G i j‖) * (‖GHat i j‖ + ‖G i j‖))| ≤ 2 * C_G * C_A ^ 2 * t ^ (4500 : ℕ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg (norm_nonneg (A i)), abs_of_nonneg (norm_nonneg (A j)), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hGsum : ‖GHat i j‖ + ‖G i j‖ ≤ 2 * C_G / t := by linarith [hGHat_bd i j, hG_bd i j, show 2 * C_G / t = C_G / t + C_G / t by ring]
      calc t * ‖A i‖ * ‖A j‖ * (|‖GHat i j‖ - ‖G i j‖| * (‖GHat i j‖ + ‖G i j‖))
          ≤ t * C_A * C_A * (t ^ (4500 : ℕ) * (2 * C_G / t)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hA_bd i) ht0.le) (hA_bd j) (norm_nonneg _) (by positivity))
              (mul_le_mul hdG hGsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))
              (by positivity) (by positivity)
        _ = 2 * C_G * C_A ^ 2 * t ^ (4500 : ℕ) := by field_simp [ht0.ne']
    have h12 : C_G ^ 2 * C_A * C_A' * t ^ (4999 : ℕ) ≤ C_G ^ 2 * C_A ^ 2 * C_A' * t ^ (4498 : ℕ) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_self_pow₀ hCA (by omega)) (by positivity)) (by positivity))
        (hpow (by omega)) (pow_nonneg ht0.le _) (by positivity)
    have h3' : 2 * C_G * C_A ^ 2 * t ^ (4500 : ℕ) ≤ 2 * C_G ^ 2 * C_A ^ 2 * C_A' * t ^ (4498 : ℕ) :=
      mul_le_mul
        (calc 2 * C_G * C_A ^ 2 = (2 * C_G * C_A ^ 2) * 1 := (mul_one _).symm
          _ ≤ (2 * C_G ^ 2 * C_A ^ 2) * C_A' :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_self_pow₀ hCG (by omega)) (by norm_num)) (by positivity)) hCA' zero_le_one (by positivity))
        (hpow (by omega)) (pow_nonneg ht0.le _) (by positivity)
    have hpos : 0 ≤ C_G ^ 2 * C_A ^ 2 * C_A' * t ^ (4498 : ℕ) := by positivity
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

/-- **Concrete `< t^{1000}` Stored ↔ Exact Record Transfer**: from `‖Ĝ - G‖_op ≤ t^{4500}` on a tested box `Q` (`|Q| ≤ C_Q t^{-20}`), `‖r̂ - r‖ ≤ C_r' t^{5000}`, and `‖Â - A‖ ≤ C_A' t^{5000}`, proves quantitative `< t^{1000}` comparison errors for lag `U`, weighted off-diagonal spatial `W`, physical fourth sum `H_i`, and weighted defect `S_i`. -/
theorem stored_exact_record_transfer_t1000 {Q : Type*} [Fintype Q] [DecidableEq Q] (G GHat : Matrix Q Q ℂ) (r rHat A AHat U UHat : Q → ℂ) {t C_G C_A C_r' C_A' M_U C_Q C_spw : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hCG : 1 ≤ C_G) (hCA : 1 ≤ C_A) (hCr' : 1 ≤ C_r') (hCA' : 1 ≤ C_A') (hMU : 1 ≤ M_U) (hCQ : 1 ≤ C_Q) (hCspw : 1 ≤ C_spw)
    (hQcard : (Fintype.card Q : ℝ) ≤ C_Q * t ^ (-20 : ℝ)) (hG_bd : ∀ i j, ‖G i j‖ ≤ C_G / t) (hGHat_bd : ∀ i j, ‖GHat i j‖ ≤ C_G / t) (hG_diff : Traces.OpNormLe (GHat - G) (t ^ (4500 : ℕ)))
    (hA_bd : ∀ i, ‖A i‖ ≤ C_A) (hAHat_bd : ∀ i, ‖AHat i‖ ≤ C_A) (hA_diff : ∀ i, ‖AHat i - A i‖ ≤ C_A' * t ^ (5000 : ℕ)) (hr_diff : ∀ i, ‖rHat i - r i‖ ≤ C_r' * t ^ (5000 : ℕ))
    (hU_def : ∀ i, ‖UHat i - U i‖ ≤ ‖AHat i * GHat i i - A i * G i i‖ + ‖rHat i - r i‖) (hU_bd : ∀ i, ‖U i‖ ≤ M_U) (hUHat_bd : ∀ i, ‖UHat i‖ ≤ M_U)
    (hA_lo : ∀ i, 1 / C_A ≤ ‖A i‖) (hAHat_lo : ∀ i, 1 / C_A ≤ ‖AHat i‖) (ht_small : 100 * C_Q * C_G ^ 4 * C_A ^ 5 * C_A' * C_r' * M_U ^ 2 * C_spw * t ^ (3000 : ℕ) < 1) :
    (∀ i : Q, |‖UHat i‖ - ‖U i‖| < t ^ (1000 : ℕ)) ∧ (∀ (i j : Q) (w : ℝ), 0 ≤ w → w ≤ C_spw * t ^ (-5 : ℝ) →
      w * |Real.sqrt ‖AHat i‖ * ‖GHat i j‖ * Real.sqrt ‖AHat j‖ - Real.sqrt ‖A i‖ * ‖G i j‖ * Real.sqrt ‖A j‖| < t ^ (1000 : ℕ)) ∧ (∀ i : Q,
      |(∑ j : Q, if j = i then (0 : ℝ) else (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2) ^ 2) - (∑ j : Q, if j = i then (0 : ℝ) else (t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) ^ 2)| < t ^ (1000 : ℕ)) ∧
    (∀ i : Q, |(∑ j : Q, if j = i then (0 : ℝ) else (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2) * ‖UHat j‖ ^ 2) -
       (∑ j : Q, if j = i then (0 : ℝ) else (t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) * ‖U j‖ ^ 2)| < t ^ (1000 : ℕ)) := by
  have hpow : ∀ {a b : ℕ}, b ≤ a → t ^ a ≤ t ^ b := fun h => pow_le_pow_of_le_one ht0.le ht1 h
  have hent : ∀ i j : Q, ‖GHat i j - G i j‖ ≤ t ^ (4500 : ℕ) := fun i j => by simpa [Matrix.sub_apply] using entry_norm_le_opNorm hG_diff i j
  obtain ⟨hU_pt, hF_pt⟩ := stored_exact_U_and_F_pt G GHat r rHat A AHat U UHat ht0 ht1 hCG hCA hCr' hCA' hG_bd hGHat_bd hG_diff hA_bd hAHat_bd hA_diff hr_diff hU_def
  obtain ⟨hM1, hM2, hM3, hM4⟩ := prod_le_M_all hCQ hCG hCA hCA' hCr' hMU hCspw
  have hF_bd : ∀ i j : Q, t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2 ≤ C_G ^ 2 * C_A ^ 2 / t := fun i j => by
    have hGsq : ‖G i j‖ ^ 2 ≤ C_G ^ 2 / t ^ 2 := by have h := pow_le_pow_left₀ (norm_nonneg _) (hG_bd i j) 2; rwa [div_pow] at h
    calc t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2 ≤ t * C_A * C_A * (C_G ^ 2 / t ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hA_bd i) ht0.le) (hA_bd j) (norm_nonneg _) (by positivity)) hGsq (sq_nonneg _) (by positivity)
      _ = C_G ^ 2 * C_A ^ 2 / t := by field_simp [ht0.ne']
  have hFHat_bd : ∀ i j : Q, t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2 ≤ C_G ^ 2 * C_A ^ 2 / t := fun i j => by
    have hGsq : ‖GHat i j‖ ^ 2 ≤ C_G ^ 2 / t ^ 2 := by have h := pow_le_pow_left₀ (norm_nonneg _) (hGHat_bd i j) 2; rwa [div_pow] at h
    calc t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2 ≤ t * C_A * C_A * (C_G ^ 2 / t ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hAHat_bd i) ht0.le) (hAHat_bd j) (norm_nonneg _) (by positivity)) hGsq (sq_nonneg _) (by positivity)
      _ = C_G ^ 2 * C_A ^ 2 / t := by field_simp [ht0.ne']
  have hQ_nat : (Fintype.card Q : ℝ) ≤ C_Q * (t ^ (20 : ℕ))⁻¹ := by
    rwa [show t ^ (-20 : ℝ) = (t ^ (20 : ℕ))⁻¹ by
      rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]] at hQcard
  have hsmall_pow : ∀ {M : ℝ} {e : ℕ}, 4000 ≤ e →
      M ≤ 100 * C_Q * C_G ^ 4 * C_A ^ 5 * C_A' * C_r' * M_U ^ 2 * C_spw →
      M * t ^ e < t ^ (1000 : ℕ) := fun {M} {e} he hM => by
    have hp : t ^ e ≤ t ^ (3000 : ℕ) * t ^ (1000 : ℕ) := by rw [← pow_add]; exact hpow (by omega)
    calc M * t ^ e ≤ (100 * C_Q * C_G ^ 4 * C_A ^ 5 * C_A' * C_r' * M_U ^ 2 * C_spw) * (t ^ (3000 : ℕ) * t ^ (1000 : ℕ)) :=
          mul_le_mul hM hp (pow_nonneg ht0.le _) (by positivity)
      _ = (100 * C_Q * C_G ^ 4 * C_A ^ 5 * C_A' * C_r' * M_U ^ 2 * C_spw * t ^ (3000 : ℕ)) * t ^ (1000 : ℕ) := by ring
      _ < 1 * t ^ (1000 : ℕ) := mul_lt_mul_of_pos_right ht_small (pow_pos ht0 1000)
      _ = t ^ (1000 : ℕ) := one_mul _
  have hM_nn : 0 ≤ C_Q * C_G ^ 4 * C_A ^ 5 * C_A' * C_r' * M_U ^ 2 * C_spw := by positivity
  refine ⟨fun i => ((abs_norm_sub_norm_le _ _).trans (hU_pt i)).trans_lt (hsmall_pow (by omega) (by linarith)), fun i j w hw0 hw_ub => ?_, fun i => ?_, fun i => ?_⟩
  · -- 2. Weighted spatial off-diagonal `W` transfer
    have hsq_diff : ∀ k : Q, |Real.sqrt ‖AHat k‖ - Real.sqrt ‖A k‖| ≤ C_A * C_A' * t ^ (5000 : ℕ) := fun k => by
      have hsum_ge : 1 / C_A ≤ Real.sqrt ‖AHat k‖ + Real.sqrt ‖A k‖ := by
        have h1 := Real.sqrt_le_sqrt (hAHat_lo k); have h2 := Real.sqrt_le_sqrt (hA_lo k); have hle1 : 1 / C_A ≤ 1 := (div_le_one (by linarith)).2 hCA; have hpos_inv : 0 ≤ 1 / C_A := by positivity
        have h3 : 1 / C_A ≤ Real.sqrt (1 / C_A) := by
          calc 1 / C_A = Real.sqrt ((1 / C_A) ^ 2) := (Real.sqrt_sq hpos_inv).symm
            _ ≤ Real.sqrt (1 / C_A) := Real.sqrt_le_sqrt (by nlinarith)
        linarith [Real.sqrt_nonneg ‖A k‖]
      have hmul : (Real.sqrt ‖AHat k‖ + Real.sqrt ‖A k‖) * |Real.sqrt ‖AHat k‖ - Real.sqrt ‖A k‖| = |‖AHat k‖ - ‖A k‖| := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul,
          show (Real.sqrt ‖AHat k‖ + Real.sqrt ‖A k‖) * (Real.sqrt ‖AHat k‖ - Real.sqrt ‖A k‖) = Real.sqrt ‖AHat k‖ ^ 2 - Real.sqrt ‖A k‖ ^ 2 by ring,
          Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
      have hstep : (1 / C_A) * |Real.sqrt ‖AHat k‖ - Real.sqrt ‖A k‖| ≤ C_A' * t ^ (5000 : ℕ) :=
        (mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg _)).trans (hmul.le.trans ((abs_norm_sub_norm_le _ _).trans (hA_diff k)))
      have := mul_le_mul_of_nonneg_left hstep (by linarith : 0 ≤ C_A); rw [← mul_assoc, mul_one_div_cancel (by linarith : C_A ≠ 0), one_mul] at this; linarith
    have hsqA : ∀ k : Q, Real.sqrt ‖A k‖ ≤ C_A := fun k => (Real.sqrt_le_sqrt (hA_bd k)).trans ((Real.sqrt_le_sqrt (by nlinarith : C_A ≤ C_A ^ 2)).trans (by rw [Real.sqrt_sq (by linarith)]))
    have hsqAHat : ∀ k : Q, Real.sqrt ‖AHat k‖ ≤ C_A := fun k => (Real.sqrt_le_sqrt (hAHat_bd k)).trans ((Real.sqrt_le_sqrt (by nlinarith : C_A ≤ C_A ^ 2)).trans (by rw [Real.sqrt_sq (by linarith)]))
    have hW_diff : |Real.sqrt ‖AHat i‖ * ‖GHat i j‖ * Real.sqrt ‖AHat j‖ -
        Real.sqrt ‖A i‖ * ‖G i j‖ * Real.sqrt ‖A j‖| ≤ 3 * C_G * C_A ^ 2 * C_A' * t ^ (4500 : ℕ) := by
      rw [show Real.sqrt ‖AHat i‖ * ‖GHat i j‖ * Real.sqrt ‖AHat j‖ -
          Real.sqrt ‖A i‖ * ‖G i j‖ * Real.sqrt ‖A j‖ =
          (Real.sqrt ‖AHat i‖ - Real.sqrt ‖A i‖) * ‖GHat i j‖ * Real.sqrt ‖AHat j‖ +
          Real.sqrt ‖A i‖ * (‖GHat i j‖ - ‖G i j‖) * Real.sqrt ‖AHat j‖ +
          Real.sqrt ‖A i‖ * ‖G i j‖ * (Real.sqrt ‖AHat j‖ - Real.sqrt ‖A j‖) by ring]
      have hd1 : |(Real.sqrt ‖AHat i‖ - Real.sqrt ‖A i‖) * ‖GHat i j‖ * Real.sqrt ‖AHat j‖| ≤ C_G * C_A ^ 2 * C_A' * t ^ (4999 : ℕ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        calc |Real.sqrt ‖AHat i‖ - Real.sqrt ‖A i‖| * ‖GHat i j‖ * Real.sqrt ‖AHat j‖
            ≤ (C_A * C_A' * t ^ (5000 : ℕ)) * (C_G / t) * C_A := mul_le_mul (mul_le_mul (hsq_diff i) (hGHat_bd i j) (norm_nonneg _) (by positivity)) (hsqAHat j) (Real.sqrt_nonneg _) (by positivity)
          _ = C_G * C_A ^ 2 * C_A' * t ^ (4999 : ℕ) := by rw [show t ^ (5000 : ℕ) = t * t ^ (4999 : ℕ) by rw [pow_succ']]; field_simp [ht0.ne']
      have hd2 : |Real.sqrt ‖A i‖ * (‖GHat i j‖ - ‖G i j‖) * Real.sqrt ‖AHat j‖| ≤ C_A ^ 2 * t ^ (4500 : ℕ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt ‖A i‖ * |‖GHat i j‖ - ‖G i j‖| * Real.sqrt ‖AHat j‖
            ≤ C_A * t ^ (4500 : ℕ) * C_A :=
              mul_le_mul (mul_le_mul (hsqA i) ((abs_norm_sub_norm_le _ _).trans (hent i j)) (abs_nonneg _) (by positivity)) (hsqAHat j) (Real.sqrt_nonneg _) (by positivity)
          _ = C_A ^ 2 * t ^ (4500 : ℕ) := by ring
      have hd3 : |Real.sqrt ‖A i‖ * ‖G i j‖ * (Real.sqrt ‖AHat j‖ - Real.sqrt ‖A j‖)| ≤ C_G * C_A ^ 2 * C_A' * t ^ (4999 : ℕ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)]
        calc Real.sqrt ‖A i‖ * ‖G i j‖ * |Real.sqrt ‖AHat j‖ - Real.sqrt ‖A j‖|
            ≤ C_A * (C_G / t) * (C_A * C_A' * t ^ (5000 : ℕ)) := mul_le_mul (mul_le_mul (hsqA i) (hG_bd i j) (norm_nonneg _) (by positivity)) (hsq_diff j) (abs_nonneg _) (by positivity)
          _ = C_G * C_A ^ 2 * C_A' * t ^ (4999 : ℕ) := by rw [show t ^ (5000 : ℕ) = t * t ^ (4999 : ℕ) by rw [pow_succ']]; field_simp [ht0.ne']
      have h13 : C_G * C_A ^ 2 * C_A' * t ^ (4999 : ℕ) ≤ C_G * C_A ^ 2 * C_A' * t ^ (4500 : ℕ) := mul_le_mul_of_nonneg_left (hpow (by omega)) (by positivity)
      have h2' : C_A ^ 2 * t ^ (4500 : ℕ) ≤ C_G * C_A ^ 2 * C_A' * t ^ (4500 : ℕ) :=
        mul_le_mul_of_nonneg_right
          (calc C_A ^ 2 = C_A ^ 2 * 1 := (mul_one _).symm
            _ ≤ C_A ^ 2 * (C_G * C_A') := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hCG hCA') (sq_nonneg _)
            _ = C_G * C_A ^ 2 * C_A' := by ring)
          (pow_nonneg ht0.le _)
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
    have hw_nat : w ≤ C_spw * (t ^ (5 : ℕ))⁻¹ := by
      rwa [show t ^ (-5 : ℝ) = (t ^ (5 : ℕ))⁻¹ by
        rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]] at hw_ub
    have hprod : w * |Real.sqrt ‖AHat i‖ * ‖GHat i j‖ * Real.sqrt ‖AHat j‖ -
        Real.sqrt ‖A i‖ * ‖G i j‖ * Real.sqrt ‖A j‖| ≤ 3 * C_G * C_A ^ 2 * C_A' * C_spw * t ^ (4495 : ℕ) :=
      calc w * _ ≤ (C_spw * (t ^ (5 : ℕ))⁻¹) * (3 * C_G * C_A ^ 2 * C_A' * t ^ (4500 : ℕ)) :=
            mul_le_mul hw_nat hW_diff (abs_nonneg _) (by positivity)
        _ = 3 * C_G * C_A ^ 2 * C_A' * C_spw * t ^ (4495 : ℕ) := by
            rw [show t ^ (4500 : ℕ) = t ^ (5 : ℕ) * t ^ (4495 : ℕ) by rw [← pow_add]]; field_simp [(pow_pos ht0 5).ne']
    exact hprod.trans_lt (hsmall_pow (by omega) (by linarith))
  · -- 3. Physical fourth-sum transfer
    rw [← Finset.sum_sub_distrib]
    have hsum_le : |∑ j : Q, ((if j = i then (0 : ℝ) else (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2) ^ 2) -
        (if j = i then (0 : ℝ) else (t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) ^ 2))| ≤
        (Fintype.card Q : ℝ) * (12 * C_G ^ 4 * C_A ^ 4 * C_A' * t ^ (4497 : ℕ)) := by
      have hterm : ∀ j : Q, |(if j = i then (0 : ℝ) else (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2) ^ 2) -
          (if j = i then (0 : ℝ) else (t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) ^ 2)| ≤
          12 * C_G ^ 4 * C_A ^ 4 * C_A' * t ^ (4497 : ℕ) := fun j => by
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, sub_self, abs_zero]; positivity
        · simp only [hji, ↓reduceIte]
          rw [show (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2) ^ 2 - (t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) ^ 2 =
            (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2 - t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) *
            (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2 + t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) by ring,
            abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2 + t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2)]
          calc _ ≤ (6 * C_G ^ 2 * C_A ^ 2 * C_A' * t ^ (4498 : ℕ)) * (2 * C_G ^ 2 * C_A ^ 2 / t) :=
                mul_le_mul (hF_pt i j) ((add_le_add (hFHat_bd i j) (hF_bd i j)).trans_eq (by ring)) (by positivity) (by positivity)
            _ = 12 * C_G ^ 4 * C_A ^ 4 * C_A' * t ^ (4497 : ℕ) := by rw [show t ^ (4498 : ℕ) = t * t ^ (4497 : ℕ) by rw [pow_succ']]; field_simp [ht0.ne']; ring
      calc |∑ j : Q, _| ≤ ∑ j : Q, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Q, (12 * C_G ^ 4 * C_A ^ 4 * C_A' * t ^ (4497 : ℕ)) := Finset.sum_le_sum fun j _ => hterm j
        _ = (Fintype.card Q : ℝ) * (12 * C_G ^ 4 * C_A ^ 4 * C_A' * t ^ (4497 : ℕ)) := by simp
    have hprod : (Fintype.card Q : ℝ) * (12 * C_G ^ 4 * C_A ^ 4 * C_A' * t ^ (4497 : ℕ)) ≤
        12 * C_Q * C_G ^ 4 * C_A ^ 4 * C_A' * t ^ (4477 : ℕ) :=
      calc _ ≤ (C_Q * (t ^ (20 : ℕ))⁻¹) * (12 * C_G ^ 4 * C_A ^ 4 * C_A' * t ^ (4497 : ℕ)) :=
            mul_le_mul_of_nonneg_right hQ_nat (by positivity)
        _ = 12 * C_Q * C_G ^ 4 * C_A ^ 4 * C_A' * t ^ (4477 : ℕ) := by
            rw [show t ^ (4497 : ℕ) = t ^ (20 : ℕ) * t ^ (4477 : ℕ) by rw [← pow_add]]; field_simp [(pow_pos ht0 20).ne']
    exact (hsum_le.trans hprod).trans_lt (hsmall_pow (by omega) (by linarith))
  · -- 4. Weighted defect `S_i` transfer
    rw [← Finset.sum_sub_distrib]
    have hsum_le : |∑ j : Q, ((if j = i then (0 : ℝ) else (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2) * ‖UHat j‖ ^ 2) -
        (if j = i then (0 : ℝ) else (t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) * ‖U j‖ ^ 2))| ≤
        (Fintype.card Q : ℝ) * (12 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4498 : ℕ)) := by
      have hterm : ∀ j : Q, |(if j = i then (0 : ℝ) else (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2) * ‖UHat j‖ ^ 2) -
          (if j = i then (0 : ℝ) else (t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) * ‖U j‖ ^ 2)| ≤
          12 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4498 : ℕ) := fun j => by
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, sub_self, abs_zero]; positivity
        · simp only [hji, ↓reduceIte]
          rw [show (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2) * ‖UHat j‖ ^ 2 -
              (t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) * ‖U j‖ ^ 2 =
              (t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2 - t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) * ‖UHat j‖ ^ 2 +
              (t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) * ((‖UHat j‖ - ‖U j‖) * (‖UHat j‖ + ‖U j‖)) by ring]
          have h1 : |(t * ‖AHat i‖ * ‖AHat j‖ * ‖GHat i j‖ ^ 2 - t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) * ‖UHat j‖ ^ 2| ≤
              6 * C_G ^ 2 * C_A ^ 2 * C_A' * M_U ^ 2 * t ^ (4498 : ℕ) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖UHat j‖)]; exact (mul_le_mul (hF_pt i j) (pow_le_pow_left₀ (norm_nonneg _) (hUHat_bd j) 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
          have h2 : |(t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2) * ((‖UHat j‖ - ‖U j‖) * (‖UHat j‖ + ‖U j‖))| ≤
              6 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U * t ^ (4498 : ℕ) := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t * ‖A i‖ * ‖A j‖ * ‖G i j‖ ^ 2), abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg (UHat j)) (norm_nonneg (U j)))]
            calc _ ≤ (C_G ^ 2 * C_A ^ 2 / t) * ((3 * C_G * C_A * C_A' * C_r' * t ^ (4499 : ℕ)) * (2 * M_U)) :=
                  mul_le_mul (hF_bd i j)
                    (mul_le_mul ((abs_norm_sub_norm_le _ _).trans (hU_pt j)) (by linarith [hUHat_bd j, hU_bd j]) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))
                    (by positivity) (by positivity)
              _ = 6 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U * t ^ (4498 : ℕ) := by rw [show t ^ (4499 : ℕ) = t * t ^ (4498 : ℕ) by rw [pow_succ']]; field_simp [ht0.ne']; ring
          have h1' : 6 * C_G ^ 2 * C_A ^ 2 * C_A' * M_U ^ 2 * t ^ (4498 : ℕ) ≤
              6 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4498 : ℕ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (calc 6 * C_G ^ 2 * C_A ^ 2 * C_A'
                    = 6 * (C_G ^ 2 * C_A ^ 2) * C_A' * 1 := by ring
                  _ ≤ 6 * (C_G ^ 3 * C_A ^ 3) * C_A' * C_r' :=
                      mul_le_mul (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hCG (by omega)) (pow_le_pow_right₀ hCA (by omega)) (sq_nonneg _) (by positivity)) (by norm_num)) (by positivity))
                        hCr' zero_le_one (by positivity)
                  _ = 6 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' := by ring)
                (sq_nonneg M_U))
              (pow_nonneg ht0.le _)
          have h2' : 6 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U * t ^ (4498 : ℕ) ≤
              6 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4498 : ℕ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_self_pow₀ hMU (by omega)) (by positivity))
              (pow_nonneg ht0.le _)
          exact (abs_add_le _ _).trans (by linarith)
      calc |∑ j : Q, _| ≤ ∑ j : Q, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Q, (12 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4498 : ℕ)) := Finset.sum_le_sum fun j _ => hterm j
        _ = (Fintype.card Q : ℝ) * (12 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4498 : ℕ)) := by simp
    have hprod : (Fintype.card Q : ℝ) * (12 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4498 : ℕ)) ≤
        12 * C_Q * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4478 : ℕ) :=
      calc _ ≤ (C_Q * (t ^ (20 : ℕ))⁻¹) * (12 * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4498 : ℕ)) :=
            mul_le_mul_of_nonneg_right hQ_nat (by positivity)
        _ = 12 * C_Q * C_G ^ 3 * C_A ^ 3 * C_A' * C_r' * M_U ^ 2 * t ^ (4478 : ℕ) := by
            rw [show t ^ (4498 : ℕ) = t ^ (20 : ℕ) * t ^ (4478 : ℕ) by rw [← pow_add]]; field_simp [(pow_pos ht0 20).ne']
    exact (hsum_le.trans hprod).trans_lt (hsmall_pow (by omega) (by linarith))

/-- **Operator & Form Record Transfer `< t^{1000}`**: transfers both the cumulative complex-square record `J` (via operator norm) and the cumulative real Dirichlet form record `L` (via local Poincaré/quotient conversion `‖f‖₂² ≤ C_poinc E_loc(f)`) between stored and exact shadow histories with error `< t^{1000}`. -/
theorem stored_exact_JL_transfer_t1000 {Q : Type*} [Fintype Q] [DecidableEq Q] (J JHat : Matrix Q Q ℂ) (L LHat : Matrix Q Q ℂ) (E_loc : (Q → ℂ) → ℝ)
    {t C_poinc : ℝ} (ht0 : 0 < t) (hCp : 0 < C_poinc) (hJ_diff : Traces.OpNormLe (JHat - J) (t ^ (1000 : ℕ) / 2)) (hL_diff : Traces.OpNormLe (LHat - L) (t ^ (1000 : ℕ) / (2 * C_poinc)))
    (hpoinc : ∀ f : Q → ℂ, Traces.vecNormSq f ≤ C_poinc * E_loc f) : (∀ τ : ℝ, Traces.OpNormLe JHat τ → Traces.OpNormLe J (τ + t ^ (1000 : ℕ) / 2)) ∧
    (∀ τ : ℝ, Traces.OpNormLe J τ → Traces.OpNormLe JHat (τ + t ^ (1000 : ℕ) / 2)) ∧ (∀ f : Q → ℂ, |(Traces.cInner f (LHat *ᵥ f)).re - (Traces.cInner f (L *ᵥ f)).re| ≤
      (t ^ (1000 : ℕ) / 2) * E_loc f) := by
  refine ⟨fun τ hJHat => ?_, fun τ hJ => ?_, fun f => ?_⟩
  · have hrew : J = JHat - (JHat - J) := by abel
    rw [hrew]; exact Traces.opNormLe_sub hJHat hJ_diff
  · have hrew : JHat = J + (JHat - J) := by abel
    rw [hrew]; exact Traces.opNormLe_add hJ hJ_diff
  · have hsub : (Traces.cInner f (LHat *ᵥ f)).re - (Traces.cInner f (L *ᵥ f)).re =
        (Traces.cInner f ((LHat - L) *ᵥ f)).re := by
      rw [Matrix.sub_mulVec, Traces.cInner_sub_right, Complex.sub_re]
    rw [hsub]
    calc |(Traces.cInner f ((LHat - L) *ᵥ f)).re|
        ≤ ‖Traces.cInner f ((LHat - L) *ᵥ f)‖ := Complex.abs_re_le_norm _
      _ ≤ Traces.vecNorm f * Traces.vecNorm ((LHat - L) *ᵥ f) := Traces.norm_cInner_le _ _
      _ ≤ Traces.vecNorm f * ((t ^ (1000 : ℕ) / (2 * C_poinc)) * Traces.vecNorm f) := mul_le_mul_of_nonneg_left (hL_diff.2 f) (Traces.vecNorm_nonneg f)
      _ = (t ^ (1000 : ℕ) / (2 * C_poinc)) * Traces.vecNormSq f := by rw [← Traces.vecNorm_sq f]; ring
      _ ≤ (t ^ (1000 : ℕ) / (2 * C_poinc)) * (C_poinc * E_loc f) := mul_le_mul_of_nonneg_left (hpoinc f) (by positivity)
      _ = (t ^ (1000 : ℕ) / 2) * E_loc f := by field_simp [hCp.ne']

/-- **Instantiated Forward/Reverse Sweep Threshold Transfer**: wires the `< t^{1000}` record comparison directly into `SweepCommit.concrete_sweep_threshold_transfer` for the exact allowance table (`τ ∈ {t^s, H t^{k/4}, t^{a_*/2}}`, `S_thr = t^{colorDefectExp P (l+1)}`, and Woodbury divisor `t^{-100}` / `t^{-80}`). -/
theorem sweep_stored_exact_threshold_transfer (P : ScaleParams) (l : ℕ) (hl : l < P.Nc) {t x_ex x_loc τ S_ex S_loc div_ex div_loc : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hτ_ge : 4 * t ^ (1000 : ℕ) ≤ τ) (hS_ge : 10 * t ^ (1000 : ℕ) ≤ t ^ colorDefectExp P (l + 1)) (hdiff_add : |x_ex - x_loc| ≤ t ^ (1000 : ℕ)) (hdiff_S : |S_ex - S_loc| ≤ t ^ (1000 : ℕ))
    (htd : t ^ (P.d_col / 2) ≤ 2 / 5) (hdiv_gap : 2 * t ^ (-80 : ℝ) ≤ t ^ (-100 : ℝ)) (hdiv_fwd : div_loc ≤ t ^ (-100 : ℝ) → div_ex ≤ 2 * div_loc)
    (hdiv_rev : div_ex ≤ t ^ (-80 : ℝ) → div_loc ≤ 2 * div_ex) :
    let S_thr := t ^ colorDefectExp P (l + 1)
    ((x_loc ≤ τ ∧ S_loc ≤ (1 / 2) * S_thr ∧ div_loc ≤ t ^ (-100 : ℝ)) → x_ex ≤ 2 * τ ∧ S_ex ≤ (3 / 5) * S_thr ∧ div_ex ≤ 2 * t ^ (-100 : ℝ)) ∧
    ((x_ex ≤ τ / 4 ∧ S_ex ≤ t ^ (P.d_col / 2) * S_thr ∧ div_ex ≤ t ^ (-80 : ℝ)) → (x_loc ≤ τ ∧ S_loc ≤ (1 / 2) * S_thr ∧ div_loc ≤ t ^ (-100 : ℝ)) ∧
      (x_ex ≤ 2 * τ ∧ S_ex ≤ (3 / 5) * S_thr ∧ div_ex ≤ 2 * t ^ (-100 : ℝ))) := by
  have _ := hl
  exact SweepCommit.concrete_sweep_threshold_transfer ht0 ht1
    (by linarith [pow_nonneg ht0.le 1000]) (Real.rpow_nonneg ht0.le _)
    (by linarith) hdiff_add (by linarith) hdiff_S htd hdiv_gap hdiv_fwd hdiv_rev

/-! ### 1C. Polynomial Energy-Cut Cell Count Bounds for Tile & Reset Layers -/

/-- **Pre-Query Tile Energy-Cut Count & `t^{6000}` Oscillation**: wires `ResetGeom.resolvent_opNorm_oscillation_le` and `ResetGeom.resolvent_opNorm_oscillation_tPow` at `D_exp = 6000` on a padded tile cut box `S` with tested active block `Q ⊆ S`. -/
theorem tile_prequery_cut_count_and_oscillation {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (Q : Finset ι) (K_grid : ℕ) {a b t : ℝ} (ht : 0 < t)
    (hinv : ∀ E ∈ Set.Icc a b, IsUnit (M₀ - (E : ℂ) • 1).det)
    (hbd : ∀ E ∈ Set.Icc a b, ∀ i ∈ Q, ∀ j ∈ Q, ‖((M₀ - (E : ℂ) • 1)⁻¹) i j‖ ≤ (K_grid : ℝ) * (t ^ (6000 : ℕ) / (4 * (max Q.card 1 : ℝ)))) :
    let δ : ℝ := t ^ (6000 : ℕ) / (4 * (max Q.card 1 : ℝ)); let cuts : Finset ℝ := ResetGeom.activeResolventCuts M₀ Q K_grid δ
    cuts.card ≤ 4 * Q.card ^ 2 * (2 * K_grid + 1) * Fintype.card ι ∧ ((∀ E ∈ Set.Icc a b, E ∉ cuts) → ∀ E₁ ∈ Set.Icc a b, ∀ E₂ ∈ Set.Icc a b,
      Traces.OpNormLe (Traces.submat ((M₀ - (E₁ : ℂ) • 1)⁻¹ - (M₀ - (E₂ : ℂ) • 1)⁻¹) Q Q) (t ^ (6000 : ℕ))) := by
  intro δ cuts; have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨?_, fun havoid => ResetGeom.resolvent_opNorm_oscillation_tPow M₀ Q 6000 K_grid ht hinv hbd havoid⟩
  obtain ⟨hDdeg, hAdeg, hBdeg, _⟩ := ResetGeom.resolvent_re_im_rational M₀; unfold cuts ResetGeom.activeResolventCuts
  calc ((Q ×ˢ Q).biUnion _).card
      ≤ ∑ p ∈ Q ×ˢ Q, (ResetGeom.rationalLevelCuts (ResetGeom.resolventReNumPoly M₀ p.1 p.2) (ResetGeom.resolventDenPoly M₀) K_grid δ ∪
          ResetGeom.rationalLevelCuts (ResetGeom.resolventImNumPoly M₀ p.1 p.2) (ResetGeom.resolventDenPoly M₀) K_grid δ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Q ×ˢ Q, (4 * (2 * K_grid + 1) * Fintype.card ι) := Finset.sum_le_sum fun p _ => by
        have h1 := (ResetGeom.card_rationalLevelCuts_le (ResetGeom.resolventReNumPoly M₀ p.1 p.2) (ResetGeom.resolventDenPoly M₀) K_grid δ).trans (Nat.mul_le_mul_left _ (max_le (hAdeg p.1 p.2) hDdeg))
        have h2 := (ResetGeom.card_rationalLevelCuts_le (ResetGeom.resolventImNumPoly M₀ p.1 p.2) (ResetGeom.resolventDenPoly M₀) K_grid δ).trans (Nat.mul_le_mul_left _ (max_le (hBdeg p.1 p.2) hDdeg))
        have hu := Finset.card_union_le
          (ResetGeom.rationalLevelCuts (ResetGeom.resolventReNumPoly M₀ p.1 p.2) (ResetGeom.resolventDenPoly M₀) K_grid δ)
          (ResetGeom.rationalLevelCuts (ResetGeom.resolventImNumPoly M₀ p.1 p.2) (ResetGeom.resolventDenPoly M₀) K_grid δ)
        calc _ ≤ (2 * K_grid + 1) * (2 * Fintype.card ι) + (2 * K_grid + 1) * (2 * Fintype.card ι) :=
              hu.trans (Nat.add_le_add h1 h2)
          _ = 4 * (2 * K_grid + 1) * Fintype.card ι := by ring
    _ = 4 * Q.card ^ 2 * (2 * K_grid + 1) * Fintype.card ι := by simp [Finset.card_product]; ring

/-- **Single-Site Reset-Layer Energy-Cut Count & `t^{10000}` Diagonal Oscillation**: cuts the real and imaginary parts of the cut-box diagonal `(M₀ - E I)⁻¹_{xx}` at mesh `t^{10000} / 2`, yielding at most `4 (2 K_grid + 1) |S|` cuts and `‖(M₀ - E₁ I)⁻¹_{xx} - (M₀ - E₂ I)⁻¹_{xx}‖ ≤ t^{10000}`. -/
theorem reset_layer_cut_count_and_oscillation {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (x : ι) (K_grid : ℕ) {a b t : ℝ} (ht : 0 < t)
    (hinv : ∀ E ∈ Set.Icc a b, IsUnit (M₀ - (E : ℂ) • 1).det) (hbd : ∀ E ∈ Set.Icc a b, ‖((M₀ - (E : ℂ) • 1)⁻¹) x x‖ ≤ (K_grid : ℝ) * (t ^ (10000 : ℕ) / 4)) :
    let δ : ℝ := t ^ (10000 : ℕ) / 4; let cuts : Finset ℝ := ResetGeom.activeResolventCuts M₀ {x} K_grid δ
    cuts.card ≤ 4 * (2 * K_grid + 1) * Fintype.card ι ∧ ((∀ E ∈ Set.Icc a b, E ∉ cuts) → ∀ E₁ ∈ Set.Icc a b, ∀ E₂ ∈ Set.Icc a b,
      ‖((M₀ - (E₁ : ℂ) • 1)⁻¹) x x - ((M₀ - (E₂ : ℂ) • 1)⁻¹) x x‖ ≤ t ^ (10000 : ℕ)) := by
  intro δ cuts
  have hcard : cuts.card ≤ 4 * (2 * K_grid + 1) * Fintype.card ι := by
    obtain ⟨hDdeg, hAdeg, hBdeg, _⟩ := ResetGeom.resolvent_re_im_rational M₀; unfold cuts ResetGeom.activeResolventCuts
    calc (({x} : Finset ι) ×ˢ ({x} : Finset ι) |>.biUnion _).card
        ≤ ∑ p ∈ ({x} : Finset ι) ×ˢ ({x} : Finset ι), (ResetGeom.rationalLevelCuts (ResetGeom.resolventReNumPoly M₀ p.1 p.2) (ResetGeom.resolventDenPoly M₀) K_grid δ ∪
            ResetGeom.rationalLevelCuts (ResetGeom.resolventImNumPoly M₀ p.1 p.2) (ResetGeom.resolventDenPoly M₀) K_grid δ).card :=
          Finset.card_biUnion_le
      _ = (ResetGeom.rationalLevelCuts (ResetGeom.resolventReNumPoly M₀ x x) (ResetGeom.resolventDenPoly M₀) K_grid δ ∪
            ResetGeom.rationalLevelCuts (ResetGeom.resolventImNumPoly M₀ x x) (ResetGeom.resolventDenPoly M₀) K_grid δ).card := by
          simp
      _ ≤ (ResetGeom.rationalLevelCuts (ResetGeom.resolventReNumPoly M₀ x x) (ResetGeom.resolventDenPoly M₀) K_grid δ).card +
          (ResetGeom.rationalLevelCuts (ResetGeom.resolventImNumPoly M₀ x x) (ResetGeom.resolventDenPoly M₀) K_grid δ).card :=
          Finset.card_union_le _ _
      _ ≤ (2 * K_grid + 1) * (2 * Fintype.card ι) + (2 * K_grid + 1) * (2 * Fintype.card ι) := by
          refine Nat.add_le_add ?_ ?_
          · exact (ResetGeom.card_rationalLevelCuts_le _ _ K_grid δ).trans (Nat.mul_le_mul_left _ (max_le (hAdeg x x) hDdeg))
          · exact (ResetGeom.card_rationalLevelCuts_le _ _ K_grid δ).trans (Nat.mul_le_mul_left _ (max_le (hBdeg x x) hDdeg))
      _ = 4 * (2 * K_grid + 1) * Fintype.card ι := by ring
  refine ⟨hcard, fun havoid E₁ h1 E₂ h2 => ?_⟩
  have hosc := ResetGeom.resolvent_opNorm_oscillation_tPow M₀ {x} 10000 K_grid ht hinv
    (fun E hE i hi j hj => by
      simp only [Finset.mem_singleton] at hi hj; subst hi; subst hj; simpa [Finset.card_singleton] using hbd E hE)
    (by simpa [cuts, δ, Finset.card_singleton] using havoid) E₁ h1 E₂ h2
  simpa [Traces.submat, Matrix.sub_apply] using entry_norm_le_opNorm hosc ⟨x, Finset.mem_singleton_self x⟩ ⟨x, Finset.mem_singleton_self x⟩

/-- **Polynomial Cell Count Aggregation Across Tile & Reset Layers**: wires `Replay.cellCount_biUnion_le_one_add_sum_card` to aggregate cuts over any finite family of pre-query tiles and reset layers. -/
theorem stage_cuts_cellCount_le {ι : Type*} (P : Finset ι) (S : ι → Finset ℝ) (B : ℕ) (hS : ∀ a ∈ P, (S a).card ≤ B) : Replay.cellCount (P.biUnion S) ≤ 1 + P.card * B := by
  calc Replay.cellCount (P.biUnion S)
      ≤ 1 + ∑ a ∈ P, (S a).card := Replay.cellCount_biUnion_le_one_add_sum_card P S
    _ ≤ 1 + ∑ _a ∈ P, B := Nat.add_le_add_left (Finset.sum_le_sum hS) 1
    _ = 1 + P.card * B := by simp

end StoredExactTransfer

/-!
================================================================================
## Section 2: Concrete `N_c`-Color Global Sweep Summation
================================================================================
-/

section GlobalSweepSummation

/-! ### 2A. Two-Port Duplication, Phase-Gauge Pullback & Full-Sweep Contraction -/

private lemma orthogonal_2d_normSq {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (hwq : w + q = 1) (a b : ℂ) : ‖((Real.sqrt w : ℝ) : ℂ) * a + ((Real.sqrt q : ℝ) : ℂ) * b‖ ^ 2 +
    ‖((Real.sqrt q : ℝ) : ℂ) * a - ((Real.sqrt w : ℝ) : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal]; have hsqw : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw
  have hsqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq
  have hcross :
      (((Real.sqrt w : ℝ) : ℂ) * a * starRingEnd ℂ (((Real.sqrt q : ℝ) : ℂ) * b)).re =
      (((Real.sqrt q : ℝ) : ℂ) * a * starRingEnd ℂ (((Real.sqrt w : ℝ) : ℂ) * b)).re := by
    congr 1; simp only [map_mul, Complex.conj_ofReal]; ring
  rw [hsqw, hsqq, hcross]
  linear_combination (Complex.normSq a + Complex.normSq b) * hwq

private lemma dupMat_mulVec_decomp {S : Type*} [Fintype S] {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (K : Matrix S S ℂ) (u : S ⊕ S → ℂ) :
    let v : S → ℂ := fun i => ((Real.sqrt w : ℝ) : ℂ) * u (.inl i) + ((Real.sqrt q : ℝ) : ℂ) * u (.inr i)
    (∀ i : S, (Replay.dupMat w q K *ᵥ u) (.inl i) = ((Real.sqrt w : ℝ) : ℂ) * (K *ᵥ v) i) ∧ (∀ i : S, (Replay.dupMat w q K *ᵥ u) (.inr i) = ((Real.sqrt q : ℝ) : ℂ) * (K *ᵥ v) i) := by
  intro v; have hsqw : ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt w : ℝ) : ℂ) = (w : ℂ) := by exact_mod_cast Real.mul_self_sqrt hw
  have hsqq : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by exact_mod_cast Real.mul_self_sqrt hq
  have hsqwq : ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (Real.sqrt (w * q) : ℂ) := by exact_mod_cast (Real.sqrt_mul hw q).symm
  constructor <;> intro i
  · simp only [Replay.dupMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [v]; rw [mul_add, mul_add]
    have h1 : ((w : ℂ) * K i j) * u (.inl j) =
        ((Real.sqrt w : ℝ) : ℂ) * (K i j * (((Real.sqrt w : ℝ) : ℂ) * u (.inl j))) := by
      rw [← hsqw]; ring
    have h2 : ((Real.sqrt (w * q) : ℂ) * K i j) * u (.inr j) =
        ((Real.sqrt w : ℝ) : ℂ) * (K i j * (((Real.sqrt q : ℝ) : ℂ) * u (.inr j))) := by
      rw [← hsqwq]; ring
    rw [h1, h2]
  · simp only [Replay.dupMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [v]; rw [mul_add, mul_add]
    have h1 : ((Real.sqrt (w * q) : ℂ) * K i j) * u (.inl j) =
        ((Real.sqrt q : ℝ) : ℂ) * (K i j * (((Real.sqrt w : ℝ) : ℂ) * u (.inl j))) := by
      rw [← hsqwq]; ring
    have h2 : ((q : ℂ) * K i j) * u (.inr j) =
        ((Real.sqrt q : ℝ) : ℂ) * (K i j * (((Real.sqrt q : ℝ) : ℂ) * u (.inr j))) := by
      rw [← hsqq]; ring
    rw [h1, h2]

/-- **Two-Port Duplication Preserves Shifted Contraction**: for `w, q ≥ 0` with `w + q = 1` and `1/2 ≤ ρ`, `‖(I + K)/2‖ ≤ ρ` implies `‖(I + Q K Qᵀ)/2‖ ≤ ρ`. -/
theorem dupMat_shifted_cap {S : Type*} [Fintype S] [DecidableEq S] {w q ρ : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (hwq : w + q = 1) (hρhalf : 1 / 2 ≤ ρ)
    (K : Matrix S S ℂ) (hK : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + K)) ρ) : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + Replay.dupMat w q K)) ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  rw [Traces.opNormLe_iff_sq _ hρ0]; intro u; let v : S → ℂ := fun i => ((Real.sqrt w : ℝ) : ℂ) * u (.inl i) + ((Real.sqrt q : ℝ) : ℂ) * u (.inr i)
  let vp : S → ℂ := fun i => ((Real.sqrt q : ℝ) : ℂ) * u (.inl i) - ((Real.sqrt w : ℝ) : ℂ) * u (.inr i); let w1 : S → ℂ := (((1 : ℂ) / 2) • (1 + K)) *ᵥ v; let w2 : S → ℂ := ((1 : ℂ) / 2) • vp
  have hsqw : ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt w : ℝ) : ℂ) = (w : ℂ) := by exact_mod_cast Real.mul_self_sqrt hw
  have hsqq : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by exact_mod_cast Real.mul_self_sqrt hq
  have hwqc : (w : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hwq
  have hu1 : ∀ i : S, u (.inl i) = ((Real.sqrt w : ℝ) : ℂ) * v i + ((Real.sqrt q : ℝ) : ℂ) * vp i := fun i => by
    dsimp only [v, vp]
    calc u (.inl i) = ((w : ℂ) + (q : ℂ)) * u (.inl i) := by rw [hwqc, one_mul]
      _ = ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt w : ℝ) : ℂ) * u (.inl i) + ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) * u (.inl i) := by rw [hsqw, hsqq]; ring
      _ = _ := by ring
  have hu2 : ∀ i : S, u (.inr i) = ((Real.sqrt q : ℝ) : ℂ) * v i - ((Real.sqrt w : ℝ) : ℂ) * vp i := fun i => by
    dsimp only [v, vp]
    calc u (.inr i) = ((w : ℂ) + (q : ℂ)) * u (.inr i) := by rw [hwqc, one_mul]
      _ = ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt w : ℝ) : ℂ) * u (.inr i) + ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) * u (.inr i) := by rw [hsqw, hsqq]; ring
      _ = _ := by ring
  have hdec := dupMat_mulVec_decomp hw hq K u
  have hB1 : ∀ i : S, ((((1 : ℂ) / 2) • (1 + Replay.dupMat w q K)) *ᵥ u) (.inl i) =
      ((Real.sqrt w : ℝ) : ℂ) * w1 i + ((Real.sqrt q : ℝ) : ℂ) * w2 i := fun i => by
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hdec.1 i, w1, w2]; rw [hu1 i]; ring
  have hB2 : ∀ i : S, ((((1 : ℂ) / 2) • (1 + Replay.dupMat w q K)) *ᵥ u) (.inr i) =
      ((Real.sqrt q : ℝ) : ℂ) * w1 i - ((Real.sqrt w : ℝ) : ℂ) * w2 i := fun i => by
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hdec.2 i, w1, w2]; rw [hu2 i]; ring
  have hnorm_u : Traces.vecNormSq u = Traces.vecNormSq v + Traces.vecNormSq vp := by
    unfold Traces.vecNormSq; rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (orthogonal_2d_normSq hw hq hwq (u (.inl i)) (u (.inr i))).symm
  have hnorm_Bu : Traces.vecNormSq ((((1 : ℂ) / 2) • (1 + Replay.dupMat w q K)) *ᵥ u) =
      Traces.vecNormSq w1 + Traces.vecNormSq w2 := by
    unfold Traces.vecNormSq; rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB1 i, hB2 i]; exact orthogonal_2d_normSq hw hq hwq (w1 i) (w2 i)
  have hw1_le : Traces.vecNormSq w1 ≤ ρ ^ 2 * Traces.vecNormSq v := (Traces.opNormLe_iff_sq _ hρ0).mp hK v
  have hw2_le : Traces.vecNormSq w2 ≤ ρ ^ 2 * Traces.vecNormSq vp := by
    have h2 : Traces.vecNormSq w2 = (1 / 4 : ℝ) * Traces.vecNormSq vp := by
      dsimp only [w2]; rw [Traces.vecNormSq_smul]; norm_num
    rw [h2]; have hq4 : (1 / 4 : ℝ) ≤ ρ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hq4 (Traces.vecNormSq_nonneg vp)
  rw [hnorm_Bu, hnorm_u]; linarith

/-- Two-port duplication preserves operator norm bounds: `‖K‖ ≤ M ⇒ ‖Q K Qᵀ‖ ≤ M`. -/
theorem dupMat_opNormLe {S : Type*} [Fintype S] {w q M : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (hwq : w + q = 1) (K : Matrix S S ℂ) (hK : Traces.OpNormLe K M) :
    Traces.OpNormLe (Replay.dupMat w q K) M := by
  rw [Traces.opNormLe_iff_sq _ hK.1]; intro u; let v : S → ℂ := fun i => ((Real.sqrt w : ℝ) : ℂ) * u (.inl i) + ((Real.sqrt q : ℝ) : ℂ) * u (.inr i)
  let vp : S → ℂ := fun i => ((Real.sqrt q : ℝ) : ℂ) * u (.inl i) - ((Real.sqrt w : ℝ) : ℂ) * u (.inr i); have hdec := dupMat_mulVec_decomp hw hq K u
  have hnorm_u : Traces.vecNormSq u = Traces.vecNormSq v + Traces.vecNormSq vp := by
    unfold Traces.vecNormSq; rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (orthogonal_2d_normSq hw hq hwq (u (.inl i)) (u (.inr i))).symm
  have hnorm_Ku : Traces.vecNormSq (Replay.dupMat w q K *ᵥ u) = Traces.vecNormSq (K *ᵥ v) := by
    unfold Traces.vecNormSq; rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdec.1 i, hdec.2 i, norm_mul, norm_mul, mul_pow, mul_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hw, Real.sq_sqrt hq]
    linear_combination ‖(K *ᵥ v) i‖ ^ 2 * hwq
  rw [hnorm_Ku, hnorm_u]; have hKv := (Traces.opNormLe_iff_sq K hK.1).mp hK v; have hvp_nn : 0 ≤ M ^ 2 * Traces.vecNormSq vp := mul_nonneg (sq_nonneg M) (Traces.vecNormSq_nonneg vp); linarith

/-- **Full-Sweep Shifted-Ball Möbius Contraction & Strict Slack**: from `‖(I + T)/2‖ ≤ ρ_T < 1` (with `1/2 < ρ_T`), `w ∈ (0, 1/2)`, `q = 1 - w`, and `K_out = q T (I - w T)⁻¹ + E_tot` with `‖E_tot‖ ≤ ε`, proves BOTH: 1. `(1 - w T)` is unconditionally invertible with `‖(1 - w T)⁻¹‖ ≤ (1 + w - 2 w ρ_T)⁻¹`, 2. `‖(I + K_out)/2‖ ≤ (w + (1 - 2 w) ρ_T) / (1 + w - 2 w ρ_T) + ε / 2`, which lies strictly below `ρ_T` by `w (1 - ρ_T)(2 ρ_T - 1) / (1 + w - 2 w ρ_T) - ε / 2`. -/
theorem full_sweep_shifted_mobius_contraction {S : Type*} [Fintype S] [DecidableEq S] (T E_tot : Matrix S S ℂ) {w q ρ_T ε : ℝ} (hw0 : 0 < w) (hw_half : w ≤ 1 / 2) (hwq : w + q = 1)
    (hρhalf : 1 / 2 < ρ_T) (hρ1 : ρ_T < 1) (hBT : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + T)) ρ_T) (hE : Traces.OpNormLe E_tot ε) : ∃ P : Matrix S S ℂ, (1 - (w : ℂ) • T) * P = 1 ∧
      Traces.OpNormLe P (1 + w - 2 * w * ρ_T)⁻¹ ∧ Traces.OpNormLe (((1 : ℂ) / 2) • (1 + ((q : ℂ) • T * P + E_tot)))
        (ρ_T - w * (1 - ρ_T) * (2 * ρ_T - 1) / (1 + w - 2 * w * ρ_T) + ε / 2) := by
  let B_T : Matrix S S ℂ := ((1 : ℂ) / 2) • (1 + T); have hden_pos : 0 < 1 + w - 2 * w * ρ_T := by nlinarith
  have hden_eq : (((1 + w : ℝ) : ℂ) • (1 : Matrix S S ℂ) - ((2 * w : ℝ) : ℂ) • B_T) = 1 - (w : ℂ) • T := by
    ext i j; simp only [B_T, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hM_lb : ∀ u : S → ℂ, (1 + w - 2 * w * ρ_T) * Traces.vecNorm u ≤
      Traces.vecNorm ((1 - (w : ℂ) • T) *ᵥ u) := fun u => by
    rw [← hden_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]; have htri := Traces.abs_vecNorm_sub_le (((1 + w : ℝ) : ℂ) • u) (((2 * w : ℝ) : ℂ) • (B_T *ᵥ u))
    rw [Traces.vecNorm_smul, Traces.vecNorm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + w),
      abs_of_pos (by linarith : 0 < 2 * w)] at htri
    have hBu := hBT.2 u; nlinarith
  have hunit : IsUnit (1 - (w : ℂ) • T).det := by
    apply ResetGeom.isUnit_det_of_mulVec_injective; intro u hu; have hle := hM_lb u; rw [hu, Traces.vecNorm_zero] at hle; have hu0 : Traces.vecNorm u = 0 := by nlinarith [Traces.vecNorm_nonneg u]
    exact (Replay.vecNormSq_eq_zero_iff u).mp (by
      change Traces.vecNormSq u = 0; rw [← Traces.vecNorm_sq, hu0]; norm_num)
  let P : Matrix S S ℂ := (1 - (w : ℂ) • T)⁻¹; have hP_r : (1 - (w : ℂ) • T) * P = 1 := Matrix.mul_nonsing_inv _ hunit
  have hP_op : Traces.OpNormLe P (1 + w - 2 * w * ρ_T)⁻¹ := by
    refine ⟨inv_nonneg.2 hden_pos.le, fun v => ?_⟩
    have h1 := hM_lb (P *ᵥ v); rw [Matrix.mulVec_mulVec, hP_r, Matrix.one_mulVec] at h1; rw [inv_mul_eq_div, le_div_iff₀' hden_pos]; exact h1
  have hmob := Replay.shifted_mobius_matrix_identity hwq T P hP_r
  have hnum_op : Traces.OpNormLe
      (((w : ℂ) • (1 : Matrix S S ℂ) + ((1 - 2 * w : ℝ) : ℂ) • B_T))
      (w + (1 - 2 * w) * ρ_T) := by
    have h1 : Traces.OpNormLe ((w : ℂ) • (1 : Matrix S S ℂ)) w := by
      have hI : Traces.OpNormLe (1 : Matrix S S ℂ) 1 := ⟨zero_le_one, fun v => by simp⟩
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0] using Traces.opNormLe_smul (w : ℂ) hI
    have h2 : Traces.OpNormLe (((1 - 2 * w : ℝ) : ℂ) • B_T) ((1 - 2 * w) * ρ_T) := by
      have h2' := Traces.opNormLe_smul ((1 - 2 * w : ℝ) : ℂ) hBT; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * w)] at h2'; exact h2'
    exact Traces.opNormLe_add h1 h2
  have hprod : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + (q : ℂ) • T * P))
      ((w + (1 - 2 * w) * ρ_T) / (1 + w - 2 * w * ρ_T)) := by
    rw [hmob.2, div_eq_mul_inv]; exact Traces.opNormLe_mul hnum_op hP_op
  have hE_half : Traces.OpNormLe (((1 : ℂ) / 2) • E_tot) (ε / 2) := by
    have h := Traces.opNormLe_smul ((1 : ℂ) / 2) hE; have hn : ‖((1 : ℂ) / 2)‖ = 1 / 2 := by norm_num
    rw [hn] at h; exact Traces.opNormLe_mono h (by linarith)
  have hadd_eq : ((1 : ℂ) / 2) • (1 + ((q : ℂ) • T * P + E_tot)) =
      ((1 : ℂ) / 2) • (1 + (q : ℂ) • T * P) + ((1 : ℂ) / 2) • E_tot := by
    rw [← add_assoc, smul_add]
  have hgap := Replay.shifted_mobius_exact_gap hw0 (by linarith : w ≤ 1) hρ1
  refine ⟨P, hP_r, hP_op, ?_⟩
  rw [hadd_eq]; exact Traces.opNormLe_mono (Traces.opNormLe_add hprod hE_half) (by linarith)

/-- **Phase-Gauge Prefix Shifted-Ball Bound**: combines `SweepCommit.bounded_overlap_opNorm_sum`, `SweepCommit.pullback_diag_congr_opNorm`, and `TrialUpdates.shifted_ball_J_propagation` to bound the shifted norm across bounded-overlap pulled-back tile records `J_a`. -/
theorem phase_gauge_prefix_shifted_cap {V S ι : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
    (K_VV : Matrix V V ℂ) (K_VS : Matrix V S ℂ) (K_SV : Matrix S V ℂ) (K_SS : Matrix S S ℂ) (P : Matrix V V ℂ) (hP : (1 - K_VV) * P = 1)
    (Q : ι → Finset S) (J_loc : ι → Matrix S S ℂ) (d_past : S → ℂ) {M_ov : ℕ} {ρ₁ ε_J B_d : ℝ} (hρ0 : 0 ≤ ρ₁) (hρ1 : ρ₁ ≤ 1) (hεJ : 0 ≤ ε_J) (hBd : 0 ≤ B_d)
    (hB : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + Matrix.fromBlocks K_VV K_VS K_SV K_SS)) ρ₁) (hsupp : ∀ a i j, J_loc a i j ≠ 0 → i ∈ Q a ∧ j ∈ Q a)
    (hJ_loc : ∀ a, Traces.OpNormLe (J_loc a) ε_J) (hov : ∀ i : S, (Finset.univ.filter fun a => i ∈ Q a).card ≤ M_ov) (hd : ∀ i : S, ‖d_past i‖ ≤ B_d) :
    let J_tot := Matrix.diagonal d_past * (∑ a : ι, J_loc a) * Matrix.diagonal d_past
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + (Replay.schurElim P K_VS K_SV K_SS + J_tot))) (ρ₁ + B_d ^ 2 * (M_ov : ℝ) * ε_J / 2) := by
  intro J_tot; have hsum := SweepCommit.bounded_overlap_opNorm_sum Q J_loc hεJ hsupp hJ_loc hov
  have hpull : Traces.OpNormLe J_tot (B_d ^ 2 * (M_ov : ℝ) * ε_J) := by
    have h := SweepCommit.pullback_diag_congr_opNorm d_past d_past (∑ a : ι, J_loc a) hBd hBd hd hd hsum; exact Traces.opNormLe_mono h (by ring_nf; exact le_rfl)
  have h1 : Traces.OpNormLe (1 : Matrix S S ℂ) 1 := ⟨zero_le_one, fun v => by simp⟩
  exact (TrialUpdates.shifted_ball_J_propagation K_VV K_VS K_SV K_SS P hP J_tot 1 hρ0 hρ1 (by positivity) zero_le_one hB hpull h1).1

/-! ### 2B. Two-Port Comparison Form `(A)` Decomposition, Rescaling & Cubic Return -/

/-- Unconditional `BddAbove` extraction from positive dual-form lower bound: whenever `D ≥ 0`, `D 0 = 0`, and `c ‖z‖₂² ≤ dualForm D z` (`c > 0`), the dual supremum set is automatically bounded above for EVERY charge `z` (zero AND nonzero!). -/
theorem dualForm_bddAbove_of_lower_bound {Ω : Type*} [Fintype Ω] (D : (Ω → ℂ) → ℝ) {c : ℝ} (hc : 0 < c) (hD_nn : ∀ f, 0 ≤ D f)
    (hlb : ∀ z : Ω → ℂ, (∑ i, z i = 0) → c * Traces.vecNormSq z ≤ SweepCommit.dualForm D z) (z : Ω → ℂ) (hneut : ∑ i, z i = 0) :
    BddAbove { y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner z f).re - D f } := by
  by_cases hz : z = 0
  · refine ⟨0, ?_⟩
    rintro _ ⟨f, rfl⟩
    have h0 : Traces.cInner z f = 0 := by subst hz; simp [Traces.cInner]
    rw [h0, Complex.zero_re, mul_zero, zero_sub]; linarith [hD_nn f]
  · by_contra hnb
    have hs0 : SweepCommit.dualForm D z = 0 := Real.sSup_of_not_bddAbove hnb
    have hpos : 0 < Traces.vecNormSq z := by
      have hne : Traces.vecNormSq z ≠ 0 := fun h0 => hz ((Replay.vecNormSq_eq_zero_iff z).mp h0); exact lt_of_le_of_ne (Traces.vecNormSq_nonneg z) (Ne.symm hne)
    have hlt := mul_pos hc hpos; linarith [hlb z hneut]

lemma activeDirichlet_nonneg {L : ℕ} [NeZero L] (st : GlobalStageState L) (hp : ∀ i ∈ st.activeSet, 0 ≤ st.siteP i) (f : {i // i ∈ st.activeSet} → ℂ) : 0 ≤ st.activeDirichlet f := by
  unfold GlobalStageState.activeDirichlet TrialUpdates.portDirichlet
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (hp i.1 i.2) (hp j.1 j.2)) (norm_nonneg _)) (sq_nonneg _)

lemma activeDirichlet_zero {L : ℕ} [NeZero L] (st : GlobalStageState L) : st.activeDirichlet 0 = 0 := by
  simp [GlobalStageState.activeDirichlet, TrialUpdates.portDirichlet]

lemma activeDirichlet_smul_real {L : ℕ} [NeZero L] (st : GlobalStageState L) (a : ℝ) (f : {i // i ∈ st.activeSet} → ℂ) : st.activeDirichlet ((a : ℂ) • f) = a ^ 2 * st.activeDirichlet f := by
  unfold GlobalStageState.activeDirichlet TrialUpdates.portDirichlet
  calc (1 / 2 : ℝ) * ∑ i, ∑ j, st.siteP i.1 * st.siteP j.1 * st.activeF i j * ‖((a : ℂ) • f) i - ((a : ℂ) • f) j‖ ^ 2
      = (1 / 2 : ℝ) * ∑ i, ∑ j, a ^ 2 * (st.siteP i.1 * st.siteP j.1 * st.activeF i j * ‖f i - f j‖ ^ 2) := by
          congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    _ = a ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ j, st.siteP i.1 * st.siteP j.1 * st.activeF i j * ‖f i - f j‖ ^ 2) := by simp_rw [← Finset.mul_sum]; ring

/-- Two-port duplicated Dirichlet form on `Ω ⊕ Ω`: bit port has weight `w` and reserve port has weight `q`. -/
def twoPortDirichlet {Ω : Type*} [Fintype Ω] (w q : ℝ) (p : Ω → ℝ) (F : Matrix Ω Ω ℝ)
    (f : Ω ⊕ Ω → ℂ) : ℝ :=
  TrialUpdates.portDirichlet
    (Sum.elim (fun i => Real.sqrt w * p i) (fun i => Real.sqrt q * p i))
    (Matrix.fromBlocks
      (fun i j => w * F i j) (fun i j => Real.sqrt (w * q) * F i j)
      (fun i j => Real.sqrt (w * q) * F i j) (fun i j => q * F i j))
    f

private lemma twoPort_pair_var_identity {w q : ℝ} (hwq : w + q = 1) (f₁i f₂i f₁j f₂j : ℂ) :
    let fbi : ℂ := (w : ℂ) * f₁i + (q : ℂ) * f₂i; let fbj : ℂ := (w : ℂ) * f₁j + (q : ℂ) * f₂j
    w ^ 2 * ‖f₁i - f₁j‖ ^ 2 + w * q * ‖f₁i - f₂j‖ ^ 2 + q * w * ‖f₂i - f₁j‖ ^ 2 + q ^ 2 * ‖f₂i - f₂j‖ ^ 2 = ‖fbi - fbj‖ ^ 2 + (w * ‖f₁i - fbi‖ ^ 2 + q * ‖f₂i - fbi‖ ^ 2) +
        (w * ‖f₁j - fbj‖ ^ 2 + q * ‖f₂j - fbj‖ ^ 2) := by
  intro fbi fbj; rw [Replay.port_fluctuation_energy_eq hwq f₁i f₂i, Replay.port_fluctuation_energy_eq hwq f₁j f₂j]; simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  have hre_fbi : (fbi * starRingEnd ℂ fbj).re =
      w ^ 2 * (f₁i * starRingEnd ℂ f₁j).re + w * q * (f₁i * starRingEnd ℂ f₂j).re +
      q * w * (f₂i * starRingEnd ℂ f₁j).re + q ^ 2 * (f₂i * starRingEnd ℂ f₂j).re := by
    have hmul : fbi * starRingEnd ℂ fbj =
        ((w ^ 2 : ℝ) : ℂ) * (f₁i * starRingEnd ℂ f₁j) +
        ((w * q : ℝ) : ℂ) * (f₁i * starRingEnd ℂ f₂j) +
        ((q * w : ℝ) : ℂ) * (f₂i * starRingEnd ℂ f₁j) +
        ((q ^ 2 : ℝ) : ℂ) * (f₂i * starRingEnd ℂ f₂j) := by
      dsimp only [fbi, fbj]; simp only [map_add, map_mul, Complex.conj_ofReal]; push_cast; ring
    rw [hmul, Complex.add_re, Complex.add_re, Complex.add_re]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hn_fbi : Complex.normSq fbi =
      w ^ 2 * Complex.normSq f₁i + 2 * w * q * (f₁i * starRingEnd ℂ f₂i).re + q ^ 2 * Complex.normSq f₂i := by
    dsimp only [fbi]; simp only [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal]
    have hm : ((w : ℂ) * f₁i * starRingEnd ℂ ((q : ℂ) * f₂i)).re = w * q * (f₁i * starRingEnd ℂ f₂i).re := by
      have : (w : ℂ) * f₁i * starRingEnd ℂ ((q : ℂ) * f₂i) = ((w * q : ℝ) : ℂ) * (f₁i * starRingEnd ℂ f₂i) := by simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hm]; ring
  have hn_fbj : Complex.normSq fbj =
      w ^ 2 * Complex.normSq f₁j + 2 * w * q * (f₁j * starRingEnd ℂ f₂j).re + q ^ 2 * Complex.normSq f₂j := by
    dsimp only [fbj]; simp only [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal]
    have hm : ((w : ℂ) * f₁j * starRingEnd ℂ ((q : ℂ) * f₂j)).re = w * q * (f₁j * starRingEnd ℂ f₂j).re := by
      have : (w : ℂ) * f₁j * starRingEnd ℂ ((q : ℂ) * f₂j) = ((w * q : ℝ) : ℂ) * (f₁j * starRingEnd ℂ f₂j) := by simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hm]; ring
  rw [hre_fbi, hn_fbi, hn_fbj]; ring

/-- **Exact Two-Port Dirichlet Form Decomposition**: `D_port(f₁, f₂) = D_phys(w f₁ + q f₂) + ∑_i M_i (w |f₁ i - f̄ i|² + q |f₂ i - f̄ i|²)`. -/
theorem twoPort_dirichlet_decomp {Ω : Type*} [Fintype Ω] {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (hwq : w + q = 1) (p : Ω → ℝ) (F : Matrix Ω Ω ℝ) (hFsym : ∀ i j, F i j = F j i) (f₁ f₂ : Ω → ℂ) :
    let fbar : Ω → ℂ := fun i => (w : ℂ) * f₁ i + (q : ℂ) * f₂ i; let M : Ω → ℝ := fun i => p i * ∑ j : Ω, F i j * p j
    twoPortDirichlet w q p F (Sum.elim f₁ f₂) =
      TrialUpdates.portDirichlet p F fbar +
      ∑ i : Ω, M i * (w * ‖f₁ i - fbar i‖ ^ 2 + q * ‖f₂ i - fbar i‖ ^ 2) := by
  intro fbar M; have hsqw : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw; have hsqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq
  have hsqwq : Real.sqrt w * Real.sqrt q * Real.sqrt (w * q) = w * q := by rw [← Real.sqrt_mul hw, Real.mul_self_sqrt (mul_nonneg hw hq)]
  have hsqqw : Real.sqrt q * Real.sqrt w * Real.sqrt (w * q) = q * w := by rw [mul_comm (Real.sqrt q), hsqwq, mul_comm]
  unfold twoPortDirichlet TrialUpdates.portDirichlet; simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks, Matrix.of_apply]
  have hcomb :
      (∑ i : Ω, (∑ j : Ω, Real.sqrt w * p i * (Real.sqrt w * p j) * (w * F i j) * ‖f₁ i - f₁ j‖ ^ 2 +
          ∑ j : Ω, Real.sqrt w * p i * (Real.sqrt q * p j) * (Real.sqrt (w * q) * F i j) * ‖f₁ i - f₂ j‖ ^ 2)) +
      (∑ i : Ω, (∑ j : Ω, Real.sqrt q * p i * (Real.sqrt w * p j) * (Real.sqrt (w * q) * F i j) * ‖f₂ i - f₁ j‖ ^ 2 +
          ∑ j : Ω, Real.sqrt q * p i * (Real.sqrt q * p j) * (q * F i j) * ‖f₂ i - f₂ j‖ ^ 2)) =
      ∑ i : Ω, ∑ j : Ω, (p i * p j * F i j) *
        (w ^ 2 * ‖f₁ i - f₁ j‖ ^ 2 + w * q * ‖f₁ i - f₂ j‖ ^ 2 +
          q * w * ‖f₂ i - f₁ j‖ ^ 2 + q ^ 2 * ‖f₂ i - f₂ j‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have t1 : Real.sqrt w * p i * (Real.sqrt w * p j) * (w * F i j) = p i * p j * F i j * w ^ 2 := by
      calc _ = (Real.sqrt w * Real.sqrt w) * (p i * p j * F i j * w) := by ring
        _ = w * (p i * p j * F i j * w) := by rw [hsqw]
        _ = _ := by ring
    have t2 : Real.sqrt w * p i * (Real.sqrt q * p j) * (Real.sqrt (w * q) * F i j) = p i * p j * F i j * (w * q) := by
      calc _ = (Real.sqrt w * Real.sqrt q * Real.sqrt (w * q)) * (p i * p j * F i j) := by ring
        _ = (w * q) * (p i * p j * F i j) := by rw [hsqwq]
        _ = _ := by ring
    have t3 : Real.sqrt q * p i * (Real.sqrt w * p j) * (Real.sqrt (w * q) * F i j) = p i * p j * F i j * (q * w) := by
      calc _ = (Real.sqrt q * Real.sqrt w * Real.sqrt (w * q)) * (p i * p j * F i j) := by ring
        _ = (q * w) * (p i * p j * F i j) := by rw [hsqqw]
        _ = _ := by ring
    have t4 : Real.sqrt q * p i * (Real.sqrt q * p j) * (q * F i j) = p i * p j * F i j * q ^ 2 := by
      calc _ = (Real.sqrt q * Real.sqrt q) * (p i * p j * F i j * q) := by ring
        _ = q * (p i * p j * F i j * q) := by rw [hsqq]
        _ = _ := by ring
    rw [t1, t2, t3, t4]; ring
  rw [hcomb]; simp_rw [twoPort_pair_var_identity hwq]
  have hsplit :
      ∑ i : Ω, ∑ j : Ω, (p i * p j * F i j) *
        (‖fbar i - fbar j‖ ^ 2 + (w * ‖f₁ i - fbar i‖ ^ 2 + q * ‖f₂ i - fbar i‖ ^ 2) + (w * ‖f₁ j - fbar j‖ ^ 2 + q * ‖f₂ j - fbar j‖ ^ 2)) =
      (∑ i : Ω, ∑ j : Ω, p i * p j * F i j * ‖fbar i - fbar j‖ ^ 2) +
      (∑ i : Ω, M i * (w * ‖f₁ i - fbar i‖ ^ 2 + q * ‖f₂ i - fbar i‖ ^ 2)) +
      (∑ j : Ω, M j * (w * ‖f₁ j - fbar j‖ ^ 2 + q * ‖f₂ j - fbar j‖ ^ 2)) := by
    have hpt : ∀ i j : Ω,
        (p i * p j * F i j) *
          (‖fbar i - fbar j‖ ^ 2 + (w * ‖f₁ i - fbar i‖ ^ 2 + q * ‖f₂ i - fbar i‖ ^ 2) + (w * ‖f₁ j - fbar j‖ ^ 2 + q * ‖f₂ j - fbar j‖ ^ 2)) =
        ((p i * p j * F i j) * ‖fbar i - fbar j‖ ^ 2 +
         (p i * p j * F i j) * (w * ‖f₁ i - fbar i‖ ^ 2 + q * ‖f₂ i - fbar i‖ ^ 2)) +
         (p i * p j * F i j) * (w * ‖f₁ j - fbar j‖ ^ 2 + q * ‖f₂ j - fbar j‖ ^ 2) :=
      fun i j => by rw [mul_add, mul_add]
    simp_rw [hpt, Finset.sum_add_distrib]; congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]; congr 1; dsimp only [M]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]; congr 1; dsimp only [M]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hFsym i j]; ring
  rw [hsplit]; ring

/-- **Exact Two-Port Dual-Form Decomposition**: `X₀(z₁, z₂) = X_phys(z₁ + z₂) + ∑_i M_i⁻¹ (|z₁ i|²/w + |z₂ i|²/q - |z₁ i + z₂ i|²)`. -/
theorem twoPort_dualForm_exact_decomp {Ω : Type*} [Fintype Ω] {w q : ℝ} (hw : 0 < w) (hq : 0 < q) (hwq : w + q = 1) (p : Ω → ℝ) (F : Matrix Ω Ω ℝ) (hFsym : ∀ i j, F i j = F j i)
    (hMpos : ∀ i : Ω, 0 < p i * ∑ j : Ω, F i j * p j) (z₁ z₂ : Ω → ℂ) (hbdd : BddAbove { y : ℝ | ∃ f : Ω → ℂ, y = 2 * (Traces.cInner (z₁ + z₂) f).re - TrialUpdates.portDirichlet p F f }) :
    let M : Ω → ℝ := fun i => p i * ∑ j : Ω, F i j * p j; let fluct : ℝ := ∑ i : Ω, (M i)⁻¹ * (‖z₁ i‖ ^ 2 / w + ‖z₂ i‖ ^ 2 / q - ‖z₁ i + z₂ i‖ ^ 2)
    SweepCommit.dualForm (twoPortDirichlet w q p F) (Sum.elim z₁ z₂) =
      SweepCommit.dualForm (TrialUpdates.portDirichlet p F) (z₁ + z₂) + fluct := by
  intro M fluct
  have hinner_split : ∀ (f₁ f₂ : Ω → ℂ),
      let fbar : Ω → ℂ := fun i => (w : ℂ) * f₁ i + (q : ℂ) * f₂ i
      (Traces.cInner (Sum.elim z₁ z₂) (Sum.elim f₁ f₂)).re =
        (Traces.cInner (z₁ + z₂) fbar).re +
        ∑ i : Ω, (star (z₁ i) * (f₁ i - fbar i) + star (z₂ i) * (f₂ i - fbar i)).re := fun f₁ f₂ => by
    intro fbar; unfold Traces.cInner; rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.add_re]; congr 1; simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, star_add]; ring
  have hupper_val : ∀ g : Ω ⊕ Ω → ℂ,
      2 * (Traces.cInner (Sum.elim z₁ z₂) g).re - twoPortDirichlet w q p F g ≤
        SweepCommit.dualForm (TrialUpdates.portDirichlet p F) (z₁ + z₂) + fluct := fun g => by
    let f₁ : Ω → ℂ := fun i => g (.inl i); let f₂ : Ω → ℂ := fun i => g (.inr i); have hg : g = Sum.elim f₁ f₂ := by funext x; cases x <;> rfl
    rw [hg, hinner_split f₁ f₂, twoPort_dirichlet_decomp hw.le hq.le hwq p F hFsym f₁ f₂]; let fbar : Ω → ℂ := fun i => (w : ℂ) * f₁ i + (q : ℂ) * f₂ i
    have h1 : 2 * (Traces.cInner (z₁ + z₂) fbar).re - TrialUpdates.portDirichlet p F fbar ≤
        SweepCommit.dualForm (TrialUpdates.portDirichlet p F) (z₁ + z₂) :=
      le_csSup hbdd ⟨fbar, rfl⟩
    have h2 : ∑ i : Ω, (2 * (star (z₁ i) * (f₁ i - fbar i) + star (z₂ i) * (f₂ i - fbar i)).re -
          M i * (w * ‖f₁ i - fbar i‖ ^ 2 + q * ‖f₂ i - fbar i‖ ^ 2)) ≤ fluct :=
      Finset.sum_le_sum fun i _ => Replay.port_legendre_dual_le hw hq hwq (hMpos i) (z₁ i) (z₂ i) (f₁ i) (f₂ i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2; linarith
  have hbdd_port : BddAbove { y : ℝ | ∃ g : Ω ⊕ Ω → ℂ,
      y = 2 * (Traces.cInner (Sum.elim z₁ z₂) g).re - twoPortDirichlet w q p F g } :=
    ⟨SweepCommit.dualForm (TrialUpdates.portDirichlet p F) (z₁ + z₂) + fluct, fun _ ⟨g, hy⟩ => hy ▸ hupper_val g⟩
  apply le_antisymm
  · exact csSup_le ⟨_, 0, rfl⟩ fun _ ⟨g, hy⟩ => hy ▸ hupper_val g
  · rw [← le_sub_iff_add_le]
    refine csSup_le ⟨_, 0, rfl⟩ fun _ ⟨fbar, hy⟩ => ?_
    rw [hy, le_sub_iff_add_le]; let δ : Ω → ℂ := fun i => ((q : ℂ) * z₁ i - (w : ℂ) * z₂ i) / ((M i * w * q : ℝ) : ℂ); let f₁ : Ω → ℂ := fun i => fbar i + (q : ℂ) * δ i
    let f₂ : Ω → ℂ := fun i => fbar i - (w : ℂ) * δ i; have hwc : (w : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hwq
    have hfbar_eq : (fun i => (w : ℂ) * f₁ i + (q : ℂ) * f₂ i) = fbar := funext fun i => by dsimp only [f₁, f₂]; linear_combination fbar i * hwc
    have hval := le_csSup hbdd_port ⟨Sum.elim f₁ f₂, rfl⟩; rw [hinner_split f₁ f₂, twoPort_dirichlet_decomp hw.le hq.le hwq p F hFsym f₁ f₂, hfbar_eq] at hval
    have hfluct_eq :
        2 * (∑ i : Ω, (star (z₁ i) * (f₁ i - fbar i) + star (z₂ i) * (f₂ i - fbar i)).re) -
        ∑ i : Ω, M i * (w * ‖f₁ i - fbar i‖ ^ 2 + q * ‖f₂ i - fbar i‖ ^ 2) = fluct := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hMne : M i ≠ 0 := (hMpos i).ne'; have hMwq_pos : 0 < M i * w * q := mul_pos (mul_pos (hMpos i) hw) hq; have h1 : f₁ i - fbar i = (q : ℂ) * δ i := by dsimp [f₁]; ring
      have h2 : f₂ i - fbar i = -(w : ℂ) * δ i := by dsimp [f₂]; ring
      have hlin : star (z₁ i) * (f₁ i - fbar i) + star (z₂ i) * (f₂ i - fbar i) =
          star ((q : ℂ) * z₁ i - (w : ℂ) * z₂ i) * δ i := by
        rw [h1, h2]; simp only [star_sub, star_mul, RCLike.star_def, Complex.conj_ofReal]; ring
      have hre : (star ((q : ℂ) * z₁ i - (w : ℂ) * z₂ i) * δ i).re =
          ‖(q : ℂ) * z₁ i - (w : ℂ) * z₂ i‖ ^ 2 / (M i * w * q) := by
        dsimp only [δ]; rw [mul_div_assoc', RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re]
      have hnorm : w * ‖f₁ i - fbar i‖ ^ 2 + q * ‖f₂ i - fbar i‖ ^ 2 =
          w * q * ‖δ i‖ ^ 2 := by
        rw [h1, h2, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw, abs_of_pos hq, mul_pow, mul_pow]
        linear_combination w * q * ‖δ i‖ ^ 2 * hwq
      have hδ_norm : ‖δ i‖ ^ 2 = ‖(q : ℂ) * z₁ i - (w : ℂ) * z₂ i‖ ^ 2 / (M i * w * q) ^ 2 := by dsimp only [δ]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMwq_pos, div_pow]
      rw [hlin, hre, hnorm, hδ_norm, Replay.port_duality_decomposition hw hq hwq (z₁ i) (z₂ i)]; field_simp [hMne, hw.ne', hq.ne']; ring
    change _ ≤ SweepCommit.dualForm (twoPortDirichlet w q p F) (Sum.elim z₁ z₂) at hval; dsimp only [M] at hfluct_eq; linarith

private lemma sweep_endpoint_comparison_form_A_core {A : Type*} [Fintype A] (p : A → ℝ) (F : Matrix A A ℝ) {w q t t0 c_broad C_broad C_sharp ε_L ε_M ε_p X_out lap_val sum_pout : ℝ}
    (hw : 0 < w) (hq : 0 < q) (hwq : w + q = 1) (ht0 : 0 < t) (ht0_nn : 0 ≤ t0) (hcb : 0 < c_broad) (hCsh : 0 ≤ C_sharp) (hεL0 : 0 ≤ ε_L) (hεL1 : ε_L < 1 / 2)
    (hεM0 : 0 ≤ ε_M) (hεM1 : ε_M < 1 / 2) (hεp0 : 0 ≤ ε_p) (hlap_nn : 0 ≤ lap_val) (hp_pos : ∀ i : A, 0 < p i) (hFnn : ∀ i j : A, 0 ≤ F i j) (hFsym : ∀ i j : A, F i j = F j i)
    (hM_lo : ∀ i : A, (1 - ε_M) * (p i) ^ 2 ≤ p i * ∑ j, F i j * p j) (hM_hi : ∀ i : A, p i * ∑ j, F i j * p j ≤ (1 + ε_M) * (p i) ^ 2)
    (hM_broad_lo : ∀ i : A, c_broad ≤ ((1 + ε_M) * (p i) ^ 2)⁻¹) (hM_broad_hi : ∀ i : A, ((1 - ε_M) * (p i) ^ 2)⁻¹ ≤ C_broad) (zA : A → ℂ)
    (hsumP_out : ∑ i : A, (p i)⁻¹ ^ 2 * ‖zA i‖ ^ 2 ≤ (1 + ε_p) * sum_pout)
    (hbroad_all : ∀ u : A → ℂ, (∑ i, u i = 0) → c_broad * Traces.vecNormSq u ≤ SweepCommit.dualForm (TrialUpdates.portDirichlet p F) u)
    (hneutA : ∑ i, zA i = 0) (hfb : c_broad * (Traces.vecNormSq zA + t0 * t * lap_val) ≤ SweepCommit.dualForm (TrialUpdates.portDirichlet p F) zA ∧
      SweepCommit.dualForm (TrialUpdates.portDirichlet p F) zA ≤ C_broad * (Traces.vecNormSq zA + t0 * t * lap_val))
    (hfs : SweepCommit.dualForm (TrialUpdates.portDirichlet p F) zA ≤ (1 + t ^ Freedman.kPar) * (∑ i : A, (p i)⁻¹ ^ 2 * ‖zA i‖ ^ 2) + C_sharp * t * lap_val)
    (hrel : (1 + ε_L)⁻¹ * (q * SweepCommit.dualForm (twoPortDirichlet w q p F) (Sum.elim 0 zA)) ≤ X_out ∧ X_out ≤ (1 - ε_L)⁻¹ * (q * SweepCommit.dualForm (twoPortDirichlet w q p F) (Sum.elim 0 zA))) :
    let t' := q * t
    (1 + ε_L)⁻¹ * c_broad * (Traces.vecNormSq zA + t0 * t' * lap_val) ≤ X_out ∧ X_out ≤ (1 - ε_L)⁻¹ * C_broad * (Traces.vecNormSq zA + t0 * t' * lap_val) ∧ X_out ≤
      (1 - ε_L)⁻¹ * (1 + ε_p) * ((1 - ε_M)⁻¹ * (1 + q * t ^ Freedman.kPar)) * sum_pout + (1 - ε_L)⁻¹ * C_sharp * t' * lap_val := by
  intro t'; have _ := ht0_nn; have _ := hlap_nn; have _ := hCsh; have _ := hεL0; have _ := hεM0; have _ := hεp0; have h1m_pos : 0 < 1 - ε_L := by linarith
  have h1p_pos : 0 < 1 + ε_L := by linarith
  have h1mM_pos : 0 < 1 - ε_M := by linarith
  let M : A → ℝ := fun i => p i * ∑ j, F i j * p j; have hMpos : ∀ i : A, 0 < M i := fun i => lt_of_lt_of_le (mul_pos h1mM_pos (sq_pos_of_pos (hp_pos i))) (hM_lo i)
  have hD_nn : ∀ f : A → ℂ, 0 ≤ TrialUpdates.portDirichlet p F f := fun f => by
    unfold TrialUpdates.portDirichlet
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (mul_nonneg (hp_pos i).le (hp_pos j).le) (hFnn i j)) (sq_nonneg _))
  have hbdd : BddAbove { y : ℝ | ∃ f : A → ℂ,
      y = 2 * (Traces.cInner (0 + zA) f).re - TrialUpdates.portDirichlet p F f } := by
    rw [zero_add]; exact dualForm_bddAbove_of_lower_bound (TrialUpdates.portDirichlet p F) hcb hD_nn hbroad_all zA hneutA
  have hdec := twoPort_dualForm_exact_decomp hw hq hwq p F hFsym hMpos 0 zA hbdd
  have hq_dec : q * SweepCommit.dualForm (twoPortDirichlet w q p F) (Sum.elim 0 zA) =
      q * SweepCommit.dualForm (TrialUpdates.portDirichlet p F) zA +
      w * ∑ i : A, (M i)⁻¹ * ‖zA i‖ ^ 2 := by
    rw [hdec, zero_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hproj := Replay.port_dual_reserve_projection hq hwq (zA i)
    linear_combination (M i)⁻¹ * hproj
  have hfluct_lo : c_broad * Traces.vecNormSq zA ≤ ∑ i : A, (M i)⁻¹ * ‖zA i‖ ^ 2 := by
    unfold Traces.vecNormSq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (hM_broad_lo i).trans ((inv_le_inv₀ (mul_pos (by linarith) (sq_pos_of_pos (hp_pos i))) (hMpos i)).2 (hM_hi i))
  have hfluct_hi : ∑ i : A, (M i)⁻¹ * ‖zA i‖ ^ 2 ≤ C_broad * Traces.vecNormSq zA := by
    unfold Traces.vecNormSq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact ((inv_le_inv₀ (hMpos i) (mul_pos h1mM_pos (sq_pos_of_pos (hp_pos i)))).2 (hM_lo i)).trans (hM_broad_hi i)
  have hfluct_sharp : ∑ i : A, (M i)⁻¹ * ‖zA i‖ ^ 2 ≤ (1 - ε_M)⁻¹ * ∑ i : A, (p i)⁻¹ ^ 2 * ‖zA i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (M i)⁻¹ ≤ (1 - ε_M)⁻¹ * (p i)⁻¹ ^ 2 :=
      ((inv_le_inv₀ (hMpos i) (mul_pos h1mM_pos (sq_pos_of_pos (hp_pos i)))).2 (hM_lo i)).trans_eq (by rw [mul_inv, inv_pow])
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · have htarget : c_broad * (Traces.vecNormSq zA + t0 * t' * lap_val) ≤
        q * SweepCommit.dualForm (TrialUpdates.portDirichlet p F) zA + w * ∑ i : A, (M i)⁻¹ * ‖zA i‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hfb.1 hq.le; have h2 := mul_le_mul_of_nonneg_left hfluct_lo hw.le
      have hrew : c_broad * (Traces.vecNormSq zA + t0 * t' * lap_val) =
          q * (c_broad * (Traces.vecNormSq zA + t0 * t * lap_val)) + w * (c_broad * Traces.vecNormSq zA) := by
        dsimp only [t']; linear_combination -(c_broad * Traces.vecNormSq zA) * hwq
      linarith
    rw [← hq_dec] at htarget
    calc (1 + ε_L)⁻¹ * c_broad * (Traces.vecNormSq zA + t0 * t' * lap_val)
        = (1 + ε_L)⁻¹ * (c_broad * (Traces.vecNormSq zA + t0 * t' * lap_val)) := by ring
      _ ≤ (1 + ε_L)⁻¹ * (q * SweepCommit.dualForm (twoPortDirichlet w q p F) (Sum.elim 0 zA)) := mul_le_mul_of_nonneg_left htarget (inv_nonneg.2 h1p_pos.le)
      _ ≤ X_out := hrel.1
  · have htarget : q * SweepCommit.dualForm (TrialUpdates.portDirichlet p F) zA +
        w * ∑ i : A, (M i)⁻¹ * ‖zA i‖ ^ 2 ≤ C_broad * (Traces.vecNormSq zA + t0 * t' * lap_val) := by
      have h1 := mul_le_mul_of_nonneg_left hfb.2 hq.le; have h2 := mul_le_mul_of_nonneg_left hfluct_hi hw.le
      have hrew : C_broad * (Traces.vecNormSq zA + t0 * t' * lap_val) =
          q * (C_broad * (Traces.vecNormSq zA + t0 * t * lap_val)) + w * (C_broad * Traces.vecNormSq zA) := by
        dsimp only [t']; linear_combination -(C_broad * Traces.vecNormSq zA) * hwq
      linarith
    rw [← hq_dec] at htarget
    calc X_out ≤ (1 - ε_L)⁻¹ * (q * SweepCommit.dualForm (twoPortDirichlet w q p F) (Sum.elim 0 zA)) := hrel.2
      _ ≤ (1 - ε_L)⁻¹ * (C_broad * (Traces.vecNormSq zA + t0 * t' * lap_val)) := mul_le_mul_of_nonneg_left htarget (inv_nonneg.2 h1m_pos.le)
      _ = (1 - ε_L)⁻¹ * C_broad * (Traces.vecNormSq zA + t0 * t' * lap_val) := by ring
  · have hone_le_inv : (1 : ℝ) ≤ (1 - ε_M)⁻¹ := (one_le_inv₀ h1mM_pos).2 (by linarith)
    have htarget : q * SweepCommit.dualForm (TrialUpdates.portDirichlet p F) zA +
        w * ∑ i : A, (M i)⁻¹ * ‖zA i‖ ^ 2 ≤
        (1 - ε_M)⁻¹ * (1 + q * t ^ Freedman.kPar) * (∑ i : A, (p i)⁻¹ ^ 2 * ‖zA i‖ ^ 2) +
        C_sharp * t' * lap_val := by
      have h1 := mul_le_mul_of_nonneg_left hfs hq.le; have h2 := mul_le_mul_of_nonneg_left hfluct_sharp hw.le
      have hS_nn : 0 ≤ ∑ i : A, (p i)⁻¹ ^ 2 * ‖zA i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      have hcoef : q * (1 + t ^ Freedman.kPar) + w * (1 - ε_M)⁻¹ ≤
          (1 - ε_M)⁻¹ * (1 + q * t ^ Freedman.kPar) := by
        have hq_nn : 0 ≤ q * (1 + t ^ Freedman.kPar) := by positivity
        have hq_le := le_mul_of_one_le_left hq_nn hone_le_inv; have hident := Replay.sharp_diag_propagation (w := w) (q := q) (t := t) (k := Freedman.kPar) hwq
        have hrew : (1 - ε_M)⁻¹ * (q * (1 + t ^ Freedman.kPar)) + w * (1 - ε_M)⁻¹ = (1 - ε_M)⁻¹ * (1 + q * t ^ Freedman.kPar) := by linear_combination (1 - ε_M)⁻¹ * hident
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hS_nn; dsimp only [t']; linarith
    rw [← hq_dec] at htarget; have hstep := hrel.2.trans (mul_le_mul_of_nonneg_left htarget (inv_nonneg.2 h1m_pos.le)); rw [mul_add] at hstep
    have hsub := mul_le_mul_of_nonneg_left hsumP_out (mul_nonneg (inv_nonneg.2 h1m_pos.le) (mul_nonneg (inv_nonneg.2 h1mM_pos.le) (by positivity : 0 ≤ 1 + q * t ^ Freedman.kPar)))
    calc X_out ≤ (1 - ε_L)⁻¹ * ((1 - ε_M)⁻¹ * (1 + q * t ^ Freedman.kPar) * ∑ i : A, (p i)⁻¹ ^ 2 * ‖zA i‖ ^ 2) +
          (1 - ε_L)⁻¹ * (C_sharp * t' * lap_val) := hstep
      _ = ((1 - ε_L)⁻¹ * ((1 - ε_M)⁻¹ * (1 + q * t ^ Freedman.kPar))) * (∑ i : A, (p i)⁻¹ ^ 2 * ‖zA i‖ ^ 2) + (1 - ε_L)⁻¹ * C_sharp * t' * lap_val := by ring
      _ ≤ ((1 - ε_L)⁻¹ * ((1 - ε_M)⁻¹ * (1 + q * t ^ Freedman.kPar))) * ((1 + ε_p) * sum_pout) + (1 - ε_L)⁻¹ * C_sharp * t' * lap_val := add_le_add_left hsub _
      _ = _ := by ring

/-- **Full-Sweep Endpoint Comparison Form `(A)` Rescaling & Half-Slack Propagation**: combines `twoPort_dualForm_exact_decomp`, `Replay.port_dual_reserve_projection`, `Replay.sharp_diag_propagation`, `SweepCommit.dualForm_comparison_of_primal`, and `SweepCommit.sweep_sharp_diag_half_slack` to propagate BOTH broad and sharp Comparison Form `(A)` from clock `t` to `t' = q t`, preserving half the strict port-duality slack `((q^k - q)/2) t^k` for the resets! -/
theorem sweep_endpoint_comparison_form_A {L : ℕ} [NeZero L] (P : ScaleParams) (H : HorizonConfig P) (st_in : GlobalStageState H.L)
    {S_surv : Finset (Torus3D H.L)} (hS_sub : S_surv ⊆ st_in.activeSet) (D_out : ({i // i ∈ S_surv} → ℂ) → ℝ) (p_out : {i // i ∈ S_surv} → ℝ) {ε_L ε_M ε_p : ℝ}
    (ht0 : 0 < st_in.t) (ht0_nn : 0 ≤ st_in.t0) (hεL0 : 0 ≤ ε_L) (hεL1 : ε_L < 1 / 2) (hεM0 : 0 ≤ ε_M) (hεM1 : ε_M < 1 / 2) (hεp0 : 0 ≤ ε_p)
    (hp_pos : ∀ i ∈ st_in.activeSet, 0 < st_in.siteP i) (hFsym : ∀ i j, st_in.activeF i j = st_in.activeF j i)
    (hM_lo : ∀ i : {i // i ∈ st_in.activeSet}, (1 - ε_M) * (st_in.siteP i.1) ^ 2 ≤ st_in.siteP i.1 * ∑ j, st_in.activeF i j * st_in.siteP j.1)
    (hM_hi : ∀ i : {i // i ∈ st_in.activeSet}, st_in.siteP i.1 * ∑ j, st_in.activeF i j * st_in.siteP j.1 ≤ (1 + ε_M) * (st_in.siteP i.1) ^ 2)
    (hp_out_rel : ∀ i : {i // i ∈ S_surv}, (st_in.siteP i.1)⁻¹ ^ 2 ≤ (1 + ε_p) * (p_out i)⁻¹ ^ 2) (hbroad_in : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, (∑ i, z i = 0) →
      P.c_broad * (Traces.vecNormSq z + st_in.t0 * st_in.t * TrialUpdates.torusInvLap H.L (st_in.zeroPadActive z)) ≤ st_in.activeInvForm z ∧
      st_in.activeInvForm z ≤ P.C_broad * (Traces.vecNormSq z + st_in.t0 * st_in.t * TrialUpdates.torusInvLap H.L (st_in.zeroPadActive z)))
    (hsharp_in : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, (∑ i, z i = 0) → st_in.activeInvForm z ≤
        (1 + st_in.t ^ Freedman.kPar) * (∑ i : {i // i ∈ st_in.activeSet}, (st_in.siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2) + P.C_sharp * st_in.t * TrialUpdates.torusInvLap H.L (st_in.zeroPadActive z))
    (hX_rel : ∀ z : {i // i ∈ S_surv} → ℂ, (∑ i, z i = 0) →
      let zA : {i // i ∈ st_in.activeSet} → ℂ := fun i => if hi : i.1 ∈ S_surv then z ⟨i.1, hi⟩ else 0
      (1 + ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA)) ≤ SweepCommit.dualForm D_out z ∧
      SweepCommit.dualForm D_out z ≤ (1 - ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA)))
    (hM_broad_lo : ∀ i ∈ st_in.activeSet, P.c_broad ≤ ((1 + ε_M) * (st_in.siteP i) ^ 2)⁻¹) (hM_broad_hi : ∀ i ∈ st_in.activeSet, ((1 - ε_M) * (st_in.siteP i) ^ 2)⁻¹ ≤ P.C_broad) :
    let t' := P.q * st_in.t
    ∀ z : {i // i ∈ S_surv} → ℂ, (∑ i, z i = 0) →
      let zPad : Torus3D H.L → ℂ := fun x => if hx : x ∈ S_surv then z ⟨x, hx⟩ else 0
      (1 + ε_L)⁻¹ * P.c_broad * (Traces.vecNormSq z + st_in.t0 * t' * TrialUpdates.torusInvLap H.L zPad) ≤ SweepCommit.dualForm D_out z ∧
      SweepCommit.dualForm D_out z ≤ (1 - ε_L)⁻¹ * P.C_broad * (Traces.vecNormSq z + st_in.t0 * t' * TrialUpdates.torusInvLap H.L zPad) ∧ SweepCommit.dualForm D_out z ≤
        (1 - ε_L)⁻¹ * (1 + ε_p) * ((1 - ε_M)⁻¹ * (1 + P.q * st_in.t ^ Freedman.kPar)) * (∑ i : {i // i ∈ S_surv}, (p_out i)⁻¹ ^ 2 * ‖z i‖ ^ 2) +
        (1 - ε_L)⁻¹ * P.C_sharp * t' * TrialUpdates.torusInvLap H.L zPad := by
  intro t' z hneut zPad; let zA : {i // i ∈ st_in.activeSet} → ℂ := fun i => if hi : i.1 ∈ S_surv then z ⟨i.1, hi⟩ else 0
  have hzA_neut : ∑ i : {i // i ∈ st_in.activeSet}, zA i = 0 := by
    rw [← hneut]; let f : Torus3D H.L → ℂ := fun x => if hx : x ∈ S_surv then z ⟨x, hx⟩ else 0
    have h1 : ∑ i : {i // i ∈ st_in.activeSet}, zA i = ∑ x ∈ st_in.activeSet, f x := Finset.sum_coe_sort st_in.activeSet f
    have h2 : ∑ i : {i // i ∈ S_surv}, z i = ∑ x ∈ S_surv, f x := by
      rw [← Finset.sum_coe_sort S_surv f]; exact Finset.sum_congr rfl fun i _ => by simp [f, i.2]
    rw [h1, h2]; exact (Finset.sum_subset hS_sub fun x _ hx => by simp [f, hx]).symm
  have hzA_pad : st_in.zeroPadActive zA = zPad := funext fun x => by
    unfold GlobalStageState.zeroPadActive zA zPad
    by_cases hxS : x ∈ S_surv
    · simp [hxS, hS_sub hxS]
    · by_cases hxA : x ∈ st_in.activeSet <;> simp [hxS, hxA]
  have hzA_normSq : Traces.vecNormSq zA = Traces.vecNormSq z := by
    unfold Traces.vecNormSq; let f : Torus3D H.L → ℝ := fun x => if hx : x ∈ S_surv then ‖z ⟨x, hx⟩‖ ^ 2 else 0
    have h1 : ∑ i : {i // i ∈ st_in.activeSet}, ‖zA i‖ ^ 2 = ∑ x ∈ st_in.activeSet, f x := by
      rw [← Finset.sum_coe_sort st_in.activeSet f]; exact Finset.sum_congr rfl fun i _ => by dsimp only [zA, f]; split_ifs <;> simp
    have h2 : ∑ i : {i // i ∈ S_surv}, ‖z i‖ ^ 2 = ∑ x ∈ S_surv, f x := by
      rw [← Finset.sum_coe_sort S_surv f]; exact Finset.sum_congr rfl fun i _ => by simp [f, i.2]
    rw [h1, h2]; exact (Finset.sum_subset hS_sub fun x _ hx => by simp [f, hx]).symm
  have hsumP_eq : ∑ i : {i // i ∈ st_in.activeSet}, (st_in.siteP i.1)⁻¹ ^ 2 * ‖zA i‖ ^ 2 =
      ∑ i : {i // i ∈ S_surv}, (st_in.siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2 := by
    let g : Torus3D H.L → ℝ := fun x => if hx : x ∈ S_surv then (st_in.siteP x)⁻¹ ^ 2 * ‖z ⟨x, hx⟩‖ ^ 2 else 0
    have h1 : ∑ i : {i // i ∈ st_in.activeSet}, (st_in.siteP i.1)⁻¹ ^ 2 * ‖zA i‖ ^ 2 = ∑ x ∈ st_in.activeSet, g x := by
      rw [← Finset.sum_coe_sort st_in.activeSet g]; exact Finset.sum_congr rfl fun i _ => by dsimp only [zA, g]; split_ifs <;> simp
    have h2 : ∑ i : {i // i ∈ S_surv}, (st_in.siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2 = ∑ x ∈ S_surv, g x := by
      rw [← Finset.sum_coe_sort S_surv g]; exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
    rw [h1, h2]; exact (Finset.sum_subset hS_sub fun x _ hx => by simp [g, hx]).symm
  have hsumP_out : ∑ i : {i // i ∈ st_in.activeSet}, (st_in.siteP i.1)⁻¹ ^ 2 * ‖zA i‖ ^ 2 ≤
      (1 + ε_p) * ∑ i : {i // i ∈ S_surv}, (p_out i)⁻¹ ^ 2 * ‖z i‖ ^ 2 := by
    rw [hsumP_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_right (hp_out_rel i) (sq_nonneg _)).trans_eq (by ring)
  have hlap_nn : ∀ u : Torus3D H.L → ℂ, 0 ≤ TrialUpdates.torusInvLap H.L u := fun u => by
    unfold TrialUpdates.torusInvLap; exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hfb := hbroad_in zA hzA_neut; have hfs := hsharp_in zA hzA_neut; rw [hzA_pad] at hfb hfs
  have hres := sweep_endpoint_comparison_form_A_core (fun i : {i // i ∈ st_in.activeSet} => st_in.siteP i.1)
    st_in.activeF P.hw_pos P.hq0 P.hwq ht0 ht0_nn P.hcbroad_pos P.hCsharp_pos.le
    hεL0 hεL1 hεM0 hεM1 hεp0 (hlap_nn zPad)
    (fun i => hp_pos i.1 i.2) (fun i j => norm_nonneg _) hFsym hM_lo hM_hi
    (fun i => hM_broad_lo i.1 i.2) (fun i => hM_broad_hi i.1 i.2) zA hsumP_out
    (fun u hu => (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ht0_nn ht0.le) (hlap_nn _))) P.hcbroad_pos.le).trans
      (hbroad_in u hu).1)
    hzA_neut hfb hfs (hX_rel z hneut)
  rwa [hzA_normSq] at hres

/-- **Physical Cubic Return Bound on Any Ordinary Prestate**: wires `TrialConc.physical_cubic_return_bound` and `TrialConc.cubic_return_exponent_absorption` directly onto an active subset `A ⊆ Torus3D L`, producing `(F_off^3)_{ii} ≤ C_cub * t^k * H`. -/
theorem ordinary_prestate_cubic_return {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (F_phys : Ω → Ω → ℝ) (F_port : Ω ⊕ Ω → Ω ⊕ Ω → ℝ) (P_port : Ω ⊕ Ω → ℝ)
    {q t H ε E_lat Mtot fbar_abs C_diag C_lat C_mean : ℝ} (hq : 0 < q) (ht0 : 0 < t) (ht1 : t ≤ 1) (hH : H = t ^ (1 + Freedman.deltaPar))
    (hε0 : 0 ≤ ε) (hε_le : ε ≤ C_diag * t ^ Freedman.kPar) (hF_sym : ∀ j k, F_phys j k = F_phys k j) (hF_diag : ∀ j, F_phys j j = 0)
    (hFp_nn : ∀ a b, 0 ≤ F_port a b) (hFp_sym : ∀ a b, F_port a b = F_port b a) (hres : ∀ j k, F_port (.inr j) (.inr k) = q * F_phys j k) (hP_pos : ∀ a, 0 < P_port a) (i : Ω) {X_z : ℝ}
    (hMtot_eq : Mtot = ∑ a : Ω ⊕ Ω, Replay.rowMass (fun u v => P_port u * F_port u v * P_port v) a) (hMtot_ne : Mtot ≠ 0) (hdual_lb :
      let A := fun u v => P_port u * F_port u v * P_port v; let M := Replay.rowMass A; let f := fun a => F_port (.inr i) a / P_port a; let fbar := (∑ a, M a * f a) / (∑ a, M a)
      2 * (∑ a, M a * (f a - fbar) * (f a - fbar)) - Replay.dirichletForm A (fun a => f a - fbar) ≤ X_z) (hdual_ub :
      let A := fun u v => P_port u * F_port u v * P_port v; let M := Replay.rowMass A; let f := fun a => F_port (.inr i) a / P_port a; let fbar := (∑ a, M a * f a) / (∑ a, M a)
      X_z ≤ (1 + ε) * Replay.diagForm M (fun a => f a - fbar) + E_lat) (hdiag_le :
      let A := fun u v => P_port u * F_port u v * P_port v; let M := Replay.rowMass A; let f := fun a => F_port (.inr i) a / P_port a
      Replay.diagForm M f ≤ C_diag * H) (hlat_le : E_lat ≤ C_lat * t * H ^ ((1 : ℝ) / 3)) (hmean_le :
      let A := fun u v => P_port u * F_port u v * P_port v; let M := Replay.rowMass A; let f := fun a => F_port (.inr i) a / P_port a; let fbar := (∑ a, M a * f a) / Mtot
      Mtot * fbar ^ 2 ≤ C_mean * t ^ (3 : ℝ)) (hCdiag : 0 ≤ C_diag) (hClat : 0 ≤ C_lat) (hCmean : 0 ≤ C_mean) : ∑ j : Ω, ∑ k : Ω, F_phys i j * F_phys j k * F_phys k i ≤
      q ^ (-3 : ℤ) * (C_diag ^ 2 + C_lat + C_mean) * t ^ Freedman.kPar * H := by
  have _ := fbar_abs; have hMne' : ∑ a : Ω ⊕ Ω, Replay.rowMass (fun u v => P_port u * F_port u v * P_port v) a ≠ 0 := by rwa [← hMtot_eq]
  have hmain := TrialConc.physical_cubic_return_bound F_phys F_port P_port (d := 0) hq hε0 hF_sym hF_diag hFp_nn hFp_sym hres hP_pos i hMne' hdual_lb hdual_ub
  have haug : ∀ a b : Ω, TrialConc.diagAugmentedKernel F_phys 0 a b = F_phys a b := fun a b => by unfold TrialConc.diagAugmentedKernel; by_cases h : a = b <;> simp [h, hF_diag]
  simp_rw [haug, mul_zero, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0), add_zero] at hmain; have habs := TrialConc.cubic_return_exponent_absorption ht0 ht1; rw [← hH] at habs
  have hH_nn : 0 ≤ H := by rw [hH]; exact Real.rpow_nonneg ht0.le _
  have hdiag_nn : 0 ≤ Replay.diagForm (Replay.rowMass fun u v => P_port u * F_port u v * P_port v)
      (fun a => F_port (.inr i) a / P_port a) := by
    unfold Replay.diagForm Replay.rowMass
    exact Finset.sum_nonneg fun a _ => mul_nonneg
      (Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hP_pos a).le (hFp_nn a b)) (hP_pos b).le)
      (sq_nonneg _)
  have h1 : ε * Replay.diagForm (Replay.rowMass fun u v => P_port u * F_port u v * P_port v)
      (fun a => F_port (.inr i) a / P_port a) ≤ C_diag ^ 2 * t ^ Freedman.kPar * H :=
    (mul_le_mul hε_le hdiag_le hdiag_nn (by positivity)).trans_eq (by ring)
  have h2 : E_lat ≤ C_lat * (t ^ Freedman.kPar * H) := hlat_le.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left habs.1 hClat)
  have h3 : (∑ a : Ω ⊕ Ω, Replay.rowMass (fun u v => P_port u * F_port u v * P_port v) a) *
      ((∑ a : Ω ⊕ Ω, Replay.rowMass (fun u v => P_port u * F_port u v * P_port v) a * (F_port (.inr i) a / P_port a)) /
        (∑ a : Ω ⊕ Ω, Replay.rowMass (fun u v => P_port u * F_port u v * P_port v) a)) ^ 2 ≤
      C_mean * (t ^ Freedman.kPar * H) := by
    rw [← hMtot_eq]; exact hmean_le.trans (mul_le_mul_of_nonneg_left habs.2.2.1 hCmean)
  have hinner : ε * Replay.diagForm (Replay.rowMass fun u v => P_port u * F_port u v * P_port v)
        (fun a => F_port (.inr i) a / P_port a) + E_lat +
      (∑ a : Ω ⊕ Ω, Replay.rowMass (fun u v => P_port u * F_port u v * P_port v) a) *
        ((∑ a : Ω ⊕ Ω, Replay.rowMass (fun u v => P_port u * F_port u v * P_port v) a * (F_port (.inr i) a / P_port a)) /
          (∑ a : Ω ⊕ Ω, Replay.rowMass (fun u v => P_port u * F_port u v * P_port v) a)) ^ 2 ≤
      (C_diag ^ 2 + C_lat + C_mean) * t ^ Freedman.kPar * H := by linarith
  exact hmain.trans ((mul_le_mul_of_nonneg_left hinner (zpow_nonneg hq.le _)).trans_eq (by ring))

/-! ### 2C. Concrete `N_c`-Color Global Sweep Summation Across `OrdinaryTileOutcome H.L` -/

/-- Concrete outer tile-record summary for an executed `StageState.OrdinaryTileOutcome H.L` at color `l < P.Nc`: when `outcome.failed = true`, rollback leaves every numerical record untouched; when `outcome.failed = false`, the tile's additive increments obey the outer bounds of the sweep. -/
structure TileSweepRecord (P : ScaleParams) (H : HorizonConfig P) (l : ℕ) (t : ℝ) where
  outcome : OrdinaryTileOutcome H.L
  lagInc : ℝ
  fourthInc : ℝ
  spatialInc : ℝ
  defectEnd : ℝ
  jNorm : ℝ
  lNorm : ℝ
  hrollback : outcome.failed = true → lagInc = 0 ∧ fourthInc = 0 ∧ spatialInc = 0 ∧ jNorm = 0 ∧ lNorm = 0
  hlag : lagInc ≤ 2 * t ^ Freedman.sPar
  hfourth : fourthInc ≤ 2 * t ^ (1 + Freedman.deltaPar) * t ^ (Freedman.kPar / 4)
  hspatial : spatialInc ≤ 2 * t ^ Freedman.sPar
  hdefect : defectEnd ≤ (3 / 5 : ℝ) * t ^ colorDefectExp P (l + 1)
  hj : jNorm ≤ 2 * t ^ (Freedman.aStarPar / 2)
  hl : lNorm ≤ 2 * t ^ (Freedman.aStarPar / 2)

/-- **Concrete `N_c`-Color Global Sweep Summation & Endpoint Rescaling**: combines `TileSweepRecord` across all `P.Nc` colors (`l = 0, ..., P.Nc - 1`) via bounded-overlap accumulation (`SweepCommit.sweep_scalar_accumulation`), color-by-color defect induction using `StageState.colorDefectExp P l`, and endpoint rescaling (`SweepCommit.sweep_endpoint_rescaling`) to produce ALL pre-reset sweep-end scalar caps at the new clock `t' = P.q * t`! -/
theorem full_Nc_color_sweep_summation (P : ScaleParams) (H : HorizonConfig P) {ι : Type*} [DecidableEq ι] {t M_ov U_end H_end W_end C_conv δ_tail : ℝ}
    (nearTiles : Finset ι) (tileRec : ι → TileSweepRecord P H 0 t) (ht0 : 0 < t) (ht1 : t ≤ 1) (hcard : (nearTiles.card : ℝ) ≤ M_ov) (S_col : ℕ → ℝ) (hS0 : S_col 0 ≤ t ^ colorDefectExp P 0)
    (hS_step : ∀ l < P.Nc, S_col l ≤ t ^ colorDefectExp P l → S_col (l + 1) ≤ t ^ colorDefectExp P (l + 1)) (hU_tot : U_end ≤ 0 + (∑ a ∈ nearTiles, (tileRec a).lagInc) + C_conv * t + δ_tail)
    (hH_tot : H_end ≤ (3 / 4 : ℝ) * t ^ (1 + Freedman.deltaPar) + (∑ a ∈ nearTiles, (tileRec a).fourthInc) + C_conv * t ^ (2 : ℕ) + δ_tail)
    (hW_tot : W_end ≤ P.C_sp + (∑ a ∈ nearTiles, (tileRec a).spatialInc) + C_conv * t + δ_tail) (hU_conv_tail : C_conv * t + δ_tail ≤ t ^ Freedman.sPar)
    (hH_conv_tail : C_conv * t ^ (2 : ℕ) + δ_tail ≤ t ^ (1 + Freedman.deltaPar) * t ^ (Freedman.kPar / 4)) :
    let t' := P.q * t
    S_col P.Nc ≤ t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) ∧ P.q * S_col P.Nc ≤ t' ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) ∧
    U_end ≤ ((2 * M_ov + 1) * P.q ^ (-Freedman.sPar)) * t' ^ Freedman.sPar ∧
    P.q ^ 2 * H_end / t' ^ (1 + Freedman.deltaPar) ≤ P.q ^ (1 - Freedman.deltaPar) * ((3 / 4 : ℝ) + (2 * M_ov + 1) * t ^ (Freedman.kPar / 4)) ∧ P.q ^ (1 - Freedman.deltaPar) < 1 ∧
    W_end ≤ P.C_sp + (2 * M_ov + 1) * t ^ Freedman.sPar := by
  intro t'
  have hS_ind : ∀ l ≤ P.Nc, S_col l ≤ t ^ colorDefectExp P l := by
    intro l hl
    induction l with
    | zero => exact hS0
    | succ l ih => exact hS_step l (Nat.lt_of_succ_le hl) (ih (Nat.le_of_succ_le hl))
  have hS_Nc_exp : Freedman.deltaPar / 2 + Freedman.etaPar / 8 ≤ colorDefectExp P P.Nc := by
    unfold colorDefectExp; have hlt : P.d_col < Freedman.etaPar / (100 * (P.Nc : ℝ)) := lt_of_lt_of_le P.hd_col_ub (min_le_right _ _); have hNc_pos : (0 : ℝ) < (P.Nc : ℝ) := Nat.cast_pos.2 P.hNc_pos
    have hmul : (P.Nc : ℝ) * P.d_col < Freedman.etaPar / 100 := by
      have := mul_lt_mul_of_pos_left hlt hNc_pos
      rwa [show (P.Nc : ℝ) * (Freedman.etaPar / (100 * (P.Nc : ℝ))) = Freedman.etaPar / 100 by
        field_simp [hNc_pos.ne']] at this
    have heta : 0 < Freedman.etaPar := Freedman.etaPar_pos; linarith
  have hS_end : S_col P.Nc ≤ t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) := (hS_ind P.Nc le_rfl).trans (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hS_Nc_exp)
  have hU_acc : U_end ≤ (2 * M_ov + 1) * t ^ Freedman.sPar := by
    have h := SweepCommit.sweep_scalar_accumulation nearTiles (fun a => (tileRec a).lagInc) hcard (by positivity : 0 ≤ 2 * t ^ Freedman.sPar) (fun a _ => (tileRec a).hlag) hU_tot; linarith
  have hH_acc : H_end ≤ ((3 / 4 : ℝ) + (2 * M_ov + 1) * t ^ (Freedman.kPar / 4)) * t ^ (1 + Freedman.deltaPar) := by
    have h := SweepCommit.sweep_scalar_accumulation nearTiles (fun a => (tileRec a).fourthInc)
      hcard (by positivity : 0 ≤ 2 * t ^ (1 + Freedman.deltaPar) * t ^ (Freedman.kPar / 4))
      (fun a _ => (tileRec a).hfourth) hH_tot
    linarith
  have hW_acc : W_end ≤ P.C_sp + (2 * M_ov + 1) * t ^ Freedman.sPar := by
    have h := SweepCommit.sweep_scalar_accumulation nearTiles (fun a => (tileRec a).spatialInc) hcard (by positivity : 0 ≤ 2 * t ^ Freedman.sPar) (fun a _ => (tileRec a).hspatial) hW_tot; linarith
  have hresc := SweepCommit.sweep_endpoint_rescaling (H_i := H_end) (S_i := S_col P.Nc) (U_abs := U_end) (C := 2 * M_ov + 1) ht0 P.hq0 P.hq_lt1 hS_end hU_acc
  have hH_div : H_end / t ^ (1 + Freedman.deltaPar) ≤ (3 / 4 : ℝ) + (2 * M_ov + 1) * t ^ (Freedman.kPar / 4) := (div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)).2 hH_acc
  have hH_resc : P.q ^ 2 * H_end / t' ^ (1 + Freedman.deltaPar) ≤
      P.q ^ (1 - Freedman.deltaPar) * ((3 / 4 : ℝ) + (2 * M_ov + 1) * t ^ (Freedman.kPar / 4)) := by
    rw [hresc.1]; exact mul_le_mul_of_nonneg_left hH_div (Real.rpow_nonneg P.hq0.le _)
  exact ⟨hS_end, hresc.2.2.1, hresc.2.2.2, hH_resc, hresc.2.1, hW_acc⟩

end GlobalSweepSummation

/-!
================================================================================
## Section 3: Full Post-Reset Stability, Cut-Box `Φ̂` Storage & `LegalStageBoundary`

================================================================================
-/

section PostResetStability

/-! ### 3A. Exact Real Schur-Complement Bridge (`GlobalStageState` ↔ `ResetGeom.ResetParams`) -/

/-- Exact active/terminal partition equivalence `Torus3D L ≃ activeSet ⊕ terminalSet`. -/
def stageSplitEquiv {L : ℕ} [NeZero L] (st : GlobalStageState L) : Torus3D L ≃ {i // i ∈ st.activeSet} ⊕ {i // i ∈ st.terminalSet} where
  toFun x := if hx : x ∈ st.activeSet then .inl ⟨x, hx⟩ else .inr ⟨x, by rw [st.terminalSet_eq_compl_activeSet]; exact Finset.mem_compl.2 hx⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by by_cases hx : x ∈ st.activeSet <;> simp [hx]
  right_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp [hx]
    · have hna : x ∉ st.activeSet := by
        rw [st.terminalSet_eq_compl_activeSet] at hx; exact Finset.mem_compl.1 hx
      simp [hna]

/-- Real negative 3D torus adjacency matrix `-Adj_L` over `ℝ`. -/
def torusNegAdjReal (L : ℕ) [NeZero L] : Matrix (Torus3D L) (Torus3D L) ℝ := fun i j => if ResetGeom.torusAdj L i j then (-1 : ℝ) else 0 
lemma torusNegAdjReal_sym (L : ℕ) [NeZero L] : (torusNegAdjReal L)ᵀ = torusNegAdjReal L := by
  ext i j; simp only [Matrix.transpose_apply, torusNegAdjReal]
  by_cases h : ResetGeom.torusAdj L j i
  · rw [ite_eq_left h, ite_eq_left ((ResetGeom.torusAdj_comm L j i).1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h ((ResetGeom.torusAdj_comm L j i).2 hc))]

lemma torusNegAdjReal_cast (L : ℕ) [NeZero L] (hL : 3 ≤ L) (i j : Torus3D L) : ((torusNegAdjReal L i j : ℝ) : ℂ) = (-Operator.torusAdj3D L) i j := by
  rw [StageState.torusAdj3D_eq_torusAdjMat L hL]; simp only [torusNegAdjReal, Matrix.neg_apply, ResetGeom.torusAdjMat]
  by_cases h : ResetGeom.torusAdj L i j <;> simp [h]

/-- Real symmetric terminal Hamiltonian block `H_TT(E) = (-Adj + diag(a) - E I)_{TT}`. -/
def termBlockReal {L : ℕ} [NeZero L] (st : GlobalStageState L) : Matrix {i // i ∈ st.terminalSet} {i // i ∈ st.terminalSet} ℝ :=
  fun i j => torusNegAdjReal L i.1 j.1 + if i = j then (st.site i.1).a - st.E else 0

lemma termBlockReal_sym {L : ℕ} [NeZero L] (st : GlobalStageState L) : (termBlockReal st)ᵀ = termBlockReal st := by
  ext i j; simp only [Matrix.transpose_apply, termBlockReal]; have ha := congrFun (congrFun (torusNegAdjReal_sym L) i.1) j.1; simp only [Matrix.transpose_apply] at ha; rw [ha]; by_cases h : j = i
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Real symmetric Schur-complement matrix `M_schur = (-Adj - E I)_{AA} - (-Adj)_{AT} H_TT⁻¹ (-Adj)_{TA}`. -/
def stageSchurM {L : ℕ} [NeZero L] (st : GlobalStageState L) : Matrix {i // i ∈ st.activeSet} {i // i ∈ st.activeSet} ℝ :=
  Matrix.of (fun i j => torusNegAdjReal L i.1 j.1 - if i = j then st.E else 0) -
    Matrix.of (fun (i : {x // x ∈ st.activeSet}) (k : {x // x ∈ st.terminalSet}) => torusNegAdjReal L i.1 k.1) *
    (termBlockReal st)⁻¹ *
    Matrix.of (fun (k : {x // x ∈ st.terminalSet}) (j : {x // x ∈ st.activeSet}) => torusNegAdjReal L k.1 j.1)

lemma stageSchurM_sym {L : ℕ} [NeZero L] (st : GlobalStageState L) (hTT : IsUnit (termBlockReal st).det) : (stageSchurM st)ᵀ = stageSchurM st := by
  have hTinv_sym : ((termBlockReal st)⁻¹)ᵀ = (termBlockReal st)⁻¹ := by
    have hL := Matrix.nonsing_inv_mul (termBlockReal st) hTT
    have h1 : termBlockReal st * ((termBlockReal st)⁻¹)ᵀ = 1 := by
      have := congrArg Matrix.transpose hL; simpa [Matrix.transpose_mul, termBlockReal_sym st] using this
    calc ((termBlockReal st)⁻¹)ᵀ
        = ((termBlockReal st)⁻¹ * termBlockReal st) * ((termBlockReal st)⁻¹)ᵀ := by rw [hL, Matrix.one_mul]
      _ = (termBlockReal st)⁻¹ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  let H_AA : Matrix {i // i ∈ st.activeSet} {i // i ∈ st.activeSet} ℝ := Matrix.of fun i j => torusNegAdjReal L i.1 j.1 - if i = j then st.E else 0
  let H_AT : Matrix {i // i ∈ st.activeSet} {i // i ∈ st.terminalSet} ℝ := Matrix.of fun i k => torusNegAdjReal L i.1 k.1
  let H_TA : Matrix {i // i ∈ st.terminalSet} {i // i ∈ st.activeSet} ℝ := Matrix.of fun k j => torusNegAdjReal L k.1 j.1
  have hAA : H_AAᵀ = H_AA := by
    ext i j; simp only [Matrix.transpose_apply, H_AA, Matrix.of_apply]; have ha := congrFun (congrFun (torusNegAdjReal_sym L) i.1) j.1; simp only [Matrix.transpose_apply] at ha
    rw [ha]; by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hAT : H_ATᵀ = H_TA := by
    ext k i; simp only [Matrix.transpose_apply, H_AT, H_TA, Matrix.of_apply]; have ha := congrFun (congrFun (torusNegAdjReal_sym L) k.1) i.1; simpa [Matrix.transpose_apply] using ha
  have hTA : H_TAᵀ = H_AT := by rw [← hAT, Matrix.transpose_transpose]
  change (H_AA - H_AT * (termBlockReal st)⁻¹ * H_TA)ᵀ = H_AA - H_AT * (termBlockReal st)⁻¹ * H_TA
  rw [Matrix.transpose_sub, hAA, Matrix.transpose_mul, Matrix.transpose_mul, hTA, hTinv_sym, hAT, Matrix.mul_assoc]

/-- Concrete `ResetGeom.ResetParams` induced by a `GlobalStageState` on its active set. -/
def stageResetParams {L : ℕ} [NeZero L] (st : GlobalStageState L) (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det) :
    ResetGeom.ResetParams {i // i ∈ st.activeSet} where
  M := stageSchurM st
  hM_sym := stageSchurM_sym st hTT
  a := fun i => (st.site i.1).a
  ℓ := fun i => (st.site i.1).ℓ
  hℓ_pos := fun i => hℓ i.1 i.2
  isCoupled := fun i => decide ((st.site i.1).kind = .coupled)
  t := st.t
  ht := ht

/-- Update ONLY `rExact` and `rStored` on `st.activeSet`. Because `kind` is preserved verbatim, `activeSet`, `terminalSet`, and `pendingSet` are DEFINITIONALLY EQUAL to those of `st`! -/
def updateActiveR {L : ℕ} [NeZero L] (st : GlobalStageState L) (rNew rStoredNew : {i // i ∈ st.activeSet} → ℂ) : GlobalStageState L where
  stage := st.stage
  t := st.t
  t0 := st.t0
  E := st.E
  site := fun x =>
    { kind := (st.site x).kind
      a := (st.site x).a
      ℓ := (st.site x).ℓ
      rExact := if hx : x ∈ st.activeSet then rNew ⟨x, hx⟩ else (st.site x).rExact
      rStored := if hx : x ∈ st.activeSet then rStoredNew ⟨x, hx⟩ else (st.site x).rStored
      pending := (st.site x).pending
      clockIdx := (st.site x).clockIdx }

lemma updateActiveR_rExact {L : ℕ} [NeZero L] (st : GlobalStageState L) (rNew rStoredNew : {i // i ∈ st.activeSet} → ℂ) (x : Torus3D L) (hx : x ∈ st.activeSet) :
    ((updateActiveR st rNew rStoredNew).site x).rExact = rNew ⟨x, hx⟩ := by
  dsimp only [updateActiveR]; simp only [hx, ↓reduceDIte]

lemma updateActiveR_rStored {L : ℕ} [NeZero L] (st : GlobalStageState L) (rNew rStoredNew : {i // i ∈ st.activeSet} → ℂ) (x : Torus3D L) (hx : x ∈ st.activeSet) :
    ((updateActiveR st rNew rStoredNew).site x).rStored = rStoredNew ⟨x, hx⟩ := by
  dsimp only [updateActiveR]; simp only [hx, ↓reduceDIte]

/-- **Exact 2×2 Block Schur-Complement Bridge**: updating `r` on `activeSet` yields an unconditionally invertible full-torus operator whose active Green block, `siteA`, `siteU`, `siteWdiag`, `activeK`, `activeF`, and `siteP` match `stageResetParams` IDENTICALLY! -/
theorem updateActiveR_schur_bridge {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ)
    (hTT : IsUnit (termBlockReal st).det) (rNew rStoredNew : {i // i ∈ st.activeSet} → ℂ) (hrNew : ∀ i, 0 < (rNew i).im) :
    let P_r := stageResetParams st ht hℓ hTT; let st' := updateActiveR st rNew rStoredNew
    st'.fullOp * st'.fullRes = 1 ∧ st'.fullRes * st'.fullOp = 1 ∧ (∀ i j : {x // x ∈ st.activeSet}, st'.fullRes i.1 j.1 = P_r.matG rNew i j) ∧
    (∀ i : {x // x ∈ st.activeSet}, st'.siteA i.1 = P_r.siteA rNew i) ∧ (∀ i : {x // x ∈ st.activeSet}, st'.siteU i.1 = P_r.siteU rNew i) ∧
    (∀ i : {x // x ∈ st.activeSet}, st'.siteWdiag i.1 = P_r.siteWdiag rNew i) ∧ st'.activeK = P_r.matK rNew ∧ st'.activeF = P_r.matF rNew ∧
    (∀ i : {x // x ∈ st.activeSet}, st'.siteP i.1 = P_r.pVec rNew i) := by
  intro P_r st'; let e := stageSplitEquiv st; let A_t := {x // x ∈ st.activeSet}; let T_t := {x // x ∈ st.terminalSet}
  let M_AA : Matrix A_t A_t ℂ :=
    fun i j => ((torusNegAdjReal L i.1 j.1 : ℝ) : ℂ) + if i = j then ((st.site i.1).a : ℂ) - (st.t : ℂ) * rNew i - (st.E : ℂ) else 0
  let M_AT : Matrix A_t T_t ℂ := fun i k => ((torusNegAdjReal L i.1 k.1 : ℝ) : ℂ); let M_TA : Matrix T_t A_t ℂ := fun k j => ((torusNegAdjReal L k.1 j.1 : ℝ) : ℂ)
  let M_TT : Matrix T_t T_t ℂ := (termBlockReal st).map Complex.ofReal; let T_inv : Matrix T_t T_t ℂ := ((termBlockReal st)⁻¹).map Complex.ofReal
  have hM_TT_R : M_TT * T_inv = 1 := by
    ext i j; have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (termBlockReal st) hTT) i) j; simp only [M_TT, T_inv, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at h1 ⊢
    calc ∑ k : T_t, ((termBlockReal st i k : ℝ) : ℂ) * (((termBlockReal st)⁻¹ k j : ℝ) : ℂ)
        = (((∑ k : T_t, termBlockReal st i k * (termBlockReal st)⁻¹ k j : ℝ)) : ℂ) := by push_cast; rfl
      _ = (((if i = j then (1 : ℝ) else 0 : ℝ)) : ℂ) := congrArg Complex.ofReal h1
      _ = if i = j then 1 else 0 := by split_ifs <;> simp
  have hM_TT_L : T_inv * M_TT = 1 := by
    ext i j; have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (termBlockReal st) hTT) i) j; simp only [M_TT, T_inv, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at h1 ⊢
    calc ∑ k : T_t, (((termBlockReal st)⁻¹ i k : ℝ) : ℂ) * ((termBlockReal st k j : ℝ) : ℂ)
        = (((∑ k : T_t, (termBlockReal st)⁻¹ i k * termBlockReal st k j : ℝ)) : ℂ) := by push_cast; rfl
      _ = (((if i = j then (1 : ℝ) else 0 : ℝ)) : ℂ) := congrArg Complex.ofReal h1
      _ = if i = j then 1 else 0 := by split_ifs <;> simp
  have hSchur_eq : M_AA - M_AT * T_inv * M_TA = P_r.matH rNew := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, P_r, stageResetParams,
      ResetGeom.ResetParams.matH, ResetGeom.ResetParams.matM, stageSchurM,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
    dsimp only [M_AA, M_AT, M_TA, T_inv]; simp only [Matrix.map_apply]
    have hprod_cast :
        (((∑ k : T_t, (∑ l : T_t, torusNegAdjReal L i.1 l.1 * (termBlockReal st)⁻¹ l k) * torusNegAdjReal L k.1 j.1 : ℝ) : ℂ)) =
        ∑ k : T_t, (∑ l : T_t, ((torusNegAdjReal L i.1 l.1 : ℝ) : ℂ) *
            (((termBlockReal st)⁻¹ l k : ℝ) : ℂ)) * ((torusNegAdjReal L k.1 j.1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [← hprod_cast]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; push_cast; ring
    · simp only [hij, ↓reduceIte]; push_cast; ring
  let G : Matrix A_t A_t ℂ := P_r.matG rNew; have hGR : (M_AA - M_AT * T_inv * M_TA) * G = 1 := by rw [hSchur_eq]; exact P_r.matH_mul_matG rNew hrNew
  have hGL : G * (M_AA - M_AT * T_inv * M_TA) = 1 := by rw [hSchur_eq]; exact P_r.matG_mul_matH rNew hrNew
  let M_blk : Matrix (A_t ⊕ T_t) (A_t ⊕ T_t) ℂ := Matrix.fromBlocks M_AA M_AT M_TA M_TT
  let R_blk : Matrix (A_t ⊕ T_t) (A_t ⊕ T_t) ℂ := Matrix.fromBlocks G (-(G * M_AT * T_inv)) (-(T_inv * M_TA * G)) (T_inv + T_inv * M_TA * G * M_AT * T_inv)
  have hMR_blk : M_blk * R_blk = 1 := by
    dsimp only [M_blk, R_blk]; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
    · calc M_AA * G + M_AT * -(T_inv * M_TA * G)
          = (M_AA - M_AT * T_inv * M_TA) * G := by simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel
        _ = 1 := hGR
    · calc M_AA * -(G * M_AT * T_inv) + M_AT * (T_inv + T_inv * M_TA * G * M_AT * T_inv)
          = -(M_AA - M_AT * T_inv * M_TA) * G * M_AT * T_inv + M_AT * T_inv := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
        _ = -(1 : Matrix A_t A_t ℂ) * M_AT * T_inv + M_AT * T_inv := by rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, hGR]; simp [Matrix.neg_mul]
        _ = 0 := by simp
    · calc M_TA * G + M_TT * -(T_inv * M_TA * G)
          = M_TA * G - (M_TT * T_inv) * M_TA * G := by simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
        _ = 0 := by rw [hM_TT_R, Matrix.one_mul, sub_self]
    · calc M_TA * -(G * M_AT * T_inv) + M_TT * (T_inv + T_inv * M_TA * G * M_AT * T_inv)
          = -(M_TA * G * M_AT * T_inv) + M_TT * T_inv + (M_TT * T_inv) * M_TA * G * M_AT * T_inv := by simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_assoc]; abel
        _ = 1 := by rw [hM_TT_R, Matrix.one_mul]; abel
  have hRM_blk : R_blk * M_blk = 1 := by
    dsimp only [M_blk, R_blk]; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
    · calc G * M_AA + -(G * M_AT * T_inv) * M_TA
          = G * (M_AA - M_AT * T_inv * M_TA) := by simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = 1 := hGL
    · calc G * M_AT + -(G * M_AT * T_inv) * M_TT
          = G * M_AT - G * M_AT * (T_inv * M_TT) := by simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
        _ = 0 := by rw [hM_TT_L, Matrix.mul_one, sub_self]
    · calc -(T_inv * M_TA * G) * M_AA + (T_inv + T_inv * M_TA * G * M_AT * T_inv) * M_TA
          = -(T_inv * M_TA * (G * (M_AA - M_AT * T_inv * M_TA))) + T_inv * M_TA := by simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = 0 := by rw [hGL, Matrix.mul_one]; abel
    · calc -(T_inv * M_TA * G) * M_AT + (T_inv + T_inv * M_TA * G * M_AT * T_inv) * M_TT
          = -(T_inv * M_TA * G * M_AT) + T_inv * M_TT + T_inv * M_TA * G * M_AT * (T_inv * M_TT) := by simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]; abel
        _ = 1 := by rw [hM_TT_L, Matrix.mul_one]; abel
  have he_act : ∀ x (hx : x ∈ st.activeSet), e x = Sum.inl ⟨x, hx⟩ := fun x hx => by simp [e, stageSplitEquiv, hx]
  have he_term : ∀ x (hx : x ∉ st.activeSet), e x = Sum.inr ⟨x, by rw [st.terminalSet_eq_compl_activeSet]; exact Finset.mem_compl.2 hx⟩ := fun x hx => by simp [e, stageSplitEquiv, hx]
  have hM_reind : Matrix.reindex e.symm e.symm M_blk = st'.fullOp := by
    ext x y; have hE_eq : st'.E = st.E := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, GlobalStageState.fullOp,
      Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, ← torusNegAdjReal_cast L hL, hE_eq]
    dsimp only [M_blk]
    by_cases hx : x ∈ st.activeSet <;> by_cases hy : y ∈ st.activeSet
    · rw [he_act x hx, he_act y hy, Matrix.fromBlocks_apply₁₁]; dsimp only [M_AA]
      by_cases hxy : x = y
      · subst hxy
        have hnt : (st.site x).kind ≠ .terminal := (Finset.mem_filter.1 hx).2
        have hpd : st'.physDiag x = ((st.site x).a : ℂ) - (st.t : ℂ) * rNew ⟨x, hx⟩ := by
          unfold GlobalStageState.physDiag st' updateActiveR
          cases hk : (st.site x).kind
          · simp [hx]
          · simp [hx]
          · exact absurd hk hnt
        simp only [↓reduceIte, hpd]; ring
      · have hne : (⟨x, hx⟩ : A_t) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
        simp only [hxy, hne, ↓reduceIte]; ring
    · have hxy : x ≠ y := fun h => hy (h ▸ hx)
      rw [he_act x hx, he_term y hy, Matrix.fromBlocks_apply₁₂]; dsimp only [M_AT]; simp only [hxy, ↓reduceIte]; ring
    · have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
      rw [he_term x hx, he_act y hy, Matrix.fromBlocks_apply₂₁]; dsimp only [M_TA]; simp only [hxy, ↓reduceIte]; ring
    · rw [he_term x hx, he_term y hy, Matrix.fromBlocks_apply₂₂]; dsimp only [M_TT]
      simp only [Matrix.map_apply, termBlockReal]
      by_cases hxy : x = y
      · subst hxy
        have hterm : x ∈ st.terminalSet := by rw [st.terminalSet_eq_compl_activeSet]; exact Finset.mem_compl.2 hx
        have hk : (st.site x).kind = .terminal := (Finset.mem_filter.1 hterm).2; have hpd : st'.physDiag x = ((st.site x).a : ℂ) := by simp [GlobalStageState.physDiag, st', updateActiveR, hk]
        simp only [↓reduceIte, hpd]; push_cast; ring
      · have hne : (⟨x, by rw [st.terminalSet_eq_compl_activeSet]; exact Finset.mem_compl.2 hx⟩ : T_t) ≠
            ⟨y, by rw [st.terminalSet_eq_compl_activeSet]; exact Finset.mem_compl.2 hy⟩ :=
          fun h => hxy (congrArg Subtype.val h)
        simp only [hxy, hne, ↓reduceIte]; push_cast; ring
  have hreind_mul : ∀ A B : Matrix (A_t ⊕ T_t) (A_t ⊕ T_t) ℂ,
      Matrix.reindex e.symm e.symm A * Matrix.reindex e.symm e.symm B =
        Matrix.reindex e.symm e.symm (A * B) := fun A B => by
    ext x y; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]; exact Fintype.sum_equiv e _ _ fun z => rfl
  have hreind_one : Matrix.reindex e.symm e.symm (1 : Matrix (A_t ⊕ T_t) (A_t ⊕ T_t) ℂ) = 1 := by ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  let R_full : Matrix (Torus3D L) (Torus3D L) ℂ := Matrix.reindex e.symm e.symm R_blk
  have hR_right : st'.fullOp * R_full = 1 := by rw [← hM_reind]; dsimp only [R_full]; rw [hreind_mul, hMR_blk, hreind_one]
  have hR_left : R_full * st'.fullOp = 1 := by rw [← hM_reind]; dsimp only [R_full]; rw [hreind_mul, hRM_blk, hreind_one]
  have hRes_eq : st'.fullRes = R_full := Matrix.inv_eq_right_inv hR_right
  have hG_eq : ∀ i j : A_t, st'.fullRes i.1 j.1 = P_r.matG rNew i j := fun i j => by
    rw [hRes_eq]; dsimp only [R_full, R_blk, G]; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he_act i.1 i.2, he_act j.1 j.2, Matrix.fromBlocks_apply₁₁]; rfl
  have hA_eq : ∀ i : A_t, st'.siteA i.1 = P_r.siteA rNew i := fun i => by
    unfold GlobalStageState.siteA ResetGeom.ResetParams.siteA; dsimp only [P_r, stageResetParams, st', updateActiveR]
    by_cases hk : (st.site i.1).kind = .coupled <;> simp [hk, i.2]
  have hU_eq : ∀ i : A_t, st'.siteU i.1 = P_r.siteU rNew i := fun i => by
    unfold GlobalStageState.siteU ResetGeom.ResetParams.siteU; rw [hG_eq i i]; dsimp only [P_r, stageResetParams, st', updateActiveR]
    by_cases hk : (st.site i.1).kind = .coupled <;> simp [hk, i.2]
  have hW_eq : ∀ i : A_t, st'.siteWdiag i.1 = P_r.siteWdiag rNew i := fun i => by
    unfold GlobalStageState.siteWdiag ResetGeom.ResetParams.siteWdiag; rw [hU_eq i, hG_eq i i]; dsimp only [P_r, stageResetParams, st', updateActiveR]
    by_cases hk : (st.site i.1).kind = .coupled <;> simp [hk]
  have hK_eq : st'.activeK = P_r.matK rNew := by
    ext i j
    change (if (i : A_t) = j then (st'.t : ℂ) * (st'.siteWdiag i.1) ^ 2
        else (st'.t : ℂ) * st'.siteA i.1 * (st'.fullRes i.1 j.1) ^ 2 * st'.siteA j.1) =
      if (i : A_t) = j then (P_r.t : ℂ) * (P_r.siteWdiag rNew i) ^ 2 else (P_r.t : ℂ) * P_r.siteA rNew i * (P_r.matG rNew i j) ^ 2 * P_r.siteA rNew j
    split_ifs
    · rw [hW_eq i]; rfl
    · rw [hA_eq i, hA_eq j, hG_eq i j]; rfl
  have hF_eq : st'.activeF = P_r.matF rNew := by ext i j; simp only [GlobalStageState.activeF, ResetGeom.ResetParams.matF, hK_eq]
  have hP_eq : ∀ i : A_t, st'.siteP i.1 = P_r.pVec rNew i := fun i => by
    unfold GlobalStageState.siteP TrialUpdates.pSite ResetGeom.ResetParams.pVec; rw [hA_eq i]; simp [st', updateActiveR, i.2]
  exact ⟨by rw [hRes_eq]; exact hR_right, by rw [hRes_eq]; exact hR_left, hG_eq, hA_eq, hU_eq, hW_eq, hK_eq, hF_eq, hP_eq⟩

/-- Updating `st` with its own existing `(rExact, rStored)` is the identity state. -/
lemma updateActiveR_self {L : ℕ} [NeZero L] (st : GlobalStageState L) : updateActiveR st (fun i => (st.site i.1).rExact) (fun i => (st.site i.1).rStored) = st := by
  cases st with | mk stage t t0 E site =>
  unfold updateActiveR; congr 1; funext x
  by_cases hx : x ∈ (GlobalStageState.mk stage t t0 E site).activeSet <;> simp [hx]

/-- **Pre-Reset Schur-Complement Bridge**: specialization of `updateActiveR_schur_bridge` to `st` itself. -/
theorem stage_schur_bridge {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) (ht : 0 < st.t) (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det)
    (hr : ∀ i ∈ st.activeSet, 0 < (st.site i).rExact.im) :
    let P_r := stageResetParams st ht hℓ hTT; let r : {x // x ∈ st.activeSet} → ℂ := fun i => (st.site i.1).rExact
    st.fullOp * st.fullRes = 1 ∧ st.fullRes * st.fullOp = 1 ∧ (∀ i j : {x // x ∈ st.activeSet}, st.fullRes i.1 j.1 = P_r.matG r i j) ∧
    (∀ i : {x // x ∈ st.activeSet}, st.siteA i.1 = P_r.siteA r i) ∧ (∀ i : {x // x ∈ st.activeSet}, st.siteU i.1 = P_r.siteU r i) ∧
    (∀ i : {x // x ∈ st.activeSet}, st.siteWdiag i.1 = P_r.siteWdiag r i) ∧ st.activeK = P_r.matK r ∧ st.activeF = P_r.matF r ∧
    (∀ i : {x // x ∈ st.activeSet}, st.siteP i.1 = P_r.pVec r i) := by
  intro P_r r; have hself := updateActiveR_self st; have h := updateActiveR_schur_bridge hL st ht hℓ hTT r (fun i => (st.site i.1).rStored) (fun i => hr i.1 i.2)
  have h1 : st.fullOp * st.fullRes = 1 := by have := h.1; rwa [hself] at this
  have h2 : st.fullRes * st.fullOp = 1 := by have := h.2.1; rwa [hself] at this
  have hG : ∀ i j : {x // x ∈ st.activeSet}, st.fullRes i.1 j.1 = P_r.matG r i j := fun i j => by have := h.2.2.1 i j; rwa [hself] at this
  have hA : ∀ i : {x // x ∈ st.activeSet}, st.siteA i.1 = P_r.siteA r i := fun i => by have := h.2.2.2.1 i; rwa [hself] at this
  have hU : ∀ i : {x // x ∈ st.activeSet}, st.siteU i.1 = P_r.siteU r i := fun i => by have := h.2.2.2.2.1 i; rwa [hself] at this
  have hW : ∀ i : {x // x ∈ st.activeSet}, st.siteWdiag i.1 = P_r.siteWdiag r i := fun i => by have := h.2.2.2.2.2.1 i; rwa [hself] at this
  have hK : st.activeK = P_r.matK r := by
    ext i j; unfold GlobalStageState.activeK ResetGeom.ResetParams.matK
    split_ifs
    · rw [hW i]; rfl
    · rw [hA i, hA j, hG i j]; rfl
  have hF : st.activeF = P_r.matF r := by ext i j; simp only [GlobalStageState.activeF, ResetGeom.ResetParams.matF, hK]
  have hP : ∀ i : {x // x ∈ st.activeSet}, st.siteP i.1 = P_r.pVec r i := fun i => by have := h.2.2.2.2.2.2.2.2 i; rwa [hself] at this
  exact ⟨h1, h2, hG, hA, hU, hW, hK, hF, hP⟩

/-- **Terminal-Block Principal Spectrum Pole Count**: the real energies where `termBlockReal` fails to be invertible form a finite set of cardinality at most `|terminalSet| ≤ L³`. -/
theorem card_termBlock_poles_le {L : ℕ} [NeZero L] (T : Finset (Torus3D L)) (a : Torus3D L → ℝ) :
    let H0 : Matrix {i // i ∈ T} {i // i ∈ T} ℂ := Matrix.of fun i j => ((torusNegAdjReal L i.1 j.1 + if i = j then a i.1 else 0 : ℝ) : ℂ)
    let poles : Finset ℝ := (ResetGeom.polyRe (ResetGeom.energyPolyMat H0).det).roots.toFinset
    poles.card ≤ T.card ∧ (∀ E : ℝ, E ∉ poles → IsUnit (Matrix.of fun i j : {x // x ∈ T} => torusNegAdjReal L i.1 j.1 + if i = j then a i.1 - E else 0).det) := by
  intro H0 poles
  have hdeg : (ResetGeom.polyRe (ResetGeom.energyPolyMat H0).det).natDegree ≤ T.card :=
    (ResetGeom.polyRe_natDegree_le _).trans ((ResetGeom.det_energyPolyMat_natDegree_le H0).trans (by simp))
  have hcard : poles.card ≤ T.card := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
  have hdet_re_all : ∀ E' : ℝ,
      (Matrix.of fun i j : {x // x ∈ T} => torusNegAdjReal L i.1 j.1 + if i = j then a i.1 - E' else 0).det =
        (ResetGeom.polyRe (ResetGeom.energyPolyMat H0).det).eval E' := fun E' => by
    let M' : Matrix {i // i ∈ T} {i // i ∈ T} ℝ := Matrix.of fun i j => torusNegAdjReal L i.1 j.1 + if i = j then a i.1 - E' else 0
    have hM_cast : M'.map Complex.ofReal = H0 - (E' : ℂ) • 1 := by
      ext i j; simp only [M', H0, Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp only [↓reduceIte]; push_cast; ring
      · simp [h]
    have h1 := RingHom.map_det (Polynomial.evalRingHom (E' : ℂ)) (ResetGeom.energyPolyMat H0); simp only [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, ResetGeom.map_eval_energyPolyMat] at h1
    rw [← hM_cast] at h1; have h2 := RingHom.map_det Complex.ofRealHom M'
    have h2' : ((M'.det : ℝ) : ℂ) = (M'.map Complex.ofReal).det := by
      have hmap : M'.map Complex.ofRealHom = M'.map Complex.ofReal := rfl; rw [RingHom.mapMatrix_apply, hmap] at h2; exact h2
    have h3 : ((M'.det : ℝ) : ℂ) = ((ResetGeom.energyPolyMat H0).det).eval (E' : ℂ) := h2'.trans h1.symm; rw [ResetGeom.polyRe_eval, ← h3, Complex.ofReal_re]
  refine ⟨hcard, fun E hE => ?_⟩
  have hpoly_ne : ResetGeom.polyRe (ResetGeom.energyPolyMat H0).det ≠ 0 := by
    intro hzero; let M0 : Matrix {i // i ∈ T} {i // i ∈ T} ℝ := Matrix.of fun i j => torusNegAdjReal L i.1 j.1 + if i = j then a i.1 else 0
    let R0 : ℝ := 1 + ∑ i : {x // x ∈ T}, ∑ j : {x // x ∈ T}, |M0 i j|
    have hR0_pos : 0 < R0 := by
      have hS : 0 ≤ ∑ i : {x // x ∈ T}, ∑ j : {x // x ∈ T}, |M0 i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (M0 i j); dsimp only [R0]; linarith
    have hdetR0 : (M0 - R0 • 1).det = 0 := by
      have hM0_eq : M0 - R0 • 1 =
          Matrix.of fun i j : {x // x ∈ T} => torusNegAdjReal L i.1 j.1 + if i = j then a i.1 - R0 else 0 := by
        ext i j; simp only [M0, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases h : i = j <;> simp [h]; ring
      rw [hM0_eq, hdet_re_all R0, hzero, Polynomial.eval_zero]
    have hinj : ∀ w : {x // x ∈ T} → ℝ, (M0 - R0 • 1) *ᵥ w = 0 → w = 0 := by
      intro w hw
      by_contra hw0
      have hmax_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hex : ∃ i : {x // x ∈ T}, |w i| = ‖w‖ := by
        have hneT : (Finset.univ : Finset {x // x ∈ T}).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact hw0 (funext fun i => absurd (Finset.mem_univ i) (by rw [hemp]; simp))
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k : {x // x ∈ T} => |w k|) hneT
        refine ⟨i, le_antisymm (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i) ?_⟩
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]; intro k; simpa [Real.norm_eq_abs] using hi k (Finset.mem_univ k)
      obtain ⟨i, hi⟩ := hex; have hrow := congrFun hw i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hrow
      have hRw : R0 * |w i| = |∑ j : {x // x ∈ T}, M0 i j * w j| := by rw [← abs_of_pos hR0_pos, ← abs_mul, show R0 * w i = ∑ j : {x // x ∈ T}, M0 i j * w j by linarith]
      have hle : |∑ j : {x // x ∈ T}, M0 i j * w j| ≤ (∑ j : {x // x ∈ T}, |M0 i j|) * ‖w‖ := by
        calc |∑ j, M0 i j * w j| ≤ ∑ j, |M0 i j * w j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, |M0 i j| * ‖w‖ := Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w j) (abs_nonneg _)
          _ = (∑ j, |M0 i j|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
      have hsub : ∑ j : {x // x ∈ T}, |M0 i j| ≤ ∑ k : {x // x ∈ T}, ∑ j : {x // x ∈ T}, |M0 k j| :=
        Finset.single_le_sum (f := fun k => ∑ j, |M0 k j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      rw [hi] at hRw; have : R0 * ‖w‖ ≤ (R0 - 1) * ‖w‖ := by rw [hRw]; exact hle.trans (mul_le_mul_of_nonneg_right (by dsimp only [R0]; linarith) hmax_pos.le)
      nlinarith
    obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetR0; exact hvne (hinj v hv0)
  rw [isUnit_iff_ne_zero, hdet_re_all E]; intro hroot; exact hE (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hpoly_ne).2 hroot))

/-- **Stage-Level Reset Fixed-Point Existence & Uniqueness**: wires `ResetGeom.ResetParams.resetT_bounds_and_lipschitz` + `reset_fixed_point_exists_unique` directly onto a `GlobalStageState`, proving existence and uniqueness of `z` in `‖z‖ ≤ b` solving `U(r_pre + z) = 0` with both `ℓ∞` and `B_+` displacement bounds. -/
theorem stage_reset_exists_unique {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st_pre : GlobalStageState L) (ht : 0 < st_pre.t) (hℓ : ∀ i ∈ st_pre.activeSet, 0 < (st_pre.site i).ℓ)
    (hTT : IsUnit (termBlockReal st_pre).det) (rStoredNew : {i // i ∈ st_pre.activeSet} → ℂ) {c_r A_min M_G M_A M_a M_r R_F b C_inv ρ_pre : ℝ}
    (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hRF : 0 ≤ R_F) (hb : 0 < b) (hbc : b ≤ c_r / 2) (hCinv : 0 ≤ C_inv) (hρ : ρ_pre < 1)
    (hr_im : ∀ i ∈ st_pre.activeSet, c_r ≤ (st_pre.site i).rExact.im) (hA_lo : ∀ i ∈ st_pre.activeSet, A_min ≤ ‖st_pre.siteA i‖) (hA_hi : ∀ i ∈ st_pre.activeSet, ‖st_pre.siteA i‖ ≤ M_A)
    (hGdiag : ∀ i ∈ st_pre.activeSet, ‖st_pre.fullRes i i‖ ≤ M_G) (ha_hi : ∀ i ∈ st_pre.activeSet, |(st_pre.site i).a| ≤ M_a) (hr_hi : ∀ i ∈ st_pre.activeSet, ‖(st_pre.site i).rExact‖ ≤ M_r)
    (hFrow : ∀ i : {x // x ∈ st_pre.activeSet}, ∑ j : {x // x ∈ st_pre.activeSet}, st_pre.activeF i j ≤ R_F) (hB_pre : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_pre.activeK)) ρ_pre)
    (hP_linf : ∀ v : {x // x ∈ st_pre.activeSet} → ℂ, ‖fun i => st_pre.siteA i.1 * ((1 - st_pre.activeK)⁻¹ *ᵥ v) i‖ ≤ C_inv * ‖v‖) (hP_BPlus : ∀ v : {x // x ∈ st_pre.activeSet} → ℂ,
      ResetGeom.ResetParams.weightedBPlus st_pre.activeF st_pre.t (fun i => st_pre.siteA i.1 * ((1 - st_pre.activeK)⁻¹ *ᵥ v) i) ≤
      C_inv * ResetGeom.ResetParams.weightedBPlus st_pre.activeF st_pre.t v) (hcontr :
      let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r); let C_BP := Real.sqrt R_F + Real.sqrt st_pre.t; let M_a2 := 2 * M_a + 2 * st_pre.t * M_r
      let M_G' := M_G + 2 * C_G * C_row * C_BP * (c_r / 2)
      let C_L := max (2 * M_a / A_min)
        (M_A * (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) + M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) + st_pre.t * (2 * M_G' + 4 * C_G ^ 2 * (c_r / 2)))
      C_inv * C_L * (‖fun i : {x // x ∈ st_pre.activeSet} => st_pre.siteU i.1‖ + b) ≤ 1 / 2) (hself : C_inv * ‖fun i : {x // x ∈ st_pre.activeSet} => st_pre.siteU i.1‖ ≤ b / 2) (habsorb :
      let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r); let C_BP := Real.sqrt R_F + Real.sqrt st_pre.t; let M_a2 := 2 * M_a + 2 * st_pre.t * M_r
      let M_G' := M_G + 2 * C_G * C_row * C_BP * (c_r / 2); let C_T := max (2 * M_a / A_min) (C_BP * (M_A * (C_G * (2 / c_r) * C_row) + M_a2 * (2 * C_G * C_row)) + st_pre.t * M_G')
      C_inv * C_T * (‖fun i : {x // x ∈ st_pre.activeSet} => st_pre.siteU i.1‖ + b) ≤ 1 / 2) :
    let r_pre : {i // i ∈ st_pre.activeSet} → ℂ := fun i => (st_pre.site i.1).rExact; let u_pre : {i // i ∈ st_pre.activeSet} → ℂ := fun i => st_pre.siteU i.1
    ∃! z : {i // i ∈ st_pre.activeSet} → ℂ, ‖z‖ ≤ b ∧ (∀ i : {x // x ∈ st_pre.activeSet}, (updateActiveR st_pre (r_pre + z) rStoredNew).siteU i.1 = 0) ∧ ‖z‖ ≤ 2 * C_inv * ‖u_pre‖ ∧
      ResetGeom.ResetParams.weightedBPlus st_pre.activeF st_pre.t z ≤ 2 * C_inv * ResetGeom.ResetParams.weightedBPlus st_pre.activeF st_pre.t u_pre := by
  intro r_pre u_pre; let P_r := stageResetParams st_pre ht hℓ hTT; have hbr := stage_schur_bridge hL st_pre ht hℓ hTT (fun i hi => lt_of_lt_of_le hcr (hr_im i hi))
  rcases hbr with ⟨_, _, hG_eq, hA_eq, hU_eq, _, hK_eq, hF_eq, _⟩; have hU_vec : u_pre = P_r.siteU r_pre := funext hU_eq
  have hA_ne : ∀ i, P_r.siteA r_pre i ≠ 0 := fun i => norm_pos_iff.1 (lt_of_lt_of_le hAmin (by rw [← hA_eq i]; exact hA_lo i.1 i.2))
  have hIK : IsUnit (1 - P_r.matK r_pre).det := by
    apply ResetGeom.isUnit_det_of_mulVec_injective; intro v hv
    have hBv : (((1 : ℂ) / 2) • (1 + st_pre.activeK)) *ᵥ v = v := by
      rw [← hK_eq] at hv; funext i; have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have h1 : ∑ j, ((if i = j then (1 : ℂ) else 0) + st_pre.activeK i j) * v j =
          2 * v i - ∑ j, ((if i = j then (1 : ℂ) else 0) - st_pre.activeK i j) * v j := by
        have hsum : ∑ j : {x // x ∈ st_pre.activeSet}, (if i = j then (1 : ℂ) else 0) * v j = v i := by simp [ite_mul]
        have hadd : ∑ j, ((if i = j then (1 : ℂ) else 0) + st_pre.activeK i j) * v j +
            ∑ j, ((if i = j then (1 : ℂ) else 0) - st_pre.activeK i j) * v j = 2 * v i := by
          rw [← Finset.sum_add_distrib]
          calc ∑ j, (((if i = j then (1 : ℂ) else 0) + st_pre.activeK i j) * v j +
                  ((if i = j then (1 : ℂ) else 0) - st_pre.activeK i j) * v j)
              = ∑ j, (2 : ℂ) * ((if i = j then (1 : ℂ) else 0) * v j) := Finset.sum_congr rfl fun _ _ => by ring
            _ = 2 * v i := by rw [← Finset.mul_sum, hsum]
        linear_combination hadd
      calc ∑ j, ((1 : ℂ) / 2 * ((if i = j then (1 : ℂ) else 0) + st_pre.activeK i j)) * v j
          = ((1 : ℂ) / 2) * ∑ j, ((if i = j then (1 : ℂ) else 0) + st_pre.activeK i j) * v j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = v i := by rw [h1, hi]; ring
    have hle : Traces.vecNorm v ≤ ρ_pre * Traces.vecNorm v := by have := hB_pre.2 v; rw [hBv] at this; exact this
    have hv0 : Traces.vecNorm v = 0 := by nlinarith [Traces.vecNorm_nonneg v]
    have hsq0 : Traces.vecNormSq v = 0 := by rw [← Traces.vecNorm_sq, hv0]; norm_num
    funext i; exact norm_eq_zero.1 (sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsq0 i (Finset.mem_univ i)))
  have hT := P_r.resetT_bounds_and_lipschitz r_pre hcr hAmin hMG hMA hMa hMr hRF
    (fun i => hr_im i.1 i.2) (fun i => by rw [← hA_eq i]; exact hA_lo i.1 i.2)
    (fun i => by rw [← hA_eq i]; exact hA_hi i.1 i.2) (fun i => by rw [← hG_eq i i]; exact hGdiag i.1 i.2)
    (fun i => ha_hi i.1 i.2) (fun i => hr_hi i.1 i.2) (fun i => by rw [← hF_eq]; exact hFrow i)
  have hCT_nn : 0 ≤ max (2 * M_a / A_min)
      ((Real.sqrt R_F + Real.sqrt P_r.t) * (M_A * (Real.sqrt (M_G / c_r) * (2 / c_r) * max (1 / A_min) M_G) +
        (2 * M_a + 2 * P_r.t * M_r) * (2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G)) +
        P_r.t * (M_G + 2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * (Real.sqrt R_F + Real.sqrt P_r.t) * (c_r / 2))) :=
    le_trans (by positivity) (le_max_left _ _)
  have hPt : P_r.t = st_pre.t := rfl
  have hfix := P_r.reset_fixed_point_exists_unique r_pre hA_ne hIK hb hCinv hCT_nn
    (fun v => by
      have hv := hP_linf v; rw [hK_eq] at hv; simpa only [hA_eq] using hv)
    (fun v => by
      have hv := hP_BPlus v; rw [hF_eq, hK_eq, ← hPt] at hv; simpa only [hA_eq] using hv)
    (fun z hz => hT.1 z (hz.trans hbc))
    (fun z₁ z₂ h1 h2 => hT.2.2 hb.le hbc z₁ z₂ h1 h2)
    (by rw [hPt, ← hU_vec]; exact hcontr)
    (by rw [← hU_vec]; exact hself)
    (by rw [hPt, ← hU_vec]; exact habsorb)
  have hU_iff : ∀ z : {x // x ∈ st_pre.activeSet} → ℂ, ‖z‖ ≤ b →
      (P_r.siteU (r_pre + z) = 0 ↔
        ∀ i : {x // x ∈ st_pre.activeSet}, (updateActiveR st_pre (r_pre + z) rStoredNew).siteU i.1 = 0) := fun z hz => by
    have hrz_pos : ∀ i, 0 < ((r_pre + z) i).im := fun i => by
      simp only [Pi.add_apply, Complex.add_im]; linarith [hr_im i.1 i.2, (abs_le.1 (Complex.abs_im_le_norm (z i))).1, (norm_le_pi_norm z i).trans hz, hbc]
    have hbr' := updateActiveR_schur_bridge hL st_pre ht hℓ hTT (r_pre + z) rStoredNew hrz_pos
    constructor
    · intro h0 i; rw [hbr'.2.2.2.2.1 i, h0]; rfl
    · intro h0; funext i; rw [← hbr'.2.2.2.2.1 i]; exact h0 i
  obtain ⟨z, ⟨hzb, hzU, hzinf, hzBP⟩, huniq⟩ := hfix
  refine ⟨z, ⟨hzb, (hU_iff z hzb).1 hzU, by rwa [← hU_vec] at hzinf, by rw [← hF_eq, hPt, ← hU_vec] at hzBP; exact hzBP⟩, ?_⟩
  rintro z' ⟨hz'b, hz'U, hz'inf, hz'BP⟩
  exact huniq z' ⟨hz'b, (hU_iff z' hz'b).2 hz'U, by rwa [hU_vec] at hz'inf, by rw [hF_eq, ← hPt, hU_vec] at hz'BP; exact hz'BP⟩

/-! ### 3B. Post-Reset Coordinate, Shifted-Cap, Fourth-Moment, Spatial & Comparison-Form Stability -/

/-- Relative perturbation of `siteA` and `pVec` under displacement `‖z‖ ≤ θ`. -/
lemma resetParams_siteA_pVec_perturb {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P_r : ResetGeom.ResetParams Ω) (r z : Ω → ℂ) {c_r A_min M_a M_r θ : ℝ}
    (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hθ0 : 0 ≤ θ) (hz : ‖z‖ ≤ θ) (hr_im : ∀ i, c_r ≤ (r i).im) (hr_hi : ∀ i, ‖r i‖ ≤ M_r)
    (ha_hi : ∀ i, |P_r.a i| ≤ M_a) (hA_lo : ∀ i, A_min ≤ ‖P_r.siteA r i‖) (hθ_small : (2 * M_a + 2 * P_r.t * M_r + P_r.t * θ) * θ ≤ A_min / 2) :
    let L_A : ℝ := 2 * M_a + 2 * P_r.t * M_r + P_r.t * θ
    (∀ i, ‖P_r.siteA (r + z) i - P_r.siteA r i‖ ≤ L_A * θ) ∧ (∀ i, A_min / 2 ≤ ‖P_r.siteA (r + z) i‖) ∧
    (∀ i, |P_r.pVec (r + z) i - P_r.pVec r i| ≤ (2 * θ / c_r + 2 * L_A * θ / A_min) * P_r.pVec r i) := by
  intro L_A; have ht0 : 0 < P_r.t := P_r.ht; have hLA_nn : 0 ≤ L_A := by dsimp only [L_A]; positivity
  have hAdiff : ∀ i, ‖P_r.siteA (r + z) i - P_r.siteA r i‖ ≤ L_A * θ := fun i => by
    have hzi : ‖z i‖ ≤ θ := (norm_le_pi_norm z i).trans hz
    by_cases hc : P_r.isCoupled i
    · have hAd : P_r.siteA (r + z) i - P_r.siteA r i =
          (2 * (P_r.a i : ℂ) - 2 * (P_r.t : ℂ) * r i) * z i - (P_r.t : ℂ) * (z i) ^ 2 := by
        simp [ResetGeom.ResetParams.siteA, Replay.A_coupled, hc, Pi.add_apply]; ring
      rw [hAd]
      have h1 : ‖(2 * (P_r.a i : ℂ) - 2 * (P_r.t : ℂ) * r i) * z i‖ ≤ (2 * M_a + 2 * P_r.t * M_r) * θ := by
        rw [norm_mul]; have ha1 : ‖2 * (P_r.a i : ℂ)‖ ≤ 2 * M_a := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by simp]; linarith [ha_hi i]
        have hr1 : ‖2 * (P_r.t : ℂ) * r i‖ ≤ 2 * P_r.t * M_r := by
          rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact (mul_le_mul_of_nonneg_left (hr_hi i) (by positivity)).trans_eq (by ring)
        exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add ha1 hr1)) hzi (norm_nonneg _) (by positivity)
      have h2 : ‖(P_r.t : ℂ) * (z i) ^ 2‖ ≤ P_r.t * θ * θ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzi 2) ht0.le).trans_eq (by ring)
      exact (norm_sub_le _ _).trans (by dsimp only [L_A]; linarith)
    · simp only [ResetGeom.ResetParams.siteA, ite_eq_right hc, sub_self, norm_zero]
      exact mul_nonneg hLA_nn hθ0
  have hA'_lo : ∀ i, A_min / 2 ≤ ‖P_r.siteA (r + z) i‖ := fun i => by
    have htri := norm_sub_norm_le (P_r.siteA r i) (P_r.siteA (r + z) i); rw [norm_sub_rev] at htri; linarith [hA_lo i, hAdiff i, hθ_small]
  refine ⟨hAdiff, hA'_lo, fun i => ?_⟩
  have hAi_pos : 0 < ‖P_r.siteA r i‖ := lt_of_lt_of_le hAmin (hA_lo i); have hA'i_pos : 0 < ‖P_r.siteA (r + z) i‖ := lt_of_lt_of_le (by linarith) (hA'_lo i)
  have hrim_pos : 0 < (r i).im := lt_of_lt_of_le hcr (hr_im i)
  have hA'_half : ‖P_r.siteA r i‖ / 2 ≤ ‖P_r.siteA (r + z) i‖ := by
    have htri := norm_sub_norm_le (P_r.siteA r i) (P_r.siteA (r + z) i); rw [norm_sub_rev] at htri; linarith [hA_lo i, hAdiff i, hθ_small]
  have hdiff_eq : P_r.pVec (r + z) i - P_r.pVec r i =
      ((z i).im / ‖P_r.siteA (r + z) i‖) +
      (r i).im * (‖P_r.siteA r i‖ - ‖P_r.siteA (r + z) i‖) / (‖P_r.siteA r i‖ * ‖P_r.siteA (r + z) i‖) := by
    unfold ResetGeom.ResetParams.pVec; simp only [Pi.add_apply, Complex.add_im]; field_simp [hAi_pos.ne', hA'i_pos.ne']; ring
  have h1 : |(z i).im / ‖P_r.siteA (r + z) i‖| ≤ (2 * θ / c_r) * P_r.pVec r i := by
    rw [abs_div, abs_of_pos hA'i_pos]; have hzim : |(z i).im| ≤ θ := (Complex.abs_im_le_norm (z i)).trans ((norm_le_pi_norm z i).trans hz)
    have hratio : ‖P_r.siteA r i‖ / ‖P_r.siteA (r + z) i‖ ≤ 2 := (div_le_iff₀ hA'i_pos).2 (by linarith)
    calc |(z i).im| / ‖P_r.siteA (r + z) i‖
        ≤ θ / (‖P_r.siteA r i‖ / 2) := div_le_div₀ hθ0 hzim (by positivity) hA'_half
      _ = (2 * θ / (r i).im) * P_r.pVec r i := by unfold ResetGeom.ResetParams.pVec; field_simp [hAi_pos.ne', hrim_pos.ne']
      _ ≤ (2 * θ / c_r) * P_r.pVec r i := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hcr (hr_im i)) (div_nonneg hrim_pos.le hAi_pos.le)
  have h2 : |(r i).im * (‖P_r.siteA r i‖ - ‖P_r.siteA (r + z) i‖) / (‖P_r.siteA r i‖ * ‖P_r.siteA (r + z) i‖)| ≤
      (2 * L_A * θ / A_min) * P_r.pVec r i := by
    rw [abs_div, abs_mul, abs_of_pos hrim_pos, abs_of_pos (mul_pos hAi_pos hA'i_pos)]
    have hAd : |‖P_r.siteA r i‖ - ‖P_r.siteA (r + z) i‖| ≤ L_A * θ := by rw [abs_sub_comm]; exact (abs_norm_sub_norm_le _ _).trans (hAdiff i)
    calc (r i).im * |‖P_r.siteA r i‖ - ‖P_r.siteA (r + z) i‖| / (‖P_r.siteA r i‖ * ‖P_r.siteA (r + z) i‖)
        = (|‖P_r.siteA r i‖ - ‖P_r.siteA (r + z) i‖| / ‖P_r.siteA (r + z) i‖) * P_r.pVec r i := by unfold ResetGeom.ResetParams.pVec; field_simp [hAi_pos.ne', hA'i_pos.ne']
      _ ≤ (L_A * θ / (A_min / 2)) * P_r.pVec r i :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hAd (by positivity) (hA'_lo i)) (div_nonneg hrim_pos.le hAi_pos.le)
      _ = (2 * L_A * θ / A_min) * P_r.pVec r i := by field_simp [hAmin.ne']
  rw [hdiff_eq]; exact (abs_add_le _ _).trans (by linarith)

/-- **Post-Reset Shifted-Cap Stability**: proves `‖K(r + z) - K(r)‖_op ≤ t M_diag + (8 M_A' L_A C_G² + 6 M_A² C_G² / c_r) θ`, hence `‖(I + K(r + z))/2‖_op ≤ ρ_pre + Δ_K / 2`. -/
theorem postReset_shifted_cap {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P_r : ResetGeom.ResetParams Ω) (r z : Ω → ℂ) {c_r M_G M_A M_A' L_A M_diag ρ_pre θ : ℝ}
    (hcr : 0 < c_r) (_hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMA' : 0 ≤ M_A') (hLA : 0 ≤ L_A) (hMdiag : 0 ≤ M_diag) (hθ0 : 0 ≤ θ) (hθc : θ ≤ c_r / 2) (hz : ‖z‖ ≤ θ)
    (hr_im : ∀ i, c_r ≤ (r i).im) (hGdiag : ∀ i, ‖P_r.matG r i i‖ ≤ M_G) (hA_hi : ∀ i, ‖P_r.siteA r i‖ ≤ M_A) (hA'_hi : ∀ i, ‖P_r.siteA (r + z) i‖ ≤ M_A')
    (hA_diff : ∀ i, ‖P_r.siteA (r + z) i - P_r.siteA r i‖ ≤ L_A * θ) (hWdiag : ∀ i, ‖(P_r.siteWdiag (r + z) i) ^ 2 - (P_r.siteWdiag r i) ^ 2‖ ≤ M_diag)
    (hB_pre : Traces.OpNormLe (P_r.matB r) ρ_pre) :
    let C_G : ℝ := Real.sqrt (M_G / c_r); let Δ_K : ℝ := P_r.t * M_diag + (4 * (M_A + M_A') * L_A * C_G ^ 2 + 6 * M_A ^ 2 * C_G ^ 2 / c_r) * θ
    Traces.OpNormLe (P_r.matK (r + z) - P_r.matK r) Δ_K ∧ Traces.OpNormLe (P_r.matB (r + z)) (ρ_pre + Δ_K / 2) := by
  intro C_G Δ_K; have ht0 : 0 < P_r.t := P_r.ht; have hCG_nn : 0 ≤ C_G := Real.sqrt_nonneg _; have hrpos : ∀ i, 0 < (r i).im := fun i => lt_of_lt_of_le hcr (hr_im i)
  have hrz_im : ∀ i, c_r / 2 ≤ ((r + z) i).im := fun i => by
    simp only [Pi.add_apply, Complex.add_im]; linarith [hr_im i, (abs_le.1 (Complex.abs_im_le_norm (z i))).1, (norm_le_pi_norm z i).trans hz]
  have hrz_pos : ∀ i, 0 < ((r + z) i).im := fun i => lt_of_lt_of_le (by linarith) (hrz_im i)
  have hG_row : ∀ i, Real.sqrt P_r.t * Traces.vecNorm (fun j => P_r.matG r i j) ≤ C_G := fun i =>
    (P_r.matG_row_l2_le r hcr hr_im i).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hGdiag i) hcr.le))
  have hG'_op : Traces.OpNormLe (P_r.matG (r + z)) (P_r.t * (c_r / 2))⁻¹ := P_r.matG_opNormLe (r + z) (by linarith) hrz_im; have hdiff_eq := (P_r.resolvent_diff_left_right r z hrpos hrz_pos).1
  have hdG_row : ∀ i, Real.sqrt P_r.t * Traces.vecNorm (fun j => P_r.matG (r + z) i j - P_r.matG r i j) ≤
      (2 / c_r) * C_G * θ := fun i => by
    have hvec : (fun j => P_r.matG (r + z) i j - P_r.matG r i j) =
        (P_r.t : ℂ) • (P_r.matG (r + z) *ᵥ (fun k => P_r.matG r i k * z k)) := by
      funext j; have h1 := congrFun (congrFun hdiff_eq i) j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Matrix.mulVec, dotProduct] at h1 ⊢
      rw [h1, Matrix.mul_apply]; congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, P_r.matG_sym (r + z) hrz_pos j k]; ring
    have hGz : Traces.vecNorm (fun k => P_r.matG r i k * z k) ≤ θ * Traces.vecNorm (fun k => P_r.matG r i k) := by
      rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq hθ0, ← Real.sqrt_mul (sq_nonneg θ)]
      refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, mul_pow, mul_comm (θ ^ 2)]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z k).trans hz) 2) (sq_nonneg _)
    rw [hvec, Traces.vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    calc Real.sqrt P_r.t * (P_r.t * Traces.vecNorm (P_r.matG (r + z) *ᵥ fun k => P_r.matG r i k * z k))
        ≤ Real.sqrt P_r.t * (P_r.t * ((P_r.t * (c_r / 2))⁻¹ * (θ * Traces.vecNorm (fun k => P_r.matG r i k)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hG'_op.2 _).trans (mul_le_mul_of_nonneg_left hGz (by positivity))) ht0.le) (Real.sqrt_nonneg _)
      _ = (2 / c_r) * (Real.sqrt P_r.t * Traces.vecNorm (fun k => P_r.matG r i k)) * θ := by field_simp [ht0.ne', hcr.ne']
      _ ≤ (2 / c_r) * C_G * θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG_row i) (by positivity)) hθ0
  have hG'_row : ∀ i, Real.sqrt P_r.t * Traces.vecNorm (fun j => P_r.matG (r + z) i j) ≤ 2 * C_G := fun i => by
    have htri := Traces.vecNorm_add_le (fun j => P_r.matG r i j) (fun j => P_r.matG (r + z) i j - P_r.matG r i j)
    have hsum : (fun j => P_r.matG r i j) + (fun j => P_r.matG (r + z) i j - P_r.matG r i j) = fun j => P_r.matG (r + z) i j := funext fun _ => by simp
    rw [hsum] at htri; have h1 := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg P_r.t)
    have h2 : (2 / c_r) * C_G * θ ≤ C_G := by
      have hle : 2 * θ / c_r ≤ 1 := (div_le_one hcr).2 (by linarith)
      calc (2 / c_r) * C_G * θ = (2 * θ / c_r) * C_G := by ring
        _ ≤ 1 * C_G := mul_le_mul_of_nonneg_right hle hCG_nn
        _ = C_G := one_mul C_G
    linarith [hG_row i, hdG_row i]
  let Δ_diag : Matrix Ω Ω ℂ := Matrix.diagonal fun i => (P_r.t : ℂ) * ((P_r.siteWdiag (r + z) i) ^ 2 - (P_r.siteWdiag r i) ^ 2)
  let Δ_off : Matrix Ω Ω ℂ := fun i j => if i = j then 0 else
    (P_r.t : ℂ) * (P_r.siteA (r + z) i * (P_r.matG (r + z) i j) ^ 2 * P_r.siteA (r + z) j - P_r.siteA r i * (P_r.matG r i j) ^ 2 * P_r.siteA r j)
  have hK_split : P_r.matK (r + z) - P_r.matK r = Δ_diag + Δ_off := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; dsimp only [ResetGeom.ResetParams.matK, Δ_diag, Δ_off]; simp only [Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, add_zero]; ring
    · simp only [h, ↓reduceIte, zero_add]; ring
  have hdiag_op : Traces.OpNormLe Δ_diag (P_r.t * M_diag) :=
    Traces.opNormLe_diagonal _ (mul_nonneg ht0.le hMdiag) fun i => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact mul_le_mul_of_nonneg_left (hWdiag i) ht0.le
  have hoff_op : Traces.OpNormLe Δ_off ((4 * (M_A + M_A') * L_A * C_G ^ 2 + 6 * M_A ^ 2 * C_G ^ 2 / c_r) * θ) := by
    refine SweepCommit.schur_test_symmetric_opNorm Δ_off (by positivity) ?_ fun i => ?_
    · intro i j; dsimp only [Δ_off]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), P_r.matG_sym (r + z) hrz_pos i j, P_r.matG_sym r hrpos i j]
        congr 1; ring
    · have hpt : ∀ j : Ω, ‖Δ_off i j‖ ≤
          (M_A + M_A') * L_A * θ * (P_r.t * ‖P_r.matG (r + z) i j‖ ^ 2) +
          M_A ^ 2 * (Real.sqrt P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖) *
            (Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) := fun j => by
        dsimp only [Δ_off]
        by_cases hij : i = j
        · rw [ite_eq_left hij, norm_zero]; positivity
        · rw [ite_eq_right hij, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          have hrew : P_r.siteA (r + z) i * (P_r.matG (r + z) i j) ^ 2 * P_r.siteA (r + z) j -
              P_r.siteA r i * (P_r.matG r i j) ^ 2 * P_r.siteA r j =
              ((P_r.siteA (r + z) i - P_r.siteA r i) * P_r.siteA (r + z) j + P_r.siteA r i * (P_r.siteA (r + z) j - P_r.siteA r j)) * (P_r.matG (r + z) i j) ^ 2 +
              P_r.siteA r i * P_r.siteA r j * ((P_r.matG (r + z) i j - P_r.matG r i j) * (P_r.matG (r + z) i j + P_r.matG r i j)) := by ring
          rw [hrew]
          have hAprod : ‖(P_r.siteA (r + z) i - P_r.siteA r i) * P_r.siteA (r + z) j +
              P_r.siteA r i * (P_r.siteA (r + z) j - P_r.siteA r j)‖ ≤ (M_A + M_A') * L_A * θ := by
            have t1 : ‖(P_r.siteA (r + z) i - P_r.siteA r i) * P_r.siteA (r + z) j‖ ≤ L_A * θ * M_A' := by rw [norm_mul]; exact mul_le_mul (hA_diff i) (hA'_hi j) (norm_nonneg _) (by positivity)
            have t2 : ‖P_r.siteA r i * (P_r.siteA (r + z) j - P_r.siteA r j)‖ ≤ M_A * (L_A * θ) := by rw [norm_mul]; exact mul_le_mul (hA_hi i) (hA_diff j) (norm_nonneg _) hMA
            exact (norm_add_le _ _).trans (by linarith)
          have hGprod : ‖P_r.siteA r i * P_r.siteA r j *
              ((P_r.matG (r + z) i j - P_r.matG r i j) * (P_r.matG (r + z) i j + P_r.matG r i j))‖ ≤
              M_A ^ 2 * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖) := by
            rw [norm_mul, norm_mul, norm_mul]
            exact (mul_le_mul (mul_le_mul (hA_hi i) (hA_hi j) (norm_nonneg _) hMA)
              (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
              (by positivity) (by positivity)).trans_eq (by ring)
          have h1 : P_r.t * ‖((P_r.siteA (r + z) i - P_r.siteA r i) * P_r.siteA (r + z) j +
              P_r.siteA r i * (P_r.siteA (r + z) j - P_r.siteA r j)) * (P_r.matG (r + z) i j) ^ 2‖ ≤
              (M_A + M_A') * L_A * θ * (P_r.t * ‖P_r.matG (r + z) i j‖ ^ 2) := by
            rw [norm_mul, norm_pow]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAprod (sq_nonneg _)) ht0.le).trans_eq (by ring)
          have h2 : P_r.t * ‖P_r.siteA r i * P_r.siteA r j *
              ((P_r.matG (r + z) i j - P_r.matG r i j) * (P_r.matG (r + z) i j + P_r.matG r i j))‖ ≤
              M_A ^ 2 * (Real.sqrt P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖) *
                (Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) := by
            have := mul_le_mul_of_nonneg_left hGprod ht0.le
            calc _ ≤ P_r.t * (M_A ^ 2 * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ *
                    (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) := this
              _ = _ := by
                have hst : Real.sqrt P_r.t * Real.sqrt P_r.t = P_r.t := Real.mul_self_sqrt ht0.le
                calc _ = (Real.sqrt P_r.t * Real.sqrt P_r.t) * (M_A ^ 2 * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ *
                      (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) := by rw [hst]
                  _ = _ := by ring
          exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht0.le).trans (by rw [mul_add]; exact add_le_add h1 h2)
      have hsum1 : ∑ j : Ω, P_r.t * ‖P_r.matG (r + z) i j‖ ^ 2 ≤ 4 * C_G ^ 2 := by
        have hsq := sq_le_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg P_r.t) (Traces.vecNorm_nonneg (fun j => P_r.matG (r + z) i j))]) (hG'_row i)
        rw [mul_pow, Real.sq_sqrt ht0.le, Traces.vecNorm_sq] at hsq; unfold Traces.vecNormSq at hsq; rw [Finset.mul_sum] at hsq; linarith
      have hsum2 : ∑ j : Ω, (Real.sqrt P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖) *
          (Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) ≤
          ((2 / c_r) * C_G * θ) * (3 * C_G) := by
        have hcs := Traces.real_sum_mul_sq_le Finset.univ
          (fun j : Ω => Real.sqrt P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖)
          (fun j : Ω => Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖))
        have hA_eq : Real.sqrt (∑ j : Ω, (Real.sqrt P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖) ^ 2) =
            Real.sqrt P_r.t * Traces.vecNorm (fun j => P_r.matG (r + z) i j - P_r.matG r i j) := by
          unfold Traces.vecNorm Traces.vecNormSq; rw [← Real.sqrt_mul ht0.le, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [mul_pow, Real.sq_sqrt ht0.le]
        have hB_le : Real.sqrt (∑ j : Ω, (Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) ^ 2) ≤ 3 * C_G := by
          have htri := Traces.vecNorm_add_le (fun j : Ω => ((‖P_r.matG (r + z) i j‖ : ℝ) : ℂ)) (fun j : Ω => ((‖P_r.matG r i j‖ : ℝ) : ℂ))
          have hlhs : Real.sqrt (∑ j : Ω, (Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) ^ 2) =
              Real.sqrt P_r.t * Traces.vecNorm ((fun j : Ω => ((‖P_r.matG (r + z) i j‖ : ℝ) : ℂ)) +
                (fun j : Ω => ((‖P_r.matG r i j‖ : ℝ) : ℂ))) := by
            unfold Traces.vecNorm Traces.vecNormSq; rw [← Real.sqrt_mul ht0.le, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, Real.sq_sqrt ht0.le, Pi.add_apply, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          have hn1 : Traces.vecNorm (fun j : Ω => ((‖P_r.matG (r + z) i j‖ : ℝ) : ℂ)) =
              Traces.vecNorm (fun j => P_r.matG (r + z) i j) := by
            unfold Traces.vecNorm Traces.vecNormSq; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp
          have hn2 : Traces.vecNorm (fun j : Ω => ((‖P_r.matG r i j‖ : ℝ) : ℂ)) =
              Traces.vecNorm (fun j => P_r.matG r i j) := by
            unfold Traces.vecNorm Traces.vecNormSq; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp
          rw [hlhs]; rw [hn1, hn2] at htri; have hmul := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg P_r.t); linarith [hG'_row i, hG_row i]
        have hle_sqrt : ∑ j : Ω, (Real.sqrt P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖) *
            (Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) ≤
            Real.sqrt (∑ j : Ω, (Real.sqrt P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖) ^ 2) *
            Real.sqrt (∑ j : Ω, (Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) ^ 2) := by
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact Real.le_sqrt_of_sq_le hcs
        rw [hA_eq] at hle_sqrt; exact hle_sqrt.trans (mul_le_mul (hdG_row i) hB_le (Real.sqrt_nonneg _) (by positivity))
      calc ∑ j : Ω, ‖Δ_off i j‖
          ≤ ∑ j : Ω, ((M_A + M_A') * L_A * θ * (P_r.t * ‖P_r.matG (r + z) i j‖ ^ 2) +
              M_A ^ 2 * ((Real.sqrt P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖) * (Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)))) :=
            Finset.sum_le_sum fun j _ => (hpt j).trans_eq (by ring)
        _ = (M_A + M_A') * L_A * θ * (∑ j : Ω, P_r.t * ‖P_r.matG (r + z) i j‖ ^ 2) +
              M_A ^ 2 * ∑ j : Ω, (Real.sqrt P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖) *
                (Real.sqrt P_r.t * (‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖)) := by
            rw [Finset.sum_add_distrib]; congr 1 <;> rw [← Finset.mul_sum]
        _ ≤ (M_A + M_A') * L_A * θ * (4 * C_G ^ 2) + M_A ^ 2 * (((2 / c_r) * C_G * θ) * (3 * C_G)) :=
            add_le_add (mul_le_mul_of_nonneg_left hsum1 (by positivity)) (mul_le_mul_of_nonneg_left hsum2 (sq_nonneg M_A))
        _ = (4 * (M_A + M_A') * L_A * C_G ^ 2 + 6 * M_A ^ 2 * C_G ^ 2 / c_r) * θ := by ring
  have hK_op : Traces.OpNormLe (P_r.matK (r + z) - P_r.matK r) Δ_K := by rw [hK_split]; exact Traces.opNormLe_add hdiag_op hoff_op
  refine ⟨hK_op, ?_⟩
  have hB_eq : P_r.matB (r + z) = P_r.matB r + ((1 : ℂ) / 2) • (P_r.matK (r + z) - P_r.matK r) := by unfold ResetGeom.ResetParams.matB; ext i j; simp; ring
  have hhalf : Traces.OpNormLe (((1 : ℂ) / 2) • (P_r.matK (r + z) - P_r.matK r)) (Δ_K / 2) := by
    have h := Traces.opNormLe_smul ((1 : ℂ) / 2) hK_op; have hn : ‖((1 : ℂ) / 2)‖ = 1 / 2 := by norm_num
    rw [hn] at h; exact Traces.opNormLe_mono h (by linarith)
  rw [hB_eq]; exact Traces.opNormLe_add hB_pre hhalf

/-- **Post-Reset Fourth-Moment Cap Stability**: interpolating `matG_diff_l2_and_max_le` gives `‖√t (G' - G)_i‖₄ ≤ √(4 C_G C_row² / c_r) · t^{1/4} · B_+(z)`, and `SweepCommit.l4_norm_add_le` propagates the off-diagonal fourth sum directly! -/
theorem postReset_fourth_cap {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P_r : ResetGeom.ResetParams Ω) (r z : Ω → ℂ) {c_r A_min M_G M_A' L_A θ ψ H_pre : ℝ}
    (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA' : 0 ≤ M_A') (hLA : 0 ≤ L_A) (hθ0 : 0 ≤ θ) (hθc : θ ≤ c_r / 2) (hψ0 : 0 ≤ ψ) (hHpre : 0 ≤ H_pre)
    (hz : ‖z‖ ≤ θ) (hBP : ResetGeom.ResetParams.weightedBPlus (P_r.matF r) P_r.t z ≤ ψ) (hr_im : ∀ i, c_r ≤ (r i).im) (hA_lo : ∀ i, A_min ≤ ‖P_r.siteA r i‖)
    (hA'_hi : ∀ i, ‖P_r.siteA (r + z) i‖ ≤ M_A') (hA_diff : ∀ i, ‖P_r.siteA (r + z) i - P_r.siteA r i‖ ≤ L_A * θ) (hGdiag : ∀ i, ‖P_r.matG r i i‖ ≤ M_G)
    (hH_in : ∀ i : Ω, ∑ j : Ω, (if j = i then (0 : ℝ) else (P_r.matF r i j) ^ 2) ≤ H_pre) :
    let C_row : ℝ := max (1 / A_min) M_G; let C_G : ℝ := Real.sqrt (M_G / c_r); let C_4 : ℝ := M_A' * Real.sqrt (4 * C_G * C_row ^ 2 / c_r)
    ∀ i : Ω, (∑ j : Ω, if j = i then (0 : ℝ) else (P_r.matF (r + z) i j) ^ 2) ^ (1 / 4 : ℝ) ≤ (1 + (L_A / A_min) * θ) * H_pre ^ (1 / 4 : ℝ) + C_4 * P_r.t ^ (1 / 4 : ℝ) * ψ := by
  intro C_row C_G C_4 i; have ht0 : 0 < P_r.t := P_r.ht; have hCR_nn : 0 ≤ C_row := le_trans (by positivity) (le_max_left _ _); have hCG_nn : 0 ≤ C_G := Real.sqrt_nonneg _
  have hdiff := P_r.matG_diff_l2_and_max_le r z hcr hAmin hMG hr_im (hz.trans hθc) hA_lo hGdiag
  let u' : Ω → ℂ := fun j => if j = i then 0 else ((Real.sqrt P_r.t * Real.sqrt ‖P_r.siteA (r + z) i‖ * Real.sqrt ‖P_r.siteA (r + z) j‖ : ℝ) : ℂ) * P_r.matG (r + z) i j
  let u_sc : Ω → ℂ := fun j => if j = i then 0 else ((Real.sqrt P_r.t * Real.sqrt ‖P_r.siteA (r + z) i‖ * Real.sqrt ‖P_r.siteA (r + z) j‖ : ℝ) : ℂ) * P_r.matG r i j
  let u_df : Ω → ℂ := fun j => if j = i then 0 else
    ((Real.sqrt P_r.t * Real.sqrt ‖P_r.siteA (r + z) i‖ * Real.sqrt ‖P_r.siteA (r + z) j‖ : ℝ) : ℂ) * (P_r.matG (r + z) i j - P_r.matG r i j)
  have hu'_eq : ∀ j, u' j = u_sc j + u_df j := fun j => by dsimp only [u', u_sc, u_df]; by_cases h : j = i <;> simp [h]; ring
  have hF'_eq : ∀ j, (if j = i then (0 : ℝ) else (P_r.matF (r + z) i j) ^ 2) = ‖u' j‖ ^ 4 := fun j => by
    dsimp only [u']
    by_cases hji : j = i
    · simp [hji]
    · have hij : i ≠ j := Ne.symm hji
      simp only [hji, ↓reduceIte, ResetGeom.ResetParams.matF, ResetGeom.ResetParams.matK, hij,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : (Real.sqrt P_r.t * Real.sqrt ‖P_r.siteA (r + z) i‖ * Real.sqrt ‖P_r.siteA (r + z) j‖ *
          ‖P_r.matG (r + z) i j‖) ^ 2 =
          P_r.t * ‖P_r.siteA (r + z) i‖ * ‖P_r.matG (r + z) i j‖ ^ 2 * ‖P_r.siteA (r + z) j‖ := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]; ring
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  have hratio : ∀ k : Ω, ‖P_r.siteA (r + z) k‖ ≤ (1 + (L_A / A_min) * θ) * ‖P_r.siteA r k‖ := fun k => by
    have htri := norm_add_le (P_r.siteA r k) (P_r.siteA (r + z) k - P_r.siteA r k); rw [add_sub_cancel] at htri
    have h1 : L_A * θ ≤ (L_A / A_min) * θ * ‖P_r.siteA r k‖ := by
      have := mul_le_mul_of_nonneg_left (hA_lo k) (show 0 ≤ (L_A / A_min) * θ by positivity)
      calc L_A * θ = (L_A / A_min) * θ * A_min := by field_simp [hAmin.ne']
        _ ≤ _ := this
    linarith [hA_diff k]
  have hu_sc_le : (∑ j : Ω, ‖u_sc j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ (1 + (L_A / A_min) * θ) * H_pre ^ (1 / 4 : ℝ) := by
    have hsum : ∑ j : Ω, ‖u_sc j‖ ^ 4 ≤ (1 + (L_A / A_min) * θ) ^ 4 * H_pre := by
      calc ∑ j : Ω, ‖u_sc j‖ ^ 4
          ≤ ∑ j : Ω, (1 + (L_A / A_min) * θ) ^ 4 * (if j = i then (0 : ℝ) else (P_r.matF r i j) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            dsimp only [u_sc]
            by_cases hji : j = i
            · simp [hji]
            · have hij : i ≠ j := Ne.symm hji
              simp only [hji, ↓reduceIte, ResetGeom.ResetParams.matF, ResetGeom.ResetParams.matK, hij,
                norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
                abs_of_nonneg (Real.sqrt_nonneg _)]
              have hsq : (Real.sqrt P_r.t * Real.sqrt ‖P_r.siteA (r + z) i‖ * Real.sqrt ‖P_r.siteA (r + z) j‖ *
                  ‖P_r.matG r i j‖) ^ 2 =
                  P_r.t * ‖P_r.siteA (r + z) i‖ * ‖P_r.siteA (r + z) j‖ * ‖P_r.matG r i j‖ ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
              have hprod : P_r.t * ‖P_r.siteA (r + z) i‖ * ‖P_r.siteA (r + z) j‖ * ‖P_r.matG r i j‖ ^ 2 ≤
                  (1 + (L_A / A_min) * θ) ^ 2 * (P_r.t * ‖P_r.siteA r i‖ * ‖P_r.matG r i j‖ ^ 2 * ‖P_r.siteA r j‖) := by
                have hm := mul_le_mul (hratio i) (hratio j) (norm_nonneg _) (by positivity)
                calc _ = (‖P_r.siteA (r + z) i‖ * ‖P_r.siteA (r + z) j‖) * (P_r.t * ‖P_r.matG r i j‖ ^ 2) := by ring
                  _ ≤ ((1 + (L_A / A_min) * θ) * ‖P_r.siteA r i‖ * ((1 + (L_A / A_min) * θ) * ‖P_r.siteA r j‖)) *
                        (P_r.t * ‖P_r.matG r i j‖ ^ 2) :=
                      mul_le_mul_of_nonneg_right hm (mul_nonneg ht0.le (sq_nonneg _))
                  _ = _ := by ring
              calc _ ≤ ((1 + (L_A / A_min) * θ) ^ 2 * (P_r.t * ‖P_r.siteA r i‖ * ‖P_r.matG r i j‖ ^ 2 * ‖P_r.siteA r j‖)) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hprod 2
                _ = _ := by ring
        _ = (1 + (L_A / A_min) * θ) ^ 4 * ∑ j : Ω, (if j = i then (0 : ℝ) else (P_r.matF r i j) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ (1 + (L_A / A_min) * θ) ^ 4 * H_pre := mul_le_mul_of_nonneg_left (hH_in i) (by positivity)
    calc (∑ j : Ω, ‖u_sc j‖ ^ 4) ^ (1 / 4 : ℝ)
        ≤ ((1 + (L_A / A_min) * θ) ^ 4 * H_pre) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum (by norm_num)
      _ = ((1 + (L_A / A_min) * θ) ^ 4) ^ (1 / 4 : ℝ) * H_pre ^ (1 / 4 : ℝ) := Real.mul_rpow (by positivity) hHpre
      _ = (1 + (L_A / A_min) * θ) * H_pre ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 + (L_A / A_min) * θ)]; norm_num
  have hu_df_le : (∑ j : Ω, ‖u_df j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ C_4 * P_r.t ^ (1 / 4 : ℝ) * ψ := by
    have hmax : ∀ j : Ω, ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ≤ 2 * C_G * C_row * ψ := fun j => (hdiff.2.1 i j).trans (mul_le_mul_of_nonneg_left hBP (by positivity))
    have hl2_sq : P_r.t * ∑ j : Ω, ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2 ≤ ((2 / c_r) * C_row * ψ) ^ 2 := by
      have h1 := (hdiff.1 i).trans (mul_le_mul_of_nonneg_left hBP (by positivity)); have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg P_r.t) (Traces.vecNorm_nonneg _)) h1 2
      rw [mul_pow, Real.sq_sqrt ht0.le, Traces.vecNorm_sq] at hsq; exact hsq
    have hsum4 : ∑ j : Ω, ‖u_df j‖ ^ 4 ≤ (C_4 * P_r.t ^ (1 / 4 : ℝ) * ψ) ^ 4 := by
      have hterm : ∀ j : Ω, ‖u_df j‖ ^ 4 ≤ M_A' ^ 4 * P_r.t * (2 * C_G * C_row * ψ) ^ 2 *
          (P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2) := fun j => by
        dsimp only [u_df]
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, norm_zero, zero_pow (by norm_num : 4 ≠ 0)]; positivity
        · simp only [hji, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          have hsq : (Real.sqrt P_r.t * Real.sqrt ‖P_r.siteA (r + z) i‖ * Real.sqrt ‖P_r.siteA (r + z) j‖) ^ 2 =
              P_r.t * ‖P_r.siteA (r + z) i‖ * ‖P_r.siteA (r + z) j‖ := by
            rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
          have hpow4 : (Real.sqrt P_r.t * Real.sqrt ‖P_r.siteA (r + z) i‖ * Real.sqrt ‖P_r.siteA (r + z) j‖ *
              ‖P_r.matG (r + z) i j - P_r.matG r i j‖) ^ 4 =
              (P_r.t * ‖P_r.siteA (r + z) i‖ * ‖P_r.siteA (r + z) j‖) ^ 2 *
              ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2 * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2 := by
            rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; ring
          rw [hpow4]
          have hA2 : (‖P_r.siteA (r + z) i‖ * ‖P_r.siteA (r + z) j‖) ^ 2 ≤ M_A' ^ 4 := by
            have := mul_le_mul (hA'_hi i) (hA'_hi j) (norm_nonneg _) hMA'; exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
          have hG2 := pow_le_pow_left₀ (norm_nonneg _) (hmax j) 2
          calc (P_r.t * ‖P_r.siteA (r + z) i‖ * ‖P_r.siteA (r + z) j‖) ^ 2 *
                ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2 * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2
              = (‖P_r.siteA (r + z) i‖ * ‖P_r.siteA (r + z) j‖) ^ 2 * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2 * (P_r.t * (P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2)) := by ring
            _ ≤ M_A' ^ 4 * (2 * C_G * C_row * ψ) ^ 2 *
                (P_r.t * (P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hA2 hG2 (sq_nonneg _) (by positivity)) (by positivity)
            _ = _ := by ring
      calc ∑ j : Ω, ‖u_df j‖ ^ 4
          ≤ ∑ j : Ω, M_A' ^ 4 * P_r.t * (2 * C_G * C_row * ψ) ^ 2 * (P_r.t * ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2) := Finset.sum_le_sum fun j _ => hterm j
        _ = M_A' ^ 4 * P_r.t * (2 * C_G * C_row * ψ) ^ 2 * (P_r.t * ∑ j : Ω, ‖P_r.matG (r + z) i j - P_r.matG r i j‖ ^ 2) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ M_A' ^ 4 * P_r.t * (2 * C_G * C_row * ψ) ^ 2 * ((2 / c_r) * C_row * ψ) ^ 2 := mul_le_mul_of_nonneg_left hl2_sq (by positivity)
        _ = (C_4 * P_r.t ^ (1 / 4 : ℝ) * ψ) ^ 4 := by
            dsimp only [C_4]; have ht4 : (P_r.t ^ (1 / 4 : ℝ)) ^ 4 = P_r.t := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
            have hsq4 : (Real.sqrt (4 * C_G * C_row ^ 2 / c_r)) ^ 4 = (4 * C_G * C_row ^ 2 / c_r) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
            conv_rhs => rw [mul_pow, mul_pow, mul_pow, ht4, hsq4]
            field_simp [hcr.ne']; ring
    calc (∑ j : Ω, ‖u_df j‖ ^ 4) ^ (1 / 4 : ℝ)
        ≤ ((C_4 * P_r.t ^ (1 / 4 : ℝ) * ψ) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum4 (by norm_num)
      _ = C_4 * P_r.t ^ (1 / 4 : ℝ) * ψ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ C_4 * P_r.t ^ (1 / 4 : ℝ) * ψ)]; norm_num
  calc (∑ j : Ω, if j = i then (0 : ℝ) else (P_r.matF (r + z) i j) ^ 2) ^ (1 / 4 : ℝ)
      = (∑ j : Ω, ‖u_sc j + u_df j‖ ^ 4) ^ (1 / 4 : ℝ) := by congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hF'_eq j, hu'_eq j]
    _ ≤ (∑ j : Ω, ‖u_sc j‖ ^ 4) ^ (1 / 4 : ℝ) + (∑ j : Ω, ‖u_df j‖ ^ 4) ^ (1 / 4 : ℝ) := SweepCommit.l4_norm_add_le u_sc u_df
    _ ≤ (1 + (L_A / A_min) * θ) * H_pre ^ (1 / 4 : ℝ) + C_4 * P_r.t ^ (1 / 4 : ℝ) * ψ := add_le_add hu_sc_le hu_df_le

/-- Torus `ℓ∞` distance is bounded by torus `ℓ¹` distance (`d_∞ ≤ d_1`). -/
lemma torusLinfDist_le_torusL1Dist {L : ℕ} [NeZero L] (x y : Torus3D L) : ResetGeom.torusLinfDist L x y ≤ ResetGeom.torusL1Dist L x y := by
  unfold ResetGeom.torusLinfDist ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]; omega

/-- **Post-Reset Spatial Off-Diagonal Decay Stability**: splits at `d_∞(i, j) ≤ t^{-3}` (near: `matG_diff_l2_and_max_le` with `(1 + d_∞)^β ≤ 2 t^{-3β}`) vs `d_∞(i, j) > t^{-3}` (far: `globalStageState_exp_active_tail` + `collapsed_metric` + `v^3/6 ≤ exp v`)! -/
theorem postReset_spatial_decay {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st_pre : GlobalStageState L) (ht : 0 < st_pre.t) (ht1 : st_pre.t ≤ 1) (hℓ : ∀ i ∈ st_pre.activeSet, 0 < (st_pre.site i).ℓ)
    (hTT : IsUnit (termBlockReal st_pre).det) (z rStoredNew : {i // i ∈ st_pre.activeSet} → ℂ) {c_r A_min M_G M_A' L_A θ ψ C_sp_pre C_sp_out C_met : ℝ}
    (hcr : 0 < c_r) (hcr12 : st_pre.t * (c_r / 2) ≤ 12) (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA' : 0 ≤ M_A') (hLA : 0 ≤ L_A)
    (hθ0 : 0 ≤ θ) (hθc : θ ≤ c_r / 2) (hψ0 : 0 ≤ ψ) (_hCsp_pre : 0 ≤ C_sp_pre) (_hCmet : 0 ≤ C_met) (hz : ‖z‖ ≤ θ) (hBP : ResetGeom.ResetParams.weightedBPlus st_pre.activeF st_pre.t z ≤ ψ)
    (hr_im : ∀ i ∈ st_pre.activeSet, c_r ≤ (st_pre.site i).rExact.im) (hA_lo : ∀ i ∈ st_pre.activeSet, A_min ≤ ‖st_pre.siteA i‖) (hGdiag : ∀ i ∈ st_pre.activeSet, ‖st_pre.fullRes i i‖ ≤ M_G)
    (hA'_hi : ∀ i : {x // x ∈ st_pre.activeSet}, ‖(stageResetParams st_pre ht hℓ hTT).siteA (fun k => (st_pre.site k.1).rExact + z k) i‖ ≤ M_A')
    (hA_diff : ∀ i : {x // x ∈ st_pre.activeSet}, ‖(stageResetParams st_pre ht hℓ hTT).siteA (fun k => (st_pre.site k.1).rExact + z k) i - st_pre.siteA i.1‖ ≤ L_A * θ)
    (hsp_pre : ∀ i ∈ st_pre.activeSet, ∀ j ∈ st_pre.activeSet, i ≠ j → st_pre.activeOffDiagWnorm i j ≤ C_sp_pre * (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (-Freedman.betaPar))
    (hmetric : ∀ x y : Torus3D L, (ResetGeom.torusL1Dist L x y : ℝ) / 2 - C_met * st_pre.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist L st_pre.terminalSet x y)
    (hnear : let C_row := max (1 / A_min) M_G
      let C_G := Real.sqrt (M_G / c_r)
      (1 + (L_A / A_min) * θ) * C_sp_pre + 4 * M_A' * C_G * C_row * st_pre.t ^ (-3 * Freedman.betaPar) * ψ ≤ C_sp_out)
    (hmet_far : C_met * st_pre.t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * st_pre.t ^ (-3 : ℝ))
    (hfar : M_A' * (4 / (st_pre.t * (c_r / 2))) * (384 / (c_r * st_pre.t)) * (6 / ((c_r / 384) * st_pre.t ^ (-2 : ℝ)) ^ 3) ≤ C_sp_out) :
    let r_pre : {x // x ∈ st_pre.activeSet} → ℂ := fun i => (st_pre.site i.1).rExact; let st_post := updateActiveR st_pre (r_pre + z) rStoredNew
    ∀ i ∈ st_post.activeSet, ∀ j ∈ st_post.activeSet, i ≠ j →
      st_post.activeOffDiagWnorm i j ≤ C_sp_out * (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (-Freedman.betaPar) := by
  intro r_pre st_post i hi j hj hij; let P_r := stageResetParams st_pre ht hℓ hTT; have hr_pre_pos : ∀ k : {x // x ∈ st_pre.activeSet}, 0 < (r_pre k).im := fun k => lt_of_lt_of_le hcr (hr_im k.1 k.2)
  have hr_post_im : ∀ k : {x // x ∈ st_pre.activeSet}, c_r / 2 ≤ ((r_pre + z) k).im := fun k => by
    simp only [Pi.add_apply, Complex.add_im]; linarith [hr_im k.1 k.2, (abs_le.1 (Complex.abs_im_le_norm (z k))).1, (norm_le_pi_norm z k).trans hz]
  have hr_post_pos : ∀ k : {x // x ∈ st_pre.activeSet}, 0 < ((r_pre + z) k).im := fun k => lt_of_lt_of_le (by linarith) (hr_post_im k)
  have hbr_pre := stage_schur_bridge hL st_pre ht hℓ hTT (fun k hk => lt_of_lt_of_le hcr (hr_im k hk))
  have hbr_post := updateActiveR_schur_bridge hL st_pre ht hℓ hTT (r_pre + z) rStoredNew hr_post_pos; set d_inf : ℝ := (ResetGeom.torusLinfDist L i j : ℝ); have hd_nn : 0 ≤ d_inf := Nat.cast_nonneg _
  have h1d_pos : 0 < 1 + d_inf := by linarith
  have hβ0 : 0 < Freedman.betaPar := by unfold Freedman.betaPar; norm_num
  have hβ1 : Freedman.betaPar ≤ 1 := by unfold Freedman.betaPar; norm_num
  rw [Real.rpow_neg h1d_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1d_pos _)]
  by_cases hd_near : d_inf ≤ st_pre.t ^ (-3 : ℝ)
  · -- Near regime: `d_∞ ≤ t^{-3}`
    have hdiff := P_r.matG_diff_l2_and_max_le r_pre z hcr hAmin hMG (fun k => hr_im k.1 k.2)
      (hz.trans hθc) (fun k => by rw [← hbr_pre.2.2.2.1 k]; exact hA_lo k.1 k.2)
      (fun k => by rw [← hbr_pre.2.2.1 k k]; exact hGdiag k.1 k.2)
    have hBP' : ResetGeom.ResetParams.weightedBPlus (P_r.matF r_pre) P_r.t z ≤ ψ := by
      have hPt : P_r.t = st_pre.t := rfl; rw [← hbr_pre.2.2.2.2.2.2.2.1, hPt]; exact hBP
    have hGdiff_ij : ‖st_post.fullRes i j - st_pre.fullRes i j‖ ≤
        2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * ψ := by
      have h1 := (hdiff.2.1 ⟨i, hi⟩ ⟨j, hj⟩).trans (mul_le_mul_of_nonneg_left hBP' (by
        have : 0 ≤ max (1 / A_min) M_G := le_trans (by positivity) (le_max_left _ _); positivity))
      rwa [← hbr_post.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩, ← hbr_pre.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩] at h1
    have hA_ratio : ∀ k (hk : k ∈ st_pre.activeSet),
        ‖st_post.siteA k‖ ≤ (1 + (L_A / A_min) * θ) * ‖st_pre.siteA k‖ := fun k hk => by
      have htri := norm_add_le (st_pre.siteA k) (st_post.siteA k - st_pre.siteA k); rw [add_sub_cancel] at htri
      have hd : ‖st_post.siteA k - st_pre.siteA k‖ ≤ L_A * θ := by rw [hbr_post.2.2.2.1 ⟨k, hk⟩]; exact hA_diff ⟨k, hk⟩
      have h1 : L_A * θ ≤ (L_A / A_min) * θ * ‖st_pre.siteA k‖ := by
        calc L_A * θ = (L_A / A_min) * θ * A_min := by field_simp [hAmin.ne']
          _ ≤ (L_A / A_min) * θ * ‖st_pre.siteA k‖ := mul_le_mul_of_nonneg_left (hA_lo k hk) (by positivity)
      linarith
    have hsqA_ratio : ∀ k (hk : k ∈ st_pre.activeSet),
        Real.sqrt ‖st_post.siteA k‖ ≤ Real.sqrt (1 + (L_A / A_min) * θ) * Real.sqrt ‖st_pre.siteA k‖ := fun k hk =>
      (Real.sqrt_le_sqrt (hA_ratio k hk)).trans_eq (Real.sqrt_mul (by positivity) _)
    have hsqA'_hi : ∀ k (hk : k ∈ st_pre.activeSet), Real.sqrt ‖st_post.siteA k‖ ≤ Real.sqrt M_A' := fun k hk => Real.sqrt_le_sqrt (by rw [hbr_post.2.2.2.1 ⟨k, hk⟩]; exact hA'_hi ⟨k, hk⟩)
    have hW_tri : st_post.activeOffDiagWnorm i j ≤
        (1 + (L_A / A_min) * θ) * st_pre.activeOffDiagWnorm i j +
        M_A' * (2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * ψ) := by
      unfold GlobalStageState.activeOffDiagWnorm
      have hG_tri : ‖st_post.fullRes i j‖ ≤ ‖st_pre.fullRes i j‖ + ‖st_post.fullRes i j - st_pre.fullRes i j‖ := by
        have := norm_add_le (st_pre.fullRes i j) (st_post.fullRes i j - st_pre.fullRes i j); rwa [add_sub_cancel] at this
      have hprod_split : Real.sqrt ‖st_post.siteA i‖ * ‖st_post.fullRes i j‖ * Real.sqrt ‖st_post.siteA j‖ ≤
          (Real.sqrt ‖st_post.siteA i‖ * Real.sqrt ‖st_post.siteA j‖) * ‖st_pre.fullRes i j‖ +
          (Real.sqrt ‖st_post.siteA i‖ * Real.sqrt ‖st_post.siteA j‖) * ‖st_post.fullRes i j - st_pre.fullRes i j‖ := by
        have := mul_le_mul_of_nonneg_left hG_tri (mul_nonneg (Real.sqrt_nonneg ‖st_post.siteA i‖) (Real.sqrt_nonneg ‖st_post.siteA j‖)); linarith
      have ht1 : Real.sqrt ‖st_post.siteA i‖ * Real.sqrt ‖st_post.siteA j‖ ≤
          (1 + (L_A / A_min) * θ) * (Real.sqrt ‖st_pre.siteA i‖ * Real.sqrt ‖st_pre.siteA j‖) := by
        calc _ ≤ (Real.sqrt (1 + (L_A / A_min) * θ) * Real.sqrt ‖st_pre.siteA i‖) *
              (Real.sqrt (1 + (L_A / A_min) * θ) * Real.sqrt ‖st_pre.siteA j‖) :=
            mul_le_mul (hsqA_ratio i hi) (hsqA_ratio j hj) (Real.sqrt_nonneg _) (by positivity)
          _ = (Real.sqrt (1 + (L_A / A_min) * θ) * Real.sqrt (1 + (L_A / A_min) * θ)) * (Real.sqrt ‖st_pre.siteA i‖ * Real.sqrt ‖st_pre.siteA j‖) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (by positivity : 0 ≤ 1 + (L_A / A_min) * θ)]
      have ht2 : Real.sqrt ‖st_post.siteA i‖ * Real.sqrt ‖st_post.siteA j‖ ≤ M_A' := by
        calc _ ≤ Real.sqrt M_A' * Real.sqrt M_A' := mul_le_mul (hsqA'_hi i hi) (hsqA'_hi j hj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = M_A' := Real.mul_self_sqrt hMA'
      have h1 := mul_le_mul_of_nonneg_right ht1 (norm_nonneg (st_pre.fullRes i j)); have h2 := mul_le_mul ht2 hGdiff_ij (norm_nonneg _) hMA'; linarith
    have h1d_beta : (1 + d_inf) ^ Freedman.betaPar ≤ 2 * st_pre.t ^ (-3 * Freedman.betaPar) := by
      have h1le : (1 : ℝ) ≤ st_pre.t ^ (-3 : ℝ) := by rw [Real.rpow_neg ht.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos ht _)).2 (Real.rpow_le_one ht.le ht1 (by norm_num))
      have hsum : 1 + d_inf ≤ 2 * st_pre.t ^ (-3 : ℝ) := by linarith
      calc (1 + d_inf) ^ Freedman.betaPar
          ≤ (2 * st_pre.t ^ (-3 : ℝ)) ^ Freedman.betaPar := Real.rpow_le_rpow h1d_pos.le hsum hβ0.le
        _ = 2 ^ Freedman.betaPar * (st_pre.t ^ (-3 : ℝ)) ^ Freedman.betaPar := Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht.le _)
        _ ≤ 2 * (st_pre.t ^ (-3 : ℝ)) ^ Freedman.betaPar := mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1).trans_eq (Real.rpow_one 2)) (Real.rpow_nonneg (Real.rpow_nonneg ht.le _) _)
        _ = 2 * st_pre.t ^ (-3 * Freedman.betaPar) := by rw [← Real.rpow_mul ht.le]
    have hpre_w : st_pre.activeOffDiagWnorm i j * (1 + d_inf) ^ Freedman.betaPar ≤ C_sp_pre := by
      have h := hsp_pre i hi j hj hij; rwa [Real.rpow_neg h1d_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1d_pos _)] at h
    have hCrow_nn : 0 ≤ max (1 / A_min) M_G := le_trans (by positivity) (le_max_left _ _)
    calc st_post.activeOffDiagWnorm i j * (1 + d_inf) ^ Freedman.betaPar
        ≤ ((1 + (L_A / A_min) * θ) * st_pre.activeOffDiagWnorm i j +
            M_A' * (2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * ψ)) * (1 + d_inf) ^ Freedman.betaPar :=
          mul_le_mul_of_nonneg_right hW_tri (Real.rpow_nonneg h1d_pos.le _)
      _ = (1 + (L_A / A_min) * θ) * (st_pre.activeOffDiagWnorm i j * (1 + d_inf) ^ Freedman.betaPar) +
            (M_A' * (2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * ψ)) * (1 + d_inf) ^ Freedman.betaPar := by ring
      _ ≤ (1 + (L_A / A_min) * θ) * C_sp_pre +
            (M_A' * (2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * ψ)) * (2 * st_pre.t ^ (-3 * Freedman.betaPar)) :=
          add_le_add (mul_le_mul_of_nonneg_left hpre_w (by positivity)) (mul_le_mul_of_nonneg_left h1d_beta (by positivity))
      _ = (1 + (L_A / A_min) * θ) * C_sp_pre + 4 * M_A' * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * st_pre.t ^ (-3 * Freedman.betaPar) * ψ := by ring
      _ ≤ C_sp_out := hnear
  · -- Far regime: `d_∞ > t^{-3}` via `globalStageState_exp_active_tail`!
    push Not at hd_near
    have htail := (globalStageState_exp_active_tail hL st_post ht (by linarith : 0 < c_r / 2) hcr12
      (fun k hk => by
        have hk' : k ∈ st_pre.activeSet := hk; change c_r / 2 ≤ ((updateActiveR st_pre (r_pre + z) rStoredNew).site k).rExact.im; rw [updateActiveR_rExact st_pre _ _ k hk']; exact hr_post_im ⟨k, hk'⟩)
      hbr_post.1 hbr_post.2.1 j).2 hj i hi
    have hcol_ge : (1 / 4 : ℝ) * d_inf ≤ ResetGeom.collapsedDist L st_post.terminalSet j i := by
      have h1 := hmetric j i
      have hd_sym : ResetGeom.torusLinfDist L i j = ResetGeom.torusLinfDist L j i := by
        unfold ResetGeom.torusLinfDist; simp only [ResetGeom.zmodDist_comm]
      have hL1_ge : d_inf ≤ (ResetGeom.torusL1Dist L j i : ℝ) := by dsimp only [d_inf]; rw [hd_sym]; exact_mod_cast torusLinfDist_le_torusL1Dist j i
      change (ResetGeom.torusL1Dist L j i : ℝ) / 2 - C_met * st_pre.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist L st_post.terminalSet j i at h1; linarith
    have h1le_t3 : (1 : ℝ) ≤ st_pre.t ^ (-3 : ℝ) := by rw [Real.rpow_neg ht.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos ht _)).2 (Real.rpow_le_one ht.le ht1 (by norm_num))
    have hd_ge1 : 1 ≤ d_inf := le_trans h1le_t3 hd_near.le; set u : ℝ := (st_pre.t * (c_r / 2) / 24) * ((1 / 4 : ℝ) * d_inf)
    have hu_eq : u / 2 = (c_r / 384) * st_pre.t * d_inf := by dsimp only [u]; ring
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hG_exp : ‖st_post.fullRes i j‖ ≤ (2 / (st_pre.t * (c_r / 2))) * Real.exp (-u) :=
      htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hcol_ge (by positivity)))) (by positivity))
    have h1d_le : (1 + d_inf) ^ Freedman.betaPar ≤ 2 * d_inf := (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + d_inf) hβ1).trans (by rw [Real.rpow_one]; linarith)
    have hexp_half1 : d_inf * Real.exp (-(u / 2)) ≤ 384 / (c_r * st_pre.t) := by
      have hlin : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have hinv : Real.exp (-(u / 2)) ≤ (u / 2)⁻¹ := by rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 hlin
      calc d_inf * Real.exp (-(u / 2)) ≤ d_inf * (u / 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hd_nn
        _ = 384 / (c_r * st_pre.t) := by rw [hu_eq]; field_simp [hcr.ne', ht.ne', (by linarith : d_inf ≠ 0)]
    set v : ℝ := (c_r / 384) * st_pre.t ^ (-2 : ℝ); have hv_pos : 0 < v := by dsimp only [v]; positivity
    have hv_le : v ≤ u / 2 := by
      rw [hu_eq]; dsimp only [v]
      have ht_eq : st_pre.t * st_pre.t ^ (-3 : ℝ) = st_pre.t ^ (-2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one st_pre.t]
        rw [← Real.rpow_add ht]; norm_num
      calc (c_r / 384) * st_pre.t ^ (-2 : ℝ) = (c_r / 384) * st_pre.t * st_pre.t ^ (-3 : ℝ) := by rw [mul_assoc, ht_eq]
        _ ≤ (c_r / 384) * st_pre.t * d_inf := mul_le_mul_of_nonneg_left hd_near.le (by positivity)
    have hexp_half2 : Real.exp (-(u / 2)) ≤ 6 / v ^ 3 := by
      have hsum4 := Real.sum_le_exp_of_nonneg hv_pos.le 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, show Nat.factorial 3 = 6 by decide,
        Nat.cast_one, Nat.cast_ofNat, div_one] at hsum4
      have hv3 : v ^ 3 / 6 ≤ Real.exp v := by nlinarith [sq_nonneg v, hv_pos]
      calc Real.exp (-(u / 2)) ≤ Real.exp (-v) := Real.exp_le_exp.2 (neg_le_neg hv_le)
        _ = (Real.exp v)⁻¹ := Real.exp_neg v
        _ ≤ (v ^ 3 / 6)⁻¹ := (inv_le_inv₀ (Real.exp_pos v) (by positivity)).2 hv3
        _ = 6 / v ^ 3 := by field_simp [hv_pos.ne']
    have hsqA'_hi : ∀ k (hk : k ∈ st_pre.activeSet), Real.sqrt ‖st_post.siteA k‖ ≤ Real.sqrt M_A' := fun k hk => Real.sqrt_le_sqrt (by rw [hbr_post.2.2.2.1 ⟨k, hk⟩]; exact hA'_hi ⟨k, hk⟩)
    have hW_le : st_post.activeOffDiagWnorm i j ≤ M_A' * ((2 / (st_pre.t * (c_r / 2))) * Real.exp (-u)) := by
      unfold GlobalStageState.activeOffDiagWnorm
      have ht2 : Real.sqrt ‖st_post.siteA i‖ * Real.sqrt ‖st_post.siteA j‖ ≤ M_A' :=
        (mul_le_mul (hsqA'_hi i hi) (hsqA'_hi j hj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hMA')
      calc Real.sqrt ‖st_post.siteA i‖ * ‖st_post.fullRes i j‖ * Real.sqrt ‖st_post.siteA j‖
          = (Real.sqrt ‖st_post.siteA i‖ * Real.sqrt ‖st_post.siteA j‖) * ‖st_post.fullRes i j‖ := by ring
        _ ≤ M_A' * ((2 / (st_pre.t * (c_r / 2))) * Real.exp (-u)) := mul_le_mul ht2 hG_exp (norm_nonneg _) hMA'
    have hexp_split : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(u / 2)) := by rw [← Real.exp_add]; congr 1; ring
    calc st_post.activeOffDiagWnorm i j * (1 + d_inf) ^ Freedman.betaPar
        ≤ (M_A' * ((2 / (st_pre.t * (c_r / 2))) * Real.exp (-u))) * (2 * d_inf) := mul_le_mul hW_le h1d_le (Real.rpow_nonneg h1d_pos.le _) (by positivity)
      _ = M_A' * (4 / (st_pre.t * (c_r / 2))) * (d_inf * Real.exp (-(u / 2))) * Real.exp (-(u / 2)) := by rw [hexp_split]; ring
      _ ≤ M_A' * (4 / (st_pre.t * (c_r / 2))) * (384 / (c_r * st_pre.t)) * (6 / v ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_half1 (by positivity)) hexp_half2 (Real.exp_pos _).le (by positivity)
      _ ≤ C_sp_out := hfar

/-- Exact algebraic cancellation identity: `D_phys(f) = (t/2) ∑_{i, j} Im(r_i) Im(r_j) |G_{ij}|² |f_i - f_j|²` (`|A_i|` cancels!). -/
lemma portDirichlet_eq_im_r_weighted {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P_r : ResetGeom.ResetParams Ω) (r : Ω → ℂ) (_hr : ∀ i, 0 < (r i).im) (hA : ∀ i, P_r.siteA r i ≠ 0) (f : Ω → ℂ) :
    TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r) f =
      (P_r.t / 2) * ∑ i : Ω, ∑ j : Ω, (r i).im * (r j).im * ‖P_r.matG r i j‖ ^ 2 * ‖f i - f j‖ ^ 2 := by
  unfold TrialUpdates.portDirichlet
  conv_rhs => rw [show P_r.t / 2 = (1 / 2 : ℝ) * P_r.t by ring, mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hAi : ‖P_r.siteA r i‖ ≠ 0 := (norm_pos_iff.2 (hA i)).ne'
    have hAj : ‖P_r.siteA r j‖ ≠ 0 := (norm_pos_iff.2 (hA j)).ne'
    simp only [ResetGeom.ResetParams.pVec, ResetGeom.ResetParams.matF, ResetGeom.ResetParams.matK, hij, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P_r.ht]
    field_simp [hAi, hAj]

/-- Exact Hilbert–Schmidt commutator energy identity: `‖[diag f, G]‖_HS² = ∑_{i, j} |G_{ij}|² |f_i - f_j|²`. -/
lemma hsNormSq_diag_comm {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (G : Matrix Ω Ω ℂ) (f : Ω → ℂ) : Traces.hsNormSq (Matrix.diagonal f * G - G * Matrix.diagonal f) =
      ∑ i : Ω, ∑ j : Ω, ‖G i j‖ ^ 2 * ‖f i - f j‖ ^ 2 := by
  unfold Traces.hsNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; rw [show f i * G i j - G i j * f j = G i j * (f i - f j) by ring, norm_mul, mul_pow]

/-- **Post-Reset Primal & Dual Comparison Form `(A)` Stability**: wiring `ResetParams.commutator_hsNorm_stability` + `SweepCommit.dualForm_comparison_of_primal` proves `(1 - ε_form) D_pre(f) ≤ D_post(f) ≤ (1 + ε_form) D_pre(f)` for EVERY `f`, hence `(1 + ε_form)⁻¹ X_pre(z) ≤ X_post(z) ≤ (1 - ε_form)⁻¹ X_pre(z)` for EVERY neutral `z`, with `ε_form = (5 + 12 (C_r / c_r)²) (θ / c_r)`! -/
theorem postReset_comparison_form_A {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P_r : ResetGeom.ResetParams Ω) (r z : Ω → ℂ) {c_r C_r θ c_lb : ℝ}
    (hcr : 0 < c_r) (hCr : c_r ≤ C_r) (hθ0 : 0 ≤ θ) (hθ4 : θ / c_r ≤ 1 / 4) (hclb : 0 < c_lb) (hz : ‖z‖ ≤ θ) (hr_lo : ∀ i, c_r ≤ (r i).im) (hr_hi : ∀ i, (r i).im ≤ C_r)
    (hA : ∀ i, P_r.siteA r i ≠ 0) (hA' : ∀ i, P_r.siteA (r + z) i ≠ 0) (hε_lt1 : (5 + 12 * (C_r / c_r) ^ 2) * (θ / c_r) < 1)
    (h_lb : ∀ u : Ω → ℂ, (∑ i, u i = 0) → c_lb * Traces.vecNormSq u ≤ SweepCommit.dualForm (TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r)) u) :
    let ε_form : ℝ := (5 + 12 * (C_r / c_r) ^ 2) * (θ / c_r)
    (∀ f : Ω → ℂ, (1 - ε_form) * TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r) f ≤ TrialUpdates.portDirichlet (P_r.pVec (r + z)) (P_r.matF (r + z)) f ∧
      TrialUpdates.portDirichlet (P_r.pVec (r + z)) (P_r.matF (r + z)) f ≤ (1 + ε_form) * TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r) f) ∧
    (∀ u : Ω → ℂ, (∑ i, u i = 0) →
      (1 + ε_form)⁻¹ * SweepCommit.dualForm (TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r)) u ≤ SweepCommit.dualForm (TrialUpdates.portDirichlet (P_r.pVec (r + z)) (P_r.matF (r + z))) u ∧
      SweepCommit.dualForm (TrialUpdates.portDirichlet (P_r.pVec (r + z)) (P_r.matF (r + z))) u ≤
        (1 - ε_form)⁻¹ * SweepCommit.dualForm (TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r)) u) := by
  intro ε_form; have ht0 : 0 < P_r.t := P_r.ht; have hθc : θ ≤ c_r / 2 := by have := (div_le_iff₀ hcr).1 hθ4; linarith
  have hr_pos : ∀ i, 0 < (r i).im := fun i => lt_of_lt_of_le hcr (hr_lo i)
  have hrz_lo : ∀ i, c_r / 2 ≤ ((r + z) i).im := fun i => by
    simp only [Pi.add_apply, Complex.add_im]; linarith [hr_lo i, (abs_le.1 (Complex.abs_im_le_norm (z i))).1, (norm_le_pi_norm z i).trans hz]
  have hrz_pos : ∀ i, 0 < ((r + z) i).im := fun i => lt_of_lt_of_le (by linarith) (hrz_lo i); have hGop : Traces.OpNormLe (P_r.matG r) (P_r.t * c_r)⁻¹ := P_r.matG_opNormLe r hcr hr_lo
  have hG'op : Traces.OpNormLe (P_r.matG (r + z)) (P_r.t * (c_r / 2))⁻¹ := P_r.matG_opNormLe (r + z) (by linarith) hrz_lo
  have hprimal : ∀ f : Ω → ℂ,
      (1 - ε_form) * TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r) f ≤ TrialUpdates.portDirichlet (P_r.pVec (r + z)) (P_r.matF (r + z)) f ∧
      TrialUpdates.portDirichlet (P_r.pVec (r + z)) (P_r.matF (r + z)) f ≤
        (1 + ε_form) * TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r) f := fun f => by
    rw [portDirichlet_eq_im_r_weighted P_r r hr_pos hA f, portDirichlet_eq_im_r_weighted P_r (r + z) hrz_pos hA' f]
    let D_pre : ℝ := (P_r.t / 2) * ∑ i : Ω, ∑ j : Ω, (r i).im * (r j).im * ‖P_r.matG r i j‖ ^ 2 * ‖f i - f j‖ ^ 2
    let D_mid : ℝ := (P_r.t / 2) * ∑ i : Ω, ∑ j : Ω, (r i).im * (r j).im * ‖P_r.matG (r + z) i j‖ ^ 2 * ‖f i - f j‖ ^ 2
    let D_post : ℝ := (P_r.t / 2) * ∑ i : Ω, ∑ j : Ω, ((r + z) i).im * ((r + z) j).im * ‖P_r.matG (r + z) i j‖ ^ 2 * ‖f i - f j‖ ^ 2
    have hDpre_nn : 0 ≤ D_pre := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hr_pos i).le (hr_pos j).le) (sq_nonneg _)) (sq_nonneg _))
    have hDmid_nn : 0 ≤ D_mid := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hr_pos i).le (hr_pos j).le) (sq_nonneg _)) (sq_nonneg _))
    let V : Matrix Ω Ω ℂ := Matrix.diagonal f; let C0 : Matrix Ω Ω ℂ := V * P_r.matG r - P_r.matG r * V; let C1 : Matrix Ω Ω ℂ := V * P_r.matG (r + z) - P_r.matG (r + z) * V
    have hcomm := P_r.commutator_hsNorm_stability r z f hr_pos hrz_pos hGop hG'op
    have hcomm_θ : Traces.hsNorm (C1 - C0) ≤ (θ / c_r) * (2 * Traces.hsNorm C0 + Traces.hsNorm C1) := by
      have h1 : P_r.t * ‖z‖ * ((P_r.t * (c_r / 2))⁻¹ * Traces.hsNorm C0 + (P_r.t * c_r)⁻¹ * Traces.hsNorm C1) =
          (‖z‖ / c_r) * (2 * Traces.hsNorm C0 + Traces.hsNorm C1) := by field_simp [ht0.ne', hcr.ne']
      calc Traces.hsNorm (C1 - C0) ≤ (‖z‖ / c_r) * (2 * Traces.hsNorm C0 + Traces.hsNorm C1) := h1 ▸ hcomm
        _ ≤ (θ / c_r) * (2 * Traces.hsNorm C0 + Traces.hsNorm C1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz hcr.le) (add_nonneg (mul_nonneg (by norm_num) (Traces.hsNorm_nonneg _)) (Traces.hsNorm_nonneg _))
    have hhs_tri : Traces.hsNorm C1 ≤ Traces.hsNorm C0 + Traces.hsNorm (C1 - C0) := by
      have hsq : Traces.hsNormSq C1 ≤ (Traces.hsNorm C0 + Traces.hsNorm (C1 - C0)) ^ 2 := by
        rw [add_sq, Traces.hsNorm_sq, Traces.hsNorm_sq]
        have htr : Traces.hsNormSq C1 ≤ Traces.hsNormSq C0 + 2 * (∑ i : Ω, ∑ j : Ω, ‖C0 i j‖ * ‖(C1 - C0) i j‖) + Traces.hsNormSq (C1 - C0) := by
          unfold Traces.hsNormSq; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 : C1 i j = C0 i j + (C1 - C0) i j := by simp
          have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1 ▸ norm_add_le (C0 i j) ((C1 - C0) i j)) 2; linarith
        have hcs : ∑ i : Ω, ∑ j : Ω, ‖C0 i j‖ * ‖(C1 - C0) i j‖ ≤ Traces.hsNorm C0 * Traces.hsNorm (C1 - C0) := by
          rw [Traces.hsNorm, Traces.hsNorm, ← Real.sqrt_mul (Traces.hsNormSq_nonneg C0)]
          refine Real.le_sqrt_of_sq_le ?_
          have hp : ∑ i : Ω, ∑ j : Ω, ‖C0 i j‖ * ‖(C1 - C0) i j‖ = ∑ p : Ω × Ω, ‖C0 p.1 p.2‖ * ‖(C1 - C0) p.1 p.2‖ := (Fintype.sum_prod_type (fun p : Ω × Ω => ‖C0 p.1 p.2‖ * ‖(C1 - C0) p.1 p.2‖)).symm
          rw [hp]; simpa [Fintype.sum_prod_type, Traces.hsNormSq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × Ω)) (fun p => ‖C0 p.1 p.2‖) (fun p => ‖(C1 - C0) p.1 p.2‖)
        linarith
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (add_nonneg (Traces.hsNorm_nonneg _) (Traces.hsNorm_nonneg _))])
    have hC1_le : Traces.hsNorm C1 ≤ 2 * Traces.hsNorm C0 := by
      have h1 : (1 - θ / c_r) * Traces.hsNorm C1 ≤ (1 + 2 * (θ / c_r)) * Traces.hsNorm C0 := by linarith
      have h2 : (3 / 4 : ℝ) * Traces.hsNorm C1 ≤ (3 / 2 : ℝ) * Traces.hsNorm C0 := by
        have ha : (3 / 4 : ℝ) * Traces.hsNorm C1 ≤ (1 - θ / c_r) * Traces.hsNorm C1 := mul_le_mul_of_nonneg_right (by linarith) (Traces.hsNorm_nonneg _)
        have hb : (1 + 2 * (θ / c_r)) * Traces.hsNorm C0 ≤ (3 / 2 : ℝ) * Traces.hsNorm C0 := mul_le_mul_of_nonneg_right (by linarith) (Traces.hsNorm_nonneg _); linarith
      linarith
    have hdiff_hs : Traces.hsNorm (C1 - C0) ≤ 4 * (θ / c_r) * Traces.hsNorm C0 :=
      hcomm_θ.trans (by
        have := mul_le_mul_of_nonneg_left (show 2 * Traces.hsNorm C0 + Traces.hsNorm C1 ≤ 4 * Traces.hsNorm C0 by linarith) (div_nonneg hθ0 hcr.le); linarith)
    have hC0_le_D : (P_r.t / 2) * c_r ^ 2 * Traces.hsNormSq C0 ≤ D_pre := by
      dsimp only [D_pre, C0, V]; rw [hsNormSq_diag_comm, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      have hrr : c_r ^ 2 ≤ (r i).im * (r j).im := by rw [sq]; exact mul_le_mul (hr_lo i) (hr_lo j) hcr.le (hr_pos i).le
      exact (mul_le_mul_of_nonneg_right hrr (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)
    have hDmid_diff : |D_mid - D_pre| ≤ 12 * (C_r / c_r) ^ 2 * (θ / c_r) * D_pre := by
      have hsub : D_mid - D_pre = (P_r.t / 2) * ∑ i : Ω, ∑ j : Ω,
          (r i).im * (r j).im * (‖P_r.matG (r + z) i j‖ ^ 2 - ‖P_r.matG r i j‖ ^ 2) * ‖f i - f j‖ ^ 2 := by
        dsimp only [D_mid, D_pre]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < P_r.t / 2)]
      have hsum_abs : |∑ i : Ω, ∑ j : Ω, (r i).im * (r j).im * (‖P_r.matG (r + z) i j‖ ^ 2 - ‖P_r.matG r i j‖ ^ 2) * ‖f i - f j‖ ^ 2| ≤
          C_r ^ 2 * (Traces.hsNorm (C1 - C0) * (Traces.hsNorm C1 + Traces.hsNorm C0)) := by
        have htri : |∑ i : Ω, ∑ j : Ω, (r i).im * (r j).im * (‖P_r.matG (r + z) i j‖ ^ 2 - ‖P_r.matG r i j‖ ^ 2) * ‖f i - f j‖ ^ 2| ≤
            C_r ^ 2 * ∑ p : Ω × Ω, ‖(C1 - C0) p.1 p.2‖ * (‖C1 p.1 p.2‖ + ‖C0 p.1 p.2‖) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have hrr : (r i).im * (r j).im ≤ C_r ^ 2 := by rw [sq]; exact mul_le_mul (hr_hi i) (hr_hi j) (hr_pos j).le (by linarith)
          have hC10 : ‖(C1 - C0) i j‖ = ‖P_r.matG (r + z) i j - P_r.matG r i j‖ * ‖f i - f j‖ := by
            dsimp only [C1, C0, V]; simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
            rw [show f i * P_r.matG (r + z) i j - P_r.matG (r + z) i j * f j - (f i * P_r.matG r i j - P_r.matG r i j * f j) = (P_r.matG (r + z) i j - P_r.matG r i j) * (f i - f j) by ring, norm_mul]
          have hC1e : ‖C1 i j‖ = ‖P_r.matG (r + z) i j‖ * ‖f i - f j‖ := by
            dsimp only [C1, V]; simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
            rw [show f i * P_r.matG (r + z) i j - P_r.matG (r + z) i j * f j = P_r.matG (r + z) i j * (f i - f j) by ring, norm_mul]
          have hC0e : ‖C0 i j‖ = ‖P_r.matG r i j‖ * ‖f i - f j‖ := by
            dsimp only [C0, V]; simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
            rw [show f i * P_r.matG r i j - P_r.matG r i j * f j = P_r.matG r i j * (f i - f j) by ring, norm_mul]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hr_pos i), abs_of_pos (hr_pos j), abs_of_nonneg (sq_nonneg ‖f i - f j‖),
            sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hC10, hC1e, hC0e]
          have hdg := abs_norm_sub_norm_le (P_r.matG (r + z) i j) (P_r.matG r i j)
          calc (r i).im * (r j).im * ((‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖) * |‖P_r.matG (r + z) i j‖ - ‖P_r.matG r i j‖|) * ‖f i - f j‖ ^ 2
              ≤ C_r ^ 2 * ((‖P_r.matG (r + z) i j‖ + ‖P_r.matG r i j‖) * ‖P_r.matG (r + z) i j - P_r.matG r i j‖) * ‖f i - f j‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul hrr (mul_le_mul_of_nonneg_left hdg (add_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity) (by positivity)) (sq_nonneg _)
            _ = _ := by ring
        have hcs1 : ∑ p : Ω × Ω, ‖(C1 - C0) p.1 p.2‖ * ‖C1 p.1 p.2‖ ≤ Traces.hsNorm (C1 - C0) * Traces.hsNorm C1 := by
          rw [Traces.hsNorm, Traces.hsNorm, ← Real.sqrt_mul (Traces.hsNormSq_nonneg _)]
          refine Real.le_sqrt_of_sq_le ?_
          simpa [Fintype.sum_prod_type, Traces.hsNormSq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × Ω)) (fun p => ‖(C1 - C0) p.1 p.2‖) (fun p => ‖C1 p.1 p.2‖)
        have hcs0 : ∑ p : Ω × Ω, ‖(C1 - C0) p.1 p.2‖ * ‖C0 p.1 p.2‖ ≤ Traces.hsNorm (C1 - C0) * Traces.hsNorm C0 := by
          rw [Traces.hsNorm, Traces.hsNorm, ← Real.sqrt_mul (Traces.hsNormSq_nonneg _)]
          refine Real.le_sqrt_of_sq_le ?_
          simpa [Fintype.sum_prod_type, Traces.hsNormSq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × Ω)) (fun p => ‖(C1 - C0) p.1 p.2‖) (fun p => ‖C0 p.1 p.2‖)
        have hsum_cs : ∑ p : Ω × Ω, ‖(C1 - C0) p.1 p.2‖ * (‖C1 p.1 p.2‖ + ‖C0 p.1 p.2‖) ≤
            Traces.hsNorm (C1 - C0) * (Traces.hsNorm C1 + Traces.hsNorm C0) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; linarith
        exact htri.trans (mul_le_mul_of_nonneg_left hsum_cs (sq_nonneg _))
      calc (P_r.t / 2) * |∑ i : Ω, ∑ j : Ω, _|
          ≤ (P_r.t / 2) * (C_r ^ 2 * (Traces.hsNorm (C1 - C0) * (Traces.hsNorm C1 + Traces.hsNorm C0))) := mul_le_mul_of_nonneg_left hsum_abs (by positivity)
        _ ≤ (P_r.t / 2) * (C_r ^ 2 * ((4 * (θ / c_r) * Traces.hsNorm C0) * (3 * Traces.hsNorm C0))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul hdiff_hs (by linarith : Traces.hsNorm C1 + Traces.hsNorm C0 ≤ 3 * Traces.hsNorm C0)
                (add_nonneg (Traces.hsNorm_nonneg _) (Traces.hsNorm_nonneg _))
                (mul_nonneg (by positivity) (Traces.hsNorm_nonneg _))) (sq_nonneg _)) (by positivity)
        _ = 12 * (C_r / c_r) ^ 2 * (θ / c_r) * ((P_r.t / 2) * c_r ^ 2 * Traces.hsNormSq C0) := by rw [← Traces.hsNorm_sq C0]; field_simp [hcr.ne']; ring
        _ ≤ 12 * (C_r / c_r) ^ 2 * (θ / c_r) * D_pre := mul_le_mul_of_nonneg_left hC0_le_D (by positivity)
    have hwt_lo : (1 - θ / c_r) ^ 2 * D_mid ≤ D_post := by
      dsimp only [D_mid, D_post]; rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      have hri : (1 - θ / c_r) * (r i).im ≤ ((r + z) i).im := by
        simp only [Pi.add_apply, Complex.add_im]; have hzim := (abs_le.1 ((Complex.abs_im_le_norm (z i)).trans ((norm_le_pi_norm z i).trans hz))).1
        have h1 : θ ≤ (θ / c_r) * (r i).im := by
          calc θ = (θ / c_r) * c_r := by field_simp [hcr.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left (hr_lo i) (div_nonneg hθ0 hcr.le)
        linarith
      have hrj : (1 - θ / c_r) * (r j).im ≤ ((r + z) j).im := by
        simp only [Pi.add_apply, Complex.add_im]; have hzim := (abs_le.1 ((Complex.abs_im_le_norm (z j)).trans ((norm_le_pi_norm z j).trans hz))).1
        have h1 : θ ≤ (θ / c_r) * (r j).im := by
          calc θ = (θ / c_r) * c_r := by field_simp [hcr.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left (hr_lo j) (div_nonneg hθ0 hcr.le)
        linarith
      have hprod := mul_le_mul hri hrj (mul_nonneg (by linarith) (hr_pos j).le) (hrz_pos i).le
      calc (1 - θ / c_r) ^ 2 * ((r i).im * (r j).im * ‖P_r.matG (r + z) i j‖ ^ 2 * ‖f i - f j‖ ^ 2)
          = ((1 - θ / c_r) * (r i).im * ((1 - θ / c_r) * (r j).im)) * (‖P_r.matG (r + z) i j‖ ^ 2 * ‖f i - f j‖ ^ 2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hprod (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)
    have hwt_hi : D_post ≤ (1 + θ / c_r) ^ 2 * D_mid := by
      dsimp only [D_mid, D_post]
      conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hri : ((r + z) i).im ≤ (1 + θ / c_r) * (r i).im := by
        simp only [Pi.add_apply, Complex.add_im]; have hzim := (abs_le.1 ((Complex.abs_im_le_norm (z i)).trans ((norm_le_pi_norm z i).trans hz))).2
        have h1 : θ ≤ (θ / c_r) * (r i).im := by
          calc θ = (θ / c_r) * c_r := by field_simp [hcr.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left (hr_lo i) (div_nonneg hθ0 hcr.le)
        linarith
      have hrj : ((r + z) j).im ≤ (1 + θ / c_r) * (r j).im := by
        simp only [Pi.add_apply, Complex.add_im]; have hzim := (abs_le.1 ((Complex.abs_im_le_norm (z j)).trans ((norm_le_pi_norm z j).trans hz))).2
        have h1 : θ ≤ (θ / c_r) * (r j).im := by
          calc θ = (θ / c_r) * c_r := by field_simp [hcr.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left (hr_lo j) (div_nonneg hθ0 hcr.le)
        linarith
      have hprod := mul_le_mul hri hrj (hrz_pos j).le (mul_nonneg (by positivity) (hr_pos i).le)
      calc ((r + z) i).im * ((r + z) j).im * ‖P_r.matG (r + z) i j‖ ^ 2 * ‖f i - f j‖ ^ 2
          = (((r + z) i).im * ((r + z) j).im) * (‖P_r.matG (r + z) i j‖ ^ 2 * ‖f i - f j‖ ^ 2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hprod (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)
    set x := θ / c_r; have hx0 : 0 ≤ x := div_nonneg hθ0 hcr.le; set y := 12 * (C_r / c_r) ^ 2 * x; have hy0 : 0 ≤ y := by dsimp only [y]; positivity
    have hDmid_lo : (1 - y) * D_pre ≤ D_mid := by linarith [(abs_le.1 hDmid_diff).1]
    have hDmid_hi : D_mid ≤ (1 + y) * D_pre := by linarith [(abs_le.1 hDmid_diff).2]
    have h1m_x : 1 - 2 * x ≤ (1 - x) ^ 2 := by nlinarith only [sq_nonneg x]
    have h1p_x : (1 + x) ^ 2 ≤ 1 + (9 / 4 : ℝ) * x := by nlinarith only [hx0, hθ4]
    have hy_lt1 : y < 1 := by
      have : 0 ≤ 5 * x := by linarith only [hx0]
      have hε_eq : ε_form = 5 * x + y := by dsimp only [ε_form, y, x]; ring
      linarith only [hε_lt1, hε_eq, this]
    refine ⟨?_, ?_⟩
    · change (1 - ε_form) * D_pre ≤ D_post
      have h1 : (1 - 2 * x) * (1 - y) ≤ (1 - x) ^ 2 * (1 - y) := mul_le_mul_of_nonneg_right h1m_x (by linarith only [hy_lt1])
      have h2 : 1 - ε_form ≤ (1 - 2 * x) * (1 - y) := by
        have hε_eq : 1 - ε_form = 1 - 5 * x - y := by dsimp only [ε_form, y, x]; ring
        rw [hε_eq]; nlinarith only [hx0, hy0, hy_lt1]
      calc (1 - ε_form) * D_pre ≤ (1 - x) ^ 2 * (1 - y) * D_pre := mul_le_mul_of_nonneg_right (h2.trans h1) hDpre_nn
        _ = (1 - x) ^ 2 * ((1 - y) * D_pre) := by ring
        _ ≤ (1 - x) ^ 2 * D_mid := mul_le_mul_of_nonneg_left hDmid_lo (sq_nonneg _)
        _ ≤ D_post := hwt_lo
    · change D_post ≤ (1 + ε_form) * D_pre
      have h1 : (1 + x) ^ 2 * (1 + y) ≤ (1 + (9 / 4 : ℝ) * x) * (1 + y) := mul_le_mul_of_nonneg_right h1p_x (by linarith only [hy0])
      have h2 : (1 + (9 / 4 : ℝ) * x) * (1 + y) ≤ 1 + ε_form := by
        have hε_eq : 1 + ε_form = 1 + 5 * x + y := by dsimp only [ε_form, y, x]; ring
        rw [hε_eq]; nlinarith only [hx0, hy0, hy_lt1]
      calc D_post ≤ (1 + x) ^ 2 * D_mid := hwt_hi
        _ ≤ (1 + x) ^ 2 * ((1 + y) * D_pre) := mul_le_mul_of_nonneg_left hDmid_hi (sq_nonneg _)
        _ = (1 + x) ^ 2 * (1 + y) * D_pre := by ring
        _ ≤ (1 + ε_form) * D_pre := mul_le_mul_of_nonneg_right (h1.trans h2) hDpre_nn
  have h2hom : ∀ (a : ℝ) (f : Ω → ℂ),
      TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r) ((a : ℂ) • f) =
        a ^ 2 * TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r) f := fun a f => by
    unfold TrialUpdates.portDirichlet
    calc (1 / 2 : ℝ) * ∑ i, ∑ j, P_r.pVec r i * P_r.pVec r j * P_r.matF r i j * ‖((a : ℂ) • f) i - ((a : ℂ) • f) j‖ ^ 2
        = (1 / 2 : ℝ) * ∑ i, ∑ j, a ^ 2 * (P_r.pVec r i * P_r.pVec r j * P_r.matF r i j * ‖f i - f j‖ ^ 2) := by
          congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      _ = a ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ j, P_r.pVec r i * P_r.pVec r j * P_r.matF r i j * ‖f i - f j‖ ^ 2) := by simp_rw [← Finset.mul_sum]; ring
  have hD_nn : ∀ f : Ω → ℂ, 0 ≤ TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r) f := fun f => by
    unfold TrialUpdates.portDirichlet
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (hr_pos i).le (norm_nonneg _)) (div_nonneg (hr_pos j).le (norm_nonneg _))) (P_r.matF_nonneg r i j)) (sq_nonneg _))
  refine ⟨hprimal, fun u hu => ?_⟩
  have hbdd := dualForm_bddAbove_of_lower_bound (TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r)) hclb hD_nn h_lb u hu
  exact SweepCommit.dualForm_comparison_of_primal
    (TrialUpdates.portDirichlet (P_r.pVec (r + z)) (P_r.matF (r + z)))
    (TrialUpdates.portDirichlet (P_r.pVec r) (P_r.matF r)) u
    (by dsimp only [ε_form]; positivity) hε_lt1 h2hom
    (fun f => (hprimal f).1) (fun f => (hprimal f).2) hbdd

/-! ### 3C. Cut-Box `Φ̂` Storage to `t^{5000}` & Cell Constancy -/

/-- **Cut-Box Stored Half-Step `Φ̂` Precision `t^{5000}` & Cell Constancy**: wires `ResetParams.stored_reset_single_block_bound` and `ResetParams.stored_reset_precision_t5000` across `K * m₀` layers on a cut-refined energy partition, proving BOTH exact cell constancy of `rStoredOut(E) = (Φ̂_E)^{[K m₀]}(r_init(E))` AND uniform `≤ t^{5000}` precision against `r_star(E)`! -/
theorem postReset_stored_t5000_on_cells {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P_r : ℝ → ResetGeom.ResetParams Ω) (Φhat : ℝ → (Ω → ℂ) → (Ω → ℂ))
    (r_star r_init : ℝ → Ω → ℂ) (baseCuts resetCuts : Finset ℝ) (m₀ K : ℕ) {u v t C_L θ_m C_Q ε_loc r_max b₀ θ_eff δ_block : ℝ} (hCL : 1 ≤ C_L) (hCQ : 0 ≤ C_Q) (hε : 0 ≤ ε_loc)
    (hθ0 : 0 ≤ θ_eff) (hθ1 : θ_eff < 1) (hδ : 0 ≤ δ_block) (hinit_const : ∀ E₁ ∈ Set.Ioo u v, ∀ E₂ ∈ Set.Ioo u v, Replay.sameCell baseCuts E₁ E₂ → r_init E₁ = r_init E₂)
    (hPhi_const : ∀ E₁ ∈ Set.Ioo u v, ∀ E₂ ∈ Set.Ioo u v, Replay.sameCell resetCuts E₁ E₂ → ∀ x : Ω → ℂ, Φhat E₁ x = Φhat E₂ x)
    (hLj : ∀ E ∈ Set.Ioo u v, E ∉ ((baseCuts ∪ resetCuts : Finset ℝ) : Set ℝ) →
      let L_E := Matrix.diagonal ((P_r E).siteA (r_star E)) * (P_r E).matB (r_star E) * Matrix.diagonal (fun j => ((P_r E).siteA (r_star E) j)⁻¹)
      (∀ j ≤ m₀, ∀ w : Ω → ℂ, ‖(L_E ^ j) *ᵥ w‖ ≤ C_L * ‖w‖) ∧ (∀ w : Ω → ℂ, ‖(L_E ^ m₀) *ᵥ w‖ ≤ θ_m * ‖w‖) ∧
      (∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖(P_r E).halfStepPhi (r_star E + e) - r_star E - L_E *ᵥ e‖ ≤ C_Q * ‖e‖ ^ 2) ∧
      (∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φhat E (r_star E + e) - (P_r E).halfStepPhi (r_star E + e)‖ ≤ ε_loc))
    (hinit_err : ∀ E ∈ Set.Ioo u v, E ∉ ((baseCuts ∪ resetCuts : Finset ℝ) : Set ℝ) → ‖r_init E - r_star E‖ ≤ b₀) (hball : 2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc) ≤ r_max)
    (hquad_slack : C_L * (m₀ : ℝ) * C_Q * (2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc)) ^ 2 ≤ C_L * (b₀ + (m₀ : ℝ) * ε_loc))
    (hblock_abs : ∀ b : ℝ, 0 ≤ b → b ≤ b₀ → θ_m * b + C_L * (m₀ : ℝ) * (C_Q * (2 * C_L * (b + (m₀ : ℝ) * ε_loc)) ^ 2 + ε_loc) ≤ θ_eff * b + δ_block) (hmon : θ_eff * b₀ + δ_block ≤ b₀)
    (hfinal : θ_eff ^ K * b₀ + δ_block / (1 - θ_eff) ≤ t ^ (5000 : ℕ)) :
    let allCuts : Finset ℝ := baseCuts ∪ resetCuts; let rStoredOut : ℝ → Ω → ℂ := fun E => (Φhat E)^[K * m₀] (r_init E)
    (∀ E₁ ∈ Set.Ioo u v, ∀ E₂ ∈ Set.Ioo u v, Replay.sameCell allCuts E₁ E₂ → rStoredOut E₁ = rStoredOut E₂) ∧
    (∀ E ∈ Set.Ioo u v, E ∉ (allCuts : Set ℝ) → ∀ i : Ω, ‖rStoredOut E i - r_star E i‖ ≤ t ^ (5000 : ℕ)) := by
  intro allCuts rStoredOut
  refine ⟨fun E₁ h1 E₂ h2 hsame => ?_, fun E hE hnc i => ?_⟩
  · have hsame_base : Replay.sameCell baseCuts E₁ E₂ := fun c hc => hsame c (Finset.mem_union_left _ hc)
    have hsame_res : Replay.sameCell resetCuts E₁ E₂ := fun c hc => hsame c (Finset.mem_union_right _ hc); have hinit_eq := hinit_const E₁ h1 E₂ h2 hsame_base
    have hphi_eq : Φhat E₁ = Φhat E₂ := funext fun x => hPhi_const E₁ h1 E₂ h2 hsame_res x; dsimp only [rStoredOut]; rw [hinit_eq, hphi_eq]
  · obtain ⟨hL_j, hL_m, htay, happ⟩ := hLj E hE hnc
    have hblock : ∀ x : Ω → ℂ, ‖x - r_star E‖ ≤ b₀ →
        ‖((Φhat E)^[m₀]) x - r_star E‖ ≤ θ_eff * ‖x - r_star E‖ + δ_block := fun x hx => by
      let b := ‖x - r_star E‖; have hb_nn : 0 ≤ b := norm_nonneg _
      have hB_le : 2 * C_L * (b + (m₀ : ℝ) * ε_loc) ≤ 2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hquad_b : C_L * (m₀ : ℝ) * C_Q * (2 * C_L * (b + (m₀ : ℝ) * ε_loc)) ^ 2 ≤ C_L * (b + (m₀ : ℝ) * ε_loc) := by
        have hb0_nn : 0 ≤ b₀ := hb_nn.trans hx; have hB_nn : 0 ≤ 2 * C_L * (b + (m₀ : ℝ) * ε_loc) := by positivity
        have hB0_nn : 0 ≤ 2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc) := by positivity
        by_cases hB0_zero : 2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc) = 0
        · have hB_zero : 2 * C_L * (b + (m₀ : ℝ) * ε_loc) = 0 := le_antisymm (hB_le.trans hB0_zero.le) hB_nn
          rw [hB_zero, zero_pow two_ne_zero, mul_zero]; positivity
        · have hB0_pos : 0 < 2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc) := lt_of_le_of_ne hB0_nn (Ne.symm hB0_zero)
          have hcoef : C_L * (m₀ : ℝ) * C_Q * (2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc)) ≤ 1 / 2 := by
            have : (C_L * (m₀ : ℝ) * C_Q * (2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc))) * (2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc)) ≤ (1 / 2) * (2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc)) := by linarith
            exact le_of_mul_le_mul_right this hB0_pos
          calc C_L * (m₀ : ℝ) * C_Q * (2 * C_L * (b + (m₀ : ℝ) * ε_loc)) ^ 2
              = (C_L * (m₀ : ℝ) * C_Q * (2 * C_L * (b + (m₀ : ℝ) * ε_loc))) * (2 * C_L * (b + (m₀ : ℝ) * ε_loc)) := by ring
            _ ≤ (C_L * (m₀ : ℝ) * C_Q * (2 * C_L * (b₀ + (m₀ : ℝ) * ε_loc))) * (2 * C_L * (b + (m₀ : ℝ) * ε_loc)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le (by positivity)) hB_nn
            _ ≤ (1 / 2) * (2 * C_L * (b + (m₀ : ℝ) * ε_loc)) := mul_le_mul_of_nonneg_right hcoef hB_nn
            _ = C_L * (b + (m₀ : ℝ) * ε_loc) := by ring
      have hsb := (ResetGeom.ResetParams.stored_reset_single_block_bound (P_r E).halfStepPhi (Φhat E) (r_star E) _ m₀ hCL hCQ hε hL_j hL_m htay happ (hB_le.trans hball) hquad_b x le_rfl).2
      have hiter_eq : ∀ n : ℕ, (Nat.rec x (fun _ prev => Φhat E prev) n) = ((Φhat E)^[n]) x := fun n => by
        induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply']; exact congrArg (Φhat E) ih
      dsimp only at hsb; rw [hiter_eq m₀] at hsb; exact hsb.trans (hblock_abs b hb_nn hx)
    have htot := ResetGeom.ResetParams.stored_reset_precision_t5000 (Φhat E) (r_star E) (r_init E) m₀ K hθ0 hθ1 hδ (hinit_err E hE hnc) hblock hmon hfinal
    exact (norm_le_pi_norm (rStoredOut E - r_star E) i).trans htot

/-! ### 3D. Master Post-Reset `LegalStageBoundary` Preservation Theorems (used in `M4`/`M5`) -/

/-- Abstract algebra helper for `form_broad` & `form_sharp` closure in `postReset_legalStageBoundary`, factored out of `GlobalStageState` to avoid `whnf` timeouts. -/
private lemma postReset_forms_closure_core {A : Type*} [Fintype A] (X_pre X_post padLap : (A → ℂ) → ℝ) (p_pre p_post : A → ℝ)
    {t t0 c_b_pre C_b_pre c_b_out C_b_out D_pre C_s_pre C_s_out D_out ε_form ε_p : ℝ} (ht0 : 0 ≤ t0) (ht : 0 < t) (hεf0 : 0 ≤ ε_form) (hεf1 : ε_form < 1) (hεp0 : 0 ≤ ε_p)
    (hD_nn : 0 ≤ D_pre) (hlap_nn : ∀ u, 0 ≤ padLap u) (hp_pos : ∀ i, 0 < p_pre i) (hp'_pos : ∀ i, 0 < p_post i) (hp_le : ∀ i, p_post i ≤ (1 + ε_p) * p_pre i)
    (hform_rel : ∀ u, (∑ i, u i = 0) → (1 + ε_form)⁻¹ * X_pre u ≤ X_post u ∧ X_post u ≤ (1 - ε_form)⁻¹ * X_pre u) (hbroad_pre : ∀ u, (∑ i, u i = 0) →
      c_b_pre * (Traces.vecNormSq u + t0 * t * padLap u) ≤ X_pre u ∧ X_pre u ≤ C_b_pre * (Traces.vecNormSq u + t0 * t * padLap u))
    (hsharp_pre : ∀ u, (∑ i, u i = 0) → X_pre u ≤ D_pre * (∑ i, (p_pre i)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C_s_pre * t * padLap u) (hm_cb : c_b_out ≤ (1 + ε_form)⁻¹ * c_b_pre)
    (hm_Cb : (1 - ε_form)⁻¹ * C_b_pre ≤ C_b_out) (hm_D : (1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D_pre ≤ D_out) (hm_Cs : (1 - ε_form)⁻¹ * C_s_pre ≤ C_s_out) : (∀ u, (∑ i, u i = 0) →
      c_b_out * (Traces.vecNormSq u + t0 * t * padLap u) ≤ X_post u ∧ X_post u ≤ C_b_out * (Traces.vecNormSq u + t0 * t * padLap u)) ∧ (∀ u, (∑ i, u i = 0) →
      X_post u ≤ D_out * (∑ i, (p_post i)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C_s_out * t * padLap u) := by
  have h1p : 0 < 1 + ε_form := by linarith
  have h1m : 0 < 1 - ε_form := sub_pos.2 hεf1
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have hf := hform_rel u hu; have hb := hbroad_pre u hu
    have hpad_nn : 0 ≤ Traces.vecNormSq u + t0 * t * padLap u := add_nonneg (Traces.vecNormSq_nonneg u) (mul_nonneg (mul_nonneg ht0 ht.le) (hlap_nn u))
    refine ⟨?_, ?_⟩
    · calc c_b_out * (Traces.vecNormSq u + t0 * t * padLap u)
          ≤ ((1 + ε_form)⁻¹ * c_b_pre) * (Traces.vecNormSq u + t0 * t * padLap u) := mul_le_mul_of_nonneg_right hm_cb hpad_nn
        _ = (1 + ε_form)⁻¹ * (c_b_pre * (Traces.vecNormSq u + t0 * t * padLap u)) := by ring
        _ ≤ (1 + ε_form)⁻¹ * X_pre u := mul_le_mul_of_nonneg_left hb.1 (inv_nonneg.2 h1p.le)
        _ ≤ X_post u := hf.1
    · calc X_post u ≤ (1 - ε_form)⁻¹ * X_pre u := hf.2
        _ ≤ (1 - ε_form)⁻¹ * (C_b_pre * (Traces.vecNormSq u + t0 * t * padLap u)) := mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.2 h1m.le)
        _ = ((1 - ε_form)⁻¹ * C_b_pre) * (Traces.vecNormSq u + t0 * t * padLap u) := by ring
        _ ≤ C_b_out * (Traces.vecNormSq u + t0 * t * padLap u) := mul_le_mul_of_nonneg_right hm_Cb hpad_nn
  · have hf := hform_rel u hu; have hs := hsharp_pre u hu
    have hp_rel : ∀ i, (p_pre i)⁻¹ ^ 2 ≤ (1 + ε_p) ^ 2 * (p_post i)⁻¹ ^ 2 := fun i => by
      have hinv : (p_pre i)⁻¹ ≤ (1 + ε_p) * (p_post i)⁻¹ := by
        have h1 := (inv_le_inv₀ (mul_pos (by linarith : 0 < 1 + ε_p) (hp_pos i)) (hp'_pos i)).2 (hp_le i); rw [mul_inv] at h1; have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + ε_p)
        rwa [← mul_assoc, mul_inv_cancel₀ (by linarith : 1 + ε_p ≠ 0), one_mul] at h2
      exact (pow_le_pow_left₀ (inv_nonneg.2 (hp_pos i).le) hinv 2).trans_eq (by rw [mul_pow])
    have hsum_p : ∑ i, (p_pre i)⁻¹ ^ 2 * ‖u i‖ ^ 2 ≤ (1 + ε_p) ^ 2 * ∑ i, (p_post i)⁻¹ ^ 2 * ‖u i‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (hp_rel i) (sq_nonneg _)).trans_eq (by ring)
    have hsum_nn : 0 ≤ ∑ i, (p_post i)⁻¹ ^ 2 * ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    calc X_post u ≤ (1 - ε_form)⁻¹ * X_pre u := hf.2
      _ ≤ (1 - ε_form)⁻¹ * (D_pre * (∑ i, (p_pre i)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C_s_pre * t * padLap u) := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 h1m.le)
      _ = (1 - ε_form)⁻¹ * D_pre * (∑ i, (p_pre i)⁻¹ ^ 2 * ‖u i‖ ^ 2) + ((1 - ε_form)⁻¹ * C_s_pre) * (t * padLap u) := by ring
      _ ≤ (1 - ε_form)⁻¹ * D_pre * ((1 + ε_p) ^ 2 * ∑ i, (p_post i)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C_s_out * (t * padLap u) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_p (mul_nonneg (inv_nonneg.2 h1m.le) hD_nn)) (mul_le_mul_of_nonneg_right hm_Cs (mul_nonneg ht.le (hlap_nn u)))
      _ = ((1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D_pre) * (∑ i, (p_post i)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C_s_out * t * padLap u := by ring
      _ ≤ D_out * (∑ i, (p_post i)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C_s_out * t * padLap u := add_le_add (mul_le_mul_of_nonneg_right hm_D hsum_nn) le_rfl

/-- **Master Post-Reset `LegalStageBoundary` Preservation Theorem**: takes ANY pre-reset `GlobalStageState H.L` at target clock `t = H.clock st_pre.stage` with invertible terminal block `termBlockReal st_pre` and exact reset root `r_* = r_pre + z` (`siteU = 0`, supplied by `stage_reset_exists_unique`), and proves **ALL 6 CLAUSES** of `StageState.LegalStageBoundary P H η (updateActiveR st_pre (r_pre + z) rStoredNew)` unconditionally. -/
theorem postReset_legalStageBoundary (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) (st_pre : GlobalStageState H.L) (hstage_le : st_pre.stage ≤ H.m)
    (ht_eq : st_pre.t = H.clock st_pre.stage) (ht0_eq : st_pre.t0 = H.clock 0) (hE_mem : st_pre.E ∈ Set.Ioo P.u P.v)
    (hterm_true : ∀ i ∈ st_pre.terminalSet, (st_pre.site i).a = P.σ * Anderson3D.signVal (η i))
    (hcoupled_cons : ∀ i ∈ st_pre.activeSet, (st_pre.site i).kind = .coupled → (st_pre.site i).a ^ 2 + st_pre.t = Replay.lambdaSq P.σ P.q H.m)
    (hendpoint_clean : st_pre.stage = H.m → st_pre.pendingSet = ∅ → ∀ i ∈ st_pre.activeSet, (st_pre.site i).kind = .coupled ∧ (st_pre.site i).a = P.σ * Anderson3D.signVal (η i))
    (hell_bounds : ∀ i ∈ st_pre.activeSet, P.c_ell ≤ (st_pre.site i).ℓ ∧ (st_pre.site i).ℓ ≤ P.C_ell) (ha_bound : ∀ i ∈ st_pre.activeSet, |(st_pre.site i).a| ≤ P.M_aux)
    (hmetric : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st_pre.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist H.L st_pre.terminalSet x y)
    (hactive_frac : H.L ^ 3 ≤ 2 * st_pre.activeSet.card) (hTT : IsUnit (termBlockReal st_pre).det) (z rStoredNew : {i // i ∈ st_pre.activeSet} → ℂ)
    {c_r_pre C_r_pre A_min M_A M_A' M_G M_diag ρ_pre H_pre C_sp_pre c_broad_pre C_broad_pre D_sharp_pre C_sharp_pre θ ψ : ℝ}
    (hcr_pos : 0 < c_r_pre) (hcr_le : c_r_pre ≤ C_r_pre) (hcr12 : st_pre.t * (c_r_pre / 2) ≤ 12) (hAmin : 0 < A_min) (hMA : 0 ≤ M_A) (hMA' : 0 ≤ M_A') (hMG : 0 ≤ M_G) (hMdiag : 0 ≤ M_diag)
    (hHpre : 0 ≤ H_pre) (hCsp_pre : 0 ≤ C_sp_pre) (hcb_pre : 0 < c_broad_pre) (hθ0 : 0 ≤ θ) (hθ4 : θ / c_r_pre ≤ 1 / 4) (hψ0 : 0 ≤ ψ) (hz : ‖z‖ ≤ θ)
    (hBP : ResetGeom.ResetParams.weightedBPlus st_pre.activeF st_pre.t z ≤ ψ) (hU_zero : let r_pre : {i // i ∈ st_pre.activeSet} → ℂ := fun i => (st_pre.site i.1).rExact
      (stageResetParams st_pre (ht_eq ▸ H.clock_pos st_pre.stage) (fun i hi => lt_of_lt_of_le P.hcell_pos (hell_bounds i hi).1) hTT).siteU (r_pre + z) = 0)
    (hstored_t5000 : ∀ i : {x // x ∈ st_pre.activeSet}, ‖rStoredNew i - ((st_pre.site i.1).rExact + z i)‖ ≤ st_pre.t ^ (5000 : ℕ))
    (hr_pre : ∀ i ∈ st_pre.activeSet, c_r_pre ≤ (st_pre.site i).rExact.im ∧ (st_pre.site i).rExact.im ≤ C_r_pre ∧ ‖(st_pre.site i).rExact‖ ≤ C_r_pre)
    (hA_pre : ∀ i ∈ st_pre.activeSet, A_min ≤ ‖st_pre.siteA i‖ ∧ ‖st_pre.siteA i‖ ≤ M_A ∧ ‖st_pre.siteA i - 1‖ ≤ 1 / 3 - (2 * P.M_aux + 2 * st_pre.t * C_r_pre + st_pre.t * θ) * θ)
    (hGdiag : ∀ i ∈ st_pre.activeSet, ‖st_pre.fullRes i i‖ ≤ M_G)
    (hr_margin : P.c_r ≤ c_r_pre - θ ∧ C_r_pre + θ ≤ P.C_r)
    (hA_margin : let L_A := 2 * P.M_aux + 2 * st_pre.t * C_r_pre + st_pre.t * θ; L_A * θ ≤ A_min / 2 ∧ P.c_A ≤ A_min - L_A * θ ∧ M_A + L_A * θ ≤ M_A' ∧ M_A' ≤ P.C_A)
    (hκ_post : ∀ i : {x // x ∈ st_pre.activeSet}, (st_pre.site i.1).kind = .coupled →
      let κ := ((st_pre.site i.1).a : ℂ) + ((st_pre.site i.1).rExact + z i)⁻¹
      P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ)
    (hWdiag : ∀ i : {x // x ∈ st_pre.activeSet},
      let P_r := stageResetParams st_pre (ht_eq ▸ H.clock_pos st_pre.stage) (fun i hi => lt_of_lt_of_le P.hcell_pos (hell_bounds i hi).1) hTT
      let r_pre : {x // x ∈ st_pre.activeSet} → ℂ := fun k => (st_pre.site k.1).rExact
      ‖(P_r.siteWdiag (r_pre + z) i) ^ 2 - (P_r.siteWdiag r_pre i) ^ 2‖ ≤ M_diag)
    (hB_pre : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_pre.activeK)) ρ_pre)
    (hB_margin : let L_A := 2 * P.M_aux + 2 * st_pre.t * C_r_pre + st_pre.t * θ
      let C_G := Real.sqrt (M_G / c_r_pre)
      ρ_pre + (st_pre.t * M_diag + (4 * (M_A + M_A') * L_A * C_G ^ 2 + 6 * M_A ^ 2 * C_G ^ 2 / c_r_pre) * θ) / 2 ≤ P.ρ_shift)
    (hH_in : ∀ i : {x // x ∈ st_pre.activeSet}, st_pre.activeRowFourthSum i ≤ H_pre)
    (hH_margin : let L_A := 2 * P.M_aux + 2 * st_pre.t * C_r_pre + st_pre.t * θ
      let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre); let C_4 := M_A' * Real.sqrt (4 * C_G * C_row ^ 2 / c_r_pre)
      ((1 + (L_A / A_min) * θ) * H_pre ^ (1 / 4 : ℝ) + C_4 * st_pre.t ^ (1 / 4 : ℝ) * ψ) ^ 4 ≤ (3 / 4 : ℝ) * st_pre.t ^ (1 + Freedman.deltaPar))
    (hsp_pre : ∀ i ∈ st_pre.activeSet, ∀ j ∈ st_pre.activeSet, i ≠ j → st_pre.activeOffDiagWnorm i j ≤ C_sp_pre * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar))
    (hsp_near : let L_A := 2 * P.M_aux + 2 * st_pre.t * C_r_pre + st_pre.t * θ
      let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
      (1 + (L_A / A_min) * θ) * C_sp_pre + 4 * M_A' * C_G * C_row * st_pre.t ^ (-3 * Freedman.betaPar) * ψ ≤ P.C_sp)
    (hmet_far : P.C_met * st_pre.t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * st_pre.t ^ (-3 : ℝ))
    (hsp_far : M_A' * (4 / (st_pre.t * (c_r_pre / 2))) * (384 / (c_r_pre * st_pre.t)) * (6 / ((c_r_pre / 384) * st_pre.t ^ (-2 : ℝ)) ^ 3) ≤ P.C_sp)
    (hbroad_pre : ∀ u : {x // x ∈ st_pre.activeSet} → ℂ, (∑ i, u i = 0) →
      c_broad_pre * (Traces.vecNormSq u + st_pre.t0 * st_pre.t * TrialUpdates.torusInvLap H.L (st_pre.zeroPadActive u)) ≤ st_pre.activeInvForm u ∧
      st_pre.activeInvForm u ≤ C_broad_pre * (Traces.vecNormSq u + st_pre.t0 * st_pre.t * TrialUpdates.torusInvLap H.L (st_pre.zeroPadActive u)))
    (hsharp_pre : ∀ u : {x // x ∈ st_pre.activeSet} → ℂ, (∑ i, u i = 0) →
      st_pre.activeInvForm u ≤
        D_sharp_pre * (∑ i : {x // x ∈ st_pre.activeSet}, (st_pre.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
        C_sharp_pre * st_pre.t * TrialUpdates.torusInvLap H.L (st_pre.zeroPadActive u))
    (hDsharp_nn : 0 ≤ D_sharp_pre)
    (hform_margin :
      let L_A := 2 * P.M_aux + 2 * st_pre.t * C_r_pre + st_pre.t * θ; let ε_form := (5 + 12 * (C_r_pre / c_r_pre) ^ 2) * (θ / c_r_pre); let ε_p := 2 * θ / c_r_pre + 2 * L_A * θ / A_min
      ε_form < 1 ∧ ε_p < 1 ∧
      P.c_broad ≤ (1 + ε_form)⁻¹ * c_broad_pre ∧
      (1 - ε_form)⁻¹ * C_broad_pre ≤ P.C_broad ∧
      (1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D_sharp_pre ≤ 1 + st_pre.t ^ Freedman.kPar ∧
      (1 - ε_form)⁻¹ * C_sharp_pre ≤ P.C_sharp) :
    let r_pre : {x // x ∈ st_pre.activeSet} → ℂ := fun i => (st_pre.site i.1).rExact
    LegalStageBoundary P H η (updateActiveR st_pre (r_pre + z) rStoredNew) := by
  intro r_pre; have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht_pos : 0 < st_pre.t := ht_eq ▸ H.clock_pos st_pre.stage; have ht_le1 : st_pre.t ≤ 1 := ht_eq ▸ H.clock_le_one st_pre.stage; have ht0_nn : 0 ≤ st_pre.t0 := ht0_eq ▸ (H.clock_pos 0).le
  have hℓ_pos : ∀ i ∈ st_pre.activeSet, 0 < (st_pre.site i).ℓ := fun i hi => lt_of_lt_of_le P.hcell_pos (hell_bounds i hi).1; let P_r := stageResetParams st_pre ht_pos hℓ_pos hTT
  let st_post := updateActiveR st_pre (r_pre + z) rStoredNew; have hr_pre_pos : ∀ i : {x // x ∈ st_pre.activeSet}, 0 < (r_pre i).im := fun i => lt_of_lt_of_le hcr_pos (hr_pre i.1 i.2).1
  have hθc : θ ≤ c_r_pre / 2 := by have := (div_le_iff₀ hcr_pos).1 hθ4; linarith
  have hr_post_im : ∀ i : {x // x ∈ st_pre.activeSet}, c_r_pre / 2 ≤ ((r_pre + z) i).im := fun i => by
    simp only [Pi.add_apply, Complex.add_im]; linarith [(hr_pre i.1 i.2).1, (abs_le.1 (Complex.abs_im_le_norm (z i))).1, (norm_le_pi_norm z i).trans hz]
  have hr_post_pos : ∀ i : {x // x ∈ st_pre.activeSet}, 0 < ((r_pre + z) i).im := fun i => lt_of_lt_of_le (by linarith) (hr_post_im i)
  have hbr_pre := stage_schur_bridge hL3 st_pre ht_pos hℓ_pos hTT (fun i hi => lt_of_lt_of_le hcr_pos (hr_pre i hi).1)
  have hbr_post := updateActiveR_schur_bridge hL3 st_pre ht_pos hℓ_pos hTT (r_pre + z) rStoredNew hr_post_pos; have hPt : P_r.t = st_pre.t := rfl
  have hAp := resetParams_siteA_pVec_perturb P_r r_pre z hcr_pos hAmin P.hMaux_pos.le (by linarith)
    hθ0 hz (fun i => (hr_pre i.1 i.2).1) (fun i => (hr_pre i.1 i.2).2.2) (fun i => ha_bound i.1 i.2)
    (fun i => by rw [← hbr_pre.2.2.2.1 i]; exact (hA_pre i.1 i.2).1) hA_margin.1
  have hAp1 : ∀ i : {x // x ∈ st_pre.activeSet}, ‖P_r.siteA (r_pre + z) i - P_r.siteA r_pre i‖ ≤ (2 * P.M_aux + 2 * st_pre.t * C_r_pre + st_pre.t * θ) * θ := hAp.1
  have hA'_hi : ∀ i : {x // x ∈ st_pre.activeSet}, ‖P_r.siteA (r_pre + z) i‖ ≤ M_A' := fun i => by
    have htri := norm_add_le (P_r.siteA r_pre i) (P_r.siteA (r_pre + z) i - P_r.siteA r_pre i); rw [add_sub_cancel] at htri
    have hpre_i : ‖P_r.siteA r_pre i‖ ≤ M_A := by rw [← hbr_pre.2.2.2.1 i]; exact (hA_pre i.1 i.2).2.1
    linarith [hAp1 i, hA_margin.2.2.1]
  have hLA_nn : 0 ≤ 2 * P.M_aux + 2 * st_pre.t * C_r_pre + st_pre.t * θ := by
    have : 0 ≤ C_r_pre := by linarith
    have : 0 ≤ P.M_aux := P.hMaux_pos.le; positivity
  have hshift := postReset_shifted_cap P_r r_pre z hcr_pos hMG hMA hMA' hLA_nn hMdiag hθ0 hθc hz
    (fun i => (hr_pre i.1 i.2).1) (fun i => by rw [← hbr_pre.2.2.1 i i]; exact hGdiag i.1 i.2)
    (fun i => by rw [← hbr_pre.2.2.2.1 i]; exact (hA_pre i.1 i.2).2.1) hA'_hi hAp1 hWdiag
    (by unfold ResetGeom.ResetParams.matB; rw [← hbr_pre.2.2.2.2.2.2.1]; exact hB_pre)
  have hfourth := postReset_fourth_cap P_r r_pre z hcr_pos hAmin hMG hMA' hLA_nn hθ0 hθc hψ0 hHpre hz
    (by rw [← hbr_pre.2.2.2.2.2.2.2.1, hPt]; exact hBP)
    (fun i => (hr_pre i.1 i.2).1) (fun i => by rw [← hbr_pre.2.2.2.1 i]; exact (hA_pre i.1 i.2).1)
    hA'_hi hAp1 (fun i => by rw [← hbr_pre.2.2.1 i i]; exact hGdiag i.1 i.2)
    (fun i => by
      have hi := hH_in i; unfold GlobalStageState.activeRowFourthSum at hi; rwa [hbr_pre.2.2.2.2.2.2.2.1] at hi)
  have hsp := postReset_spatial_decay hL3 st_pre ht_pos ht_le1 hℓ_pos hTT z rStoredNew
    hcr_pos hcr12 hAmin hMG hMA' hLA_nn hθ0 hθc hψ0 hCsp_pre P.hCmet_pos.le hz hBP
    (fun i hi => (hr_pre i hi).1) (fun i hi => (hA_pre i hi).1) hGdiag hA'_hi
    (fun i => by rw [hbr_pre.2.2.2.1 i]; exact hAp1 i) hsp_pre hmetric hsp_near hmet_far hsp_far
  have hlap_nn : ∀ u : {x // x ∈ st_pre.activeSet} → ℂ, 0 ≤ TrialUpdates.torusInvLap H.L (st_pre.zeroPadActive u) := fun u => by
    unfold TrialUpdates.torusInvLap; exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hform_pre_eq : ∀ u : {x // x ∈ st_pre.activeSet} → ℂ,
      st_pre.activeInvForm u = SweepCommit.dualForm (TrialUpdates.portDirichlet (P_r.pVec r_pre) (P_r.matF r_pre)) u := fun u => by
    unfold GlobalStageState.activeInvForm GlobalStageState.activeDirichlet; rw [hbr_pre.2.2.2.2.2.2.2.1]; congr 1; funext f; congr 1; funext i; exact hbr_pre.2.2.2.2.2.2.2.2 i
  have hform_post_eq : ∀ u : {x // x ∈ st_post.activeSet} → ℂ,
      st_post.activeInvForm u = SweepCommit.dualForm (TrialUpdates.portDirichlet (P_r.pVec (r_pre + z)) (P_r.matF (r_pre + z))) u := fun u => by
    unfold GlobalStageState.activeInvForm GlobalStageState.activeDirichlet; rw [hbr_post.2.2.2.2.2.2.2.1]; congr 1; funext f; congr 1; funext i; exact hbr_post.2.2.2.2.2.2.2.2 i
  have hform := postReset_comparison_form_A P_r r_pre z hcr_pos hcr_le hθ0 hθ4 hcb_pre hz
    (fun i => (hr_pre i.1 i.2).1) (fun i => (hr_pre i.1 i.2).2.1)
    (fun i => norm_pos_iff.1 (lt_of_lt_of_le hAmin (by rw [← hbr_pre.2.2.2.1 i]; exact (hA_pre i.1 i.2).1)))
    (fun i => norm_pos_iff.1 (lt_of_lt_of_le (by linarith) (hAp.2.1 i)))
    hform_margin.1
    (fun u hu => by
      rw [← hform_pre_eq u]; exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ht0_nn ht_pos.le) (hlap_nn u))) hcb_pre.le).trans (hbroad_pre u hu).1)
  have hforms_both := postReset_forms_closure_core
    st_pre.activeInvForm st_post.activeInvForm (fun u => TrialUpdates.torusInvLap H.L (st_pre.zeroPadActive u))
    (fun i => st_pre.siteP i.1) (fun i => st_post.siteP i.1)
    ht0_nn ht_pos (by positivity) hform_margin.1 (by positivity) hDsharp_nn hlap_nn
    (fun i => by rw [hbr_pre.2.2.2.2.2.2.2.2 i]; exact div_pos (hr_pre_pos i) (lt_of_lt_of_le hAmin (by rw [← hbr_pre.2.2.2.1 i]; exact (hA_pre i.1 i.2).1)))
    (fun i => by rw [hbr_post.2.2.2.2.2.2.2.2 i]; exact div_pos (hr_post_pos i) (lt_of_lt_of_le (by linarith) (hAp.2.1 i)))
    (fun i => by
      rw [hbr_pre.2.2.2.2.2.2.2.2 i, hbr_post.2.2.2.2.2.2.2.2 i]; have hd := (abs_le.1 (hAp.2.2 i)).2; rw [hPt] at hd; linarith)
    (fun u hu => by have hf := hform.2 u hu; rwa [← hform_pre_eq u, ← hform_post_eq u] at hf)
    hbroad_pre hsharp_pre
    hform_margin.2.2.1 hform_margin.2.2.2.1 hform_margin.2.2.2.2.1 hform_margin.2.2.2.2.2
  have hstored_ok : ∀ i ∈ st_post.activeSet, ‖(st_post.site i).rStored - (st_post.site i).rExact‖ ≤ st_post.t ^ (5000 : ℕ) := fun i hi => by
    have hi' : i ∈ st_pre.activeSet := hi
    change ‖((updateActiveR st_pre (r_pre + z) rStoredNew).site i).rStored - ((updateActiveR st_pre (r_pre + z) rStoredNew).site i).rExact‖ ≤ st_pre.t ^ (5000 : ℕ)
    rw [updateActiveR_rStored st_pre _ _ i hi', updateActiveR_rExact st_pre _ _ i hi']; exact hstored_t5000 ⟨i, hi'⟩
  have hfourth_ok : ∀ i : {x // x ∈ st_pre.activeSet}, st_post.activeRowFourthSum i ≤ (3 / 4 : ℝ) * st_pre.t ^ (1 + Freedman.deltaPar) := fun i => by
    have h4i := hfourth i
    have h4_eq : st_post.activeRowFourthSum i = ∑ j : {x // x ∈ st_pre.activeSet}, if j = i then (0 : ℝ) else (P_r.matF (r_pre + z) i j) ^ 2 := by
      unfold GlobalStageState.activeRowFourthSum; rw [hbr_post.2.2.2.2.2.2.2.1]; rfl
    rw [h4_eq]; have hnn : 0 ≤ ∑ j : {x // x ∈ st_pre.activeSet}, if j = i then (0 : ℝ) else (P_r.matF (r_pre + z) i j) ^ 2 := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    have hpow4 : ((∑ j : {x // x ∈ st_pre.activeSet}, if j = i then (0 : ℝ) else (P_r.matF (r_pre + z) i j) ^ 2) ^ (1 / 4 : ℝ)) ^ 4 =
        ∑ j : {x // x ∈ st_pre.activeSet}, if j = i then (0 : ℝ) else (P_r.matF (r_pre + z) i j) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
    rw [← hpow4]; exact (pow_le_pow_left₀ (Real.rpow_nonneg hnn _) h4i 4).trans hH_margin
  have hr_bounds_ok : ∀ i ∈ st_post.activeSet,
      P.c_r ≤ (st_post.site i).rExact.im ∧ (st_post.site i).rExact.im ≤ P.C_r ∧ ‖(st_post.site i).rExact‖ ≤ P.C_r := fun i hi => by
    have hi' : i ∈ st_pre.activeSet := hi; have hzi : ‖z ⟨i, hi'⟩‖ ≤ θ := (norm_le_pi_norm z ⟨i, hi'⟩).trans hz; have hzim := abs_le.1 ((Complex.abs_im_le_norm (z ⟨i, hi'⟩)).trans hzi)
    change P.c_r ≤ ((updateActiveR st_pre (r_pre + z) rStoredNew).site i).rExact.im ∧
      ((updateActiveR st_pre (r_pre + z) rStoredNew).site i).rExact.im ≤ P.C_r ∧
      ‖((updateActiveR st_pre (r_pre + z) rStoredNew).site i).rExact‖ ≤ P.C_r
    rw [updateActiveR_rExact st_pre _ _ i hi']; simp only [Pi.add_apply, Complex.add_im]
    refine ⟨by linarith [(hr_pre i hi').1, hr_margin.1], by linarith [(hr_pre i hi').2.1, hr_margin.2], (norm_add_le _ _).trans (by linarith [(hr_pre i hi').2.2, hr_margin.2])⟩
  have hκ_ok : ∀ i ∈ st_post.activeSet, (st_post.site i).kind = .coupled →
      let κ := ((st_post.site i).a : ℂ) + ((st_post.site i).rExact)⁻¹
      P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ := fun i hi hc => by
    have hi' : i ∈ st_pre.activeSet := hi; dsimp only []; have hr_eq : (st_post.site i).rExact = (st_pre.site i).rExact + z ⟨i, hi'⟩ := updateActiveR_rExact st_pre (r_pre + z) rStoredNew i hi'
    have ha_eq : (st_post.site i).a = (st_pre.site i).a := rfl; rw [hr_eq, ha_eq]; exact hκ_post ⟨i, hi'⟩ hc
  refine {
    stage_le := hstage_le
    t_eq := ht_eq
    t0_eq := ht0_eq
    E_mem := hE_mem
    term_true := hterm_true
    coupled_cons := hcoupled_cons
    endpoint_clean := hendpoint_clean
    inv_right := hbr_post.1
    inv_left := hbr_post.2.1
    exact_reset := fun i hi => by rw [hbr_post.2.2.2.2.1 ⟨i, hi⟩]; exact congrFun hU_zero ⟨i, hi⟩
    stored_prec := hstored_ok
    r_bounds := hr_bounds_ok
    A_bounds := fun i hi => by
      rw [hbr_post.2.2.2.1 ⟨i, hi⟩]; have htri1 := norm_sub_norm_le (P_r.siteA r_pre ⟨i, hi⟩) (P_r.siteA (r_pre + z) ⟨i, hi⟩); rw [norm_sub_rev] at htri1
      have hpre_i := hA_pre i hi; rw [hbr_pre.2.2.2.1 ⟨i, hi⟩] at hpre_i; have htri2 := norm_add_le (P_r.siteA (r_pre + z) ⟨i, hi⟩ - P_r.siteA r_pre ⟨i, hi⟩) (P_r.siteA r_pre ⟨i, hi⟩ - 1)
      rw [sub_add_sub_cancel] at htri2; exact ⟨by linarith [hAp1 ⟨i, hi⟩, hA_margin.2.1], (hA'_hi ⟨i, hi⟩).trans hA_margin.2.2.2, htri2.trans (by linarith [hAp1 ⟨i, hi⟩])⟩
    ell_bounds := hell_bounds
    a_bound := ha_bound
    kappa_bounds := hκ_ok
    shifted_cap := by
      have hB_post : (((1 : ℂ) / 2) • (1 + st_post.activeK)) = P_r.matB (r_pre + z) := by unfold ResetGeom.ResetParams.matB; rw [hbr_post.2.2.2.2.2.2.1]; rfl
      rw [hB_post]; exact Traces.opNormLe_mono hshift.2 hB_margin
    fourth_cap := hfourth_ok
    spatial_decay := hsp
    form_broad := hforms_both.1
    form_sharp := hforms_both.2
    collapsed_metric := hmetric
    active_frac := hactive_frac
  }

/-- **Second-Reset Sharp-Slack Closure (used in M4)**: wires `SweepCommit.sweep_sharp_diag_half_slack` + `SweepCommit.second_reset_slack_absorption` to prove the exact sharp-form diagonal margin `(1 - ε_form)⁻¹ (1 + ε_p)² D_sharp_pre ≤ 1 + (q t)^k` required by `postReset_legalStageBoundary` at stage exit! -/
theorem second_reset_sharp_margin_closure {q t C₁ C₂ D_sharp_pre ε_form ε_p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (ht0 : 0 < t)
    (hεf0 : 0 ≤ ε_form) (hεf1 : ε_form < 1) (hεp0 : 0 ≤ ε_p) (hD_pre : D_sharp_pre ≤ 1 + q * t ^ Freedman.kPar + C₁ * t ^ (Freedman.aStarPar / 2)) (hD_nn : 0 ≤ D_sharp_pre)
    (hpert : ((1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 - 1) * D_sharp_pre ≤ C₂ * t ^ (Freedman.sPar / 2) * Real.log (2 / t))
    (ht_sweep : t ≤ (((q ^ Freedman.kPar - q) / 2) / C₁) ^ ((Freedman.aStarPar / 2 - Freedman.kPar)⁻¹))
    (ht_reset2 : let θ := (Freedman.sPar / 2 - Freedman.kPar) / 2; t ≤ (((q ^ Freedman.kPar - q) / 2) / (C₂ * (2 ^ θ / θ))) ^ (θ⁻¹)) :
    (1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D_sharp_pre ≤ 1 + (q * t) ^ Freedman.kPar := by
  have _ := hεf0; have _ := hεf1; have _ := hεp0; have _ := hD_nn; have h1 := SweepCommit.sweep_sharp_diag_half_slack hq0 hq1 hC₁ ht0 ht_sweep
  have h2 := SweepCommit.second_reset_slack_absorption hq0 hq1 hC₂ ht0 ht_reset2
  have hrew : (1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D_sharp_pre = D_sharp_pre + ((1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 - 1) * D_sharp_pre := by ring
  linarith

end PostResetStability

end

end Anderson3D.SweepReset

