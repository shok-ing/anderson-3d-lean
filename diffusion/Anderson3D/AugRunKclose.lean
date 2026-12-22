import Anderson3D.AugRunKrec

/-!
# The kernel of squares through the resets and the commit, at every stage

* `StageView.close_all`: rows, factors and dampings from the sweep end to the next stage, at every stage of the run.
* `activeK_close`: the change of the norm of the kernel, from the changes of the rows and factors.
* `StageView.kernel_close`: the kernel of the next state against the one at the sweep end.
* `recK_of_activeK`: the kernel of the record `recOf` against the one of the state.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.GapBIn (cOut)
open Anderson3D.SweepReset Anderson3D.SweepCommit Anderson3D.GapCLegal Anderson3D.OrdinaryTile Anderson3D.GapCRow
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

section Kernel

variable {L : ℕ} [NeZero L]

lemma wdiag_norm_le (st : GlobalStageState L) (i : Torus3D L) :
    ‖st.siteWdiag i‖ ≤ ‖st.siteA i‖ * ‖st.fullRes i i‖ + ‖(st.site i).rExact‖ := by
  unfold GlobalStageState.siteWdiag GlobalStageState.siteU GlobalStageState.siteA
  by_cases h : (st.site i).kind = .coupled
  · simp only [h, ↓reduceIte]
    unfold Replay.U_coupled
    exact (norm_sub_le _ _).trans (by rw [norm_mul])
  · simp only [h, ↓reduceIte]
    rw [norm_mul]
    linarith [norm_nonneg (st.site i).rExact]

/-- One entry of the difference of two kernels off the diagonal. -/
lemma kernel_entry {t CA a : ℝ} {A A' B B' g g' : ℂ} (ht : 0 ≤ t) (hA : ‖A‖ ≤ CA) (hB : ‖B‖ ≤ CA)
    (hA' : ‖A'‖ ≤ CA) (hdA : ‖A' - A‖ ≤ a) (hdB : ‖B' - B‖ ≤ a) :
    ‖(t : ℂ) * A' * g' ^ 2 * B' - (t : ℂ) * A * g ^ 2 * B‖ ≤
      t * (2 * CA * a * ‖g'‖ ^ 2 + CA ^ 2 * (2 * (‖g' - g‖ * ‖g'‖) + ‖g' - g‖ ^ 2)) := by
  have hC : 0 ≤ CA := (norm_nonneg _).trans hA
  have ha : 0 ≤ a := (norm_nonneg _).trans hdA
  have e : (t : ℂ) * A' * g' ^ 2 * B' - (t : ℂ) * A * g ^ 2 * B =
      (t : ℂ) * ((A' * (B' - B) + (A' - A) * B) * g' ^ 2 + A * B * (2 * ((g' - g) * g') - (g' - g) ^ 2)) := by ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ht
  · rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (sq_nonneg _)
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul hA' hdB (norm_nonneg _) hC
    have h2 := mul_le_mul hdA hB (norm_nonneg _) ha
    linarith
  · rw [norm_mul, norm_mul]
    have h1 : ‖A‖ * ‖B‖ ≤ CA ^ 2 := by rw [sq]; exact mul_le_mul hA hB (norm_nonneg _) hC
    refine mul_le_mul h1 ((norm_sub_le _ _).trans (le_of_eq ?_)) (norm_nonneg _) (sq_nonneg _)
    rw [norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]

/-- **The change of the norm of the kernel** from the change of the rows of the inverse and of the factors. -/
theorem activeK_close (st st' : GlobalStageState L) (hsub : st'.activeSet ⊆ st.activeSet) (ht : st'.t = st.t)
    (ht0 : 0 ≤ st.t) (hK : st.activeKᵀ = st.activeK) (hK' : st'.activeKᵀ = st'.activeK) {CA a G y d r : ℝ}
    (hCA : 0 ≤ CA) (ha : 0 ≤ a) (hG : 0 ≤ G) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hA : ∀ i ∈ st'.activeSet, ‖st.siteA i‖ ≤ CA) (hA' : ∀ i ∈ st'.activeSet, ‖st'.siteA i‖ ≤ CA)
    (hdA : ∀ i ∈ st'.activeSet, ‖st'.siteA i - st.siteA i‖ ≤ a)
    (hrow : ∀ i ∈ st'.activeSet, st.t * ∑ j ∈ st'.activeSet, ‖st'.fullRes i j‖ ^ 2 ≤ G ^ 2)
    (hdiff : ∀ i ∈ st'.activeSet, st.t * ∑ j ∈ st'.activeSet, ‖st'.fullRes i j - st.fullRes i j‖ ^ 2 ≤ y ^ 2)
    (hdiag : ∀ i ∈ st'.activeSet, st.t * ‖st'.siteWdiag i‖ ^ 2 + st.t * ‖st.siteWdiag i‖ ^ 2 ≤ d)
    (hr : Traces.OpNormLe st.activeK r) :
    Traces.OpNormLe st'.activeK (r + (2 * CA * a * G ^ 2 + CA ^ 2 * (2 * (y * G) + y ^ 2) + d)) := by
  classical
  let φ : {i // i ∈ st'.activeSet} → {i // i ∈ st.activeSet} := fun i => ⟨i.1, hsub i.2⟩
  have hφ : Function.Injective φ := fun i j h =>
    Subtype.ext (congrArg (fun x : {i // i ∈ st.activeSet} => x.1) h)
  set M := st.activeK.submatrix φ φ with hM
  have hMr : Traces.OpNormLe M r := GapALegalForm.opNormLe_submatrix hφ hr
  set R := 2 * CA * a * G ^ 2 + CA ^ 2 * (2 * (y * G) + y ^ 2) + d with hR
  have hR0 : 0 ≤ R := by positivity
  have entry : ∀ i j : {i // i ∈ st'.activeSet}, ‖(st'.activeK - M) i j‖ ≤ (if i = j then d else 0) +
      st.t * (2 * CA * a * ‖st'.fullRes i.1 j.1‖ ^ 2 + CA ^ 2 * (2 * (‖st'.fullRes i.1 j.1 - st.fullRes i.1 j.1‖ *
        ‖st'.fullRes i.1 j.1‖) + ‖st'.fullRes i.1 j.1 - st.fullRes i.1 j.1‖ ^ 2)) := fun i j => by
    rw [Matrix.sub_apply]
    by_cases h : i = j
    · subst h
      have e1 : st'.activeK i i = (st.t : ℂ) * st'.siteWdiag i.1 ^ 2 := by
        unfold GlobalStageState.activeK; rw [ite_eq_left rfl, ht]
      have e2 : M i i = (st.t : ℂ) * st.siteWdiag i.1 ^ 2 := by
        change st.activeK (φ i) (φ i) = _
        unfold GlobalStageState.activeK; rw [ite_eq_left rfl]
      rw [ite_eq_left rfl, e1, e2]
      refine le_add_of_le_of_nonneg ((norm_sub_le _ _).trans ?_) (by positivity)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact hdiag i.1 i.2
    · have h' : φ i ≠ φ j := fun e => h (hφ e)
      have e1 : st'.activeK i j = (st.t : ℂ) * st'.siteA i.1 * st'.fullRes i.1 j.1 ^ 2 * st'.siteA j.1 := by
        unfold GlobalStageState.activeK; rw [ite_eq_right h, ht]
      have e2 : M i j = (st.t : ℂ) * st.siteA i.1 * st.fullRes i.1 j.1 ^ 2 * st.siteA j.1 := by
        change st.activeK (φ i) (φ j) = _
        unfold GlobalStageState.activeK; rw [ite_eq_right h']
      rw [ite_eq_right h, zero_add, e1, e2]
      exact kernel_entry ht0 (hA i.1 i.2) (hA j.1 j.2) (hA' i.1 i.2) (hdA i.1 i.2) (hdA j.1 j.2)
  have row : ∀ i, ∑ j, ‖(st'.activeK - M) i j‖ ≤ R := fun i => by
    refine (Finset.sum_le_sum fun j _ => entry i j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum]
    rw [Finset.sum_coe_sort st'.activeSet fun j => 2 * CA * a * ‖st'.fullRes i.1 j‖ ^ 2 + CA ^ 2 *
      (2 * (‖st'.fullRes i.1 j - st.fullRes i.1 j‖ * ‖st'.fullRes i.1 j‖) +
        ‖st'.fullRes i.1 j - st.fullRes i.1 j‖ ^ 2)]
    have h1 := hrow i.1 i.2
    have h2 := hdiff i.1 i.2
    have h3 : st.t * ∑ j ∈ st'.activeSet, ‖st'.fullRes i.1 j - st.fullRes i.1 j‖ * ‖st'.fullRes i.1 j‖ ≤ y * G := by
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq st'.activeSet
        (fun j => ‖st'.fullRes i.1 j - st.fullRes i.1 j‖) (fun j => ‖st'.fullRes i.1 j‖)
      refine le_of_sq_le_sq ?_ (mul_nonneg hy hG)
      calc _ = st.t ^ 2 * (∑ j ∈ st'.activeSet, ‖st'.fullRes i.1 j - st.fullRes i.1 j‖ * ‖st'.fullRes i.1 j‖) ^ 2 := by
            ring
        _ ≤ st.t ^ 2 * _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = (st.t * ∑ j ∈ st'.activeSet, ‖st'.fullRes i.1 j - st.fullRes i.1 j‖ ^ 2) *
            (st.t * ∑ j ∈ st'.activeSet, ‖st'.fullRes i.1 j‖ ^ 2) := by ring
        _ ≤ y ^ 2 * G ^ 2 := mul_le_mul h2 h1 (by positivity) (sq_nonneg _)
        _ = _ := by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * CA * a by positivity)
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h3 zero_le_two) h2) (sq_nonneg CA)
    rw [hR]
    linarith
  have hsym : ∀ i j, (st'.activeK - M) i j = (st'.activeK - M) j i := fun i j => by
    rw [Matrix.sub_apply, Matrix.sub_apply]
    exact congrArg₂ (· - ·) (congrFun (congrFun hK' j) i) (congrFun (congrFun hK (φ j)) (φ i))
  have hE := ResetGeom.opNormLe_of_row_col_sum (st'.activeK - M) hR0 hR0 row fun j =>
    (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hsym i j])).trans (row j)
  rw [Real.sqrt_mul_self hR0] at hE
  have h := Traces.opNormLe_add hMr hE
  rwa [add_sub_cancel] at h

/-- **The kernel of the record** against the one of the state: a diagonal congruence with factors of modulus one, and the
diagonal. -/
theorem recK_of_activeK (st : GlobalStageState L) (ht0 : 0 ≤ st.t) {r d : ℝ} (hd : 0 ≤ d)
    (hdiag : ∀ i ∈ st.activeSet, st.t * (‖st.siteA i‖ * ‖st.fullRes i i‖) ^ 2 + st.t * ‖st.siteWdiag i‖ ^ 2 ≤ d)
    (hr : Traces.OpNormLe st.activeK r) : Traces.OpNormLe ((recOf st).K st.t) (r + d) := by
  classical
  set P := inclMat st.activeSet * st.activeK * (inclMat st.activeSet)ᵀ with hP
  have hPr : Traces.OpNormLe P r := by
    have := Traces.opNormLe_mul (Traces.opNormLe_mul (opNormLe_inclMat st.activeSet) hr)
      (opNormLe_inclMat_transpose st.activeSet)
    rwa [one_mul, mul_one] at this
  have hPe : ∀ i j, P i j = if h : i ∈ st.activeSet ∧ j ∈ st.activeSet then st.activeK ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by
    intro i j
    rw [hP, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, inclMat, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hj : j ∈ st.activeSet
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : {i // i ∈ st.activeSet}) (fun b _ hb =>
        ite_eq_right fun h => hb (Subtype.ext h.symm)) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      by_cases hi : i ∈ st.activeSet
      · rw [Finset.sum_eq_single (⟨i, hi⟩ : {i // i ∈ st.activeSet}) (fun b _ hb =>
          ite_eq_right fun h => hb (Subtype.ext h.symm)) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl,
          dite_eq_left ⟨hi, hj⟩]
      · rw [dite_eq_right fun h => hi h.1]
        exact Finset.sum_eq_zero fun b _ => ite_eq_right fun (h : i = b.1) => hi (by rw [h]; exact b.2)
    · rw [dite_eq_right fun h => hj h.2]
      exact Finset.sum_eq_zero fun b _ => ite_eq_right fun (h : j = b.1) => hj (by rw [h]; exact b.2)
  obtain ⟨u, hu, huA⟩ : ∃ u : Torus3D L → ℂ, (∀ i, ‖u i‖ ≤ 1) ∧ ∀ i, u i * st.siteA i = (‖st.siteA i‖ : ℂ) := by
    refine ⟨fun i => (‖st.siteA i‖ : ℂ) * (st.siteA i)⁻¹, fun i => ?_, fun i => ?_⟩
    · dsimp only
      rw [norm_mul, Complex.norm_real, norm_norm, norm_inv]
      exact mul_inv_le_one
    · dsimp only
      by_cases h : st.siteA i = 0
      · rw [h]; simp
      · rw [mul_assoc, inv_mul_cancel₀ h, mul_one]
  have h1 := GapALegalForm.opNormLe_congr_diag (D := u) zero_le_one hPr hu
  rw [one_pow, one_mul] at h1
  let e : Torus3D L → ℂ := fun i => (recOf st).K st.t i i - u i * P i i * u i
  have he : ∀ i, ‖e i‖ ≤ d := fun i => by
    change ‖(recOf st).K st.t i i - u i * P i i * u i‖ ≤ d
    rw [hPe]
    by_cases hi : i ∈ st.activeSet
    · rw [dite_eq_left ⟨hi, hi⟩]
      have e1 : (recOf st).K st.t i i = (st.t : ℂ) * ‖st.siteA i‖ * st.fullRes i i ^ 2 * ‖st.siteA i‖ := by
        unfold Diffu.StageRec.K recOf; simp only [hi, and_self, ↓reduceIte]
      have e2 : st.activeK ⟨i, hi⟩ ⟨i, hi⟩ = (st.t : ℂ) * st.siteWdiag i ^ 2 := by
        unfold GlobalStageState.activeK; rw [ite_eq_left rfl]
      rw [e1, e2]
      refine (norm_sub_le _ _).trans (le_trans (add_le_add (le_of_eq ?_) ?_) (hdiag i hi))
      · simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0, norm_norm]; ring
      · rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
        have hn : 0 ≤ st.t * ‖st.siteWdiag i‖ ^ 2 := by positivity
        calc _ ≤ 1 * (st.t * ‖st.siteWdiag i‖ ^ 2) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hu i) hn) (hu i) (norm_nonneg _) (by positivity)
          _ = _ := by ring
    · rw [dite_eq_right fun h => hi h.1]
      have e1 : (recOf st).K st.t i i = 0 := by
        unfold Diffu.StageRec.K recOf; simp only [hi, and_self, ↓reduceIte]; simp
      rw [e1]; simpa using hd
  have hsum : (recOf st).K st.t = Matrix.diagonal u * P * Matrix.diagonal u + Matrix.diagonal e := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : i = j
    · subst h
      rw [Matrix.diagonal_apply_eq]
      change _ = _ + ((recOf st).K st.t i i - _)
      ring
    · rw [Matrix.diagonal_apply_ne _ h, add_zero, hPe]
      by_cases hij : i ∈ st.activeSet ∧ j ∈ st.activeSet
      · rw [dite_eq_left hij]
        have e2 : st.activeK ⟨i, hij.1⟩ ⟨j, hij.2⟩ =
            (st.t : ℂ) * st.siteA i * st.fullRes i j ^ 2 * st.siteA j := by
          unfold GlobalStageState.activeK
          rw [ite_eq_right fun e => h (congrArg (fun x : {i // i ∈ st.activeSet} => x.1) e)]
        have e1 : (recOf st).K st.t i j = (st.t : ℂ) * ‖st.siteA i‖ * st.fullRes i j ^ 2 * ‖st.siteA j‖ := by
          unfold Diffu.StageRec.K recOf; simp only [hij.1, hij.2, and_self, ↓reduceIte]
        rw [e1, e2, ← huA i, ← huA j]; ring
      · rw [dite_eq_right hij, mul_zero, zero_mul]
        unfold Diffu.StageRec.K recOf; simp only [hij, ↓reduceIte]; simp
  rw [hsum]
  exact Traces.opNormLe_add h1 (Traces.opNormLe_diagonal e hd he)

end Kernel

/-! ## The stage of the run -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

/-- Constant of `StageView.close_all`. -/
def closeK (k : Consts3 ha hab hb) : ℝ :=
  1 + 6 * (resetRowC (refP k) * (logK k + 16)) ^ 2 + 4 * comK k + sitC (refP k) * (2 * logK k + 17) +
    (2 * logK k + 17)

lemma one_le_closeK (k : Consts3 ha hab hb) : 1 ≤ closeK k := by
  have h1 := comK_nonneg k
  have h2 := sitC_nonneg k
  have h3 := logK_nonneg k
  have h4 : 0 ≤ sitC (refP k) * (2 * logK k + 17) := by positivity
  unfold closeK; nlinarith [sq_nonneg (resetRowC (refP k) * (logK k + 16))]

/-- The size of the errors of stage `n`. -/
def errClk (z : Hz k) (n : ℕ) : ℝ := z.H.clock n ^ rateExp

lemma errClk_nn (z : Hz k) (n : ℕ) : 0 ≤ errClk z n := Real.rpow_nonneg (z.H.clock_pos n).le _

lemma errClk_le_one (z : Hz k) (n : ℕ) : errClk z n ≤ 1 :=
  Real.rpow_le_one (z.H.clock_pos n).le (z.H.clock_le_one n)
    (by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num)

lemma clock_le_errClk (z : Hz k) (n : ℕ) : z.H.clock n ≤ errClk z n := by
  have h := Real.rpow_le_rpow_of_exponent_ge (z.H.clock_pos n) (z.H.clock_le_one n)
    (show rateExp ≤ 1 by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num)
  rwa [Real.rpow_one] at h

lemma stage_budgets (z : Hz k) (n : ℕ) : budget3 z.H exp3 k.Cθ n ≤ logK k * errClk z n ∧
    precBd z.H n ≤ 16 * errClk z n ∧ z.H.clock (n + 1) ^ Freedman.sPar ≤ errClk z n ^ 2 := by
  have t0 := z.H.clock_pos n
  have t1 := z.H.clock_pos (n + 1)
  have l0 := z.H.clock_le_one n
  have hle : z.H.clock (n + 1) ≤ z.H.clock n := clock_succ_le z.H n
  have hrate : rateExp = exp3 / 2 := by unfold rateExp exp3; ring
  have p3 : ∀ t : ℝ, 0 ≤ t → t ≤ z.H.clock n → t ^ (5000 : ℕ) ≤ errClk z n := fun t ht hts => by
    refine (pow_le_pow_left₀ ht hts _).trans ?_
    unfold errClk
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge t0 l0 ?_
    unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold errClk; rw [hrate]; exact logBudget z.H k.hCθ.le exp3_pos n t1 hle
  · unfold precBd; linarith [p3 _ t0.le le_rfl, p3 _ t1.le hle]
  · unfold errClk
    rw [← Real.rpow_natCast, ← Real.rpow_mul t0.le]
    exact (Real.rpow_le_rpow t1.le hle (by unfold Freedman.sPar; norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge t0 l0 (by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num))

/-- The dampings through commit and second reset. -/
lemma HalfView.damping {ω : z.Om} {n : ℕ} {mid N : GlobalStageState z.H.L} (V : HalfView z ω n mid N) :
    ∀ i ∈ N.activeSet, ‖(N.site i).rExact - (mid.site i).rExact‖ ≤ budget3 z.H exp3 k.Cθ n := by
  have hB := budget3_nonneg z n
  cases V with
  | noclear => intro i _; rw [sub_self, norm_zero]; exact hB
  | clear V F hcl R hTT zz rs hz =>
    intro i hi
    have hi' : i ∈ (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).activeSet := hi
    rw [updateActiveR_rExact _ _ rs i hi']
    dsimp only
    rw [(applySimultaneousCommit_site_surv mid z.P.σ (fullOmegaTrueSign ω) V F hi').2.2.2.2.2.1, add_sub_cancel_left]
    exact (norm_le_pi_norm zz ⟨i, hi'⟩).trans hz

/-- The numbers of `StageView.close_all`. -/
lemma close_num (z : Hz k) (n : ℕ) {se mid N : GlobalStageState z.H.L} (hmt : mid.t = z.H.clock (n + 1))
    (hs1 : N.activeSet ⊆ se.activeSet)
    (first : ∀ i ∈ se.activeSet, z.H.clock (n + 1) * ∑ j ∈ se.activeSet, ‖mid.fullRes i j - se.fullRes i j‖ ^ 2 ≤
        (resetRowC z.P * (budget3 z.H exp3 k.Cθ n + precBd z.H n)) ^ 2 ∧
      ‖mid.siteA i - se.siteA i‖ ≤ sitC z.P * (budget3 z.H exp3 k.Cθ n + precBd z.H n))
    (hz0 : ∀ i ∈ se.activeSet, ‖(mid.site i).rExact - (se.site i).rExact‖ ≤
      budget3 z.H exp3 k.Cθ n + precBd z.H n)
    (hs2 : ∀ i ∈ N.activeSet, mid.t * ∑ j ∈ N.activeSet, ‖N.fullRes i j - mid.fullRes i j‖ ^ 2 ≤
        2 * (resetRowC z.P * budget3 z.H exp3 k.Cθ n) ^ 2 +
          2 * (comK k * z.H.clock (n + 1) ^ Freedman.sPar) ∧
      ‖N.siteA i - mid.siteA i‖ ≤ sitC z.P * budget3 z.H exp3 k.Cθ n)
    (hdamp : ∀ i ∈ N.activeSet, ‖(N.site i).rExact - (mid.site i).rExact‖ ≤ budget3 z.H exp3 k.Cθ n) :
    ∀ i ∈ N.activeSet,
      z.H.clock (n + 1) * ∑ j ∈ N.activeSet, ‖N.fullRes i j - se.fullRes i j‖ ^ 2 ≤ (closeK k * errClk z n) ^ 2 ∧
      ‖N.siteA i - se.siteA i‖ ≤ closeK k * errClk z n ∧
      ‖(N.site i).rExact - (se.site i).rExact‖ ≤ closeK k * errClk z n := by
  intro i hi
  obtain ⟨p4, p5, p1⟩ := stage_budgets z n
  have hx0 := errClk_nn z n
  set x := errClk z n
  have t1 := z.H.clock_pos (n + 1)
  have b0 := budget3_nonneg z n
  have b1 := precBd_nonneg z.H n
  have k1 := resetRowC_nonneg (refP k)
  have k2 := sitC_nonneg k
  have k3 := comK_nonneg k
  have k4 := logK_nonneg k
  have c1 : resetRowC z.P = resetRowC (refP k) := rfl
  have c2 : sitC z.P = sitC (refP k) := rfl
  set Y := resetRowC (refP k) * (logK k + 16) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hK1 := one_le_closeK k
  have hKe : closeK k = 1 + 6 * Y ^ 2 + 4 * comK k + sitC (refP k) * (2 * logK k + 17) + (2 * logK k + 17) := rfl
  have k6 : 0 ≤ sitC (refP k) * (2 * logK k + 17) := by positivity
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hY2 : 0 ≤ Y ^ 2 := sq_nonneg Y
  have g5 : budget3 z.H exp3 k.Cθ n + (budget3 z.H exp3 k.Cθ n + precBd z.H n) ≤ (2 * logK k + 17) * x := by
    linarith
  have m1 : (resetRowC z.P * (budget3 z.H exp3 k.Cθ n + precBd z.H n)) ^ 2 ≤ Y ^ 2 * x ^ 2 := by
    rw [c1, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine (mul_le_mul_of_nonneg_left (add_le_add p4 p5) k1).trans (le_of_eq ?_)
    rw [hY]; ring
  have m2 : (resetRowC z.P * budget3 z.H exp3 k.Cθ n) ^ 2 ≤ Y ^ 2 * x ^ 2 := by
    refine le_trans ?_ m1
    rw [c1]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) k1) 2
  refine ⟨?_, ?_, ?_⟩
  · have e := sum_sq_add_le N.activeSet t1.le (fun j => N.fullRes i j - mid.fullRes i j)
      (fun j => mid.fullRes i j - se.fullRes i j)
    simp only [sub_add_sub_cancel] at e
    have f1 := (sum_sq_mono (S := se.activeSet) hs1 t1.le fun j => mid.fullRes i j - se.fullRes i j).trans
      ((first i (hs1 hi)).1.trans m1)
    have f2 := (hs2 i hi).1
    rw [hmt] at f2
    have f3 := mul_le_mul_of_nonneg_left p1 k3
    have f4 : closeK k ≤ closeK k ^ 2 := sq_ge_self hK1
    refine e.trans ?_
    rw [mul_pow]
    calc _ ≤ (6 * Y ^ 2 + 4 * comK k) * x ^ 2 := by linarith
      _ ≤ closeK k ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hx2
  · have g3 := norm_add_le (N.siteA i - mid.siteA i) (mid.siteA i - se.siteA i)
    rw [sub_add_sub_cancel] at g3
    refine (g3.trans (add_le_add (hs2 i hi).2 (first i (hs1 hi)).2)).trans ?_
    rw [c2, ← mul_add]
    refine (mul_le_mul_of_nonneg_left g5 k2).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hx0
  · have g3 := norm_add_le ((N.site i).rExact - (mid.site i).rExact) ((mid.site i).rExact - (se.site i).rExact)
    rw [sub_add_sub_cancel] at g3
    refine (g3.trans (add_le_add (hdamp i hi) (hz0 i (hs1 hi)))).trans (g5.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hx0

lemma next_sub {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} {D : ExecDataM P H X V}
    {ω : FullOmega H.L H.m X V} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E : ℝ} :
    (execNextM D ω s st E).activeSet ⊆ (execSweepStateM D ω s st E).activeSet := fun _ hi => mem_next_iff.1 hi

/-- The first reset adds the root to the damping. -/
lemma next_damp {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} {D : ExecDataM P H X V}
    {ω : FullOmega H.L H.m X V} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E e₀ : ℝ}
    (hz : ∀ i, ‖execZM D ω s st E i‖ ≤ e₀) : ∀ i ∈ (execSweepStateM D ω s st E).activeSet,
    ‖((execNextM D ω s st E).site i).rExact - ((execSweepStateM D ω s st E).site i).rExact‖ ≤ e₀ := by
  intro i hi
  have hr : ((execNextM D ω s st E).site i).rExact = ((execSweepStateM D ω s st E).site i).rExact +
      execZM D ω s st E ⟨i, hi⟩ := by
    unfold execNextM execNextWith
    exact updateActiveR_rExact _ _ _ i hi
  rw [hr, add_sub_cancel_left]; exact hz _

/-- **Rows, factors and dampings from the sweep end to the next stage**, at every stage. -/
theorem StageView.close_all {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L}
    {cuts : Finset ℝ} {E : ℝ} {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N)
    (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (hE : E ∈ Ioo z.P.u z.P.v) :
    N.t = z.H.clock (n + 1) ∧ N.activeSet ⊆ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).activeSet ∧
      ∀ i ∈ N.activeSet,
        z.H.clock (n + 1) * ∑ j ∈ N.activeSet,
            ‖N.fullRes i j - (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes i j‖ ^ 2 ≤
          (closeK k * errClk z n) ^ 2 ∧
        ‖N.siteA i - (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).siteA i‖ ≤ closeK k * errClk z n ∧
        ‖(N.site i).rExact - ((execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).site i).rExact‖ ≤
          closeK k * errClk z n := by
  obtain ⟨-, hmt⟩ := V.mid_legal L h1 h2 h3 h4 hE
  obtain ⟨hNm, hs1', hs2⟩ := V.half.close hmt V.legal
  have hs1 := hs1'.trans (next_sub (D := Ex3 z T) (ω := ω) (s := ⟨n, hn⟩) (st := st) (E := E))
  have q1 := fun i hi => V.first_reset L h1 h2 h3 h4 hE (i := i) hi
  have q0 := fun x => root_small (s := ⟨n, hn⟩) L h1 h2 h3 h4 V.buf hE V.off x
  have q2 : ∀ i ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).activeSet,
      ‖((execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).site i).rExact -
        ((execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).site i).rExact‖ ≤
        budget3 z.H exp3 k.Cθ n + precBd z.H n := by
    with_reducible exact next_damp q0
  have q4 := V.half.damping
  with_reducible exact ⟨hNm.trans hmt, hs1, close_num z n hmt hs1 q1 q2 hs2 q4⟩

lemma activeK_symm {L : ℕ} [NeZero L] (hL : 3 ≤ L) (st : GlobalStageState L) : st.activeKᵀ = st.activeK := by
  have hG : st.fullResᵀ = st.fullRes := by
    unfold GlobalStageState.fullRes; rw [Matrix.transpose_nonsing_inv, fullOp_transpose hL st]
  ext i j
  rw [Matrix.transpose_apply]
  unfold GlobalStageState.activeK
  by_cases h : i = j
  · subst h; rfl
  · have h1 : st.fullRes j.1 i.1 = st.fullRes i.1 j.1 := congrFun (congrFun hG i.1) j.1
    rw [ite_eq_right h, ite_eq_right (Ne.symm h), h1]; ring

/-- Cap of the factors, and of the diagonal, near a legal state. -/
def capK (k : Consts3 ha hab hb) : ℝ := (refP k).C_A + closeK k
def wdK (k : Consts3 ha hab hb) : ℝ := capK k * diagC (refP k) + ((refP k).C_r + closeK k)

/-- **The constant of the kernel** in the resets and the commit of one stage. -/
def kerCK (k : Consts3 ha hab hb) : ℝ :=
  2 * capK k * closeK k * (diagC (refP k) / (refP k).c_r) +
    capK k ^ 2 * (2 * (closeK k * Real.sqrt (diagC (refP k) / (refP k).c_r)) + closeK k ^ 2) +
    (3 * wdK k ^ 2 + 2 * (capK k * closeK k) ^ 2)

lemma capK_nn (k : Consts3 ha hab hb) : 0 ≤ capK k := by
  have h1 : 0 ≤ (refP k).C_A := (refP k).hcA_pos.le.trans (refP k).hcA_le
  have := one_le_closeK k
  unfold capK; linarith

lemma wdK_nn (k : Consts3 ha hab hb) : 0 ≤ wdK k := by
  have h1 := capK_nn k
  have h2 := (diagC_pos (refP k)).le
  have h3 := (refP k).hcr_pos.le.trans (refP k).hcr_le
  have := one_le_closeK k
  unfold wdK; positivity

lemma kerCK_nn (k : Consts3 ha hab hb) : 0 ≤ kerCK k := by
  have h1 := capK_nn k
  have h2 : 0 ≤ diagC (refP k) / (refP k).c_r := div_nonneg (diagC_pos _).le (refP k).hcr_pos.le
  have := one_le_closeK k
  unfold kerCK; positivity

/-- The kernel of a legal state against a state with close rows, factors and dampings. -/
theorem kernel_close_num (z : Hz k) (n : ℕ) {η : Torus3D z.H.L → Bool} {se N : GlobalStageState z.H.L}
    (hleg : LegalStageBoundary z.P z.H η N) (hNt : N.t = z.H.clock (n + 1)) (hst : se.t = z.H.clock (n + 1))
    (hs1 : N.activeSet ⊆ se.activeSet)
    (hc : ∀ i ∈ N.activeSet,
      z.H.clock (n + 1) * ∑ j ∈ N.activeSet, ‖N.fullRes i j - se.fullRes i j‖ ^ 2 ≤ (closeK k * errClk z n) ^ 2 ∧
      ‖N.siteA i - se.siteA i‖ ≤ closeK k * errClk z n ∧
      ‖(N.site i).rExact - (se.site i).rExact‖ ≤ closeK k * errClk z n) {r : ℝ}
    (hr : Traces.OpNormLe se.activeK r) : Traces.OpNormLe N.activeK (r + kerCK k * errClk z n) := by
  have hL3 : 3 ≤ z.H.L := by have := z.H.hL_ge8; omega
  have t1 := z.H.clock_pos (n + 1)
  have tx : z.H.clock (n + 1) ≤ errClk z n := (clock_succ_le z.H n).trans (clock_le_errClk z n)
  have hx0 := errClk_nn z n
  have hx1 := errClk_le_one z n
  set x := errClk z n
  set t := z.H.clock (n + 1) with ht
  have hK1 := one_le_closeK k
  have hKe : 0 ≤ closeK k := by linarith
  set K := closeK k with hK
  have hKx : 0 ≤ K * x := mul_nonneg hKe hx0
  have hKx1 : K * x ≤ K := mul_le_of_le_one_right hKe hx1
  have hcap := capK_nn k
  have hw0 := wdK_nn k
  have hΓ : 0 ≤ diagC (refP k) / (refP k).c_r := div_nonneg (diagC_pos _).le (refP k).hcr_pos.le
  have hd0 := (diagC_pos (refP k)).le
  have hCA : z.P.C_A = (refP k).C_A := rfl
  have hCr : z.P.C_r = (refP k).C_r := rfl
  have hdg : diagC z.P = diagC (refP k) := rfl
  have hA' : ∀ i ∈ N.activeSet, ‖N.siteA i‖ ≤ (refP k).C_A := fun i hi => (hleg.A_bounds i hi).2.1
  have hA : ∀ i ∈ N.activeSet, ‖se.siteA i‖ ≤ capK k := fun i hi => by
    have h1 := norm_sub_norm_le (se.siteA i) (N.siteA i)
    rw [norm_sub_rev] at h1
    have h2 := hA' i hi
    have h3 := (hc i hi).2.1
    unfold capK; linarith
  have hcapA : (refP k).C_A ≤ capK k := by unfold capK; linarith
  have hdiff := fun i hi => (hc i hi).1
  have hdiagD : ∀ i ∈ N.activeSet, t * ‖N.fullRes i i - se.fullRes i i‖ ^ 2 ≤ (K * x) ^ 2 := fun i hi =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ‖N.fullRes i j - se.fullRes i j‖ ^ 2)
      (fun _ _ => sq_nonneg _) hi) t1.le).trans (hdiff i hi)
  have hG : ∀ i ∈ N.activeSet, ‖N.fullRes i i‖ ≤ diagC (refP k) := fun i hi => pre_diag_le hleg hi
  have hr' : ∀ i ∈ N.activeSet, ‖(N.site i).rExact‖ ≤ (refP k).C_r := fun i hi => (hleg.r_bounds i hi).2.2
  have w1 : ∀ i ∈ N.activeSet, ‖N.siteWdiag i‖ ≤ wdK k := fun i hi => by
    refine (wdiag_norm_le N i).trans ?_
    have h1 := mul_le_mul ((hA' i hi).trans hcapA) (hG i hi) (norm_nonneg _) hcap
    have h2 := hr' i hi
    unfold wdK; linarith
  have w2 : ∀ i ∈ N.activeSet, ‖se.siteWdiag i‖ ≤ wdK k + capK k * ‖N.fullRes i i - se.fullRes i i‖ := fun i hi => by
    refine (wdiag_norm_le se i).trans ?_
    have h0 : ‖se.fullRes i i‖ ≤ diagC (refP k) + ‖N.fullRes i i - se.fullRes i i‖ := by
      have h1 := norm_sub_norm_le (se.fullRes i i) (N.fullRes i i)
      rw [norm_sub_rev] at h1
      linarith [hG i hi]
    have h1 := mul_le_mul (hA i hi) h0 (norm_nonneg _) hcap
    have h2 := norm_sub_norm_le (se.site i).rExact (N.site i).rExact
    rw [norm_sub_rev] at h2
    have h3 := (hc i hi).2.2
    have h4 := hr' i hi
    unfold wdK; linarith
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hd : ∀ i ∈ N.activeSet, se.t * ‖N.siteWdiag i‖ ^ 2 + se.t * ‖se.siteWdiag i‖ ^ 2 ≤
      (3 * wdK k ^ 2 + 2 * (capK k * K) ^ 2) * x := fun i hi => by
    rw [hst]
    set D := ‖N.fullRes i i - se.fullRes i i‖ with hD
    have hD0 : 0 ≤ D := norm_nonneg _
    have e1 := pow_le_pow_left₀ (norm_nonneg _) (w1 i hi) 2
    have e2 := pow_le_pow_left₀ (norm_nonneg _) (w2 i hi) 2
    have e3 : (wdK k + capK k * D) ^ 2 ≤ 2 * wdK k ^ 2 + 2 * capK k ^ 2 * D ^ 2 := by
      nlinarith [sq_nonneg (wdK k - capK k * D)]
    have e4 := mul_le_mul_of_nonneg_left (hdiagD i hi) (show 0 ≤ 2 * capK k ^ 2 by positivity)
    have e5 := mul_le_mul_of_nonneg_left (add_le_add e1 (e2.trans e3)) t1.le
    have e6 := mul_le_mul_of_nonneg_right tx (show 0 ≤ 3 * wdK k ^ 2 by positivity)
    have e7 := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 2 * (capK k * K) ^ 2 by positivity)
    calc _ = t * (‖N.siteWdiag i‖ ^ 2 + ‖se.siteWdiag i‖ ^ 2) := by ring
      _ ≤ _ := e5
      _ = t * (3 * wdK k ^ 2) + 2 * capK k ^ 2 * (t * D ^ 2) := by ring
      _ ≤ x * (3 * wdK k ^ 2) + 2 * capK k ^ 2 * (K * x) ^ 2 := add_le_add e6 e4
      _ = x * (3 * wdK k ^ 2) + 2 * (capK k * K) ^ 2 * x ^ 2 := by ring
      _ ≤ _ := by linarith
  have h := activeK_close se N hs1 (hNt.trans hst.symm) (hst ▸ t1.le) (activeK_symm hL3 se) (activeK_symm hL3 N)
    hcap hKx (Real.sqrt_nonneg (diagC (refP k) / (refP k).c_r)) hKx (by positivity) hA
    (fun i hi => (hA' i hi).trans hcapA) (fun i hi => (hc i hi).2.1)
    (fun i hi => by
      rw [Real.sq_sqrt hΓ, hst, ← hNt]
      exact pre_ward hleg hi)
    (fun i hi => by rw [hst]; exact hdiff i hi) hd hr
  refine Traces.opNormLe_mono h (add_le_add le_rfl ?_)
  rw [Real.sq_sqrt hΓ]
  have e8 := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ capK k ^ 2 * K ^ 2 by positivity)
  unfold kerCK
  rw [← hK]
  linarith

/-- The kernel of the record of a legal state. -/
theorem recK_legal (z : Hz k) (n : ℕ) {η : Torus3D z.H.L → Bool} {N : GlobalStageState z.H.L}
    (hleg : LegalStageBoundary z.P z.H η N) (hNt : N.t = z.H.clock n) {r : ℝ} (hr : Traces.OpNormLe N.activeK r) :
    Traces.OpNormLe ((recOf N).K N.t) (r + 2 * wdK k ^ 2 * errClk z n) := by
  have t1 := z.H.clock_pos n
  have hcap := capK_nn k
  have hw0 := wdK_nn k
  have hd0 := (diagC_pos (refP k)).le
  have hK1 := one_le_closeK k
  have hCr : 0 ≤ (refP k).C_r := (refP k).hcr_pos.le.trans (refP k).hcr_le
  have hcapA : (refP k).C_A ≤ capK k := by unfold capK; linarith
  refine recK_of_activeK N (hNt ▸ t1.le) (mul_nonneg (by positivity) (errClk_nn z n)) (fun i hi => ?_) hr
  have hA : ‖N.siteA i‖ ≤ capK k := (hleg.A_bounds i hi).2.1.trans hcapA
  have hG : ‖N.fullRes i i‖ ≤ diagC (refP k) := pre_diag_le hleg hi
  have hr' : ‖(N.site i).rExact‖ ≤ (refP k).C_r := (hleg.r_bounds i hi).2.2
  have h1 := mul_le_mul hA hG (norm_nonneg _) hcap
  have h2 : ‖N.siteA i‖ * ‖N.fullRes i i‖ ≤ wdK k := by unfold wdK; linarith
  have h3 : ‖N.siteWdiag i‖ ≤ wdK k := (wdiag_norm_le N i).trans (by unfold wdK; linarith)
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [hNt]
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) t1.le
  have h7 := mul_le_mul_of_nonneg_right (clock_le_errClk z n) (show 0 ≤ 2 * wdK k ^ 2 by positivity)
  linarith

end

end Anderson3D.AugSweep
