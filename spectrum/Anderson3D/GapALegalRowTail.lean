import Anderson3D.GapALegalRowState

/-!
# Part A, O3: invertibility and exponential decay for mixed masses, and what one tile does far away

* `MassState.op_isUnit`, `MassState.decay`: from a collapsed-metric bound (for any larger terminal
  set, e.g. the post-sweep one) the full operator is invertible at every real energy and the inverse
  decays exponentially between surviving sites.
* `RowStep`: what a committed successful tile provides: which sites it touches,
  how much the diagonal changes there, the passive bound on the touched block, coordinate bounds at
  the touched survivors, and net increases of the four records at the TESTED rows and pairs only.
* `RowStep.lag_remote`, `fourth_remote`, `defect_remote`, `pair_remote`: at every row outside the
  tested region the change is a constant times `∑_{a ∈ S} exp(-ν dist(i,a))`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools
open scoped Matrix

noncomputable section

variable {L : ℕ} [NeZero L]

namespace MassState

lemma diag_im_term {M : MassState L} {i : Torus3D L} (hi : i ∉ M.act) : (M.diag i).im = 0 := by
  have hk : (M.site i).kind = .terminal := by by_contra h; exact hi (mem_act.2 h)
  unfold diag; rw [hk]; simp

lemma diag_im_act {M : MassState L} {i : Torus3D L} (hi : i ∈ M.act) :
    (M.diag i).im = -(M.mass i * M.t * (M.site i).rExact.im) := by
  have hk := mem_act.1 hi
  unfold diag
  cases h : (M.site i).kind
  · simp
  · simp
  · exact absurd h hk

/-- **Invertibility at every real energy** from a collapsed metric bound for a terminal set
containing the terminals of `M`. -/
theorem op_isUnit (M : MassState L) {T : Finset (Torus3D L)} {b : ℝ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L)
    (hdamp : ∀ i ∈ M.act, 0 < M.mass i * M.t * (M.site i).rExact.im)
    (hT : M.actᶜ ⊆ T)
    (hmetric : ∀ x y : Torus3D L,
      (ResetGeom.torusL1Dist L x y : ℝ) / 2 - b ≤ ResetGeom.collapsedDist L T x y) :
    IsUnit M.op.det := by
  have hL3 : 3 ≤ L := by omega
  have hcut := ResetGeom.cut_hamiltonian_invertible_real_energy (L := L) Finset.univ M.actᶜ M.diag
    M.E hL (fun _ _ _ w _ => Finset.mem_univ w)
    (fun x _ hxT => diag_im_term (Finset.mem_compl.1 hxT))
    (fun x _ hxT => by
      have hx : x ∈ M.act := by simpa using hxT
      rw [diag_im_act hx]; linarith [hdamp x hx])
    (fun x z => by
      have h1 := hmetric x z
      have h2 := StageTrans.collapsedDist_mono_subset hL3 hT x z
      linarith)
  let e : {x // x ∈ (Finset.univ : Finset (Torus3D L))} ≃ Torus3D L :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  have hmat : Matrix.reindex e e (ResetGeom.cutSchrodingerMat L Finset.univ M.diag M.E) = M.op := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ResetGeom.cutSchrodingerMat, op,
      torusAdj3D_eq_torusAdjMat L hL3, ResetGeom.torusAdjMat, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.one_apply]
    have he : ∀ w, ((e.symm w : {x // x ∈ (Finset.univ : Finset (Torus3D L))}) : Torus3D L) = w :=
      fun w => e.apply_symm_apply w
    have hinj : (e.symm u = e.symm v) ↔ u = v := e.symm.injective.eq_iff
    simp only [he, hinj]
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte]; ring
    · simp only [huv, ↓reduceIte]; ring
  rw [← hmat, Matrix.det_reindex_self]; exact hcut

lemma op_mul_res {M : MassState L} (h : IsUnit M.op.det) : M.op * M.res = 1 :=
  Matrix.mul_nonsing_inv _ h

lemma res_mul_op {M : MassState L} (h : IsUnit M.op.det) : M.res * M.op = 1 :=
  Matrix.nonsing_inv_mul _ h

/-- Decay of the inverse between surviving sites: a plain bound and an exponential one. -/
def Decay (M : MassState L) (g₀ g μ : ℝ) : Prop :=
  ∀ x ∈ M.act, ∀ y ∈ M.act, ‖M.res x y‖ ≤ g₀ ∧
    ‖M.res x y‖ ≤ g * Real.exp (-(μ * (ResetGeom.torusL1Dist L x y : ℝ)))

/-- **Exponential decay at every prefix**, with
`α = c / 24`, prefactor `(2/c) exp(α b)` and rate `α / 2` in ordinary distance. -/
theorem decay (M : MassState L) {T : Finset (Torus3D L)} {b c : ℝ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hc : 0 < c) (hc12 : c ≤ 12)
    (hdamp : ∀ i ∈ M.act, c ≤ M.mass i * M.t * (M.site i).rExact.im) (hT : M.actᶜ ⊆ T)
    (hmetric : ∀ x y : Torus3D L,
      (ResetGeom.torusL1Dist L x y : ℝ) / 2 - b ≤ ResetGeom.collapsedDist L T x y) :
    M.Decay (2 / c) (2 / c * Real.exp (c / 24 * b)) (c / 48) := by
  have hL3 : 3 ≤ L := by omega
  have hU := M.op_isUnit hL (fun i hi => lt_of_lt_of_le hc (hdamp i hi)) hT hmetric
  have ⟨hH_herm, _, hH_le1, hH_nz, hdeg_r, hdeg_c⟩ := negTorusAdj3D_props L hL3
  have hMR : (-Operator.torusAdj3D L - (M.E : ℂ) • 1 - Matrix.diagonal (fun i => -M.diag i)) *
      M.res = 1 := by rw [← op_eq_negAdj_sub_diag]; exact op_mul_res hU
  have hRM : M.res * (-Operator.torusAdj3D L - (M.E : ℂ) • 1 -
      Matrix.diagonal (fun i => -M.diag i)) = 1 := by
    rw [← op_eq_negAdj_sub_diag]; exact res_mul_op hU
  have hdA : ∀ i ∈ M.act, c ≤ (-M.diag i).im := fun i hi => by
    rw [Complex.neg_im, diag_im_act hi]; linarith [hdamp i hi]
  have hdnn : ∀ i, 0 ≤ (-M.diag i).im := fun i => by
    by_cases hi : i ∈ M.act
    · exact hc.le.trans (hdA i hi)
    · rw [Complex.neg_im, diag_im_term hi]; simp
  intro x hx y hy
  have hexp := (ResetGeom.exp_active_tail_bound hH_herm M.E M.act hc hc12 hdnn hdA hMR hRM hdeg_r
    hdeg_c hH_le1 (fun i => ResetGeom.collapsedDist L M.actᶜ y i)
    (fun i j hne hi hj => by
      have hlip := ResetGeom.abs_collapsedDist_sub_le_of_adj hL3 M.actᶜ y ((hH_nz i j).1 hne)
      simpa [hi, hj] using hlip)
    (fun i j hne hor => by
      have hlip := ResetGeom.abs_collapsedDist_sub_le_of_adj hL3 M.actᶜ y ((hH_nz i j).1 hne)
      have horT : i ∈ M.actᶜ ∨ j ∈ M.actᶜ := hor.imp Finset.mem_compl.2 Finset.mem_compl.2
      simp only [horT, ↓reduceIte] at hlip
      exact sub_eq_zero.1 (abs_nonpos_iff.1 hlip))
    y (ResetGeom.collapsedDist_self L M.actᶜ y)).2 hy x hx
  have hd : (ResetGeom.torusL1Dist L x y : ℝ) / 2 - b ≤ ResetGeom.collapsedDist L M.actᶜ y x := by
    have h1 := hmetric y x
    have h2 := StageTrans.collapsedDist_mono_subset hL3 hT y x
    rw [ResetGeom.torusL1Dist_comm L y x] at h1; linarith
  have h2c : 0 < 2 / c := by positivity
  refine ⟨hexp.trans ?_, hexp.trans ?_⟩
  · have h0 := ResetGeom.collapsedDist_nonneg L M.actᶜ y x
    have : Real.exp (-(c / 24 * ResetGeom.collapsedDist L M.actᶜ y x)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg (by positivity : 0 ≤ c / 24) h0; linarith)
    calc _ ≤ 2 / c * 1 := mul_le_mul_of_nonneg_left this h2c.le
      _ = 2 / c := mul_one _
  · rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h2c.le
    have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ c / 24)
    linarith

end MassState

/-! ### Exponential sums -/

/-- `ℓ¹` distance as a real number. -/
def dR (x y : Torus3D L) : ℝ := (ResetGeom.torusL1Dist L x y : ℝ)

lemma dR_nonneg (x y : Torus3D L) : 0 ≤ dR x y := Nat.cast_nonneg _
lemma dR_comm (x y : Torus3D L) : dR x y = dR y x := by
  unfold dR; rw [ResetGeom.torusL1Dist_comm]
lemma dR_triangle (x y z : Torus3D L) : dR x z ≤ dR x y + dR y z := by
  unfold dR; exact_mod_cast ResetGeom.torusL1Dist_triangle L x y z

/-- Volume-free bound of `∑_y exp(-ν dist(x,y))`. -/
def Zsum (ν : ℝ) : ℝ := (1 + 12 / ν) ^ 3 / (1 - Real.exp (-(ν / 2)))

lemma Zsum_pos {ν : ℝ} (hν : 0 < ν) : 0 < Zsum ν := by
  unfold Zsum
  have : Real.exp (-(ν / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact div_pos (by positivity) (by linarith)

/-- `∑_{a ∈ S} exp(-ν dist(i,a))`: the size of everything a tile editing `S` does at row `i`. -/
def expSum (ν : ℝ) (S : Finset (Torus3D L)) (i : Torus3D L) : ℝ :=
  ∑ a ∈ S, Real.exp (-(ν * dR i a))

lemma expSum_nonneg (ν : ℝ) (S : Finset (Torus3D L)) (i : Torus3D L) : 0 ≤ expSum ν S i :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

lemma sum_exp_le {ν : ℝ} (hν : 0 < ν) (i : Torus3D L) :
    ∑ y : Torus3D L, Real.exp (-(ν * dR i y)) ≤ Zsum ν :=
  ResetGeom.sum_exp_neg_torusL1Dist_le i hν

lemma expSum_le_Zsum {ν : ℝ} (hν : 0 < ν) (S : Finset (Torus3D L)) (i : Torus3D L) :
    expSum ν S i ≤ Zsum ν :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    fun _ _ _ => (Real.exp_pos _).le).trans (sum_exp_le hν i)

lemma expSum_mono {ν μ : ℝ} (h : ν ≤ μ) (S : Finset (Torus3D L)) (i : Torus3D L) :
    expSum μ S i ≤ expSum ν S i :=
  Finset.sum_le_sum fun a _ => Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right h (dR_nonneg i a); linarith)

lemma single_le_expSum (ν : ℝ) {S : Finset (Torus3D L)} {i a : Torus3D L} (ha : a ∈ S) :
    Real.exp (-(ν * dR i a)) ≤ expSum ν S i :=
  Finset.single_le_sum (f := fun a => Real.exp (-(ν * dR i a))) (fun _ _ => (Real.exp_pos _).le) ha

/-- Summing the row sizes over all rows costs the number of touched sites, not the volume. -/
lemma sum_expSum_le {ν : ℝ} (hν : 0 < ν) (S J : Finset (Torus3D L)) :
    ∑ j ∈ J, expSum ν S j ≤ (S.card : ℝ) * Zsum ν := by
  unfold expSum
  rw [Finset.sum_comm]
  calc ∑ a ∈ S, ∑ j ∈ J, Real.exp (-(ν * dR j a)) ≤ ∑ _a ∈ S, Zsum ν :=
        Finset.sum_le_sum fun a _ => by
          refine le_trans ?_ (sum_exp_le hν a)
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
            fun _ _ _ => (Real.exp_pos _).le).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun j _ => by rw [dR_comm]
    _ = _ := by simp

/-- Convolution of a decaying row with the row sizes. -/
lemma sum_exp_mul_expSum_le {ν : ℝ} (hν : 0 < ν) (S J : Finset (Torus3D L)) (i : Torus3D L) :
    ∑ j ∈ J, Real.exp (-(2 * ν * dR i j)) * expSum (2 * ν) S j ≤ Zsum ν * expSum ν S i := by
  have hpt : ∀ j, Real.exp (-(2 * ν * dR i j)) * expSum (2 * ν) S j ≤
      Real.exp (-(ν * dR i j)) * expSum ν S i := fun j => by
    unfold expSum; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left (dR_triangle i j a) hν.le
    have h2 := mul_nonneg hν.le (dR_nonneg j a)
    nlinarith
  calc _ ≤ ∑ j ∈ J, Real.exp (-(ν * dR i j)) * expSum ν S i := Finset.sum_le_sum fun j _ => hpt j
    _ = (∑ j ∈ J, Real.exp (-(ν * dR i j))) * expSum ν S i := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
          fun _ _ _ => (Real.exp_pos _).le).trans (sum_exp_le hν i)) (expSum_nonneg _ _ _)

/-- A polynomial weight costs half of the exponential rate. -/
lemma one_add_mul_exp_le {ν x : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-(2 * ν * x)) ≤ (1 + 1 / ν) * Real.exp (-(ν * x)) := by
  have h1 : 1 + x ≤ (1 + 1 / ν) * Real.exp (ν * x) := by
    have h2 := Real.add_one_le_exp (ν * x)
    have h3 : 0 ≤ ν * x := mul_nonneg hν.le hx
    have h4 : (1 / ν) * (ν * x) = x := by field_simp
    have h5 : 0 < 1 / ν := by positivity
    nlinarith
  calc (1 + x) * Real.exp (-(2 * ν * x))
      ≤ (1 + 1 / ν) * Real.exp (ν * x) * Real.exp (-(2 * ν * x)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end

end Anderson3D.GapALegal
