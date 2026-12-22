import Anderson3D.GapCRowCut
import Anderson3D.HeatProcessExec

/-!
# Part C, rows after a commit, part 2: decay with a power prefactor, near rows and far rows

Lemma 3.2 of the spectral paper gives decay of the inverses with prefactor `(2/c) exp(C t^(-0.03))`. Trading rate
for prefactor gives `(6/c) exp(-ν dist)` with `ν ≤ 1/(2b)`, i.e. `ν ~ t^1.03`, which is what is needed
against the stored precision `t^5000`.

* `box_decay`, `stage_decay` : this decay for a cut box and for a stage state.
* `cutExt` : the inverse on a box extended by zero.
* `near_compare` : a row of the box inverse against the row of the lattice inverse.
* `far_compare` : the rows of the lattice inverses of two states with the same diagonal on `S`, for a
  row far from the boundary of `S`. No box is used here.
-/

namespace Anderson3D.GapCRow

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.ResetGeom
open AndersonTools

open private cutNegAdjMat cutNegAdjMat_props from Anderson3D.HeatProcessExec

noncomputable section

variable {L : ℕ} [NeZero L]

lemma exp_poly {c ν b d D : ℝ} (hc : 0 < c) (hν : 0 ≤ ν) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1)
    (hD0 : 0 ≤ D) (hD : d / 2 - b ≤ D) :
    2 / c * Real.exp (-(c / 24 * D)) ≤ 6 / c * Real.exp (-(ν * d)) := by
  have h1 : Real.exp (-(c / 24 * D)) ≤ Real.exp 1 * Real.exp (-(ν * d)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hνc hD0, mul_le_mul_of_nonneg_left hD hν]
  have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc 2 / c * Real.exp (-(c / 24 * D)) ≤ 2 / c * (3 * Real.exp (-(ν * d))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le))
          (by positivity)
    _ = _ := by ring

/-- **Decay of the inverse on a cut box** between non-terminal sites. -/
theorem box_decay (Q T : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) {b c ν : ℝ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hc : 0 < c) (hc12 : c ≤ 12)
    (hν : 0 ≤ ν) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1)
    (hno_cut : ∀ x ∈ Q, x ∈ T → ∀ w : Torus3D L, torusAdj L x w → w ∈ Q)
    (hreal : ∀ x ∈ Q, x ∈ T → (y x).im = 0)
    (hdamp : ∀ x ∈ Q, x ∉ T → c ≤ -(y x).im)
    (hmetric : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L T x z) :
    IsUnit (cutSchrodingerMat L Q y E).det ∧
    ∀ i k : {x // x ∈ Q}, i.1 ∉ T → k.1 ∉ T →
      ‖(cutSchrodingerMat L Q y E)⁻¹ i k‖ ≤ 6 / c * Real.exp (-(ν * dR i.1 k.1)) := by
  classical
  have hL3 : 3 ≤ L := by omega
  have hU : IsUnit (cutSchrodingerMat L Q y E).det :=
    cut_hamiltonian_invertible_real_energy Q T y E hL hno_cut hreal
      (fun x hx hxT => by linarith [hdamp x hx hxT]) (fun x z => by linarith [hmetric x z])
  refine ⟨hU, fun i k hi hk => ?_⟩
  have hMR : cutSchrodingerMat L Q y E * (cutSchrodingerMat L Q y E)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hU
  have hRM : (cutSchrodingerMat L Q y E)⁻¹ * cutSchrodingerMat L Q y E = 1 :=
    Matrix.nonsing_inv_mul _ hU
  let H₀ := cutNegAdjMat Q
  have hM_eq : H₀ - (E : ℂ) • 1 - Matrix.diagonal (fun k : {x // x ∈ Q} => -y k.1) =
      cutSchrodingerMat L Q y E := by
    rw [HeatExec.cutSchrodingerMat_eq_submat_storedDiag hL3 Q y E]
    ext u v
    simp only [H₀, cutNegAdjMat, Traces.submat, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have h1 : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      simp [huv, h1]
  obtain ⟨hH_herm, hH_le1, hH_nz, hdeg_r, hdeg_c⟩ := cutNegAdjMat_props hL3 Q
  let A : Finset {x // x ∈ Q} := Finset.univ.filter fun u => u.1 ∉ T
  have hmemA : ∀ u : {x // x ∈ Q}, u ∈ A ↔ u.1 ∉ T := fun u => by simp [A]
  have hdA : ∀ u ∈ A, c ≤ (-y u.1).im := fun u hu => by
    rw [Complex.neg_im]; exact hdamp u.1 u.2 ((hmemA u).1 hu)
  have hdnn : ∀ u : {x // x ∈ Q}, 0 ≤ (-y u.1).im := fun u => by
    by_cases hu : u.1 ∈ T
    · rw [Complex.neg_im, hreal u.1 u.2 hu]; simp
    · exact hc.le.trans (hdA u ((hmemA u).2 hu))
  have hexp := (exp_active_tail_bound hH_herm E A hc hc12 hdnn hdA
    (by rw [hM_eq]; exact hMR) (by rw [hM_eq]; exact hRM) hdeg_r hdeg_c hH_le1
    (fun u => collapsedDist L T k.1 u.1)
    (fun u v hne hu hv => by
      have hlip := abs_collapsedDist_sub_le_of_adj hL3 T k.1 ((hH_nz u v).1 hne)
      have hu' := (hmemA u).1 hu
      have hv' := (hmemA v).1 hv
      simpa [hu', hv'] using hlip)
    (fun u v hne hor => by
      have hlip := abs_collapsedDist_sub_le_of_adj hL3 T k.1 ((hH_nz u v).1 hne)
      have horT : u.1 ∈ T ∨ v.1 ∈ T := hor.imp (fun h => by by_contra h'; exact h ((hmemA u).2 h'))
        (fun h => by by_contra h'; exact h ((hmemA v).2 h'))
      simp only [horT, ↓reduceIte] at hlip
      exact sub_eq_zero.1 (abs_nonpos_iff.1 hlip))
    k (collapsedDist_self L T k.1)).2 ((hmemA k).2 hk) i ((hmemA i).2 hi)
  refine hexp.trans ?_
  have hm := hmetric k.1 i.1
  rw [torusL1Dist_comm L k.1 i.1] at hm
  exact exp_poly hc hν hνc hνb (collapsedDist_nonneg L T k.1 i.1) hm

/-- **Decay of the inverse of a stage state** between surviving sites. -/
theorem stage_decay (st : GlobalStageState L) {T : Finset (Torus3D L)} {b c ν : ℝ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hc : 0 < c) (hc12 : c ≤ 12)
    (hν : 0 ≤ ν) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1)
    (hdamp : ∀ i ∈ st.activeSet, c ≤ st.t * (st.site i).rExact.im) (hT : st.terminalSet ⊆ T)
    (hmetric : ∀ x y : Torus3D L, (torusL1Dist L x y : ℝ) / 2 - b ≤ collapsedDist L T x y) :
    st.fullOp * st.fullRes = 1 ∧ st.fullRes * st.fullOp = 1 ∧
    ∀ i ∈ st.activeSet, ∀ j ∈ st.activeSet,
      ‖st.fullRes i j‖ ≤ 6 / c * Real.exp (-(ν * dR i j)) := by
  have hm := MassState.matches_ofStage st
  have hact := hm.act_eq
  have hT' : (MassState.ofStage st).actᶜ ⊆ T := by
    rw [hact, ← st.terminalSet_eq_compl_activeSet]; exact hT
  have hd' : ∀ i ∈ (MassState.ofStage st).act,
      c ≤ (MassState.ofStage st).mass i * (MassState.ofStage st).t *
        ((MassState.ofStage st).site i).rExact.im := fun i hi => by
    rw [hact] at hi
    have := hdamp i hi
    simpa [MassState.ofStage] using this
  have hop : (MassState.ofStage st).op = st.fullOp := by
    unfold MassState.op GlobalStageState.fullOp
    rw [show (MassState.ofStage st).diag = st.physDiag from funext hm.diag_eq, hm.hE]
  have hU := (MassState.ofStage st).op_isUnit hL (fun i hi => hc.trans_le (hd' i hi)) hT' hmetric
  have hres := hm.res_eq
  have hdec := (MassState.ofStage st).decay hL hc hc12 hd' hT' hmetric
  refine ⟨?_, ?_, fun i hi j hj => ?_⟩
  · rw [← hop, ← hres]; exact MassState.op_mul_res hU
  · rw [← hop, ← hres]; exact MassState.res_mul_op hU
  · obtain ⟨h1, h2⟩ := hdec i (hact ▸ hi) j (hact ▸ hj)
    rw [hres] at h1 h2
    change ‖st.fullRes i j‖ ≤ _ at h1
    have hd0 := dR_nonneg i j
    by_cases hcase : 0 ≤ dR i j / 2 - b
    · refine le_trans (h2.trans (le_of_eq ?_)) (exp_poly hc hν hνc hνb hcase le_rfl)
      rw [mul_assoc, ← Real.exp_add]; unfold dR; congr 2; ring
    · refine le_trans (h1.trans (le_of_eq ?_))
        (exp_poly (D := 0) hc hν hνc hνb le_rfl (not_le.1 hcase).le)
      simp

/-- The inverse on a box, extended by zero. -/
def cutExt (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) :
    Matrix (Torus3D L) (Torus3D L) ℂ := fun i j =>
  if h : i ∈ Q ∧ j ∈ Q then (cutSchrodingerMat L Q y E)⁻¹ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- **Near rows**: box inverse against lattice inverse. -/
theorem near_compare (st : GlobalStageState L) (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ)
    {b c ν ε R : ℝ} (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hc : 0 < c) (hc12 : c ≤ 12)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1) (hε : 0 ≤ ε)
    (hdamp : ∀ i ∈ st.activeSet, c ≤ st.t * (st.site i).rExact.im)
    (hdamp' : ∀ x ∈ Q, x ∈ st.activeSet → c ≤ -(y x).im)
    (hmetric : ∀ x z : Torus3D L,
      (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    (hterm : ∀ x ∈ Q, x ∉ st.activeSet → st.physDiag x = y x)
    (hprec : ∀ x ∈ Q, x ∈ st.activeSet → ‖st.physDiag x - y x‖ ≤ ε)
    (hno_cut : ∀ x ∈ Q, ∀ w ∉ Q, torusAdj L x w → x ∈ st.activeSet ∧ w ∈ st.activeSet)
    {i : Torus3D L} (hi : i ∈ Q) (hiA : i ∈ st.activeSet)
    (hR : ∀ x ∈ Q, ∀ w ∉ Q, torusAdj L x w → R ≤ dR i x ∧ R ≤ dR i w)
    {l : Torus3D L} (hl : l ∈ st.activeSet) :
    ‖cutExt Q y st.E i l - st.fullRes i l‖ ≤
      cutErr (6 / c) ν ε R * Real.exp (-(ν / 4 * dR i l)) := by
  classical
  have hL3 : 3 ≤ L := by omega
  have hTA : ∀ x, x ∈ st.terminalSet ↔ x ∉ st.activeSet := fun x => by
    rw [st.terminalSet_eq_compl_activeSet, Finset.mem_compl]
  have himT : ∀ x, x ∉ st.activeSet → (st.physDiag x).im = 0 := fun x hx => by
    have hk : (st.site x).kind = .terminal := by
      by_contra h; exact hx (by simp [GlobalStageState.activeSet, h])
    simp [GlobalStageState.physDiag, hk]
  obtain ⟨hU, hdec⟩ := box_decay Q st.terminalSet y st.E hL hc hc12 hν.le hνc hνb
    (fun x hx hxT w hadj => by
      by_contra hw; exact (hTA x).1 hxT (hno_cut x hx w hw hadj).1)
    (fun x hx hxT => by rw [← hterm x hx ((hTA x).1 hxT)]; exact himT x ((hTA x).1 hxT))
    (fun x hx hxT => hdamp' x hx (by by_contra h; exact hxT ((hTA x).2 h))) hmetric
  obtain ⟨hMG, -, hdecG⟩ := stage_decay st hL hc hc12 hν.le hνc hνb hdamp subset_rfl hmetric
  rw [fullOp_eq_latOp hL3] at hMG
  have hRM := Matrix.nonsing_inv_mul _ hU
  have key := row_compare hL3 (dh := y) hMG Q st.activeSet (cutExt Q y st.E i)
    (i := i) (g := 6 / c) (R := R) (by positivity) hν hν1 hε ?_ hi hterm hprec
    (fun k hk j hj hadj => by
      obtain ⟨a, b'⟩ := hno_cut k hk j hj hadj
      obtain ⟨r1, r2⟩ := hR k hk j hj hadj
      exact ⟨a, b', r1, r2⟩) ?_ hdecG hl
  · have h1 : (if l ∈ Q then cutExt Q y st.E i l else 0) = cutExt Q y st.E i l := by
      by_cases hlQ : l ∈ Q
      · simp only [hlQ, ↓reduceIte]
      · simp [cutExt, hlQ]
    rwa [h1] at key
  · intro j hj
    have h1 := congrFun (congrFun hRM ⟨i, hi⟩) ⟨j, hj⟩
    rw [Matrix.mul_apply] at h1
    have h2 : ∑ k, cutExt Q y st.E i k * latOp y st.E k j =
        ∑ k ∈ Q, cutExt Q y st.E i k * latOp y st.E k j :=
      (Finset.sum_subset (Finset.subset_univ Q) fun k _ hk => by simp [cutExt, hk]).symm
    rw [h2, ← Finset.sum_coe_sort Q]
    have h3 : ∀ k : {x // x ∈ Q}, cutExt Q y st.E i k.1 * latOp y st.E k.1 j =
        (cutSchrodingerMat L Q y st.E)⁻¹ ⟨i, hi⟩ k * cutSchrodingerMat L Q y st.E k ⟨j, hj⟩ :=
      fun k => by
        have h4 : (k = ⟨j, hj⟩) ↔ k.1 = j := by rw [Subtype.ext_iff]
        simp only [cutExt, hi, k.2, and_self, ↓reduceDIte, latOp, cutSchrodingerMat, h4]
    rw [Finset.sum_congr rfl fun k _ => h3 k, h1, Matrix.one_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have : i ≠ j := fun h => hij h.symm
      simp [hij, this]
  · intro k hk
    by_cases hkQ : k ∈ Q
    · simp only [cutExt, hi, hkQ, and_self, ↓reduceDIte]
      exact hdec ⟨i, hi⟩ ⟨k, hkQ⟩ (fun h => (hTA i).1 h hiA) (fun h => (hTA k).1 h hk)
    · simp only [cutExt, hkQ, and_false, ↓reduceDIte, norm_zero]; positivity

/-- **Far rows** ("rows outside all boxes"): two states with the same diagonal on
`S`, compared at a row far from the boundary of `S`. -/
theorem far_compare (st st' : GlobalStageState L) (S : Finset (Torus3D L))
    {b c ν R : ℝ} (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hc : 0 < c) (hc12 : c ≤ 12)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1)
    (hE : st'.E = st.E) (hsub : st'.activeSet ⊆ st.activeSet)
    (hdamp : ∀ i ∈ st.activeSet, c ≤ st.t * (st.site i).rExact.im)
    (hdamp' : ∀ i ∈ st'.activeSet, c ≤ st'.t * (st'.site i).rExact.im)
    (hmetric : ∀ x z : Torus3D L,
      (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st'.terminalSet x z)
    (hdiag : ∀ x ∈ S, st'.physDiag x = st.physDiag x)
    (hno_cut : ∀ x ∈ S, ∀ w ∉ S, torusAdj L x w → x ∈ st'.activeSet ∧ w ∈ st'.activeSet)
    {i : Torus3D L} (hi : i ∈ S) (hiA : i ∈ st'.activeSet)
    (hR : ∀ x ∈ S, ∀ w ∉ S, torusAdj L x w → R ≤ dR i x ∧ R ≤ dR i w)
    {l : Torus3D L} (hl : l ∈ st'.activeSet) :
    ‖st'.fullRes i l - st.fullRes i l‖ ≤
      2 * cutErr (6 / c) ν 0 R * Real.exp (-(ν / 4 * dR i l)) := by
  classical
  have hL3 : 3 ≤ L := by omega
  have hTsub : st.terminalSet ⊆ st'.terminalSet := by
    rw [st.terminalSet_eq_compl_activeSet, st'.terminalSet_eq_compl_activeSet]
    exact Finset.compl_subset_compl.2 hsub
  obtain ⟨hMG, hGM, hdec⟩ := stage_decay st hL hc hc12 hν.le hνc hνb hdamp hTsub hmetric
  obtain ⟨hMG', -, hdec'⟩ := stage_decay st' hL hc hc12 hν.le hνc hνb hdamp' subset_rfl hmetric
  rw [fullOp_eq_latOp hL3] at hMG hGM hMG'
  rw [hE] at hMG'
  have hx : ∀ j ∈ S, ∑ k, st.fullRes i k * latOp st.physDiag st.E k j = if j = i then 1 else 0 := by
    intro j _
    have h1 := congrFun (congrFun hGM i) j
    rw [Matrix.mul_apply] at h1
    rw [h1, Matrix.one_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have : i ≠ j := fun h => hij h.symm
      simp [hij, this]
  have hb : ∀ k ∈ S, ∀ j ∉ S, torusAdj L k j →
      k ∈ st'.activeSet ∧ j ∈ st'.activeSet ∧ R ≤ dR i k ∧ R ≤ dR i j := fun k hk j hj hadj => by
    obtain ⟨a, b'⟩ := hno_cut k hk j hj hadj
    obtain ⟨r1, r2⟩ := hR k hk j hj hadj
    exact ⟨a, b', r1, r2⟩
  have hg : (0 : ℝ) ≤ 6 / c := by positivity
  have hxd : ∀ k ∈ st'.activeSet, ‖st.fullRes i k‖ ≤ 6 / c * Real.exp (-(ν * dR i k)) :=
    fun k hk => hdec i (hsub hiA) k (hsub hk)
  have k1 := row_compare hL3 (dh := st.physDiag) hMG' S st'.activeSet (st.fullRes i) (R := R) hg hν
    hν1 le_rfl hx hi (fun j hj _ => hdiag j hj) (fun j hj _ => by rw [hdiag j hj]; simp) hb hxd
    hdec' hl
  have k2 := row_compare hL3 (dh := st.physDiag) hMG S st'.activeSet (st.fullRes i) (R := R) hg hν
    hν1 le_rfl hx hi (fun j hj _ => rfl) (fun j hj _ => by simp) hb hxd
    (fun j hj l hl => hdec j (hsub hj) l (hsub hl)) hl
  set X : ℂ := if l ∈ S then st.fullRes i l else 0
  calc ‖st'.fullRes i l - st.fullRes i l‖ = ‖(X - st.fullRes i l) - (X - st'.fullRes i l)‖ := by
        congr 1; ring
    _ ≤ ‖X - st.fullRes i l‖ + ‖X - st'.fullRes i l‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

end

end Anderson3D.GapCRow
