import Anderson3D.GapCFormPrimal
import Anderson3D.GapCLegalNextCommit
import Anderson3D.GapALegalSweep

/-!
# Part C: the edge data of a commit

`commit_edgeData` fills `EdgeData` for a legal state `st` and its committed state `cst`: Ward rows,
decay before and after the commit, the fourth cap for the rows into deleted sites. What remains is
the number of deletions per cube and the two local heat facts on `ΔG`:

* row: `t ∑_{j ∈ S} |ΔG_ij|² ≤ m₁` for `i ∈ S`;
* mass: `t ∑_{i, j ∈ S ∩ Q} |ΔG_ij|² ≤ n₁` for sets `Q` of diameter `≤ 18 R`.
-/

namespace Anderson3D.GapCForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapCLegal
open Anderson3D.SweepCommit Anderson3D.StageTrans
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Prefactor of the exponential decay of the inverse. -/
def decG (t cr B : ℝ) : ℝ := 2 / (t * cr) * Real.exp (t * cr / 24 * B)

/-- Decay in ordinary distance between active sites. -/
lemma state_decay (hL : 3 ≤ L) (st : GlobalStageState L) {cr B : ℝ} (ht : 0 < st.t) (hcr : 0 < cr)
    (h12 : st.t * cr ≤ 12) (hr : ∀ i ∈ st.activeSet, cr ≤ (st.site i).rExact.im)
    (hR : st.fullOp * st.fullRes = 1) (hLi : st.fullRes * st.fullOp = 1)
    (hmet : ∀ x y : Torus3D L, (ResetGeom.torusL1Dist L x y : ℝ) / 2 - B ≤
      ResetGeom.collapsedDist L st.terminalSet x y) {x y : Torus3D L} (hx : x ∈ st.activeSet)
    (hy : y ∈ st.activeSet) : ‖st.fullRes x y‖ ≤
      decG st.t cr B * Real.exp (-(st.t * cr / 48 * (ResetGeom.torusL1Dist L x y : ℝ))) := by
  have h := (globalStageState_exp_active_tail hL st ht hcr h12 hr hR hLi y).2 hy x hx
  refine h.trans ?_
  unfold decG
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (hmet y x) (by positivity : 0 ≤ st.t * cr / 24)
  rw [ResetGeom.torusL1Dist_comm L y x] at h1
  linarith

/-- Ward row bound for active sites. -/
lemma state_ward (hL : 3 ≤ L) (st : GlobalStageState L) {cr : ℝ} (ht : 0 < st.t) (hcr : 0 < cr)
    (hr : ∀ i ∈ st.activeSet, cr ≤ (st.site i).rExact.im) (hR : st.fullOp * st.fullRes = 1)
    (hLi : st.fullRes * st.fullOp = 1) (x : Torus3D L) :
    ∑ y ∈ st.activeSet, st.t * ‖st.fullRes x y‖ ^ 2 ≤ ‖st.fullRes x x‖ / cr := by
  let r : Torus3D L → ℂ := fun i => if i ∈ st.activeSet then (st.site i).rExact else 0
  have hsymm := fullRes_transpose hL st hLi
  have hM : (-Operator.torusAdj3D L - (st.E : ℂ) • 1 : Matrix (Torus3D L) (Torus3D L) ℂ)ᴴ =
      -Operator.torusAdj3D L - (st.E : ℂ) • 1 := by
    have h1 := (negTorusAdj3D_props L hL).1.eq
    rw [Matrix.conjTranspose_sub, h1, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hdiag : (fun i => (((st.site i).a : ℝ) : ℂ) - (st.t : ℂ) * r i) = st.physDiag := by
    funext i
    unfold GlobalStageState.physDiag
    cases hk : (st.site i).kind <;> simp [r, GlobalStageState.activeSet, hk]
  have hinv : ((-Operator.torusAdj3D L - (st.E : ℂ) • 1) +
      Matrix.diagonal fun i => (((st.site i).a : ℝ) : ℂ) - (st.t : ℂ) * r i) * st.fullRes = 1 := by
    have hop : (-Operator.torusAdj3D L - (st.E : ℂ) • 1) + Matrix.diagonal st.physDiag = st.fullOp := by
      unfold GlobalStageState.fullOp; abel
    rw [hdiag, hop, hR]
  have hw := Replay.ward_diag_imag_eq _ st.fullRes (fun i => (st.site i).a) st.t r hM hinv x
  rw [le_div_iff₀ hcr, Finset.sum_mul]
  calc ∑ y ∈ st.activeSet, st.t * ‖st.fullRes x y‖ ^ 2 * cr
      ≤ ∑ y ∈ st.activeSet, st.t * (r y).im * ‖st.fullRes y x‖ ^ 2 := by
        refine Finset.sum_le_sum fun y hy => ?_
        rw [show st.fullRes x y = st.fullRes y x from congrFun (congrFun hsymm y) x]
        have h1 : cr ≤ (r y).im := by simp only [r, hy, ↓reduceIte]; exact hr y hy
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg ht.le (sq_nonneg ‖st.fullRes y x‖))
        linarith
    _ ≤ ∑ y, st.t * (r y).im * ‖st.fullRes y x‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ hy => ?_
        simp [r, hy]
    _ = (st.fullRes x x).im := hw.symm
    _ ≤ ‖st.fullRes x x‖ := (Complex.abs_im_le_norm _).trans' (le_abs_self _)

/-- `Im r` on active sites, `0` elsewhere. -/
def pA (st : GlobalStageState L) (x : Torus3D L) : ℝ :=
  if x ∈ st.activeSet then (st.site x).rExact.im else 0

/-- Edge weight of the form of `st` on the torus. -/
def wPre (st : GlobalStageState L) (x y : Torus3D L) : ℝ :=
  pA st x * pA st y * ‖(Real.sqrt st.t : ℂ) * st.fullRes x y‖ ^ 2

/-- Edge weight of the change of the inverse. -/
def wDiff (st st' : GlobalStageState L) (x y : Torus3D L) : ℝ :=
  pA st x * pA st y *
    ‖(Real.sqrt st.t : ℂ) * st'.fullRes x y - (Real.sqrt st.t : ℂ) * st.fullRes x y‖ ^ 2

lemma sqrt_smul_sq {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : ‖(Real.sqrt t : ℂ) * z‖ ^ 2 = t * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht]

lemma wPre_eq (st : GlobalStageState L) (ht : 0 ≤ st.t) (x y : Torus3D L) :
    wPre st x y = pA st x * pA st y * (st.t * ‖st.fullRes x y‖ ^ 2) := by
  unfold wPre; rw [sqrt_smul_sq ht]

lemma wDiff_eq (st st' : GlobalStageState L) (ht : 0 ≤ st.t) (x y : Torus3D L) :
    wDiff st st' x y = pA st x * pA st y * (st.t * ‖st'.fullRes x y - st.fullRes x y‖ ^ 2) := by
  unfold wDiff; rw [← mul_sub, sqrt_smul_sq ht]

/-- Exponential tail sum. -/
def expT (c : ℝ) (R : ℕ) : ℝ :=
  (1 + 12 / c) ^ 3 / (1 - Real.exp (-(c / 2))) * Real.exp (-((c / 2) * (R : ℝ)))

lemma expT_nonneg {c : ℝ} (hc : 0 < c) (R : ℕ) : 0 ≤ expT c R := by
  have : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 : 0 < 1 - Real.exp (-(c / 2)) := by linarith
  unfold expT; positivity

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Diagonal bound of a legal state, divided by `c_r`: the Ward constant. -/
def wardW (P : ScaleParams) : ℝ := (0 + P.C_r / P.c_A + P.C_r) / P.c_A / P.c_r

lemma wardW_nonneg (P : ScaleParams) : 0 ≤ wardW P := by
  have h1 := P.hcr_pos; have h2 := P.hcA_pos; have h3 : 0 < P.C_r := h1.trans_le P.hcr_le
  unfold wardW; positivity

lemma legal_t_pos {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : LegalStageBoundary P H η st) : 0 < st.t := h.t_eq ▸ H.clock_pos _

/-- The row of a legal state into deleted sites: at most `n` of them within distance `R`. -/
lemma del_row_le {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (hleg : LegalStageBoundary P H η st) (h12 : st.t * P.c_r ≤ 12) {R : ℕ} {n : ℝ} (hn : 0 ≤ n)
    (Z : Finset (Torus3D H.L)) (hZ : Z ⊆ st.activeSet)
    (hcount : ∀ Q, SmallDiam R Q → ((Z ∩ Q).card : ℝ) ≤ n) {x : Torus3D H.L}
    (hx : x ∈ st.activeSet) (hxZ : x ∉ Z) :
    ∑ y ∈ Z, st.t * ‖st.fullRes x y‖ ^ 2 ≤
      Real.sqrt (n * ((3 / 4 : ℝ) * st.t ^ (1 + Freedman.deltaPar))) / P.c_A ^ 2 +
        st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2 *
          expT (st.t * P.c_r / 24) R := by
  classical
  have ht := legal_t_pos hleg
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  set g := decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) with hg
  set c := st.t * P.c_r / 24 with hc
  have hc0 : 0 < c := by have := P.hcr_pos; positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not Z
    (fun y => ResetGeom.torusL1Dist H.L x y ≤ R) fun y => st.t * ‖st.fullRes x y‖ ^ 2
  rw [← hsplit]
  refine add_le_add ?_ ?_
  · -- near part
    let Q : Finset (Torus3D H.L) := Finset.univ.filter fun y => ResetGeom.torusL1Dist H.L x y ≤ R
    have hQ : SmallDiam R Q := fun y hy z hz => by
      have h1 := (Finset.mem_filter.mp hy).2; have h2 := (Finset.mem_filter.mp hz).2
      have h3 := ResetGeom.torusL1Dist_triangle H.L y x z
      rw [ResetGeom.torusL1Dist_comm H.L y x] at h3; omega
    have hZQ : Z.filter (fun y => ResetGeom.torusL1Dist H.L x y ≤ R) = Z ∩ Q := by
      ext y; simp [Q]
    rw [hZQ]
    let F : Torus3D H.L → ℝ := fun y => if hy : y ∈ st.activeSet then st.activeF ⟨x, hx⟩ ⟨y, hy⟩ else 0
    have hF0 : ∀ y, 0 ≤ F y := fun y => by
      simp only [F]; split_ifs; exacts [norm_nonneg _, le_rfl]
    have hcA := P.hcA_pos
    have hterm : ∀ y ∈ Z ∩ Q, st.t * ‖st.fullRes x y‖ ^ 2 ≤ F y / P.c_A ^ 2 := fun y hy => by
      have hyZ := (Finset.mem_inter.mp hy).1
      have hyA := hZ hyZ
      have hne : (⟨x, hx⟩ : {i // i ∈ st.activeSet}) ≠ ⟨y, hyA⟩ := fun h =>
        hxZ (by rw [show x = y from congrArg Subtype.val h]; exact hyZ)
      have h1 : F y = st.t * ‖st.siteA x‖ * ‖st.fullRes x y‖ ^ 2 * ‖st.siteA y‖ := by
        simp only [F, hyA, ↓reduceDIte, GlobalStageState.activeF, GlobalStageState.activeK, hne,
          ↓reduceIte, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      rw [le_div_iff₀ (by positivity), h1]
      have h2 := mul_le_mul (hleg.A_bounds x hx).1 (hleg.A_bounds y hyA).1 hcA.le (norm_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg ht.le (sq_nonneg ‖st.fullRes x y‖))
      calc _ = st.t * ‖st.fullRes x y‖ ^ 2 * (P.c_A * P.c_A) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Z ∩ Q) (fun _ => (1 : ℝ)) F
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans (mul_le_mul (hcount Q hQ) ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn)
    refine le_trans ?_ (hleg.fourth_cap ⟨x, hx⟩)
    unfold GlobalStageState.activeRowFourthSum
    let F2 : Torus3D H.L → ℝ := fun y => if y = x then 0 else F y ^ 2
    have h4 : ∑ j : {i // i ∈ st.activeSet},
        (if j = ⟨x, hx⟩ then 0 else (st.activeF ⟨x, hx⟩ j) ^ 2) = ∑ y ∈ st.activeSet, F2 y := by
      rw [← Finset.sum_coe_sort st.activeSet F2]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F2, F, j.2, ↓reduceDIte, Subtype.ext_iff]
    rw [h4]
    calc ∑ y ∈ Z ∩ Q, F y ^ 2 = ∑ y ∈ Z ∩ Q, F2 y := Finset.sum_congr rfl fun y hy => by
          have : y ≠ x := fun h => hxZ (h ▸ (Finset.mem_inter.mp hy).1)
          simp only [F2, this, ↓reduceIte]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.inter_subset_left.trans hZ) fun y _ _ => by
            simp only [F2]; split_ifs; exacts [le_rfl, sq_nonneg _]
  · -- far part
    have hterm : ∀ y ∈ Z.filter (fun y => ¬ResetGeom.torusL1Dist H.L x y ≤ R),
        st.t * ‖st.fullRes x y‖ ^ 2 ≤
          st.t * g ^ 2 * Real.exp (-(c * (ResetGeom.torusL1Dist H.L x y : ℝ))) := fun y hy => by
      have h1 := state_decay hL3 st ht P.hcr_pos h12 (fun i hi => (hleg.r_bounds i hi).1)
        hleg.inv_right hleg.inv_left hleg.collapsed_metric hx (hZ (Finset.mem_filter.mp hy).1)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, ← Real.exp_nat_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 ht.le
      refine h3.trans (le_of_eq ?_)
      rw [← mul_assoc]; congr 2; rw [hc]; push_cast; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ =>
      (Real.exp_pos _).le) (ResetGeom.tail_sum_exp_neg_torusL1Dist_le x hc0 R)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp (Finset.mem_filter.mp hy).2).le⟩

/-- **The edge data of a commit.** -/
theorem commit_edgeData {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (hleg : LegalStageBoundary P H η st) (V F : Finset (Torus3D H.L)) (h12 : st.t * P.c_r ≤ 12)
    (hinv : (cst P.σ η st V F).fullOp * (cst P.σ η st V F).fullRes = 1 ∧
      (cst P.σ η st V F).fullRes * (cst P.σ η st V F).fullOp = 1)
    (hmet : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
      P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist H.L (cst P.σ η st V F).terminalSet x y)
    {R : ℕ} {n m₁ n₁ : ℝ} (hn : 0 ≤ n)
    (hcount : ∀ Q, SmallDiam R Q →
      (((st.activeSet \ (cst P.σ η st V F).activeSet) ∩ Q).card : ℝ) ≤ n)
    (hrow : ∀ i ∈ (cst P.σ η st V F).activeSet, st.t * ∑ j ∈ (cst P.σ η st V F).activeSet,
      ‖(cst P.σ η st V F).fullRes i j - st.fullRes i j‖ ^ 2 ≤ m₁)
    (hmass : ∀ Q, SmallDiam R Q → st.t * ∑ i ∈ (cst P.σ η st V F).activeSet ∩ Q,
      ∑ j ∈ (cst P.σ η st V F).activeSet ∩ Q,
        ‖(cst P.σ η st V F).fullRes i j - st.fullRes i j‖ ^ 2 ≤ n₁) :
    EdgeData st.activeSet (cst P.σ η st V F).activeSet (wPre st) (wDiff st (cst P.σ η st V F)) R
      (P.C_r ^ 2 * wardW P)
      (P.C_r ^ 2 * (Real.sqrt (n * ((3 / 4 : ℝ) * st.t ^ (1 + Freedman.deltaPar))) / P.c_A ^ 2 +
        st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2 *
          expT (st.t * P.c_r / 24) R)) n
      (P.C_r ^ 2 * (st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2))
      (P.C_r ^ 2 * m₁) (P.C_r ^ 2 * n₁)
      (4 * (P.C_r ^ 2 * (st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2)))
      (st.t * P.c_r / 24) := by
  have ht := legal_t_pos hleg
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  set st' := cst P.σ η st V F with hst'
  set g := decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) with hg
  have hsub : st'.activeSet ⊆ st.activeSet := by
    rw [hst', cst, applySimultaneousCommit_activeSet]; exact Finset.sdiff_subset
  have hCr : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  have hp0 : ∀ x, 0 ≤ pA st x := fun x => by
    unfold pA; split_ifs with h
    exacts [P.hcr_pos.le.trans (hleg.r_bounds x h).1, le_rfl]
  have hpC : ∀ x, pA st x ≤ P.C_r := fun x => by
    unfold pA; split_ifs with h; exacts [(hleg.r_bounds x h).2.1, hCr.le]
  have hpp : ∀ x y, pA st x * pA st y ≤ P.C_r ^ 2 := fun x y => by
    rw [sq]; exact mul_le_mul (hpC x) (hpC y) (hp0 y) hCr.le
  have hpp0 : ∀ x y, 0 ≤ pA st x * pA st y := fun x y => mul_nonneg (hp0 x) (hp0 y)
  have hw : ∀ x y, wPre st x y ≤ P.C_r ^ 2 * (st.t * ‖st.fullRes x y‖ ^ 2) := fun x y => by
    rw [wPre_eq st ht.le]
    exact mul_le_mul_of_nonneg_right (hpp x y) (by positivity)
  have hwd : ∀ x y, wDiff st st' x y ≤
      P.C_r ^ 2 * (st.t * ‖st'.fullRes x y - st.fullRes x y‖ ^ 2) := fun x y => by
    rw [wDiff_eq st st' ht.le]
    exact mul_le_mul_of_nonneg_right (hpp x y) (by positivity)
  have hGs := fullRes_transpose hL3 st hleg.inv_left
  have hGs' := fullRes_transpose hL3 st' hinv.2
  have hsymG : ∀ x y, st.fullRes x y = st.fullRes y x := fun x y => (congrFun (congrFun hGs x) y).symm
  have hsymG' : ∀ x y, st'.fullRes x y = st'.fullRes y x :=
    fun x y => (congrFun (congrFun hGs' x) y).symm
  have ht' : st'.t = st.t := rfl
  have hd : ∀ x ∈ st.activeSet, ∀ y ∈ st.activeSet, ‖st.fullRes x y‖ ≤
      g * Real.exp (-(st.t * P.c_r / 48 * (ResetGeom.torusL1Dist H.L x y : ℝ))) := fun x hx y hy =>
    state_decay hL3 st ht P.hcr_pos h12 (fun i hi => (hleg.r_bounds i hi).1) hleg.inv_right
      hleg.inv_left hleg.collapsed_metric hx hy
  have hd' : ∀ x ∈ st'.activeSet, ∀ y ∈ st'.activeSet, ‖st'.fullRes x y‖ ≤
      g * Real.exp (-(st.t * P.c_r / 48 * (ResetGeom.torusL1Dist H.L x y : ℝ))) := fun x hx y hy =>
    state_decay hL3 st' ht P.hcr_pos h12 (fun i hi => by
      have hs := applySimultaneousCommit_site_surv st P.σ η V F hi
      have h1 : (st'.site i).rExact = (st.site i).rExact := hs.2.2.2.2.2.1
      rw [h1]; exact (hleg.r_bounds i (hsub hi)).1) hinv.1 hinv.2 hmet hx hy
  have hexp2 : ∀ D : ℝ, Real.exp (-(st.t * P.c_r / 48 * D)) ^ 2 =
      Real.exp (-(st.t * P.c_r / 24 * D)) := fun D => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact
  { w0_nn := fun x y => mul_nonneg (hpp0 x y) (sq_nonneg _)
    w3_nn := fun x y => mul_nonneg (hpp0 x y) (sq_nonneg _)
    w0_sym := fun x y => by unfold wPre; rw [hsymG x y, mul_comm (pA st x)]
    w3_sym := fun x y => by unfold wDiff; rw [hsymG x y, hsymG' x y, mul_comm (pA st x)]
    row3 := fun x hx => by
      refine (Finset.sum_le_sum fun y _ => hwd x y).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
    cube3 := fun Q hQ => by
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hwd x y).trans ?_
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmass Q hQ) (sq_nonneg _)
    far3 := fun x hx y hy _ => by
      refine (hwd x y).trans ?_
      have h1 := norm_sub_le (st'.fullRes x y) (st.fullRes x y)
      have h2 := hd x (hsub hx) y (hsub hy)
      have h3 := hd' x hx y hy
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add h3 h2)) 2
      rw [← two_mul, mul_pow, mul_pow, hexp2] at h4
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 ht.le) (sq_nonneg P.C_r)
      refine h5.trans (le_of_eq (by ring))
    row0 := fun x hx => by
      refine (Finset.sum_le_sum fun y _ => hw x y).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine (state_ward hL3 st ht P.hcr_pos (fun i hi => (hleg.r_bounds i hi).1) hleg.inv_right
        hleg.inv_left x).trans (div_le_div_of_nonneg_right ?_ P.hcr_pos.le)
      exact GapALegal.hGdiag_of_lag st P.hcA_pos hCr.le (fun i hi => (hleg.A_bounds i hi).1)
        (fun i hi => (hleg.r_bounds i hi).2.2)
        (fun i hi => by rw [hleg.exact_reset i hi, norm_zero]) x hx
    del0 := fun x hx => by
      refine (Finset.sum_le_sum fun y _ => hw x y).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact del_row_le hleg h12 hn _ Finset.sdiff_subset hcount (hsub hx)
        fun h => (Finset.mem_sdiff.mp h).2 hx
    count := hcount
    far0 := fun x hx y hy _ => by
      refine (hw x y).trans ?_
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (hd x hx y hy) 2
      rw [mul_pow, hexp2] at h4
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 ht.le) (sq_nonneg P.C_r)
      refine h5.trans (le_of_eq (by ring)) }

end

end Anderson3D.GapCForm
