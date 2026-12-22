import Anderson3D.MsdTileOk

/-!
# The contraction at a prestate of a tile

Moment proof, step 4, for the actual run. The moduli `av` stay fixed while the state changes; `av i` lies between
`|A_i|` and `(1 + ζ) |A_i|`.

* `vT`: the vector `Im r / |A|²`, `1` on inactive sites. `bT av β`: the diagonal `av² (m - β)`, zero on inactive sites.
* `imG_le`: `Im G_ii ≤ (1 + xiT) v_i`, `xiT = t C_r² + C_pre t^(a*) C_A / c_r`.
* **`tile_con`**: the contraction for the kernel of the whole torus, from the identity of Ward.
* `bT_theta`: the weight of a pivot is at most `av² w`.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

section Def

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)

/-- The vector of the contraction. -/
def vT (st : TileExecState P H T) (i : Torus3D H.L) : ℝ :=
  if i ∈ st.curSt.activeSet then (st.curSt.site i).rExact.im / ‖tileSiteA T st i‖ ^ 2 else 1

/-- The diagonal with fixed moduli. -/
def bT (av : Torus3D H.L → ℝ) (β : ℝ) (st : TileExecState P H T) (i : Torus3D H.L) : ℝ :=
  if i ∈ st.curSt.activeSet then av i ^ 2 * (st.portMass i - β) else 0

/-- The error of the diagonal of the Green function. -/
def xiT (C_pre : ℝ) : ℝ := T.t * P.C_r ^ 2 + C_pre * T.t ^ Freedman.aStarPar * (P.C_A / P.c_r)

/-- The moduli `av` belong to the state. -/
def AvOk (av : Torus3D H.L → ℝ) (ζ : ℝ) (st : TileExecState P H T) : Prop :=
  ∀ i ∈ st.curSt.activeSet, ‖tileSiteA T st i‖ ≤ av i ∧ av i ≤ (1 + ζ) * ‖tileSiteA T st i‖

end Def

section Con

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
  {A_pass C_pre : ℝ} (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre st)

include hpre

/-- The bounds of `v`: `c_r / C_A²` and `C_r / c_A²`, with `1`. -/
lemma vT_bd (i : Torus3D H.L) : min 1 (P.c_r / P.C_A ^ 2) ≤ vT T st i ∧ vT T st i ≤ max 1 (P.C_r / P.c_A ^ 2) := by
  have hcA := P.hcA_pos
  unfold vT
  split_ifs with hi
  · obtain ⟨r1, r2⟩ := hpre.hr_bounds i hi
    obtain ⟨a1, a2⟩ := hpre.hA_bounds i hi
    have hA0 : 0 < ‖tileSiteA T st i‖ := hcA.trans_le a1
    have hr := P.hcr_pos
    constructor
    · refine (min_le_right _ _).trans ?_
      exact div_le_div₀ (hr.le.trans r1) r1 (by positivity) (pow_le_pow_left₀ hA0.le a2 2)
    · refine le_trans ?_ (le_max_right _ _)
      exact div_le_div₀ (hr.le.trans P.hcr_le) (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans r2) (by positivity)
        (pow_le_pow_left₀ hcA.le a1 2)
  · exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- **The diagonal of the Green function.** -/
lemma imG_le {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) : (st.fullG i i).im ≤ (1 + xiT T C_pre) * vT T st i := by
  have ht := T.t_pos
  have hcA := P.hcA_pos
  have hcr := P.hcr_pos
  have hU := hpre.hU_cap i hi
  obtain ⟨r1, r2⟩ := hpre.hr_bounds i hi
  obtain ⟨a1, a2⟩ := hpre.hA_bounds i hi
  obtain ⟨m1, m2⟩ := hpre.hpm_act i hi
  have hm0 : 0 ≤ st.portMass i := P.hq0.le.trans m1
  set r := (st.curSt.site i).rExact with hr
  set A := tileSiteA T st i with hA
  set U := tileDiagU T st i with hUd
  have hA0 : 0 < ‖A‖ := hcA.trans_le a1
  have hCA : 0 < P.C_A := hA0.trans_le a2
  have hp : 0 ≤ r.im / ‖A‖ := div_nonneg (hcr.le.trans r1) hA0.le
  have hCr2 : ‖r‖ ^ 2 ≤ P.C_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) r2 2
  have key : ‖A‖ * (st.fullG i i).im ≤ r.im / ‖A‖ + ‖U‖ + T.t * P.C_r ^ 2 * (r.im / ‖A‖) := by
    by_cases hk : (st.curSt.site i).kind = .coupled
    · have e1 : A = Replay.A_coupled (st.curSt.site i).a (st.portMass i * T.t) r := by
        rw [hA]; unfold tileSiteA; exact ite_eq_left hk
      have e2 : U = Replay.U_coupled (st.curSt.site i).a (st.portMass i * T.t) r (st.fullG i i) := by
        rw [hUd]; unfold tileDiagU; exact ite_eq_left hk
      have h1 := TrialUpdates.norm_A_im_G_sub_p_le_coupled (st.curSt.site i).a (st.portMass i * T.t) r (st.fullG i i)
        (by rw [← e1]; exact norm_pos_iff.1 hA0)
      dsimp only at h1
      rw [← e1, ← e2] at h1
      unfold TrialUpdates.pSite at h1
      rw [abs_of_nonneg hp, abs_of_nonneg (mul_nonneg hm0 ht.le)] at h1
      have h2 : st.portMass i * T.t * ‖r‖ ^ 2 * (r.im / ‖A‖) ≤ T.t * P.C_r ^ 2 * (r.im / ‖A‖) := by
        refine mul_le_mul_of_nonneg_right ?_ hp
        exact mul_le_mul (mul_le_of_le_one_left ht.le m2) hCr2 (sq_nonneg _) ht.le
      linarith [(abs_le.1 h1).2]
    · have e1 : A = ((st.curSt.site i).ℓ : ℂ) := by rw [hA]; unfold tileSiteA; exact ite_eq_right hk
      have e2 : U = Replay.U_aux (st.curSt.site i).ℓ r (st.fullG i i) := by
        rw [hUd]; unfold tileDiagU; exact ite_eq_right hk
      have hka : (st.curSt.site i).kind = .auxiliary := by
        have hnt := (mem_filter.1 hi).2
        cases h : (st.curSt.site i).kind with
        | auxiliary => rfl
        | terminal => exact absurd h hnt
        | coupled => exact absurd h hk
      have hl : 0 < (st.curSt.site i).ℓ := hcA.trans_le (hpre.hell_bounds i hi hka).1
      have h1 := TrialUpdates.norm_A_im_G_sub_p_le_aux hl r (st.fullG i i)
      rw [← e2, ← e1] at h1
      have e3 : (st.curSt.site i).ℓ = ‖A‖ := by rw [e1, Complex.norm_real, Real.norm_of_nonneg hl.le]
      rw [e3] at h1
      unfold TrialUpdates.pSite at h1
      have h2 : 0 ≤ T.t * P.C_r ^ 2 * (r.im / ‖A‖) := by positivity
      linarith [(abs_le.1 h1).2]
  have hv : vT T st i = r.im / ‖A‖ ^ 2 := by unfold vT; exact ite_eq_left hi
  have hv0 : ‖A‖ * vT T st i = r.im / ‖A‖ := by rw [hv]; field_simp
  have hτ : 0 ≤ C_pre * T.t ^ Freedman.aStarPar := by
    have := zero_le_one.trans hpre.hC_ge1; have := Real.rpow_nonneg ht.le Freedman.aStarPar; positivity
  have h3 : ‖U‖ ≤ C_pre * T.t ^ Freedman.aStarPar * (P.C_A / P.c_r) * (r.im / ‖A‖) := by
    have h4 : 1 ≤ P.C_A / P.c_r * (r.im / ‖A‖) := by
      rw [div_mul_div_comm, one_le_div (by positivity)]
      calc _ = ‖A‖ * P.c_r := mul_comm _ _
        _ ≤ P.C_A * r.im := mul_le_mul a2 r1 hcr.le hCA.le
    calc _ ≤ C_pre * T.t ^ Freedman.aStarPar * 1 := by rw [mul_one]; exact hU
      _ ≤ C_pre * T.t ^ Freedman.aStarPar * (P.C_A / P.c_r * (r.im / ‖A‖)) := mul_le_mul_of_nonneg_left h4 hτ
      _ = _ := by ring
  refine le_of_mul_le_mul_left ?_ hA0
  calc _ ≤ (1 + xiT T C_pre) * (r.im / ‖A‖) := by unfold xiT; linarith
    _ = _ := by rw [← hv0]; ring

omit [PassFam] hpre in
lemma sqM_raw (st : TileExecState P H T) (i j : Torus3D H.L) :
    sqM (rawH T st) i j = if i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet then T.t * ‖st.fullG i j‖ ^ 2 else 0 := by
  unfold sqM rawH
  split_ifs
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt T.t_pos.le]
  · rw [norm_zero, zero_pow two_ne_zero]

/-- The diagonal is not negative, and bounded. -/
lemma bT_bd {av : Torus3D H.L → ℝ} {β ζ : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ P.q) (hζ : 0 ≤ ζ) (hav : AvOk T av ζ st) (i : Torus3D H.L) :
    0 ≤ bT T av β st i ∧ bT T av β st i ≤ ((1 + ζ) * P.C_A) ^ 2 := by
  unfold bT
  split_ifs with hi
  · obtain ⟨m1, m2⟩ := hpre.hpm_act i hi
    obtain ⟨a1, a2⟩ := hav i hi
    have a3 := (hpre.hA_bounds i hi).2
    have a4 := norm_nonneg (tileSiteA T st i)
    have h1 : av i ^ 2 ≤ ((1 + ζ) * P.C_A) ^ 2 := pow_le_pow_left₀ (a4.trans a1) (a2.trans (mul_le_mul_of_nonneg_left a3 (by linarith))) 2
    refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
    exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith)).trans h1
  · exact ⟨le_rfl, sq_nonneg _⟩

/-- **The contraction.** -/
theorem tile_con {av : Torus3D H.L → ℝ} {β ζ η : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ P.q) (hζ : 0 ≤ ζ) (hav : AvOk T av ζ st) (hη : 0 < η)
    (hnum : (1 + ζ) ^ 2 * (1 - β) * (1 + xiT T C_pre) ≤ 1 - η) :
    Con (sqM (rawH T st) * Matrix.diagonal (bT T av β st)) (vT T st) η := by
  have ht := T.t_pos
  have hcA := P.hcA_pos
  have hcr := P.hcr_pos
  have hv0 : ∀ i, 0 < vT T st i := fun i => by
    unfold vT
    split_ifs with hi
    · exact div_pos (hcr.trans_le (hpre.hr_bounds i hi).1) (pow_pos (hcA.trans_le (hpre.hA_bounds i hi).1) 2)
    · exact one_pos
  have hb0 := fun i => (bT_bd hpre hβ0 hβ hζ hav i).1
  have hβ1 : β ≤ 1 := hβ.trans P.hq_lt1.le
  have hξ : 0 ≤ xiT T C_pre := by
    have h1 := zero_le_one.trans hpre.hC_ge1
    have h2 := hcA.le.trans P.hcA_le
    have h3 := Real.rpow_nonneg ht.le Freedman.aStarPar
    unfold xiT; positivity
  have hη1 : 0 ≤ 1 - η := by
    refine le_trans ?_ hnum
    have : 0 ≤ 1 - β := by linarith
    positivity
  refine ⟨fun i j => ?_, hv0, hη, fun i => ?_⟩
  · rw [Matrix.mul_diagonal]; exact mul_nonneg (sqM_nn _ _) (hb0 j)
  simp only [Matrix.mul_diagonal]
  by_cases hi : i ∈ st.curSt.activeSet
  swap
  · rw [sum_eq_zero fun j _ => by rw [sqM_raw, ite_eq_right fun h => hi h.1, zero_mul, zero_mul]]
    exact mul_nonneg hη1 (hv0 i).le
  have hW := (tilePrestate_ward_entry_eq hpre i i).2
  have h1 : ∑ j, sqM (rawH T st) i j * bT T av β st j * vT T st j ≤ (1 + ζ) ^ 2 * (1 - β) * (st.fullG i i).im := by
    rw [hW, mul_sum, ← sum_subset (subset_univ st.curSt.activeSet) fun j _ hj => by
      rw [sqM_raw, ite_eq_right fun h => hj h.2, zero_mul, zero_mul]]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨m1, m2⟩ := hpre.hpm_act j hj
    obtain ⟨a1, a2⟩ := hav j hj
    have a0 : 0 < ‖tileSiteA T st j‖ := hcA.trans_le (hpre.hA_bounds j hj).1
    have r0 : 0 ≤ (st.curSt.site j).rExact.im := hcr.le.trans (hpre.hr_bounds j hj).1
    rw [sqM_raw, ite_eq_left ⟨hi, hj⟩]
    unfold bT vT
    rw [ite_eq_left hj, ite_eq_left hj]
    have e1 : av j ^ 2 / ‖tileSiteA T st j‖ ^ 2 ≤ (1 + ζ) ^ 2 := by
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (a0.le.trans a1) a2 2
    have e2 : st.portMass j - β ≤ (1 - β) * st.portMass j := by nlinarith
    have e3 : 0 ≤ st.portMass j - β := by linarith
    have e4 : 0 ≤ T.t * (st.curSt.site j).rExact.im * ‖st.fullG i j‖ ^ 2 := by positivity
    calc _ = av j ^ 2 / ‖tileSiteA T st j‖ ^ 2 * (st.portMass j - β) * (T.t * (st.curSt.site j).rExact.im * ‖st.fullG i j‖ ^ 2) := by
          field_simp
      _ ≤ (1 + ζ) ^ 2 * ((1 - β) * st.portMass j) * (T.t * (st.curSt.site j).rExact.im * ‖st.fullG i j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 e3 (sq_nonneg _)) e4
      _ = _ := by ring
  refine h1.trans ?_
  have h2 : 0 ≤ (1 + ζ) ^ 2 * (1 - β) := mul_nonneg (sq_nonneg _) (by linarith)
  calc _ ≤ (1 + ζ) ^ 2 * (1 - β) * ((1 + xiT T C_pre) * vT T st i) := mul_le_mul_of_nonneg_left (imG_le hpre hi) h2
    _ = (1 + ζ) ^ 2 * (1 - β) * (1 + xiT T C_pre) * vT T st i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (hv0 i).le

/-- The weight of a pivot. -/
lemma bT_theta {av : Torus3D H.L → ℝ} {β ζ : ℝ} (hβ : β ≤ P.q) (hav : AvOk T av ζ st) {x : Torus3D H.L}
    (hx : x ∈ st.curSt.activeSet) (hr : x ∈ st.remSlots) :
    thT T st x ≤ av x ^ 2 * P.w ∧ thT T st x ≤ bT T av β st x := by
  have h1 : ‖tileSiteA T st x‖ ^ 2 ≤ av x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hav x hx).1 2
  have h2 : thT T st x ≤ av x ^ 2 * P.w := by
    unfold thT; rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 P.hw_pos.le
  refine ⟨h2, h2.trans ?_⟩
  unfold bT
  rw [ite_eq_left hx, hpre.hpm_rem x hr hx]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold ScaleParams.w; linarith

end Con

end

end Anderson3D.Msd
