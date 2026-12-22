import Anderson3D.MsdLocNum
import Anderson3D.AugSweepOuter
import Anderson3D.AugSweepKer

/-!
# Locality for a committed trial

Moment proof, step 10, for a trial with `TrialTails`. The box of a tile is `Q_test`.

* `kerE T st`: the kernel `t |g|²` of a state of a trial. `kerE_decay`: its decay.
* `awayT T`: the sites at distance at least `t^-5 / 4` from `K_0`. A trial changes no site there.
* **`trial_change`**: on `awayT T` the rows of the change of the kernel are at most `chgC C t` times the weight `gT T i` of the row.
* **`trial_rows`**: the change of the weighted potential of the torus during a trial is its change in the box, up to `exp (-1 / t)`.
-/

namespace Anderson3D.Msd

open Finset Filter
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.AugSweep Anderson3D.GapALegal
open AndersonTools
open scoped BigOperators Topology

noncomputable section

set_option linter.unusedSectionVars false

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- The kernel of a state of a trial. -/
def kerE (T : TileConfig P H s l) (st : TileExecState P H T) : Matrix (Torus3D H.L) (Torus3D H.L) ℝ := sqM (rawH T st)

lemma kerE_nn (st : TileExecState P H T) (i j : Torus3D H.L) : 0 ≤ kerE T st i j := sq_nonneg _

lemma kerE_eq (st : TileExecState P H T) (i j : Torus3D H.L) :
    kerE T st i j = if i ∈ st.curSt.activeSet ∧ j ∈ st.curSt.activeSet then T.t * ‖st.fullG i j‖ ^ 2 else 0 := by
  unfold kerE sqM rawH
  split_ifs
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt T.t_pos.le]
  · simp

/-- The decay of the kernel at a prestate. -/
lemma kerE_decay {C : ℝ} (hC : 0 < C) {st : TileExecState P H T} (h : PreCaps T C st) (i j : Torus3D H.L) :
    kerE T st i j ≤ C ^ 2 / T.t * Real.exp (2 * T.t ^ (-0.03 : ℝ)) * Real.exp (-(T.t / C * dT H.L i j)) := by
  rw [kerE_eq]
  split_ifs with hij
  · exact decay_sq hC T.t_pos (norm_nonneg _) (h.decay i hij.1 j hij.2)
  · have := T.t_pos; positivity

/-- The sites far from `K_0`. -/
def awayT (T : TileConfig P H s l) : Finset (Torus3D H.L) :=
  univ.filter fun i => ∀ a ∈ T.K_0, T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L i a : ℝ)

/-- The constant of the change. -/
def chgC (C t : ℝ) : ℝ := 2 * C * t * (C * t ^ (-20 : ℝ) * (8789 * t ^ (-8 : ℝ))) * Real.exp (-t ^ (-3 : ℝ))

lemma gT_sum {C : ℝ} (hg : TileGeo T C) (ht1 : T.t ≤ 1) :
    ∑ j, gT T j ≤ C * T.t ^ (-20 : ℝ) * (8789 * T.t ^ (-8 : ℝ)) := by
  have h1 : ∀ j, gT T j ≤ ∑ x ∈ T.Q_tile, Real.exp (-(T.t ^ 2 * (ResetGeom.torusL1Dist H.L x j : ℝ))) := fun j => by
    obtain ⟨x, hx, e⟩ := exists_slotDist hg.slot_ne j
    unfold gT
    rw [e, ResetGeom.torusL1Dist_comm]
    exact single_le_sum (f := fun x => Real.exp (-(T.t ^ 2 * (ResetGeom.torusL1Dist H.L x j : ℝ))))
      (fun _ _ => (Real.exp_pos _).le) hx
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun x _ => sum_exp_sq_le T.t_pos ht1 x).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hg.slots) (by have := T.t_pos; positivity)
  exact_mod_cast List.toFinset_card_le T.slotList

/-- Off `K_0` the labels do not change. -/
lemma act_iff {C : ℝ} {e0 e : TileExecState P H T} (h : Near C e0 e) {i : Torus3D H.L} (hi : i ∉ T.K_0) :
    i ∈ e.curSt.activeSet ↔ i ∈ e0.curSt.activeSet := by
  have h1 := (h.off i fun q => hi (h.S_K0 q)).1
  unfold GlobalStageState.activeSet
  simp only [mem_filter, mem_univ, true_and, h1]

lemma away_not {i : Torus3D H.L} (hi : i ∈ awayT T) : i ∉ T.K_0 := fun h => by
  have h1 := (mem_filter.1 hi).2 i h
  rw [ResetGeom.torusL1Dist_self, Nat.cast_zero] at h1
  have := Real.rpow_pos_of_pos T.t_pos (-5 : ℝ)
  linarith

/-- **The change of the kernel far from the tile.** -/
theorem trial_change {C : ℝ} (hC : 0 ≤ C) {r : ℕ → TileExecState P H T} (h : TrialTails C T r) (ht1 : T.t ≤ 1) {n : ℕ} (hn : n ≤ T.numSlots)
    {i : Torus3D H.L} (hi : i ∈ awayT T) :
    ∑ j ∈ awayT T, |kerE T (r n) i j - kerE T (r 0) i j| ≤ chgC C T.t * gT T i := by
  have ht := T.t_pos
  have hN := h.near n hn
  have h1 : ∀ j ∈ awayT T, |kerE T (r n) i j - kerE T (r 0) i j| ≤ 2 * C * T.t * Real.exp (-T.t ^ (-3 : ℝ)) * gT T i * gT T j := by
    intro j hj
    have hg0 : 0 ≤ 2 * C * T.t * Real.exp (-T.t ^ (-3 : ℝ)) * gT T i * gT T j := by
      have := gT_pos T i; have := gT_pos T j; positivity
    rw [kerE_eq, kerE_eq]
    by_cases ha : i ∈ (r 0).curSt.activeSet ∧ j ∈ (r 0).curSt.activeSet
    · have ha' : i ∈ (r n).curSt.activeSet ∧ j ∈ (r n).curSt.activeSet :=
        ⟨(act_iff hN (away_not hi)).2 ha.1, (act_iff hN (away_not hj)).2 ha.2⟩
      rw [ite_eq_left ha, ite_eq_left ha']
      have h2 := h.diff_tail n hn i ha.1 j ha.2 (Or.inl fun a hA => (mem_filter.1 hi).2 a (hN.S_K0 hA))
      have h3 := (h.caps n hn).entry i ha'.1 j ha'.2
      have h4 := (h.caps 0 (Nat.zero_le _)).entry i ha.1 j ha.2
      have h5 : |‖(r n).fullG i j‖ - ‖(r 0).fullG i j‖| ≤ ‖(r n).fullG i j - (r 0).fullG i j‖ := abs_norm_sub_norm_le _ _
      have e : T.t * ‖(r n).fullG i j‖ ^ 2 - T.t * ‖(r 0).fullG i j‖ ^ 2 =
          T.t * ((‖(r n).fullG i j‖ - ‖(r 0).fullG i j‖) * (‖(r n).fullG i j‖ + ‖(r 0).fullG i j‖)) := by ring
      rw [e, abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg (add_nonneg (norm_nonneg ((r n).fullG i j)) (norm_nonneg ((r 0).fullG i j)))]
      have e2 : Real.exp (-(T.t ^ 2 * ((slotDist T i : ℝ) + slotDist T j))) = gT T i * gT T j := by
        unfold gT; rw [← Real.exp_add]; congr 1; ring
      rw [e2] at h2
      have h6 := mul_le_mul (h5.trans h2) (add_le_add h3 h4) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        ((norm_nonneg _).trans h2)
      refine (mul_le_mul_of_nonneg_left h6 ht.le).trans (le_of_eq ?_)
      ring
    · have ha' : ¬(i ∈ (r n).curSt.activeSet ∧ j ∈ (r n).curSt.activeSet) := fun q =>
        ha ⟨(act_iff hN (away_not hi)).1 q.1, (act_iff hN (away_not hj)).1 q.2⟩
      rw [ite_eq_right ha, ite_eq_right ha', sub_zero, abs_zero]
      exact hg0
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h0 : 0 ≤ 2 * C * T.t * Real.exp (-T.t ^ (-3 : ℝ)) * gT T i := by have := gT_pos T i; positivity
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (gT_pos T j).le).trans
    (gT_sum h.geo ht1)) h0).trans (le_of_eq ?_)
  unfold chgC; ring

/-- The constant of the change is small, with a power to spare for the sum over the tiles. -/
lemma chgC_small {C : ℝ} (hC : 0 ≤ C) : ∀ᶠ t in 𝓝[>] (0 : ℝ), chgC C t * (8789 * t ^ (-8 : ℝ)) ≤ Real.exp (-t ^ (-2 : ℝ)) ∧
    chgC C t ≤ Real.exp (-t ^ (-2 : ℝ)) := by
  have h1 : ExpG fun t => 2 * C * (t : ℝ) * (C * (t : ℝ) ^ (-20 : ℝ) * (8789 * (t : ℝ) ^ (-8 : ℝ))) * (1 + 8789 * (t : ℝ) ^ (-8 : ℝ)) :=
    (((ExpG.const (c := 2 * C) (by positivity)).mul ExpG.clk).mul (((ExpG.const hC).mul (ExpG.rpow_neg (by norm_num))).mul
      ((ExpG.const (by norm_num)).mul (ExpG.rpow_neg (by norm_num))))).mul
      ((ExpG.const zero_le_one).add ((ExpG.const (by norm_num)).mul (ExpG.rpow_neg (by norm_num))))
  filter_upwards [expG_tail h1 (c := 1 / 2) (y := 3) (by norm_num) (by norm_num) le_rfl, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with t h2 ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := by linarith [ht.2]
  replace h2 := h2 ⟨ht0, ht1⟩
  rw [zero_div, neg_zero, Real.exp_zero] at h2
  have e3 : t ^ (-3 : ℝ) = (t⁻¹) ^ 3 := by rw [Real.rpow_neg ht0.le, inv_pow]; norm_num
  have e2 : t ^ (-2 : ℝ) = (t⁻¹) ^ 2 := by rw [Real.rpow_neg ht0.le, inv_pow]; norm_num
  have hx : 2 ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht0]; linarith [ht.2]
  have h3 : Real.exp (-t ^ (-3 : ℝ)) ≤ Real.exp (-(1 / 2 * t ^ (-3 : ℝ))) * Real.exp (-t ^ (-2 : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [e3, e2]
    have := mul_le_mul_of_nonneg_right hx (sq_nonneg t⁻¹)
    have e : t⁻¹ * t⁻¹ ^ 2 = t⁻¹ ^ 3 := by ring
    linarith
  set X := 2 * C * t * (C * t ^ (-20 : ℝ) * (8789 * t ^ (-8 : ℝ))) with hX
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ 8789 * t ^ (-8 : ℝ) := by positivity
  have key : X * (1 + 8789 * t ^ (-8 : ℝ)) * Real.exp (-t ^ (-3 : ℝ)) ≤ Real.exp (-t ^ (-2 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (one_mul _).le
  have he := (Real.exp_pos (-t ^ (-3 : ℝ))).le
  unfold chgC
  rw [← hX]
  constructor
  · refine le_trans ?_ key
    have := mul_nonneg hX0 he
    nlinarith
  · refine le_trans ?_ key
    have := mul_nonneg (mul_nonneg hX0 he) hY0
    nlinarith

/-- The core of the box: the sites at distance less than `t^-5 / 2` from `K_0`. -/
def coreT (T : TileConfig P H s l) : Finset (Torus3D H.L) :=
  univ.filter fun i => ∃ a ∈ T.K_0, (ResetGeom.torusL1Dist H.L i a : ℝ) < T.t ^ (-5 : ℝ) / 2

lemma core_box {C : ℝ} (hg : TileGeo T C) {a : Torus3D H.L} (ha : a ∈ coreT T) {k : Torus3D H.L} (hk : k ∉ T.Q_test) :
    T.t ^ (-5 : ℝ) / 4 ≤ dT H.L a k := by
  obtain ⟨x, hx, h1⟩ := (mem_filter.1 ha).2
  have h2 := hg.far_test k hk x hx
  have h3 := dT_met.tri k a x
  have h4 := (dT_met (L := H.L)).symm k a
  have h5 := Real.rpow_pos_of_pos T.t_pos (-5 : ℝ)
  unfold dT at *
  linarith

lemma core_away {a : Torus3D H.L} (ha : a ∉ coreT T) {k : Torus3D H.L} (hk : k ∉ awayT T) :
    T.t ^ (-5 : ℝ) / 4 ≤ dT H.L a k := by
  unfold awayT at hk
  simp only [mem_filter, mem_univ, true_and, not_forall, not_le] at hk
  obtain ⟨x, hx, h1⟩ := hk
  have h2 : T.t ^ (-5 : ℝ) / 2 ≤ (ResetGeom.torusL1Dist H.L a x : ℝ) := by
    by_contra q
    exact ha (mem_filter.2 ⟨mem_univ _, x, hx, not_le.1 q⟩)
  have h3 := dT_met.tri a k x
  unfold dT at *
  linarith

/-- **One trial: the torus against the box.** -/
theorem trial_rows {C βm lo up : ℝ} (hC : 1 ≤ C) (hβ : 0 ≤ βm) (hlo : 0 < lo) (hup : 0 ≤ up) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l), T.t = t →
      ∀ (r : ℕ → TileExecState P H T), TrialTails C T r → ∀ n ≤ T.numSlots, ∀ η : ℝ, t ^ (1 / 2 : ℝ) ≤ η → η ≤ 1 →
      ∀ (b b' v v' : Torus3D H.L → ℝ), LocK (locC C βm lo up η t) (dT H.L) (kerE T (r 0)) b v →
        LocK (locC C βm lo up η t) (dT H.L) (kerE T (r n)) b' v' → (∀ i ∉ T.K_0, b' i = b i) →
      ∀ (w : Torus3D H.L → Torus3D H.L → ℝ) (W : ℝ), (∀ i j, 0 ≤ w i j) → (∀ i j, w i j ≤ W) →
        wsum w (pot (kerE T (r n)) b') ≤ wsum w (pot (kerE T (r 0)) b) +
          (wsum w (pot (boxK T.Q_test (kerE T (r n))) b') - wsum w (pot (boxK T.Q_test (kerE T (r 0))) b)) +
          Fintype.card (Torus3D H.L) * (W * (2 * Real.exp (-(1 / t)))) := by
  filter_upwards [loc_num hC hβ hlo hup, chgC_small (zero_le_one.trans hC), Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t h1 h2 ht
  intro P H s l T hT r hr n hn η hη hη1 b b' v v' h h' hb w W hw0 hwW
  obtain ⟨N, herr⟩ := h1 η hη hη1 H.L
  subst hT
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hgle : ∀ i, gT T i ≤ 1 := fun i => Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hc0 : 0 ≤ chgC C T.t := by have := T.t_pos; unfold chgC; positivity
  have hW0 : 0 ≤ W := by
    obtain ⟨x, -⟩ := hr.geo.slot_ne
    exact (hw0 x x).trans (hwW x x)
  refine (tile_rows hw0 hwW N h h' T.Q_test (coreT T) (awayT T) (m := T.t ^ (-5 : ℝ) / 4) (Real.exp_pos (-T.t ^ (-2 : ℝ))).le
    (fun a ha k hk => core_box hr.geo ha hk) (fun a ha k hk => core_away ha hk) (fun i hi => ?_)
    (fun i hi => hb i (away_not hi))).trans ?_
  · exact (trial_change hC0 hr ht.2 hn hi).trans ((mul_le_of_le_one_right hc0 (hgle i)).trans h2.2)
  · have := herr _ (Real.exp_pos _).le le_rfl
    gcongr

end

end Anderson3D.Msd
