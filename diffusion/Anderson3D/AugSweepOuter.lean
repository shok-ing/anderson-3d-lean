import Anderson3D.AugSweepSum
import Anderson3D.AugRunTail

/-!
# The augmented sweep, part 25: the record of one tile, outside its box and crudely inside

The outer bound and the crude bound of a record, for every committed trial with `TrialTails`, in all regimes.

* `UGeo U ρ₀`: a row of the stacking matrix touches a site, and sites at mutual distance at most `ρ₀` only.
* `wT T U i`: the weight of an index, `∑ ‖U i z‖ exp(-t² d z)`, `d` the distance to the slots of `T`.
* **`rec_outer`**: outside the box `boxI U T.Q_0` the entries of the record are at most
  `c t^-20 exp(-t^-3 / 2) wT i wT l`. For one slot the change of the kernel is bounded, not its two values.
* **`rec_crude`**: inside the box the record has norm at most `c t^-20`.
* `wT_sum`, `wT_tiles`: the sums of the weights over the indices and over the tiles.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The sites of a row. -/
structure UGeo {L : ℕ} [NeZero L] (U : Matrix ι (Torus3D L) ℂ) (ρ₀ : ℝ) : Prop where
  ne : ∀ i, ∃ z, U i z ≠ 0
  sep : ∀ i z z', U i z ≠ 0 → U i z' ≠ 0 → (ResetGeom.torusL1Dist L z z' : ℝ) ≤ ρ₀

/-- Conditions on the clock. -/
structure OutSmall (C ρ₀ t : ℝ) : Prop where
  one : t ≤ 1 / 4
  rho : ρ₀ * t ≤ 1 / 2
  den : t * C ^ 4 ≤ 1 / 2

def gT (T : TileConfig P H s l) (z : Torus3D H.L) : ℝ := Real.exp (-(T.t ^ 2 * (slotDist T z : ℝ)))

/-- The weight of an index. -/
def wT (T : TileConfig P H s l) (U : Matrix ι (Torus3D H.L) ℂ) (i : ι) : ℝ := ∑ z, ‖U i z‖ * gT T z

lemma gT_pos (T : TileConfig P H s l) (z : Torus3D H.L) : 0 < gT T z := Real.exp_pos _

lemma wT_nn (T : TileConfig P H s l) (U : Matrix ι (Torus3D H.L) ℂ) (i : ι) : 0 ≤ wT T U i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (gT_pos _ _).le

lemma exp_half (y : ℝ) : Real.exp (-y) = Real.exp (-y / 2) * Real.exp (-y / 2) := by
  rw [← Real.exp_add]; congr 1; ring

section Slot

variable {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ} {st st' : TileExecState P H T} {C : ℝ}

/-- A bilinear bound. -/
lemma bil_le (M : Matrix (Torus3D H.L) (Torus3D H.L) ℂ) (i l : ι) {c : ℝ} {f g : Torus3D H.L → ℝ}
    (h : ∀ z z', U i z ≠ 0 → U l z' ≠ 0 → ‖M z z'‖ ≤ c * (f z * g z')) :
    ‖(U * M * Uᵀ) i l‖ ≤ c * ((∑ z, ‖U i z‖ * f z) * ∑ z, ‖U l z‖ * g z) := by
  have e : (U * M * Uᵀ) i l = ∑ z', ∑ z, U i z * M z z' * U l z' := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [e, Finset.sum_comm, Finset.sum_mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z' _ => ?_)
  rw [norm_mul, norm_mul]
  by_cases h1 : U i z = 0
  · simp [h1]
  by_cases h2 : U l z' = 0
  · simp [h2]
  calc _ ≤ ‖U i z‖ * (c * (f z * g z')) * ‖U l z'‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h z z' h1 h2) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

lemma rawH_le (h : PreCaps T C st) (hC : 0 ≤ C) (x y : Torus3D H.L) : ‖rawH T st x y‖ ≤ C := by
  have ht0 := T.t_pos
  have ht1 := T.t_le_one
  unfold rawH
  split_ifs with hxy
  · rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ 1 * C := mul_le_mul (Real.sqrt_le_one.2 ht1) (h.entry x hxy.1 y hxy.2) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · rw [norm_zero]; exact hC

lemma stackH_le (hU : Stack U b) (h : PreCaps T C st) (hC : 0 ≤ C) (i l : ι) : ‖(U * rawH T st * Uᵀ) i l‖ ≤ b ^ 2 * C := by
  have hb : 0 ≤ b := zero_le_one.trans hU.one_le
  have h1 := bil_le (U := U) (rawH T st) i l (c := C) (f := fun _ => 1) (g := fun _ => 1)
    fun z z' _ _ => by rw [mul_one, mul_one]; exact rawH_le h hC z z'
  simp only [mul_one] at h1
  refine h1.trans ?_
  calc _ ≤ C * (b * b) := mul_le_mul_of_nonneg_left (mul_le_mul (hU.row i) (hU.row l)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) hb) hC
    _ = _ := by ring

lemma pivC_le (h : PreCaps T C st) (hC : 1 ≤ C) (ht : T.t * C ^ 4 ≤ 1 / 2) {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖)
    {x : Torus3D H.L} (hx : x ∈ st.curSt.activeSet) : ‖pivC T κ st x‖ ≤ 2 * C ^ 2 := by
  have hw0 : 0 ≤ P.w := P.hw_pos.le
  have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
  have hC0 : 0 < C := by linarith
  have ht0 := T.t_pos
  have h1 : ‖pivA T κ st x‖ ≤ C ^ 2 := by
    unfold pivA
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0, norm_mul, iso, ← sq]
    calc _ ≤ 1 * C ^ 2 := mul_le_mul hw1 (pow_le_pow_left₀ (norm_nonneg _) (h.A_hi x hx) 2) (sq_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖rawH T st x x‖ ^ 2 ≤ T.t * C ^ 2 := by
    unfold rawH
    rw [ite_eq_left ⟨hx, hx⟩, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.entry x hx x hx) 2) ht0.le
  have h3 : ‖pivA T κ st x * (rawH T st x x * κ (rawH T st x x))‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_mul, iso, ← sq]
    calc _ ≤ C ^ 2 * (T.t * C ^ 2) := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = T.t * C ^ 4 := by ring
      _ ≤ _ := ht
  have h4 : 1 / 2 ≤ ‖1 - pivA T κ st x * (rawH T st x x * κ (rawH T st x x))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (pivA T κ st x * (rawH T st x x * κ (rawH T st x x)))
    rw [norm_one] at this; linarith
  unfold pivC
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg C]

lemma used_sub (hx : ∃ x, StepRow st st' x) : ∃ x, x ∈ st.remSlots ∧ (usedX st st' = {x} ∧ x ∈ st.curSt.activeSet ∨
    usedX st st' = ∅) := by
  obtain ⟨x, h⟩ := hx
  refine ⟨x, h.mem, ?_⟩
  unfold usedX
  rw [h.rem]
  by_cases hxa : x ∈ st.curSt.activeSet
  · left; exact ⟨Finset.inter_eq_left.2 (Finset.singleton_subset_iff.2 hxa), hxa⟩
  · right; exact Finset.singleton_inter_of_notMem hxa

/-- An index that is live before the slot and not lost touches active sites only, before and after. -/
lemma live_after {i : ι} {bit : Torus3D H.L → ι} (h1 : i ∈ liveT U bit st) (h2 : i ∉ lostIx U bit st st') {z : Torus3D H.L}
    (hz : U i z ≠ 0) : z ∈ st.curSt.activeSet ∧ z ∈ st'.curSt.activeSet := by
  have h3 := (mem_liveT.1 h1).1 z hz
  refine ⟨h3, ?_⟩
  by_contra h4
  refine h2 (Finset.mem_union_right _ ?_)
  unfold touch
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨z, Finset.mem_sdiff.2 ⟨h3, h4⟩, hz⟩

/-- The stacked kernel of a symmetric matrix is symmetric. -/
lemma stackH_symm (h : st.fullGᵀ = st.fullG) (i j : ι) : (U * rawH T st * Uᵀ) i j = (U * rawH T st * Uᵀ) j i := by
  have h1 : (rawH T st)ᵀ = rawH T st := by
    funext x y
    have h2 : st.fullG y x = st.fullG x y := congrFun (congrFun h x) y
    change rawH T st y x = rawH T st x y
    unfold rawH; rw [h2]; exact if_congr and_comm rfl rfl
  have h3 : (U * rawH T st * Uᵀ)ᵀ = U * rawH T st * Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h1, Matrix.mul_assoc]
  exact congrFun (congrFun h3.symm i) j

lemma recSt_symm (κ : ℂ →+* ℂ) (bit : Torus3D H.L → ι) (h : st.fullGᵀ = st.fullG) (h' : st'.fullGᵀ = st'.fullG) (i j : ι) :
    recSt κ U bit st st' i j = recSt κ U bit st st' j i := by
  unfold recSt cut
  refine if_congr or_comm rfl ?_
  unfold stackK
  dsimp only
  rw [stackH_symm h' i j, stackH_symm h i j]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)

/-- The row of `U M` at a column. -/
lemma row_col_le {M : Matrix (Torus3D H.L) (Torus3D H.L) ℂ} (i : ι) (x : Torus3D H.L) {c : ℝ} {f : Torus3D H.L → ℝ}
    (h : ∀ z, U i z ≠ 0 → ‖M z x‖ ≤ c * f z) : ‖(U * M) i x‖ ≤ c * ∑ z, ‖U i z‖ * f z := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_mul]
  by_cases h1 : U i z = 0
  · simp [h1]
  · calc _ ≤ ‖U i z‖ * (c * f z) := mul_le_mul_of_nonneg_left (h z h1) (norm_nonneg _)
      _ = _ := by ring

end Slot

section Trial

variable {U : Matrix ι (Torus3D H.L) ℂ} {b C ρ₀ : ℝ} {r : ℕ → TileExecState P H T} {κ : ℂ →+* ℂ}
  {bit : Torus3D H.L → ι}

/-- The sites of an index outside the box are far from `K_0`. -/
lemma far_of_out (hg : TileGeo T C) (hG : UGeo U ρ₀) (hs : OutSmall C ρ₀ T.t) {i : ι} (hi : i ∉ boxI U T.Q_0)
    {z : Torus3D H.L} (hz : U i z ≠ 0) {a : Torus3D H.L} (ha : a ∈ T.K_0) :
    T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L z a : ℝ) := by
  have ht0 := T.t_pos
  rw [mem_boxI] at hi
  push Not at hi
  obtain ⟨y, hy, hyQ⟩ := hi
  have h1 := hg.far_Q0 y hyQ a (hg.K0_test ha)
  have h2 := hG.sep i y z hy hz
  have h3 : (ResetGeom.torusL1Dist H.L y a : ℝ) ≤ ResetGeom.torusL1Dist H.L y z + ResetGeom.torusL1Dist H.L z a := by
    exact_mod_cast ResetGeom.torusL1Dist_triangle H.L y z a
  have hx4 : 4 ≤ T.t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht0]; linarith [hs.one]
  have h5 : T.t ^ (-5 : ℝ) = T.t⁻¹ ^ 5 := by rw [Real.rpow_neg ht0.le, inv_pow]; norm_num
  have h6 : T.t ^ (-6 : ℝ) = T.t⁻¹ ^ 5 * T.t⁻¹ := by rw [← pow_succ, Real.rpow_neg ht0.le, inv_pow]; norm_num
  have h7 : ρ₀ ≤ T.t⁻¹ := by
    rw [← one_div, le_div_iff₀ ht0]; linarith [hs.rho]
  have h8 : T.t⁻¹ ≤ T.t⁻¹ ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have h9 := mul_le_mul_of_nonneg_left hx4 (show 0 ≤ T.t⁻¹ ^ 5 by positivity)
  rw [h6] at h1
  rw [h5]
  linarith

variable (h : TrialTails C T r) (hrem : ∀ n ≤ T.numSlots, ∀ x ∈ (r n).remSlots, x ∈ T.Q_tile)
  (hstep : ∀ n < T.numSlots, ∃ x, StepRow (r n) (r (n + 1)) x) (iso : ∀ z, ‖κ z‖ = ‖z‖) (hU : Stack U b)
  (hG : UGeo U ρ₀) (hC : 1 ≤ C) (hs : OutSmall C ρ₀ T.t)

include h hC in
/-- A column of a slot, at every site. -/
lemma col_all {n : ℕ} (hn : n ≤ T.numSlots) {x : Torus3D H.L} (hx : x ∈ T.Q_tile) (hxa : x ∈ (r n).curSt.activeSet)
    (z : Torus3D H.L) : ‖rawH T (r n) z x‖ ≤ C * Real.exp (T.t ^ (-3 : ℝ) / 2) * gT T z := by
  have ht0 := T.t_pos
  have hC0 : 0 < C := by linarith
  have hE : 1 ≤ Real.exp (T.t ^ (-3 : ℝ) / 2) := Real.one_le_exp (by positivity)
  by_cases hz : z ∈ (r n).curSt.activeSet
  · by_cases hd : T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L z x : ℝ)
    · have h1 := h.col_tail n hn x hx hxa z hz hd
      unfold rawH
      rw [ite_eq_left ⟨hz, hxa⟩, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc _ ≤ 1 * (Real.exp (-T.t ^ (-3 : ℝ)) * gT T z) :=
            mul_le_mul (Real.sqrt_le_one.2 T.t_le_one) h1 (norm_nonneg _) zero_le_one
        _ ≤ C * Real.exp (T.t ^ (-3 : ℝ) / 2) * gT T z := by
            rw [one_mul]
            refine mul_le_mul_of_nonneg_right ?_ (gT_pos _ _).le
            have h2 : Real.exp (-T.t ^ (-3 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
            exact h2.trans (one_le_mul_of_one_le_of_one_le hC hE)
    · refine (rawH_le (h.caps n hn) hC0.le z x).trans ?_
      have h1 : (slotDist T z : ℝ) ≤ T.t ^ (-5 : ℝ) / 4 :=
        (by exact_mod_cast slotDist_le z hx : (slotDist T z : ℝ) ≤ ResetGeom.torusL1Dist H.L z x).trans (not_le.1 hd).le
      have h2 : T.t ^ 2 * (slotDist T z : ℝ) ≤ T.t ^ (-3 : ℝ) / 2 := by
        have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg T.t)
        have h4 : T.t ^ 2 * (T.t ^ (-5 : ℝ) / 4) = T.t ^ (-3 : ℝ) / 4 := by
          rw [← Real.rpow_natCast T.t 2, mul_div_assoc', ← Real.rpow_add ht0]; norm_num
        have h5 : 0 ≤ T.t ^ (-3 : ℝ) := by positivity
        rw [h4] at h3; linarith
      have h3 : 1 ≤ Real.exp (T.t ^ (-3 : ℝ) / 2) * gT T z := by
        unfold gT; rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc C = C * 1 := (mul_one C).symm
        _ ≤ C * (Real.exp (T.t ^ (-3 : ℝ) / 2) * gT T z) := mul_le_mul_of_nonneg_left h3 hC0.le
        _ = _ := by ring
  · unfold rawH
    rw [ite_eq_right fun h' => hz h'.1, norm_zero]
    have := gT_pos T z
    positivity

include h hrem hstep iso hU hG hC hs in
/-- **One slot, an index outside the box.** -/
theorem slot_outer {n : ℕ} (hn : n < T.numSlots) {i j : ι} (hi : i ∉ boxI U T.Q_0) :
    ‖boxM (liveT U bit (r n)) (recSt κ U bit (r n) (r (n + 1))) i j‖ ≤
      6 * b ^ 2 * C ^ 5 * Real.exp (-T.t ^ (-3 : ℝ) / 2) * (wT T U i * wT T U j) := by
  have ht0 := T.t_pos
  have ht1 := T.t_le_one
  have hC0 : 0 < C := by linarith
  have hb : 1 ≤ b := hU.one_le
  have hwi := wT_nn T U i
  have hwj := wT_nn T U j
  set E := Real.exp (-T.t ^ (-3 : ℝ) / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have ht3 : 0 ≤ T.t ^ (-3 : ℝ) := by positivity
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hEE : Real.exp (-T.t ^ (-3 : ℝ)) = E * E := exp_half _
  have hEi : Real.exp (T.t ^ (-3 : ℝ) / 2) * E = 1 := by rw [hE, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have hc0 := h.caps n hn.le
  have hc1 := h.caps (n + 1) hn
  have hfar : ∀ z, U i z ≠ 0 → ∀ a ∈ T.K_0, T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L z a : ℝ) :=
    fun z hz a ha => far_of_out h.geo hG hs hi hz ha
  have hR0 : 0 ≤ 6 * b ^ 2 * C ^ 5 * E * (wT T U i * wT T U j) := by positivity
  unfold boxM
  split_ifs with hl
  swap
  · rw [norm_zero]; exact hR0
  unfold recSt cut
  split_ifs with hlo
  · rw [norm_zero]; exact hR0
  push Not at hlo
  -- the change of the kernel
  have hd : ‖stackK κ U (r (n + 1)) i j - stackK κ U (r n) i j‖ ≤ 4 * b ^ 2 * C * (E * E) * (wT T U i * wT T U j) := by
    set h0 := (U * rawH T (r n) * Uᵀ) i j with hh0
    set h1 := (U * rawH T (r (n + 1)) * Uᵀ) i j with hh1
    have e1 : h1 - h0 = (U * (rawH T (r (n + 1)) - rawH T (r n)) * Uᵀ) i j := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; rfl
    have h2 : ‖h1 - h0‖ ≤ 2 * (E * E) * (wT T U i * wT T U j) := by
      rw [e1]
      refine bil_le _ i j fun z z' hz hz' => ?_
      obtain ⟨a1, a2⟩ := live_after hl.1 hlo.1 hz
      obtain ⟨a3, a4⟩ := live_after hl.2 hlo.2 hz'
      have hN0 := h.near n hn.le
      have hN1 := h.near (n + 1) hn
      have d0 := h.diff_tail n hn.le z (hN0.act a1) z' (hN0.act a3) (Or.inl fun a ha => hfar z hz a (hN0.S_K0 ha))
      have d1 := h.diff_tail (n + 1) hn z (hN0.act a1) z' (hN0.act a3) (Or.inl fun a ha => hfar z hz a (hN1.S_K0 ha))
      have e2 : Real.exp (-(T.t ^ 2 * ((slotDist T z : ℝ) + slotDist T z'))) = gT T z * gT T z' := by
        unfold gT; rw [← Real.exp_add]; congr 1; ring
      rw [e2, hEE] at d0 d1
      have e3 : (rawH T (r (n + 1)) - rawH T (r n)) z z' =
          (Real.sqrt T.t : ℂ) * (((r (n + 1)).fullG z z' - (r 0).fullG z z') - ((r n).fullG z z' - (r 0).fullG z z')) := by
        change rawH T (r (n + 1)) z z' - rawH T (r n) z z' = _
        unfold rawH
        rw [ite_eq_left ⟨a2, a4⟩, ite_eq_left ⟨a1, a3⟩]; ring
      rw [e3, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc _ ≤ 1 * (E * E * (gT T z * gT T z') + E * E * (gT T z * gT T z')) :=
            mul_le_mul (Real.sqrt_le_one.2 ht1) ((norm_sub_le _ _).trans (add_le_add d1 d0)) (norm_nonneg _) zero_le_one
        _ = _ := by ring
    have e4 : stackK κ U (r (n + 1)) i j - stackK κ U (r n) i j = (h1 - h0) * κ h1 + h0 * κ (h1 - h0) := by
      change h1 * κ h1 - h0 * κ h0 = _
      rw [map_sub]; ring
    have h3 := stackH_le hU hc0 hC0.le i j
    have h4 := stackH_le hU hc1 hC0.le i j
    rw [e4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, iso, iso]
    calc _ ≤ 2 * (E * E) * (wT T U i * wT T U j) * (b ^ 2 * C) + b ^ 2 * C * (2 * (E * E) * (wT T U i * wT T U j)) :=
          add_le_add (mul_le_mul h2 h4 (norm_nonneg _) (by positivity)) (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
      _ = _ := by ring
  -- the pivot
  have hp : ‖∑ x ∈ usedX (r n) (r (n + 1)), stackP κ U (r n) i x * pivC T κ (r n) x * stackP κ U (r n) j x‖ ≤
      2 * b ^ 2 * C ^ 5 * E * (wT T U i * wT T U j) := by
    have hR1 : 0 ≤ 2 * b ^ 2 * C ^ 5 * E * (wT T U i * wT T U j) := by positivity
    obtain ⟨x, hx, ⟨hu, hxa⟩ | hu⟩ := used_sub (hstep n hn)
    swap
    · rw [hu, Finset.sum_empty, norm_zero]; exact hR1
    have hxQ := hrem n hn.le x hx
    rw [hu, Finset.sum_singleton]
    have hb1 : ∀ m : ι, ‖(U * rawH T (r n)) m x‖ ≤ C * b := fun m => by
      have h1 := row_col_le (U := U) (M := rawH T (r n)) m x (c := C) (f := fun _ => 1) fun z _ => by
        rw [mul_one]; exact rawH_le hc0 hC0.le z x
      simp only [mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hU.row m) hC0.le)
    have q1 : ‖(U * rawH T (r n)) i x‖ ≤ E * E * wT T U i := by
      refine row_col_le i x fun z hz => ?_
      by_cases hza : z ∈ (r n).curSt.activeSet
      · have h1 := h.col_tail n hn.le x hxQ hxa z hza (hfar z hz x (h.geo.slot_K0 hxQ))
        rw [hEE] at h1
        unfold rawH
        rw [ite_eq_left ⟨hza, hxa⟩, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc _ ≤ 1 * (E * E * gT T z) := mul_le_mul (Real.sqrt_le_one.2 ht1) h1 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      · unfold rawH
        rw [ite_eq_right fun h' => hza h'.1, norm_zero]
        have := gT_pos T z
        positivity
    have q2 : ‖(U * rawH T (r n)) j x‖ ≤ C * Real.exp (T.t ^ (-3 : ℝ) / 2) * wT T U j :=
      row_col_le j x fun z _ => col_all h hC hn.le hxQ hxa z
    have q3 := pivC_le hc0 hC hs.den iso hxa
    have hsq : ∀ m, ‖stackP κ U (r n) m x‖ = ‖(U * rawH T (r n)) m x‖ * ‖(U * rawH T (r n)) m x‖ := fun m => by
      unfold stackP; rw [norm_mul, iso]
    rw [norm_mul, norm_mul, hsq, hsq]
    have p0 := Real.exp_pos (T.t ^ (-3 : ℝ) / 2)
    have n1 := norm_nonneg ((U * rawH T (r n)) i x)
    have n2 := norm_nonneg ((U * rawH T (r n)) j x)
    calc _ ≤ E * E * wT T U i * (C * b) * (2 * C ^ 2) * (C * Real.exp (T.t ^ (-3 : ℝ) / 2) * wT T U j * (C * b)) :=
          mul_le_mul (mul_le_mul (mul_le_mul q1 (hb1 i) n1 (by positivity)) q3 (norm_nonneg _) (by positivity))
            (mul_le_mul q2 (hb1 j) n2 (by positivity)) (by positivity) (by positivity)
      _ = 2 * b ^ 2 * C ^ 5 * E * (Real.exp (T.t ^ (-3 : ℝ) / 2) * E) * (wT T U i * wT T U j) := by ring
      _ = _ := by rw [hEi, mul_one]
  refine (norm_sub_le _ _).trans ((add_le_add hd hp).trans ?_)
  have hC5 : C ≤ C ^ 5 := le_self_pow₀ hC (by norm_num)
  have h5 : 4 * b ^ 2 * C * (E * E) ≤ 4 * b ^ 2 * C ^ 5 * E := by
    have h6 : E * E ≤ E := mul_le_of_le_one_left hE0.le hE1
    exact mul_le_mul (mul_le_mul_of_nonneg_left hC5 (by positivity)) h6 (by positivity) (by positivity)
  have h7 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hwi hwj)
  linarith

include h hrem hstep iso hU hG hC hs in
/-- **The record of a tile outside its box.** -/
theorem rec_outer {i j : ι} (hij : ¬ (i ∈ boxI U T.Q_0 ∧ j ∈ boxI U T.Q_0)) :
    ‖recSum κ U bit r T.numSlots i j‖ ≤
      C * T.t ^ (-20 : ℝ) * (6 * b ^ 2 * C ^ 5 * Real.exp (-T.t ^ (-3 : ℝ) / 2)) * (wT T U i * wT T U j) := by
  have hC0 : 0 < C := by linarith
  have key : ∀ n ∈ Finset.range T.numSlots, ‖boxM (liveT U bit (r n)) (recSt κ U bit (r n) (r (n + 1))) i j‖ ≤
      6 * b ^ 2 * C ^ 5 * Real.exp (-T.t ^ (-3 : ℝ) / 2) * (wT T U i * wT T U j) := fun n hn => by
    have hn' := Finset.mem_range.1 hn
    by_cases hi : i ∈ boxI U T.Q_0
    · have hj : j ∉ boxI U T.Q_0 := fun hj => hij ⟨hi, hj⟩
      have h1 := slot_outer (κ := κ) (bit := bit) h hrem hstep iso hU hG hC hs hn' (j := i) hj
      have e : boxM (liveT U bit (r n)) (recSt κ U bit (r n) (r (n + 1))) i j =
          boxM (liveT U bit (r n)) (recSt κ U bit (r n) (r (n + 1))) j i := by
        unfold boxM
        exact if_congr and_comm (recSt_symm κ bit (h.caps n hn'.le).symm (h.caps (n + 1) hn').symm i j) rfl
      rw [e, mul_comm (wT T U i)]; exact h1
    · exact slot_outer h hrem hstep iso hU hG hC hs hn' hi
  unfold recSum
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ key).trans ?_)
  rw [Finset.card_range, nsmul_eq_mul, mul_assoc (C * T.t ^ (-20 : ℝ))]
  have hw := mul_nonneg (wT_nn T U i) (wT_nn T U j)
  exact mul_le_mul_of_nonneg_right h.geo.slots (by positivity)

/-- The constant of the crude bound of one slot. -/
def cCr (b C : ℝ) : ℝ := 2 * (b ^ 4 * (2 * C ^ 2)) + b ^ 4 * (2 * C ^ 2) * (2 * C ^ 2) * (b ^ 4 * (2 * C ^ 2))

include h hstep iso hU hC hs in
/-- **The crude bound of the record of a tile**, in every regime. -/
theorem rec_crude (hrow : ∀ x z, U (bit x) z = if z = x then 1 else 0) (B : Finset ι) :
    OpNormLe (boxM B (recSum κ U bit r T.numSlots)) (cCr b C * C * T.t ^ (-20 : ℝ)) := by
  have hC0 : 0 < C := by linarith
  have hq0 := P.hq0
  have hq : 1 / 2 ≤ P.q := by have := P.hwq; linarith [P.hw_lt_quarter]
  have hb : 1 ≤ b := hU.one_le
  have hc0 : 0 ≤ cCr b C := by unfold cCr; positivity
  have key : ∀ n ∈ Finset.range T.numSlots,
      OpNormLe (boxM B (boxM (liveT U bit (r n)) (recSt κ U bit (r n) (r (n + 1))))) (cCr b C) := fun n hn => by
    have hn' := Finset.mem_range.1 hn
    have c0 := h.caps n hn'.le
    have c1 := h.caps (n + 1) hn'
    have hR : ∀ {e : TileExecState P H T}, PreCaps T C e → ∀ i, ∑ j, ‖(U * rawH T e * Uᵀ) i j‖ ^ 2 ≤ b ^ 4 * (2 * C ^ 2) := by
      intro e he i
      refine (he.stack_row hC0 hU i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [div_le_iff₀ hq0]; nlinarith [sq_nonneg C]
    have hbit : ∀ i x, (U * rawH T (r n) * Uᵀ) i (bit x) = (U * rawH T (r n)) i x := fun i x => by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    obtain ⟨x, -, hx⟩ := used_sub (hstep n hn')
    set S := (B ∩ liveT U bit (r n)) \ lostIx U bit (r n) (r (n + 1)) with hS
    set θ : ℂ := if usedX (r n) (r (n + 1)) = {x} then pivC T κ (r n) x else 0 with hθ
    have hθn : ‖θ‖ ≤ 2 * C ^ 2 := by
      rw [hθ]
      split_ifs with hu
      · rcases hx with ⟨-, hxa⟩ | hu'
        · exact pivC_le c0 hC hs.den iso hxa
        · rw [hu'] at hu; exact absurd hu.symm (Finset.singleton_ne_empty x)
      · rw [norm_zero]; positivity
    have h1 := crude_record iso S (by positivity) hθn (stackH_symm c0.symm) (stackH_symm c1.symm) (hR c0) (hR c1) (bit x)
    have e : boxM B (boxM (liveT U bit (r n)) (recSt κ U bit (r n) (r (n + 1)))) = fun i j => if i ∈ S ∧ j ∈ S then
        (U * rawH T (r (n + 1)) * Uᵀ) i j * κ ((U * rawH T (r (n + 1)) * Uᵀ) i j) -
          (U * rawH T (r n) * Uᵀ) i j * κ ((U * rawH T (r n) * Uᵀ) i j) -
          (U * rawH T (r n) * Uᵀ) i (bit x) * κ ((U * rawH T (r n) * Uᵀ) i (bit x)) * θ *
            ((U * rawH T (r n) * Uᵀ) (bit x) j * κ ((U * rawH T (r n) * Uᵀ) (bit x) j)) else 0 := by
      funext i j
      have hmem : ∀ m, m ∈ S ↔ (m ∈ B ∧ m ∈ liveT U bit (r n)) ∧ m ∉ lostIx U bit (r n) (r (n + 1)) := fun m => by
        rw [hS, Finset.mem_sdiff, Finset.mem_inter]
      have hsum : ∑ y ∈ usedX (r n) (r (n + 1)), stackP κ U (r n) i y * pivC T κ (r n) y * stackP κ U (r n) j y =
          (U * rawH T (r n) * Uᵀ) i (bit x) * κ ((U * rawH T (r n) * Uᵀ) i (bit x)) * θ *
            ((U * rawH T (r n) * Uᵀ) (bit x) j * κ ((U * rawH T (r n) * Uᵀ) (bit x) j)) := by
        rw [stackH_symm c0.symm (bit x) j, hbit, hbit, hθ]
        rcases hx with ⟨hu, -⟩ | hu
        · rw [ite_eq_left hu, hu, Finset.sum_singleton]; rfl
        · rw [hu, Finset.sum_empty, ite_eq_right (Finset.singleton_ne_empty x).symm]; ring
      unfold boxM recSt cut
      dsimp only
      rw [hsum]
      by_cases a1 : i ∈ S ∧ j ∈ S
      · obtain ⟨⟨b1, b2⟩, b3⟩ := (hmem i).1 a1.1
        obtain ⟨⟨b4, b5⟩, b6⟩ := (hmem j).1 a1.2
        rw [ite_eq_left a1, ite_eq_left ⟨b1, b4⟩, ite_eq_left ⟨b2, b5⟩, ite_eq_right (not_or.2 ⟨b3, b6⟩)]; rfl
      · rw [ite_eq_right a1]
        by_cases a2 : i ∈ B ∧ j ∈ B
        · rw [ite_eq_left a2]
          by_cases a3 : i ∈ liveT U bit (r n) ∧ j ∈ liveT U bit (r n)
          · rw [ite_eq_left a3]
            refine ite_eq_left ?_
            by_contra a4
            obtain ⟨a5, a6⟩ := not_or.1 a4
            exact a1 ⟨(hmem i).2 ⟨⟨a2.1, a3.1⟩, a5⟩, (hmem j).2 ⟨⟨a2.2, a3.2⟩, a6⟩⟩
          · rw [ite_eq_right a3]
        · rw [ite_eq_right a2]
    rw [e]; exact h1
  have e : boxM B (recSum κ U bit r T.numSlots) =
      ∑ n ∈ Finset.range T.numSlots, boxM B (boxM (liveT U bit (r n)) (recSt κ U bit (r n) (r (n + 1)))) := by
    funext i j
    rw [Matrix.sum_apply]
    change (if i ∈ B ∧ j ∈ B then recSum κ U bit r T.numSlots i j else 0) = _
    split_ifs with hB
    · unfold recSum
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun n _ => (ite_eq_left hB).symm
    · exact (Finset.sum_eq_zero fun n _ => ite_eq_right hB).symm
  rw [e]
  refine Traces.opNormLe_mono (opNormLe_sum' _ _ _ key) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ C * T.t ^ (-20 : ℝ) * cCr b C := mul_le_mul_of_nonneg_right h.geo.slots hc0
    _ = _ := by ring

/-! ## Sums of the weights -/

lemma gT_le (z : Torus3D H.L) (hg : TileGeo T C) :
    gT T z ≤ ∑ x ∈ T.Q_tile, Real.exp (-(T.t ^ 2 * (ResetGeom.torusL1Dist H.L z x : ℝ))) := by
  obtain ⟨x, hx, e⟩ := exists_slotDist hg.slot_ne z
  unfold gT
  rw [e]
  exact Finset.single_le_sum (f := fun x => Real.exp (-(T.t ^ 2 * (ResetGeom.torusL1Dist H.L z x : ℝ))))
    (fun _ _ => (Real.exp_pos _).le) hx

theorem wT_sum (hg : TileGeo T C) (hU : Stack U b) : ∑ i, wT T U i ≤ b * (C * T.t ^ (-20 : ℝ) * (8789 * T.t ^ (-8 : ℝ))) := by
  have hb : 0 ≤ b := zero_le_one.trans hU.one_le
  have ht0 := T.t_pos
  unfold wT
  rw [Finset.sum_comm]
  have h1 : ∑ z, gT T z ≤ C * T.t ^ (-20 : ℝ) * (8789 * T.t ^ (-8 : ℝ)) := by
    refine (Finset.sum_le_sum fun z _ => gT_le z hg).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (8789 * T.t ^ (-8 : ℝ)) fun x _ => ?_).trans ?_
    · simp only [ResetGeom.torusL1Dist_comm H.L _ x]
      exact sum_exp_sq_le ht0 T.t_le_one x
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine le_trans ?_ hg.slots
      exact_mod_cast List.toFinset_card_le T.slotList
  calc _ = ∑ z, (∑ i, ‖U i z‖) * gT T z := Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]
    _ ≤ ∑ z, b * gT T z := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hU.col z) (gT_pos _ _).le
    _ = b * ∑ z, gT T z := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hb

end Trial

/-- **The sum of the weights over the tiles**, from the overlap of the sets of slots. -/
theorem wT_tiles {U : Matrix ι (Torus3D H.L) ℂ} {b C t : ℝ} {τ : Type*} [Fintype τ] {ℓ : τ → ℕ}
    {T : ∀ k, TileConfig P H s (ℓ k)} (hg : ∀ k, TileGeo (T k) C) (ht : ∀ k, (T k).t = t) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hU : Stack U b) {n : ℕ} (hov : ∀ z, (Finset.univ.filter fun k => z ∈ (T k).Q_tile).card ≤ n) (i : ι) :
    ∑ k, wT (T k) U i ≤ b * (n * (8789 * t ^ (-8 : ℝ))) := by
  have h1 : ∀ z, ∑ k, gT (T k) z ≤ n * (8789 * t ^ (-8 : ℝ)) := fun z => by
    calc _ ≤ ∑ k, ∑ x, if x ∈ (T k).Q_tile then Real.exp (-(t ^ 2 * (ResetGeom.torusL1Dist H.L z x : ℝ))) else 0 := by
          refine Finset.sum_le_sum fun k _ => (gT_le z (hg k)).trans (le_of_eq ?_)
          rw [Finset.sum_ite_mem, Finset.univ_inter, ht k]
      _ = ∑ x, (Finset.univ.filter fun k => x ∈ (T k).Q_tile).card * Real.exp (-(t ^ 2 * (ResetGeom.torusL1Dist H.L z x : ℝ))) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x, (n : ℝ) * Real.exp (-(t ^ 2 * (ResetGeom.torusL1Dist H.L z x : ℝ))) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hov x) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_exp_sq_le ht0 ht1 z) (Nat.cast_nonneg _)
  unfold wT
  rw [Finset.sum_comm]
  calc _ = ∑ z, ‖U i z‖ * ∑ k, gT (T k) z := Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
    _ ≤ ∑ z, ‖U i z‖ * (n * (8789 * t ^ (-8 : ℝ))) := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (h1 z) (norm_nonneg _)
    _ = (∑ z, ‖U i z‖) * (n * (8789 * t ^ (-8 : ℝ))) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hU.row i) (by positivity)

end

end Anderson3D.AugSweep
