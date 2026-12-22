import Anderson3D.PrefixLimPivot

/-!
# Cell tables of the heat process near the limit

* `opNorm_inv_iff` : a bound of the inverse is a bound of the smallest singular value from below.
* `cell_tests` : on a fixed interval, the test of `ChildBad` and the test of `InitOK` for box operators, in terms of `sMinOn`.
* `fix_child` : the table of the children at a checkpoint is eventually constant, with values in one countable set.
* `fix_init` : the same for the table of the initial cells.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open scoped ComplexOrder
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.HeatExec Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics
open AndersonTools AndersonTools.Traces AndersonTools.Freedman

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Inverse bounds -/

omit [DecidableEq n] in
lemma vecNorm_eq (v : n → ℂ) : vecNorm v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

/-- A bound of the inverse in terms of the smallest singular value. -/
theorem opNorm_inv_iff [Nonempty n] {M : Matrix n n ℂ} (h : IsUnit M.det) {c : ℝ} (hc : 0 < c) :
    OpNormLe M⁻¹ c ↔ 1 ≤ c * sMin M := by
  have h0 : 1 ≤ c * sMin M ↔ c⁻¹ ≤ sMin M := by rw [inv_le_iff_one_le_mul₀ hc, mul_comm]
  rw [h0]
  constructor
  · intro h1
    refine le_sMin_iff.2 fun v => ?_
    have h2 := h1.2 (M *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec, vecNorm_eq, vecNorm_eq] at h2
    rw [inv_mul_le_iff₀ hc]
    exact h2
  · intro h1
    refine ⟨hc.le, fun v => ?_⟩
    have h2 := inv_le_of_le_sMin (inv_pos.2 hc) h1 (WithLp.toLp 2 v)
    rw [inv_inv] at h2
    rw [vecNorm_eq, vecNorm_eq]
    exact h2

lemma opNorm_inv_pos [Nonempty n] {M : Matrix n n ℂ} (h : IsUnit M.det) {c : ℝ} (hc : OpNormLe M⁻¹ c) : 0 < c := by
  refine lt_of_le_of_ne hc.1 fun h0 => ?_
  have i : n := Classical.arbitrary n
  have h2 := hc.2 (M *ᵥ Pi.single i 1)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec, ← h0, zero_mul, vecNorm_eq] at h2
  have h3 : WithLp.toLp 2 (Pi.single i (1 : ℂ) : n → ℂ) = 0 := norm_le_zero_iff.1 h2
  have h4 := congrFun (congrArg WithLp.ofLp h3) i
  simp at h4

omit [DecidableEq n] in
lemma sMin_nonneg (M : Matrix n n ℂ) : 0 ≤ sMin M :=
  Real.sInf_nonneg (by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg _)

lemma sMin_pos [Nonempty n] {M : Matrix n n ℂ} (h : IsUnit M.det) : 0 < sMin M := by
  obtain ⟨c, hc, h1⟩ : ∃ c > 0, OpNormLe M⁻¹ c := by
    refine ⟨∑ i, ∑ j, ‖M⁻¹ i j‖ + 1, by positivity, by positivity, fun v => ?_⟩
    have h2 : ∀ i, ‖v i‖ ≤ vecNorm v := fun i => by
      rw [vecNorm_eq]; exact PiLp.norm_apply_le (WithLp.toLp 2 v) i
    have h3 : vecNorm (M⁻¹ *ᵥ v) ≤ ∑ i, ‖(M⁻¹ *ᵥ v) i‖ := by
      unfold vecNorm vecNormSq
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => norm_nonneg _, ?_⟩
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
    refine h3.trans ?_
    have h4 : ∀ i, ‖(M⁻¹ *ᵥ v) i‖ ≤ (∑ j, ‖M⁻¹ i j‖) * vecNorm v := fun i => by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h2 j) (norm_nonneg _)
    refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    rw [vecNorm_eq]; exact norm_nonneg _
  have h2 := (opNorm_inv_iff h hc).1 h1
  by_contra h3
  have h4 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 h3)
  linarith

lemma sMinOn_pos [Nonempty n] {M : Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ E : ℝ, IsUnit (M - (E : ℂ) • (1 : Matrix n n ℂ)).det) : 0 < sMinOn a b M := by
  have hc : Continuous fun E : ℝ => sMin (M - (E : ℂ) • (1 : Matrix n n ℂ)) :=
    continuous_sMin.comp (continuous_const.sub (Complex.continuous_ofReal.smul continuous_const))
  obtain ⟨E, -, hE⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hc.continuousOn
  exact (sMin_pos (h E)).trans_le ((le_sMinOn_iff hab).2 fun E' hE' => hE hE')

lemma sMinOn_anti {M : Matrix n n ℂ} {a b u v : ℝ} (ha : a ≤ u) (hb : v ≤ b) (huv : u ≤ v) : sMinOn a b M ≤ sMinOn u v M :=
  (le_sMinOn_iff huv).2 fun E hE => (le_sMinOn_iff (ha.trans (huv.trans hb))).1 le_rfl E ⟨ha.trans hE.1, hE.2.trans hb⟩

/-! ## The two tests on an interval -/

section Tests

variable [Nonempty n] {M : Matrix n n ℂ} (hM : ∀ E : ℝ, IsUnit (M - (E : ℂ) • (1 : Matrix n n ℂ)).det) {u v : ℝ}

include hM

/-- Test of a child cell. -/
lemma bad_iff {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) (huv : u ≤ v) :
    (∃ E ∈ Icc u v, ¬ OpNormLe (M - (E : ℂ) • (1 : Matrix n n ℂ))⁻¹ (κ / α)) ↔ ¬ α ≤ κ * sMinOn u v M := by
  have h1 : α ≤ κ * sMinOn u v M ↔ α / κ ≤ sMinOn u v M := by rw [div_le_iff₀ hκ, mul_comm]
  rw [h1, le_sMinOn_iff huv]
  push Not
  refine exists_congr fun E => and_congr_right fun _ => ?_
  rw [opNorm_inv_iff (hM E) (div_pos hκ hα), ← not_le, not_iff_not, div_le_iff₀ hκ, div_mul_eq_mul_div, le_div_iff₀ hα, one_mul, mul_comm κ]

/-- Test of an initial cell. -/
lemma init_iff {T : ℝ} (huv : u ≤ v) : (∃ c : ℝ, 0 ≤ c ∧ (v - u) * c ≤ T ∧
    ∀ E ∈ Icc u v, OpNormLe (M - (E : ℂ) • (1 : Matrix n n ℂ))⁻¹ c) ↔ v - u ≤ T * sMinOn u v M := by
  have hs := sMinOn_pos huv hM
  have hvu : 0 ≤ v - u := sub_nonneg.2 huv
  constructor
  · rintro ⟨c, -, h1, h2⟩
    have hc : 0 < c := opNorm_inv_pos (hM u) (h2 u ⟨le_rfl, huv⟩)
    have h3 : c⁻¹ ≤ sMinOn u v M := (le_sMinOn_iff huv).2 fun E hE => by
      rw [inv_le_iff_one_le_mul₀ hc, mul_comm]; exact (opNorm_inv_iff (hM E) hc).1 (h2 E hE)
    have h4 : 1 ≤ c * sMinOn u v M := by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hc).1 h3
    calc v - u = (v - u) * 1 := (mul_one _).symm
      _ ≤ (v - u) * (c * sMinOn u v M) := mul_le_mul_of_nonneg_left h4 hvu
      _ = (v - u) * c * sMinOn u v M := by ring
      _ ≤ T * sMinOn u v M := mul_le_mul_of_nonneg_right h1 hs.le
  · intro h
    refine ⟨(sMinOn u v M)⁻¹, (inv_pos.2 hs).le, ?_, fun E hE => ?_⟩
    · rwa [← div_eq_mul_inv, div_le_iff₀ hs]
    · refine (opNorm_inv_iff (hM E) (inv_pos.2 hs)).2 ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hs, one_mul]
      exact (le_sMinOn_iff huv).1 le_rfl E hE

end Tests

/-! ## Tables -/

/-- Children from the table of the tests. -/
def childC (M m : ℕ) (a b : ℝ) (T : Fin (2 ^ m) → Bool) (i : ℕ) : Option (ℝ × ℝ) :=
  if i < M then GridCells.bcell (fun u _ => ∃ k : Fin (2 ^ m), T k = true ∧ u = GridCells.pt a b m k) a b m i else none

/-- Initial cells from the table of the tests. -/
def gcellC (m : ℕ) (a b : ℝ) (T : Fin (2 ^ m) × Fin (2 ^ m + 1) → Bool) (i : ℕ) : Option (ℝ × ℝ × ℝ) :=
  open Classical in
  let g := PrefixLemma.gidx (fun u v => ∃ p : Fin (2 ^ m) × Fin (2 ^ m + 1), T p = true ∧ u = GridCells.pt a b m p.1 ∧
    v = GridCells.pt a b m p.2) (GridCells.pt a b m) (2 ^ m)
  if g i < 2 ^ m then some (GridCells.pt a b m (g i), GridCells.pt a b m (g (i + 1)),
    GridCells.pt a b m (g (i + 1)) - GridCells.pt a b m (g i)) else none

section Family

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {ctx : ∀ κ x, HeatExecCtx (L κ x)} {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}} {a₀ b₀ : ℝ}
  {r : ∀ κ x, RichHeatState (ctx κ x)}

omit [Fintype n] [DecidableEq n] in
lemma nonempty_chart {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) : Nonempty n :=
  let ⟨b, hb⟩ := ctx.D.inp.hB_ne
  ⟨e.symm ⟨b, ctx.D.inp.hA0_sub_Q (ctx.D.inp.hB_sub_A0 hb)⟩⟩

/-- Operator of the box in the chart, at energy `0`. -/
def Mc {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (y : Torus3D L → ℂ) : Matrix n n ℂ :=
  (cutSchrodingerMat L ctx.D.inp.Q y 0).submatrix e e

omit [Fintype n] in
lemma Mc_energy {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (y : Torus3D L → ℂ) (E : ℝ) :
    (cutSchrodingerMat L ctx.D.inp.Q y E).submatrix e e = Mc e y - (E : ℂ) • 1 := cut_energy y E e

lemma opNorm_Mc {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (y : Torus3D L → ℂ) (E c : ℝ) :
    OpNormLe (cutSchrodingerMat L ctx.D.inp.Q y E)⁻¹ c ↔ OpNormLe (Mc e y - (E : ℂ) • 1)⁻¹ c := by
  rw [← Mc_energy, Matrix.inv_submatrix_equiv]; exact (PrefixRule.opNormLe_equiv e _ c).symm

/-- The operator converges if the potential does. -/
lemma tame_Mc (hc : TCtx l C ctx e a₀ b₀) {y : ∀ κ x, Torus3D (L κ x) → ℂ}
    (hy : TameOn l C fun κ x (i : n) => y κ x (e κ x i).1) : TameOn l C fun κ x => Mc (e κ x) (y κ x) := by
  refine ((hc.adj.tame.prodMk hy).map_continuous (g := fun p : (n → n → Bool) × (n → ℂ) => M0 p.1 p.2) ?_).congr
    fun κ _ => Eventually.of_forall fun x => ?_
  · refine continuous_prod_of_discrete_left.2 fun A => continuous_M0 A
  · have := mat_chart (e κ x) (y κ x) 0
    rw [Complex.ofReal_zero, zero_smul, sub_zero] at this
    exact this.symm

/-- **Data for the tables**: a box operator with a convergent potential. -/
structure BoxM (l : ℝ → Filter X) (C : Set ℝ) (M : ℝ → X → Matrix n n ℂ) : Prop where
  t : TameOn l C M
  b : CE C fun κ => ∃ c > 0, ∀ᶠ x in l κ, IsBox c (M κ x)

omit [Fintype n] [DecidableEq n] in
lemma BoxM.mono {M : ℝ → X → Matrix n n ℂ} (h : BoxM l C M) (hC : C' ⊆ C) : BoxM l C' M := ⟨h.t.mono hC, h.b.mono hC⟩

omit [∀ κ x, NeZero (L κ x)] in
lemma low_mul {κ : ℝ} {f : X → ℝ} {c d : ℝ} (hd : 0 < d) (h : ∀ᶠ x in l κ, c ≤ f x) : ∀ᶠ x in l κ, c * d ≤ f x * d :=
  h.mono fun _ hx => mul_le_mul_of_nonneg_right hx hd.le

variable [∀ κ, NeBot (l κ)]

/-- **The children are fixed.** -/
theorem fix_childTab {M : ℝ → X → Matrix n n ℂ} (hM : BoxM l C M) (hne : Nonempty n) (hC : C ⊆ Ioi 0) (a b : ℝ) {α : ℝ → X → ℝ}
    (hα : TameOn l C α) (hα0 : CE C fun κ => ∃ c > 0, ∀ᶠ x in l κ, c ≤ α κ x) {Mx : ℝ → X → ℕ} (hMx : StableOn l C Mx) :
    Fix l C fun κ x (i : ℕ) => if i < Mx κ x then GridCells.bcell
      (fun u v => ∃ E ∈ Icc u v, ¬ OpNormLe (M κ x - (E : ℂ) • (1 : Matrix n n ℂ))⁻¹ (κ / α κ x)) a b
      (GridCells.lev fun m => b - a ≤ κ * α κ x * 2 ^ m) i else none := by
  classical
  refine (loc_fix _).ce hα0 fun C1 h1 hα0 => (loc_fix _).ce (hM.b.mono h1) fun C2 h2 hb => ?_
  have s2 := h2.trans h1
  -- the level
  have hlev : StableOn l C2 fun κ x => GridCells.lev fun m => b - a ≤ κ * α κ x * 2 ^ m := by
    refine (StableOn.leastD (p := fun m κ x => decide (b - a ≤ κ * (α κ x * 2 ^ m))) (fun m => ?_) fun κ hκ => ?_).congr
      fun κ _ => Eventually.of_forall fun x => ?_
    · refine stableOn_le (.const _) ((hα.mono s2).map_continuous (continuous_id.mul continuous_const)) fun κ hκ h => ?_
      obtain ⟨c, hc, hc'⟩ := hα0 κ (h2 hκ)
      exact not_zero_of_low (mul_pos hc (by positivity)) (low_mul (d := 2 ^ m) (by positivity) hc') h.2
    · obtain ⟨c, hc, hc'⟩ := hα0 κ (h2 hκ)
      have hκ0 : 0 < κ := hC (s2 hκ)
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((b - a) / (κ * c)) (one_lt_two : (1 : ℝ) < 2)
      refine ⟨m, hc'.mono fun x hx => decide_eq_true ?_⟩
      rw [div_lt_iff₀ (mul_pos hκ0 hc)] at hm
      have h3 : (0 : ℝ) < 2 ^ m := by positivity
      calc b - a ≤ 2 ^ m * (κ * c) := hm.le
        _ = κ * (c * 2 ^ m) := by ring
        _ ≤ κ * (α κ x * 2 ^ m) := by gcongr
    · unfold PrefixTree.leastD GridCells.lev
      simp only [decide_eq_true_eq, mul_assoc]
  refine (loc_fix _).cases (hMx.mono s2) fun N C3 h3 hN => (loc_fix _).cases (hlev.mono h3) fun m C4 h4 hm => ?_
  have s4 := h4.trans h3
  -- the tests
  have hT : StableOn l C4 fun κ x (k : Fin (2 ^ m)) => decide (∃ E ∈ Icc (GridCells.pt a b m k) (GridCells.pt a b m (k + 1)),
      ¬ OpNormLe (M κ x - (E : ℂ) • (1 : Matrix n n ℂ))⁻¹ (κ / α κ x)) := by
    refine StableOn.pi fun k => ?_
    by_cases huv : GridCells.pt a b m k ≤ GridCells.pt a b m (k + 1)
    · refine ((stableOn_le ((hα.mono (s4.trans s2))) ((hM.t.mono (s4.trans s2)).map_continuous
        (continuous_sMinOn (GridCells.pt a b m k) (GridCells.pt a b m (k + 1)))) fun κ hκ h => ?_).map fun b => !b).congr
          fun κ hκ => ?_
      · obtain ⟨c, hc, hc'⟩ := hα0 κ (h2 (s4 hκ))
        exact not_zero_of_low hc hc' h.1
      · obtain ⟨c, hc, hc'⟩ := hα0 κ (h2 (s4 hκ))
        obtain ⟨c', hc0, hb⟩ := hb κ (s4 hκ)
        filter_upwards [hc', hb] with x q1 q2
        rw [← decide_not]
        exact decide_eq_decide.2 (bad_iff (fun E => q2.isUnit hc0 E) (hC (s2 (s4 hκ))) (hc.trans_le q1) huv).symm
    · exact (stableOn_const false).congr fun κ _ => Eventually.of_forall fun x =>
        (decide_eq_false fun ⟨E, hE, _⟩ => huv (hE.1.trans hE.2)).symm
  refine (hT.fix.map fun T => childC N m a b T).congr fun κ hκ => ?_
  filter_upwards [hN κ (h4 hκ), hm κ hκ] with x q1 q2
  funext i
  unfold childC
  rw [q1, q2]
  refine if_congr Iff.rfl ?_ rfl
  cases i with
  | zero => rfl
  | succ i =>
    unfold GridCells.bcell GridCells.badIdx
    refine congrArg (fun L : List ℕ => (L[i]?).map fun k => (GridCells.pt a b m k, GridCells.pt a b m (k + 1)))
      (List.filter_congr fun k hk => ?_)
    have hk := List.mem_range.1 hk
    have hinj : ∀ j : Fin (2 ^ m), a < b → GridCells.pt a b m k = GridCells.pt a b m j → k = j := fun j hab h =>
      (GridCells.pt_strictMono hab m).injective h
    refine decide_eq_decide.2 ⟨fun ⟨j, h5, h6⟩ => ?_, fun h => ⟨⟨k, hk⟩, decide_eq_true h, rfl⟩⟩
    have h7 := of_decide_eq_true h5
    rcases lt_or_ge a b with hab | hab
    · rw [hinj j hab h6]; exact h7
    · obtain ⟨E, hE, h8⟩ := h7
      have h9 : GridCells.pt a b m (k + 1) = GridCells.pt a b m (j + 1) := by rw [GridCells.pt_succ, GridCells.pt_succ, h6]
      exact ⟨E, by rw [h6, h9]; exact hE, h8⟩

/-- **The initial cells are fixed.** -/
theorem fix_initTab {M : ℝ → X → Matrix n n ℂ} (hM : BoxM l C M) (hne : Nonempty n) (hC : C ⊆ Ioi 0) {a b : ℝ} (hab : a < b)
    {T : ℝ → X → ℝ} (hT : TameOn l C T) (hT0 : CE C fun κ => ∃ c > 0, ∀ᶠ x in l κ, c ≤ T κ x) :
    Fix l C fun κ x (i : ℕ) => GridCells.gcell (fun u v => v - u ≤ κ ∧ ∃ c : ℝ, 0 ≤ c ∧ (v - u) * c ≤ κ * T κ x ∧
      ∀ E ∈ Icc u v, OpNormLe (M κ x - (E : ℂ) • (1 : Matrix n n ℂ))⁻¹ c) a b i := by
  classical
  refine (loc_fix _).ce hT0 fun C1 h1 hT0 => (loc_fix _).ce (hM.b.mono h1) fun C1' h2 hb =>
    (loc_fix _).ce ((ce_tendsto hM.t).mono (h2.trans h1)) fun C2 h2' hlim => ?_
  replace hb := fun κ hκ => hb κ (h2' hκ)
  replace h2 := h2'.trans h2
  have s2 := h2.trans h1
  set P : ℝ → X → ℝ → ℝ → Prop := fun κ x u v => v - u ≤ κ ∧ ∃ c : ℝ, 0 ≤ c ∧ (v - u) * c ≤ κ * T κ x ∧
      ∀ E ∈ Icc u v, OpNormLe (M κ x - (E : ℂ) • (1 : Matrix n n ℂ))⁻¹ c with hP
  have hiff : ∀ κ ∈ C2, ∀ᶠ x in l κ, ∀ u v, u ≤ v → (P κ x u v ↔ v - u ≤ κ * 1 ∧ v - u ≤ κ * (T κ x * sMinOn u v (M κ x))) :=
    fun κ hκ => by
      obtain ⟨c', hc0, hb⟩ := hb κ hκ
      filter_upwards [hb] with x q u v huv
      rw [mul_one, ← mul_assoc]
      exact and_congr_right fun _ => init_iff (fun E => q.isUnit hc0 E) huv
  have hst : ∀ u v, StableOn l C2 fun κ x => decide (P κ x u v) := fun u v => by
    rcases lt_trichotomy u v with huv | huv | huv
    · have g1 : StableOn l C2 fun κ (_ : X) => decide (v - u ≤ κ * 1) :=
        stableOn_le (.const (v - u)) (.const 1) fun κ _ h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.2)
      have g2 : StableOn l C2 fun κ x => decide (v - u ≤ κ * (T κ x * sMinOn u v (M κ x))) :=
        stableOn_le (.const (v - u)) ((hT.mono s2).map₂ ((hM.t.mono s2).map_continuous (continuous_sMinOn u v)) continuous_mul)
          fun κ _ h => (sub_pos.2 huv).ne' (tendsto_nhds_unique tendsto_const_nhds h.1)
      refine ((g1.prodMk g2).map fun p => p.1 && p.2).congr fun κ hκ => (hiff κ hκ).mono fun x hx => ?_
      rw [← Bool.decide_and]
      exact decide_eq_decide.2 (hx u v huv.le).symm
    · subst huv
      refine stable_of_eq true fun κ hκ => ?_
      obtain ⟨c, hc, hc'⟩ := hT0 κ (h2 hκ)
      filter_upwards [hiff κ hκ, hc'] with x hx q
      have hκ0 : 0 < κ := hC (s2 hκ)
      refine decide_eq_true ((hx u u le_rfl).2 ?_)
      rw [sub_self, mul_one]
      exact ⟨hκ0.le, mul_nonneg hκ0.le (mul_nonneg (hc.le.trans q) (Real.sInf_nonneg (by
        rintro _ ⟨E, -, rfl⟩; exact sMin_nonneg _)))⟩
    · refine stable_of_eq true fun κ hκ => ?_
      obtain ⟨c, hc, hc'⟩ := hT0 κ (h2 hκ)
      filter_upwards [hc'] with x q
      have hκ0 : 0 < κ := hC (s2 hκ)
      refine decide_eq_true ⟨by linarith, 0, le_rfl, ?_, fun E hE => absurd (hE.1.trans hE.2) (not_le.2 huv)⟩
      rw [mul_zero]; exact mul_nonneg hκ0.le (hc.le.trans q)
  -- the level
  have hlev : StableOn l C2 fun κ x => GridCells.glev (P κ x) a b := by
    refine (StableOn.leastD (p := fun m κ x => decide (∀ k < 2 ^ m, P κ x (GridCells.pt a b m k) (GridCells.pt a b m (k + 1))))
      (fun m => ?_) fun κ hκ => ?_).congr fun κ _ => Eventually.of_forall fun x => ?_
    · refine ((StableOn.pi fun k : Fin (2 ^ m) => hst (GridCells.pt a b m k) (GridCells.pt a b m (k + 1))).map
        fun f => decide (∀ k, f k = true)).congr fun κ _ => Eventually.of_forall fun x => decide_eq_decide.2 ?_
      simp only [decide_eq_true_eq]
      exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩
    · obtain ⟨c, hc, hc'⟩ := hT0 κ (h2 hκ)
      obtain ⟨M₀, hM₀⟩ := hlim κ hκ
      obtain ⟨c', hc0, hb'⟩ := hb κ hκ
      have hκ0 : 0 < κ := hC (s2 hκ)
      have hs : 0 < sMinOn a b M₀ := sMinOn_pos hab.le fun E => (IsBox.of_tendsto hc0 hM₀ hb').isUnit hc0 E
      have hs1 := ((continuous_sMinOn a b).tendsto M₀).comp hM₀
      set g := min κ (κ * (c * (sMinOn a b M₀ / 2))) with hg
      have hg0 : 0 < g := lt_min hκ0 (by positivity)
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((b - a) / g) (one_lt_two : (1 : ℝ) < 2)
      have hstep : (b - a) / 2 ^ m ≤ g := by
        rw [div_lt_iff₀ hg0] at hm; rw [div_le_iff₀ (by positivity)]; linarith
      refine ⟨m, ?_⟩
      filter_upwards [hc', hiff κ hκ, hs1.eventually_const_lt (half_lt_self hs)] with x q1 q2 q3
      refine decide_eq_true fun k hk => ?_
      have hk1 := GridCells.pt_mono hab.le m (Nat.le_succ k)
      have h5 : GridCells.pt a b m (k + 1) - GridCells.pt a b m k ≤ g := by rw [GridCells.pt_succ]; linarith
      refine (q2 _ _ hk1).2 ⟨by rw [mul_one]; exact h5.trans (min_le_left _ _), h5.trans ((min_le_right _ _).trans ?_)⟩
      have h6 : sMinOn a b (M κ x) ≤ sMinOn (GridCells.pt a b m k) (GridCells.pt a b m (k + 1)) (M κ x) :=
        sMinOn_anti ((GridCells.pt_zero a b m).symm.le.trans (GridCells.pt_mono hab.le m (Nat.zero_le k)))
          ((GridCells.pt_mono hab.le m hk).trans (GridCells.pt_top a b m).le) hk1
      have h7 : sMinOn a b M₀ / 2 ≤ sMinOn (GridCells.pt a b m k) (GridCells.pt a b m (k + 1)) (M κ x) := (le_of_lt q3).trans h6
      exact mul_le_mul_of_nonneg_left (mul_le_mul q1 h7 (by positivity) (hc.le.trans q1)) hκ0.le
    · unfold PrefixTree.leastD GridCells.glev GridCells.lev
      simp only [decide_eq_true_eq]
      by_cases h : ∃ m, ∀ k < 2 ^ m, P κ x (GridCells.pt a b m k) (GridCells.pt a b m (k + 1))
      · rw [dite_eq_left h, dite_eq_left h]; convert rfl
      · rw [dite_eq_right h, dite_eq_right h]
  refine (loc_fix _).cases hlev fun m C3 h3 hm => ?_
  have hcut : StableOn l C3 fun κ x (p : Fin (2 ^ m) × Fin (2 ^ m + 1)) =>
      decide (P κ x (GridCells.pt a b m p.1) (GridCells.pt a b m p.2)) := StableOn.pi fun p => (hst _ _).mono h3
  refine (hcut.fix.map fun T i => gcellC m a b T i).congr fun κ hκ => (hm κ hκ).mono fun x q => ?_
  funext i
  have hinj := (GridCells.pt_strictMono hab m).injective
  have h5 : ∀ i, GridCells.gcut (P κ x) a b i = PrefixLemma.gidx (fun u v => ∃ p : Fin (2 ^ m) × Fin (2 ^ m + 1),
      decide (P κ x (GridCells.pt a b m p.1) (GridCells.pt a b m p.2)) = true ∧ u = GridCells.pt a b m p.1 ∧
        v = GridCells.pt a b m p.2) (GridCells.pt a b m) (2 ^ m) i := fun i => by
    unfold GridCells.gcut
    rw [q]
    refine gidx_congr (fun i hi j hj => ?_) i
    constructor
    · exact fun h => ⟨(⟨i, hi⟩, ⟨j, Nat.lt_succ_iff.2 hj⟩), decide_eq_true h, rfl, rfl⟩
    · rintro ⟨p, h6, h7, h8⟩
      rw [h7, h8]; exact of_decide_eq_true h6
  unfold gcellC GridCells.gcell
  rw [h5, h5, q]

/-! ## The tables of a context -/

omit [∀ κ, NeBot (l κ)] in
/-- The box operator of a state. -/
lemma boxM_y (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x)) (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) :
    BoxM l C fun κ x => Mc (e κ x) (r κ x).yCur :=
  ⟨tame_Mc hc h.y, hw.imp fun κ hκ hw => by
    obtain ⟨c, h0, h1⟩ := hc.cD κ hκ
    exact ⟨c, h0, by filter_upwards [hw, h1] with x q1 q2; exact (q1.isBox (e κ x) 0).mono q2⟩⟩

omit [∀ κ, NeBot (l κ)] in
/-- The box operator of a state with the core installed. -/
lemma boxM_sharp (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) : BoxM l C fun κ x => Mc (e κ x) ((ctx κ x).ySharpOf (r κ x).yCur) :=
  ⟨tame_Mc hc (TameOn.pi fun i => by
      refine (TameOn.ite (hc.B.map fun f => f i) (((hc.yc i).map_continuous Complex.continuous_ofReal).mono fun _ h => h.1)
        ((h.y.map_continuous (continuous_apply i)).mono fun _ h => h.1)).congr fun κ _ => Eventually.of_forall fun x => ?_
      exact if_congr (by simp [tabC]) rfl rfl),
    hw.imp fun κ hκ hw => by
      obtain ⟨c, h0, h1⟩ := hc.cD κ hκ
      exact ⟨c, h0, by filter_upwards [hw, h1] with x q1 q2; exact (q1.isBox_sharp (e κ x) 0).mono q2⟩⟩

omit [∀ κ, NeBot (l κ)] in
/-- The box operator of the start. -/
lemma boxM_entry (hc : TCtx l C ctx e a₀ b₀) : BoxM l C fun κ x => Mc (e κ x) (ctx κ x).D.inp.y0 :=
  ⟨tame_Mc hc (TameOn.pi hc.y0), .of_forall fun κ hκ => by
    obtain ⟨c, h0, h1⟩ := hc.cD κ hκ
    exact ⟨c, h0, h1.mono fun x q2 => (isBox_entry (ctx κ x) (e κ x) 0).mono q2⟩⟩

/-- **Children of a state.** -/
theorem fix_child (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) {α : ℝ → X → ℝ} (hα : TameOn l C α)
    (hα0 : CE C fun κ => ∃ c > 0, ∀ᶠ x in l κ, c ≤ α κ x) :
    Fix l C fun κ x => tabN ((ctx κ x).childSubdivAt (r κ x).T_ext (r κ x).yCur (r κ x).cellLo (r κ x).cellHi (α κ x)) := by
  refine (loc_fix _).casesF h.cell fun v C1 h1 hv => ?_
  by_cases hne : ∃ κ ∈ C1, True
  swap
  · exact ⟨∅, ∅, countable_empty, countable_empty, fun κ hκ => absurd ⟨κ, hκ, trivial⟩ hne⟩
  obtain ⟨κ₀, hκ₀, -⟩ := hne
  have hn : Nonempty n := by
    obtain ⟨x, -⟩ := (hv κ₀ hκ₀).exists
    exact nonempty_chart (e κ₀ x)
  refine (fix_childTab ((boxM_sharp hc h hw).mono h1) hn (h1.trans hc.sub) v.1 v.2.1 (hα.mono h1) (hα0.mono h1)
    (hc.Mc.mono h1)).congr fun κ hκ => ?_
  filter_upwards [hv κ hκ, hc.fac κ (h1 hκ)] with x q1 q2
  have q3 : (r κ x).cellLo = v.1 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.1) q1
  have q4 : (r κ x).cellHi = v.2.1 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) q1
  funext i
  unfold tabN HeatExecCtx.childSubdivAt childTab childLev ChildBad
  rw [q3, q4, q2]
  simp only [opNorm_Mc (e κ x)]
  by_cases hi : i < (ctx κ x).M_child
  · rw [ite_eq_left hi, dite_eq_left hi]
  · rw [ite_eq_right hi, dite_eq_right hi]

/-- **Initial cells.** -/
theorem fix_init (hc : TCtx l C ctx e a₀ b₀) : Fix l C fun κ x (i : ℕ) => GridCells.gcell (InitOK (ctx κ x).D) a₀ b₀ i := by
  by_cases hne : ∃ κ ∈ C, True
  swap
  · exact ⟨∅, ∅, countable_empty, countable_empty, fun κ hκ => absurd ⟨κ, hκ, trivial⟩ hne⟩
  obtain ⟨κ₀, hκ₀, -⟩ := hne
  obtain ⟨x, q1, q2⟩ := ((hc.lo κ₀ hκ₀).and (hc.hi κ₀ hκ₀)).exists
  have hab : a₀ < b₀ := by rw [← q1, ← q2]; exact (ctx κ₀ x).D.hE_lt
  refine (fix_initTab (boxM_entry hc) (nonempty_chart (e κ₀ x)) hc.sub hab (hc.t.map_continuous (continuous_pow 5900))
    (.of_forall fun κ hκ => ?_)).congr fun κ hκ => (hc.fac κ hκ).mono fun x q => ?_
  · obtain ⟨c, h0, h1⟩ := hc.t0 κ hκ
    exact ⟨c ^ 5900, pow_pos h0 _, h1.mono fun x hx => pow_le_pow_left₀ h0.le hx _⟩
  · unfold InitOK
    simp only [q, opNorm_Mc (e κ x)]

end Family

end

end Anderson3D.PrefixLim
