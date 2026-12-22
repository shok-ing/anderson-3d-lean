import Anderson3D.AugSweepCoef

/-!
# The augmented sweep, part 9: the hypotheses `Ok` at a tile state

`tileData` is the slot of a first trial, seen from a prestate which satisfies
`TilePrestateCondKI`: the pivot runs through the remaining active sites, the outcome is a fair sign and the unread
coordinates. `θ` is the corrected pivot weight `θ₀ / (1 - θ₀ M_xx)`, `θ₀ = w A κ(A)`. A slot loses the bit of the pivot
and all stacked indices which touch a removed site.

* `tile_ok`: `StepData.Ok` with explicit constants.
* `tile_e1_sum`, `tile_e2_sum`: the sums of the means over the displacements.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

section Geometry

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sites which a cascade at `x` can reach. -/
def ballAt (T : TileConfig P H s l) (x : Torus3D H.L) : Finset (Torus3D H.L) :=
  Finset.univ.filter fun z => ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0

open Classical in
/-- The stacked indices which touch `Z`. -/
def touch {Ω : Type*} (U : Matrix ι Ω ℂ) (Z : Finset Ω) : Finset ι := Finset.univ.filter fun i => ∃ z ∈ Z, U i z ≠ 0

omit [DecidableEq ι] in
lemma mem_touch {Ω : Type*} {U : Matrix ι Ω ℂ} {Z : Finset Ω} {i : ι} : i ∈ touch U Z ↔ ∃ z ∈ Z, U i z ≠ 0 := by
  classical
  unfold touch; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma card_ballAt (T : TileConfig P H s l) (x : Torus3D H.L) : (ballAt T x).card ≤ ballN T :=
  card_torusLinfBall_le H.L x ((T.B_cap + 1) * T.R0)

lemma ballN_pos (T : TileConfig P H s l) : 1 ≤ ballN T := Nat.one_le_pow _ _ (by omega)

lemma stepZdel_sub (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (ω' : TileOmega P H T) : stepZdel T st x ω' ⊆ ballAt T x := by
  intro z hz
  unfold stepZdel at hz
  split_ifs at hz with h1 h2
  · exact absurd hz (Finset.notMem_empty _)
  · dsimp only at hz
    split_ifs at hz with h3
    · exact absurd hz (Finset.notMem_empty _)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge) _ _ _ x).2.1 z hz⟩
  · exact absurd hz (Finset.notMem_empty _)

lemma card_touch {Ω : Type*} {U : Matrix ι Ω ℂ} {n₀ : ℕ}
    (hn : ∀ z, (Finset.univ.filter fun i => U i z ≠ 0).card ≤ n₀) (Z : Finset Ω) : (touch U Z).card ≤ Z.card * n₀ := by
  classical
  have h1 : touch U Z ⊆ Z.biUnion fun z => Finset.univ.filter fun i => U i z ≠ 0 := fun i hi => by
    obtain ⟨z, hz, h2⟩ := mem_touch.1 hi
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
  exact (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => hn z)

lemma card_touch_mult (T : TileConfig P H s l) {U : Matrix ι (Torus3D H.L) ℂ} {n₀ : ℕ} (i : ι)
    (hn : (Finset.univ.filter fun z => U i z ≠ 0).card ≤ n₀) (X : Finset (Torus3D H.L)) :
    (X.filter fun x => i ∈ touch U (ballAt T x)).card ≤ n₀ * ballN T := by
  classical
  have h1 : (X.filter fun x => i ∈ touch U (ballAt T x)) ⊆
      (Finset.univ.filter fun z => U i z ≠ 0).biUnion fun z => ballAt T z := fun x hx => by
    obtain ⟨z, hz, h2⟩ := mem_touch.1 (Finset.mem_filter.1 hx).2
    refine Finset.mem_biUnion.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [torusLinfDist_symm]; exact (Finset.mem_filter.1 hz).2
  exact ((Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => card_ballAt T z)).trans
    (Nat.mul_le_mul_right _ hn)

end Geometry

section Tile

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
  (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (hk : k < T.numSlots)
  (ω : TileOmega P H T) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight `w A κ(A)`. -/
def pivA (κ : ℂ →+* ℂ) (st : TileExecState P H T) (x : Torus3D H.L) : ℂ :=
  (P.w : ℂ) * (tileSiteA T st x * κ (tileSiteA T st x))

/-- The corrected weight. -/
def pivC (κ : ℂ →+* ℂ) (st : TileExecState P H T) (x : Torus3D H.L) : ℂ :=
  pivA T κ st x / (1 - pivA T κ st x * (rawH T st x x * κ (rawH T st x x)))

/-- **The slot of a tile.** `ix x` is the number of the remaining slot which carries `x`, `bit x` the index of the bit
row of `x`. -/
def tileData (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι)
    (ix : Torus3D H.L → Fin (T.numSlots - k)) :
    StepData ι (Torus3D H.L) (Bool × Rest T st0 initSign A_pass k hk ω) where
  X := (slotSt T st0 initSign A_pass k ω).curSt.activeSet.filter (· ∈ (slotSt T st0 initSign A_pass k ω).remSlots)
  Q := cascadeDispBall T ×ˢ cascadeDispBall T
  wt := outW T st0 initSign A_pass k hk ω
  c := fun x q p => cf T st0 initSign A_pass k hk ω x (ix x) q p
  θ := pivC T κ (slotSt T st0 initSign A_pass k ω)
  W := fun x q => insert (bit x)
    (touch U (stepZdel T (slotSt T st0 initSign A_pass k ω) x (ov T st0 initSign A_pass k hk ω (ix x) q)))
  Wm := fun x => touch U (ballAt T x)

/-- Error of the corrected weight. -/
def pivE (P : ScaleParams) (C_pre : ℝ) : ℝ := 2 * P.C_A ^ 4 * kerK P C_pre ^ 2

/-- Bound of the second moments. -/
def okS (T : TileConfig P H s l) (C_pre : ℝ) : ℝ :=
  1 + 4 * P.C_A ^ 2 + 2 * (P.C_A ^ 2 * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar))

/-- Bound of the means. -/
def okE1 (T : TileConfig P H s l) (C_pre : ℝ) (p : Torus3D H.L × Torus3D H.L) : ℝ :=
  (if p = 0 then P.C_A * slotGammaMeanConst C_pre P.C_r P.c_A * (C_pre + 1) * T.t ^ (1 / 2 + Freedman.aStarPar) else 0) +
    P.C_A * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)

/-- Bound of the second means. -/
def okE2 (T : TileConfig P H s l) (C_pre : ℝ) (p r : Torus3D H.L × Torus3D H.L) : ℝ :=
  (if p = 0 ∧ r = 0 then P.C_A ^ 2 * slotGammaSecConst C_pre P.C_r P.c_A * (C_pre + 1) * T.t ^ Freedman.aStarPar +
    pivE P C_pre * T.t else 0) +
    2 * P.C_A ^ 2 * dispC P C_pre * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ ((1 / 2 : ℝ) - 4 * Freedman.aPar)

variable {T st0 initSign A_pass k hk ω}

section Pivot

variable {C_pre : ℝ} {st : TileExecState P H T} (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre st)
  {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖) (hden : 2 * (P.C_A ^ 2 * (kerK P C_pre ^ 2 * T.t)) ≤ 1)
  {x : Torus3D H.L} (hx_act : x ∈ st.curSt.activeSet)

include hpre iso hx_act

lemma pivA_norm : ‖pivA T κ st x‖ ≤ P.C_A ^ 2 := by
  have hw0 := P.hw_pos
  have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
  have hA := (hpre.hA_bounds x hx_act).2
  unfold pivA
  rw [norm_mul, norm_mul, iso, Complex.norm_of_nonneg hw0.le, sq]
  calc _ ≤ 1 * (P.C_A * P.C_A) := mul_le_mul hw1 (mul_le_mul hA hA (norm_nonneg _) ((norm_nonneg _).trans hA))
        (by positivity) zero_le_one
    _ = _ := one_mul _

lemma pivM_norm : ‖pivA T κ st x * (rawH T st x x * κ (rawH T st x x))‖ ≤ P.C_A ^ 2 * (kerK P C_pre ^ 2 * T.t) := by
  have hent := (rawH_ker hpre).entry x x
  have h0 := (rawH_ker hpre).a0
  rw [norm_mul]
  refine mul_le_mul (pivA_norm hpre iso hx_act) ?_ (norm_nonneg _) (sq_nonneg _)
  rw [norm_mul, iso]
  calc _ ≤ (kerK P C_pre * Real.sqrt T.t) * (kerK P C_pre * Real.sqrt T.t) :=
        mul_le_mul hent hent (norm_nonneg _) h0
    _ = kerK P C_pre ^ 2 * (Real.sqrt T.t * Real.sqrt T.t) := by ring
    _ = _ := by rw [Real.mul_self_sqrt T.t_pos.le]

include hden

lemma pivDen : (1 / 2 : ℝ) ≤ ‖1 - pivA T κ st x * (rawH T st x x * κ (rawH T st x x))‖ := by
  have h1 := pivM_norm hpre iso hx_act
  have h2 := norm_sub_norm_le (1 : ℂ) (pivA T κ st x * (rawH T st x x * κ (rawH T st x x)))
  rw [norm_one] at h2
  linarith

lemma pivC_norm : ‖pivC T κ st x‖ ≤ 2 * P.C_A ^ 2 := by
  have h1 := pivDen hpre iso hden hx_act
  have h2 := pivA_norm hpre iso hx_act
  unfold pivC
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg P.C_A]

lemma pivC_sub : ‖pivC T κ st x - pivA T κ st x‖ ≤ pivE P C_pre * T.t := by
  have h1 := pivDen hpre iso hden hx_act
  have h2 := pivA_norm hpre iso hx_act
  have h3 := pivM_norm hpre iso hx_act
  have hne : 1 - pivA T κ st x * (rawH T st x x * κ (rawH T st x x)) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h1; linarith
  have h4 : pivC T κ st x - pivA T κ st x =
      pivA T κ st x * (pivA T κ st x * (rawH T st x x * κ (rawH T st x x))) /
        (1 - pivA T κ st x * (rawH T st x x * κ (rawH T st x x))) := by
    unfold pivC; rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
  rw [h4, norm_div, div_le_iff₀ (by linarith), norm_mul]
  have h5 := mul_le_mul h2 h3 (norm_nonneg _) (sq_nonneg _)
  have h6 : 0 ≤ pivE P C_pre * T.t := mul_nonneg (by unfold pivE; positivity) T.t_pos.le
  refine h5.trans ?_
  calc _ = pivE P C_pre * T.t * (1 / 2) := by unfold pivE; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h6

end Pivot

variable {C_pre : ℝ} (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)
  (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω))
  (hsm : TileStepSmallParams P H T C_pre)
  (hden : 2 * (P.C_A ^ 2 * (kerK P C_pre ^ 2 * T.t)) ≤ 1)

include hns hpre hsm hden

/-- **`Ok` at a tile state.** -/
theorem tile_ok {κ : ℂ →+* ℂ} (hκ : (∀ z, κ z = z) ∨ ∀ z, κ z = star z) {U : Matrix ι (Torus3D H.L) ℂ}
    {bit : Torus3D H.L → ι} (ix : Torus3D H.L → Fin (T.numSlots - k)) {n₀ : ℕ}
    (hbit : ∀ x, U (bit x) x ≠ 0) (hrow : ∀ i, (Finset.univ.filter fun z => U i z ≠ 0).card ≤ n₀)
    (hcol : ∀ z, (Finset.univ.filter fun i => U i z ≠ 0).card ≤ n₀) :
    (tileData T st0 initSign A_pass k hk ω κ U bit ix).Ok κ (P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ)))
      (okS T C_pre) (2 * P.C_A ^ 2) (n₀ * ballN T) (okE1 T C_pre) (okE2 T C_pre) := by
  have iso : ∀ z, ‖κ z‖ = ‖z‖ := fun z => by
    rcases hκ with h | h
    · rw [h]
    · rw [h, norm_star]
  have ht0 := T.t_pos
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hCA : 0 ≤ P.C_A := P.hcA_pos.le.trans P.hcA_le
  have hdC : 0 < dispC P C_pre := dispC_pos
  have hdK : 0 < dispK P C_pre := dispK_pos hpre
  have hG1 : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := zero_le_two.trans (le_max_left _ _)
  have hG2 : 0 ≤ slotGammaSecConst C_pre P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 24).trans (le_max_left _ _)
  have hpE : 0 ≤ pivE P C_pre := by unfold pivE; positivity
  have hmem : ∀ x ∈ (tileData T st0 initSign A_pass k hk ω κ U bit ix).X,
      x ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet ∧ x ∈ (slotSt T st0 initSign A_pass k ω).remSlots :=
    fun x hx => Finset.mem_filter.1 hx
  constructor
  · exact outW_nonneg
  · exact outW_sum
  · positivity
  · unfold okS
    have : 0 ≤ 4 * P.C_A ^ 2 + 2 * (P.C_A ^ 2 * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)) := by
      positivity
    linarith
  · positivity
  · exact fun x hx u p _ => coef_norm hpre hsm (hmem x hx).2 (hmem x hx).1 _ _ p
  · intro x hx p _
    refine (coef_sq hns hpre hsm (hmem x hx).2 (hmem x hx).1 (ix x) p).trans ?_
    unfold okS; linarith
  · exact fun x hx => pivC_norm hpre iso hden (hmem x hx).1
  · exact fun x hx p _ => coef_mean hns hpre hsm (hmem x hx).2 (hmem x hx).1 (ix x) p
  · intro x hx p _ r _
    have h1 := coef_mean2 (hk := hk) hns hpre hsm (hmem x hx).2 (hmem x hx).1 (ix x) hκ p r
    have h2 : ∑ u, ((tileData T st0 initSign A_pass k hk ω κ U bit ix).wt u : ℂ) *
        (tileData T st0 initSign A_pass k hk ω κ U bit ix).gq κ x u p r =
        (∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) *
          (cf T st0 initSign A_pass k hk ω x (ix x) q p * κ (cf T st0 initSign A_pass k hk ω x (ix x) q r)) -
          (if p = 0 ∧ r = 0 then pivA T κ (slotSt T st0 initSign A_pass k ω) x else 0)) -
        (if p = 0 ∧ r = 0 then pivC T κ (slotSt T st0 initSign A_pass k ω) x -
          pivA T κ (slotSt T st0 initSign A_pass k ω) x else 0) := by
      have h3 : ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, outW_sum, Complex.ofReal_one]
      have h4 : ∀ θ : ℂ, ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) *
          (cf T st0 initSign A_pass k hk ω x (ix x) q p * κ (cf T st0 initSign A_pass k hk ω x (ix x) q r) - θ) =
          ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) *
            (cf T st0 initSign A_pass k hk ω x (ix x) q p * κ (cf T st0 initSign A_pass k hk ω x (ix x) q r)) - θ :=
        fun θ => by simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h3, one_mul]
      refine (h4 (if p = 0 ∧ r = 0 then pivC T κ (slotSt T st0 initSign A_pass k ω) x else 0)).trans ?_
      split_ifs <;> ring
    rw [h2]
    refine (norm_sub_le _ _).trans ((add_le_add h1 (?_ : _ ≤ if p = 0 ∧ r = 0 then pivE P C_pre * T.t else 0)).trans_eq ?_)
    · split_ifs
      · exact pivC_sub hpre iso hden (hmem x hx).1
      · rw [norm_zero]
    · unfold okE2; split_ifs <;> ring
  · intro p; unfold okE1; split_ifs <;> positivity
  · intro p r; unfold okE2; split_ifs <;> positivity
  · intro x _ u i hi
    rcases Finset.mem_insert.1 hi with hi | hi
    · refine mem_touch.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hi ▸ hbit x⟩
      rw [torusLinfDist_self]; exact Nat.zero_le _
    · obtain ⟨z, hz, h1⟩ := mem_touch.1 hi
      exact mem_touch.2 ⟨z, stepZdel_sub T _ x _ hz, h1⟩
  · intro x _
    exact (card_touch hcol _).trans ((Nat.mul_le_mul_right _ (card_ballAt T x)).trans_eq (mul_comm _ _))
  · exact fun i => card_touch_mult T i (hrow i) _

end Tile

end

end Anderson3D.AugSweep
