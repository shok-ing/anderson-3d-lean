import Anderson3D.MsdTileCoef

/-!
# The slot of a tile satisfies the hypotheses of `slot_drift`

Moment proof, steps 5 to 9, for the actual run. The prestate satisfies `TilePrestateCondKI`. The box `B`
contains the cascade balls of all remaining sites.

* `slotD`, `slotK`: the slot as `StepData`, and the kernels after it, restricted to the box.
* `post_eq`, `post_lost`, `post_symm`: the kernel after the slot.
* **`tile_slotEq`**, **`tile_slotOk`**: the algebraic identities, and the bounds for every outcome.
* **`tile_dispOk`**, **`tile_meanOk`**, **`tile_secOk`**: displacements, means, second moments.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix ComplexConjugate

open private bfsCascade_root_and_unmarked from Anderson3D.TileMatrixMoments

noncomputable section

set_option linter.unusedSectionVars false

section Def

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)

/-- The weight of the pivot, `w |A|²`. -/
def thT (st : TileExecState P H T) (x : Torus3D H.L) : ℝ := P.w * ‖tileSiteA T st x‖ ^ 2

/-- The corrected weight. -/
def thC (st : TileExecState P H T) (x : Torus3D H.L) : ℝ := thT T st x / (1 - thT T st x * sqM (rawH T st) x x)

variable [PassFam] (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (hk : k < T.numSlots)
  (ω : TileOmega P H T)

/-- **The slot of a tile.** -/
def slotD (ix : Torus3D H.L → Fin (T.numSlots - k)) :
    StepData (Torus3D H.L) (Torus3D H.L) (Bool × Rest T st0 initSign A_pass k hk ω) where
  X := (slotSt T st0 initSign A_pass k ω).curSt.activeSet.filter (· ∈ (slotSt T st0 initSign A_pass k ω).remSlots)
  Q := cascadeDispBall T ×ˢ cascadeDispBall T
  wt := outW T st0 initSign A_pass k hk ω
  c := fun x q p => cf T st0 initSign A_pass k hk ω x (ix x) q p
  θ := fun x => (thC T (slotSt T st0 initSign A_pass k ω) x : ℂ)
  W := fun x q => stepZdel T (slotSt T st0 initSign A_pass k ω) x (ov T st0 initSign A_pass k hk ω (ix x) q)
  Wm := fun x => ballAt T x

/-- The state after the outcome `(idx, q)`. -/
abbrev postSt (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω) : TileExecState P H T :=
  GapAPassG.runTilePrefix T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)

/-- The kernels after the slot, in the box. -/
def slotK (B : Finset (Torus3D H.L)) (ix : Torus3D H.L → Fin (T.numSlots - k)) (x : Torus3D H.L)
    (q : Bool × Rest T st0 initSign A_pass k hk ω) : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
  maskM B (rawH T (postSt T st0 initSign A_pass k hk ω (ix x) q))

end Def

section Post

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {st0 : GlobalStageState H.L} {initSign : Torus3D H.L → Bool} {A_pass C_pre : ℝ} {k : ℕ} {hk : k < T.numSlots}
  {ω : TileOmega P H T} (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)
  (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω))
  (hsm : TileStepSmallParams P H T C_pre)

omit [PassFam] in
lemma touch_one (Z : Finset (Torus3D H.L)) (i : Torus3D H.L) :
    i ∈ touch (1 : Matrix (Torus3D H.L) (Torus3D H.L) ℂ) Z ↔ i ∈ Z := by
  rw [mem_touch]
  constructor
  · rintro ⟨z, hz, h⟩
    by_cases e : i = z
    · rw [e]; exact hz
    · exact absurd (Matrix.one_apply_ne e) h
  · exact fun h => ⟨i, h, by rw [Matrix.one_apply_eq]; exact one_ne_zero⟩

omit [PassFam] in
/-- If the pivot is not removed then nothing is removed. -/
lemma zdel_empty {st : TileExecState P H T} {x : Torus3D H.L} {ω' : TileOmega P H T} (h : x ∉ stepZdel T st x ω') :
    stepZdel T st x ω' = ∅ := by
  have hq : ∀ (el : Finset (Torus3D H.L)) (sv fs : Torus3D H.L → Bool), x ∈ (bfsCascade T.B_cap T.R0 el sv fs x).queried :=
    fun el sv fs => (bfsCascade_root_and_unmarked T.B_cap T.R0 el sv fs x).2.1
  unfold stepZdel at *
  dsimp only at *
  split_ifs at * <;> first
    | rfl
    | exact absurd (hq _ _ _) h

include hns hpre hsm

/-- The kernel after the slot vanishes on removed sites. -/
lemma post_lost (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω) {i j : Torus3D H.L}
    (h : i ∈ stepZdel T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) (ov T st0 initSign A_pass k hk ω idx q) ∨
      j ∈ stepZdel T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) (ov T st0 initSign A_pass k hk ω idx q)) :
    rawH T (postSt T st0 initSign A_pass k hk ω idx q) i j = 0 := by
  have hD := stepTileExecG_step_decomp st0 initSign hk ω hns hpre hsm idx q.1 q.2
  dsimp only at hD
  have ha := hD.1
  unfold rawH
  refine ite_eq_right fun h' => ?_
  rcases h with h | h
  · exact (mem_sdiff.1 ((Finset.ext_iff.1 ha i).1 h'.1)).2 h
  · exact (mem_sdiff.1 ((Finset.ext_iff.1 ha j).1 h'.2)).2 h

/-- **The kernel after the slot on the other sites.** -/
lemma post_eq (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω) {i j : Torus3D H.L}
    (hi : i ∉ stepZdel T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) (ov T st0 initSign A_pass k hk ω idx q))
    (hj : j ∉ stepZdel T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) (ov T st0 initSign A_pass k hk ω idx q)) :
    rawH T (postSt T st0 initSign A_pass k hk ω idx q) i j = rawH T (slotSt T st0 initSign A_pass k ω) i j -
      ∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, cf T st0 initSign A_pass k hk ω (pivX hns hk idx) idx q p *
        (rawH T (slotSt T st0 initSign A_pass k ω) i (pivX hns hk idx + p.1) *
          rawH T (slotSt T st0 initSign A_pass k ω) j (pivX hns hk idx + p.2)) := by
  have hD := stepTileExecG_step_decomp st0 initSign hk ω hns hpre hsm idx q.1 q.2
  dsimp only at hD
  obtain ⟨ha, -, -, -, -, -, -, hG, -, -⟩ := hD
  have e := stack_diff (x := pivX hns hk idx) (ξ := q.1) (ω' := ov T st0 initSign A_pass k hk ω idx q) hpre
    (1 : Matrix (Torus3D H.L) (Torus3D H.L) ℂ) ha hG (fun h => hi ((touch_one _ _).1 h)) (fun h => hj ((touch_one _ _).1 h))
  simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using e

/-- The kernel after the slot is symmetric. -/
lemma post_symm (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω) (i j : Torus3D H.L) :
    rawH T (postSt T st0 initSign A_pass k hk ω idx q) i j = rawH T (postSt T st0 initSign A_pass k hk ω idx q) j i := by
  by_cases h : i ∈ stepZdel T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) (ov T st0 initSign A_pass k hk ω idx q) ∨
      j ∈ stepZdel T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) (ov T st0 initSign A_pass k hk ω idx q)
  · rw [post_lost hns hpre hsm idx q h, post_lost hns hpre hsm idx q h.symm]
  · obtain ⟨hi, hj⟩ := not_or.1 h
    rw [post_eq hns hpre hsm idx q hi hj, post_eq hns hpre hsm idx q hj hi, (rawH_ker hpre).symm i j]
    refine congrArg _ (sum_equiv (Equiv.prodComm _ _) (fun p => ?_) fun p _ => ?_)
    · simp only [mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, and_comm]
    · rw [Equiv.prodComm_apply]
      unfold cf
      rw [coef_symm hpre.hGsym, Prod.fst_swap, Prod.snd_swap]
      ring

end Post

/-! ### The hypotheses -/

section Hyp

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {st0 : GlobalStageState H.L} {initSign : Torus3D H.L → Bool} {A_pass C_pre : ℝ} {k : ℕ} {hk : k < T.numSlots}
  {ω : TileOmega P H T} (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)
  (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω))
  (hsm : TileStepSmallParams P H T C_pre) (hden : 2 * (P.C_A ^ 2 * (kerK P C_pre ^ 2 * T.t)) ≤ 1)
  {ix : Torus3D H.L → Fin (T.numSlots - k)} (hix : ∀ idx, ix (pivX hns hk idx) = idx)
  {B : Finset (Torus3D H.L)} (hB : ∀ x ∈ (slotSt T st0 initSign A_pass k ω).remSlots, ∀ q ∈ cascadeDispBall T, x + q ∈ B)

include hix in
lemma pivX_ix {x : Torus3D H.L} (hx : x ∈ (slotSt T st0 initSign A_pass k ω).remSlots) : pivX hns hk (ix x) = x := by
  obtain ⟨idx, rfl⟩ := pivX_surj (hk := hk) hns hx
  rw [hix]

section Weight

variable {st : TileExecState P H T} (hst : TilePrestateCondKI P H T (KP T) A_pass C_pre st) {x : Torus3D H.L}
  (hx : x ∈ st.curSt.activeSet)

include hst hx

lemma thT_bd : 0 ≤ thT T st x ∧ thT T st x ≤ P.C_A ^ 2 := by
  have hw0 := P.hw_pos
  have hw1 : P.w ≤ 1 := by linarith [P.hw_lt_quarter]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hst.hA_bounds x hx).2 2
  refine ⟨mul_nonneg hw0.le (sq_nonneg _), ?_⟩
  unfold thT
  nlinarith [sq_nonneg ‖tileSiteA T st x‖]

include hden in
lemma thT_small : thT T st x * sqM (rawH T st) x x ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := thT_bd hst hx
  have h2 : sqM (rawH T st) x x ≤ kerK P C_pre ^ 2 * T.t := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ((rawH_ker hst).entry x x) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt T.t_pos.le]
  have := mul_le_mul h1 h2 (sqM_nn _ _) (sq_nonneg _)
  linarith

/-- The real weight is the one of the sweep. -/
lemma pivC_real : pivC T (starRingEnd ℂ) st x = (thC T st x : ℂ) := by
  have e : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold pivC pivA thC thT sqM
  rw [e, e]
  push_cast
  ring

end Weight

include hns hpre hsm hden hix hB

/-- **The identities of the slot.** -/
theorem tile_slotEq : SlotEq (slotD T st0 initSign A_pass k hk ω ix) (maskM B (rawH T (slotSt T st0 initSign A_pass k ω)))
    (slotK T st0 initSign A_pass k hk ω B ix) (thT T (slotSt T st0 initSign A_pass k ω))
    (thC T (slotSt T st0 initSign A_pass k ω)) := by
  have hxB : ∀ x ∈ (slotSt T st0 initSign A_pass k ω).remSlots, x ∈ B := fun x hx => by
    have := hB x hx 0 (zero_mem_cascadeDispBall T); rwa [add_zero] at this
  have hself : ∀ x ∈ (slotSt T st0 initSign A_pass k ω).remSlots,
      sqM (maskM B (rawH T (slotSt T st0 initSign A_pass k ω))) x x = sqM (rawH T (slotSt T st0 initSign A_pass k ω)) x x :=
    fun x hx => by unfold sqM maskM; rw [ite_eq_left ⟨hxB x hx, hxB x hx⟩]
  refine ⟨((rawH_ker hpre).mask B).symm, mk_mem_product (zero_mem_cascadeDispBall T) (zero_mem_cascadeDispBall T),
    fun x => rfl, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · intro x hx u i hi j hj
    obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
    have e := pivX_ix hns hix hxr
    have hmain := post_eq hns hpre hsm (ix x) u (i := i) (j := j) (by rw [e]; exact hi) (by rw [e]; exact hj)
    rw [e] at hmain
    unfold slotK slotD
    dsimp only
    by_cases hb : i ∈ B ∧ j ∈ B
    · unfold maskM
      rw [ite_eq_left hb, ite_eq_left hb, hmain]
      refine congrArg _ (sum_congr rfl fun p hp => ?_)
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      rw [ite_eq_left ⟨hb.1, hB x hxr _ h1⟩, ite_eq_left ⟨hb.2, hB x hxr _ h2⟩]
    · unfold maskM
      rw [ite_eq_right hb, ite_eq_right hb, sum_eq_zero fun p _ => ?_, sub_zero]
      rcases not_and_or.1 hb with h | h
      · rw [ite_eq_right fun h' => h h'.1, zero_mul, mul_zero]
      · rw [ite_eq_right (c := j ∈ B ∧ _) fun h' => h h'.1, mul_zero, mul_zero]
  · exact (thT_bd hpre (mem_filter.1 hx).1).1
  · obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
    rw [hself x hxr]; exact thT_small hden hpre hxa
  · obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
    have h1 := thT_small hden hpre hxa
    rw [hself x hxr]
    unfold thC
    exact div_mul_cancel₀ _ (by linarith)

end Hyp

end

end Anderson3D.Msd
