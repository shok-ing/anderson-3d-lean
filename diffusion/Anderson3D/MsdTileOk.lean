import Anderson3D.MsdTile

/-!
# The bounds of the slot of a tile

Moment proof, steps 5 to 9, for the actual run.

* `tileC`: the constants. The gain `ε₀` is a multiple of `t^(β u)`, and `δ` is a multiple of `t^a`.
* `tile_piv`: the record in the row of a surviving pivot. **`tile_slotOk`**.
* **`tile_dispOk`**, **`tile_meanOk`**, **`tile_secOk`**.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

section Const

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)

/-- Constant of the record in the row of the pivot. -/
def pivD (P : ScaleParams) (C_pre : ℝ) : ℝ :=
  2 * (pvK P * kerK P C_pre) + (pvK P * kerK P C_pre) ^ 2 + 2 * P.C_A ^ 2 * kerK P C_pre ^ 2

/-- **The constants of a slot of a tile.** -/
def tileC (C_pre : ℝ) (B_cap : ℕ) (η lo up bm : ℝ) : SlotC where
  a := kerK P C_pre * Real.sqrt T.t
  R := kerK P C_pre
  W := kerK P C_pre * T.t ^ (1 + Freedman.deltaPar)
  O := kerK P C_pre / Real.sqrt T.t
  η := η
  lo := lo
  up := up
  bm := bm
  ε₀ := gainK P C_pre B_cap * T.t ^ (Freedman.betaPar * Freedman.uPar)
  δ := pivD P C_pre * T.t ^ Freedman.aPar
  θm := P.C_A ^ 2

/-- The bound `2 t^(1-2a)` of the probability of a removal. -/
def remP : ℝ := 2 * T.t ^ (1 - 2 * Freedman.aPar)

/-- The maximum of a coefficient. -/
def cmx (C_pre : ℝ) : ℝ := P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ))

/-- The second moment of a coefficient, main part. -/
def tileG (C_pre : ℝ) : ℝ :=
  2 * Real.sqrt (4 * P.C_A ^ 2 + 2 * (P.C_A ^ 2 * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar)))

/-- The second moment of a coefficient at a displacement other than zero. -/
def tileL (C_pre : ℝ) : ℝ := 2 * Real.sqrt (P.C_A ^ 2 * dispK P C_pre * (ballN T : ℝ) ^ 6 * T.t ^ (1 - 4 * Freedman.aPar))

end Const

section Hyp

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {st0 : GlobalStageState H.L} {initSign : Torus3D H.L → Bool} {A_pass C_pre : ℝ} {k : ℕ} {hk : k < T.numSlots}
  {ω : TileOmega P H T} (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)
  (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω))
  (hsm : TileStepSmallParams P H T C_pre) (hden : 2 * (P.C_A ^ 2 * (kerK P C_pre ^ 2 * T.t)) ≤ 1)
  {ix : Torus3D H.L → Fin (T.numSlots - k)} (hix : ∀ idx, ix (pivX hns hk idx) = idx)
  {B : Finset (Torus3D H.L)} (hB : ∀ x ∈ (slotSt T st0 initSign A_pass k ω).remSlots, ∀ q ∈ cascadeDispBall T, x + q ∈ B)

omit [PassFam] in
lemma pvK_nn : 0 ≤ pvK P :=
  mul_nonneg (P.hcA_pos.le.trans P.hcA_le) (le_trans (by norm_num) (le_max_left _ _))

include hpre

lemma kerK_pos : 0 < kerK P C_pre := by
  have h := kerK_parts hpre
  have hC := hpre.hC_ge1
  unfold kerK
  linarith

lemma pivD_nn : 0 ≤ pivD P C_pre := by
  have h1 := kerK_pos hpre
  have h2 := pvK_nn (P := P)
  unfold pivD; positivity

include hden in
/-- The corrected weight is at most twice the weight. -/
lemma thC_bd {x : Torus3D H.L} (hx : x ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet) :
    0 ≤ thC T (slotSt T st0 initSign A_pass k ω) x ∧ thC T (slotSt T st0 initSign A_pass k ω) x ≤ 2 * P.C_A ^ 2 := by
  obtain ⟨h0, h1⟩ := thT_bd hpre hx
  have h2 := thT_small hden hpre hx
  unfold thC
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

include hsm hden

/-- The record at a surviving pivot. -/
lemma rec_pivot {x : Torus3D H.L} (hx : x ∈ (slotD T st0 initSign A_pass k hk ω ix).X)
    {u : Bool × Rest T st0 initSign A_pass k hk ω} (hu : x ∉ (slotD T st0 initSign A_pass k hk ω ix).W x u)
    (h : Matrix (Torus3D H.L) (Torus3D H.L) ℂ) (i l : Torus3D H.L) :
    |recR (slotD T st0 initSign A_pass k hk ω ix) h x u i l| ≤
      2 * (pvK P * T.t ^ Freedman.aPar / Real.sqrt T.t) * (‖h i x‖ * ‖h l x‖ * ‖h i l‖) +
        ((pvK P * T.t ^ Freedman.aPar / Real.sqrt T.t) ^ 2 + 2 * P.C_A ^ 2) * (‖h i x‖ ^ 2 * ‖h l x‖ ^ 2) := by
  obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
  set S := slotD T st0 initSign A_pass k hk ω ix with hS
  have h0Q : (0 : Torus3D H.L × Torus3D H.L) ∈ S.Q := mk_mem_product (zero_mem_cascadeDispBall T) (zero_mem_cascadeDispBall T)
  have hWe : S.W x u = ∅ := zdel_empty hu
  have hc0 : ‖S.c x u 0‖ ≤ pvK P * T.t ^ Freedman.aPar / Real.sqrt T.t := coef_pivot hpre hsm hxr hxa hu
  have hcp : ∀ p, p ≠ 0 → S.c x u p = 0 := fun p hp => coef_off (by
    have : stepZdel T (slotSt T st0 initSign A_pass k ω) x (ov T st0 initSign A_pass k hk ω (ix x) u) = ∅ := hWe
    rw [this]; exact notMem_empty _) hp
  obtain ⟨t0, t1⟩ := thC_bd hpre hden hxa
  have hg0 : ‖gqR S x u 0 0‖ ≤ (pvK P * T.t ^ Freedman.aPar / Real.sqrt T.t) ^ 2 + 2 * P.C_A ^ 2 := by
    unfold gqR StepData.gq
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, RCLike.norm_conj, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hc0 2
    · rw [ite_eq_left ⟨rfl, rfl⟩]
      change ‖(thC T (slotSt T st0 initSign A_pass k ω) x : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg t0]; exact t1
  have hgp : ∀ p r, ¬(p = 0 ∧ r = 0) → gqR S x u p r = 0 := fun p r hpr => by
    unfold gqR StepData.gq
    rw [ite_eq_right hpr, sub_zero]
    rcases not_and_or.1 hpr with h | h
    · rw [hcp p h, zero_mul]
    · rw [hcp r h, map_zero, mul_zero]
  have e : recR S h x u i l = (fullR S h x u i l).re := by
    unfold recR; exact ite_eq_right (by rw [hWe]; simp)
  rw [e]
  refine (full_abs S h x u i l).trans (add_le_add ?_ ?_)
  · rw [sum_eq_single_of_mem (0 : Torus3D H.L × Torus3D H.L) h0Q fun p _ hp => by rw [hcp p hp, norm_zero, mul_zero, zero_mul]]
    unfold absL
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0 zero_le_two) (by positivity)
  · rw [sum_eq_single_of_mem (0 : Torus3D H.L × Torus3D H.L) h0Q fun p _ hp => sum_eq_zero fun r _ => by
        rw [hgp p r fun h => hp h.1, norm_zero, zero_mul],
      sum_eq_single_of_mem (0 : Torus3D H.L × Torus3D H.L) h0Q fun r _ hr => by rw [hgp 0 r fun h => hr h.2, norm_zero, zero_mul]]
    have e2 : absQ h 0 0 x i l = ‖h i x‖ ^ 2 * ‖h l x‖ ^ 2 := by
      unfold absQ; simp only [Prod.fst_zero, Prod.snd_zero, add_zero]; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right hg0 (by positivity)

/-- **The record in the row of a surviving pivot is small.** -/
lemma tile_piv {x : Torus3D H.L} (hx : x ∈ (slotD T st0 initSign A_pass k hk ω ix).X)
    {u : Bool × Rest T st0 initSign A_pass k hk ω} (hu : x ∉ (slotD T st0 initSign A_pass k hk ω ix).W x u)
    {h : Matrix (Torus3D H.L) (Torus3D H.L) ℂ} (hsy : ∀ i j, h i j = h j i) (hxx : ‖h x x‖ ≤ kerK P C_pre * Real.sqrt T.t)
    (i : Torus3D H.L) :
    |recR (slotD T st0 initSign A_pass k hk ω ix) h x u i x| ≤ pivD P C_pre * T.t ^ Freedman.aPar * sqM h i x ∧
      |recR (slotD T st0 initSign A_pass k hk ω ix) h x u x i| ≤ pivD P C_pre * T.t ^ Freedman.aPar * sqM h i x := by
  have ht0 := T.t_pos
  have hs0 : 0 < Real.sqrt T.t := Real.sqrt_pos.2 ht0
  have hK := kerK_pos hpre
  have hpv := pvK_nn (P := P)
  set τ := T.t ^ Freedman.aPar with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ht0 _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one ht0.le T.t_le_one (by unfold Freedman.aPar; norm_num)
  have htτ : T.t ≤ τ := by
    conv_lhs => rw [← Real.rpow_one T.t]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 T.t_le_one (by unfold Freedman.aPar; norm_num)
  set y := ‖h x x‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg _
  have key : ∀ m : ℝ, 0 ≤ m → 2 * (pvK P * τ / Real.sqrt T.t) * (m * y * m) +
      ((pvK P * τ / Real.sqrt T.t) ^ 2 + 2 * P.C_A ^ 2) * (m ^ 2 * y ^ 2) ≤ pivD P C_pre * τ * m ^ 2 := fun m hm => by
    have a1 : pvK P * τ / Real.sqrt T.t * y ≤ pvK P * kerK P C_pre * τ := by
      calc _ ≤ pvK P * τ / Real.sqrt T.t * (kerK P C_pre * Real.sqrt T.t) := mul_le_mul_of_nonneg_left hxx (by positivity)
        _ = _ := by field_simp
    have a2 : (pvK P * τ / Real.sqrt T.t) ^ 2 * y ^ 2 ≤ (pvK P * kerK P C_pre) ^ 2 * τ := by
      calc _ = (pvK P * τ / Real.sqrt T.t * y) ^ 2 := by ring
        _ ≤ (pvK P * kerK P C_pre * τ) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
        _ = (pvK P * kerK P C_pre) ^ 2 * (τ * τ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hτ0.le hτ1) (sq_nonneg _)
    have a3 : y ^ 2 ≤ kerK P C_pre ^ 2 * τ := by
      calc _ ≤ (kerK P C_pre * Real.sqrt T.t) ^ 2 := pow_le_pow_left₀ hy0 hxx 2
        _ = kerK P C_pre ^ 2 * T.t := by rw [mul_pow, Real.sq_sqrt ht0.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left htτ (sq_nonneg _)
    have a4 : 2 * P.C_A ^ 2 * y ^ 2 ≤ 2 * P.C_A ^ 2 * (kerK P C_pre ^ 2 * τ) := mul_le_mul_of_nonneg_left a3 (by positivity)
    calc _ = (2 * (pvK P * τ / Real.sqrt T.t * y) + (pvK P * τ / Real.sqrt T.t) ^ 2 * y ^ 2 + 2 * P.C_A ^ 2 * y ^ 2) * m ^ 2 := by
          ring
      _ ≤ (2 * (pvK P * kerK P C_pre * τ) + (pvK P * kerK P C_pre) ^ 2 * τ + 2 * P.C_A ^ 2 * (kerK P C_pre ^ 2 * τ)) * m ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by unfold pivD; ring
  have r1 := rec_pivot hpre hsm hden hx hu h i x
  have r2 := rec_pivot hpre hsm hden hx hu h x i
  rw [hsy x i] at r2
  refine ⟨r1.trans (key ‖h i x‖ (norm_nonneg _)), le_trans (r2.trans (le_of_eq ?_)) (key ‖h i x‖ (norm_nonneg _))⟩
  ring

include hns hix hB

/-- **The hypotheses for every outcome.** The weights `b`, `v` and the contraction are arguments. -/
theorem tile_slotOk {B_cap : ℕ} (hBc : T.B_cap ≤ B_cap) {b v : Torus3D H.L → ℝ} {η lo up bm : ℝ} (b0 : ∀ i, 0 ≤ b i)
    (ble : ∀ i, b i ≤ bm) (bm0 : 0 ≤ bm)
    (bθ : ∀ x ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet, x ∈ (slotSt T st0 initSign A_pass k ω).remSlots →
      thT T (slotSt T st0 initSign A_pass k ω) x ≤ b x)
    (con : Con (sqM (maskM B (rawH T (slotSt T st0 initSign A_pass k ω))) * Matrix.diagonal b) v η) (hη : η ≤ 1 / 2)
    (lo0 : 0 < lo) (hup : 0 ≤ up) (vlo : ∀ i, lo ≤ v i) (vup : ∀ i, v i ≤ up)
    (hδ : pivD P C_pre * T.t ^ Freedman.aPar ≤ 1 / 2)
    (small : 2 * (tileC T C_pre B_cap η lo up bm).κP * (tileC T C_pre B_cap η lo up bm).εJ ≤ 1) :
    SlotOk (slotD T st0 initSign A_pass k hk ω ix) (maskM B (rawH T (slotSt T st0 initSign A_pass k ω)))
      (slotK T st0 initSign A_pass k hk ω B ix) (thT T (slotSt T st0 initSign A_pass k ω))
      (thC T (slotSt T st0 initSign A_pass k ω)) B b v (tileC T C_pre B_cap η lo up bm) := by
  have ht0 := T.t_pos
  have hker := (rawH_ker hpre).mask B
  have hguard := fun (x : Torus3D H.L) hx => GapAPassG.runTilePrefix_coupled_guard_sep T st0 initSign A_pass k ω x hx
  have hg0 : 0 ≤ gainK P C_pre B_cap := by
    have h1 := stepGainConst_pos B_cap hpre.hC_ge1 (lt_of_lt_of_le P.hcr_pos P.hcr_le) P.hcA_pos
    have h2 := P.hcA_pos
    have h3 := h2.le.trans P.hcA_le
    have h4 := P.hcr_pos.le.trans P.hcr_le
    have h5 : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
    unfold gainK; positivity
  exact {
    ker := hker
    eq := tile_slotEq hns hpre hsm hden hix hB
    symm' := fun x u i j => by
      unfold slotK maskM
      rw [post_symm hns hpre hsm (ix x) u i j]
      simp only [and_comm]
    box := fun i hi j => by unfold maskM; exact ite_eq_right fun h => hi h.1
    θle := fun x hx => (thT_bd hpre (mem_filter.1 hx).1).2
    θm0 := sq_nonneg _
    b0 := b0
    ble := ble
    bm0 := bm0
    bθ := fun x hx => bθ x (mem_filter.1 hx).1 (mem_filter.1 hx).2
    con := con
    η1 := hη
    lo0 := lo0
    hup := hup
    vlo := vlo
    vup := vup
    ε0 := mul_nonneg hg0 (Real.rpow_nonneg ht0.le _)
    gain₁ := fun x hx u i hi => by
      obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
      exact (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (maskM_le B _ _) (norm_nonneg _)).trans
        (coef_gain hpre hsm hxr hxa hBc (hguard x hxr) hi)
    gain₂ := fun x hx u i hi => by
      obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
      exact (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (maskM_le B _ _) (norm_nonneg _)).trans
        (coef_gain' hpre hsm hxr hxa hBc (hguard x hxr) hi)
    δ0 := mul_nonneg (pivD_nn hpre) (Real.rpow_nonneg ht0.le _)
    δ1 := hδ
    piv := fun x hx u hu i => tile_piv hpre hsm hden hx hu hker.symm (hker.entry x x) i
    small := small }

omit hsm hden hix hB in
/-- **The displacements.** -/
theorem tile_dispOk {ρ : Torus3D H.L → Torus3D H.L → ℝ} {C : ℝ}
    (hρ : ∀ x, ∀ q ∈ cascadeDispBall T, ∀ q' ∈ cascadeDispBall T, ρ (x + q) (x + q') ≤ C) :
    DispOk (slotD T st0 initSign A_pass k hk ω ix) (cascadeDispBall T) ρ C where
  wt0 := outW_nonneg
  zero := mk_mem_product (zero_mem_cascadeDispBall T) (zero_mem_cascadeDispBall T)
  zeroG := zero_mem_cascadeDispBall T
  mem := fun p hp => mem_product.1 hp
  near := hρ
  lost := fun x _ u i hi => by
    have h1 := (mem_filter.1 (stepZdel_sub T _ x _ hi)).2
    refine ⟨i - x, mem_filter.2 ⟨mem_univ _, ?_⟩, (add_sub_cancel x i).symm⟩
    have e := (torusLinfDist_add_right H.L x (i - x)).trans (torusLinfDist_add_right H.L 0 (i - x)).symm
    rw [add_sub_cancel, zero_add] at e
    rw [← e]; exact h1

omit hden hix hB in
/-- The probability that a given site is removed, times a bound. -/
lemma tile_lost {x : Torus3D H.L} (hx : x ∈ (slotD T st0 initSign A_pass k hk ω ix).X) (z : Torus3D H.L)
    {f : Bool × Rest T st0 initSign A_pass k hk ω → ℝ} {m : ℝ} (hm : 0 ≤ m) (hf : ∀ u, f u ≤ m) :
    ∑ u, (slotD T st0 initSign A_pass k hk ω ix).wt u *
      (if z ∈ (slotD T st0 initSign A_pass k hk ω ix).W x u then f u else 0) ≤ m * remP T := by
  obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
  have h1 : ∀ u : Bool × Rest T st0 initSign A_pass k hk ω, (slotD T st0 initSign A_pass k hk ω ix).wt u *
      (if z ∈ (slotD T st0 initSign A_pass k hk ω ix).W x u then f u else 0) ≤
      m * (outW T st0 initSign A_pass k hk ω u * if (stepZdel T (slotSt T st0 initSign A_pass k ω) x
        (ov T st0 initSign A_pass k hk ω (ix x) u)).Nonempty then 1 else 0) := fun u => by
    have hw : 0 ≤ outW T st0 initSign A_pass k hk ω u := outW_nonneg u
    change outW T st0 initSign A_pass k hk ω u * _ ≤ _
    by_cases hz : z ∈ (slotD T st0 initSign A_pass k hk ω ix).W x u
    · have hne : (stepZdel T (slotSt T st0 initSign A_pass k ω) x (ov T st0 initSign A_pass k hk ω (ix x) u)).Nonempty := ⟨z, hz⟩
      rw [ite_eq_left hz, ite_eq_left hne]
      have := mul_le_mul_of_nonneg_left (hf u) hw
      linarith
    · rw [ite_eq_right hz, mul_zero]
      refine mul_nonneg hm (mul_nonneg hw ?_)
      split_ifs <;> norm_num
  refine (sum_le_sum fun u _ => h1 u).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hm
  rw [Fintype.sum_prod_type]
  have h2 : ∀ ξ : Bool, ∑ u, outW T st0 initSign A_pass k hk ω (ξ, u) * (if (stepZdel T (slotSt T st0 initSign A_pass k ω) x
      (ov T st0 initSign A_pass k hk ω (ix x) (ξ, u))).Nonempty then (1 : ℝ) else 0) ≤ 2⁻¹ * remP T := fun ξ => by
    have h3 := prob_stepZdel_nonempty_le T st0 initSign A_pass hk ω hns hxr hxa (ix x) ξ
    dsimp only at h3
    rw [sum_filter] at h3
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2⁻¹))
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold outW restW
    split_ifs <;> ring
  rw [Fintype.sum_bool]
  linarith [h2 true, h2 false]

omit hix hB in
/-- **The means.** -/
theorem tile_meanOk : MeanOk (slotD T st0 initSign A_pass k hk ω ix) (cascadeDispBall T) (kerK P C_pre / Real.sqrt T.t)
    (fun p => kerK P C_pre / Real.sqrt T.t * okE1 T C_pre p) (okE2 T C_pre) (fun _ => cmx T C_pre * remP T)
    (fun _ _ => (cmx T C_pre ^ 2 + 2 * P.C_A ^ 2) * remP T) := by
  have ht0 := T.t_pos
  have hs0 : 0 < Real.sqrt T.t := Real.sqrt_pos.2 ht0
  have hK := kerK_pos hpre
  have hCA : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  have hC0 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hpre.hC_ge1
  have hdC : 0 < dispC P C_pre := dispC_pos
  have hdK : 0 < dispK P C_pre := dispK_pos hpre
  have hbN : (0 : ℝ) < ballN T := by exact_mod_cast ballN_pos T
  have hG1 : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := zero_le_two.trans (le_max_left _ _)
  have hG2 : 0 ≤ slotGammaSecConst C_pre P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 24).trans (le_max_left _ _)
  have hpE : 0 ≤ pivE P C_pre := by unfold pivE; positivity
  have hcm : 0 ≤ cmx T C_pre := by unfold cmx; positivity
  have hrP : 0 ≤ remP T := by unfold remP; positivity
  have hO := tile_ok hns hpre hsm hden (hk := hk) (κ := starRingEnd ℂ) (Or.inr fun z => rfl)
    (U := (1 : Matrix (Torus3D H.L) (Torus3D H.L) ℂ)) (bit := id) ix (n₀ := 1)
    (fun x => by rw [id, Matrix.one_apply_eq]; exact one_ne_zero)
    (fun i => by
      refine (card_le_card (t := {i}) fun z hz => ?_).trans_eq (card_singleton _)
      by_contra hne
      exact (mem_filter.1 hz).2 (Matrix.one_apply_ne fun e => hne (by rw [e]; exact mem_singleton_self _)))
    (fun z => by
      refine (card_le_card (t := {z}) fun i hi => ?_).trans_eq (card_singleton _)
      by_contra hne
      exact (mem_filter.1 hi).2 (Matrix.one_apply_ne fun e => hne (by rw [e]; exact mem_singleton_self _)))
  have hmax : ∀ x ∈ (slotD T st0 initSign A_pass k hk ω ix).X, ∀ u p, ‖(slotD T st0 initSign A_pass k hk ω ix).c x u p‖ ≤
      cmx T C_pre := fun x hx u p => coef_norm hpre hsm (mem_filter.1 hx).2 (mem_filter.1 hx).1 _ _ p
  have hgq : ∀ x ∈ (slotD T st0 initSign A_pass k hk ω ix).X, ∀ u p r, gqR (slotD T st0 initSign A_pass k hk ω ix) x u p r =
      (tileData T st0 initSign A_pass k hk ω (starRingEnd ℂ) (1 : Matrix (Torus3D H.L) (Torus3D H.L) ℂ) id ix).gq
        (starRingEnd ℂ) x u p r := fun x hx u p r => by
    unfold gqR StepData.gq slotD tileData
    dsimp only
    rw [pivC_real hpre (mem_filter.1 hx).1]
  refine ⟨fun p => ?_, fun p hp x hx => ?_, fun p hp r hr x hx => ?_, fun q _ p _ x hx => ?_, fun q _ p _ r _ x hx => ?_,
    hO.e2, fun p => mul_nonneg hcm hrP, fun p r => mul_nonneg (by positivity) hrP⟩
  · refine mul_pos (div_pos hK hs0) ?_
    unfold okE1
    refine add_pos_of_nonneg_of_pos ?_ (by positivity)
    split_ifs <;> positivity
  · exact mul_le_mul_of_nonneg_left (hO.mean1 x hx p hp) (by positivity)
  · refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun u _ => ?_))) (hO.mean2 x hx p hp r hr)
    rw [hgq x hx]; rfl
  · exact tile_lost hns hpre hsm hx _ hcm fun u => hmax x hx u p
  · refine tile_lost hns hpre hsm hx _ (by positivity) fun u => ?_
    obtain ⟨t0, t1⟩ := thC_bd hpre hden (mem_filter.1 hx).1
    unfold gqR StepData.gq
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, RCLike.norm_conj, sq]
      exact mul_le_mul (hmax x hx u p) (hmax x hx u r) (norm_nonneg _) hcm
    · split_ifs
      · change ‖(thC T (slotSt T st0 initSign A_pass k ω) x : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_of_nonneg t0]; exact t1
      · rw [norm_zero]; positivity

omit hden hix hB in
/-- **The second moments.** -/
theorem tile_secOk : SecOk (slotD T st0 initSign A_pass k hk ω ix) (tileG T C_pre) (fun _ => tileL T C_pre) := by
  have ht0 := T.t_pos
  have hdK : 0 < dispK P C_pre := dispK_pos hpre
  have pull : ∀ (x : Torus3D H.L) (p : Torus3D H.L × Torus3D H.L), ∑ u, (slotD T st0 initSign A_pass k hk ω ix).wt u *
      (2 * ‖(slotD T st0 initSign A_pass k hk ω ix).c x u p‖) ^ 2 =
      4 * ∑ u, outW T st0 initSign A_pass k hk ω u * ‖cf T st0 initSign A_pass k hk ω x (ix x) u p‖ ^ 2 := fun x p => by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by unfold slotD; ring
  refine ⟨by unfold tileG; positivity, fun p => by unfold tileL; positivity, fun x hx => ?_, fun p hp x hx => ?_⟩
  · obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
    rw [pull]
    have h1 := coef_sq (hk := hk) hns hpre hsm hxr hxa (ix x) 0
    unfold tileG
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  · obtain ⟨hxa, hxr⟩ := mem_filter.1 hx
    rw [pull]
    have h1 := (coef_diff (hk := hk) hns hpre hsm hxr hxa (ix x) p).2
    have hp0 : p ≠ 0 := (mem_erase.1 hp).1
    have h2 : ∀ u, idl T st0 initSign A_pass k hk ω x (ix x) u p = 0 := fun u => by
      unfold idl; rw [ideal_eq hpre hxa, ite_eq_right hp0]
    simp_rw [h2, sub_zero] at h1
    unfold tileL
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith

end Hyp

end

end Anderson3D.Msd
