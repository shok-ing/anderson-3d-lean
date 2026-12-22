import Anderson3D.AugRunWood
import Anderson3D.AugRunAll
import Anderson3D.AugSweepLink
import Anderson3D.GapCRowSmall

/-!
# Tails of the inverse and of its change during one committed trial

Distances are `L¹` (`torusL1Dist`, as in `PreCaps.decay`); `slotDist T i` is the least distance of `i` to a slot of `T`.

* `TileGeo T C`: sizes and buffers of one tile: `K_0`, `Q_0` have at most `C t^-40` sites, there are at most `C t^-20`
  slots, the slots lie in `K_0` without repetition, `K_0` lies at distance at least `t^-5` from the sites outside
  `Q_test` and at least `t^-6` from the sites outside `Q_0`, and each site of `K_0` is within `t^-2` of a slot.
* `TrialTails C T r`, for a trial `r` on the tile `T`, `S` the set changed up to the prefix `n`:
  `geo` (`TileGeo`), `far_slot` (far from the slots gives far from `K_0`), `caps` (`PreCaps`), `near` (`Near`, that is (R3')),
  `diff_tail`: `|G_n i l - G_0 i l| <= exp(-t^-3) exp(-t^2 (d i + d l))` for `i`, `l` active at the entry, if `i` or `l`
  has distance at least `t^-5 / 4` from `S`,
  `col_tail`: `|G_n i x| <= exp(-t^-3) exp(-t^2 d i)` for a slot `x` active at `n`, at distance at least `t^-5 / 4`.
* `trialTails_of_near`: `TrialTails` from `TileGeo`, `PreCaps`, `Near` below one clock.
* `FinTail C k`, `exists_finTail`: `TrialTails` for all committed trials of `Dens.run3`, first trials and retries.
* `exists_tailRows`: the constants of `exists_allRows` with `FinTail` in addition.
* `sum_exp_sq_le`, `Q0_overlap`: the two sums needed for all tiles of a stage.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Stage0Discharge
open Anderson3D.GapAReset2 Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open AndersonTools Filter Topology

noncomputable section

/-! ### Numbers -/

/-- Conditions on the clock `t`; `A`: constant of `PreCaps`, `Cn`: of `Near`, `cN`: of the sizes, `B`: cascade cap. -/
structure TailSmall (A Cn cN : ℝ) (B : ℕ) (t : ℝ) : Prop where
  one : t ≤ 1 / 4
  rate : 4 * A * t ≤ 1
  casc : 6 * ((B : ℝ) + 1) * t ≤ 1
  exp : (Cn * (cN * t ^ (-40 : ℝ)) ^ 2 + 1) * (A / t) ^ 2 * Real.exp (4 / t) *
    Real.exp (-(1 / (16 * A) * t ^ (-4 : ℝ))) ≤ Real.exp (-t ^ (-3 : ℝ))

theorem exists_tailSmall {A Cn cN : ℝ} (hA : 0 < A) (hCn : 0 ≤ Cn) (hcN : 0 ≤ cN) (B : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), TailSmall A Cn cN B t := by
  have hc : 0 < 1 / (32 * A) := by positivity
  have h4 : ExpG fun t => Real.exp (4 / t) := ExpG.exp (by norm_num)
  have hN : ExpG fun t => cN * (t : ℝ) ^ (-40 : ℝ) := (ExpG.const hcN).mul (ExpG.rpow_neg (by norm_num))
  have hAt : ExpG fun t => A / (t : ℝ) :=
    ((ExpG.const hA.le).mul expG_inv).mono fun t => ⟨div_nonneg hA.le t.2.1.le, le_of_eq (div_eq_mul_inv _ _)⟩
  have hf := ((((ExpG.const hCn).mul (hN.pow 2)).add (ExpG.const zero_le_one)).mul (hAt.pow 2)).mul h4
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  filter_upwards [hf.tail hc 0, small (show (0 : ℝ) < 1 / 4 by norm_num), small (show 0 < 1 / (4 * A) by positivity),
    small (show 0 < 1 / (6 * ((B : ℝ) + 1)) by positivity), small hc, self_mem_nhdsWithin] with t h1 h2 h3 h5 h6 ht
  have ht0 : (0 : ℝ) < t := ht
  refine ⟨h2, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at h3; linarith
  · rw [le_div_iff₀ (by positivity)] at h5; linarith
  · have h7 := h1 ⟨ht0, by linarith⟩
    rw [Real.rpow_zero] at h7
    have h8 : t ^ (-3 : ℝ) ≤ 1 / (32 * A) * t ^ (-4 : ℝ) := by
      have e : t ^ (-3 : ℝ) = t * t ^ (-4 : ℝ) := by
        nth_rewrite 2 [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_right h6 (Real.rpow_pos_of_pos ht0 _).le
    have h9 : Real.exp (-(1 / (16 * A) * t ^ (-4 : ℝ))) ≤
        Real.exp (-(1 / (32 * A) * t ^ (-4 : ℝ))) * Real.exp (-t ^ (-3 : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e : 1 / (16 * A) * t ^ (-4 : ℝ) = 2 * (1 / (32 * A) * t ^ (-4 : ℝ)) := by field_simp; norm_num
      rw [e]; linarith
    refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h7

/-- The decay of `PreCaps` without the maximum. -/
lemma decay_simple {A t D : ℝ} (hA : 0 < A) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    A / t * Real.exp (-(t / A) * max 0 (D / 2 - A * t ^ (-1.03 : ℝ))) ≤
      A / t * Real.exp (1 / t) * Real.exp (-(t / (2 * A) * D)) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (div_pos hA ht0).le
  have h1 : t / A * (D / 2 - A * t ^ (-1.03 : ℝ)) ≤ t / A * max 0 (D / 2 - A * t ^ (-1.03 : ℝ)) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos ht0 hA).le
  have h2 : t * t ^ (-1.03 : ℝ) ≤ 1 / t := by
    have h3 : t ^ (-1.03 : ℝ) ≤ t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left h3 ht0.le).trans (le_of_eq ?_)
    rw [Real.rpow_neg ht0.le, Real.rpow_two]; field_simp
  have h4 : t / A * (D / 2 - A * t ^ (-1.03 : ℝ)) = t / (2 * A) * D - t * t ^ (-1.03 : ℝ) := by field_simp
  rw [neg_mul]; linarith

/-- Decay in the distance `d` to the slots, if `d ≤ D + ρ` with `t² ρ ≤ 1/t`. -/
lemma exp_near {A t D d ρ : ℝ} (hA : 0 < A) (ht0 : 0 < t) (hAt : 4 * A * t ≤ 1) (hD : 0 ≤ D) (hd : d ≤ D + ρ)
    (hρ : t ^ 2 * ρ ≤ 1 / t) :
    Real.exp (-(t / (2 * A) * D)) ≤ Real.exp (1 / t) * Real.exp (-(t ^ 2 * d)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : t ^ 2 ≤ t / (2 * A) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 hD
  have h3 := mul_le_mul_of_nonneg_left hd (sq_nonneg t)
  linarith

/-- The same with a further factor if `D ≥ t^-5 / 4`. -/
lemma exp_far {A t D d ρ : ℝ} (hA : 0 < A) (ht0 : 0 < t) (hAt : 4 * A * t ≤ 1) (hD : t ^ (-5 : ℝ) / 4 ≤ D)
    (hd : d ≤ D + ρ) (hρ : t ^ 2 * ρ ≤ 1 / t) :
    Real.exp (-(t / (2 * A) * D)) ≤
      Real.exp (1 / t) * Real.exp (-(1 / (16 * A) * t ^ (-4 : ℝ))) * Real.exp (-(t ^ 2 * d)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ D := le_trans (div_nonneg (Real.rpow_pos_of_pos ht0 _).le (by norm_num)) hD
  have h1 : t ^ 2 ≤ t / (4 * A) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 h0
  have h3 := mul_le_mul_of_nonneg_left hd (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_left hD (div_pos ht0 (show 0 < 4 * A by positivity)).le
  have e4 : t ^ (-4 : ℝ) = t * t ^ (-5 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]; norm_num
  have e5 : t / (4 * A) * (t ^ (-5 : ℝ) / 4) = 1 / (16 * A) * t ^ (-4 : ℝ) := by rw [e4]; field_simp; norm_num
  have e6 : t / (2 * A) * D = t / (4 * A) * D + t / (4 * A) * D := by field_simp; ring
  rw [e5] at h4
  rw [e6]; linarith

section Trial

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Least `L¹` distance to a slot. -/
def slotDist (T : TileConfig P H s l) (i : Torus3D H.L) : ℕ :=
  sInf ((fun x => ResetGeom.torusL1Dist H.L i x) '' (T.Q_tile : Set (Torus3D H.L)))

lemma slotDist_le {T : TileConfig P H s l} (i : Torus3D H.L) {x : Torus3D H.L} (hx : x ∈ T.Q_tile) :
    slotDist T i ≤ ResetGeom.torusL1Dist H.L i x := Nat.sInf_le ⟨x, hx, rfl⟩

lemma exists_slotDist {T : TileConfig P H s l} (h : T.Q_tile.Nonempty) (i : Torus3D H.L) :
    ∃ x ∈ T.Q_tile, slotDist T i = ResetGeom.torusL1Dist H.L i x := by
  obtain ⟨x, hx, e⟩ := Nat.sInf_mem (s := (fun x => ResetGeom.torusL1Dist H.L i x) '' (T.Q_tile : Set (Torus3D H.L)))
    ((Finset.coe_nonempty.2 h).image _)
  exact ⟨x, hx, e.symm⟩

/-- **Sizes and buffers of one tile.** -/
structure TileGeo (T : TileConfig P H s l) (C : ℝ) : Prop where
  slot_ne : T.Q_tile.Nonempty
  slot_nodup : T.slotList.Nodup
  slot_K0 : T.Q_tile ⊆ T.K_0
  K0_test : T.K_0 ⊆ T.Q_test
  test_Q0 : T.Q_test ⊆ T.Q_0
  slots : (T.numSlots : ℝ) ≤ C * T.t ^ (-20 : ℝ)
  K0_card : (T.K_0.card : ℝ) ≤ C * T.t ^ (-40 : ℝ)
  Q0_card : (T.Q_0.card : ℝ) ≤ C * T.t ^ (-40 : ℝ)
  /-- each site of `K_0` is near a slot -/
  near : ∀ a ∈ T.K_0, ∃ x ∈ T.Q_tile, (ResetGeom.torusL1Dist H.L a x : ℝ) ≤ C / T.t
  far_test : ∀ i, i ∉ T.Q_test → ∀ a ∈ T.K_0, T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L i a : ℝ)
  far_Q0 : ∀ i, i ∉ T.Q_0 → ∀ a ∈ T.Q_test, T.t ^ (-6 : ℝ) ≤ (ResetGeom.torusL1Dist H.L i a : ℝ)

/-- Constant of `TileGeo` for the schedule with cascade cap `B`. -/
def geoC (B : ℕ) : ℝ := max (schedC B) (6 * ((B : ℝ) + 1))

theorem tileGeo_sched (I : SchedInp P H) (s : Fin H.m) (i : Fin (I.grid s).nT) (aux : Bool) :
    TileGeo (I.cfg s i aux) (geoC I.B) := by
  have ht0 := H.clock_pos s.val
  have ht1 := H.clock_le_one s.val
  have h1 : ∀ x : ℝ, schedC I.B * H.clock s.val ^ x ≤ geoC I.B * H.clock s.val ^ x := fun x =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos ht0 _).le
  have hld : ∀ x y : Torus3D H.L, (ResetGeom.torusLinfDist H.L x y : ℝ) ≤ ResetGeom.torusL1Dist H.L x y :=
    fun x y => by exact_mod_cast SchedInp.l1_ge_linf x y
  refine ⟨?_, (I.cfg s i aux).hslots_nodup, (I.cfg s i aux).hslots_sub_K0, I.K0_sub_test s i aux,
    (I.cfg s i aux).htest_sub_Q0, (I.cfg s i aux).hslots_card.trans (h1 _), (I.cfg s i aux).hK0_card.trans (h1 _),
    (I.cfg s i aux).hQ0_card.trans (h1 _), fun a ha => ?_, fun j hj a ha => ?_, fun j hj a ha => ?_⟩
  · rw [I.cfg_Qtile]; exact (I.grid s).tile_nonempty i
  · obtain ⟨x, hx, hd⟩ := (I.mem_K0_iff s i aux a).1 ha
    refine ⟨x, hx, ?_⟩
    have h2 : ResetGeom.torusL1Dist H.L a x ≤ 3 * ((I.B + 1) * Nat.ceil (H.clock s.val ^ (-Freedman.uPar))) := by
      rw [ResetGeom.torusL1Dist_comm]
      exact (linf_three H.L x a).trans (Nat.mul_le_mul_left 3 hd)
    have h3 := ceil_rpow_le H s.val (a := Freedman.uPar) (by unfold Freedman.uPar; norm_num)
    have h4 : H.clock s.val ^ (-Freedman.uPar) ≤ (H.clock s.val)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.uPar; norm_num)
    calc (ResetGeom.torusL1Dist H.L a x : ℝ)
        ≤ 3 * (((I.B : ℝ) + 1) * Nat.ceil (H.clock s.val ^ (-Freedman.uPar))) := by exact_mod_cast h2
      _ ≤ 3 * (((I.B : ℝ) + 1) * (2 * (H.clock s.val)⁻¹)) := by gcongr; linarith
      _ = 6 * ((I.B : ℝ) + 1) / H.clock s.val := by rw [div_eq_mul_inv]; ring
      _ ≤ geoC I.B / H.clock s.val := div_le_div_of_nonneg_right (le_max_right _ _) ht0.le
  · exact ((le_buf5 H s.val).trans (by exact_mod_cast (I.notMem_Qtest_nat s i aux hj ha).le)).trans (hld j a)
  · exact (I.notMem_Q0_linf s i aux hj ha).trans (hld j a)

/-- The hypothesis of `diff_tail` from the distance to the slots, for clocks at most `1 / 4` with `4 C t ≤ 1`. -/
lemma far_of_slotDist {T : TileConfig P H s l} {C : ℝ} (hg : TileGeo T C) (h4 : T.t ≤ 1 / 4) (hC : C * T.t ≤ 1)
    {i : Torus3D H.L} (hi : T.t ^ (-5 : ℝ) / 2 ≤ slotDist T i) {a : Torus3D H.L} (ha : a ∈ T.K_0) :
    T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L i a : ℝ) := by
  obtain ⟨x, hx, h1⟩ := hg.near a ha
  have ht0 := T.t_pos
  have h2 : (slotDist T i : ℝ) ≤ (ResetGeom.torusL1Dist H.L i x : ℝ) := by exact_mod_cast slotDist_le i hx
  have h3 : (ResetGeom.torusL1Dist H.L i x : ℝ) ≤ (ResetGeom.torusL1Dist H.L i a : ℝ) +
      (ResetGeom.torusL1Dist H.L a x : ℝ) := by exact_mod_cast ResetGeom.torusL1Dist_triangle H.L i a x
  have h5 : C / T.t ≤ T.t ^ (-5 : ℝ) / 4 := by
    have h6 : T.t ^ (-5 : ℝ) = (T.t⁻¹) ^ 5 := by rw [Real.rpow_neg ht0.le, inv_pow]; norm_num
    have hx4 : 4 ≤ T.t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht0]; linarith
    have h7 : C ≤ T.t⁻¹ := by rw [← one_div, le_div_iff₀ ht0]; exact hC
    rw [h6, div_eq_mul_inv]
    have h8 : C * T.t⁻¹ ≤ T.t⁻¹ * T.t⁻¹ := mul_le_mul_of_nonneg_right h7 (by linarith)
    have h9 : 4 ≤ T.t⁻¹ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hx4 3]
    have h10 : T.t⁻¹ * T.t⁻¹ * 4 ≤ T.t⁻¹ * T.t⁻¹ * T.t⁻¹ ^ 3 := mul_le_mul_of_nonneg_left h9 (by positivity)
    have h11 : T.t⁻¹ * T.t⁻¹ * T.t⁻¹ ^ 3 = T.t⁻¹ ^ 5 := by ring
    linarith
  linarith

/-- **Tails of a trial** `r` on the tile `T`. All constants are `C`. -/
structure TrialTails (C : ℝ) {l : ℕ} (T : TileConfig P H s l) (r : ℕ → TileExecState P H T) : Prop where
  geo : TileGeo T C
  /-- a site far from the slots is far from `K_0`, hence from every changed set -/
  far_slot : ∀ i, T.t ^ (-5 : ℝ) / 2 ≤ slotDist T i → ∀ a ∈ T.K_0,
    T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L i a : ℝ)
  caps : ∀ n ≤ T.numSlots, PreCaps T C (r n)
  near : ∀ n ≤ T.numSlots, Near C (r 0) (r n)
  diff_tail : ∀ n ≤ T.numSlots, ∀ i ∈ (r 0).curSt.activeSet, ∀ j ∈ (r 0).curSt.activeSet,
    ((∀ a ∈ (r n).editedSet, T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L i a : ℝ)) ∨
      ∀ a ∈ (r n).editedSet, T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L j a : ℝ)) →
    ‖(r n).fullG i j - (r 0).fullG i j‖ ≤ Real.exp (-T.t ^ (-3 : ℝ)) *
      Real.exp (-(T.t ^ 2 * ((slotDist T i : ℝ) + slotDist T j)))
  col_tail : ∀ n ≤ T.numSlots, ∀ x ∈ T.Q_tile, x ∈ (r n).curSt.activeSet → ∀ i ∈ (r n).curSt.activeSet,
    T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L i x : ℝ) →
    ‖(r n).fullG i x‖ ≤ Real.exp (-T.t ^ (-3 : ℝ)) * Real.exp (-(T.t ^ 2 * (slotDist T i : ℝ)))

/-- **The tails from the caps and from (R3')**, below one clock. -/
theorem trialTails_of_near {T : TileConfig P H s l} {A Cn cN C : ℝ} {B : ℕ} {r : ℕ → TileExecState P H T}
    (hA : 1 ≤ A) (hCn : 0 ≤ Cn) (hs : TailSmall A Cn cN B T.t) (hB : cN ≤ 6 * ((B : ℝ) + 1))
    (hg : TileGeo T cN) (hc : ∀ n ≤ T.numSlots, PreCaps T A (r n)) (hn : ∀ n ≤ T.numSlots, Near Cn (r 0) (r n))
    (hCA : A ≤ C) (hCC : Cn ≤ C) (hCN : cN ≤ C) : TrialTails C T r := by
  have hA0 : 0 < A := by linarith
  have ht0 := T.t_pos
  have ht1 : T.t ≤ 1 := by linarith [hs.one]
  have hpow : ∀ x : ℝ, 0 < T.t ^ x := fun x => Real.rpow_pos_of_pos ht0 x
  have hAt : 0 < A / T.t := div_pos hA0 ht0
  have hAt1 : 1 ≤ A / T.t := by rw [le_div_iff₀ ht0]; linarith
  have hρ : T.t ^ 2 * (cN / T.t) ≤ 1 / T.t := by
    have h1 : T.t ^ 2 * (cN / T.t) = cN * T.t := by field_simp
    have h2 : (1 : ℝ) ≤ 1 / T.t := by rw [le_div_iff₀ ht0]; linarith
    rw [h1]
    have := mul_le_mul_of_nonneg_right hB ht0.le
    linarith [hs.casc]
  have hK0 : 0 ≤ cN * T.t ^ (-40 : ℝ) := (Nat.cast_nonneg _).trans hg.K0_card
  -- distance to the slots through a site of `K_0`
  have hd : ∀ i, ∀ a ∈ T.K_0, (slotDist T i : ℝ) ≤ (ResetGeom.torusL1Dist H.L i a : ℝ) + cN / T.t := fun i a ha => by
    obtain ⟨x, hx, h1⟩ := hg.near a ha
    have h2 : (slotDist T i : ℝ) ≤ (ResetGeom.torusL1Dist H.L i x : ℝ) := by exact_mod_cast slotDist_le i hx
    have h3 : (ResetGeom.torusL1Dist H.L i x : ℝ) ≤ (ResetGeom.torusL1Dist H.L i a : ℝ) +
        (ResetGeom.torusL1Dist H.L a x : ℝ) := by exact_mod_cast ResetGeom.torusL1Dist_triangle H.L i a x
    linarith
  -- one entry
  set F := Real.exp (-(1 / (16 * A) * T.t ^ (-4 : ℝ))) with hF
  set e := Real.exp (1 / T.t) with he
  have he0 : 0 < e := Real.exp_pos _
  have hent : ∀ n ≤ T.numSlots, ∀ i ∈ (r n).curSt.activeSet, ∀ a ∈ (r n).curSt.activeSet, a ∈ T.K_0 →
      ‖(r n).fullG i a‖ ≤ A / T.t * e * (e * Real.exp (-(T.t ^ 2 * (slotDist T i : ℝ)))) := fun n hn' i hi a ha hK => by
    refine (((hc n hn').decay i hi a ha).trans (decay_simple hA0 ht0 ht1)).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_near hA0 ht0 hs.rate (Nat.cast_nonneg _) (hd i a hK) hρ) (by positivity)
  have hentF : ∀ n ≤ T.numSlots, ∀ i ∈ (r n).curSt.activeSet, ∀ a ∈ (r n).curSt.activeSet, a ∈ T.K_0 →
      T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L i a : ℝ) →
      ‖(r n).fullG i a‖ ≤ A / T.t * e * (e * F * Real.exp (-(T.t ^ 2 * (slotDist T i : ℝ)))) :=
    fun n hn' i hi a ha hK hD => by
    refine (((hc n hn').decay i hi a ha).trans (decay_simple hA0 ht0 ht1)).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_far hA0 ht0 hs.rate hD (hd i a hK) hρ) (by positivity)
  have he4 : e * e * (e * e) = Real.exp (4 / T.t) := by
    rw [he, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp := hs.exp
  rw [← hF, ← he4] at hexp
  have hF0 : 0 < F := Real.exp_pos _
  have hsym0 : ∀ i j, (r 0).fullG i j = (r 0).fullG j i := fun i j =>
    congrFun (congrFun (hc 0 (Nat.zero_le _)).symm j) i
  have hsum : ∀ n ≤ T.numSlots, ∀ i (b : ℝ), 0 ≤ b → (∀ a ∈ (r n).editedSet, ‖(r 0).fullG i a‖ ≤ b) →
      ∑ a ∈ (r n).editedSet, ‖(r 0).fullG i a‖ ≤ cN * T.t ^ (-40 : ℝ) * b := fun n hn' i b hb h => by
    refine (Finset.sum_le_card_nsmul _ _ b h).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Finset.card_le_card (hn n hn').S_K0) hg.K0_card) hb
  -- the case where the first index is far
  have main : ∀ n ≤ T.numSlots, ∀ i ∈ (r 0).curSt.activeSet, ∀ j ∈ (r 0).curSt.activeSet,
      (∀ a ∈ (r n).editedSet, T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L i a : ℝ)) →
      Cn * ((∑ a ∈ (r n).editedSet, ‖(r 0).fullG i a‖) * ∑ a ∈ (r n).editedSet, ‖(r 0).fullG j a‖) ≤
        Real.exp (-T.t ^ (-3 : ℝ)) * Real.exp (-(T.t ^ 2 * ((slotDist T i : ℝ) + slotDist T j))) := by
    intro n hn' i hi j hj hfar
    have hN := hn n hn'
    have s1 := hsum n hn' i _ (by positivity) fun a ha =>
      hentF 0 (Nat.zero_le _) i hi a (hN.S_act ha) (hN.S_K0 ha) (hfar a ha)
    have s2 := hsum n hn' j _ (by positivity) fun a ha =>
      hent 0 (Nat.zero_le _) j hj a (hN.S_act ha) (hN.S_K0 ha)
    have hsplit : Real.exp (-(T.t ^ 2 * ((slotDist T i : ℝ) + slotDist T j))) =
        Real.exp (-(T.t ^ 2 * (slotDist T i : ℝ))) * Real.exp (-(T.t ^ 2 * (slotDist T j : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    set ui := Real.exp (-(T.t ^ 2 * (slotDist T i : ℝ)))
    set uj := Real.exp (-(T.t ^ 2 * (slotDist T j : ℝ)))
    have hui : 0 < ui := Real.exp_pos _
    have huj : 0 < uj := Real.exp_pos _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul s1 s2 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (by positivity)) hCn).trans ?_
    have h1 : Cn * (cN * T.t ^ (-40 : ℝ)) ^ 2 * (A / T.t) ^ 2 * (e * e * (e * e)) * F ≤ Real.exp (-T.t ^ (-3 : ℝ)) := by
      refine le_trans ?_ hexp
      have : 0 ≤ (A / T.t) ^ 2 * (e * e * (e * e)) * F := by positivity
      nlinarith
    calc _ = Cn * (cN * T.t ^ (-40 : ℝ)) ^ 2 * (A / T.t) ^ 2 * (e * e * (e * e)) * F * (ui * uj) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  refine ⟨?_, fun i hi a ha => far_of_slotDist hg hs.one
    ((mul_le_mul_of_nonneg_right hB ht0.le).trans hs.casc) hi ha, fun n hn' => (hc n hn').mono hA0 hCA, fun n hn' => (hn n hn').mono hCC, ?_, ?_⟩
  · have h1 : ∀ x : ℝ, cN * T.t ^ x ≤ C * T.t ^ x := fun x => mul_le_mul_of_nonneg_right hCN (hpow x).le
    exact ⟨hg.slot_ne, hg.slot_nodup, hg.slot_K0, hg.K0_test, hg.test_Q0, hg.slots.trans (h1 _),
      hg.K0_card.trans (h1 _), hg.Q0_card.trans (h1 _), fun a ha => (hg.near a ha).imp fun x hx =>
        ⟨hx.1, hx.2.trans (div_le_div_of_nonneg_right hCN ht0.le)⟩, hg.far_test, hg.far_Q0⟩
  · intro n hn' i hi j hj hfar
    refine ((hn n hn').diff i j).trans ?_
    have e1 : ∑ b ∈ (r n).editedSet, ‖(r 0).fullG b j‖ = ∑ b ∈ (r n).editedSet, ‖(r 0).fullG j b‖ :=
      Finset.sum_congr rfl fun b _ => by rw [hsym0]
    rw [e1]
    rcases hfar with h | h
    · exact main n hn' i hi j hj h
    · rw [mul_comm (∑ a ∈ (r n).editedSet, ‖(r 0).fullG i a‖), add_comm (slotDist T i : ℝ)]
      exact main n hn' j hj i hi h
  · intro n hn' x hx hxa i hi hD
    refine (hentF n hn' i hi x hxa (hg.slot_K0 hx) hD).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine le_trans ?_ hexp
    have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
    have h1 : A / T.t ≤ (Cn * (cN * T.t ^ (-40 : ℝ)) ^ 2 + 1) * (A / T.t) ^ 2 := by
      have h2 : 0 ≤ Cn * (cN * T.t ^ (-40 : ℝ)) ^ 2 * (A / T.t) ^ 2 := by positivity
      nlinarith
    have h3 : e * e ≤ e * e * (e * e) := le_mul_of_one_le_right (by positivity) (by nlinarith)
    calc A / T.t * e * (e * F) = A / T.t * (e * e) * F := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 (by positivity) (by positivity)) hF0.le

/-- The hypothesis of `diff_tail` outside the tested region. -/
lemma far_of_notMem {T : TileConfig P H s l} {C : ℝ} (hg : TileGeo T C) {i : Torus3D H.L} (hi : i ∉ T.Q_test)
    {a : Torus3D H.L} (ha : a ∈ T.K_0) : T.t ^ (-5 : ℝ) / 4 ≤ (ResetGeom.torusL1Dist H.L i a : ℝ) :=
  (div_le_self (Real.rpow_pos_of_pos T.t_pos _).le (by norm_num)).trans (hg.far_test i hi a ha)

end Trial

/-! ### Sums over sites and over tiles -/

/-- Volume-free sum of the weights of the tails. The power `t^-8` is that of `one_add_Zsum_le`; it is not the best one. -/
theorem sum_exp_sq_le {L : ℕ} [NeZero L] {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (i : Torus3D L) :
    ∑ x : Torus3D L, Real.exp (-(t ^ 2 * (ResetGeom.torusL1Dist L i x : ℝ))) ≤ 8789 * t ^ (-8 : ℝ) := by
  have h1 := sum_exp_le (sq_pos_of_pos ht0) i
  have h2 := GapCRow.one_add_Zsum_le (sq_pos_of_pos ht0) (pow_le_one₀ ht0.le ht1)
  have h3 : 8789 / (t ^ 2) ^ 4 = 8789 * t ^ (-8 : ℝ) := by
    rw [Real.rpow_neg ht0.le, div_eq_mul_inv, ← pow_mul]; norm_num
  rw [h3] at h2
  refine h1.trans ?_
  linarith

/-- **A site lies in `Q_0` of at most `4096` tiles of a stage.** -/
theorem Q0_overlap {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H) (s : Fin H.m)
    (ht : H.clock s.val ≤ schedTstar I.B) (aux : Bool) (x : Torus3D H.L) :
    (Finset.univ.filter fun i => x ∈ (I.cfg s i aux).Q_0).card ≤ 4096 :=
  (I.nbhd_overlap (s := s) ht le_rfl x).trans schedNc_eq.le

/-! ### The finished run -/

section Exec

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
  {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}

/-- For the schedule, a property may use that its tiles are those of `I.cfg`. -/
lemma CommittedAll.imp_sched {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
    {st0 : GlobalStageState H.L} {Q Q' : TrialProp P H s.val} (h : CommittedAll Q (sched F A_pass signOf s) ω d st0)
    (hQ : ∀ i aux (r : ℕ → TileExecState P H (I.cfg s i aux)), Q (I.cfg s i aux) r → Q' (I.cfg s i aux) r) :
    CommittedAll Q' (sched F A_pass signOf s) ω d st0 :=
  ⟨fun j hj ha => hQ _ false _ (h.first j hj ha), fun j hj ha ω' hr => hQ _ true _ (h.retry j hj ha ω' hr)⟩

lemma imp_exec {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s} {rad : Fin H.m → ℝ}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E : ℝ}
    {Q Q' : TrialProp P H s.val}
    (h : CommittedAll Q ((storedExec RL rad).sched s) ω ((storedExec RL rad).dec ω s st E) (st E))
    (hQ : ∀ i aux (r : ℕ → TileExecState P H (I.cfg s i aux)), Q (I.cfg s i aux) r → Q' (I.cfg s i aux) r) :
    CommittedAll Q' ((storedExec RL rad).sched s) ω ((storedExec RL rad).dec ω s st E) (st E) :=
  all_exec (RL := RL) (rad := rad) (CommittedAll.imp_sched h hQ)

end Exec

section Skel

open Set

variable {a b : ℝ}

/-- **(R2), (R3') and the tails with constant `C` for all committed trials of the finished run**, off its cuts; the shape
of `FinR2`, but with the constant as an argument, so that conditions on `λ` and on the clocks may depend on it. -/
def FinTail {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (C : ℝ) (k : Consts3 ha hab hb) : Prop :=
  ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T)
    (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m),
    ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      let st := (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state
      CommittedAll (TrialTails C) ((Ex3 z T).sched ⟨n, hn⟩) ω ((Ex3 z T).dec ω ⟨n, hn⟩ st E) (st E)

/-- **`FinTail` below conditions on `λ` and on the clocks**; these and `C` depend on the band, `q`, `Cin` only. -/
theorem exists_finTail (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ (C ℓ₀ : ℝ) (Ex₀ : ℝ → Prop), 1 ≤ C ∧ 0 < ℓ₀ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex₀ t) ∧
      ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
        (∀ z : Hz k, z.H.lam ≤ ℓ₀ ∧ ∀ s, Ex₀ (z.H.clock s)) → FinTail C k := by
  obtain ⟨ℓ₀, Ex₁, hℓ, hEx, h⟩ := exists_nearRow (ha := ha) (hab := hab) (hb := hb) q hq_lo hq_lt1 hCin hsp
  have hAp := aPass3_ge_one hCin
  set A := runC (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) (aPass3 Cin) with hAdef
  have hA : 1 ≤ A := one_le_runC _ (by linarith)
  have hCn : 0 ≤ runNearC Cin := by
    have h1 := CrB_nn
    have h2 : 0 ≤ aPass3 Cin := by linarith
    unfold runNearC nearC; positivity
  have hg1 : 1 ≤ geoC Freedman.BPar := (one_le_schedC _).trans (le_max_left _ _)
  obtain ⟨B, hB⟩ : ∃ B : ℕ, geoC Freedman.BPar ≤ B := exists_nat_ge _
  refine ⟨max A (max (runNearC Cin) (geoC Freedman.BPar)), ℓ₀,
    fun t => Ex₁ t ∧ TailSmall A (runNearC Cin) (geoC Freedman.BPar) B t, hA.trans (le_max_left _ _), hℓ,
    hEx.and (exists_tailSmall (by linarith) hCn (by linarith) B), fun k eq ei hz => ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn E hE hc
  have q3 := (run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc).near
    (h k eq ei z T (hz z).1 (fun s => ((hz z).2 s).1) h1 h2) hE
  have q4 := imp_exec q3 (Q' := TrialTails (max A (max (runNearC Cin) (geoC Freedman.BPar)))) fun i aux r hr =>
    trialTails_of_near hA hCn ((hz z).2 n).2 (by nlinarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg _])
      (tileGeo_sched z.I ⟨n, hn⟩ i aux) (fun m hm => (hr m hm).1) (fun m hm => (hr m hm).2)
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  with_reducible exact q4

/-- **One choice of constants with all rows and the tails.** `Ct q` is the constant of the tails at the step `q`; it comes
first. The free data `q₁`, `τ`, `ℓ`, `Ex` of `exists_allRows` may depend on it. -/
theorem exists_tailRows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ Ct : ℝ → ℝ, (∀ q, 1 ≤ Ct q) ∧ ∀ {q₁ τ : ℝ}, q₁ < 1 → 0 < τ →
      ∀ (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop), (∀ q x y z w, 0 < ℓ q x y z w) →
        (∀ q x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex q x y z w t) →
        ∃ c : Consts4 ha hab hb, q₁ ≤ c.k.q ∧ c.k.Cin = 2 * stage0Csp ∧ c.C_pre = cPre4 a b 1 (2 * stage0Csp) ∧
          (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
            ∀ s, Ex c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) ∧
          ViolRows c ∧ FinR2 c.k ∧ FinR8 c.k ∧ FinR9 c.k ∧ FinTail (Ct c.k.q) c.k := by
  have key : ∀ q : ℝ, ∃ (C ℓ₀ : ℝ) (Ex₀ : ℝ → Prop), 1 ≤ C ∧ 0 < ℓ₀ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex₀ t) ∧
      ∀ (_ : 3 / 4 < q) (_ : q < 1) (k : Consts3 ha hab hb), k.q = q → k.Cin = 2 * stage0Csp →
        (∀ z : Hz k, z.H.lam ≤ ℓ₀ ∧ ∀ s, Ex₀ (z.H.clock s)) → FinTail C k := fun q => by
    by_cases h : 3 / 4 < q ∧ q < 1
    · obtain ⟨C, ℓ₀, Ex₀, p0, p1, p2, p3⟩ := exists_finTail ha hab hb q h.1 h.2
        (mul_nonneg zero_le_two stage0Csp_nn) le_rfl
      exact ⟨C, ℓ₀, Ex₀, p0, p1, p2, fun _ _ => p3⟩
    · exact ⟨1, 1, fun _ => True, le_rfl, one_pos, Filter.Eventually.of_forall fun _ => trivial,
        fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Ct ℓ₀ Ex₀ p0 p1 p2 p3 using key
  refine ⟨Ct, p0, fun {q₁ τ} hq₁ hτ ℓ Ex hℓ hEx => ?_⟩
  obtain ⟨c, c1, c2, c3, c4, V, r2, r8, r9⟩ := exists_allRows ha hab hb hq₁ hτ
    (fun q x y z w => min (ℓ₀ q) (ℓ q x y z w)) (fun q x y z w t => Ex₀ q t ∧ Ex q x y z w t)
    (fun q x y z w => lt_min (p1 q) (hℓ q x y z w)) fun q x y z w => (p2 q).and (hEx q x y z w)
  exact ⟨c, c1, c2, c3, fun z => ⟨(c4 z).1.trans (min_le_right _ _), (c4 z).2.1, fun s => ((c4 z).2.2 s).2⟩, V, r2, r8, r9,
    p3 c.k.q c.k.hq_lo c.k.hq_lt1 c.k rfl c2 fun z => ⟨(c4 z).1.trans (min_le_left _ _), fun s => ((c4 z).2.2 s).1⟩⟩

end Skel

end

end Anderson3D.AugSweep
