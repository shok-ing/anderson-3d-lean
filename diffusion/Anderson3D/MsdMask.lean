import Anderson3D.MsdPercB
import Anderson3D.MasterRepairMaster

/-!
# The common mask of one horizon: marks, supports, sizes

The common mask is the union over ALL stages `j ≥ 1` of the installation marks of the run: a late ordinary
installation (`0`), the flip part of a clearing mark (`1`) and its numerical part (`2`). In contrast to
`Dens.maskV`, `Dens.maskY` there is no path length and no neighbourhood. This file has, for a `ReplayCore`,

* `markE`, `markR`: the marks and radii, `markE_supp`: a mark reads only coordinates within its radius,
* `mark_moment`: the sums `∑ p ρ^K` and `∑ p exp (c₁ ρ^η)` are small with the first clock, uniformly.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open scoped BigOperators Classical
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair
open AndersonTools

noncomputable section

/-- The distance of the torus. -/
def torusGeo (L : ℕ) [NeZero L] : Geo (Torus3D L) where
  d := ResetGeom.torusL1Dist L
  self := ResetGeom.torusL1Dist_self L
  symm := ResetGeom.torusL1Dist_comm L
  tri := ResetGeom.torusL1Dist_triangle L
  ball := fun x r => ResetGeom.card_torus_l1_ball_le x r

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Site of a coordinate of the sample space. -/
def coSite (I : ReplayCore P H) : FullCoord H.L H.m I.PrivCoord → Torus3D H.L
  | .inl x => x
  | .inr (.inl p) => p.1
  | .inr (.inr c) => I.privSite c

lemma mem_coB' (I : ReplayCore P H) {x : Torus3D H.L} {r : ℕ} {c : FullCoord H.L H.m I.PrivCoord} :
    c ∈ coB (torusGeo H.L) (coSite I) x r ↔ ResetGeom.torusL1Dist H.L x (coSite I c) ≤ r :=
  ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩

lemma supp_coB (I : ReplayCore P H) {E : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal)} {S : Finset (Torus3D H.L)}
    {x : Torus3D H.L} {r : ℕ} (hS : ∀ u ∈ S, ResetGeom.torusL1Dist H.L x u ≤ r)
    (h : ResetGeom.dependsOnlyOn (fullSpatialSupport (m := H.m) I.privSite S) E) :
    ResetGeom.dependsOnlyOn (coB (torusGeo H.L) (coSite I) x r) E := by
  intro ω₁ ω₂ hag
  refine h ω₁ ω₂ fun c hc => hag c ((mem_coB' I).2 ?_)
  unfold fullSpatialSupport at hc
  simp only [mem_union, mem_image, mem_product, mem_filter, mem_univ, true_and] at hc
  rcases hc with (⟨u, hu, rfl⟩ | ⟨⟨u, i⟩, hu, rfl⟩) | ⟨d, hd, rfl⟩
  · exact hS u hu
  · exact hS u hu.1
  · exact hS _ hd

lemma supp_lift (I : ReplayCore P H) {E : Finset ((Torus3D H.L × Fin (H.m - 1)) → Bool)} {x : Torus3D H.L} {r : ℕ}
    (h : ResetGeom.dependsOnlyOn ((univ.filter fun u : Torus3D H.L => ResetGeom.torusL1Dist H.L x u ≤ r) ×ˢ
      (univ : Finset (Fin (H.m - 1)))) E) :
    ResetGeom.dependsOnlyOn (coB (torusGeo H.L) (coSite I) x r)
      (liftFlipEvent (PrivCoord := I.PrivCoord) (PrivVal := I.PrivVal) E) := by
  intro ω₁ ω₂ hag
  refine liftFlipEvent_dependsOnlyOn (PrivVal := I.PrivVal) h ω₁ ω₂ fun c hc => hag c ((mem_coB' I).2 ?_)
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
  exact (mem_filter.1 (mem_product.1 hp).1).2

/-! ### Marks -/

/-- Flip marks: `0` ordinary installation at a late stage, else the flip part of the clearing mark. -/
def markF (I : ReplayCore P H) (a : Fin 3 × ℕ) (v : Torus3D H.L) : Finset ((Torus3D H.L × Fin (H.m - 1)) → Bool) :=
  if a.1 = 0 then
    (if (H.clock a.2) ^ Freedman.aPar < H.lam then
      ordInstallFlipEvent H.L H.m a.2 (Nat.ceil (I.sw.C_u * (H.clock a.2) ^ (-Freedman.uPar))) v else ∅)
  else clearMarkFlipRaw P H I a.2 v

/-- All marks as events of the full sample space; `2` is the numerical part of the clearing mark. -/
def markE (I : ReplayCore P H) (a : Fin 3 × ℕ) (v : Torus3D H.L) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  if a.1 = 2 then clearMarkNum P H I a.2 v else liftFlipEvent (markF I a v)

/-- Radius of a mark. -/
def markR (I : ReplayCore P H) (a : Fin 3 × ℕ) : ℕ :=
  if a.1 = 0 then Nat.ceil (I.sw.C_u * (H.clock a.2) ^ (-Freedman.uPar)) else 2 * witnessRadius P H a.2

/-- Types of the flip marks. -/
def tyF (H : HorizonConfig P) : Finset (Fin 3 × ℕ) := ({0} ×ˢ Icc 1 H.m) ∪ ({1} ×ˢ Icc 1 H.J_clear)

/-- Types of the numerical marks. -/
def tyN (H : HorizonConfig P) : Finset (Fin 3 × ℕ) := {2} ×ˢ Icc 1 H.J_clear

/-- All types. -/
def tyA (H : HorizonConfig P) : Finset (Fin 3 × ℕ) := tyF H ∪ tyN H

/-- **The common mask**: a site with a mark of some stage. No energy and no length occurs. -/
def Tmask (I : ReplayCore P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (v : Torus3D H.L) : Prop :=
  Mk (markE I) (tyA H) ω v

lemma ne2_of_tyF {a : Fin 3 × ℕ} (h : a ∈ tyF H) : a.1 ≠ 2 := by
  simp only [tyF, mem_union, mem_product, mem_singleton] at h
  rcases h with h | h <;> rw [h.1] <;> decide

lemma clearMarkNum_supp (I : ReplayCore P H)
    (hchi_small : ∀ j : ℕ, I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar) + 1 ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (h11_small : ∀ j : ℕ, (H.clock j) ^ (-11 : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hr_rad : ∀ j : ℕ, 1 ≤ lookbackStage P H j →
      witnessRadius P H j / 2 + witnessRadius P H (lookbackStage P H j) ≤ witnessRadius P H j)
    (hclr : ∀ j : ℕ, I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ) ≤ (witnessRadius P H j : ℝ)) (j : ℕ) (x : Torus3D H.L) :
    ResetGeom.dependsOnlyOn (coB (torusGeo H.L) (coSite I) x (2 * witnessRadius P H j)) (clearMarkNum P H I j x) := by
  have hW : ∀ j, (H.clock j) ^ (-Freedman.K0Par) ≤ (witnessRadius P H j : ℝ) := fun j => by
    unfold witnessRadius; rw [← exp_mul_zClock P H j Freedman.K0Par]; exact Nat.le_ceil _
  -- a leaf event of stage `s + 1 ≤ i` near `y`
  have leaf : ∀ (i : ℕ) (s : Fin H.m) (y z : Torus3D H.L), s.val + 1 ≤ i →
      (ResetGeom.torusL1Dist H.L y z : ℝ) ≤ (H.clock i) ^ (-Freedman.K0Par) / 2 →
      ResetGeom.dependsOnlyOn (coB (torusGeo H.L) (coSite I) y (witnessRadius P H i)) (I.sw.ordNumFail s z ∪ I.ht.heatNumFail s z) := by
    intro i s y z hs hz ω₁ ω₂ hag
    have hS : ∀ u ∈ univ.filter fun u : Torus3D H.L => (ResetGeom.torusL1Dist H.L z u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ),
        ResetGeom.torusL1Dist H.L y u ≤ witnessRadius P H i := by
      intro u hu
      have h1 := (mem_filter.1 hu).2
      have h2 : (H.clock (s.val + 1)) ^ (-11 : ℝ) ≤ (H.clock i) ^ (-11 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (H.clock_pos i) (clock_anti P H hs) (by norm_num)
      have h3 : (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ ResetGeom.torusL1Dist H.L y z + ResetGeom.torusL1Dist H.L z u := by
        exact_mod_cast ResetGeom.torusL1Dist_triangle H.L y z u
      have h4 : (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (witnessRadius P H i : ℝ) := by linarith [h11_small i, hW i]
      exact_mod_cast h4
    rw [mem_union, mem_union]
    exact or_congr (supp_coB I hS (I.sw.ordNumFail_supp s z) ω₁ ω₂ hag) (supp_coB I hS (I.ht.heatNumFail_supp s z) ω₁ ω₂ hag)
  have num : ∀ (i : ℕ) (y : Torus3D H.L),
      ResetGeom.dependsOnlyOn (coB (torusGeo H.L) (coSite I) y (witnessRadius P H i)) (pendNumPart P H I i y) := by
    intro i y ω₁ ω₂ hag
    by_cases hi : i = 0
    · simp [MasterRepair.pendNumPart, hi]
    · simp only [MasterRepair.pendNumPart, ite_eq_right hi, mem_union]
      refine or_congr ?_ ?_
      · simp only [MasterRepair.pendNumLeaves, mem_biUnion, mem_product, mem_filter, mem_univ, true_and]
        exact exists_congr fun p => and_congr_right fun hp => leaf i p.1 y p.2 hp.1.2 hp.2 ω₁ ω₂ hag
      · simp only [MasterRepair.pendAncPart, ite_eq_right hi]
        split_ifs with hr
        · simp only [mem_biUnion, mem_filter, mem_univ, true_and]
          refine exists_congr fun T => and_congr_right fun hT => forall₂_congr fun u hu => ?_
          have hu_dist : ResetGeom.torusL1Dist H.L y u ≤ witnessRadius P H i / 2 :=
            (mem_filter.1 ((mem_powersetCard.1 (mem_filter.1 hT).1).1 hu)).2
          refine supp_coB I (S := univ.filter fun w : Torus3D H.L => ResetGeom.torusL1Dist H.L u w ≤ witnessRadius P H (lookbackStage P H i))
            (fun w hw => ?_) (pendWitness_dependsOnlyOn P H I hchi_small h11_small hr_rad (lookbackStage P H i) u) ω₁ ω₂ hag
          have h1 := (mem_filter.1 hw).2
          have := ResetGeom.torusL1Dist_triangle H.L y u w
          have := hr_rad i hr
          omega
        · simp
  intro ω₁ ω₂ hag
  simp only [MasterRepair.clearMarkNum, mem_biUnion, mem_filter, mem_univ, true_and]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  have hyW : ResetGeom.torusL1Dist H.L x y ≤ witnessRadius P H j := by exact_mod_cast hy.trans (hclr j)
  have hag' : ∀ i ≤ j, ∀ c ∈ coB (torusGeo H.L) (coSite I) y (witnessRadius P H i), ω₁ c = ω₂ c := by
    intro i hi c hc
    refine hag c ((mem_coB' I).2 ?_)
    replace hc := (mem_coB' I).1 hc
    have := ResetGeom.torusL1Dist_triangle H.L x y (coSite I c)
    have := witnessRadius_mono P H hi
    omega
  rw [mem_union, mem_union]
  refine or_congr (num (j - 1) y ω₁ ω₂ (hag' _ (Nat.sub_le j 1))) ?_
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  refine leaf j s y y hs.le ?_ ω₁ ω₂ (hag' j le_rfl)
  rw [ResetGeom.torusL1Dist_self]
  have := Real.rpow_nonneg (H.clock_pos j).le (-Freedman.K0Par)
  push_cast; linarith

/-- **A mark reads only coordinates within its radius.** -/
theorem markE_supp (I : ReplayCore P H)
    (hchi_small : ∀ j : ℕ, I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar) + 1 ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (h11_small : ∀ j : ℕ, (H.clock j) ^ (-11 : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hr_rad : ∀ j : ℕ, 1 ≤ lookbackStage P H j →
      witnessRadius P H j / 2 + witnessRadius P H (lookbackStage P H j) ≤ witnessRadius P H j)
    (hclr : ∀ j : ℕ, I.cm.C_clr_rad * (H.clock j) ^ (-4 : ℝ) ≤ (witnessRadius P H j : ℝ)) (a : Fin 3 × ℕ)
    (x : Torus3D H.L) : ResetGeom.dependsOnlyOn (coB (torusGeo H.L) (coSite I) x (markR I a)) (markE I a x) := by
  unfold markE markR markF
  by_cases h2 : a.1 = 2
  · have h0 : a.1 ≠ 0 := by rw [h2]; decide
    rw [ite_eq_left h2, ite_eq_right h0]
    exact clearMarkNum_supp I hchi_small h11_small hr_rad hclr a.2 x
  · rw [ite_eq_right h2]
    by_cases h0 : a.1 = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      split_ifs
      · exact supp_lift I (ordInstallFlipEvent_dependsOnlyOn H.L H.m a.2 _ x)
      · intro ω₁ ω₂ _; simp [liftFlipEvent]
    · rw [ite_eq_right h0, ite_eq_right h0]
      exact supp_lift I (clearMarkFlipRaw_dependsOnlyOn P H I (hchi_small _) (hchi_small _) (hclr _) x)

/-! ### Sizes -/

/-- Bound for the probability of a mark. -/
def markP (H : HorizonConfig P) (Cp cn ξ : ℝ) (a : Fin 3 × ℕ) : ℝ :=
  if a.1 = 0 then Cp * (H.clock a.2) ^ (1 - 2 * Freedman.aPar - 3 * Freedman.uPar)
  else if a.1 = 1 then (H.clock a.2) ^ (Freedman.AtailPar / 2) else Real.exp (-cn * (H.clock a.2) ^ (-ξ))

lemma markP_nonneg {Cp cn ξ : ℝ} (hCp : 0 ≤ Cp) (a : Fin 3 × ℕ) : 0 ≤ markP H Cp cn ξ a := by
  have := H.clock_pos a.2
  unfold markP; split_ifs <;> positivity

lemma clock_half_sum (P : ScaleParams) (H : HorizonConfig P) {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Icc 1 M, (H.clock j) ^ (1 / 2 : ℝ) ≤ (H.clock 0) ^ (1 / 2 : ℝ) / (1 - P.q ^ (1 / 2 : ℝ)) := by
  have h1 : 0 < 1 - P.q ^ (1 / 2 : ℝ) := sub_pos.2 (Real.rpow_lt_one P.hq0.le P.hq_lt1 (by norm_num))
  have h := Replay.geom_shell_tail_sum_le (H.clock_pos 0).le P.hq0 P.hq_lt1 (show (0 : ℝ) < 1 / 2 by norm_num) hM
  have e : ∑ j ∈ Icc 1 M, (H.clock j) ^ (1 / 2 : ℝ) = ∑ j ∈ Ico 1 (M + 1), (Replay.clock (H.clock 0) P.q j) ^ (1 / 2 : ℝ) :=
    sum_congr (by ext; simp) fun j _ => by rw [← clock_eq_clock0_mul_pow P H j]
  rw [e]
  refine h.trans (div_le_div_of_nonneg_right ?_ h1.le)
  rw [← clock_eq_clock0_mul_pow P H 1]
  exact Real.rpow_le_rpow (H.clock_pos 1).le (clock_le_clock0 P H 1) (by norm_num)

/-- **The two sums over all marks are as small as we like**, uniformly in the horizon and the volume. -/
theorem mark_moment {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {C_u Cp cn ξ : ℝ} (hCu : 1 ≤ C_u) (hCp : 0 ≤ Cp) (hcn : 0 < cn)
    (hξ : 0 < ξ) {K : ℕ} (hK : (K : ℝ) ≤ 10 ^ 7) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (I : ReplayCore P H), P.q = q → H.clock 0 ≤ t₀ →
      I.sw.C_u ≤ C_u →
      ∑ a ∈ tyA H, markP H Cp cn ξ a * (markR I a : ℝ) ^ K ≤ ε ∧
      ∑ a ∈ tyN H, markP H Cp cn ξ a * Real.exp (cn / 2 / 4 ^ (ξ / 12) * (markR I a : ℝ) ^ (ξ / 12)) ≤ ε := by
  have hw : 0 < 1 - q ^ (1 / 2 : ℝ) := sub_pos.2 (Real.rpow_lt_one hq0.le hq1 (by norm_num))
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨s1, hs1, _, h1⟩ := const_mul_rpow_le_rpow (C := Cp * (2 * C_u) ^ K) (β₁ := 1 / 2)
    (β₂ := 1 - 2 * Freedman.aPar - 3 * Freedman.uPar - Freedman.uPar * K) (by positivity)
    (by unfold Freedman.aPar Freedman.uPar; nlinarith)
  obtain ⟨s2, hs2, _, h2⟩ := const_mul_rpow_le_rpow (C := (4 : ℝ) ^ K) (β₁ := 1 / 2)
    (β₂ := Freedman.AtailPar / 2 - 12 * K) (by positivity)
    (by unfold Freedman.AtailPar Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num; linarith)
  obtain ⟨s3, hs3, _, h3⟩ := poly_log_mul_exp_neg_rpow_le (C_pre := (4 : ℝ) ^ K) (p_pow := 12 * K + 1 / 2) (c_e := cn)
    (c_t := 0) (γ := ξ) (by positivity) (by positivity) hcn hξ
  obtain ⟨s4, hs4, _, h4⟩ := poly_log_mul_exp_neg_rpow_le (C_pre := 1) (p_pow := 1 / 2) (c_e := cn / 2)
    (c_t := 0) (γ := ξ) (by positivity) (by positivity) (by positivity) hξ
  set s5 : ℝ := (ε * (1 - q ^ (1 / 2 : ℝ)) / 3) ^ 2 with hs5
  have hs50 : 0 < s5 := by positivity
  refine ⟨min (1 / 2) (min s1 (min s2 (min s3 (min s4 s5)))), by positivity, min_le_left _ _, fun P H I hPq ht hIu => ?_⟩
  have le1 : ∀ j, H.clock j ≤ min (1 / 2) (min s1 (min s2 (min s3 (min s4 s5)))) := fun j => (clock_le_clock0 P H j).trans ht
  have l1 : ∀ j, H.clock j ≤ s1 := fun j => (le1 j).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l2 : ∀ j, H.clock j ≤ s2 := fun j => (le1 j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have l3 : ∀ j, H.clock j ≤ s3 := fun j =>
    (le1 j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have l4 : ∀ j, H.clock j ≤ s4 := fun j =>
    (le1 j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have l5 : H.clock 0 ≤ s5 :=
    (le1 0).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have half : ∀ {t c p C : ℝ}, 0 < t → t ≤ 1 → 0 ≤ C →
      C * (1 + Replay.logClock t) * t ^ (-(p + 1 / 2)) * Real.exp (-c * t ^ (-ξ)) ≤ Real.exp (-0 * t ^ (-ξ)) →
      C * t ^ (-p) * Real.exp (-c * t ^ (-ξ)) ≤ t ^ (1 / 2 : ℝ) := by
    intro t c p C ht0 ht1 hC h
    have hz : 0 ≤ Replay.logClock t := Real.log_nonneg ((one_le_div ht0).2 ht1)
    rw [neg_zero, zero_mul, Real.exp_zero, neg_add, Real.rpow_add ht0, Real.rpow_neg ht0.le (1 / 2)] at h
    have ha : 0 < t ^ (1 / 2 : ℝ) := by positivity
    have hb : 0 ≤ C * t ^ (-p) * Real.exp (-c * t ^ (-ξ)) := by positivity
    have e : C * (1 + Replay.logClock t) * (t ^ (-p) * (t ^ (1 / 2 : ℝ))⁻¹) * Real.exp (-c * t ^ (-ξ)) =
        (1 + Replay.logClock t) * (C * t ^ (-p) * Real.exp (-c * t ^ (-ξ))) / t ^ (1 / 2 : ℝ) := by
      field_simp
    rw [e, div_le_one ha] at h
    nlinarith
  -- radii
  have hR0 : ∀ j, ((Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar)) : ℕ) : ℝ) ≤ 2 * C_u * (H.clock j) ^ (-Freedman.uPar) := fun j => by
    have htj := H.clock_pos j
    have hge : (1 : ℝ) ≤ (H.clock j) ^ (-Freedman.uPar) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos htj (H.clock_le_one j) (neg_nonpos.2 Freedman.uPar_pos.le)
    have h0 : 0 ≤ I.sw.C_u * (H.clock j) ^ (-Freedman.uPar) := by have := I.sw.hCu_ge1; positivity
    have := Nat.ceil_lt_add_one h0
    nlinarith [mul_le_mul_of_nonneg_right hIu (zero_le_one.trans hge)]
  have hR1 : ∀ j, ((2 * witnessRadius P H j : ℕ) : ℝ) ≤ 4 * (H.clock j) ^ (-12 : ℝ) := fun j => by
    have htj := H.clock_pos j
    have hge : (1 : ℝ) ≤ (H.clock j) ^ (-12 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos htj (H.clock_le_one j) (by norm_num)
    have : (witnessRadius P H j : ℝ) ≤ 2 * (H.clock j) ^ (-12 : ℝ) := by
      unfold witnessRadius
      rw [exp_mul_zClock P H j Freedman.K0Par, show Freedman.K0Par = 12 from rfl]
      have := Nat.ceil_lt_add_one (show 0 ≤ (H.clock j) ^ (-12 : ℝ) by positivity)
      linarith
    push_cast; linarith
  have hR1K : ∀ j, ((2 * witnessRadius P H j : ℕ) : ℝ) ^ K ≤ 4 ^ K * (H.clock j) ^ (-(12 * K : ℝ)) := fun j => by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hR1 j) K).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast ((H.clock j) ^ (-12 : ℝ)) K, ← Real.rpow_mul (H.clock_pos j).le]
    congr 2; ring
  -- single terms
  have t0 : ∀ j, markP H Cp cn ξ (0, j) * (markR I (0, j) : ℝ) ^ K ≤ (H.clock j) ^ (1 / 2 : ℝ) := fun j => by
    have htj := H.clock_pos j
    have e1 : markP H Cp cn ξ (0, j) = Cp * (H.clock j) ^ (1 - 2 * Freedman.aPar - 3 * Freedman.uPar) := by simp [markP]
    have e2 : (markR I (0, j) : ℝ) = ((Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar)) : ℕ) : ℝ) := by simp [markR]
    rw [e1, e2]
    refine le_trans ?_ (h1 _ htj (l1 j))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hR0 j) K) (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast ((H.clock j) ^ (-Freedman.uPar)) K, ← Real.rpow_mul htj.le,
      show 1 - 2 * Freedman.aPar - 3 * Freedman.uPar - Freedman.uPar * K =
        (1 - 2 * Freedman.aPar - 3 * Freedman.uPar) + -Freedman.uPar * K by ring, Real.rpow_add htj]
    ring
  have t1 : ∀ j, markP H Cp cn ξ (1, j) * (markR I (1, j) : ℝ) ^ K ≤ (H.clock j) ^ (1 / 2 : ℝ) := fun j => by
    have htj := H.clock_pos j
    have e1 : markP H Cp cn ξ (1, j) = (H.clock j) ^ (Freedman.AtailPar / 2) := by simp [markP]
    have e2 : (markR I (1, j) : ℝ) = ((2 * witnessRadius P H j : ℕ) : ℝ) := by simp [markR]
    rw [e1, e2]
    refine le_trans ?_ (h2 _ htj (l2 j))
    refine (mul_le_mul_of_nonneg_left (hR1K j) (by positivity)).trans (le_of_eq ?_)
    rw [show Freedman.AtailPar / 2 - 12 * (K : ℝ) = Freedman.AtailPar / 2 + -(12 * K) by ring, Real.rpow_add htj]
    ring
  have t2 : ∀ j, markP H Cp cn ξ (2, j) * (markR I (2, j) : ℝ) ^ K ≤ (H.clock j) ^ (1 / 2 : ℝ) := fun j => by
    have htj := H.clock_pos j
    have e1 : markP H Cp cn ξ (2, j) = Real.exp (-cn * (H.clock j) ^ (-ξ)) := by simp [markP]
    have e2 : (markR I (2, j) : ℝ) = ((2 * witnessRadius P H j : ℕ) : ℝ) := by simp [markR]
    rw [e1, e2]
    refine le_trans ?_ (half htj (H.clock_le_one j) (by positivity) (h3 _ htj (l3 j)))
    refine (mul_le_mul_of_nonneg_left (hR1K j) (Real.exp_pos _).le).trans (le_of_eq (by ring))
  have t3 : ∀ j, markP H Cp cn ξ (2, j) * Real.exp (cn / 2 / 4 ^ (ξ / 12) * (markR I (2, j) : ℝ) ^ (ξ / 12)) ≤
      (H.clock j) ^ (1 / 2 : ℝ) := fun j => by
    have htj := H.clock_pos j
    have e1 : markP H Cp cn ξ (2, j) = Real.exp (-cn * (H.clock j) ^ (-ξ)) := by simp [markP]
    have e2 : (markR I (2, j) : ℝ) = ((2 * witnessRadius P H j : ℕ) : ℝ) := by simp [markR]
    have h5 := h4 _ htj (l4 j)
    have h6 := half (p := 0) (c := cn / 2) (C := 1) htj (H.clock_le_one j) zero_le_one (by rw [zero_add]; exact h5)
    rw [neg_zero, Real.rpow_zero, one_mul, one_mul] at h6
    rw [e1, e2, ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.2 ?_) h6
    have h7 : ((2 * witnessRadius P H j : ℕ) : ℝ) ^ (ξ / 12) ≤ 4 ^ (ξ / 12) * (H.clock j) ^ (-ξ) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (hR1 j) (by positivity)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul htj.le]
      congr 2; ring
    have h8 : (0 : ℝ) < 4 ^ (ξ / 12) := by positivity
    have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ cn / 2 / 4 ^ (ξ / 12) by positivity)
    have e3 : cn / 2 / 4 ^ (ξ / 12) * (4 ^ (ξ / 12) * (H.clock j) ^ (-ξ)) = cn / 2 * (H.clock j) ^ (-ξ) := by field_simp
    rw [e3] at h9
    linarith
  -- sums over stages
  have hsum : ∀ M : ℕ, ∑ j ∈ Icc 1 M, (H.clock j) ^ (1 / 2 : ℝ) ≤ ε / 3 := by
    intro M
    rcases Nat.eq_zero_or_pos M with e | e
    · subst e; simp; positivity
    · refine (clock_half_sum P H e).trans ?_
      rw [hPq, div_le_iff₀ hw]
      refine (Real.rpow_le_rpow (H.clock_pos 0).le l5 (by norm_num)).trans (le_of_eq ?_)
      rw [hs5, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]; ring
  have hty : ∀ (i : Fin 3) (M : ℕ) (f : Fin 3 × ℕ → ℝ), (∀ j, f (i, j) ≤ (H.clock j) ^ (1 / 2 : ℝ)) →
      ∑ a ∈ ({i} : Finset (Fin 3)) ×ˢ Icc 1 M, f a ≤ ε / 3 := by
    intro i M f hf
    rw [sum_product, sum_singleton]
    exact (sum_le_sum fun j _ => hf j).trans (hsum M)
  have hnn : ∀ a, 0 ≤ markP H Cp cn ξ a * (markR I a : ℝ) ^ K := fun a => mul_nonneg (markP_nonneg hCp a) (by positivity)
  refine ⟨?_, (hty 2 _ (fun a => markP H Cp cn ξ a * Real.exp (cn / 2 / 4 ^ (ξ / 12) * (markR I a : ℝ) ^ (ξ / 12))) t3).trans (by linarith)⟩
  have u1 := sum_union_inter (s₁ := tyF H) (s₂ := tyN H) (f := fun a => markP H Cp cn ξ a * (markR I a : ℝ) ^ K)
  have u2 := sum_union_inter (s₁ := ({0} : Finset (Fin 3)) ×ˢ Icc 1 H.m) (s₂ := ({1} : Finset (Fin 3)) ×ˢ Icc 1 H.J_clear)
    (f := fun a => markP H Cp cn ξ a * (markR I a : ℝ) ^ K)
  have u3 : 0 ≤ ∑ a ∈ tyF H ∩ tyN H, markP H Cp cn ξ a * (markR I a : ℝ) ^ K := sum_nonneg fun a _ => hnn a
  have u4 : 0 ≤ ∑ a ∈ (({0} : Finset (Fin 3)) ×ˢ Icc 1 H.m) ∩ (({1} : Finset (Fin 3)) ×ˢ Icc 1 H.J_clear),
    markP H Cp cn ξ a * (markR I a : ℝ) ^ K := sum_nonneg fun a _ => hnn a
  have v0 := hty 0 H.m (fun a => markP H Cp cn ξ a * (markR I a : ℝ) ^ K) t0
  have v1 := hty 1 H.J_clear (fun a => markP H Cp cn ξ a * (markR I a : ℝ) ^ K) t1
  have v2 := hty 2 H.J_clear (fun a => markP H Cp cn ξ a * (markR I a : ℝ) ^ K) t2
  change ∑ a ∈ tyF H ∪ tyN H, _ ≤ ε
  change ∑ a ∈ tyF H, _ + _ = _ at u2
  change ∑ a ∈ tyN H, _ ≤ _ at v2
  linarith

end

end Anderson3D.Msd
