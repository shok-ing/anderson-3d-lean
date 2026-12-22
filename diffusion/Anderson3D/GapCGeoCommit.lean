import Anderson3D.GapCGeoTrace

/-!
# Part C geometry: commit provenance and clearing groups from the installation rule

`CommitStepData` leaves the installed set `V_del` and the failed set `failPending` free. The rule of
the construction fixes them, and is stated here as `ClearingRule`: at one energy,

* `Succ` is a set of eligible snapshot components (`R_conn = ⌊t^{-8}⌋`, at most `t^{-ν}` sites) of
  the post-sweep pending set, and `V_del` is the union of `B ∪ T_ext B` over `B ∈ Succ`;
* the exterior heats `T_ext B` number at most `t^{-(1+e_h)}` and lie within `t^{-4}` of `B`
  (`HeatClearingSuccessBounds.ext_count`, `.ext_loc`; see `ClearingRule.ofHeatSuccess`);
* a site made pending by a failure was already pending, or was contacted by a failed heat run, i.e. it
  lies within `t^{-4}` of a failed component;
* an eligible component that is not installed has a birth leaf within `t^{-8}` of one of its sites.

From this rule on the run (`RunClearingRule`) we prove the inputs of the geometry assembly:

* `RunClearingRule.leafProvenance` (P2), radii `geoRfc = 2 t^{-(8+ν)}`, `geoD`;
* `RunClearingRule.installSpec`, `.installSpecSmall` (T2), radius `geoR4 = t^{-4}`;
* `RunClearingRule.clrInstallGroups`: `RunClrInstallGroups` with sizes `⌈2 t^{-(1+e_h)}⌉` and
  separations `t^{-8} / 2`.

The groups are `B ∪ T_ext B`, not the full cut boxes: a cut box may hold about `t^{-12}` sites, too
many for the size `t^{-(1+e_h)}`. Separation is the argument of
`StageTrans.clearingCutBoxes_disjoint_and_separated`, i.e. `StageTrans.pendComponents_pairwise_separated`
plus the triangle inequality.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-! ## 1. The installation rule at one energy -/

/-- **Installation rule at one energy.** Join pairs within distance
`t^{-8}`. Keep components `B` with `|B| ≤ t^{-ν}`. Install
successful groups consisting of one such core and its true exterior heats.
The group is the core plus the sites removed, of size
`≤ C t^{-1-e_h}`, within `t^{-4}` of the core, hence separation at least `t^{-8}/2`. `fail_near`:
on a failed heat trial every contacted site is kept pending, in
addition to the core, with the query range `t^{-4}`.
`leaf y` is the birth-leaf predicate at the current stage. -/
structure ClearingRule {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (V_del failPending : Finset (Torus3D L)) (leaf : Torus3D L → Prop) where
  Succ : Finset (Finset (Torus3D L))
  T_ext : Finset (Torus3D L) → Finset (Torus3D L)
  succ_sub : Succ ⊆ StageTrans.eligibleSmallComponents st (HeatExec.clearingRConn st.t)
  ext_count : ∀ B ∈ Succ, ((T_ext B).card : ℝ) ≤ st.t ^ (-(1 + Freedman.ehPar))
  ext_loc : ∀ B ∈ Succ, ∀ x ∈ T_ext B, ∃ b ∈ B,
    (ResetGeom.torusL1Dist L x b : ℝ) ≤ st.t ^ (-4 : ℝ)
  install : ∀ v, v ∈ V_del ↔ ∃ B ∈ Succ, v ∈ B ∨ v ∈ T_ext B
  fail_near : ∀ x ∈ failPending, x ∈ st.pendingSet ∨
    ∃ B ∈ StageTrans.eligibleSmallComponents st (HeatExec.clearingRConn st.t), B ∉ Succ ∧
      ∃ b ∈ B, (ResetGeom.torusL1Dist L x b : ℝ) ≤ st.t ^ (-4 : ℝ)
  fail_leaf : ∀ B ∈ StageTrans.eligibleSmallComponents st (HeatExec.clearingRConn st.t), B ∉ Succ →
    ∃ b ∈ B, ∃ y, (ResetGeom.torusL1Dist L b y : ℝ) ≤ st.t ^ (-(8 : ℝ)) ∧ leaf y

/-- The rule from Part B's per-component success bounds. -/
def ClearingRule.ofHeatSuccess {L : ℕ} [NeZero L] {st : GlobalStageState L}
    {V_del failPending : Finset (Torus3D L)} {leaf : Torus3D L → Prop}
    (Succ : Finset (Finset (Torus3D L))) (T_ext : Finset (Torus3D L) → Finset (Torus3D L))
    (inp : Finset (Torus3D L) → HeatBoxInput L)
    (ΔG DG : Finset (Torus3D L) → Matrix (Torus3D L) (Torus3D L) ℂ) (C_out : ℝ)
    (succ_sub : Succ ⊆ StageTrans.eligibleSmallComponents st (HeatExec.clearingRConn st.t))
    (inp_t : ∀ B ∈ Succ, (inp B).t = st.t) (inp_B : ∀ B ∈ Succ, (inp B).B = B)
    (hsucc : ∀ B ∈ Succ, HeatClearingSuccessBounds L (inp B) (T_ext B) (ΔG B) (DG B) C_out)
    (install : ∀ v, v ∈ V_del ↔ ∃ B ∈ Succ, v ∈ B ∨ v ∈ T_ext B)
    (fail_near : ∀ x ∈ failPending, x ∈ st.pendingSet ∨
    ∃ B ∈ StageTrans.eligibleSmallComponents st (HeatExec.clearingRConn st.t), B ∉ Succ ∧
      ∃ b ∈ B, (ResetGeom.torusL1Dist L x b : ℝ) ≤ st.t ^ (-4 : ℝ))
    (fail_leaf : ∀ B ∈ StageTrans.eligibleSmallComponents st (HeatExec.clearingRConn st.t),
      B ∉ Succ → ∃ b ∈ B, ∃ y, (ResetGeom.torusL1Dist L b y : ℝ) ≤ st.t ^ (-(8 : ℝ)) ∧ leaf y) :
    ClearingRule st V_del failPending leaf where
  Succ := Succ
  T_ext := T_ext
  succ_sub := succ_sub
  ext_count := fun B hB => by
    have h := (hsucc B hB).ext_count
    rw [inp_t B hB] at h
    exact h.le
  ext_loc := fun B hB x hx => by
    obtain ⟨b, hb, hd⟩ := (hsucc B hB).ext_loc x hx
    rw [inp_B B hB] at hb
    rw [inp_t B hB] at hd
    exact ⟨b, hb, hd⟩
  install := install
  fail_near := fail_near
  fail_leaf := fail_leaf

namespace ClearingRule

variable {L : ℕ} [NeZero L] {st : GlobalStageState L} {V_del failPending : Finset (Torus3D L)}
  {leaf : Torus3D L → Prop} (Q : ClearingRule st V_del failPending leaf)

lemma mem_components {B : Finset (Torus3D L)} (hB : B ∈ Q.Succ) :
    B ∈ StageTrans.pendComponents st.pendingSet (HeatExec.clearingRConn st.t) :=
  (Finset.mem_filter.mp (Q.succ_sub hB)).1

include Q in
/-- A site of a failed component has a nearby leaf. -/
theorem failed_near (ht : 0 < st.t) {B : Finset (Torus3D L)}
    (hB : B ∈ StageTrans.eligibleSmallComponents st (HeatExec.clearingRConn st.t))
    (hnot : B ∉ Q.Succ) {x : Torus3D L} (hx : x ∈ B) :
    ∃ y, (ResetGeom.torusL1Dist L x y : ℝ) ≤
      st.t ^ (-Freedman.nuPar) * st.t ^ (-(8 : ℝ)) ∧ leaf y := by
  obtain ⟨hcomp, hsmall⟩ := Finset.mem_filter.mp hB
  obtain ⟨b, hb, y, hby, hleaf⟩ := Q.fail_leaf _ hB hnot
  refine ⟨y, ?_, hleaf⟩
  set R := HeatExec.clearingRConn st.t with hR
  have hdiam := StageTrans.pendComp_diam_le hcomp x hx b hb
  have hcard : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, hx⟩
  have h8 : 0 ≤ st.t ^ (-(8 : ℝ)) := Real.rpow_nonneg ht.le _
  have hRle : (R : ℝ) ≤ st.t ^ (-(8 : ℝ)) := Nat.floor_le h8
  have hd : (ResetGeom.torusL1Dist L x b : ℝ) ≤ ((B.card : ℝ) - 1) * R := by
    have h : (ResetGeom.torusL1Dist L x b : ℝ) ≤ ((B.card - 1 : ℕ) : ℝ) * (R : ℝ) := by
      exact_mod_cast hdiam
    rwa [Nat.cast_sub hcard, Nat.cast_one] at h
  have hc1 : (0 : ℝ) ≤ (B.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard
    linarith
  have htri : (ResetGeom.torusL1Dist L x y : ℝ) ≤
      ResetGeom.torusL1Dist L x b + ResetGeom.torusL1Dist L b y := by
    exact_mod_cast ResetGeom.torusL1Dist_triangle L x b y
  have h1 := mul_le_mul_of_nonneg_left hRle hc1
  have h2 := mul_le_mul_of_nonneg_right hsmall h8
  linarith

include Q in
/-- An uninstalled pending site has a nearby leaf, or lies in a large component. -/
theorem uninstalled (ht : 0 < st.t) {x : Torus3D L} (hx : x ∈ st.pendingSet) (hxV : x ∉ V_del) :
    (∃ y, (ResetGeom.torusL1Dist L x y : ℝ) ≤
        st.t ^ (-Freedman.nuPar) * st.t ^ (-(8 : ℝ)) ∧ leaf y) ∨
      st.t ^ (-Freedman.nuPar) <
        ((StageTrans.pendComp st.pendingSet (HeatExec.clearingRConn st.t) x).card : ℝ) := by
  classical
  by_cases hbig : st.t ^ (-Freedman.nuPar) <
      ((StageTrans.pendComp st.pendingSet (HeatExec.clearingRConn st.t) x).card : ℝ)
  · exact Or.inr hbig
  left
  have hxB := StageTrans.mem_pendComp_self (R := HeatExec.clearingRConn st.t) hx
  exact Q.failed_near ht
    (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx, not_lt.mp hbig⟩)
    (fun h => hxV ((Q.install x).mpr ⟨_, h, Or.inl hxB⟩)) hxB

include Q in
/-- **A site pending after the commit** has a nearby leaf, or it was already pending and lies in a
large component. A contacted site of a failed heat run is in the first case; its radius has the
extra contact range `t^{-4}`. -/
theorem pending_after (ht : 0 < st.t) {x : Torus3D L}
    (hx : x ∈ st.pendingSet ∨ x ∈ failPending) (hxV : x ∉ V_del) :
    (∃ y, (ResetGeom.torusL1Dist L x y : ℝ) ≤
        st.t ^ (-4 : ℝ) + st.t ^ (-Freedman.nuPar) * st.t ^ (-(8 : ℝ)) ∧ leaf y) ∨
      (x ∈ st.pendingSet ∧ st.t ^ (-Freedman.nuPar) <
        ((StageTrans.pendComp st.pendingSet (HeatExec.clearingRConn st.t) x).card : ℝ)) := by
  have h4 : 0 ≤ st.t ^ (-4 : ℝ) := Real.rpow_nonneg ht.le _
  rcases (hx.elim Or.inl (Q.fail_near x)) with hxp | ⟨B, hB, hnot, b, hb, hd⟩
  · rcases Q.uninstalled ht hxp hxV with ⟨y, hd, hl⟩ | h
    · exact Or.inl ⟨y, by linarith, hl⟩
    · exact Or.inr ⟨hxp, h⟩
  obtain ⟨y, hby, hl⟩ := Q.failed_near ht hB hnot hb
  refine Or.inl ⟨y, ?_, hl⟩
  have htri : (ResetGeom.torusL1Dist L x y : ℝ) ≤
      ResetGeom.torusL1Dist L x b + ResetGeom.torusL1Dist L b y := by
    exact_mod_cast ResetGeom.torusL1Dist_triangle L x b y
  linarith

include Q in
/-- Every installed site is within `t^{-4}` of a pending site. -/
theorem installed_near (ht : 0 < st.t) {v : Torus3D L} (hv : v ∈ V_del) :
    ∃ y ∈ st.pendingSet, (ResetGeom.torusL1Dist L v y : ℝ) ≤ st.t ^ (-(4 : ℝ)) := by
  obtain ⟨B, hB, h⟩ := (Q.install v).mp hv
  have hsub := StageTrans.pendComponents_subset (Q.mem_components hB)
  rcases h with h | h
  · refine ⟨v, hsub h, ?_⟩
    rw [ResetGeom.torusL1Dist_self, Nat.cast_zero]
    exact Real.rpow_nonneg ht.le _
  · obtain ⟨b, hb, hd⟩ := Q.ext_loc B hB v h
    exact ⟨b, hsub hb, hd⟩

include Q in
/-- Every installed site is within `t^{-4}` of a pending site with an eligible component. -/
theorem installed_near_small (ht : 0 < st.t) {v : Torus3D L} (hv : v ∈ V_del) :
    ∃ y ∈ st.pendingSet, (ResetGeom.torusL1Dist L v y : ℝ) ≤ st.t ^ (-(4 : ℝ)) ∧
      ((StageTrans.pendComp st.pendingSet (HeatExec.clearingRConn st.t) y).card : ℝ) ≤
        st.t ^ (-Freedman.nuPar) := by
  obtain ⟨B, hB, h⟩ := (Q.install v).mp hv
  have hcomp := Q.mem_components hB
  have hsub := StageTrans.pendComponents_subset hcomp
  have hcard : ∀ b ∈ B, ((StageTrans.pendComp st.pendingSet (HeatExec.clearingRConn st.t) b).card : ℝ) ≤
      st.t ^ (-Freedman.nuPar) := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hcomp
    rw [StageTrans.pendComp_eq_of_mem hb]
    exact (Finset.mem_filter.mp (Q.succ_sub hB)).2
  rcases h with h | h
  · refine ⟨v, hsub h, ?_, hcard v h⟩
    rw [ResetGeom.torusL1Dist_self, Nat.cast_zero]
    exact Real.rpow_nonneg ht.le _
  · obtain ⟨b, hb, hd⟩ := Q.ext_loc B hB v h
    exact ⟨b, hsub hb, hd, hcard b hb⟩

/-- Size of an installed group. -/
theorem group_card (ht : 0 < st.t) (ht1 : st.t ≤ 1) {B : Finset (Torus3D L)} (hB : B ∈ Q.Succ) :
    ((B ∪ Q.T_ext B).card : ℝ) ≤ 2 * st.t ^ (-(1 + Freedman.ehPar)) := by
  have h1 : ((B ∪ Q.T_ext B).card : ℝ) ≤ (B.card : ℝ) + ((Q.T_ext B).card : ℝ) := by
    exact_mod_cast Finset.card_union_le B (Q.T_ext B)
  have h2 : (B.card : ℝ) ≤ st.t ^ (-Freedman.nuPar) := (Finset.mem_filter.mp (Q.succ_sub hB)).2
  have h3 : st.t ^ (-Freedman.nuPar) ≤ st.t ^ (-(1 + Freedman.ehPar)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by
      unfold Freedman.nuPar Freedman.ehPar; norm_num)
  have h4 := Q.ext_count B hB
  linarith

lemma group_near (ht : 0 < st.t) {B : Finset (Torus3D L)} (hB : B ∈ Q.Succ) {u : Torus3D L}
    (hu : u ∈ B ∪ Q.T_ext B) :
    ∃ b ∈ B, (ResetGeom.torusL1Dist L u b : ℝ) ≤ st.t ^ (-4 : ℝ) := by
  rcases Finset.mem_union.mp hu with h | h
  · refine ⟨u, h, ?_⟩
    rw [ResetGeom.torusL1Dist_self, Nat.cast_zero]
    exact Real.rpow_nonneg ht.le _
  · exact Q.ext_loc B hB u h

/-- Separation of distinct installed groups. -/
theorem group_sep (ht : 0 < st.t) (ht4 : st.t ≤ 1 / 4) {B₁ B₂ : Finset (Torus3D L)}
    (h1 : B₁ ∈ Q.Succ) (h2 : B₂ ∈ Q.Succ) (hne : B₁ ≠ B₂) {u w : Torus3D L}
    (hu : u ∈ B₁ ∪ Q.T_ext B₁) (hw : w ∈ B₂ ∪ Q.T_ext B₂) :
    1 / 2 * st.t ^ (-(8 : ℝ)) ≤ (ResetGeom.torusL1Dist L u w : ℝ) := by
  obtain ⟨b₁, hb₁, hd₁⟩ := Q.group_near ht h1 hu
  obtain ⟨b₂, hb₂, hd₂⟩ := Q.group_near ht h2 hw
  have hsep := (StageTrans.pendComponents_pairwise_separated _ _ (Q.mem_components h1)
    (Q.mem_components h2) hne).1 b₁ hb₁ b₂ hb₂
  have hfl : st.t ^ (-(8 : ℝ)) < (HeatExec.clearingRConn st.t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsep' : (HeatExec.clearingRConn st.t : ℝ) + 1 ≤ (ResetGeom.torusL1Dist L b₁ b₂ : ℝ) := by
    exact_mod_cast hsep
  have ht1 : (ResetGeom.torusL1Dist L b₁ b₂ : ℝ) ≤
      ResetGeom.torusL1Dist L b₁ u + (ResetGeom.torusL1Dist L u w + ResetGeom.torusL1Dist L w b₂) := by
    exact_mod_cast (ResetGeom.torusL1Dist_triangle L b₁ u b₂).trans
      (Nat.add_le_add_left (ResetGeom.torusL1Dist_triangle L u w b₂) _)
  rw [ResetGeom.torusL1Dist_comm L b₁ u] at ht1
  have h4 : 4 * st.t ^ (-4 : ℝ) ≤ st.t ^ (-(8 : ℝ)) := by
    have hsplit : st.t ^ (-4 : ℝ) = st.t ^ (4 : ℝ) * st.t ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_add ht]; norm_num
    have hp : st.t ^ (4 : ℝ) ≤ st.t := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht (by linarith)
        (by norm_num : (1 : ℝ) ≤ 4)
    have h8 : 0 ≤ st.t ^ (-(8 : ℝ)) := Real.rpow_nonneg ht.le _
    calc 4 * st.t ^ (-4 : ℝ) = (4 * st.t ^ (4 : ℝ)) * st.t ^ (-(8 : ℝ)) := by rw [hsplit]; ring
      _ ≤ 1 * st.t ^ (-(8 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) h8
      _ = st.t ^ (-(8 : ℝ)) := one_mul _
  linarith

end ClearingRule

/-! ## 2. The rule on the run -/

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

/-- **The installation rule holds for the run's commit data** at every open energy. -/
def RunClearingRule (R : RunCommitData P H S0 I) : Type :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ), E ∈ Set.Ioo P.u P.v →
    E ∉ ((R.D ω k hk hclear).stageCuts : Set ℝ) →
    ClearingRule ((runSweepOut P H S0 I ω k hk).nextState E) ((R.D ω k hk hclear).V_del E)
      ((R.D ω k hk hclear).failPending E) (fun y => birthLeaf P H I ⟨k, Nat.lt_of_succ_le hk⟩ y ω)

/-- The clock of the run's sweep output at an open energy. -/
lemma runSweepOut_t (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (hnc : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ)) :
    ((runSweepOut P H S0 I ω k hk).nextState E).t = H.clock (k + 1) := by
  obtain ⟨hs, hleg⟩ := (runSweepOut P H S0 I ω k hk).legal_next E hE hnc
  rw [hleg.t_eq, hs]

/-- **(P2, leaf form) from the installation rule**, leaf radius `geoRfc`, exploration radius `geoD`. -/
theorem RunClearingRule.leafProvenance {R : RunCommitData P H S0 I} (Q : RunClearingRule R) :
    RunCommitLeafProvenance P H S0 I (geoRfc H) (geoD H) := by
  intro ω k hk hclear E x hE hnc hx
  rw [R.cuts_eq ω k hk hclear] at hnc
  rw [R.pendingSet_eq ω k hk hclear E] at hx
  have ht := runSweepOut_t (S0 := S0) (I := I) ω k hk hE
    (fun h => hnc ((R.D ω k hk hclear).cuts_sup h))
  have q := Q ω k hk hclear E hE hnc
  obtain ⟨hx1, hxV⟩ := Finset.mem_sdiff.mp hx
  have h := q.pending_after (ht ▸ H.clock_pos (k + 1))
    ((Finset.mem_union.mp hx1).imp id fun h => (Finset.mem_inter.mp h).1) hxV
  rw [ht, clock_nu_mul_eight, ← exp_mul_zClock P H Freedman.nuPar] at h
  rcases h with ⟨y, hd, hl⟩ | ⟨hxp, hbig⟩
  · exact Or.inl ⟨y, hd.trans (contact_add_geoRf_le H (k + 1)), hl⟩
  · refine Or.inr ⟨hxp, ?_⟩
    set N := Nat.floor (Real.exp (Freedman.nuPar * H.zClock (k + 1))) with hN
    have hlt : N < (StageTrans.pendComp ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet
        (geoRc H (k + 1)) x).card :=
      (Nat.floor_lt (Real.exp_pos _).le).mpr hbig
    obtain ⟨X, _, hXsub, hXcard, hXd⟩ :=
      explore_pendComp ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet (geoRc H (k + 1)) hxp
        N (by omega)
    refine ⟨X, by omega, fun w hw => ⟨?_, StageTrans.pendComp_subset _ _ _ (hXsub hw)⟩⟩
    have h := hXd w hw
    show (ResetGeom.torusL1Dist H.L x w : ℝ) ≤ (N : ℝ) * (geoRc H (k + 1) : ℝ)
    exact_mod_cast h

/-- **(T2, small form) from the installation rule.** -/
theorem RunClearingRule.installSpecSmall {R : RunCommitData P H S0 I} (Q : RunClearingRule R) :
    RunCommitInstallSpecSmall P H S0 I (geoR4 H) (geoRc H) := by
  intro ω k hk hclear E v hE hnc hv hvnot
  rw [R.terminalSet_eq ω k hk hclear E] at hv
  rw [R.cuts_eq ω k hk hclear] at hnc
  have ht := runSweepOut_t (S0 := S0) (I := I) ω k hk hE
    (fun h => hnc ((R.D ω k hk hclear).cuts_sup h))
  have hvD := (Finset.mem_union.mp hv).resolve_left hvnot
  have h := (Q ω k hk hclear E hE hnc).installed_near_small (ht ▸ H.clock_pos (k + 1)) hvD
  rw [ht, ← exp_mul_zClock P H Freedman.nuPar] at h
  exact h

/-- **(T2) from the installation rule.** -/
theorem RunClearingRule.installSpec {R : RunCommitData P H S0 I} (Q : RunClearingRule R) :
    RunCommitInstallSpec P H S0 I (geoR4 H) :=
  R.installSpec fun ω k hk hclear E v hE hnc hv _ => by
    have ht := runSweepOut_t (S0 := S0) (I := I) ω k hk hE
      (fun h => hnc ((R.D ω k hk hclear).cuts_sup h))
    have h := (Q ω k hk hclear E hE hnc).installed_near (ht ▸ H.clock_pos (k + 1)) hv
    rwa [ht] at h

/-- **`RunClrInstallGroups` from the installation rule**: groups `B ∪ T_ext B` of at most
`⌈2 t^{-(1+e_h)}⌉` sites, separated by `t^{-8} / 2`. -/
theorem RunClearingRule.clrInstallGroups {R : RunCommitData P H S0 I} (Q : RunClearingRule R)
    (hsmall : H.clock 0 ≤ 1 / 4) :
    RunClrInstallGroups P H S0 I (ceilM H (1 + Freedman.ehPar) 2) (clrSep H (1 / 2)) := by
  classical
  intro ω k hk E
  by_cases hcond : ∃ hclear : k + 1 ≤ H.J_clear, E ∈ Set.Ioo P.u P.v ∧
      E ∉ ((R.D ω k hk hclear).stageCuts : Set ℝ)
  · obtain ⟨hclear, hE, hnc⟩ := hcond
    have ht := runSweepOut_t (S0 := S0) (I := I) ω k hk hE
      (fun h => hnc ((R.D ω k hk hclear).cuts_sup h))
    have q := Q ω k hk hclear E hE hnc
    have ht0 : 0 < ((runSweepOut P H S0 I ω k hk).nextState E).t := ht ▸ H.clock_pos (k + 1)
    have ht4 : ((runSweepOut P H S0 I ω k hk).nextState E).t ≤ 1 / 4 :=
      ht ▸ (clock_le_zero H (k + 1)).trans hsmall
    refine ⟨q.Succ.image (fun B => B ∪ q.T_ext B), fun _ _ _ => ⟨?_, ?_, ?_⟩⟩
    · intro v hvnot hv
      have hstep : repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
          (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)) =
          I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear (runSweepOut P H S0 I ω k hk) := by
        unfold repairedStep
        exact dite_eq_left hclear
      have hv' : v ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
          (runSweepOut P H S0 I ω k hk)).nextState E).terminalSet := by
        rw [← hstep]; exact hv
      rw [R.terminalSet_eq ω k hk hclear E] at hv'
      rcases Finset.mem_union.mp hv' with h | h
      · exact absurd h hvnot
      · obtain ⟨B, hB, hvB⟩ := (q.install v).mp h
        exact ⟨_, Finset.mem_image_of_mem _ hB, Finset.mem_union.mpr hvB⟩
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      have h := q.group_card ht0 (by linarith) hB
      rw [ht] at h
      unfold ceilM
      exact_mod_cast h.trans (Nat.le_ceil _)
    · intro B₁' h₁' B₂' h₂' hne u hu w hw
      obtain ⟨B₁, h₁, rfl⟩ := Finset.mem_image.mp h₁'
      obtain ⟨B₂, h₂, rfl⟩ := Finset.mem_image.mp h₂'
      have h := q.group_sep ht0 ht4 h₁ h₂ (fun h => hne (by rw [h])) hu hw
      rw [ht] at h
      exact h
  · refine ⟨∅, fun hclear hE hnc => absurd ⟨hclear, hE, fun h => hnc ?_⟩ hcond⟩
    have hstep : repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
        (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)) =
        I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear (runSweepOut P H S0 I ω k hk) := by
      unfold repairedStep
      exact dite_eq_left hclear
    change E ∈ ((repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
      (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk))).stageCuts : Set ℝ)
    rw [hstep, R.cuts_eq ω k hk hclear]
    exact h

end

end Anderson3D.GapC
