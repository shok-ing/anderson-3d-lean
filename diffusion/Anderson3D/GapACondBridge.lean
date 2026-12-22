import Anderson3D.GapACondReads
import Anderson3D.GapAProb2

/-!
# Part A, conditional tile bound: from the fed law to `tileP` conditioned on a cylinder

The history before a tile fixes some physical coordinates `R0` of the tile sample to values `v`.
Let `elig` be the sites that are active and not pending when the tile starts. The history may have
read any coordinates, with any values, of sites outside `elig` (a late reversal, or a query by an
earlier cascade, makes a site terminal). In the late regime an eligible site outside the tile may only have
had its `r = 0` flip read, with value `false`. Under this hypothesis (`HistOK`), exactly,

  `tileP(F ∩ cyl(R0, v)) = fedP(F) * tileP(cyl(R0, v))`,  `F` = numerical failure event,

where `fedP` is the law of `GapACondLaw` fed at the eligible sites of `R0`
(`tileNumFail_inter_cylinder_eq`). So a bound for the fed law is a bound for `tileP` conditioned on
the cylinder (`tileNumFail_inter_cylinder_le`), which is hypothesis `htile` of
`GapAProb.tileFailPiece_prob_le_of_fixed`.
-/

namespace Anderson3D.OrdinaryTile.GapACond

open scoped BigOperators
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-! ## Two product laws that agree off a set of fixed coordinates -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- If `Q` has point masses `v` on `A` and the margins of `Q'` off `A`, then
`Q'(F ∩ cyl(A, v)) = Q'(cyl(A, v)) * Q(F)`. -/
theorem eventProb_inter_cylinder_eq_pointMass (Q Q' : Replay.FiniteProductSpace ι V) (A : Finset ι)
    (v : (i : ι) → V i) (hone : ∀ i ∈ A, Q.margin i (v i) = 1)
    (hzero : ∀ i ∈ A, ∀ x, x ≠ v i → Q.margin i x = 0)
    (hoff : ∀ i, i ∉ A → ∀ x, Q.margin i x = Q'.margin i x) (F : Finset ((i : ι) → V i)) :
    Q'.eventProb (F ∩ Replay.FiniteProductSpace.cylinder A v) =
      Q'.eventProb (Replay.FiniteProductSpace.cylinder A v) * Q.eventProb F := by
  have hF : Q.eventProb F = Q.eventProb (F ∩ Replay.FiniteProductSpace.cylinder A v) := by
    unfold Replay.FiniteProductSpace.eventProb
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun ω hω hn => ?_
    have hnc : ω ∉ Replay.FiniteProductSpace.cylinder A v := fun h => hn (Finset.mem_inter.mpr ⟨hω, h⟩)
    simp only [Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall] at hnc
    obtain ⟨i, hi, hne⟩ := hnc
    unfold Replay.FiniteProductSpace.prob
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i hi _ fun h => hne (by rw [h]))
  have hcyl : Q.eventProb (Replay.FiniteProductSpace.cylinder A v) = 1 := by
    rw [Replay.FiniteProductSpace.eventProb_cylinder]; exact Finset.prod_eq_one hone
  have hres : ∀ E, (GapAProb.restrictSpace Q A).eventProb E =
      (GapAProb.restrictSpace Q' A).eventProb E := fun E => by
    unfold Replay.FiniteProductSpace.eventProb Replay.FiniteProductSpace.prob
    exact Finset.sum_congr rfl fun ω _ => Finset.prod_congr rfl fun j _ => hoff j.1 j.2 _
  rw [hF, GapAProb.eventProb_inter_cylinder_split Q, GapAProb.eventProb_inter_cylinder_split Q',
    hcyl, one_mul, hres]

end Generic

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-! ## The family with prescribed values at one tile -/

lemma feedOf_proc (T : TileConfig P H s l) (R : Finset (Torus3D H.L)) (m : Torus3D H.L → ℝ) :
    (feedOf T R m).proc T = R := dite_eq_left (c := H.L = H.L) rfl

lemma feedOf_mass (T : TileConfig P H s l) (R : Finset (Torus3D H.L)) (m : Torus3D H.L → ℝ) :
    (feedOf T R m).mass T = m := dite_eq_left (c := H.L = H.L) rfl

/-- The regenerated run is the mass-aware run of `GapATileMass`. -/
lemma runTilePrefix_eq_M [F : FeedFam] (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    runTilePrefix T st0 initSign A_pass k ω =
      runTilePrefixM T st0 (F.mass T) initSign A_pass k ω := rfl

/-- The regenerated failure event is the mass-aware one of `GapATileMass`. -/
lemma tileNumFailEvent_eq_M [F : FeedFam] (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) :
    tileNumFailEvent T st0 initSign A_pass =
      tileNumFailEventM T st0 (F.mass T) initSign A_pass := rfl

/-! ## Histories -/

/-- What the history before a tile may have read (`R0`) and seen (`v`): nothing about the slot
coordinates; anything at sites that are terminal or pending when the tile starts; at the other
sites, only sites outside the tile, and in the late regime only the `r = 0` flip, with value
`false`. -/
structure HistOK (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T) : Prop where
  slot : ∀ k, TileCoord.slot k ∉ R0
  phys : ∀ (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)), TileCoord.phys x r ∈ R0 →
    x.1 ∉ st0.activeSet \ st0.pendingSet ∨
      (x.1 ∉ T.Q_tile ∧ (T.isLate = true → 1 ≤ s → r.val = 0 ∧ v (.phys x r) = false))

open Classical in
/-- The sites fed to the tile: eligible sites with a coordinate in `R0`, in the late regime. -/
def fedSites (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) : Finset (Torus3D H.L) :=
  Finset.univ.filter fun z => (T.isLate = true ∧ 1 ≤ s) ∧ z ∈ st0.activeSet \ st0.pendingSet ∧
    ∃ (hz : z ∈ T.U_phys) (r : Fin (H.m - s)), TileCoord.phys ⟨z, hz⟩ r ∈ R0

/-- The family of a tile with history `R0` and entering masses `m`. -/
@[reducible] def histFeed (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (m : Torus3D H.L → ℝ) : FeedFam :=
  feedOf T (fedSites T st0 R0) m

/-- **Exact conditional law of the numerical failure event.** -/
theorem tileNumFail_inter_cylinder_eq (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (hist : HistOK T st0 R0 v) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) :
    (Anderson3D.OrdinaryTile.tileP T).eventProb
        (tileNumFailEventM T st0 m initSign A_pass ∩ Replay.FiniteProductSpace.cylinder R0 v) =
      (@tileP (histFeed T st0 R0 m) P H s l T).eventProb
          (@tileNumFailEvent (histFeed T st0 R0 m) P H s l T st0 initSign A_pass) *
        (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  classical
  let _ : FeedFam := histFeed T st0 R0 m
  have hproc : FeedFam.proc T = fedSites T st0 R0 := feedOf_proc T _ m
  have hev : tileNumFailEvent T st0 initSign A_pass = tileNumFailEventM T st0 m initSign A_pass := by
    rw [tileNumFailEvent_eq_M]; exact congrArg (fun x => tileNumFailEventM T st0 x initSign A_pass) (feedOf_mass T _ m)
  set E := tileNumFailEvent T st0 initSign A_pass with hE
  rw [← hev]
  -- the fed coordinates and the ones the run cannot read
  set A := R0.filter fun c => IsFed T c with hA
  have hfed_iff : ∀ (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)), IsFed T (.phys x r) →
      TileCoord.phys x r ∈ R0 ∧ v (.phys x r) = false := by
    rintro x r ⟨hr, hx, -⟩
    rw [hproc] at hx
    obtain ⟨⟨hl, hs1⟩, hel, hz, r', hr'⟩ := (Finset.mem_filter.mp hx).2
    rcases hist.phys _ r' hr' with h | ⟨_, h⟩
    · exact absurd hel h
    · obtain ⟨h0, hv⟩ := h hl hs1
      have hrr : r' = r := Fin.ext (h0.trans hr.symm)
      rw [hrr] at hr' hv
      exact ⟨hr', hv⟩
  have hmemA : ∀ c, IsFed T c → c ∈ A := fun c hc => Finset.mem_filter.mpr ⟨by
    cases c with
    | slot k => exact absurd hc id
    | phys x r => exact (hfed_iff x r hc).1, hc⟩
  have hdepE : ResetGeom.dependsOnlyOn (Finset.univ \ (R0 \ A)) E := by
    refine tileNumFailEvent_dependsOnlyOn T st0 initSign A_pass (R0 \ A)
      (fun k hk => hist.slot k (Finset.mem_sdiff.mp hk).1) fun x r hxr => ?_
    obtain ⟨hR, hnA⟩ := Finset.mem_sdiff.mp hxr
    rcases hist.phys x r hR with h | ⟨h1, h2⟩
    · exact Or.inl h
    · by_cases hel : x.1 ∈ st0.activeSet \ st0.pendingSet
      swap
      · exact Or.inl hel
      refine Or.inr ⟨h1, fun hl => hnA (hmemA _ ⟨(h2 hl.1 hl.2).1, ?_, h1⟩)⟩
      rw [hproc]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hel, x.2, r, hR⟩
  have hsplit : Replay.FiniteProductSpace.cylinder R0 v =
      Replay.FiniteProductSpace.cylinder A v ∩ Replay.FiniteProductSpace.cylinder (R0 \ A) v := by
    ext ω
    simp only [Replay.FiniteProductSpace.cylinder, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    refine ⟨fun h => ⟨fun i hi => h i (Finset.mem_filter.mp hi).1, fun i hi => h i hi.1⟩,
      fun h i hi => ?_⟩
    by_cases hiA : i ∈ A
    · exact h.1 i hiA
    · exact h.2 i ⟨hi, hiA⟩
  have hdcyl : ∀ (S : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))),
      ResetGeom.dependsOnlyOn S (Replay.FiniteProductSpace.cylinder S v) := by
    intro S ω₁ ω₂ h
    simp only [Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 i hi => (h i hi).symm.trans (h1 i hi), fun h2 i hi => (h i hi).trans (h2 i hi)⟩
  have hdA : ResetGeom.dependsOnlyOn (Finset.univ \ (R0 \ A)) (Replay.FiniteProductSpace.cylinder A v) := by
    intro ω₁ ω₂ h
    exact hdcyl A ω₁ ω₂ fun i hi => h i (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h' => (Finset.mem_sdiff.mp h').2 hi⟩)
  have hdEA : ResetGeom.dependsOnlyOn (Finset.univ \ (R0 \ A))
      (E ∩ Replay.FiniteProductSpace.cylinder A v) := by
    intro ω₁ ω₂ h
    rw [Finset.mem_inter, Finset.mem_inter]
    exact and_congr (hdepE ω₁ ω₂ h) (hdA ω₁ ω₂ h)
  have hlaw := eventProb_inter_cylinder_eq_pointMass (tileP T) (Anderson3D.OrdinaryTile.tileP T) A v
    (fun c hc => by
      have hf := (Finset.mem_filter.mp hc).2
      cases c with
      | slot k => exact absurd hf id
      | phys x r => rw [(hfed_iff x r hf).2]; exact margin_phys_fed_false T x r hf)
    (fun c hc y hy => by
      have hf := (Finset.mem_filter.mp hc).2
      cases c with
      | slot k => exact absurd hf id
      | phys x r =>
        rw [(hfed_iff x r hf).2] at hy
        rw [show y = true from Bool.eq_true_of_not_eq_false hy]
        exact margin_phys_fed_true T x r hf)
    (fun c hc y => by
      cases c with
      | slot k => rfl
      | phys x r => exact margin_phys_unfed T x r (fun h => hc (hmemA _ h)) y) E
  rw [hsplit, ← Finset.inter_assoc,
    ResetGeom.eventProb_inter_disjoint_supp _ Finset.sdiff_disjoint _ _ hdEA (hdcyl _),
    ResetGeom.eventProb_inter_disjoint_supp _ Finset.sdiff_disjoint _ _ hdA (hdcyl _), hlaw]
  ring

/-- **Conditional tile bound from the fed-law bound.** This is `htile` of
`GapAProb.tileFailPiece_prob_le_of_fixed` for the mass-aware failure event. -/
theorem tileNumFail_inter_cylinder_le (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (hist : HistOK T st0 R0 v) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    {b : ℝ}
    (hb : (@tileP (histFeed T st0 R0 m) P H s l T).eventProb
      (@tileNumFailEvent (histFeed T st0 R0 m) P H s l T st0 initSign A_pass) ≤ b) :
    (Anderson3D.OrdinaryTile.tileP T).eventProb
        (tileNumFailEventM T st0 m initSign A_pass ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
      b * (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  rw [tileNumFail_inter_cylinder_eq T st0 R0 v hist m initSign A_pass]
  exact mul_le_mul_of_nonneg_right hb (Replay.FiniteProductSpace.eventProb_nonneg _ _)

/-! ## Full probability space -/

section FullSpace

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- **Full-space form.** If the history cylinder `C` fixes the tile coordinates `R0` to `v` and
reads no other coordinate of the tile, a conditional bound `b` for the mass-aware failure event gives
`P_full(C ∩ {numFail}) ≤ b * P_full(C)`. -/
theorem tile_fail_piece_prob_le {T : TileConfig P H s l}
    (E : GapAProb.TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (C : Finset (Multiscale.FullOmega H.L H.m PrivCoord PrivVal))
    (hfix : ∀ ω ∈ C, ∀ c ∈ R0, E.pull ω c = v c)
    (hfresh : ResetGeom.dependsOnlyOn (Finset.univ \ E.freshReadCoords R0) C)
    (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool)
    (A_pass : ℝ) {b : ℝ}
    (hpos : 0 < (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v))
    (htile : (Anderson3D.OrdinaryTile.tileP T).eventProb
        (tileNumFailEventM T st0 m initSign A_pass ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
      b * (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v)) :
    (Multiscale.fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => E.pull ω ∈ tileNumFailEventM T st0 m initSign A_pass) ≤
      b * (Multiscale.fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C :=
  E.cyl_fail_le_of_fixed R0 v C hfix hfresh _ hpos htile

end FullSpace

end

end Anderson3D.OrdinaryTile.GapACond
