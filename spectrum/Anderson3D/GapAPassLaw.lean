import Anderson3D.GapAPassPre
import Anderson3D.GapAPassCond
import Anderson3D.GapACondLaw

/-!
# Part A: the fed tile law and the passive set as parameters

`PassFam` extends `FeedFam` (processed sites and entering masses) by a passive set `KP T ⊆ T.K_0` for
every tile. Inside the namespace `GapAPass` the run is `runTilePrefixK` over `KP T`; the law and the
entering state are those of `GapACond`. `TilePrestateCondKI` is `TilePrestateCondKS` together with
`T.K_0 ∩ (active sites) ⊆ K`, which holds along the run for `K = passSet T st0`
(`runTilePrefixK_active_sub_passSet`).
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

export GapACond (FeedFam IsFed instDecidablePredIsFed falseMass fedSpace tileP margin_phys_unfed
  margin_phys_fed_true margin_phys_fed_false fed_false_of_weight_ne_zero not_isFed_of_mem_tile
  not_isFed_of_pos fedSpace_eq_of_no_feed fedSpace_empty initTileExecState initTileExecState_eq
  feedOf aux_not_pending_of_queried)

/-- Processed sites, entering masses and passive set of every tile. A class only so that it can be
passed silently. -/
class PassFam extends GapACond.FeedFam where
  pass : ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}, TileConfig P H s l → Finset (Torus3D H.L)
  pass_sub : ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l), pass T ⊆ T.K_0

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The passive set of the family. -/
abbrev KP [F : PassFam] (T : TileConfig P H s l) : Finset (Torus3D H.L) := F.pass T

lemma KP_sub [PassFam] (T : TileConfig P H s l) : KP T ⊆ T.K_0 := PassFam.pass_sub T

/-- `TilePrestateCondKS` over a set that contains the active sites of the cascade box. -/
structure TilePrestateCondKI (P : ScaleParams) (H : HorizonConfig P) {s l : ℕ} (T : TileConfig P H s l)
    (K : Finset (Torus3D H.L)) (A_pass C_pre : ℝ) (st : TileExecState P H T) : Prop
    extends TilePrestateCondKS P H T K A_pass C_pre st where
  hK_act : T.K_0 ∩ st.curSt.activeSet ⊆ K

variable {T : TileConfig P H s l} {K : Finset (Torus3D H.L)} {A_pass C_pre : ℝ}
  {st : TileExecState P H T}

/-- An active site of the cascade box is passive-tested. -/
lemma TilePrestateCondKI.mem_pass (h : TilePrestateCondKI P H T K A_pass C_pre st) {x : Torus3D H.L}
    (hx : x ∈ T.K_0) (ha : x ∈ st.curSt.activeSet) : x ∈ K :=
  h.hK_act (Finset.mem_inter.mpr ⟨hx, ha⟩)

end

end Anderson3D.OrdinaryTile.GapAPass
