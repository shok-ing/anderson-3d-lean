import Anderson3D.GapAPassLaw
import Anderson3D.GapAPassGRun

/-!
# Part A: names for the port to the run with the second-record stop

Inside the namespace `GapAPassG` the run is `runTilePrefixG` over the passive set `KP T` of a
`GapAPass.PassFam`. Law, family and prestate condition are those of `GapAPass`.
-/

namespace Anderson3D.OrdinaryTile.GapAPassG

export GapACond (FeedFam IsFed instDecidablePredIsFed falseMass fedSpace tileP margin_phys_unfed
  margin_phys_fed_true margin_phys_fed_false fed_false_of_weight_ne_zero not_isFed_of_mem_tile
  not_isFed_of_pos fedSpace_eq_of_no_feed fedSpace_empty initTileExecState initTileExecState_eq
  feedOf aux_not_pending_of_queried)

export GapAPass (PassFam KP KP_sub TilePrestateCondKI)

end Anderson3D.OrdinaryTile.GapAPassG
