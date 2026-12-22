import Anderson3D.PrefixStageDiffusion
import Anderson3D.PrefixStageTwo
import Anderson3D.PrefixRuleSweep
import Anderson3D.PrefixClearInput

/-!
# Diffusion at fixed small disorder

* `goodRuns` : good runs on a window around each compact interval;
* `diffusion_main` : **the final theorem**, without hypotheses.
-/

namespace DiffuSketch

open Anderson3D Anderson3D.PrefixStage

/-- **The limit law of the stages**, without hypotheses. -/
theorem lawAvoid : LawAvoid :=
  lawAvoid_of_two (fun ha hab hb => PrefixCommit.sweepInput ha hab hb) fun ha hab hb => PrefixClear.clearInput ha hab hb

/-- **Good runs**, without hypotheses. -/
theorem goodRuns : GoodRuns := runs_of_lawInput (lawInput_of_avoid lawAvoid)

/-- **The final theorem.** For every compact interval in `(-6, 6)` and every small fixed disorder, wave packets with energies near it diffuse, in probability. -/
theorem diffusion_main : DiffusionTheorem := diffusion_of_runs goodRuns

end DiffuSketch
