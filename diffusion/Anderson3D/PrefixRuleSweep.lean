import Anderson3D.PrefixRuleTrialRule
import Anderson3D.PrefixCommitInput

/-!
# The sweep of a stage keeps the form of the state

`sweepInput` : the statement `SweepInput` of the assembly (layers 1 to 5: trials, retries, commit and cuts of the tiles of a sweep), from the
law of one trial `trialRule` and the inputs of the run in `PrefixCommitInput`.
-/

namespace Anderson3D.PrefixCommit

open Anderson3D.PrefixStage

/-- **The sweep keeps the form of the state**, without hypotheses about the run. -/
theorem sweepInput {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : SweepInput ha hab hb :=
  sweepInput_of_rule fun {_ _ _ _ _} => trialRule _

end Anderson3D.PrefixCommit
