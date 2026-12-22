import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic

/-!
# Shared base module

Lightweight base definitions for the modules of `AndersonTools`.
Each of them keeps its declarations inside its own sub-namespace of `AndersonTools`,
so they can be imported together without a clash of names.

-/

namespace AndersonTools

lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

end AndersonTools
