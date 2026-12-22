import Anderson3D.PrefixStageMark
import Anderson3D.PrefixResetInput

/-!
# The limit law from the sweep and the clearing step

Both resets are proved (`PrefixReset.resetInput₁`, `PrefixReset.resetInput₂`), so `LawAvoid` follows from `SweepInput` and `ClearInput`.
-/

namespace Anderson3D.PrefixStage

/-- **The limit law from two statements about the layers.** -/
theorem lawAvoid_of_two (hS : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), SweepInput ha hab hb)
    (hC : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ClearInput ha hab hb) : LawAvoid :=
  lawAvoid_of_four hS PrefixReset.resetInput₁ hC PrefixReset.resetInput₂

end Anderson3D.PrefixStage
