import Anderson3D.PrefixStageLaw
import Anderson3D.DiffuLocLim

/-!
# The limit law from the four statements about the layers

`markInput_holds` : `MarkInput` holds, by `PrefixLim.tendsto_mark_run`. **`lawAvoid_of_four`** : so `LawAvoid` follows from
`SweepInput`, `ResetInput₁`, `ClearInput`, `ResetInput₂`.
-/

namespace Anderson3D.PrefixStage

open Set Filter Topology
open Anderson3D Anderson3D.PrefixLim

variable {a b : ℝ}

theorem markInput_holds (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : MarkInput ha hab hb :=
  fun S hβ _ hE w _ _ _ hT z i h => tendsto_mark_run S hβ hE w hT z i (fun v hv => (h v hv).kind) (fun v hv => (h v hv).sign)
    (fun v hv => (h v hv).a) (fun v hv => (h v hv).ell) fun v hv => (h v hv).rStored

/-- **The limit law from the layers.** -/
theorem lawAvoid_of_four (hS : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), SweepInput ha hab hb)
    (h1 : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ResetInput₁ ha hab hb)
    (hC : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ClearInput ha hab hb)
    (h2 : ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ResetInput₂ ha hab hb) : LawAvoid :=
  lawAvoid_of_layers hS h1 hC h2 markInput_holds

end Anderson3D.PrefixStage
