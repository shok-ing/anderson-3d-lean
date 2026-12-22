import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The factor of the rules

`Factor` : a number in `[15/16, 1]`. It multiplies the thresholds of all tests of the run. It is a field `κ` of the horizon and
of the heat input, so constants chosen before the horizon do not depend on it. It occurs in tests only, never in a stored number.
-/

namespace Anderson3D

/-- **A factor of the rules.** -/
structure Factor where
  val : ℝ
  lo : 15 / 16 ≤ val
  hi : val ≤ 1

namespace Factor

/-- The factor `1`. -/
def one : Factor := ⟨1, by norm_num, le_rfl⟩

lemma pos (k : Factor) : 0 < k.val := lt_of_lt_of_le (by norm_num) k.lo

lemma mul_le (k : Factor) {x : ℝ} (hx : 0 ≤ x) : k.val * x ≤ x := mul_le_of_le_one_left hx k.hi

lemma le_mul (k : Factor) {x y : ℝ} (hx : 0 ≤ x) (h : y ≤ 15 / 16 * x) : y ≤ k.val * x :=
  h.trans (mul_le_mul_of_nonneg_right k.lo hx)

end Factor

end Anderson3D
