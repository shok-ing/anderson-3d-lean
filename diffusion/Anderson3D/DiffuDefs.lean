import Anderson3D.SpectralProjection
import Anderson3D.TraceOrliczBridge
import Anderson3D.TrialUpdates
import Anderson3D.SweepAndCommit
import Mathlib.Probability.Kernel.Basic

/-!
# Diffusion, analytic part: basic definitions

All objects live on the torus `(ℤ/L)³` and are always padded by zero
outside the active set.

* `StageRec L`: active set `D`, moduli `a`, dampings `d`, active Green matrix `g` at one stage boundary.
* `StageRec.p = d / a`, `StageRec.F t = t · a |g|² a`, `StageRec.K t = t · a g² a` (entrywise square).
* `StageRec.dir t`: the Dirichlet form `½ ∑ t d_i d_l |g_il|² |f_i - f_l|²`; `StageRec.inv t` its dual.
* `StageRec.row`: measurement rows `e_i + ζ e_{i+u}`, kept only if both ends are active; `StageRec.B`, `StageRec.C`
  and `StageRec.B'`, `StageRec.C'` are the mixed and lower blocks of the two augmented kernels of 01 (1).
* `SemiLe M c`: the seminorm `sup_{|f| ≤ 1} ‖M f‖₂` (normalized counting measure on sites) is at most `c`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology
open Anderson3D Anderson3D.Operator
open AndersonTools
open scoped Matrix BigOperators

noncomputable section

/-- Average over the torus. -/
def avg (L : ℕ) [NeZero L] (f : Torus3D L → ℝ) : ℝ := ((L : ℝ) ^ 3)⁻¹ * ∑ x, f x

/-- `|u|₁` on `ℤ³`. -/
def siteNorm (u : Site3D) : ℝ := ∑ i, |(u i : ℝ)|

/-- `u` is the representative of its class that is used on the torus of side `L`. -/
def Canon (L : ℕ) (u : Site3D) : Prop := torusRep L (projTorus L u) = u

instance (L : ℕ) (u : Site3D) : Decidable (Canon L u) := by unfold Canon; infer_instance

/-- Data of the run at one stage boundary, for one sample and one energy. `a`, `d`, `g` vanish off `D`. -/
structure StageRec (L : ℕ) where
  D : Finset (Torus3D L)
  a : Torus3D L → ℝ
  d : Torus3D L → ℝ
  g : Matrix (Torus3D L) (Torus3D L) ℂ

/-- A shape `(u, c)` of a measurement row: `e_0 + e_u` if `c = false`, `e_0 + i e_u` if `c = true`. -/
abbrev Shape := Site3D × Bool

/-- The coefficient `1` or `i`. -/
def coef (c : Bool) : ℂ := if c then Complex.I else 1

namespace StageRec

variable {L : ℕ} (r : StageRec L)

/-- `p = d / a`, zero off the active set. -/
def p (i : Torus3D L) : ℝ := r.d i / r.a i

/-- `F = t a |g|² a`. -/
def F (t : ℝ) : Matrix (Torus3D L) (Torus3D L) ℝ := fun i l => t * r.a i * ‖r.g i l‖ ^ 2 * r.a l

/-- `K = t a g² a`, entrywise square without conjugation. -/
def K (t : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ := fun i l => (t : ℂ) * r.a i * r.g i l ^ 2 * r.a l

/-- The measurement row of shape `o` at the site `i`. -/
def row (o : Shape) (i : Torus3D L) : Torus3D L → ℂ :=
  if i ∈ r.D ∧ i + projTorus L o.1 ∈ r.D then
    Pi.single i 1 + coef o.2 • Pi.single (i + projTorus L o.1) 1
  else 0

variable [NeZero L]

/-- Dirichlet form of the active set. -/
def dir (t : ℝ) (f : Torus3D L → ℂ) : ℝ :=
  (1 / 2) * ∑ i, ∑ l, t * r.d i * r.d l * ‖r.g i l‖ ^ 2 * ‖f i - f l‖ ^ 2

/-- Inverse form (dual of `dir`), on charges. -/
def inv (t : ℝ) (z : Torus3D L → ℂ) : ℝ := SweepCommit.dualForm (r.dir t) z

/-- `z` is a neutral charge carried by the active set. -/
def Neutral (z : Torus3D L → ℂ) : Prop := (∀ i, i ∉ r.D → z i = 0) ∧ ∑ i, z i = 0

variable {κ : Type*} (sh : κ → Shape)

/-- `B(l, (i, o)) = t a_l |e_l g rowᵀ|²`. -/
def B (t : ℝ) : Matrix (Torus3D L) (Torus3D L × κ) ℝ :=
  fun l m => t * r.a l * ‖(r.g *ᵥ r.row (sh m.2) m.1) l‖ ^ 2

/-- `C(m, m') = t |row_m g row_m'ᵀ|²`. -/
def C (t : ℝ) : Matrix (Torus3D L × κ) (Torus3D L × κ) ℝ :=
  fun m m' => t * ‖r.row (sh m.2) m.1 ⬝ᵥ (r.g *ᵥ r.row (sh m'.2) m'.1)‖ ^ 2

/-- As `B`, with the square without conjugation. -/
def B' (t : ℝ) : Matrix (Torus3D L) (Torus3D L × κ) ℂ :=
  fun l m => (t : ℂ) * r.a l * (r.g *ᵥ r.row (sh m.2) m.1) l ^ 2

/-- As `C`, with the square without conjugation. -/
def C' (t : ℝ) : Matrix (Torus3D L × κ) (Torus3D L × κ) ℂ :=
  fun m m' => (t : ℂ) * (r.row (sh m.2) m.1 ⬝ᵥ (r.g *ᵥ r.row (sh m'.2) m'.1)) ^ 2

end StageRec

/-- `(M f)_i` for a real kernel and a complex input. -/
def rapp {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (f : β → ℂ) (i : α) : ℂ := ∑ j, (M i j : ℂ) * f j

/-- `sup_{|f| ≤ 1} (L⁻³ ∑_i |(M f)_i|²)^{1/2} ≤ c`. -/
def SemiLe (L : ℕ) {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f : β → ℂ, (∀ j, ‖f j‖ ≤ 1) → ((L : ℝ) ^ 3)⁻¹ * ∑ i, ‖(M *ᵥ f) i‖ ^ 2 ≤ c ^ 2

/-- A real matrix as a complex one. -/
def toC {α β : Type*} (M : Matrix α β ℝ) : Matrix α β ℂ := M.map (fun x => (x : ℂ))

/-- `T = q (1 - w F)⁻¹` with `w = 1 - q`, on the full torus. -/
def sweepT {L : ℕ} [NeZero L] (q : ℝ) (F : Matrix (Torus3D L) (Torus3D L) ℝ) :
    Matrix (Torus3D L) (Torus3D L) ℝ := q • (1 - (1 - q) • F)⁻¹

end

end Anderson3D.Diffu
