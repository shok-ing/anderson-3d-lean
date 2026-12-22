import AndersonTools.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# 3D Anderson–Bernoulli Purely Absolutely Continuous Spectrum
## Deterministic Cone-Packing, Defect Stability, Scalar Binary Splitting & All-Energy Infinite Rank

This module formalizes deterministic, linear-algebraic, analytic, and
combinatorial theorems on 3D Anderson–Bernoulli operators (purely absolutely
continuous spectrum):

* **Part I**: Exact deterministic 3D 101-cube cone-packing
  certificate on `ℤ³` with zero hypotheses and zero axioms — one-step propagation, cone
  invariant, 101-cube disjoint packing (`n = 100 m`, `m ≥ 200`), multi-scale `101^j` tree
  recursion, and the superlinear exponent `log 101 / log 100 > 1.001` giving `≥ c n^{1.001}`
  distinct points with amplitude `≥ (6 M)^{-2 n} ‖u x‖`.
* **Part II**: Orthogonal projection `P_E = I - A_E (A_Eᴴ A_E)⁻¹ A_Eᴴ`
  exact annihilation `B(E) A_E = 0`, finite-rank toggle identities `F'(f + d) = u` and
  `(f + d)ᴴ Y' (f + d) = fᴴ Y f`, and exact binomial-involution probability bound
  `C(m, k)⁻¹ K₀^k ≤ 4^{-k}`.
* **Part III**: Unconditional outermost-plane discrete unique
  continuation on `ℤ³`, exact radiation kernel `ker Im F_V = range (H + V - E)`, exact cube
  rank `|Q_r| - |Q_{r-1}| = 24 r² + 2`, quantitative stability `‖M⁻¹‖ ≤ C_{K,B} N³ / γ` and
  `⟨h, Im F_V h⟩ ≥ γ (1 + B N)^{-2} dist(h, M N_E)²`, and finite-rank Hermitian defect shift.
* **Part IV**: Common-variance binary splitting tail bound `d(x) ≥ ζ`,
  Neumann operator-norm contraction `α / ((1 - α) ζ) ≤ 1/7`, quadratic root bracketing
  `p_- < α < p_+`, backward interpolation unique root `λ ∈ [1 - W/V, 1)` with exact variance
  and marginal preservation, and late sign-flip martingale formula `π_j`.
* **Part V**: Scalar-ridge
  `w_M(F) ≤ min(M, ‖F‖² / M)`, harmonic-barrier `U_v(z) ≥ 1/4`, full-measure-class density
  lower bound, Gershgorin/strict diagonal dominance positive definiteness, nonstationary
  all-energy infinite rank along `y_k = (⌈e^{k²}⌉, 0, 0)`, and logarithmic time-decay
  optimization `C_{xy} e^{-c j} + C_{xy} T_j / |u| ≤ C'_{xy} (log(2 + |u|))^{-c''}`.

All declarations are strictly isolated inside `AndersonTools.ScalarCones`.
-/

namespace AndersonTools.ScalarCones

open scoped Matrix BigOperators

/-!
## Part I: Deterministic 3D 101-Cube Cone-Packing Certificate
-/

/-- The 3D integer lattice `ℤ³`. -/
abbrev Z3 := ℤ × ℤ × ℤ

/-- Origin in `ℤ³`. -/
def z3Zero : Z3 := (0, 0, 0)

/-- Componentwise addition on `ℤ³`. -/
def z3Add (x y : Z3) : Z3 := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

/-- Componentwise subtraction on `ℤ³`. -/
def z3Sub (x y : Z3) : Z3 := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

/-- Componentwise negation on `ℤ³`. -/
def z3Neg (x : Z3) : Z3 := (-x.1, -x.2.1, -x.2.2)

/-- Reflect the first coordinate on `ℤ³` (maps `+e₁` paths to `-e₁` paths). -/
def reflect1 (x : Z3) : Z3 := (-x.1, x.2.1, x.2.2)

/-- `ℓ^∞` norm on `ℤ³`. -/
def lInfNorm (x : Z3) : ℤ := max (max |x.1| |x.2.1|) |x.2.2|

/-- `ℓ^∞` distance on `ℤ³`. -/
def lInfDist (x y : Z3) : ℤ := lInfNorm (z3Sub x y)

lemma z3Add_zero_right (x : Z3) : z3Add x z3Zero = x := by
  rcases x with ⟨a, b, c⟩
  simp [z3Add, z3Zero]

lemma z3Add_zero_left (x : Z3) : z3Add z3Zero x = x := by
  rcases x with ⟨a, b, c⟩
  simp [z3Add, z3Zero]

lemma z3Add_assoc (x y z : Z3) : z3Add (z3Add x y) z = z3Add x (z3Add y z) := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  rcases z with ⟨z1, z2, z3⟩
  simp [z3Add, add_assoc]

lemma z3Add_sub_cancel (x y : Z3) : z3Sub (z3Add x y) x = y := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  simp [z3Add, z3Sub]

lemma z3Sub_add_cancel (x y : Z3) : z3Add x (z3Sub y x) = y := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  simp [z3Add, z3Sub]

lemma lInfNorm_nonneg (x : Z3) : 0 ≤ lInfNorm x := by
  unfold lInfNorm
  exact le_trans (le_trans (abs_nonneg x.1) (le_max_left _ _)) (le_max_left _ _)

lemma lInfNorm_le_iff (x : Z3) (n : ℤ) :
    lInfNorm x ≤ n ↔ |x.1| ≤ n ∧ |x.2.1| ≤ n ∧ |x.2.2| ≤ n := by
  unfold lInfNorm
  simp

lemma lInfDist_le_iff (x y : Z3) (n : ℤ) :
    lInfDist x y ≤ n ↔ |x.1 - y.1| ≤ n ∧ |x.2.1 - y.2.1| ≤ n ∧ |x.2.2 - y.2.2| ≤ n := by
  unfold lInfDist z3Sub
  exact lInfNorm_le_iff _ n

lemma lInfDist_comm (x y : Z3) : lInfDist x y = lInfDist y x := by
  unfold lInfDist lInfNorm z3Sub
  simp only [abs_sub_comm]

lemma lInfDist_self (x : Z3) : lInfDist x x = 0 := by
  unfold lInfDist lInfNorm z3Sub
  simp

lemma lInfDist_zero_right (x : Z3) : lInfDist x z3Zero = lInfNorm x := by
  unfold lInfDist z3Sub z3Zero
  simp

lemma lInfDist_nonneg (x y : Z3) : 0 ≤ lInfDist x y := lInfNorm_nonneg _

lemma lInfDist_triangle (x y z : Z3) : lInfDist x z ≤ lInfDist x y + lInfDist y z := by
  rw [lInfDist_le_iff]
  have ⟨hxy1, hxy2, hxy3⟩ := (lInfDist_le_iff x y (lInfDist x y)).1 le_rfl
  have ⟨hyz1, hyz2, hyz3⟩ := (lInfDist_le_iff y z (lInfDist y z)).1 le_rfl
  exact ⟨le_trans (abs_sub_le x.1 y.1 z.1) (add_le_add hxy1 hyz1),
         le_trans (abs_sub_le x.2.1 y.2.1 z.2.1) (add_le_add hxy2 hyz2),
         le_trans (abs_sub_le x.2.2 y.2.2 z.2.2) (add_le_add hxy3 hyz3)⟩

lemma lInfDist_reverse_triangle (x y : Z3) : lInfNorm x - lInfNorm y ≤ lInfDist x y := by
  have h := lInfDist_triangle x y z3Zero
  rw [lInfDist_zero_right, lInfDist_zero_right] at h
  omega

lemma lInfDist_translate (a x y : Z3) : lInfDist (z3Add a x) (z3Add a y) = lInfDist x y := by
  unfold lInfDist lInfNorm z3Add z3Sub
  simp only [add_sub_add_left_eq_sub]

lemma lInfDist_reflect1 (x y : Z3) : lInfDist (reflect1 x) (reflect1 y) = lInfDist x y := by
  unfold lInfDist lInfNorm reflect1 z3Sub
  have h1 : |-x.1 - -y.1| = |x.1 - y.1| := by
    rw [show -x.1 - -y.1 = -(x.1 - y.1) by ring, abs_neg]
  rw [h1]

/-- Closed `ℓ^∞` cube `Q_n(x) = x + [-n, n]³` as a `Finset Z3`. -/
def cubeFinset (n : ℕ) (x : Z3) : Finset Z3 :=
  Finset.Icc (x.1 - n) (x.1 + n) ×ˢ
    (Finset.Icc (x.2.1 - n) (x.2.1 + n) ×ˢ Finset.Icc (x.2.2 - n) (x.2.2 + n))

lemma mem_cubeFinset_iff (n : ℕ) (x y : Z3) :
    y ∈ cubeFinset n x ↔ lInfDist y x ≤ (n : ℤ) := by
  simp only [cubeFinset, Finset.mem_product, Finset.mem_Icc, lInfDist_le_iff, abs_le]
  constructor
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

lemma self_mem_cubeFinset (n : ℕ) (x : Z3) : x ∈ cubeFinset n x := by
  rw [mem_cubeFinset_iff, lInfDist_self]
  exact Int.natCast_nonneg n

lemma cubeFinset_subset_of_lInfDist {m n : ℕ} {c x : Z3}
    (h : lInfDist c x + (m : ℤ) ≤ (n : ℤ)) :
    cubeFinset m c ⊆ cubeFinset n x := by
  intro y hy
  rw [mem_cubeFinset_iff] at hy ⊢
  have htri := lInfDist_triangle y c x
  omega

lemma cubeFinset_mono {m n : ℕ} {x : Z3} (hmn : m ≤ n) :
    cubeFinset m x ⊆ cubeFinset n x := by
  apply cubeFinset_subset_of_lInfDist
  rw [lInfDist_self]
  omega

lemma cubeFinset_disjoint_of_lInfDist {m : ℕ} {c₁ c₂ : Z3}
    (h : 2 * (m : ℤ) < lInfDist c₁ c₂) :
    Disjoint (cubeFinset m c₁) (cubeFinset m c₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_cubeFinset_iff] at hy₁ hy₂
  have htri := lInfDist_triangle c₁ y c₂
  rw [lInfDist_comm c₁ y] at htri
  omega

lemma card_cubeFinset (n : ℕ) (x : Z3) : (cubeFinset n x).card = (2 * n + 1) ^ 3 := by
  simp only [cubeFinset, Finset.card_product, Int.card_Icc]
  have h1 : (x.1 + (n : ℤ) + 1 - (x.1 - (n : ℤ))).toNat = 2 * n + 1 := by omega
  have h2 : (x.2.1 + (n : ℤ) + 1 - (x.2.1 - (n : ℤ))).toNat = 2 * n + 1 := by omega
  have h3 : (x.2.2 + (n : ℤ) + 1 - (x.2.2 - (n : ℤ))).toNat = 2 * n + 1 := by omega
  rw [h1, h2, h3]
  ring

/-- The 6 signed coordinate unit directions on `ℤ³`. -/
inductive Dir6
  | pos1 | neg1 | pos2 | neg2 | pos3 | neg3
  deriving DecidableEq

/-- Unit lattice step vector of a direction. -/
def dirVec : Dir6 → Z3
  | .pos1 => (1, 0, 0)
  | .neg1 => (-1, 0, 0)
  | .pos2 => (0, 1, 0)
  | .neg2 => (0, -1, 0)
  | .pos3 => (0, 0, 1)
  | .neg3 => (0, 0, -1)

/-- Opposite direction. -/
def dirNeg : Dir6 → Dir6
  | .pos1 => .neg1
  | .neg1 => .pos1
  | .pos2 => .neg2
  | .neg2 => .pos2
  | .pos3 => .neg3
  | .neg3 => .pos3

/-- Progress `v · e` of a displacement `v` along direction `e`. -/
def dirDot (e : Dir6) (v : Z3) : ℤ :=
  match e with
  | .pos1 => v.1
  | .neg1 => -v.1
  | .pos2 => v.2.1
  | .neg2 => -v.2.1
  | .pos3 => v.2.2
  | .neg3 => -v.2.2

/-- Sum of absolute transverse coordinates `∑_{j ⊥ e} |v_j|`. -/
def transverseL1 (e : Dir6) (v : Z3) : ℤ :=
  match e with
  | .pos1 | .neg1 => |v.2.1| + |v.2.2|
  | .pos2 | .neg2 => |v.1| + |v.2.2|
  | .pos3 | .neg3 => |v.1| + |v.2.1|

/-- The 6 forward step displacements from `z` in direction `e`:
`e, 2e, e ± e_a, e ± e_b` where `e_a, e_b ⊥ e`. -/
def fwdStepVec (e : Dir6) (i : Fin 6) : Z3 :=
  match e with
  | .pos1 => match i with
    | ⟨0, _⟩ => (1, 0, 0)
    | ⟨1, _⟩ => (2, 0, 0)
    | ⟨2, _⟩ => (1, 1, 0)
    | ⟨3, _⟩ => (1, -1, 0)
    | ⟨4, _⟩ => (1, 0, 1)
    | ⟨5, _⟩ => (1, 0, -1)
  | .neg1 => match i with
    | ⟨0, _⟩ => (-1, 0, 0)
    | ⟨1, _⟩ => (-2, 0, 0)
    | ⟨2, _⟩ => (-1, 1, 0)
    | ⟨3, _⟩ => (-1, -1, 0)
    | ⟨4, _⟩ => (-1, 0, 1)
    | ⟨5, _⟩ => (-1, 0, -1)
  | .pos2 => match i with
    | ⟨0, _⟩ => (0, 1, 0)
    | ⟨1, _⟩ => (0, 2, 0)
    | ⟨2, _⟩ => (1, 1, 0)
    | ⟨3, _⟩ => (-1, 1, 0)
    | ⟨4, _⟩ => (0, 1, 1)
    | ⟨5, _⟩ => (0, 1, -1)
  | .neg2 => match i with
    | ⟨0, _⟩ => (0, -1, 0)
    | ⟨1, _⟩ => (0, -2, 0)
    | ⟨2, _⟩ => (1, -1, 0)
    | ⟨3, _⟩ => (-1, -1, 0)
    | ⟨4, _⟩ => (0, -1, 1)
    | ⟨5, _⟩ => (0, -1, -1)
  | .pos3 => match i with
    | ⟨0, _⟩ => (0, 0, 1)
    | ⟨1, _⟩ => (0, 0, 2)
    | ⟨2, _⟩ => (1, 0, 1)
    | ⟨3, _⟩ => (-1, 0, 1)
    | ⟨4, _⟩ => (0, 1, 1)
    | ⟨5, _⟩ => (0, -1, 1)
  | .neg3 => match i with
    | ⟨0, _⟩ => (0, 0, -1)
    | ⟨1, _⟩ => (0, 0, -2)
    | ⟨2, _⟩ => (1, 0, -1)
    | ⟨3, _⟩ => (-1, 0, -1)
    | ⟨4, _⟩ => (0, 1, -1)
    | ⟨5, _⟩ => (0, -1, -1)

/-- Nearest-neighbor adjacency sum on `ℤ³`. -/
def adjSum (u : Z3 → ℂ) (x : Z3) : ℂ :=
  u (z3Add x (dirVec .pos1)) + u (z3Add x (dirVec .neg1)) +
  u (z3Add x (dirVec .pos2)) + u (z3Add x (dirVec .neg2)) +
  u (z3Add x (dirVec .pos3)) + u (z3Add x (dirVec .neg3))

/-- The 3D discrete Schrödinger operator `((H - E) u)(x) = (V(x) - E) u(x) - ∑_{y ~ x} u(y)`. -/
def schrodingerOp (V : Z3 → ℂ) (E : ℂ) (u : Z3 → ℂ) (x : Z3) : ℂ :=
  (V x - E) * u x - adjSum u x

lemma schrodingerOp_translate (V : Z3 → ℂ) (E : ℂ) (u : Z3 → ℂ) (a x : Z3) :
    schrodingerOp (fun z => V (z3Add a z)) E (fun z => u (z3Add a z)) x =
      schrodingerOp V E u (z3Add a x) := by
  simp only [schrodingerOp, adjSum, z3Add_assoc]

/-- Decomposition of `u(z)` from `((H - E) u)(z + e) = 0` in terms of the 6 forward successors. -/
lemma schrodinger_forward_eq (V : Z3 → ℂ) (E : ℂ) (u : Z3 → ℂ) (e : Dir6) (z : Z3)
    (h0 : schrodingerOp V E u (z3Add z (dirVec e)) = 0) :
    u z = (V (z3Add z (dirVec e)) - E) * u (z3Add z (fwdStepVec e 0)) -
      (u (z3Add z (fwdStepVec e 1)) + u (z3Add z (fwdStepVec e 2)) +
       u (z3Add z (fwdStepVec e 3)) + u (z3Add z (fwdStepVec e 4)) +
       u (z3Add z (fwdStepVec e 5))) := by
  rcases z with ⟨z1, z2, z3⟩
  cases e <;>
    simp only [schrodingerOp, adjSum, dirVec, fwdStepVec, z3Add] at h0 ⊢ <;>
    (have hring : ∀ a b c d e f g : ℂ, a - (b + c + d + e + f + g) = 0 →
      ∀ (tag : Fin 6),
        (tag = 0 → b = a - (c + d + e + f + g)) ∧
        (tag = 1 → c = a - (b + d + e + f + g)) ∧
        (tag = 2 → d = a - (b + c + e + f + g)) ∧
        (tag = 3 → e = a - (b + c + d + f + g)) ∧
        (tag = 4 → f = a - (b + c + d + e + g)) ∧
        (tag = 5 → g = a - (b + c + d + e + f)) := by
      intro a b c d e f g h tag
      refine ⟨fun _ => by linear_combination -h, fun _ => by linear_combination -h,
              fun _ => by linear_combination -h, fun _ => by linear_combination -h,
              fun _ => by linear_combination -h, fun _ => by linear_combination -h⟩) <;>
    ring_nf at h0 ⊢ <;>
    linear_combination -h0

/-- **One-Step Propagation Lemma**:
If `((H - E) u)(z + e) = 0` and `2 + ‖E‖ + ‖V(z + e)‖ ≤ M`, then one of the 6 forward
successors `z' = z + fwdStepVec e i` satisfies `‖u z'‖ ≥ ‖u z‖ / (6 M)`. -/
theorem one_step_propagation (V : Z3 → ℂ) (E : ℂ) (u : Z3 → ℂ) (e : Dir6) (z : Z3) (M : ℝ)
    (h0 : schrodingerOp V E u (z3Add z (dirVec e)) = 0)
    (hM : 2 + ‖E‖ + ‖V (z3Add z (dirVec e))‖ ≤ M) :
    ∃ i : Fin 6, ‖u z‖ / (6 * M) ≤ ‖u (z3Add z (fwdStepVec e i))‖ := by
  have hMpos : 0 < M := by
    have h1 : 0 ≤ ‖E‖ := norm_nonneg E
    have h2 : 0 ≤ ‖V (z3Add z (dirVec e))‖ := norm_nonneg _
    linarith
  have hM1 : 1 ≤ M := by
    have h1 : 0 ≤ ‖E‖ := norm_nonneg E
    have h2 : 0 ≤ ‖V (z3Add z (dirVec e))‖ := norm_nonneg _
    linarith
  by_contra hcontra
  push Not at hcontra
  have heq := schrodinger_forward_eq V E u e z h0
  have hstep : ‖u z‖ ≤ (‖V (z3Add z (dirVec e))‖ + ‖E‖) * ‖u (z3Add z (fwdStepVec e 0))‖ +
      ‖u (z3Add z (fwdStepVec e 1))‖ + ‖u (z3Add z (fwdStepVec e 2))‖ +
      ‖u (z3Add z (fwdStepVec e 3))‖ + ‖u (z3Add z (fwdStepVec e 4))‖ +
      ‖u (z3Add z (fwdStepVec e 5))‖ := by
    rw [heq]
    calc ‖(V (z3Add z (dirVec e)) - E) * u (z3Add z (fwdStepVec e 0)) -
            (u (z3Add z (fwdStepVec e 1)) + u (z3Add z (fwdStepVec e 2)) +
             u (z3Add z (fwdStepVec e 3)) + u (z3Add z (fwdStepVec e 4)) +
             u (z3Add z (fwdStepVec e 5)))‖
        ≤ ‖(V (z3Add z (dirVec e)) - E) * u (z3Add z (fwdStepVec e 0))‖ +
            ‖u (z3Add z (fwdStepVec e 1)) + u (z3Add z (fwdStepVec e 2)) +
             u (z3Add z (fwdStepVec e 3)) + u (z3Add z (fwdStepVec e 4)) +
             u (z3Add z (fwdStepVec e 5))‖ := norm_sub_le _ _
      _ ≤ (‖V (z3Add z (dirVec e))‖ + ‖E‖) * ‖u (z3Add z (fwdStepVec e 0))‖ +
            (‖u (z3Add z (fwdStepVec e 1))‖ + ‖u (z3Add z (fwdStepVec e 2))‖ +
             ‖u (z3Add z (fwdStepVec e 3))‖ + ‖u (z3Add z (fwdStepVec e 4))‖ +
             ‖u (z3Add z (fwdStepVec e 5))‖) := by
          gcongr
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
          · linarith [
              norm_add_le (u (z3Add z (fwdStepVec e 1)) + u (z3Add z (fwdStepVec e 2)) +
                u (z3Add z (fwdStepVec e 3)) + u (z3Add z (fwdStepVec e 4)))
                (u (z3Add z (fwdStepVec e 5))),
              norm_add_le (u (z3Add z (fwdStepVec e 1)) + u (z3Add z (fwdStepVec e 2)) +
                u (z3Add z (fwdStepVec e 3))) (u (z3Add z (fwdStepVec e 4))),
              norm_add_le (u (z3Add z (fwdStepVec e 1)) + u (z3Add z (fwdStepVec e 2)))
                (u (z3Add z (fwdStepVec e 3))),
              norm_add_le (u (z3Add z (fwdStepVec e 1))) (u (z3Add z (fwdStepVec e 2)))]
      _ = _ := by ring
  have h0' := hcontra 0
  have h1' := hcontra 1
  have h2' := hcontra 2
  have h3' := hcontra 3
  have h4' := hcontra 4
  have h5' := hcontra 5
  have hcoeff : 0 ≤ ‖V (z3Add z (dirVec e))‖ + ‖E‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hmul0 : (‖V (z3Add z (dirVec e))‖ + ‖E‖) * ‖u (z3Add z (fwdStepVec e 0))‖ ≤
      (‖V (z3Add z (dirVec e))‖ + ‖E‖) * (‖u z‖ / (6 * M)) :=
    mul_le_mul_of_nonneg_left (le_of_lt h0') hcoeff
  have hlt : ‖u z‖ < (‖V (z3Add z (dirVec e))‖ + ‖E‖ + 5) * (‖u z‖ / (6 * M)) := by
    linarith
  have hbound : ‖V (z3Add z (dirVec e))‖ + ‖E‖ + 5 ≤ 6 * M := by linarith
  have hdiv_nn : 0 ≤ ‖u z‖ / (6 * M) := div_nonneg (norm_nonneg _) (by positivity)
  have hle : (‖V (z3Add z (dirVec e))‖ + ‖E‖ + 5) * (‖u z‖ / (6 * M)) ≤
      (6 * M) * (‖u z‖ / (6 * M)) := mul_le_mul_of_nonneg_right hbound hdiv_nn
  have hcancel : (6 * M) * (‖u z‖ / (6 * M)) = ‖u z‖ := by
    field_simp
  linarith

/-- Properties of every single forward step `fwdStepVec e i`. -/
lemma fwdStepVec_props (e : Dir6) (i : Fin 6) :
    1 ≤ dirDot e (fwdStepVec e i) ∧
    dirDot e (fwdStepVec e i) ≤ 2 ∧
    transverseL1 e (fwdStepVec e i) ≤ dirDot e (fwdStepVec e i) := by
  cases e <;> fin_cases i <;> simp [fwdStepVec, dirDot, transverseL1]

lemma dirDot_z3Add (e : Dir6) (x y : Z3) :
    dirDot e (z3Add x y) = dirDot e x + dirDot e y := by
  cases e <;> simp [dirDot, z3Add] <;> ring

lemma dirDot_z3Sub (e : Dir6) (x y : Z3) :
    dirDot e (z3Sub x y) = dirDot e x - dirDot e y := by
  cases e <;> simp [dirDot, z3Sub] <;> ring

lemma dirDot_zero (e : Dir6) : dirDot e z3Zero = 0 := by
  cases e <;> simp [dirDot, z3Zero]

lemma transverseL1_nonneg (e : Dir6) (v : Z3) : 0 ≤ transverseL1 e v := by
  cases e <;> simp only [transverseL1] <;> positivity

lemma transverseL1_z3Add_le (e : Dir6) (x y : Z3) :
    transverseL1 e (z3Add x y) ≤ transverseL1 e x + transverseL1 e y := by
  cases e <;> simp only [transverseL1, z3Add] <;>
    linarith [abs_add_le x.1 y.1, abs_add_le x.2.1 y.2.1, abs_add_le x.2.2 y.2.2]

lemma transverseL1_zero (e : Dir6) : transverseL1 e z3Zero = 0 := by
  cases e <;> simp [transverseL1, z3Zero]

/-- For any lattice point in the forward cone `transverseL1 e v ≤ dirDot e v`,
its `ℓ^∞` norm equals its dominant coordinate `dirDot e v`. -/
lemma lInfNorm_eq_dirDot_of_cone (e : Dir6) (v : Z3)
    (hcone : transverseL1 e v ≤ dirDot e v) :
    lInfNorm v = dirDot e v := by
  have htnn := transverseL1_nonneg e v
  apply le_antisymm
  · rw [lInfNorm_le_iff]
    cases e <;> simp only [transverseL1, dirDot] at hcone htnn ⊢
    · exact ⟨by rw [abs_of_nonneg (by linarith)], by linarith [abs_nonneg v.2.2], by linarith [abs_nonneg v.2.1]⟩
    · exact ⟨by rw [abs_of_nonpos (by linarith)], by linarith [abs_nonneg v.2.2], by linarith [abs_nonneg v.2.1]⟩
    · exact ⟨by linarith [abs_nonneg v.2.2], by rw [abs_of_nonneg (by linarith)], by linarith [abs_nonneg v.1]⟩
    · exact ⟨by linarith [abs_nonneg v.2.2], by rw [abs_of_nonpos (by linarith)], by linarith [abs_nonneg v.1]⟩
    · exact ⟨by linarith [abs_nonneg v.2.1], by linarith [abs_nonneg v.1], by rw [abs_of_nonneg (by linarith)]⟩
    · exact ⟨by linarith [abs_nonneg v.2.1], by linarith [abs_nonneg v.1], by rw [abs_of_nonpos (by linarith)]⟩
  · unfold lInfNorm
    cases e <;> simp only [dirDot]
    · exact le_trans (le_abs_self v.1) (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (neg_le_abs v.1) (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (le_abs_self v.2.1) (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans (neg_le_abs v.2.1) (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans (le_abs_self v.2.2) (le_max_right _ _)
    · exact le_trans (neg_le_abs v.2.2) (le_max_right _ _)

/-- A forward path from `z3Zero` in direction `e` of length at least `T`. -/
structure FwdPath (e : Dir6) where
  pts : ℕ → Z3
  start : pts 0 = z3Zero
  step : ∀ k, ∃ i : Fin 6, pts (k + 1) = z3Add (pts k) (fwdStepVec e i)

/-- **Segment Cone Invariant**:
Along any forward path, for all `i ≤ j`, transverse `ℓ^1` increment is bounded by
dominant progress increment, and dominant progress increases by 1 or 2 per step. -/
lemma FwdPath.segment_cone {e : Dir6} (p : FwdPath e) :
    ∀ {i j : ℕ}, i ≤ j →
      transverseL1 e (z3Sub (p.pts j) (p.pts i)) ≤ dirDot e (z3Sub (p.pts j) (p.pts i)) := by
  intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero =>
    simp only [add_zero]
    have hsub : z3Sub (p.pts i) (p.pts i) = z3Zero := by
      rcases p.pts i with ⟨a, b, c⟩
      simp [z3Sub, z3Zero]
    rw [hsub, transverseL1_zero, dirDot_zero]
  | succ d ih =>
    obtain ⟨idx, hidx⟩ := p.step (i + d)
    have hdecomp : z3Sub (p.pts (i + d + 1)) (p.pts i) =
        z3Add (z3Sub (p.pts (i + d)) (p.pts i)) (fwdStepVec e idx) := by
      rw [hidx]
      rcases p.pts (i + d) with ⟨a1, a2, a3⟩
      rcases p.pts i with ⟨b1, b2, b3⟩
      rcases fwdStepVec e idx with ⟨c1, c2, c3⟩
      simp only [z3Sub, z3Add]
      exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hstep := (fwdStepVec_props e idx).2.2
    rw [show i + (d + 1) = i + d + 1 by omega, hdecomp, dirDot_z3Add]
    exact le_trans (transverseL1_z3Add_le e _ _) (add_le_add ih hstep)

/-- Global cone invariant from the origin: `transverseL1 e (p.pts k) ≤ dirDot e (p.pts k)`. -/
lemma FwdPath.cone {e : Dir6} (p : FwdPath e) (k : ℕ) :
    transverseL1 e (p.pts k) ≤ dirDot e (p.pts k) := by
  have h := p.segment_cone (Nat.zero_le k)
  rw [p.start] at h
  have hsub : z3Sub (p.pts k) z3Zero = p.pts k := by
    rcases p.pts k with ⟨a, b, c⟩
    simp [z3Sub, z3Zero]
  rwa [hsub] at h

lemma FwdPath.lInfNorm_eq {e : Dir6} (p : FwdPath e) (k : ℕ) :
    lInfNorm (p.pts k) = dirDot e (p.pts k) :=
  lInfNorm_eq_dirDot_of_cone e (p.pts k) (p.cone k)

lemma FwdPath.progress_step {e : Dir6} (p : FwdPath e) (k : ℕ) :
    dirDot e (p.pts k) + 1 ≤ dirDot e (p.pts (k + 1)) ∧
    dirDot e (p.pts (k + 1)) ≤ dirDot e (p.pts k) + 2 := by
  obtain ⟨idx, hidx⟩ := p.step k
  rw [hidx, dirDot_z3Add]
  have hp := fwdStepVec_props e idx
  omega

lemma FwdPath.progress_ge_index {e : Dir6} (p : FwdPath e) (k : ℕ) :
    (k : ℤ) ≤ dirDot e (p.pts k) := by
  induction k with
  | zero => rw [p.start, dirDot_zero]; rfl
  | succ k ih =>
    have hs := (p.progress_step k).1
    omega

/-- For any target integer progress `s : ℕ`, there is a step `k ≤ s` reaching progress
in `[s, s + 1]`. -/
lemma FwdPath.hit_target {e : Dir6} (p : FwdPath e) (s : ℕ) :
    ∃ k ≤ s, (s : ℤ) ≤ dirDot e (p.pts k) ∧ dirDot e (p.pts k) ≤ (s : ℤ) + 1 := by
  induction s with
  | zero =>
    refine ⟨0, le_rfl, ?_, ?_⟩ <;> (rw [p.start, dirDot_zero]; omega)
  | succ s ih =>
    obtain ⟨k, hks, hlo, hhi⟩ := ih
    by_cases hreach : (s + 1 : ℤ) ≤ dirDot e (p.pts k)
    · exact ⟨k, by omega, hreach, by omega⟩
    · have heq : dirDot e (p.pts k) = (s : ℤ) := by omega
      have hs := p.progress_step k
      exact ⟨k + 1, by omega, by omega, by omega⟩

/-- Existence of a forward path from `0` in direction `e` that obeys the `(6 M)⁻¹`
amplitude lower bound up to any progress `< budget` (whenever `(H - E) u = 0` on `Q_budget(0)`). -/
theorem exists_propagating_fwdPath (V : Z3 → ℂ) (E : ℂ) (u : Z3 → ℂ) (e : Dir6)
    (budget : ℕ) (M : ℝ) (hMpos : 0 < M)
    (hsol : ∀ y ∈ cubeFinset budget z3Zero,
      schrodingerOp V E u y = 0 ∧ 2 + ‖E‖ + ‖V y‖ ≤ M) :
    ∃ p : FwdPath e, ∀ k : ℕ,
      (∀ r < k, dirDot e (p.pts r) < (budget : ℤ)) →
      (6 * M) ^ (-(k : ℤ)) * ‖u z3Zero‖ ≤ ‖u (p.pts k)‖ := by
  -- Define the next-step choice function inductively.
  have hnext : ∀ z : Z3, ∃ i : Fin 6,
      (lInfNorm (z3Add z (dirVec e)) ≤ (budget : ℤ) →
        ‖u z‖ / (6 * M) ≤ ‖u (z3Add z (fwdStepVec e i))‖) := by
    intro z
    by_cases hz : lInfNorm (z3Add z (dirVec e)) ≤ (budget : ℤ)
    · have hmem : z3Add z (dirVec e) ∈ cubeFinset budget z3Zero := by
        rw [mem_cubeFinset_iff, lInfDist_zero_right]
        exact hz
      obtain ⟨h0, hM⟩ := hsol _ hmem
      obtain ⟨i, hi⟩ := one_step_propagation V E u e z M h0 hM
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose chooseIdx hchoose using hnext
  let pts : ℕ → Z3 := Nat.rec z3Zero (fun _ z => z3Add z (fwdStepVec e (chooseIdx z)))
  let p : FwdPath e := {
    pts := pts
    start := rfl
    step := fun k => ⟨chooseIdx (pts k), rfl⟩
  }
  refine ⟨p, ?_⟩
  intro k
  induction k with
  | zero =>
    intro _
    simp [p, pts]
  | succ k ih =>
    intro hlt
    have hk_ih : (6 * M) ^ (-(k : ℤ)) * ‖u z3Zero‖ ≤ ‖u (p.pts k)‖ :=
      ih (fun r hr => hlt r (Nat.lt_succ_of_lt hr))
    have hk_lt : dirDot e (p.pts k) < (budget : ℤ) := hlt k (Nat.lt_succ_self k)
    have hz_cone : transverseL1 e (z3Add (p.pts k) (dirVec e)) ≤
        dirDot e (z3Add (p.pts k) (dirVec e)) := by
      have hc := p.cone k
      have hdir : dirDot e (dirVec e) = 1 ∧ transverseL1 e (dirVec e) = 0 := by
        cases e <;> simp [dirDot, dirVec, transverseL1]
      rw [dirDot_z3Add, hdir.1]
      have htri := transverseL1_z3Add_le e (p.pts k) (dirVec e)
      rw [hdir.2, add_zero] at htri
      omega
    have hz_norm : lInfNorm (z3Add (p.pts k) (dirVec e)) ≤ (budget : ℤ) := by
      rw [lInfNorm_eq_dirDot_of_cone e _ hz_cone, dirDot_z3Add]
      have hdir : dirDot e (dirVec e) = 1 := by cases e <;> simp [dirDot, dirVec]
      omega
    have hstep_amp : ‖u (p.pts k)‖ / (6 * M) ≤ ‖u (p.pts (k + 1))‖ :=
      hchoose (p.pts k) hz_norm
    have h6M : 0 < 6 * M := by positivity
    calc (6 * M) ^ (-((k + 1 : ℕ) : ℤ)) * ‖u z3Zero‖
        = ((6 * M) ^ (-(k : ℤ)) * ‖u z3Zero‖) / (6 * M) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (ne_of_gt h6M),
              zpow_neg_one, div_eq_mul_inv]
          ring
      _ ≤ ‖u (p.pts k)‖ / (6 * M) := div_le_div_of_nonneg_right hk_ih (le_of_lt h6M)
      _ ≤ ‖u (p.pts (k + 1))‖ := hstep_amp

/-- The 4 transverse directions perpendicular to `±e₁`. -/
def transDir : Fin 4 → Dir6
  | ⟨0, _⟩ => .pos2
  | ⟨1, _⟩ => .neg2
  | ⟨2, _⟩ => .pos3
  | ⟨3, _⟩ => .neg3

/-- **Core Transverse Separation Lemma**:
Along a single `+e₁` forward path `p`, at progress `s ≥ 25 m` (`m ≥ 200`),
two transverse cone points `w₁, w₂` in DISTINCT transverse directions `d₁ ≠ d₂`
cannot BOTH lie within `ℓ^∞` distance `2 m` of points on `p`. -/
lemma not_both_close_to_pos1_path {m s : ℕ} (hm : 200 ≤ m) (hs : 25 * m ≤ s)
    (p : FwdPath .pos1)
    {a b : Fin 4} (hab : a ≠ b)
    {w₁ w₂ : Z3}
    (hw₁_lo : (s : ℤ) ≤ dirDot (transDir a) w₁)
    (hw₁_hi : dirDot (transDir a) w₁ ≤ (s : ℤ) + 1)
    (hw₁_cone : transverseL1 (transDir a) w₁ ≤ dirDot (transDir a) w₁)
    (hw₂_lo : (s : ℤ) ≤ dirDot (transDir b) w₂)
    (hw₂_hi : dirDot (transDir b) w₂ ≤ (s : ℤ) + 1)
    (hw₂_cone : transverseL1 (transDir b) w₂ ≤ dirDot (transDir b) w₂)
    {i j : ℕ}
    (hi : lInfDist w₁ (p.pts i) ≤ 2 * (m : ℤ))
    (hj : lInfDist w₂ (p.pts j) ≤ 2 * (m : ℤ)) : False := by
  have ⟨hi1, hi2, hi3⟩ := (lInfDist_le_iff w₁ (p.pts i) (2 * (m : ℤ))).1 hi
  have ⟨hj1, hj2, hj3⟩ := (lInfDist_le_iff w₂ (p.pts j) (2 * (m : ℤ))).1 hj
  have hpi_cone := p.cone i
  have hpj_cone := p.cone j
  simp only [transverseL1, dirDot] at hpi_cone hpj_cone
  have hseg : |(p.pts i).2.1 - (p.pts j).2.1| + |(p.pts i).2.2 - (p.pts j).2.2| ≤
      |(p.pts i).1 - (p.pts j).1| := by
    rcases le_total i j with hij | hji
    · have h := p.segment_cone hij
      simp only [transverseL1, dirDot, z3Sub] at h
      rw [abs_sub_comm (p.pts i).2.1, abs_sub_comm (p.pts i).2.2, abs_sub_comm (p.pts i).1]
      exact le_trans h (le_abs_self _)
    · have h := p.segment_cone hji
      simp only [transverseL1, dirDot, z3Sub] at h
      exact le_trans h (le_abs_self _)
  -- Extract bounds on (p.pts i).1 and (p.pts j).1 and the transverse difference between w₁ and w₂
  have hpi_bounds : (s : ℤ) - 2 * (m : ℤ) ≤ (p.pts i).1 ∧ (p.pts i).1 ≤ (s : ℤ) + 1 + 2 * (m : ℤ) := by
    have h1 := abs_le.1 hi1
    have h2 := abs_le.1 hi2
    have h3 := abs_le.1 hi3
    fin_cases a <;>
      simp only [transDir, dirDot, transverseL1] at hw₁_lo hw₁_hi hw₁_cone <;>
      have := le_abs_self w₁.1 <;> have := neg_le_abs w₁.1 <;>
      have := le_abs_self (p.pts i).2.1 <;> have := neg_le_abs (p.pts i).2.1 <;>
      have := le_abs_self (p.pts i).2.2 <;> have := neg_le_abs (p.pts i).2.2 <;>
      have := abs_nonneg w₁.2.1 <;> have := abs_nonneg w₁.2.2 <;>
      have := abs_nonneg (p.pts i).2.1 <;> have := abs_nonneg (p.pts i).2.2 <;>
      constructor <;> linarith
  have hpj_bounds : (s : ℤ) - 2 * (m : ℤ) ≤ (p.pts j).1 ∧ (p.pts j).1 ≤ (s : ℤ) + 1 + 2 * (m : ℤ) := by
    have h1 := abs_le.1 hj1
    have h2 := abs_le.1 hj2
    have h3 := abs_le.1 hj3
    fin_cases b <;>
      simp only [transDir, dirDot, transverseL1] at hw₂_lo hw₂_hi hw₂_cone <;>
      have := le_abs_self w₂.1 <;> have := neg_le_abs w₂.1 <;>
      have := le_abs_self (p.pts j).2.1 <;> have := neg_le_abs (p.pts j).2.1 <;>
      have := le_abs_self (p.pts j).2.2 <;> have := neg_le_abs (p.pts j).2.2 <;>
      have := abs_nonneg w₂.2.1 <;> have := abs_nonneg w₂.2.2 <;>
      have := abs_nonneg (p.pts j).2.1 <;> have := abs_nonneg (p.pts j).2.2 <;>
      constructor <;> linarith
  have h1diff : |(p.pts i).1 - (p.pts j).1| ≤ 4 * (m : ℤ) + 1 := by
    rw [abs_le]; constructor <;> linarith
  have h2ub : |w₁.2.1 - w₂.2.1| ≤ 8 * (m : ℤ) + 1 := by
    have htri1 := abs_sub_le w₁.2.1 (p.pts i).2.1 w₂.2.1
    have htri2 := abs_sub_le (p.pts i).2.1 (p.pts j).2.1 w₂.2.1
    rw [abs_sub_comm (p.pts j).2.1 w₂.2.1] at htri2
    have := abs_nonneg ((p.pts i).2.2 - (p.pts j).2.2)
    linarith
  have h3ub : |w₁.2.2 - w₂.2.2| ≤ 8 * (m : ℤ) + 1 := by
    have htri1 := abs_sub_le w₁.2.2 (p.pts i).2.2 w₂.2.2
    have htri2 := abs_sub_le (p.pts i).2.2 (p.pts j).2.2 w₂.2.2
    rw [abs_sub_comm (p.pts j).2.2 w₂.2.2] at htri2
    have := abs_nonneg ((p.pts i).2.1 - (p.pts j).2.1)
    linarith
  -- w₁.1 ≥ s - 4m and w₂.1 ≥ s - 4m
  have hw1_x : (s : ℤ) - 4 * (m : ℤ) ≤ w₁.1 := by
    have := (abs_le.1 hi1).1; linarith
  have hw2_x : (s : ℤ) - 4 * (m : ℤ) ≤ w₂.1 := by
    have := (abs_le.1 hj1).1; linarith
  have h2ub' := abs_le.1 h2ub
  have h3ub' := abs_le.1 h3ub
  have hw1_x_abs : (s : ℤ) - 4 * (m : ℤ) ≤ |w₁.1| := le_trans hw1_x (le_abs_self w₁.1)
  have hw2_x_abs : (s : ℤ) - 4 * (m : ℤ) ≤ |w₂.1| := le_trans hw2_x (le_abs_self w₂.1)
  have hs_big : 12 * (m : ℤ) + 2 < (s : ℤ) := by omega
  fin_cases a <;> fin_cases b
  all_goals first
    | exact hab rfl
    | (simp only [transDir, dirDot, transverseL1] at hw₁_lo hw₁_hi hw₁_cone hw₂_lo hw₂_hi hw₂_cone;
       have := le_abs_self w₁.2.1; have := neg_le_abs w₁.2.1;
       have := le_abs_self w₁.2.2; have := neg_le_abs w₁.2.2;
       have := le_abs_self w₂.2.1; have := neg_le_abs w₂.2.1;
       have := le_abs_self w₂.2.2; have := neg_le_abs w₂.2.2;
       linarith)

/-- Reflected `+e₁` path built from a `-e₁` forward path. -/
def FwdPath.reflectNeg1 (p : FwdPath .neg1) : FwdPath .pos1 where
  pts := fun k => reflect1 (p.pts k)
  start := by simp [p.start, reflect1, z3Zero]
  step := fun k => by
    obtain ⟨idx, hidx⟩ := p.step k
    refine ⟨idx, ?_⟩
    rw [hidx]
    rcases p.pts k with ⟨a, b, c⟩
    fin_cases idx <;> simp [reflect1, z3Add, fwdStepVec] <;> omega

/-- Same transverse separation lemma for a `-e₁` forward path (by reflection). -/
lemma not_both_close_to_neg1_path {m s : ℕ} (hm : 200 ≤ m) (hs : 25 * m ≤ s)
    (p : FwdPath .neg1)
    {a b : Fin 4} (hab : a ≠ b)
    {w₁ w₂ : Z3}
    (hw₁_lo : (s : ℤ) ≤ dirDot (transDir a) w₁)
    (hw₁_hi : dirDot (transDir a) w₁ ≤ (s : ℤ) + 1)
    (hw₁_cone : transverseL1 (transDir a) w₁ ≤ dirDot (transDir a) w₁)
    (hw₂_lo : (s : ℤ) ≤ dirDot (transDir b) w₂)
    (hw₂_hi : dirDot (transDir b) w₂ ≤ (s : ℤ) + 1)
    (hw₂_cone : transverseL1 (transDir b) w₂ ≤ dirDot (transDir b) w₂)
    {i j : ℕ}
    (hi : lInfDist w₁ (p.pts i) ≤ 2 * (m : ℤ))
    (hj : lInfDist w₂ (p.pts j) ≤ 2 * (m : ℤ)) : False := by
  have hdot : ∀ (d : Fin 4) (w : Z3), dirDot (transDir d) (reflect1 w) = dirDot (transDir d) w := by
    intro d w; fin_cases d <;> simp [transDir, dirDot, reflect1]
  have htr : ∀ (d : Fin 4) (w : Z3),
      transverseL1 (transDir d) (reflect1 w) = transverseL1 (transDir d) w := by
    intro d w; fin_cases d <;> simp [transDir, transverseL1, reflect1]
  exact not_both_close_to_pos1_path hm hs p.reflectNeg1 hab
    (by rwa [hdot]) (by rwa [hdot]) (by rwa [htr, hdot])
    (by rwa [hdot]) (by rwa [hdot]) (by rwa [htr, hdot])
    (by simpa [FwdPath.reflectNeg1, lInfDist_reflect1] using hi)
    (by simpa [FwdPath.reflectNeg1, lInfDist_reflect1] using hj)

/-- Pigeonhole on `Fin 4`: if at most one index fails predicate `P` and at most one index
fails predicate `Q`, then at least one index satisfies both `P` and `Q`. -/
lemma fin4_pigeonhole {P Q : Fin 4 → Prop}
    (hP : ∀ a b : Fin 4, ¬P a → ¬P b → a = b)
    (hQ : ∀ a b : Fin 4, ¬Q a → ¬Q b → a = b) :
    ∃ a : Fin 4, P a ∧ Q a := by
  by_contra h
  push Not at h
  -- Every index in Fin 4 fails either P or Q
  have hfail : ∀ i : Fin 4, ¬P i ∨ ¬Q i := fun i => by
    by_cases hp : P i
    · exact Or.inr (h i hp)
    · exact Or.inl hp
  rcases hfail 0 with h0 | h0 <;>
  rcases hfail 1 with h1 | h1 <;>
  rcases hfail 2 with h2 | h2 <;>
  rcases hfail 3 with h3 | h3
  all_goals first
    | exact absurd (hP _ _ h0 h1) (by decide)
    | exact absurd (hP _ _ h0 h2) (by decide)
    | exact absurd (hP _ _ h1 h2) (by decide)
    | exact absurd (hQ _ _ h0 h1) (by decide)
    | exact absurd (hQ _ _ h0 h2) (by decide)
    | exact absurd (hQ _ _ h1 h2) (by decide)

/-- **101-Cube Disjoint Packing Lemma (origin-centered)**:
For `m ≥ 200` and `n = 100 * m`, if `(H - E) u = 0` and `2 + ‖E‖ + ‖V y‖ ≤ M` on `Q_n(0)`,
there exist 101 centers `c : Fin 101 → Z3` whose closed `Q_m` cubes are pairwise disjoint,
all contained in `Q_n(0)`, and each satisfies `‖u (c i)‖ ≥ (6 M)^{-n} ‖u 0‖`. -/
theorem packing_101_cubes_zero (V : Z3 → ℂ) (E : ℂ) (u : Z3 → ℂ)
    (m : ℕ) (hm : 200 ≤ m) (M : ℝ)
    (hsol : ∀ y ∈ cubeFinset (100 * m) z3Zero,
      schrodingerOp V E u y = 0 ∧ 2 + ‖E‖ + ‖V y‖ ≤ M) :
    ∃ c : Fin 101 → Z3,
      (∀ i : Fin 101, cubeFinset m (c i) ⊆ cubeFinset (100 * m) z3Zero) ∧
      (∀ i j : Fin 101, i ≠ j → Disjoint (cubeFinset m (c i)) (cubeFinset m (c j))) ∧
      (∀ i : Fin 101, (6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u z3Zero‖ ≤ ‖u (c i)‖) := by
  have hMpos : 0 < M := by
    have h0 := (hsol z3Zero (self_mem_cubeFinset _ _)).2
    have h1 : 0 ≤ ‖E‖ := norm_nonneg E
    have h2 : 0 ≤ ‖V z3Zero‖ := norm_nonneg _
    linarith
  have h6M_ge1 : (1 : ℝ) ≤ 6 * M := by
    have h0 := (hsol z3Zero (self_mem_cubeFinset _ _)).2
    have h1 : 0 ≤ ‖E‖ := norm_nonneg E
    have h2 : 0 ≤ ‖V z3Zero‖ := norm_nonneg _
    linarith
  -- Helper to extract the first point hitting target `s < 100 * m` with amplitude bound
  have hhit_amp : ∀ (e : Dir6) (p : FwdPath e),
      (∀ k, (∀ r < k, dirDot e (p.pts r) < ((100 * m : ℕ) : ℤ)) →
        (6 * M) ^ (-(k : ℤ)) * ‖u z3Zero‖ ≤ ‖u (p.pts k)‖) →
      ∀ (s : ℕ), s < 100 * m →
        ∃ k ≤ s, (s : ℤ) ≤ dirDot e (p.pts k) ∧ dirDot e (p.pts k) ≤ (s : ℤ) + 1 ∧
          (6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u z3Zero‖ ≤ ‖u (p.pts k)‖ := by
    intro e p hp s hs
    -- Take the FIRST k such that dirDot e (p.pts k) ≥ s
    have hex : ∃ k, (s : ℤ) ≤ dirDot e (p.pts k) := by
      obtain ⟨k, _, hlo, _⟩ := p.hit_target s
      exact ⟨k, hlo⟩
    let k := Nat.find hex
    have hk_ge : (s : ℤ) ≤ dirDot e (p.pts k) := Nat.find_spec hex
    have hk_min : ∀ r < k, dirDot e (p.pts r) < (s : ℤ) := fun r hr => by
      have := Nat.find_min hex hr
      omega
    have hk_le_s : k ≤ s := by
      by_contra hgt
      push Not at hgt
      have h1 := p.progress_ge_index s
      have h2 := hk_min s hgt
      omega
    have hk_hi : dirDot e (p.pts k) ≤ (s : ℤ) + 1 := by
      cases hk0 : k with
      | zero =>
        rw [p.start, dirDot_zero]
        omega
      | succ k' =>
        have hlt' : dirDot e (p.pts k') < (s : ℤ) := hk_min k' (by omega)
        have hstep := (p.progress_step k').2
        omega
    have hamp_k : (6 * M) ^ (-(k : ℤ)) * ‖u z3Zero‖ ≤ ‖u (p.pts k)‖ :=
      hp k (fun r hr => lt_trans (hk_min r hr) (by exact_mod_cast hs))
    have hpow_le : (6 * M) ^ (-((100 * m : ℕ) : ℤ)) ≤ (6 * M) ^ (-(k : ℤ)) :=
      zpow_le_zpow_right₀ h6M_ge1 (by omega)
    refine ⟨k, hk_le_s, hk_ge, hk_hi, ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) hamp_k
  -- Obtain the 6 propagating forward paths
  obtain ⟨pPos1, hpPos1⟩ := exists_propagating_fwdPath V E u .pos1 (100 * m) M hMpos hsol
  obtain ⟨pNeg1, hpNeg1⟩ := exists_propagating_fwdPath V E u .neg1 (100 * m) M hMpos hsol
  have htransPaths : ∀ d : Fin 4, ∃ p : FwdPath (transDir d),
      ∀ k, (∀ r < k, dirDot (transDir d) (p.pts r) < ((100 * m : ℕ) : ℤ)) →
        (6 * M) ^ (-(k : ℤ)) * ‖u z3Zero‖ ≤ ‖u (p.pts k)‖ :=
    fun d => exists_propagating_fwdPath V E u (transDir d) (100 * m) M hMpos hsol
  choose pTrans hpTrans using htransPaths
  -- Select the 49 centers along +e₁ and 49 centers along -e₁
  have hpos_sel : ∀ j : Fin 49, ∃ k ≤ (j.1 + 1) * (2 * m + 2),
      (((j.1 + 1) * (2 * m + 2) : ℕ) : ℤ) ≤ dirDot .pos1 (pPos1.pts k) ∧
      dirDot .pos1 (pPos1.pts k) ≤ (((j.1 + 1) * (2 * m + 2) : ℕ) : ℤ) + 1 ∧
      (6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u z3Zero‖ ≤ ‖u (pPos1.pts k)‖ :=
    fun j => hhit_amp .pos1 pPos1 hpPos1 ((j.1 + 1) * (2 * m + 2)) (by have := j.2; nlinarith)
  choose kPos hkPos_le hkPos_lo hkPos_hi hkPos_amp using hpos_sel
  have hneg_sel : ∀ j : Fin 49, ∃ k ≤ (j.1 + 1) * (2 * m + 2),
      (((j.1 + 1) * (2 * m + 2) : ℕ) : ℤ) ≤ dirDot .neg1 (pNeg1.pts k) ∧
      dirDot .neg1 (pNeg1.pts k) ≤ (((j.1 + 1) * (2 * m + 2) : ℕ) : ℤ) + 1 ∧
      (6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u z3Zero‖ ≤ ‖u (pNeg1.pts k)‖ :=
    fun j => hhit_amp .neg1 pNeg1 hpNeg1 ((j.1 + 1) * (2 * m + 2)) (by have := j.2; nlinarith)
  choose kNeg hkNeg_le hkNeg_lo hkNeg_hi hkNeg_amp using hneg_sel
  -- Select transverse center at s = 50 m and s = 25 m
  have htrans_pick : ∀ (s : ℕ), 25 * m ≤ s → s ≤ 50 * m →
      ∃ (w : Z3),
        (s : ℤ) ≤ lInfNorm w ∧ lInfNorm w ≤ (s : ℤ) + 1 ∧
        (∀ r, 2 * (m : ℤ) < lInfDist w (pPos1.pts r)) ∧
        (∀ r, 2 * (m : ℤ) < lInfDist w (pNeg1.pts r)) ∧
        (6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u z3Zero‖ ≤ ‖u w‖ := by
    intro s hs_lo hs_hi
    have hsel : ∀ d : Fin 4, ∃ k ≤ s,
        (s : ℤ) ≤ dirDot (transDir d) ((pTrans d).pts k) ∧
        dirDot (transDir d) ((pTrans d).pts k) ≤ (s : ℤ) + 1 ∧
        (6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u z3Zero‖ ≤ ‖u ((pTrans d).pts k)‖ :=
      fun d => hhit_amp (transDir d) (pTrans d) (hpTrans d) s (by omega)
    choose kT _ hkT_lo hkT_hi hkT_amp using hsel
    let wT : Fin 4 → Z3 := fun d => (pTrans d).pts (kT d)
    have hP : ∀ a b : Fin 4,
        ¬(∀ r, 2 * (m : ℤ) < lInfDist (wT a) (pPos1.pts r)) →
        ¬(∀ r, 2 * (m : ℤ) < lInfDist (wT b) (pPos1.pts r)) → a = b := by
      intro a b ha hb
      by_contra hab
      push Not at ha hb
      obtain ⟨r1, hr1⟩ := ha
      obtain ⟨r2, hr2⟩ := hb
      exact not_both_close_to_pos1_path hm hs_lo pPos1 hab
        (hkT_lo a) (hkT_hi a) ((pTrans a).cone (kT a))
        (hkT_lo b) (hkT_hi b) ((pTrans b).cone (kT b)) hr1 hr2
    have hQ : ∀ a b : Fin 4,
        ¬(∀ r, 2 * (m : ℤ) < lInfDist (wT a) (pNeg1.pts r)) →
        ¬(∀ r, 2 * (m : ℤ) < lInfDist (wT b) (pNeg1.pts r)) → a = b := by
      intro a b ha hb
      by_contra hab
      push Not at ha hb
      obtain ⟨r1, hr1⟩ := ha
      obtain ⟨r2, hr2⟩ := hb
      exact not_both_close_to_neg1_path hm hs_lo pNeg1 hab
        (hkT_lo a) (hkT_hi a) ((pTrans a).cone (kT a))
        (hkT_lo b) (hkT_hi b) ((pTrans b).cone (kT b)) hr1 hr2
    obtain ⟨d, hdPos, hdNeg⟩ := fin4_pigeonhole hP hQ
    refine ⟨wT d, ?_, ?_, hdPos, hdNeg, hkT_amp d⟩
    · rw [(pTrans d).lInfNorm_eq (kT d)]; exact hkT_lo d
    · rw [(pTrans d).lInfNorm_eq (kT d)]; exact hkT_hi d
  obtain ⟨t50, ht50_lo, ht50_hi, ht50_pos, ht50_neg, ht50_amp⟩ :=
    htrans_pick (50 * m) (by omega) le_rfl
  obtain ⟨t25, ht25_lo, ht25_hi, ht25_pos, ht25_neg, ht25_amp⟩ :=
    htrans_pick (25 * m) le_rfl (by omega)
  -- Assemble the 101 centers:
  -- 0 => origin
  -- 1..49 => +e₁ centers
  -- 50..98 => -e₁ centers
  -- 99 => t50
  -- 100 => t25
  let c : Fin 101 → Z3 := fun idx =>
    if h0 : idx.1 = 0 then z3Zero
    else if h1 : idx.1 ≤ 49 then pPos1.pts (kPos ⟨idx.1 - 1, by omega⟩)
    else if h2 : idx.1 ≤ 98 then pNeg1.pts (kNeg ⟨idx.1 - 50, by omega⟩)
    else if h3 : idx.1 = 99 then t50
    else t25
  -- Prove pairwise distance > 2m for all i ≠ j
  have hdist : ∀ i j : Fin 101, i ≠ j → 2 * (m : ℤ) < lInfDist (c i) (c j) := by
    have haux : ∀ i j : Fin 101, i.1 < j.1 → 2 * (m : ℤ) < lInfDist (c i) (c j) := by
      intro i j hij
      dsimp only [c]
      split_ifs with hi0 hj0 hi1 hj1 hi2 hj2 hi3 hj3
      all_goals try omega
      · -- 0 vs +e₁
        have hlo := hkPos_lo ⟨j.1 - 1, by omega⟩
        have hnorm := pPos1.lInfNorm_eq (kPos ⟨j.1 - 1, by omega⟩)
        rw [lInfDist_comm, lInfDist_zero_right, hnorm]
        push_cast at hlo
        nlinarith
      · -- 0 vs -e₁
        have hlo := hkNeg_lo ⟨j.1 - 50, by omega⟩
        have hnorm := pNeg1.lInfNorm_eq (kNeg ⟨j.1 - 50, by omega⟩)
        rw [lInfDist_comm, lInfDist_zero_right, hnorm]
        push_cast at hlo
        nlinarith
      · -- 0 vs t50
        rw [lInfDist_comm, lInfDist_zero_right]
        omega
      · -- 0 vs t25
        rw [lInfDist_comm, lInfDist_zero_right]
        omega
      · -- +e₁ vs +e₁
        have hhi := hkPos_hi ⟨i.1 - 1, by omega⟩
        have hlo := hkPos_lo ⟨j.1 - 1, by omega⟩
        simp only [dirDot] at hhi hlo
        push_cast at hhi hlo
        have hsub : |(pPos1.pts (kPos ⟨i.1 - 1, by omega⟩)).1 -
            (pPos1.pts (kPos ⟨j.1 - 1, by omega⟩)).1| ≤
            lInfDist (pPos1.pts (kPos ⟨i.1 - 1, by omega⟩))
                     (pPos1.pts (kPos ⟨j.1 - 1, by omega⟩)) :=
          ((lInfDist_le_iff _ _ _).1 le_rfl).1
        have hdiff : ((i.1 - 1 : ℕ) : ℤ) + 1 ≤ ((j.1 - 1 : ℕ) : ℤ) := by omega
        have habs : (pPos1.pts (kPos ⟨j.1 - 1, by omega⟩)).1 -
            (pPos1.pts (kPos ⟨i.1 - 1, by omega⟩)).1 ≤
            |(pPos1.pts (kPos ⟨i.1 - 1, by omega⟩)).1 -
            (pPos1.pts (kPos ⟨j.1 - 1, by omega⟩)).1| := by
          rw [abs_sub_comm]; exact le_abs_self _
        nlinarith
      · -- +e₁ vs -e₁
        have hlo1 := hkPos_lo ⟨i.1 - 1, by omega⟩
        have hlo2 := hkNeg_lo ⟨j.1 - 50, by omega⟩
        simp only [dirDot] at hlo1 hlo2
        push_cast at hlo1 hlo2
        have hsub : |(pPos1.pts (kPos ⟨i.1 - 1, by omega⟩)).1 -
            (pNeg1.pts (kNeg ⟨j.1 - 50, by omega⟩)).1| ≤
            lInfDist (pPos1.pts (kPos ⟨i.1 - 1, by omega⟩))
                     (pNeg1.pts (kNeg ⟨j.1 - 50, by omega⟩)) :=
          ((lInfDist_le_iff _ _ _).1 le_rfl).1
        have habs : (pPos1.pts (kPos ⟨i.1 - 1, by omega⟩)).1 -
            (pNeg1.pts (kNeg ⟨j.1 - 50, by omega⟩)).1 ≤
            |(pPos1.pts (kPos ⟨i.1 - 1, by omega⟩)).1 -
            (pNeg1.pts (kNeg ⟨j.1 - 50, by omega⟩)).1| := le_abs_self _
        nlinarith
      · -- +e₁ vs t50
        rw [lInfDist_comm]
        exact ht50_pos _
      · -- +e₁ vs t25
        rw [lInfDist_comm]
        exact ht25_pos _
      · -- -e₁ vs -e₁
        have hhi := hkNeg_hi ⟨i.1 - 50, by omega⟩
        have hlo := hkNeg_lo ⟨j.1 - 50, by omega⟩
        simp only [dirDot] at hhi hlo
        push_cast at hhi hlo
        have hsub : |(pNeg1.pts (kNeg ⟨i.1 - 50, by omega⟩)).1 -
            (pNeg1.pts (kNeg ⟨j.1 - 50, by omega⟩)).1| ≤
            lInfDist (pNeg1.pts (kNeg ⟨i.1 - 50, by omega⟩))
                     (pNeg1.pts (kNeg ⟨j.1 - 50, by omega⟩)) :=
          ((lInfDist_le_iff _ _ _).1 le_rfl).1
        have hdiff : ((i.1 - 50 : ℕ) : ℤ) + 1 ≤ ((j.1 - 50 : ℕ) : ℤ) := by omega
        have habs : (pNeg1.pts (kNeg ⟨i.1 - 50, by omega⟩)).1 -
            (pNeg1.pts (kNeg ⟨j.1 - 50, by omega⟩)).1 ≤
            |(pNeg1.pts (kNeg ⟨i.1 - 50, by omega⟩)).1 -
            (pNeg1.pts (kNeg ⟨j.1 - 50, by omega⟩)).1| := le_abs_self _
        nlinarith
      · -- -e₁ vs t50
        rw [lInfDist_comm]
        exact ht50_neg _
      · -- -e₁ vs t25
        rw [lInfDist_comm]
        exact ht25_neg _
      · -- t50 vs t25
        have hrev := lInfDist_reverse_triangle t50 t25
        omega
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact haux i j hlt
    · rw [lInfDist_comm]; exact haux j i hgt
  refine ⟨c, ?_, ?_, ?_⟩
  · -- Containment in Q_{100m}(0)
    intro i
    apply cubeFinset_subset_of_lInfDist
    rw [lInfDist_zero_right]
    dsimp only [c]
    split_ifs with h0 h1 h2 h3
    · simp [lInfNorm, z3Zero]; omega
    · rw [pPos1.lInfNorm_eq]
      have hhi := hkPos_hi ⟨i.1 - 1, by omega⟩
      have hle49 : ((i.1 - 1 : ℕ) + 1 : ℤ) ≤ 49 := by omega
      push_cast at hhi ⊢
      nlinarith
    · rw [pNeg1.lInfNorm_eq]
      have hhi := hkNeg_hi ⟨i.1 - 50, by omega⟩
      have hle49 : ((i.1 - 50 : ℕ) + 1 : ℤ) ≤ 49 := by omega
      push_cast at hhi ⊢
      nlinarith
    · omega
    · omega
  · -- Pairwise disjointness
    intro i j hij
    exact cubeFinset_disjoint_of_lInfDist (hdist i j hij)
  · -- Amplitude lower bound
    intro i
    dsimp only [c]
    split_ifs with h0 h1 h2 h3
    · have hpow : (6 * M) ^ (-((100 * m : ℕ) : ℤ)) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ h6M_ge1 (show (-((100 * m : ℕ) : ℤ)) ≤ 0 by omega)
      nlinarith [norm_nonneg (u z3Zero)]
    · exact hkPos_amp ⟨i.1 - 1, by omega⟩
    · exact hkNeg_amp ⟨i.1 - 50, by omega⟩
    · exact ht50_amp
    · exact ht25_amp

/-- **101-Cube Disjoint Packing Lemma (arbitrary center `x : Z3`)**. -/
theorem packing_101_cubes (V : Z3 → ℂ) (E : ℂ) (u : Z3 → ℂ) (x : Z3)
    (m : ℕ) (hm : 200 ≤ m) (M : ℝ)
    (hsol : ∀ y ∈ cubeFinset (100 * m) x,
      schrodingerOp V E u y = 0 ∧ 2 + ‖E‖ + ‖V y‖ ≤ M) :
    ∃ c : Fin 101 → Z3,
      (∀ i : Fin 101, cubeFinset m (c i) ⊆ cubeFinset (100 * m) x) ∧
      (∀ i j : Fin 101, i ≠ j → Disjoint (cubeFinset m (c i)) (cubeFinset m (c j))) ∧
      (∀ i : Fin 101, (6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u x‖ ≤ ‖u (c i)‖) := by
  let V' : Z3 → ℂ := fun z => V (z3Add x z)
  let u' : Z3 → ℂ := fun z => u (z3Add x z)
  have hsol' : ∀ y ∈ cubeFinset (100 * m) z3Zero,
      schrodingerOp V' E u' y = 0 ∧ 2 + ‖E‖ + ‖V' y‖ ≤ M := by
    intro y hy
    have hmem : z3Add x y ∈ cubeFinset (100 * m) x := by
      rw [mem_cubeFinset_iff] at hy ⊢
      rw [lInfDist_zero_right] at hy
      rw [show lInfDist (z3Add x y) x = lInfNorm y by
        unfold lInfDist; rw [z3Add_sub_cancel]]
      exact hy
    rw [schrodingerOp_translate]
    exact hsol _ hmem
  obtain ⟨c0, hsub0, hdisj0, hamp0⟩ := packing_101_cubes_zero V' E u' m hm M hsol'
  refine ⟨fun i => z3Add x (c0 i), ?_, ?_, ?_⟩
  · intro i y hy
    rw [mem_cubeFinset_iff] at hy ⊢
    have hy' : z3Sub y x ∈ cubeFinset m (c0 i) := by
      rw [mem_cubeFinset_iff]
      have htr := lInfDist_translate x (z3Sub y x) (c0 i)
      rw [z3Sub_add_cancel] at htr
      rwa [htr] at hy
    have hsub := hsub0 i hy'
    rw [mem_cubeFinset_iff, lInfDist_zero_right] at hsub
    exact hsub
  · intro i j hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    have hyi' : z3Sub y x ∈ cubeFinset m (c0 i) := by
      rw [mem_cubeFinset_iff] at hyi ⊢
      have htr := lInfDist_translate x (z3Sub y x) (c0 i)
      rw [z3Sub_add_cancel] at htr
      rwa [htr] at hyi
    have hyj' : z3Sub y x ∈ cubeFinset m (c0 j) := by
      rw [mem_cubeFinset_iff] at hyj ⊢
      have htr := lInfDist_translate x (z3Sub y x) (c0 j)
      rw [z3Sub_add_cancel] at htr
      rwa [htr] at hyj
    exact Finset.disjoint_left.1 (hdisj0 i j hij) hyi' hyj'
  · intro i
    have h := hamp0 i
    simpa [u', z3Add_zero_right] using h

/-- **Multi-Scale `101^j` Tree Recursion**:
On `Q_{200 · 100^j}(x)`, there exist `101^j` distinct sites `y` with
`‖u y‖ ≥ (6 M)^{-2 n} ‖u x‖` where `n = 200 · 100^j`. -/
theorem multiscale_101_tree (V : Z3 → ℂ) (E : ℂ) (u : Z3 → ℂ) (M : ℝ) :
    ∀ (j : ℕ) (x : Z3),
      (∀ y ∈ cubeFinset (200 * 100 ^ j) x,
        schrodingerOp V E u y = 0 ∧ 2 + ‖E‖ + ‖V y‖ ≤ M) →
      ∃ S : Finset Z3,
        S ⊆ cubeFinset (200 * 100 ^ j) x ∧
        S.card = 101 ^ j ∧
        ∀ y ∈ S, (6 * M) ^ (-((2 * (200 * 100 ^ j) : ℕ) : ℤ)) * ‖u x‖ ≤ ‖u y‖ := by
  intro j
  induction j with
  | zero =>
    intro x hsol
    have h6M_ge1 : (1 : ℝ) ≤ 6 * M := by
      have h0 := (hsol x (self_mem_cubeFinset _ _)).2
      have h1 : 0 ≤ ‖E‖ := norm_nonneg E
      have h2 : 0 ≤ ‖V x‖ := norm_nonneg _
      linarith
    refine ⟨{x}, Finset.singleton_subset_iff.2 (self_mem_cubeFinset _ _), by simp, ?_⟩
    intro y hy
    rw [Finset.mem_singleton.1 hy]
    have hpow : (6 * M) ^ (-((2 * (200 * 100 ^ 0) : ℕ) : ℤ)) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ h6M_ge1 (show (-((2 * (200 * 100 ^ 0) : ℕ) : ℤ)) ≤ 0 by omega)
    nlinarith [norm_nonneg (u x)]
  | succ j ih =>
    intro x hsol
    let m := 200 * 100 ^ j
    have hnm : 200 * 100 ^ (j + 1) = 100 * m := by
      dsimp only [m]; ring
    have hm200 : 200 ≤ m := by
      dsimp only [m]
      have h1 : 1 ≤ 100 ^ j := Nat.one_le_pow j 100 (by norm_num)
      omega
    have hsol' : ∀ y ∈ cubeFinset (100 * m) x,
        schrodingerOp V E u y = 0 ∧ 2 + ‖E‖ + ‖V y‖ ≤ M := by
      rwa [← hnm]
    have h6M_ge1 : (1 : ℝ) ≤ 6 * M := by
      have h0 := (hsol x (self_mem_cubeFinset _ _)).2
      have h1 : 0 ≤ ‖E‖ := norm_nonneg E
      have h2 : 0 ≤ ‖V x‖ := norm_nonneg _
      linarith
    have h6M_pos : (0 : ℝ) < 6 * M := by linarith
    obtain ⟨c, hsub_c, hdisj_c, hamp_c⟩ := packing_101_cubes V E u x m hm200 M hsol'
    -- Apply induction hypothesis inside each of the 101 disjoint subcubes Q_m(c i)
    have hchild : ∀ i : Fin 101, ∃ S : Finset Z3,
        S ⊆ cubeFinset m (c i) ∧ S.card = 101 ^ j ∧
        ∀ y ∈ S, (6 * M) ^ (-((2 * m : ℕ) : ℤ)) * ‖u (c i)‖ ≤ ‖u y‖ :=
      fun i => ih (c i) (fun y hy => hsol' y (hsub_c i hy))
    choose S_c hS_sub hS_card hS_amp using hchild
    let S := (Finset.univ : Finset (Fin 101)).biUnion S_c
    have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 101))) S_c := by
      intro i _ k _ hik
      exact Disjoint.mono (hS_sub i) (hS_sub k) (hdisj_c i k hik)
    refine ⟨S, ?_, ?_, ?_⟩
    · intro y hy
      rw [hnm]
      obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.1 hy
      exact hsub_c i (hS_sub i hyi)
    · rw [Finset.card_biUnion hS_disj]
      simp [hS_card, pow_succ']
    · intro y hy
      obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.1 hy
      have h1 := hS_amp i y hyi
      have h2 := hamp_c i
      have hcomb : (6 * M) ^ (-((2 * m : ℕ) : ℤ)) *
          ((6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u x‖) ≤ ‖u y‖ := by
        calc (6 * M) ^ (-((2 * m : ℕ) : ℤ)) * ((6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u x‖)
            ≤ (6 * M) ^ (-((2 * m : ℕ) : ℤ)) * ‖u (c i)‖ :=
              mul_le_mul_of_nonneg_left h2 (zpow_nonneg (le_of_lt h6M_pos) _)
          _ ≤ ‖u y‖ := h1
      have hexp : (-((2 * (200 * 100 ^ (j + 1)) : ℕ) : ℤ)) ≤
          (-((2 * m : ℕ) : ℤ)) + (-((100 * m : ℕ) : ℤ)) := by
        rw [hnm]; omega
      have hpow_le : (6 * M) ^ (-((2 * (200 * 100 ^ (j + 1)) : ℕ) : ℤ)) ≤
          (6 * M) ^ (-((2 * m : ℕ) : ℤ)) * (6 * M) ^ (-((100 * m : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (ne_of_gt h6M_pos)]
        exact zpow_le_zpow_right₀ h6M_ge1 hexp
      calc (6 * M) ^ (-((2 * (200 * 100 ^ (j + 1)) : ℕ) : ℤ)) * ‖u x‖
          ≤ ((6 * M) ^ (-((2 * m : ℕ) : ℤ)) * (6 * M) ^ (-((100 * m : ℕ) : ℤ))) * ‖u x‖ :=
            mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ = (6 * M) ^ (-((2 * m : ℕ) : ℤ)) * ((6 * M) ^ (-((100 * m : ℕ) : ℤ)) * ‖u x‖) := by ring
        _ ≤ ‖u y‖ := hcomb

/-- Exact superlinear exponent inequality: `log(101) / log(100) > 1.001`. -/
theorem log_101_div_log_100_gt : (1001 : ℝ) / 1000 < Real.log 101 / Real.log 100 := by
  have hlog100 : (0 : ℝ) < Real.log 100 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000) hlog100]
  -- By Bernoulli: (1 + 1/100)^100 ≥ 2, so (101/100)^1000 ≥ 2^10 = 1024 > 100.
  have hbern : (2 : ℝ) ≤ ((1 : ℝ) + 1 / 100) ^ 100 := by
    have h := one_add_mul_le_pow (a := (1 : ℝ) / 100) (by norm_num) 100
    linarith
  have hpow : (100 : ℝ) < ((101 : ℝ) / 100) ^ 1000 := by
    have h10 : (2 : ℝ) ^ 10 ≤ (((1 : ℝ) + 1 / 100) ^ 100) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hbern 10
    have heq : (((1 : ℝ) + 1 / 100) ^ 100) ^ 10 = ((101 : ℝ) / 100) ^ 1000 := by
      rw [show (1 : ℝ) + 1 / 100 = 101 / 100 by norm_num, ← pow_mul]
    rw [heq] at h10
    exact lt_of_lt_of_le (by norm_num : (100 : ℝ) < (2 : ℝ) ^ 10) h10
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 100) hpow
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hlog
  push_cast at hlog
  linarith

/-- Consequence: `100 ^ (1.001) < 101`. -/
lemma rpow_100_1001_lt_101 : (100 : ℝ) ^ ((1001 : ℝ) / 1000) < 101 := by
  have hlog := log_101_div_log_100_gt
  have hlog100 : (0 : ℝ) < Real.log 100 := Real.log_pos (by norm_num)
  have hmul : (1001 : ℝ) / 1000 * Real.log 100 < Real.log 101 := by
    rwa [lt_div_iff₀ hlog100] at hlog
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 100)]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 101)]
  exact Real.exp_lt_exp.2 (by linarith)

/-- **Deterministic Superlinear 3D Unique-Continuation Certificate**:
Unconditionally, with explicit absolute constant `c = 20000 ^ (-1.001) > 0`,
for EVERY `n : ℕ`, `x : Z3`, `V : Z3 → ℂ`, `E : ℂ`, `u : Z3 → ℂ`, `M : ℝ`,
if `(H - E) u = 0` and `2 + ‖E‖ + ‖V y‖ ≤ M` on `Q_n(x)`, then there are at least
`c · n^{1.001}` distinct points `y ∈ Q_n(x)` with `‖u y‖ ≥ (6 M)^{-2 n} ‖u x‖`. -/
theorem deterministic_superlinear_propagation (V : Z3 → ℂ) (E : ℂ) (u : Z3 → ℂ)
    (n : ℕ) (x : Z3) (M : ℝ)
    (hsol : ∀ y ∈ cubeFinset n x, schrodingerOp V E u y = 0 ∧ 2 + ‖E‖ + ‖V y‖ ≤ M) :
    ∃ S : Finset Z3,
      S ⊆ cubeFinset n x ∧
      (20000 : ℝ) ^ (-((1001 : ℝ) / 1000)) * (n : ℝ) ^ ((1001 : ℝ) / 1000) ≤ (S.card : ℝ) ∧
      ∀ y ∈ S, (6 * M) ^ (-((2 * n : ℕ) : ℤ)) * ‖u x‖ ≤ ‖u y‖ := by
  have h6M_ge1 : (1 : ℝ) ≤ 6 * M := by
    have h0 := (hsol x (self_mem_cubeFinset _ _)).2
    have h1 : 0 ≤ ‖E‖ := norm_nonneg E
    have h2 : 0 ≤ ‖V x‖ := norm_nonneg _
    linarith
  by_cases hn : n < 200
  · -- Small cube n < 200: use S = {x}
    refine ⟨{x}, Finset.singleton_subset_iff.2 (self_mem_cubeFinset _ _), ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      have hn_le : (n : ℝ) ≤ 20000 := by exact_mod_cast (by omega : n ≤ 20000)
      have h1 : (n : ℝ) ^ ((1001 : ℝ) / 1000) ≤ (20000 : ℝ) ^ ((1001 : ℝ) / 1000) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
      calc (20000 : ℝ) ^ (-((1001 : ℝ) / 1000)) * (n : ℝ) ^ ((1001 : ℝ) / 1000)
          ≤ (20000 : ℝ) ^ (-((1001 : ℝ) / 1000)) * (20000 : ℝ) ^ ((1001 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num) _)
        _ = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 20000)]
            simp
    · intro y hy
      rw [Finset.mem_singleton.1 hy]
      have hpow : (6 * M) ^ (-((2 * n : ℕ) : ℤ)) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ h6M_ge1 (show (-((2 * n : ℕ) : ℤ)) ≤ 0 by omega)
      nlinarith [norm_nonneg (u x)]
  · -- Large cube n ≥ 200: pick largest j with 200 * 100^j ≤ n
    push Not at hn
    have hex_gt : ∃ k : ℕ, n < 200 * 100 ^ k := by
      refine ⟨n + 1, ?_⟩
      have hpow : n + 1 < 100 ^ (n + 1) :=
        lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by norm_num) (n + 1))
      omega
    let k := Nat.find hex_gt
    have hk_gt : n < 200 * 100 ^ k := Nat.find_spec hex_gt
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq] at hk_gt
      omega
    let j := k - 1
    have hj_succ : j + 1 = k := by omega
    have hj_le : 200 * 100 ^ j ≤ n := by
      have hmin := Nat.find_min hex_gt (show j < k by omega)
      omega
    have hj_lt : n < 20000 * 100 ^ j := by
      have : 200 * 100 ^ k = 20000 * 100 ^ j := by
        rw [← hj_succ, pow_succ]
        ring
      omega
    have hsol_j : ∀ y ∈ cubeFinset (200 * 100 ^ j) x,
        schrodingerOp V E u y = 0 ∧ 2 + ‖E‖ + ‖V y‖ ≤ M :=
      fun y hy => hsol y (cubeFinset_mono hj_le hy)
    obtain ⟨S, hS_sub, hS_card, hS_amp⟩ := multiscale_101_tree V E u M j x hsol_j
    refine ⟨S, Finset.Subset.trans hS_sub (cubeFinset_mono hj_le), ?_, ?_⟩
    · rw [hS_card]
      have hn_div : (n : ℝ) / 20000 ≤ (100 : ℝ) ^ j := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20000)]
        have hlt_r : (n : ℝ) < (20000 : ℝ) * (100 : ℝ) ^ j := by exact_mod_cast hj_lt
        linarith
      have hdiv_rpow : (20000 : ℝ) ^ (-((1001 : ℝ) / 1000)) * (n : ℝ) ^ ((1001 : ℝ) / 1000) =
          ((n : ℝ) / 20000) ^ ((1001 : ℝ) / 1000) := by
        rw [Real.div_rpow (Nat.cast_nonneg n) (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 20000), div_eq_inv_mul]
        ring
      rw [hdiv_rpow]
      have h1 : ((n : ℝ) / 20000) ^ ((1001 : ℝ) / 1000) ≤
          ((100 : ℝ) ^ j) ^ ((1001 : ℝ) / 1000) :=
        Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg n) (by norm_num)) hn_div (by norm_num)
      have h2 : ((100 : ℝ) ^ j) ^ ((1001 : ℝ) / 1000) =
          ((100 : ℝ) ^ ((1001 : ℝ) / 1000)) ^ j := by
        rw [← Real.rpow_natCast (100 : ℝ) j, ← Real.rpow_mul (by norm_num),
            mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have h3 : ((100 : ℝ) ^ ((1001 : ℝ) / 1000)) ^ j ≤ (101 : ℝ) ^ j :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) (le_of_lt rpow_100_1001_lt_101) j
      have hcast : ((101 ^ j : ℕ) : ℝ) = (101 : ℝ) ^ j := by norm_cast
      rw [hcast]
      exact le_trans h1 (by rw [h2]; exact h3)
    · intro y hy
      have hamp := hS_amp y hy
      have hpow_le : (6 * M) ^ (-((2 * n : ℕ) : ℤ)) ≤
          (6 * M) ^ (-((2 * (200 * 100 ^ j) : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ h6M_ge1 (by omega)
      exact le_trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) hamp

/-!
## Part II: Rational Projection, Finite-Rank Toggle Identities & Involution Bound

-/

section LinearAlgebraCore

/-- Standard complex `ℓ²` inner product `⟨u, v⟩ = ∑ i, conj(u i) * v i`. -/
def l2Inner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i : ι, star (u i) * v i

/-- Squared `ℓ²` norm `‖v‖₂² = ∑ i, ‖v i‖²`. -/
noncomputable def l2NormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖v i‖ ^ 2

/-- Euclidean `ℓ²` norm `‖v‖₂ = √(∑ i, ‖v i‖²)`. -/
noncomputable def l2Norm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  Real.sqrt (l2NormSq v)

/-- Imaginary-part matrix `(F - Fᴴ) / (2i)`. -/
noncomputable def imMat {ι : Type*} (F : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 * Complex.I)⁻¹ • (F - Fᴴ)

lemma l2NormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma l2Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : l2Norm v ^ 2 = l2NormSq v :=
  Real.sq_sqrt (l2NormSq_nonneg v)

lemma l2NormSq_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    l2NormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : ‖v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h i (Finset.mem_univ i)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hi)
  · intro h
    subst h
    simp [l2NormSq]

lemma l2Norm_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    l2Norm v = 0 ↔ v = 0 := by
  rw [l2Norm, Real.sqrt_eq_zero (l2NormSq_nonneg v), l2NormSq_eq_zero_iff]

lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.normSq_apply, Complex.sq_norm]
  · rw [Complex.ofReal_im]; simp; ring

lemma l2Inner_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    l2Inner v v = (l2NormSq v : ℂ) := by
  simp only [l2Inner, l2NormSq, star_mul_self_eq_normSq, Complex.ofReal_sum]

lemma l2Inner_self_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (l2Inner v v).re = l2NormSq v := by
  rw [l2Inner_self, Complex.ofReal_re]

lemma l2Inner_conj_symm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (l2Inner u v) = l2Inner v u := by
  simp only [l2Inner, star_sum, star_mul', star_star, mul_comm]

lemma l2Inner_add_left {ι : Type*} [Fintype ι] (u₁ u₂ v : ι → ℂ) :
    l2Inner (u₁ + u₂) v = l2Inner u₁ v + l2Inner u₂ v := by
  simp only [l2Inner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

lemma l2Inner_add_right {ι : Type*} [Fintype ι] (u v₁ v₂ : ι → ℂ) :
    l2Inner u (v₁ + v₂) = l2Inner u v₁ + l2Inner u v₂ := by
  simp only [l2Inner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma l2Inner_sub_left {ι : Type*} [Fintype ι] (u₁ u₂ v : ι → ℂ) :
    l2Inner (u₁ - u₂) v = l2Inner u₁ v - l2Inner u₂ v := by
  simp only [l2Inner, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

lemma l2Inner_sub_right {ι : Type*} [Fintype ι] (u v₁ v₂ : ι → ℂ) :
    l2Inner u (v₁ - v₂) = l2Inner u v₁ - l2Inner u v₂ := by
  simp only [l2Inner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma l2Inner_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (u v : ι → ℂ) :
    l2Inner u (c • v) = c * l2Inner u v := by
  simp only [l2Inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma l2Inner_mulVec_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (u : m → ℂ) (v : n → ℂ) :
    l2Inner u (M *ᵥ v) = l2Inner (Mᴴ *ᵥ u) v := by
  simp only [l2Inner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Cauchy–Schwarz inequality for `l2Inner`: `‖⟨u, v⟩‖ ≤ ‖u‖₂ · ‖v‖₂`. -/
lemma norm_l2Inner_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖l2Inner u v‖ ≤ l2Norm u * l2Norm v := by
  have h1 : ‖l2Inner u v‖ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ := by
    calc ‖∑ i : ι, star (u i) * v i‖
        ≤ ∑ i : ι, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_star]
  have hcs : (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 ≤ l2NormSq u * l2NormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h2 : ∑ i : ι, ‖u i‖ * ‖v i‖ ≤ l2Norm u * l2Norm v := by
    rw [l2Norm, l2Norm, ← Real.sqrt_mul (l2NormSq_nonneg u)]
    exact Real.le_sqrt_of_sq_le hcs
  exact le_trans h1 h2

/-- Triangle inequality for `l2Norm`: `‖u + v‖₂ ≤ ‖u‖₂ + ‖v‖₂`. -/
lemma l2Norm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  have hsq : l2NormSq (u + v) ≤ (l2Norm u + l2Norm v) ^ 2 := by
    have hre : l2NormSq (u + v) = l2NormSq u + l2NormSq v + 2 * (l2Inner u v).re := by
      have h : (l2NormSq (u + v) : ℂ) =
          (l2NormSq u : ℂ) + l2Inner u v + (l2Inner v u + (l2NormSq v : ℂ)) := by
        rw [← l2Inner_self, l2Inner_add_left, l2Inner_add_right, l2Inner_add_right,
            l2Inner_self, l2Inner_self]
      have h' := congrArg Complex.re h
      have hsym : (l2Inner v u).re = (l2Inner u v).re := by
        rw [← l2Inner_conj_symm u v]; simp
      simp only [Complex.ofReal_re, Complex.add_re] at h'
      linarith
    have hcs : (l2Inner u v).re ≤ l2Norm u * l2Norm v :=
      le_trans (Complex.re_le_norm _) (norm_l2Inner_le u v)
    rw [hre, add_sq, l2Norm_sq, l2Norm_sq]
    linarith
  exact Real.sqrt_le_iff.2 ⟨add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v), hsq⟩

lemma l2Norm_neg {ι : Type*} [Fintype ι] (u : ι → ℂ) : l2Norm (-u) = l2Norm u := by
  simp [l2Norm, l2NormSq]

lemma l2Norm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    l2Norm (u - v) ≤ l2Norm u + l2Norm v := by
  rw [sub_eq_add_neg]
  exact le_trans (l2Norm_add_le u (-v)) (by rw [l2Norm_neg])

lemma l2Norm_sub_ge {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    l2Norm u - l2Norm v ≤ l2Norm (u - v) := by
  have h := l2Norm_add_le (u - v) v
  rw [sub_add_cancel] at h
  linarith

/-- For any Hermitian matrix `Dᴴ = D`, the quadratic form `⟨u, D u⟩` is real (`im = 0`). -/
lemma l2Inner_hermitian_im_zero {ι : Type*} [Fintype ι] {D : Matrix ι ι ℂ}
    (hD : Dᴴ = D) (u : ι → ℂ) : (l2Inner u (D *ᵥ u)).im = 0 := by
  have hstar : star (l2Inner u (D *ᵥ u)) = l2Inner u (D *ᵥ u) := by
    calc star (l2Inner u (D *ᵥ u))
        = l2Inner (D *ᵥ u) u := l2Inner_conj_symm _ _
      _ = l2Inner (Dᴴ *ᵥ u) u := by rw [hD]
      _ = l2Inner u (D *ᵥ u) := (l2Inner_mulVec_conjTranspose D u u).symm
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Quadratic form identity for `imMat F = (F - Fᴴ) / (2i)`:
`⟨v, (imMat F) v⟩ = (Im ⟨v, F v⟩ : ℂ)`. -/
lemma l2Inner_imMat {ι : Type*} [Fintype ι] (F : Matrix ι ι ℂ) (v : ι → ℂ) :
    l2Inner v (imMat F *ᵥ v) = ((l2Inner v (F *ᵥ v)).im : ℂ) := by
  have h1 : imMat F *ᵥ v = (2 * Complex.I)⁻¹ • (F *ᵥ v - Fᴴ *ᵥ v) := by
    rw [imMat, Matrix.smul_mulVec, Matrix.sub_mulVec]
  rw [h1, l2Inner_smul_right, l2Inner_sub_right]
  have h2 : l2Inner v (Fᴴ *ᵥ v) = star (l2Inner v (F *ᵥ v)) := by
    rw [l2Inner_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose, l2Inner_conj_symm]
  rw [h2]
  set z := l2Inner v (F *ᵥ v)
  have hsub : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [hsub]
  have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hne]

lemma imMat_conjTranspose {ι : Type*} (F : Matrix ι ι ℂ) : (imMat F)ᴴ = imMat F := by
  ext i j
  simp only [imMat, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, star_mul', star_sub, star_inv₀, Complex.star_def,
    Complex.conj_conj, map_ofNat, Complex.conj_I]
  ring

/-- **Column-Injectivity ⇒ Invertible Gram Matrix**:
If `A.mulVec` is injective, then `Aᴴ * A` has unit determinant. -/
theorem gram_isUnit_det_of_injective {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (hinj : Function.Injective A.mulVec) :
    IsUnit (Aᴴ * A).det := by
  have hG_inj : Function.Injective (Aᴴ * A).mulVecLin := by
    intro u v huv
    have hdiff : (Aᴴ * A) *ᵥ (u - v) = 0 := by
      change (Aᴴ * A).mulVecLin (u - v) = 0
      rw [map_sub, huv, sub_self]
    have hinner : l2Inner (u - v) ((Aᴴ * A) *ᵥ (u - v)) = 0 := by
      rw [hdiff]; simp [l2Inner]
    rw [← Matrix.mulVec_mulVec, l2Inner_mulVec_conjTranspose,
        Matrix.conjTranspose_conjTranspose, l2Inner_self] at hinner
    have hnorm0 : l2NormSq (A *ᵥ (u - v)) = 0 := Complex.ofReal_eq_zero.1 hinner
    have hAv0 : A *ᵥ (u - v) = 0 := (l2NormSq_eq_zero_iff _).1 hnorm0
    have hAu : A *ᵥ u = A *ᵥ v := by
      have : A *ᵥ u - A *ᵥ v = 0 := by rwa [← Matrix.mulVec_sub]
      exact sub_eq_zero.1 this
    exact hinj hAu
  have hbij : Function.Bijective (Aᴴ * A).mulVecLin :=
    ⟨hG_inj, LinearMap.injective_iff_surjective.1 hG_inj⟩
  let e := LinearEquiv.ofBijective (Aᴴ * A).mulVecLin hbij
  let B : Matrix n n ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hcomp : ∀ v : n → ℂ, (B * (Aᴴ * A)) *ᵥ v = v := fun v => by
    rw [← Matrix.mulVec_mulVec]
    change Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap) (e v) = v
    rw [Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply v
  have hBA : B * (Aᴴ * A) = 1 := by
    ext i j
    have h := congrFun (hcomp (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hdet : (Aᴴ * A).det * B.det = 1 := by
    rw [mul_comm, ← Matrix.det_mul, hBA, Matrix.det_one]
  exact isUnit_iff_exists_inv.2 ⟨B.det, hdet⟩

/-- Orthogonal projection `P_E = I - A (Aᴴ A)⁻¹ Aᴴ`. -/
noncomputable def orthProj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) : Matrix m m ℂ :=
  1 - A * (Aᴴ * A)⁻¹ * Aᴴ

lemma gram_inv_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (hG : IsUnit (Aᴴ * A).det) :
    ((Aᴴ * A)⁻¹)ᴴ = (Aᴴ * A)⁻¹ := by
  have hGherm : (Aᴴ * A)ᴴ = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hmul : (Aᴴ * A) * ((Aᴴ * A)⁻¹)ᴴ = 1 := by
    calc (Aᴴ * A) * ((Aᴴ * A)⁻¹)ᴴ
        = (Aᴴ * A)ᴴ * ((Aᴴ * A)⁻¹)ᴴ := by rw [hGherm]
      _ = ((Aᴴ * A)⁻¹ * (Aᴴ * A))ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = (1 : Matrix n n ℂ)ᴴ := by rw [Matrix.nonsing_inv_mul _ hG]
      _ = 1 := Matrix.conjTranspose_one
  calc ((Aᴴ * A)⁻¹)ᴴ
      = 1 * ((Aᴴ * A)⁻¹)ᴴ := (Matrix.one_mul _).symm
    _ = ((Aᴴ * A)⁻¹ * (Aᴴ * A)) * ((Aᴴ * A)⁻¹)ᴴ := by rw [Matrix.nonsing_inv_mul _ hG]
    _ = (Aᴴ * A)⁻¹ * ((Aᴴ * A) * ((Aᴴ * A)⁻¹)ᴴ) := Matrix.mul_assoc _ _ _
    _ = (Aᴴ * A)⁻¹ := by rw [hmul, Matrix.mul_one]

/-- Exact annihilation: `P_E * A = 0`. -/
theorem orthProj_mul_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (hG : IsUnit (Aᴴ * A).det) :
    orthProj A * A = 0 := by
  unfold orthProj
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hG, Matrix.mul_one, sub_self]

/-- `P_E` is Hermitian: `P_Eᴴ = P_E`. -/
theorem orthProj_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (hG : IsUnit (Aᴴ * A).det) :
    (orthProj A)ᴴ = orthProj A := by
  unfold orthProj
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      gram_inv_conjTranspose A hG, Matrix.mul_assoc]

/-- `P_E` is idempotent: `P_E² = P_E`. -/
theorem orthProj_idempotent {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (hG : IsUnit (Aᴴ * A).det) :
    orthProj A * orthProj A = orthProj A := by
  have hPA := orthProj_mul_right A hG
  calc orthProj A * orthProj A
      = orthProj A * (1 - A * (Aᴴ * A)⁻¹ * Aᴴ) := rfl
    _ = orthProj A - orthProj A * (A * (Aᴴ * A)⁻¹ * Aᴴ) := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = orthProj A - ((orthProj A * A) * (Aᴴ * A)⁻¹) * Aᴴ := by
        simp only [Matrix.mul_assoc]
    _ = orthProj A := by rw [hPA, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- **Projected Rational Test Annihilation & Error Formula**:
If `Y * A = 0` and `B = Y₀ * P_E`, then `B * A = 0` and `B - Y = (Y₀ - Y) * P_E`. -/
theorem projected_approx_annihilates {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (Y Y₀ : Matrix k m ℂ)
    (hG : IsUnit (Aᴴ * A).det) (hYA : Y * A = 0) :
    (Y₀ * orthProj A) * A = 0 ∧
    Y₀ * orthProj A - Y = (Y₀ - Y) * orthProj A := by
  have hYP : Y * orthProj A = Y := by
    unfold orthProj
    rw [Matrix.mul_sub, Matrix.mul_one]
    have h0 : Y * (A * (Aᴴ * A)⁻¹ * Aᴴ) = 0 := by
      calc Y * (A * (Aᴴ * A)⁻¹ * Aᴴ)
          = ((Y * A) * (Aᴴ * A)⁻¹) * Aᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hYA, Matrix.zero_mul, Matrix.zero_mul]
    rw [h0, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, orthProj_mul_right A hG, Matrix.mul_zero]
  · rw [Matrix.sub_mul, hYP]

/-- Orthogonal projection is an `ℓ²` contraction: `‖P_E v‖₂ ≤ ‖v‖₂`. -/
theorem orthProj_l2_contraction {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (hG : IsUnit (Aᴴ * A).det) (v : m → ℂ) :
    l2NormSq (orthProj A *ᵥ v) ≤ l2NormSq v := by
  set P := orthProj A
  have hPh : Pᴴ = P := orthProj_conjTranspose A hG
  have hP2 : P * P = P := orthProj_idempotent A hG
  have horth : l2Inner (P *ᵥ v) ((1 - P) *ᵥ v) = 0 := by
    have hmul : Pᴴ * (1 - P) = 0 := by
      rw [hPh, Matrix.mul_sub, Matrix.mul_one, hP2, sub_self]
    have h1 : l2Inner (P *ᵥ v) ((1 - P) *ᵥ v) = l2Inner v ((Pᴴ * (1 - P)) *ᵥ v) := by
      have h := l2Inner_mulVec_conjTranspose Pᴴ v ((1 - P) *ᵥ v)
      rw [Matrix.conjTranspose_conjTranspose] at h
      rw [← h, Matrix.mulVec_mulVec]
    rw [h1, hmul, Matrix.zero_mulVec]
    simp [l2Inner]
  have hdecomp : v = P *ᵥ v + (1 - P) *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hpyth : l2NormSq v = l2NormSq (P *ᵥ v) + l2NormSq ((1 - P) *ᵥ v) := by
    have h : (l2NormSq v : ℂ) = (l2NormSq (P *ᵥ v) : ℂ) + (l2NormSq ((1 - P) *ᵥ v) : ℂ) := by
      calc (l2NormSq v : ℂ) = l2Inner v v := (l2Inner_self v).symm
        _ = l2Inner (P *ᵥ v + (1 - P) *ᵥ v) (P *ᵥ v + (1 - P) *ᵥ v) := by rw [← hdecomp]
        _ = l2Inner (P *ᵥ v) (P *ᵥ v) + l2Inner (P *ᵥ v) ((1 - P) *ᵥ v) +
            (l2Inner ((1 - P) *ᵥ v) (P *ᵥ v) + l2Inner ((1 - P) *ᵥ v) ((1 - P) *ᵥ v)) := by
            rw [l2Inner_add_left, l2Inner_add_right, l2Inner_add_right]
        _ = (l2NormSq (P *ᵥ v) : ℂ) + 0 + (0 + (l2NormSq ((1 - P) *ᵥ v) : ℂ)) := by
            have horth' : l2Inner ((1 - P) *ᵥ v) (P *ᵥ v) = 0 := by
              rw [← l2Inner_conj_symm, horth, star_zero]
            rw [l2Inner_self, l2Inner_self, horth, horth']
        _ = (l2NormSq (P *ᵥ v) : ℂ) + (l2NormSq ((1 - P) *ᵥ v) : ℂ) := by ring
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_add] using h)
  linarith [l2NormSq_nonneg ((1 - P) *ᵥ v)]

/-- **Finite-Rank Toggle Identities**:
For `H' = H + D` with `Dᴴ = D`, `H * F = 1`, `F' * H' = 1`, `u = F f`, `d = D u`:
1. `F' (f + d) = u`, and
2. `⟨f + d, (imMat F') (f + d)⟩ = ⟨f, (imMat F) f⟩`. -/
theorem toggle_identities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H H' D F F' : Matrix ι ι ℂ) (f : ι → ℂ)
    (hH' : H' = H + D) (hD : Dᴴ = D) (hHF : H * F = 1) (hF'H' : F' * H' = 1) :
    let u := F *ᵥ f
    let d := D *ᵥ u
    F' *ᵥ (f + d) = u ∧
    l2Inner (f + d) (imMat F' *ᵥ (f + d)) = l2Inner f (imMat F *ᵥ f) := by
  intro u d
  have hHu : H' *ᵥ u = f + d := by
    dsimp only [u, d]
    rw [hH', Matrix.add_mulVec, Matrix.mulVec_mulVec, hHF, Matrix.one_mulVec]
  have h1 : F' *ᵥ (f + d) = u := by
    rw [← hHu, Matrix.mulVec_mulVec, hF'H', Matrix.one_mulVec]
  refine ⟨h1, ?_⟩
  rw [l2Inner_imMat, l2Inner_imMat, h1]
  congr 1
  rw [l2Inner_add_left, Complex.add_im]
  have hd_im : (l2Inner d u).im = 0 := by
    dsimp only [d]
    rw [← l2Inner_conj_symm u (D *ᵥ u)]
    simp only [Complex.star_def, Complex.conj_im, l2Inner_hermitian_im_zero hD u, neg_zero]
  rw [hd_im, add_zero]

/-- **Exact Binomial Lower Bound**: for `1 ≤ k ≤ m`, `(m / k)^k ≤ C(m, k)`. -/
lemma choose_ge_div_pow (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose m k : ℝ) := by
  have hprod_nat : m ^ k * k.factorial ≤ k ^ k * m.descFactorial k := by
    have hfac : k.factorial = ∏ r ∈ Finset.range k, (k - r) := by
      have h1 : k.descFactorial k = k.factorial := Nat.descFactorial_self k
      rw [← h1, Nat.descFactorial_eq_prod_range]
    rw [hfac, Nat.descFactorial_eq_prod_range]
    have hlhs : m ^ k * ∏ r ∈ Finset.range k, (k - r) =
        ∏ r ∈ Finset.range k, (m * (k - r)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hrhs : k ^ k * ∏ r ∈ Finset.range k, (m - r) =
        ∏ r ∈ Finset.range k, (k * (m - r)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hlhs, hrhs]
    refine Finset.prod_le_prod fun r hr => ?_
    have hrk : r < k := Finset.mem_range.1 hr
    have hrm : r ≤ m := le_trans (le_of_lt hrk) hkm
    zify [le_of_lt hrk, hrm]
    nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod_nat
  have hmul : m ^ k * k.factorial ≤ (k ^ k * m.choose k) * k.factorial := by
    linarith
  have hnat : m ^ k ≤ k ^ k * m.choose k :=
    Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)
  have hreal : (m : ℝ) ^ k ≤ (k : ℝ) ^ k * (m.choose k : ℝ) := by exact_mod_cast hnat
  have hkpos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < k)) k
  rw [div_pow, div_le_iff₀ hkpos]
  linarith

/-- **Exact Binomial-Involution Probability Bound**:
When `1 ≤ k`, `1 ≤ K₀` (toggle probability distortion factor), and `4 K₀ k ≤ m`,
`C(m, k)⁻¹ · K₀^k ≤ 4^{-k}`. -/
theorem involution_toggle_prob_bound (m k : ℕ) (K₀ : ℝ)
    (hk : 1 ≤ k) (hK₀ : 1 ≤ K₀) (hmk : 4 * K₀ * (k : ℝ) ≤ (m : ℝ)) :
    (Nat.choose m k : ℝ)⁻¹ * K₀ ^ k ≤ (4 : ℝ) ^ (-(k : ℤ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmpos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast this
  have hchoose := choose_ge_div_pow m k hk hkm
  have hdiv_pos : (0 : ℝ) < ((m : ℝ) / (k : ℝ)) ^ k := pow_pos (div_pos hmpos hkpos) k
  have hinv : (Nat.choose m k : ℝ)⁻¹ ≤ (((m : ℝ) / (k : ℝ)) ^ k)⁻¹ :=
    inv_anti₀ hdiv_pos hchoose
  have hratio : K₀ * (k : ℝ) / (m : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hmpos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hstep : (((m : ℝ) / (k : ℝ)) ^ k)⁻¹ * K₀ ^ k = (K₀ * (k : ℝ) / (m : ℝ)) ^ k := by
    rw [div_pow, inv_div, div_mul_eq_mul_div, mul_comm ((k : ℝ) ^ k), ← mul_pow, div_pow]
  calc (Nat.choose m k : ℝ)⁻¹ * K₀ ^ k
      ≤ (((m : ℝ) / (k : ℝ)) ^ k)⁻¹ * K₀ ^ k :=
        mul_le_mul_of_nonneg_right hinv (pow_nonneg (by linarith) k)
    _ = (K₀ * (k : ℝ) / (m : ℝ)) ^ k := hstep
    _ ≤ (1 / 4 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) hratio k
    _ = (4 : ℝ) ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]

end LinearAlgebraCore

/-!
## Part III: Unconditional Discrete Unique Continuation & Finite-Rank Defect Stability

-/

section DefectStability

/-- Finitely supported complex functions on `ℤ³` (`c_{00}(ℤ³)`). -/
def HasFinSupp (g : Z3 → ℂ) : Prop :=
  ∃ S : Finset Z3, ∀ x ∉ S, g x = 0

/-- Finite-window complex inner product `⟨u, v⟩_S = ∑_{x ∈ S} conj(u x) * v x`. -/
def finInner (S : Finset Z3) (u v : Z3 → ℂ) : ℂ :=
  ∑ x ∈ S, star (u x) * v x

/-- **Outermost-Plane Boundary Support Lemma**:
For ANY potential `V : Z3 → ℂ`, ANY energy `E : ℂ`, ANY nonzero finitely supported `g`,
and ANY signed coordinate direction `e : Dir6`, at an outermost support site `xMax`
maximizing `dirDot e`, the site `xMax + e` one plane beyond satisfies
`((H + V - E) g)(xMax + e) = - g(xMax) ≠ 0`. -/
theorem outermost_dir_nonzero (V : Z3 → ℂ) (E : ℂ) (g : Z3 → ℂ)
    (hfin : HasFinSupp g) (hne : ∃ x₀ : Z3, g x₀ ≠ 0) (e : Dir6) :
    ∃ xMax : Z3, g xMax ≠ 0 ∧
      (∀ z : Z3, g z ≠ 0 → dirDot e z ≤ dirDot e xMax) ∧
      schrodingerOp V E g (z3Add xMax (dirVec e)) = - g xMax := by
  classical
  obtain ⟨S, hS⟩ := hfin
  obtain ⟨x₀, hx₀⟩ := hne
  let S' := S.filter (fun z => g z ≠ 0)
  have hx₀_mem : x₀ ∈ S' := by
    rw [Finset.mem_filter]
    refine ⟨?_, hx₀⟩
    by_contra hnot
    exact hx₀ (hS x₀ hnot)
  obtain ⟨xMax, hxMax_mem, hxMax_max⟩ := Finset.exists_max_image S' (dirDot e) ⟨x₀, hx₀_mem⟩
  have hgMax : g xMax ≠ 0 := (Finset.mem_filter.1 hxMax_mem).2
  have hmax_all : ∀ z : Z3, g z ≠ 0 → dirDot e z ≤ dirDot e xMax := by
    intro z hgz
    have hz_mem : z ∈ S' := by
      rw [Finset.mem_filter]
      refine ⟨?_, hgz⟩
      by_contra hnot
      exact hgz (hS z hnot)
    exact hxMax_max z hz_mem
  have hzero_of_gt : ∀ z : Z3, dirDot e xMax < dirDot e z → g z = 0 := by
    intro z hgt
    by_contra hgz
    exact absurd (hmax_all z hgz) (not_le_of_gt hgt)
  refine ⟨xMax, hgMax, hmax_all, ?_⟩
  let y := z3Add xMax (dirVec e)
  have hy_dot : dirDot e y = dirDot e xMax + 1 := by
    dsimp only [y]; rw [dirDot_z3Add]
    cases e <;> simp [dirDot, dirVec]
  have hgy : g y = 0 := hzero_of_gt y (by omega)
  have hnbr_zero : ∀ d : Dir6, d ≠ dirNeg e → g (z3Add y (dirVec d)) = 0 := by
    intro d hd
    apply hzero_of_gt
    rw [dirDot_z3Add, hy_dot]
    cases e <;> cases d <;> simp [dirNeg, dirDot, dirVec] at hd ⊢
  have hnbr_back : z3Add y (dirVec (dirNeg e)) = xMax := by
    dsimp only [y]
    rcases xMax with ⟨a, b, c⟩
    cases e <;> simp [dirNeg, dirVec, z3Add]
  show schrodingerOp V E g y = - g xMax
  unfold schrodingerOp adjSum
  rw [hgy, mul_zero, zero_sub]
  cases e
  · rw [hnbr_zero .pos1 (by decide), hnbr_zero .pos2 (by decide), hnbr_zero .neg2 (by decide),
        hnbr_zero .pos3 (by decide), hnbr_zero .neg3 (by decide)]
    have hb : z3Add y (dirVec .neg1) = xMax := hnbr_back
    rw [hb]; ring
  · rw [hnbr_zero .neg1 (by decide), hnbr_zero .pos2 (by decide), hnbr_zero .neg2 (by decide),
        hnbr_zero .pos3 (by decide), hnbr_zero .neg3 (by decide)]
    have hb : z3Add y (dirVec .pos1) = xMax := hnbr_back
    rw [hb]; ring
  · rw [hnbr_zero .pos1 (by decide), hnbr_zero .neg1 (by decide), hnbr_zero .pos2 (by decide),
        hnbr_zero .pos3 (by decide), hnbr_zero .neg3 (by decide)]
    have hb : z3Add y (dirVec .neg2) = xMax := hnbr_back
    rw [hb]; ring
  · rw [hnbr_zero .pos1 (by decide), hnbr_zero .neg1 (by decide), hnbr_zero .neg2 (by decide),
        hnbr_zero .pos3 (by decide), hnbr_zero .neg3 (by decide)]
    have hb : z3Add y (dirVec .pos2) = xMax := hnbr_back
    rw [hb]; ring
  · rw [hnbr_zero .pos1 (by decide), hnbr_zero .neg1 (by decide), hnbr_zero .pos2 (by decide),
        hnbr_zero .neg2 (by decide), hnbr_zero .pos3 (by decide)]
    have hb : z3Add y (dirVec .neg3) = xMax := hnbr_back
    rw [hb]; ring
  · rw [hnbr_zero .pos1 (by decide), hnbr_zero .neg1 (by decide), hnbr_zero .pos2 (by decide),
        hnbr_zero .neg2 (by decide), hnbr_zero .neg3 (by decide)]
    have hb : z3Add y (dirVec .pos3) = xMax := hnbr_back
    rw [hb]; ring

/-- **Unconditional Outermost-Plane Discrete Unique Continuation on `ℤ³`**:
For ANY diagonal potential `V : Z3 → ℂ` and ANY `E : ℂ`, there is NO nonzero finitely
supported solution to `(H + V - E) g = 0` on `ℤ³`. -/
theorem outermost_plane_unique_continuation (V : Z3 → ℂ) (E : ℂ) (g : Z3 → ℂ)
    (hfin : HasFinSupp g) (hsol : ∀ x : Z3, schrodingerOp V E g x = 0) :
    ∀ x : Z3, g x = 0 := by
  by_contra h
  push Not at h
  obtain ⟨xMax, hgMax, _, hbdry⟩ := outermost_dir_nonzero V E g hfin h .pos1
  rw [hsol] at hbdry
  exact hgMax (neg_eq_zero.1 hbdry.symm)

/-- **Coordinate-Plane Positivity**:
No nonzero finitely supported `g` can have `(H + V - E) g` supported in a single
coordinate plane `{x | x.1 = c}`. -/
theorem coordinate_plane_no_range (V : Z3 → ℂ) (E : ℂ) (g : Z3 → ℂ) (c : ℤ)
    (hfin : HasFinSupp g)
    (hplane : ∀ x : Z3, x.1 ≠ c → schrodingerOp V E g x = 0) :
    ∀ x : Z3, g x = 0 := by
  by_contra h
  push Not at h
  obtain ⟨xMax, hgMax, hleMax, hpos⟩ := outermost_dir_nonzero V E g hfin h .pos1
  obtain ⟨xMin, hgMin, hleMin, hneg⟩ := outermost_dir_nonzero V E g hfin h .neg1
  have h1 : (z3Add xMax (dirVec .pos1)).1 = c := by
    by_contra hne
    rw [hplane _ hne] at hpos
    exact hgMax (neg_eq_zero.1 hpos.symm)
  have h2 : (z3Add xMin (dirVec .neg1)).1 = c := by
    by_contra hne
    rw [hplane _ hne] at hneg
    exact hgMin (neg_eq_zero.1 hneg.symm)
  have hord := hleMax xMin hgMin
  simp only [z3Add, dirVec, dirDot] at h1 h2 hord
  omega

/-- **Cube Support Reduction**:
If `g` is finitely supported and `(H + V - E) g` is supported inside `Q_r(0)`, then:
- for `r = 0`, `g = 0`;
- for `r ≥ 1`, `supp g ⊆ Q_{r-1}(0)`. -/
theorem cube_support_reduction (V : Z3 → ℂ) (E : ℂ) (g : Z3 → ℂ) (r : ℕ)
    (hfin : HasFinSupp g)
    (hsupp : ∀ x : Z3, x ∉ cubeFinset r z3Zero → schrodingerOp V E g x = 0) :
    (r = 0 → ∀ x : Z3, g x = 0) ∧
    (1 ≤ r → ∀ x : Z3, g x ≠ 0 → x ∈ cubeFinset (r - 1) z3Zero) := by
  have hbound : ∀ (e : Dir6) (x : Z3), g x ≠ 0 → dirDot e x + 1 ≤ (r : ℤ) := by
    intro e x hgx
    obtain ⟨xMax, hgMax, hmax, hbdry⟩ := outermost_dir_nonzero V E g hfin ⟨x, hgx⟩ e
    have hmem : z3Add xMax (dirVec e) ∈ cubeFinset r z3Zero := by
      by_contra hnot
      rw [hsupp _ hnot] at hbdry
      exact hgMax (neg_eq_zero.1 hbdry.symm)
    rw [mem_cubeFinset_iff, lInfDist_zero_right, lInfNorm_le_iff] at hmem
    have hord := hmax x hgx
    cases e <;> simp only [dirDot, z3Add, dirVec, abs_le] at hmem hord ⊢ <;> omega
  refine ⟨?_, ?_⟩
  · intro hr0 x
    by_contra hgx
    have hp := hbound .pos1 x hgx
    have hn := hbound .neg1 x hgx
    simp only [dirDot] at hp hn
    omega
  · intro hr1 x hgx
    rw [mem_cubeFinset_iff, lInfDist_zero_right, lInfNorm_le_iff]
    have h1p := hbound .pos1 x hgx
    have h1n := hbound .neg1 x hgx
    have h2p := hbound .pos2 x hgx
    have h2n := hbound .neg2 x hgx
    have h3p := hbound .pos3 x hgx
    have h3n := hbound .neg3 x hgx
    simp only [dirDot] at h1p h1n h2p h2n h3p h3n
    refine ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩,
            abs_le.2 ⟨by omega, by omega⟩⟩

/-- **Exact Cube Shell Cardinality Identity**:
`|Q_r| - |Q_{r-1}| = (2r + 1)³ - (2r - 1)³ = 24 r² + 2` for `r ≥ 1`, and `|Q_0| = 1`. -/
theorem cube_shell_card (r : ℕ) (hr : 1 ≤ r) (x : Z3) :
    (cubeFinset r x).card - (cubeFinset (r - 1) x).card = 24 * r ^ 2 + 2 := by
  rw [card_cubeFinset, card_cubeFinset]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h : (2 * (1 + k) + 1) ^ 3 = (2 * (1 + k - 1) + 1) ^ 3 + (24 * (1 + k) ^ 2 + 2) := by
    have hk : 1 + k - 1 = k := by omega
    rw [hk]; ring
  omega

lemma cube_zero_card (x : Z3) : (cubeFinset 0 x).card = 1 := by
  rw [card_cubeFinset]; norm_num

/-- **Exact Cube Spectral-Density Matrix Rank**:
If a matrix `Y` on `Q_r` (`r ≥ 1`) has kernel equal to the range of an injective
matrix `A : ℂ^{Q_{r-1}} → ℂ^{Q_r}`, then `Matrix.rank Y = 24 r² + 2`. -/
theorem cube_exact_rank (r : ℕ) (hr : 1 ≤ r)
    (Y : Matrix (cubeFinset r z3Zero) (cubeFinset r z3Zero) ℂ)
    (A : Matrix (cubeFinset r z3Zero) (cubeFinset (r - 1) z3Zero) ℂ)
    (hA_inj : Function.Injective A.mulVecLin)
    (hker : LinearMap.ker Y.mulVecLin = LinearMap.range A.mulVecLin) :
    Y.rank = 24 * r ^ 2 + 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  have hker_dim : Module.finrank ℂ (LinearMap.ker Y.mulVecLin) =
      (cubeFinset (r - 1) z3Zero).card := by
    rw [hker, LinearMap.finrank_range_of_inj hA_inj, Module.finrank_pi, Fintype.card_coe]
  have hdom_dim : Module.finrank ℂ (cubeFinset r z3Zero → ℂ) = (cubeFinset r z3Zero).card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hrank_def : Y.rank = Module.finrank ℂ (LinearMap.range Y.mulVecLin) := rfl
  rw [← hrank_def, hker_dim, hdom_dim] at hrn
  have hshell := cube_shell_card r hr z3Zero
  omega

/-- Restriction matrix `(H + V - E)|_{Q_{r-1} → Q_r}` on `ℤ³` is always column-injective
(direct deduction from `outermost_plane_unique_continuation`). -/
theorem schrodinger_cube_restriction_injective (V : Z3 → ℂ) (E : ℂ) (r : ℕ) (hr : 1 ≤ r) :
    let extend : (cubeFinset (r - 1) z3Zero → ℂ) → (Z3 → ℂ) :=
      fun g x => if hx : x ∈ cubeFinset (r - 1) z3Zero then g ⟨x, hx⟩ else 0
    Function.Injective (fun (g : cubeFinset (r - 1) z3Zero → ℂ) (y : cubeFinset r z3Zero) =>
      schrodingerOp V E (extend g) y.1) := by
  intro extend g₁ g₂ hEq
  have hdiff_zero : ∀ x : Z3, schrodingerOp V E (fun z => extend g₁ z - extend g₂ z) x = 0 := by
    intro x
    by_cases hx : x ∈ cubeFinset r z3Zero
    · have h1 : schrodingerOp V E (extend g₁) x = schrodingerOp V E (extend g₂) x :=
        congrFun hEq ⟨x, hx⟩
      have hlin : schrodingerOp V E (fun z => extend g₁ z - extend g₂ z) x =
          schrodingerOp V E (extend g₁) x - schrodingerOp V E (extend g₂) x := by
        simp only [schrodingerOp, adjSum]; ring
      rw [hlin, h1, sub_self]
    · have hnotin : ∀ y : Z3, lInfDist y x ≤ 1 → y ∉ cubeFinset (r - 1) z3Zero := by
        intro y hyx hy_in
        rw [mem_cubeFinset_iff, lInfDist_zero_right] at hy_in
        have htri := lInfDist_triangle x y z3Zero
        rw [lInfDist_zero_right, lInfDist_zero_right, lInfDist_comm x y] at htri
        have hx_in : x ∈ cubeFinset r z3Zero := by
          rw [mem_cubeFinset_iff, lInfDist_zero_right]; omega
        exact hx hx_in
      have hzero_at : ∀ y : Z3, lInfDist y x ≤ 1 → extend g₁ y - extend g₂ y = 0 := by
        intro y hyx
        have hn := hnotin y hyx
        simp [extend, hn]
      have hdir1 : ∀ d : Dir6, lInfDist (z3Add x (dirVec d)) x ≤ 1 := by
        intro d; rw [lInfDist_le_iff]
        cases d <;> simp [z3Add, dirVec]
      simp only [schrodingerOp, adjSum]
      rw [hzero_at x (by rw [lInfDist_self]; omega),
          hzero_at _ (hdir1 .pos1), hzero_at _ (hdir1 .neg1),
          hzero_at _ (hdir1 .pos2), hzero_at _ (hdir1 .neg2),
          hzero_at _ (hdir1 .pos3), hzero_at _ (hdir1 .neg3)]
      ring
  have hfin : HasFinSupp (fun z => extend g₁ z - extend g₂ z) := by
    refine ⟨cubeFinset (r - 1) z3Zero, fun z hz => ?_⟩
    simp [extend, hz]
  have hucp := outermost_plane_unique_continuation V E _ hfin hdiff_zero
  funext ⟨x, hx⟩
  have h0 := hucp x
  simp only [extend, hx, dite_true] at h0
  exact sub_eq_zero.1 h0

/-- Defect intertwiner `M = I + V F` on `ℤ³ → ℂ`. -/
def defectMap (V : Z3 → ℝ) (F : (Z3 → ℂ) → (Z3 → ℂ)) (f : Z3 → ℂ) (x : Z3) : ℂ :=
  f x + (V x : ℂ) * F f x

/-- Intertwining identity `M (H - E) g = (H + V - E) g`. -/
theorem defectMap_intertwines (V₀ : Z3 → ℂ) (V : Z3 → ℝ) (E : ℂ)
    (F : (Z3 → ℂ) → (Z3 → ℂ)) (g : Z3 → ℂ)
    (hFH : F (schrodingerOp V₀ E g) = g) :
    defectMap V F (schrodingerOp V₀ E g) =
      schrodingerOp (fun x => V₀ x + (V x : ℂ)) E g := by
  funext x
  simp only [defectMap, hFH, schrodingerOp]
  ring

/-- Quadratic-form invariance `Im ⟨M f, F f⟩ = Im ⟨f, F f⟩`
for real diagonal `V`. -/
theorem defectMap_im_invariant (V : Z3 → ℝ) (F : (Z3 → ℂ) → (Z3 → ℂ))
    (S : Finset Z3) (f : Z3 → ℂ) :
    (finInner S (defectMap V F f) (F f)).im = (finInner S f (F f)).im := by
  have hdiff : finInner S (defectMap V F f) (F f) - finInner S f (F f) =
      ∑ x ∈ S, ((V x * ‖F f x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [finInner, defectMap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_add, add_mul, add_sub_cancel_left, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [mul_assoc, ← Complex.star_def, star_mul_self_eq_normSq, Complex.ofReal_mul]
  have him0 : (finInner S (defectMap V F f) (F f) - finInner S f (F f)).im = 0 := by
    rw [hdiff, ← Complex.ofReal_sum, Complex.ofReal_im]
  rw [Complex.sub_im] at him0
  linarith

/-- **Injectivity of `M = I + V F` on `c_{00}(ℤ³)`**:
For any finitely supported real diagonal defect `V`, if `F (H - E) g = g` and
`ker_{c_{00}} Im F = range (H - E)`, then `M = I + V F` is injective on `c_{00}`. -/
theorem defectMap_injective_on_finsupp (V₀ : Z3 → ℂ) (V : Z3 → ℝ) (E : ℂ)
    (F : (Z3 → ℂ) → (Z3 → ℂ))
    (hFH : ∀ g, HasFinSupp g → F (schrodingerOp V₀ E g) = g)
    (hkerF : ∀ f (S : Finset Z3), (∀ x ∉ S, f x = 0) →
      ((finInner S f (F f)).im = 0 ↔ ∃ g, HasFinSupp g ∧ f = schrodingerOp V₀ E g))
    {f : Z3 → ℂ} (hfin : HasFinSupp f) (hMf : defectMap V F f = 0) :
    f = 0 := by
  obtain ⟨S, hS⟩ := hfin
  have him0 : (finInner S f (F f)).im = 0 := by
    rw [← defectMap_im_invariant V F S f, hMf]
    simp [finInner]
  obtain ⟨g, hg_fin, rfl⟩ := (hkerF f S hS).1 him0
  have hpert : schrodingerOp (fun x => V₀ x + (V x : ℂ)) E g = 0 := by
    rw [← defectMap_intertwines V₀ V E F g (hFH g hg_fin), hMf]
  have hg0 := outermost_plane_unique_continuation (fun x => V₀ x + (V x : ℂ)) E g hg_fin
    (fun x => congrFun hpert x)
  funext x
  simp [schrodingerOp, adjSum, hg0]

/-- **Exact Radiation Kernel under Arbitrary Real Diagonal Defect**:
If `F_V = F ∘ M⁻¹`, then `Im ⟨h, F_V h⟩ = Im ⟨M⁻¹ h, F (M⁻¹ h)⟩` and
`ker_{c_{00}} Im F_V = range (H + V - E)`. -/
theorem defect_radiation_kernel (V₀ : Z3 → ℂ) (V : Z3 → ℝ) (E : ℂ)
    (F M_inv : (Z3 → ℂ) → (Z3 → ℂ))
    (hFH : ∀ g, HasFinSupp g → F (schrodingerOp V₀ E g) = g)
    (hkerF : ∀ f (S : Finset Z3), (∀ x ∉ S, f x = 0) →
      ((finInner S f (F f)).im = 0 ↔ ∃ g, HasFinSupp g ∧ f = schrodingerOp V₀ E g))
    (hM_right : ∀ h, HasFinSupp h → defectMap V F (M_inv h) = h)
    (hM_left : ∀ f, HasFinSupp f → M_inv (defectMap V F f) = f)
    (h : Z3 → ℂ) (S : Finset Z3)
    (hh_supp : ∀ x ∉ S, h x = 0) (hMinv_supp : ∀ x ∉ S, M_inv h x = 0) :
    let F_V := fun w => F (M_inv w)
    (finInner S h (F_V h)).im = (finInner S (M_inv h) (F (M_inv h))).im ∧
    ((finInner S h (F_V h)).im = 0 ↔
      ∃ g, HasFinSupp g ∧ h = schrodingerOp (fun x => V₀ x + (V x : ℂ)) E g) := by
  intro F_V
  have hh_fin : HasFinSupp h := ⟨S, hh_supp⟩
  have hinv_im : (finInner S h (F_V h)).im = (finInner S (M_inv h) (F (M_inv h))).im := by
    dsimp only [F_V]
    nth_rw 1 [← hM_right h hh_fin]
    exact defectMap_im_invariant V F S (M_inv h)
  refine ⟨hinv_im, ?_⟩
  rw [hinv_im, hkerF (M_inv h) S hMinv_supp]
  constructor
  · rintro ⟨g, hg_fin, hg_eq⟩
    refine ⟨g, hg_fin, ?_⟩
    rw [← hM_right h hh_fin, hg_eq, defectMap_intertwines V₀ V E F g (hFH g hg_fin)]
  · rintro ⟨g, hg_fin, rfl⟩
    refine ⟨g, hg_fin, ?_⟩
    have hfin_Hg : HasFinSupp (schrodingerOp V₀ E g) := by
      obtain ⟨Sg, hSg⟩ := hg_fin
      -- Any site outside the 1-neighborhood of Sg has (H - E) g = 0
      refine ⟨Sg.biUnion (fun z => cubeFinset 1 z), fun x hx => ?_⟩
      have hnot : ∀ y, lInfDist y x ≤ 1 → g y = 0 := by
        intro y hyx
        apply hSg
        intro hySg
        apply hx
        exact Finset.mem_biUnion.2 ⟨y, hySg, (mem_cubeFinset_iff 1 y x).2 (by rwa [lInfDist_comm])⟩
      have hd : ∀ d : Dir6, lInfDist (z3Add x (dirVec d)) x ≤ 1 := fun d => by
        rw [lInfDist_le_iff]; cases d <;> simp [z3Add, dirVec]
      simp only [schrodingerOp, adjSum]
      rw [hnot x (by rw [lInfDist_self]; omega),
          hnot _ (hd .pos1), hnot _ (hd .neg1), hnot _ (hd .pos2),
          hnot _ (hd .neg2), hnot _ (hd .pos3), hnot _ (hd .neg3)]
      ring
    rw [← defectMap_intertwines V₀ V E F g (hFH g hg_fin), hM_left _ hfin_Hg]

/-- **Quantitative Defect Stability**:
For `M = 1 + V_K F_K` with Hermitian `V_K`, `‖F_K‖ ≤ N` (`N ≥ 1`), `‖V_K‖ ≤ B` (`B ≥ 0`),
coercivity `γ ‖f₁‖₂² ≤ Im ⟨f, F_K f⟩` (`0 < γ ≤ 1`), and `c_KB ‖f₀‖₂ ≤ ‖M f₀‖₂` (`0 < c_KB`):
for any unit vector `f = f₀ + f₁` (`‖f‖₂ = 1`) and `h = M f`:
1. `γ ‖f₁‖₂² ≤ N ‖h‖₂`,
2. `c_KB ≤ ‖h‖₂ + (1 + B N + c_KB) √(N ‖h‖₂ / γ)`,
3. `min (c_KB / 2) ((c_KB / 2)² / (1 + B + c_KB)²) · (γ / N³) ≤ ‖h‖₂`. -/
theorem defect_quantitative_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F_K V_K : Matrix ι ι ℂ) (hV_herm : V_Kᴴ = V_K)
    (N B γ c_KB : ℝ) (hN : 1 ≤ N) (hB : 0 ≤ B) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hc_pos : 0 < c_KB)
    (hF_norm : ∀ v : ι → ℂ, l2Norm (F_K *ᵥ v) ≤ N * l2Norm v)
    (hV_norm : ∀ v : ι → ℂ, l2Norm (V_K *ᵥ v) ≤ B * l2Norm v)
    (f f₀ f₁ : ι → ℂ) (hf_split : f = f₀ + f₁) (hf_unit : l2Norm f = 1)
    (hcoerc : γ * l2NormSq f₁ ≤ (l2Inner f (F_K *ᵥ f)).im)
    (hsing : c_KB * l2Norm f₀ ≤ l2Norm ((1 + V_K * F_K) *ᵥ f₀)) :
    let M := 1 + V_K * F_K
    let h := M *ᵥ f
    γ * l2NormSq f₁ ≤ N * l2Norm h ∧
    c_KB ≤ l2Norm h + (1 + B * N + c_KB) * Real.sqrt (N * l2Norm h / γ) ∧
    min (c_KB / 2) ((c_KB / 2) ^ 2 / (1 + B + c_KB) ^ 2) * (γ / N ^ 3) ≤ l2Norm h := by
  intro M h
  have hM_norm : ∀ v : ι → ℂ, l2Norm (M *ᵥ v) ≤ (1 + B * N) * l2Norm v := by
    intro v
    have hMv : M *ᵥ v = v + V_K *ᵥ (F_K *ᵥ v) := by
      simp only [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [hMv]
    calc l2Norm (v + V_K *ᵥ (F_K *ᵥ v))
        ≤ l2Norm v + l2Norm (V_K *ᵥ (F_K *ᵥ v)) := l2Norm_add_le _ _
      _ ≤ l2Norm v + B * l2Norm (F_K *ᵥ v) := by linarith [hV_norm (F_K *ᵥ v)]
      _ ≤ l2Norm v + B * (N * l2Norm v) := by
          gcongr; exact hF_norm v
      _ = (1 + B * N) * l2Norm v := by ring
  have him_eq : (l2Inner h (F_K *ᵥ f)).im = (l2Inner f (F_K *ᵥ f)).im := by
    have hh : h = f + V_K *ᵥ (F_K *ᵥ f) := by
      simp only [h, M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [hh, l2Inner_add_left, Complex.add_im]
    have h0 : (l2Inner (V_K *ᵥ (F_K *ᵥ f)) (F_K *ᵥ f)).im = 0 := by
      rw [← l2Inner_conj_symm (F_K *ᵥ f) (V_K *ᵥ (F_K *ᵥ f))]
      simp only [Complex.star_def, Complex.conj_im, l2Inner_hermitian_im_zero hV_herm, neg_zero]
    rw [h0, add_zero]
  have h1 : γ * l2NormSq f₁ ≤ N * l2Norm h := by
    calc γ * l2NormSq f₁
        ≤ (l2Inner f (F_K *ᵥ f)).im := hcoerc
      _ = (l2Inner h (F_K *ᵥ f)).im := him_eq.symm
      _ ≤ ‖l2Inner h (F_K *ᵥ f)‖ := Complex.im_le_norm _
      _ ≤ l2Norm h * l2Norm (F_K *ᵥ f) := norm_l2Inner_le _ _
      _ ≤ l2Norm h * (N * l2Norm f) :=
          mul_le_mul_of_nonneg_left (hF_norm f) (l2Norm_nonneg h)
      _ = N * l2Norm h := by rw [hf_unit]; ring
  have hf1_le : l2Norm f₁ ≤ Real.sqrt (N * l2Norm h / γ) := by
    rw [l2Norm]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hγ_pos]
    linarith
  have h2 : c_KB ≤ l2Norm h + (1 + B * N + c_KB) * Real.sqrt (N * l2Norm h / γ) := by
    have hMf0 : l2Norm (M *ᵥ f₀) ≤ l2Norm h + l2Norm (M *ᵥ f₁) := by
      have heq : M *ᵥ f₀ = h - M *ᵥ f₁ := by
        simp only [h, hf_split, Matrix.mulVec_add, add_sub_cancel_right]
      rw [heq]
      exact l2Norm_sub_le h (M *ᵥ f₁)
    have htri : 1 ≤ l2Norm f₀ + l2Norm f₁ := by
      rw [← hf_unit, hf_split]
      exact l2Norm_add_le f₀ f₁
    have hBN_pos : 0 ≤ 1 + B * N + c_KB := by positivity
    calc c_KB = c_KB * 1 := (mul_one c_KB).symm
      _ ≤ c_KB * (l2Norm f₀ + l2Norm f₁) := mul_le_mul_of_nonneg_left htri (le_of_lt hc_pos)
      _ = c_KB * l2Norm f₀ + c_KB * l2Norm f₁ := by ring
      _ ≤ l2Norm (M *ᵥ f₀) + c_KB * l2Norm f₁ := by linarith [hsing]
      _ ≤ l2Norm h + l2Norm (M *ᵥ f₁) + c_KB * l2Norm f₁ := by linarith [hMf0]
      _ ≤ l2Norm h + (1 + B * N) * l2Norm f₁ + c_KB * l2Norm f₁ := by linarith [hM_norm f₁]
      _ = l2Norm h + (1 + B * N + c_KB) * l2Norm f₁ := by ring
      _ ≤ l2Norm h + (1 + B * N + c_KB) * Real.sqrt (N * l2Norm h / γ) := by
          gcongr
  refine ⟨h1, h2, ?_⟩
  have hNpos : 0 < N := by linarith
  have hγN3 : γ / N ^ 3 ≤ 1 := by
    rw [div_le_one (pow_pos hNpos 3)]
    have hN3 : 1 ≤ N ^ 3 := one_le_pow₀ hN
    linarith
  by_cases hh_big : c_KB / 2 ≤ l2Norm h
  · calc min (c_KB / 2) ((c_KB / 2) ^ 2 / (1 + B + c_KB) ^ 2) * (γ / N ^ 3)
        ≤ (c_KB / 2) * 1 := by
          apply mul_le_mul (min_le_left _ _) hγN3 (by positivity) (by positivity)
      _ = c_KB / 2 := mul_one _
      _ ≤ l2Norm h := hh_big
  · have hsqrt_ge : c_KB / 2 ≤ (1 + B * N + c_KB) * Real.sqrt (N * l2Norm h / γ) := by linarith
    have hcoef_le : 1 + B * N + c_KB ≤ (1 + B + c_KB) * N := by nlinarith
    have hcoef_pos : 0 < 1 + B + c_KB := by positivity
    have hsqrt_ge2 : c_KB / 2 ≤ ((1 + B + c_KB) * N) * Real.sqrt (N * l2Norm h / γ) := by
      exact le_trans hsqrt_ge (mul_le_mul_of_nonneg_right hcoef_le (Real.sqrt_nonneg _))
    have hsq : (c_KB / 2) ^ 2 ≤ ((1 + B + c_KB) * N) ^ 2 * (N * l2Norm h / γ) := by
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ c_KB / 2) hsqrt_ge2 2
      have hrad_nn : 0 ≤ N * l2Norm h / γ :=
        div_nonneg (mul_nonneg (le_of_lt hNpos) (l2Norm_nonneg h)) (le_of_lt hγ_pos)
      rw [mul_pow, Real.sq_sqrt hrad_nn] at hpow
      exact hpow
    have hlower : (c_KB / 2) ^ 2 / (1 + B + c_KB) ^ 2 * (γ / N ^ 3) ≤ l2Norm h := by
      have hdenom_pos : 0 < (1 + B + c_KB) ^ 2 * N ^ 3 := by positivity
      have hmul : (c_KB / 2) ^ 2 * γ ≤ l2Norm h * ((1 + B + c_KB) ^ 2 * N ^ 3) := by
        have hmulγ := mul_le_mul_of_nonneg_right hsq (le_of_lt hγ_pos)
        have hcancel : ((1 + B + c_KB) * N) ^ 2 * (N * l2Norm h / γ) * γ =
            l2Norm h * ((1 + B + c_KB) ^ 2 * N ^ 3) := by
          field_simp [ne_of_gt hγ_pos]
        linarith
      rw [div_mul_div_comm]
      exact (div_le_iff₀ hdenom_pos).2 hmul
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hlower

/-- **Lower Density Estimate under Real Diagonal / Hermitian Defect**:
`Im ⟨h, F_V h⟩ ≥ γ (1 + B N)⁻² ‖h - M f₀‖₂²` for `h = M (f₀ + f₁)`. -/
theorem defect_lower_density_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F_K V_K F_V : Matrix ι ι ℂ) (hV_herm : V_Kᴴ = V_K)
    (N B γ : ℝ) (hN : 0 ≤ N) (hB : 0 ≤ B) (hγ_pos : 0 < γ)
    (hF_norm : ∀ v : ι → ℂ, l2Norm (F_K *ᵥ v) ≤ N * l2Norm v)
    (hV_norm : ∀ v : ι → ℂ, l2Norm (V_K *ᵥ v) ≤ B * l2Norm v)
    (f₀ f₁ : ι → ℂ)
    (hFV_rel : F_V *ᵥ ((1 + V_K * F_K) *ᵥ (f₀ + f₁)) = F_K *ᵥ (f₀ + f₁))
    (hcoerc : γ * l2NormSq f₁ ≤ (l2Inner (f₀ + f₁) (F_K *ᵥ (f₀ + f₁))).im) :
    let M := 1 + V_K * F_K
    let h := M *ᵥ (f₀ + f₁)
    γ * (1 + B * N) ^ (-2 : ℤ) * l2NormSq (h - M *ᵥ f₀) ≤ (l2Inner h (F_V *ᵥ h)).im := by
  intro M h
  have h1BN : 0 < 1 + B * N := by positivity
  have hdiff : h - M *ᵥ f₀ = M *ᵥ f₁ := by
    simp only [h, M, Matrix.mulVec_add, add_sub_cancel_left]
  have hMf1 : l2Norm (M *ᵥ f₁) ≤ (1 + B * N) * l2Norm f₁ := by
    have heq : M *ᵥ f₁ = f₁ + V_K *ᵥ (F_K *ᵥ f₁) := by
      simp only [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [heq]
    calc l2Norm (f₁ + V_K *ᵥ (F_K *ᵥ f₁))
        ≤ l2Norm f₁ + l2Norm (V_K *ᵥ (F_K *ᵥ f₁)) := l2Norm_add_le _ _
      _ ≤ l2Norm f₁ + B * l2Norm (F_K *ᵥ f₁) := by linarith [hV_norm (F_K *ᵥ f₁)]
      _ ≤ l2Norm f₁ + B * (N * l2Norm f₁) := by gcongr; exact hF_norm f₁
      _ = (1 + B * N) * l2Norm f₁ := by ring
  have hsq : l2NormSq (h - M *ᵥ f₀) ≤ (1 + B * N) ^ 2 * l2NormSq f₁ := by
    rw [hdiff, ← l2Norm_sq (M *ᵥ f₁), ← l2Norm_sq f₁, ← mul_pow]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) hMf1 2
  have him_eq : (l2Inner h (F_V *ᵥ h)).im = (l2Inner (f₀ + f₁) (F_K *ᵥ (f₀ + f₁))).im := by
    rw [hFV_rel]
    have hh : h = (f₀ + f₁) + V_K *ᵥ (F_K *ᵥ (f₀ + f₁)) := by
      simp only [h, M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [hh, l2Inner_add_left, Complex.add_im]
    have h0 : (l2Inner (V_K *ᵥ (F_K *ᵥ (f₀ + f₁))) (F_K *ᵥ (f₀ + f₁))).im = 0 := by
      rw [← l2Inner_conj_symm (F_K *ᵥ (f₀ + f₁)) (V_K *ᵥ (F_K *ᵥ (f₀ + f₁)))]
      simp only [Complex.star_def, Complex.conj_im, l2Inner_hermitian_im_zero hV_herm, neg_zero]
    rw [h0, add_zero]
  rw [him_eq]
  have hinv_le : (1 + B * N) ^ (-2 : ℤ) * l2NormSq (h - M *ᵥ f₀) ≤ l2NormSq f₁ := by
    rw [zpow_neg, show (1 + B * N) ^ (2 : ℤ) = (1 + B * N) ^ 2 by norm_cast]
    rw [inv_mul_le_iff₀ (pow_pos h1BN 2)]
    exact hsq
  calc γ * (1 + B * N) ^ (-2 : ℤ) * l2NormSq (h - M *ᵥ f₀)
      = γ * ((1 + B * N) ^ (-2 : ℤ) * l2NormSq (h - M *ᵥ f₀)) := by ring
    _ ≤ γ * l2NormSq f₁ := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hγ_pos)
    _ ≤ (l2Inner (f₀ + f₁) (F_K *ᵥ (f₀ + f₁))).im := hcoerc

/-- **Hermitian Spectral Shift**:
If `P` is a Hermitian orthogonal projection onto an invariant eigenspace of `H` with
real eigenvalue `E₀`, then `H_hat = H + (c_* - E₀) P` is Hermitian, acts as `c_*` on
`range P`, and agrees with `H` on `ker P` (moving compact eigenmodes off `I`). -/
theorem hermitian_spectral_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H P : Matrix ι ι ℂ) (E₀ c_star : ℝ)
    (hH : Hᴴ = H) (hPh : Pᴴ = P) (hP2 : P * P = P)
    (heig : ∀ v : ι → ℂ, H *ᵥ (P *ᵥ v) = (E₀ : ℂ) • (P *ᵥ v)) :
    let H_hat := H + ((c_star - E₀ : ℝ) : ℂ) • P
    H_hatᴴ = H_hat ∧
    (∀ v : ι → ℂ, H_hat *ᵥ (P *ᵥ v) = (c_star : ℂ) • (P *ᵥ v)) ∧
    (∀ v : ι → ℂ, P *ᵥ v = 0 → H_hat *ᵥ v = H *ᵥ v) := by
  intro H_hat
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [H_hat]
    rw [Matrix.conjTranspose_add, hH, Matrix.conjTranspose_smul, hPh,
        Complex.star_def, Complex.conj_ofReal]
  · intro v
    dsimp only [H_hat]
    rw [Matrix.add_mulVec, heig v, Matrix.smul_mulVec, Matrix.mulVec_mulVec, hP2]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
    ring
  · intro v hv
    dsimp only [H_hat]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hv, smul_zero, add_zero]

end DefectStability

/-!
## Part IV: Common-Variance Binary Splitting & Backward Interpolation

-/

section BinarySplitting

/-- **Exact Tail Lower Bound**:
With `D = 2 R`, `r₀ = √(v / 2)`, `ζ = v / (2 D²)` for `0 < v ≤ R²`:
`0 < ζ ≤ 1 / 8`, and `v ≤ r₀² + D² d` implies `ζ ≤ d`. -/
theorem binary_tail_lower_bound (R v d : ℝ) (hR : 0 < R) (hv : 0 < v) (hvR : v ≤ R ^ 2)
    (htail : v ≤ (Real.sqrt (v / 2)) ^ 2 + (2 * R) ^ 2 * d) :
    let ζ := v / (2 * (2 * R) ^ 2)
    0 < ζ ∧ ζ ≤ 1 / 8 ∧ ζ ≤ d := by
  intro ζ
  have hD2 : 0 < (2 * R) ^ 2 := by positivity
  have hsq : (Real.sqrt (v / 2)) ^ 2 = v / 2 := Real.sq_sqrt (by positivity)
  rw [hsq] at htail
  refine ⟨by positivity, ?_, ?_⟩
  · dsimp only [ζ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    nlinarith
  · dsimp only [ζ]
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- **Neumann Contraction & Positivity**:
For `0 < ζ ≤ 1 / 8` and `α = ζ / 8`:
1. `α / ((1 - α) ζ) ≤ 1 / 7`,
2. the Neumann remainder bound `ρ / (1 - ρ) ≤ 1 / 6` for `0 ≤ ρ ≤ 1 / 7`,
3. any `(1 - α) f = 1 + rem` with `|rem| ≤ 1 / 6` satisfies `f ≥ 5 / (6 (1 - α)) > 0`. -/
theorem neumann_contraction_and_pos (ζ : ℝ) (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ 1 / 8) :
    let α := ζ / 8
    0 < α ∧ α ≤ 1 / 64 ∧
    α / ((1 - α) * ζ) ≤ 1 / 7 ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 7 → ρ / (1 - ρ) ≤ 1 / 6) ∧
    (∀ f rem : ℝ, (1 - α) * f = 1 + rem → |rem| ≤ 1 / 6 →
      5 / (6 * (1 - α)) ≤ f ∧ 0 < f) := by
  intro α
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le : α ≤ 1 / 64 := by dsimp only [α]; linarith
  have h1mα : 0 < 1 - α := by linarith
  refine ⟨hα_pos, hα_le, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (mul_pos h1mα hζ_pos) (by norm_num : (0 : ℝ) < 7)]
    dsimp only [α]; nlinarith
  · intro ρ hρ0 hρ7
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 6)]
    linarith
  · intro f rem hfeq hrem
    have hlo : - (1 / 6 : ℝ) ≤ rem := (abs_le.1 hrem).1
    have hf_ge : 5 / (6 * (1 - α)) ≤ f := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact ⟨hf_ge, lt_of_lt_of_le (by positivity) hf_ge⟩

/-- **Quadratic Root Existence & Bracketing**:
When `0 < α < 1`, `r₀ > 0`, `|x - y| ≥ r₀`, and `0 < c_val ≤ α (1 - α) r₀² / 2`,
the two roots `p_- < p_+` of `p (1 - p) (x - y)² = c_val` satisfy `0 < p_- < α < p_+ < 1`
and mix with weight `w ∈ (0, 1)` to mean `α`. -/
theorem binary_splitting_roots (α r₀ x y c_val : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hr₀ : 0 < r₀) (hsep : r₀ ≤ |x - y|)
    (hc0 : 0 < c_val) (hc_ub : c_val ≤ α * (1 - α) * r₀ ^ 2 / 2) :
    let δ := c_val / (x - y) ^ 2
    let p_minus := (1 - Real.sqrt (1 - 4 * δ)) / 2
    let p_plus := (1 + Real.sqrt (1 - 4 * δ)) / 2
    let w := (p_plus - α) / (p_plus - p_minus)
    0 < p_minus ∧ p_minus < α ∧ α < p_plus ∧ p_plus < 1 ∧
    p_minus * (1 - p_minus) * (x - y) ^ 2 = c_val ∧
    p_plus * (1 - p_plus) * (x - y) ^ 2 = c_val ∧
    0 < w ∧ w < 1 ∧ w * p_minus + (1 - w) * p_plus = α := by
  intro δ p_minus p_plus w
  have hxy_pos : 0 < |x - y| := lt_of_lt_of_le hr₀ hsep
  have hxy2_ge : r₀ ^ 2 ≤ (x - y) ^ 2 := by
    have := pow_le_pow_left₀ (le_of_lt hr₀) hsep 2
    rwa [sq_abs] at this
  have hxy2_pos : 0 < (x - y) ^ 2 := lt_of_lt_of_le (pow_pos hr₀ 2) hxy2_ge
  have hδ_pos : 0 < δ := div_pos hc0 hxy2_pos
  have hδ_ub : δ ≤ α * (1 - α) / 2 := by
    dsimp only [δ]
    rw [div_le_iff₀ hxy2_pos]
    calc c_val ≤ α * (1 - α) * r₀ ^ 2 / 2 := hc_ub
      _ = α * (1 - α) / 2 * r₀ ^ 2 := by ring
      _ ≤ α * (1 - α) / 2 * (x - y) ^ 2 :=
        mul_le_mul_of_nonneg_left hxy2_ge (by nlinarith)
  have hα_quad : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
  have hdisc_pos : 0 < 1 - 4 * δ := by linarith
  have hrad_pos : 0 < Real.sqrt (1 - 4 * δ) := Real.sqrt_pos.2 hdisc_pos
  have hrad_sq : Real.sqrt (1 - 4 * δ) ^ 2 = 1 - 4 * δ := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hrad_lt1 : Real.sqrt (1 - 4 * δ) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hrad_gt_gap : |2 * α - 1| < Real.sqrt (1 - 4 * δ) := by
    have hsq : |2 * α - 1| ^ 2 < 1 - 4 * δ := by
      rw [sq_abs]
      have hα_pos_prod : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
      nlinarith
    rw [Real.lt_sqrt (abs_nonneg _)]
    exact hsq
  have hgap := abs_lt.1 hrad_gt_gap
  have hpm0 : 0 < p_minus := by dsimp only [p_minus]; linarith
  have hpm_lt : p_minus < α := by dsimp only [p_minus]; linarith
  have hpp_gt : α < p_plus := by dsimp only [p_plus]; linarith
  have hpp1 : p_plus < 1 := by dsimp only [p_plus]; linarith
  have hroot_m : p_minus * (1 - p_minus) * (x - y) ^ 2 = c_val := by
    have h1 : p_minus * (1 - p_minus) = δ := by
      dsimp only [p_minus]
      nlinarith [hrad_sq]
    rw [h1]
    dsimp only [δ]
    exact div_mul_cancel₀ c_val (ne_of_gt hxy2_pos)
  have hroot_p : p_plus * (1 - p_plus) * (x - y) ^ 2 = c_val := by
    have h1 : p_plus * (1 - p_plus) = δ := by
      dsimp only [p_plus]
      nlinarith [hrad_sq]
    rw [h1]
    dsimp only [δ]
    exact div_mul_cancel₀ c_val (ne_of_gt hxy2_pos)
  have hdiff_pos : 0 < p_plus - p_minus := by linarith
  have hw0 : 0 < w := div_pos (by linarith) hdiff_pos
  have hw1 : w < 1 := (div_lt_one hdiff_pos).2 (by linarith)
  have hmix : w * p_minus + (1 - w) * p_plus = α := by
    dsimp only [w]
    field_simp [ne_of_gt hdiff_pos]
    ring
  exact ⟨hpm0, hpm_lt, hpp_gt, hpp1, hroot_m, hroot_p, hw0, hw1, hmix⟩

/-- Report-to-center distance identity at stage `N`:
for `c = σ(x + y)/2`, `b = σ|x - y|/2`, `a_N = σ((1 - p)x + py)`, and
`s_N = σ² p(1 - p)(x - y)²`: `(a_N - c)² = b² - s_N`, and
`v (q^N - q^m) / (1 - q^m) ≤ v q^N` for `0 < q < 1`, `N < m`. -/
lemma stage_N_gap_and_variance (σ x y p v q : ℝ) (N m : ℕ)
    (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) (hNm : N < m) :
    let c := σ * (x + y) / 2
    let b := σ * |x - y| / 2
    let a_N := σ * ((1 - p) * x + p * y)
    let s_N := σ ^ 2 * (p * (1 - p) * (x - y) ^ 2)
    (a_N - c) ^ 2 = b ^ 2 - s_N ∧
    v * (q ^ N - q ^ m) / (1 - q ^ m) ≤ v * q ^ N := by
  intro c b a_N s_N
  refine ⟨?_, ?_⟩
  · dsimp only [c, b, a_N, s_N]
    have hsq : |x - y| ^ 2 = (x - y) ^ 2 := sq_abs (x - y)
    have hb2 : (σ * |x - y| / 2) ^ 2 = σ ^ 2 * (x - y) ^ 2 / 4 := by
      calc (σ * |x - y| / 2) ^ 2 = σ ^ 2 * |x - y| ^ 2 / 4 := by ring
        _ = σ ^ 2 * (x - y) ^ 2 / 4 := by rw [hsq]
    rw [hb2]; ring
  · have hqm_lt1 : q ^ m < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
    have hdenom : 0 < 1 - q ^ m := by linarith
    have hqN_le1 : q ^ N ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
    have hqm_pos : 0 < q ^ m := pow_pos hq0 m
    rw [div_le_iff₀ hdenom]
    have hnn : 0 ≤ v * q ^ m * (1 - q ^ N) := mul_nonneg (mul_nonneg (le_of_lt hv) (le_of_lt hqm_pos)) (by linarith)
    linarith

/-- Backward interpolation polynomial `φ(λ) = (1 - λ)(V + λ d²)`. -/
def interpPoly (V d lam : ℝ) : ℝ :=
  (1 - lam) * (V + lam * d ^ 2)

/-- Exact closed-form Citardauq root of `(1 - λ)(V + λ d²) = W` (valid uniformly for `d = 0` and `d ≠ 0`). -/
noncomputable def interpRoot (V W d : ℝ) : ℝ :=
  1 - 2 * W / ((V + d ^ 2) + Real.sqrt ((V + d ^ 2) ^ 2 - 4 * d ^ 2 * W))

/-- Exact algebraic concavity identity for `interpPoly`. -/
lemma interpPoly_concavity (V d a b t : ℝ) :
    interpPoly V d ((1 - t) * a + t * b) -
      ((1 - t) * interpPoly V d a + t * interpPoly V d b) =
    d ^ 2 * t * (1 - t) * (b - a) ^ 2 := by
  unfold interpPoly; ring

/-- **Backward Interpolation Unique Root Lemma**:
For `0 < W < V` and ANY `d : ℝ`:
1. `interpPoly V d (interpRoot V W d) = W`,
2. `1 - W / V ≤ interpRoot V W d < 1` (in particular `0 < interpRoot V W d`),
3. `interpRoot V W d` is the UNIQUE root of `interpPoly V d lam = W` in `[0, 1]`. -/
theorem backward_interp_unique_root (V W d : ℝ) (hW : 0 < W) (hWV : W < V) :
    let lam := interpRoot V W d
    interpPoly V d lam = W ∧
    1 - W / V ≤ lam ∧ lam < 1 ∧ 0 < lam ∧
    ∀ lam' : ℝ, 0 ≤ lam' → lam' ≤ 1 → interpPoly V d lam' = W → lam' = lam := by
  intro lam
  have hV : 0 < V := lt_trans hW hWV
  have hdisc_eq : (V + d ^ 2) ^ 2 - 4 * d ^ 2 * W = (V - d ^ 2) ^ 2 + 4 * d ^ 2 * (V - W) := by
    ring
  have hdisc_pos : 0 < (V + d ^ 2) ^ 2 - 4 * d ^ 2 * W := by
    rw [hdisc_eq]
    by_cases hd : d = 0
    · subst hd; simp; positivity
    · have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      nlinarith [sq_nonneg (V - d ^ 2)]
  set S := Real.sqrt ((V + d ^ 2) ^ 2 - 4 * d ^ 2 * W)
  have hS_pos : 0 < S := Real.sqrt_pos.2 hdisc_pos
  have hS_sq : S ^ 2 = (V + d ^ 2) ^ 2 - 4 * d ^ 2 * W := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hden_pos : 0 < (V + d ^ 2) + S := by positivity
  set u := 2 * W / ((V + d ^ 2) + S)
  have hlam_eq : lam = 1 - u := rfl
  have hroot : interpPoly V d lam = W := by
    rw [hlam_eq]
    unfold interpPoly
    have h1 : 1 - (1 - u) = u := by ring
    rw [h1]
    have hcalc : u * (V + (1 - u) * d ^ 2) = W := by
      dsimp only [u]
      have hden_ne : (V + d ^ 2) + S ≠ 0 := ne_of_gt hden_pos
      field_simp [hden_ne]
      nlinarith [hS_sq]
    exact hcalc
  have hS_ge : V - d ^ 2 ≤ S := by
    by_cases hsign : V - d ^ 2 ≤ 0
    · linarith
    · push Not at hsign
      have hsq_le : (V - d ^ 2) ^ 2 ≤ S ^ 2 := by rw [hS_sq, hdisc_eq]; nlinarith [sq_nonneg d]
      exact le_of_sq_le_sq hsq_le (le_of_lt hS_pos)
  have hu_le : u ≤ W / V := by
    dsimp only [u]
    rw [div_le_div_iff₀ hden_pos hV]
    nlinarith
  have hu_pos : 0 < u := div_pos (by linarith) hden_pos
  have hlam_lo : 1 - W / V ≤ lam := by rw [hlam_eq]; linarith
  have hlam_lt1 : lam < 1 := by rw [hlam_eq]; linarith
  have hlam_pos : 0 < lam := by
    have : W / V < 1 := (div_lt_one hV).2 hWV
    linarith
  refine ⟨hroot, hlam_lo, hlam_lt1, hlam_pos, ?_⟩
  -- Uniqueness on [0, 1] by exact quadratic concavity:
  -- if 0 ≤ a < b ≤ 1 with φ(a) = W = φ(b), write a = (1 - t)*0 + t*b with t = a/b ∈ [0, 1),
  -- then W = φ(a) ≥ (1 - t)*φ(0) + t*φ(b) = (1 - t)*V + t*W > W, contradiction!
  have huniq : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      interpPoly V d a = W → interpPoly V d b = W → False := by
    intro a b ha hab _ hfa hfb
    have hb_pos : 0 < b := lt_of_le_of_lt ha hab
    let t := a / b
    have ht0 : 0 ≤ t := div_nonneg ha (le_of_lt hb_pos)
    have ht1 : t < 1 := (div_lt_one hb_pos).2 hab
    have hcomb : (1 - t) * 0 + t * b = a := by
      dsimp only [t]; field_simp [ne_of_gt hb_pos]; ring
    have hconc := interpPoly_concavity V d 0 b t
    rw [hcomb, hfa, hfb] at hconc
    have hφ0 : interpPoly V d 0 = V := by unfold interpPoly; ring
    rw [hφ0] at hconc
    have hrhs_nn : 0 ≤ d ^ 2 * t * (1 - t) * (b - 0) ^ 2 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    nlinarith
  intro lam' h0 h1 hf'
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · exact absurd (huniq lam' lam h0 hlt (le_of_lt hlam_lt1) hf' hroot) id
  · rfl
  · exact absurd (huniq lam lam' (le_of_lt hlam_pos) hgt h1 hroot hf') id

/-- **Backward Kernel Variance & Marginal Preservation**:
1. Conditional variance identity for `Q_y = λ δ_y + (1 - λ) ν`:
   `λ (g - g')² + (1 - λ) (V + (m_g - g')²) = interpPoly V (g - m_g) λ`.
2. Finite-support marginal preservation for `ν̃(y) = λ(y)⁻¹ ν(y) / Z`:
   `∑ y, ν̃(y) Q_y(z) = ν(z)`. -/
theorem backward_kernel_identities (V g m_g lam : ℝ) :
    let g' := lam * g + (1 - lam) * m_g
    lam * (g - g') ^ 2 + (1 - lam) * (V + (m_g - g') ^ 2) = interpPoly V (g - m_g) lam := by
  intro g'
  dsimp only [g', interpPoly]
  ring

theorem backward_kernel_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν lam : ι → ℝ) (hν_sum : ∑ y : ι, ν y = 1) (hlam_pos : ∀ y, 0 < lam y)
    (hZ_pos : 0 < ∑ y : ι, (lam y)⁻¹ * ν y) (z : ι) :
    let Z := ∑ y : ι, (lam y)⁻¹ * ν y
    let ν_tilde := fun y => (lam y)⁻¹ * ν y / Z
    let Q := fun y w => lam y * (if y = w then 1 else 0) + (1 - lam y) * ν w
    ∑ y : ι, ν_tilde y * Q y z = ν z := by
  intro Z ν_tilde Q
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
  have hsplit : ∑ y : ι, ν_tilde y * Q y z =
      (∑ y : ι, ν_tilde y * lam y * (if y = z then 1 else 0)) +
      (∑ y : ι, ν_tilde y * (1 - lam y)) * ν z := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [Q]; ring
  rw [hsplit]
  have hterm1 : ∑ y : ι, ν_tilde y * lam y * (if y = z then 1 else 0) = ν z / Z := by
    have hmul : ∀ y, ν_tilde y * lam y = ν y / Z := fun y => by
      dsimp only [ν_tilde]
      have hl : lam y ≠ 0 := ne_of_gt (hlam_pos y)
      field_simp [hl, hZ_ne]
    simp only [hmul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_tilde : ∑ y : ι, ν_tilde y = 1 := by
    dsimp only [ν_tilde]
    rw [← Finset.sum_div]
    exact div_self hZ_ne
  have hsum_prod : ∑ y : ι, ν_tilde y * lam y = 1 / Z := by
    have hmul : ∀ y, ν_tilde y * lam y = ν y / Z := fun y => by
      dsimp only [ν_tilde]
      have hl : lam y ≠ 0 := ne_of_gt (hlam_pos y)
      field_simp [hl, hZ_ne]
    simp only [hmul, ← Finset.sum_div, hν_sum]
  have hterm2 : ∑ y : ι, ν_tilde y * (1 - lam y) = 1 - 1 / Z := by
    have hsub : ∀ y, ν_tilde y * (1 - lam y) = ν_tilde y - ν_tilde y * lam y := fun y => by ring
    simp only [hsub, Finset.sum_sub_distrib, hsum_tilde, hsum_prod]
  rw [hterm1, hterm2]
  field_simp [hZ_ne]
  ring

/-- **Exact Late Sign-Flip Formula & Martingale Properties**:
For `0 < q < 1`, `j < m`, `t_k = t₀ q^k`, `s_k = t_k - t_m`, `B_k = √(b² - s_k)`:
1. `π_j = (1 - B_j / B_{j+1}) / 2 = (1 - q) t_j / (2 B_{j+1} (B_j + B_{j+1})) ∈ (0, 1/2)`,
2. exact martingale identity `(1 - π_j)(c + ε B_{j+1}) + π_j(c - ε B_{j+1}) = c + ε B_j`,
3. exact increment variance `(1 - q) t_j` and final conditional variance `b² - B_j² = s_j`,
4. cumulative flip bound `∑_{k=j}^{m-1} π_k ≤ t_j / (4 B_j²)`. -/
theorem late_sign_flip_martingale (q t₀ b c ε : ℝ) (j m : ℕ)
    (hq0 : 0 < q) (hq1 : q < 1) (ht₀ : 0 < t₀) (hb : 0 < b) (hjm : j < m)
    (hε : ε ^ 2 = 1)
    (hsj_lt : t₀ * q ^ j - t₀ * q ^ m < b ^ 2) :
    let t := fun k : ℕ => t₀ * q ^ k
    let s := fun k : ℕ => t k - t m
    let B := fun k : ℕ => Real.sqrt (b ^ 2 - s k)
    let π := fun k : ℕ => (1 - B k / B (k + 1)) / 2
    let p_fin := (1 - B j / b) / 2
    π j = (1 - q) * t j / (2 * B (j + 1) * (B j + B (j + 1))) ∧
    0 < π j ∧ π j < 1 / 2 ∧
    (1 - π j) * (c + ε * B (j + 1)) + π j * (c - ε * B (j + 1)) = c + ε * B j ∧
    (1 - π j) * (ε * B (j + 1) - ε * B j) ^ 2 +
      π j * (-ε * B (j + 1) - ε * B j) ^ 2 = (1 - q) * t j ∧
    (1 - p_fin) * (c + ε * b - (c + ε * B j)) ^ 2 +
      p_fin * (c - ε * b - (c + ε * B j)) ^ 2 = s j ∧
    ∑ k ∈ Finset.Ico j m, π k ≤ t j / (4 * B j ^ 2) := by
  intro t s B π p_fin
  have hs_antitone : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → s k₂ ≤ s k₁ := by
    intro k₁ k₂ hle
    dsimp only [s, t]
    have hpow : q ^ k₂ ≤ q ^ k₁ := pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hle
    nlinarith
  have hB_pos : ∀ k : ℕ, j ≤ k → 0 < B k := by
    intro k hjk
    dsimp only [B]
    apply Real.sqrt_pos.2
    have := hs_antitone hjk
    dsimp only [s, t] at this
    linarith
  have hB_sq : ∀ k : ℕ, j ≤ k → B k ^ 2 = b ^ 2 - s k := by
    intro k hjk
    dsimp only [B]
    apply Real.sq_sqrt
    have := hs_antitone hjk
    dsimp only [s, t] at this
    linarith
  have hπ_formula : ∀ k : ℕ, j ≤ k →
      π k = (1 - q) * t k / (2 * B (k + 1) * (B k + B (k + 1))) := by
    intro k hjk
    have hBk_pos := hB_pos k hjk
    have hBk1_pos := hB_pos (k + 1) (by omega)
    have hBk_sq := hB_sq k hjk
    have hBk1_sq := hB_sq (k + 1) (by omega)
    have hdiff_sq : B (k + 1) ^ 2 - B k ^ 2 = (1 - q) * t k := by
      rw [hBk1_sq, hBk_sq]
      dsimp only [s, t]
      rw [pow_succ]
      ring
    dsimp only [π]
    have hne1 : B (k + 1) ≠ 0 := ne_of_gt hBk1_pos
    have hne2 : B k + B (k + 1) ≠ 0 := ne_of_gt (add_pos hBk_pos hBk1_pos)
    field_simp [hne1, hne2]
    nlinarith [hdiff_sq]
  have hBj_pos := hB_pos j le_rfl
  have hBj1_pos := hB_pos (j + 1) (by omega)
  have hBj_sq := hB_sq j le_rfl
  have hBj1_sq := hB_sq (j + 1) (by omega)
  have hπj := hπ_formula j le_rfl
  have hπj_pos : 0 < π j := by
    rw [hπj]
    have htpos : 0 < t j := mul_pos ht₀ (pow_pos hq0 j)
    positivity
  have hπj_lt : π j < 1 / 2 := by
    dsimp only [π]
    have : 0 < B j / B (j + 1) := div_pos hBj_pos hBj1_pos
    linarith
  have hmart : (1 - π j) * (c + ε * B (j + 1)) + π j * (c - ε * B (j + 1)) = c + ε * B j := by
    dsimp only [π]
    have hne : B (j + 1) ≠ 0 := ne_of_gt hBj1_pos
    field_simp [hne]
    ring
  have hinc_var : (1 - π j) * (ε * B (j + 1) - ε * B j) ^ 2 +
      π j * (-ε * B (j + 1) - ε * B j) ^ 2 = (1 - q) * t j := by
    have h1 : (1 - π j) * (ε * B (j + 1) - ε * B j) ^ 2 +
        π j * (-ε * B (j + 1) - ε * B j) ^ 2 = ε ^ 2 * (B (j + 1) ^ 2 - B j ^ 2) := by
      dsimp only [π]
      have hne : B (j + 1) ≠ 0 := ne_of_gt hBj1_pos
      field_simp [hne]
      ring
    rw [h1, hε, one_mul, hBj1_sq, hBj_sq]
    dsimp only [s, t]
    rw [pow_succ]; ring
  have hfin_var : (1 - p_fin) * (c + ε * b - (c + ε * B j)) ^ 2 +
      p_fin * (c - ε * b - (c + ε * B j)) ^ 2 = s j := by
    have h1 : (1 - p_fin) * (c + ε * b - (c + ε * B j)) ^ 2 +
        p_fin * (c - ε * b - (c + ε * B j)) ^ 2 = ε ^ 2 * (b ^ 2 - B j ^ 2) := by
      dsimp only [p_fin]
      have hne : b ≠ 0 := ne_of_gt hb
      field_simp [hne]
      ring
    rw [h1, hε, one_mul, hBj_sq]
    ring
  have hsum_flip : ∑ k ∈ Finset.Ico j m, π k ≤ t j / (4 * B j ^ 2) := by
    have hterm : ∀ k ∈ Finset.Ico j m, π k ≤ (1 - q) * t k / (4 * B j ^ 2) := by
      intro k hk
      have hjk : j ≤ k := (Finset.mem_Ico.1 hk).1
      rw [hπ_formula k hjk]
      have hBk_ge : B j ≤ B k := by
        apply Real.sqrt_le_sqrt
        have := hs_antitone hjk; linarith
      have hBk1_ge : B j ≤ B (k + 1) := by
        apply Real.sqrt_le_sqrt
        have := hs_antitone (by omega : j ≤ k + 1); linarith
      have hden_ge : 4 * B j ^ 2 ≤ 2 * B (k + 1) * (B k + B (k + 1)) := by nlinarith
      have hnum_nn : 0 ≤ (1 - q) * t k := by
        have htpos : 0 < t k := mul_pos ht₀ (pow_pos hq0 k)
        nlinarith
      exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
    have htele : ∑ k ∈ Finset.Ico j m, (1 - q) * t k = t j - t m := by
      have hstep : ∀ k : ℕ, (1 - q) * t k = t k - t (k + 1) := fun k => by
        dsimp only [t]; rw [pow_succ]; ring
      simp only [hstep]
      have hsub : ∀ n : ℕ, ∑ k ∈ Finset.Ico j (j + n), (t k - t (k + 1)) = t j - t (j + n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show j + (n + 1) = (j + n) + 1 by omega,
              Finset.sum_Ico_succ_top (by omega : j ≤ j + n), ih]
          ring
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hjm)
      exact hsub d
    calc ∑ k ∈ Finset.Ico j m, π k
        ≤ ∑ k ∈ Finset.Ico j m, (1 - q) * t k / (4 * B j ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ico j m, (1 - q) * t k) / (4 * B j ^ 2) := (Finset.sum_div _ _ _).symm
      _ = (t j - t m) / (4 * B j ^ 2) := by rw [htele]
      _ ≤ t j / (4 * B j ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have htm_pos : 0 < t m := mul_pos ht₀ (pow_pos hq0 m)
          linarith
  exact ⟨hπj, hπj_pos, hπj_lt, hmart, hinc_var, hfin_var, hsum_flip⟩

end BinarySplitting

/-!
## Part V: Scalar-Ridge, Harmonic Barrier, All-Energy Infinite Rank & Log Time-Decay

-/

section ScalarRidgeAndInfiniteRank

/-- Scalar ridge function `w_M(F) = M ‖F / (F + i M)‖²`. -/
noncomputable def wM (M : ℝ) (F : ℂ) : ℝ :=
  M * ‖F / (F + (M : ℂ) * Complex.I)‖ ^ 2

/-- Harmonic barrier `U(F) = Re(i d / (F + i d))`. -/
noncomputable def harmonicBarrier (d : ℝ) (F : ℂ) : ℝ :=
  ((d : ℂ) * Complex.I / (F + (d : ℂ) * Complex.I)).re

lemma norm_add_mul_I_sq (M : ℝ) (F : ℂ) :
    ‖F + (M : ℂ) * Complex.I‖ ^ 2 = ‖F‖ ^ 2 + 2 * M * F.im + M ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- **Scalar-Ridge Upper & Lower Bounds**:
For `M > 0` and `0 ≤ F.im`:
1. `w_M(F) ≤ min(M, ‖F‖² / M)`,
2. If `δ₀ > 0` and `δ₀ M ≤ ‖F‖`, then `M δ₀² / (1 + δ₀)² ≤ w_M(F)`. -/
theorem scalar_ridge_bounds (M : ℝ) (F : ℂ) (hM : 0 < M) (him : 0 ≤ F.im) :
    wM M F ≤ min M (‖F‖ ^ 2 / M) ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ * M ≤ ‖F‖ → M * δ₀ ^ 2 / (1 + δ₀) ^ 2 ≤ wM M F := by
  have hden_sq := norm_add_mul_I_sq M F
  have hden_ge_M2 : M ^ 2 ≤ ‖F + (M : ℂ) * Complex.I‖ ^ 2 := by
    nlinarith [sq_nonneg ‖F‖]
  have hden_ge_F2 : ‖F‖ ^ 2 ≤ ‖F + (M : ℂ) * Complex.I‖ ^ 2 := by
    nlinarith
  have hden_pos : 0 < ‖F + (M : ℂ) * Complex.I‖ ^ 2 := lt_of_lt_of_le (pow_pos hM 2) hden_ge_M2
  have hw_eq : wM M F = M * ‖F‖ ^ 2 / ‖F + (M : ℂ) * Complex.I‖ ^ 2 := by
    unfold wM; rw [norm_div, div_pow]; ring
  refine ⟨?_, ?_⟩
  · rw [le_min_iff, hw_eq]
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hden_pos]
      exact mul_le_mul_of_nonneg_left hden_ge_F2 (le_of_lt hM)
    · rw [div_le_div_iff₀ hden_pos hM]
      calc M * ‖F‖ ^ 2 * M = ‖F‖ ^ 2 * M ^ 2 := by ring
        _ ≤ ‖F‖ ^ 2 * ‖F + (M : ℂ) * Complex.I‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hden_ge_M2 (sq_nonneg _)
  · intro δ₀ hδ₀ hFge
    rw [hw_eq]
    have htri : ‖F + (M : ℂ) * Complex.I‖ ≤ ‖F‖ + M := by
      calc ‖F + (M : ℂ) * Complex.I‖ ≤ ‖F‖ + ‖(M : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖F‖ + M := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM),
                              Complex.norm_I, mul_one]
    have hFpos : 0 < ‖F‖ := lt_of_lt_of_le (mul_pos hδ₀ hM) hFge
    have hden_ub : ‖F + (M : ℂ) * Complex.I‖ ^ 2 ≤ (‖F‖ + M) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hratio : δ₀ * (‖F‖ + M) ≤ (1 + δ₀) * ‖F‖ := by linarith
    have hratio_sq : δ₀ ^ 2 * (‖F‖ + M) ^ 2 ≤ (1 + δ₀) ^ 2 * ‖F‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ δ₀ * (‖F‖ + M)) hratio 2
      rwa [mul_pow, mul_pow] at this
    rw [div_le_div_iff₀ (by positivity : 0 < (1 + δ₀) ^ 2) hden_pos]
    calc M * δ₀ ^ 2 * ‖F + (M : ℂ) * Complex.I‖ ^ 2
        ≤ M * δ₀ ^ 2 * (‖F‖ + M) ^ 2 := mul_le_mul_of_nonneg_left hden_ub (by positivity)
      _ = M * (δ₀ ^ 2 * (‖F‖ + M) ^ 2) := by ring
      _ ≤ M * ((1 + δ₀) ^ 2 * ‖F‖ ^ 2) := mul_le_mul_of_nonneg_left hratio_sq (le_of_lt hM)
      _ = M * ‖F‖ ^ 2 * (1 + δ₀) ^ 2 := by ring

/-- **Harmonic-Barrier Formula & `1 / 4` Lower Bound**:
For `d > 0` and `0 ≤ F.im`:
1. `U(F) = d (d + Im F) / ‖F + i d‖²`,
2. `0 < U(F) ≤ 1`,
3. If `0 < F.im`, then `U(F) ≤ d / F.im`,
4. If `‖F‖ ≤ d`, then `1 / 4 ≤ U(F)`. -/
theorem harmonic_barrier_bounds (d : ℝ) (F : ℂ) (hd : 0 < d) (him : 0 ≤ F.im) :
    harmonicBarrier d F = d * (d + F.im) / ‖F + (d : ℂ) * Complex.I‖ ^ 2 ∧
    0 < harmonicBarrier d F ∧ harmonicBarrier d F ≤ 1 ∧
    (0 < F.im → harmonicBarrier d F ≤ d / F.im) ∧
    (‖F‖ ≤ d → 1 / 4 ≤ harmonicBarrier d F) := by
  have hden_sq := norm_add_mul_I_sq d F
  have hden_pos : 0 < ‖F + (d : ℂ) * Complex.I‖ ^ 2 := by nlinarith [sq_nonneg ‖F‖]
  have hformula : harmonicBarrier d F = d * (d + F.im) / ‖F + (d : ℂ) * Complex.I‖ ^ 2 := by
    unfold harmonicBarrier
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hden_ge : (d + F.im) ^ 2 ≤ ‖F + (d : ℂ) * Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith [sq_nonneg F.re]
  refine ⟨hformula, ?_, ?_, ?_, ?_⟩
  · rw [hformula]; positivity
  · rw [hformula, div_le_one hden_pos]; nlinarith
  · intro him_pos
    rw [hformula, div_le_div_iff₀ hden_pos him_pos]
    nlinarith
  · intro hFle
    rw [hformula, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden_pos]
    have htri : ‖F + (d : ℂ) * Complex.I‖ ≤ 2 * d := by
      calc ‖F + (d : ℂ) * Complex.I‖ ≤ ‖F‖ + ‖(d : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖F‖ + d := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hd),
                              Complex.norm_I, mul_one]
        _ ≤ 2 * d := by linarith
    have hsq : ‖F + (d : ℂ) * Complex.I‖ ^ 2 ≤ (2 * d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith

/-- **Full-Measure-Class Algebraic Density Lower Bound**:
`(1 / N) ∑_i min(c₁, 2 (1 + λ⁻²) q_i) ≥ c₁ / 2 - 8 R₀ / (N η)`. -/
theorem full_measure_class_lower_bound (N : ℕ) (hN : 1 ≤ N) (J : Finset (Fin N))
    (c₁ η lam R₀ : ℝ) (hc₁ : 0 < c₁) (hη : 0 < η) (hlam : 0 < lam)
    (q a b e : Fin N → ℝ)
    (hq_nn : ∀ i, 0 ≤ q i)
    (he_nn : ∀ i ∈ J, 0 ≤ e i)
    (hJ_card : (N : ℝ) / 2 ≤ (J.card : ℝ))
    (hJ_est : ∀ i ∈ J, c₁ ≤ a i ∧ a i ≤ 2 * b i + 2 * e i ∧
      b i ≤ (1 + lam ^ (-2 : ℤ)) * q i)
    (hHS : ∑ i ∈ J, e i ≤ 4 * R₀ / η) :
    c₁ / 2 - 8 * R₀ / ((N : ℝ) * η) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, min c₁ (2 * (1 + lam ^ (-2 : ℤ)) * q i) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hterm_nn : ∀ i : Fin N, 0 ≤ min c₁ (2 * (1 + lam ^ (-2 : ℤ)) * q i) := fun i => by
    apply le_min (le_of_lt hc₁)
    have hlam2 : 0 ≤ lam ^ (-2 : ℤ) := zpow_nonneg (le_of_lt hlam) _
    have := hq_nn i
    positivity
  have hterm_J : ∀ i ∈ J, c₁ - 2 * e i ≤ min c₁ (2 * (1 + lam ^ (-2 : ℤ)) * q i) := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hJ_est i hi
    have hei := he_nn i hi
    exact le_min (by linarith) (by linarith)
  have hsub : ∑ i ∈ J, min c₁ (2 * (1 + lam ^ (-2 : ℤ)) * q i) ≤
      ∑ i : Fin N, min c₁ (2 * (1 + lam ^ (-2 : ℤ)) * q i) :=
    Finset.sum_le_univ_sum_of_nonneg hterm_nn
  have hsumJ : c₁ * (J.card : ℝ) - 2 * ∑ i ∈ J, e i ≤
      ∑ i ∈ J, min c₁ (2 * (1 + lam ^ (-2 : ℤ)) * q i) := by
    calc c₁ * (J.card : ℝ) - 2 * ∑ i ∈ J, e i
        = ∑ i ∈ J, (c₁ - 2 * e i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.mul_sum]
      _ ≤ ∑ i ∈ J, min c₁ (2 * (1 + lam ^ (-2 : ℤ)) * q i) := Finset.sum_le_sum hterm_J
  have hcomb : c₁ * ((N : ℝ) / 2) - 8 * R₀ / η ≤
      ∑ i : Fin N, min c₁ (2 * (1 + lam ^ (-2 : ℤ)) * q i) := by
    have hcJ : c₁ * ((N : ℝ) / 2) ≤ c₁ * (J.card : ℝ) :=
      mul_le_mul_of_nonneg_left hJ_card (le_of_lt hc₁)
    have h2HS : 2 * ∑ i ∈ J, e i ≤ 8 * R₀ / η := by
      have hmul := mul_le_mul_of_nonneg_left hHS (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 2 * (4 * R₀ / η) = 8 * R₀ / η by ring]
    linarith
  calc c₁ / 2 - 8 * R₀ / ((N : ℝ) * η)
      = (1 / (N : ℝ)) * (c₁ * ((N : ℝ) / 2) - 8 * R₀ / η) := by
        field_simp [ne_of_gt hNpos, ne_of_gt hη]
    _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, min c₁ (2 * (1 + lam ^ (-2 : ℤ)) * q i) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- **Gershgorin / Strict Diagonal Dominance Positive Definiteness & Full Rank**:
Any `m × m` Hermitian matrix `A` with `c₀ ≤ (A k k).re` (`c₀ > 0`) and off-diagonal
row sums `∑_{l ≠ k} ‖A k l‖ ≤ c₀ / 2` satisfies:
1. `(c₀ / 2) ‖v‖₂² ≤ Re ⟨v, A v⟩` for all `v`,
2. `A` is injective, invertible (`IsUnit A.det`), and has **exact full rank `A.rank = m`**. -/
theorem gershgorin_pos_def_full_rank {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hHerm : Aᴴ = A) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hdiag : ∀ k : Fin m, c₀ ≤ (A k k).re)
    (hoff : ∀ k : Fin m, ∑ l ∈ Finset.univ.erase k, ‖A k l‖ ≤ c₀ / 2) :
    (∀ v : Fin m → ℂ, (c₀ / 2) * l2NormSq v ≤ (l2Inner v (A *ᵥ v)).re) ∧
    Function.Injective A.mulVecLin ∧
    IsUnit A.det ∧
    A.rank = m := by
  have hnorm_symm : ∀ k l : Fin m, ‖A l k‖ = ‖A k l‖ := fun k l => by
    have h := congrFun (congrFun hHerm k) l
    simp only [Matrix.conjTranspose_apply] at h
    rw [← h, norm_star]
  have hpd : ∀ v : Fin m → ℂ, (c₀ / 2) * l2NormSq v ≤ (l2Inner v (A *ᵥ v)).re := by
    intro v
    have hquad : (l2Inner v (A *ᵥ v)).re =
        ∑ k : Fin m, (A k k).re * ‖v k‖ ^ 2 +
        ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, (star (v k) * (A k l * v l)).re := by
      simp only [l2Inner, Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      have hre : (star (v k) * (A k k * v k)).re = (A k k).re * ‖v k‖ ^ 2 := by
        have : star (v k) * (A k k * v k) = A k k * (star (v k) * v k) := by ring
        rw [this, star_mul_self_eq_normSq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact hre
    have hoff_bound :
        -(∑ k : Fin m, (∑ l ∈ Finset.univ.erase k, ‖A k l‖) * ‖v k‖ ^ 2) ≤
        ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, (star (v k) * (A k l * v l)).re := by
      have hterm : ∀ k : Fin m, ∀ l ∈ Finset.univ.erase k,
          -(‖A k l‖ * (‖v k‖ ^ 2 + ‖v l‖ ^ 2) / 2) ≤ (star (v k) * (A k l * v l)).re := by
        intro k l _
        have h1 : -(‖star (v k) * (A k l * v l)‖) ≤ (star (v k) * (A k l * v l)).re := by
          have := Complex.abs_re_le_norm (star (v k) * (A k l * v l))
          exact (abs_le.1 this).1
        have h2 : ‖star (v k) * (A k l * v l)‖ = ‖A k l‖ * (‖v k‖ * ‖v l‖) := by
          rw [norm_mul, norm_mul, norm_star]; ring
        have h3 : ‖v k‖ * ‖v l‖ ≤ (‖v k‖ ^ 2 + ‖v l‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖v k‖ - ‖v l‖)]
        have h4 : ‖A k l‖ * (‖v k‖ * ‖v l‖) ≤ ‖A k l‖ * ((‖v k‖ ^ 2 + ‖v l‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        linarith
      have hsum_symm :
          ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, ‖A k l‖ * (‖v k‖ ^ 2 + ‖v l‖ ^ 2) / 2 =
          ∑ k : Fin m, (∑ l ∈ Finset.univ.erase k, ‖A k l‖) * ‖v k‖ ^ 2 := by
        have hsplit : ∀ k : Fin m,
            ∑ l ∈ Finset.univ.erase k, ‖A k l‖ * (‖v k‖ ^ 2 + ‖v l‖ ^ 2) / 2 =
            (∑ l ∈ Finset.univ.erase k, ‖A k l‖ * ‖v k‖ ^ 2 / 2) +
            (∑ l ∈ Finset.univ.erase k, ‖A k l‖ * ‖v l‖ ^ 2 / 2) := fun k => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
        simp only [hsplit, Finset.sum_add_distrib]
        have hswap :
            ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, ‖A k l‖ * ‖v l‖ ^ 2 / 2 =
            ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, ‖A k l‖ * ‖v k‖ ^ 2 / 2 := by
          have h1 : ∀ f : Fin m → Fin m → ℝ,
              ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, f k l =
              ∑ k : Fin m, ∑ l : Fin m, if l = k then 0 else f k l := fun f => by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_erase_add Finset.univ (fun l => if l = k then 0 else f k l) (Finset.mem_univ k)]
            simp only [ite_true, add_zero]
            refine Finset.sum_congr rfl fun l hl => ?_
            simp [Finset.ne_of_mem_erase hl]
          rw [h1, h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          by_cases hlk : l = k
          · subst hlk; simp
          · have hkl : k ≠ l := Ne.symm hlk
            simp [hlk, hkl, hnorm_symm]
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [← hsum_symm, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (hterm k)
    rw [hquad]
    have hcomb : ∑ k : Fin m, (c₀ / 2) * ‖v k‖ ^ 2 ≤
        ∑ k : Fin m, (A k k).re * ‖v k‖ ^ 2 -
        ∑ k : Fin m, (∑ l ∈ Finset.univ.erase k, ‖A k l‖) * ‖v k‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hd := hdiag k
      have ho := hoff k
      nlinarith [sq_nonneg ‖v k‖]
    have hmul : (c₀ / 2) * l2NormSq v = ∑ k : Fin m, (c₀ / 2) * ‖v k‖ ^ 2 := by
      unfold l2NormSq; rw [Finset.mul_sum]
    linarith
  have hinj : Function.Injective A.mulVecLin := by
    intro u v huv
    have h0 : A *ᵥ (u - v) = 0 := by
      change A.mulVecLin (u - v) = 0; rw [map_sub, huv, sub_self]
    have hle := hpd (u - v)
    rw [h0] at hle
    have hinner0 : (l2Inner (u - v) 0).re = 0 := by simp [l2Inner]
    rw [hinner0] at hle
    have hnorm0 : l2NormSq (u - v) = 0 := le_antisymm (by nlinarith) (l2NormSq_nonneg _)
    exact sub_eq_zero.1 ((l2NormSq_eq_zero_iff _).1 hnorm0)
  have hunit : IsUnit A.det := by
    have hG := gram_isUnit_det_of_injective A hinj
    rw [Matrix.det_mul] at hG
    exact isUnit_of_mul_isUnit_right hG
  have hrank : A.rank = m := by
    show Module.finrank ℂ (LinearMap.range A.mulVecLin) = m
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hpd, hinj, hunit, hrank⟩

/-- Sparse ball center `y_k = (⌈e^{k²}⌉, 0, 0)`. -/
noncomputable def sparseBallCenter (k : ℕ) : Z3 :=
  (⌈Real.exp ((k : ℝ) ^ 2)⌉, 0, 0)

/-- **Sparse Ball Separation Lemma**:
For `4 ≤ l`, `k < l`, `x_k ∈ Q_{2k}(y_k)` and `x_l ∈ Q_{2l}(y_l)`:
`exp(l²) / 2 ≤ lInfDist x_k x_l`. -/
lemma sparse_ball_separation {k l : ℕ} (hl : 4 ≤ l) (hkl : k < l)
    {x_k x_l : Z3}
    (hxk : x_k ∈ cubeFinset (2 * k) (sparseBallCenter k))
    (hxl : x_l ∈ cubeFinset (2 * l) (sparseBallCenter l)) :
    Real.exp ((l : ℝ) ^ 2) / 2 ≤ (lInfDist x_k x_l : ℝ) := by
  have hk_bound := (abs_le.1 ((lInfDist_le_iff _ _ _).1 ((mem_cubeFinset_iff _ _ _).1 hxk)).1).2
  have hl_bound := (abs_le.1 ((lInfDist_le_iff _ _ _).1 ((mem_cubeFinset_iff _ _ _).1 hxl)).1).1
  simp only [sparseBallCenter] at hk_bound hl_bound
  have hdist1 : (x_l.1 - x_k.1 : ℤ) ≤ lInfDist x_k x_l := by
    have := ((lInfDist_le_iff x_k x_l (lInfDist x_k x_l)).1 le_rfl).1
    rw [abs_sub_comm] at this
    exact le_trans (le_abs_self _) this
  have hceil_l : Real.exp ((l : ℝ) ^ 2) ≤ (⌈Real.exp ((l : ℝ) ^ 2)⌉ : ℝ) := Int.le_ceil _
  have hceil_k : (⌈Real.exp ((k : ℝ) ^ 2)⌉ : ℝ) ≤ Real.exp ((k : ℝ) ^ 2) + 1 :=
    le_of_lt (Int.ceil_lt_add_one _)
  have hcoord : (⌈Real.exp ((l : ℝ) ^ 2)⌉ : ℝ) - (⌈Real.exp ((k : ℝ) ^ 2)⌉ : ℝ) -
      2 * (l : ℝ) - 2 * (k : ℝ) ≤ (lInfDist x_k x_l : ℝ) := by
    have h1 : (⌈Real.exp ((l : ℝ) ^ 2)⌉ : ℤ) - (⌈Real.exp ((k : ℝ) ^ 2)⌉ : ℤ) -
        2 * (l : ℤ) - 2 * (k : ℤ) ≤ lInfDist x_k x_l := by omega
    exact_mod_cast h1
  have hl_r : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hk_le : (k : ℝ) ≤ (l : ℝ) - 1 := by
    have : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (show k + 1 ≤ l by omega)
    linarith
  have hdiff_sq : 7 ≤ (l : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
  have hexp_ratio : Real.exp ((k : ℝ) ^ 2) ≤ Real.exp ((l : ℝ) ^ 2) / 8 := by
    have h1 : (8 : ℝ) ≤ Real.exp ((l : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)]
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h1
    linarith
  have hexp_quad : 4 + 16 * (l : ℝ) ≤ Real.exp ((l : ℝ) ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg (l : ℝ)) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    nlinarith
  linarith

/-- **Nonstationary All-Energy Infinite Rank Theorem**:
For any decay constants `C ≥ 1`, `b₀ > 0`, `c₀ > 0`, there exists a single threshold `k₀ ≥ 4`
such that for EVERY `m : ℕ` and EVERY Hermitian `m × m` principal minor `A` on the tail
`k₀, …, k₀ + m - 1` with `c₀ ≤ (A i i).re` and off-diagonal decay
`‖A i j‖ ≤ C^{1 + k + l} 2^{b₀} exp(-b₀ max(k, l)²)` (`k = k₀ + i, l = k₀ + j`),
`A` is strictly positive definite (`≥ (c₀ / 2) I`), invertible, and has **exact rank `m`**. -/
theorem nonstationary_all_energy_infinite_rank (C b₀ c₀ : ℝ)
    (hC : 1 ≤ C) (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) :
    ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ),
      Aᴴ = A →
      (∀ i : Fin m, c₀ ≤ (A i i).re) →
      (∀ i j : Fin m, i ≠ j →
        ‖A i j‖ ≤ C ^ (1 + (k₀ + i.1) + (k₀ + j.1)) * (2 : ℝ) ^ b₀ *
          Real.exp (-b₀ * ((max (k₀ + i.1) (k₀ + j.1) : ℕ) : ℝ) ^ 2)) →
      (∀ v : Fin m → ℂ, (c₀ / 2) * l2NormSq v ≤ (l2Inner v (A *ᵥ v)).re) ∧
      IsUnit A.det ∧
      A.rank = m := by
  set K := C * (2 : ℝ) ^ b₀
  have hK_pos : 0 < K := mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) b₀)
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC
  let k₀ : ℕ := max 4 (max (⌈(2 * Real.log C + 3) / b₀⌉₊) (⌈6 * K / c₀⌉₊ + 1))
  have hk₀_4 : 4 ≤ k₀ := le_max_left _ _
  have hk₀_b : (2 * Real.log C + 3) / b₀ ≤ (k₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
  have hk₀_c : 6 * K / c₀ < (k₀ : ℝ) := by
    have h1 : ⌈6 * K / c₀⌉₊ + 1 ≤ k₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 6 * K / c₀ ≤ (⌈6 * K / c₀⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈6 * K / c₀⌉₊ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast h1
    linarith
  refine ⟨k₀, hk₀_4, ?_⟩
  intro m A hHerm hdiag hoff_decay
  have hoff_sum : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ c₀ / 2 := by
    intro i
    -- Every off-diagonal entry satisfies ‖A i j‖ ≤ K * exp(-3 * max(k₀+i, k₀+j))
    have hentry : ∀ j : Fin m, i ≠ j →
        ‖A i j‖ ≤ K * Real.exp (-3 * ((max (k₀ + i.1) (k₀ + j.1) : ℕ) : ℝ)) := by
      intro j hij
      set M := max (k₀ + i.1) (k₀ + j.1)
      have hM_ge : (k₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (Nat.le_add_right k₀ i.1) (le_max_left _ _))
      have hsum_le : (1 + (k₀ + i.1) + (k₀ + j.1) : ℕ) ≤ 1 + 2 * M := by
        have h1 : k₀ + i.1 ≤ M := le_max_left _ _
        have h2 : k₀ + j.1 ≤ M := le_max_right _ _
        omega
      have hC_pow : C ^ (1 + (k₀ + i.1) + (k₀ + j.1)) ≤ C * Real.exp (2 * Real.log C * (M : ℝ)) := by
        have h1 : C ^ (1 + (k₀ + i.1) + (k₀ + j.1)) ≤ C ^ (1 + 2 * M) :=
          pow_le_pow_right₀ hC hsum_le
        have h2 : C ^ (1 + 2 * M) = C * Real.exp (2 * Real.log C * (M : ℝ)) := by
          rw [pow_add, pow_one, ← Real.rpow_natCast C (2 * M),
              Real.rpow_def_of_pos (by linarith : 0 < C)]
          push_cast; ring_nf
        rwa [← h2]
      have hexp_le : Real.exp (2 * Real.log C * (M : ℝ)) * Real.exp (-b₀ * (M : ℝ) ^ 2) ≤
          Real.exp (-3 * (M : ℝ)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hlin : 2 * Real.log C + 3 ≤ b₀ * (M : ℝ) := by
          have := (div_le_iff₀ hb₀).1 (le_trans hk₀_b hM_ge)
          linarith
        nlinarith
      calc ‖A i j‖
          ≤ C ^ (1 + (k₀ + i.1) + (k₀ + j.1)) * (2 : ℝ) ^ b₀ * Real.exp (-b₀ * (M : ℝ) ^ 2) :=
            hoff_decay i j hij
        _ ≤ (C * Real.exp (2 * Real.log C * (M : ℝ))) * (2 : ℝ) ^ b₀ * Real.exp (-b₀ * (M : ℝ) ^ 2) := by
            gcongr
        _ = K * (Real.exp (2 * Real.log C * (M : ℝ)) * Real.exp (-b₀ * (M : ℝ) ^ 2)) := by
            dsimp only [K]; ring
        _ ≤ K * Real.exp (-3 * (M : ℝ)) := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hK_pos)
    -- Split erase i into j < i and j > i
    let S_lo := (Finset.univ.erase i).filter (fun j : Fin m => j.1 < i.1)
    let S_hi := (Finset.univ.erase i).filter (fun j : Fin m => i.1 < j.1)
    have hsplit : Finset.univ.erase i = S_lo ∪ S_hi := by
      ext j
      simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · intro hji
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with h | h
        · exact Or.inl ⟨hji, h⟩
        · exact Or.inr ⟨hji, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlo_sum : ∑ j ∈ S_lo, ‖A i j‖ ≤ K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) := by
      have hterm : ∀ j ∈ S_lo, ‖A i j‖ ≤ K * Real.exp (-3 * ((k₀ + i.1 : ℕ) : ℝ)) := by
        intro j hj
        have hlt : j.1 < i.1 := (Finset.mem_filter.1 hj).2
        have hne : i ≠ j := fun h => by subst h; omega
        have hmax : max (k₀ + i.1) (k₀ + j.1) = k₀ + i.1 := max_eq_left (by omega)
        simpa [hmax] using hentry j hne
      calc ∑ j ∈ S_lo, ‖A i j‖
          ≤ ∑ _j ∈ S_lo, K * Real.exp (-3 * ((k₀ + i.1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = (S_lo.card : ℝ) * (K * Real.exp (-3 * ((k₀ + i.1 : ℕ) : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k₀ + i.1 : ℕ) : ℝ) * (K * Real.exp (-3 * ((k₀ + i.1 : ℕ) : ℝ))) := by
            have hcard : S_lo.card ≤ k₀ + i.1 := by
              have hsub : S_lo.image Fin.val ⊆ Finset.range i.1 := by
                intro x hx
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
                exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
              have h1 : S_lo.card = (S_lo.image Fin.val).card :=
                (Finset.card_image_of_injective S_lo Fin.val_injective).symm
              have h2 := Finset.card_le_card hsub
              rw [Finset.card_range] at h2
              omega
            gcongr
        _ ≤ Real.exp ((k₀ + i.1 : ℕ) : ℝ) * (K * Real.exp (-3 * ((k₀ + i.1 : ℕ) : ℝ))) := by
            gcongr; linarith [Real.add_one_le_exp ((k₀ + i.1 : ℕ) : ℝ)]
        _ = K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) := by
            have hadd : Real.exp ((k₀ + i.1 : ℕ) : ℝ) * Real.exp (-3 * ((k₀ + i.1 : ℕ) : ℝ)) =
                Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp ((k₀ + i.1 : ℕ) : ℝ) * (K * Real.exp (-3 * ((k₀ + i.1 : ℕ) : ℝ)))
                = K * (Real.exp ((k₀ + i.1 : ℕ) : ℝ) * Real.exp (-3 * ((k₀ + i.1 : ℕ) : ℝ))) := by ring
              _ = K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) := by rw [hadd]
    have hhi_sum : ∑ j ∈ S_hi, ‖A i j‖ ≤ 2 * K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) := by
      have hterm : ∀ j ∈ S_hi, ‖A i j‖ ≤ K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) *
          (Real.exp (-2)) ^ (j.1 - i.1) := by
        intro j hj
        have hlt : i.1 < j.1 := (Finset.mem_filter.1 hj).2
        have hne : i ≠ j := fun h => by subst h; omega
        have hmax : max (k₀ + i.1) (k₀ + j.1) = k₀ + j.1 := max_eq_right (by omega)
        have h1 := hentry j hne
        rw [hmax] at h1
        have h2 : Real.exp (-3 * ((k₀ + j.1 : ℕ) : ℝ)) ≤
            Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) * (Real.exp (-2)) ^ (j.1 - i.1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
          have hsub_cast : ((j.1 - i.1 : ℕ) : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) :=
            Nat.cast_sub (le_of_lt hlt)
          rw [hsub_cast]; push_cast; linarith
        calc ‖A i j‖
            ≤ K * Real.exp (-3 * ((k₀ + j.1 : ℕ) : ℝ)) := h1
          _ ≤ K * (Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) * (Real.exp (-2)) ^ (j.1 - i.1)) :=
              mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
          _ = K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) * (Real.exp (-2)) ^ (j.1 - i.1) := by ring
      -- Bound ∑_{j ∈ S_hi} r^{j - i} ≤ ∑_{t=1}^{m} r^t ≤ 2 for r = exp(-2) < 1/2
      set r := Real.exp (-2 : ℝ)
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_le : r ≤ 1 / 2 := by
        dsimp only [r]
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [Real.add_one_le_exp (2 : ℝ)]
      have hgeom : ∑ j ∈ S_hi, r ^ (j.1 - i.1) ≤ 2 := by
        let img := S_hi.image (fun j : Fin m => j.1 - i.1)
        have hinj_sub : Set.InjOn (fun j : Fin m => j.1 - i.1) (↑S_hi) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha' : i.1 < a.1 := (Finset.mem_filter.1 ha).2
          have hb' : i.1 < b.1 := (Finset.mem_filter.1 hb).2
          exact Fin.ext (by omega)
        have hsum_eq : ∑ j ∈ S_hi, r ^ (j.1 - i.1) = ∑ t ∈ img, r ^ t :=
          (Finset.sum_image hinj_sub).symm
        rw [hsum_eq]
        have hsub_range : img ⊆ Finset.range (m + 1) := by
          intro t ht
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht
          exact Finset.mem_range.2 (by have := j.2; omega)
        have h1 : ∑ t ∈ img, r ^ t ≤ ∑ t ∈ Finset.range (m + 1), r ^ t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => pow_nonneg (le_of_lt hr_pos) _)
        have h2 : ∑ t ∈ Finset.range (m + 1), r ^ t ≤ 2 := by
          have hr_ne1 : r ≠ 1 := by linarith
          rw [geom_sum_eq hr_ne1]
          have hnum : r ^ (m + 1) - 1 ≥ -1 := by linarith [pow_nonneg (le_of_lt hr_pos) (m + 1)]
          have hden : r - 1 ≤ -(1 / 2 : ℝ) := by linarith
          rw [show (r ^ (m + 1) - 1) / (r - 1) = (1 - r ^ (m + 1)) / (1 - r) by
            field_simp [sub_ne_zero.2 hr_ne1, sub_ne_zero.2 (Ne.symm hr_ne1)]; ring]
          rw [div_le_iff₀ (by linarith : 0 < 1 - r)]
          linarith [pow_nonneg (le_of_lt hr_pos) (m + 1)]
        exact le_trans h1 h2
      calc ∑ j ∈ S_hi, ‖A i j‖
          ≤ ∑ j ∈ S_hi, K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) * r ^ (j.1 - i.1) :=
            Finset.sum_le_sum hterm
        _ = K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) * ∑ j ∈ S_hi, r ^ (j.1 - i.1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 2 * K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) := by ring
    have hexp_k0 : Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) ≤ 1 / (2 * (k₀ : ℝ)) := by
      have h1 : 2 * (k₀ : ℝ) ≤ Real.exp (2 * ((k₀ + i.1 : ℕ) : ℝ)) := by
        have hle : 2 * (k₀ : ℝ) ≤ 2 * ((k₀ + i.1 : ℕ) : ℝ) := by push_cast; linarith
        linarith [Real.add_one_le_exp (2 * ((k₀ + i.1 : ℕ) : ℝ))]
      rw [show -2 * ((k₀ + i.1 : ℕ) : ℝ) = -(2 * ((k₀ + i.1 : ℕ) : ℝ)) by ring,
          Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity : (0 : ℝ) < 2 * (k₀ : ℝ)) h1
    have htotal : 3 * K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ)) ≤ c₀ / 2 := by
      calc 3 * K * Real.exp (-2 * ((k₀ + i.1 : ℕ) : ℝ))
          ≤ 3 * K * (1 / (2 * (k₀ : ℝ))) := mul_le_mul_of_nonneg_left hexp_k0 (by positivity)
        _ = 3 * K / (2 * (k₀ : ℝ)) := by ring
        _ ≤ c₀ / 2 := by
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k₀ : ℝ)) (by norm_num)]
            have := (div_lt_iff₀ hc₀).1 hk₀_c
            linarith
    linarith
  obtain ⟨hpd, _, hunit, hrank⟩ := gershgorin_pos_def_full_rank A hHerm c₀ hc₀ hdiag hoff_sum
  exact ⟨hpd, hunit, hrank⟩

/-- **Logarithmic Time-Decay Optimization**:
With `T_j ≤ exp(C₁ exp(C₁ j)) + 1` (`C₁ ≥ 1`), choosing `j = ⌊(1 / (2 C₁)) log log (2 + |u|)⌋`
converts `C_{xy} e^{-c j} + C_{xy} T_j / |u|` into `C'_{xy} (log(2 + |u|))^{-c''}` with
deterministic exponent `c'' = min (c / (2 C₁)) 1 > 0`. -/
theorem log_time_decay_optimization (C₁ c C_xy M₀ : ℝ) (j_min : ℕ)
    (hC₁ : 1 ≤ C₁) (hc : 0 < c) (hCxy : 0 < C_xy) (hM₀ : 0 ≤ M₀)
    (E : ℝ → ℝ)
    (hbound_all : ∀ u : ℝ, E u ≤ M₀)
    (hbound_asymp : ∀ (u : ℝ) (j : ℕ), 0 < |u| → j_min ≤ j →
      E u ≤ C_xy * Real.exp (-c * (j : ℝ)) +
        C_xy * (Real.exp (C₁ * Real.exp (C₁ * (j : ℝ))) + 1) / |u|) :
    let c'' := min (c / (2 * C₁)) 1
    0 < c'' ∧ ∃ C'_xy : ℝ, 0 < C'_xy ∧
      ∀ u : ℝ, E u ≤ C'_xy * (Real.log (2 + |u|)) ^ (-c'') := by
  intro c''
  have hC₁_pos : 0 < C₁ := by linarith
  have hc''_pos : 0 < c'' := lt_min (by positivity) one_pos
  have hc''_le1 : c'' ≤ 1 := min_le_right _ _
  have hc''_le_rate : c'' ≤ c / (2 * C₁) := min_le_left _ _
  -- Threshold L₀ large enough that L ≥ L₀ ensures j ≥ j_min, C₁ √L ≤ L/4, and |u| ≥ 2
  set L₀ : ℝ := max ((4 * C₁) ^ 2) (max (Real.exp (2 * C₁ * ((j_min : ℝ) + 1))) (Real.log 4))
  have hL₀_ge1 : 1 ≤ L₀ := by
    have : 1 ≤ (4 * C₁) ^ 2 := by nlinarith
    exact le_trans this (le_max_left _ _)
  have hL₀_pos : 0 < L₀ := by linarith
  set C_large : ℝ := C_xy * (Real.exp c + 8)
  set C'_xy : ℝ := max C_large (M₀ * L₀ ^ c'' + 1)
  refine ⟨hc''_pos, C'_xy, ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity : 0 < M₀ * L₀ ^ c'' + 1) (le_max_right _ _)
  intro u
  set L := Real.log (2 + |u|)
  have h2u_ge2 : (2 : ℝ) ≤ 2 + |u| := by linarith [abs_nonneg u]
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  by_cases hL_small : L ≤ L₀
  · -- Bounded-time regime: L ≤ L₀ ⇒ L^(-c'') ≥ L₀^(-c'')
    have hpow_le : L ^ c'' ≤ L₀ ^ c'' := Real.rpow_le_rpow (le_of_lt hL_pos) hL_small (le_of_lt hc''_pos)
    have hinv_ge : L₀ ^ (-c'') ≤ L ^ (-c'') := by
      rw [Real.rpow_neg (le_of_lt hL₀_pos), Real.rpow_neg (le_of_lt hL_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos c'') hpow_le
    calc E u ≤ M₀ := hbound_all u
      _ ≤ (M₀ * L₀ ^ c'' + 1) * L₀ ^ (-c'') := by
          have h1 : M₀ * L₀ ^ c'' * L₀ ^ (-c'') = M₀ := by
            rw [mul_assoc, ← Real.rpow_add hL₀_pos, add_neg_cancel, Real.rpow_zero, mul_one]
          have h2 : 0 ≤ L₀ ^ (-c'') := Real.rpow_nonneg (le_of_lt hL₀_pos) _
          linarith
      _ ≤ (M₀ * L₀ ^ c'' + 1) * L ^ (-c'') :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      _ ≤ C'_xy * L ^ (-c'') :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hL_pos) _)
  · -- Large-time asymptotic regime: L > L₀
    push Not at hL_small
    have hL_ge1 : 1 ≤ L := le_trans hL₀_ge1 (le_of_lt hL_small)
    have hL_ge_4C : (4 * C₁) ^ 2 ≤ L := le_trans (le_max_left _ _) (le_of_lt hL_small)
    have hL_ge_exp : Real.exp (2 * C₁ * ((j_min : ℝ) + 1)) ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hL_small)
    have hL_ge_log4 : Real.log 4 ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hL_small)
    have hu_ge2 : 2 ≤ |u| := by
      have h1 : (4 : ℝ) ≤ 2 + |u| := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_log (by linarith : (0 : ℝ) < 2 + |u|)]
        exact Real.exp_le_exp.2 hL_ge_log4
      linarith
    have hu_pos : 0 < |u| := by linarith
    have hu_ge_half : Real.exp L / 2 ≤ |u| := by
      have hexpL : Real.exp L = 2 + |u| := Real.exp_log (by linarith)
      linarith
    -- Choose j = ⌊(1 / (2 C₁)) * log L⌋₊
    let x := Real.log L / (2 * C₁)
    have hx_ge : (j_min : ℝ) + 1 ≤ x := by
      dsimp only [x]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₁)]
      have hlog := Real.log_le_log (Real.exp_pos _) hL_ge_exp
      rw [Real.log_exp] at hlog
      linarith
    let j : ℕ := ⌊x⌋₊
    have hj_le : (j : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hj_gt : x - 1 < (j : ℝ) := by
      have := Nat.lt_floor_add_one x
      linarith
    have hj_ge_min : j_min ≤ j := by
      have : (j_min : ℝ) ≤ (j : ℝ) := by linarith
      exact_mod_cast this
    -- Bound term 1: exp(-c * j) ≤ exp(c) * L^(-c'')
    have hterm1 : Real.exp (-c * (j : ℝ)) ≤ Real.exp c * L ^ (-c'') := by
      have h1 : Real.exp (-c * (j : ℝ)) ≤ Real.exp c * Real.exp (-c * x) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      have h2 : Real.exp (-c * x) = L ^ (-(c / (2 * C₁))) := by
        rw [Real.rpow_def_of_pos hL_pos]
        congr 1; dsimp only [x]; ring
      have h3 : L ^ (-(c / (2 * C₁))) ≤ L ^ (-c'') :=
        Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos c)))
    -- Bound term 2: (exp(C₁ * exp(C₁ * j)) + 1) / |u| ≤ 8 * L^(-c'')
    have hterm2 : (Real.exp (C₁ * Real.exp (C₁ * (j : ℝ))) + 1) / |u| ≤ 8 * L ^ (-c'') := by
      have hC1j : C₁ * (j : ℝ) ≤ Real.log L / 2 := by
        have : C₁ * x = Real.log L / 2 := by dsimp only [x]; field_simp [ne_of_gt hC₁_pos]
        nlinarith
      have hexp_C1j : Real.exp (C₁ * (j : ℝ)) ≤ Real.sqrt L := by
        calc Real.exp (C₁ * (j : ℝ)) ≤ Real.exp (Real.log L / 2) := Real.exp_le_exp.2 hC1j
          _ = L ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring
          _ = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
      have hC1_sqrt : C₁ * Real.exp (C₁ * (j : ℝ)) ≤ L / 4 := by
        have hsqrt_le : 4 * C₁ ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hL_ge_4C
        have h1 : C₁ * Real.sqrt L ≤ L / 4 := by
          have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
          nlinarith [Real.sqrt_nonneg L]
        exact le_trans (mul_le_mul_of_nonneg_left hexp_C1j (le_of_lt hC₁_pos)) h1
      have hnum_le : Real.exp (C₁ * Real.exp (C₁ * (j : ℝ))) + 1 ≤ 2 * Real.exp (L / 4) := by
        have h1 : Real.exp (C₁ * Real.exp (C₁ * (j : ℝ))) ≤ Real.exp (L / 4) :=
          Real.exp_le_exp.2 hC1_sqrt
        have h2 : (1 : ℝ) ≤ Real.exp (L / 4) := Real.one_le_exp (by positivity)
        linarith
      have hquot : (Real.exp (C₁ * Real.exp (C₁ * (j : ℝ))) + 1) / |u| ≤ 4 * Real.exp (-(L / 2)) := by
        calc (Real.exp (C₁ * Real.exp (C₁ * (j : ℝ))) + 1) / |u|
            ≤ (2 * Real.exp (L / 4)) / (Real.exp L / 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hu_ge_half
          _ = 4 * Real.exp (L / 4 - L) := by
              rw [Real.exp_sub]; ring
          _ ≤ 4 * Real.exp (-(L / 2)) := by
              gcongr; linarith
      have hexp_inv : Real.exp (-(L / 2)) ≤ 2 * L ^ (-c'') := by
        have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
        have h2 : Real.exp (-(L / 2)) ≤ (L / 2)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h1
        have h3 : (L / 2)⁻¹ = 2 * L ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one]; field_simp [ne_of_gt hL_pos]
        have h4 : L ^ (-(1 : ℝ)) ≤ L ^ (-c'') :=
          Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
        linarith
      linarith
    have hasymp := hbound_asymp u j hu_pos hj_ge_min
    calc E u
        ≤ C_xy * Real.exp (-c * (j : ℝ)) +
            C_xy * (Real.exp (C₁ * Real.exp (C₁ * (j : ℝ))) + 1) / |u| := hasymp
      _ = C_xy * Real.exp (-c * (j : ℝ)) +
            C_xy * ((Real.exp (C₁ * Real.exp (C₁ * (j : ℝ))) + 1) / |u|) := by ring
      _ ≤ C_xy * (Real.exp c * L ^ (-c'')) + C_xy * (8 * L ^ (-c'')) := by
          gcongr
      _ = C_large * L ^ (-c'') := by dsimp only [C_large]; ring
      _ ≤ C'_xy * L ^ (-c'') :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hL_pos) _)

end ScalarRidgeAndInfiniteRank

end AndersonTools.ScalarCones
