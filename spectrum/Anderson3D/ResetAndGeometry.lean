import Anderson3D.Defs
import AndersonTools.Replay
import AndersonTools.Traces
import AndersonTools.ScalarCones
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Anderson3D Reset Map, Collapsed Geometry, Rational Energy Cuts & Simultaneous Path Bounds
Formalization of the four pillars for
**3D Anderson–Bernoulli Purely Absolutely Continuous Spectrum**:
1. Collapsed Torus Metric, Real-Energy Cut Invertibility & Exponential Active Tails.
2. Local Half-Step Reset Map, Fréchet Derivative, Dual-Norm Contraction & `t^{5000}` Storage.
3. Rational-Function Energy Level Cuts, Oscillation Bound (`D = 6000, 10000`) & Woodbury Transfer.
4. Local Witnesses, Pending Ancestry Recursion, Feasible-Ancestor Cylinders & Simultaneous Path Survival.
-/

namespace Anderson3D.ResetGeom
open scoped BigOperators Matrix ComplexOrder
open Anderson3D
open AndersonTools
noncomputable section

/-!
================================================================================
## Section 1: Collapsed Torus Metric, Real-Energy Cut Invertibility &
## Exponential Active Tails
================================================================================
-/
section CollapsedMetricAndCutTails
/-- Cyclic 1D distance on `ZMod L`. -/
def zmodDist {L : ℕ} [NeZero L] (a b : ZMod L) : ℕ := min (a - b).val (b - a).val
/-- `ℓ¹` lattice distance on `Torus3D L = (ℤ / Lℤ)³`. -/
def torusL1Dist (L : ℕ) [NeZero L] (x y : Torus3D L) : ℕ := ∑ i : Fin 3, zmodDist (x i) (y i)
/-- `ℓ∞` lattice distance on `Torus3D L = (ℤ / Lℤ)³`. -/
def torusLinfDist (L : ℕ) [NeZero L] (x y : Torus3D L) : ℕ := max (zmodDist (x 0) (y 0)) (max (zmodDist (x 1) (y 1)) (zmodDist (x 2) (y 2)))
/-- Nearest-neighbor adjacency on `Torus3D L`. -/
def torusAdj (L : ℕ) [NeZero L] (x y : Torus3D L) : Prop := torusL1Dist L x y = 1
instance (L : ℕ) [NeZero L] (x y : Torus3D L) : Decidable (torusAdj L x y) := by unfold torusAdj; infer_instance
/-- Nearest-neighbor step in direction `k : Fin 6` on `Torus3D L`. -/
def torusStep (L : ℕ) (x : Torus3D L) (k : Fin 6) : Torus3D L := fun i => x i + (unitStep3D k i : ZMod L)
lemma zmodDist_self {L : ℕ} [NeZero L] (a : ZMod L) : zmodDist a a = 0 := by simp [zmodDist]
lemma zmodDist_comm {L : ℕ} [NeZero L] (a b : ZMod L) : zmodDist a b = zmodDist b a := min_comm _ _
lemma zmodDist_eq_zero_iff {L : ℕ} [NeZero L] (a b : ZMod L) : zmodDist a b = 0 ↔ a = b := by
  unfold zmodDist; constructor
  · intro h; rcases min_eq_iff.1 h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h1)
    · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h2)).symm
  · rintro rfl; simp
private lemma zmod_val_add_le {L : ℕ} [NeZero L] (x y : ZMod L) : (x + y).val ≤ x.val + y.val := by rw [ZMod.val_add]; exact Nat.mod_le _ _
private lemma zmodDist_sub_le_add {L : ℕ} [NeZero L] (x y : ZMod L) : min (x - y).val (y - x).val ≤ x.val + y.val := by
  have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
  rcases le_total y.val x.val with hyx | hxy
  · have hc : x - y = ((x.val - y.val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hyx, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact (min_le_left _ _).trans (by rw [hc, ZMod.val_natCast_of_lt (by omega)]; omega)
  · have hc : y - x = ((y.val - x.val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hxy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact (min_le_right _ _).trans (by rw [hc, ZMod.val_natCast_of_lt (by omega)]; omega)
lemma zmodDist_triangle {L : ℕ} [NeZero L] (a b c : ZMod L) : zmodDist a c ≤ zmodDist a b + zmodDist b c := by
  unfold zmodDist
  rcases le_total (a - b).val (b - a).val with hab | hba <;>
  rcases le_total (b - c).val (c - b).val with hbc | hcb
  · rw [min_eq_left hab, min_eq_left hbc, show a - c = (a - b) + (b - c) by ring]
    exact (min_le_left _ _).trans (zmod_val_add_le (a - b) (b - c))
  · rw [min_eq_left hab, min_eq_right hcb, show a - c = (a - b) - (c - b) by ring,
      show c - a = (c - b) - (a - b) by ring]
    exact zmodDist_sub_le_add (a - b) (c - b)
  · rw [min_eq_right hba, min_eq_left hbc, show a - c = (b - c) - (b - a) by ring,
      show c - a = (b - a) - (b - c) by ring, min_comm]
    exact zmodDist_sub_le_add (b - a) (b - c)
  · rw [min_eq_right hba, min_eq_right hcb, show c - a = (b - a) + (c - b) by ring]
    exact (min_le_right _ _).trans (zmod_val_add_le (b - a) (c - b))
lemma zmodDist_add_natCast {L : ℕ} [NeZero L] (a : ZMod L) {k : ℕ} (hk : 2 * k ≤ L) : zmodDist a (a + (k : ZMod L)) = k := by
  have hL : 0 < L := NeZero.pos L; unfold zmodDist
  rw [show a + (k : ZMod L) - a = (k : ZMod L) by ring,
      show a - (a + (k : ZMod L)) = -(k : ZMod L) by ring, min_comm]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hv1 : ((k : ZMod L)).val = k := ZMod.val_natCast_of_lt (by omega)
    have hneg : -(k : ZMod L) = ((L - k : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hv1, hneg, ZMod.val_natCast_of_lt (by omega)]
    exact min_eq_left (by omega)
lemma zmodDist_add_intCast {L : ℕ} [NeZero L] (a : ZMod L) {m : ℤ} (hm : 2 * m.natAbs ≤ L) : zmodDist a (a + (m : ZMod L)) = m.natAbs := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using zmodDist_add_natCast a (k := k) (by simpa using hm)
  · rw [zmodDist_comm, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast]
    have hshift : a + -(k : ZMod L) + (k : ZMod L) = a := by ring
    conv_lhs => rhs; rw [← hshift]
    exact zmodDist_add_natCast (a + -(k : ZMod L)) (by simpa using hm)
lemma zmodDist_eq_one_iff {L : ℕ} [NeZero L] (hL : 3 ≤ L) (a b : ZMod L) : zmodDist a b = 1 ↔ b = a + 1 ∨ b = a - 1 := by
  constructor
  · intro h; unfold zmodDist at h
    rcases min_eq_iff.1 h with ⟨h1, _⟩ | ⟨h2, _⟩
    · have hab : a - b = 1 := by rw [← ZMod.natCast_zmod_val (a - b), h1]; simp
      exact Or.inr (by linear_combination -hab)
    · have hba : b - a = 1 := by rw [← ZMod.natCast_zmod_val (b - a), h2]; simp
      exact Or.inl (by linear_combination hba)
  · rintro (rfl | rfl)
    · simpa using zmodDist_add_natCast a (k := 1) (by omega)
    · rw [sub_eq_add_neg, show (-1 : ZMod L) = ((-1 : ℤ) : ZMod L) by simp]
      simpa using zmodDist_add_intCast a (m := -1) (by omega)
lemma torusL1Dist_self (L : ℕ) [NeZero L] (x : Torus3D L) : torusL1Dist L x x = 0 := by simp [torusL1Dist, zmodDist_self]
lemma torusL1Dist_comm (L : ℕ) [NeZero L] (x y : Torus3D L) : torusL1Dist L x y = torusL1Dist L y x := Finset.sum_congr rfl fun i _ => zmodDist_comm (x i) (y i)
lemma torusL1Dist_triangle (L : ℕ) [NeZero L] (x y z : Torus3D L) : torusL1Dist L x z ≤ torusL1Dist L x y + torusL1Dist L y z := by
  unfold torusL1Dist; rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => zmodDist_triangle (x i) (y i) (z i)
lemma torusAdj_comm (L : ℕ) [NeZero L] (x y : Torus3D L) : torusAdj L x y ↔ torusAdj L y x := by unfold torusAdj; rw [torusL1Dist_comm]
lemma torusAdj_iff_exists_step {L : ℕ} [NeZero L] (hL : 3 ≤ L) (x y : Torus3D L) : torusAdj L x y ↔ ∃ k : Fin 6, y = torusStep L x k := by
  constructor
  · intro h; unfold torusAdj torusL1Dist at h; rw [Fin.sum_univ_three] at h
    have hcases : (zmodDist (x 0) (y 0) = 1 ∧ zmodDist (x 1) (y 1) = 0 ∧ zmodDist (x 2) (y 2) = 0) ∨ (zmodDist (x 0) (y 0) = 0 ∧ zmodDist (x 1) (y 1) = 1 ∧ zmodDist (x 2) (y 2) = 0) ∨
        (zmodDist (x 0) (y 0) = 0 ∧ zmodDist (x 1) (y 1) = 0 ∧ zmodDist (x 2) (y 2) = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · have e1 := (zmodDist_eq_zero_iff _ _).1 h1; have e2 := (zmodDist_eq_zero_iff _ _).1 h2
      rcases (zmodDist_eq_one_iff hL _ _).1 h0 with e0 | e0
      · exact ⟨0, by funext i; fin_cases i <;> simp [torusStep, unitStep3D, e0, e1, e2]⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [torusStep, unitStep3D, e0, e1, e2, sub_eq_add_neg]⟩
    · have e0 := (zmodDist_eq_zero_iff _ _).1 h0; have e2 := (zmodDist_eq_zero_iff _ _).1 h2
      rcases (zmodDist_eq_one_iff hL _ _).1 h1 with e1 | e1
      · exact ⟨2, by funext i; fin_cases i <;> simp [torusStep, unitStep3D, e0, e1, e2]⟩
      · exact ⟨3, by funext i; fin_cases i <;> simp [torusStep, unitStep3D, e0, e1, e2, sub_eq_add_neg]⟩
    · have e0 := (zmodDist_eq_zero_iff _ _).1 h0; have e1 := (zmodDist_eq_zero_iff _ _).1 h1
      rcases (zmodDist_eq_one_iff hL _ _).1 h2 with e2 | e2
      · exact ⟨4, by funext i; fin_cases i <;> simp [torusStep, unitStep3D, e0, e1, e2]⟩
      · exact ⟨5, by funext i; fin_cases i <;> simp [torusStep, unitStep3D, e0, e1, e2, sub_eq_add_neg]⟩
  · rintro ⟨k, rfl⟩; unfold torusAdj torusL1Dist; rw [Fin.sum_univ_three]
    have h1 : ∀ a : ZMod L, zmodDist a (a + 1) = 1 := fun a => (zmodDist_eq_one_iff hL _ _).2 (Or.inl rfl)
    have hm1 : ∀ a : ZMod L, zmodDist a (a + (-1 : ZMod L)) = 1 := fun a => (zmodDist_eq_one_iff hL _ _).2 (Or.inr (by ring))
    fin_cases k <;> simp [torusStep, unitStep3D, zmodDist_self, h1, hm1]
lemma torusStep_injective {L : ℕ} [NeZero L] (hL : 3 ≤ L) (x : Torus3D L) : Function.Injective (torusStep L x) := by
  intro k₁ k₂ h
  have h1ne : (1 : ZMod L) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  have h2ne : (2 : ZMod L) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by simp, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  have hneg : (1 : ZMod L) ≠ -1 := fun h0 => h2ne (by linear_combination h0)
  fin_cases k₁ <;> fin_cases k₂
  all_goals first
    | rfl
    | (exfalso; have c0 := congrFun h 0; have c1 := congrFun h 1; have c2 := congrFun h 2
       simp [torusStep, unitStep3D] at c0 c1 c2
       first | exact h1ne (by linear_combination c0) | exact h1ne (by linear_combination -c0)
             | exact h1ne (by linear_combination c1) | exact h1ne (by linear_combination -c1)
             | exact h1ne (by linear_combination c2) | exact h1ne (by linear_combination -c2)
             | exact hneg (by linear_combination c0) | exact hneg (by linear_combination -c0)
             | exact hneg (by linear_combination c1) | exact hneg (by linear_combination -c1)
             | exact hneg (by linear_combination c2) | exact hneg (by linear_combination -c2))
/-- Valid nearest-neighbor walk on `Torus3D L`. -/
def IsTorusPath (L : ℕ) [NeZero L] : List (Torus3D L) → Prop | [] => False | [_] => True | x :: y :: rest => torusAdj L x y ∧ IsTorusPath L (y :: rest)
/-- Valid nearest-neighbor walk from `x` to `y` on `Torus3D L`. -/
def IsTorusPathBetween (L : ℕ) [NeZero L] (x y : Torus3D L) (p : List (Torus3D L)) : Prop := IsTorusPath L p ∧ p.head? = some x ∧ p.getLast? = some y
/-- Natural-number collapsed path length (0 for edges touching `T`, 1 otherwise). -/
def collapsedLenNat {V : Type*} [DecidableEq V] (T : Finset V) : List V → ℕ | [] => 0 | [_] => 0 | x :: y :: rest => (if x ∈ T ∨ y ∈ T then 0 else 1) + collapsedLenNat T (y :: rest)
lemma collapsedLenNat_cast_eq_pathLen {V : Type*} [DecidableEq V] (T : Finset V) : ∀ p : List V, (collapsedLenNat T p : ℝ) = Replay.pathLen (Replay.collapsedWeight T (fun _ _ => (1 : ℝ))) p
  | [] => by simp [collapsedLenNat, Replay.pathLen]
  | [_] => by simp [collapsedLenNat, Replay.pathLen]
  | x :: y :: rest => by
    simp only [collapsedLenNat, Replay.pathLen, Replay.collapsedWeight, Nat.cast_add]; rw [collapsedLenNat_cast_eq_pathLen T (y :: rest)]; by_cases h : x ∈ T ∨ y ∈ T <;> simp [h]
lemma torusL1Dist_le_length_of_isTorusPath {L : ℕ} [NeZero L] : ∀ {p : List (Torus3D L)} {x y : Torus3D L}, IsTorusPathBetween L x y p → torusL1Dist L x y ≤ p.length - 1
  | [], _, _, h => False.elim h.1
  | [a], x, y, ⟨_, hx, hy⟩ => by have : a = x := Option.some.inj hx; have : a = y := Option.some.inj hy; subst_vars; simp [torusL1Dist_self]
  | a :: b :: rest, x, y, ⟨⟨hadj, hp⟩, hx, hy⟩ => by
    have hax : a = x := Option.some.inj hx; subst hax
    have ih := torusL1Dist_le_length_of_isTorusPath ⟨hp, rfl, by simpa [List.getLast?_cons_cons] using hy⟩
    have := torusL1Dist_triangle L a b y; unfold torusAdj at hadj; simp only [List.length_cons] at ih ⊢; omega
lemma isTorusPathBetween_append {L : ℕ} [NeZero L] {x y z : Torus3D L} {p q : List (Torus3D L)} (hp : IsTorusPathBetween L x y p) (hq : IsTorusPathBetween L y z q) :
    ∃ r : List (Torus3D L), IsTorusPathBetween L x z r ∧ ∀ (T : Finset (Torus3D L)), collapsedLenNat T r = collapsedLenNat T p + collapsedLenNat T q := by
  cases q with
  | nil => exact False.elim hq.1
  | cons q0 qrest =>
    have hq0 : q0 = y := Option.some.inj hq.2.1; subst hq0
    have hjoin : ∀ (u : List (Torus3D L)), IsTorusPath L u → u.getLast? = some q0 → IsTorusPath L (u ++ qrest) ∧ (u ++ qrest).head? = u.head? ∧
        (u ++ qrest).getLast? = (q0 :: qrest).getLast? ∧ ∀ (T : Finset (Torus3D L)), collapsedLenNat T (u ++ qrest) = collapsedLenNat T u + collapsedLenNat T (q0 :: qrest) := by
      intro u; induction u with
      | nil => intro hu; exact False.elim hu
      | cons a rest ih =>
        cases rest with
        | nil =>
          intro _ hl; have ha : a = q0 := Option.some.inj hl; subst ha
          exact ⟨hq.1, rfl, rfl, fun T => by simp [collapsedLenNat]⟩
        | cons b rest' =>
          intro ⟨hab, hrest⟩ hl
          have hl' : (b :: rest').getLast? = some q0 := by simpa [List.getLast?_cons_cons] using hl
          obtain ⟨h1, _, h3, h4⟩ := ih hrest hl'
          refine ⟨⟨hab, h1⟩, rfl, ?_, fun T => ?_⟩
          · cases qrest with
            | nil => simp [hl']
            | cons _ _ => simpa [List.cons_append, List.getLast?_cons_cons] using h3
          · change (if a ∈ T ∨ b ∈ T then 0 else 1) + collapsedLenNat T ((b :: rest') ++ qrest) = _; rw [h4 T]; simp only [collapsedLenNat]; omega
    obtain ⟨h1, h2, h3, h4⟩ := hjoin p hp.1 hp.2.2; exact ⟨p ++ qrest, ⟨h1, h2.trans hp.2.1, h3.trans hq.2.2⟩, h4⟩
private lemma exists_torusPath_coord {L : ℕ} [NeZero L] (hL : 3 ≤ L) (idx : Fin 3) (x : Torus3D L) : ∀ n : ℕ, ∃ p : List (Torus3D L),
    IsTorusPathBetween L x (Function.update x idx (x idx + (n : ZMod L))) p
  | 0 => ⟨[x], ⟨trivial, rfl, by simp only [List.getLast?_singleton, Option.some.injEq]; funext i; by_cases hi : i = idx <;> simp [Function.update, hi]⟩⟩
  | n + 1 => by
    obtain ⟨p, hp⟩ := exists_torusPath_coord hL idx x n
    let y : Torus3D L := Function.update x idx (x idx + (n : ZMod L))
    let z : Torus3D L := Function.update x idx (x idx + ((n + 1 : ℕ) : ZMod L))
    have hadj : torusAdj L y z := by
      unfold torusAdj torusL1Dist
      have hd : ∀ i : Fin 3, zmodDist (y i) (z i) = if i = idx then 1 else 0 := fun i => by
        by_cases hi : i = idx
        · subst hi; simp only [↓reduceIte, y, z, Function.update_self]
          exact (zmodDist_eq_one_iff hL _ _).2 (Or.inl (by push_cast; ring))
        · simp [y, z, hi, zmodDist_self]
      simp_rw [hd]; simp
    obtain ⟨r, hr, _⟩ := isTorusPathBetween_append hp (q := [y, z]) ⟨⟨hadj, trivial⟩, rfl, rfl⟩; exact ⟨r, hr⟩
lemma exists_torusPathBetween {L : ℕ} [NeZero L] (hL : 3 ≤ L) (x y : Torus3D L) : ∃ p : List (Torus3D L), IsTorusPathBetween L x y p := by
  have h1D : ∀ (idx : Fin 3) (u : Torus3D L) (b : ZMod L), ∃ p, IsTorusPathBetween L u (Function.update u idx b) p := fun idx u b => by
    obtain ⟨p, hp⟩ := exists_torusPath_coord hL idx u (b - u idx).val
    exact ⟨p, by simpa [ZMod.natCast_zmod_val] using hp⟩
  let u1 := Function.update x 0 (y 0); let u2 := Function.update u1 1 (y 1)
  have hu3 : Function.update u2 2 (y 2) = y := by funext i; fin_cases i <;> simp [u1, u2]
  obtain ⟨p1, hp1⟩ := h1D 0 x (y 0); obtain ⟨p2, hp2⟩ := h1D 1 u1 (y 1); obtain ⟨p3, hp3⟩ := h1D 2 u2 (y 2); rw [hu3] at hp3; obtain ⟨p12, hp12, _⟩ := isTorusPathBetween_append hp1 hp2
  obtain ⟨p123, hp123, _⟩ := isTorusPathBetween_append hp12 hp3; exact ⟨p123, hp123⟩
open Classical in
/-- Natural-number collapsed distance `d_T(x, y)` on `Torus3D L`. -/
def collapsedDistNat (L : ℕ) [NeZero L] (T : Finset (Torus3D L)) (x y : Torus3D L) : ℕ := if h : ∃ n : ℕ, ∃ p : List (Torus3D L), IsTorusPathBetween L x y p ∧ collapsedLenNat T p = n
  then Nat.find h else 0
/-- Real-valued collapsed distance `d_T(x, y)` on `Torus3D L`. -/
def collapsedDist (L : ℕ) [NeZero L] (T : Finset (Torus3D L)) (x y : Torus3D L) : ℝ := (collapsedDistNat L T x y : ℝ)
lemma collapsedDistNat_le_of_path {L : ℕ} [NeZero L] (T : Finset (Torus3D L)) {x y : Torus3D L} {p : List (Torus3D L)} (hp : IsTorusPathBetween L x y p) :
    collapsedDistNat L T x y ≤ collapsedLenNat T p := by
  classical
  have hex : ∃ n, ∃ q, IsTorusPathBetween L x y q ∧ collapsedLenNat T q = n := ⟨collapsedLenNat T p, p, hp, rfl⟩; unfold collapsedDistNat; rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨p, hp, rfl⟩
lemma exists_path_eq_collapsedDistNat {L : ℕ} [NeZero L] (hL : 3 ≤ L) (T : Finset (Torus3D L)) (x y : Torus3D L) : ∃ p : List (Torus3D L), IsTorusPathBetween L x y p ∧
      collapsedLenNat T p = collapsedDistNat L T x y := by
  classical
  obtain ⟨p0, hp0⟩ := exists_torusPathBetween hL x y; have hex : ∃ n, ∃ q, IsTorusPathBetween L x y q ∧ collapsedLenNat T q = n := ⟨collapsedLenNat T p0, p0, hp0, rfl⟩
  unfold collapsedDistNat; rw [dite_eq_left hex]; exact Nat.find_spec hex
private lemma exists_nodup_subpath {L : ℕ} [NeZero L] (T : Finset (Torus3D L)) : ∀ (k : ℕ) {p : List (Torus3D L)} {x y : Torus3D L}, p.length ≤ k → IsTorusPathBetween L x y p →
      ∃ q : List (Torus3D L), IsTorusPathBetween L x y q ∧ q.Nodup ∧ collapsedLenNat T q ≤ collapsedLenNat T p := by
  intro k; induction k with
  | zero => intro p _ _ hlen hp; cases p with | nil => exact False.elim hp.1 | cons _ _ => simp at hlen
  | succ k ih =>
    intro p x y hlen hp
    cases p with
    | nil => exact False.elim hp.1
    | cons a rest =>
      have ha : a = x := Option.some.inj hp.2.1; subst ha
      cases rest with
      | nil => exact ⟨[a], hp, List.nodup_singleton a, le_rfl⟩
      | cons b rest' =>
        have hlen' : (b :: rest').length ≤ k := by simp only [List.length_cons] at hlen ⊢; omega
        obtain ⟨q, hq, hqnd, hqlen⟩ := ih hlen' ⟨hp.1.2, rfl, by simpa [List.getLast?_cons_cons] using hp.2.2⟩
        by_cases hx : a ∈ q
        · have hdrop : ∀ (u : List (Torus3D L)), IsTorusPath L u → u.Nodup → u.getLast? = some y → a ∈ u →
              ∃ v, IsTorusPathBetween L a y v ∧ v.Nodup ∧ collapsedLenNat T v ≤ collapsedLenNat T u := by
            intro u; induction u with
            | nil => intro hu; exact False.elim hu
            | cons c cs ihu =>
              intro hu hund hulast hamem
              rcases List.mem_cons.1 hamem with rfl | hacs
              · exact ⟨a :: cs, ⟨hu, rfl, hulast⟩, hund, le_rfl⟩
              · cases cs with
                | nil => simp at hacs
                | cons d ds =>
                  obtain ⟨v, hv, hvnd, hvlen⟩ := ihu hu.2 (List.nodup_cons.1 hund).2
                    (by simpa [List.getLast?_cons_cons] using hulast) hacs
                  exact ⟨v, hv, hvnd, hvlen.trans (by simp [collapsedLenNat])⟩
          obtain ⟨v, hv, hvnd, hvlen⟩ := hdrop q hq.1 hqnd hq.2.2 hx
          exact ⟨v, hv, hvnd, hvlen.trans (hqlen.trans (by simp [collapsedLenNat]))⟩
        · cases q with
          | nil => exact False.elim hq.1
          | cons q0 qs =>
            have hq0 : q0 = b := Option.some.inj hq.2.1; subst hq0
            exact ⟨a :: q0 :: qs, ⟨⟨hp.1.1, hq.1⟩, rfl, by simpa [List.getLast?_cons_cons] using hq.2.2⟩, List.nodup_cons.2 ⟨hx, hqnd⟩, by simp only [collapsedLenNat]; omega⟩
lemma exists_nodup_path_eq_collapsedDistNat {L : ℕ} [NeZero L] (hL : 3 ≤ L) (T : Finset (Torus3D L)) (x y : Torus3D L) : ∃ p : List (Torus3D L), IsTorusPathBetween L x y p ∧ p.Nodup ∧
      collapsedLenNat T p = collapsedDistNat L T x y := by
  obtain ⟨p, hp, hlen⟩ := exists_path_eq_collapsedDistNat hL T x y; obtain ⟨q, hq, hqnd, hqle⟩ := exists_nodup_subpath T p.length le_rfl hp; have hge := collapsedDistNat_le_of_path T hq
  exact ⟨q, hq, hqnd, by omega⟩
lemma collapsedDist_nonneg (L : ℕ) [NeZero L] (T : Finset (Torus3D L)) (x y : Torus3D L) : 0 ≤ collapsedDist L T x y := Nat.cast_nonneg _
lemma collapsedDist_self (L : ℕ) [NeZero L] (T : Finset (Torus3D L)) (x : Torus3D L) : collapsedDist L T x x = 0 := by
  have h0 : collapsedDistNat L T x x ≤ 0 := collapsedDistNat_le_of_path T (p := [x]) ⟨trivial, rfl, rfl⟩; simp [collapsedDist, Nat.eq_zero_of_le_zero h0]
lemma collapsedDist_triangle {L : ℕ} [NeZero L] (hL : 3 ≤ L) (T : Finset (Torus3D L)) (x y z : Torus3D L) : collapsedDist L T x z ≤ collapsedDist L T x y + collapsedDist L T y z := by
  obtain ⟨p, hp, hpe⟩ := exists_path_eq_collapsedDistNat hL T x y; obtain ⟨q, hq, hqe⟩ := exists_path_eq_collapsedDistNat hL T y z; obtain ⟨r, hr, hrl⟩ := isTorusPathBetween_append hp hq
  have hle : collapsedDistNat L T x z ≤ collapsedDistNat L T x y + collapsedDistNat L T y z := by
    calc collapsedDistNat L T x z ≤ collapsedLenNat T r := collapsedDistNat_le_of_path T hr
      _ = collapsedLenNat T p + collapsedLenNat T q := hrl T
      _ = collapsedDistNat L T x y + collapsedDistNat L T y z := by rw [hpe, hqe]
  unfold collapsedDist; exact_mod_cast hle
private lemma reverse_torusPath {L : ℕ} [NeZero L] (T : Finset (Torus3D L)) : ∀ {p : List (Torus3D L)} {x y : Torus3D L}, IsTorusPathBetween L x y p →
      IsTorusPathBetween L y x p.reverse ∧ collapsedLenNat T p.reverse = collapsedLenNat T p := by
  intro p; induction p with
  | nil => intro _ _ hp; exact False.elim hp.1
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x y hp; have := Option.some.inj hp.2.1; have := Option.some.inj hp.2.2; subst_vars; exact ⟨hp, rfl⟩
    | cons b rest' =>
      intro x y hp; have hax : a = x := Option.some.inj hp.2.1; subst hax
      obtain ⟨hrev, hlen⟩ := ih ⟨hp.1.2, rfl, by simpa [List.getLast?_cons_cons] using hp.2.2⟩
      have hjoin : ∀ (u : List (Torus3D L)), IsTorusPath L u → u.getLast? = some b → IsTorusPath L (u ++ [a]) ∧ (u ++ [a]).head? = u.head? ∧ (u ++ [a]).getLast? = some a ∧
          collapsedLenNat T (u ++ [a]) = collapsedLenNat T u + (if a ∈ T ∨ b ∈ T then 0 else 1) := by
        intro u; induction u with
        | nil => intro hu; exact False.elim hu
        | cons c cs ihu =>
          cases cs with
          | nil =>
            intro _ hl; have hc : c = b := Option.some.inj hl; subst hc
            exact ⟨⟨(torusAdj_comm L a c).1 hp.1.1, trivial⟩, rfl, rfl, by simp [collapsedLenNat, or_comm]⟩
          | cons d ds =>
            intro ⟨hcd, hcs⟩ hl
            obtain ⟨h1, _, h3, h4⟩ := ihu hcs (by simpa [List.getLast?_cons_cons] using hl)
            refine ⟨⟨hcd, h1⟩, rfl, by simpa [List.cons_append, List.getLast?_cons_cons] using h3, ?_⟩
            change (if c ∈ T ∨ d ∈ T then 0 else 1) + collapsedLenNat T ((d :: ds) ++ [a]) = _; rw [h4]; simp only [collapsedLenNat]; omega
      obtain ⟨h1, h2, h3, h4⟩ := hjoin (b :: rest').reverse hrev.1 hrev.2.2; rw [List.reverse_cons]
      exact ⟨⟨h1, h2.trans hrev.2.1, h3⟩, by rw [h4, hlen]; simp only [collapsedLenNat]; omega⟩
lemma collapsedDist_comm {L : ℕ} [NeZero L] (hL : 3 ≤ L) (T : Finset (Torus3D L)) (x y : Torus3D L) : collapsedDist L T x y = collapsedDist L T y x := by
  have hle : ∀ u v, collapsedDistNat L T u v ≤ collapsedDistNat L T v u := fun u v => by
    obtain ⟨p, hp, hpe⟩ := exists_path_eq_collapsedDistNat hL T v u; obtain ⟨hrev, hlen⟩ := reverse_torusPath T hp
    exact (collapsedDistNat_le_of_path T hrev).trans (by rw [hlen, hpe])
  exact congrArg Nat.cast (le_antisymm (hle x y) (hle y x))
lemma collapsedDist_eq_zero_of_adj_terminal {L : ℕ} [NeZero L] (T : Finset (Torus3D L)) {x y : Torus3D L} (hadj : torusAdj L x y) (hT : x ∈ T ∨ y ∈ T) : collapsedDist L T x y = 0 := by
  have hp : IsTorusPathBetween L x y [x, y] := ⟨⟨hadj, trivial⟩, rfl, rfl⟩; have hle := collapsedDistNat_le_of_path T hp
  simp only [collapsedLenNat, hT, ↓reduceIte, add_zero, Nat.le_zero] at hle; simp [collapsedDist, hle]
lemma collapsedDist_le_one_of_adj {L : ℕ} [NeZero L] (T : Finset (Torus3D L)) {x y : Torus3D L} (hadj : torusAdj L x y) : collapsedDist L T x y ≤ if x ∈ T ∨ y ∈ T then 0 else 1 := by
  have hp : IsTorusPathBetween L x y [x, y] := ⟨⟨hadj, trivial⟩, rfl, rfl⟩; have hle := collapsedDistNat_le_of_path T hp; simp only [collapsedLenNat, add_zero] at hle
  unfold collapsedDist; by_cases h : x ∈ T ∨ y ∈ T <;> simp [h] at hle ⊢
  · exact hle
  · exact_mod_cast hle
lemma abs_collapsedDist_sub_le_of_adj {L : ℕ} [NeZero L] (hL : 3 ≤ L) (T : Finset (Torus3D L)) (z : Torus3D L) {x y : Torus3D L} (hadj : torusAdj L x y) :
    |collapsedDist L T z x - collapsedDist L T z y| ≤ if x ∈ T ∨ y ∈ T then 0 else 1 := by
  have h1 := collapsedDist_triangle hL T z x y; have h2 := collapsedDist_triangle hL T z y x; have hxy := collapsedDist_le_one_of_adj T hadj; rw [collapsedDist_comm hL T y x] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩
lemma collapsedDist_ge_torusL1Dist_empty {L : ℕ} [NeZero L] (hL : 3 ≤ L) (x y : Torus3D L) : (torusL1Dist L x y : ℝ) ≤ collapsedDist L ∅ x y := by
  obtain ⟨p, hp, hpe⟩ := exists_path_eq_collapsedDistNat hL ∅ x y
  have hlen : ∀ q : List (Torus3D L), collapsedLenNat ∅ q = q.length - 1 := by
    intro q; induction q with
    | nil => simp [collapsedLenNat]
    | cons a rest ih =>
      cases rest with
      | nil => simp [collapsedLenNat]
      | cons b bs => simp only [collapsedLenNat, Finset.notMem_empty, or_self, ↓reduceIte, List.length_cons, Nat.add_sub_cancel] at ih ⊢; omega
  unfold collapsedDist; rw [← hpe, hlen p]
  exact_mod_cast torusL1Dist_le_length_of_isTorusPath hp

/-! ### 1B. Visited-Group Counting & Multi-Stage Collapsed Metric -/
private lemma pathLen_take_add_drop {V : Type*} (w : V → V → ℝ) : ∀ (p : List V) (k : ℕ), k < p.length → Replay.pathLen w (p.take (k + 1)) + Replay.pathLen w (p.drop k) = Replay.pathLen w p
  | [], _, hk => by simp at hk
  | [_], k, hk => by have hk0 : k = 0 := by simp at hk; omega
                     subst hk0; simp [Replay.pathLen]
  | a :: b :: rest, 0, _ => by simp [Replay.pathLen]
  | a :: b :: rest, k + 1, hk => by
    have ih := pathLen_take_add_drop w (b :: rest) k (by simp at hk ⊢; omega)
    simp only [List.take_succ_cons, List.drop_succ_cons, Replay.pathLen] at ih ⊢; linarith
private lemma pathLen_nonneg {V : Type*} (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) : ∀ p : List V, 0 ≤ Replay.pathLen w p
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: rest => add_nonneg (hw x y) (pathLen_nonneg w hw (y :: rest))
private lemma pathLen_ge_of_sorted_hits {V : Type*} (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (p : List V) (Δ : ℝ) : ∀ (r : ℕ) (idx : Fin r → ℕ),
      (∀ k : Fin r, idx k < p.length) → StrictMono idx → (∀ (k : ℕ) (hk : k + 1 < r), Δ ≤ Replay.pathLen w ((p.drop (idx ⟨k, by omega⟩)).take (idx ⟨k + 1, hk⟩ - idx ⟨k, by omega⟩ + 1))) →
      ∀ (hr : 1 ≤ r), ((r - 1 : ℕ) : ℝ) * Δ ≤ Replay.pathLen w (p.drop (idx ⟨0, by omega⟩)) := by
  intro r; induction r with
  | zero => intro _ _ _ _ hr; omega
  | succ r ih =>
    intro idx hlt hmono hseg _
    cases r with
    | zero => simp [pathLen_nonneg w hw]
    | succ r' =>
      let idx' : Fin (r' + 1) → ℕ := fun k => idx ⟨k.1 + 1, by omega⟩
      have hmono' : StrictMono idx' := fun a b hab => hmono (Fin.lt_def.2 (Nat.add_lt_add_right (Fin.lt_def.1 hab) 1))
      have ih_res := ih idx' (fun k => hlt _) hmono' (fun k hk => hseg (k + 1) (by omega)) (Nat.succ_pos r')
      have h01 : idx ⟨0, by omega⟩ ≤ idx ⟨1, by omega⟩ := (hmono (Fin.lt_def.2 Nat.zero_lt_one)).le
      have hsplit : Replay.pathLen w ((p.drop (idx ⟨0, by omega⟩)).take (idx ⟨1, by omega⟩ - idx ⟨0, by omega⟩ + 1)) +
          Replay.pathLen w (p.drop (idx ⟨1, by omega⟩)) = Replay.pathLen w (p.drop (idx ⟨0, by omega⟩)) := by
        have h2 := pathLen_take_add_drop w (p.drop (idx ⟨0, by omega⟩)) (idx ⟨1, by omega⟩ - idx ⟨0, by omega⟩)
          (by rw [List.length_drop]; have hlt1 := hlt ⟨1, by omega⟩; omega)
        rwa [List.drop_drop, show idx ⟨0, by omega⟩ + (idx ⟨1, by omega⟩ - idx ⟨0, by omega⟩) = idx ⟨1, by omega⟩ by omega] at h2
      have hcast : ((r' + 1 : ℕ) : ℝ) * Δ = Δ + ((r' : ℕ) : ℝ) * Δ := by push_cast; ring
      change ((r' + 1 : ℕ) : ℝ) * Δ ≤ _; rw [hcast, ← hsplit]
      exact add_le_add (hseg 0 (by omega)) ih_res
/-- **Exact Visited-Group Counting Lemma**: `VGroups.card ≤ 1 + pathLen w p / (a * D - b)`. -/
theorem path_visited_groups_le {V ι : Type*} [DecidableEq V] [DecidableEq ι] (VGroups : Finset ι) (grp : ι → Finset V) (w : V → V → ℝ) (dist : V → V → ℝ)
    (p : List V) {a b D : ℝ} (hw : ∀ x y, 0 ≤ w x y) (hΔ : 0 < a * D - b) (hmeet : ∀ g ∈ VGroups, ∃ v ∈ p, v ∈ grp g)
    (hsep : ∀ g₁ ∈ VGroups, ∀ g₂ ∈ VGroups, g₁ ≠ g₂ → ∀ u ∈ grp g₁, ∀ v ∈ grp g₂, D ≤ dist u v) (hsub : ∀ (i j : ℕ) (hi : i ≤ j) (hj : j < p.length),
      a * dist p[i] p[j] - b ≤ Replay.pathLen w ((p.drop i).take (j - i + 1))) (ha : 0 ≤ a) : (VGroups.card : ℝ) ≤ 1 + Replay.pathLen w p / (a * D - b) := by
  by_cases h0 : VGroups.card = 0
  · rw [h0, Nat.cast_zero]; linarith [div_nonneg (pathLen_nonneg w hw p) hΔ.le]
  · have hpos : 1 ≤ VGroups.card := Nat.one_le_iff_ne_zero.2 h0
    have hhit_ex : ∀ g : {x // x ∈ VGroups}, ∃ i : Fin p.length, p[i.1] ∈ grp g.1 := fun g => by
      obtain ⟨v, hvp, hvg⟩ := hmeet g.1 g.2; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvp; exact ⟨⟨i, hi⟩, hvg⟩
    choose hit hhit using hhit_ex
    have hhit_inj : Function.Injective (fun g : {x // x ∈ VGroups} => (hit g).1) := by
      intro g₁ g₂ heq; dsimp only at heq; by_contra hne; have hfin : hit g₁ = hit g₂ := Fin.ext heq
      have hv2 : p[(hit g₁).1] ∈ grp g₂.1 := by simpa [hfin] using hhit g₂
      have hDle := hsep g₁.1 g₁.2 g₂.1 g₂.2 (fun h => hne (Subtype.ext h)) _ (hhit g₁) _ hv2
      have hself := hsub (hit g₁).1 (hit g₁).1 le_rfl (hit g₁).2
      have htake1 : (p.drop (hit g₁).1).take 1 = [p[(hit g₁).1]] := by rw [List.drop_eq_getElem_cons (hit g₁).2]; rfl
      simp only [Nat.sub_self, zero_add, htake1, Replay.pathLen] at hself; linarith [mul_le_mul_of_nonneg_left hDle ha]
    let S : Finset ℕ := Finset.univ.image (fun g : {x // x ∈ VGroups} => (hit g).1)
    have hScard : S.card = VGroups.card := by rw [Finset.card_image_of_injective _ hhit_inj, Finset.card_univ, Fintype.card_coe]
    let e := S.orderIsoOfFin hScard; let idx : Fin VGroups.card → ℕ := fun k => (e k).1
    have hidx_lt : ∀ k : Fin VGroups.card, idx k < p.length := fun k => by rcases Finset.mem_image.1 (e k).2 with ⟨g, _, hge⟩; dsimp only [idx]; rw [← hge]; exact (hit g).2
    have hseg : ∀ (k : ℕ) (hk : k + 1 < VGroups.card), a * D - b ≤ Replay.pathLen w ((p.drop (idx ⟨k, by omega⟩)).take (idx ⟨k + 1, hk⟩ - idx ⟨k, by omega⟩ + 1)) := fun k hk => by
      rcases Finset.mem_image.1 (e ⟨k, by omega⟩).2 with ⟨g₁, _, hg₁⟩
      rcases Finset.mem_image.1 (e ⟨k + 1, hk⟩).2 with ⟨g₂, _, hg₂⟩
      have hlt_idx : idx ⟨k, by omega⟩ < idx ⟨k + 1, hk⟩ := e.strictMono (Fin.lt_def.2 (Nat.lt_succ_self k))
      have hgne : g₁.1 ≠ g₂.1 := fun h => by have hsub' : g₁ = g₂ := Subtype.ext h; dsimp only [idx] at hlt_idx; rw [← hg₁, ← hg₂, hsub'] at hlt_idx; exact lt_irrefl _ hlt_idx
      have hD := hsep g₁.1 g₁.2 g₂.1 g₂.2 hgne _ (by simpa [idx, hg₁] using hhit g₁) _ (by simpa [idx, hg₂] using hhit g₂)
      have hsub_seg := hsub (idx ⟨k, by omega⟩) (idx ⟨k + 1, hk⟩) hlt_idx.le (hidx_lt ⟨k + 1, hk⟩)
      linarith [mul_le_mul_of_nonneg_left hD ha]
    have hge := pathLen_ge_of_sorted_hits w hw p (a * D - b) VGroups.card idx hidx_lt
      (fun _ _ hab => e.strictMono hab) hseg hpos
    have hdrop_le : Replay.pathLen w (p.drop (idx ⟨0, by omega⟩)) ≤ Replay.pathLen w p := by
      linarith [pathLen_take_add_drop w p (idx ⟨0, by omega⟩) (hidx_lt ⟨0, by omega⟩), pathLen_nonneg w hw (p.take (idx ⟨0, by omega⟩ + 1))]
    have htot : ((VGroups.card : ℝ) - 1) * (a * D - b) ≤ Replay.pathLen w p := by
      have hc : ((VGroups.card - 1 : ℕ) : ℝ) = (VGroups.card : ℝ) - 1 := by rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [← hc]; exact hge.trans hdrop_le
    linarith [(le_div_iff₀ hΔ).2 htot]
/-- **One-Stage Collapsed Metric Group-Addition Theorem on `Torus3D L`**, reusing `AndersonTools.Replay.collapsed_metric_path_group_step`. -/
theorem torus_collapsed_metric_group_step {L : ℕ} [NeZero L] (hL : 3 ≤ L) {ι : Type*} [DecidableEq ι] (T_old : Finset (Torus3D L)) (Groups : Finset ι) (grp : ι → Finset (Torus3D L))
    {a b D : ℝ} {M : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hgap : 2 * (M : ℝ) < a * D - b) (hsize : ∀ g ∈ Groups, (grp g).card ≤ M) (hsep : ∀ g₁ ∈ Groups, ∀ g₂ ∈ Groups, g₁ ≠ g₂ →
      ∀ u ∈ grp g₁, ∀ v ∈ grp g₂, D ≤ (torusL1Dist L u v : ℝ)) (hold : ∀ x y : Torus3D L, a * (torusL1Dist L x y : ℝ) - b ≤ collapsedDist L T_old x y) (x y : Torus3D L) :
    (a - 2 * (M : ℝ) / (a * D - b)) * (torusL1Dist L x y : ℝ) - (b + 2 * (M : ℝ)) ≤ collapsedDist L (T_old ∪ Groups.biUnion grp) x y := by
  let T_new : Finset (Torus3D L) := T_old ∪ Groups.biUnion grp; obtain ⟨p, hp, hnd, hplen⟩ := exists_nodup_path_eq_collapsedDistNat hL T_new x y
  let w_old : Torus3D L → Torus3D L → ℝ := Replay.collapsedWeight T_old (fun _ _ => (1 : ℝ))
  let VGroups : Finset ι := Groups.filter (fun g => ∃ v ∈ p, v ∈ grp g)
  have hw_nn : ∀ u v, 0 ≤ w_old u v := fun u v => by unfold w_old Replay.collapsedWeight; split_ifs <;> norm_num
  have hw_le1 : ∀ u v, w_old u v ≤ 1 := fun u v => by unfold w_old Replay.collapsedWeight; split_ifs <;> norm_num
  have hsub_walk : ∀ (q : List (Torus3D L)), IsTorusPath L q → ∀ (i j : ℕ) (hi : i ≤ j) (hj : j < q.length), IsTorusPathBetween L q[i] q[j] ((q.drop i).take (j - i + 1)) := by
    intro q hq i j hij hj
    have hdrop : ∀ (u : List (Torus3D L)) (k : ℕ) (hk : k < u.length), IsTorusPath L u → IsTorusPath L (u.drop k) ∧ (u.drop k).head? = some u[k] := by
      intro u; induction u with
      | nil => intro _ hk; simp at hk
      | cons c cs ihu =>
        intro k hk hu; cases k with
        | zero => exact ⟨hu, rfl⟩
        | succ k' => cases cs with | nil => simp at hk | cons d ds => exact ihu k' (by simp at hk ⊢; omega) hu.2
    have htake : ∀ (u : List (Torus3D L)) (m : ℕ) (hm : m < u.length), IsTorusPath L u →
        IsTorusPath L (u.take (m + 1)) ∧ (u.take (m + 1)).head? = u.head? ∧ (u.take (m + 1)).getLast? = some u[m] := by
      intro u; induction u with
      | nil => intro _ hm; simp at hm
      | cons c cs ihu =>
        intro m hm hu; cases m with
        | zero => exact ⟨trivial, rfl, rfl⟩
        | succ m' =>
          cases cs with
          | nil => simp at hm
          | cons d ds =>
            obtain ⟨h1, _, h3⟩ := ihu m' (by simp at hm ⊢; omega) hu.2
            exact ⟨⟨hu.1, h1⟩, rfl, by simpa [List.take_succ_cons, List.getLast?_cons] using h3⟩
    obtain ⟨hd1, hd2⟩ := hdrop q i (by omega) hq
    obtain ⟨ht1, ht2, ht3⟩ := htake (q.drop i) (j - i) (by simp; omega) hd1
    exact ⟨ht1, ht2.trans hd2, by simpa [List.getElem_drop, show i + (j - i) = j by omega] using ht3⟩
  have hsub : ∀ (i j : ℕ) (hi : i ≤ j) (hj : j < p.length), a * (torusL1Dist L p[i] p[j] : ℝ) - b ≤ Replay.pathLen w_old ((p.drop i).take (j - i + 1)) := fun i j hi hj =>
    (hold p[i] p[j]).trans (by
      rw [← collapsedLenNat_cast_eq_pathLen T_old]
      exact Nat.cast_le.2 (collapsedDistNat_le_of_path T_old (hsub_walk p hp.1 i j hi hj)))
  have hvisit : (VGroups.card : ℝ) ≤ 1 + Replay.pathLen w_old p / (a * D - b) := path_visited_groups_le VGroups grp w_old (fun u v => (torusL1Dist L u v : ℝ)) p hw_nn
      (by linarith [Nat.cast_nonneg (α := ℝ) M]) (fun g hg => (Finset.mem_filter.1 hg).2)
      (fun g₁ hg₁ g₂ hg₂ hne u hu v hv => hsep g₁ (Finset.mem_filter.1 hg₁).1 g₂ (Finset.mem_filter.1 hg₂).1 hne u hu v hv)
      hsub ha0
  have hold_p : a * (torusL1Dist L x y : ℝ) - b ≤ Replay.pathLen w_old p :=
    (hold x y).trans (by rw [← collapsedLenNat_cast_eq_pathLen T_old]; exact Nat.cast_le.2 (collapsedDistNat_le_of_path T_old hp))
  have hstep := Replay.collapsed_metric_path_group_step VGroups grp w_old p hw_le1 hnd
    (fun g hg => hsize g (Finset.mem_filter.1 hg).1) ha1 hb (Nat.cast_nonneg _) hgap hold_p hvisit
  have haux : ∀ q : List (Torus3D L), (∀ v ∈ q, v ∈ p) → Replay.pathLen (Replay.collapsedWeight (VGroups.biUnion grp) w_old) q =
        Replay.pathLen (Replay.collapsedWeight T_new (fun _ _ => (1 : ℝ))) q := by
    intro q; induction q with
    | nil => intro _; rfl
    | cons u rest ihq =>
      cases rest with
      | nil => intro _; rfl
      | cons v rest' =>
        intro hmem; simp only [Replay.pathLen]; rw [ihq (fun z hz => hmem z (List.mem_cons_of_mem u hz))]; congr 1
        have hu_p : u ∈ p := hmem u List.mem_cons_self; have hv_p : v ∈ p := hmem v (List.mem_cons_of_mem u List.mem_cons_self)
        have hiff : (u ∈ VGroups.biUnion grp ∨ v ∈ VGroups.biUnion grp) ∨ (u ∈ T_old ∨ v ∈ T_old) ↔ u ∈ T_new ∨ v ∈ T_new := by
          simp only [T_new, VGroups, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]; constructor
          · rintro ((⟨g, ⟨hg, _⟩, hu⟩ | ⟨g, ⟨hg, _⟩, hv⟩) | (hu | hv))
            · exact Or.inl (Or.inr ⟨g, hg, hu⟩)
            · exact Or.inr (Or.inr ⟨g, hg, hv⟩)
            · exact Or.inl (Or.inl hu)
            · exact Or.inr (Or.inl hv)
          · rintro ((hu | ⟨g, hg, hu⟩) | (hv | ⟨g, hg, hv⟩))
            · exact Or.inr (Or.inl hu)
            · exact Or.inl (Or.inl ⟨g, ⟨hg, u, hu_p, hu⟩, hu⟩)
            · exact Or.inr (Or.inr hv)
            · exact Or.inl (Or.inr ⟨g, ⟨hg, v, hv_p, hv⟩, hv⟩)
        dsimp only [Replay.collapsedWeight, w_old]
        by_cases h1 : u ∈ VGroups.biUnion grp ∨ v ∈ VGroups.biUnion grp
        · have h2 := hiff.1 (Or.inl h1); simp only [h1, h2, ↓reduceIte]
        · by_cases h3 : u ∈ T_old ∨ v ∈ T_old
          · have h2 := hiff.1 (Or.inr h3); simp only [h1, h3, h2, ↓reduceIte]
          · have h2 : ¬(u ∈ T_new ∨ v ∈ T_new) := fun h => by rcases hiff.2 h with ha | hb <;> [exact h1 ha; exact h3 hb]
            simp only [h1, h3, h2, ↓reduceIte]
  have hpeq : Replay.pathLen (Replay.collapsedWeight (VGroups.biUnion grp) w_old) p = collapsedDist L T_new x y := by
    rw [haux p (fun _ h => h), ← collapsedLenNat_cast_eq_pathLen T_new p, hplen]; rfl
  linarith
/-- **Multi-Stage Collapsed Metric Theorem on `Torus3D L`**, reusing `AndersonTools.Replay.metric_multistage_slope_ge_half`. -/
theorem torus_multistage_collapsed_metric {L : ℕ} [NeZero L] (hL : 3 ≤ L) (N : ℕ) (ι : ℕ → Type*) [∀ j, DecidableEq (ι j)]
    (Groups : (j : ℕ) → Finset (ι j)) (grp : (j : ℕ) → ι j → Finset (Torus3D L)) (M : ℕ → ℕ) (D : ℕ → ℝ) (hDpos : ∀ j < N, 0 < D j) (hsize : ∀ j < N, ∀ g ∈ Groups j, (grp j g).card ≤ M j)
    (hsep : ∀ j < N, ∀ g₁ ∈ Groups j, ∀ g₂ ∈ Groups j, g₁ ≠ g₂ → ∀ u ∈ grp j g₁, ∀ v ∈ grp j g₂, D j ≤ (torusL1Dist L u v : ℝ))
    (hb_small : ∀ j < N, ∑ k ∈ Finset.range j, (2 * (M k : ℝ)) ≤ D j / 6) (hM_small : ∀ j < N, 2 * (M j : ℝ) < D j / 3) (hsum_slope : ∑ j ∈ Finset.range N, 6 * (M j : ℝ) / D j ≤ 1 / 2) :
    let T_stage : ℕ → Finset (Torus3D L) := Nat.rec ∅ (fun j prev => prev ∪ (Groups j).biUnion (grp j))
    ∀ x y : Torus3D L, (1 / 2 : ℝ) * (torusL1Dist L x y : ℝ) - ∑ j ∈ Finset.range N, (2 * (M j : ℝ)) ≤ collapsedDist L (T_stage N) x y := by
  intro T_stage; let a : ℕ → ℝ := Nat.rec 1 (fun j prev => prev - 6 * (M j : ℝ) / D j)
  let b : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, (2 * (M j : ℝ))
  have ha_half : ∀ n ≤ N, (1 / 2 : ℝ) ≤ a n := fun n hn => Replay.metric_multistage_slope_ge_half (a := a) (M := fun j => (M j : ℝ)) (D := D) rfl (fun _ => le_rfl) n
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j hj _ => div_nonneg (by positivity) (hDpos j (Finset.mem_range.1 hj)).le).trans hsum_slope)
  have ha_le1 : ∀ n ≤ N, a n ≤ 1 := by
    intro n; induction n with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk; have := ih (by omega)
      have : 0 ≤ 6 * (M k : ℝ) / D k := div_nonneg (by positivity) (hDpos k (by omega)).le
      change a k - 6 * (M k : ℝ) / D k ≤ 1; linarith
  have hind : ∀ n ≤ N, ∀ x y : Torus3D L, a n * (torusL1Dist L x y : ℝ) - b n ≤ collapsedDist L (T_stage n) x y := by
    intro n; induction n with
    | zero =>
      intro _ x y; change 1 * (torusL1Dist L x y : ℝ) - ∑ j ∈ Finset.range 0, (2 * (M j : ℝ)) ≤ collapsedDist L ∅ x y; simp only [Finset.range_zero, Finset.sum_empty, one_mul, sub_zero]
      exact collapsedDist_ge_torusL1Dist_empty hL x y
    | succ k ih =>
      intro hk x y; have hkN : k < N := by omega
      have hDk : 0 < D k := hDpos k hkN
      have hden : D k / 3 ≤ a k * D k - b k := by
        linarith [mul_le_mul_of_nonneg_right (ha_half k (by omega)) hDk.le, hb_small k hkN]
      have hgap : 2 * (M k : ℝ) < a k * D k - b k := lt_of_lt_of_le (hM_small k hkN) hden
      have hstep := torus_collapsed_metric_group_step hL (T_stage k) (Groups k) (grp k)
        (by linarith [ha_half k (by omega)]) (ha_le1 k (by omega))
        (Finset.sum_nonneg fun _ _ => by positivity) hgap (hsize k hkN) (hsep k hkN) (ih (by omega)) x y
      have hslope : 2 * (M k : ℝ) / (a k * D k - b k) ≤ 6 * (M k : ℝ) / D k := by
        rw [div_le_div_iff₀ (by linarith) hDk]; nlinarith [Nat.cast_nonneg (α := ℝ) (M k)]
      have hmul := mul_le_mul_of_nonneg_right (by linarith : a k - 6 * (M k : ℝ) / D k ≤ a k - 2 * (M k : ℝ) / (a k * D k - b k)) (Nat.cast_nonneg (α := ℝ) (torusL1Dist L x y))
      change (a k - 6 * (M k : ℝ) / D k) * _ - (∑ j ∈ Finset.range (k + 1), _) ≤ _; rw [Finset.sum_range_succ]; linarith
  intro x y; linarith [hind N le_rfl x y, mul_le_mul_of_nonneg_right (ha_half N le_rfl) (Nat.cast_nonneg (α := ℝ) (torusL1Dist L x y))]

/-! ### 1C. Real-Energy Cut Invertibility via Unique Continuation -/
/-- Nearest-neighbor adjacency matrix on `Torus3D L`. -/
def torusAdjMat (L : ℕ) [NeZero L] : Matrix (Torus3D L) (Torus3D L) ℂ := fun x y => if torusAdj L x y then 1 else 0
/-- Cut Schrödinger operator `M_S = (-A + diag(y) - E I)|_S` on `S ⊆ Torus3D L`. -/
def cutSchrodingerMat (L : ℕ) [NeZero L] (S : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) : Matrix {x // x ∈ S} {x // x ∈ S} ℂ :=
  fun i j => (if i = j then y i.1 - (E : ℂ) else 0) - if torusAdj L i.1 j.1 then 1 else 0
private def liftToTorus (L : ℕ) (x₀ : Torus3D L) (z : ScalarCones.Z3) : Torus3D L | 0 => x₀ 0 + (z.1 : ZMod L) | 1 => x₀ 1 + (z.2.1 : ZMod L) | 2 => x₀ 2 + (z.2.2 : ZMod L)
private lemma liftToTorus_dirVec (L : ℕ) (x₀ : Torus3D L) (z : ScalarCones.Z3) (d : ScalarCones.Dir6) : liftToTorus L x₀ (ScalarCones.z3Add z (ScalarCones.dirVec d)) =
      torusStep L (liftToTorus L x₀ z) (match d with | .pos1 => 0 | .neg1 => 1 | .pos2 => 2 | .neg2 => 3 | .pos3 => 4 | .neg3 => 5) := by
  cases d <;> funext i <;> fin_cases i <;>
    simp [liftToTorus, ScalarCones.z3Add, ScalarCones.dirVec, torusStep, unitStep3D, add_assoc]
private lemma liftToTorus_injOn_cube {L : ℕ} [NeZero L] (x₀ : Torus3D L) (r : ℕ) (hL : 4 * r + 2 < L) {z₁ z₂ : ScalarCones.Z3} (hz₁ : z₁ ∈ ScalarCones.cubeFinset r ScalarCones.z3Zero)
    (hz₂ : z₂ ∈ ScalarCones.cubeFinset r ScalarCones.z3Zero) (heq : liftToTorus L x₀ z₁ = liftToTorus L x₀ z₂) : z₁ = z₂ := by
  rw [ScalarCones.mem_cubeFinset_iff, ScalarCones.lInfDist_zero_right, ScalarCones.lInfNorm_le_iff] at hz₁ hz₂
  have hc : ∀ a b : ℤ, |a| ≤ r → |b| ≤ r → (a : ZMod L) = (b : ZMod L) → a = b := fun a b ha hb hab => by
    have hdiff : ((a - b : ℤ) : ZMod L) = 0 := by push_cast; exact sub_eq_zero.2 hab
    have ha' := abs_le.1 ha; have hb' := abs_le.1 hb
    have hd := zmodDist_add_intCast (L := L) (0 : ZMod L) (m := a - b) (by omega)
    rw [zero_add, hdiff, zmodDist_self] at hd; omega
  exact Prod.ext (hc _ _ hz₁.1 hz₂.1 (add_left_cancel (congrFun heq 0)))
    (Prod.ext (hc _ _ hz₁.2.1 hz₂.2.1 (add_left_cancel (congrFun heq 1))) (hc _ _ hz₁.2.2 hz₂.2.2 (add_left_cancel (congrFun heq 2))))
private lemma exists_preimage_cube_of_l1Dist {L : ℕ} [NeZero L] (x₀ : Torus3D L) (R : ℕ) {x : Torus3D L} (hx : torusL1Dist L x₀ x ≤ R) :
    ∃ z ∈ ScalarCones.cubeFinset R ScalarCones.z3Zero, liftToTorus L x₀ z = x := by
  have h1D : ∀ a b : ZMod L, zmodDist a b ≤ R → ∃ m : ℤ, |m| ≤ R ∧ a + (m : ZMod L) = b := fun a b hab => by
    unfold zmodDist at hab; rcases le_total (a - b).val (b - a).val with h1 | h2
    · rw [min_eq_left h1] at hab
      exact ⟨-((a - b).val : ℤ), by rw [abs_neg, Int.abs_natCast]; exact_mod_cast hab, by push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
    · rw [min_eq_right h2] at hab
      exact ⟨((b - a).val : ℤ), by rw [Int.abs_natCast]; exact_mod_cast hab, by push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
  unfold torusL1Dist at hx; rw [Fin.sum_univ_three] at hx
  obtain ⟨m0, hm0, e0⟩ := h1D (x₀ 0) (x 0) (by omega)
  obtain ⟨m1, hm1, e1⟩ := h1D (x₀ 1) (x 1) (by omega)
  obtain ⟨m2, hm2, e2⟩ := h1D (x₀ 2) (x 2) (by omega)
  exact ⟨(m0, m1, m2), by rw [ScalarCones.mem_cubeFinset_iff, ScalarCones.lInfDist_zero_right, ScalarCones.lInfNorm_le_iff]; exact ⟨hm0, hm1, hm2⟩,
    by funext i; fin_cases i <;> simp [liftToTorus, e0, e1, e2]⟩
/-- Helper: finite-dimensional square matrix over `ℂ` with injective `mulVecLin` has unit det. -/
lemma isUnit_det_of_mulVec_injective {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hinj : ∀ u : n → ℂ, A *ᵥ u = 0 → u = 0) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]; intro hdet; obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet; exact hvne (hinj v hv0)
/-- **Unconditional Real-Energy Cut Invertibility Theorem**, proved directly via `AndersonTools.ScalarCones.schrodinger_cube_restriction_injective`. -/
theorem cut_hamiltonian_invertible_real_energy {L : ℕ} [NeZero L] (S T : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) {B_met : ℝ} (hL : 4 * (Nat.ceil (2 * B_met) + 2) + 2 < L)
    (hno_cut_term : ∀ x ∈ S, x ∈ T → ∀ w : Torus3D L, torusAdj L x w → w ∈ S) (hreal_T : ∀ x ∈ S, x ∈ T → (y x).im = 0) (hdamp_A : ∀ x ∈ S, x ∉ T → (y x).im < 0)
    (hmetric : ∀ x z : Torus3D L, (1 / 2 : ℝ) * (torusL1Dist L x z : ℝ) - B_met ≤ collapsedDist L T x z) : IsUnit (cutSchrodingerMat L S y E).det := by
  have hL3 : 3 ≤ L := by omega
  apply isUnit_det_of_mulVec_injective; intro u hu
  have hu_active : ∀ i : {x // x ∈ S}, i.1 ∉ T → u i = 0 := by
    let H_neg : Matrix {x // x ∈ S} {x // x ∈ S} ℂ := fun i j => -(if torusAdj L i.1 j.1 then (1 : ℂ) else 0)
    have hH_herm : H_neg.IsHermitian := by
      ext i j; change star (H_neg j i) = H_neg i j; dsimp only [H_neg]
      by_cases h : torusAdj L j.1 i.1
      · have h' : torusAdj L i.1 j.1 := (torusAdj_comm L j.1 i.1).1 h; simp only [h, h', ↓reduceIte, star_neg, star_one]
      · have h' : ¬ torusAdj L i.1 j.1 := fun hc => h ((torusAdj_comm L i.1 j.1).1 hc)
        simp only [h, h', ↓reduceIte, neg_zero, star_zero]
    have hM_eq : cutSchrodingerMat L S y E = H_neg + Matrix.diagonal (fun i => y i.1 - (E : ℂ)) := by
      ext i j; change (if i = j then y i.1 - (E : ℂ) else 0) - (if torusAdj L i.1 j.1 then 1 else 0) = (-(if torusAdj L i.1 j.1 then (1 : ℂ) else 0)) + (if i = j then y i.1 - (E : ℂ) else 0)
      ring
    have him_H : (Traces.cInner u (H_neg *ᵥ u)).im = 0 := by
      have hconj : star (Traces.cInner u (H_neg *ᵥ u)) = Traces.cInner u (H_neg *ᵥ u) := by rw [Traces.cInner_conj_symm, Traces.cInner_mulVec_left, hH_herm.eq]
      have := congrArg Complex.im hconj; simp only [RCLike.star_def, Complex.conj_im] at this; linarith
    have hc0 : (Traces.cInner u ((cutSchrodingerMat L S y E) *ᵥ u)).im = 0 := by rw [hu]; simp [Traces.cInner]
    have hsplit : (Traces.cInner u ((cutSchrodingerMat L S y E) *ᵥ u)).im = ∑ i : {x // x ∈ S}, (y i.1).im * ‖u i‖ ^ 2 := by
      rw [hM_eq, Matrix.add_mulVec, Traces.cInner_add_right, Complex.add_im, him_H, zero_add]; unfold Traces.cInner; rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec_diagonal]
      have hn : star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [show star (u i) * ((y i.1 - (E : ℂ)) * u i) = (y i.1 - (E : ℂ)) * (star (u i) * u i) by ring,
          hn, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.ofReal_im]
      ring
    have hsum0 : ∑ j : {x // x ∈ S}, (-(y j.1).im * ‖u j‖ ^ 2) = 0 := by
      have : ∑ j : {x // x ∈ S}, (-(y j.1).im * ‖u j‖ ^ 2) = -(∑ j : {x // x ∈ S}, (y j.1).im * ‖u j‖ ^ 2) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    intro i hiA
    have hnn : ∀ j ∈ (Finset.univ : Finset {x // x ∈ S}), 0 ≤ -(y j.1).im * ‖u j‖ ^ 2 := fun j _ => by
      by_cases hj : j.1 ∈ T
      · rw [hreal_T j.1 j.2 hj]; simp
      · exact mul_nonneg (neg_nonneg.2 (hdamp_A j.1 j.2 hj).le) (sq_nonneg _)
    have hzi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum0 i (Finset.mem_univ i)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [neg_pos.2 (hdamp_A i.1 i.2 hiA)]))
  let uExt : Torus3D L → ℂ := fun x => if hx : x ∈ S then u ⟨x, hx⟩ else 0
  have huExt_supp : ∀ x, uExt x ≠ 0 → x ∈ S ∧ x ∈ T := fun x hx => by
    by_cases hS : x ∈ S
    · exact ⟨hS, by by_contra hT; exact hx (by simp [uExt, hS, hu_active ⟨x, hS⟩ hT])⟩
    · exact absurd (by simp [uExt, hS]) hx
  have hstep_sum : ∀ (f : Torus3D L → ℂ) (z : Torus3D L), ∑ k : Fin 6, f (torusStep L z k) = ∑ w : Torus3D L, if torusAdj L z w then f w else 0 := fun f z => by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => torusStep L z k) (fun k _ => by simp [torusAdj_iff_exists_step hL3])
      (fun _ _ _ _ h => torusStep_injective hL3 z h) (fun w hw => ?_) (fun _ _ => rfl)
    obtain ⟨k, rfl⟩ := (torusAdj_iff_exists_step hL3 z w).1 (Finset.mem_filter.1 hw).2; exact ⟨k, Finset.mem_univ k, rfl⟩
  have huExt_eq : ∀ z : Torus3D L, (y z - (E : ℂ)) * uExt z - ∑ k : Fin 6, uExt (torusStep L z k) = 0 := fun z => by
    rw [hstep_sum uExt z]
    by_cases hzS : z ∈ S
    · have hrow := congrFun hu ⟨z, hzS⟩; change ∑ j : {x // x ∈ S}, cutSchrodingerMat L S y E ⟨z, hzS⟩ j * u j = 0 at hrow
      have hsum_S : ∑ w : Torus3D L, (if torusAdj L z w then uExt w else 0) = ∑ j : {x // x ∈ S}, (if torusAdj L z j.1 then 1 else 0) * u j := by
        rw [← Finset.sum_subset (Finset.subset_univ S), ← Finset.sum_coe_sort S]
        · exact Finset.sum_congr rfl fun j _ => by by_cases h : torusAdj L z j.1 <;> simp [uExt, j.2, h]
        · intro w _ hwS; simp [uExt, hwS]
      have hdiag : ∑ j : {x // x ∈ S}, (if (⟨z, hzS⟩ : {x // x ∈ S}) = j then y z - (E : ℂ) else 0) * u j = (y z - (E : ℂ)) * uExt z := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, uExt, hzS, ↓reduceDIte]
      have hrow' : (y z - (E : ℂ)) * uExt z - ∑ j : {x // x ∈ S}, (if torusAdj L z j.1 then 1 else 0) * u j = ∑ j : {x // x ∈ S}, cutSchrodingerMat L S y E ⟨z, hzS⟩ j * u j := by
        rw [← hdiag]; simp only [cutSchrodingerMat, sub_mul, Finset.sum_sub_distrib]
      rw [hsum_S, hrow', hrow]
    · have hnbr : ∀ w, torusAdj L z w → uExt w = 0 := fun w hadj => by
        by_contra hne; obtain ⟨hwS, hwT⟩ := huExt_supp w hne
        exact hzS (hno_cut_term w hwS hwT z ((torusAdj_comm L z w).1 hadj))
      simp only [uExt, hzS, ↓reduceDIte, mul_zero, zero_sub]
      rw [Finset.sum_eq_zero (fun w _ => by
        by_cases h : torusAdj L z w
        · simp only [h, ↓reduceIte]; exact hnbr w h
        · simp only [h, ↓reduceIte]), neg_zero]
  funext i₀; by_contra hne0; let x₀ := i₀.1; let v : Torus3D L → ℂ := fun x => if collapsedDist L T x₀ x = 0 then uExt x else 0
  have hv_eq : ∀ z : Torus3D L, (y z - (E : ℂ)) * v z - ∑ k : Fin 6, v (torusStep L z k) = 0 := fun z => by
    rw [hstep_sum v z]
    by_cases hzC : collapsedDist L T x₀ z = 0
    · have hmatch : ∀ w, torusAdj L z w → v w = uExt w := fun w hadj => by
        by_cases hwT : w ∈ T
        · have hdw : collapsedDist L T x₀ w = 0 := le_antisymm (by
            linarith [collapsedDist_triangle hL3 T x₀ z w, collapsedDist_eq_zero_of_adj_terminal T hadj (Or.inr hwT)])
            (collapsedDist_nonneg L T x₀ w)
          simp [v, hdw]
        · have : uExt w = 0 := by by_contra hne; exact hwT (huExt_supp w hne).2
          simp [v, this]
      have hs : ∑ w : Torus3D L, (if torusAdj L z w then v w else 0) = ∑ k : Fin 6, uExt (torusStep L z k) := by
        rw [hstep_sum uExt z]; exact Finset.sum_congr rfl fun w _ => by by_cases h : torusAdj L z w <;> simp [h, hmatch]
      rw [hs]; simp only [v, hzC, ↓reduceIte]; exact huExt_eq z
    · have hnbr : ∀ w, torusAdj L z w → v w = 0 := fun w hadj => by
        by_cases hwC : collapsedDist L T x₀ w = 0
        · by_cases hwT : w ∈ T
          · exfalso; exact hzC (le_antisymm (by
              linarith [collapsedDist_triangle hL3 T x₀ w z, collapsedDist_eq_zero_of_adj_terminal T ((torusAdj_comm L z w).1 hadj) (Or.inl hwT)])
              (collapsedDist_nonneg L T x₀ z))
          · have : uExt w = 0 := by by_contra hne; exact hwT (huExt_supp w hne).2
            simp [v, this]
        · simp [v, hwC]
      simp only [v, hzC, ↓reduceIte, mul_zero, zero_sub]
      rw [Finset.sum_eq_zero (fun w _ => by
        by_cases h : torusAdj L z w
        · simp only [h, ↓reduceIte]; exact hnbr w h
        · simp only [h, ↓reduceIte]), neg_zero]
  let R : ℕ := Nat.ceil (2 * B_met); let r : ℕ := R + 1
  have hsupp_R : ∀ x, v x ≠ 0 → torusL1Dist L x₀ x ≤ R := fun x hvx => by
    have hxC : collapsedDist L T x₀ x = 0 := by by_contra hne; exact hvx (by simp [v, hne])
    have : (torusL1Dist L x₀ x : ℝ) ≤ (R : ℝ) := by linarith [hmetric x₀ x, Nat.le_ceil (2 * B_met)]
    exact_mod_cast this
  let V_Z3 : ScalarCones.Z3 → ℂ := fun z => y (liftToTorus L x₀ z)
  let g : ScalarCones.cubeFinset (r - 1) ScalarCones.z3Zero → ℂ := fun z => v (liftToTorus L x₀ z.1)
  have hmatch_z : ∀ z ∈ ScalarCones.cubeFinset (r + 1) ScalarCones.z3Zero, (if hz : z ∈ ScalarCones.cubeFinset (r - 1) ScalarCones.z3Zero then g ⟨z, hz⟩ else 0) =
        v (liftToTorus L x₀ z) := fun z hz => by
    by_cases hzm : z ∈ ScalarCones.cubeFinset (r - 1) ScalarCones.z3Zero
    · simp [g, hzm]
    · simp only [hzm, ↓reduceDIte]; symm; by_contra hvne; obtain ⟨z', hz', hlift⟩ := exists_preimage_cube_of_l1Dist x₀ R (hsupp_R _ hvne)
      have hzeq := liftToTorus_injOn_cube x₀ (r + 1) (by omega) hz (ScalarCones.cubeFinset_mono (by omega) hz') hlift.symm
      subst hzeq; exact hzm (by simpa [r] using hz')
  have hg0 : g = 0 := by
    apply ScalarCones.schrodinger_cube_restriction_injective V_Z3 (E : ℂ) r (Nat.succ_pos R); funext ⟨w, hw⟩
    have hdir : ∀ d : ScalarCones.Dir6, ScalarCones.z3Add w (ScalarCones.dirVec d) ∈ ScalarCones.cubeFinset (r + 1) ScalarCones.z3Zero := fun d => by
      rw [ScalarCones.mem_cubeFinset_iff, ScalarCones.lInfDist_zero_right, ScalarCones.lInfNorm_le_iff] at hw ⊢; have := abs_le.1 hw.1; have := abs_le.1 hw.2.1; have := abs_le.1 hw.2.2
      cases d <;> simp only [ScalarCones.z3Add, ScalarCones.dirVec] <;>
        exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
    have h0_ite : ∀ z : ScalarCones.Z3, (if _ : z ∈ ScalarCones.cubeFinset (r - 1) ScalarCones.z3Zero then (0 : ℂ) else 0) = 0 := fun _ => by split_ifs <;> rfl
    simp only [ScalarCones.schrodingerOp, ScalarCones.adjSum, V_Z3, Pi.zero_apply, h0_ite, mul_zero, add_zero, sub_zero]
    rw [hmatch_z w (ScalarCones.cubeFinset_mono (by omega) hw), hmatch_z _ (hdir .pos1), hmatch_z _ (hdir .neg1), hmatch_z _ (hdir .pos2),
        hmatch_z _ (hdir .neg2), hmatch_z _ (hdir .pos3), hmatch_z _ (hdir .neg3), liftToTorus_dirVec, liftToTorus_dirVec, liftToTorus_dirVec,
        liftToTorus_dirVec, liftToTorus_dirVec, liftToTorus_dirVec]
    have h6 := hv_eq (liftToTorus L x₀ w); rw [Fin.sum_univ_six] at h6; linear_combination h6
  have hval0 := congrFun hg0 ⟨ScalarCones.z3Zero, ScalarCones.self_mem_cubeFinset _ _⟩
  have hl0 : liftToTorus L x₀ ScalarCones.z3Zero = x₀ := by funext j; fin_cases j <;> simp [liftToTorus, ScalarCones.z3Zero]
  have hu0 : u i₀ = 0 := by simp only [g, hl0, v, collapsedDist_self, ↓reduceIte, uExt, Pi.zero_apply] at hval0; simpa [x₀, i₀.2] using hval0
  exact hne0 hu0

/-! ### 1D. Schur's Test, Exponential Active Tails & Cut-Resolvent Error -/
/-- **Schur's Test** for `Traces.OpNormLe`. -/
theorem opNormLe_of_row_col_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) {R_row R_col : ℝ} (hRr : 0 ≤ R_row) (hRc : 0 ≤ R_col)
    (hrow : ∀ i : m, ∑ j : n, ‖A i j‖ ≤ R_row) (hcol : ∀ j : n, ∑ i : m, ‖A i j‖ ≤ R_col) : Traces.OpNormLe A (Real.sqrt (R_row * R_col)) := by
  rw [Traces.opNormLe_iff_sq A (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hRr hRc)]; intro v; unfold Traces.vecNormSq
  have hpt : ∀ i : m, ‖(A *ᵥ v) i‖ ^ 2 ≤ R_row * ∑ j : n, ‖A i j‖ * ‖v j‖ ^ 2 := fun i => by
    have htri : ‖(A *ᵥ v) i‖ ≤ ∑ j : n, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖v j‖) := by
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : n => Real.sqrt ‖A i j‖) (fun j : n => Real.sqrt ‖A i j‖ * ‖v j‖)
    have h1 : ∑ j : n, (Real.sqrt ‖A i j‖) ^ 2 = ∑ j : n, ‖A i j‖ := Finset.sum_congr rfl fun j _ => Real.sq_sqrt (norm_nonneg _)
    have h2 : ∑ j : n, (Real.sqrt ‖A i j‖ * ‖v j‖) ^ 2 = ∑ j : n, ‖A i j‖ * ‖v j‖ ^ 2 := Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [h1, h2] at hcs
    calc ‖(A *ᵥ v) i‖ ^ 2
        ≤ (∑ j : n, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖v j‖)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg ((A *ᵥ v) i)]) htri
      _ ≤ (∑ j : n, ‖A i j‖) * (∑ j : n, ‖A i j‖ * ‖v j‖ ^ 2) := hcs
      _ ≤ R_row * ∑ j : n, ‖A i j‖ * ‖v j‖ ^ 2 := mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun _ _ => by positivity)
  calc ∑ i : m, ‖(A *ᵥ v) i‖ ^ 2
      ≤ R_row * ∑ i : m, ∑ j : n, ‖A i j‖ * ‖v j‖ ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hpt i
    _ = R_row * ∑ j : n, (∑ i : m, ‖A i j‖) * ‖v j‖ ^ 2 := by congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ R_row * R_col * ∑ j : n, ‖v j‖ ^ 2 := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hRr
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
lemma abs_exp_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.exp x - 1| ≤ 2 * |x| := by
  have hq := Real.exp_bound (x := x) (n := 1) (by linarith [abs_nonneg x]) (by norm_num)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hq
  exact abs_le.2 ⟨by linarith [Real.add_one_le_exp x, neg_abs_le x, abs_nonneg x], by nlinarith [(abs_le.1 hq).2, abs_nonneg x, le_abs_self x]⟩
/-- **Exponential Off-Diagonal Active Tail Theorem**: reusing `AndersonTools.Traces.opNormLe_submat_of_dissipative` with no assumption on `R_{TT}`. -/
theorem exp_active_tail_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H₀ R : Matrix Ω Ω ℂ} {d : Ω → ℂ} (hH₀ : H₀.IsHermitian) (E : ℝ)
    (A : Finset Ω) {c_t : ℝ} (hct : 0 < c_t) (hct12 : c_t ≤ 12) (hd_nn : ∀ i, 0 ≤ (d i).im) (hd_A : ∀ i ∈ A, c_t ≤ (d i).im) (hMR : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * R = 1)
    (hRM : R * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1) (hdeg_row : ∀ i, (Finset.univ.filter (fun j => H₀ i j ≠ 0)).card ≤ 6)
    (hdeg_col : ∀ j, (Finset.univ.filter (fun i => H₀ i j ≠ 0)).card ≤ 6) (hH_le1 : ∀ i j, ‖H₀ i j‖ ≤ 1) (ρ : Ω → ℝ) (hρ_lip : ∀ i j, H₀ i j ≠ 0 → i ∈ A → j ∈ A → |ρ i - ρ j| ≤ 1)
    (hρ_term : ∀ i j, H₀ i j ≠ 0 → (i ∉ A ∨ j ∉ A) → ρ i = ρ j) (x : Ω) (hρx : ρ x = 0) :
    let α : ℝ := c_t / 24
    Traces.vecNorm (fun i : {k // k ∈ A} => (Real.exp (α * ρ i.1) : ℂ) * R i.1 x) ≤ 2 * Traces.vecNorm (fun i : {k // k ∈ A} => R i.1 x) ∧
    (x ∈ A → ∀ i ∈ A, ‖R i x‖ ≤ (2 / c_t) * Real.exp (-(α * ρ i))) := by
  intro α; have hα_pos : 0 < α := by positivity
  let M : Matrix Ω Ω ℂ := H₀ - (E : ℂ) • 1 - Matrix.diagonal d; let D : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (α * ρ i) : ℂ))
  let Dinv : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (-(α * ρ i)) : ℂ))
  have hDDinv : D * Dinv = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    · simp only [h, ↓reduceIte]
  have hDinvD : Dinv * D = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    · simp only [h, ↓reduceIte]
  let Δ : Matrix Ω Ω ℂ := D * M * Dinv - M
  have hΔ_entry : ∀ i j, Δ i j = ((Real.exp (α * (ρ i - ρ j)) - 1 : ℝ) : ℂ) * H₀ i j := fun i j => by
    simp only [Δ, D, Dinv, M, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
    have hexp : (Real.exp (α * ρ i) : ℂ) * (Real.exp (-(α * ρ j)) : ℂ) = (Real.exp (α * (ρ i - ρ j)) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    by_cases hij : i = j
    · subst hij
      have h1 : (Real.exp (α * ρ i) : ℂ) * (Real.exp (-(α * ρ i)) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      simp only [↓reduceIte, sub_self, mul_zero, Real.exp_zero, Complex.ofReal_zero, zero_mul]; linear_combination (H₀ i i - (E : ℂ) - d i) * h1
    · simp only [hij, ↓reduceIte, mul_zero, sub_zero, Complex.ofReal_sub, Complex.ofReal_one]
      rw [show (Real.exp (α * ρ i) : ℂ) * H₀ i j * (Real.exp (-(α * ρ j)) : ℂ) - H₀ i j = ((Real.exp (α * ρ i) : ℂ) * (Real.exp (-(α * ρ j)) : ℂ) - 1) * H₀ i j by ring, hexp]
  have hΔ_supp : ∀ i j, Δ i j ≠ 0 → i ∈ A ∧ j ∈ A := fun i j hne => by
    rw [hΔ_entry] at hne; have hHne := right_ne_zero_of_mul hne
    by_contra hnot
    have hor : i ∉ A ∨ j ∉ A := by by_cases hi : i ∈ A; exact Or.inr fun hj => hnot ⟨hi, hj⟩; exact Or.inl hi
    simp [hρ_term i j hHne hor] at hne
  have hent_le : ∀ (i j : {k // k ∈ A}), ‖Traces.submat Δ A A i j‖ ≤ if H₀ i.1 j.1 ≠ 0 then 2 * α else 0 := fun i j => by
    dsimp only [Traces.submat]; rw [hΔ_entry]
    by_cases hH : H₀ i.1 j.1 ≠ 0
    · rw [ite_eq_left hH, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlip : |α * (ρ i.1 - ρ j.1)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hα_pos]
        exact (mul_le_mul_of_nonneg_left (hρ_lip i.1 j.1 hH i.2 j.2) hα_pos.le).trans (by dsimp [α]; linarith)
      have h1 : |Real.exp (α * (ρ i.1 - ρ j.1)) - 1| ≤ 2 * α := by have h1a := abs_exp_sub_one_le_two_mul hlip; rw [abs_mul, abs_of_pos hα_pos] at h1a; nlinarith [hρ_lip i.1 j.1 hH i.2 j.2]
      exact (mul_le_mul h1 (hH_le1 i.1 j.1) (norm_nonneg _) (by positivity)).trans (by linarith)
    · push Not at hH; simp [hH]
  have hΔ_norm : Traces.OpNormLe (Traces.submat Δ A A) (12 * α) := by
    have hrow : ∀ i : {k // k ∈ A}, ∑ j : {k // k ∈ A}, ‖Traces.submat Δ A A i j‖ ≤ 12 * α := fun i => by
      calc ∑ j : {k // k ∈ A}, ‖Traces.submat Δ A A i j‖
          ≤ ∑ j : {k // k ∈ A}, if H₀ i.1 j.1 ≠ 0 then 2 * α else 0 := Finset.sum_le_sum fun j _ => hent_le i j
        _ = ∑ j ∈ A, if H₀ i.1 j ≠ 0 then 2 * α else 0 := Finset.sum_coe_sort A (fun j => if H₀ i.1 j ≠ 0 then 2 * α else 0)
        _ ≤ ∑ j : Ω, if H₀ i.1 j ≠ 0 then 2 * α else 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => by split_ifs <;> positivity
        _ = ((Finset.univ.filter (fun j => H₀ i.1 j ≠ 0)).card : ℝ) * (2 * α) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 6 * (2 * α) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hdeg_row i.1)) (by positivity)
        _ = 12 * α := by ring
    have hcol : ∀ j : {k // k ∈ A}, ∑ i : {k // k ∈ A}, ‖Traces.submat Δ A A i j‖ ≤ 12 * α := fun j => by
      calc ∑ i : {k // k ∈ A}, ‖Traces.submat Δ A A i j‖
          ≤ ∑ i : {k // k ∈ A}, if H₀ i.1 j.1 ≠ 0 then 2 * α else 0 := Finset.sum_le_sum fun i _ => hent_le i j
        _ = ∑ i ∈ A, if H₀ i j.1 ≠ 0 then 2 * α else 0 := Finset.sum_coe_sort A (fun i => if H₀ i j.1 ≠ 0 then 2 * α else 0)
        _ ≤ ∑ i : Ω, if H₀ i j.1 ≠ 0 then 2 * α else 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => by split_ifs <;> positivity
        _ = ((Finset.univ.filter (fun i => H₀ i j.1 ≠ 0)).card : ℝ) * (2 * α) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 6 * (2 * α) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hdeg_col j.1)) (by positivity)
        _ = 12 * α := by ring
    simpa [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ 12 * α)] using
      opNormLe_of_row_col_sum (Traces.submat Δ A A) (by positivity) (by positivity) hrow hcol
  have hR_AA : Traces.OpNormLe (Traces.submat R A A) c_t⁻¹ := by
    simpa [Real.sqrt_mul_self hct.le] using
      Traces.opNormLe_submat_of_dissipative hH₀ E hd_nn hMR hRM A A hct hct hd_A hd_A
  have hconj_eq : D * R * Dinv = R - R * Δ * (D * R * Dinv) := by
    have h1 : (D * M * Dinv) * (D * R * Dinv) = 1 := by
      calc (D * M * Dinv) * (D * R * Dinv) = D * M * (Dinv * D) * R * Dinv := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDinvD, Matrix.mul_one, Matrix.mul_assoc D M R, hMR, Matrix.mul_one, hDDinv]
    have h2 : M * (D * R * Dinv) = 1 - Δ * (D * R * Dinv) := by
      apply eq_sub_of_add_eq
      rw [← Matrix.add_mul, show M + Δ = D * M * Dinv by simp [Δ]]
      exact h1
    calc D * R * Dinv = R * (M * (D * R * Dinv)) := by rw [← Matrix.mul_assoc, hRM, Matrix.one_mul]
      _ = R - R * Δ * (D * R * Dinv) := by rw [h2, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc R Δ]
  let wA : {k // k ∈ A} → ℂ := fun i => (Real.exp (α * ρ i.1) : ℂ) * R i.1 x
  let rA : {k // k ∈ A} → ℂ := fun i => R i.1 x
  have hwA_eq : ∀ i : {k // k ∈ A}, wA i = (D * R * Dinv) i.1 x := fun i => by simp [wA, D, Dinv, hρx, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hvec_eq : wA = rA - (Traces.submat R A A * Traces.submat Δ A A) *ᵥ wA := by
    funext i; rw [hwA_eq i, hconj_eq]; simp only [Matrix.sub_apply, Pi.sub_apply, rA]; congr 1; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Traces.submat, hwA_eq]
    rw [← Finset.sum_subset (Finset.subset_univ A), ← Finset.sum_coe_sort A]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; rw [← Finset.sum_subset (Finset.subset_univ A), ← Finset.sum_coe_sort A]
      intro k _ hkA; have h0 : Δ k j.1 = 0 := by by_contra h; exact hkA (hΔ_supp k j.1 h).1
      simp [h0]
    · intro j _ hjA; have h0 : ∀ k, Δ k j = 0 := fun k => by by_contra h; exact hjA (hΔ_supp k j h).2
      simp [h0]
  have hprod : Traces.OpNormLe (Traces.submat R A A * Traces.submat Δ A A) (1 / 2) := by
    have hm := Traces.opNormLe_mul hR_AA hΔ_norm
    rwa [show c_t⁻¹ * (12 * α) = 1 / 2 by dsimp [α]; field_simp [hct.ne']; ring] at hm
  have hw_le : Traces.vecNorm wA ≤ 2 * Traces.vecNorm rA := by
    have htri := Traces.vecNorm_add_le rA (-((Traces.submat R A A * Traces.submat Δ A A) *ᵥ wA)); rw [← sub_eq_add_neg, ← hvec_eq] at htri
    have hneg : Traces.vecNorm (-((Traces.submat R A A * Traces.submat Δ A A) *ᵥ wA)) = Traces.vecNorm ((Traces.submat R A A * Traces.submat Δ A A) *ᵥ wA) := by
      simpa using Traces.vecNorm_smul (-1 : ℂ) _
    linarith [htri, hneg, hprod.2 wA]
  refine ⟨hw_le, fun hxA i hiA => ?_⟩
  have hrA_le : Traces.vecNorm rA ≤ c_t⁻¹ := by
    let e_x : {k // k ∈ A} → ℂ := Pi.single (⟨x, hxA⟩ : {k // k ∈ A}) (1 : ℂ); have hcol := hR_AA.2 e_x
    have hv1 : Traces.vecNorm e_x = 1 := by
      unfold Traces.vecNorm Traces.vecNormSq
      have : ∑ j : {k // k ∈ A}, ‖e_x j‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨x, hxA⟩ (fun j _ hne => by simp [e_x, Pi.single_eq_of_ne hne]) (by simp)]
        simp [e_x]
      rw [this, Real.sqrt_one]
    have hmv : Traces.submat R A A *ᵥ e_x = rA := by funext j; simp [e_x, Traces.submat, rA]
    simpa [hmv, hv1] using hcol
  have hterm : ‖wA ⟨i, hiA⟩‖ ≤ Traces.vecNorm wA := Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖wA j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  have hnw : ‖wA ⟨i, hiA⟩‖ = Real.exp (α * ρ i) * ‖R i x‖ := by dsimp only [wA]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbd : Real.exp (α * ρ i) * ‖R i x‖ ≤ 2 / c_t := by
    rw [← hnw]
    have h2r : 2 * Traces.vecNorm rA ≤ 2 / c_t := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hrA_le (by norm_num : (0 : ℝ) ≤ 2)
    exact hterm.trans (hw_le.trans h2r)
  calc ‖R i x‖ = Real.exp (-(α * ρ i)) * (Real.exp (α * ρ i) * ‖R i x‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(α * ρ i)) * (2 / c_t) := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = (2 / c_t) * Real.exp (-(α * ρ i)) := mul_comm _ _
/-- **Cut-Resolvent Active-Row Comparison Theorem**. -/
theorem cut_resolvent_active_row_diff_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H₀ R : Matrix Ω Ω ℂ} {d dHat : Ω → ℂ} (hH₀ : H₀.IsHermitian) (E : ℝ)
    (A S : Finset Ω) (RHat : Matrix {k // k ∈ S} {k // k ∈ S} ℂ) {c_t ε α d_cut : ℝ} (hct : 0 < c_t) (hε : 0 ≤ ε) (hd_nn : ∀ k, 0 ≤ (d k).im) (hd_A : ∀ k ∈ A, c_t ≤ (d k).im)
    (hMR : (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) * R = 1) (hRM : R * (H₀ - (E : ℂ) • 1 - Matrix.diagonal d) = 1)
    (hRHat : RHat * (Traces.submat (H₀ - (E : ℂ) • 1 - Matrix.diagonal dHat) S S) = 1) (hcut_active : ∀ k ∈ S, ∀ j ∉ S, H₀ k j ≠ 0 → k ∈ A ∧ j ∈ A) (hdiag_T : ∀ k ∈ S, k ∉ A → d k = dHat k)
    (hdiag_A : ∀ k ∈ S, k ∈ A → ‖d k - dHat k‖ ≤ ε) (hdeg_row : ∀ k, (Finset.univ.filter (fun j => H₀ k j ≠ 0)).card ≤ 6)
    (hdeg_col : ∀ j, (Finset.univ.filter (fun k => H₀ k j ≠ 0)).card ≤ 6) (hH_le1 : ∀ k j, ‖H₀ k j‖ ≤ 1) (i : {k // k ∈ S}) (ρ : {k // k ∈ S} → ℝ)
    (hρ_bdy : ∀ k : {u // u ∈ S}, (∃ j ∉ S, H₀ k.1 j ≠ 0) → d_cut ≤ ρ k) (hα : 0 ≤ α) (hdecay : Traces.vecNorm (fun k : {u // u ∈ S ∩ A} =>
          (Real.exp (α * ρ ⟨k.1, (Finset.mem_inter.1 k.2).1⟩) : ℂ) * RHat i ⟨k.1, (Finset.mem_inter.1 k.2).1⟩) ≤
        2 * Traces.vecNorm (fun k : {u // u ∈ S ∩ A} => RHat i ⟨k.1, (Finset.mem_inter.1 k.2).1⟩)) :
    let RHatExt : Ω → ℂ := fun j => if hj : j ∈ S then RHat i ⟨j, hj⟩ else 0
    Traces.vecNorm (fun j : {u // u ∈ A} => RHatExt j.1 - R i.1 j.1) ≤ c_t⁻¹ * (ε + 12 * Real.exp (-(α * d_cut))) * Traces.vecNorm (fun j : {u // u ∈ A} => RHatExt j.1) := by
  intro RHatExt; let M : Matrix Ω Ω ℂ := H₀ - (E : ℂ) • 1 - Matrix.diagonal d; let res : Ω → ℂ := fun j => (∑ k : Ω, RHatExt k * M k j) - if j = i.1 then 1 else 0
  have hinside : ∀ (j : Ω) (hjS : j ∈ S), res j = RHat i ⟨j, hjS⟩ * (dHat j - d j) := fun j hjS => by
    have hmul := congrFun (congrFun hRHat i) ⟨j, hjS⟩
    have h1 : ∑ k : {u // u ∈ S}, RHat i k * (H₀ k.1 j - (if k.1 = j then (E : ℂ) + dHat j else 0)) = if i = ⟨j, hjS⟩ then 1 else 0 := by
      simp only [Matrix.mul_apply, Traces.submat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply] at hmul
      rw [← hmul]; refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkj : k.1 = j
      · simp only [hkj, ↓reduceIte]; ring
      · simp only [hkj, ↓reduceIte]; ring
    have hsum_ext : ∑ k : Ω, RHatExt k * M k j = ∑ k : {u // u ∈ S}, RHat i k * (H₀ k.1 j - (if k.1 = j then (E : ℂ) + d j else 0)) := by
      rw [← Finset.sum_subset (Finset.subset_univ S), ← Finset.sum_coe_sort S]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [RHatExt, k.2, ↓reduceDIte, M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hkj : k.1 = j
        · have hsub : k = ⟨j, hjS⟩ := Subtype.ext hkj; subst hsub; simp only [↓reduceIte]; ring
        · simp only [hkj, ↓reduceIte]; ring
      · intro k _ hkS; simp [RHatExt, hkS]
    have hite : (if j = i.1 then (1 : ℂ) else 0) = if i = ⟨j, hjS⟩ then 1 else 0 := by
      by_cases hji : j = i.1
      · rw [ite_eq_left hji, ite_eq_left (Subtype.ext hji.symm)]
      · rw [ite_eq_right hji, ite_eq_right (fun h => hji (congrArg Subtype.val h).symm)]
    change (∑ k : Ω, RHatExt k * M k j) - (if j = i.1 then 1 else 0) = _; rw [hsum_ext, hite, ← h1, ← Finset.sum_sub_distrib]
    have hsimp : ∀ k : {u // u ∈ S}, RHat i k * (H₀ k.1 j - (if k.1 = j then (E : ℂ) + d j else 0)) - RHat i k * (H₀ k.1 j - (if k.1 = j then (E : ℂ) + dHat j else 0)) =
        if k = ⟨j, hjS⟩ then RHat i k * (dHat j - d j) else 0 := fun k => by
      by_cases hkj : k = ⟨j, hjS⟩
      · subst hkj; simp only [↓reduceIte]; ring
      · have hne' : k.1 ≠ j := fun h => hkj (Subtype.ext h)
        simp only [hkj, hne', ↓reduceIte]; ring
    simp_rw [hsimp]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hres_supp : ∀ j, res j ≠ 0 → j ∈ A := fun j hne => by
    by_cases hjS : j ∈ S
    · rw [hinside j hjS] at hne; by_contra hjA; rw [hdiag_T j hjS hjA, sub_self, mul_zero] at hne; exact hne rfl
    · have hji : j ≠ i.1 := fun h => hjS (h ▸ i.2)
      have hout : res j = ∑ k : {u // u ∈ S}, RHat i k * H₀ k.1 j := by
        simp only [res, hji, ↓reduceIte, sub_zero]; rw [← Finset.sum_subset (Finset.subset_univ S), ← Finset.sum_coe_sort S]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hkj : k.1 ≠ j := fun h => hjS (h ▸ k.2); simp [RHatExt, k.2, M, hkj]
        · intro k _ hkS; simp [RHatExt, hkS]
      rw [hout] at hne; by_contra hjA
      have h0 : ∀ k : {u // u ∈ S}, H₀ k.1 j = 0 := fun k => by
        by_contra hH; exact hjA (hcut_active k.1 k.2 j hjS hH).2
      simp [h0] at hne
  have hdiff_eq : (fun j : {u // u ∈ A} => RHatExt j.1 - R i.1 j.1) = (Traces.submat R A A)ᵀ *ᵥ (fun k : {u // u ∈ A} => res k.1) := by
    funext j
    have hmul : ∑ k : Ω, res k * R k j.1 = RHatExt j.1 - R i.1 j.1 := by
      simp only [res, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ k : Ω, (∑ l : Ω, RHatExt l * M l k) * R k j.1 = RHatExt j.1 := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        calc ∑ l : Ω, ∑ k : Ω, RHatExt l * M l k * R k j.1
            = ∑ l : Ω, RHatExt l * ∑ k : Ω, M l k * R k j.1 := Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ l : Ω, RHatExt l * (if l = j.1 then 1 else 0) := Finset.sum_congr rfl fun l _ => by
              simpa [M, Matrix.mul_apply, Matrix.one_apply] using congrArg (RHatExt l * ·) (congrFun (congrFun hMR l) j.1)
          _ = RHatExt j.1 := by simp
      rw [h1]; simp
    rw [← hmul]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Traces.submat]; rw [← Finset.sum_subset (Finset.subset_univ A), ← Finset.sum_coe_sort A]
    · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · intro k _ hkA; have h0 : res k = 0 := by by_contra h; exact hkA (hres_supp k h)
      simp [h0]
  have hRT_op : Traces.OpNormLe (Traces.submat R A A)ᵀ c_t⁻¹ := by
    have hH := Traces.opNormLe_conjTranspose (by
      simpa [Real.sqrt_mul_self hct.le] using Traces.opNormLe_submat_of_dissipative hH₀ E hd_nn hMR hRM A A hct hct hd_A hd_A)
    refine ⟨hH.1, fun v => ?_⟩
    have hc : ∀ w : {u // u ∈ A} → ℂ, Traces.vecNorm (fun k => star (w k)) = Traces.vecNorm w := fun w => by
      unfold Traces.vecNorm Traces.vecNormSq; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp
    have hmv : (Traces.submat R A A)ᵀ *ᵥ v = fun k => star (((Traces.submat R A A)ᴴ *ᵥ (fun l => star (v l))) k) := by
      funext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    rw [hmv, hc, ← hc v]; exact hH.2 (fun l => star (v l))
  let resA : {u // u ∈ A} → ℂ := fun k => res k.1
  let resIn : {u // u ∈ A} → ℂ := fun k => if k.1 ∈ S then res k.1 else 0
  let resOut : {u // u ∈ A} → ℂ := fun k => if k.1 ∈ S then 0 else res k.1
  have hnorm_in : Traces.vecNorm resIn ≤ ε * Traces.vecNorm (fun j : {u // u ∈ A} => RHatExt j.1) := by
    rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg ε)]
    refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hkS : k.1 ∈ S
    · simp only [resIn, hkS, ↓reduceIte, hinside k.1 hkS, RHatExt, ↓reduceDIte, norm_mul, mul_pow]; rw [norm_sub_rev, mul_comm (ε ^ 2)]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (d k.1 - dHat k.1)]) (hdiag_A k.1 hkS k.2)) (sq_nonneg _)
    · simp only [resIn, hkS, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; positivity
  have hnorm_out : Traces.vecNorm resOut ≤ 12 * Real.exp (-(α * d_cut)) * Traces.vecNorm (fun j : {u // u ∈ A} => RHatExt j.1) := by
    let wBdy : {u // u ∈ S ∩ A} → ℂ := fun k => if ∃ j ∉ S, H₀ k.1 j ≠ 0 then RHat i ⟨k.1, (Finset.mem_inter.1 k.2).1⟩ else 0
    let Bcut : Matrix {u // u ∈ A} {u // u ∈ S ∩ A} ℂ := fun j k => if j.1 ∈ S then 0 else H₀ k.1 j.1
    have hresOut_eq : resOut = Bcut *ᵥ wBdy := by
      funext j; by_cases hjS : j.1 ∈ S
      · simp [resOut, Bcut, hjS, Matrix.mulVec, dotProduct]
      · have hji : j.1 ≠ i.1 := fun h => hjS (h ▸ i.2)
        simp only [resOut, hjS, ↓reduceIte, res, hji, sub_zero, Matrix.mulVec, dotProduct, Bcut]; rw [← Finset.sum_subset (Finset.subset_univ (S ∩ A)), ← Finset.sum_coe_sort (S ∩ A)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hkS := (Finset.mem_inter.1 k.2).1; have hkj : k.1 ≠ j.1 := fun h => hjS (h ▸ hkS)
          by_cases hH : H₀ k.1 j.1 = 0
          · simp [RHatExt, hkS, M, hkj, hH]
          · have hex : ∃ j' ∉ S, H₀ k.1 j' ≠ 0 := ⟨j.1, hjS, hH⟩; simp [RHatExt, hkS, M, hkj, wBdy, hex, mul_comm]
        · intro k _ hkSA; by_cases hkS : k ∈ S
          · have hH0 : H₀ k j.1 = 0 := by
              by_contra hne; exact hkSA (Finset.mem_inter.2 ⟨hkS, (hcut_active k hkS j.1 hjS hne).1⟩)
            simp [RHatExt, hkS, M, show k ≠ j.1 from fun h => hjS (h ▸ hkS), hH0]
          · simp [RHatExt, hkS]
    have hB_op : Traces.OpNormLe Bcut 6 := by
      have hent : ∀ j k, ‖Bcut j k‖ ≤ if H₀ k.1 j.1 ≠ 0 then (1 : ℝ) else 0 := fun j k => by
        dsimp only [Bcut]
        by_cases hjS : j.1 ∈ S
        · simp only [hjS, ↓reduceIte, norm_zero]; split_ifs <;> norm_num
        · by_cases hH : H₀ k.1 j.1 ≠ 0
          · rw [ite_eq_right hjS, ite_eq_left hH]; exact hH_le1 k.1 j.1
          · push Not at hH; simp [hjS, hH]
      have hrow : ∀ j, ∑ k, ‖Bcut j k‖ ≤ 6 := fun j => by
        calc ∑ k : {u // u ∈ S ∩ A}, ‖Bcut j k‖
            ≤ ∑ k : {u // u ∈ S ∩ A}, if H₀ k.1 j.1 ≠ 0 then (1 : ℝ) else 0 := Finset.sum_le_sum fun k _ => hent j k
          _ = ∑ k ∈ S ∩ A, if H₀ k j.1 ≠ 0 then (1 : ℝ) else 0 := Finset.sum_coe_sort (S ∩ A) (fun k => if H₀ k j.1 ≠ 0 then (1 : ℝ) else 0)
          _ ≤ ∑ k : Ω, if H₀ k j.1 ≠ 0 then (1 : ℝ) else 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> norm_num
          _ = ((Finset.univ.filter (fun k => H₀ k j.1 ≠ 0)).card : ℝ) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ 6 := Nat.cast_le.2 (hdeg_col j.1)
      have hcol : ∀ k, ∑ j, ‖Bcut j k‖ ≤ 6 := fun k => by
        calc ∑ j : {u // u ∈ A}, ‖Bcut j k‖
            ≤ ∑ j : {u // u ∈ A}, if H₀ k.1 j.1 ≠ 0 then (1 : ℝ) else 0 := Finset.sum_le_sum fun j _ => hent j k
          _ = ∑ j ∈ A, if H₀ k.1 j ≠ 0 then (1 : ℝ) else 0 := Finset.sum_coe_sort A (fun j => if H₀ k.1 j ≠ 0 then (1 : ℝ) else 0)
          _ ≤ ∑ j : Ω, if H₀ k.1 j ≠ 0 then (1 : ℝ) else 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> norm_num
          _ = ((Finset.univ.filter (fun j => H₀ k.1 j ≠ 0)).card : ℝ) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ 6 := Nat.cast_le.2 (hdeg_row k.1)
      simpa [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 6)] using
        opNormLe_of_row_col_sum Bcut (by norm_num) (by norm_num) hrow hcol
    have hSA_eq : Traces.vecNorm (fun k : {u // u ∈ S ∩ A} => RHat i ⟨k.1, (Finset.mem_inter.1 k.2).1⟩) = Traces.vecNorm (fun j : {u // u ∈ A} => RHatExt j.1) := by
      unfold Traces.vecNorm Traces.vecNormSq; congr 1
      have hL : ∑ k : {u // u ∈ S ∩ A}, ‖RHat i ⟨k.1, (Finset.mem_inter.1 k.2).1⟩‖ ^ 2 = ∑ k ∈ S ∩ A, ‖RHatExt k‖ ^ 2 := by
        rw [← Finset.sum_coe_sort (S ∩ A) (fun k => ‖RHatExt k‖ ^ 2)]
        exact Finset.sum_congr rfl fun k _ => by simp [RHatExt, (Finset.mem_inter.1 k.2).1]
      have hR : ∑ j : {u // u ∈ A}, ‖RHatExt j.1‖ ^ 2 = ∑ k ∈ S ∩ A, ‖RHatExt k‖ ^ 2 := by
        rw [Finset.sum_coe_sort A (fun k => ‖RHatExt k‖ ^ 2)]
        symm; refine Finset.sum_subset Finset.inter_subset_right fun k hkA hkSA => ?_
        simp [RHatExt, show k ∉ S from fun h => hkSA (Finset.mem_inter.2 ⟨h, hkA⟩)]
      rw [hL, hR]
    have hwBdy : Real.exp (α * d_cut) * Traces.vecNorm wBdy ≤ 2 * Traces.vecNorm (fun j : {u // u ∈ A} => RHatExt j.1) := by
      rw [← hSA_eq]; refine le_trans ?_ hdecay; rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hex : ∃ j ∉ S, H₀ k.1 j ≠ 0
      · simp only [wBdy, hex, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
        have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hρ_bdy ⟨k.1, (Finset.mem_inter.1 k.2).1⟩ hex) hα)
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [Real.exp_pos (α * d_cut)]) hexp) (sq_nonneg _)
      · simp only [wBdy, hex, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
    have hwBdy' : Traces.vecNorm wBdy ≤ 2 * Real.exp (-(α * d_cut)) * Traces.vecNorm (fun j : {u // u ∈ A} => RHatExt j.1) := by
      calc Traces.vecNorm wBdy = Real.exp (-(α * d_cut)) * (Real.exp (α * d_cut) * Traces.vecNorm wBdy) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(α * d_cut)) * (2 * Traces.vecNorm (fun j : {u // u ∈ A} => RHatExt j.1)) := mul_le_mul_of_nonneg_left hwBdy (Real.exp_pos _).le
        _ = _ := by ring
    rw [hresOut_eq]; exact (hB_op.2 wBdy).trans (by nlinarith)
  have hres_split : resA = resIn + resOut := by funext k; by_cases hk : k.1 ∈ S <;> simp [resA, resIn, resOut, hk]
  have hresA : Traces.vecNorm resA ≤ (ε + 12 * Real.exp (-(α * d_cut))) * Traces.vecNorm (fun j : {u // u ∈ A} => RHatExt j.1) := by
    rw [hres_split]; linarith [Traces.vecNorm_add_le resIn resOut, hnorm_in, hnorm_out]
  rw [hdiff_eq]
  exact (hRT_op.2 resA).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hresA (inv_nonneg.2 hct.le))

/-! ### 1E. 3D Torus Ball/Shell Counting & Volume-Free Tail Summation -/
lemma card_zmod_ball_le {L : ℕ} [NeZero L] (a : ZMod L) (R : ℕ) : (Finset.univ.filter (fun b : ZMod L => zmodDist a b ≤ R)).card ≤ 2 * R + 1 := by
  let S : Finset (ZMod L) := (Finset.Icc (-(R : ℤ)) (R : ℤ)).image (fun m : ℤ => a + (m : ZMod L))
  have hsub : Finset.univ.filter (fun b : ZMod L => zmodDist a b ≤ R) ⊆ S := fun b hb => by
    have hbd : zmodDist a b ≤ R := (Finset.mem_filter.1 hb).2; unfold zmodDist at hbd; simp only [S, Finset.mem_image, Finset.mem_Icc]
    rcases le_total (a - b).val (b - a).val with h1 | h2
    · rw [min_eq_left h1] at hbd
      exact ⟨-((a - b).val : ℤ), ⟨by omega, by omega⟩, by push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
    · rw [min_eq_right h2] at hbd
      exact ⟨((b - a).val : ℤ), ⟨by omega, by omega⟩, by push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Int.card_Icc]; omega))
/-- **3D Torus Ball Cardinality Bound**: `|{y ∈ Torus3D L | torusL1Dist L x y ≤ R}| ≤ (2 R + 1)^3`. -/
theorem card_torus_l1_ball_le {L : ℕ} [NeZero L] (x : Torus3D L) (R : ℕ) : (Finset.univ.filter (fun y : Torus3D L => torusL1Dist L x y ≤ R)).card ≤ (2 * R + 1) ^ 3 := by
  let B : Fin 3 → Finset (ZMod L) := fun i => Finset.univ.filter (fun b : ZMod L => zmodDist (x i) b ≤ R)
  let φ : Torus3D L → ZMod L × ZMod L × ZMod L := fun y => (y 0, y 1, y 2)
  have hφ_inj : Function.Injective φ := fun y₁ y₂ h => by
    funext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h
  have hmaps : ∀ y ∈ Finset.univ.filter (fun y : Torus3D L => torusL1Dist L x y ≤ R), φ y ∈ B 0 ×ˢ (B 1 ×ˢ B 2) := fun y hy => by
    have hbd := (Finset.mem_filter.1 hy).2; unfold torusL1Dist at hbd; rw [Fin.sum_univ_three] at hbd
    simp only [B, φ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, by omega, by omega⟩
  calc (Finset.univ.filter (fun y : Torus3D L => torusL1Dist L x y ≤ R)).card
      ≤ (B 0 ×ˢ (B 1 ×ˢ B 2)).card := Finset.card_le_card_of_injOn φ hmaps (fun _ _ _ _ h => hφ_inj h)
    _ = (B 0).card * ((B 1).card * (B 2).card) := by simp [Finset.card_product]
    _ ≤ (2 * R + 1) * ((2 * R + 1) * (2 * R + 1)) := Nat.mul_le_mul (card_zmod_ball_le (x 0) R) (Nat.mul_le_mul (card_zmod_ball_le (x 1) R) (card_zmod_ball_le (x 2) R))
    _ = (2 * R + 1) ^ 3 := by ring
private lemma cube_mul_exp_le {c : ℝ} (hc : 0 < c) (k : ℕ) : ((2 * k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(c * (k : ℝ))) ≤ (1 + 12 / c) ^ 3 * Real.exp (-((c / 2) * (k : ℝ))) := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hexp : 1 + (c / 6) * (k : ℝ) ≤ Real.exp ((c / 6) * (k : ℝ)) := by linarith [Real.add_one_le_exp ((c / 6) * (k : ℝ))]
  have hlin : ((2 * k + 1 : ℕ) : ℝ) ≤ (1 + 12 / c) * (1 + (c / 6) * (k : ℝ)) := by
    push_cast; have hmul : (12 / c) * ((c / 6) * (k : ℝ)) = 2 * (k : ℝ) := by field_simp [hc.ne']; ring
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 12) hc, mul_nonneg (by positivity : 0 ≤ c / 6) hk]
  have hcub : ((2 * k + 1 : ℕ) : ℝ) ^ 3 ≤ (1 + 12 / c) ^ 3 * Real.exp ((c / 2) * (k : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) (hlin.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) 3
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    have h3 : (3 : ℕ) * ((c / 6) * (k : ℝ)) = (c / 2) * (k : ℝ) := by push_cast; ring
    rwa [h3] at h1
  calc ((2 * k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(c * (k : ℝ)))
      ≤ ((1 + 12 / c) ^ 3 * Real.exp ((c / 2) * (k : ℝ))) * Real.exp (-(c * (k : ℝ))) := mul_le_mul_of_nonneg_right hcub (Real.exp_pos _).le
    _ = (1 + 12 / c) ^ 3 * Real.exp (-((c / 2) * (k : ℝ))) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
/-- **3D Torus Exponential Tail Sum (Volume-Free)**. -/
theorem tail_sum_exp_neg_torusL1Dist_le {L : ℕ} [NeZero L] (x : Torus3D L) {c : ℝ} (hc : 0 < c) (R : ℕ) : ∑ y ∈ Finset.univ.filter (fun y : Torus3D L => R ≤ torusL1Dist L x y),
        Real.exp (-(c * (torusL1Dist L x y : ℝ))) ≤ ((1 + 12 / c) ^ 3 / (1 - Real.exp (-(c / 2)))) * Real.exp (-((c / 2) * (R : ℝ))) := by
  let M : ℕ := 3 * L + R + 1
  have hltM : ∀ y : Torus3D L, torusL1Dist L x y < M := fun y => by
    unfold torusL1Dist; rw [Fin.sum_univ_three]; have h0 : zmodDist (x 0) (y 0) < L := lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt (x 0 - y 0))
    have h1 : zmodDist (x 1) (y 1) < L := lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt (x 1 - y 1))
    have h2 : zmodDist (x 2) (y 2) < L := lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt (x 2 - y 2)); omega
  have hbi : Finset.univ.filter (fun y : Torus3D L => R ≤ torusL1Dist L x y) = (Finset.Ico R M).biUnion (fun k => Finset.univ.filter (fun y : Torus3D L => torusL1Dist L x y = k)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico]
    exact ⟨fun hR => ⟨torusL1Dist L x y, ⟨hR, hltM y⟩, rfl⟩, fun ⟨k, ⟨hRk, _⟩, hk⟩ => by omega⟩
  rw [hbi, Finset.sum_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_left.2 fun y h1 h2 => hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))]
  let q : ℝ := Real.exp (-(c / 2))
  have hq0 : 0 < q := Real.exp_pos _; have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hshell : ∀ k ∈ Finset.Ico R M, ∑ y ∈ Finset.univ.filter (fun y : Torus3D L => torusL1Dist L x y = k),
        Real.exp (-(c * (torusL1Dist L x y : ℝ))) ≤ (1 + 12 / c) ^ 3 * q ^ k := fun k _ => by
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun y : Torus3D L => torusL1Dist L x y = k)).card ≤ (2 * k + 1) ^ 3 :=
      (Finset.card_le_card fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, by have := (Finset.mem_filter.1 hy).2; omega⟩).trans
        (card_torus_l1_ball_le x k)
    rw [show q ^ k = Real.exp (-((c / 2) * (k : ℝ))) by dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le).trans (cube_mul_exp_le hc k)
  have hgeom : ∑ k ∈ Finset.Ico R M, q ^ k ≤ q ^ R / (1 - q) := by
    rw [Finset.sum_Ico_eq_sum_range, show ∑ i ∈ Finset.range (M - R), q ^ (R + i) = q ^ R * ∑ i ∈ Finset.range (M - R), q ^ i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => pow_add q R _, geom_sum_eq (ne_of_lt hq1)]
    rw [show (q ^ (M - R) - 1) / (q - 1) = (1 - q ^ (M - R)) / (1 - q) by
      field_simp [sub_ne_zero.2 (ne_of_lt hq1), sub_ne_zero.2 (ne_of_gt hq1)]; ring, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hq0.le (M - R), pow_nonneg hq0.le R]) (sub_pos.2 hq1).le
  calc _ ≤ (1 + 12 / c) ^ 3 * ∑ k ∈ Finset.Ico R M, q ^ k := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hshell
    _ ≤ (1 + 12 / c) ^ 3 * (q ^ R / (1 - q)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = ((1 + 12 / c) ^ 3 / (1 - Real.exp (-(c / 2)))) * Real.exp (-((c / 2) * (R : ℝ))) := by
        rw [show q ^ R = Real.exp (-((c / 2) * (R : ℝ))) by dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring]; ring
theorem sum_exp_neg_torusL1Dist_le {L : ℕ} [NeZero L] (x : Torus3D L) {c : ℝ} (hc : 0 < c) :
    ∑ y : Torus3D L, Real.exp (-(c * (torusL1Dist L x y : ℝ))) ≤ (1 + 12 / c) ^ 3 / (1 - Real.exp (-(c / 2))) := by
  have h := tail_sum_exp_neg_torusL1Dist_le x hc 0
  have hf : Finset.univ.filter (fun y : Torus3D L => 0 ≤ torusL1Dist L x y) = Finset.univ := by ext y; simp
  simpa [hf] using h
/-- **Two-Endpoint Anchor Tail Summation**. -/
theorem anchor_tail_sum_le {L : ℕ} [NeZero L] (i j : Torus3D L) {c : ℝ} (hc : 0 < c) (R : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Torus3D L => R ≤ max (torusL1Dist L i x) (torusL1Dist L j x)), Real.exp (-(c * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ))) ≤
      2 * ((1 + 24 / c) ^ 3 / (1 - Real.exp (-(c / 4)))) * Real.exp (-((c / 4) * (R : ℝ))) * Real.exp (-((c / 4) * (torusL1Dist L i j : ℝ))) := by
  let S := Finset.univ.filter (fun x : Torus3D L => R ≤ max (torusL1Dist L i x) (torusL1Dist L j x))
  let Si := Finset.univ.filter (fun x : Torus3D L => R ≤ torusL1Dist L i x)
  let Sj := Finset.univ.filter (fun x : Torus3D L => R ≤ torusL1Dist L j x)
  have hsplit : ∀ x : Torus3D L, Real.exp (-(c * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ))) ≤
      Real.exp (-((c / 4) * (torusL1Dist L i j : ℝ))) * Real.exp (-((c / 2) * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ))) := fun x => by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have htri : (torusL1Dist L i j : ℝ) ≤ (torusL1Dist L i x : ℝ) + (torusL1Dist L j x : ℝ) := by rw [torusL1Dist_comm L j x]; exact_mod_cast torusL1Dist_triangle L i x j
    have hm1 : (torusL1Dist L i x : ℝ) ≤ max (torusL1Dist L i x : ℝ) (torusL1Dist L j x : ℝ) := le_max_left _ _
    have hm2 : (torusL1Dist L j x : ℝ) ≤ max (torusL1Dist L i x : ℝ) (torusL1Dist L j x : ℝ) := le_max_right _ _; nlinarith
  have hsub : S ⊆ Si ∪ Sj := fun x hx => by simp only [S, Si, Sj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢; exact le_max_iff.1 hx
  have hunion : ∑ x ∈ Si ∪ Sj, Real.exp (-((c / 2) * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ))) ≤
      ∑ x ∈ Si, Real.exp (-((c / 2) * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ))) + ∑ x ∈ Sj, Real.exp (-((c / 2) * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ))) := by
    let f : Torus3D L → ℝ := fun x => Real.exp (-((c / 2) * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ)))
    have h := Finset.sum_union_inter (s₁ := Si) (s₂ := Sj) (f := f); have hnn : 0 ≤ ∑ x ∈ Si ∩ Sj, f x := Finset.sum_nonneg fun x _ => (Real.exp_pos _).le
    linarith
  have hmax : ∑ x ∈ S, Real.exp (-((c / 2) * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ))) ≤
      ∑ x ∈ Si, Real.exp (-((c / 2) * (torusL1Dist L i x : ℝ))) + ∑ x ∈ Sj, Real.exp (-((c / 2) * (torusL1Dist L j x : ℝ))) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans <|
      hunion.trans <|
        add_le_add (Finset.sum_le_sum fun x _ => Real.exp_le_exp.2 (by
          nlinarith [le_max_left (torusL1Dist L i x : ℝ) (torusL1Dist L j x : ℝ)]))
          (Finset.sum_le_sum fun x _ => Real.exp_le_exp.2 (by
          nlinarith [le_max_right (torusL1Dist L i x : ℝ) (torusL1Dist L j x : ℝ)]))
  have hi := tail_sum_exp_neg_torusL1Dist_le i (c := c / 2) (by linarith) R
  have hj := tail_sum_exp_neg_torusL1Dist_le j (c := c / 2) (by linarith) R
  rw [show 12 / (c / 2) = 24 / c by field_simp [hc.ne']; ring, show (c / 2) / 2 = c / 4 by ring] at hi hj
  calc ∑ x ∈ S, Real.exp (-(c * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ)))
      ≤ Real.exp (-((c / 4) * (torusL1Dist L i j : ℝ))) * ∑ x ∈ S, Real.exp (-((c / 2) * (max (torusL1Dist L i x) (torusL1Dist L j x) : ℝ))) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hsplit x
    _ ≤ Real.exp (-((c / 4) * (torusL1Dist L i j : ℝ))) * (2 * (((1 + 24 / c) ^ 3 / (1 - Real.exp (-(c / 4)))) * Real.exp (-((c / 4) * (R : ℝ))))) :=
        mul_le_mul_of_nonneg_left (hmax.trans (by linarith)) (Real.exp_pos _).le
    _ = _ := by ring

end CollapsedMetricAndCutTails

/-!
================================================================================
## Section 2: Local Half-Step Reset Map, Fréchet Derivative, Dual-Norm Contraction
## & Stored `t^{5000}` Iteration
================================================================================
-/
section LocalResetMap
/-- Finite supremum of a nonnegative-truncated real function (avoids `OrderBot ℝ`). -/
private def finSupNN {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := ((Finset.univ.sup (fun i : Ω => Real.toNNReal (f i)) : NNReal) : ℝ)
private lemma finSupNN_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : 0 ≤ finSupNN f := NNReal.coe_nonneg _
private lemma le_finSupNN {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (i : Ω) : f i ≤ finSupNN f := by
  by_cases h : 0 ≤ f i
  · unfold finSupNN; rw [← Real.coe_toNNReal (f i) h]
    exact_mod_cast Finset.le_sup (f := fun k : Ω => Real.toNNReal (f k)) (Finset.mem_univ i)
  · linarith [finSupNN_nonneg f]
private lemma finSupNN_le {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, f i ≤ C) : finSupNN f ≤ C := by
  unfold finSupNN; rw [← Real.coe_toNNReal C hC]
  exact_mod_cast Finset.sup_le fun i _ => Real.toNNReal_le_toNNReal (hf i)
private lemma finSupNN_mul_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) : finSupNN (fun i => c * f i) = c * finSupNN f := by
  apply le_antisymm
  · exact finSupNN_le (mul_nonneg hc (finSupNN_nonneg f)) fun i => mul_le_mul_of_nonneg_left (le_finSupNN f i) hc
  · by_cases hc0 : c = 0
    · simp [hc0, finSupNN_nonneg]
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hcpos]; exact finSupNN_le (div_nonneg (finSupNN_nonneg _) hc) fun i => (le_div_iff₀' hcpos).2 (le_finSupNN (fun j => c * f j) i)
/-- Concrete data for a reset step on active sites `Ω`. -/
structure ResetParams (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  M : Matrix Ω Ω ℝ
  hM_sym : Mᵀ = M
  a : Ω → ℝ
  ℓ : Ω → ℝ
  hℓ_pos : ∀ i, 0 < ℓ i
  isCoupled : Ω → Bool
  t : ℝ
  ht : 0 < t

namespace ResetParams
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
/-- Real symmetric Schur matrix lifted to `ℂ`. -/
def matM (P : ResetParams Ω) : Matrix Ω Ω ℂ := fun i j => (P.M i j : ℂ)
lemma matM_isHermitian (P : ResetParams Ω) : P.matM.IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, matM, RCLike.star_def, Complex.conj_ofReal]; exact congrArg Complex.ofReal (congrFun (congrFun P.hM_sym i) j)
lemma matM_transpose (P : ResetParams Ω) : P.matMᵀ = P.matM := by ext i j; exact congrArg Complex.ofReal (congrFun (congrFun P.hM_sym i) j)
/-- Active damped Hamiltonian `H(r) = M + diag(a - t r)`. -/
def matH (P : ResetParams Ω) (r : Ω → ℂ) : Matrix Ω Ω ℂ := P.matM + Matrix.diagonal (fun i => (P.a i : ℂ) - (P.t : ℂ) * r i)
/-- Active Green matrix `G(r) = (M + diag(a - t r))⁻¹`. -/
def matG (P : ResetParams Ω) (r : Ω → ℂ) : Matrix Ω Ω ℂ := (P.matH r)⁻¹
/-- Coupled/auxiliary scaling `A_i(r)`. -/
def siteA (P : ResetParams Ω) (r : Ω → ℂ) (i : Ω) : ℂ := if P.isCoupled i then Replay.A_coupled (P.a i) P.t (r i) else (P.ℓ i : ℂ)
/-- Reset residual `U_i(r)`. -/
def siteU (P : ResetParams Ω) (r : Ω → ℂ) (i : Ω) : ℂ := if P.isCoupled i then Replay.U_coupled (P.a i) P.t (r i) (P.matG r i i)
  else Replay.U_aux (P.ℓ i) (r i) (P.matG r i i)
/-- Diagonal entry `W_{ii}(r)`. -/
def siteWdiag (P : ResetParams Ω) (r : Ω → ℂ) (i : Ω) : ℂ := if P.isCoupled i then P.siteU r i else (P.ℓ i : ℂ) * P.matG r i i
/-- Complex kernel `K_{ij}(r) = h_{ij}²` (branch-free algebraic form). -/
def matK (P : ResetParams Ω) (r : Ω → ℂ) : Matrix Ω Ω ℂ := fun i j => if i = j then (P.t : ℂ) * (P.siteWdiag r i) ^ 2
             else (P.t : ℂ) * P.siteA r i * (P.matG r i j) ^ 2 * P.siteA r j
/-- Nonnegative transition matrix `F_{ij}(r) = |h_{ij}|² = |K_{ij}(r)|`. -/
def matF (P : ResetParams Ω) (r : Ω → ℂ) : Matrix Ω Ω ℝ := fun i j => ‖P.matK r i j‖
lemma matF_nonneg (P : ResetParams Ω) (r : Ω → ℂ) (i j : Ω) : 0 ≤ P.matF r i j := norm_nonneg _
/-- Shifted contraction matrix `B(r) = (I + K(r)) / 2`. -/
def matB (P : ResetParams Ω) (r : Ω → ℂ) : Matrix Ω Ω ℂ := ((1 : ℂ) / 2) • (1 + P.matK r)
/-- Nonnegative majorant `Q(r) = (I + F(r)) / 2`. -/
def matQ (P : ResetParams Ω) (r : Ω → ℂ) : Matrix Ω Ω ℝ := ((1 : ℝ) / 2) • (1 + P.matF r)
/-- Normalized damping vector `p_i(r) = Im(r_i) / |A_i(r)|`. -/
def pVec (P : ResetParams Ω) (r : Ω → ℂ) (i : Ω) : ℝ := (r i).im / ‖P.siteA r i‖
/-- Local half-step reset map `Φ(r) = r + (1/2) D_{A(r)} U(r)`. -/
def halfStepPhi (P : ResetParams Ω) (r : Ω → ℂ) : Ω → ℂ := fun i => r i + ((1 : ℂ) / 2) * P.siteA r i * P.siteU r i
/-- Weighted `B_+` norm `max_i (∑_j F_{ij} |z_j|²)^{1/2} + √t ‖z‖_∞`. -/
def weightedBPlus (F : Matrix Ω Ω ℝ) (t : ℝ) (z : Ω → ℂ) : ℝ := finSupNN (fun i : Ω => Real.sqrt (∑ j : Ω, F i j * ‖z j‖ ^ 2)) + Real.sqrt t * ‖z‖
omit [DecidableEq Ω] in
lemma weightedBPlus_nonneg (F : Matrix Ω Ω ℝ) (t : ℝ) (z : Ω → ℂ) : 0 ≤ weightedBPlus F t z := add_nonneg (finSupNN_nonneg _) (mul_nonneg (Real.sqrt_nonneg t) (norm_nonneg z))
omit [DecidableEq Ω] in
lemma sqrt_F_sum_le_weightedBPlus (F : Matrix Ω Ω ℝ) (t : ℝ) (z : Ω → ℂ) (i : Ω) : Real.sqrt (∑ j : Ω, F i j * ‖z j‖ ^ 2) ≤ weightedBPlus F t z := by
  unfold weightedBPlus; linarith [le_finSupNN (fun k : Ω => Real.sqrt (∑ j : Ω, F k j * ‖z j‖ ^ 2)) i, mul_nonneg (Real.sqrt_nonneg t) (norm_nonneg z)]
omit [DecidableEq Ω] in
lemma sqrt_t_norm_le_weightedBPlus (F : Matrix Ω Ω ℝ) (t : ℝ) (z : Ω → ℂ) : Real.sqrt t * ‖z‖ ≤ weightedBPlus F t z := by
  unfold weightedBPlus; linarith [finSupNN_nonneg (fun i : Ω => Real.sqrt (∑ j : Ω, F i j * ‖z j‖ ^ 2))]
omit [DecidableEq Ω] in
lemma weightedBPlus_le_iff (F : Matrix Ω Ω ℝ) (t : ℝ) (z : Ω → ℂ) {C : ℝ} (hC : Real.sqrt t * ‖z‖ ≤ C) :
    weightedBPlus F t z ≤ C ↔ ∀ i : Ω, Real.sqrt (∑ j : Ω, F i j * ‖z j‖ ^ 2) + Real.sqrt t * ‖z‖ ≤ C := by
  unfold weightedBPlus
  refine ⟨fun h i => by linarith [le_finSupNN (fun k : Ω => Real.sqrt (∑ j : Ω, F k j * ‖z j‖ ^ 2)) i], fun h => ?_⟩
  have hsup := finSupNN_le (f := fun i : Ω => Real.sqrt (∑ j : Ω, F i j * ‖z j‖ ^ 2))
    (C := C - Real.sqrt t * ‖z‖) (by linarith) (fun i => by linarith [h i])
  linarith
omit [DecidableEq Ω] in
lemma weightedBPlus_le_mul_norm {F : Matrix Ω Ω ℝ} {t R_F : ℝ} (hFnn : ∀ i j, 0 ≤ F i j) (hFrow : ∀ i, ∑ j : Ω, F i j ≤ R_F) (hRF : 0 ≤ R_F) (z : Ω → ℂ) :
    weightedBPlus F t z ≤ (Real.sqrt R_F + Real.sqrt t) * ‖z‖ := by
  rw [weightedBPlus_le_iff _ _ _ (by nlinarith [Real.sqrt_nonneg R_F, norm_nonneg z])]
  intro i
  have h1 : ∑ j : Ω, F i j * ‖z j‖ ^ 2 ≤ R_F * ‖z‖ ^ 2 := by
    calc ∑ j : Ω, F i j * ‖z j‖ ^ 2 ≤ ∑ j : Ω, F i j * ‖z‖ ^ 2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [norm_nonneg (z j), norm_nonneg z]) (norm_le_pi_norm z j)) (hFnn i j)
      _ = (∑ j : Ω, F i j) * ‖z‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ R_F * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (hFrow i) (sq_nonneg _)
  have h2 : Real.sqrt (∑ j : Ω, F i j * ‖z j‖ ^ 2) ≤ Real.sqrt R_F * ‖z‖ := (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_mul hRF, Real.sqrt_sq (norm_nonneg z)])
  linarith
omit [DecidableEq Ω] in
lemma weightedBPlus_mono_ptwise {F : Matrix Ω Ω ℝ} {t C : ℝ} (hFnn : ∀ i j, 0 ≤ F i j) (hC : 0 ≤ C) {u v : Ω → ℂ} (huv : ∀ i, ‖u i‖ ≤ C * ‖v i‖) :
    weightedBPlus F t u ≤ C * weightedBPlus F t v := by
  have hn : ‖u‖ ≤ C * ‖v‖ := by rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))]; exact fun i => (huv i).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) hC)
  rw [weightedBPlus_le_iff _ _ _ (by
    calc Real.sqrt t * ‖u‖ ≤ Real.sqrt t * (C * ‖v‖) := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
      _ = C * (Real.sqrt t * ‖v‖) := by ring
      _ ≤ C * weightedBPlus F t v := mul_le_mul_of_nonneg_left (sqrt_t_norm_le_weightedBPlus _ _ _) hC)]
  intro i
  have hsq : ∑ j : Ω, F i j * ‖u j‖ ^ 2 ≤ C ^ 2 * ∑ j : Ω, F i j * ‖v j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have h2 : ‖u j‖ ^ 2 ≤ C ^ 2 * ‖v j‖ ^ 2 := by
      rw [← mul_pow]; exact sq_le_sq' (by linarith [norm_nonneg (u j), mul_nonneg hC (norm_nonneg (v j))]) (huv j)
    nlinarith [hFnn i j]
  have hs : Real.sqrt (∑ j : Ω, F i j * ‖u j‖ ^ 2) ≤ C * Real.sqrt (∑ j : Ω, F i j * ‖v j‖ ^ 2) := (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC])
  unfold weightedBPlus; have hle := le_finSupNN (fun k : Ω => Real.sqrt (∑ j : Ω, F k j * ‖v j‖ ^ 2)) i
  nlinarith [Real.sqrt_nonneg t]
omit [DecidableEq Ω] in
lemma weightedBPlus_add_le {F : Matrix Ω Ω ℝ} {t : ℝ} (hFnn : ∀ i j, 0 ≤ F i j) (u v : Ω → ℂ) : weightedBPlus F t (u + v) ≤ weightedBPlus F t u + weightedBPlus F t v := by
  have htri_n := norm_add_le u v
  rw [weightedBPlus_le_iff F t (u + v) (by
    linarith [mul_le_mul_of_nonneg_left htri_n (Real.sqrt_nonneg t), sqrt_t_norm_le_weightedBPlus F t u, sqrt_t_norm_le_weightedBPlus F t v])]
  intro i
  have heq : ∀ w : Ω → ℂ, Traces.vecNorm (fun j => (Real.sqrt (F i j) : ℂ) * w j) = Real.sqrt (∑ j : Ω, F i j * ‖w j‖ ^ 2) := fun w => by
    unfold Traces.vecNorm Traces.vecNormSq; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hFnn i j)]
  have hsq : Real.sqrt (∑ j : Ω, F i j * ‖(u + v) j‖ ^ 2) ≤ Real.sqrt (∑ j : Ω, F i j * ‖u j‖ ^ 2) + Real.sqrt (∑ j : Ω, F i j * ‖v j‖ ^ 2) := by
    have htri := Traces.vecNorm_add_le (fun j => (Real.sqrt (F i j) : ℂ) * u j)
      (fun j => (Real.sqrt (F i j) : ℂ) * v j)
    have hadd : (fun j => (Real.sqrt (F i j) : ℂ) * u j) + (fun j => (Real.sqrt (F i j) : ℂ) * v j) = fun j => (Real.sqrt (F i j) : ℂ) * (u + v) j := funext fun j => by simp [mul_add]
    rwa [hadd, heq, heq, heq] at htri
  unfold weightedBPlus
  linarith [le_finSupNN (fun k : Ω => Real.sqrt (∑ j : Ω, F k j * ‖u j‖ ^ 2)) i, le_finSupNN (fun k : Ω => Real.sqrt (∑ j : Ω, F k j * ‖v j‖ ^ 2)) i,
            mul_le_mul_of_nonneg_left htri_n (Real.sqrt_nonneg t)]
omit [DecidableEq Ω] in
lemma weightedBPlus_smul {F : Matrix Ω Ω ℝ} {t : ℝ} (c : ℂ) (w : Ω → ℂ) : weightedBPlus F t (c • w) = ‖c‖ * weightedBPlus F t w := by
  unfold weightedBPlus; rw [norm_smul, mul_add]; congr 1
  · have hpt : (fun i : Ω => Real.sqrt (∑ j : Ω, F i j * ‖(c • w) j‖ ^ 2)) = fun i : Ω => ‖c‖ * Real.sqrt (∑ j : Ω, F i j * ‖w j‖ ^ 2) := funext fun i => by
      have hs : ∑ j : Ω, F i j * ‖(c • w) j‖ ^ 2 = ‖c‖ ^ 2 * ∑ j : Ω, F i j * ‖w j‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
      rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
    rw [hpt, finSupNN_mul_nonneg _ (norm_nonneg c)]
  · ring

/-! ### 2A. Unconditional Dissipative Invertibility, Symmetry & Ward Bound -/
/-- Unconditional invertibility of `H(r) = M + diag(a - t r)` whenever `Im(r_i) > 0` everywhere. -/
theorem matH_isUnit_det (P : ResetParams Ω) (r : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) : IsUnit (P.matH r).det := by
  apply isUnit_det_of_mulVec_injective; intro v hv
  have hM_eq : P.matH r = (P.matM + Matrix.diagonal (fun i => (P.a i : ℂ))) - Matrix.diagonal (fun i => (P.t : ℂ) * r i) := by
    ext i j; simp only [matH, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]
  have hH0 : (P.matM + Matrix.diagonal (fun i => (P.a i : ℂ))).IsHermitian := P.matM_isHermitian.add (Traces.diag_real_conjTranspose P.a)
  have him0 : (Traces.cInner v ((P.matM + Matrix.diagonal (fun i => (P.a i : ℂ))) *ᵥ v)).im = 0 := by
    have hc : star (Traces.cInner v ((P.matM + Matrix.diagonal (fun i => (P.a i : ℂ))) *ᵥ v)) = Traces.cInner v ((P.matM + Matrix.diagonal (fun i => (P.a i : ℂ))) *ᵥ v) := by
      rw [Traces.cInner_conj_symm, Traces.cInner_mulVec_left, hH0.eq]
    have := congrArg Complex.im hc; simp only [RCLike.star_def, Complex.conj_im] at this; linarith
  have h0 : (Traces.cInner v ((P.matH r) *ᵥ v)).im = 0 := by rw [hv]; simp [Traces.cInner]
  have hsum : ∑ i : Ω, P.t * (r i).im * ‖v i‖ ^ 2 = 0 := by
    rw [hM_eq, Matrix.sub_mulVec, Traces.cInner_sub_right, Complex.sub_im, him0, zero_sub, neg_eq_zero] at h0; rw [← h0]; unfold Traces.cInner; rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec_diagonal]
    have hn : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show star (v i) * ((P.t : ℂ) * r i * v i) = (P.t : ℂ) * r i * (star (v i) * v i) by ring, hn]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  funext i
  have hzi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (mul_nonneg P.ht.le (hr j).le) (sq_nonneg _))).1
    hsum i (Finset.mem_univ i)
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [mul_pos P.ht (hr i)]))
lemma matH_mul_matG (P : ResetParams Ω) (r : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) : P.matH r * P.matG r = 1 := Matrix.mul_nonsing_inv _ (P.matH_isUnit_det r hr)
lemma matG_mul_matH (P : ResetParams Ω) (r : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) : P.matG r * P.matH r = 1 := Matrix.nonsing_inv_mul _ (P.matH_isUnit_det r hr)
lemma matG_transpose (P : ResetParams Ω) (r : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) : (P.matG r)ᵀ = P.matG r := by
  have hHT : (P.matH r)ᵀ = P.matH r := by simp only [matH, Matrix.transpose_add, P.matM_transpose, Matrix.diagonal_transpose]
  have h1 : P.matH r * (P.matG r)ᵀ = 1 := by simpa [Matrix.transpose_mul, hHT] using congrArg Matrix.transpose (P.matG_mul_matH r hr)
  calc (P.matG r)ᵀ = (P.matG r * P.matH r) * (P.matG r)ᵀ := by rw [P.matG_mul_matH r hr, Matrix.one_mul]
    _ = P.matG r := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
lemma matG_sym (P : ResetParams Ω) (r : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) (i j : Ω) : P.matG r j i = P.matG r i j := congrFun (congrFun (P.matG_transpose r hr) i) j
/-- Dissipative operator norm bound `‖G(r)‖_op ≤ (t c_r)⁻¹`, reusing `Traces.opNormLe_of_dissipative`. -/
theorem matG_opNormLe (P : ResetParams Ω) (r : Ω → ℂ) {c_r : ℝ} (hcr : 0 < c_r) (hr : ∀ i, c_r ≤ (r i).im) : Traces.OpNormLe (P.matG r) (P.t * c_r)⁻¹ := by
  have hrpos : ∀ i, 0 < (r i).im := fun i => lt_of_lt_of_le hcr (hr i)
  have hH0 : (P.matM + Matrix.diagonal (fun i => (P.a i : ℂ))).IsHermitian := P.matM_isHermitian.add (Traces.diag_real_conjTranspose P.a)
  have hEq : (P.matM + Matrix.diagonal (fun i => (P.a i : ℂ))) - ((0 : ℝ) : ℂ) • 1 - Matrix.diagonal (fun i => (P.t : ℂ) * r i) = P.matH r := by
    ext i j; simp only [matH, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, Complex.ofReal_zero, zero_smul, sub_zero]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]
  apply Traces.opNormLe_of_dissipative hH0 0 (d := fun i => (P.t : ℂ) * r i) (mul_pos P.ht hcr) (fun i => by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (hr i) P.ht.le)
  · rw [hEq]; exact P.matH_mul_matG r hrpos
  · rw [hEq]; exact P.matG_mul_matH r hrpos
/-- Ward row `ℓ²` bound `√t ‖G(r)_{i,·}‖_2 ≤ √(‖G(r)_{ii}‖ / c_r)`, reusing `Replay.ward_diag_imag_eq`. -/
theorem matG_row_l2_le (P : ResetParams Ω) (r : Ω → ℂ) {c_r : ℝ} (hcr : 0 < c_r) (hr : ∀ i, c_r ≤ (r i).im) (i : Ω) :
    Real.sqrt P.t * Traces.vecNorm (fun j => P.matG r i j) ≤ Real.sqrt (‖P.matG r i i‖ / c_r) := by
  have hrpos : ∀ j, 0 < (r j).im := fun j => lt_of_lt_of_le hcr (hr j)
  have hward := Replay.ward_diag_imag_eq P.matM (P.matG r) P.a P.t r P.matM_isHermitian.eq
    (P.matH_mul_matG r hrpos) i
  have hsum : c_r * (P.t * Traces.vecNormSq (fun j => P.matG r i j)) ≤ ‖P.matG r i i‖ := by
    calc c_r * (P.t * Traces.vecNormSq (fun j => P.matG r i j))
        = ∑ j : Ω, P.t * c_r * ‖P.matG r j i‖ ^ 2 := by
          unfold Traces.vecNormSq; rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [P.matG_sym r hrpos i j]; ring
      _ ≤ ∑ j : Ω, P.t * (r j).im * ‖P.matG r j i‖ ^ 2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hr j) P.ht.le) (sq_nonneg _)
      _ = (P.matG r i i).im := hward.symm
      _ ≤ ‖P.matG r i i‖ := Complex.im_le_norm _
  rw [Traces.vecNorm, ← Real.sqrt_mul P.ht.le]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hcr).2 (by linarith))
/-- **Ward-Normalized Transition Estimate**: `(F p)_i = p_i + O(|U_i| + t)`, reusing `ward_diag_imag_eq` and `im_div_A_coupled`. -/
theorem matF_mul_pVec_approx (P : ResetParams Ω) (r : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) (hA : ∀ i, P.siteA r i ≠ 0) (i : Ω) : |(∑ j : Ω, P.matF r i j * P.pVec r j) - P.pVec r i| ≤
      ‖P.siteU r i‖ + P.t * (‖r i‖ ^ 2 * P.pVec r i + ‖P.siteWdiag r i‖ ^ 2 * P.pVec r i + ‖P.siteA r i‖ * ‖P.matG r i i‖ ^ 2 * (r i).im) := by
  have hward := Replay.ward_diag_imag_eq P.matM (P.matG r) P.a P.t r P.matM_isHermitian.eq
    (P.matH_mul_matG r hr) i
  have hApos : ∀ j, 0 < ‖P.siteA r j‖ := fun j => norm_pos_iff.2 (hA j)
  have hFp_eq : (∑ j : Ω, P.matF r i j * P.pVec r j) = ‖P.siteA r i‖ * (P.matG r i i).im + P.t * (‖P.siteWdiag r i‖ ^ 2 * P.pVec r i - ‖P.siteA r i‖ * (r i).im * ‖P.matG r i i‖ ^ 2) := by
    have hterm : ∀ j : Ω, P.matF r i j * P.pVec r j = ‖P.siteA r i‖ * (P.t * (r j).im * ‖P.matG r j i‖ ^ 2) +
          if j = i then P.t * (‖P.siteWdiag r i‖ ^ 2 * P.pVec r i - ‖P.siteA r i‖ * (r i).im * ‖P.matG r i i‖ ^ 2)
          else 0 := fun j => by
      by_cases hji : j = i
      · subst hji; simp only [matF, matK, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht, norm_pow]; ring
      · have hij : i ≠ j := Ne.symm hji; simp only [matF, matK, hij, hji, ↓reduceIte, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht, norm_pow, pVec]
        rw [P.matG_sym r hr i j]; field_simp [(hApos j).ne']
    simp_rw [hterm]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hward]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hp_nn : 0 ≤ P.pVec r i := div_nonneg (hr i).le (hApos i).le
  have hmain : |‖P.siteA r i‖ * (P.matG r i i).im - P.pVec r i| ≤ ‖P.siteU r i‖ + P.t * (‖r i‖ ^ 2 * P.pVec r i) := by
    by_cases hc : P.isCoupled i
    · have hG : P.matG r i i = r i / P.siteA r i + P.siteU r i / P.siteA r i := by
        have hU : P.siteU r i = P.siteA r i * P.matG r i i - r i := by simp [siteU, siteA, Replay.U_coupled, hc]
        have hAi := hA i; field_simp [hAi]; linear_combination -hU
      have him_rA : (r i / P.siteA r i).im = (1 + P.t * ‖r i‖ ^ 2) * (r i).im / ‖P.siteA r i‖ ^ 2 := by simpa [siteA, hc] using Replay.im_div_A_coupled (P.a i) P.t (r i)
      have hcalc : ‖P.siteA r i‖ * (P.matG r i i).im - P.pVec r i = P.t * (‖r i‖ ^ 2 * P.pVec r i) + ‖P.siteA r i‖ * (P.siteU r i / P.siteA r i).im := by
        rw [hG, Complex.add_im, him_rA]; unfold pVec; field_simp [(hApos i).ne']; ring
      have hUbd : |‖P.siteA r i‖ * (P.siteU r i / P.siteA r i).im| ≤ ‖P.siteU r i‖ := by
        rw [abs_mul, abs_of_pos (hApos i)]
        calc ‖P.siteA r i‖ * |(P.siteU r i / P.siteA r i).im|
            ≤ ‖P.siteA r i‖ * ‖P.siteU r i / P.siteA r i‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (hApos i).le
          _ = ‖P.siteU r i‖ := by rw [norm_div, mul_div_cancel₀ _ (hApos i).ne']
      rw [hcalc]
      have htnn : 0 ≤ P.t * (‖r i‖ ^ 2 * P.pVec r i) := mul_nonneg P.ht.le (mul_nonneg (sq_nonneg _) hp_nn)
      linarith [abs_add_le (P.t * (‖r i‖ ^ 2 * P.pVec r i)) (‖P.siteA r i‖ * (P.siteU r i / P.siteA r i).im), abs_of_nonneg htnn]
    · have hA_eq : ‖P.siteA r i‖ = P.ℓ i := by
        simp [siteA, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.hℓ_pos i)]
      have hcalc : ‖P.siteA r i‖ * (P.matG r i i).im - P.pVec r i = (P.siteU r i).im := by
        unfold pVec; rw [hA_eq]; simp [siteU, hc, Replay.U_aux, Complex.sub_im, Complex.mul_im, Complex.div_ofReal_im]
      rw [hcalc]
      linarith [Complex.abs_im_le_norm (P.siteU r i), mul_nonneg P.ht.le (mul_nonneg (sq_nonneg ‖r i‖) hp_nn)]
  have hdiag : |P.t * (‖P.siteWdiag r i‖ ^ 2 * P.pVec r i - ‖P.siteA r i‖ * (r i).im * ‖P.matG r i i‖ ^ 2)| ≤
      P.t * (‖P.siteWdiag r i‖ ^ 2 * P.pVec r i + ‖P.siteA r i‖ * ‖P.matG r i i‖ ^ 2 * (r i).im) := by
    rw [abs_mul, abs_of_pos P.ht]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_) P.ht.le
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg (mul_nonneg (hApos i).le (hr i).le) (sq_nonneg _))]; ring
  rw [hFp_eq, show ‖P.siteA r i‖ * (P.matG r i i).im + P.t * (‖P.siteWdiag r i‖ ^ 2 * P.pVec r i - ‖P.siteA r i‖ * (r i).im * ‖P.matG r i i‖ ^ 2) - P.pVec r i =
      (‖P.siteA r i‖ * (P.matG r i i).im - P.pVec r i) + P.t * (‖P.siteWdiag r i‖ ^ 2 * P.pVec r i - ‖P.siteA r i‖ * (r i).im * ‖P.matG r i i‖ ^ 2) by ring]
  linarith [abs_add_le (‖P.siteA r i‖ * (P.matG r i i).im - P.pVec r i)
    (P.t * (‖P.siteWdiag r i‖ ^ 2 * P.pVec r i - ‖P.siteA r i‖ * (r i).im * ‖P.matG r i i‖ ^ 2))]

/-! ### 2B. Powers of `B`, Tilted Gap & Inverse Bounds in `‖·‖_∞` and `B_+` -/
lemma matB_entry_le_Q (P : ResetParams Ω) (r : Ω → ℂ) (i j : Ω) : ‖P.matB r i j‖ ≤ P.matQ r i j := by
  simp only [matB, matQ, matF, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  rw [norm_mul, show ‖((1 : ℂ) / 2)‖ = (1 : ℝ) / 2 by simp]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; exact (norm_add_le _ _).trans (by simp)
  · simp [hij]
lemma matQ_nonneg (P : ResetParams Ω) (r : Ω → ℂ) (i j : Ω) : 0 ≤ P.matQ r i j := (norm_nonneg _).trans (P.matB_entry_le_Q r i j)
lemma matB_pow_entry_le_Q (P : ResetParams Ω) (r : Ω → ℂ) : ∀ (k : ℕ) (i j : Ω), ‖((P.matB r) ^ k) i j‖ ≤ ((P.matQ r) ^ k) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; by_cases h : i = j <;> simp [h]
  | k + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_); rw [norm_mul]
    exact mul_le_mul (P.matB_pow_entry_le_Q r k i m) (P.matB_entry_le_Q r m j) (norm_nonneg _) ((norm_nonneg _).trans (P.matB_pow_entry_le_Q r k i m))
lemma matF_comm_matQ_pow (P : ResetParams Ω) (r : Ω → ℂ) : ∀ k : ℕ, P.matF r * (P.matQ r) ^ k = (P.matQ r) ^ k * P.matF r := by
  have h1 : P.matF r * P.matQ r = P.matQ r * P.matF r := by unfold matQ; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  intro k; induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
/-- **Powers of `B` in Both `‖·‖_∞` and `B_+` Norms**. -/
theorem matB_pow_linf_and_BPlus_le (P : ResetParams Ω) (r : Ω → ℂ) (p : Ω → ℝ) {p_min p_max M_Q : ℝ} (hpmin : 0 < p_min) (hMQ : 0 ≤ M_Q) (hp_lo : ∀ i, p_min ≤ p i) (hp_hi : ∀ i, p i ≤ p_max)
    (hQp : ∀ i, ∑ j : Ω, P.matQ r i j * p j ≤ M_Q * p i) (k : ℕ) (v : Ω → ℂ) :
    let R_k : ℝ := (p_max / p_min) * M_Q ^ k
    (∀ i, ∑ j : Ω, ((P.matQ r) ^ k) i j ≤ R_k) ∧ ‖((P.matB r) ^ k) *ᵥ v‖ ≤ R_k * ‖v‖ ∧ weightedBPlus (P.matF r) P.t (((P.matB r) ^ k) *ᵥ v) ≤ R_k * weightedBPlus (P.matF r) P.t v := by
  intro R_k
  by_cases hne : (Finset.univ : Finset Ω).Nonempty
  · obtain ⟨i0, _⟩ := hne
    have hpm : 0 ≤ p_max := by linarith [hp_lo i0, hp_hi i0]
    have hRk_nn : 0 ≤ R_k := by positivity
    have hQpow_nn : ∀ m i j, 0 ≤ ((P.matQ r) ^ m) i j := fun m i j => (norm_nonneg _).trans (P.matB_pow_entry_le_Q r m i j)
    have hQpow_p : ∀ m i, ∑ j : Ω, ((P.matQ r) ^ m) i j * p j ≤ M_Q ^ m * p i := by
      intro m; induction m with
      | zero => intro i; simp [Matrix.one_apply]
      | succ m ih =>
        intro i; rw [pow_succ', pow_succ']
        calc ∑ j : Ω, ((P.matQ r * (P.matQ r) ^ m) i j) * p j
            = ∑ l : Ω, P.matQ r i l * (∑ j : Ω, ((P.matQ r) ^ m) l j * p j) := by
              simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ l : Ω, P.matQ r i l * (M_Q ^ m * p l) := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ih l) (P.matQ_nonneg r i l)
          _ = M_Q ^ m * ∑ l : Ω, P.matQ r i l * p l := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ M_Q ^ m * (M_Q * p i) := mul_le_mul_of_nonneg_left (hQp i) (pow_nonneg hMQ m)
          _ = M_Q * M_Q ^ m * p i := by ring
    have hrow : ∀ i, ∑ j : Ω, ((P.matQ r) ^ k) i j ≤ R_k := fun i => by
      have h1 : p_min * ∑ j : Ω, ((P.matQ r) ^ k) i j ≤ M_Q ^ k * p_max := by
        calc p_min * ∑ j : Ω, ((P.matQ r) ^ k) i j
            = ∑ j : Ω, ((P.matQ r) ^ k) i j * p_min := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ ≤ ∑ j : Ω, ((P.matQ r) ^ k) i j * p j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp_lo j) (hQpow_nn k i j)
          _ ≤ M_Q ^ k * p i := hQpow_p k i
          _ ≤ M_Q ^ k * p_max := mul_le_mul_of_nonneg_left (hp_hi i) (pow_nonneg hMQ k)
      have hdiv : ∑ j : Ω, ((P.matQ r) ^ k) i j ≤ (M_Q ^ k * p_max) / p_min := (le_div_iff₀ hpmin).2 (by linarith)
      linarith [show (M_Q ^ k * p_max) / p_min = R_k by dsimp only [R_k]; ring]
    have hlinf : ‖((P.matB r) ^ k) *ᵥ v‖ ≤ R_k * ‖v‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hRk_nn (norm_nonneg v))]; intro i; simp only [Matrix.mulVec, dotProduct]
      calc ‖∑ j : Ω, ((P.matB r) ^ k) i j * v j‖
          ≤ ∑ j : Ω, ((P.matQ r) ^ k) i j * ‖v‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [norm_mul]; exact mul_le_mul (P.matB_pow_entry_le_Q r k i j) (norm_le_pi_norm v j) (norm_nonneg _) (hQpow_nn k i j))
        _ = (∑ j : Ω, ((P.matQ r) ^ k) i j) * ‖v‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ R_k * ‖v‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg v)
    refine ⟨hrow, hlinf, ?_⟩
    have hsqrt_t : Real.sqrt P.t * ‖((P.matB r) ^ k) *ᵥ v‖ ≤ R_k * weightedBPlus (P.matF r) P.t v := by
      calc Real.sqrt P.t * ‖((P.matB r) ^ k) *ᵥ v‖
          ≤ Real.sqrt P.t * (R_k * ‖v‖) := mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg _)
        _ = R_k * (Real.sqrt P.t * ‖v‖) := by ring
        _ ≤ R_k * weightedBPlus (P.matF r) P.t v := mul_le_mul_of_nonneg_left (sqrt_t_norm_le_weightedBPlus _ _ _) hRk_nn
    rw [weightedBPlus_le_iff _ _ _ hsqrt_t]; intro i
    have hcs_l : ∀ l : Ω, ‖(((P.matB r) ^ k) *ᵥ v) l‖ ^ 2 ≤ R_k * ∑ j : Ω, ((P.matQ r) ^ k) l j * ‖v j‖ ^ 2 := fun l => by
      have htri : ‖(((P.matB r) ^ k) *ᵥ v) l‖ ≤ ∑ j : Ω, Real.sqrt (((P.matQ r) ^ k) l j) * (Real.sqrt (((P.matQ r) ^ k) l j) * ‖v j‖) := by
        simp only [Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (hQpow_nn k l j)]; exact mul_le_mul_of_nonneg_right (P.matB_pow_entry_le_Q r k l j) (norm_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Ω => Real.sqrt (((P.matQ r) ^ k) l j))
        (fun j : Ω => Real.sqrt (((P.matQ r) ^ k) l j) * ‖v j‖)
      have h1 : ∑ j : Ω, (Real.sqrt (((P.matQ r) ^ k) l j)) ^ 2 = ∑ j : Ω, ((P.matQ r) ^ k) l j := Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hQpow_nn k l j)
      have h2 : ∑ j : Ω, (Real.sqrt (((P.matQ r) ^ k) l j) * ‖v j‖) ^ 2 = ∑ j : Ω, ((P.matQ r) ^ k) l j * ‖v j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hQpow_nn k l j)]
      rw [h1, h2] at hcs
      calc ‖(((P.matB r) ^ k) *ᵥ v) l‖ ^ 2
          ≤ (∑ j : Ω, Real.sqrt (((P.matQ r) ^ k) l j) * (Real.sqrt (((P.matQ r) ^ k) l j) * ‖v j‖)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg ((((P.matB r) ^ k) *ᵥ v) l)]) htri
        _ ≤ (∑ j : Ω, ((P.matQ r) ^ k) l j) * (∑ j : Ω, ((P.matQ r) ^ k) l j * ‖v j‖ ^ 2) := hcs
        _ ≤ R_k * ∑ j : Ω, ((P.matQ r) ^ k) l j * ‖v j‖ ^ 2 := mul_le_mul_of_nonneg_right (hrow l) (Finset.sum_nonneg fun j _ => mul_nonneg (hQpow_nn k l j) (sq_nonneg _))
    let S_v : ℝ := finSupNN (fun m : Ω => Real.sqrt (∑ j : Ω, P.matF r m j * ‖v j‖ ^ 2))
    have hSv_nn : 0 ≤ S_v := finSupNN_nonneg _
    have hFv_le : ∀ m : Ω, ∑ j : Ω, P.matF r m j * ‖v j‖ ^ 2 ≤ S_v ^ 2 := fun m => by
      have h1 : Real.sqrt (∑ j : Ω, P.matF r m j * ‖v j‖ ^ 2) ≤ S_v := le_finSupNN (fun u : Ω => Real.sqrt (∑ j : Ω, P.matF r u j * ‖v j‖ ^ 2)) m
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ j : Ω, P.matF r m j * ‖v j‖ ^ 2)]) h1
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (P.matF_nonneg r m j) (sq_nonneg _))] at hsq
    have hFcomm : ∀ j, (P.matF r * (P.matQ r) ^ k) i j = ((P.matQ r) ^ k * P.matF r) i j := fun j =>
      congrFun (congrFun (P.matF_comm_matQ_pow r k) i) j
    have hF_Bk : ∑ l : Ω, P.matF r i l * ‖(((P.matB r) ^ k) *ᵥ v) l‖ ^ 2 ≤ (R_k * S_v) ^ 2 := by
      calc ∑ l : Ω, P.matF r i l * ‖(((P.matB r) ^ k) *ᵥ v) l‖ ^ 2
          ≤ ∑ l : Ω, P.matF r i l * (R_k * ∑ j : Ω, ((P.matQ r) ^ k) l j * ‖v j‖ ^ 2) := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hcs_l l) (P.matF_nonneg r i l)
        _ = R_k * ∑ j : Ω, (P.matF r * (P.matQ r) ^ k) i j * ‖v j‖ ^ 2 := by
            rw [Finset.mul_sum]; simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
        _ = R_k * ∑ m : Ω, ((P.matQ r) ^ k) i m * (∑ j : Ω, P.matF r m j * ‖v j‖ ^ 2) := by
            congr 1; simp_rw [hFcomm, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ R_k * ∑ m : Ω, ((P.matQ r) ^ k) i m * S_v ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hFv_le m) (hQpow_nn k i m)) hRk_nn
        _ = R_k * ((∑ m : Ω, ((P.matQ r) ^ k) i m) * S_v ^ 2) := by rw [← Finset.sum_mul]
        _ ≤ R_k * (R_k * S_v ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)) hRk_nn
        _ = (R_k * S_v) ^ 2 := by ring
    have hsqrt_F : Real.sqrt (∑ l : Ω, P.matF r i l * ‖(((P.matB r) ^ k) *ᵥ v) l‖ ^ 2) ≤ R_k * S_v := (Real.sqrt_le_sqrt hF_Bk).trans (by rw [Real.sqrt_sq (mul_nonneg hRk_nn hSv_nn)])
    have hlinf_t : Real.sqrt P.t * ‖((P.matB r) ^ k) *ᵥ v‖ ≤ R_k * (Real.sqrt P.t * ‖v‖) := by
      calc Real.sqrt P.t * ‖((P.matB r) ^ k) *ᵥ v‖ ≤ Real.sqrt P.t * (R_k * ‖v‖) := mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg _)
        _ = R_k * (Real.sqrt P.t * ‖v‖) := by ring
    unfold weightedBPlus; dsimp only [S_v] at hsqrt_F; linarith
  · have hempty : ∀ i : Ω, False := fun i => hne ⟨i, Finset.mem_univ i⟩
    have hn0 : ∀ w : Ω → ℂ, ‖w‖ = 0 := fun w => le_antisymm
      ((pi_norm_le_iff_of_nonneg le_rfl).2 fun i => (hempty i).elim) (norm_nonneg _)
    have hbp0 : ∀ w : Ω → ℂ, weightedBPlus (P.matF r) P.t w = 0 := fun w => by
      have : finSupNN (fun i : Ω => Real.sqrt (∑ j : Ω, P.matF r i j * ‖w j‖ ^ 2)) = 0 := le_antisymm (finSupNN_le le_rfl fun i => (hempty i).elim) (finSupNN_nonneg _)
      simp [weightedBPlus, this, hn0]
    exact ⟨fun i => (hempty i).elim, by rw [hn0, hn0, mul_zero], by rw [hbp0, hbp0, mul_zero]⟩
/-- Exponential tilt gap for `B = (1/2)(I + K)` via Schur's test: if `‖K_{ij}‖ ≤ C_K e^{-γ d(i,j)}` and `β ≥ 0` with `|d(x,i) - d(x,j)| ≤ d(i,j)`, then `‖D_x B D_x⁻¹ - B‖_op ≤ (1/2) β C_K S_dec`. -/
theorem tilted_resetB_opNorm_gap (P : ResetParams Ω) (r : Ω → ℂ) (d : Ω → Ω → ℝ) {β γ C_K S_dec ρ : ℝ} (hβ : 0 ≤ β) (hCK : 0 ≤ C_K) (hS : 0 ≤ S_dec)
    (hdsym : ∀ i j, d i j = d j i) (hdtri : ∀ x i j, |d x i - d x j| ≤ d i j) (hKdec : ∀ i j, ‖P.matK r i j‖ ≤ C_K * Real.exp (-(γ * d i j)))
    (hsum : ∀ i, ∑ j : Ω, d i j * Real.exp (-((γ - β) * d i j)) ≤ S_dec) (hBop : Traces.OpNormLe (P.matB r) ρ) (x : Ω) : Traces.OpNormLe
      (Matrix.diagonal (fun i => (Real.exp (β * d x i) : ℂ)) * P.matB r * Matrix.diagonal (fun i => (Real.exp (-(β * d x i)) : ℂ))) (ρ + (1 / 2) * β * C_K * S_dec) := by
  let D : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (β * d x i) : ℂ))
  let Dinv : Matrix Ω Ω ℂ := Matrix.diagonal (fun i => (Real.exp (-(β * d x i)) : ℂ))
  let Δ : Matrix Ω Ω ℂ := D * P.matB r * Dinv - P.matB r
  have hexp_lip : ∀ s : ℝ, |Real.exp s - 1| ≤ |s| * Real.exp |s| := fun s => by
    have hpos : ∀ u : ℝ, 0 ≤ u → Real.exp u - 1 ≤ u * Real.exp u := fun u _ => by
      have h1 := Real.add_one_le_exp (-u); have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; linarith
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg (by linarith [Real.one_le_exp hs]), abs_of_nonneg hs]; exact hpos s hs
    · push Not at hs; have h1 : Real.exp s < 1 := Real.exp_lt_one_iff.2 hs
      rw [abs_of_neg (by linarith), abs_of_neg hs]
      have h2 : -(Real.exp s - 1) = Real.exp s * (Real.exp (-s) - 1) := by rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
      rw [h2]
      calc Real.exp s * (Real.exp (-s) - 1) ≤ 1 * ((-s) * Real.exp (-s)) := mul_le_mul h1.le (hpos (-s) (by linarith)) (by linarith [Real.one_le_exp (show 0 ≤ -s by linarith)]) zero_le_one
        _ = (-s) * Real.exp (-s) := one_mul _
  have hΔ_ent : ∀ i j : Ω, ‖Δ i j‖ ≤ (1 / 2) * β * C_K * (d i j * Real.exp (-((γ - β) * d i j))) := fun i j => by
    have heq : Δ i j = ((1 : ℂ) / 2) * ((Real.exp (β * (d x i - d x j)) - 1 : ℝ) : ℂ) * P.matK r i j := by
      simp only [Δ, D, Dinv, matB, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, sub_self, mul_zero, Real.exp_zero, Complex.ofReal_zero, zero_mul]
        have hexp : (Real.exp (β * d x i) : ℂ) * (Real.exp (-(β * d x i)) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
        linear_combination ((1 : ℂ) / 2 * (1 + P.matK r i i)) * hexp
      · simp only [hij, ↓reduceIte, zero_add]
        have hexp : (Real.exp (β * d x i) : ℂ) * (((1 : ℂ) / 2) * P.matK r i j) * (Real.exp (-(β * d x j)) : ℂ) =
            ((1 : ℂ) / 2) * ((Real.exp (β * (d x i - d x j)) : ℝ) : ℂ) * P.matK r i j := by
          rw [show β * (d x i - d x j) = β * d x i + -(β * d x j) by ring, Real.exp_add, Complex.ofReal_mul]; ring
        rw [hexp, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [heq, norm_mul, norm_mul, show ‖((1 : ℂ) / 2)‖ = 1 / 2 by simp, Complex.norm_real, Real.norm_eq_abs]
    have hdij : 0 ≤ d i j := le_trans (abs_nonneg _) (hdtri x i j)
    have hlip : |Real.exp (β * (d x i - d x j)) - 1| ≤ β * d i j * Real.exp (β * d i j) := by
      calc |Real.exp (β * (d x i - d x j)) - 1|
          ≤ |β * (d x i - d x j)| * Real.exp |β * (d x i - d x j)| := hexp_lip _
        _ ≤ (β * d i j) * Real.exp (β * d i j) := by
            rw [abs_mul, abs_of_nonneg hβ]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hdtri x i j) hβ)
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hdtri x i j) hβ))
              (Real.exp_pos _).le (mul_nonneg hβ hdij)
    calc (1 / 2) * |Real.exp (β * (d x i - d x j)) - 1| * ‖P.matK r i j‖
        ≤ (1 / 2) * (β * d i j * Real.exp (β * d i j)) * (C_K * Real.exp (-(γ * d i j))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlip (by norm_num)) (hKdec i j) (norm_nonneg _) (by positivity)
      _ = (1 / 2) * β * C_K * (d i j * (Real.exp (β * d i j) * Real.exp (-(γ * d i j)))) := by ring
      _ = (1 / 2) * β * C_K * (d i j * Real.exp (-((γ - β) * d i j))) := by rw [← Real.exp_add]; congr 3; ring
  have hΔ_op : Traces.OpNormLe Δ ((1 / 2) * β * C_K * S_dec) := by
    have hbound : 0 ≤ (1 / 2) * β * C_K * S_dec := by positivity
    have hrow : ∀ i, ∑ j : Ω, ‖Δ i j‖ ≤ (1 / 2) * β * C_K * S_dec := fun i => (Finset.sum_le_sum fun j _ => hΔ_ent i j).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum i) (by positivity))
    have hcol : ∀ j, ∑ i : Ω, ‖Δ i j‖ ≤ (1 / 2) * β * C_K * S_dec := fun j => (Finset.sum_le_sum fun i _ => (hΔ_ent i j).trans_eq (by rw [hdsym i j])).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum j) (by positivity))
    have hs := opNormLe_of_row_col_sum Δ hbound hbound hrow hcol; rwa [Real.sqrt_mul_self hbound] at hs
  have hrew : D * P.matB r * Dinv = P.matB r + Δ := by dsimp only [Δ]; abel
  rw [hrew]; exact Traces.opNormLe_add hBop hΔ_op
/-- Tilted operator-norm entry decay for `B^j`: `‖D_k B D_k⁻¹‖_op ≤ ρ' ⇒ ‖(B^j)_{ik}‖ ≤ (ρ')^j exp(-β d(k, i))`. -/
theorem tilted_matB_pow_entry_le (B : Matrix Ω Ω ℂ) (d : Ω → Ω → ℝ) {β ρ' : ℝ} (hd0 : ∀ x, d x x = 0) (htilt : ∀ x : Ω, Traces.OpNormLe
        (Matrix.diagonal (fun i => (Real.exp (β * d x i) : ℂ)) * B * Matrix.diagonal (fun i => (Real.exp (-(β * d x i)) : ℂ))) ρ') (j : ℕ) (i k : Ω) :
    ‖(B ^ j) i k‖ ≤ ρ' ^ j * Real.exp (-(β * d k i)) := by
  let D : Matrix Ω Ω ℂ := Matrix.diagonal (fun u => (Real.exp (β * d k u) : ℂ))
  let Dinv : Matrix Ω Ω ℂ := Matrix.diagonal (fun u => (Real.exp (-(β * d k u)) : ℂ))
  have hDDinv : D * Dinv = 1 := by
    ext a b; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : a = b
    · subst h; simp only [↓reduceIte, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    · simp only [h, ↓reduceIte]
  have hDinvD : Dinv * D = 1 := by
    ext a b; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : a = b
    · subst h; simp only [↓reduceIte, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    · simp only [h, ↓reduceIte]
  have hpow_conj : ∀ m : ℕ, (D * B * Dinv) ^ m = D * B ^ m * Dinv := by
    intro m; induction m with
    | zero => simp [hDDinv]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      calc D * B ^ m * Dinv * (D * B * Dinv)
          = D * B ^ m * (Dinv * D) * B * Dinv := by simp only [Matrix.mul_assoc]
        _ = D * (B ^ m * B) * Dinv := by rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hop_pow : ∀ m : ℕ, Traces.OpNormLe ((D * B * Dinv) ^ m) (ρ' ^ m) := by
    intro m; induction m with
    | zero => rw [pow_zero, pow_zero]; exact ⟨zero_le_one, fun v => by simp⟩
    | succ m ih => rw [pow_succ, pow_succ]; exact Traces.opNormLe_mul ih (htilt k)
  have hcol := (hop_pow j).2 (Pi.single k (1 : ℂ))
  have hv1 : Traces.vecNorm (Pi.single k (1 : ℂ)) = 1 := by
    unfold Traces.vecNorm Traces.vecNormSq
    rw [Finset.sum_eq_single k (fun a _ hne => by simp [Pi.single_eq_of_ne hne]) (by simp)]; simp
  rw [hv1, mul_one, hpow_conj j] at hcol
  have hent : ‖((D * B ^ j * Dinv) *ᵥ Pi.single k (1 : ℂ)) i‖ ≤ ρ' ^ j := (Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun a => ‖((D * B ^ j * Dinv) *ᵥ Pi.single k (1 : ℂ)) a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans hcol
  have hval : ((D * B ^ j * Dinv) *ᵥ Pi.single k (1 : ℂ)) i = (Real.exp (β * d k i) : ℂ) * (B ^ j) i k := by simp [D, Dinv, hd0, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hent
  calc ‖(B ^ j) i k‖ = Real.exp (-(β * d k i)) * (Real.exp (β * d k i) * ‖(B ^ j) i k‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(β * d k i)) * ρ' ^ j := mul_le_mul_of_nonneg_left hent (Real.exp_pos _).le
    _ = ρ' ^ j * Real.exp (-(β * d k i)) := mul_comm _ _
/-- **Inverse Bounds in `‖·‖_∞` and `B_+` Norms**: under the shifted cap `‖B‖_op ≤ ρ < 1`, `(I - K)` is unconditionally invertible, and splitting `P = (I - K)⁻¹ = P_{m₀} + B^{m₀} P` gives uniform `‖·‖_∞` and `B_+` bounds via `neumann_inv_sub_partial`. -/
theorem matInv_linf_and_BPlus_le (P : ResetParams Ω) (r : Ω → ℂ) {ρ C_head ε_tail R_F : ℝ} (hρ1 : ρ < 1) (hBop : Traces.OpNormLe (P.matB r) ρ) (m₀ : ℕ) (hε : 0 ≤ ε_tail) (hRF : 0 ≤ R_F)
    (hFrow : ∀ i, ∑ j : Ω, P.matF r i j ≤ R_F) (hhead_linf : ∀ j < m₀, ∀ v : Ω → ℂ, ‖((P.matB r) ^ j) *ᵥ v‖ ≤ C_head * ‖v‖) (hhead_BPlus : ∀ j < m₀, ∀ v : Ω → ℂ,
      weightedBPlus (P.matF r) P.t (((P.matB r) ^ j) *ᵥ v) ≤ C_head * weightedBPlus (P.matF r) P.t v) (htail_linf : ∀ v : Ω → ℂ, ‖((P.matB r) ^ m₀ * (1 - P.matK r)⁻¹) *ᵥ v‖ ≤ ε_tail * ‖v‖) :
    IsUnit (1 - P.matK r).det ∧ (∀ v : Ω → ℂ, ‖(1 - P.matK r)⁻¹ *ᵥ v‖ ≤ ((1 / 2) * (m₀ : ℝ) * C_head + ε_tail) * ‖v‖) ∧ (∀ v : Ω → ℂ, weightedBPlus (P.matF r) P.t ((1 - P.matK r)⁻¹ *ᵥ v) ≤
      ((1 / 2) * (m₀ : ℝ) * C_head + (Real.sqrt R_F / Real.sqrt P.t + 1) * ε_tail) * weightedBPlus (P.matF r) P.t v) := by
  have hunit : IsUnit (1 - P.matK r).det := by
    apply isUnit_det_of_mulVec_injective; intro v hv
    have h2B : (2 : ℂ) • (1 - P.matB r) = 1 - P.matK r := by
      ext a b; simp only [matB, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : a = b
      · subst h; simp; ring
      · simp [h]
    have hBv : P.matB r *ᵥ v = v := by
      have h1 : ((2 : ℂ) • (1 - P.matB r)) *ᵥ v = 0 := by rw [h2B]; exact hv
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec] at h1
      exact (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))).symm
    have hnorm := hBop.2 v; rw [hBv] at hnorm
    have hsq0 : Traces.vecNormSq v = 0 := by rw [← Traces.vecNorm_sq, show Traces.vecNorm v = 0 by nlinarith [Traces.vecNorm_nonneg v]]; norm_num
    funext i; exact norm_eq_zero.1 (sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsq0 i (Finset.mem_univ i)))
  have hPinv : (1 - P.matK r) * (1 - P.matK r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hsplit : (1 - P.matK r)⁻¹ = Replay.neumannPartial (P.matB r) m₀ + (P.matB r) ^ m₀ * (1 - P.matK r)⁻¹ := by
    have hrem := Replay.neumann_inv_sub_partial (P.matK r) (1 - P.matK r)⁻¹ hPinv m₀
    change (1 - P.matK r)⁻¹ - Replay.neumannPartial (P.matB r) m₀ = (P.matB r) ^ m₀ * (1 - P.matK r)⁻¹ at hrem; exact eq_add_of_sub_eq' hrem
  have hsum_linf : ∀ (k : ℕ) (v : Ω → ℂ), k ≤ m₀ → ‖(∑ j ∈ Finset.range k, (P.matB r) ^ j) *ᵥ v‖ ≤ (k : ℝ) * C_head * ‖v‖ := by
    intro k v; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [Finset.sum_range_succ, Matrix.add_mulVec, Nat.cast_succ]
      calc ‖(∑ j ∈ Finset.range k, (P.matB r) ^ j) *ᵥ v + ((P.matB r) ^ k) *ᵥ v‖
          ≤ (k : ℝ) * C_head * ‖v‖ + C_head * ‖v‖ := (norm_add_le _ _).trans (add_le_add (ih (by omega)) (hhead_linf k (by omega) v))
        _ = ((k : ℝ) + 1) * C_head * ‖v‖ := by ring
  have hsum_BP : ∀ (k : ℕ) (v : Ω → ℂ), k ≤ m₀ → weightedBPlus (P.matF r) P.t ((∑ j ∈ Finset.range k, (P.matB r) ^ j) *ᵥ v) ≤ (k : ℝ) * C_head * weightedBPlus (P.matF r) P.t v := by
    intro k v; induction k with
    | zero =>
      intro _; simp only [Finset.range_zero, Finset.sum_empty, Matrix.zero_mulVec, Nat.cast_zero, zero_mul]
      have h0 : weightedBPlus (P.matF r) P.t 0 = 0 := le_antisymm ((weightedBPlus_le_mul_norm (P.matF_nonneg r) hFrow hRF 0).trans (by simp)) (weightedBPlus_nonneg _ _ _)
      rw [h0]
    | succ k ih =>
      intro hk; rw [Finset.sum_range_succ, Matrix.add_mulVec, Nat.cast_succ]
      calc weightedBPlus (P.matF r) P.t ((∑ j ∈ Finset.range k, (P.matB r) ^ j) *ᵥ v + ((P.matB r) ^ k) *ᵥ v)
          ≤ (k : ℝ) * C_head * weightedBPlus (P.matF r) P.t v + C_head * weightedBPlus (P.matF r) P.t v :=
            (weightedBPlus_add_le (P.matF_nonneg r) _ _).trans (add_le_add (ih (by omega)) (hhead_BPlus k (by omega) v))
        _ = ((k : ℝ) + 1) * C_head * weightedBPlus (P.matF r) P.t v := by ring
  refine ⟨hunit, fun v => ?_, fun v => ?_⟩
  · rw [hsplit, Matrix.add_mulVec]
    have h1 : ‖Replay.neumannPartial (P.matB r) m₀ *ᵥ v‖ ≤ (1 / 2) * (m₀ : ℝ) * C_head * ‖v‖ := by
      unfold Replay.neumannPartial; rw [Matrix.smul_mulVec, norm_smul, show ‖((1 : ℂ) / 2)‖ = 1 / 2 by simp]
      linarith [mul_le_mul_of_nonneg_left (hsum_linf m₀ v le_rfl) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_add_le (Replay.neumannPartial (P.matB r) m₀ *ᵥ v) (((P.matB r) ^ m₀ * (1 - P.matK r)⁻¹) *ᵥ v), htail_linf v]
  · rw [hsplit, Matrix.add_mulVec]
    have h1 : weightedBPlus (P.matF r) P.t (Replay.neumannPartial (P.matB r) m₀ *ᵥ v) ≤ (1 / 2) * (m₀ : ℝ) * C_head * weightedBPlus (P.matF r) P.t v := by
      unfold Replay.neumannPartial; rw [Matrix.smul_mulVec, weightedBPlus_smul, show ‖((1 : ℂ) / 2)‖ = 1 / 2 by simp]
      linarith [mul_le_mul_of_nonneg_left (hsum_BP m₀ v le_rfl) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h2 : weightedBPlus (P.matF r) P.t (((P.matB r) ^ m₀ * (1 - P.matK r)⁻¹) *ᵥ v) ≤ (Real.sqrt R_F / Real.sqrt P.t + 1) * ε_tail * weightedBPlus (P.matF r) P.t v := by
      have ha := weightedBPlus_le_mul_norm (F := P.matF r) (t := P.t) (P.matF_nonneg r) hFrow hRF
        (((P.matB r) ^ m₀ * (1 - P.matK r)⁻¹) *ᵥ v)
      have hb := mul_le_mul_of_nonneg_left (htail_linf v) (add_nonneg (Real.sqrt_nonneg R_F) (Real.sqrt_nonneg P.t)); have hst : 0 < Real.sqrt P.t := Real.sqrt_pos.2 P.ht
      have hrew : (Real.sqrt R_F + Real.sqrt P.t) * (ε_tail * ‖v‖) = (Real.sqrt R_F / Real.sqrt P.t + 1) * ε_tail * (Real.sqrt P.t * ‖v‖) := by field_simp [hst.ne']
      have hc := mul_le_mul_of_nonneg_left (sqrt_t_norm_le_weightedBPlus (P.matF r) P.t v)
        (show 0 ≤ (Real.sqrt R_F / Real.sqrt P.t + 1) * ε_tail by positivity)
      linarith
    linarith [weightedBPlus_add_le (P.matF_nonneg r) (t := P.t)
      (Replay.neumannPartial (P.matB r) m₀ *ᵥ v) (((P.matB r) ^ m₀ * (1 - P.matK r)⁻¹) *ᵥ v)]

/-! ### 2C. Resolvent Perturbation, Remainder `T(z)`, Exact Fréchet Derivative & Banach Contraction -/
lemma resolvent_diff_left_right (P : ResetParams Ω) (r z : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) (hrz : ∀ i, 0 < ((r + z) i).im) :
    P.matG (r + z) - P.matG r = (P.t : ℂ) • (P.matG r * Matrix.diagonal z * P.matG (r + z)) ∧ P.matG (r + z) - P.matG r = (P.t : ℂ) • (P.matG (r + z) * Matrix.diagonal z * P.matG r) := by
  have hHdiff : P.matH r - P.matH (r + z) = (P.t : ℂ) • Matrix.diagonal z := by
    ext i j; simp only [matH, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]
  constructor
  · calc P.matG (r + z) - P.matG r
        = P.matG r * (P.matH r * P.matG (r + z)) - P.matG r * (P.matH (r + z) * P.matG (r + z)) := by
          rw [← Matrix.mul_assoc, P.matG_mul_matH r hr, Matrix.one_mul, P.matH_mul_matG (r + z) hrz, Matrix.mul_one]
      _ = P.matG r * ((P.matH r - P.matH (r + z)) * P.matG (r + z)) := by simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = (P.t : ℂ) • (P.matG r * Matrix.diagonal z * P.matG (r + z)) := by rw [hHdiff, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · calc P.matG (r + z) - P.matG r
        = (P.matG (r + z) * P.matH r) * P.matG r - (P.matG (r + z) * P.matH (r + z)) * P.matG r := by
          rw [Matrix.mul_assoc, P.matH_mul_matG r hr, Matrix.mul_one, P.matG_mul_matH (r + z) hrz, Matrix.one_mul]
      _ = P.matG (r + z) * (P.matH r - P.matH (r + z)) * P.matG r := by simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = (P.t : ℂ) • (P.matG (r + z) * Matrix.diagonal z * P.matG r) := by rw [hHdiff, Matrix.mul_smul, Matrix.smul_mul]
/-- **Resolvent Perturbation Estimate**: `√t ‖(G' - G)_{i, ·}‖_2`, `‖(G' - G)_{ij}‖`, and `√t ‖G'_{i, ·}‖_2` bounds. -/
theorem matG_diff_l2_and_max_le (P : ResetParams Ω) (r z : Ω → ℂ) {c_r A_min M_G : ℝ} (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hr : ∀ i, c_r ≤ (r i).im) (hz : ‖z‖ ≤ c_r / 2)
    (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖) (hGdiag : ∀ i, ‖P.matG r i i‖ ≤ M_G) :
    let C_row : ℝ := max (1 / A_min) M_G
    let C_G : ℝ := Real.sqrt (M_G / c_r)
    (∀ i, Real.sqrt P.t * Traces.vecNorm (fun j => P.matG (r + z) i j - P.matG r i j) ≤ (2 / c_r) * C_row * weightedBPlus (P.matF r) P.t z) ∧ (∀ i j, ‖P.matG (r + z) i j - P.matG r i j‖ ≤
      2 * C_G * C_row * weightedBPlus (P.matF r) P.t z) ∧ (∀ i, Real.sqrt P.t * Traces.vecNorm (fun j => P.matG (r + z) i j) ≤ 2 * C_G) := by
  intro C_row C_G; have ht0 : 0 < P.t := P.ht; have hrpos : ∀ i, 0 < (r i).im := fun i => lt_of_lt_of_le hcr (hr i)
  have hrz : ∀ i, c_r / 2 ≤ ((r + z) i).im := fun i => by simp only [Pi.add_apply, Complex.add_im]; linarith [hr i, (abs_le.1 (Complex.abs_im_le_norm (z i))).1, norm_le_pi_norm z i]
  have hrz_pos : ∀ i, 0 < ((r + z) i).im := fun i => by linarith [hrz i]
  have hG'_op : Traces.OpNormLe (P.matG (r + z)) (P.t * (c_r / 2))⁻¹ := P.matG_opNormLe (r + z) (by linarith) hrz
  have hCR_nn : 0 ≤ C_row := le_trans (by positivity) (le_max_left _ _)
  have hGz : ∀ i, Real.sqrt P.t * Traces.vecNorm (fun k => P.matG r i k * z k) ≤ C_row * weightedBPlus (P.matF r) P.t z := by
    intro i
    have hsplit : P.t * Traces.vecNormSq (fun k => P.matG r i k * z k) ≤ (1 / A_min) ^ 2 * (∑ k : Ω, P.matF r i k * ‖z k‖ ^ 2) + M_G ^ 2 * (P.t * ‖z‖ ^ 2) := by
      unfold Traces.vecNormSq; rw [Finset.mul_sum]
      have hpt : ∀ k : Ω, P.t * ‖P.matG r i k * z k‖ ^ 2 ≤ (1 / A_min) ^ 2 * (P.matF r i k * ‖z k‖ ^ 2) + if k = i then M_G ^ 2 * (P.t * ‖z‖ ^ 2) else 0 := fun k => by
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte, norm_mul, mul_pow]
          have hG2 := sq_le_sq' (by linarith [norm_nonneg (P.matG r k k)]) (hGdiag k)
          have hz2 := sq_le_sq' (by linarith [norm_nonneg (z k), norm_nonneg z]) (norm_le_pi_norm z k)
          have h1 : P.t * (‖P.matG r k k‖ ^ 2 * ‖z k‖ ^ 2) ≤ M_G ^ 2 * (P.t * ‖z‖ ^ 2) := by have := mul_le_mul hG2 hz2 (sq_nonneg _) (sq_nonneg M_G); nlinarith [P.ht]
          linarith [mul_nonneg (sq_nonneg (1 / A_min)) (mul_nonneg (P.matF_nonneg r k k) (sq_nonneg ‖z k‖))]
        · have hik : i ≠ k := Ne.symm hki; simp only [hki, ↓reduceIte, add_zero, matF, matK, hik, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht, mul_pow]
          have hdiv : (1 : ℝ) ≤ (1 / A_min) ^ 2 * (‖P.siteA r i‖ * ‖P.siteA r k‖) := by
            rw [div_pow, one_pow, one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hAmin)]; nlinarith [hA_lo i, hA_lo k]
          linarith [mul_le_mul_of_nonneg_right hdiv (mul_nonneg P.ht.le (mul_nonneg (sq_nonneg ‖P.matG r i k‖) (sq_nonneg ‖z k‖)))]
      calc ∑ k : Ω, P.t * ‖P.matG r i k * z k‖ ^ 2
          ≤ ∑ k : Ω, ((1 / A_min) ^ 2 * (P.matF r i k * ‖z k‖ ^ 2) + if k = i then M_G ^ 2 * (P.t * ‖z‖ ^ 2) else 0) := Finset.sum_le_sum fun k _ => hpt k
        _ = (1 / A_min) ^ 2 * (∑ k : Ω, P.matF r i k * ‖z k‖ ^ 2) + M_G ^ 2 * (P.t * ‖z‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsq1 : (1 / A_min) ^ 2 ≤ C_row ^ 2 := sq_le_sq' (by linarith [le_max_left (1 / A_min) M_G, (by positivity : 0 ≤ 1 / A_min)]) (le_max_left _ _)
    have hsq2 : M_G ^ 2 ≤ C_row ^ 2 := sq_le_sq' (by linarith [le_max_right (1 / A_min) M_G]) (le_max_right _ _)
    have h1 : (∑ k : Ω, P.matF r i k * ‖z k‖ ^ 2) + P.t * ‖z‖ ^ 2 ≤ (weightedBPlus (P.matF r) P.t z) ^ 2 := by
      unfold weightedBPlus; have ha := le_finSupNN (fun u : Ω => Real.sqrt (∑ j : Ω, P.matF r u j * ‖z j‖ ^ 2)) i
      have hsqa := sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ k : Ω, P.matF r i k * ‖z k‖ ^ 2), finSupNN_nonneg (fun u : Ω => Real.sqrt (∑ j : Ω, P.matF r u j * ‖z j‖ ^ 2))]) ha
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_nonneg (P.matF_nonneg r i _) (sq_nonneg _))] at hsqa
      have hst : (Real.sqrt P.t * ‖z‖) ^ 2 = P.t * ‖z‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt P.ht.le]
      nlinarith [finSupNN_nonneg (fun u : Ω => Real.sqrt (∑ j : Ω, P.matF r u j * ‖z j‖ ^ 2)), mul_nonneg (Real.sqrt_nonneg P.t) (norm_nonneg z)]
    have hnnF : 0 ≤ ∑ k : Ω, P.matF r i k * ‖z k‖ ^ 2 := Finset.sum_nonneg fun _ _ => mul_nonneg (P.matF_nonneg r i _) (sq_nonneg _)
    have hsum_le : P.t * Traces.vecNormSq (fun k => P.matG r i k * z k) ≤ (C_row * weightedBPlus (P.matF r) P.t z) ^ 2 :=
      calc P.t * Traces.vecNormSq (fun k => P.matG r i k * z k)
          ≤ C_row ^ 2 * (∑ k : Ω, P.matF r i k * ‖z k‖ ^ 2) + C_row ^ 2 * (P.t * ‖z‖ ^ 2) :=
            hsplit.trans (add_le_add (mul_le_mul_of_nonneg_right hsq1 hnnF) (mul_le_mul_of_nonneg_right hsq2 (by positivity)))
        _ = C_row ^ 2 * ((∑ k : Ω, P.matF r i k * ‖z k‖ ^ 2) + P.t * ‖z‖ ^ 2) := by ring
        _ ≤ C_row ^ 2 * (weightedBPlus (P.matF r) P.t z) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (C_row * weightedBPlus (P.matF r) P.t z) ^ 2 := by ring
    rw [Traces.vecNorm, ← Real.sqrt_mul P.ht.le]
    exact (Real.sqrt_le_sqrt hsum_le).trans (by rw [Real.sqrt_sq (mul_nonneg hCR_nn (weightedBPlus_nonneg _ _ _))])
  have hdiff := P.resolvent_diff_left_right r z hrpos hrz_pos
  have hl2 : ∀ i, Real.sqrt P.t * Traces.vecNorm (fun j => P.matG (r + z) i j - P.matG r i j) ≤ (2 / c_r) * C_row * weightedBPlus (P.matF r) P.t z := fun i => by
    have hvec : (fun j => P.matG (r + z) i j - P.matG r i j) = (P.t : ℂ) • (P.matG (r + z) *ᵥ (fun k => P.matG r i k * z k)) := by
      funext j; have h1 := congrFun (congrFun hdiff.1 i) j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Matrix.mulVec, dotProduct] at h1 ⊢
      rw [h1, Matrix.mul_apply]; congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, P.matG_sym (r + z) hrz_pos j k]; ring
    rw [hvec, Traces.vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
    calc Real.sqrt P.t * (P.t * Traces.vecNorm (P.matG (r + z) *ᵥ fun k => P.matG r i k * z k))
        ≤ Real.sqrt P.t * (P.t * ((P.t * (c_r / 2))⁻¹ * Traces.vecNorm (fun k => P.matG r i k * z k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG'_op.2 _) P.ht.le) (Real.sqrt_nonneg _)
      _ = (2 / c_r) * (Real.sqrt P.t * Traces.vecNorm (fun k => P.matG r i k * z k)) := by field_simp [ht0.ne', hcr.ne']
      _ ≤ (2 / c_r) * (C_row * weightedBPlus (P.matF r) P.t z) := mul_le_mul_of_nonneg_left (hGz i) (by positivity)
      _ = (2 / c_r) * C_row * weightedBPlus (P.matF r) P.t z := by ring
  have hG'_col : ∀ j, Real.sqrt P.t * Traces.vecNorm (fun k => P.matG (r + z) k j) ≤ 2 * C_G := fun j => by
    have hG_col : Real.sqrt P.t * Traces.vecNorm (fun k => P.matG r k j) ≤ C_G := by
      have h2 : (fun k => P.matG r k j) = (fun k => P.matG r j k) := funext fun k => P.matG_sym r hrpos j k
      rw [h2]; exact (P.matG_row_l2_le r hcr hr j).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hGdiag j) hcr.le))
    have hcol_diff : (fun k => P.matG (r + z) k j - P.matG r k j) = (P.t : ℂ) • (P.matG (r + z) *ᵥ (fun l => z l * P.matG r l j)) := by
      funext k; have h1 := congrFun (congrFun hdiff.2 k) j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Matrix.mulVec, dotProduct] at h1 ⊢
      rw [h1, Matrix.mul_apply]; congr 1
      refine Finset.sum_congr rfl fun l _ => by rw [Matrix.mul_diagonal]; ring
    have hdz : Traces.vecNorm (fun l => z l * P.matG r l j) ≤ ‖z‖ * Traces.vecNorm (fun l => P.matG r l j) := by
      rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => by
        rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [norm_nonneg (z l), norm_nonneg z]) (norm_le_pi_norm z l)) (sq_nonneg _)
    have htri := Traces.vecNorm_add_le (fun k => P.matG r k j) (fun k => P.matG (r + z) k j - P.matG r k j)
    have hsum_eq : (fun k => P.matG r k j) + (fun k => P.matG (r + z) k j - P.matG r k j) = fun k => P.matG (r + z) k j := funext fun _ => by simp
    rw [hsum_eq, hcol_diff, Traces.vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht] at htri
    have hstep : P.t * Traces.vecNorm (P.matG (r + z) *ᵥ fun l => z l * P.matG r l j) ≤ Traces.vecNorm (fun l => P.matG r l j) := by
      calc P.t * Traces.vecNorm (P.matG (r + z) *ᵥ fun l => z l * P.matG r l j)
          ≤ P.t * ((P.t * (c_r / 2))⁻¹ * (‖z‖ * Traces.vecNorm (fun l => P.matG r l j))) :=
            mul_le_mul_of_nonneg_left ((hG'_op.2 _).trans (mul_le_mul_of_nonneg_left hdz (by positivity))) P.ht.le
        _ = (2 * ‖z‖ / c_r) * Traces.vecNorm (fun l => P.matG r l j) := by field_simp [ht0.ne', hcr.ne']
        _ ≤ 1 * Traces.vecNorm (fun l => P.matG r l j) := mul_le_mul_of_nonneg_right ((div_le_one hcr).2 (by linarith)) (Traces.vecNorm_nonneg _)
        _ = Traces.vecNorm (fun l => P.matG r l j) := one_mul _
    calc Real.sqrt P.t * Traces.vecNorm (fun k => P.matG (r + z) k j)
        ≤ Real.sqrt P.t * (2 * Traces.vecNorm (fun k => P.matG r k j)) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt P.t * Traces.vecNorm (fun k => P.matG r k j)) := by ring
      _ ≤ 2 * C_G := mul_le_mul_of_nonneg_left hG_col (by norm_num)
  refine ⟨hl2, fun i j => ?_, fun i => by
    simpa only [show (fun j => P.matG (r + z) i j) = fun j => P.matG (r + z) j i from
      funext fun j => (P.matG_sym (r + z) hrz_pos i j).symm] using hG'_col i⟩
  have hent := congrFun (congrFun hdiff.1 i) j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hent
  have hinner : P.matG (r + z) i j - P.matG r i j = (P.t : ℂ) * Traces.cInner (fun k => star (P.matG r i k * z k)) (fun k => P.matG (r + z) k j) := by
    rw [hent, Matrix.mul_apply]; unfold Traces.cInner; congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]; simp [mul_assoc]
  have hstar_norm : Traces.vecNorm (fun k => star (P.matG r i k * z k)) = Traces.vecNorm (fun k => P.matG r i k * z k) := by
    unfold Traces.vecNorm Traces.vecNormSq; congr 1; exact Finset.sum_congr rfl fun k _ => by simp
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
  calc P.t * ‖Traces.cInner (fun k => star (P.matG r i k * z k)) (fun k => P.matG (r + z) k j)‖
      ≤ P.t * (Traces.vecNorm (fun k => P.matG r i k * z k) * Traces.vecNorm (fun k => P.matG (r + z) k j)) := by
        rw [← hstar_norm]; exact mul_le_mul_of_nonneg_left (Traces.norm_cInner_le _ _) P.ht.le
    _ = (Real.sqrt P.t * Traces.vecNorm (fun k => P.matG r i k * z k)) * (Real.sqrt P.t * Traces.vecNorm (fun k => P.matG (r + z) k j)) := by
        conv_lhs => rw [← Real.mul_self_sqrt P.ht.le]
        ring
    _ ≤ (C_row * weightedBPlus (P.matF r) P.t z) * (2 * C_G) := mul_le_mul (hGz i) (hG'_col j) (mul_nonneg (Real.sqrt_nonneg _) (Traces.vecNorm_nonneg _))
          (mul_nonneg hCR_nn (weightedBPlus_nonneg _ _ _))
    _ = 2 * C_G * C_row * weightedBPlus (P.matF r) P.t z := by ring
/-- Exact nonlinear reset remainder `T(z) = U(r + z) - U(r) + (I - K) D_A⁻¹ z`. -/
def resetT (P : ResetParams Ω) (r z : Ω → ℂ) : Ω → ℂ := P.siteU (r + z) - P.siteU r + (1 - P.matK r) *ᵥ (fun j => z j / P.siteA r j)
lemma resetT_zero (P : ResetParams Ω) (r : Ω → ℂ) : P.resetT r 0 = 0 := by
  unfold resetT; rw [add_zero, sub_self, zero_add, show (fun j : Ω => (0 : Ω → ℂ) j / P.siteA r j) = 0 from funext fun _ => zero_div _, Matrix.mulVec_zero]
/-- Linear part of `dU` at `r`. -/
def dULinear (P : ResetParams Ω) (r : Ω → ℂ) : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) where
  toFun h := (-1 + P.matK r) *ᵥ (fun j => h j / P.siteA r j) +
    fun i => if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * h i else 0
  map_add' x y := by
    funext i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, add_div, mul_add, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c x := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.mulVec, dotProduct, mul_div_assoc]
    have hs : ∑ j : Ω, (-1 + P.matK r) i j * (c * (x j / P.siteA r j)) = c * ∑ j : Ω, (-1 + P.matK r) i j * (x j / P.siteA r j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; split_ifs <;> ring
/-- Exact algebraic decomposition of `U(r + z) - U(r) - dU_r(z)` reusing `coupled_diag_deriv_eq` & `aux_diag_deriv_eq`. -/
lemma resetT_quad_exact (P : ResetParams Ω) (r z : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) (hrz : ∀ i, 0 < ((r + z) i).im) (hA : ∀ i, P.siteA r i ≠ 0) (i : Ω) :
    P.siteU (r + z) i - P.siteU r i - P.dULinear r z i = P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z * (P.matG (r + z) - P.matG r)) i i) + if P.isCoupled i then
        (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i * (P.matG (r + z) i i - P.matG r i i) - (P.t : ℂ) * (z i) ^ 2 * P.matG (r + z) i i else 0 := by
  have hGdiff := (P.resolvent_diff_left_right r z hr hrz).1
  have hG_split : P.matG (r + z) i i - P.matG r i i = (P.t : ℂ) * (∑ j : Ω, (P.matG r i j) ^ 2 * z j) + (P.t : ℂ) * (P.matG r * Matrix.diagonal z * (P.matG (r + z) - P.matG r)) i i := by
    have h1 := congrFun (congrFun hGdiff i) i
    have hsplit_mat : P.matG r * Matrix.diagonal z * P.matG (r + z) = P.matG r * Matrix.diagonal z * P.matG r + P.matG r * Matrix.diagonal z * (P.matG (r + z) - P.matG r) := by
      simp [Matrix.mul_sub]
    rw [hsplit_mat] at h1; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h1; rw [h1, mul_add]; congr 2
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, P.matG_sym r hr i j]; ring
  have hKsum : ((-1 + P.matK r) *ᵥ (fun j => z j / P.siteA r j)) i = ((P.matK r i i - 1) / P.siteA r i) * z i +
        P.siteA r i * ((P.t : ℂ) * ∑ j : Ω, if j = i then 0 else (P.matG r i j) ^ 2 * z j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply]
    have hpt : ∀ j : Ω, (-(if i = j then (1 : ℂ) else 0) + P.matK r i j) * (z j / P.siteA r j) = (if j = i then ((P.matK r i i - 1) / P.siteA r i) * z i else 0) +
        P.siteA r i * ((P.t : ℂ) * if j = i then 0 else (P.matG r i j) ^ 2 * z j) := fun j => by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, mul_zero, add_zero]; ring
      · have hij : i ≠ j := Ne.symm hji; have hAj := hA j; simp only [hji, hij, ↓reduceIte, neg_zero, zero_add, matK]; field_simp [hAj]
    simp_rw [hpt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_split : ∑ j : Ω, (P.matG r i j) ^ 2 * z j = (P.matG r i i) ^ 2 * z i + ∑ j : Ω, if j = i then 0 else (P.matG r i j) ^ 2 * z j := by
    have hpt : ∀ j : Ω, (P.matG r i j) ^ 2 * z j = (if j = i then (P.matG r i i) ^ 2 * z i else 0) + if j = i then 0 else (P.matG r i j) ^ 2 * z j := fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only [dULinear, LinearMap.coe_mk, AddHom.coe_mk]; rw [Pi.add_apply, hKsum]
  by_cases hc : P.isCoupled i
  · have hA_add : P.siteA (r + z) i = P.siteA r i + (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i - (P.t : ℂ) * (z i) ^ 2 := by
      simp [siteA, Replay.A_coupled, hc, Pi.add_apply]; ring
    have hAi : Replay.A_coupled (P.a i) P.t (r i) ≠ 0 := by simpa [siteA, hc] using hA i
    have hcd := Replay.coupled_diag_deriv_eq (P.a i) P.t (r i) (P.matG r i i) hAi
    have hKii : P.matK r i i = (P.t : ℂ) * (Replay.U_coupled (P.a i) P.t (r i) (P.matG r i i)) ^ 2 := by simp [matK, siteWdiag, siteU, hc]
    have hU_diff : P.siteU (r + z) i - P.siteU r i = P.siteA r i * (P.matG (r + z) i i - P.matG r i i) + ((2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * P.matG r i i - 1) * z i +
        (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i * (P.matG (r + z) i i - P.matG r i i) - (P.t : ℂ) * (z i) ^ 2 * P.matG (r + z) i i := by
      have h1 : P.siteU (r + z) i = P.siteA (r + z) i * P.matG (r + z) i i - (r i + z i) := by simp [siteU, siteA, Replay.U_coupled, hc, Pi.add_apply]
      have h2 : P.siteU r i = P.siteA r i * P.matG r i i - r i := by simp [siteU, siteA, Replay.U_coupled, hc]
      rw [h1, h2, hA_add]; ring
    rw [hU_diff, hG_split, hsum_split]; simp only [hc, ↓reduceIte, siteA, siteU] at hcd ⊢; rw [hKii]
    have hdiag_match : (Replay.A_coupled (P.a i) P.t (r i) * ((P.t : ℂ) * (P.matG r i i) ^ 2) + (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * P.matG r i i - 1) =
        (((P.t : ℂ) * (Replay.U_coupled (P.a i) P.t (r i) (P.matG r i i)) ^ 2 - 1) / Replay.A_coupled (P.a i) P.t (r i) +
          2 * (P.a i : ℂ) * Replay.U_coupled (P.a i) P.t (r i) (P.matG r i i) / Replay.A_coupled (P.a i) P.t (r i)) := by
      rw [show Replay.A_coupled (P.a i) P.t (r i) * ((P.t : ℂ) * (P.matG r i i) ^ 2) + (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * P.matG r i i - 1 =
          (P.t : ℂ) * Replay.A_coupled (P.a i) P.t (r i) * (P.matG r i i) ^ 2 + (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * P.matG r i i - 1 by ring, hcd]; ring
    linear_combination z i * hdiag_match
  · have hℓne : (P.ℓ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (P.hℓ_pos i).ne'; have had := Replay.aux_diag_deriv_eq (P.ℓ i) P.t (P.matG r i i) hℓne
    have hKii : P.matK r i i = (P.t : ℂ) * ((P.ℓ i : ℂ) * P.matG r i i) ^ 2 := by simp [matK, siteWdiag, hc]
    have hU_diff : P.siteU (r + z) i - P.siteU r i = (P.ℓ i : ℂ) * (P.matG (r + z) i i - P.matG r i i) - z i / (P.ℓ i : ℂ) := by simp [siteU, Replay.U_aux, hc, Pi.add_apply]; ring
    rw [hU_diff, hG_split, hsum_split]; simp only [siteA, ite_eq_right hc, add_zero]; rw [hKii]; linear_combination z i * had
private lemma vecNorm_mul_le {ι : Type*} [Fintype ι] (v u : ι → ℂ) : Traces.vecNorm (fun j => v j * u j) ≤ ‖u‖ * Traces.vecNorm v := by
  rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_; unfold Traces.vecNormSq; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [norm_mul, mul_pow, mul_comm (‖u‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (u j), norm_nonneg u]) (norm_le_pi_norm u j)) (sq_nonneg _)
private lemma vecNorm_star_mul_le {ι : Type*} [Fintype ι] (v u : ι → ℂ) : Traces.vecNorm (fun j => star (v j * u j)) ≤ ‖u‖ * Traces.vecNorm v := by
  have h : Traces.vecNorm (fun j => star (v j * u j)) = Traces.vecNorm (fun j => v j * u j) := by
    unfold Traces.vecNorm Traces.vecNormSq; congr 1; exact Finset.sum_congr rfl fun j _ => by simp
  rw [h]; exact vecNorm_mul_le v u
private lemma resetT_eq_dU_add_lin (P : ResetParams Ω) (r z : Ω → ℂ) (i : Ω) : P.resetT r z i = (P.siteU (r + z) i - P.siteU r i - P.dULinear r z i) +
      if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z i else 0 := by
  simp only [resetT, dULinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
  have hm : ((1 - P.matK r) *ᵥ fun j => z j / P.siteA r j) i = -((-1 + P.matK r) *ᵥ fun j => z j / P.siteA r j) i := by
    have : (1 - P.matK r) = -(-1 + P.matK r) := by ext a b; simp; ring
    rw [this, Matrix.neg_mulVec, Pi.neg_apply]
  rw [hm]; ring
private lemma resetT_linU_bound (P : ResetParams Ω) (r : Ω → ℂ) {A_min M_a : ℝ} (hAmin : 0 < A_min) (hMa : 0 ≤ M_a) (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖) (ha_hi : ∀ i, |P.a i| ≤ M_a)
    (z : Ω → ℂ) (i : Ω) : ‖if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z i else 0‖ ≤ (2 * M_a / A_min) * ‖P.siteU r‖ * ‖z i‖ := by
  by_cases hc : P.isCoupled i
  · simp only [hc, ↓reduceIte, norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 2 * |P.a i| * ‖P.siteU r i‖ / ‖P.siteA r i‖ ≤ (2 * M_a / A_min) * ‖P.siteU r‖ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (lt_of_lt_of_le hAmin (hA_lo i)) hAmin]
      have hnum : 2 * |P.a i| * ‖P.siteU r i‖ ≤ 2 * M_a * ‖P.siteU r‖ := mul_le_mul (by linarith [ha_hi i]) (norm_le_pi_norm (P.siteU r) i) (norm_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hnum hAmin.le).trans
        (mul_le_mul_of_nonneg_left (hA_lo i) (mul_nonneg (by positivity) (norm_nonneg _)))
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · rw [ite_eq_right hc, norm_zero]; positivity
private lemma resetT_quad_cs (P : ResetParams Ω) (r : Ω → ℂ) {c_r M_G : ℝ} (hcr : 0 < c_r) (hr : ∀ i, c_r ≤ (r i).im) (hGdiag : ∀ i, ‖P.matG r i i‖ ≤ M_G)
    (i : Ω) (u : Ω → ℂ) (V : Matrix Ω Ω ℂ) (hVsym : ∀ j, V j i = V i j) : P.t * ‖(P.matG r * Matrix.diagonal u * V) i i‖ ≤
      ‖u‖ * Real.sqrt (M_G / c_r) * (Real.sqrt P.t * Traces.vecNorm (fun j => V i j)) := by
  have hinner : (P.matG r * Matrix.diagonal u * V) i i = Traces.cInner (fun j => star (P.matG r i j * u j)) (fun j => V i j) := by
    rw [Matrix.mul_apply]; unfold Traces.cInner
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_diagonal, hVsym j]; simp [mul_assoc]
  have hGr : Real.sqrt P.t * Traces.vecNorm (fun j => P.matG r i j) ≤ Real.sqrt (M_G / c_r) :=
    (P.matG_row_l2_le r hcr hr i).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hGdiag i) hcr.le))
  rw [hinner]
  calc P.t * ‖Traces.cInner _ _‖
      ≤ P.t * ((‖u‖ * Traces.vecNorm (fun j => P.matG r i j)) * Traces.vecNorm (fun j => V i j)) := mul_le_mul_of_nonneg_left ((Traces.norm_cInner_le _ _).trans
          (mul_le_mul_of_nonneg_right (vecNorm_star_mul_le _ u) (Traces.vecNorm_nonneg _))) P.ht.le
    _ = ‖u‖ * ((Real.sqrt P.t * Traces.vecNorm (fun j => P.matG r i j)) * (Real.sqrt P.t * Traces.vecNorm (fun j => V i j))) := by
        conv_lhs => rw [← Real.mul_self_sqrt P.ht.le]
        ring
    _ ≤ ‖u‖ * (Real.sqrt (M_G / c_r) * (Real.sqrt P.t * Traces.vecNorm (fun j => V i j))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGr (mul_nonneg (Real.sqrt_nonneg _) (Traces.vecNorm_nonneg _))) (norm_nonneg _)
    _ = ‖u‖ * Real.sqrt (M_G / c_r) * (Real.sqrt P.t * Traces.vecNorm (fun j => V i j)) := by ring
private lemma resetT_lipschitz_aux (P : ResetParams Ω) (r : Ω → ℂ) {c_r A_min M_G M_A M_a M_r R_F b : ℝ} (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A)
    (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hRF : 0 ≤ R_F) (hb0 : 0 ≤ b) (hbc : b ≤ c_r / 2) (hr : ∀ i, c_r ≤ (r i).im) (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖)
    (hA_hi : ∀ i, ‖P.siteA r i‖ ≤ M_A) (hGdiag : ∀ i, ‖P.matG r i i‖ ≤ M_G) (ha_hi : ∀ i, |P.a i| ≤ M_a) (hr_hi : ∀ i, ‖r i‖ ≤ M_r) (hFrow : ∀ i, ∑ j : Ω, P.matF r i j ≤ R_F)
    (z₁ z₂ : Ω → ℂ) (hz₁ : ‖z₁‖ ≤ b) (hz₂ : ‖z₂‖ ≤ b) :
    let C_row : ℝ := max (1 / A_min) M_G
    let C_G : ℝ := Real.sqrt (M_G / c_r)
    let C_BP : ℝ := Real.sqrt R_F + Real.sqrt P.t
    let M_a2 : ℝ := 2 * M_a + 2 * P.t * M_r
    let M_G' : ℝ := M_G + 2 * C_G * C_row * C_BP * (c_r / 2)
    let C_L : ℝ := max (2 * M_a / A_min)
      (M_A * (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) + M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) + P.t * (2 * M_G' + 4 * C_G ^ 2 * (c_r / 2)))
    ‖P.resetT r z₂ - P.resetT r z₁‖ ≤ C_L * (‖P.siteU r‖ + b) * ‖z₂ - z₁‖ := by
  intro C_row C_G C_BP M_a2 M_G' C_L; let w : Ω → ℂ := z₂ - z₁; have ht0 : 0 < P.t := P.ht; have hrpos : ∀ i, 0 < (r i).im := fun i => lt_of_lt_of_le hcr (hr i)
  have hA : ∀ i, P.siteA r i ≠ 0 := fun i => norm_pos_iff.1 (lt_of_lt_of_le hAmin (hA_lo i))
  have hCR_nn : 0 ≤ C_row := le_trans (by positivity) (le_max_left _ _)
  have hCG_nn : 0 ≤ C_G := Real.sqrt_nonneg _
  have hCBP_nn : 0 ≤ C_BP := by positivity
  have hMa2_nn : 0 ≤ M_a2 := by positivity
  have hMG'_nn : 0 ≤ M_G' := by positivity
  have hrz_im : ∀ {z : Ω → ℂ}, ‖z‖ ≤ c_r / 2 → ∀ i, c_r / 2 ≤ ((r + z) i).im := fun {z} hz i => by
    simp only [Pi.add_apply, Complex.add_im]; linarith [hr i, (abs_le.1 (Complex.abs_im_le_norm (z i))).1, norm_le_pi_norm z i]
  have hz₁c : ‖z₁‖ ≤ c_r / 2 := hz₁.trans hbc; have hz₂c : ‖z₂‖ ≤ c_r / 2 := hz₂.trans hbc
  have hrz₁ : ∀ i, 0 < ((r + z₁) i).im := fun i => lt_of_lt_of_le (by positivity) (hrz_im hz₁c i)
  have hrz₂ : ∀ i, 0 < ((r + z₂) i).im := fun i => lt_of_lt_of_le (by positivity) (hrz_im hz₂c i)
  have hdiff₁ := P.matG_diff_l2_and_max_le r z₁ hcr hAmin hMG hr hz₁c hA_lo hGdiag; have hdiff₂ := P.matG_diff_l2_and_max_le r z₂ hcr hAmin hMG hr hz₂c hA_lo hGdiag
  have hBP₂ : weightedBPlus (P.matF r) P.t z₂ ≤ C_BP * b := (weightedBPlus_le_mul_norm (P.matF_nonneg r) hFrow hRF z₂).trans (mul_le_mul_of_nonneg_left hz₂ hCBP_nn)
  have hG₂_op : Traces.OpNormLe (P.matG (r + z₂)) (P.t * (c_r / 2))⁻¹ := P.matG_opNormLe (r + z₂) (by linarith) (hrz_im hz₂c)
  have hG2_ii : ∀ i, ‖P.matG (r + z₂) i i‖ ≤ M_G' := fun i => by
    have htri := norm_add_le (P.matG r i i) (P.matG (r + z₂) i i - P.matG r i i); rw [add_sub_cancel] at htri
    have hGd : ‖P.matG (r + z₂) i i - P.matG r i i‖ ≤ 2 * C_G * C_row * C_BP * (c_r / 2) := (hdiff₂.2.1 i i).trans (by
        have h1 := mul_le_mul_of_nonneg_left (hBP₂.trans (mul_le_mul_of_nonneg_left hbc hCBP_nn)) (show 0 ≤ 2 * C_G * C_row by positivity)
        linarith only [h1])
    dsimp only [M_G']; linarith only [htri, hGdiag i, hGd]
  have hcoef : ∀ i, ‖2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i‖ ≤ M_a2 := fun i => by
    have h1 : ‖2 * (P.a i : ℂ)‖ ≤ 2 * M_a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by simp]; linarith only [ha_hi i]
    have h2 : ‖2 * (P.t : ℂ) * r i‖ ≤ 2 * P.t * M_r := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
      exact (mul_le_mul_of_nonneg_left (hr_hi i) (by positivity)).trans_eq (by ring)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hG12_eq : P.matG (r + z₂) - P.matG (r + z₁) = (P.t : ℂ) • (P.matG (r + z₁) * Matrix.diagonal w * P.matG (r + z₂)) := by
    have hr12 : (r + z₁) + w = r + z₂ := by dsimp only [w]; abel
    have h := (P.resolvent_diff_left_right (r + z₁) w hrz₁ (by rw [hr12]; exact hrz₂)).1
    rwa [hr12] at h
  have hG12_l2 : ∀ i, Real.sqrt P.t * Traces.vecNorm (fun j => P.matG (r + z₂) i j - P.matG (r + z₁) i j) ≤ (2 / c_r) * (2 * C_G) * ‖w‖ := fun i => by
    have hvec : (fun j => P.matG (r + z₂) i j - P.matG (r + z₁) i j) = (P.t : ℂ) • (P.matG (r + z₂) *ᵥ (fun k => P.matG (r + z₁) i k * w k)) := by
      funext j; have h1 := congrFun (congrFun hG12_eq i) j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Matrix.mulVec, dotProduct] at h1 ⊢
      rw [h1, Matrix.mul_apply]; congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, P.matG_sym (r + z₂) hrz₂ j k]; ring
    rw [hvec, Traces.vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
    calc Real.sqrt P.t * (P.t * Traces.vecNorm (P.matG (r + z₂) *ᵥ fun k => P.matG (r + z₁) i k * w k))
        ≤ Real.sqrt P.t * (P.t * ((P.t * (c_r / 2))⁻¹ * (‖w‖ * Traces.vecNorm (fun k => P.matG (r + z₁) i k)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hG₂_op.2 _).trans
            (mul_le_mul_of_nonneg_left (vecNorm_mul_le _ w) (by positivity))) P.ht.le) (Real.sqrt_nonneg _)
      _ = (2 / c_r) * (Real.sqrt P.t * Traces.vecNorm (fun k => P.matG (r + z₁) i k)) * ‖w‖ := by field_simp [ht0.ne', hcr.ne']
      _ ≤ (2 / c_r) * (2 * C_G) * ‖w‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiff₁.2.2 i) (by positivity)) (norm_nonneg _)
  have hG12_max : ∀ i, ‖P.matG (r + z₂) i i - P.matG (r + z₁) i i‖ ≤ 4 * C_G ^ 2 * ‖w‖ := fun i => by
    have h1 := congrFun (congrFun hG12_eq i) i; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1
    have hinner : P.matG (r + z₂) i i - P.matG (r + z₁) i i = (P.t : ℂ) * Traces.cInner (fun k => star (P.matG (r + z₁) i k * w k)) (fun k => P.matG (r + z₂) i k) := by
      rw [h1, Matrix.mul_apply]; unfold Traces.cInner; congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, P.matG_sym (r + z₂) hrz₂ i k]; simp [mul_assoc]
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
    calc P.t * ‖Traces.cInner _ _‖
        ≤ P.t * ((‖w‖ * Traces.vecNorm (fun k => P.matG (r + z₁) i k)) * Traces.vecNorm (fun k => P.matG (r + z₂) i k)) := mul_le_mul_of_nonneg_left ((Traces.norm_cInner_le _ _).trans
            (mul_le_mul_of_nonneg_right (vecNorm_star_mul_le _ w) (Traces.vecNorm_nonneg _))) P.ht.le
      _ = ‖w‖ * ((Real.sqrt P.t * Traces.vecNorm (fun k => P.matG (r + z₁) i k)) * (Real.sqrt P.t * Traces.vecNorm (fun k => P.matG (r + z₂) i k))) := by
          conv_lhs => rw [← Real.mul_self_sqrt P.ht.le]
          ring
      _ ≤ ‖w‖ * ((2 * C_G) * (2 * C_G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hdiff₁.2.2 i) (hdiff₂.2.2 i) (mul_nonneg (Real.sqrt_nonneg _) (Traces.vecNorm_nonneg _)) (by positivity)) (norm_nonneg _)
      _ = 4 * C_G ^ 2 * ‖w‖ := by ring
  have hCL_nn : 0 ≤ C_L := le_trans (by positivity) (le_max_left _ _)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCL_nn (add_nonneg (norm_nonneg _) hb0)) (norm_nonneg _))]; intro i; change ‖P.resetT r z₂ i - P.resetT r z₁ i‖ ≤ _
  rw [P.resetT_eq_dU_add_lin r z₂ i, P.resetT_eq_dU_add_lin r z₁ i, P.resetT_quad_exact r z₂ hrpos hrz₂ hA i, P.resetT_quad_exact r z₁ hrpos hrz₁ hA i]
  have hAterm : ‖P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z₂ * (P.matG (r + z₂) - P.matG r)) i i) -
        P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₁) - P.matG r)) i i)‖ ≤
      M_A * (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) * b * ‖w‖ := by
    have hsplit : P.matG r * Matrix.diagonal z₂ * (P.matG (r + z₂) - P.matG r) - P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₁) - P.matG r) =
        P.matG r * Matrix.diagonal w * (P.matG (r + z₂) - P.matG r) + P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₂) - P.matG (r + z₁)) := by
      have hdw : Matrix.diagonal w = Matrix.diagonal z₂ - Matrix.diagonal z₁ := by ext a b; simp only [w, Matrix.sub_apply, Matrix.diagonal_apply, Pi.sub_apply]; split_ifs <;> ring
      rw [hdw]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hrew : P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z₂ * (P.matG (r + z₂) - P.matG r)) i i) -
          P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₁) - P.matG r)) i i) =
        P.siteA r i * ((P.t : ℂ) * ((P.matG r * Matrix.diagonal w * (P.matG (r + z₂) - P.matG r)) i i + (P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₂) - P.matG (r + z₁))) i i)) := by
      have := congrFun (congrFun hsplit i) i; simp only [Matrix.sub_apply, Matrix.add_apply] at this; linear_combination P.siteA r i * (P.t : ℂ) * this
    rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
    have h1 := (P.resetT_quad_cs r hcr hr hGdiag i w (P.matG (r + z₂) - P.matG r) (fun j => by
      simp only [Matrix.sub_apply]; rw [P.matG_sym (r + z₂) hrz₂ i j, P.matG_sym r hrpos i j])).trans
      (mul_le_mul_of_nonneg_left ((hdiff₂.1 i).trans (mul_le_mul_of_nonneg_left hBP₂ (by positivity))) (by positivity))
    have h2 := (P.resetT_quad_cs r hcr hr hGdiag i z₁ (P.matG (r + z₂) - P.matG (r + z₁)) (fun j => by
      simp only [Matrix.sub_apply]; rw [P.matG_sym (r + z₂) hrz₂ i j, P.matG_sym (r + z₁) hrz₁ i j])).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hz₁ hCG_nn) (hG12_l2 i) (mul_nonneg (Real.sqrt_nonneg _) (Traces.vecNorm_nonneg _)) (by positivity))
    have hsum : P.t * ‖(P.matG r * Matrix.diagonal w * (P.matG (r + z₂) - P.matG r)) i i + (P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₂) - P.matG (r + z₁))) i i‖ ≤
        (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) * b * ‖w‖ := by
      have htri := mul_le_mul_of_nonneg_left (norm_add_le ((P.matG r * Matrix.diagonal w * (P.matG (r + z₂) - P.matG r)) i i)
        ((P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₂) - P.matG (r + z₁))) i i)) P.ht.le
      have h1' : P.t * ‖(P.matG r * Matrix.diagonal w * (P.matG (r + z₂) - P.matG r)) i i‖ ≤ C_G * (2 / c_r) * C_row * C_BP * b * ‖w‖ := h1.trans_eq (by ring)
      have h2' : P.t * ‖(P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₂) - P.matG (r + z₁))) i i‖ ≤ 4 * C_G ^ 2 * (2 / c_r) * b * ‖w‖ := by
        have hnn : 0 ≤ C_G ^ 2 * (2 / c_r) * b * ‖w‖ := by positivity
        linarith only [h2, hnn, show b * C_G * (2 / c_r * (2 * C_G) * ‖w‖) = 2 * (C_G ^ 2 * (2 / c_r) * b * ‖w‖) by ring,
          show 4 * C_G ^ 2 * (2 / c_r) * b * ‖w‖ = 4 * (C_G ^ 2 * (2 / c_r) * b * ‖w‖) by ring]
      linarith only [htri, h1', h2', show (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) * b * ‖w‖ =
        C_G * (2 / c_r) * C_row * C_BP * b * ‖w‖ + 4 * C_G ^ 2 * (2 / c_r) * b * ‖w‖ by ring]
    exact (mul_le_mul (hA_hi i) hsum (mul_nonneg ht0.le (norm_nonneg _)) hMA).trans_eq (by ring)
  have hUterm : ‖(if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z₂ i else 0) - (if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z₁ i else 0)‖ ≤
      (2 * M_a / A_min) * ‖P.siteU r‖ * ‖w‖ := by
    have heq : (if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z₂ i else 0) - (if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z₁ i else 0) =
        if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * w i else 0 := by
      by_cases hc : P.isCoupled i
      · simp only [hc, ↓reduceIte, w, Pi.sub_apply]; ring
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, sub_self]
    rw [heq]; exact (P.resetT_linU_bound r hAmin hMa hA_lo ha_hi w i).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (by positivity))
  have hCterm : ‖(if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z₂ i * (P.matG (r + z₂) i i - P.matG r i i) - (P.t : ℂ) * (z₂ i) ^ 2 * P.matG (r + z₂) i i else 0) -
        (if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z₁ i * (P.matG (r + z₁) i i - P.matG r i i) - (P.t : ℂ) * (z₁ i) ^ 2 * P.matG (r + z₁) i i else 0)‖ ≤
      (M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) + P.t * (2 * M_G' + 4 * C_G ^ 2 * (c_r / 2))) * b * ‖w‖ := by
    by_cases hc : P.isCoupled i
    · simp only [hc, ↓reduceIte]
      have hrew : ((2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z₂ i * (P.matG (r + z₂) i i - P.matG r i i) - (P.t : ℂ) * (z₂ i) ^ 2 * P.matG (r + z₂) i i) -
          ((2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z₁ i * (P.matG (r + z₁) i i - P.matG r i i) - (P.t : ℂ) * (z₁ i) ^ 2 * P.matG (r + z₁) i i) =
          ((2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * (w i * (P.matG (r + z₂) i i - P.matG r i i) + z₁ i * (P.matG (r + z₂) i i - P.matG (r + z₁) i i))) -
          ((P.t : ℂ) * ((z₂ i + z₁ i) * w i * P.matG (r + z₂) i i + (z₁ i) ^ 2 * (P.matG (r + z₂) i i - P.matG (r + z₁) i i))) := by
        have hw : w i = z₂ i - z₁ i := rfl; rw [hw]; ring
      rw [hrew]; have hz1i : ‖z₁ i‖ ≤ b := (norm_le_pi_norm z₁ i).trans hz₁; have hz2i : ‖z₂ i‖ ≤ b := (norm_le_pi_norm z₂ i).trans hz₂; have hwi : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
      have hc1 : ‖w i * (P.matG (r + z₂) i i - P.matG r i i)‖ ≤ 2 * C_G * C_row * C_BP * b * ‖w‖ := by
        rw [norm_mul]
        exact (mul_le_mul hwi ((hdiff₂.2.1 i i).trans (mul_le_mul_of_nonneg_left hBP₂ (by positivity))) (norm_nonneg _) (norm_nonneg w)).trans_eq (by ring)
      have hc2 : ‖z₁ i * (P.matG (r + z₂) i i - P.matG (r + z₁) i i)‖ ≤ 4 * C_G ^ 2 * b * ‖w‖ := by
        rw [norm_mul]; exact (mul_le_mul hz1i (hG12_max i) (norm_nonneg _) hb0).trans_eq (by ring)
      have hpart1 : ‖(2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * (w i * (P.matG (r + z₂) i i - P.matG r i i) + z₁ i * (P.matG (r + z₂) i i - P.matG (r + z₁) i i))‖ ≤
          M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) * b * ‖w‖ := by
        rw [norm_mul]
        exact (mul_le_mul (hcoef i) ((norm_add_le _ _).trans (add_le_add hc1 hc2)) (norm_nonneg _) hMa2_nn).trans_eq (by ring)
      have hd1 : ‖(z₂ i + z₁ i) * w i * P.matG (r + z₂) i i‖ ≤ 2 * M_G' * b * ‖w‖ := by
        rw [norm_mul, norm_mul]
        have hsumz : ‖z₂ i + z₁ i‖ ≤ 2 * b := (norm_add_le _ _).trans (by linarith only [hz1i, hz2i])
        exact (mul_le_mul (mul_le_mul hsumz hwi (norm_nonneg _) (by positivity)) (hG2_ii i) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hd2 : ‖(z₁ i) ^ 2 * (P.matG (r + z₂) i i - P.matG (r + z₁) i i)‖ ≤ 4 * C_G ^ 2 * (c_r / 2) * b * ‖w‖ := by
        rw [norm_mul, norm_pow]; have hsq : ‖z₁ i‖ ^ 2 ≤ b * (c_r / 2) := (sq ‖z₁ i‖).symm ▸ mul_le_mul hz1i (hz1i.trans hbc) (norm_nonneg _) hb0
        exact (mul_le_mul hsq (hG12_max i) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hpart2 : ‖(P.t : ℂ) * ((z₂ i + z₁ i) * w i * P.matG (r + z₂) i i + (z₁ i) ^ 2 * (P.matG (r + z₂) i i - P.matG (r + z₁) i i))‖ ≤
          P.t * (2 * M_G' + 4 * C_G ^ 2 * (c_r / 2)) * b * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
        exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hd1 hd2)) P.ht.le).trans_eq (by ring)
      exact (norm_sub_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
    · rw [ite_eq_right hc, ite_eq_right hc, sub_self, norm_zero]; positivity
  have hsplit_all : (P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z₂ * (P.matG (r + z₂) - P.matG r)) i i) +
        (if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z₂ i * (P.matG (r + z₂) i i - P.matG r i i) - (P.t : ℂ) * (z₂ i) ^ 2 * P.matG (r + z₂) i i else 0) +
        (if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z₂ i else 0)) -
      (P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₁) - P.matG r)) i i) +
        (if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z₁ i * (P.matG (r + z₁) i i - P.matG r i i) - (P.t : ℂ) * (z₁ i) ^ 2 * P.matG (r + z₁) i i else 0) +
        (if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z₁ i else 0)) =
      (P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z₂ * (P.matG (r + z₂) - P.matG r)) i i) -
        P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z₁ * (P.matG (r + z₁) - P.matG r)) i i)) +
      ((if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z₂ i * (P.matG (r + z₂) i i - P.matG r i i) - (P.t : ℂ) * (z₂ i) ^ 2 * P.matG (r + z₂) i i else 0) -
        (if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z₁ i * (P.matG (r + z₁) i i - P.matG r i i) - (P.t : ℂ) * (z₁ i) ^ 2 * P.matG (r + z₁) i i else 0)) +
      ((if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z₂ i else 0) - (if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z₁ i else 0)) := by ring
  rw [hsplit_all]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have h1 : 2 * M_a / A_min ≤ C_L := le_max_left _ _
  have h2 : M_A * (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) +
      M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) + P.t * (2 * M_G' + 4 * C_G ^ 2 * (c_r / 2)) ≤ C_L := le_max_right _ _
  have hcomb : (M_A * (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) * b * ‖w‖ +
        (M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) + P.t * (2 * M_G' + 4 * C_G ^ 2 * (c_r / 2))) * b * ‖w‖) +
      (2 * M_a / A_min) * ‖P.siteU r‖ * ‖w‖ ≤ C_L * (‖P.siteU r‖ + b) * ‖w‖ := by
    have ha := mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg (P.siteU r)) (norm_nonneg w)); have hb := mul_le_mul_of_nonneg_right h2 (mul_nonneg hb0 (norm_nonneg w))
    linarith only [ha, hb]
  exact (add_le_add (add_le_add hAterm hCterm) hUterm).trans hcomb
/-- Explicit dual-norm (`B_+` and ball-Lipschitz) bounds on the nonlinear reset remainder `T(z)`. -/
theorem resetT_bounds_and_lipschitz (P : ResetParams Ω) (r : Ω → ℂ) {c_r A_min M_G M_A M_a M_r R_F : ℝ} (hcr : 0 < c_r) (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A)
    (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hRF : 0 ≤ R_F) (hr : ∀ i, c_r ≤ (r i).im) (hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖) (hA_hi : ∀ i, ‖P.siteA r i‖ ≤ M_A) (hGdiag : ∀ i, ‖P.matG r i i‖ ≤ M_G)
    (ha_hi : ∀ i, |P.a i| ≤ M_a) (hr_hi : ∀ i, ‖r i‖ ≤ M_r) (hFrow : ∀ i, ∑ j : Ω, P.matF r i j ≤ R_F) :
    let C_row : ℝ := max (1 / A_min) M_G
    let C_G : ℝ := Real.sqrt (M_G / c_r)
    let C_BP : ℝ := Real.sqrt R_F + Real.sqrt P.t
    let M_a2 : ℝ := 2 * M_a + 2 * P.t * M_r
    let M_G' : ℝ := M_G + 2 * C_G * C_row * C_BP * (c_r / 2)
    let C_T : ℝ := max (2 * M_a / A_min) (C_BP * (M_A * (C_G * (2 / c_r) * C_row) + M_a2 * (2 * C_G * C_row)) + P.t * M_G')
    let C_L : ℝ := max (2 * M_a / A_min)
      (M_A * (C_G * (2 / c_r) * C_row * C_BP + 4 * C_G ^ 2 * (2 / c_r)) + M_a2 * (2 * C_G * C_row * C_BP + 4 * C_G ^ 2) + P.t * (2 * M_G' + 4 * C_G ^ 2 * (c_r / 2)))
    (∀ z : Ω → ℂ, ‖z‖ ≤ c_r / 2 → weightedBPlus (P.matF r) P.t (P.resetT r z) ≤ C_T * (‖P.siteU r‖ + ‖z‖) * weightedBPlus (P.matF r) P.t z) ∧ (∀ z : Ω → ℂ, ‖z‖ ≤ c_r / 2 →
      ‖P.siteU (r + z) - P.siteU r - P.dULinear r z‖ ≤ (M_A * (C_G * (2 / c_r) * C_row * C_BP) + M_a2 * (2 * C_G * C_row * C_BP) + P.t * M_G') * ‖z‖ ^ 2) ∧
    (∀ {b : ℝ}, 0 ≤ b → b ≤ c_r / 2 → ∀ z₁ z₂ : Ω → ℂ, ‖z₁‖ ≤ b → ‖z₂‖ ≤ b → ‖P.resetT r z₂ - P.resetT r z₁‖ ≤ C_L * (‖P.siteU r‖ + b) * ‖z₂ - z₁‖) := by
  intro C_row C_G C_BP M_a2 M_G' C_T C_L; have ht0 : 0 < P.t := P.ht; have hrpos : ∀ i, 0 < (r i).im := fun i => lt_of_lt_of_le hcr (hr i)
  have hA : ∀ i, P.siteA r i ≠ 0 := fun i => norm_pos_iff.1 (lt_of_lt_of_le hAmin (hA_lo i))
  have hCR_nn : 0 ≤ C_row := le_trans (by positivity) (le_max_left _ _)
  have hCG_nn : 0 ≤ C_G := Real.sqrt_nonneg _
  have hCBP_nn : 0 ≤ C_BP := by positivity
  have hMa2_nn : 0 ≤ M_a2 := by positivity
  have hMG'_nn : 0 ≤ M_G' := by positivity
  have hrz_im : ∀ {z : Ω → ℂ}, ‖z‖ ≤ c_r / 2 → ∀ i, c_r / 2 ≤ ((r + z) i).im := fun {z} hz i => by
    simp only [Pi.add_apply, Complex.add_im]; linarith [hr i, (abs_le.1 (Complex.abs_im_le_norm (z i))).1, norm_le_pi_norm z i]
  have hcoef : ∀ i, ‖2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i‖ ≤ M_a2 := fun i => by
    have h1 : ‖2 * (P.a i : ℂ)‖ ≤ 2 * M_a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by simp]; linarith only [ha_hi i]
    have h2 : ‖2 * (P.t : ℂ) * r i‖ ≤ 2 * P.t * M_r := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
      exact (mul_le_mul_of_nonneg_left (hr_hi i) (by positivity)).trans_eq (by ring)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hquad_pt : ∀ (z : Ω → ℂ), ‖z‖ ≤ c_r / 2 → ∀ i, ‖P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z * (P.matG (r + z) - P.matG r)) i i)‖ ≤
        M_A * (C_G * (2 / c_r) * C_row) * ‖z‖ * weightedBPlus (P.matF r) P.t z ∧
      ‖if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i * (P.matG (r + z) i i - P.matG r i i) else 0‖ ≤ M_a2 * (2 * C_G * C_row) * ‖z‖ * weightedBPlus (P.matF r) P.t z ∧
      ‖P.matG (r + z) i i‖ ≤ M_G' := fun z hz i => by
    have hrz : ∀ j, 0 < ((r + z) j).im := fun j => lt_of_lt_of_le (by positivity) (hrz_im hz j)
    have hdiff := P.matG_diff_l2_and_max_le r z hcr hAmin hMG hr hz hA_lo hGdiag
    have hBP_z : weightedBPlus (P.matF r) P.t z ≤ C_BP * ‖z‖ := weightedBPlus_le_mul_norm (P.matF_nonneg r) hFrow hRF z
    have ht1 : ‖P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z * (P.matG (r + z) - P.matG r)) i i)‖ ≤ M_A * (C_G * (2 / c_r) * C_row) * ‖z‖ * weightedBPlus (P.matF r) P.t z := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
      have hcs := (P.resetT_quad_cs r hcr hr hGdiag i z (P.matG (r + z) - P.matG r) (fun j => by
        simp only [Matrix.sub_apply]; rw [P.matG_sym (r + z) hrz i j, P.matG_sym r hrpos i j])).trans
        (mul_le_mul_of_nonneg_left (hdiff.1 i) (by positivity))
      exact (mul_le_mul (hA_hi i) hcs (mul_nonneg ht0.le (norm_nonneg _)) hMA).trans_eq (by ring)
    have ht2 : ‖if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i * (P.matG (r + z) i i - P.matG r i i) else 0‖ ≤
        M_a2 * (2 * C_G * C_row) * ‖z‖ * weightedBPlus (P.matF r) P.t z := by
      by_cases hc : P.isCoupled i
      · simp only [hc, ↓reduceIte, norm_mul]
        exact (mul_le_mul (mul_le_mul (hcoef i) (norm_le_pi_norm z i) (norm_nonneg _) hMa2_nn) (hdiff.2.1 i i) (norm_nonneg _) (mul_nonneg hMa2_nn (norm_nonneg _))).trans_eq (by ring)
      · rw [ite_eq_right hc, norm_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg z)) (weightedBPlus_nonneg _ _ _)
    have hG'ii : ‖P.matG (r + z) i i‖ ≤ M_G' := by
      have htri := norm_add_le (P.matG r i i) (P.matG (r + z) i i - P.matG r i i); rw [add_sub_cancel] at htri
      have hGd : ‖P.matG (r + z) i i - P.matG r i i‖ ≤ 2 * C_G * C_row * C_BP * (c_r / 2) := (hdiff.2.1 i i).trans (by
          have h1 := mul_le_mul_of_nonneg_left (hBP_z.trans (mul_le_mul_of_nonneg_left hz hCBP_nn)) (show 0 ≤ 2 * C_G * C_row by positivity)
          linarith only [h1])
      dsimp only [M_G']; linarith only [htri, hGdiag i, hGd]
    exact ⟨ht1, ht2, hG'ii⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun {b} hb0 hbc z₁ z₂ hz₁ hz₂ =>
    P.resetT_lipschitz_aux r hcr hAmin hMG hMA hMa hMr hRF hb0 hbc hr hA_lo hA_hi hGdiag ha_hi hr_hi hFrow z₁ z₂ hz₁ hz₂⟩
  · have hrz : ∀ j, 0 < ((r + z) j).im := fun j => lt_of_lt_of_le (by positivity) (hrz_im hz j)
    let w_pt : Ω → ℂ := fun i => (if P.isCoupled i then (2 * (P.a i : ℂ) * P.siteU r i / P.siteA r i) * z i else 0) +
      (if P.isCoupled i then -((P.t : ℂ) * (z i) ^ 2 * P.matG (r + z) i i) else 0)
    let w_unif : Ω → ℂ := fun i => P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z * (P.matG (r + z) - P.matG r)) i i) +
      (if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i * (P.matG (r + z) i i - P.matG r i i) else 0)
    have hsplit : P.resetT r z = w_pt + w_unif := funext fun i => by
      rw [P.resetT_eq_dU_add_lin r z i, P.resetT_quad_exact r z hrpos hrz hA i]; simp only [w_pt, w_unif, Pi.add_apply]
      split_ifs <;> ring
    have hw_pt : weightedBPlus (P.matF r) P.t w_pt ≤ ((2 * M_a / A_min) * ‖P.siteU r‖ + P.t * M_G' * ‖z‖) * weightedBPlus (P.matF r) P.t z := by
      refine weightedBPlus_mono_ptwise (P.matF_nonneg r) (by positivity) fun i => ?_
      have hterm2 : ‖if P.isCoupled i then -((P.t : ℂ) * (z i) ^ 2 * P.matG (r + z) i i) else 0‖ ≤ P.t * M_G' * ‖z‖ * ‖z i‖ := by
        by_cases hc : P.isCoupled i
        · simp only [hc, ↓reduceIte, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
          have hsq : ‖z i‖ ^ 2 ≤ ‖z‖ * ‖z i‖ := (sq ‖z i‖).symm ▸ mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (norm_nonneg _)
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hsq P.ht.le) (hquad_pt z hz i).2.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        · rw [ite_eq_right hc, norm_zero]; positivity
      exact ((norm_add_le _ _).trans (add_le_add (P.resetT_linU_bound r hAmin hMa hA_lo ha_hi z i) hterm2)).trans_eq (by ring)
    have hw_unif : weightedBPlus (P.matF r) P.t w_unif ≤ C_BP * (M_A * (C_G * (2 / c_r) * C_row) + M_a2 * (2 * C_G * C_row)) * ‖z‖ * weightedBPlus (P.matF r) P.t z := by
      have hn : ‖w_unif‖ ≤ (M_A * (C_G * (2 / c_r) * C_row) + M_a2 * (2 * C_G * C_row)) * ‖z‖ * weightedBPlus (P.matF r) P.t z := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg z)) (weightedBPlus_nonneg _ _ _))]
        intro i; have hq := hquad_pt z hz i; exact (norm_add_le _ _).trans ((add_le_add hq.1 hq.2.1).trans_eq (by ring))
      exact (weightedBPlus_le_mul_norm (P.matF_nonneg r) hFrow hRF w_unif).trans
        ((mul_le_mul_of_nonneg_left hn hCBP_nn).trans (by ring_nf; rfl))
    rw [hsplit]; have hadd := (weightedBPlus_add_le (P.matF_nonneg r) w_pt w_unif).trans (add_le_add hw_pt hw_unif); have h1 : 2 * M_a / A_min ≤ C_T := le_max_left _ _
    have h2 : C_BP * (M_A * (C_G * (2 / c_r) * C_row) + M_a2 * (2 * C_G * C_row)) + P.t * M_G' ≤ C_T := le_max_right _ _
    have hcoef_le : (2 * M_a / A_min) * ‖P.siteU r‖ + (P.t * M_G' + C_BP * (M_A * (C_G * (2 / c_r) * C_row) + M_a2 * (2 * C_G * C_row))) * ‖z‖ ≤ C_T * (‖P.siteU r‖ + ‖z‖) := by
      have ha := mul_le_mul_of_nonneg_right h1 (norm_nonneg (P.siteU r)); have hb := mul_le_mul_of_nonneg_right h2 (norm_nonneg z); linarith only [ha, hb]
    have hmul := mul_le_mul_of_nonneg_right hcoef_le (weightedBPlus_nonneg (P.matF r) P.t z); linarith only [hadd, hmul]
  · have hrz : ∀ j, 0 < ((r + z) j).im := fun j => lt_of_lt_of_le (by positivity) (hrz_im hz j)
    have hBP_z : weightedBPlus (P.matF r) P.t z ≤ C_BP * ‖z‖ := weightedBPlus_le_mul_norm (P.matF_nonneg r) hFrow hRF z
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; change ‖P.siteU (r + z) i - P.siteU r i - P.dULinear r z i‖ ≤ _; rw [P.resetT_quad_exact r z hrpos hrz hA i]; have hq := hquad_pt z hz i
    have ht1 : ‖P.siteA r i * ((P.t : ℂ) * (P.matG r * Matrix.diagonal z * (P.matG (r + z) - P.matG r)) i i)‖ ≤ M_A * (C_G * (2 / c_r) * C_row * C_BP) * ‖z‖ ^ 2 :=
      hq.1.trans ((mul_le_mul_of_nonneg_left hBP_z (mul_nonneg (show 0 ≤ M_A * (C_G * (2 / c_r) * C_row) by positivity) (norm_nonneg z))).trans_eq (by ring))
    have ht2 : ‖if P.isCoupled i then (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i * (P.matG (r + z) i i - P.matG r i i) - (P.t : ℂ) * (z i) ^ 2 * P.matG (r + z) i i else 0‖ ≤
        (M_a2 * (2 * C_G * C_row * C_BP) + P.t * M_G') * ‖z‖ ^ 2 := by
      by_cases hc : P.isCoupled i
      · simp only [hc, ↓reduceIte] at hq ⊢
        have ha1 : ‖(2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i * (P.matG (r + z) i i - P.matG r i i)‖ ≤ M_a2 * (2 * C_G * C_row * C_BP) * ‖z‖ ^ 2 :=
          hq.2.1.trans ((mul_le_mul_of_nonneg_left hBP_z (mul_nonneg (show 0 ≤ M_a2 * (2 * C_G * C_row) by positivity) (norm_nonneg z))).trans_eq (by ring))
        have ha2 : ‖(P.t : ℂ) * (z i) ^ 2 * P.matG (r + z) i i‖ ≤ P.t * M_G' * ‖z‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
          have hz2 := sq_le_sq' (by linarith only [norm_nonneg (z i), norm_nonneg z]) (norm_le_pi_norm z i)
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hz2 P.ht.le) hq.2.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        exact (norm_sub_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring))
      · rw [ite_eq_right hc, norm_zero]; positivity
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
/-- General helper: an explicit local quadratic remainder proves `HasFDerivAt`. -/
lemma hasFDerivAt_of_quad_remainder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {L : E →L[ℂ] F} {x : E} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hrem : ∀ h : E, ‖h‖ ≤ δ → ‖f (x + h) - f x - L h‖ ≤ C * ‖h‖ ^ 2) : HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) (lt_min hδ (div_pos hc (by linarith : 0 < C + 1)))] with h hh
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  have h2 : C * ‖h‖ ≤ c := by
    have h3 := (le_div_iff₀' (by linarith : 0 < C + 1)).1 (hh.trans (min_le_right _ _))
    nlinarith [norm_nonneg h]
  calc ‖f (x + h) - f x - L h‖ ≤ C * ‖h‖ ^ 2 := hrem h (hh.trans (min_le_left _ _))
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
/-- **Exact Fréchet Derivative of `U` and of `Φ` at a Root `r_*`**: 1. `HasFDerivAt (P.siteU) (P.dULinear r).toContinuousLinearMap r`, 2. When `P.siteU r = 0`, `HasFDerivAt (P.halfStepPhi) L r` where `L(h) = (D_{A(r)} * B(r) * D_{A(r)}⁻¹) *ᵥ h`. -/
theorem hasFDerivAt_siteU_and_halfStepPhi (P : ResetParams Ω) (r : Ω → ℂ) (hr : ∀ i, 0 < (r i).im) (hA : ∀ i, P.siteA r i ≠ 0) : HasFDerivAt P.siteU (P.dULinear r).toContinuousLinearMap r ∧
    (P.siteU r = 0 → HasFDerivAt P.halfStepPhi (Matrix.mulVecLin (Matrix.diagonal (P.siteA r) * P.matB r * Matrix.diagonal (fun j => (P.siteA r j)⁻¹))).toContinuousLinearMap r) := by
  let c_r : ℝ := if h : (Finset.univ : Finset Ω).Nonempty then Finset.univ.inf' h (fun i => (r i).im) else 1
  have hcr : 0 < c_r := by
    by_cases hne : (Finset.univ : Finset Ω).Nonempty
    · dsimp only [c_r]; rw [dite_eq_left hne, Finset.lt_inf'_iff]; exact fun i _ => hr i
    · dsimp only [c_r]; rw [dite_eq_right hne]; exact zero_lt_one
  have hr_lo : ∀ i, c_r ≤ (r i).im := fun i => by
    have hne : (Finset.univ : Finset Ω).Nonempty := ⟨i, Finset.mem_univ i⟩; dsimp only [c_r]; rw [dite_eq_left hne]; exact Finset.inf'_le (fun j => (r j).im) (Finset.mem_univ i)
  let A_min : ℝ := if h : (Finset.univ : Finset Ω).Nonempty then Finset.univ.inf' h (fun i => ‖P.siteA r i‖) else 1
  have hAmin : 0 < A_min := by
    by_cases hne : (Finset.univ : Finset Ω).Nonempty
    · dsimp only [A_min]; rw [dite_eq_left hne, Finset.lt_inf'_iff]; exact fun i _ => norm_pos_iff.2 (hA i)
    · dsimp only [A_min]; rw [dite_eq_right hne]; exact zero_lt_one
  have hA_lo : ∀ i, A_min ≤ ‖P.siteA r i‖ := fun i => by
    have hne : (Finset.univ : Finset Ω).Nonempty := ⟨i, Finset.mem_univ i⟩; dsimp only [A_min]; rw [dite_eq_left hne]; exact Finset.inf'_le (fun j => ‖P.siteA r j‖) (Finset.mem_univ i)
  let M_G : ℝ := finSupNN (fun i => ‖P.matG r i i‖)
  let M_A : ℝ := finSupNN (fun i => ‖P.siteA r i‖)
  let M_a : ℝ := finSupNN (fun i => |P.a i|)
  let M_r : ℝ := finSupNN (fun i => ‖r i‖)
  let R_F : ℝ := finSupNN (fun i => ∑ j : Ω, P.matF r i j)
  have ht0 : 0 < P.t := P.ht; have hMG : 0 ≤ M_G := finSupNN_nonneg _; have hMA : 0 ≤ M_A := finSupNN_nonneg _
  have hMa : 0 ≤ M_a := finSupNN_nonneg _; have hMr : 0 ≤ M_r := finSupNN_nonneg _; have hRF : 0 ≤ R_F := finSupNN_nonneg _
  have hbounds := P.resetT_bounds_and_lipschitz r hcr hAmin hMG hMA hMa hMr hRF hr_lo hA_lo
    (le_finSupNN _) (le_finSupNN _) (le_finSupNN _) (le_finSupNN _) (le_finSupNN _)
  let C_quad : ℝ := M_A * (Real.sqrt (M_G / c_r) * (2 / c_r) * max (1 / A_min) M_G * (Real.sqrt R_F + Real.sqrt P.t)) +
    (2 * M_a + 2 * P.t * M_r) * (2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * (Real.sqrt R_F + Real.sqrt P.t)) +
    P.t * (M_G + 2 * Real.sqrt (M_G / c_r) * max (1 / A_min) M_G * (Real.sqrt R_F + Real.sqrt P.t) * (c_r / 2))
  have hCR_nn : 0 ≤ max (1 / A_min) M_G := le_trans (by positivity) (le_max_left _ _)
  have hCquad_nn : 0 ≤ C_quad := by dsimp only [C_quad]; positivity
  have hquad_U : ∀ z : Ω → ℂ, ‖z‖ ≤ c_r / 2 → ‖P.siteU (r + z) - P.siteU r - P.dULinear r z‖ ≤ C_quad * ‖z‖ ^ 2 := hbounds.2.1
  have hderivU : HasFDerivAt P.siteU (P.dULinear r).toContinuousLinearMap r := hasFDerivAt_of_quad_remainder (by positivity : 0 < c_r / 2) hCquad_nn (fun z hz => by simpa using hquad_U z hz)
  refine ⟨hderivU, fun hU0 => ?_⟩
  let Lmat : Matrix Ω Ω ℂ := Matrix.diagonal (P.siteA r) * P.matB r * Matrix.diagonal (fun j => (P.siteA r j)⁻¹)
  have hL_eq : ∀ z : Ω → ℂ, (Lmat *ᵥ z) = z + ((1 : ℂ) / 2) • (fun i => P.siteA r i * P.dULinear r z i) := fun z => by
    funext i; have hAi := hA i; change (Lmat *ᵥ z) i = z i + ((1 : ℂ) / 2) * (P.siteA r i * P.dULinear r z i)
    have hL : (Lmat *ᵥ z) i = ∑ j : Ω, P.siteA r i * (((1 : ℂ) / 2) * ((if i = j then 1 else 0) + P.matK r i j)) * (P.siteA r j)⁻¹ * z j := by
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Lmat, matB, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    have hR : P.dULinear r z i = ∑ j : Ω, (-(if i = j then (1 : ℂ) else 0) + P.matK r i j) * (z j / P.siteA r j) := by simp [dULinear, hU0, Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [hL, hR, show z i = ∑ j : Ω, if i = j then z j else 0 by simp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; field_simp [hAi]; ring
    · simp only [hij, ↓reduceIte, zero_add, neg_zero]; ring
  let C_dU : ℝ := ‖(P.dULinear r).toContinuousLinearMap‖; have hCdU_nn : 0 ≤ C_dU := norm_nonneg _
  have hdU_le : ∀ z : Ω → ℂ, ‖P.dULinear r z‖ ≤ C_dU * ‖z‖ := fun z => (P.dULinear r).toContinuousLinearMap.le_opNorm z
  let C_Phi : ℝ := (1 / 2) * M_A * C_quad + (1 / 2) * (2 * M_a + 2 * P.t * M_r + P.t * (c_r / 2)) * (C_dU + C_quad * (c_r / 2))
  have hCPhi_nn : 0 ≤ C_Phi := by dsimp only [C_Phi]; positivity
  apply hasFDerivAt_of_quad_remainder (by positivity : 0 < c_r / 2) hCPhi_nn
  intro z hz
  have hPhi_r : P.halfStepPhi r = r := funext fun i => by simp [halfStepPhi, hU0]
  rw [hPhi_r, pi_norm_le_iff_of_nonneg (mul_nonneg hCPhi_nn (sq_nonneg _))]; intro i; change ‖P.halfStepPhi (r + z) i - r i - (Lmat *ᵥ z) i‖ ≤ C_Phi * ‖z‖ ^ 2; rw [hL_eq z]
  have hrew : P.halfStepPhi (r + z) i - r i - (z + ((1 : ℂ) / 2) • fun k => P.siteA r k * P.dULinear r z k) i =
      ((1 : ℂ) / 2) * P.siteA r i * (P.siteU (r + z) i - P.siteU r i - P.dULinear r z i) + ((1 : ℂ) / 2) * (P.siteA (r + z) i - P.siteA r i) * P.siteU (r + z) i := by
    simp only [halfStepPhi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hU0, Pi.zero_apply]; ring
  rw [hrew]
  have hU_z : ‖P.siteU (r + z) i‖ ≤ (C_dU + C_quad * (c_r / 2)) * ‖z‖ := by
    have htri := norm_add_le (P.dULinear r z) (P.siteU (r + z) - P.siteU r - P.dULinear r z)
    rw [show P.dULinear r z + (P.siteU (r + z) - P.siteU r - P.dULinear r z) = P.siteU (r + z) by simp [hU0]] at htri
    have h1 := (norm_le_pi_norm (P.siteU (r + z)) i).trans (htri.trans (add_le_add (hdU_le z) (hquad_U z hz)))
    have h2 : C_quad * ‖z‖ ^ 2 ≤ C_quad * (c_r / 2) * ‖z‖ := by rw [sq]; nlinarith [mul_le_mul_of_nonneg_left hz hCquad_nn, norm_nonneg z]
    linarith
  have hAdiff : ‖P.siteA (r + z) i - P.siteA r i‖ ≤ (2 * M_a + 2 * P.t * M_r + P.t * (c_r / 2)) * ‖z‖ := by
    by_cases hc : P.isCoupled i
    · have hAd : P.siteA (r + z) i - P.siteA r i = (2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i - (P.t : ℂ) * (z i) ^ 2 := by
        simp [siteA, Replay.A_coupled, hc, Pi.add_apply]; ring
      rw [hAd]
      have h1 : ‖(2 * (P.a i : ℂ) - 2 * (P.t : ℂ) * r i) * z i‖ ≤ (2 * M_a + 2 * P.t * M_r) * ‖z‖ := by
        rw [norm_mul]
        have ha1 : ‖2 * (P.a i : ℂ)‖ ≤ 2 * M_a := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by simp]; linarith [le_finSupNN (fun j => |P.a j|) i]
        have hr1 : ‖2 * (P.t : ℂ) * r i‖ ≤ 2 * P.t * M_r := by
          rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
          nlinarith [le_finSupNN (fun j => ‖r j‖) i, P.ht]
        exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add ha1 hr1)) (norm_le_pi_norm z i) (norm_nonneg _) (by positivity)
      have h2 : ‖(P.t : ℂ) * (z i) ^ 2‖ ≤ P.t * (c_r / 2) * ‖z‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]; have hz1 := norm_le_pi_norm z i
        have hsq : ‖z i‖ ^ 2 ≤ (c_r / 2) * ‖z‖ := by
          calc ‖z i‖ ^ 2 = ‖z i‖ * ‖z i‖ := sq _
            _ ≤ (c_r / 2) * ‖z‖ := mul_le_mul (hz1.trans hz) hz1 (norm_nonneg _) (by positivity)
        nlinarith [P.ht]
      exact (norm_sub_le _ _).trans (by linarith)
    · have h0 : P.siteA (r + z) i - P.siteA r i = 0 := by
        simp only [siteA, ite_eq_right hc, sub_self]
      rw [h0, norm_zero]; positivity
  have ht1 : ‖((1 : ℂ) / 2) * P.siteA r i * (P.siteU (r + z) i - P.siteU r i - P.dULinear r z i)‖ ≤ (1 / 2) * M_A * C_quad * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, show ‖((1 : ℂ) / 2)‖ = 1 / 2 by simp]
    have hrem_i := (norm_le_pi_norm (P.siteU (r + z) - P.siteU r - P.dULinear r z) i).trans (hquad_U z hz)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (show ‖P.siteA r i‖ ≤ M_A from le_finSupNN (fun j => ‖P.siteA r j‖) i) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hrem_i (norm_nonneg _) (by positivity)
    exact h1.trans_eq (by ring)
  have ht2 : ‖((1 : ℂ) / 2) * (P.siteA (r + z) i - P.siteA r i) * P.siteU (r + z) i‖ ≤ (1 / 2) * (2 * M_a + 2 * P.t * M_r + P.t * (c_r / 2)) * (C_dU + C_quad * (c_r / 2)) * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, show ‖((1 : ℂ) / 2)‖ = 1 / 2 by simp]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hAdiff (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hU_z (norm_nonneg _) (by positivity)
    exact h1.trans_eq (by ring)
  exact (norm_add_le _ _).trans (by dsimp only [C_Phi]; linarith)
/-- **Exact Existence, Uniqueness & Dual-Norm Error Bounds for the Local Reset Fixed Point**: under the inverse norm bounds and nonlinear remainder bounds on `‖z‖_∞ ≤ b`, `Ψ(z) = D_A P (U + T(z))` is a strict `(1/2)`-contraction on `closedBall 0 b`, yielding a **unique** displacement `z` with `‖z‖ ≤ b` and `U(r + z) = 0`, satisfying `‖z‖ ≤ 2 C_inv ‖U(r)‖` and `B_+(z) ≤ 2 C_inv B_+(U(r))`. -/
theorem reset_fixed_point_exists_unique (P : ResetParams Ω) (r : Ω → ℂ) (hA : ∀ i, P.siteA r i ≠ 0) (hIK : IsUnit (1 - P.matK r).det)
    {b C_inv C_T C_L : ℝ} (hb : 0 < b) (hCinv : 0 ≤ C_inv) (hCT : 0 ≤ C_T) (hP_linf : ∀ v : Ω → ℂ, ‖fun i => P.siteA r i * ((1 - P.matK r)⁻¹ *ᵥ v) i‖ ≤ C_inv * ‖v‖)
    (hP_BPlus : ∀ v : Ω → ℂ, weightedBPlus (P.matF r) P.t (fun i => P.siteA r i * ((1 - P.matK r)⁻¹ *ᵥ v) i) ≤ C_inv * weightedBPlus (P.matF r) P.t v) (hT_BPlus : ∀ z : Ω → ℂ, ‖z‖ ≤ b →
      weightedBPlus (P.matF r) P.t (P.resetT r z) ≤ C_T * (‖P.siteU r‖ + ‖z‖) * weightedBPlus (P.matF r) P.t z) (hT_lip : ∀ z₁ z₂ : Ω → ℂ, ‖z₁‖ ≤ b → ‖z₂‖ ≤ b →
      ‖P.resetT r z₂ - P.resetT r z₁‖ ≤ C_L * (‖P.siteU r‖ + b) * ‖z₂ - z₁‖) (hcontr : C_inv * C_L * (‖P.siteU r‖ + b) ≤ 1 / 2) (hself : C_inv * ‖P.siteU r‖ ≤ b / 2)
    (habsorb : C_inv * C_T * (‖P.siteU r‖ + b) ≤ 1 / 2) : ∃! z : Ω → ℂ, ‖z‖ ≤ b ∧ P.siteU (r + z) = 0 ∧ ‖z‖ ≤ 2 * C_inv * ‖P.siteU r‖ ∧
      weightedBPlus (P.matF r) P.t z ≤ 2 * C_inv * weightedBPlus (P.matF r) P.t (P.siteU r) := by
  let Ψ : (Ω → ℂ) → (Ω → ℂ) := fun z i => P.siteA r i * ((1 - P.matK r)⁻¹ *ᵥ (P.siteU r + P.resetT r z)) i
  have hΨ_iff : ∀ z : Ω → ℂ, Ψ z = z ↔ P.siteU (r + z) = 0 := fun z => by
    constructor
    · intro hfix
      have h1 : (1 - P.matK r)⁻¹ *ᵥ (P.siteU r + P.resetT r z) = fun i => z i / P.siteA r i := funext fun i => by
        have hi := congrFun hfix i; dsimp only [Ψ] at hi; rw [eq_div_iff (hA i), mul_comm]; exact hi
      have h2 := congrArg ((1 - P.matK r) *ᵥ ·) h1; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hIK, Matrix.one_mulVec] at h2
      have h3 : P.siteU r + P.resetT r z = P.siteU (r + z) + (1 - P.matK r) *ᵥ (fun i => z i / P.siteA r i) := by unfold resetT; abel
      rw [h3] at h2; simpa using h2
    · intro hU0
      have h1 : P.siteU r + P.resetT r z = (1 - P.matK r) *ᵥ (fun i => z i / P.siteA r i) := by unfold resetT; rw [hU0]; abel
      funext i; dsimp only [Ψ]; rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hIK, Matrix.one_mulVec]; exact mul_div_cancel₀ _ (hA i)
  have hΨ_lip : ∀ z₁ z₂ : Ω → ℂ, ‖z₁‖ ≤ b → ‖z₂‖ ≤ b → ‖Ψ z₂ - Ψ z₁‖ ≤ (1 / 2 : ℝ) * ‖z₂ - z₁‖ := fun z₁ z₂ h1 h2 => by
    have hlin : Ψ z₂ - Ψ z₁ = fun i => P.siteA r i * ((1 - P.matK r)⁻¹ *ᵥ (P.resetT r z₂ - P.resetT r z₁)) i := by
      funext i; change P.siteA r i * ((1 - P.matK r)⁻¹ *ᵥ (P.siteU r + P.resetT r z₂)) i - P.siteA r i * ((1 - P.matK r)⁻¹ *ᵥ (P.siteU r + P.resetT r z₁)) i = _
      rw [← mul_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub]; congr 2; abel
    rw [hlin]
    calc ‖fun i => P.siteA r i * ((1 - P.matK r)⁻¹ *ᵥ (P.resetT r z₂ - P.resetT r z₁)) i‖
        ≤ C_inv * ‖P.resetT r z₂ - P.resetT r z₁‖ := hP_linf _
      _ ≤ C_inv * (C_L * (‖P.siteU r‖ + b) * ‖z₂ - z₁‖) := mul_le_mul_of_nonneg_left (hT_lip z₁ z₂ h1 h2) hCinv
      _ = (C_inv * C_L * (‖P.siteU r‖ + b)) * ‖z₂ - z₁‖ := by ring
      _ ≤ (1 / 2) * ‖z₂ - z₁‖ := mul_le_mul_of_nonneg_right hcontr (norm_nonneg _)
  have hΨ_0 : ‖Ψ 0‖ ≤ C_inv * ‖P.siteU r‖ := by
    have h0 : Ψ 0 = fun i => P.siteA r i * ((1 - P.matK r)⁻¹ *ᵥ P.siteU r) i := funext fun i => by simp [Ψ, P.resetT_zero]
    rw [h0]; exact hP_linf _
  have hΨ_maps : Set.MapsTo Ψ (Metric.closedBall (0 : Ω → ℂ) b) (Metric.closedBall (0 : Ω → ℂ) b) := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    have h1 := hΨ_lip 0 z (by simp [hb.le]) hz; rw [sub_zero] at h1
    have htri := norm_add_le (Ψ 0) (Ψ z - Ψ 0); rw [add_sub_cancel] at htri; linarith
  let K_half : NNReal := ⟨1 / 2, by norm_num⟩
  have hCW : ContractingWith K_half (hΨ_maps.restrict Ψ _ _) := by
    refine ⟨NNReal.coe_lt_coe.1 (by change (1 / 2 : ℝ) < 1; norm_num), fun x y => ?_⟩
    change edist (Ψ x.1) (Ψ y.1) ≤ (K_half : ENNReal) * edist x.1 y.1; rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hhalf : (K_half : ENNReal) = ENNReal.ofReal (1 / 2) := (ENNReal.ofReal_eq_coe_nnreal (by norm_num)).symm
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num)]
    have hx : ‖x.1‖ ≤ b := by have h := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hy : ‖y.1‖ ≤ b := by have h := y.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
    exact ENNReal.ofReal_le_ofReal (hΨ_lip y.1 x.1 hy hx)
  obtain ⟨zfix, hzfix_mem, hfix_eq, _, _⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hΨ_maps hCW
      (Metric.mem_closedBall_self hb.le) (edist_ne_top _ _)
  have hz_b : ‖zfix‖ ≤ b := by simpa [Metric.mem_closedBall, dist_zero_right] using hzfix_mem
  have hz_linf : ‖zfix‖ ≤ 2 * C_inv * ‖P.siteU r‖ := by
    have h1 := hΨ_lip 0 zfix (by simp [hb.le]) hz_b; rw [sub_zero, hfix_eq] at h1
    have htri := norm_add_le (Ψ 0) (zfix - Ψ 0); rw [add_sub_cancel] at htri; linarith
  have hz_BP : weightedBPlus (P.matF r) P.t zfix ≤ 2 * C_inv * weightedBPlus (P.matF r) P.t (P.siteU r) := by
    have h1 : weightedBPlus (P.matF r) P.t zfix ≤ C_inv * (weightedBPlus (P.matF r) P.t (P.siteU r) + weightedBPlus (P.matF r) P.t (P.resetT r zfix)) := by
      conv_lhs => rw [← hfix_eq]
      exact (hP_BPlus _).trans (mul_le_mul_of_nonneg_left (weightedBPlus_add_le (P.matF_nonneg r) _ _) hCinv)
    have h2 : C_inv * weightedBPlus (P.matF r) P.t (P.resetT r zfix) ≤ (1 / 2) * weightedBPlus (P.matF r) P.t zfix := by
      calc C_inv * weightedBPlus (P.matF r) P.t (P.resetT r zfix)
          ≤ C_inv * (C_T * (‖P.siteU r‖ + ‖zfix‖) * weightedBPlus (P.matF r) P.t zfix) := mul_le_mul_of_nonneg_left (hT_BPlus zfix hz_b) hCinv
        _ ≤ C_inv * (C_T * (‖P.siteU r‖ + b) * weightedBPlus (P.matF r) P.t zfix) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCT) (weightedBPlus_nonneg _ _ _)) hCinv
        _ = (C_inv * C_T * (‖P.siteU r‖ + b)) * weightedBPlus (P.matF r) P.t zfix := by ring
        _ ≤ (1 / 2) * weightedBPlus (P.matF r) P.t zfix := mul_le_mul_of_nonneg_right habsorb (weightedBPlus_nonneg _ _ _)
    linarith
  refine ⟨zfix, ⟨hz_b, (hΨ_iff zfix).1 hfix_eq, hz_linf, hz_BP⟩, ?_⟩
  rintro w ⟨hw_b, hwU0, _, _⟩
  have h1 := hΨ_lip zfix w hz_b hw_b; rw [(hΨ_iff w).2 hwU0, hfix_eq] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (w - zfix)]))

/-! ### 2D. Cap Stability & Stored/Quantized `t^{5000}` Half-Step Iteration -/
/-- **Energy-Form Commutator Hilbert–Schmidt Stability**: `‖[V, G'] - [V, G]‖_HS ≤ t ‖z‖ (‖G'‖_op ‖[V, G]‖_HS + ‖G‖_op ‖[V, G']‖_HS)`. -/
theorem commutator_hsNorm_stability (P : ResetParams Ω) (r z : Ω → ℂ) (f : Ω → ℂ) {C_G C_G' : ℝ} (hr : ∀ i, 0 < (r i).im) (hrz : ∀ i, 0 < ((r + z) i).im)
    (hGop : Traces.OpNormLe (P.matG r) C_G) (hG'op : Traces.OpNormLe (P.matG (r + z)) C_G') :
    let V := Matrix.diagonal f
    Traces.hsNorm ((V * P.matG (r + z) - P.matG (r + z) * V) - (V * P.matG r - P.matG r * V)) ≤ P.t * ‖z‖ * (C_G' * Traces.hsNorm (V * P.matG r - P.matG r * V) +
                   C_G * Traces.hsNorm (V * P.matG (r + z) - P.matG (r + z) * V)) := by
  intro V; have hdiff := (P.resolvent_diff_left_right r z hr hrz).1
  have hVz : V * Matrix.diagonal z = Matrix.diagonal z * V := by simp only [V, Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact mul_comm _ _
  have hcomm : (V * P.matG (r + z) - P.matG (r + z) * V) - (V * P.matG r - P.matG r * V) = (P.t : ℂ) • ((V * P.matG r - P.matG r * V) * (Matrix.diagonal z * P.matG (r + z)) +
                   (P.matG r * Matrix.diagonal z) * (V * P.matG (r + z) - P.matG (r + z) * V)) := by
    have h1 : (V * P.matG (r + z) - P.matG (r + z) * V) - (V * P.matG r - P.matG r * V) =
        V * (P.matG (r + z) - P.matG r) - (P.matG (r + z) - P.matG r) * V := by simp [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [h1, hdiff, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]; congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hcancel : P.matG r * V * (Matrix.diagonal z * P.matG (r + z)) = P.matG r * (Matrix.diagonal z * (V * P.matG (r + z))) := by
      calc P.matG r * V * (Matrix.diagonal z * P.matG (r + z))
          = P.matG r * ((V * Matrix.diagonal z) * P.matG (r + z)) := by simp only [Matrix.mul_assoc]
        _ = P.matG r * (Matrix.diagonal z * (V * P.matG (r + z))) := by rw [hVz, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P.matG r) V, hcancel]; abel
  have hdz_op : Traces.OpNormLe (Matrix.diagonal z) ‖z‖ := Traces.opNormLe_diagonal z (norm_nonneg z) (fun i => norm_le_pi_norm z i)
  have hhs_add : ∀ A B : Matrix Ω Ω ℂ, Traces.hsNorm (A + B) ≤ Traces.hsNorm A + Traces.hsNorm B := fun A B => by
    have hsq : Traces.hsNormSq (A + B) ≤ (Traces.hsNorm A + Traces.hsNorm B) ^ 2 := by
      rw [add_sq, Traces.hsNorm_sq, Traces.hsNorm_sq]
      have htr : Traces.hsNormSq (A + B) ≤ Traces.hsNormSq A + 2 * (∑ i : Ω, ∑ j : Ω, ‖A i j‖ * ‖B i j‖) + Traces.hsNormSq B := by
        unfold Traces.hsNormSq; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have := sq_le_sq' (by linarith [norm_nonneg (A i j + B i j), norm_nonneg (A i j), norm_nonneg (B i j)]) (norm_add_le (A i j) (B i j))
        simp only [Matrix.add_apply]; linarith
      have hcs : ∑ i : Ω, ∑ j : Ω, ‖A i j‖ * ‖B i j‖ ≤ Traces.hsNorm A * Traces.hsNorm B := by
        rw [Traces.hsNorm, Traces.hsNorm, ← Real.sqrt_mul (Traces.hsNormSq_nonneg A)]
        refine Real.le_sqrt_of_sq_le ?_
        have hp : ∑ i : Ω, ∑ j : Ω, ‖A i j‖ * ‖B i j‖ = ∑ p : Ω × Ω, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := (Fintype.sum_prod_type (fun p : Ω × Ω => ‖A p.1 p.2‖ * ‖B p.1 p.2‖)).symm
        rw [hp]
        simpa [Fintype.sum_prod_type, Traces.hsNormSq] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × Ω)) (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (add_nonneg (Traces.hsNorm_nonneg _) (Traces.hsNorm_nonneg _))])
  have hhs_smul : ∀ (c : ℂ) (A : Matrix Ω Ω ℂ), Traces.hsNorm (c • A) = ‖c‖ * Traces.hsNorm A := fun c A => by
    unfold Traces.hsNorm Traces.hsNormSq
    have : ∑ i : Ω, ∑ j : Ω, ‖(c • A) i j‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : Ω, ∑ j : Ω, ‖A i j‖ ^ 2 := by simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
  have hhs_right : ∀ (A B : Matrix Ω Ω ℂ) {C : ℝ}, Traces.OpNormLe B C → Traces.hsNorm (A * B) ≤ Traces.hsNorm A * C := fun A B C hB => by
    rw [Traces.hsNorm, Traces.hsNorm, ← Real.sqrt_sq hB.1, ← Real.sqrt_mul (Traces.hsNormSq_nonneg A)]; exact Real.sqrt_le_sqrt (Traces.hsNormSq_mul_le_hsNormSq_mul_opNormSq hB)
  rw [hcomm, hhs_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.ht]
  have h1 := hhs_right (V * P.matG r - P.matG r * V) (Matrix.diagonal z * P.matG (r + z)) (Traces.opNormLe_mul hdz_op hG'op)
  have h2 := Traces.hsNorm_mul_le_opNorm_mul_hsNorm (A := P.matG r * Matrix.diagonal z)
    (B := V * P.matG (r + z) - P.matG (r + z) * V) (Traces.opNormLe_mul hGop hdz_op)
  calc P.t * Traces.hsNorm (_ + _)
      ≤ P.t * (Traces.hsNorm (V * P.matG r - P.matG r * V) * (‖z‖ * C_G') + (C_G * ‖z‖) * Traces.hsNorm (V * P.matG (r + z) - P.matG (r + z) * V)) :=
        mul_le_mul_of_nonneg_left ((hhs_add _ _).trans (add_le_add h1 h2)) P.ht.le
    _ = P.t * ‖z‖ * (C_G' * Traces.hsNorm (V * P.matG r - P.matG r * V) + C_G * Traces.hsNorm (V * P.matG (r + z) - P.matG (r + z) * V)) := by ring
/-- **Single-Block Variation-of-Constants Contraction**: for a stored approximate half-step map `Φ̂` with local error `≤ ε_loc` and quadratic remainder `≤ C_Q ‖e‖²`, iterating `m₀` steps gives `‖e_{m₀}‖ ≤ θ_m * ‖e_0‖ + C_L * m₀ * (C_Q * B² + ε_loc)`. -/
theorem stored_reset_single_block_bound (Φ Φhat : (Ω → ℂ) → (Ω → ℂ)) (r_star : Ω → ℂ) (L : Matrix Ω Ω ℂ) (m₀ : ℕ) {C_L θ_m C_Q ε_loc r_max b : ℝ}
    (hCL : 1 ≤ C_L) (hCQ : 0 ≤ C_Q) (hε : 0 ≤ ε_loc) (hLj : ∀ j ≤ m₀, ∀ v : Ω → ℂ, ‖(L ^ j) *ᵥ v‖ ≤ C_L * ‖v‖) (hLm : ∀ v : Ω → ℂ, ‖(L ^ m₀) *ᵥ v‖ ≤ θ_m * ‖v‖)
    (htaylor : ∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φ (r_star + e) - r_star - L *ᵥ e‖ ≤ C_Q * ‖e‖ ^ 2) (happrox : ∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φhat (r_star + e) - Φ (r_star + e)‖ ≤ ε_loc)
    (hball : 2 * C_L * (b + (m₀ : ℝ) * ε_loc) ≤ r_max) (hquad_slack : C_L * (m₀ : ℝ) * C_Q * (2 * C_L * (b + (m₀ : ℝ) * ε_loc)) ^ 2 ≤ C_L * (b + (m₀ : ℝ) * ε_loc))
    (r₀ : Ω → ℂ) (hr₀ : ‖r₀ - r_star‖ ≤ b) :
    let iter : ℕ → (Ω → ℂ) := Nat.rec r₀ (fun _ prev => Φhat prev)
    (∀ k ≤ m₀, ‖iter k - r_star‖ ≤ 2 * C_L * (b + (m₀ : ℝ) * ε_loc)) ∧ ‖iter m₀ - r_star‖ ≤ θ_m * ‖r₀ - r_star‖ +
      C_L * (m₀ : ℝ) * (C_Q * (2 * C_L * (b + (m₀ : ℝ) * ε_loc)) ^ 2 + ε_loc) := by
  intro iter; have hb : 0 ≤ b := le_trans (norm_nonneg _) hr₀; let B : ℝ := 2 * C_L * (b + (m₀ : ℝ) * ε_loc); let e : ℕ → (Ω → ℂ) := fun k => iter k - r_star
  let η : ℕ → (Ω → ℂ) := fun k => Φhat (iter k) - r_star - L *ᵥ (e k)
  have hvoc : ∀ k, e k = (L ^ k) *ᵥ (e 0) + ∑ j ∈ Finset.range k, (L ^ (k - 1 - j)) *ᵥ (η j) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show e (k + 1) = L *ᵥ (e k) + η k by dsimp only [e, η, iter]; abel, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Finset.sum_range_succ,
          show k + 1 - 1 - k = 0 by omega, pow_zero, Matrix.one_mulVec, add_assoc]; congr 1
      have hmv : ∀ (s : Finset ℕ) (f : ℕ → Ω → ℂ), L *ᵥ (∑ j ∈ s, f j) = ∑ j ∈ s, L *ᵥ f j := fun s f => by
        classical induction s using Finset.induction with
        | empty => simp
        | insert a s ha ihs => rw [Finset.sum_insert ha, Matrix.mulVec_add, ihs, Finset.sum_insert ha]
      rw [hmv]; congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.1 hj
      rw [Matrix.mulVec_mulVec, ← pow_succ', show k - 1 - j + 1 = k + 1 - 1 - j by omega]
  have hη_le : ∀ k, ‖e k‖ ≤ B → ‖η k‖ ≤ C_Q * B ^ 2 + ε_loc := fun k hk => by
    have hsplit : η k = (Φhat (r_star + e k) - Φ (r_star + e k)) + (Φ (r_star + e k) - r_star - L *ᵥ e k) := by
      dsimp only [η]; rw [show r_star + e k = iter k by dsimp only [e]; abel]; abel
    rw [hsplit]
    have hsq := sq_le_sq' (by linarith [norm_nonneg (e k), show 0 ≤ B by positivity]) hk
    linarith [norm_add_le (Φhat (r_star + e k) - Φ (r_star + e k)) (Φ (r_star + e k) - r_star - L *ᵥ e k),
              happrox (e k) (hk.trans hball), htaylor (e k) (hk.trans hball), mul_le_mul_of_nonneg_left hsq hCQ]
  have hstay : ∀ k ≤ m₀, ‖e k‖ ≤ B := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; rw [hvoc k]
      have hlead := (hLj k hk (e 0)).trans (mul_le_mul_of_nonneg_left hr₀ (by linarith))
      have htail : ‖∑ j ∈ Finset.range k, (L ^ (k - 1 - j)) *ᵥ η j‖ ≤ (k : ℝ) * (C_L * (C_Q * B ^ 2 + ε_loc)) := (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => by
          have hjk : j < k := Finset.mem_range.1 hj
          exact (hLj (k - 1 - j) (by omega) (η j)).trans
            (mul_le_mul_of_nonneg_left (hη_le j (ih j hjk (by omega))) (by linarith))).trans (by simp))
      have hnn : 0 ≤ C_L * (C_Q * B ^ 2 + ε_loc) := by positivity
      calc ‖(L ^ k) *ᵥ e 0 + ∑ j ∈ Finset.range k, (L ^ (k - 1 - j)) *ᵥ η j‖
          ≤ C_L * b + (m₀ : ℝ) * (C_L * (C_Q * B ^ 2 + ε_loc)) := (norm_add_le _ _).trans (add_le_add hlead (htail.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hnn)))
        _ = C_L * (b + (m₀ : ℝ) * ε_loc) + C_L * (m₀ : ℝ) * C_Q * B ^ 2 := by ring
        _ ≤ B := by dsimp only [B] at hquad_slack ⊢; linarith
  refine ⟨hstay, ?_⟩
  change ‖e m₀‖ ≤ _; rw [hvoc m₀]
  have htail : ‖∑ j ∈ Finset.range m₀, (L ^ (m₀ - 1 - j)) *ᵥ η j‖ ≤ C_L * (m₀ : ℝ) * (C_Q * B ^ 2 + ε_loc) := (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => by
      have hjm : j < m₀ := Finset.mem_range.1 hj
      exact (hLj (m₀ - 1 - j) (by omega) (η j)).trans
        (mul_le_mul_of_nonneg_left (hη_le j (hstay j (by omega))) (by linarith))).trans_eq (by simp; ring))
  exact (norm_add_le _ _).trans (add_le_add (hLm (e 0)) htail)
omit [DecidableEq Ω] in
/-- **Multi-Block Stored/Quantized Reset Precision `t^{5000}`**: wiring directly to `AndersonTools.Replay.reset_block_contraction` across `K` blocks! -/
theorem stored_reset_precision_t5000 (Φhat : (Ω → ℂ) → (Ω → ℂ)) (r_star r_init : Ω → ℂ) (m₀ K : ℕ) {t θ_eff δ_block b₀ : ℝ} (hθ0 : 0 ≤ θ_eff) (hθ1 : θ_eff < 1) (hδ : 0 ≤ δ_block)
    (hinit : ‖r_init - r_star‖ ≤ b₀) (hblock : ∀ x : Ω → ℂ, ‖x - r_star‖ ≤ b₀ → ‖(Φhat^[m₀]) x - r_star‖ ≤ θ_eff * ‖x - r_star‖ + δ_block) (hmon : θ_eff * b₀ + δ_block ≤ b₀)
    (hfinal : θ_eff ^ K * b₀ + δ_block / (1 - θ_eff) ≤ t ^ (5000 : ℕ)) : ‖(Φhat^[K * m₀]) r_init - r_star‖ ≤ t ^ (5000 : ℕ) := by
  let b : ℕ → ℝ := fun k => ‖(Φhat^[k * m₀]) r_init - r_star‖
  have hcomp : ∀ k, (Φhat^[(k + 1) * m₀]) r_init = (Φhat^[m₀]) ((Φhat^[k * m₀]) r_init) := fun k => by rw [Nat.add_mul, one_mul, add_comm, Function.iterate_add_apply]
  have hstay : ∀ k, b k ≤ b₀ := by
    intro k; induction k with
    | zero => simpa [b] using hinit
    | succ k ih => change ‖(Φhat^[(k + 1) * m₀]) r_init - r_star‖ ≤ b₀; rw [hcomp]; exact (hblock _ ih).trans (by nlinarith)
  have hrec : ∀ k, b (k + 1) ≤ θ_eff * b k + δ_block := fun k => by change ‖(Φhat^[(k + 1) * m₀]) r_init - r_star‖ ≤ _; rw [hcomp]; exact hblock _ (hstay k)
  have hcontr := Replay.reset_block_contraction hθ0 hθ1 hδ hrec K
  have hlead := mul_le_mul_of_nonneg_left (show b 0 ≤ b₀ by simpa [b] using hinit) (pow_nonneg hθ0 K)
  exact hcontr.trans (by linarith)

end ResetParams

end LocalResetMap

/-!
================================================================================
## Section 3: Rational-Function Energy Level Cuts, Oscillation Bound
## (`D = 6000, 10000`) & Woodbury Prefix Transfer
================================================================================
-/
section RationalEnergyCuts
/-- Polynomial matrix `M₀ - X · I` over `ℂ[X]`. -/
def energyPolyMat {ι : Type*} [DecidableEq ι] (M₀ : Matrix ι ι ℂ) : Matrix ι ι (Polynomial ℂ) := M₀.map Polynomial.C - Matrix.diagonal (fun _ : ι => (Polynomial.X : Polynomial ℂ))
/-- Real-part polynomial of `p ∈ ℂ[X]` restricted to real arguments `E ∈ ℝ`. -/
def polyRe (p : Polynomial ℂ) : Polynomial ℝ := ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).re * Polynomial.X ^ k
/-- Imaginary-part polynomial of `p ∈ ℂ[X]` restricted to real arguments `E ∈ ℝ`. -/
def polyIm (p : Polynomial ℂ) : Polynomial ℝ := ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).im * Polynomial.X ^ k
private lemma natDegree_finset_sum_le {R α : Type*} [Semiring R] (s : Finset α) (f : α → Polynomial R) (d : ℕ) (h : ∀ a ∈ s, (f a).natDegree ≤ d) : (∑ a ∈ s, f a).natDegree ≤ d := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (Polynomial.natDegree_add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
lemma polyRe_eval (p : Polynomial ℂ) (E : ℝ) : (polyRe p).eval E = (p.eval (E : ℂ)).re := by
  rw [polyRe, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
lemma polyIm_eval (p : Polynomial ℂ) (E : ℝ) : (polyIm p).eval E = (p.eval (E : ℂ)).im := by
  rw [polyIm, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
lemma polyRe_natDegree_le (p : Polynomial ℂ) : (polyRe p).natDegree ≤ p.natDegree := natDegree_finset_sum_le _ _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
lemma polyIm_natDegree_le (p : Polynomial ℂ) : (polyIm p).natDegree ≤ p.natDegree := natDegree_finset_sum_le _ _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
private lemma det_natDegree_le_of_entry_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial ℂ)) (hA : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ Fintype.card ι := by
  rw [Matrix.det_apply']
  refine natDegree_finset_sum_le _ _ _ fun σ _ => ?_
  rw [show (((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ)) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp]
  calc (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, A (σ i) i).natDegree
      ≤ (∏ i : ι, A (σ i) i).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ i : ι, (A (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => hA (σ i) i
    _ = Fintype.card ι := by simp
lemma energyPolyMat_entry_natDegree_le {ι : Type*} [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (i j : ι) : (energyPolyMat M₀ i j).natDegree ≤ 1 := by
  simp only [energyPolyMat, Matrix.sub_apply, Matrix.map_apply, Matrix.diagonal_apply]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  by_cases h : i = j <;> simp [h]
lemma det_energyPolyMat_natDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) : (energyPolyMat M₀).det.natDegree ≤ Fintype.card ι :=
  det_natDegree_le_of_entry_le_one _ (energyPolyMat_entry_natDegree_le M₀)
lemma adjugate_energyPolyMat_natDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (i j : ι) : ((energyPolyMat M₀).adjugate i j).natDegree ≤ Fintype.card ι := by
  rw [Matrix.adjugate_apply]
  refine det_natDegree_le_of_entry_le_one _ fun r c => ?_
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; by_cases hc : c = i <;> simp [hc]
  · rw [Matrix.updateRow_ne hr]; exact energyPolyMat_entry_natDegree_le M₀ r c
lemma map_eval_energyPolyMat {ι : Type*} [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (E : ℂ) : (energyPolyMat M₀).map (Polynomial.eval E) = M₀ - E • 1 := by
  ext i j; simp only [Matrix.map_apply, energyPolyMat, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Polynomial.eval_sub, Polynomial.eval_C]
  by_cases h : i = j <;> simp [h]
/-- Exact real-rational Cramer representation of `(M₀ - E I)⁻¹`. -/
def resolventDenPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) : Polynomial ℝ := (polyRe (energyPolyMat M₀).det) ^ 2 + (polyIm (energyPolyMat M₀).det) ^ 2
def resolventReNumPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (i j : ι) : Polynomial ℝ := polyRe ((energyPolyMat M₀).adjugate i j) * polyRe (energyPolyMat M₀).det +
    polyIm ((energyPolyMat M₀).adjugate i j) * polyIm (energyPolyMat M₀).det
def resolventImNumPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (i j : ι) : Polynomial ℝ := polyIm ((energyPolyMat M₀).adjugate i j) * polyRe (energyPolyMat M₀).det -
    polyRe ((energyPolyMat M₀).adjugate i j) * polyIm (energyPolyMat M₀).det
/-- **Degree-`2n` Real Rational Representation of Cut Resolvent Entries**: for any `n × n` complex matrix `M₀`, the real and imaginary parts of `((M₀ - E I)⁻¹)_{ij}` are ratios of real polynomials of degree `≤ 2 n` whose denominator is strictly positive at every non-pole `E ∈ ℝ`. -/
theorem resolvent_re_im_rational {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) : (resolventDenPoly M₀).natDegree ≤ 2 * Fintype.card ι ∧
    (∀ i j, (resolventReNumPoly M₀ i j).natDegree ≤ 2 * Fintype.card ι) ∧ (∀ i j, (resolventImNumPoly M₀ i j).natDegree ≤ 2 * Fintype.card ι) ∧ (∀ E : ℝ, IsUnit (M₀ - (E : ℂ) • 1).det →
      0 < (resolventDenPoly M₀).eval E ∧ ∀ i j, (((M₀ - (E : ℂ) • 1)⁻¹) i j).re = (resolventReNumPoly M₀ i j).eval E / (resolventDenPoly M₀).eval E ∧
             (((M₀ - (E : ℂ) • 1)⁻¹) i j).im = (resolventImNumPoly M₀ i j).eval E / (resolventDenPoly M₀).eval E) := by
  have hQdeg := det_energyPolyMat_natDegree_le M₀; have hNdeg := adjugate_energyPolyMat_natDegree_le M₀
  have hDdeg : (resolventDenPoly M₀).natDegree ≤ 2 * Fintype.card ι := by
    unfold resolventDenPoly
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_pow_le).trans (by have := polyRe_natDegree_le (energyPolyMat M₀).det; omega)
    · exact (Polynomial.natDegree_pow_le).trans (by have := polyIm_natDegree_le (energyPolyMat M₀).det; omega)
  have hAdeg : ∀ i j, (resolventReNumPoly M₀ i j).natDegree ≤ 2 * Fintype.card ι := fun i j => by
    unfold resolventReNumPoly
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by
        have := polyRe_natDegree_le ((energyPolyMat M₀).adjugate i j)
        have := polyRe_natDegree_le (energyPolyMat M₀).det; have := hNdeg i j; omega)
    · exact Polynomial.natDegree_mul_le.trans (by
        have := polyIm_natDegree_le ((energyPolyMat M₀).adjugate i j)
        have := polyIm_natDegree_le (energyPolyMat M₀).det; have := hNdeg i j; omega)
  have hBdeg : ∀ i j, (resolventImNumPoly M₀ i j).natDegree ≤ 2 * Fintype.card ι := fun i j => by
    unfold resolventImNumPoly
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by
        have := polyIm_natDegree_le ((energyPolyMat M₀).adjugate i j)
        have := polyRe_natDegree_le (energyPolyMat M₀).det; have := hNdeg i j; omega)
    · exact Polynomial.natDegree_mul_le.trans (by
        have := polyRe_natDegree_le ((energyPolyMat M₀).adjugate i j)
        have := polyIm_natDegree_le (energyPolyMat M₀).det; have := hNdeg i j; omega)
  refine ⟨hDdeg, hAdeg, hBdeg, fun E hU => ?_⟩
  have hQev : ((energyPolyMat M₀).det).eval (E : ℂ) = (M₀ - (E : ℂ) • 1).det := by
    have h := RingHom.map_det (Polynomial.evalRingHom (E : ℂ)) (energyPolyMat M₀); simpa [map_eval_energyPolyMat] using h
  have hNev : ∀ i j, ((energyPolyMat M₀).adjugate i j).eval (E : ℂ) = (M₀ - (E : ℂ) • 1).adjugate i j := fun i j => by
    have h := congrFun (congrFun (RingHom.map_adjugate (Polynomial.evalRingHom (E : ℂ)) (energyPolyMat M₀)) i) j; simpa [map_eval_energyPolyMat] using h
  have hDev : (resolventDenPoly M₀).eval E = Complex.normSq (M₀ - (E : ℂ) • 1).det := by
    unfold resolventDenPoly; rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow, polyRe_eval, polyIm_eval, hQev, Complex.normSq_apply, sq, sq]
  refine ⟨by rw [hDev]; exact Complex.normSq_pos.2 (isUnit_iff_ne_zero.1 hU), fun i j => ?_⟩
  have hinv : ((M₀ - (E : ℂ) • 1)⁻¹) i j = (M₀ - (E : ℂ) • 1).adjugate i j / (M₀ - (E : ℂ) • 1).det := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]
  rw [hinv, Complex.div_re, Complex.div_im, ← hDev]
  simp only [resolventReNumPoly, resolventImNumPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, polyRe_eval, polyIm_eval, hQev, hNev]
  exact ⟨by ring, by ring⟩
/-- Level-set energy cuts for a real rational function `P / D` at multiples of `δ` in `[-K_grid δ, K_grid δ]`. Identically zero level equations are ignored automatically (`Polynomial.roots 0 = 0`). -/
def rationalLevelCuts (P D : Polynomial ℝ) (K_grid : ℕ) (δ : ℝ) : Finset ℝ := (Finset.range (2 * K_grid + 1)).biUnion fun k =>
    (P - Polynomial.C (((k : ℤ) - (K_grid : ℤ) : ℝ) * δ) * D).roots.toFinset
/-- Cut-count upper bound `≤ (2 K_grid + 1) * max (deg P) (deg D)` via `Polynomial.card_roots'`. -/
theorem card_rationalLevelCuts_le (P D : Polynomial ℝ) (K_grid : ℕ) (δ : ℝ) : (rationalLevelCuts P D K_grid δ).card ≤ (2 * K_grid + 1) * max P.natDegree D.natDegree := by
  unfold rationalLevelCuts
  calc ((Finset.range (2 * K_grid + 1)).biUnion _).card
      ≤ ∑ k ∈ Finset.range (2 * K_grid + 1), ((P - Polynomial.C (((k : ℤ) - (K_grid : ℤ) : ℝ) * δ) * D).roots.toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (2 * K_grid + 1), max P.natDegree D.natDegree := Finset.sum_le_sum fun k _ => by
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (le_max_left _ _) ((Polynomial.natDegree_C_mul_le _ _).trans (le_max_right _ _)))
    _ = (2 * K_grid + 1) * max P.natDegree D.natDegree := by simp
/-- **IVT Rational Oscillation Bound**: on any interval `[a, b]` avoiding `rationalLevelCuts P D K_grid δ` and poles of `D`, where `|P / D| ≤ K_grid * δ`, the oscillation of `P / D` is strictly at most `δ`. -/
theorem rational_oscillation_le_of_avoid_cuts (P D : Polynomial ℝ) (K_grid : ℕ) {a b δ : ℝ} (hδ : 0 < δ) (hD : ∀ E ∈ Set.Icc a b, D.eval E ≠ 0)
    (hbd : ∀ E ∈ Set.Icc a b, |P.eval E / D.eval E| ≤ (K_grid : ℝ) * δ) (havoid : ∀ E ∈ Set.Icc a b, E ∉ rationalLevelCuts P D K_grid δ) :
    ∀ E₁ ∈ Set.Icc a b, ∀ E₂ ∈ Set.Icc a b, |P.eval E₁ / D.eval E₁ - P.eval E₂ / D.eval E₂| ≤ δ := by
  let f : ℝ → ℝ := fun E => P.eval E / D.eval E
  have hcont : ContinuousOn f (Set.Icc a b) := P.continuous.continuousOn.div D.continuous.continuousOn hD
  have hstep : ∀ E₁ ∈ Set.Icc a b, ∀ E₂ ∈ Set.Icc a b, f E₂ - f E₁ ≤ δ := by
    intro E₁ h1 E₂ h2; by_contra hgt; push Not at hgt; let m : ℤ := ⌊f E₁ / δ⌋ + 1; have hfl : (⌊f E₁ / δ⌋ : ℝ) ≤ f E₁ / δ := Int.floor_le _
    have hlt : f E₁ / δ < (m : ℝ) := by dsimp only [m]; push_cast; exact Int.lt_floor_add_one _
    have hm_le : (m : ℝ) ≤ f E₁ / δ + 1 := by dsimp only [m]; push_cast; linarith
    have hf1_lt : f E₁ < (m : ℝ) * δ := (div_lt_iff₀ hδ).1 hlt
    have hm_lt_f2 : (m : ℝ) * δ < f E₂ := by have hm_mul := mul_le_mul_of_nonneg_right hm_le hδ.le; rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hm_mul; linarith
    have hlo_K : -(K_grid : ℤ) ≤ m := by
      have h1a := (abs_le.1 (hbd E₁ h1)).1
      have h1b : ((-(K_grid : ℤ) : ℤ) : ℝ) ≤ f E₁ / δ := by
        rw [Int.cast_neg, Int.cast_natCast]; exact (le_div_iff₀ hδ).2 (by linarith)
      have h1c : -(K_grid : ℤ) ≤ ⌊f E₁ / δ⌋ := Int.le_floor.2 h1b; omega
    have hhi_K : m ≤ (K_grid : ℤ) := by
      have h2a := (abs_le.1 (hbd E₂ h2)).2
      have h2b : (m : ℝ) < (K_grid : ℝ) := by have := (div_le_iff₀ hδ).2 h2a; linarith [(lt_div_iff₀ hδ).2 hm_lt_f2]
      exact_mod_cast (by exact_mod_cast h2b.le : (m : ℝ) ≤ ((K_grid : ℤ) : ℝ))
    have hroot_ex : ∃ E_star ∈ Set.Icc a b, f E_star = (m : ℝ) * δ := by
      rcases le_total E₁ E₂ with h12 | h21
      · have hsub : Set.Icc E₁ E₂ ⊆ Set.Icc a b := fun x hx => ⟨h1.1.trans hx.1, hx.2.trans h2.2⟩
        obtain ⟨E_star, hE, hfE⟩ := intermediate_value_Icc h12 (hcont.mono hsub) ⟨hf1_lt.le, hm_lt_f2.le⟩; exact ⟨E_star, hsub hE, hfE⟩
      · have hsub : Set.Icc E₂ E₁ ⊆ Set.Icc a b := fun x hx => ⟨h2.1.trans hx.1, hx.2.trans h1.2⟩
        obtain ⟨E_star, hE, hfE⟩ := intermediate_value_Icc' h21 (hcont.mono hsub) ⟨hf1_lt.le, hm_lt_f2.le⟩; exact ⟨E_star, hsub hE, hfE⟩
    obtain ⟨E_star, hE_mem, hfE⟩ := hroot_ex; let Qm : Polynomial ℝ := P - Polynomial.C ((m : ℝ) * δ) * D
    by_cases hQm0 : Qm = 0
    · have hev : ∀ E ∈ Set.Icc a b, f E = (m : ℝ) * δ := fun E hE => by
        have h0 := congrArg (Polynomial.eval E) hQm0; simp only [Qm, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero] at h0
        exact (div_eq_iff (hD E hE)).2 (sub_eq_zero.1 h0)
      linarith [hev E₁ h1, hev E₂ h2]
    · have hroot : Qm.IsRoot E_star := by
        simp only [Polynomial.IsRoot, Qm, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; exact sub_eq_zero.2 ((div_eq_iff (hD E_star hE_mem)).1 hfE)
      let k : ℕ := (m + (K_grid : ℤ)).toNat
      have hk_eq : ((k : ℤ) - (K_grid : ℤ) : ℝ) = (m : ℝ) := by
        have h1' : (k : ℤ) = m + (K_grid : ℤ) := Int.toNat_of_nonneg (by omega)
        have h2' : (k : ℤ) - (K_grid : ℤ) = m := by omega
        exact_mod_cast h2'
      have hk_lt : k < 2 * K_grid + 1 := by omega
      have hmem : E_star ∈ rationalLevelCuts P D K_grid δ := by
        unfold rationalLevelCuts; rw [Finset.mem_biUnion]
        refine ⟨k, Finset.mem_range.2 hk_lt, Multiset.mem_toFinset.2 ?_⟩
        rw [hk_eq]; exact (Polynomial.mem_roots hQm0).2 hroot
      exact havoid E_star hE_mem hmem
  intro E₁ h1 E₂ h2; change |f E₁ - f E₂| ≤ δ
  exact abs_le.2 ⟨by linarith [hstep E₁ h1 E₂ h2], by linarith [hstep E₂ h2 E₁ h1]⟩
/-- All real-and-imaginary level cuts for the active `S × S` block of `(M₀ - E I)⁻¹`. -/
def activeResolventCuts {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (S : Finset ι) (K_grid : ℕ) (δ : ℝ) : Finset ℝ := (S ×ˢ S).biUnion fun p =>
    rationalLevelCuts (resolventReNumPoly M₀ p.1 p.2) (resolventDenPoly M₀) K_grid δ ∪
    rationalLevelCuts (resolventImNumPoly M₀ p.1 p.2) (resolventDenPoly M₀) K_grid δ
/-- **Active Resolvent Cut Count & Operator-Norm Oscillation Theorem**: 1. Total interior cuts `≤ 4 |S|² (2 K_grid + 1) |ι|` (polynomial in `t⁻¹`, independent of pole spacing). 2. On any cut-free, pole-free cell `[a, b]` with entry bound `≤ K_grid δ`, `‖((M₀ - E₁ I)⁻¹ - (M₀ - E₂ I)⁻¹)_{SS}‖_op ≤ √2 |S| δ`. -/
theorem resolvent_opNorm_oscillation_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (S : Finset ι) (K_grid : ℕ) {a b δ : ℝ} (hδ : 0 < δ)
    (hinv : ∀ E ∈ Set.Icc a b, IsUnit (M₀ - (E : ℂ) • 1).det) (hbd : ∀ E ∈ Set.Icc a b, ∀ i ∈ S, ∀ j ∈ S, ‖((M₀ - (E : ℂ) • 1)⁻¹) i j‖ ≤ (K_grid : ℝ) * δ)
    (havoid : ∀ E ∈ Set.Icc a b, E ∉ activeResolventCuts M₀ S K_grid δ) : (activeResolventCuts M₀ S K_grid δ).card ≤ 4 * S.card ^ 2 * (2 * K_grid + 1) * Fintype.card ι ∧
    ∀ E₁ ∈ Set.Icc a b, ∀ E₂ ∈ Set.Icc a b, Traces.OpNormLe (Traces.submat ((M₀ - (E₁ : ℂ) • 1)⁻¹ - (M₀ - (E₂ : ℂ) • 1)⁻¹) S S) (Real.sqrt 2 * (S.card : ℝ) * δ) := by
  obtain ⟨hDdeg, hAdeg, hBdeg, hrat⟩ := resolvent_re_im_rational M₀
  have hcard : (activeResolventCuts M₀ S K_grid δ).card ≤ 4 * S.card ^ 2 * (2 * K_grid + 1) * Fintype.card ι := by
    unfold activeResolventCuts
    calc ((S ×ˢ S).biUnion _).card
        ≤ ∑ p ∈ S ×ˢ S, (rationalLevelCuts (resolventReNumPoly M₀ p.1 p.2) (resolventDenPoly M₀) K_grid δ ∪
            rationalLevelCuts (resolventImNumPoly M₀ p.1 p.2) (resolventDenPoly M₀) K_grid δ).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S ×ˢ S, (4 * (2 * K_grid + 1) * Fintype.card ι) := Finset.sum_le_sum fun p _ => by
          have h1 := (card_rationalLevelCuts_le (resolventReNumPoly M₀ p.1 p.2) (resolventDenPoly M₀) K_grid δ).trans
            (Nat.mul_le_mul_left _ (max_le (hAdeg p.1 p.2) hDdeg))
          have h2 := (card_rationalLevelCuts_le (resolventImNumPoly M₀ p.1 p.2) (resolventDenPoly M₀) K_grid δ).trans
            (Nat.mul_le_mul_left _ (max_le (hBdeg p.1 p.2) hDdeg))
          have hu := Finset.card_union_le
            (rationalLevelCuts (resolventReNumPoly M₀ p.1 p.2) (resolventDenPoly M₀) K_grid δ)
            (rationalLevelCuts (resolventImNumPoly M₀ p.1 p.2) (resolventDenPoly M₀) K_grid δ)
          calc _ ≤ (2 * K_grid + 1) * (2 * Fintype.card ι) + (2 * K_grid + 1) * (2 * Fintype.card ι) := hu.trans (Nat.add_le_add h1 h2)
            _ = 4 * (2 * K_grid + 1) * Fintype.card ι := by ring
      _ = 4 * S.card ^ 2 * (2 * K_grid + 1) * Fintype.card ι := by simp [Finset.card_product]; ring
  refine ⟨hcard, fun E₁ h1 E₂ h2 => ?_⟩
  have hhs : Traces.hsNorm (Traces.submat ((M₀ - (E₁ : ℂ) • 1)⁻¹ - (M₀ - (E₂ : ℂ) • 1)⁻¹) S S) ≤ Real.sqrt 2 * (S.card : ℝ) * δ := by
    rw [Traces.hsNorm, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * (S.card : ℝ) * δ)]
    refine Real.sqrt_le_sqrt ?_
    unfold Traces.hsNormSq
    have hent : ∀ i j : {x // x ∈ S}, ‖Traces.submat ((M₀ - (E₁ : ℂ) • 1)⁻¹ - (M₀ - (E₂ : ℂ) • 1)⁻¹) S S i j‖ ^ 2 ≤ 2 * δ ^ 2 := fun i j => by
      have hav_re : ∀ E ∈ Set.Icc a b, E ∉ rationalLevelCuts (resolventReNumPoly M₀ i.1 j.1) (resolventDenPoly M₀) K_grid δ :=
        fun E hE hmem => havoid E hE (Finset.mem_biUnion.2 ⟨(i.1, j.1), Finset.mem_product.2 ⟨i.2, j.2⟩, Finset.mem_union_left _ hmem⟩)
      have hav_im : ∀ E ∈ Set.Icc a b, E ∉ rationalLevelCuts (resolventImNumPoly M₀ i.1 j.1) (resolventDenPoly M₀) K_grid δ :=
        fun E hE hmem => havoid E hE (Finset.mem_biUnion.2 ⟨(i.1, j.1), Finset.mem_product.2 ⟨i.2, j.2⟩, Finset.mem_union_right _ hmem⟩)
      have hre := rational_oscillation_le_of_avoid_cuts (resolventReNumPoly M₀ i.1 j.1) (resolventDenPoly M₀) K_grid
        hδ (fun E hE => (hrat E (hinv E hE)).1.ne')
        (fun E hE => by rw [← ((hrat E (hinv E hE)).2 i.1 j.1).1]; exact (Complex.abs_re_le_norm _).trans (hbd E hE i.1 i.2 j.1 j.2))
        hav_re E₁ h1 E₂ h2
      have him := rational_oscillation_le_of_avoid_cuts (resolventImNumPoly M₀ i.1 j.1) (resolventDenPoly M₀) K_grid
        hδ (fun E hE => (hrat E (hinv E hE)).1.ne')
        (fun E hE => by rw [← ((hrat E (hinv E hE)).2 i.1 j.1).2]; exact (Complex.abs_im_le_norm _).trans (hbd E hE i.1 i.2 j.1 j.2))
        hav_im E₁ h1 E₂ h2
      rw [← ((hrat E₁ (hinv E₁ h1)).2 i.1 j.1).1, ← ((hrat E₂ (hinv E₂ h2)).2 i.1 j.1).1] at hre; rw [← ((hrat E₁ (hinv E₁ h1)).2 i.1 j.1).2, ← ((hrat E₂ (hinv E₂ h2)).2 i.1 j.1).2] at him
      have hsq : ‖((M₀ - (E₁ : ℂ) • 1)⁻¹ - (M₀ - (E₂ : ℂ) • 1)⁻¹) i.1 j.1‖ ^ 2 = ((((M₀ - (E₁ : ℂ) • 1)⁻¹) i.1 j.1).re - (((M₀ - (E₂ : ℂ) • 1)⁻¹) i.1 j.1).re) ^ 2 +
          ((((M₀ - (E₁ : ℂ) • 1)⁻¹) i.1 j.1).im - (((M₀ - (E₂ : ℂ) • 1)⁻¹) i.1 j.1).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      dsimp only [Traces.submat]; rw [hsq]
      have h1sq : ((((M₀ - (E₁ : ℂ) • 1)⁻¹) i.1 j.1).re - (((M₀ - (E₂ : ℂ) • 1)⁻¹) i.1 j.1).re) ^ 2 ≤ δ ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hδ])
      have h2sq : ((((M₀ - (E₁ : ℂ) • 1)⁻¹) i.1 j.1).im - (((M₀ - (E₂ : ℂ) • 1)⁻¹) i.1 j.1).im) ^ 2 ≤ δ ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hδ])
      linarith
    calc ∑ i : {x // x ∈ S}, ∑ j : {x // x ∈ S}, ‖Traces.submat ((M₀ - (E₁ : ℂ) • 1)⁻¹ - (M₀ - (E₂ : ℂ) • 1)⁻¹) S S i j‖ ^ 2
        ≤ ∑ _i : {x // x ∈ S}, ∑ _j : {x // x ∈ S}, (2 * δ ^ 2) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
      _ = (Real.sqrt 2 * (S.card : ℝ) * δ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  exact Traces.opNormLe_mono (Traces.opNormLe_hsNorm _) hhs
/-- **Instantiated `t^{6000}` / `t^{10000}` Active Resolvent Oscillation Bound**: taking `δ = t^D / (4 * max |S| 1)` gives `‖(G(E₁) - G(E₂))_{SS}‖_op ≤ t^D` (for both `D = 6000` and `D = 10000`). -/
theorem resolvent_opNorm_oscillation_tPow {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ : Matrix ι ι ℂ) (S : Finset ι) (D_exp K_grid : ℕ) {a b t : ℝ} (ht : 0 < t)
    (hinv : ∀ E ∈ Set.Icc a b, IsUnit (M₀ - (E : ℂ) • 1).det) (hbd : ∀ E ∈ Set.Icc a b, ∀ i ∈ S, ∀ j ∈ S,
      ‖((M₀ - (E : ℂ) • 1)⁻¹) i j‖ ≤ (K_grid : ℝ) * (t ^ D_exp / (4 * (max S.card 1 : ℝ))))
    (havoid : ∀ E ∈ Set.Icc a b, E ∉ activeResolventCuts M₀ S K_grid (t ^ D_exp / (4 * (max S.card 1 : ℝ)))) : ∀ E₁ ∈ Set.Icc a b, ∀ E₂ ∈ Set.Icc a b,
      Traces.OpNormLe (Traces.submat ((M₀ - (E₁ : ℂ) • 1)⁻¹ - (M₀ - (E₂ : ℂ) • 1)⁻¹) S S) (t ^ D_exp) := by
  let δ : ℝ := t ^ D_exp / (4 * (max S.card 1 : ℝ))
  have hm_pos : (0 : ℝ) < (max S.card 1 : ℝ) := by positivity
  have hδ : 0 < δ := by positivity
  have hmain := (resolvent_opNorm_oscillation_le M₀ S K_grid hδ hinv hbd havoid).2; intro E₁ h1 E₂ h2
  refine Traces.opNormLe_mono (hmain E₁ h1 E₂ h2) ?_
  have hs2 : Real.sqrt 2 ≤ 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hSm : (S.card : ℝ) ≤ (max S.card 1 : ℝ) := by exact_mod_cast le_max_left S.card 1
  calc Real.sqrt 2 * (S.card : ℝ) * δ
      ≤ 4 * (max S.card 1 : ℝ) * δ := mul_le_mul_of_nonneg_right (mul_le_mul hs2 hSm (Nat.cast_nonneg _) (by norm_num)) hδ.le
    _ = t ^ D_exp := by dsimp only [δ]; field_simp [hm_pos.ne']
/-- **Woodbury Divisor Transfer & Prefix Resolvent Comparison**, reusing `AndersonTools.Replay.woodbury_resolvent_inv`. -/
theorem woodbury_divisor_and_prefix_transfer {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S] (G₀_QQ Ghat_QQ : Matrix Q Q ℂ) (G₀_QS Ghat_QS : Matrix Q S ℂ)
    (G₀_SQ Ghat_SQ : Matrix S Q ℂ) (G₀_SS Ghat_SS V Vhat Dhat_inv : Matrix S S ℂ) {C_div C_G C_V ε_G ε_V : ℝ} (hCdiv : 0 ≤ C_div) (hCG : 0 ≤ C_G) (hCV : 0 ≤ C_V)
    (hεG : 0 ≤ ε_G) (hεV : 0 ≤ ε_V) (hDhat_l : Dhat_inv * (1 + Ghat_SS * Vhat) = 1) (hDhat_op : Traces.OpNormLe Dhat_inv C_div)
    (hGhat_QS : Traces.OpNormLe Ghat_QS C_G) (hG0_SQ : Traces.OpNormLe G₀_SQ C_G)
    (hGhat_SS : Traces.OpNormLe Ghat_SS C_G) (hV_op : Traces.OpNormLe V C_V) (hVhat_op : Traces.OpNormLe Vhat C_V)
    (hdQQ : Traces.OpNormLe (G₀_QQ - Ghat_QQ) ε_G) (hdQS : Traces.OpNormLe (G₀_QS - Ghat_QS) ε_G)
    (hdSQ : Traces.OpNormLe (G₀_SQ - Ghat_SQ) ε_G) (hdSS : Traces.OpNormLe (G₀_SS - Ghat_SS) ε_G) (hdV : Traces.OpNormLe (V - Vhat) ε_V) (hsmall : C_div * (ε_G * C_V + C_G * ε_V) ≤ 1 / 2) :
    let ε_A : ℝ := ε_G * C_V + C_G * ε_V
    IsUnit (1 + G₀_SS * V).det ∧ Traces.OpNormLe (1 + G₀_SS * V)⁻¹ (2 * C_div) ∧ Traces.OpNormLe ((1 + G₀_SS * V)⁻¹ - Dhat_inv) (2 * C_div ^ 2 * ε_A) ∧ Traces.OpNormLe
      ((G₀_QQ - G₀_QS * V * (1 + G₀_SS * V)⁻¹ * G₀_SQ) - (Ghat_QQ - Ghat_QS * Vhat * Dhat_inv * Ghat_SQ)) (ε_G + ε_G * C_V * (2 * C_div) * C_G + C_G * ε_V * (2 * C_div) * C_G +
       C_G * C_V * (2 * C_div ^ 2 * ε_A) * C_G + C_G * C_V * C_div * ε_G) := by
  intro ε_A
  have hεA : 0 ≤ ε_A := by positivity
  have hdA : Traces.OpNormLe (G₀_SS * V - Ghat_SS * Vhat) ε_A := by
    have heq : G₀_SS * V - Ghat_SS * Vhat = (G₀_SS - Ghat_SS) * V + Ghat_SS * (V - Vhat) := by simp [Matrix.sub_mul, Matrix.mul_sub]
    rw [heq]; exact Traces.opNormLe_add (Traces.opNormLe_mul hdSS hV_op) (Traces.opNormLe_mul hGhat_SS hdV)
  have hunit : IsUnit (1 + G₀_SS * V).det := by
    apply isUnit_det_of_mulVec_injective; intro v hv
    have hmul : (Dhat_inv * (1 + G₀_SS * V)) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have hdec : Dhat_inv * (1 + G₀_SS * V) = 1 + Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat) := by
      have : 1 + G₀_SS * V = (1 + Ghat_SS * Vhat) + (G₀_SS * V - Ghat_SS * Vhat) := by abel
      rw [this, Matrix.mul_add, hDhat_l]
    rw [hdec, Matrix.add_mulVec, Matrix.one_mulVec] at hmul; have hneg : v = -((Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat)) *ᵥ v) := eq_neg_of_add_eq_zero_left hmul
    have hv_le : Traces.vecNorm v ≤ (1 / 2) * Traces.vecNorm v := by
      have h1 := (Traces.opNormLe_mul hDhat_op hdA).2 v
      have hn : Traces.vecNorm (-((Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat)) *ᵥ v)) = Traces.vecNorm ((Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat)) *ᵥ v) := by
        simpa using Traces.vecNorm_smul (-1 : ℂ) _
      conv_lhs => rw [hneg]
      rw [hn]; exact h1.trans (mul_le_mul_of_nonneg_right hsmall (Traces.vecNorm_nonneg v))
    have hsq0 : Traces.vecNormSq v = 0 := by
      rw [← Traces.vecNorm_sq, show Traces.vecNorm v = 0 by linarith [Traces.vecNorm_nonneg v]]; norm_num
    funext i; exact norm_eq_zero.1 (sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsq0 i (Finset.mem_univ i)))
  have hinv_diff_eq : (1 + G₀_SS * V)⁻¹ - Dhat_inv = -Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat) * (1 + G₀_SS * V)⁻¹ := by
    have h1 := Matrix.mul_nonsing_inv (1 + G₀_SS * V) hunit
    calc (1 + G₀_SS * V)⁻¹ - Dhat_inv
        = (Dhat_inv * (1 + Ghat_SS * Vhat)) * (1 + G₀_SS * V)⁻¹ - Dhat_inv * ((1 + G₀_SS * V) * (1 + G₀_SS * V)⁻¹) := by rw [hDhat_l, Matrix.one_mul, h1, Matrix.mul_one]
      _ = Dhat_inv * (((1 + Ghat_SS * Vhat) - (1 + G₀_SS * V)) * (1 + G₀_SS * V)⁻¹) := by simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = -Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat) * (1 + G₀_SS * V)⁻¹ := by
          rw [show (1 + Ghat_SS * Vhat) - (1 + G₀_SS * V) = -(G₀_SS * V - Ghat_SS * Vhat) by abel]
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hinv_op : Traces.OpNormLe (1 + G₀_SS * V)⁻¹ (2 * C_div) := by
    refine ⟨by positivity, fun v => ?_⟩
    have hrew : (1 + G₀_SS * V)⁻¹ *ᵥ v = Dhat_inv *ᵥ v + (-Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat)) *ᵥ ((1 + G₀_SS * V)⁻¹ *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]; congr 1; exact eq_add_of_sub_eq' hinv_diff_eq
    have hneg_op : Traces.OpNormLe (-Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat)) (1 / 2) := by
      have h1 := Traces.opNormLe_mul hDhat_op hdA
      refine ⟨by norm_num, fun w => ?_⟩
      rw [Matrix.neg_mul, Matrix.neg_mulVec]
      have hn : Traces.vecNorm (-((Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat)) *ᵥ w)) = Traces.vecNorm ((Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat)) *ᵥ w) := by
        simpa using Traces.vecNorm_smul (-1 : ℂ) _
      rw [hn]; exact (h1.2 w).trans (mul_le_mul_of_nonneg_right hsmall (Traces.vecNorm_nonneg w))
    have hle : Traces.vecNorm ((1 + G₀_SS * V)⁻¹ *ᵥ v) ≤ Traces.vecNorm (Dhat_inv *ᵥ v) + Traces.vecNorm ((-Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat)) *ᵥ ((1 + G₀_SS * V)⁻¹ *ᵥ v)) := by
      conv_lhs => rw [hrew]
      exact Traces.vecNorm_add_le (Dhat_inv *ᵥ v)
        ((-Dhat_inv * (G₀_SS * V - Ghat_SS * Vhat)) *ᵥ ((1 + G₀_SS * V)⁻¹ *ᵥ v))
    linarith [hle, hDhat_op.2 v, hneg_op.2 ((1 + G₀_SS * V)⁻¹ *ᵥ v)]
  have hdiff_inv_op : Traces.OpNormLe ((1 + G₀_SS * V)⁻¹ - Dhat_inv) (2 * C_div ^ 2 * ε_A) := by
    rw [hinv_diff_eq]
    have hnegD : Traces.OpNormLe (-Dhat_inv) C_div := ⟨hCdiv, fun w => by
      rw [Matrix.neg_mulVec]; have hn : Traces.vecNorm (-(Dhat_inv *ᵥ w)) = Traces.vecNorm (Dhat_inv *ᵥ w) := by simpa using Traces.vecNorm_smul (-1 : ℂ) _
      rw [hn]; exact hDhat_op.2 w⟩
    exact Traces.opNormLe_mono (Traces.opNormLe_mul (Traces.opNormLe_mul hnegD hdA) hinv_op) (by ring_nf; rfl)
  refine ⟨hunit, hinv_op, hdiff_inv_op, ?_⟩
  let Dinv := (1 + G₀_SS * V)⁻¹
  have htelesc : (G₀_QQ - G₀_QS * V * Dinv * G₀_SQ) - (Ghat_QQ - Ghat_QS * Vhat * Dhat_inv * Ghat_SQ) = (G₀_QQ - Ghat_QQ) + (-((G₀_QS - Ghat_QS) * V * Dinv * G₀_SQ) +
       (-(Ghat_QS * (V - Vhat) * Dinv * G₀_SQ) + (-(Ghat_QS * Vhat * (Dinv - Dhat_inv) * G₀_SQ) + (-(Ghat_QS * Vhat * Dhat_inv * (G₀_SQ - Ghat_SQ)))))) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hop_neg : ∀ {A : Matrix Q Q ℂ} {c : ℝ}, Traces.OpNormLe A c → Traces.OpNormLe (-A) c := fun {A} {_} hA => ⟨hA.1, fun w => by
      rw [Matrix.neg_mulVec]; have hn : Traces.vecNorm (-(A *ᵥ w)) = Traces.vecNorm (A *ᵥ w) := by simpa using Traces.vecNorm_smul (-1 : ℂ) _
      rw [hn]; exact hA.2 w⟩
  rw [htelesc]; have h1 := hop_neg (Traces.opNormLe_mul (Traces.opNormLe_mul (Traces.opNormLe_mul hdQS hV_op) hinv_op) hG0_SQ)
  have h2 := hop_neg (Traces.opNormLe_mul (Traces.opNormLe_mul (Traces.opNormLe_mul hGhat_QS hdV) hinv_op) hG0_SQ)
  have h3 := hop_neg (Traces.opNormLe_mul (Traces.opNormLe_mul (Traces.opNormLe_mul hGhat_QS hVhat_op) hdiff_inv_op) hG0_SQ)
  have h4 := hop_neg (Traces.opNormLe_mul (Traces.opNormLe_mul (Traces.opNormLe_mul hGhat_QS hVhat_op) hDhat_op) hdSQ)
  exact Traces.opNormLe_mono (Traces.opNormLe_add hdQQ (Traces.opNormLe_add h1 (Traces.opNormLe_add h2 (Traces.opNormLe_add h3 h4))))
    (by ring_nf; rfl)
/-- Backward passive Woodbury identity: `(1 + G₀ V)⁻¹ = 1 - G V`, directly reusing `AndersonTools.Replay.woodbury_resolvent_inv`. -/
theorem woodbury_passive_divisor_opNormLe {S : Type*} [Fintype S] [DecidableEq S] (G₀ G V : Matrix S S ℂ) {C_GV : ℝ} (hres : (1 + G₀ * V) * G = G₀) (hGV : Traces.OpNormLe (G * V) C_GV) :
    Traces.OpNormLe (1 + G₀ * V)⁻¹ (1 + C_GV) := by
  rw [Replay.woodbury_resolvent_inv G₀ G V hres]
  have h1 : Traces.OpNormLe (1 : Matrix S S ℂ) 1 := ⟨zero_le_one, fun v => by simp⟩
  have h2 : Traces.OpNormLe (-(G * V)) C_GV := ⟨hGV.1, fun v => by
    rw [Matrix.neg_mulVec]; have hn : Traces.vecNorm (-((G * V) *ᵥ v)) = Traces.vecNorm ((G * V) *ᵥ v) := by simpa using Traces.vecNorm_smul (-1 : ℂ) _
    rw [hn]; exact hGV.2 v⟩
  simpa [sub_eq_add_neg] using Traces.opNormLe_add h1 h2

end RationalEnergyCuts

/-!
================================================================================
## Section 4: Local Witnesses, Pending Ancestry Recursion, Feasible-Ancestor
## Cylinders & Simultaneous Path Survival
================================================================================
-/
section PendingAncestryAndPaths

/-! ### 4A. Disjoint-Support Independence on `Replay.FiniteProductSpace` -/
private lemma eventProb_union_le {Coord : Type*} [Fintype Coord] [DecidableEq Coord] {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val) (E₁ E₂ : Finset ((i : Coord) → Val i)) : P.eventProb (E₁ ∪ E₂) ≤ P.eventProb E₁ + P.eventProb E₂ := by
  unfold Replay.FiniteProductSpace.eventProb; linarith [Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := P.prob), Finset.sum_nonneg (s := E₁ ∩ E₂) fun ω _ => P.prob_nonneg ω]
/-- Event `E` on a finite product space depends only on coordinates in `S`. -/
def dependsOnlyOn {Coord : Type*} {Val : Coord → Type*} (S : Finset Coord) (E : Finset ((i : Coord) → Val i)) : Prop :=
  ∀ ω₁ ω₂ : (i : Coord) → Val i, (∀ i ∈ S, ω₁ i = ω₂ i) → (ω₁ ∈ E ↔ ω₂ ∈ E)
/-- Exact independence of two events with disjoint coordinate supports in `Replay.FiniteProductSpace`, reusing `AndersonTools.Replay.FiniteProductSpace.eventProb_cylinder_inter_unread`. -/
theorem eventProb_inter_disjoint_supp {Coord : Type*} [Fintype Coord] [DecidableEq Coord] {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val) {S₁ S₂ : Finset Coord} (hdisj : Disjoint S₁ S₂) (E₁ E₂ : Finset ((i : Coord) → Val i)) (h1 : dependsOnlyOn S₁ E₁) (h2 : dependsOnlyOn S₂ E₂) :
    P.eventProb (E₁ ∩ E₂) = P.eventProb E₁ * P.eventProb E₂ := by
  by_cases hne : Nonempty ((i : Coord) → Val i)
  · obtain ⟨ω₀⟩ := hne; let ext : ((i : {x // x ∈ S₁}) → Val i.1) → ((i : Coord) → Val i) := fun a i => if hi : i ∈ S₁ then a ⟨i, hi⟩ else ω₀ i
    let A : Finset ((i : {x // x ∈ S₁}) → Val i.1) := Finset.univ.filter fun a => ext a ∈ E₁
    have hE1_eq : E₁ = A.biUnion fun a => Replay.FiniteProductSpace.cylinder S₁ (ext a) := by
      ext ω; simp only [A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Replay.FiniteProductSpace.cylinder]; constructor
      · intro hω
        refine ⟨fun i => ω i.1, ?_, fun i hi => by simp [ext, hi]⟩
        exact (h1 (ext fun i => ω i.1) ω fun i hi => by simp [ext, hi]).2 hω
      · rintro ⟨a, ha, hmatch⟩
        exact (h1 (ext a) ω fun i hi => (hmatch i hi).symm).1 ha
    have hpair : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (Replay.FiniteProductSpace.cylinder S₁ (ext a₁)) (Replay.FiniteProductSpace.cylinder S₁ (ext a₂)) := by
      intro a₁ _ a₂ _ hne'
      refine Finset.disjoint_left.2 fun ω hω1 hω2 => hne' (funext fun ⟨i, hi⟩ => ?_)
      have m1 := (Finset.mem_filter.1 hω1).2 i hi; have m2 := (Finset.mem_filter.1 hω2).2 i hi; simp only [ext, hi, ↓reduceDIte] at m1 m2; exact m1.symm.trans m2
    have hE12_eq : E₁ ∩ E₂ = A.biUnion fun a => Replay.FiniteProductSpace.cylinder S₁ (ext a) ∩ E₂ := by
      rw [hE1_eq]; ext ω; simp only [Finset.mem_inter, Finset.mem_biUnion]; exact ⟨fun ⟨⟨a, ha, h1'⟩, h2'⟩ => ⟨a, ha, h1', h2'⟩, fun ⟨a, ha, h1', h2'⟩ => ⟨⟨a, ha, h1'⟩, h2'⟩⟩
    have hpair12 : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (Replay.FiniteProductSpace.cylinder S₁ (ext a₁) ∩ E₂)
          (Replay.FiniteProductSpace.cylinder S₁ (ext a₂) ∩ E₂) :=
      fun a₁ h1' a₂ h2' hne' => (hpair a₁ h1' a₂ h2' hne').mono Finset.inter_subset_left Finset.inter_subset_left
    have hunread : ∀ ω₁ ω₂ : (i : Coord) → Val i, (∀ i, i ∉ S₁ → ω₁ i = ω₂ i) → (ω₁ ∈ E₂ ↔ ω₂ ∈ E₂) := fun ω₁ ω₂ h => h2 ω₁ ω₂ fun i hi => h i (Finset.disjoint_right.1 hdisj hi)
    have hprob1 : P.eventProb E₁ = ∑ a ∈ A, P.eventProb (Replay.FiniteProductSpace.cylinder S₁ (ext a)) := by
      unfold Replay.FiniteProductSpace.eventProb; rw [hE1_eq, Finset.sum_biUnion hpair]
    have hprob12 : P.eventProb (E₁ ∩ E₂) = ∑ a ∈ A, P.eventProb (Replay.FiniteProductSpace.cylinder S₁ (ext a) ∩ E₂) := by
      unfold Replay.FiniteProductSpace.eventProb; rw [hE12_eq, Finset.sum_biUnion hpair12]
    rw [hprob12, hprob1, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => P.eventProb_cylinder_inter_unread S₁ (ext a) E₂ hunread
  · have hemp : ∀ E : Finset ((i : Coord) → Val i), P.eventProb E = 0 := fun E => Finset.sum_eq_zero fun ω _ => (hne ⟨ω⟩).elim
    rw [hemp, hemp, zero_mul]
/-- Product probability identity for finitely many events with pairwise disjoint coordinate supports. -/
theorem eventProb_biInter_disjoint_supp {Coord α : Type*} [Fintype Coord] [DecidableEq Coord] [DecidableEq α] {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val) (I : Finset α) (supp : α → Finset Coord) (E : α → Finset ((i : Coord) → Val i)) (hdisj : (I : Set α).PairwiseDisjoint supp)
    (hdep : ∀ a ∈ I, dependsOnlyOn (supp a) (E a)) : P.eventProb (Finset.univ.filter fun ω => ∀ a ∈ I, ω ∈ E a) = ∏ a ∈ I, P.eventProb (E a) := by
  induction I using Finset.induction with
  | empty => simp [Replay.FiniteProductSpace.eventProb, P.sum_prob_eq_one]
  | insert b s hb ih =>
    have hsplit : (Finset.univ.filter fun ω => ∀ a ∈ insert b s, ω ∈ E a) = E b ∩ (Finset.univ.filter fun ω => ∀ a ∈ s, ω ∈ E a) := by ext ω; simp [Finset.mem_inter, Finset.mem_filter]
    have hdisj_bs : Disjoint (supp b) (s.biUnion supp) := by
      rw [Finset.disjoint_biUnion_right]; exact fun a ha => hdisj (Finset.mem_insert_self b s) (Finset.mem_insert_of_mem ha) (fun h => hb (h ▸ ha))
    have hdep_s : dependsOnlyOn (s.biUnion supp) (Finset.univ.filter fun ω => ∀ a ∈ s, ω ∈ E a) := fun ω₁ ω₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact forall₂_congr fun a ha => hdep a (Finset.mem_insert_of_mem ha) ω₁ ω₂ fun i hi => h i (Finset.mem_biUnion.2 ⟨a, ha, hi⟩)
    rw [hsplit, eventProb_inter_disjoint_supp P hdisj_bs _ _ (hdep b (Finset.mem_insert_self b s)) hdep_s, Finset.prod_insert hb, ih (hdisj.subset (Finset.subset_insert b s))
        (fun a ha => hdep a (Finset.mem_insert_of_mem ha))]

/-! ### 4B. Flip Tail Bound & Spatial Count Alarm Product Bound -/
/-- Elementary binary flip probability bound `flipProb q n ≤ q^n / 2`. -/
lemma flipProb_le_half_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : Replay.flipProb q n ≤ q ^ n / 2 := by
  unfold Replay.flipProb; have hden : 0 < 1 - q ^ (n + 1) := Replay.one_sub_pow_pos hq0 hq1 (Nat.succ_pos n); have hnum_nn : 0 ≤ 1 - q ^ n := Replay.one_sub_pow_nonneg hq0.le hq1.le n
  have hle1 : (1 - q ^ n) / (1 - q ^ (n + 1)) ≤ 1 := (div_le_one hden).2 (Replay.one_sub_pow_lt_succ hq0 hq1 n).le
  have hle_sqrt : (1 - q ^ n) / (1 - q ^ (n + 1)) ≤ Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1))) := by
    have hr_nn : 0 ≤ (1 - q ^ n) / (1 - q ^ (n + 1)) := div_nonneg hnum_nn hden.le
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hdiff : 1 - (1 - q ^ n) / (1 - q ^ (n + 1)) ≤ q ^ n := by
    rw [show 1 - (1 - q ^ n) / (1 - q ^ (n + 1)) = (1 - q) * q ^ n / (1 - q ^ (n + 1)) by
      field_simp [hden.ne']; rw [pow_succ]; ring]
    have hq_le : q ^ (n + 1) ≤ q := by rw [pow_succ']; exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) hq0.le).trans_eq (mul_one q)
    exact (div_le_iff₀ hden).2 (by nlinarith [pow_nonneg hq0.le n])
  linarith
/-- Tail sum of flip probabilities across stages `n ∈ [j-1, m)`. -/
theorem sum_flipProb_tail_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j m : ℕ) : ∑ n ∈ Finset.Ico (j - 1) m, Replay.flipProb q n ≤ q ^ (j - 1) / (2 * (1 - q)) := by
  have h1 : ∑ n ∈ Finset.Ico (j - 1) m, Replay.flipProb q n ≤ (1 / 2) * ∑ n ∈ Finset.Ico (j - 1) m, q ^ n := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ => by linarith [flipProb_le_half_pow hq0 hq1 n]
  have hgeom : ∑ n ∈ Finset.Ico (j - 1) m, q ^ n ≤ q ^ (j - 1) / (1 - q) := by
    rw [Finset.sum_Ico_eq_sum_range,
      show ∑ i ∈ Finset.range (m - (j - 1)), q ^ (j - 1 + i) = q ^ (j - 1) * ∑ i ∈ Finset.range (m - (j - 1)), q ^ i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => pow_add q (j - 1) _,
      geom_sum_eq (ne_of_lt hq1)]
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.2 (ne_of_lt hq1); have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.2 (ne_of_gt hq1)
    rw [show (q ^ (m - (j - 1)) - 1) / (q - 1) = (1 - q ^ (m - (j - 1))) / (1 - q) by field_simp [hq1_ne, h1q_ne]; ring, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hq0.le (m - (j - 1)), pow_nonneg hq0.le (j - 1)]) (sub_pos.2 hq1).le
  calc ∑ n ∈ Finset.Ico (j - 1) m, Replay.flipProb q n
      ≤ (1 / 2) * ∑ n ∈ Finset.Ico (j - 1) m, q ^ n := h1
    _ ≤ (1 / 2) * (q ^ (j - 1) / (1 - q)) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ = q ^ (j - 1) / (2 * (1 - q)) := by have h1q : 1 - q ≠ 0 := sub_ne_zero.2 (ne_of_gt hq1); field_simp [h1q]
private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
/-- **Spatial Count Alarm Product Bound**: requiring `B + 1` distinct flip sites inside a ball `S` has probability `≤ (|S| · p_flip)^{B + 1}`. -/
theorem spatial_count_alarm_prob_le {Coord : Type*} [Fintype Coord] [DecidableEq Coord] {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val) (S : Finset Coord) (B : ℕ) {p_flip : ℝ} (hp : 0 ≤ p_flip) (U : Coord → Finset ((i : Coord) → Val i)) (hdep : ∀ x ∈ S, dependsOnlyOn {x} (U x))
    (hprob : ∀ x ∈ S, P.eventProb (U x) ≤ p_flip) : P.eventProb (Finset.univ.filter fun ω => B + 1 ≤ (S.filter fun x => ω ∈ U x).card) ≤ ((S.card : ℝ) * p_flip) ^ (B + 1) := by
  let E_T : Finset Coord → Finset ((i : Coord) → Val i) := fun T => Finset.univ.filter fun ω => ∀ x ∈ T, ω ∈ U x
  have hcover : (Finset.univ.filter fun ω => B + 1 ≤ (S.filter fun x => ω ∈ U x).card) ⊆ (S.powersetCard (B + 1)).biUnion E_T := fun ω hω => by
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.1 hω).2
    refine Finset.mem_biUnion.2 ⟨T, Finset.mem_powersetCard.2 ⟨hTS.trans (Finset.filter_subset _ _), hTcard⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => (Finset.mem_filter.1 (hTS hx)).2⟩⟩
  calc P.eventProb (Finset.univ.filter fun ω => B + 1 ≤ (S.filter fun x => ω ∈ U x).card)
      ≤ P.eventProb ((S.powersetCard (B + 1)).biUnion E_T) := P.eventProb_mono hcover
    _ ≤ ∑ T ∈ S.powersetCard (B + 1), P.eventProb (E_T T) := P.eventProb_biUnion_le _ _
    _ ≤ ∑ _T ∈ S.powersetCard (B + 1), p_flip ^ (B + 1) := Finset.sum_le_sum fun T hT => by
        obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.1 hT
        have hpd : (T : Set Coord).PairwiseDisjoint (fun x : Coord => ({x} : Finset Coord)) := fun a _ b _ hne => Finset.disjoint_singleton.2 hne
        have heq : P.eventProb (E_T T) = ∏ x ∈ T, P.eventProb (U x) := by
          convert eventProb_biInter_disjoint_supp P T (fun x => {x}) U hpd (fun x hx => hdep x (hTS hx)) using 2
          ext ω; simp [E_T]
        rw [heq]
        calc ∏ x ∈ T, P.eventProb (U x) ≤ ∏ _x ∈ T, p_flip := real_prod_le_prod T _ _ (fun x _ => P.eventProb_nonneg _) (fun x hx => hprob x (hTS hx))
          _ = p_flip ^ (B + 1) := by rw [Finset.prod_const, hTcard]
    _ = ((S.card.choose (B + 1) : ℕ) : ℝ) * p_flip ^ (B + 1) := by simp [Finset.card_powersetCard]
    _ ≤ ((S.card : ℝ) * p_flip) ^ (B + 1) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow S.card (B + 1)) (pow_nonneg hp _)

/-! ### 4C. Greedy Ancestor Separation, Pending Ancestry Recursion & Clearing Mark -/
/-- Greedy extraction of `b` pairwise `> R_excl`-separated ancestors. -/
theorem exists_separated_ancestors {V : Type*} [DecidableEq V] (d : V → V → ℝ) (hdsym : ∀ u v, d u v = d v u) (anc : V → V) {R_excl : ℝ} {M_excl : ℕ} (hd_self : ∀ u, d u u ≤ R_excl)
    (hexcl : ∀ (E : Finset V) (u : V), (E.filter fun w => d u (anc w) ≤ R_excl).card ≤ M_excl) : ∀ (b : ℕ) (E : Finset V), b * M_excl < E.card + M_excl → 1 ≤ M_excl →
      ∃ A ⊆ E.image anc, A.card = b ∧ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → R_excl < d u v := by
  intro b; induction b with
  | zero => intro E _ _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ b ih =>
    intro E hcard hM; rw [Nat.succ_mul] at hcard
    have hEne : E.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v0, hv0⟩ := hEne; let u0 := anc v0; let E' : Finset V := E.filter fun w => ¬ d u0 (anc w) ≤ R_excl
    have hpart : (E.filter fun w => d u0 (anc w) ≤ R_excl).card + E'.card = E.card := by
      have hu : (E.filter fun w => d u0 (anc w) ≤ R_excl) ∪ E' = E := by ext w; simp only [E', Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (E.filter fun w => d u0 (anc w) ≤ R_excl) E' := Finset.disjoint_left.2 fun w h1 h2 => (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hu]
    have hE'_card : b * M_excl < E'.card + M_excl := by have := hexcl E u0; omega
    obtain ⟨A', hA'sub, hA'card, hA'sep⟩ := ih E' hE'_card hM
    have hu0_sep : ∀ a ∈ A', R_excl < d u0 a := fun a ha => by obtain ⟨w, hwE', rfl⟩ := Finset.mem_image.1 (hA'sub ha); exact lt_of_not_ge (Finset.mem_filter.1 hwE').2
    have hu0_not : u0 ∉ A' := fun h => by linarith [hu0_sep u0 h, hd_self u0]
    refine ⟨insert u0 A', ?_, by rw [Finset.card_insert_of_notMem hu0_not, hA'card], ?_⟩
    · intro a ha; rcases Finset.mem_insert.1 ha with rfl | ha'
      · exact Finset.mem_image.2 ⟨v0, hv0, rfl⟩
      · exact (Finset.image_subset_image (Finset.filter_subset _ _)) (hA'sub ha')
    · intro u hu v hv hne
      rcases Finset.mem_insert.1 hu with rfl | hu' <;> rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact absurd rfl hne
      · exact hu0_sep v hv'
      · rw [hdsym]; exact hu0_sep u hu'
      · exact hA'sep u hu' v hv' hne
/-- Single-stage covering union bound for pending sites using disjoint ancestor witness balls. -/
theorem pending_covering_event_prob_le {Coord α β : Type*} [Fintype Coord] [DecidableEq Coord] [DecidableEq α] [DecidableEq β]
    {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)] (P : Replay.FiniteProductSpace Coord Val) (Cov : Finset ((i : Coord) → Val i))
    (Leaves : Finset α) (LeafEv : α → Finset ((i : Coord) → Val i)) (AncLists : Finset (Finset β)) (supp : β → Finset Coord) (Wit : β → Finset ((i : Coord) → Val i))
    (b_j : ℕ) {p_leaf Z_r : ℝ} (hleaf_p : ∀ a ∈ Leaves, P.eventProb (LeafEv a) ≤ p_leaf) (hwit_p : ∀ u, P.eventProb (Wit u) ≤ Z_r) (hwit_dep : ∀ u, dependsOnlyOn (supp u) (Wit u))
    (hlist_ok : ∀ T ∈ AncLists, T.card = b_j ∧ (T : Set β).PairwiseDisjoint supp) (hcover : Cov ⊆ Leaves.biUnion LeafEv ∪
      AncLists.biUnion fun T => Finset.univ.filter fun ω => ∀ u ∈ T, ω ∈ Wit u) : P.eventProb Cov ≤ (Leaves.card : ℝ) * p_leaf + (AncLists.card : ℝ) * Z_r ^ b_j := by
  have h1 : P.eventProb (Leaves.biUnion LeafEv) ≤ (Leaves.card : ℝ) * p_leaf :=
    (P.eventProb_biUnion_le _ _).trans ((Finset.sum_le_sum hleaf_p).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have h2a : ∀ T ∈ AncLists, P.eventProb (Finset.univ.filter fun ω => ∀ u ∈ T, ω ∈ Wit u) ≤ Z_r ^ b_j := fun T hT => by
    obtain ⟨hTcard, hTdisj⟩ := hlist_ok T hT; rw [eventProb_biInter_disjoint_supp P T supp Wit hTdisj (fun u _ => hwit_dep u)]
    exact (real_prod_le_prod T _ _ (fun u _ => P.eventProb_nonneg _) (fun u _ => hwit_p u)).trans_eq
      (by rw [Finset.prod_const, hTcard])
  have h2 : P.eventProb (AncLists.biUnion fun T => Finset.univ.filter fun ω => ∀ u ∈ T, ω ∈ Wit u) ≤ (AncLists.card : ℝ) * Z_r ^ b_j := (P.eventProb_biUnion_le _ _).trans
      ((Finset.sum_le_sum h2a).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  exact (P.eventProb_mono hcover).trans ((eventProb_union_le P _ _).trans (add_le_add h1 h2))
/-- **Pending Ancestry Recursion Induction**: under the two-term recursion `Z_j ≤ L_j + (C_j Z_{r(j)})^{b_j}` (with `r(j) < j`), strong induction yields `Z_j ≤ exp(-A z_j)` uniformly across all clearing stages `j ≤ J`. -/
theorem pending_witness_prob_induction (J : ℕ) (Z z : ℕ → ℝ) (r b : ℕ → ℕ) (L_term C_anc : ℕ → ℝ) {A : ℝ} (hZnn : ∀ j ≤ J, 0 ≤ Z j) (hCnn : ∀ j ≤ J, 0 ≤ C_anc j)
    (hr_lt : ∀ j ≤ J, 0 < b j → r j < j) (hrec : ∀ j ≤ J, Z j ≤ L_term j + if 0 < b j then (C_anc j * Z (r j)) ^ b j else 0) (hL_bd : ∀ j ≤ J, L_term j ≤ (1 / 2) * Real.exp (-(A * z j)))
    (hanc_bd : ∀ j ≤ J, 0 < b j → (C_anc j * Real.exp (-(A * z (r j)))) ^ b j ≤ (1 / 2) * Real.exp (-(A * z j))) : ∀ j ≤ J, Z j ≤ Real.exp (-(A * z j)) := by
  intro j; induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    by_cases hb : 0 < b j
    · have hih : Z (r j) ≤ Real.exp (-(A * z (r j))) := ih (r j) (hr_lt j hj hb) (by have := hr_lt j hj hb; omega)
      have hpow : (C_anc j * Z (r j)) ^ b j ≤ (C_anc j * Real.exp (-(A * z (r j)))) ^ b j := pow_le_pow_left₀ (mul_nonneg (hCnn j hj) (hZnn (r j) (by have := hr_lt j hj hb; omega)))
          (mul_le_mul_of_nonneg_left hih (hCnn j hj)) (b j)
      have hrj := hrec j hj; rw [ite_eq_left hb] at hrj; linarith [hL_bd j hj, hanc_bd j hj hb]
    · have hrj := hrec j hj; rw [ite_eq_right hb, add_zero] at hrj; linarith [hL_bd j hj, Real.exp_pos (-(A * z j))]
/-- **Clearing Mark Probability Bound**. -/
theorem clearing_mark_prob_le {Coord α : Type*} [Fintype Coord] [DecidableEq Coord] [DecidableEq α] {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val) (D_mark : Finset ((i : Coord) → Val i)) (Anchors : Finset α) (AncEv : α → Finset ((i : Coord) → Val i))
    {A z_j : ℝ} (hcover : D_mark ⊆ Anchors.biUnion AncEv) (hanc : ∀ a ∈ Anchors, P.eventProb (AncEv a) ≤ Real.exp (-(A * z_j))) (hcard : (Anchors.card : ℝ) ≤ Real.exp (A * z_j / 2)) :
    P.eventProb D_mark ≤ Real.exp (-(A * z_j / 2)) := by
  calc P.eventProb D_mark ≤ P.eventProb (Anchors.biUnion AncEv) := P.eventProb_mono hcover
    _ ≤ ∑ a ∈ Anchors, P.eventProb (AncEv a) := P.eventProb_biUnion_le _ _
    _ ≤ (Anchors.card : ℝ) * Real.exp (-(A * z_j)) := (Finset.sum_le_sum hanc).trans (by simp)
    _ ≤ Real.exp (A * z_j / 2) * Real.exp (-(A * z_j)) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (-(A * z_j / 2)) := by rw [← Real.exp_add]; congr 1; ring

/-! ### 4D. Feasible-Ancestor Cylinder Trick & Global Discard Bound -/
/-- **Feasible-Ancestor Cylinder Counting Theorem**: conditioning on feasible ancestral transcripts `A_feas ⊆ A_all` using the **entire cylinder** of the completed DAG still enjoys the exact same deterministic `inputBound` multiplicity, directly wiring to `AndersonTools.Replay.FiniteProductSpace.finite_cylinder_counting_lemma` and `AndersonTools.Replay.dag_input_cellCount_le_inputBound`. -/
theorem feasible_ancestor_simultaneous_failure_bound {Coord V α : Type*} [Fintype Coord] [DecidableEq Coord]
    [DecidableEq V] {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)] (P : Replay.FiniteProductSpace Coord Val) (G : Replay.LayeredDAG V) (B : V → ℕ)
    (outCuts : ((i : Coord) → Val i) → V → Finset ℝ) (hstep : ∀ ω v, Replay.cellCount (outCuts ω v) ≤ B v * Replay.cellCount ((G.preds v).biUnion (outCuts ω)))
    (v : V) (A_all A_feas : Finset α) (hsub : A_feas ⊆ A_all) (C Fail : α → Finset ((i : Coord) → Val i)) (FirstAbort : Finset ((i : Coord) → Val i)) {pv : ℝ} (hpv : 0 ≤ pv)
    (hcount_all : ∀ ω, (A_all.filter fun a => ω ∈ C a).card ≤ Replay.cellCount ((G.preds v).biUnion (outCuts ω))) (hfail_feas : ∀ a ∈ A_feas, P.eventProb (Fail a) ≤ pv * P.eventProb (C a))
    (hcover : FirstAbort ⊆ A_feas.biUnion Fail) : P.eventProb FirstAbort ≤ pv * (1 + ∑ w ∈ G.preds v, (Replay.treeBound G B w : ℝ)) := by
  have hmain := P.finite_cylinder_counting_lemma A_feas C Fail FirstAbort
    (fun ω => (A_feas.filter fun a => ω ∈ C a).card) (Replay.inputBound G B v) pv hpv
    (fun _ => rfl)
    (fun ω => ((Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hcount_all ω)).trans (Replay.dag_input_cellCount_le_inputBound G B (outCuts ω) (hstep ω) v))
    hfail_feas hcover
  simpa [Replay.inputBound] using hmain
/-- **Global Discard Probability Bound**. -/
theorem global_discard_prob_le {Coord V : Type*} [Fintype Coord] [DecidableEq Coord] [DecidableEq V] {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val) (L : ℕ) [NeZero L] (GlobalDiscard : Finset ((i : Coord) → Val i)) (PendingJ : Torus3D L → Finset ((i : Coord) → Val i))
    (PostNodes : Finset V) (AbortNode : V → Finset ((i : Coord) → Val i)) {A P_exp z_J z_m C_ab : ℝ} (hP_pos : 0 ≤ Real.exp (-(P_exp * z_J)))
    (hcover : GlobalDiscard ⊆ Finset.univ.biUnion PendingJ ∪ PostNodes.biUnion AbortNode) (hpend : ∀ x : Torus3D L, P.eventProb (PendingJ x) ≤ Real.exp (-(A * z_J)))
    (habort : ∀ v ∈ PostNodes, P.eventProb (AbortNode v) ≤ Real.exp (-(P_exp * z_J))) (hnodes : (PostNodes.card : ℝ) ≤ C_ab * (1 + z_m) * (L : ℝ) ^ 3) : P.eventProb GlobalDiscard ≤
      (L : ℝ) ^ 3 * Real.exp (-(A * z_J)) + C_ab * (1 + z_m) * (L : ℝ) ^ 3 * Real.exp (-(P_exp * z_J)) := by
  have hcardT : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by simp only [Torus3D, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have h1 : P.eventProb (Finset.univ.biUnion PendingJ) ≤ (L : ℝ) ^ 3 * Real.exp (-(A * z_J)) := (P.eventProb_biUnion_le _ _).trans ((Finset.sum_le_sum fun x _ => hpend x).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardT]))
  have h2 : P.eventProb (PostNodes.biUnion AbortNode) ≤ C_ab * (1 + z_m) * (L : ℝ) ^ 3 * Real.exp (-(P_exp * z_J)) := (P.eventProb_biUnion_le _ _).trans ((Finset.sum_le_sum habort).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hnodes hP_pos))
  exact (P.eventProb_mono hcover).trans ((eventProb_union_le P _ _).trans (add_le_add h1 h2))

/-! ### 4E. Deterministic Forward-Path Exclusion & Simultaneous Path-Hitting Survival -/
/-- Forward step on `Torus3D L` with increment in `{e₁, 2e₁, e₁ ± e₂, e₁ ± e₃}`. -/
def IsForwardStep (L : ℕ) [NeZero L] (x y : Torus3D L) : Prop := (y = fun i => x i + if i = 0 then (1 : ZMod L) else 0) ∨ (y = fun i => x i + if i = 0 then (2 : ZMod L) else 0) ∨
  (y = fun i => x i + (if i = 0 then 1 else if i = 1 then 1 else 0)) ∨ (y = fun i => x i + (if i = 0 then 1 else if i = 1 then -1 else 0)) ∨
  (y = fun i => x i + (if i = 0 then 1 else if i = 2 then 1 else 0)) ∨ (y = fun i => x i + (if i = 0 then 1 else if i = 2 then -1 else 0))
/-- Valid forward path of `n` steps starting at `x₀` on `Torus3D L`. -/
def IsForwardPath (L : ℕ) [NeZero L] (x₀ : Torus3D L) (n : ℕ) (γ : Fin (n + 1) → Torus3D L) : Prop := γ 0 = x₀ ∧ ∀ k : Fin n, IsForwardStep L (γ k.castSucc) (γ k.succ)
private lemma forwardStep_props {L : ℕ} [NeZero L] (hL : 3 ≤ L) (T : Finset (Torus3D L)) {x y : Torus3D L} (hstep : IsForwardStep L x y) : torusL1Dist L x y ≤ 2 ∧
    (∃ s : ℕ, (s = 1 ∨ s = 2) ∧ y 0 = x 0 + (s : ZMod L)) ∧ (x ∈ T → y ∈ T → collapsedDist L T x y = 0) := by
  have h1 : ∀ a : ZMod L, zmodDist a (a + 1) = 1 := fun a => (zmodDist_eq_one_iff hL _ _).2 (Or.inl rfl)
  have hm1 : ∀ a : ZMod L, zmodDist a (a + (-1 : ZMod L)) = 1 := fun a => (zmodDist_eq_one_iff hL _ _).2 (Or.inr (by ring))
  have h2_mid : ∀ (m y' : Torus3D L), torusAdj L x m → torusAdj L m y' → x ∈ T → y' ∈ T → collapsedDist L T x y' = 0 := fun m y' hxm hmy hxT hyT => le_antisymm (by
      linarith [collapsedDist_triangle hL T x m y', collapsedDist_eq_zero_of_adj_terminal T hxm (Or.inl hxT),
        collapsedDist_eq_zero_of_adj_terminal T hmy (Or.inr hyT)]) (collapsedDist_nonneg L T x y')
  let m : Torus3D L := fun i => x i + if i = 0 then (1 : ZMod L) else 0
  have hxm : torusAdj L x m := by unfold torusAdj torusL1Dist; rw [Fin.sum_univ_three]; simp [m, zmodDist_self, h1]
  have hfin : ∀ (y' : Torus3D L) (s : ℕ), torusAdj L m y' → (s = 1 ∨ s = 2) → y' 0 = x 0 + (s : ZMod L) →
      torusL1Dist L x y' ≤ 2 ∧ (∃ s' : ℕ, (s' = 1 ∨ s' = 2) ∧ y' 0 = x 0 + (s' : ZMod L)) ∧ (x ∈ T → y' ∈ T → collapsedDist L T x y' = 0) :=
    fun y' s hmy hs h0 => ⟨(torusL1Dist_triangle L x m y').trans (by unfold torusAdj at hxm hmy; omega), ⟨s, hs, h0⟩, h2_mid m y' hxm hmy⟩
  rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by dsimp only [m] at hxm; unfold torusAdj at hxm; omega, ⟨1, Or.inl rfl, by simp⟩, fun hxT _ => collapsedDist_eq_zero_of_adj_terminal T hxm (Or.inl hxT)⟩
  · refine hfin _ 2 ?_ (Or.inr rfl) (by simp)
    unfold torusAdj torusL1Dist; rw [Fin.sum_univ_three]
    have h0 : zmodDist (x 0 + 1) (x 0 + 2) = 1 := by rw [show x 0 + (2 : ZMod L) = (x 0 + 1) + 1 by ring]; exact h1 _
    simp [m, zmodDist_self, h0]
  · exact hfin _ 1 (by unfold torusAdj torusL1Dist; rw [Fin.sum_univ_three]; simp [m, zmodDist_self, h1]) (Or.inl rfl) (by simp)
  · exact hfin _ 1 (by unfold torusAdj torusL1Dist; rw [Fin.sum_univ_three]; simp [m, zmodDist_self, hm1]) (Or.inl rfl) (by simp)
  · exact hfin _ 1 (by unfold torusAdj torusL1Dist; rw [Fin.sum_univ_three]; simp [m, zmodDist_self, h1]) (Or.inl rfl) (by simp)
  · exact hfin _ 1 (by unfold torusAdj torusL1Dist; rw [Fin.sum_univ_three]; simp [m, zmodDist_self, hm1]) (Or.inl rfl) (by simp)
/-- **Deterministic All-Terminal Forward-Path Exclusion**: whenever `4 n + 4 < L` and `d_{T_ret}(x₀, y) ≥ d(x₀, y) / 2 - n / 4`, NO `n`-step forward path starting at `x₀` can lie entirely inside `T_ret`; hence any all-terminal path in `T_ret ∪ T_omit` must hit some site of `T_omit` inside the `ℓ¹` ball `B_{2n}(x₀)`. -/
theorem no_retained_all_terminal_fwdPath {L : ℕ} [NeZero L] (T_ret T_omit : Finset (Torus3D L)) (x₀ : Torus3D L) {n : ℕ} (hn : 0 < n) (hL : 4 * n + 4 < L)
    (hmetric : ∀ y : Torus3D L, (torusL1Dist L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤ collapsedDist L T_ret x₀ y) (γ : Fin (n + 1) → Torus3D L) (hγ : IsForwardPath L x₀ n γ)
    (hall : ∀ k : Fin (n + 1), γ k ∈ T_ret ∪ T_omit) : ∃ v ∈ T_omit, torusL1Dist L x₀ v ≤ 2 * n := by
  have hL3 : 3 ≤ L := by omega
  have hprog : ∀ j : ℕ, (hj : j ≤ n) → torusL1Dist L x₀ (γ ⟨j, by omega⟩) ≤ 2 * j ∧ (∃ s : ℕ, j ≤ s ∧ s ≤ 2 * j ∧ γ ⟨j, by omega⟩ 0 = x₀ 0 + (s : ZMod L)) := by
    intro j; induction j with
    | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, hγ.1]
              exact ⟨by simp [torusL1Dist_self], ⟨0, le_rfl, le_rfl, by simp⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨hd, s, hs1, hs2, hxs⟩ := ih (by omega)
      obtain ⟨hst_d, ⟨ds, hds, hds_eq⟩, _⟩ := forwardStep_props hL3 T_ret (hγ.2 ⟨j, by omega⟩)
      have hst_d' : torusL1Dist L (γ ⟨j, by omega⟩) (γ ⟨j + 1, by omega⟩) ≤ 2 := hst_d
      refine ⟨(torusL1Dist_triangle L x₀ (γ ⟨j, by omega⟩) (γ ⟨j + 1, by omega⟩)).trans (by omega), ⟨s + ds, by rcases hds with rfl | rfl <;> omega, by rcases hds with rfl | rfl <;> omega,
         by rw [Nat.cast_add, ← add_assoc, ← hxs]; exact hds_eq⟩⟩
  by_contra hno; push Not at hno
  have hall_ret : ∀ k : Fin (n + 1), γ k ∈ T_ret := fun k => by
    rcases Finset.mem_union.1 (hall k) with hr | ho
    · exact hr
    · exfalso; have hkn : k.1 ≤ n := Nat.lt_succ_iff.1 k.2; have hk1 := (hprog k.1 hkn).1; rw [Fin.eta] at hk1; have hk2 := hno (γ k) ho; omega
  have hzero : ∀ j : ℕ, (hj : j ≤ n) → collapsedDist L T_ret x₀ (γ ⟨j, by omega⟩) = 0 := by
    intro j; induction j with
    | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, hγ.1]; exact collapsedDist_self _ _ _
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep0 : collapsedDist L T_ret (γ ⟨j, by omega⟩) (γ ⟨j + 1, by omega⟩) = 0 :=
        (forwardStep_props hL3 T_ret (hγ.2 ⟨j, by omega⟩)).2.2 (hall_ret ⟨j, by omega⟩) (hall_ret ⟨j + 1, by omega⟩)
      exact le_antisymm (by linarith [collapsedDist_triangle hL3 T_ret x₀ (γ ⟨j, by omega⟩) (γ ⟨j + 1, by omega⟩)])
        (collapsedDist_nonneg L T_ret x₀ _)
  obtain ⟨_, s, hs1, hs2, hxs⟩ := hprog n le_rfl
  have hdist_ge : n ≤ torusL1Dist L x₀ (γ ⟨n, Nat.lt_succ_self n⟩) := by
    have hz : zmodDist (x₀ 0) (γ ⟨n, Nat.lt_succ_self n⟩ 0) = s := by
      rw [hxs]; exact zmodDist_add_natCast (x₀ 0) (by omega)
    have hle : zmodDist (x₀ 0) (γ ⟨n, Nat.lt_succ_self n⟩ 0) ≤ torusL1Dist L x₀ (γ ⟨n, Nat.lt_succ_self n⟩) := by unfold torusL1Dist; rw [Fin.sum_univ_three]; omega
    omega
  have hmet := hmetric (γ ⟨n, Nat.lt_succ_self n⟩); rw [hzero n le_rfl] at hmet; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hcast : (n : ℝ) ≤ (torusL1Dist L x₀ (γ ⟨n, Nat.lt_succ_self n⟩) : ℝ) := Nat.cast_le.2 hdist_ge; linarith
/-- **Simultaneous Path-Hitting Survival Probability Bound**: combining `no_retained_all_terminal_fwdPath`, `card_torus_l1_ball_le` (`|B_{2n}(x₀)| ≤ (4n + 1)³`), and `AndersonTools.Replay.geom_shell_tail_sum_le` on the two omitted-family tails (ordinary & clearing), yielding the uniform `n^{3 - θ₁/β₁} + n^{3 - θ₂/β₂}` survival bound for all `4 n + 4 < L`. -/
theorem simultaneous_path_hitting_survival_bound {Coord : Type*} [Fintype Coord] [DecidableEq Coord] {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P : Replay.FiniteProductSpace Coord Val) {L : ℕ} [NeZero L] (x₀ : Torus3D L) {n m k₁ k₂ : ℕ} (hn : 1 ≤ n) (hL : 4 * n + 4 < L) (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m)
    {t0 q θ₁ θ₂ β₁ β₂ C₁ C₂ C_ball : ℝ} (ht0 : 0 < t0) (hq0 : 0 < q) (hq1 : q < 1) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hcut₁ : Replay.clock t0 q k₁ ≤ (C₁ / (n : ℝ)) ^ (1 / β₁)) (hcut₂ : Replay.clock t0 q k₂ ≤ (C₂ / (n : ℝ)) ^ (1 / β₂)) (T_ret T_omit : ((i : Coord) → Val i) → Finset (Torus3D L))
    (OrdEv ClrEv : ℕ → Torus3D L → Finset ((i : Coord) → Val i)) (PathHit : Finset ((i : Coord) → Val i)) (hpath_metric : ∀ ω ∈ PathHit,
      (∀ y : Torus3D L, (torusL1Dist L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤ collapsedDist L (T_ret ω) x₀ y) ∧
      ∃ γ : Fin (n + 1) → Torus3D L, IsForwardPath L x₀ n γ ∧ ∀ k : Fin (n + 1), γ k ∈ T_ret ω ∪ T_omit ω) (homit_cover : ∀ ω ∈ PathHit, ∀ v ∈ T_omit ω,
      (∃ j ∈ Finset.Ico k₁ (m + 1), ω ∈ OrdEv j v) ∨ (∃ j ∈ Finset.Ico k₂ (m + 1), ω ∈ ClrEv j v))
    (hord_p : ∀ j ∈ Finset.Ico k₁ (m + 1), ∀ v : Torus3D L, P.eventProb (OrdEv j v) ≤ C_ball * (Replay.clock t0 q j) ^ θ₁)
    (hclr_p : ∀ j ∈ Finset.Ico k₂ (m + 1), ∀ v : Torus3D L, P.eventProb (ClrEv j v) ≤ (Replay.clock t0 q j) ^ θ₂) (hCb : 0 ≤ C_ball) : P.eventProb PathHit ≤
      125 * (C_ball * C₁ ^ (θ₁ / β₁) / (1 - q ^ θ₁) * (n : ℝ) ^ (3 - θ₁ / β₁) + C₂ ^ (θ₂ / β₂) / (1 - q ^ θ₂) * (n : ℝ) ^ (3 - θ₂ / β₂)) := by
  let Ball : Finset (Torus3D L) := Finset.univ.filter fun v => torusL1Dist L x₀ v ≤ 2 * n
  let SiteEv : Torus3D L → Finset ((i : Coord) → Val i) := fun v => (Finset.Ico k₁ (m + 1)).biUnion (fun j => OrdEv j v) ∪ (Finset.Ico k₂ (m + 1)).biUnion (fun j => ClrEv j v)
  have hcover : PathHit ⊆ Ball.biUnion SiteEv := fun ω hω => by
    obtain ⟨hmet, γ, hγ, hall⟩ := hpath_metric ω hω; obtain ⟨v, hv_omit, hv_dist⟩ := no_retained_all_terminal_fwdPath (T_ret ω) (T_omit ω) x₀ hn hL hmet γ hγ hall
    refine Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_dist⟩, ?_⟩
    rcases homit_cover ω hω v hv_omit with ⟨j, hj, hmem⟩ | ⟨j, hj, hmem⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, hj, hmem⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, hmem⟩)
  have hsite : ∀ v ∈ Ball, P.eventProb (SiteEv v) ≤ C_ball * (Replay.clock t0 q k₁) ^ θ₁ / (1 - q ^ θ₁) + (Replay.clock t0 q k₂) ^ θ₂ / (1 - q ^ θ₂) := fun v _ => by
    have h1 : P.eventProb ((Finset.Ico k₁ (m + 1)).biUnion fun j => OrdEv j v) ≤ C_ball * (Replay.clock t0 q k₁) ^ θ₁ / (1 - q ^ θ₁) :=
      (P.eventProb_biUnion_le _ _).trans <| (Finset.sum_le_sum fun j hj => hord_p j hj v).trans <| by
        rw [← Finset.mul_sum, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (Replay.geom_shell_tail_sum_le ht0.le hq0 hq1 hθ₁ hk₁) hCb
    have h2 : P.eventProb ((Finset.Ico k₂ (m + 1)).biUnion fun j => ClrEv j v) ≤ (Replay.clock t0 q k₂) ^ θ₂ / (1 - q ^ θ₂) :=
      (P.eventProb_biUnion_le _ _).trans <| (Finset.sum_le_sum fun j hj => hclr_p j hj v).trans
        (Replay.geom_shell_tail_sum_le ht0.le hq0 hq1 hθ₂ hk₂)
    exact (eventProb_union_le P _ _).trans (add_le_add h1 h2)
  have hBall_card : (Ball.card : ℝ) ≤ 125 * (n : ℝ) ^ 3 := by
    have h1 := card_torus_l1_ball_le x₀ (2 * n)
    have h2 : (2 * (2 * n) + 1 : ℕ) ≤ 5 * n := by omega
    have h3 : Ball.card ≤ (5 * n) ^ 3 := h1.trans (Nat.pow_le_pow_left h2 3)
    exact (Nat.cast_le.2 h3).trans_eq (by push_cast; ring)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hrpow_bd : ∀ {C θ β : ℝ} {k : ℕ}, 0 < C → 0 < θ → 0 < β → Replay.clock t0 q k ≤ (C / (n : ℝ)) ^ (1 / β) →
      (n : ℝ) ^ (3 : ℝ) * (Replay.clock t0 q k) ^ θ ≤ C ^ (θ / β) * (n : ℝ) ^ (3 - θ / β) := by
    intro C θ β k hC hθ hβ hcut; have hclk : 0 ≤ Replay.clock t0 q k := mul_nonneg ht0.le (pow_nonneg hq0.le k)
    have hpow : (Replay.clock t0 q k) ^ θ ≤ C ^ (θ / β) * (n : ℝ) ^ (-(θ / β)) := by
      calc (Replay.clock t0 q k) ^ θ
          ≤ ((C / (n : ℝ)) ^ (1 / β)) ^ θ := Real.rpow_le_rpow hclk hcut hθ.le
        _ = (C / (n : ℝ)) ^ (θ / β) := by rw [← Real.rpow_mul (div_nonneg hC.le hn_pos.le), one_div_mul_eq_div]
        _ = C ^ (θ / β) / (n : ℝ) ^ (θ / β) := Real.div_rpow hC.le hn_pos.le _
        _ = C ^ (θ / β) * (n : ℝ) ^ (-(θ / β)) := by rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    calc (n : ℝ) ^ (3 : ℝ) * (Replay.clock t0 q k) ^ θ
        ≤ (n : ℝ) ^ (3 : ℝ) * (C ^ (θ / β) * (n : ℝ) ^ (-(θ / β))) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hn_pos.le _)
      _ = C ^ (θ / β) * ((n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(θ / β))) := by ring
      _ = C ^ (θ / β) * (n : ℝ) ^ (3 - θ / β) := by rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
  have hd1 : 0 < 1 - q ^ θ₁ := sub_pos.2 (Real.rpow_lt_one hq0.le hq1 hθ₁); have hd2 : 0 < 1 - q ^ θ₂ := sub_pos.2 (Real.rpow_lt_one hq0.le hq1 hθ₂)
  have hterm1 : (n : ℝ) ^ 3 * (C_ball * (Replay.clock t0 q k₁) ^ θ₁ / (1 - q ^ θ₁)) ≤ C_ball * C₁ ^ (θ₁ / β₁) / (1 - q ^ θ₁) * (n : ℝ) ^ (3 - θ₁ / β₁) := by
    have h := hrpow_bd hC₁ hθ₁ hβ₁ hcut₁
    rw [show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast (n : ℝ) 3] at h
    have hm := mul_le_mul_of_nonneg_left h (div_nonneg hCb hd1.le)
    linarith [show (C_ball / (1 - q ^ θ₁)) * ((n : ℝ) ^ 3 * (Replay.clock t0 q k₁) ^ θ₁) = (n : ℝ) ^ 3 * (C_ball * (Replay.clock t0 q k₁) ^ θ₁ / (1 - q ^ θ₁)) by ring,
      show (C_ball / (1 - q ^ θ₁)) * (C₁ ^ (θ₁ / β₁) * (n : ℝ) ^ (3 - θ₁ / β₁)) = C_ball * C₁ ^ (θ₁ / β₁) / (1 - q ^ θ₁) * (n : ℝ) ^ (3 - θ₁ / β₁) by ring]
  have hterm2 : (n : ℝ) ^ 3 * ((Replay.clock t0 q k₂) ^ θ₂ / (1 - q ^ θ₂)) ≤ C₂ ^ (θ₂ / β₂) / (1 - q ^ θ₂) * (n : ℝ) ^ (3 - θ₂ / β₂) := by
    have h := hrpow_bd hC₂ hθ₂ hβ₂ hcut₂
    rw [show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast (n : ℝ) 3] at h
    have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hd2.le)
    linarith [show (1 - q ^ θ₂)⁻¹ * ((n : ℝ) ^ 3 * (Replay.clock t0 q k₂) ^ θ₂) = (n : ℝ) ^ 3 * ((Replay.clock t0 q k₂) ^ θ₂ / (1 - q ^ θ₂)) by ring,
      show (1 - q ^ θ₂)⁻¹ * (C₂ ^ (θ₂ / β₂) * (n : ℝ) ^ (3 - θ₂ / β₂)) = C₂ ^ (θ₂ / β₂) / (1 - q ^ θ₂) * (n : ℝ) ^ (3 - θ₂ / β₂) by ring]
  have hsum_nn : 0 ≤ C_ball * (Replay.clock t0 q k₁) ^ θ₁ / (1 - q ^ θ₁) + (Replay.clock t0 q k₂) ^ θ₂ / (1 - q ^ θ₂) :=
    add_nonneg (div_nonneg (mul_nonneg hCb (Real.rpow_nonneg (mul_nonneg ht0.le (pow_nonneg hq0.le _)) _)) hd1.le)
      (div_nonneg (Real.rpow_nonneg (mul_nonneg ht0.le (pow_nonneg hq0.le _)) _) hd2.le)
  calc P.eventProb PathHit
      ≤ P.eventProb (Ball.biUnion SiteEv) := P.eventProb_mono hcover
    _ ≤ ∑ v ∈ Ball, P.eventProb (SiteEv v) := P.eventProb_biUnion_le _ _
    _ ≤ (Ball.card : ℝ) * (C_ball * (Replay.clock t0 q k₁) ^ θ₁ / (1 - q ^ θ₁) + (Replay.clock t0 q k₂) ^ θ₂ / (1 - q ^ θ₂)) :=
        (Finset.sum_le_sum hsite).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (125 * (n : ℝ) ^ 3) * (C_ball * (Replay.clock t0 q k₁) ^ θ₁ / (1 - q ^ θ₁) + (Replay.clock t0 q k₂) ^ θ₂ / (1 - q ^ θ₂)) := mul_le_mul_of_nonneg_right hBall_card hsum_nn
    _ ≤ 125 * (C_ball * C₁ ^ (θ₁ / β₁) / (1 - q ^ θ₁) * (n : ℝ) ^ (3 - θ₁ / β₁) + C₂ ^ (θ₂ / β₂) / (1 - q ^ θ₂) * (n : ℝ) ^ (3 - θ₂ / β₂)) := by linarith

end PendingAncestryAndPaths
end

end Anderson3D.ResetGeom
