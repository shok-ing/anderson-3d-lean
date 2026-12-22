import Anderson3D.PrefixTreeLaw
import Anderson3D.PrefixChartGrid
import Anderson3D.DiffuIface

/-!
# Averages of local fields over cubes and over the torus

A *local field* `f n ω x` on the torus of side `L n` has finite range and, away from a seam, a mean which
depends only on the residue of `x` modulo a period `p`.  This is what the run gives at a fixed stage: the
grids are not random, so there is no stationarity on the torus, only periodicity.

* `LocalField.cube`: averages over cubes of a suitable side are close to one constant, in mean over the sample
  and the root.  Everything else (convergence of the means, the empirical laws, ergodicity of the limit law)
  follows from this statement.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open MeasureTheory Set Filter Topology
open Anderson3D Anderson3D.Operator Anderson3D.Diffu Anderson3D.OrdinaryTile

noncomputable section

/-! ## 1. Averages -/

section Avg

variable {L : ℕ} [NeZero L]

lemma inv_vol_pos (L : ℕ) [NeZero L] : 0 < ((L : ℝ) ^ 3)⁻¹ := by have := NeZero.pos L; positivity

lemma card_torus3 (L : ℕ) [NeZero L] : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by
  simp [Torus3D, ZMod.card]

lemma avg_const' (c : ℝ) : avg L (fun _ => c) = c := by
  have h := inv_vol_pos L
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_torus3, ← mul_assoc,
    inv_mul_cancel₀ (inv_pos.mp h).ne', one_mul]

lemma avg_le {f g : Torus3D L → ℝ} (h : ∀ x, f x ≤ g x) : avg L f ≤ avg L g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (inv_vol_pos L).le

lemma avg_add' (f g : Torus3D L → ℝ) : avg L (fun x => f x + g x) = avg L f + avg L g := by
  rw [avg, avg, avg, Finset.sum_add_distrib, mul_add]

lemma avg_mul (c : ℝ) (f : Torus3D L → ℝ) : avg L (fun x => c * f x) = c * avg L f := by
  rw [avg, avg, ← Finset.mul_sum]; ring

lemma avg_sub' (f g : Torus3D L → ℝ) : avg L (fun x => f x - g x) = avg L f - avg L g := by
  rw [avg, avg, avg, Finset.sum_sub_distrib, mul_sub]

lemma avg_translate (f : Torus3D L → ℝ) (a : Torus3D L) : avg L (fun x => f (x + a)) = avg L f := by
  rw [avg, avg]; congr 1; exact Equiv.sum_comp (Equiv.addRight a) f

lemma abs_avg_le (f : Torus3D L → ℝ) : |avg L f| ≤ avg L fun x => |f x| := by
  rw [avg, avg, abs_mul, abs_of_pos (inv_vol_pos L)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_vol_pos L).le

/-- Positions of a cube of side `q`. -/
abbrev Cube (q : ℕ) : Type := Fin 3 → Fin q

/-- The displacement of a position of the cube. -/
def cubeVec {q : ℕ} (w : Cube q) : Site3D := fun i => ((w i).val : ℤ)

/-- Average over a cube. -/
def cavgR {q : ℕ} (g : Cube q → ℝ) : ℝ := (Fintype.card (Cube q) : ℝ)⁻¹ * ∑ w, g w

lemma card_cube (q : ℕ) : Fintype.card (Cube q) = q ^ 3 := by simp

lemma card_cube_pos {q : ℕ} (hq : 0 < q) : (0 : ℝ) < Fintype.card (Cube q) := by
  rw [card_cube]; exact_mod_cast pow_pos hq 3

lemma cavgR_const {q : ℕ} (hq : 0 < q) (c : ℝ) : cavgR (fun _ : Cube q => c) = c := by
  rw [cavgR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (card_cube_pos hq).ne',
    one_mul]

lemma cavgR_le {q : ℕ} {f g : Cube q → ℝ} (h : ∀ w, f w ≤ g w) : cavgR f ≤ cavgR g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma abs_cavgR_le {q : ℕ} (f : Cube q → ℝ) : |cavgR f| ≤ cavgR fun w => |f w| := by
  rw [cavgR, cavgR, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (Cube q) : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma cavgR_sub {q : ℕ} (f g : Cube q → ℝ) : cavgR (fun w => f w - g w) = cavgR f - cavgR g := by
  rw [cavgR, cavgR, cavgR, Finset.sum_sub_distrib, mul_sub]

/-- Averaging over a cube first does not change the average over the torus. -/
lemma avg_cavgR {q : ℕ} (hq : 0 < q) (f : Torus3D L → ℝ) :
    avg L (fun x => cavgR fun w : Cube q => f (x + projTorus L (cubeVec w))) = avg L f := by
  have h1 : avg L (fun x => cavgR fun w : Cube q => f (x + projTorus L (cubeVec w))) =
      cavgR fun w : Cube q => avg L fun x => f (x + projTorus L (cubeVec w)) := by
    unfold avg cavgR
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  simp only [avg_translate]
  exact cavgR_const hq _

end Avg

/-! ## 2. The seam -/

section Seam

variable (L : ℕ) [NeZero L]

/-- Sites with all coordinates in `[N, L - N']`. -/
def Inner (N N' : ℕ) (x : Torus3D L) : Prop := ∀ i, N ≤ (x i).val ∧ (x i).val + N' ≤ L

open Classical in
/-- **The seam has vanishing density.** -/
lemma avg_not_inner_le (N N' : ℕ) : avg L (fun x => if Inner L N N' x then 0 else 1) ≤ 3 * (N + N') / L := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  let S : Finset (ZMod L) := Finset.univ.filter fun y => ¬ (N ≤ y.val ∧ y.val + N' ≤ L)
  have hS : S.card ≤ N + N' := by
    have h1 : S.image ZMod.val ⊆ Finset.range N ∪ Finset.Ico (L - N') L := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have h2 := (Finset.mem_filter.mp hy).2
      have h3 := ZMod.val_lt y
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have h2 : (S.image ZMod.val).card = S.card := Finset.card_image_of_injective _ (ZMod.val_injective L)
    rw [← h2]
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range, Nat.card_Ico]; omega
  have h1 : ∀ x : Torus3D L, (if Inner L N N' x then (0 : ℝ) else 1) ≤ ∑ i : Fin 3, if x i ∈ S then 1 else 0 := by
    intro x
    split_ifs with h
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    · unfold Inner at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      have h2 : x i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have h3 : (if x i ∈ S then (1 : ℝ) else 0) ≤ ∑ i : Fin 3, if x i ∈ S then 1 else 0 :=
        Finset.single_le_sum (f := fun i => if x i ∈ S then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      rwa [ite_eq_left h2] at h3
  have h2 : ∀ i : Fin 3, ∑ x : Torus3D L, (if x i ∈ S then (1 : ℝ) else 0) = S.card * (L : ℝ) ^ 2 := by
    intro i
    rw [Finset.sum_boole]
    have h3 : (Finset.univ.filter fun x : Torus3D L => x i ∈ S) =
        Fintype.piFinset fun j => if j = i then S else Finset.univ := by
      ext x
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h⟩ j
        split_ifs with hj
        · rwa [hj]
        · exact Finset.mem_univ _
      · intro h
        have := h i
        rw [ite_eq_left rfl] at this
        exact ⟨Finset.mem_univ _, this⟩
    rw [h3, Fintype.card_piFinset]
    have h4 : ∀ j, (if j = i then S else (Finset.univ : Finset (ZMod L))).card = if j = i then S.card else L :=
      fun j => by split_ifs; · rfl
                  · rw [Finset.card_univ, ZMod.card]
    simp only [h4]
    rw [Fin.prod_univ_three]
    fin_cases i <;> simp <;> ring
  calc avg L (fun x => if Inner L N N' x then 0 else 1)
      ≤ avg L fun x => ∑ i : Fin 3, if x i ∈ S then 1 else 0 := avg_le h1
    _ = ((L : ℝ) ^ 3)⁻¹ * (3 * (S.card * (L : ℝ) ^ 2)) := by
        rw [avg, Finset.sum_comm]
        simp only [h2]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    _ = 3 * S.card / L := by field_simp
    _ ≤ 3 * (N + N') / L := by
        have : (S.card : ℝ) ≤ N + N' := by exact_mod_cast hS
        gcongr

end Seam

/-! ## 3. Classes modulo the period -/

section Classes

/-- Residues of a position. -/
def resid (p : ℕ) (z : Site3D) : Fin 3 → ZMod p := fun i => (z i : ZMod p)

/-- **A cube of side `k p` meets every residue class equally often.** -/
lemma cavgR_resid {p k : ℕ} [NeZero p] (hk : 0 < k) (g : (Fin 3 → ZMod p) → ℝ) (z : Site3D) :
    cavgR (fun w : Cube (k * p) => g (resid p (z + cubeVec w))) = ((p : ℝ) ^ 3)⁻¹ * ∑ o, g o := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- positions of the cube: a multiple of `p` plus a residue
  let e1 : (Fin 3 → Fin k × Fin p) ≃ Cube (k * p) := Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv
  let e2 : (Fin 3 → Fin k × Fin p) ≃ (Fin 3 → Fin k) × (Fin 3 → Fin p) := Equiv.arrowProdEquivProdArrow _ _ _
  let e3 : Fin p ≃ ZMod p :=
    { toFun := fun a => (a.val : ZMod p)
      invFun := fun y => ⟨y.val, ZMod.val_lt y⟩
      left_inv := fun a => Fin.ext (ZMod.val_natCast_of_lt a.2)
      right_inv := fun y => ZMod.natCast_zmod_val y }
  let e4 : (Fin 3 → Fin p) ≃ (Fin 3 → ZMod p) := Equiv.arrowCongr (Equiv.refl _) e3
  have h1 : ∀ v : (Fin 3 → Fin k) × (Fin 3 → Fin p),
      g (resid p (z + cubeVec (e1 (e2.symm v)))) = g (resid p z + e4 v.2) := by
    rintro ⟨a, b⟩
    refine congrArg g (funext fun i => ?_)
    change ((z i + (((b i).val + p * (a i).val : ℕ) : ℤ) : ℤ) : ZMod p) = (z i : ZMod p) + ((b i).val : ZMod p)
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero]
  have h2 : ∑ w : Cube (k * p), g (resid p (z + cubeVec w)) = (k : ℝ) ^ 3 * ∑ o, g o := by
    rw [← (e2.symm.trans e1).sum_comp]
    simp only [Equiv.trans_apply, h1]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, e4.sum_comp fun o => g (resid p z + o),
      show ∑ o, g (resid p z + o) = ∑ o, g o from Equiv.sum_comp (Equiv.addLeft (resid p z)) g]
    simp
  rw [cavgR, h2, card_cube]
  push_cast
  field_simp

end Classes

/-! ## 4. Local fields -/

section Local

variable {ι Ω : Type*} [MeasurableSpace Ω] {l : Filter ι} {P : Measure Ω} [IsProbabilityMeasure P] {L : ι → ℕ}
  [∀ n, NeZero (L n)]

/-- **A local field** with bound `M` and mean value `c`: finite range `R`, and away from a seam of width `N` a mean
which depends only on the residue modulo `p`. -/
structure LocalField (l : Filter ι) (P : Measure Ω) (L : ι → ℕ) [∀ n, NeZero (L n)]
    (f : ∀ n, Ω → Torus3D (L n) → ℝ) (M c : ℝ) : Prop where
  meas : ∀ n x, Measurable fun ω => f n ω x
  bdd : ∀ n ω x, |f n ω x| ≤ M
  per : ∃ (p N R : ℕ) (a : ι → (Fin 3 → ZMod p) → ℝ), 0 < p ∧
    Tendsto (fun n => ((p : ℝ) ^ 3)⁻¹ * ∑' o, a n o) l (𝓝 c) ∧ ∀ᶠ n in l,
      (∀ z : Site3D, (∀ i, (N : ℤ) ≤ z i ∧ z i + N ≤ L n) → ∫ ω, f n ω (projTorus (L n) z) ∂P = a n (resid p z)) ∧
      ∀ x y, R < ResetGeom.torusLinfDist (L n) x y →
        ∫ ω, f n ω x * f n ω y ∂P = (∫ ω, f n ω x ∂P) * ∫ ω, f n ω y ∂P

/-- `E |Y| ≤ √(E Y²)`. -/
lemma integral_abs_le_sqrt {Y : Ω → ℝ} (hY : Measurable Y) {K : ℝ} (hK : ∀ ω, |Y ω| ≤ K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫ ω, Y ω ^ 2 ∂P ≤ b ^ 2) : ∫ ω, |Y ω| ∂P ≤ b := by
  have hi : Integrable (fun ω => |Y ω|) P := .of_bound (measurable_norm.comp hY).aestronglyMeasurable K
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hK ω)
  have hi2 : Integrable (fun ω => Y ω ^ 2) P := .of_bound (hY.pow_const 2).aestronglyMeasurable (K ^ 2)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK ω) 2)
  set m := ∫ ω, |Y ω| ∂P with hm
  have h1 : 0 ≤ ∫ ω, (|Y ω| - m) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h2 : ∫ ω, (|Y ω| - m) ^ 2 ∂P = ∫ ω, Y ω ^ 2 ∂P - 2 * m * m + m ^ 2 := by
    have h3 : ∀ ω, (|Y ω| - m) ^ 2 = Y ω ^ 2 - 2 * m * |Y ω| + m ^ 2 := fun ω => by rw [sub_sq, sq_abs]; ring
    simp only [h3]
    have h4 : Integrable (fun ω => Y ω ^ 2 - 2 * m * |Y ω|) P := hi2.sub (hi.const_mul _)
    rw [integral_add h4 (integrable_const _), integral_sub hi2 (hi.const_mul _), integral_const_mul, ← hm]
    simp
  rw [h2] at h1
  exact abs_le_of_sq_le_sq' (by nlinarith) hb |>.2

/-- A site as a position. -/
def liftZ {L : ℕ} (x : Torus3D L) : Site3D := fun i => ((x i).val : ℤ)

lemma projTorus_liftZ {L : ℕ} [NeZero L] (x : Torus3D L) : projTorus L (liftZ x) = x := by
  funext i
  change (((x i).val : ℤ) : ZMod L) = x i
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma projTorus_add (L : ℕ) (z w : Site3D) : projTorus L (z + w) = projTorus L z + projTorus L w :=
  funext fun i => Int.cast_add (z i) (w i)

lemma projTorus_cubeVec_inj {L q : ℕ} (h : q ≤ L) : Function.Injective fun w : Cube q => projTorus L (cubeVec w) := by
  intro w w' hw
  funext i
  have h1 : (((w i).val : ℤ) : ZMod L) = (((w' i).val : ℤ) : ZMod L) := congrFun hw i
  rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((w i).2.trans_le h),
    Nat.mod_eq_of_lt ((w' i).2.trans_le h)] at h1
  exact Fin.ext h1

/-- One cube away from the seam: the average is close to its mean in mean square. -/
lemma cube_inner {L : ℕ} [NeZero L] {g : Ω → Torus3D L → ℝ} (hg : ∀ x, Measurable fun ω => g ω x) {M : ℝ}
    (hM : ∀ ω x, |g ω x| ≤ M) {R q : ℕ} (hq : 0 < q) (hqL : q ≤ L)
    (hind : ∀ x y, R < ResetGeom.torusLinfDist L x y →
        ∫ ω, g ω x * g ω y ∂P = (∫ ω, g ω x ∂P) * ∫ ω, g ω y ∂P) (x : Torus3D L) {m : ℝ}
    (hm : cavgR (fun w : Cube q => ∫ ω, g ω (x + projTorus L (cubeVec w)) ∂P) = m) :
    ∫ ω, (cavgR (fun w : Cube q => g ω (x + projTorus L (cubeVec w))) - m) ^ 2 ∂P ≤
      4 * M ^ 2 * ((2 * R + 1) ^ 3 : ℕ) / (q : ℝ) ^ 3 := by
  classical
  have : Nonempty (Cube q) := ⟨fun _ => ⟨0, hq⟩⟩
  have h := avg_sq_le (μ := P) (V := Cube q) (f := fun w ω => g ω (x + projTorus L (cubeVec w)))
    (fun w => (hg _).aestronglyMeasurable) (fun w ω => hM ω _)
    (rel := fun w w' => ResetGeom.torusLinfDist L (x + projTorus L (cubeVec w)) (x + projTorus L (cubeVec w')) ≤ R)
    (K := (2 * R + 1) ^ 3) (fun w => ?_) (fun w w' hw => hind _ _ (not_le.mp hw)) m
  · rw [show (Fintype.card (Cube q) : ℝ) = (q : ℝ) ^ 3 by rw [card_cube]; push_cast; rfl] at h
    have h2 : ((q : ℝ) ^ 3)⁻¹ * ∑ w : Cube q, ∫ ω, g ω (x + projTorus L (cubeVec w)) ∂P = m := by
      rw [← hm, cavgR, card_cube]; push_cast; rfl
    rw [h2, sub_self, zero_pow two_ne_zero, add_zero] at h
    refine le_trans (le_of_eq ?_) h
    unfold cavgR
    rw [card_cube]; push_cast; rfl
  · refine le_trans ?_ (card_torusLinfBall_le L (x + projTorus L (cubeVec w)) R)
    refine Finset.card_le_card_of_injOn (fun w' => x + projTorus L (cubeVec w')) (fun w' hw' => ?_)
      (fun a _ b _ hab => projTorus_cubeVec_inj hqL (add_left_cancel hab))
    have h1 := (Finset.mem_filter.mp hw').2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)

/-- **Averages over cubes.** -/
theorem LocalField.cube {f : ∀ n, Ω → Torus3D (L n) → ℝ} {M c : ℝ} (h : LocalField l P L f M c)
    (hL : Tendsto L l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in l, ∫ ω, avg (L n) (fun x =>
      |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - c|) ∂P ≤ ε := by
  obtain ⟨p, N, R, a, hp, hc, hev⟩ := h.per
  have : NeZero p := ⟨hp.ne'⟩
  simp only [tsum_fintype] at hc
  set B : ℝ := 4 * M ^ 2 * ((2 * R + 1) ^ 3 : ℕ) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (B / (ε / 3) ^ 2)
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
    exact_mod_cast this
  set q := k * p with hqdef
  have hq : 0 < q := Nat.mul_pos hk0 hp
  have hBq : B / (q : ℝ) ^ 3 ≤ (ε / 3) ^ 2 := by
    have h1 : (k : ℝ) ≤ (q : ℝ) ^ 3 := by
      have : k ≤ q ^ 3 := (Nat.le_mul_of_pos_right k hp).trans (Nat.le_self_pow three_ne_zero q)
      exact_mod_cast this
    have h2 : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [div_lt_iff₀ (by positivity)] at hk
    rw [div_le_iff₀ (h2.trans_le h1)]
    nlinarith [sq_nonneg (ε / 3)]
  refine ⟨q, hq, ?_⟩
  set S : ℝ := (|M| + |c|) * (3 * (N + (N + q : ℕ))) with hS
  have hLr : Tendsto (fun n => S / (L n : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  filter_upwards [hev, hL.eventually_ge_atTop q, hLr.eventually_le_const (show (0 : ℝ) < ε / 3 by positivity),
    (hc.sub_const c).abs.eventually_le_const (show |c - c| < ε / 3 by simpa using by positivity)]
    with n hn hqL hSn hcn
  obtain ⟨hmean, hind⟩ := hn
  set m := ((p : ℝ) ^ 3)⁻¹ * ∑ o, a n o with hm
  have hmeasC : ∀ x, Measurable fun ω => cavgR fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w)) :=
    fun x => (Finset.measurable_fun_sum _ fun w _ => h.meas n _).const_mul _
  have hbd : ∀ ω x, |cavgR fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))| ≤ |M| := fun ω x =>
    (abs_cavgR_le _).trans ((cavgR_le fun w => (h.bdd n ω _).trans (le_abs_self M)).trans_eq (cavgR_const hq _))
  have hpt : ∀ x, ∫ ω, |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - c| ∂P ≤
      2 * (ε / 3) + (|M| + |c|) * (open Classical in if Inner (L n) N (N + q) x then 0 else 1) := by
    intro x
    have hbd2 : ∀ ω (r : ℝ), |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - r| ≤ |M| + |r| :=
      fun ω r => (abs_sub _ _).trans (add_le_add (hbd ω x) le_rfl)
    have hint : ∀ r : ℝ, Integrable (fun ω =>
        |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - r|) P := fun r =>
      .of_bound (measurable_norm.comp ((hmeasC x).sub_const r)).aestronglyMeasurable (|M| + |r|)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hbd2 ω r)
    split_ifs with hx
    · have hm1 : cavgR (fun w : Cube q => ∫ ω, f n ω (x + projTorus (L n) (cubeVec w)) ∂P) = m := by
        rw [hm, ← cavgR_resid hk0 (a n) (liftZ x)]
        congr 1
        funext w
        rw [← hmean (liftZ x + cubeVec w), projTorus_add, projTorus_liftZ]
        intro i
        have h1 := hx i
        have h2 := (w i).2
        change (N : ℤ) ≤ ((x i).val : ℤ) + ((w i).val : ℤ) ∧ ((x i).val : ℤ) + ((w i).val : ℤ) + N ≤ L n
        omega
      have h1 := integral_abs_le_sqrt (P := P) ((hmeasC x).sub_const m) (fun ω => hbd2 ω m)
        (show (0 : ℝ) ≤ ε / 3 by positivity)
        ((cube_inner (h.meas n) (h.bdd n) hq hqL hind x hm1).trans hBq)
      have h2 : ∀ ω, |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - c| ≤
          |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - m| + ε / 3 := fun ω =>
        (abs_sub_le _ m _).trans (by gcongr)
      refine (integral_mono (hint c) ((hint m).add (integrable_const _)) h2).trans ?_
      rw [integral_add' (hint m) (integrable_const _), integral_const, probReal_univ, one_smul]
      linarith
    · refine (integral_mono (hint c) (integrable_const (|M| + |c|)) fun ω => hbd2 ω c).trans ?_
      rw [integral_const, probReal_univ, one_smul]
      linarith
  have hswap : ∫ ω, avg (L n) (fun x =>
      |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - c|) ∂P =
      avg (L n) fun x => ∫ ω, |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - c| ∂P := by
    unfold avg
    rw [integral_const_mul, integral_finsetSum]
    exact fun x _ => .of_bound (measurable_norm.comp ((hmeasC x).sub_const c)).aestronglyMeasurable (|M| + |c|)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (add_le_add (hbd ω x) le_rfl))
  rw [hswap]
  refine (avg_le hpt).trans ?_
  rw [avg_add', avg_const', avg_mul]
  have h3 := avg_not_inner_le (L n) N (N + q)
  have h4 : (|M| + |c|) * avg (L n) (fun x => open Classical in if Inner (L n) N (N + q) x then 0 else 1) ≤ S / L n := by
    rw [hS, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-- **Averages over the torus.** -/
theorem LocalField.torus {f : ∀ n, Ω → Torus3D (L n) → ℝ} {M c : ℝ} (h : LocalField l P L f M c)
    (hL : Tendsto L l atTop) : Tendsto (fun n => ∫ ω, |avg (L n) (f n ω) - c| ∂P) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Filter.Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg fun ω => abs_nonneg _), fun b hb => ?_⟩
  obtain ⟨q, hq, hev⟩ := h.cube hL (half_pos hb)
  filter_upwards [hev] with n hn
  refine lt_of_le_of_lt (le_trans ?_ hn) (half_lt_self hb)
  have hb1 : ∀ ω, |avg (L n) (f n ω) - c| ≤ avg (L n) fun x =>
      |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - c| := fun ω => by
    refine le_trans (le_of_eq ?_) (abs_avg_le _)
    rw [avg_sub', avg_cavgR hq, avg_const']
  have hmeas : ∀ x, Measurable fun ω =>
      |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - c| := fun x =>
    measurable_norm.comp (((Finset.measurable_fun_sum _ fun w _ => h.meas n _).const_mul _).sub_const c)
  have hbd : ∀ ω x, |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - c| ≤ |M| + |c| := fun ω x =>
    (abs_sub _ _).trans (add_le_add ((abs_cavgR_le _).trans
      ((cavgR_le fun w => (h.bdd n ω _).trans (le_abs_self M)).trans_eq (cavgR_const hq _))) le_rfl)
  have hi2 : Integrable (fun ω => avg (L n) fun x =>
      |cavgR (fun w : Cube q => f n ω (x + projTorus (L n) (cubeVec w))) - c|) P :=
    .of_bound ((Finset.measurable_fun_sum _ fun x _ => hmeas x).const_mul _).aestronglyMeasurable (|M| + |c|)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        refine (abs_avg_le _).trans ((avg_le fun x => ?_).trans_eq (avg_const' _))
        rw [abs_abs]; exact hbd ω x)
  refine integral_mono (hi2.mono' ?_ (ae_of_all _ fun ω => ?_)) hi2 hb1
  · exact (measurable_norm.comp (((Finset.measurable_fun_sum _ fun x _ => h.meas n x).const_mul _).sub_const
      c)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_abs]; exact hb1 ω

end Local

end

end Anderson3D.PrefixTree
