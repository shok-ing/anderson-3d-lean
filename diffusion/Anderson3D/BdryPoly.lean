import Anderson3D.BdryPath
import Anderson3D.BdryCells

/-!
# The path coefficients as functions of the energy

If the labels near the two sites are constant on the cells of `S`, the coefficients of `path_two` are piecewise
polynomials on the cells of `S`, with a degree and a bound which depend on the path length and on `σ` only (not on the
torus, the signs or the clock).

* `CellPoly.mono, add, sub, mul, ite, sum`, `cellPoly_const` : closure properties.
* `CellPoly.bdd`, `CellPoly.lip` : bound and Lipschitz bound on a cell, for energies in `[-e, e]`.
* `co_poly`, `so_poly` : the coefficients.
* **`two_poly`** : the coefficient products, and the whole sum with step functions in place of the active entries.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator Anderson3D.Dens

noncomputable section

lemma SameCell.mono {S S' : Finset ℝ} (h : S ⊆ S') {E E' : ℝ} (hE : SameCell S' E E') : SameCell S E E' :=
  fun p hp => hE p (h hp)

variable {S S' : Finset ℝ} {N N' : ℕ} {K K' : ℝ} {g g' : ℝ → ℂ}

lemma CellPoly.nonneg (h : CellPoly S N K g) : 0 ≤ K := by
  obtain ⟨c, -, h2, -⟩ := h
  exact (norm_nonneg _).trans (h2 0 0)

lemma CellPoly.mono (h : CellPoly S N K g) (hS : S ⊆ S') (hN : N ≤ N') (hK : K ≤ K') : CellPoly S' N' K' g := by
  have hK0 := h.nonneg
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨fun n E => if n < N then c n E else 0, fun n E E' hE => by dsimp only; rw [h1 n E E' (hE.mono hS)], fun n E => ?_,
    fun E => ?_⟩
  · dsimp only
    split_ifs
    · exact (h2 n E).trans hK
    · rw [norm_zero]; exact hK0.trans hK
  · rw [h3 E, ← Finset.sum_subset (Finset.range_mono hN)]
    · exact Finset.sum_congr rfl fun n hn => by dsimp only; rw [ite_eq_left (Finset.mem_range.1 hn)]
    · intro n _ hn
      dsimp only
      rw [ite_eq_right (fun h => hn (Finset.mem_range.2 h)), zero_mul]

lemma CellPoly.add (h : CellPoly S N K g) (h' : CellPoly S N K' g') : CellPoly S N (K + K') fun E => g E + g' E := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨c', h1', h2', h3'⟩ := h'
  refine ⟨fun n E => c n E + c' n E, fun n E E' hE => by dsimp only; rw [h1 n E E' hE, h1' n E E' hE],
    fun n E => (norm_add_le _ _).trans (add_le_add (h2 n E) (h2' n E)), fun E => ?_⟩
  dsimp only
  rw [h3 E, h3' E, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => (add_mul _ _ _).symm

lemma CellPoly.sub (h : CellPoly S N K g) (h' : CellPoly S N K' g') : CellPoly S N (K + K') fun E => g E - g' E := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨c', h1', h2', h3'⟩ := h'
  refine ⟨fun n E => c n E - c' n E, fun n E E' hE => by dsimp only; rw [h1 n E E' hE, h1' n E E' hE],
    fun n E => (norm_sub_le _ _).trans (add_le_add (h2 n E) (h2' n E)), fun E => ?_⟩
  dsimp only
  rw [h3 E, h3' E, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => (sub_mul _ _ _).symm

lemma CellPoly.mul (h : CellPoly S N K g) (h' : CellPoly S N' K' g') :
    CellPoly S (N + N') (N * N' * (K * K')) fun E => g E * g' E := by
  have hK := h.nonneg
  have hK' := h'.nonneg
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨c', h1', h2', h3'⟩ := h'
  refine ⟨fun n E => ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N', if a + b = n then c a E * c' b E else 0,
    fun n E E' hE => ?_, fun n E => ?_, fun E => ?_⟩
  · dsimp only
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [h1 a E E' hE, h1' b E E' hE]
  · refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => ?_).trans (le_of_eq
      (?_ : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N', K * K' = _))
    · split_ifs
      · rw [norm_mul]; exact mul_le_mul (h2 a E) (h2' b E) (norm_nonneg _) hK
      · rw [norm_zero]; positivity
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · dsimp only
    rw [h3 E, h3' E, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (add_lt_add (Finset.mem_range.1 ha) (Finset.mem_range.1 hb))),
      pow_add]
    ring

lemma cellPoly_const (hc : ∀ E E', SameCell S E E' → g E = g E') (hK : ∀ E, ‖g E‖ ≤ K) : CellPoly S 1 K g :=
  ⟨fun _ E => g E, fun _ E E' hE => hc E E' hE, fun _ E => hK E, fun E => by simp⟩

lemma CellPoly.ite {P : ℝ → Prop} [∀ E, Decidable (P E)] (hP : ∀ E E', SameCell S E E' → (P E ↔ P E')) (h : CellPoly S N K g)
    (h' : CellPoly S N K g') : CellPoly S N K fun E => if P E then g E else g' E := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨c', h1', h2', h3'⟩ := h'
  refine ⟨fun n E => if P E then c n E else c' n E, fun n E E' hE => ?_, fun n E => ?_, fun E => ?_⟩
  · simp only [hP E E' hE, h1 n E E' hE, h1' n E E' hE]
  · dsimp only; split_ifs
    · exact h2 n E
    · exact h2' n E
  · dsimp only; split_ifs
    · exact h3 E
    · exact h3' E

lemma CellPoly.zero (hK : 0 ≤ K) : CellPoly S N K fun _ => 0 :=
  ⟨fun _ _ => 0, fun _ _ _ _ => rfl, fun _ _ => by rwa [norm_zero], fun E => by simp⟩

lemma CellPoly.sum {α : Type*} (s : Finset α) {f : α → ℝ → ℂ} (h : ∀ a ∈ s, CellPoly S N K (f a)) :
    CellPoly S N (s.card * K) fun E => ∑ a ∈ s, f a E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CellPoly.zero (S := S) (N := N) (le_refl (0 : ℝ))
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    have e : K + (s.card : ℝ) * K = ((insert a s).card : ℝ) * K := by
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
    rw [← e]
    simpa only [Finset.sum_insert ha] using h1

/-! ## Bounds -/

/-- Bound of a piecewise polynomial on `[-e, e]`, and Lipschitz bound on each cell. -/
def polyB (N : ℕ) (K e : ℝ) : ℝ := (N + 1) * ((N + 1) * (K * (1 + e) ^ N))

lemma pow_le_polyB {e E : ℝ} (hE : |E| ≤ e) {n : ℕ} (hn : n ≤ N) : ‖(E : ℂ) ^ n‖ ≤ (1 + e) ^ N := by
  have he : 0 ≤ e := (abs_nonneg E).trans hE
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith) n).trans (pow_le_pow_right₀ (by linarith) hn)

lemma CellPoly.bdd (h : CellPoly S N K g) {e E : ℝ} (hE : |E| ≤ e) : ‖g E‖ ≤ polyB N K e := by
  have hK := h.nonneg
  have he : 0 ≤ e := (abs_nonneg E).trans hE
  obtain ⟨c, -, h2, h3⟩ := h
  have hb : 0 ≤ K * (1 + e) ^ N := by positivity
  rw [h3 E]
  refine (norm_sum_le_of_le (Finset.range N) (f := fun n => c n E * (E : ℂ) ^ n) (n := fun _ => K * (1 + e) ^ N)
    fun n hn => ?_).trans ?_
  · rw [norm_mul]
    exact mul_le_mul (h2 n E) (pow_le_polyB hE (Finset.mem_range.1 hn).le) (norm_nonneg _) hK
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold polyB
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith [mul_nonneg hN hb, mul_nonneg hN (mul_nonneg hN hb)]

lemma pow_sub_le {e E E' : ℝ} (hE : |E| ≤ e) (hE' : |E'| ≤ e) :
    ∀ n : ℕ, ‖(E : ℂ) ^ n - (E' : ℂ) ^ n‖ ≤ n * (1 + e) ^ n * |E - E'|
  | 0 => by simp
  | n + 1 => by
    have he : 0 ≤ e := (abs_nonneg E).trans hE
    have h1 := pow_sub_le hE hE' n
    have e1 : (E : ℂ) ^ (n + 1) - (E' : ℂ) ^ (n + 1) = (E : ℂ) * ((E : ℂ) ^ n - (E' : ℂ) ^ n) +
        ((E - E' : ℝ) : ℂ) * (E' : ℂ) ^ n := by push_cast; ring
    have h2 := pow_le_polyB hE' (le_refl n)
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hd := abs_nonneg (E - E')
    have hp : 0 ≤ (1 + e) ^ n := by positivity
    have h3 : |E| * ‖(E : ℂ) ^ n - (E' : ℂ) ^ n‖ ≤ (1 + e) * (n * (1 + e) ^ n * |E - E'|) :=
      mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
    have h4 : |E - E'| * ‖(E' : ℂ) ^ n‖ ≤ |E - E'| * (1 + e) ^ n := mul_le_mul_of_nonneg_left h2 hd
    have h5 : |E - E'| * (1 + e) ^ n ≤ (1 + e) * (|E - E'| * (1 + e) ^ n) :=
      le_mul_of_one_le_left (mul_nonneg hd hp) (by linarith)
    push_cast
    rw [pow_succ]
    nlinarith

lemma CellPoly.lip (h : CellPoly S N K g) {e E E' : ℝ} (hE : |E| ≤ e) (hE' : |E'| ≤ e) (hc : SameCell S E E') :
    ‖g E - g E'‖ ≤ polyB N K e * |E - E'| := by
  have hK := h.nonneg
  have he : 0 ≤ e := (abs_nonneg E).trans hE
  obtain ⟨c, h1, h2, h3⟩ := h
  have hd := abs_nonneg (E - E')
  have hb : 0 ≤ K * (1 + e) ^ N := by positivity
  have e1 : g E - g E' = ∑ n ∈ Finset.range N, c n E * ((E : ℂ) ^ n - (E' : ℂ) ^ n) := by
    rw [h3 E, h3 E', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by rw [h1 n E E' hc]; ring
  rw [e1]
  refine (norm_sum_le_of_le (Finset.range N) (f := fun n => c n E * ((E : ℂ) ^ n - (E' : ℂ) ^ n))
    (n := fun _ => N * (K * (1 + e) ^ N) * |E - E'|) fun n hn => ?_).trans ?_
  · have hn' := (Finset.mem_range.1 hn).le
    rw [norm_mul]
    calc ‖c n E‖ * ‖(E : ℂ) ^ n - (E' : ℂ) ^ n‖ ≤ K * (n * (1 + e) ^ n * |E - E'|) :=
          mul_le_mul (h2 n E) (pow_sub_le hE hE' n) (norm_nonneg _) hK
      _ ≤ K * (N * (1 + e) ^ N * |E - E'|) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hn')
            (pow_le_pow_right₀ (by linarith) hn') (by positivity) (by positivity)) hd) hK
      _ = _ := by ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hd
    unfold polyB
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith [mul_nonneg hN hb]

/-! ## The coefficients -/

/-- The labels at the sites `i + w`, `w ∈ reach k`, are constant on the cells of `S`. -/
def LabCell {L : ℕ} [NeZero L] (S : Finset ℝ) (A : ℝ → Finset (Torus3D L)) (k : ℕ) (i : Torus3D L) : Prop :=
  ∀ w ∈ reach L k, ∀ E E', SameCell S E E' → (i + w ∈ A E ↔ i + w ∈ A E')

lemma LabCell.step {L : ℕ} [NeZero L] {A : ℝ → Finset (Torus3D L)} {k : ℕ} {i : Torus3D L} (h : LabCell S A (k + 1) i)
    (s : Fin 6) : LabCell S A k (i + torusDirectedStep L s) :=
  add_step_mem (P := fun j => ∀ E E', SameCell S E E' → (j ∈ A E ↔ j ∈ A E')) h s

lemma LabCell.self {L : ℕ} [NeZero L] {A : ℝ → Finset (Torus3D L)} {k : ℕ} {i : Torus3D L} (h : LabCell S A k i) :
    ∀ E E', SameCell S E E' → (i ∈ A E ↔ i ∈ A E') :=
  self_of_reach (P := fun j => ∀ E E', SameCell S E E' → (j ∈ A E ↔ j ∈ A E')) h

/-- Spectral parameter at height `t`. -/
def zt (t E : ℝ) : ℂ := (E : ℂ) + Complex.I * (t : ℂ)

lemma dg_poly {L : ℕ} (σ : ℝ) (η : Torus3D L → Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : Torus3D L) :
    CellPoly S 2 (|σ| + 1) fun E => dg σ η (zt t E) j := by
  have hs : ‖((σ * signVal (η j) : ℝ) : ℂ)‖ = |σ| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have : |signVal (η j)| = 1 := by unfold signVal; cases η j <;> simp
    rw [this, mul_one]
  refine ⟨fun n _ => if n = 0 then ((σ * signVal (η j) : ℝ) : ℂ) - Complex.I * t else -1, fun _ _ _ _ => rfl,
    fun n _ => ?_, fun E => ?_⟩
  · dsimp only; split_ifs
    · refine (norm_sub_le _ _).trans ?_
      rw [hs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0]; linarith
    · rw [norm_neg, norm_one]; linarith [abs_nonneg σ]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [↓reduceIte, one_ne_zero, pow_zero, pow_one]
    unfold dg zt; ring

/-- One step of the recursion for the coefficients. -/
lemma step_poly {c₀ c₁ c₂ c₃ c₄ c₅ d : ℝ → ℂ} {D : ℝ} (hd : CellPoly S 2 D d) (h0 : CellPoly S N K c₀)
    (h1 : CellPoly S N K c₁) (h2 : CellPoly S N K c₂) (h3 : CellPoly S N K c₃) (h4 : CellPoly S N K c₄)
    (h5 : CellPoly S N K c₅) :
    CellPoly S (2 + N) (2 * N * (D * K) + 5 * K) fun E => d E * c₀ E - (c₁ E + c₂ E + c₃ E + c₄ E + c₅ E) := by
  have h := (hd.mul h0).sub (((((h1.add h2).add h3).add h4).add h5).mono (Finset.Subset.refl S) (Nat.le_add_left N 2) le_rfl)
  refine h.mono (Finset.Subset.refl S) le_rfl (le_of_eq ?_)
  push_cast; ring

theorem co_poly (σ : ℝ) : ∀ k : ℕ, ∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 1 ≤ K ∧ ∀ (L : ℕ) [NeZero L] (η : Torus3D L → Bool)
    (t : ℝ) (S : Finset ℝ) (A : ℝ → Finset (Torus3D L)) (i p : Torus3D L), 0 ≤ t → t ≤ 1 → LabCell S A k i →
      CellPoly S N K fun E => co (A E) (dg σ η (zt t E)) k i p := by
  classical
  have hone : ∀ (S : Finset ℝ) (q : Prop) [Decidable q], CellPoly S 1 1 fun _ => if q then (1 : ℂ) else 0 := fun S q _ =>
    cellPoly_const (fun _ _ _ => rfl) fun _ => by split_ifs <;> simp
  intro k
  induction k with
  | zero =>
    refine ⟨1, 1, le_rfl, le_rfl, fun L _ η t S A i p _ _ h => ?_⟩
    refine cellPoly_const (fun E E' hE => ?_) fun E => ?_
    · simp only [co, h.self E E' hE]
    · simp only [co]; split_ifs <;> simp
  | succ k ih =>
    obtain ⟨N, K, hN, hK, h⟩ := ih
    refine ⟨2 + N, 2 * N * ((|σ| + 1) * K) + 5 * K, by omega, ?_, fun L _ η t S A i p ht0 ht1 hl => ?_⟩
    · have : 0 ≤ 2 * (N : ℝ) * ((|σ| + 1) * K) := by positivity
      linarith
    · have hs := fun s => h L η t S A (i + torusDirectedStep L s) p ht0 ht1 (hl.step s)
      have h1 := step_poly (dg_poly (S := S) σ η ht0 ht1 (i + torusDirectedStep L 0)) (hs 0) (hs 1) (hs 2) (hs 3) (hs 4)
        (hs 5)
      simp only [co]
      refine CellPoly.ite (fun E E' hE => hl.self E E' hE) ((hone S (p = i)).mono (Finset.Subset.refl S) (by omega) ?_) h1
      have : 0 ≤ 2 * (N : ℝ) * ((|σ| + 1) * K) := by positivity
      linarith

theorem so_poly (σ : ℝ) : ∀ k : ℕ, ∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 1 ≤ K ∧ ∀ (L : ℕ) [NeZero L] (η : Torus3D L → Bool)
    (t : ℝ) (S : Finset ℝ) (A : ℝ → Finset (Torus3D L)) (i y : Torus3D L), 0 ≤ t → t ≤ 1 → LabCell S A k i →
      CellPoly S N K fun E => so (A E) (dg σ η (zt t E)) y k i := by
  classical
  have hone : ∀ (S : Finset ℝ) (q : Prop) [Decidable q], CellPoly S 1 1 fun _ => if q then (1 : ℂ) else 0 := fun S q _ =>
    cellPoly_const (fun _ _ _ => rfl) fun _ => by split_ifs <;> simp
  intro k
  induction k with
  | zero => exact ⟨1, 1, le_rfl, le_rfl, fun L _ η t S A i p _ _ h => CellPoly.zero zero_le_one⟩
  | succ k ih =>
    obtain ⟨N, K, hN, hK, h⟩ := ih
    have h0 : 0 ≤ 2 * (N : ℝ) * ((|σ| + 1) * K) := by positivity
    refine ⟨2 + N, 2 * N * ((|σ| + 1) * K) + 5 * K + 1, by omega, by linarith, fun L _ η t S A i y ht0 ht1 hl => ?_⟩
    have hs := fun s => h L η t S A (i + torusDirectedStep L s) y ht0 ht1 (hl.step s)
    have h1 := step_poly (dg_poly (S := S) σ η ht0 ht1 (i + torusDirectedStep L 0)) (hs 0) (hs 1) (hs 2) (hs 3) (hs 4)
      (hs 5)
    simp only [so]
    exact CellPoly.ite (fun E E' hE => hl.self E E' hE) (CellPoly.zero (by linarith))
      (h1.sub ((hone S (i + torusDirectedStep L 0 = y)).mono (Finset.Subset.refl S) (by omega) le_rfl))

/-- **The path coefficients for two sites.** Degree and bound depend on `σ`, the path length and the bound `B` of the
step functions only. -/
theorem two_poly (σ : ℝ) (k : ℕ) (B : ℝ) (hB : 0 ≤ B) : ∃ (N : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ (L : ℕ) [NeZero L]
    (η : Torus3D L → Bool) (t : ℝ) (S : Finset ℝ) (A : ℝ → Finset (Torus3D L)) (x y : Torus3D L), 0 ≤ t → t ≤ 1 →
    LabCell S A k x → LabCell S A k y →
      (∀ w w', CellPoly S N K fun E =>
        co (A E) (dg σ η (zt t E)) k x (x + w) * co (A E) (dg σ η (zt t E)) k y (y + w')) ∧
      ∀ (S' : Finset ℝ) (G : Torus3D L → Torus3D L → ℝ → ℂ), S ⊆ S' →
        (∀ w ∈ reach L k, ∀ w' ∈ reach L k, ∀ E E', SameCell S' E E' → G w w' E = G w w' E') →
        (∀ w w' E, ‖G w w' E‖ ≤ B) →
        CellPoly S' N K fun E => (∑ w ∈ reach L k, ∑ w' ∈ reach L k, co (A E) (dg σ η (zt t E)) k x (x + w) *
          co (A E) (dg σ η (zt t E)) k y (y + w') * G w w' E) + so2 (A E) (dg σ η (zt t E)) k x y := by
  obtain ⟨N₁, K₁, hN₁, hK₁, h1⟩ := co_poly σ k
  obtain ⟨N₂, K₂, hN₂, hK₂, h2⟩ := so_poly σ k
  set P : ℝ := N₁ * N₁ * (K₁ * K₁) with hP
  have hP1 : 0 ≤ P := by positivity
  set Q : ℝ := (N₁ + N₁ : ℕ) * (1 : ℕ) * (P * B) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set W : ℝ := N₁ * N₂ * (K₁ * K₂) with hW
  have hW0 : 0 ≤ W := by positivity
  set K : ℝ := P + (7 ^ k * (7 ^ k * Q) + (7 ^ k * W + K₂)) with hK
  have hKQ : 0 ≤ (7 : ℝ) ^ k * (7 ^ k * Q) := by positivity
  have hKW : 0 ≤ (7 : ℝ) ^ k * W := by positivity
  refine ⟨N₁ + N₁ + 1 + N₂, K, by linarith, fun L _ η t S A x y ht0 ht1 hx hy => ?_⟩
  have hcard : ((reach L k).card : ℝ) ≤ 7 ^ k := by exact_mod_cast card_reach_le (L := L) k
  have e1 : ∀ w w', CellPoly S (N₁ + N₁) P fun E =>
      co (A E) (dg σ η (zt t E)) k x (x + w) * co (A E) (dg σ η (zt t E)) k y (y + w') := fun w w' =>
    (h1 L η t S A x (x + w) ht0 ht1 hx).mul (h1 L η t S A y (y + w') ht0 ht1 hy)
  refine ⟨fun w w' => (e1 w w').mono (Finset.Subset.refl S) (by omega) (by linarith), fun S' G hS hG hGB => ?_⟩
  have e2 : ∀ w ∈ reach L k, ∀ w' ∈ reach L k, CellPoly S' (N₁ + N₁ + 1) Q fun E =>
      co (A E) (dg σ η (zt t E)) k x (x + w) * co (A E) (dg σ η (zt t E)) k y (y + w') * G w w' E := fun w hw w' hw' =>
    ((e1 w w').mono hS le_rfl le_rfl).mul (cellPoly_const (hG w hw w' hw') (hGB w w'))
  have e3 := CellPoly.sum (reach L k) fun w hw =>
    (CellPoly.sum (reach L k) fun w' hw' => e2 w hw w' hw').mono (Finset.Subset.refl S') le_rfl
      (mul_le_mul_of_nonneg_right hcard hQ0)
  have e4 : ∀ w, CellPoly S (N₁ + N₂) W fun E =>
      co (A E) (dg σ η (zt t E)) k x (x + w) * so (A E) (dg σ η (zt t E)) (x + w) k y := fun w =>
    (h1 L η t S A x (x + w) ht0 ht1 hx).mul (h2 L η t S A y (x + w) ht0 ht1 hy)
  have e5 := (((CellPoly.sum (reach L k) fun w _ => e4 w).mono (Finset.Subset.refl S) le_rfl
    (mul_le_mul_of_nonneg_right hcard hW0))).add
      ((h2 L η t S A x y ht0 ht1 hx).mono (Finset.Subset.refl S) (Nat.le_add_left N₂ N₁) le_rfl)
  refine ((e3.mono (Finset.Subset.refl S') (N' := N₁ + N₁ + 1 + N₂) (by omega)
    (mul_le_mul_of_nonneg_right hcard (by positivity))).add
      (e5.mono hS (N' := N₁ + N₁ + 1 + N₂) (by omega) le_rfl)).mono (Finset.Subset.refl S') le_rfl ?_
  rw [hK]; linarith

end

end Anderson3D.Bdry
