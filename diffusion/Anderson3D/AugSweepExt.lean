import Anderson3D.AugSweepPivot

/-!
# The augmented sweep, part 17: the extension along a sweep

The extension of the test, for a `Path` whose slots satisfy `PivQ` and `LostQ`.

* `ext_smul`: the extension is linear in the test.
* `path_blocks`: the path has the data `SweepBlocks` of the block formula. The phase `V` has the values `0`, `1` and
  `α² / |α|²` only, and it is `1` for the squares with conjugation. A bit which is no pivot is lost with its reserve.
* `path_ext`: the extension of a bounded test is bounded.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

namespace SweepData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (D : SweepData ι n)

lemma extB_smul (c : ℂ) (v : ι → ℂ) (j : ℕ) : D.extB (c • v) j = c • D.extB v j := by
  induction j with
  | zero => funext i; simp only [extB, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  | succ j ih =>
    simp only [extB]
    rw [ih]
    unfold back
    split
    · rfl
    · funext i
      rename_i x _
      by_cases hi : i = x
      · subst hi
        rw [Function.update_self, Pi.smul_apply, Function.update_self]
        unfold pivVal
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      · rw [Function.update_of_ne hi, Pi.smul_apply, Pi.smul_apply, Function.update_of_ne hi]

/-- The extension is linear in the test. -/
lemma ext_smul (c : ℂ) (v : ι → ℂ) : D.ext (c • v) = c • D.ext v := D.extB_smul c v _

/-- A live index which is not live at the end is lost at some slot. -/
lemma exists_lost {i : ι} (h0 : i ∈ D.S 0) (hn : i ∉ D.S n) : ∃ k < n, i ∈ D.S k ∧ i ∉ D.S (k + 1) := by
  classical
  have hex : ∃ k, i ∉ D.S k := ⟨n, hn⟩
  have hk := Nat.find_spec hex
  have hkn : Nat.find hex ≤ n := Nat.find_min' hex hn
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h] at hk; exact hk h0
  rw [hj] at hk hkn
  exact ⟨j, by omega, not_not.1 (Nat.find_min hex (show j < Nat.find hex by omega)), hk⟩

end SweepData

section Blocks

variable {Ω μ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype μ] [DecidableEq μ]

/-- The property of the slots used here. -/
def SlotQ (κ : ℂ →+* ℂ) (D₀ : Finset Ω) (α : Ω → ℂ) (dd : Ω → ℝ) (w ε ρ Kr : ℝ) (a : Node (Stk Ω μ))
    (p : Option (Stk Ω μ)) (θ : ℂ) (S' : Finset (Stk Ω μ)) : Prop :=
  PivQ κ bit D₀ α dd (Sum.elim dd fun _ => 0) w ε ρ Kr a p θ S' ∧ LostQ bit res a p S'

variable {κ : ℂ →+* ℂ} {D₀ : Finset Ω} {α : Ω → ℂ} {dd : Ω → ℝ} {w ε ρ Kr : ℝ}

/-- The modulus before the sweep. -/
def modA (D₀ : Finset Ω) (α : Ω → ℂ) (x : Ω) : ℝ := if x ∈ D₀ then ‖α x‖ else 0

/-- **The extension of a bounded test is bounded.** -/
theorem path_ext {n : ℕ} (D : SweepData (Stk Ω μ) n)
    (hQ : ∀ k < n, SlotQ κ D₀ α dd w ε ρ Kr ⟨D.M k, D.S k⟩ (D.piv k) (D.θ k) (D.S (k + 1))) (hρ : ρ < 1) (hKr : 0 ≤ Kr)
    (hend : ∀ x, (bit x : Stk Ω μ) ∉ D.S n) (hdd : ∀ x, 0 < dd x) {Cd : ℝ} (hCd0 : 0 ≤ Cd) (hCd : ∀ x, dd x ≤ Cd)
    {v : Stk Ω μ → ℂ} {Cv : ℝ} (hCv : 0 < Cv) (hv : ∀ i ∈ D.S n, ‖v i‖ ≤ Cv) (i : Stk Ω μ) :
    ‖D.ext v i‖ ≤ Cv * (1 + Kr / (1 - ρ) * Cd) := by
  have hρ' : 0 < 1 - ρ := sub_pos.2 hρ
  set X : Finset (Stk Ω μ) := Finset.univ.image bit with hX
  have hbX : ∀ x, (bit x : Stk Ω μ) ∈ X := fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hpv : ∀ k < n, ∀ i, D.piv k = some i → ∃ x, i = bit x ∧ ‖D.θ k * D.M k i i‖ < 1 ∧
      ‖D.θ k‖ * ∑ l ∈ D.S k ∩ X, ‖D.M k i l‖ * (Sum.elim dd fun _ => 0) l ≤ ρ * dd x ∧
      ‖D.θ k‖ * ∑ l ∈ D.S k \ X, ‖D.M k i l‖ ≤ Kr * dd x := fun k hk i hi => by
    obtain ⟨x, -, h1, -, h2, h3, h4⟩ := (hQ k hk).1 i hi
    exact ⟨x, h1, h2, h3, h4⟩
  have hb := D.ext_bound (((Cv⁻¹ : ℝ) : ℂ) • v) X (Sum.elim dd fun _ => 0) (ρ := ρ) (κ := Kr) (b := Kr / (1 - ρ)) hρ hKr
    (by rw [mul_div_cancel₀ _ hρ'.ne'])
    (fun i hi => by
      rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hCv).le, ← div_eq_inv_mul,
        div_le_one hCv]
      exact hv i hi)
    (fun i hi => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi; exact hend x)
    (fun k hk i hi => by obtain ⟨x, rfl, -⟩ := hpv k hk i hi; exact hbX x)
    (fun i hi => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi; exact hdd x)
    (fun k hk i hi => by obtain ⟨x, rfl, h1, -⟩ := hpv k hk i hi; exact h1)
    (fun k hk i hi => by obtain ⟨x, rfl, -, h1, -⟩ := hpv k hk i hi; exact h1)
    (fun k hk i hi => by obtain ⟨x, rfl, -, -, h1⟩ := hpv k hk i hi; exact h1)
  have h1 : ‖D.ext (((Cv⁻¹ : ℝ) : ℂ) • v) i‖ ≤ 1 + Kr / (1 - ρ) * Cd := by
    have hK0 : 0 ≤ Kr / (1 - ρ) := div_nonneg hKr hρ'.le
    by_cases hi : i ∈ X
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
      exact (hb.1 _ hi).trans ((mul_le_mul_of_nonneg_left (hCd x) hK0).trans (le_add_of_nonneg_left zero_le_one))
    · exact (hb.2 i hi).trans (le_add_of_nonneg_right (mul_nonneg hK0 hCd0))
  rw [D.ext_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hCv).le, ← div_eq_inv_mul,
    div_le_iff₀ hCv] at h1
  rwa [mul_comm]

/-- **The data of the block formula from a path.** -/
theorem path_blocks (hκ : (∀ z, κ z = z) ∨ ∀ z, κ z = star z) {n : ℕ} (D : SweepData (Stk Ω μ) n)
    (hQ : ∀ k < n, SlotQ κ D₀ α dd w ε ρ Kr ⟨D.M k, D.S k⟩ (D.piv k) (D.θ k) (D.S (k + 1)))
    {N : Matrix Ω Ω ℂ} {Nb : Matrix Ω μ ℂ} {C : Matrix μ μ ℂ} (start : D.M 0 = stackM N Nb C)
    (pad : ∀ i l, l ∉ D.S 0 → D.M 0 i l = 0) (hbit : ∀ x, (bit x : Stk Ω μ) ∈ D.S 0 ↔ x ∈ D₀)
    (hend : ∀ x, (bit x : Stk Ω μ) ∉ D.S n) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {cA : ℝ} (hcA : 1 ≤ cA)
    (hα : ∀ x ∈ D₀, cA⁻¹ ≤ ‖α x‖ ∧ ‖α x‖ ≤ cA) (hε0 : 0 ≤ ε) (hε1 : ε ≤ cA) :
    ∃ (Pv : Finset Ω) (θs V : Ω → ℂ),
      SweepBlocks D N Nb C D₀ Pv (modA D₀ α) θs V w (3 * cA ^ 3 * ε) (4 * cA ^ 3) ∧
      (∀ x ∈ D₀, x ∉ Pv → (res x : Stk Ω μ) ∉ D.S n) ∧
      (∀ x, V x = 0 ∨ V x = 1 ∨ (x ∈ D₀ ∧ V x = α x ^ 2 / (‖α x‖ : ℂ) ^ 2)) ∧ ((∀ z, κ z = star z) → V = fun _ => 1) := by
  classical
  have hcA0 : 0 < cA := by linarith
  have ha0 : ∀ x ∈ D₀, 0 < ‖α x‖ := fun x hx => (inv_pos.2 hcA0).trans_le (hα x hx).1
  -- one pivot
  have key : ∀ x k, k < n → D.piv k = some (bit x) → x ∈ D₀ ∧ ∃ v : ℂ, ‖v‖ ≤ 1 ∧
      ‖D.θ k / (‖α x‖ : ℂ) ^ 2 - w * v‖ ≤ 3 * cA ^ 3 * ε ∧ ‖D.θ k / (‖α x‖ : ℂ)‖ ≤ 4 * cA ^ 3 ∧
      (v = 1 ∨ v = α x ^ 2 / (‖α x‖ : ℂ) ^ 2) ∧ ((∀ z, κ z = star z) → v = 1) := by
    intro x k hk hp
    obtain ⟨y, hy, hxy, ⟨A, hθ, hA⟩, -⟩ := (hQ k hk).1 _ hp
    obtain rfl : x = y := Sum.inl.inj hxy
    refine ⟨hy, ?_⟩
    have hax := ha0 x hy
    have hac : (‖α x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hax.ne'
    have hAn : ‖A‖ ≤ 2 * cA := by
      rcases hA with rfl | ⟨-, h1⟩
      · linarith [(hα x hy).2]
      · linarith [(abs_le.1 h1).2, (hα x hy).2]
    have iso : ∀ z, ‖κ z‖ = ‖z‖ := fun z => by
      rcases hκ with h | h <;> rw [h]
      exact norm_star z
    have h3 : ‖α x‖⁻¹ ≤ cA := by
      have := inv_anti₀ (inv_pos.2 hcA0) (hα x hy).1
      rwa [inv_inv] at this
    have hθn : ‖D.θ k / (‖α x‖ : ℂ)‖ ≤ 4 * cA ^ 3 := by
      rw [hθ, norm_div, norm_mul, norm_mul, iso, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw0, norm_norm,
        div_eq_mul_inv]
      have h2 : ‖A‖ * ‖A‖ ≤ 2 * cA * (2 * cA) := mul_le_mul hAn hAn (norm_nonneg _) (by positivity)
      calc _ ≤ 1 * (2 * cA * (2 * cA)) * cA := mul_le_mul (mul_le_mul hw1 h2 (by positivity) zero_le_one) h3
            (by positivity) (by positivity)
        _ = _ := by ring
    have hexact : ∀ v : ℂ, D.θ k = w * (v * (‖α x‖ : ℂ) ^ 2) → ‖D.θ k / (‖α x‖ : ℂ) ^ 2 - w * v‖ ≤ 3 * cA ^ 3 * ε :=
      fun v hv => by
        rw [hv]
        have : (w : ℂ) * (v * (‖α x‖ : ℂ) ^ 2) / (‖α x‖ : ℂ) ^ 2 - w * v = 0 := by field_simp; ring
        rw [this, norm_zero]; positivity
    -- the modulus: `θ = w |A|²`
    have hmod : D.θ k = w * (‖A‖ : ℂ) ^ 2 → ‖D.θ k / (‖α x‖ : ℂ) ^ 2 - w * 1‖ ≤ 3 * cA ^ 3 * ε := fun hv => by
      have h1 : |‖A‖ - ‖α x‖| ≤ ε := by
        rcases hA with rfl | ⟨-, h1⟩
        · rw [sub_self, abs_zero]; exact hε0
        · exact h1
      have h2 : D.θ k / (‖α x‖ : ℂ) ^ 2 - w * 1 = ((w * ((‖A‖ - ‖α x‖) * (‖A‖ + ‖α x‖)) * (‖α x‖⁻¹ ^ 2) : ℝ) : ℂ) := by
        rw [hv]; push_cast; field_simp; ring
      have h4 : ‖A‖ + ‖α x‖ ≤ 3 * cA := by linarith [(hα x hy).2]
      rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖A‖ + ‖α x‖), abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖α x‖⁻¹ ^ 2)]
      calc _ ≤ 1 * (ε * (3 * cA)) * cA ^ 2 := mul_le_mul (mul_le_mul hw1 (mul_le_mul h1 h4 (by positivity) hε0)
            (by positivity) zero_le_one) (pow_le_pow_left₀ (by positivity) h3 2) (by positivity) (by positivity)
        _ = _ := by ring
    rcases hκ with h | h
    · rcases hA with rfl | ⟨h1, h2⟩
      · refine ⟨α x ^ 2 / (‖α x‖ : ℂ) ^ 2, ?_, hexact _ ?_, hθn, Or.inr rfl, fun h' => ?_⟩
        · rw [norm_div, norm_pow, norm_pow, Complex.norm_real, norm_norm, div_self (pow_ne_zero 2 hax.ne')]
        · rw [hθ, h, div_mul_cancel₀ _ (pow_ne_zero 2 hac)]; ring
        · have h3 : star (α x) = α x := (h' (α x)).symm.trans (h (α x))
          have h4 : (‖α x‖ : ℂ) ^ 2 = α x ^ 2 := by
            rw [← Complex.mul_conj', ← Complex.star_def, h3]; ring
          rw [h4, div_self]
          rw [← h4]; exact pow_ne_zero 2 hac
      · refine ⟨1, by rw [norm_one], hmod ?_, hθn, Or.inl rfl, fun _ => rfl⟩
        rw [hθ, h, h1, Complex.norm_real, norm_norm]; ring
    · refine ⟨1, by rw [norm_one], hmod ?_, hθn, Or.inl rfl, fun _ => rfl⟩
      rw [hθ, h, Complex.star_def, Complex.mul_conj']
  let Pv : Finset Ω := Finset.univ.filter fun x => ∃ k < n, D.piv k = some (bit x)
  have hPv : ∀ x, x ∈ Pv ↔ ∃ k < n, D.piv k = some (bit x) := fun x => by simp [Pv]
  let kk : Ω → ℕ := fun x => if h : ∃ k < n, D.piv k = some (bit x) then h.choose else 0
  have hkk : ∀ x ∈ Pv, kk x < n ∧ D.piv (kk x) = some (bit x) := fun x hx => by
    have h := (hPv x).1 hx
    simp only [kk, dite_eq_left h]
    exact h.choose_spec
  let V : Ω → ℂ := fun x => if (∀ z, κ z = star z) then 1 else if h : x ∈ Pv then
    (key x (kk x) (hkk x h).1 (hkk x h).2).2.choose else 0
  have hV : ∀ x (hx : x ∈ Pv), V x = (key x (kk x) (hkk x hx).1 (hkk x hx).2).2.choose := fun x hx => by
    have h := (key x (kk x) (hkk x hx).1 (hkk x hx).2).2.choose_spec
    simp only [V, dite_eq_left hx]
    split_ifs with hs
    · exact (h.2.2.2.2 hs).symm
    · rfl
  have hPD : Pv ⊆ D₀ := fun x hx => (key x (kk x) (hkk x hx).1 (hkk x hx).2).1
  have hmA : ∀ x ∈ D₀, modA D₀ α x = ‖α x‖ := fun x hx => ite_eq_left hx
  refine ⟨Pv, fun x => D.θ (kk x), V, ⟨start, pad, fun x hx => (hbit x).1 hx, hend, hPD, ?_, ?_, fun x hx => ?_,
    fun x hx => ite_eq_right hx, fun x => ?_, hw0, by positivity, by positivity, fun x hx => ?_, fun x hx => ?_⟩,
    fun x hx hxP => ?_, fun x => ?_, fun hs => ?_⟩
  · intro k hk i hi
    obtain ⟨x, -, rfl, -⟩ := (hQ k hk).1 i hi
    exact ⟨x, (hPv x).2 ⟨k, hk, hi⟩, rfl⟩
  · exact fun x hx => ⟨kk x, (hkk x hx).1, (hkk x hx).2, rfl⟩
  · rw [hmA x hx]; exact ha0 x hx
  · by_cases hx : x ∈ Pv
    · rw [hV x hx]; exact (key x (kk x) (hkk x hx).1 (hkk x hx).2).2.choose_spec.1
    · simp only [V, dite_eq_right hx]
      split_ifs <;> simp
  · rw [hV x hx, hmA x (hPD hx)]; exact (key x (kk x) (hkk x hx).1 (hkk x hx).2).2.choose_spec.2.1
  · rw [hmA x (hPD hx)]; exact (key x (kk x) (hkk x hx).1 (hkk x hx).2).2.choose_spec.2.2.1
  · obtain ⟨k, hk, h1, h2⟩ := D.exists_lost ((hbit x).2 hx) (hend x)
    rcases (hQ k hk).2 x h1 h2 with h3 | h3
    · exact absurd ((hPv x).2 ⟨k, hk, h3⟩) hxP
    · exact fun h4 => h3 (D.S_anti hk le_rfl h4)
  · by_cases hx : x ∈ Pv
    · rw [hV x hx]
      rcases (key x (kk x) (hkk x hx).1 (hkk x hx).2).2.choose_spec.2.2.2.1 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hPD hx, h⟩)
    · simp only [V, dite_eq_right hx]
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  · funext x
    simp only [V, ite_eq_left hs]

end Blocks

end

end Anderson3D.AugSweep
