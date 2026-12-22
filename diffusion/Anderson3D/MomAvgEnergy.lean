import Anderson3D.MomAvgBlock

/-!
# Steps 25 and 26, averaged: from real energies to height `t`

* `EndAt`: what is known at one real energy, off a finite set: the final operator of every good sample, and the average moment
  of order `2 r` of the active endpoints (Theorem A).
* `height_avg`: the average over the good samples of a cross block of `t P (H - E - i t)⁻¹ P`, with an explicit bound.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces Filter Topology
open scoped BigOperators ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {Ω : Type*}

/-- **Input at one real energy `e`**: the final operators of the good samples `s`, and Theorem A at the order `2 r`. -/
def EndAt (s : Finset Ω) (q : Ω → ℝ) (H : Ω → Matrix n n ℂ) (P : Ω → Finset n) (t c C : ℝ) (d : n → n → ℝ) (r : ℕ) (A e : ℝ) : Prop :=
  ∃ (D : Ω → Finset n) (w : Ω → n → ℂ) (U : Ω → Matrix n n ℂ), (∀ ω ∈ s, EndPt (H ω) (P ω) (D ω) t e c C (w ω) (U ω)) ∧
    ∑ ω ∈ s, q ω * endMom (D ω) t (U ω) d (2 * r) ≤ A * Fintype.card n

/-- Cutoff between two levels. -/
def clampX (Δ : n → ℝ) (k j : ℕ) (a : n) : ℝ := max 0 (min 1 (((k : ℝ) + 1) * Δ a - j))

lemma clamp_lip (x y : ℝ) : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  rw [max_comm 0, max_comm 0, min_comm 1 x, min_comm 1 y]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_le]
  have h1 := neg_abs_le (x - y)
  have h2 := le_abs_self (x - y)
  constructor <;> rcases le_total x 1 with a | a <;> rcases le_total y 1 with b | b <;> simp only [min_eq_left, min_eq_right, a, b] <;>
    linarith [abs_nonneg (x - y)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Steps 24 to 26 for the average over the samples**, at one energy `E`. `F` is a finite set of energies. -/
theorem height_avg (s : Finset Ω) {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω ∈ s, q ω ≤ 1) {H : Ω → Matrix n n ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) {P : Ω → Finset n} {m : Ω → n → ℝ} {Co Th Bb : Ω → ι → Finset n} {t c C h₀ : ℝ}
    (hC : ∀ ω ∈ s, Clus (H ω) (P ω) (m ω) h₀ (Co ω) (Th ω) (Bb ω)) (hc : 0 < c) (hcl : c ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hC1 : 1 ≤ C) (hh : 0 ≤ h₀) (hsm : ∀ ω ∈ s, ∀ i, 4 * C ^ 2 * (t * m ω i) ≤ 1) {d : n → n → ℝ}
    {A Cm : ℝ} (hA : 0 ≤ A) (hCm : 0 ≤ Cm) (r : ℕ) {E δ : ℝ} (hδ : 0 < δ) {F : Set ℝ} (hF : F.Finite)
    (hend : ∀ e : ℝ, |e - E| < δ → e ∉ F → EndAt s q H P t c C d r A e)
    (hsize : ∑ ω ∈ s, q ω * ∑ i, m ω i ^ 612 ≤ Cm * Fintype.card n)
    {Δ : Ω → n → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hΔ : ∀ ω a b, |Δ ω a - Δ ω b| ≤ κ * (Real.sqrt t * d a b)) {I J : Ω → Finset n}
    (hI : ∀ ω, ∀ x ∈ I ω, Δ ω x ≤ 0) (hJ : ∀ ω, ∀ x ∈ J ω, 1 < Δ ω x) {lam h M S : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hh1 : 1 ≤ h) (hM : 4 * kR C h₀ * h ^ 3 ≤ M) (hS : 0 ≤ S) (D N : ℕ) :
    ∑ ω ∈ s, q ω * gd ((S : ℂ) • (projMat (I ω) * cz (H ω) (P ω) t (E + Complex.I * t) * projMat (J ω))) ≤
      N * (N + 1) * (blockF c C h₀ Cm (N * κ) lam h M A (2 ^ D * (S * (N + 1))) r * t +
          (S * (N + 1) * (2 * t / δ) ^ D) ^ 2) * Fintype.card n +
        (S * (N + 1) * (1 / 2) ^ N) ^ 2 * ∑ ω ∈ s, q ω * hsNormSq (cz (H ω) (P ω) t (E + Complex.I * t)) := by
  set sc : ℝ := 2 ^ D * (S * (N + 1)) with hsc
  have hsc0 : 0 ≤ sc := by positivity
  set B := blockF c C h₀ Cm (N * κ) lam h M A sc r * (t * Fintype.card n) with hB
  have hK1 : 1 ≤ kR C h₀ := kR_one C h₀
  have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh1
  have hM1 : 1 ≤ M := by nlinarith
  have hS0 := kS_nonneg (c := c) (C := C) h₀
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (1 + sc ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg sc])
    rw [hB]; unfold blockF; positivity
  have h1 : ∀ k < N, ∀ j ≤ k, ∀ e : ℝ, |e - E| < δ → e ∉ F →
      ∑ ω ∈ s, q ω * gd ((sc : ℂ) • (projMat (lowS (Δ ω) (j * (1 / ((k : ℝ) + 1)))) *
        bz (H ω) (P ω) t e * projMat (highS (Δ ω) ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1)))))) ≤ B := by
    intro k hk j _ e he heF
    obtain ⟨D', w, U, a1, a2⟩ := hend e he heF
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine block_avg s hq hq1 a1 hC hc hcl ht ht1 hC1 hh hsm r a2 hsize (X := fun ω => clampX (Δ ω) k j)
      (fun ω a => le_max_left _ _) (fun ω a => max_le zero_le_one (min_le_left _ _)) (κ := N * κ) (by positivity)
      (fun ω a b => ?_) (fun ω a ha => ?_) (fun ω a ha => ?_) hl hl1 hh1 hM hsc0
    · refine (clamp_lip _ _).trans ?_
      have e1 : ((k : ℝ) + 1) * Δ ω a - j - (((k : ℝ) + 1) * Δ ω b - j) = ((k : ℝ) + 1) * (Δ ω a - Δ ω b) := by ring
      rw [e1, abs_mul, abs_of_pos hk0]
      have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      calc _ ≤ (N : ℝ) * (κ * (Real.sqrt t * d a b)) := mul_le_mul hkN (hΔ ω a b) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = _ := by ring
    · have h2 := (mem_filter.1 ha).2
      have h3 : ((k : ℝ) + 1) * Δ ω a - j ≤ 0 := by
        rw [mul_one_div, le_div_iff₀ hk0] at h2; linarith
      exact max_eq_left ((min_le_right _ _).trans h3)
    · have h2 := (mem_filter.1 ha).2
      have h3 : 1 ≤ ((k : ℝ) + 1) * Δ ω a - j := by
        rw [mul_one_div, div_lt_iff₀ hk0] at h2; push_cast at h2; linarith
      change max 0 (min 1 _) = 1
      rw [min_eq_left h3]; exact max_eq_right zero_le_one
  have h2 : ∀ k < N, ∀ j ≤ k, ∀ e : ℝ, |e - E| < δ → (∀ ω ∈ s, e ∉ badE (H ω) (P ω) t) →
      ∑ ω ∈ s, q ω * gd ((sc : ℂ) • (projMat (lowS (Δ ω) (j * (1 / ((k : ℝ) + 1)))) *
        bz (H ω) (P ω) t e * projMat (highS (Δ ω) ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1)))))) ≤ B := by
    intro k hk j hj e he hb
    have hcont : ContinuousAt (fun e : ℝ => ∑ ω ∈ s, q ω * gd ((sc : ℂ) • (projMat (lowS (Δ ω) (j * (1 / ((k : ℝ) + 1)))) *
        bz (H ω) (P ω) t (e : ℂ) * projMat (highS (Δ ω) ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1)))))) ) e := by
      refine tendsto_finsetSum _ fun ω hω => Tendsto.const_mul _ ?_
      have h3 : ContinuousAt (fun z : ℂ => bz (H ω) (P ω) t z) (e : ℂ) :=
        continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (bz_analytic (H ω) (P ω) t (hb ω hω) i j).continuousAt
      have h4 : ContinuousAt (fun e : ℝ => bz (H ω) (P ω) t (e : ℂ)) e :=
        ContinuousAt.comp (g := fun z : ℂ => bz (H ω) (P ω) t z) h3 Complex.continuous_ofReal.continuousAt
      have h5 : Continuous fun Z : Matrix n n ℂ => gd ((sc : ℂ) • (projMat (lowS (Δ ω) (j * (1 / ((k : ℝ) + 1)))) * Z *
          projMat (highS (Δ ω) ((j + 1 : ℕ) * (1 / ((k : ℝ) + 1)))))) :=
        continuous_gd.comp (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul (sc : ℂ))
      exact (h5.continuousAt.comp h4).tendsto
    refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {e}ᶜ))) ?_
    have g1 : ∀ᶠ x in 𝓝[≠] e, |x - E| < δ := nhdsWithin_le_nhds
      ((isOpen_lt (by fun_prop : Continuous fun x : ℝ => |x - E|) continuous_const).mem_nhds he)
    have g2 : ∀ᶠ x in 𝓝[≠] e, x ∉ F := by
      have : (F \ {e})ᶜ ∈ 𝓝 e := (hF.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with x hx hx2 hxF
      exact hx ⟨hxF, hx2⟩
    filter_upwards [g1, g2] with x hx1 hx2
    exact h1 k hk j hj x hx1 hx2
  refine (block_transfer s q hq hH P I J Δ hI hJ ht hδ hS hB0 D N h2).trans (add_le_add_left ?_ _)
  have hNN : (0 : ℝ) ≤ N * (N + 1) := by positivity
  rw [mul_assoc ((N : ℝ) * (N + 1))]
  refine mul_le_mul_of_nonneg_left ?_ hNN
  rw [add_mul, hB, mul_assoc _ t]
  refine add_le_add_right ?_ _
  rw [mul_comm ((S * (↑N + 1) * (2 * t / δ) ^ D) ^ 2)]
  exact mul_le_of_le_one_left (by positivity) hq1

end

end Anderson3D.Msd
