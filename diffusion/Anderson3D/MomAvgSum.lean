import Anderson3D.MomAvgScale
import Anderson3D.MomAvgDef

/-!
# Theorem B on one horizon: the sum over the scales

* `dyadic`: a fourth power against the indicators of the scales.
* `horizon_fourth`: `torusFourth ≤ Cf` for every horizon with the data `HorD`, for `L ≤ 4 t ^ (-20)`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix MeasureTheory
open Anderson3D.TraceBridge
open scoped BigOperators

noncomputable section

/-- Radius of the scale `j`. -/
def rhoJ (t : ℝ) (j : ℕ) : ℕ := ⌈Real.exp j / Real.sqrt t⌉₊

lemma rhoJ_mono (t : ℝ) {i j : ℕ} (h : i ≤ j) : rhoJ t i ≤ rhoJ t j :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by exact_mod_cast h)) (Real.sqrt_nonneg t))

lemma dist_le {L : ℕ} [NeZero L] (x y : Torus3D L) : (torusGeo L).d x y ≤ 3 * L := by
  have h : ∀ i, ResetGeom.zmodDist (x i) (y i) ≤ L := fun i => by
    unfold ResetGeom.zmodDist
    exact (min_le_left _ _).trans (ZMod.val_lt _).le
  change ∑ i, ResetGeom.zmodDist (x i) (y i) ≤ 3 * L
  refine (sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  simp

lemma scale_pow {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {j d : ℕ} (h : d ≤ 4 * rhoJ t j) :
    (1 + Real.sqrt t * d) ^ 4 ≤ 6561 * Real.exp (4 * j) := by
  have h0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
  have h2 : (rhoJ t j : ℝ) ≤ Real.exp j / Real.sqrt t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h3 : (d : ℝ) ≤ 4 * (rhoJ t j : ℝ) := by exact_mod_cast h
  have h4 : 1 ≤ Real.exp (j : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
  have h5 : Real.sqrt t * d ≤ 4 * (Real.exp j + Real.sqrt t) := by
    calc Real.sqrt t * d ≤ Real.sqrt t * (4 * (Real.exp j / Real.sqrt t + 1)) := mul_le_mul_of_nonneg_left (by linarith) h0.le
      _ = _ := by field_simp
  have h6 : 1 + Real.sqrt t * d ≤ 9 * Real.exp j := by linarith
  refine (pow_le_pow_left₀ (by positivity) h6 4).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]; norm_num

lemma dyadic {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (j₀ J : ℕ) {d : ℕ} (hd : d ≤ 4 * rhoJ t (J + 1)) :
    (1 + Real.sqrt t * d) ^ 4 ≤ 6561 * Real.exp (4 * j₀) +
      ∑ j ∈ (range (J + 1)).filter (j₀ ≤ ·), 6561 * Real.exp 4 * Real.exp (4 * j) * (if 4 * rhoJ t j < d then 1 else 0) := by
  have h0 : ∀ j ∈ (range (J + 1)).filter (j₀ ≤ ·), 0 ≤ 6561 * Real.exp 4 * Real.exp (4 * (j : ℝ)) * (if 4 * rhoJ t j < d then 1 else 0) :=
    fun j _ => by split_ifs <;> positivity
  by_cases h1 : d ≤ 4 * rhoJ t j₀
  · linarith [scale_pow ht ht1 h1, sum_nonneg h0]
  · push Not at h1
    have hex : ∃ j, j₀ ≤ j ∧ d ≤ 4 * rhoJ t (j + 1) := by
      by_cases h : j₀ ≤ J
      · exact ⟨J, h, hd⟩
      · push Not at h
        have hm := rhoJ_mono t (show J + 1 ≤ j₀ by omega)
        omega
    classical
    set j := Nat.find hex with hj
    obtain ⟨h2, h3⟩ : j₀ ≤ j ∧ d ≤ 4 * rhoJ t (j + 1) := Nat.find_spec hex
    have h4 : 4 * rhoJ t j < d := by
      rcases h2.eq_or_lt with h5 | h5
      · rw [← h5]; exact h1
      · by_contra h6
        push Not at h6
        have h7 : ¬ (j₀ ≤ j - 1 ∧ d ≤ 4 * rhoJ t (j - 1 + 1)) := Nat.find_min hex (by omega)
        exact h7 ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact h6⟩
    have h5 : j ≤ J := by
      by_contra h6
      push Not at h6
      have hm := rhoJ_mono t (show J + 1 ≤ j by omega)
      omega
    have h6 := single_le_sum h0 (mem_filter.2 ⟨mem_range.2 (by omega : j < J + 1), h2⟩)
    rw [ite_eq_left h4, mul_one] at h6
    have h7 := scale_pow ht ht1 h3
    have e : 6561 * Real.exp (4 * ((j + 1 : ℕ) : ℝ)) = 6561 * Real.exp 4 * Real.exp (4 * j) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    rw [e] at h7
    linarith [Real.exp_pos (4 * (j₀ : ℝ))]

set_option maxHeartbeats 1000000 in
/-- **Theorem B on one horizon.** -/
theorem horizon_fourth (σ : ℝ) {c C Cm δ c₁ c₂ a Cη cη η : ℝ} (hc : 0 < c) (hcl : c ≤ 1) (hC1 : 1 ≤ C) (hCm : 0 ≤ Cm) (hδ : 0 < δ)
    (h12 : c₁ ≤ c₂) (ha : 1 ≤ a) (hCη : 0 ≤ Cη) (hcη : 0 < cη) (hη : 0 < η) (haη : 2 ≤ a * η) (Y₀ : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ CA : ℝ, 1 ≤ CA → ∃ S₀ Cf : ℝ, 200 ≤ S₀ ∧ 0 ≤ Cf ∧
      ∀ {L : ℕ} [NeZero L] {Y : Type} [Fintype Y] {v : Y → ℝ}
        {Good : (Torus3D L → Bool) × Y → Prop} {T : (Torus3D L → Bool) × Y → Torus3D L → Prop} {t Sg : ℝ} {r₀ : ℕ}
        {Fb : ℕ → Y → Torus3D L → Prop} {Nb : ℕ → (Torus3D L → Bool) → Y → Torus3D L → Prop},
        HorD σ (torusProductSpace L).prob v Good T t Sg c C Cm δ c₁ c₂ K₀ a CA Cη cη η Y₀ r₀ Fb Nb → S₀ ≤ Sg →
        (L : ℝ) ≤ 4 * Real.exp (20 * Sg) → torusFourth L σ t c₁ c₂ ≤ Cf := by
  obtain ⟨K₀, hK0, hsc⟩ := scale_mass σ hc hcl hC1 hCm hδ h12 ha hCη hcη hη haη Y₀
  refine ⟨K₀, hK0, fun CA hCA => ?_⟩
  obtain ⟨ℓ₀, S₀, C₀, hℓ0, hS0, hC0, hsc⟩ := hsc CA hCA
  set j₀ : ℕ := ⌈ℓ₀⌉₊ with hj₀
  refine ⟨S₀, 6561 * Real.exp (4 * j₀) * Real.pi + 6561 * Real.exp 4 * C₀ * 2, hS0, by have := Real.pi_pos; positivity, ?_⟩
  intro L _ Y _ v Good T t Sg r₀ Fb Nb hD hSg hL
  have hSg2 : 200 ≤ Sg := hS0.trans hSg
  have ht := hD.ht
  have ht0 : 0 < t := by rw [ht]; exact Real.exp_pos _
  have ht1 : t ≤ 1 := by rw [ht]; exact Real.exp_le_one_iff.2 (by linarith)
  set p := (torusProductSpace L).prob with hp
  set J : ℕ := ⌊20 * Sg⌋₊ with hJ
  set N : ℝ := ((Fintype.card (Torus3D L) : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set g : (Torus3D L → Bool) → Torus3D L → Torus3D L → ℝ := fun η x l => ∫ E in Set.Icc c₁ c₂, t * ‖rz σ η t E x l‖ ^ 2 with hg
  have g0 : ∀ η x l, 0 ≤ g η x l := fun η x l => integral_nonneg fun E => by positivity
  have hdist : ∀ x y : Torus3D L, (torusGeo L).d x y ≤ 4 * rhoJ t (J + 1) := fun x y => by
    have h1 : ((torusGeo L).d x y : ℝ) ≤ 3 * L := by exact_mod_cast dist_le x y
    have h2 : 20 * Sg ≤ ((J + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
    have h3 : Real.exp (20 * Sg + Sg / 2) ≤ (rhoJ t (J + 1) : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      rw [← ray_le ht]; exact Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_add] at h3
    have h4 := big_exp hSg2
    have h5 := Real.exp_pos (20 * Sg)
    have h6 : 3 * Real.exp (20 * Sg) ≤ Real.exp (20 * Sg) * Real.exp (Sg / 2) := by nlinarith
    have h7 : ((torusGeo L).d x y : ℝ) ≤ 4 * (rhoJ t (J + 1) : ℝ) := by linarith
    exact_mod_cast h7
  -- integral of one sample
  have h1 : ∀ η, ∫ E in Set.Icc c₁ c₂, ∑ x, ∑ l, t * ‖torusRes3DOf L σ η (E + Complex.I * t) x l‖ ^ 2 *
      (1 + Real.sqrt t * ResetGeom.torusL1Dist L x l) ^ 4 = ∑ x, ∑ l, g η x l * (1 + Real.sqrt t * ((torusGeo L).d x l : ℝ)) ^ 4 := by
    intro η
    have hc' : ∀ x l, IntegrableOn (fun E : ℝ => t * ‖rz σ η t E x l‖ ^ 2 * (1 + Real.sqrt t * ((torusGeo L).d x l : ℝ)) ^ 4) (Set.Icc c₁ c₂) volume :=
      fun x l => ((continuous_const.mul ((ent_cont η ht0 x l).norm.pow 2)).mul continuous_const).continuousOn.integrableOn_Icc
    have h2 := integral_finsetSum (μ := volume.restrict (Set.Icc c₁ c₂)) univ fun x _ => integrable_finsetSum univ fun l _ => hc' x l
    refine h2.trans (sum_congr rfl fun x _ => ?_)
    rw [integral_finsetSum univ fun l _ => hc' x l]
    exact sum_congr rfl fun l _ => integral_mul_const _ _
  -- one sample against the scales
  have h2 : ∀ η, ∑ x, ∑ l, g η x l * (1 + Real.sqrt t * ((torusGeo L).d x l : ℝ)) ^ 4 ≤ 6561 * Real.exp (4 * j₀) * (Real.pi * N) +
      ∑ j ∈ (range (J + 1)).filter (j₀ ≤ ·), 6561 * Real.exp 4 * Real.exp (4 * j) *
        ∑ x, ∑ l, (if 4 * rhoJ t j < (torusGeo L).d x l then g η x l else 0) := by
    intro η
    have h3 : ∀ x l, g η x l * (1 + Real.sqrt t * ((torusGeo L).d x l : ℝ)) ^ 4 ≤ 6561 * Real.exp (4 * j₀) * g η x l +
        ∑ j ∈ (range (J + 1)).filter (j₀ ≤ ·), 6561 * Real.exp 4 * Real.exp (4 * j) * (if 4 * rhoJ t j < (torusGeo L).d x l then g η x l else 0) := by
      intro x l
      refine (mul_le_mul_of_nonneg_left (dyadic ht0 ht1 j₀ J (hdist x l)) (g0 η x l)).trans (le_of_eq ?_)
      rw [mul_add, mul_sum]
      refine congrArg₂ _ (mul_comm _ _) (sum_congr rfl fun j _ => ?_)
      split_ifs <;> ring
    refine (sum_le_sum fun x _ => sum_le_sum fun l _ => h3 x l).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (le_of_eq ?_)
    · refine (sum_le_sum fun x _ => row_mass (σ := σ) η ht0 h12 x).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul, mul_comm, card_univ]
    · calc _ = ∑ x, ∑ j ∈ (range (J + 1)).filter (j₀ ≤ ·), ∑ l, 6561 * Real.exp 4 * Real.exp (4 * (j : ℝ)) *
            (if 4 * rhoJ t j < (torusGeo L).d x l then g η x l else 0) := sum_congr rfl fun x _ => sum_comm
        _ = _ := by rw [sum_comm]; simp only [mul_sum]
  -- average
  have h4 : ∑ η, p η * ∑ x, ∑ l, g η x l * (1 + Real.sqrt t * ((torusGeo L).d x l : ℝ)) ^ 4 ≤
      (6561 * Real.exp (4 * j₀) * Real.pi + 6561 * Real.exp 4 * C₀ * 2) * N := by
    refine (sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (h2 η) (hD.hp η)).trans ?_
    simp only [mul_add, sum_add_distrib]
    rw [← sum_mul, hD.hp1, one_mul]
    have h5 : ∑ η, p η * ∑ j ∈ (range (J + 1)).filter (j₀ ≤ ·), 6561 * Real.exp 4 * Real.exp (4 * (j : ℝ)) *
        ∑ x, ∑ l, (if 4 * rhoJ t j < (torusGeo L).d x l then g η x l else 0) =
        ∑ j ∈ (range (J + 1)).filter (j₀ ≤ ·), 6561 * Real.exp 4 * Real.exp (4 * (j : ℝ)) *
          ∑ η, p η * ∑ x, ∑ l, (if 4 * rhoJ t j < (torusGeo L).d x l then g η x l else 0) := by
      have e1 : ∀ η, p η * ∑ j ∈ (range (J + 1)).filter (j₀ ≤ ·), 6561 * Real.exp 4 * Real.exp (4 * (j : ℝ)) *
          ∑ x, ∑ l, (if 4 * rhoJ t j < (torusGeo L).d x l then g η x l else 0) =
          ∑ j ∈ (range (J + 1)).filter (j₀ ≤ ·), 6561 * Real.exp 4 * Real.exp (4 * (j : ℝ)) *
            (p η * ∑ x, ∑ l, (if 4 * rhoJ t j < (torusGeo L).d x l then g η x l else 0)) := fun η => by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [sum_congr rfl fun η _ => e1 η, sum_comm]
      exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    rw [h5]
    have h6 : ∀ j ∈ (range (J + 1)).filter (j₀ ≤ ·), 6561 * Real.exp 4 * Real.exp (4 * (j : ℝ)) *
        ∑ η, p η * ∑ x, ∑ l, (if 4 * rhoJ t j < (torusGeo L).d x l then g η x l else 0) ≤
        6561 * Real.exp 4 * C₀ * N * (1 / 2) ^ j := by
      intro j hj
      obtain ⟨a1, a2⟩ := mem_filter.1 hj
      have a3 : (j : ℝ) ≤ 20 * Sg := (Nat.le_floor_iff (by linarith)).1 (by have := mem_range.1 a1; omega)
      have a4 : ℓ₀ ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast a2)
      have a5 := hsc hD hSg (j : ℝ) a4 a3
      have a6 : Real.exp (4 * (j : ℝ)) * Real.exp (-(10 * j)) ≤ (1 / 2) ^ j := by
        rw [← Real.exp_add]
        have b1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le b1 j)
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
      have a7 : (0 : ℝ) ≤ C₀ * N := mul_nonneg hC0 hN0
      calc _ ≤ 6561 * Real.exp 4 * Real.exp (4 * (j : ℝ)) * (C₀ * Real.exp (-(10 * j)) * N) :=
            mul_le_mul_of_nonneg_left a5 (by positivity)
        _ = 6561 * Real.exp 4 * (C₀ * N) * (Real.exp (4 * (j : ℝ)) * Real.exp (-(10 * j))) := by ring
        _ ≤ 6561 * Real.exp 4 * (C₀ * N) * (1 / 2) ^ j := mul_le_mul_of_nonneg_left a6 (by positivity)
        _ = _ := by ring
    have h7 : ∑ j ∈ (range (J + 1)).filter (j₀ ≤ ·), ((1 : ℝ) / 2) ^ j ≤ 2 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans (sum_geometric_two_le _)
    have h8 := (sum_le_sum h6).trans (le_of_eq (mul_sum _ _ _).symm)
    have h9 : 0 ≤ 6561 * Real.exp 4 * C₀ * N := by positivity
    linarith [mul_le_mul_of_nonneg_left h7 h9]
  -- volume
  have hNL : N = (L : ℝ) ^ 3 := by rw [hN, card_torus3D]; push_cast; rfl
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  unfold torusFourth
  rw [inv_mul_le_iff₀ hL0]
  calc _ = ∑ η, p η * ∑ x, ∑ l, g η x l * (1 + Real.sqrt t * ((torusGeo L).d x l : ℝ)) ^ 4 :=
        sum_congr rfl fun η _ => congrArg _ (h1 η)
    _ ≤ _ := h4
    _ = _ := by rw [hNL, mul_comm]

end

end Anderson3D.Msd
