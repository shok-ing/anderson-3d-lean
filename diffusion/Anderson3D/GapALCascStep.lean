import Anderson3D.GapALCascData

/-!
# Part A, channel `L`: size of one cascade in the new Riesz basis

`wsob` is the bound `∑ W_a |v(π a) - m|² ≤ 4 |∇v|² (2AR)^{1/6} R^{2/3}` for a weight with
`W ≤ A`, `∑ W ≤ R`. It gives a small power of `t` for the products of two marked rows, where the
oscillation bound alone gives none. `cluster_quad_le` is the resulting bound for the rows over a
cluster of ports.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapAL
open AndersonTools

noncomputable section

section Generic

variable {D L : ℕ} [NeZero L]

/-- **Weighted Sobolev bound.** -/
theorem wsob (π : Fin D → Torus3D L)
    (hdup : ∀ x : Torus3D L, (Finset.univ.filter (fun p : Fin D => π p = x)).card ≤ 2)
    {W : Fin D → ℝ} {A R : ℝ} (hW0 : ∀ a, 0 ≤ W a) (hWA : ∀ a, W a ≤ A) (hA : 0 ≤ A)
    (hWR : ∑ a, W a ≤ R) (v : Torus3D L → ℂ) :
    ∑ a, W a * ‖v (π a) - meanT v‖ ^ 2 ≤ 4 * TrialUpdates.torusGradNormSq L v *
      ((Real.sqrt (2 * A * R)) ^ (1 / 3 : ℝ) * R ^ (2 / 3 : ℝ)) := by
  classical
  have hR : 0 ≤ R := le_trans (Finset.sum_nonneg fun a _ => hW0 a) hWR
  set v₀ : Torus3D L → ℂ := fun x => v x - meanT v with hv₀
  have hpair := (TrialUpdates.torus_meanZero_pairing_and_sup_le v₀ (sum_sub_meanT v)).1
  have hgr : TrialUpdates.torusGradNormSq L v₀ = TrialUpdates.torusGradNormSq L v := grad_sub_const v _
  have hg0 := grad_nonneg v
  set M := 2 * Real.sqrt (TrialUpdates.torusGradNormSq L v) with hM
  have hM0 : 0 ≤ M := by positivity
  have hs : ∀ x, ‖v₀ x‖ ≤ M := fun x => sup_sub_mean_le v x
  let w : Torus3D L → ℝ := fun x => ∑ a ∈ Finset.univ.filter (fun p : Fin D => π p = x), W a
  have hw0 : ∀ x, 0 ≤ w x := fun x => Finset.sum_nonneg fun a _ => hW0 a
  have hw2 : ∀ x, w x ≤ 2 * A := fun x => by
    refine (Finset.sum_le_card_nsmul _ _ A fun a _ => hWA a).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdup x) hA
  have hwR : ∑ x, w x ≤ R := by
    refine le_trans (le_of_eq ?_) hWR
    exact Finset.sum_fiberwise Finset.univ π W
  have h1 : ∑ a, W a * ‖v₀ (π a)‖ ^ 2 = ∑ x, w x * ‖v₀ x‖ ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ π]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  let g : Torus3D L → ℂ := fun x => (w x : ℂ) * v₀ x
  have hng : ∀ x, ‖g x‖ = w x * ‖v₀ x‖ := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 x)]
  have h2 : ‖Traces.cInner g v₀‖ = ∑ x, w x * ‖v₀ x‖ ^ 2 := by
    have h3 : Traces.cInner g v₀ = ((∑ x, w x * ‖v₀ x‖ ^ 2 : ℝ) : ℂ) := by
      unfold Traces.cInner
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h4 : star (v₀ x) * v₀ x = ((‖v₀ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      have h5 : star (g x) = (w x : ℂ) * star (v₀ x) := by
        dsimp only [g]; rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [h5, mul_assoc, h4]; push_cast; ring
    rw [h3, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hw0 x) (sq_nonneg _)
  have h1n : TrialUpdates.vecL1Norm g ≤ R * M := by
    unfold TrialUpdates.vecL1Norm
    calc ∑ x, ‖g x‖ ≤ ∑ x, w x * M := Finset.sum_le_sum fun x _ => by
          rw [hng]; exact mul_le_mul_of_nonneg_left (hs x) (hw0 x)
      _ = (∑ x, w x) * M := by rw [Finset.sum_mul]
      _ ≤ R * M := mul_le_mul_of_nonneg_right hwR hM0
  have h2n : Traces.vecNorm g ≤ Real.sqrt (2 * A * R) * M := by
    have h3 : Traces.vecNormSq g ≤ (2 * A * R) * M ^ 2 := by
      unfold Traces.vecNormSq
      calc ∑ x, ‖g x‖ ^ 2 ≤ ∑ x, (2 * A) * M ^ 2 * w x := Finset.sum_le_sum fun x _ => by
            rw [hng, mul_pow]
            have h4 := pow_le_pow_left₀ (norm_nonneg _) (hs x) 2
            calc w x ^ 2 * ‖v₀ x‖ ^ 2 ≤ w x ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
              _ = w x * (w x * M ^ 2) := by ring
              _ ≤ 2 * A * (w x * M ^ 2) :=
                mul_le_mul_of_nonneg_right (hw2 x) (mul_nonneg (hw0 x) (sq_nonneg _))
              _ = _ := by ring
        _ = (2 * A) * M ^ 2 * ∑ x, w x := by rw [Finset.mul_sum]
        _ ≤ (2 * A) * M ^ 2 * R := mul_le_mul_of_nonneg_left hwR (by positivity)
        _ = _ := by ring
    unfold Traces.vecNorm
    refine (Real.sqrt_le_sqrt h3).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM0]
  have hp := hpair g
  rw [hgr, h2] at hp
  have hvn : 0 ≤ Traces.vecNorm g := Traces.vecNorm_nonneg g
  have hln : 0 ≤ TrialUpdates.vecL1Norm g := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have e1 := Real.rpow_le_rpow hvn h2n (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have e2 := Real.rpow_le_rpow hln h1n (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hM0] at e1
  rw [Real.mul_rpow hR hM0] at e2
  have hM3 : M ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ) = M := by
    rw [← Real.rpow_add_of_nonneg hM0 (by norm_num) (by norm_num)]; norm_num
  change ∑ a, W a * ‖v₀ (π a)‖ ^ 2 ≤ _
  rw [h1]
  refine hp.trans ?_
  set X := (Real.sqrt (2 * A * R)) ^ (1 / 3 : ℝ)
  set Y := R ^ (2 / 3 : ℝ)
  have hX : 0 ≤ X := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hY : 0 ≤ Y := Real.rpow_nonneg hR _
  calc M * Traces.vecNorm g ^ (1 / 3 : ℝ) * TrialUpdates.vecL1Norm g ^ (2 / 3 : ℝ)
      ≤ M * (X * M ^ (1 / 3 : ℝ)) * (Y * M ^ (2 / 3 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 hM0) e2 (Real.rpow_nonneg hln _) (by positivity)
    _ = M * (M ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ)) * (X * Y) := by ring
    _ = M ^ 2 * (X * Y) := by rw [hM3]; ring
    _ = _ := by rw [hM, mul_pow, Real.sq_sqrt hg0]; ring

/-- Constant of `wquad_le`. -/
def cQ (a R : ℝ) : ℝ := 8 * R * (a + 4 * ((1 + 2 * a * R) * (1 + R)))

lemma cQ_nonneg {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) : 0 ≤ cQ a R := by unfold cQ; positivity

lemma cQ_scale {a R n : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (hn : 1 ≤ n) :
    cQ (n * a) (n * R) ≤ n ^ 4 * cQ a R := by
  have hn0 : 0 ≤ n := by linarith
  have h1 : 1 + 2 * (n * a) * (n * R) ≤ n ^ 2 * (1 + 2 * a * R) := by
    nlinarith [one_le_pow₀ hn (n := 2)]
  have h2 : 1 + n * R ≤ n * (1 + R) := by nlinarith
  have h3 : (1 + 2 * (n * a) * (n * R)) * (1 + n * R) ≤ n ^ 2 * (1 + 2 * a * R) * (n * (1 + R)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : n * a ≤ n ^ 3 * a :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hn (by norm_num)) ha
  unfold cQ
  calc 8 * (n * R) * (n * a + 4 * ((1 + 2 * (n * a) * (n * R)) * (1 + n * R)))
      ≤ 8 * (n * R) * (n ^ 3 * a + 4 * (n ^ 2 * (1 + 2 * a * R) * (n * (1 + R)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- **Product weights against the energy.** A bound `W ≤ a t g` gives the factor `t g`. -/
theorem wquad_le (π : Fin D → Torus3D L)
    (hdup : ∀ x : Torus3D L, (Finset.univ.filter (fun p : Fin D => π p = x)).card ≤ 2)
    {b t g : ℝ} (hb : 0 < b) (hbt : b ≤ t) (hg1 : g ≤ 1) (hgt : t ^ (1 / 6 : ℝ) ≤ g)
    (f : Fin D → ℂ) (v : Torus3D L → ℂ) {W : Fin D → ℝ} {a R : ℝ} (ha : 0 ≤ a) (hW0 : ∀ i, 0 ≤ W i)
    (hWA : ∀ i, W i ≤ a * (t * g)) (hWR : ∑ i, W i ≤ R) :
    ∑ i, ∑ j, W i * W j * ‖f i - f j‖ ^ 2 ≤ cQ a R * (t * g * splitEnergy π b f v) := by
  have ht : 0 < t := lt_of_lt_of_le hb hbt
  have hg : 0 < g := lt_of_lt_of_le (Real.rpow_pos_of_pos ht _) hgt
  have hR : 0 ≤ R := le_trans (Finset.sum_nonneg fun a _ => hW0 a) hWR
  set E := splitEnergy π b f v
  have hE : 0 ≤ E := splitEnergy_nonneg π hb f v
  obtain ⟨h1, h2, _⟩ := split_parts π hb (le_refl (splitEnergy π b f v))
  have hsob := wsob π hdup hW0 hWA (by positivity) hWR v
  set X := (Real.sqrt (2 * (a * (t * g)) * R)) ^ (1 / 3 : ℝ) * R ^ (2 / 3 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ (1 + 2 * a * R) * (1 + R) * g := by
    have e1 : Real.sqrt (2 * (a * (t * g)) * R) ≤ (1 + 2 * a * R) * t ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have e2 : 2 * (a * (t * g)) * R ≤ (2 * a * R) * t := by
        have := mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ 2 * a * R * t)
        linarith
      refine (Real.sqrt_le_sqrt e2).trans ?_
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [(by positivity : 0 ≤ 2 * a * R)]
    have e3 : (Real.sqrt (2 * (a * (t * g)) * R)) ^ (1 / 3 : ℝ) ≤ (1 + 2 * a * R) * g := by
      refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) e1 (by norm_num)).trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le]
      refine mul_le_mul ?_ (by norm_num at hgt ⊢; exact hgt) (by positivity) (by positivity)
      have : (1 : ℝ) ≤ 1 + 2 * a * R := le_add_of_nonneg_right (by positivity)
      calc _ ≤ (1 + 2 * a * R) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le this (by norm_num)
        _ = _ := Real.rpow_one _
    have e4 : R ^ (2 / 3 : ℝ) ≤ 1 + R := by
      refine (Real.rpow_le_rpow hR (by linarith : R ≤ 1 + R) (by norm_num)).trans ?_
      calc _ ≤ (1 + R) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = _ := Real.rpow_one _
    refine (mul_le_mul e3 e4 (by positivity) (by positivity)).trans_eq ?_
    ring
  have hgr : TrialUpdates.torusGradNormSq L v ≤ t * E := h2.trans (mul_le_mul_of_nonneg_right hbt hE)
  have hγ : ∑ i, W i * ‖f i - meanT v‖ ^ 2 ≤
      2 * (a * (t * g)) * E + 2 * (4 * (t * E) * ((1 + 2 * a * R) * (1 + R) * g)) := by
    have e1 : ∑ i, W i * ‖f i - v (π i)‖ ^ 2 ≤ a * (t * g) * E := by
      calc _ ≤ ∑ i, a * (t * g) * ‖f i - v (π i)‖ ^ 2 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hWA i) (sq_nonneg _)
        _ = a * (t * g) * Traces.vecNormSq (fun i => f i - v (π i)) := by
            unfold Traces.vecNormSq; rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : ∑ i, W i * ‖v (π i) - meanT v‖ ^ 2 ≤ 4 * (t * E) * ((1 + 2 * a * R) * (1 + R) * g) :=
      hsob.trans (mul_le_mul (mul_le_mul_of_nonneg_left hgr (by norm_num)) hXle hX0 (by positivity))
    calc _ ≤ ∑ i, (2 * (W i * ‖f i - v (π i)‖ ^ 2) + 2 * (W i * ‖v (π i) - meanT v‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => by
            have h3 : ‖f i - meanT v‖ ≤ ‖f i - v (π i)‖ + ‖v (π i) - meanT v‖ := by
              have := norm_add_le (f i - v (π i)) (v (π i) - meanT v)
              rwa [sub_add_sub_cancel] at this
            have h4 : ‖f i - meanT v‖ ^ 2 ≤ 2 * ‖f i - v (π i)‖ ^ 2 + 2 * ‖v (π i) - meanT v‖ ^ 2 := by
              have := pow_le_pow_left₀ (norm_nonneg _) h3 2
              nlinarith [sq_nonneg (‖f i - v (π i)‖ - ‖v (π i) - meanT v‖)]
            have := mul_le_mul_of_nonneg_left h4 (hW0 i)
            linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  set Γ := ∑ i, W i * ‖f i - meanT v‖ ^ 2 with hΓ
  have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg fun i _ => mul_nonneg (hW0 i) (sq_nonneg _)
  have hmain : ∑ i, ∑ j, W i * W j * ‖f i - f j‖ ^ 2 ≤ 4 * R * Γ := by
    calc _ ≤ ∑ i, ∑ j, (2 * (W i * ‖f i - meanT v‖ ^ 2) * W j + 2 * W i * (W j * ‖f j - meanT v‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have h3 : ‖f i - f j‖ ≤ ‖f i - meanT v‖ + ‖f j - meanT v‖ := by
              have := norm_sub_le (f i - meanT v) (f j - meanT v)
              rwa [sub_sub_sub_cancel_right] at this
            have h4 : ‖f i - f j‖ ^ 2 ≤ 2 * ‖f i - meanT v‖ ^ 2 + 2 * ‖f j - meanT v‖ ^ 2 := by
              have := pow_le_pow_left₀ (norm_nonneg _) h3 2
              nlinarith [sq_nonneg (‖f i - meanT v‖ - ‖f j - meanT v‖)]
            have := mul_le_mul_of_nonneg_left h4 (mul_nonneg (hW0 i) (hW0 j))
            linarith
      _ = 4 * (∑ i, W i) * Γ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [← hΓ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWR (by norm_num)) hΓ0
  refine hmain.trans ((mul_le_mul_of_nonneg_left hγ (by positivity)).trans_eq ?_)
  unfold cQ; ring

/-- Product of the rows over a cluster `r '' M`, restricted to `S`. -/
theorem cluster_quad_le {T0 : Matrix (Fin D) (Fin D) ℂ} {P0 : Fin D → ℝ} {Pm A0 R : ℝ}
    (hbd : PortBd T0 P0 Pm A0 R) (π : Fin D → Torus3D L)
    (hdup : ∀ x : Torus3D L, (Finset.univ.filter (fun p : Fin D => π p = x)).card ≤ 2)
    {b t g : ℝ} (hb : 0 < b) (hbt : b ≤ t) (hg1 : g ≤ 1) (hgt : t ^ (1 / 6 : ℝ) ≤ g)
    (f : Fin D → ℂ) (v : Torus3D L → ℂ) {κ : Type*} (M : Finset κ) (r : κ → Fin D)
    (S : Finset (Fin D)) {a n : ℝ} (ha : 0 ≤ a) (hn : 1 ≤ n) (hcard : (M.card : ℝ) ≤ n)
    (hent : ∀ i ∈ S, ∀ z ∈ M, ‖T0 i (r z)‖ ^ 2 ≤ a * (t * g)) :
    ∑ i, ∑ j, (if i ∈ S ∧ j ∈ S then (∑ z ∈ M, ‖T0 i (r z)‖ ^ 2) * (∑ z ∈ M, ‖T0 (r z) j‖ ^ 2)
      else 0) * ‖f i - f j‖ ^ 2 ≤ n ^ 4 * cQ a R * (t * g * splitEnergy π b f v) := by
  have ht : 0 < t := lt_of_lt_of_le hb hbt
  have hg : 0 < g := lt_of_lt_of_le (Real.rpow_pos_of_pos ht _) hgt
  let W : Fin D → ℝ := fun i => if i ∈ S then ∑ z ∈ M, ‖T0 i (r z)‖ ^ 2 else 0
  have hin : ∀ i, 0 ≤ ∑ z ∈ M, ‖T0 i (r z)‖ ^ 2 := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW0 : ∀ i, 0 ≤ W i := fun i => by
    dsimp only [W]; split_ifs
    · exact hin i
    · exact le_rfl
  have hWA : ∀ i, W i ≤ n * a * (t * g) := fun i => by
    dsimp only [W]; split_ifs with hi
    · refine (Finset.sum_le_card_nsmul _ _ _ (hent i hi)).trans ?_
      rw [nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    · positivity
  have hWR : ∑ i, W i ≤ n * R := by
    calc ∑ i, W i ≤ ∑ i, ∑ z ∈ M, ‖T0 i (r z)‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          dsimp only [W]; split_ifs
          · exact le_rfl
          · exact hin i
      _ = ∑ z ∈ M, ∑ i, ‖T0 i (r z)‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ _z ∈ M, R := Finset.sum_le_sum fun z _ => hbd.col (r z)
      _ ≤ n * R := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard hbd.R_nn
  have h := wquad_le π hdup hb hbt hg1 hgt f v (by positivity) hW0 hWA hWR
  have hE : 0 ≤ splitEnergy π b f v := splitEnergy_nonneg π hb f v
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right (cQ_scale ha hbd.R_nn hn)
    (by positivity)))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsw : ∑ z ∈ M, ‖T0 (r z) j‖ ^ 2 = ∑ z ∈ M, ‖T0 j (r z)‖ ^ 2 :=
    Finset.sum_congr rfl fun z _ => by rw [hbd.sym]
  dsimp only [W]
  rw [hsw]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

end Generic

end

end Anderson3D.GapALCasc
