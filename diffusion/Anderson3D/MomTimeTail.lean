import Anderson3D.MomTimePoly
import Anderson3D.ResetAndGeometry
import Anderson3D.MsdLimit

/-!
# Time transfer: boxes, torus projection and the far tail

* `box R`: the sites at `ℓ¹` distance at most `R` from the origin, with at most `(2R + 1)³` points.
* `tsum_split`: a sum over `ℤ³` splits into the box and the sites outside it.
* `proj_dist`, `proj_inj`, `box_sum_le`: on a box with `2R < L` the projection to the torus keeps distances and is
  injective.
* `siteSq_sq_le`: `(∑ xᵢ²)² ≤ |x|₁⁴`.
* `tail_le`: the far tail of `|x|₁⁴ Ek(|x|₁)²` is at most `Ctail (m₀² + m₆² A¹² / R)` with `A = 2 e² M T`.
-/

namespace Anderson3D.MomTime

open MeasureTheory Anderson3D.Operator

/-- The sites at `ℓ¹` distance at most `R` from the origin. -/
def box (R : ℕ) : Finset Site3D :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) R).filter (fun x => l1Dist3D x 0 ≤ R)

lemma l1_eq (x : Site3D) : l1Dist3D x 0 = (x 0).natAbs + (x 1).natAbs + (x 2).natAbs := by
  simp [l1Dist3D, Fin.sum_univ_three]

lemma natAbs_le_l1 (x : Site3D) (i : Fin 3) : (x i).natAbs ≤ l1Dist3D x 0 := by
  rw [l1_eq]
  fin_cases i
  · change (x 0).natAbs ≤ _; omega
  · change (x 1).natAbs ≤ _; omega
  · change (x 2).natAbs ≤ _; omega

lemma natAbs_le_linf (x : Site3D) (i : Fin 3) : (x i).natAbs ≤ linfDist3D x 0 := by
  unfold linfDist3D
  simp only [Pi.zero_apply, sub_zero]
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma linf_le_l1 (x : Site3D) : linfDist3D x 0 ≤ l1Dist3D x 0 := by
  rw [l1_eq]
  unfold linfDist3D
  simp only [Pi.zero_apply, sub_zero]
  omega

lemma mem_box {R : ℕ} {x : Site3D} : x ∈ box R ↔ l1Dist3D x 0 ≤ R := by
  unfold box
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have := natAbs_le_l1 x i
  rw [Finset.mem_Icc]
  omega

lemma card_box_le (R : ℕ) : ((box R).card : ℝ) ≤ (2 * R + 1) ^ 3 := by
  have h1 : (box R).card ≤ (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) R).card :=
    Finset.card_filter_le _ _
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc] at h1
  have h2 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [h2] at h1
  exact_mod_cast h1

/-- A sum over `ℤ³` is at most the box part plus the part outside the box. -/
lemma tsum_split (f : Site3D → ENNReal) (R : ℕ) :
    ∑' x, f x ≤ ∑ x ∈ box R, f x + ∑' x, (if R < l1Dist3D x 0 then f x else 0) := by
  rw [sum_eq_tsum_indicator f (box R), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum (fun x => ?_)
  by_cases h : l1Dist3D x 0 ≤ R
  · rw [Set.indicator_of_mem (Finset.mem_coe.2 (mem_box.2 h))]
    exact le_self_add
  · rw [ite_eq_left (by omega)]
    exact le_add_self

/-- On a box with `2R < L`, the torus projection keeps the distance to the origin. -/
lemma proj_dist (L : ℕ) [NeZero L] (x : Site3D) (hx : 2 * linfDist3D x 0 < L) :
    ResetGeom.torusL1Dist L (projTorus L x) (projTorus L 0) = l1Dist3D x 0 := by
  unfold ResetGeom.torusL1Dist l1Dist3D
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi := natAbs_le_linf x i
  have h0 : projTorus L 0 i = 0 := by simp [projTorus]
  have hxi : projTorus L x i = 0 + ((x i : ℤ) : ZMod L) := by simp [projTorus]
  rw [h0, hxi, ResetGeom.zmodDist_comm, ResetGeom.zmodDist_add_intCast 0 (by omega)]
  simp

lemma proj_inj (L : ℕ) [NeZero L] {x y : Site3D} (hx : 2 * linfDist3D x 0 < L) (hy : 2 * linfDist3D y 0 < L)
    (h : projTorus L x = projTorus L y) : x = y :=
  calc x = torusRep L (projTorus L x) := (torusRep_projTorus hx).symm
    _ = torusRep L (projTorus L y) := by rw [h]
    _ = y := torusRep_projTorus hy

lemma box_sum_le (L : ℕ) [NeZero L] (R : ℕ) (hR : 2 * R < L) (f : Torus3D L → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ x ∈ box R, f (projTorus L x) ≤ ∑ a, f a := by
  have hinj : Set.InjOn (projTorus L) (box R : Set Site3D) := by
    intro x hx y hy h
    have hx' := mem_box.1 (Finset.mem_coe.1 hx)
    have hy' := mem_box.1 (Finset.mem_coe.1 hy)
    have hx'' := linf_le_l1 x
    have hy'' := linf_le_l1 y
    exact proj_inj L (by omega) (by omega) h
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_univ_sum_of_nonneg hf

lemma siteSq_le (x : Site3D) : Diffu.siteSq x ≤ (l1Dist3D x 0 : ℝ) ^ 2 := by
  have hl : (l1Dist3D x 0 : ℝ) = |(x 0 : ℝ)| + |(x 1 : ℝ)| + |(x 2 : ℝ)| := by
    rw [l1_eq]
    simp only [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  rw [hl]
  simp only [Diffu.siteSq, Fin.sum_univ_three]
  nlinarith [sq_abs (x 0 : ℝ), sq_abs (x 1 : ℝ), sq_abs (x 2 : ℝ),
    mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 1 : ℝ)),
    mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 2 : ℝ)),
    mul_nonneg (abs_nonneg (x 1 : ℝ)) (abs_nonneg (x 2 : ℝ))]

lemma siteSq_sq_le (x : Site3D) : Diffu.siteSq x ^ 2 ≤ (l1Dist3D x 0 : ℝ) ^ 4 := by
  have h0 : 0 ≤ Diffu.siteSq x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  calc Diffu.siteSq x ^ 2 ≤ ((l1Dist3D x 0 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ h0 (siteSq_le x) 2
    _ = (l1Dist3D x 0 : ℝ) ^ 4 := by ring

/-- The numeric constant of the far tail. -/
noncomputable def Ctail : ℝ := 39191040

lemma Ctail_nonneg : 0 ≤ Ctail := by norm_num [Ctail]

/-- One shell: `(2x + 1)³ x⁴ (m₀ e^{-x/2} + m₆ (A/x)⁶)² ≤ (54 · 9! m₀² + 54 m₆² A¹²) / x²` for `x ≥ 1`. -/
lemma shell_aux (m0 m6 A x : ℝ) (hx : 1 ≤ x) :
    (2 * x + 1) ^ 3 * (x ^ 4 * (m0 * Real.exp (-x / 2) + m6 * (A / x) ^ 6) ^ 2) ≤
      (54 * 362880 * m0 ^ 2 + 54 * m6 ^ 2 * A ^ 12) / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hi0 : 0 < x⁻¹ := inv_pos.2 hx0
  have hxi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
  have hi1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have he0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hexp : x ^ 9 * Real.exp (-x) ≤ 362880 := by
    have h1 := Real.pow_div_factorial_le_exp x hx0.le 9
    have h9 : ((Nat.factorial 9 : ℕ) : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [h9, div_le_iff₀ (by norm_num)] at h1
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h1 he0.le, h2]
  have hsq : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hAx : (A / x) ^ 6 = A ^ 6 * x⁻¹ ^ 6 := by rw [div_eq_mul_inv, mul_pow]
  rw [hAx]
  have hab : (m0 * Real.exp (-x / 2) + m6 * (A ^ 6 * x⁻¹ ^ 6)) ^ 2 ≤
      2 * (m0 * Real.exp (-x / 2)) ^ 2 + 2 * (m6 * (A ^ 6 * x⁻¹ ^ 6)) ^ 2 := by
    nlinarith [sq_nonneg (m0 * Real.exp (-x / 2) - m6 * (A ^ 6 * x⁻¹ ^ 6))]
  have ha2 : (m0 * Real.exp (-x / 2)) ^ 2 = m0 ^ 2 * Real.exp (-x) := by rw [mul_pow, hsq]
  have hb2 : (m6 * (A ^ 6 * x⁻¹ ^ 6)) ^ 2 = m6 ^ 2 * A ^ 12 * x⁻¹ ^ 12 := by ring
  have h27 : (2 * x + 1) ^ 3 ≤ 27 * x ^ 3 := by
    calc (2 * x + 1) ^ 3 ≤ (3 * x) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = 27 * x ^ 3 := by ring
  have P1 : x ^ 7 * Real.exp (-x) ≤ 362880 * x⁻¹ ^ 2 := by
    calc x ^ 7 * Real.exp (-x) = (x ^ 9 * Real.exp (-x)) * x⁻¹ ^ 2 := by
          rw [show x ^ 9 * Real.exp (-x) * x⁻¹ ^ 2 = x ^ 7 * Real.exp (-x) * (x * x⁻¹) ^ 2 by ring, hxi]
          ring
      _ ≤ 362880 * x⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hexp (by positivity)
  have P2 : x ^ 7 * x⁻¹ ^ 12 ≤ x⁻¹ ^ 2 := by
    calc x ^ 7 * x⁻¹ ^ 12 = (x * x⁻¹) ^ 7 * x⁻¹ ^ 5 := by ring
      _ = x⁻¹ ^ 5 := by rw [hxi]; ring
      _ ≤ x⁻¹ ^ 2 := pow_le_pow_of_le_one hi0.le hi1 (by norm_num)
  have hc1 : 0 ≤ 54 * m0 ^ 2 := by positivity
  have hc2 : 0 ≤ 54 * (m6 ^ 2 * A ^ 12) := by positivity
  have hx3 : 0 ≤ 27 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0.le 3)
  calc (2 * x + 1) ^ 3 * (x ^ 4 * (m0 * Real.exp (-x / 2) + m6 * (A ^ 6 * x⁻¹ ^ 6)) ^ 2)
      ≤ 27 * x ^ 3 * (x ^ 4 * (m0 * Real.exp (-x / 2) + m6 * (A ^ 6 * x⁻¹ ^ 6)) ^ 2) :=
        mul_le_mul_of_nonneg_right h27 (by positivity)
    _ ≤ 27 * x ^ 3 * (x ^ 4 * (2 * (m0 * Real.exp (-x / 2)) ^ 2 + 2 * (m6 * (A ^ 6 * x⁻¹ ^ 6)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (by positivity)) hx3
    _ = 54 * m0 ^ 2 * (x ^ 7 * Real.exp (-x)) + 54 * (m6 ^ 2 * A ^ 12) * (x ^ 7 * x⁻¹ ^ 12) := by
        rw [ha2, hb2]; ring
    _ ≤ 54 * m0 ^ 2 * (362880 * x⁻¹ ^ 2) + 54 * (m6 ^ 2 * A ^ 12) * x⁻¹ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left P1 hc1, mul_le_mul_of_nonneg_left P2 hc2]
    _ = (54 * 362880 * m0 ^ 2 + 54 * m6 ^ 2 * A ^ 12) / x ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]; ring

/-- Telescoping: `∑_{R < k < n} 1/k² + (2/n or 2/(R+1)) ≤ 2/(R+1)`. -/
lemma tel (R n : ℕ) :
    ∑ k ∈ Finset.range n, (if R < k then 1 / (k : ℝ) ^ 2 else 0) +
      (if R < n then 2 / (n : ℝ) else 2 / ((R : ℝ) + 1)) ≤ 2 / ((R : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : R < n
    · have h1 : R < n + 1 := by omega
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hn0 : (0 : ℝ) < n := by linarith
      rw [ite_eq_left h] at ih
      rw [ite_eq_left h, ite_eq_left h1]
      have key : 1 / (n : ℝ) ^ 2 + 2 / ((n + 1 : ℕ) : ℝ) ≤ 2 / n := by
        push_cast
        rw [div_add_div _ _ (pow_pos hn0 2).ne' (by linarith : (0 : ℝ) < n + 1).ne',
          div_le_div_iff₀ (mul_pos (pow_pos hn0 2) (by linarith)) hn0]
        nlinarith
      linarith
    · rw [ite_eq_right h] at ih
      rw [ite_eq_right h]
      by_cases h1 : R < n + 1
      · have hR : n = R := by omega
        subst hR
        rw [ite_eq_left h1]
        push_cast
        linarith
      · rw [ite_eq_right h1]
        linarith

lemma tel_le (R n : ℕ) :
    ∑ k ∈ Finset.range n, (if R < k then 1 / (k : ℝ) ^ 2 else 0) ≤ 2 / ((R : ℝ) + 1) := by
  have h := tel R n
  have hp : 0 ≤ (if R < n then 2 / (n : ℝ) else 2 / ((R : ℝ) + 1)) := by
    split_ifs <;> positivity
  linarith

/-- The far tail of `|x|₁⁴ Ek(|x|₁)²` over `ℤ³`. -/
theorem tail_le (g : ℝ → ℂ) {M T : ℝ} (hM : 0 < M) (hT : 0 < T) (R : ℕ) (hR : 1 ≤ R) :
    ∑' x : Site3D, (if R < l1Dist3D x 0 then
        ENNReal.ofReal ((l1Dist3D x 0 : ℝ) ^ 4 * Ek g M T (l1Dist3D x 0) ^ 2) else 0)
      ≤ ENNReal.ofReal (Ctail * ((∫ τ, ‖g τ‖) ^ 2 +
          (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * (2 * Real.exp 2 * M * T) ^ 12 / R)) := by
  have hA : 0 < 2 * Real.exp 2 * M * T := mul_pos (mul_pos (by positivity) hM) hT
  -- the real terms
  let ψ : ℕ → ℝ := fun k => if R < k then (k : ℝ) ^ 4 * Ek g M T k ^ 2 else 0
  have hψ : ∀ k, 0 ≤ ψ k := fun k => by
    simp only [ψ]; split_ifs
    · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (sq_nonneg _)
    · exact le_rfl
  set C0 : ℝ := 54 * 362880 * (∫ τ, ‖g τ‖) ^ 2 +
    54 * (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * (2 * Real.exp 2 * M * T) ^ 12 with hC0
  have hC0n : 0 ≤ C0 := by positivity
  have hshell : ∀ k : ℕ, (2 * (k : ℝ) + 1) ^ 3 * ψ k ≤ C0 * (if R < k then 1 / (k : ℝ) ^ 2 else 0) := by
    intro k
    simp only [ψ]
    split_ifs with hk
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have := shell_aux (∫ τ, ‖g τ‖) (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) (2 * Real.exp 2 * M * T) (k : ℝ) hk1
      rw [mul_one_div]
      exact this
    · simp
  have hreal : ∀ s : Finset Site3D,
      ∑ x ∈ s, ψ (l1Dist3D x 0) ≤ C0 * (2 / ((R : ℝ) + 1)) := by
    intro s
    let N := s.sup (fun x => l1Dist3D x 0)
    have hsN : s ⊆ box N := fun x hx => mem_box.2 (Finset.le_sup (f := fun x => l1Dist3D x 0) hx)
    have hmaps : ∀ x ∈ box N, l1Dist3D x 0 ∈ Finset.range (N + 1) :=
      fun x hx => Finset.mem_range.2 (Nat.lt_succ_of_le (mem_box.1 hx))
    calc ∑ x ∈ s, ψ (l1Dist3D x 0) ≤ ∑ x ∈ box N, ψ (l1Dist3D x 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsN (fun x _ _ => hψ _)
      _ = ∑ k ∈ Finset.range (N + 1), ∑ x ∈ box N with l1Dist3D x 0 = k, ψ (l1Dist3D x 0) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ k ∈ Finset.range (N + 1), ((box N).filter (fun x => l1Dist3D x 0 = k)).card * ψ k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
            nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (N + 1), (2 * (k : ℝ) + 1) ^ 3 * ψ k := by
          refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right ?_ (hψ k))
          have hsub : (box N).filter (fun x => l1Dist3D x 0 = k) ⊆ box k :=
            fun x hx => mem_box.2 (le_of_eq (Finset.mem_filter.1 hx).2)
          calc (((box N).filter (fun x => l1Dist3D x 0 = k)).card : ℝ) ≤ (box k).card := by
                exact_mod_cast Finset.card_le_card hsub
            _ ≤ (2 * k + 1) ^ 3 := card_box_le k
      _ ≤ ∑ k ∈ Finset.range (N + 1), C0 * (if R < k then 1 / (k : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum (fun k _ => hshell k)
      _ = C0 * ∑ k ∈ Finset.range (N + 1), (if R < k then 1 / (k : ℝ) ^ 2 else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C0 * (2 / ((R : ℝ) + 1)) := mul_le_mul_of_nonneg_left (tel_le R (N + 1)) hC0n
  have hfinal : C0 * (2 / ((R : ℝ) + 1)) ≤ Ctail * ((∫ τ, ‖g τ‖) ^ 2 +
      (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * (2 * Real.exp 2 * M * T) ^ 12 / R) := by
    have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hP : 0 ≤ (∫ τ, ‖g τ‖) ^ 2 := sq_nonneg _
    have hQ : 0 ≤ (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * (2 * Real.exp 2 * M * T) ^ 12 :=
      mul_nonneg (sq_nonneg _) (pow_nonneg hA.le 12)
    have ht1 : 2 / ((R : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have ht2 : 2 / ((R : ℝ) + 1) ≤ 2 / R := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hQr : 0 ≤ (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * (2 * Real.exp 2 * M * T) ^ 12 / R :=
      div_nonneg hQ (by linarith)
    have e1 := mul_le_mul_of_nonneg_left ht1 hP
    have e2 := mul_le_mul_of_nonneg_left ht2 hQ
    have e3 : (∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * (2 * Real.exp 2 * M * T) ^ 12 * (2 / (R : ℝ)) =
        2 * ((∫ τ, (1 + |τ|) ^ 6 * ‖g τ‖) ^ 2 * (2 * Real.exp 2 * M * T) ^ 12 / R) := by ring
    rw [hC0]
    simp only [Ctail]
    nlinarith
  refine Summable.tsum_le_of_sum_le ENNReal.summable (fun s => ?_)
  have hterm : ∀ x : Site3D, (if R < l1Dist3D x 0 then
      ENNReal.ofReal ((l1Dist3D x 0 : ℝ) ^ 4 * Ek g M T (l1Dist3D x 0) ^ 2) else 0) =
      ENNReal.ofReal (ψ (l1Dist3D x 0)) := fun x => by
    simp only [ψ]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hψ _)]
  exact ENNReal.ofReal_le_ofReal ((hreal s).trans hfinal)

end Anderson3D.MomTime
