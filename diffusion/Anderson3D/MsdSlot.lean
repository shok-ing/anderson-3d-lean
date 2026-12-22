import Anderson3D.MsdStep
import Anderson3D.MsdWeight
import Anderson3D.MsdScale

/-!
# The drift of the potential in one slot

Moment proof, steps 4 to 9.

* `boxM B Λ`: `Λ` restricted to the box. `boxM_cls`: its class for the weight `1 + (d / R)^p`, from the class of `M`.
* `slot_drift`: the sum over the pivots and the mean over the outcomes of the weighted potential after the slot, minus the
  weighted potential before, is at most `drift D`. The bound holds for every family of cuts and for every new weight
  `b' ≤ b - θ_x 1_x`. The hypotheses concern the prestate and the law of the coefficients only.
-/

namespace Anderson3D.Msd

open Finset Anderson3D.AugSweep
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix ComplexConjugate Nat

noncomputable section

set_option linter.unusedSectionVars false

/-! ### The box -/

section Box

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The restriction to a box. -/
def boxM (B : Finset V) (X : Matrix V V ℝ) : Matrix V V ℝ := fun i j => if i ∈ B ∧ j ∈ B then X i j else 0

variable {B : Finset V} {M N : Matrix V V ℝ} {b v : V → ℝ} {η : ℝ}

/-- Off the box the resolvent is the identity. -/
lemma res_off (h : IsUnit (1 - M * Matrix.diagonal b)) (hB : ∀ i ∉ B, ∀ j, M i j = 0) {i j : V} (hi : i ∉ B) (hj : j ∈ B) :
    res (M * Matrix.diagonal b) i j = 0 := by
  have h1 := congrFun (congrFun (res_eq h) i) j
  rw [Matrix.add_apply, Matrix.one_apply_ne (show i ≠ j from fun e => hi (e ▸ hj)), zero_add, Matrix.mul_apply] at h1
  rw [h1]
  exact sum_eq_zero fun k _ => by rw [Matrix.mul_diagonal, hB i hi, zero_mul, zero_mul]

/-- A kernel in the box sees the restricted resolvent only. -/
lemma box_sandwich (h : IsUnit (1 - M * Matrix.diagonal b)) (hB : ∀ i ∉ B, ∀ j, M i j = 0) (h1 : ∀ i ∉ B, ∀ j, N i j = 0)
    (h2 : ∀ i, ∀ j ∉ B, N i j = 0) :
    res (M * Matrix.diagonal b) * N * (res (M * Matrix.diagonal b))ᵀ =
      boxM B (res (M * Matrix.diagonal b)) * N * (boxM B (res (M * Matrix.diagonal b)))ᵀ := by
  set L := res (M * Matrix.diagonal b) with hL
  have e : ∀ a i, i ∈ B → boxM B L a i = L a i := fun a i hi => by
    unfold boxM
    by_cases ha : a ∈ B
    · rw [ite_eq_left ⟨ha, hi⟩]
    · rw [ite_eq_right (fun h => ha h.1), hL, res_off h hB ha hi]
  ext a c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.transpose_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hl : l ∈ B
  · rw [e c l hl]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · rw [e a i hi]
    · rw [h1 i hi, mul_zero, mul_zero]
  · rw [sum_eq_zero fun i _ => by rw [h2 i l hl, mul_zero], sum_eq_zero fun i _ => by rw [h2 i l hl, mul_zero], zero_mul, zero_mul]

/-- The constant of `boxM_cls`: `ν = up / lo`, `K` bounds the rows of `M`, `q` is the power of the weight. -/
def lamC (ν η K bm : ℝ) (q : ℕ) : ℝ := (ν * (1 + 2 * K * bm)) ^ 2 * (1 + bm) * (1 + (q ! : ℝ) / η ^ (q + 1)) * (1 + ν * η⁻¹)

/-- Its size, compared with the pieces it has to bound. -/
lemma lamC_ge {ν η K bm : ℝ} (hν1 : 1 ≤ ν) (hη0 : 0 < η) (hbm0 : 0 ≤ bm) (hK0 : 0 ≤ K) (q : ℕ) :
    ν * (1 + 2 * K * bm) * (1 + ν * η⁻¹) ≤ lamC ν η K bm q ∧
      ν * η⁻¹ + (ν * (1 + 2 * K * bm)) ^ 2 * ((q ! : ℝ) / η ^ (q + 1)) * bm ≤ lamC ν η K bm q := by
  have hKb : 0 ≤ K * bm := mul_nonneg hK0 hbm0
  have hν0 : 0 ≤ ν := by linarith
  have hνi : 0 ≤ ν * η⁻¹ := mul_nonneg hν0 (inv_nonneg.2 hη0.le)
  set κ := ν * (1 + 2 * K * bm) with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; nlinarith
  set F : ℝ := (q ! : ℝ) / η ^ (q + 1) with hF
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  set y := ν * η⁻¹ with hy
  have hc0 : 1 ≤ (1 + bm) * (1 + F) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hC : lamC ν η K bm q = κ ^ 2 * ((1 + bm) * (1 + F) * (1 + y)) := by unfold lamC; rw [← hκ, ← hF, ← hy]; ring
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ1
  rw [hC]
  constructor
  · refine mul_le_mul (by nlinarith) ?_ (by linarith) (by positivity)
    exact le_mul_of_one_le_left (by linarith) hc0
  · have a1 : (1 + F * bm) ≤ (1 + bm) * (1 + F) := by nlinarith
    have a2 : 0 ≤ F * bm := mul_nonneg hF0 hbm0
    calc _ ≤ κ ^ 2 * y + κ ^ 2 * (F * bm) := by nlinarith
      _ = κ ^ 2 * (y + F * bm) := by ring
      _ ≤ κ ^ 2 * ((1 + F * bm) * (1 + y)) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a2 hνi]) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1 (by linarith)) (by positivity)

variable {d : V → V → ℝ} {R lo up bm K D : ℝ}

/-- Columns of the resolvent. -/
lemma res_col (h : Con (M * Matrix.diagonal b) v η) (hM : Mᵀ = M) (hM0 : ∀ i j, 0 ≤ M i j) (hbm : ∀ i, b i ≤ bm)
    (hbm0 : 0 ≤ bm) (hK : ∀ i, ∑ j, M i j ≤ K) (hK0 : 0 ≤ K) {y : ℝ}
    (hrow : ∀ i, ∑ j, res (M * Matrix.diagonal b) i j ≤ y) (j : V) :
    ∑ i, res (M * Matrix.diagonal b) i j ≤ 1 + bm * (y * K) := by
  have L0 := h.res_nn
  have e1 : ∀ i, res (M * Matrix.diagonal b) i j =
      (1 : Matrix V V ℝ) j i + b j * ∑ k, res (M * Matrix.diagonal b) j k * M k i := fun i => by
    have := congrFun (congrFun (res_transpose h.unit hM) j) i
    rw [Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_mul] at this
    rw [this]; unfold pot; rw [Matrix.mul_apply]
  have e2 : ∑ i, ∑ k, res (M * Matrix.diagonal b) j k * M k i ≤ y * K := by
    rw [sum_comm]
    calc _ = ∑ k, res (M * Matrix.diagonal b) j k * ∑ i, M k i := sum_congr rfl fun k _ => (mul_sum _ _ _).symm
      _ ≤ ∑ k, res (M * Matrix.diagonal b) j k * K := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hK k) (L0 j k)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hrow j) hK0
  have e3 : 0 ≤ ∑ i, ∑ k, res (M * Matrix.diagonal b) j k * M k i :=
    sum_nonneg fun i _ => sum_nonneg fun k _ => mul_nonneg (L0 j k) (hM0 k i)
  calc _ = ∑ i, (1 : Matrix V V ℝ) j i + b j * ∑ i, ∑ k, res (M * Matrix.diagonal b) j k * M k i := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => e1 i
    _ = 1 + b j * ∑ i, ∑ k, res (M * Matrix.diagonal b) j k * M k i := by
        congr 1; simp only [Matrix.one_apply, sum_ite_eq, mem_univ, ite_true]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul (hbm j) e2 e3 hbm0)

/-- The weighted sum of the resolvent. -/
lemma res_wt (hd : Met d) (hR : 0 < R) (h : Con (M * Matrix.diagonal b) v η) (hη : η ≤ 1 / 2) (hlo : 0 < lo)
    (h1 : ∀ i, lo ≤ v i) (h2 : ∀ i, v i ≤ up) (hM : Mᵀ = M) (hM0 : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 ≤ b i)
    (hbm : ∀ i, b i ≤ bm) (hbm0 : 0 ≤ bm) (hK : ∀ i, ∑ j, M i j ≤ K) (hK0 : 0 ≤ K) {κ : ℝ} (hκν : up / lo ≤ κ)
    (hκ' : 1 + 2 * (up / lo) * K * bm ≤ κ) (hκ0 : 0 ≤ κ) (p : ℕ)
    (hD : ∑ i, ∑ j, rhoW d R (p + 1) i j * M i j ≤ D) :
    ∑ i, ∑ j, (d i j / R) ^ (p + 1) * res (M * Matrix.diagonal b) i j ≤
      κ ^ 2 * (((p + 1)! : ℝ) / η ^ (p + 1 + 1)) * (bm * D) := by
  have hη0 := h.η0
  have w2 := weighted_res (A := M * Matrix.diagonal b) (ℓ := fun i j => d i j / R) (κ := κ) (r := 1 - η) hκ0 (by linarith)
    (by linarith) h.nn
    (fun n i => (h.pow_row (by linarith) hlo h1 h2 n i).trans (mul_le_mul_of_nonneg_right hκν (pow_nonneg (by linarith) n)))
    (fun n j => (h.pow_col hη hlo h1 h2 hM hb hbm hbm0 hK hK0 n j).trans (mul_le_mul_of_nonneg_right hκ'
      (pow_nonneg (by linarith) n))) h.unit
    (fun i j => div_nonneg (hd.nn i j) hR.le) (fun i => by rw [hd.self, zero_div])
    (fun i j k => by rw [← add_div]; exact div_le_div_of_nonneg_right (hd.tri i j k) hR.le) p
  rw [show 1 - (1 - η) = η by ring] at w2
  have l0 : ∀ i j, 0 ≤ (d i j / R) ^ (p + 1) := fun i j => pow_nonneg (div_nonneg (hd.nn i j) hR.le) _
  refine w2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc _ ≤ ∑ i, ∑ j, bm * (rhoW d R (p + 1) i j * M i j) := sum_le_sum fun i _ => sum_le_sum fun j _ => by
        rw [Matrix.mul_diagonal]
        calc _ = b j * ((d i j / R) ^ (p + 1) * M i j) := by ring
          _ ≤ bm * (rhoW d R (p + 1) i j * M i j) := mul_le_mul (hbm j) (mul_le_mul_of_nonneg_right
              (by unfold rhoW; exact le_add_of_nonneg_left zero_le_one) (hM0 i j)) (mul_nonneg (l0 i j) (hM0 i j)) hbm0
    _ ≤ _ := by simp_rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hD hbm0

/-- **The class of the restricted resolvent.** -/
theorem boxM_cls (hd : Met d) (hR : 0 < R) (h : Con (M * Matrix.diagonal b) v η) (hη : η ≤ 1 / 2) (hlo : 0 < lo)
    (h1 : ∀ i, lo ≤ v i) (h2 : ∀ i, v i ≤ up) (hM : Mᵀ = M) (hM0 : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 ≤ b i)
    (hbm : ∀ i, b i ≤ bm) (hbm0 : 0 ≤ bm) (hK : ∀ i, ∑ j, M i j ≤ K) (hK0 : 0 ≤ K) (hv : lo ≤ up) (p : ℕ)
    (hD : (B.card : ℝ) + ∑ i, ∑ j, rhoW d R (p + 1) i j * M i j ≤ D) :
    Cls (rhoW d R (p + 1)) D (lamC (up / lo) η K bm (p + 1)) (boxM B (res (M * Matrix.diagonal b))) := by
  have hη0 := h.η0
  have hν1 : 1 ≤ up / lo := by rw [le_div_iff₀ hlo]; linarith
  obtain ⟨big1, big2⟩ := lamC_ge hν1 hη0 hbm0 hK0 (p + 1)
  have hKb : 0 ≤ K * bm := mul_nonneg hK0 hbm0
  set F : ℝ := ((p + 1)! : ℝ) / η ^ (p + 1 + 1) with hF
  set Cc := lamC (up / lo) η K bm (p + 1) with hCc
  have hrow : ∀ i, ∑ j, res (M * Matrix.diagonal b) i j ≤ up / lo * η⁻¹ :=
    fun i => (h.res_row hlo h1 h2 i).trans_eq (mul_comm _ _)
  set ν := up / lo with hν
  have hν0 : 0 ≤ ν := by linarith
  set κ := ν * (1 + 2 * K * bm) with hκ
  have hκν : ν ≤ κ := by rw [hκ]; nlinarith
  have hκ' : 1 + 2 * ν * K * bm ≤ κ := by rw [hκ]; nlinarith
  have hκ1 : 1 ≤ κ := hν1.trans hκν
  have hy0 : 0 ≤ ν * η⁻¹ := mul_nonneg hν0 (inv_nonneg.2 hη0.le)
  set y := ν * η⁻¹ with hy
  have hcol := res_col h hM hM0 hbm hbm0 hK hK0 hrow
  have L0 : ∀ i j, 0 ≤ res (M * Matrix.diagonal b) i j := h.res_nn
  have M0 : 0 ≤ ∑ i, ∑ j, rhoW d R (p + 1) i j * M i j := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg zero_le_one (pow_nonneg (div_nonneg (hd.nn i j) hR.le) _)) (hM0 i j)
  have B0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have w2 := res_wt hd hR h hη hlo h1 h2 hM hM0 hb hbm hbm0 hK hK0 hκν hκ' (by linarith) p
    (by linarith : ∑ i, ∑ j, rhoW d R (p + 1) i j * M i j ≤ D)
  rw [← hF] at w2
  set L := res (M * Matrix.diagonal b) with hL
  have hbox : ∀ i j, 0 ≤ boxM B L i j ∧ boxM B L i j ≤ L i j := fun i j => by
    unfold boxM; split_ifs
    · exact ⟨L0 i j, le_rfl⟩
    · exact ⟨le_rfl, L0 i j⟩
  have l0 : ∀ i j, 0 ≤ (d i j / R) ^ (p + 1) := fun i j => pow_nonneg (div_nonneg (hd.nn i j) hR.le) _
  refine ⟨le_trans (mul_nonneg (by linarith) (by linarith)) big1, fun i j => (hbox i j).1, fun i => ?_, fun j => ?_, ?_⟩
  · refine (sum_le_sum fun j _ => (hbox i j).2).trans ((hrow i).trans (le_trans ?_ big1))
    nlinarith
  · refine (sum_le_sum fun i _ => (hbox i j).2).trans ((hcol j).trans (le_trans ?_ big1))
    have b3 := mul_le_mul_of_nonneg_right hκ' (by linarith : 0 ≤ 1 + y)
    have b4 : 0 ≤ K * bm * y := mul_nonneg hKb hy0
    have b5 : K * bm * y ≤ ν * (K * bm * y) := le_mul_of_one_le_left b4 hν1
    have b6 : 0 ≤ ν * (K * bm) := mul_nonneg hν0 hKb
    nlinarith
  · have w1 : ∑ i, ∑ j, boxM B L i j ≤ y * D := by
      calc _ ≤ ∑ i, (if i ∈ B then y else 0) := sum_le_sum fun i _ => by
            split_ifs with hi
            · exact (sum_le_sum fun j _ => (hbox i j).2).trans (hrow i)
            · exact (sum_eq_zero fun j _ => by unfold boxM; rw [ite_eq_right fun h => hi h.1]).le
        _ = B.card * y := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        _ ≤ D * y := mul_le_mul_of_nonneg_right (by linarith) hy0
        _ = _ := mul_comm _ _
    have w4 : ∑ i, ∑ j, rhoW d R (p + 1) i j * boxM B L i j ≤
        ∑ i, ∑ j, boxM B L i j + ∑ i, ∑ j, (d i j / R) ^ (p + 1) * L i j := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      unfold rhoW
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbox i j).2 (l0 i j))
    calc _ ≤ y * D + κ ^ 2 * F * (bm * D) := w4.trans (add_le_add w1 w2)
      _ = (y + κ ^ 2 * F * bm) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right big2 (by linarith)

end Box

/-! ### The drift -/

section Drift

variable {V U : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype U]
variable {S : StepData V V U} {h : Matrix V V ℂ} {h' : V → U → Matrix V V ℂ} {θ θh : V → ℝ} {B G : Finset V}
  {b v : V → ℝ} {c : SlotC} {ρ : V → V → ℝ} {D C K₀ K₂ : ℝ} {μ : V × V → ℝ} {e₂ : V × V → V × V → ℝ} {l₁ : V × V → ℝ}
  {l₂ : V × V → V × V → ℝ} {X : Matrix V V ℝ}

/-- Second moments of the coefficients of a slot: `2 c_0` and `2 c_p`, `p ≠ 0`. -/
structure SecOk (S : StepData V V U) (g : ℝ) (gl : V × V → ℝ) : Prop where
  g0 : 0 ≤ g
  gl0 : ∀ p, 0 ≤ gl p
  main : ∀ x ∈ S.X, ∑ u, S.wt u * (2 * ‖S.c x u 0‖) ^ 2 ≤ g ^ 2
  lin : ∀ p ∈ S.Q.erase 0, ∀ x ∈ S.X, ∑ u, S.wt u * (2 * ‖S.c x u p‖) ^ 2 ≤ gl p ^ 2

variable {g : ℝ} {gl : V × V → ℝ}

/-- The coefficient which is kept in a pair: one of a displacement other than zero, if there is one. -/
def sel (p r : V × V) : V × V := if p = 0 then r else p

/-- The bounds of all second moments. -/
def gAll (g : ℝ) (gl : V × V → ℝ) (p : V × V) : ℝ := if p = 0 then g else gl p

/-- The multiplier constant. -/
def SlotC.β (c : SlotC) : ℝ := Real.sqrt (Real.sqrt (c.W * (c.O ^ 2 * c.R)))

/-- The sum of the small second moments. -/
def restS (S : StepData V V U) (c : SlotC) (g : ℝ) (gl : V × V → ℝ) : ℝ :=
  Real.sqrt c.R * (c.θm * c.a * (2 + 7 * c.δ)) + ∑ p ∈ S.Q.erase 0, gl p +
    ∑ p ∈ S.Q, ∑ r ∈ S.Q, Real.sqrt c.R * (c.ε₀ * gAll g gl (sel p r))

/-- The constant of the class of `Λ M`, `Λ M²`. -/
def twoC (C K₀ K₂ : ℝ) : ℝ := 2 * C * K₀ * (K₂ + 2 * C * K₂ * K₂)

/-- The second-order part. -/
def drift₂ (S : StepData V V U) (c : SlotC) (C K₀ K₂ g : ℝ) (gl : V × V → ℝ) : ℝ :=
  2 * c.κP * (g ^ 2 * (c.β * (C * K₀) * Real.sqrt c.R) * (2 * C * twoC C K₀ K₂) +
    (2 * g * restS S c g gl + restS S c g gl ^ 2) * (3 * C ^ 4 * (twoC C K₀ K₂ * twoC C K₀ K₂)))

/-- The first-order part. -/
def drift₁ (S : StepData V V U) (G : Finset V) (c : SlotC) (C K₀ K₂ : ℝ) (μ : V × V → ℝ) (e₂ : V × V → V × V → ℝ)
    (l₁ : V × V → ℝ) (l₂ : V × V → V × V → ℝ) : ℝ :=
  10 * C ^ 8 * (K₀ ^ 2 * K₂) * ∑ p ∈ S.Q, μ p +
    3 * C ^ 4 * (twoC C K₀ K₂ * twoC C K₀ K₂) * (∑ p ∈ S.Q, ∑ r ∈ S.Q, e₂ p r + 7 * c.θm * c.δ) +
    6 * C ^ 4 * (K₀ * twoC C K₀ K₂) * (G.card * (2 * c.a * ∑ p ∈ S.Q, l₁ p + c.a ^ 2 * ∑ p ∈ S.Q, ∑ r ∈ S.Q, l₂ p r))

lemma twoM_cls (hw : WOk ρ D C) (hΛ : Cls ρ D K₀ X) (hM : Cls ρ D K₂ (sqM h)) : Cls ρ D (twoC C K₀ K₂) (X * twoM h) :=
  Cls.mul hw hΛ (hM.add (Cls.mul hw hM hM))

/-- The pieces of the rest of the jump. -/
abbrev PIx (S : StepData V V U) := Option ({p // p ∈ S.Q.erase 0} ⊕ ({p // p ∈ S.Q} × {p // p ∈ S.Q}))

/-- Three entries, two at the outer index. -/
def abs3 (h : Matrix V V ℂ) (R : ℝ) (q q' q'' x : V) : Matrix V V ℝ := fun i l =>
  ‖h i (x + q)‖ * ‖h i (x + q')‖ * ‖h l (x + q'')‖ / Real.sqrt R

/-- The kernels of the pieces. -/
def pcB (S : StepData V V U) (h : Matrix V V ℂ) (R : ℝ) : PIx S → V → Matrix V V ℝ
  | none => abs3 h R 0 0 0
  | some (.inl p) => absL h p
  | some (.inr pr) => abs3 h R pr.1.1.1 pr.2.1.1 (sel pr.1.1 pr.2.1).2

/-- The two displacements of a piece at its outer index. -/
def pcD (S : StepData V V U) : PIx S → Fin 2 → V
  | none => ![0, 0]
  | some (.inl p) => ![p.1.1, p.1.2]
  | some (.inr pr) => ![pr.1.1.1, pr.2.1.1]

lemma pcB_piece (S : StepData V V U) {a R W O : ℝ} (hK : Ker h a R W O) (hR : 0 < R) (α : PIx S) :
    PieceL h (pcB S h R α) (Equiv.addRight (pcD S α 0)) (Equiv.addRight (pcD S α 1)) := by
  match α with
  | none => exact piece_three hK hR (Equiv.addRight 0) (Equiv.addRight 0) (Equiv.addRight 0)
  | some (.inl p) => exact (piece_lin hK (Equiv.addRight p.1.1) (Equiv.addRight p.1.2)).toL
  | some (.inr pr) =>
    exact piece_three hK hR (Equiv.addRight pr.1.1.1) (Equiv.addRight pr.2.1.1) (Equiv.addRight (sel pr.1.1 pr.2.1).2)

/-- The coefficients of the pieces. -/
def pcG (S : StepData V V U) (ε s ε₀ : ℝ) : PIx S → V → U → ℝ
  | none => fun _ _ => ε
  | some (.inl p) => fun x u => 2 * ‖S.c x u p‖
  | some (.inr pr) => fun x u => s * (ε₀ * (2 * ‖S.c x u (sel pr.1.1 pr.2.1)‖))

/-- Their second moments. -/
def pcS (S : StepData V V U) (ε s ε₀ g : ℝ) (gl : V × V → ℝ) : PIx S → ℝ
  | none => ε
  | some (.inl p) => gl p
  | some (.inr pr) => s * (ε₀ * gAll g gl (sel pr.1.1 pr.2.1))

lemma sel_mem {p r : V × V} (hp : p ∈ S.Q) (hr : r ∈ S.Q) : sel p r ∈ S.Q := by unfold sel; split_ifs <;> assumption

lemma SecOk.all (hs : SecOk S g gl) {p : V × V} (hp : p ∈ S.Q) {x : V} (hx : x ∈ S.X) :
    ∑ u, S.wt u * (2 * ‖S.c x u p‖) ^ 2 ≤ gAll g gl p ^ 2 := by
  unfold gAll
  split_ifs with h0
  · rw [h0]; exact hs.main x hx
  · exact hs.lin p (mem_erase.2 ⟨h0, hp⟩) x hx

lemma SecOk.all0 (hs : SecOk S g gl) (p : V × V) : 0 ≤ gAll g gl p := by
  unfold gAll; split_ifs
  · exact hs.g0
  · exact hs.gl0 p

/-- **The gain on survivors.** Of the two entries at the inner index one is used together with its coefficient. -/
lemma SlotOk.quad_gain (H : SlotOk S h h' θ θh B b v c) (hR : 0 < c.R) {x : V} (hx : x ∈ S.X) (u : U) {i l : V}
    (hl : l ∉ S.W x u) {p r : V × V} (hp : p ∈ S.Q) (hr : r ∈ S.Q) :
    ‖gqR S x u p r‖ * absQ h p r x i l ≤
      Real.sqrt c.R * (c.ε₀ * (2 * ‖S.c x u (sel p r)‖)) * abs3 h c.R p.1 r.1 (sel p r).2 x i l +
        if p = 0 ∧ r = 0 then Real.sqrt c.R * (c.θm * c.a * 2) * abs3 h c.R 0 0 0 x i l else 0 := by
  have hs : 0 < Real.sqrt c.R := Real.sqrt_pos.2 hR
  obtain ⟨t0, t1⟩ := H.θh_le hx
  have t2 := H.θle x hx
  have one : ∀ q ∈ S.Q, ‖S.c x u q‖ * ‖h l (x + q.2)‖ ≤ c.ε₀ := fun q hq =>
    (single_le_sum (f := fun p => ‖S.c x u p‖ * ‖h l (x + p.2)‖) (fun p _ => by positivity) hq).trans (H.gain₂ x hx u l hl)
  have hg : ‖gqR S x u p r‖ ≤ ‖S.c x u p‖ * ‖S.c x u r‖ + if p = 0 ∧ r = 0 then c.θm * 2 else 0 := by
    unfold gqR StepData.gq
    refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul, RCLike.norm_conj]) ?_)
    split_ifs
    · rw [H.eq.hat, Complex.norm_real, Real.norm_of_nonneg t0]; linarith
    · rw [norm_zero]
  have hprod : ‖S.c x u p‖ * ‖S.c x u r‖ * (‖h l (x + p.2)‖ * ‖h l (x + r.2)‖) ≤
      c.ε₀ * (2 * ‖S.c x u (sel p r)‖) * ‖h l (x + (sel p r).2)‖ := by
    unfold sel
    split_ifs with h0
    · have := mul_le_mul_of_nonneg_right (one p hp) (by positivity : 0 ≤ ‖S.c x u r‖ * ‖h l (x + r.2)‖)
      have : 0 ≤ c.ε₀ * (‖S.c x u r‖ * ‖h l (x + r.2)‖) := mul_nonneg H.ε0 (by positivity)
      nlinarith
    · have := mul_le_mul_of_nonneg_right (one r hr) (by positivity : 0 ≤ ‖S.c x u p‖ * ‖h l (x + p.2)‖)
      have : 0 ≤ c.ε₀ * (‖S.c x u p‖ * ‖h l (x + p.2)‖) := mul_nonneg H.ε0 (by positivity)
      nlinarith
  have hout : 0 ≤ ‖h i (x + p.1)‖ * ‖h i (x + r.1)‖ := by positivity
  calc _ ≤ (‖S.c x u p‖ * ‖S.c x u r‖ + if p = 0 ∧ r = 0 then c.θm * 2 else 0) * absQ h p r x i l :=
        mul_le_mul_of_nonneg_right hg (absQ_nn _ _ _ _ _)
    _ = ‖h i (x + p.1)‖ * ‖h i (x + r.1)‖ * (‖S.c x u p‖ * ‖S.c x u r‖ * (‖h l (x + p.2)‖ * ‖h l (x + r.2)‖)) +
        (if p = 0 ∧ r = 0 then c.θm * 2 else 0) * absQ h p r x i l := by unfold absQ; ring
    _ ≤ _ := by
        refine add_le_add ((mul_le_mul_of_nonneg_left hprod hout).trans_eq ?_) ?_
        · unfold abs3; field_simp
        · split_ifs with h0
          · rw [h0.1, h0.2]
            have := H.θm0
            have e : absQ h 0 0 x i l = ‖h i x‖ * ‖h i x‖ * ‖h l x‖ * ‖h l x‖ := by
              unfold absQ; simp only [Prod.fst_zero, Prod.snd_zero, add_zero]; ring
            have e' : Real.sqrt c.R * (c.θm * c.a * 2) * abs3 h c.R 0 0 0 x i l =
                c.θm * 2 * (‖h i x‖ * ‖h i x‖ * ‖h l x‖ * c.a) := by
              unfold abs3; simp only [add_zero]; field_simp
            rw [e, e']
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.ker.entry l x) (by positivity)) (by positivity)
          · rw [zero_mul]

lemma sum_pc {f₀ : ℝ} {f₁ : V × V → ℝ} {f₂ : V × V → V × V → ℝ} (F : PIx S → ℝ) (h0 : F none = f₀)
    (h1 : ∀ p, F (some (.inl p)) = f₁ p) (h2 : ∀ pr, F (some (.inr pr)) = f₂ pr.1 pr.2) :
    ∑ α, F α = f₀ + ∑ p ∈ S.Q.erase 0, f₁ p + ∑ p ∈ S.Q, ∑ r ∈ S.Q, f₂ p r := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, h0, ← add_assoc]
  simp_rw [h1, h2]
  congr 1
  · congr 1
    exact sum_coe_sort (S.Q.erase 0) f₁
  · rw [← sum_coe_sort S.Q]
    exact sum_congr rfl fun p _ => sum_coe_sort S.Q (f₂ p)

/-- **The drift of one slot.** -/
theorem slot_drift {E : Type*} [Fintype E] {Q : CutSys V E} (H : SlotOk S h h' θ θh B b v c) (hQ : Q.Ok ρ C)
    (hw : WOk ρ D C) (hρ : Cuts ρ C) (hΛ : Cls ρ D K₀ (boxM B (res (sqM h * Matrix.diagonal b))))
    (hM : Cls ρ D K₂ (sqM h)) (hd : DispOk S G ρ C) (hm : MeanOk S G c.O μ e₂ l₁ l₂) (hs : SecOk S g gl)
    (hwt : ∑ u, S.wt u ≤ 1) (hR : 0 < c.R) {b' : V → U → V → ℝ} (hb0 : ∀ x ∈ S.X, ∀ u i, 0 ≤ b' x u i)
    (hb' : ∀ x ∈ S.X, ∀ u i, b' x u i ≤ b i - if i = x then θ x else 0) :
    ∑ x ∈ S.X, ∑ u, S.wt u * (∑ i, ∑ j, Q.tot i j * pot (newK S h' x u) (b' x u) i j -
      ∑ i, ∑ j, Q.tot i j * pot (sqM h) b i j) ≤ (drift₁ S G c C K₀ K₂ μ e₂ l₁ l₂ + drift₂ S c C K₀ K₂ g gl) * D := by
  classical
  set L := boxM B (res (sqM h * Matrix.diagonal b)) with hL
  have hK1 := twoM_cls hw hΛ hM
  have htot : ∀ i j, 0 ≤ Q.tot i j := fun i j => sum_nonneg fun e _ =>
    mul_nonneg (hQ.w0 e) (mul_nonneg (hQ.φ0 e i) (hQ.ψ0 e j))
  set ε : ℝ := 7 * c.θm * c.δ with hε
  have hε0 : 0 ≤ ε := by have := H.θm0; have := H.δ0; positivity
  have hJerr : ∀ x ∈ S.X, ∀ u i l, |jump S h h' θ θh x u i l - recR S h x u i l| ≤ ε * absQ h 0 0 x i l :=
    fun x hx u i l => by
      refine (H.eq.jump_split hx u H.δ0 H.δ1 (fun hW j => H.piv x hx u hW j) i l).trans ?_
      have e : absQ h 0 0 x i l = sqM h i x * sqM h l x := by
        unfold absQ sqM; simp only [Prod.fst_zero, Prod.snd_zero, add_zero]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sqM_nn _ _) (sqM_nn _ _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H.θle x hx) (by norm_num)) H.δ0
  -- the middle factors
  have hκP : 0 ≤ 2 * c.κP := by
    have := H.bm0; have := H.con.η0; have := H.hup; have := H.lo0
    unfold SlotC.κP SlotC.κr; positivity
  have hZ : ∀ x u, ∃ Z : Matrix V V ℝ, (∀ i, ∑ j, |Z i j| ≤ 2 * c.κP) ∧ (∀ j, ∑ i, |Z i j| ≤ 2 * c.κP) ∧
      (x ∈ S.X → ∀ i j, pot (newK S h' x u) (b' x u) i j - pot (sqM h) b i j ≤
        (res (sqM h * Matrix.diagonal b) * (jump S h h' θ θh x u + jump S h h' θ θh x u * Z * jump S h h' θ θh x u) *
          (res (sqM h * Matrix.diagonal b))ᵀ) i j) := fun x u => by
    by_cases hx : x ∈ S.X
    · obtain ⟨Z, z1, z2, z3⟩ := H.step hx u (hb0 x hx u) (hb' x hx u)
      exact ⟨Z, z1, z2, fun _ => z3⟩
    · exact ⟨0, fun i => by simpa using hκP, fun i => by simpa using hκP, fun h => absurd h hx⟩
  choose Z z1 z2 z3 using hZ
  set J := jump S h h' θ θh with hJ
  -- one outcome
  have one : ∀ x ∈ S.X, ∀ u, ∑ i, ∑ j, Q.tot i j * pot (newK S h' x u) (b' x u) i j -
      ∑ i, ∑ j, Q.tot i j * pot (sqM h) b i j ≤ cutSum Q L (J x u) + ∑ e, Q.w e *
        |∑ l, ∑ k, (∑ i, endL Q L e i * J x u i l) * Z x u l k * (∑ m, J x u k m * endR Q L e m)| := fun x hx u => by
    have hbox1 : ∀ i ∉ B, ∀ j, J x u i j = 0 := fun i hi j => H.jump_box hx u hi j
    have hsy : ∀ i j, J x u i j = J x u j i := fun i j => by
      conv_lhs => rw [hJ, ← H.jump_symm x u]
      rfl
    have hbox2 : ∀ i, ∀ j ∉ B, J x u i j = 0 := fun i j hj => by rw [hsy]; exact hbox1 j hj i
    have n1 : ∀ i ∉ B, ∀ j, (J x u + J x u * Z x u * J x u) i j = 0 := fun i hi j => by
      rw [Matrix.add_apply, hbox1 i hi, zero_add, Matrix.mul_apply]
      refine sum_eq_zero fun k _ => ?_
      rw [Matrix.mul_apply, sum_eq_zero fun m _ => by rw [hbox1 i hi, zero_mul], zero_mul]
    have n2 : ∀ i, ∀ j ∉ B, (J x u + J x u * Z x u * J x u) i j = 0 := fun i j hj => by
      rw [Matrix.add_apply, hbox2 i j hj, zero_add, Matrix.mul_apply]
      exact sum_eq_zero fun k _ => by rw [hbox2 k j hj, mul_zero]
    have hM0 : ∀ i ∉ B, ∀ j, sqM h i j = 0 := fun i hi j => by unfold sqM; rw [H.box i hi j, norm_zero, zero_pow two_ne_zero]
    have hsand := box_sandwich H.unit hM0 n1 n2
    rw [← hL] at hsand
    have e1 : ∑ i, ∑ j, Q.tot i j * pot (newK S h' x u) (b' x u) i j - ∑ i, ∑ j, Q.tot i j * pot (sqM h) b i j ≤
        cutSum Q L (J x u + J x u * Z x u * J x u) := by
      rw [← cutSum_eq, ← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ((z3 x u hx i j).trans_eq ?_) (htot i j)
      rw [hsand]
    refine e1.trans ?_
    rw [cutSum_add]
    refine add_le_add le_rfl ?_
    unfold cutSum
    refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le_abs_self _)) (hQ.w0 e)
    -- the order of the sums
    have a1 : ∀ i m, endL Q L e i * (J x u * Z x u * J x u) i m * endR Q L e m =
        ∑ k, ∑ l, endL Q L e i * J x u i l * Z x u l k * (J x u k m * endR Q L e m) := fun i m => by
      rw [Matrix.mul_apply, mul_sum, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, sum_mul, mul_sum, sum_mul]
      exact sum_congr rfl fun l _ => by ring
    simp_rw [a1]
    calc _ = ∑ i, ∑ k, ∑ l, ∑ m, endL Q L e i * J x u i l * Z x u l k * (J x u k m * endR Q L e m) :=
          sum_congr rfl fun i _ => by
            rw [sum_comm]
            exact sum_congr rfl fun k _ => sum_comm
      _ = ∑ i, ∑ l, ∑ k, ∑ m, endL Q L e i * J x u i l * Z x u l k * (J x u k m * endR Q L e m) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ l, ∑ i, ∑ k, ∑ m, endL Q L e i * J x u i l * Z x u l k * (J x u k m * endR Q L e m) := sum_comm
      _ = ∑ l, ∑ k, ∑ i, ∑ m, endL Q L e i * J x u i l * Z x u l k * (J x u k m * endR Q L e m) :=
          sum_congr rfl fun l _ => sum_comm
      _ = _ := sum_congr rfl fun l _ => sum_congr rfl fun k _ => by
          rw [sum_mul, sum_mul]
          exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  -- first order
  have F := first_order H.ker hQ hw hρ hΛ hK1 hM hd hm (ε := fun _ _ => ε) hε0 (fun x _ => by
    rw [← sum_mul]; exact mul_le_of_le_one_left hε0 hwt) hJerr
  -- second order
  have hp0 : (0 : V × V) ∈ S.Q := hd.zero
  have hdG : ∀ (α : PIx S) i, pcD S α i ∈ G := fun α i => by
    match α with
    | none => fin_cases i <;> exact hd.zeroG
    | some (.inl p) =>
      have := hd.mem p.1 (mem_of_mem_erase p.2)
      fin_cases i <;> first | exact this.1 | exact this.2
    | some (.inr pr) =>
      have h1 := hd.mem pr.1.1 pr.1.2
      have h2 := hd.mem pr.2.1 pr.2.2
      fin_cases i <;> first | exact h1.1 | exact h2.1
  set s := Real.sqrt c.R with hsR
  have hs0 : 0 < s := Real.sqrt_pos.2 hR
  set ε' : ℝ := s * (c.θm * c.a * (2 + 7 * c.δ)) with hε'
  have hε'0 : 0 ≤ ε' := by have := H.θm0; have := H.δ0; have := H.ker.a0; positivity
  have hsq : ∀ (y : ℝ) (f : U → ℝ) (z : ℝ), ∑ u, S.wt u * f u ^ 2 ≤ z ^ 2 → ∑ u, S.wt u * (y * f u) ^ 2 ≤ (y * z) ^ 2 :=
    fun y f z hf => by
      calc _ = y ^ 2 * ∑ u, S.wt u * f u ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
        _ ≤ y ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_left hf (sq_nonneg _)
        _ = _ := by ring
  have T := second_order (Real.sqrt_nonneg _) H.ker (Ker.mult H.ker) hQ hw hΛ hK1 hd.wt0 hκP z1 z2 (X := S.X)
    (fun x u => S.c x u 0) S.W hs.g0 hs.main (J := J) (B := pcB S h c.R) (sh := fun α i => Equiv.addRight (pcD S α i))
    (pcB_piece S H.ker hR)
    (fun x _ u i l => by
      conv_lhs => rw [hJ, ← H.jump_symm x u]
      rfl)
    (fun α i x => by
      have := hd.near x _ (hdG α i) 0 hd.zeroG
      rwa [add_zero] at this)
    (fun α α' i j x => hd.near x _ (hdG α i) _ (hdG α' j))
    (γ := pcG S ε' s c.ε₀) (fun α x u => by
      match α with
      | none => exact hε'0
      | some (.inl p) => exact mul_nonneg zero_le_two (norm_nonneg _)
      | some (.inr pr) => exact mul_nonneg hs0.le (mul_nonneg H.ε0 (mul_nonneg zero_le_two (norm_nonneg _))))
    (gs := pcS S ε' s c.ε₀ g gl) (fun α => by
      match α with
      | none => exact hε'0
      | some (.inl p) => exact hs.gl0 _
      | some (.inr pr) => exact mul_nonneg hs0.le (mul_nonneg H.ε0 (hs.all0 _)))
    (fun α x hx => by
      match α with
      | none =>
        change ∑ u, S.wt u * ε' ^ 2 ≤ ε' ^ 2
        rw [← sum_mul]; exact mul_le_of_le_one_left (sq_nonneg _) hwt
      | some (.inl p) => exact hs.lin p.1 p.2 x hx
      | some (.inr pr) => exact hsq _ _ _ (hsq _ _ _ (hs.all (sel_mem pr.1.2 pr.2.2) hx)))
    (fun x hx u i l => by
      have b0 : ∀ q q' q'' : V, 0 ≤ abs3 h c.R q q' q'' x i l := fun q q' q'' => by unfold abs3; positivity
      rw [sum_pc (S := S) (fun α => pcG S ε' s c.ε₀ α x u * pcB S h c.R α x i l) (f₀ := ε' * abs3 h c.R 0 0 0 x i l)
        (f₁ := fun p => 2 * ‖S.c x u p‖ * absL h p x i l)
        (f₂ := fun p r => s * (c.ε₀ * (2 * ‖S.c x u (sel p r)‖)) * abs3 h c.R p.1 r.1 (sel p r).2 x i l)
        rfl (fun _ => rfl) (fun _ => rfl)]
      have a1 := hJerr x hx u i l
      have a2 := recR_main S h hp0 x u i l
      have n1 : 0 ≤ ∑ p ∈ S.Q.erase 0, 2 * ‖S.c x u p‖ * absL h p x i l :=
        sum_nonneg fun p _ => mul_nonneg (by positivity) (absL_nn _ _ _ _)
      have n2 : 0 ≤ ∑ p ∈ S.Q, ∑ r ∈ S.Q, s * (c.ε₀ * (2 * ‖S.c x u (sel p r)‖)) * abs3 h c.R p.1 r.1 (sel p r).2 x i l :=
        sum_nonneg fun p _ => sum_nonneg fun r _ => mul_nonneg (mul_nonneg hs0.le (mul_nonneg H.ε0 (by positivity))) (b0 _ _ _)
      have n3 : 0 ≤ s * (c.θm * c.a * 2) * abs3 h c.R 0 0 0 x i l := by
        have := H.θm0; have := H.ker.a0; have := b0 0 0 0; positivity
      have a3 : (if i ∈ S.W x u ∨ l ∈ S.W x u then 0 else
          ∑ p ∈ S.Q.erase 0, 2 * ‖S.c x u p‖ * absL h p x i l + ∑ p ∈ S.Q, ∑ r ∈ S.Q, ‖gqR S x u p r‖ * absQ h p r x i l) ≤
          ∑ p ∈ S.Q.erase 0, 2 * ‖S.c x u p‖ * absL h p x i l + (∑ p ∈ S.Q, ∑ r ∈ S.Q,
            s * (c.ε₀ * (2 * ‖S.c x u (sel p r)‖)) * abs3 h c.R p.1 r.1 (sel p r).2 x i l +
              s * (c.θm * c.a * 2) * abs3 h c.R 0 0 0 x i l) := by
        split_ifs with hW
        · linarith
        · refine add_le_add le_rfl ?_
          refine (sum_le_sum fun p hp => sum_le_sum fun r hr => H.quad_gain hR hx u (i := i) (not_or.1 hW).2 hp hr).trans ?_
          simp_rw [sum_add_distrib]
          refine add_le_add le_rfl (le_of_eq ?_)
          rw [sum_eq_single_of_mem (0 : V × V) hp0 fun p _ hp => sum_eq_zero fun r _ => ite_eq_right fun h => hp h.1,
            sum_eq_single_of_mem (0 : V × V) hp0 fun r _ hr => ite_eq_right fun h => hr h.2, ite_eq_left ⟨rfl, rfl⟩]
      have a5 : ε * absQ h 0 0 x i l ≤ s * (c.θm * c.a * (7 * c.δ)) * abs3 h c.R 0 0 0 x i l := by
        have e : absQ h 0 0 x i l = ‖h i x‖ * ‖h i x‖ * ‖h l x‖ * ‖h l x‖ := by
          unfold absQ; simp only [Prod.fst_zero, Prod.snd_zero, add_zero]; ring
        have e' : s * (c.θm * c.a * (7 * c.δ)) * abs3 h c.R 0 0 0 x i l = ε * (‖h i x‖ * ‖h i x‖ * ‖h l x‖ * c.a) := by
          unfold abs3; rw [← hsR, hε]; simp only [add_zero]; field_simp
        rw [e, e']
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.ker.entry l x) (by positivity)) hε0
      have a4 := abs_sub_le (J x u i l) (recR S h x u i l) (mainA h (S.c x u 0) (S.W x u) x i l)
      have a6 : ε' * abs3 h c.R 0 0 0 x i l = s * (c.θm * c.a * 2) * abs3 h c.R 0 0 0 x i l +
          s * (c.θm * c.a * (7 * c.δ)) * abs3 h c.R 0 0 0 x i l := by rw [hε']; ring
      linarith)
  rw [sum_pc (S := S) (pcS S ε' s c.ε₀ g gl) (f₀ := ε') (f₁ := gl)
    (f₂ := fun p r => s * (c.ε₀ * gAll g gl (sel p r))) rfl (fun _ => rfl) (fun _ => rfl)] at T
  calc _ ≤ ∑ x ∈ S.X, ∑ u, S.wt u * (cutSum Q L (J x u) + ∑ e, Q.w e *
        |∑ l, ∑ k, (∑ i, endL Q L e i * J x u i l) * Z x u l k * (∑ m, J x u k m * endR Q L e m)|) :=
        sum_le_sum fun x hx => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (one x hx u) (hd.wt0 u)
    _ = ∑ x ∈ S.X, ∑ u, S.wt u * cutSum Q L (J x u) + ∑ x ∈ S.X, ∑ u, S.wt u * ∑ e, Q.w e *
        |∑ l, ∑ k, (∑ i, endL Q L e i * J x u i l) * Z x u l k * (∑ m, J x u k m * endR Q L e m)| := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun u _ => mul_add _ _ _
    _ ≤ _ := (add_le_add F T).trans_eq (by unfold drift₁ drift₂ restS SlotC.β; ring)

end Drift

end

end Anderson3D.Msd
