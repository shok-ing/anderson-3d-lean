import Anderson3D.MsdFinalCond
import Anderson3D.CorollaryEigenfunction

/-!
# Fourth moment of a resolvent column: from the torus to the lattice at a fixed width

`res4_le`: if `16 s⁻³ ≤ L`, the fourth moment of the column at `0` of the lattice resolvent at width `s` is at most twice the one of the
torus of side `L` with the restricted signs, plus an absolute constant. The bound holds for every sample and every energy; no limit
`L → ∞` is taken.
-/

namespace Anderson3D.MsdLat

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.TraceBridge Anderson3D.Diffu
open scoped BigOperators ENNReal

noncomputable section

variable {σ : ℝ}

/-- Fourth moment of the column at `0` of the torus resolvent. -/
def colT4 (L : ℕ) [NeZero L] (σ s : ℝ) (η : Torus3D L → Bool) (E : ℝ) : ℝ :=
  ∑ y, s ^ 3 * ‖torusRes3DOf L σ η (E + Complex.I * s) y 0‖ ^ 2 * (ResetGeom.torusL1Dist L y 0 : ℝ) ^ 4

lemma exp_bd (n : ℕ) {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ n.factorial * (y ^ n)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp y hy.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos y)]
  calc (1 : ℝ) = n.factorial * (y ^ n)⁻¹ * (y ^ n / n.factorial) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma siteSq_nn (x : Site3D) : 0 ≤ Diffu.siteSq x := by unfold Diffu.siteSq; positivity

lemma coord_le (x : Site3D) (i : Fin 3) : ((x i : ℝ)) ^ 2 ≤ (linfDist3D x 0 : ℝ) ^ 2 := by
  have h : (x i).natAbs ≤ linfDist3D x 0 := by
    unfold linfDist3D; fin_cases i <;> simp
  rw [← sq_abs (x i : ℝ), show |(x i : ℝ)| = ((x i).natAbs : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs]]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) 2

lemma siteSq_le (x : Site3D) : Diffu.siteSq x ≤ 3 * (linfDist3D x 0 : ℝ) ^ 2 := by
  unfold Diffu.siteSq
  rw [Fin.sum_univ_three]
  linarith [coord_le x 0, coord_le x 1, coord_le x 2]

lemma gw_le (x : Site3D) (h : 1 ≤ linfDist3D x 0) : Corollary.gw x ≤ 8 * (linfDist3D x 0 : ℝ) ^ 6 := by
  have h1 : (1 : ℝ) ≤ (linfDist3D x 0 : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast h)
  have a : ∀ i, 1 + (x i : ℝ) ^ 2 ≤ 2 * (linfDist3D x 0 : ℝ) ^ 2 := fun i => by linarith [coord_le x i]
  unfold Corollary.gw
  calc _ ≤ (2 * (linfDist3D x 0 : ℝ) ^ 2) * ((2 * (linfDist3D x 0 : ℝ) ^ 2) * (2 * (linfDist3D x 0 : ℝ) ^ 2)) :=
        mul_le_mul (a 0) (mul_le_mul (a 1) (a 2) (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- Entry of the lattice column. -/
lemma entry_far (ω : Config3D) (E : ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (x : Site3D) :
    ‖resolvent3D σ ω (E + s * Complex.I) (siteBasis 0) x‖ ≤ 2 * s⁻¹ * Real.exp (-(s / 24) * linfDist3D x 0) := by
  classical
  set N := linfDist3D x 0
  have h := col_tail (σ := σ) ω 0 N E h0 h1 ((cube3D 0 N).filter fun y => linfDist3D y 0 < N) (fun y hy => by
    by_contra hc
    exact hy (Finset.mem_filter.2 ⟨mem_cube3D.2 (not_le.1 hc).le, not_le.1 hc⟩))
  have hx : x ∉ (cube3D 0 N).filter fun y => linfDist3D y 0 < N := fun hx => lt_irrefl _ (Finset.mem_filter.1 hx).2
  refine le_trans ?_ h
  refine Real.le_sqrt_of_sq_le ?_
  have hs := (summable_norm_sq (resolvent3D σ ω (E + s * Complex.I) (siteBasis 0))).subtype
    {y | y ∉ (cube3D 0 N).filter fun y => linfDist3D y 0 < N}
  exact hs.le_tsum (⟨x, hx⟩ : {y // y ∉ (cube3D 0 N).filter fun y => linfDist3D y 0 < N}) (fun _ _ => sq_nonneg _)

/-- The constant of the far part. -/
def Kfar : ℝ := 288 * (Nat.factorial 20) * 12 ^ 20

lemma Kfar_pos : 0 < Kfar := by unfold Kfar; positivity

/-- Far part, pointwise. -/
lemma far_le (ω : Config3D) (E : ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (x : Site3D) (hx : (s⁻¹) ^ 2 ≤ linfDist3D x 0) :
    s * ‖resolvent3D σ ω (E + s * Complex.I) (siteBasis 0) x‖ ^ 2 * (s * Diffu.siteSq x) ^ 2 ≤ Kfar * (Corollary.gw x)⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = linfDist3D x 0 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s⁻¹ := (one_le_inv₀ h0).2 h1
  have hM1 : 1 ≤ M := by rw [hM]; exact (one_le_pow₀ hs1).trans hx
  have hM0 : 0 < M := by linarith
  have e1 := pow_le_pow_left₀ (norm_nonneg _) (entry_far (σ := σ) ω E h0 h1 x) 2
  have e2 := pow_le_pow_left₀ (mul_nonneg h0.le (siteSq_nn x)) (mul_le_mul_of_nonneg_left (siteSq_le x) h0.le) 2
  have e3 := gw_le x (by exact_mod_cast hM ▸ hM1)
  have e4 := exp_bd 20 (y := s / 12 * M) (by positivity)
  rw [← hM] at e1 e2 e3 hx
  rw [← div_eq_mul_inv, le_div_iff₀ (gw_pos x)]
  have e5 : (Real.exp (-(s / 24) * M)) ^ 2 = Real.exp (-(s / 12 * M)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e6 : (s⁻¹) ^ 20 ≤ M ^ 10 := by
    have := pow_le_pow_left₀ (by positivity) hx 10
    rwa [← pow_mul] at this
  calc _ ≤ s * (2 * s⁻¹ * Real.exp (-(s / 24) * M)) ^ 2 * (s * (3 * M ^ 2)) ^ 2 * (8 * M ^ 6) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left e1 h0.le) e2 (by positivity) (by positivity)) e3 (gw_pos x).le (by positivity)
    _ = 288 * s * M ^ 10 * Real.exp (-(s / 12 * M)) := by rw [mul_pow, e5]; field_simp; ring
    _ ≤ 288 * s * M ^ 10 * ((Nat.factorial 20) * ((s / 12 * M) ^ 20)⁻¹) := mul_le_mul_of_nonneg_left e4 (by positivity)
    _ = 288 * (Nat.factorial 20) * 12 ^ 20 * s * ((s⁻¹) ^ 20 * (M ^ 10)⁻¹) := by rw [inv_pow]; field_simp
    _ ≤ 288 * (Nat.factorial 20) * 12 ^ 20 * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_ (by positivity) (by positivity)
        rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).2 e6
    _ = Kfar := by unfold Kfar; ring

section Near

variable (L : ℕ) [NeZero L]

/-- In the central cube the distance of the torus is the `ℓ¹` norm. -/
lemma dist_proj {x : Site3D} (h : 2 * linfDist3D x 0 ≤ L) : Diffu.siteSq x ≤ (ResetGeom.torusL1Dist L (projTorus L x) 0 : ℝ) ^ 2 := by
  have h1 : ∀ i, ResetGeom.zmodDist (projTorus L x i) ((0 : Torus3D L) i) = (x i).natAbs := fun i => by
    have h2 : (x i).natAbs ≤ linfDist3D x 0 := by unfold linfDist3D; fin_cases i <;> simp
    have h3 := ResetGeom.zmodDist_add_intCast (0 : ZMod L) (m := x i) (by omega)
    rw [ResetGeom.zmodDist_comm, ← h3]; simp [projTorus]
  have h4 : ∀ i, ((x i).natAbs : ℝ) ^ 2 = (x i : ℝ) ^ 2 := fun i => by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  unfold Diffu.siteSq ResetGeom.torusL1Dist
  simp only [h1, ← h4]
  push_cast
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Nat.cast_nonneg _

omit [NeZero L] in
lemma proj_inj {N : ℕ} (hN : 2 * N < L) : Set.InjOn (projTorus L) (cube3D 0 N : Finset Site3D) := fun x hx y hy hxy => by
  have hx' := mem_cube3D.1 (Finset.mem_coe.1 hx)
  have hy' := mem_cube3D.1 (Finset.mem_coe.1 hy)
  funext i
  have h1 : ((x i - y i : ℤ) : ZMod L) = 0 := by
    have := congrFun hxy i
    simp only [projTorus] at this
    push_cast; rw [this, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have hx2 : (x i).natAbs ≤ linfDist3D x 0 := by unfold linfDist3D; fin_cases i <;> simp
  have hy2 : (y i).natAbs ≤ linfDist3D y 0 := by unfold linfDist3D; fin_cases i <;> simp
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
  omega

/-- The constant of the near part. -/
def Knear : ℝ := 2 * 9 * 2304 * 27 * (Nat.factorial 14) * 96 ^ 14

/-- Near part. -/
lemma near_le (ω : Config3D) (E : ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (hL : 8 ≤ L) (hLs : (s⁻¹) ^ 3 ≤ L) {N : ℕ} (hN : N < L / 8) :
    ∑ x ∈ cube3D 0 N, s * ‖resolvent3D σ ω (E + s * Complex.I) (siteBasis 0) x‖ ^ 2 * (s * Diffu.siteSq x) ^ 2 ≤
      2 * colT4 L σ s (restrictTorus L ω) E + Knear := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hNL : (N : ℝ) ≤ L := by exact_mod_cast (by omega : N ≤ L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have a1 : ∀ x ∈ cube3D 0 N, s * ‖resolvent3D σ ω (E + s * Complex.I) (siteBasis 0) x‖ ^ 2 * (s * Diffu.siteSq x) ^ 2 ≤
      2 * (s ^ 3 * ‖torusRes3DOf L σ (restrictTorus L ω) (E + Complex.I * s) (projTorus L x) 0‖ ^ 2 *
        (ResetGeom.torusL1Dist L (projTorus L x) 0 : ℝ) ^ 4) + 2 * s * entErr L s ^ 2 * (s * (3 * N ^ 2)) ^ 2 := fun x hx => by
    have hx' := mem_cube3D.1 hx
    have hxN : (linfDist3D x 0 : ℝ) ≤ N := by exact_mod_cast hx'
    have b1 := Diffu.ent_le (σ := σ) L ω E hL h0 h1 (x := x) (u := 0) (by omega) (by rw [linfDist3D_symm]; omega)
    have b0 : projTorus L 0 = 0 := by funext i; simp [projTorus]
    rw [b0, torusRes3D_eq_of_restrictTorus, mul_comm (s : ℂ) Complex.I] at b1
    rw [mul_comm (s : ℂ) Complex.I]
    set P := resolvent3D σ ω (E + Complex.I * s) (siteBasis 0) x
    set T := torusRes3DOf L σ (restrictTorus L ω) (E + Complex.I * s) (projTorus L x) 0
    have b2 : ‖P‖ ≤ ‖T‖ + entErr L s := by
      have := norm_sub_le T (T - P)
      rw [sub_sub_cancel] at this; linarith
    have b3 : ‖P‖ ^ 2 ≤ 2 * ‖T‖ ^ 2 + 2 * entErr L s ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) b2 2).trans (by nlinarith [sq_nonneg (‖T‖ - entErr L s)])
    have c1 := siteSq_nn x
    have c2 : (Diffu.siteSq x) ^ 2 ≤ (ResetGeom.torusL1Dist L (projTorus L x) 0 : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ c1 (dist_proj L (x := x) (by omega)) 2
      rwa [← pow_mul] at this
    have c3 : (s * Diffu.siteSq x) ^ 2 ≤ (s * (3 * N ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ((siteSq_le x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hxN 2) (by norm_num))) h0.le) 2
    calc _ ≤ s * (2 * ‖T‖ ^ 2 + 2 * entErr L s ^ 2) * (s * Diffu.siteSq x) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b3 h0.le) (by positivity)
      _ = 2 * (s ^ 3 * ‖T‖ ^ 2 * (Diffu.siteSq x) ^ 2) + 2 * s * entErr L s ^ 2 * (s * Diffu.siteSq x) ^ 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c2 (by positivity)) (by norm_num))
          (mul_le_mul_of_nonneg_left c3 (by positivity))
  refine (Finset.sum_le_sum a1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_cube3D, nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
  · rw [← Finset.sum_image (f := fun y => s ^ 3 * ‖torusRes3DOf L σ (restrictTorus L ω) (E + Complex.I * s) y 0‖ ^ 2 *
      (ResetGeom.torusL1Dist L y 0 : ℝ) ^ 4) (proj_inj L (by omega))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  · have d1 := exp_bd 14 (y := 1 / 96 * s * L) (by positivity)
    have d2 : entErr L s ^ 2 = 2304 * (s⁻¹) ^ 4 * Real.exp (-(1 / 96 * s * L)) := by
      unfold entErr
      rw [mul_pow, ← Real.exp_nat_mul, mul_pow, ← pow_mul]
      congr 1
      · norm_num
      · congr 1; push_cast; ring
    have d3 : ((2 * N + 1 : ℕ) ^ 3 : ℕ) ≤ (3 * L : ℝ) ^ 3 := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    have d4 : (s⁻¹) ^ 15 ≤ (L : ℝ) ^ 7 := by
      have := pow_le_pow_left₀ (by positivity) hLs 5
      rw [← pow_mul] at this
      exact this.trans (pow_le_pow_right₀ hL1 (by norm_num))
    calc _ ≤ (3 * L : ℝ) ^ 3 * (2 * s * entErr L s ^ 2 * (s * (3 * L ^ 2)) ^ 2) := by
          refine mul_le_mul d3 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hNL 2) (by norm_num)) h0.le) 2) (by positivity))
            (by positivity) (by positivity)
      _ = 2 * 9 * 2304 * 27 * L ^ 7 * s⁻¹ * Real.exp (-(1 / 96 * s * L)) := by rw [d2]; field_simp; ring
      _ ≤ 2 * 9 * 2304 * 27 * L ^ 7 * s⁻¹ * ((Nat.factorial 14) * ((1 / 96 * s * L) ^ 14)⁻¹) := mul_le_mul_of_nonneg_left d1 (by positivity)
      _ = Knear * ((s⁻¹) ^ 15 * ((L : ℝ) ^ 7)⁻¹) := by unfold Knear; rw [inv_pow]; field_simp
      _ ≤ Knear * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by unfold Knear; positivity)
          rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).2 d4
      _ = Knear := mul_one _

/-- The constant of the comparison. -/
def Klat : ℝ := Knear + Kfar * ∑' x : Site3D, (Corollary.gw x)⁻¹

/-- **From the torus to the lattice at a fixed width.** -/
theorem res4_le (ω : Config3D) (E : ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (hLs : 16 * (s⁻¹) ^ 3 ≤ L) :
    res4 σ s ω E ≤ ENNReal.ofReal (2 * colT4 L σ s (restrictTorus L ω) E) + ENNReal.ofReal Klat := by
  classical
  have hs1 : 1 ≤ s⁻¹ := (one_le_inv₀ h0).2 h1
  have hs3 : 1 ≤ (s⁻¹) ^ 3 := one_le_pow₀ hs1
  have hL16 : 16 ≤ L := by
    have : (16 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  obtain ⟨N, hN⟩ : ∃ N, N = L / 8 - 1 := ⟨_, rfl⟩
  have hN2 : (s⁻¹) ^ 2 ≤ (N : ℝ) + 1 := by
    have a1 : L ≤ 16 * (N + 1) := by omega
    have a2 : (L : ℝ) ≤ 16 * (N + 1) := by exact_mod_cast a1
    have a3 : (s⁻¹) ^ 2 ≤ (s⁻¹) ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
    linarith
  obtain ⟨f, hf⟩ : ∃ f : Site3D → ℝ, ∀ x, f x = s * ‖resolvent3D σ ω (E + s * Complex.I) (siteBasis 0) x‖ ^ 2 * (s * Diffu.siteSq x) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have hg0 : ∀ x : Site3D, 0 ≤ (Corollary.gw x)⁻¹ := fun x => (inv_pos.2 (gw_pos x)).le
  have hf0 : ∀ x, 0 ≤ f x := fun x => by rw [hf]; positivity
  have hp : ∀ x, ENNReal.ofReal (f x) ≤ (if x ∈ cube3D 0 N then ENNReal.ofReal (f x) else 0) + ENNReal.ofReal (Kfar * (Corollary.gw x)⁻¹) := fun x => by
    by_cases hx : x ∈ cube3D 0 N
    · rw [ite_eq_left hx]; exact le_self_add
    · rw [ite_eq_right hx, zero_add, hf]
      refine ENNReal.ofReal_le_ofReal (far_le ω E h0 h1 x (hN2.trans ?_))
      rw [mem_cube3D, not_le] at hx
      exact_mod_cast hx
  have hn := near_le (σ := σ) L ω E h0 h1 (by omega) (by linarith) (N := N) (by omega)
  simp only [← hf] at hn
  have e : res4 σ s ω E = ∑' x, ENNReal.ofReal (f x) := by simp only [res4, hf]
  have hK : 0 ≤ Knear := by unfold Knear; positivity
  have hc : 0 ≤ colT4 L σ s (restrictTorus L ω) E := Finset.sum_nonneg fun _ _ => by positivity
  calc res4 σ s ω E = ∑' x, ENNReal.ofReal (f x) := e
    _ ≤ ∑' x, ((if x ∈ cube3D 0 N then ENNReal.ofReal (f x) else 0) + ENNReal.ofReal (Kfar * (Corollary.gw x)⁻¹)) := ENNReal.tsum_le_tsum hp
    _ = ENNReal.ofReal (∑ x ∈ cube3D 0 N, f x) + ENNReal.ofReal (Kfar * ∑' x : Site3D, (Corollary.gw x)⁻¹) := by
        rw [ENNReal.tsum_add, tsum_eq_sum (s := cube3D 0 N) fun x hx => ite_eq_right hx, ENNReal.ofReal_sum_of_nonneg fun x _ => hf0 x,
          ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg Kfar_pos.le (hg0 x)) (summable_gw.mul_left _)]
        congr 1
        exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
    _ ≤ ENNReal.ofReal (2 * colT4 L σ s (restrictTorus L ω) E + Knear) + ENNReal.ofReal (Kfar * ∑' x : Site3D, (Corollary.gw x)⁻¹) :=
        add_le_add_left (ENNReal.ofReal_le_ofReal hn) _
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) hK, add_assoc, ← ENNReal.ofReal_add hK (mul_nonneg Kfar_pos.le (tsum_nonneg hg0)), Klat]

end Near

end

end Anderson3D.MsdLat
