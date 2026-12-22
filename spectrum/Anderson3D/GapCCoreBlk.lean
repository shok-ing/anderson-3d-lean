import Anderson3D.GapCCoreEntSched
import Anderson3D.GapTransTile
import Anderson3D.GapALegalRowInput

/-!
# Transfer stored → exact: the blocks and the distance to the complement of `Q_0`

* `far_cfg` : field `far` of `GapTrans.TransSmall` for a scheduled tile, with `ρ = t^-6`.
* `exists_blkNum` : field `blk`, with `N` the number of sites of a cascade cube, below a threshold
  which depends on the row constants, the lag constant, the passive cap and the cascade cap only.
-/

namespace Anderson3D.GapCCore

open Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapA.Sched Anderson3D.GapALegal Anderson3D.GapTrans
open Anderson3D.GapAUniform
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **Distance of the cascades to the complement of `Q_0`.** -/
theorem far_cfg (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) :
    ∀ x ∈ casR (I.cfg s k aux), ∀ y, y ∉ (I.cfg s k aux).Q_0 →
      (H.clock s.val) ^ (-6 : ℝ) ≤ dR x y := by
  intro x hx y hy
  obtain ⟨w, hw, hwx⟩ := mem_casR.1 hx
  have hxQ := I.K0_sub_test s k aux ((I.mem_K0_iff s k aux x).2 ⟨w, List.mem_toFinset.2 hw, hwx⟩)
  refine (I.notMem_Q0_linf s k aux hy hxQ).trans ?_
  rw [dR_comm]
  unfold dR
  exact_mod_cast torusLinfDist_le_torusL1Dist H.L y x

/-- Number of sites of a cascade cube at the clock `t`, for the cascade cap `B`. -/
def cascN (B : ℕ) (t : ℝ) : ℝ := (((2 * ((B + 1) * ⌈t ^ (-Freedman.uPar)⌉₊) + 1) ^ 3 : ℕ) : ℝ)

lemma cascN_nn (B : ℕ) (t : ℝ) : 0 ≤ cascN B t := Nat.cast_nonneg _

/-- `N t ≤ (4 B + 5)^3 t^(1/2)`. -/
lemma cascN_le (B : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    cascN B t * t ≤ (4 * (B : ℝ) + 5) ^ 3 * t ^ (1 / 2 : ℝ) := by
  have hu : 0 ≤ Freedman.uPar ∧ 3 * Freedman.uPar ≤ 1 / 2 := by
    unfold Freedman.uPar; constructor <;> norm_num
  set y := t ^ (-Freedman.uPar) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith [hu.1])
  have h1 : (⌈y⌉₊ : ℝ) ≤ 2 * y := by have := Nat.ceil_lt_add_one (zero_le_one.trans hy1); linarith
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h2 : 2 * (((B : ℝ) + 1) * ⌈y⌉₊) + 1 ≤ (4 * (B : ℝ) + 5) * y := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (B : ℝ) + 1 by positivity)
    nlinarith
  have h3 : y ^ 3 * t ≤ t ^ (1 / 2 : ℝ) := by
    have e : y ^ 3 * t = t ^ (-Freedman.uPar * 3 + 1) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, Real.rpow_add ht, Real.rpow_one]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [hu.2])
  unfold cascN
  push_cast
  calc (2 * (((B : ℝ) + 1) * ⌈y⌉₊) + 1) ^ 3 * t ≤ ((4 * (B : ℝ) + 5) * y) ^ 3 * t := by gcongr
    _ = (4 * (B : ℝ) + 5) ^ 3 * (y ^ 3 * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `Zsum` decreases in the rate. -/
lemma zsum_two_le {ν : ℝ} (hν : 0 < ν) : Zsum (2 * ν) ≤ Zsum ν := by
  have h1 : Real.exp (-(ν / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : Real.exp (-(2 * ν / 2)) ≤ Real.exp (-(ν / 2)) := Real.exp_le_exp.2 (by linarith)
  have h3 : 12 / (2 * ν) ≤ 12 / ν := div_le_div_of_nonneg_left (by norm_num) hν (by linarith)
  unfold Zsum
  refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by linarith)
    (by linarith)

/-- **The tail beyond `t^-6` is below the clock.** -/
lemma tail_ev (p : RowPar) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk,
    ((rowK p ⟨t, h⟩).g * Real.exp (-((rowK p ⟨t, h⟩).ν * t ^ (-6 : ℝ)))) ^ 2 *
      Zsum (2 * (rowK p ⟨t, h⟩).ν) ≤ t := by
  have hc : 0 < p.c₀ / 48 := div_pos p.c₀_pos (by norm_num)
  filter_upwards [(((expG_g p).pow 2).mul (expG_Z p)).tail hc 1] with t ht h
  have h1 := ht h
  rw [Real.rpow_one] at h1
  refine le_trans ?_ h1
  have ht0 : 0 < t := h.1
  have hν := (rowK p ⟨t, h⟩).ν_pos
  have h2 : p.c₀ / 48 * t ^ (-4 : ℝ) ≤ 2 * ((rowK p ⟨t, h⟩).ν * t ^ (-6 : ℝ)) := by
    have e : 2 * ((rowK p ⟨t, h⟩).ν * t ^ (-6 : ℝ)) = p.c₀ / 48 * t ^ (-5 : ℝ) := by
      change 2 * (p.c₀ * t / 96 * t ^ (-6 : ℝ)) = _
      have e1 : t ^ (-5 : ℝ) = t * t ^ (-6 : ℝ) := by
        rw [← Real.rpow_one_add' ht0.le (by norm_num)]; norm_num
      rw [e1]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht0 h.2 (by norm_num)) hc.le
  rw [mul_pow, ← Real.exp_nat_mul, mul_right_comm]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (zsum_two_le hν) (sq_nonneg _))
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (rowK p ⟨t, h⟩).Z_pos.le)
  push_cast
  linarith

/-- **Room of the deleted blocks**, uniform in `σ`.  `p` row constants, `cu` constant of the entering lag, `A` passive cap,
`B` cascade cap. -/
theorem exists_blkNum (P₀ : ScaleParams) (p : RowPar) {cu A : ℝ} (hA : 0 ≤ A) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ P : ScaleParams, fld P = fld P₀ → ∀ (H : HorizonConfig P) (s l : ℕ) (T : TileConfig P H s l), T.B_cap = B →
      H.clock s ≤ t₀ →
      BlkNum T (H.clock s)⁻¹ (cu * T.t ^ Freedman.aStarPar + 2 * T.t ^ Freedman.sPar) (5 / 2 * A)
        (((rowK p (clkOf H s)).g * Real.exp (-((rowK p (clkOf H s)).ν * H.clock s ^ (-6 : ℝ)))) ^ 2 *
          Zsum (2 * (rowK p (clkOf H s)).ν)) (cascN B (H.clock s)) := by
  have hcr := P₀.hcr_pos
  have hcA := P₀.hcA_pos
  have hCr := P₀.hcr_pos.trans_le P₀.hcr_le
  have hCA := P₀.hcA_pos.trans_le P₀.hcA_le
  have ha : 0 < Freedman.aStarPar := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have hs : 0 < Freedman.sPar := by unfold Freedman.sPar; norm_num
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = P₀.c_r / P₀.C_A ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  set M : ℝ := (4 * (B : ℝ) + 5) ^ 3 with hM
  have hM0 : 0 < M := by positivity
  set F : ℝ := P₀.C_r * (5 / 2 * A) ^ 2 + 1 with hF
  have hF0 : 0 < F := by positivity
  set G : ℝ := 4 * (P₀.C_A * (5 / 2 * A) + P₀.C_r) ^ 2 + 1 with hG
  have hG0 : 0 < G := by positivity
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 ∧ t ≤ κ / 5 ∧
      t ^ Freedman.aStarPar ≤ κ * P₀.c_A / (10 * (|cu| + 1)) ∧
      t ^ Freedman.sPar ≤ κ * P₀.c_A / 20 ∧ t ^ (1 / 2 : ℝ) ≤ κ / (5 * (M * F)) ∧
      t ^ (1 / 2 : ℝ) ≤ 1 / (M * G) ∧ t ≤ κ / (5 * P₀.C_r) ∧ ∀ h : t ∈ Clk,
      ((rowK p ⟨t, h⟩).g * Real.exp (-((rowK p ⟨t, h⟩).ν * t ^ (-6 : ℝ)))) ^ 2 *
        Zsum (2 * (rowK p ⟨t, h⟩).ν) ≤ t := by
    have hle : ∀ {e : ℝ}, 0 < e → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ e := fun he =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT he) fun t ht => ht.2.le
    filter_upwards [hle one_pos, hle (show 0 < κ / 5 by positivity),
      clk_pow_small ha (show 0 < κ * P₀.c_A / (10 * (|cu| + 1)) by positivity),
      clk_pow_small hs (show 0 < κ * P₀.c_A / 20 by positivity),
      clk_pow_small (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < κ / (5 * (M * F)) by positivity),
      clk_pow_small (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < 1 / (M * G) by positivity),
      hle (show 0 < κ / (5 * P₀.C_r) by positivity), tail_ev p] with t h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨t₀, ht₀, h⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.1 hev)
  refine ⟨t₀, ht₀, fun P hP H s l T hB htt => ?_⟩
  have q1 : P.c_r = P₀.c_r := congrArg Fld.c_r hP
  have q2 : P.C_r = P₀.C_r := congrArg Fld.C_r hP
  have q3 : P.c_A = P₀.c_A := congrArg Fld.c_A hP
  have q4 : P.C_A = P₀.C_A := congrArg Fld.C_A hP
  have ht := H.clock_pos s
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h ⟨ht, htt⟩
  have h9 : ((rowK p (clkOf H s)).g * Real.exp (-((rowK p (clkOf H s)).ν * H.clock s ^ (-6 : ℝ)))) ^ 2 *
      Zsum (2 * (rowK p (clkOf H s)).ν) ≤ H.clock s := h8 ⟨ht, h1⟩
  have hN := cascN_le B ht h1
  have hN0 := cascN_nn B (H.clock s)
  have hTt : T.t = H.clock s := rfl
  rw [hTt]
  generalize ((rowK p (clkOf H s)).g * Real.exp (-((rowK p (clkOf H s)).ν * H.clock s ^ (-6 : ℝ)))) ^ 2 *
    Zsum (2 * (rowK p (clkOf H s)).ν) = τ at h9 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [hB]; exact le_of_eq rfl
  · rw [hTt, inv_inv, q1, q2, q3, q4, ← hκ]
    have e1 : (cu * H.clock s ^ Freedman.aStarPar + 2 * H.clock s ^ Freedman.sPar) / P₀.c_A ≤ κ / 5 := by
      rw [div_le_iff₀ hcA]
      have a0 : 0 ≤ H.clock s ^ Freedman.aStarPar := Real.rpow_nonneg ht.le _
      have a1 : cu * H.clock s ^ Freedman.aStarPar ≤ (|cu| + 1) * H.clock s ^ Freedman.aStarPar :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self cu]) a0
      have a2 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |cu| + 1 by positivity)
      have a3 : (|cu| + 1) * (κ * P₀.c_A / (10 * (|cu| + 1))) = κ * P₀.c_A / 10 := by field_simp
      linarith
    have e2 : cascN B (H.clock s) * (H.clock s * P₀.C_r * (5 / 2 * A) ^ 2) ≤ κ / 5 := by
      have a1 : cascN B (H.clock s) * H.clock s ≤ κ / (5 * F) := by
        refine hN.trans ((mul_le_mul_of_nonneg_left h5 hM0.le).trans (le_of_eq ?_))
        field_simp
      calc _ = cascN B (H.clock s) * H.clock s * (P₀.C_r * (5 / 2 * A) ^ 2) := by ring
        _ ≤ κ / (5 * F) * F := mul_le_mul a1 (by rw [hF]; linarith) (by positivity) (by positivity)
        _ = κ / 5 := by field_simp
    have e3 : P₀.C_r * τ ≤ κ / 5 := by
      have := mul_le_mul_of_nonneg_left (h9.trans h7) hCr.le
      refine this.trans (le_of_eq ?_)
      field_simp
    linarith
  · rw [hTt, q2, q4]
    have a1 : cascN B (H.clock s) * H.clock s ≤ 1 / G := by
      refine hN.trans ((mul_le_mul_of_nonneg_left h6 hM0.le).trans (le_of_eq ?_))
      field_simp
    calc _ = cascN B (H.clock s) * H.clock s * (4 * (P₀.C_A * (5 / 2 * A) + P₀.C_r) ^ 2) := by ring
      _ ≤ 1 / G * G := mul_le_mul a1 (by rw [hG]; linarith) (by positivity) (by positivity)
      _ = 1 := by field_simp

end

end Anderson3D.GapCCore
