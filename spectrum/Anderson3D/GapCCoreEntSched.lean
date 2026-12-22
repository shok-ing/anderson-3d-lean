import Anderson3D.GapCCoreEntNum
import Anderson3D.GapTransEnt
import Anderson3D.GapASchedCuts2
import Anderson3D.GapAUniformFld

/-!
# Entering inverses of a stored trial: the scheduled tiles

* `entGeo_cfg` : `GapTrans.EntGeo` for a scheduled tile and the box of radius `R` around it, for
  `testR + 2 side ≤ R ≤ testR + 10 cascR + 2 side`, radii `t⁻⁴`; `entGeo_box` : the same for `schedBox`.
* `exists_entNum` : `GapTrans.EntNum` with cuts of width `t^6000`; `kc_resetK` : enough levels.

Both hold for clocks below a threshold which depends on `P.q`, `P.c_r`, the metric constant and the cascade cap.
-/

namespace Anderson3D.GapCCore

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapA.Sched Anderson3D.GapALegal Anderson3D.GapCRow Anderson3D.GapLoc Anderson3D.GapTrans
open Anderson3D.GapAUniform

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Bound of the number of sites of a box. -/
def entBox (t : ℝ) : ℕ := ⌊(t⁻¹) ^ 25⌋₊

/-- **Clock threshold of the geometry**; it depends on the cascade cap only. -/
def entGeoT (B : ℕ) : ℝ := 1 / (44 * (B : ℝ) + 109) ^ 3

lemma entGeoT_pos (B : ℕ) : 0 < entGeoT B := by unfold entGeoT; positivity

lemma rpow_neg_nat {t : ℝ} (ht : 0 < t) (n : ℕ) : t ^ (-(n : ℝ)) = (t⁻¹) ^ n := by
  rw [Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]

/-- **Geometry of a scheduled tile.** -/
theorem entGeo_cfg (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) {R : ℕ}
    (hR1 : testR H s.val I.B + 2 * side H s.val ≤ R)
    (hR2 : R ≤ testR H s.val I.B + (10 * cascR H s.val I.B + 2 * side H s.val))
    (ht : H.clock s.val ≤ entGeoT I.B) :
    EntGeo (I.cfg s k aux) (I.nbhd s k R) (H.clock s.val)⁻¹ ((H.clock s.val)⁻¹ ^ 4)
      ((H.clock s.val)⁻¹ ^ 4) (entBox (H.clock s.val)) := by
  have ht0 := H.clock_pos s.val
  have hB : (0 : ℝ) ≤ I.B := Nat.cast_nonneg _
  set t := H.clock s.val with htdef
  have hu0 : 0 < t⁻¹ := by positivity
  set A : ℝ := 44 * (I.B : ℝ) + 109 with hA
  have hA109 : 109 ≤ A := by rw [hA]; linarith
  have hA1 : 1 ≤ A := by linarith
  have hAu : A ^ 3 ≤ t⁻¹ := by
    unfold entGeoT at ht
    rw [← hA] at ht
    have := inv_anti₀ ht0 ht
    rwa [one_div, inv_inv] at this
  have hAu1 : A ≤ t⁻¹ := (le_self_pow₀ hA1 (by norm_num)).trans hAu
  have hu1 : 1 ≤ t⁻¹ := hA1.trans hAu1
  have h6 : t ^ (-6 : ℝ) = (t⁻¹) ^ 6 := by exact_mod_cast rpow_neg_nat ht0 6
  have hsd : (t⁻¹) ^ 6 ≤ side H s.val := h6 ▸ le_side H s.val
  have h24 : 2 * (t⁻¹) ^ 4 ≤ (t⁻¹) ^ 6 := by
    have h2 : 2 ≤ (t⁻¹) ^ 2 := by nlinarith
    calc 2 * (t⁻¹) ^ 4 ≤ (t⁻¹) ^ 2 * (t⁻¹) ^ 4 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have hK : (I.cfg s k aux).K_0 ⊆ (I.cfg s k aux).Q_0 :=
    (I.K0_sub_test s k aux).trans (I.cfg s k aux).htest_sub_Q0
  have hcard : ((I.cfg s k aux).Q_0.card : ℝ) ≤ (t⁻¹) ^ 41 := by
    have h1 := (I.cfg s k aux).hQ0_card
    have h40 : t ^ (-40 : ℝ) = (t⁻¹) ^ 40 := by exact_mod_cast rpow_neg_nat ht0 40
    change _ ≤ schedC I.B * t ^ (-40 : ℝ) at h1
    rw [h40] at h1
    have h2 : schedC I.B ≤ t⁻¹ := by
      refine le_trans ?_ hAu
      unfold schedC
      exact pow_le_pow_left₀ (by linarith) (by rw [hA]; linarith) 3
    calc _ ≤ schedC I.B * (t⁻¹) ^ 40 := h1
      _ ≤ t⁻¹ * (t⁻¹) ^ 40 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  refine ⟨by positivity, fun x hx v hv => ?_, fun z hz => ?_, le_trans ?_ hcard, hcard, ?_⟩
  · have hxQ : x ∈ (I.cfg s k aux).Q_0 := hx.elim (fun h => hK h) id
    obtain ⟨w, hw, hwx⟩ := mem_enl.1 (show x ∈ enl ((I.grid s).tile k) _ from hxQ)
    refine mem_enl.2 ⟨w, hw, ?_⟩
    have h1 : (ResetGeom.torusLinfDist H.L x v : ℝ) ≤ side H s.val := by
      have h2 : (ResetGeom.torusLinfDist H.L x v : ℝ) ≤ dR x v := by
        unfold dR; exact_mod_cast torusLinfDist_le_torusL1Dist H.L x v
      linarith
    have h3 : ResetGeom.torusLinfDist H.L x v ≤ side H s.val := by exact_mod_cast h1
    have h4 := torusLinfDist_triangle H.L w x v
    omega
  · obtain ⟨x, hx, hxz⟩ := mem_casR.1 hz
    exact I.K0_sub_test s k aux ((I.mem_K0_iff s k aux z).2 ⟨x, List.mem_toFinset.2 hx, hxz⟩)
  · exact_mod_cast Finset.card_le_card hK
  · refine Nat.le_floor ?_
    have h0 : (I.nbhd s k R).card ≤ (2 * (2 * side H s.val + R) + 1) ^ 3 := (I.grid s).enl_card_le k _
    have h1 : (side H s.val : ℝ) ≤ 2 * (t⁻¹) ^ 6 := h6 ▸ side_le H s.val
    have h2 := (testR_le H s.val I.B).trans (mul_le_mul_of_nonneg_left
      (clock_rpow_le H s.val (show (5 : ℝ) ≤ 6 by norm_num)) (by positivity))
    rw [← htdef, h6] at h2
    have h3 : (R : ℝ) ≤ 11 * testR H s.val I.B + 2 * side H s.val := by
      have : R ≤ 11 * testR H s.val I.B + 2 * side H s.val := by unfold testR at *; omega
      exact_mod_cast this
    have hX : 1 ≤ (t⁻¹) ^ 6 := one_le_pow₀ hu1
    have h4 : ((2 * (2 * side H s.val + R) + 1 : ℕ) : ℝ) ≤ A * (t⁻¹) ^ 6 := by
      push_cast
      rw [hA]
      nlinarith
    calc ((I.nbhd s k R).card : ℝ) ≤ ((2 * (2 * side H s.val + R) + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast h0
      _ ≤ (A * (t⁻¹) ^ 6) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 3
      _ = A ^ 3 * (t⁻¹) ^ 18 := by ring
      _ ≤ t⁻¹ * (t⁻¹) ^ 18 := mul_le_mul_of_nonneg_right hAu (by positivity)
      _ = (t⁻¹) ^ 19 := by ring
      _ ≤ (t⁻¹) ^ 25 := pow_le_pow_right₀ hu1 (by norm_num)

/-- **Geometry of a scheduled tile in its box `schedBox`.** -/
theorem entGeo_box (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    (ht : H.clock s.val ≤ entGeoT I.B) :
    EntGeo (I.cfg s k aux) (schedBox I s k) (H.clock s.val)⁻¹ ((H.clock s.val)⁻¹ ^ 4)
      ((H.clock s.val)⁻¹ ^ 4) (entBox (H.clock s.val)) :=
  entGeo_cfg I s k aux (by unfold boxR; omega) le_rfl ht

/-- **Range of the level cuts**: `resetK c' t` levels of width `t^6000` suffice for every `c' ≤ P.q P.c_r`. -/
lemma kc_resetK (P : ScaleParams) {c' t : ℝ} (hc0 : 0 < c') (hc' : c' ≤ P.q * P.c_r) (ht : 0 < t) :
    6 / (t * (P.q * P.c_r / 2)) ≤ (resetK c' t : ℝ) * t ^ (6000 : ℕ) := by
  have h1 : 6 / (t * (c' / 2)) / t ^ (6000 : ℕ) ≤ (resetK c' t : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)] at h1
  refine le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) h1
  exact mul_le_mul_of_nonneg_left (by linarith) ht.le

/-- **Numbers of a trial.**  The threshold depends on `fld P₀` and the metric
constant `Cm` only, not on `σ` (`2 P.C_met` at the prefixes of a sweep); `hKc` holds for
the levels `resetK c' t` with `c' ≤ P.q P.c_r` (`kc_resetK`). -/
theorem exists_entNum (P₀ : ScaleParams) {Cm : ℝ} (hCm : 0 ≤ Cm) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧
    ∀ P : ScaleParams, fld P = fld P₀ → ∀ (H : HorizonConfig P) (s l : ℕ) (T : TileConfig P H s l) (Kc : ℕ), H.clock s ≤ t₀ →
      6 / (H.clock s * (P.q * P.c_r / 2)) ≤ (Kc : ℝ) * H.clock s ^ (6000 : ℕ) →
      EntNum T (H.clock s)⁻¹ (H.clock s ^ (4900 : ℕ)) (4 * H.clock s ^ (5000 : ℕ))
        (Cm * H.clock s ^ (-(103 / 100 : ℝ))) (H.clock s * (P.q * P.c_r / 2)) (H.clock s ^ 2)
        ((H.clock s)⁻¹ ^ 4) ((H.clock s)⁻¹ ^ 4) (H.clock s ^ (6000 : ℕ)) Kc (entBox (H.clock s)) := by
  have hq₀ := P₀.hq0
  have hcr₀ := P₀.hcr_pos
  obtain ⟨t₀, h0, h5, h⟩ := ent_num (P₀.q * P₀.c_r / 2) 4 Cm (by positivity) (by norm_num) hCm
  refine ⟨min t₀ (P₀.c_r / 2), by positivity, (min_le_left _ _).trans h5,
    fun P hP H s l T Kc htt hKc => ?_⟩
  have hq := P.hq0
  have hcr := P.hcr_pos
  rw [← show P.q = P₀.q from congrArg Fld.q hP, ← show P.c_r = P₀.c_r from congrArg Fld.c_r hP] at h
  rw [← show P.c_r = P₀.c_r from congrArg Fld.c_r hP] at htt
  have ht := H.clock_pos s
  have ht1 := H.clock_le_one s
  obtain ⟨a1, a2, a3, -, a5, a6, a7⟩ := h _ ht (htt.trans (min_le_left _ _)) _ rfl
  obtain ⟨b1, b2, b3⟩ := a7 _ le_rfl
  refine ⟨by positivity, a1, mul_nonneg hCm (Real.rpow_nonneg ht.le _), by positivity,
    pow_le_one₀ ht.le ht1, a2, a3, le_of_eq ?_, a6.trans ?_, by positivity, by positivity, hKc, a5, b1,
    fun n hn => b3 n (Nat.cast_nonneg n) ((Nat.cast_le.2 hn).trans (Nat.floor_le (by positivity))), b2⟩
  · change _ = P.q * H.clock s * (P.c_r / 2); ring
  · have h1 : H.clock s ^ (4900 : ℕ) ≤ H.clock s := by
      simpa using pow_le_pow_of_le_one ht.le ht1 (show 1 ≤ 4900 by norm_num)
    exact h1.trans (htt.trans (min_le_right _ _))

/-- The stored precision is below the row precision, and `X^4900 δ ≤ 1`. -/
lemma ent_scales {t : ℝ} (ht : 0 < t) (h5 : t ≤ 1 / 5) :
    4 * t ^ (5000 : ℕ) ≤ t ^ (4900 : ℕ) ∧ (t⁻¹) ^ 4900 * t ^ (4900 : ℕ) ≤ 1 :=
  ⟨absorb ht (by linarith) (F := 4) (m := 5000) (by norm_num) (by linarith) (by norm_num) le_rfl,
    by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]⟩

end

end Anderson3D.GapCCore
