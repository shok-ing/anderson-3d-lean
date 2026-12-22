import Anderson3D.MsdEnds
import Anderson3D.MsdTileX
import Anderson3D.MsdGood
import Anderson3D.MomThmADef
import Anderson3D.MomAvgRun

/-!
# The error at the start of a group of stages is exponentially small

Moment proof, step 15.

* `endErr_le`: `endErr` for the constants of a stage is at most the 14th power of the number `Xq` above all constants.
* **`exists_endNum`**: times the relative error `Cζ √t` of the moduli it is at most `exp (-S / 400)`, `S = log (1 / t_m)`, for all groups in
  the range of `GroupInput`. The threshold does not depend on the horizon.
-/

namespace Anderson3D.MomRun

open Filter
open scoped Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Msd Anderson3D.Multiscale
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.GapAUniform
open AndersonTools

noncomputable section

lemma AP_ge_one (P : ScaleParams) {C_pre : ℝ} (hCp : 1 ≤ C_pre) (B_cap : ℕ) : 1 ≤ AP P C_pre B_cap := by
  have h1 := kerK_ge P hCp
  have h2 : 0 < dispC P C_pre := dispC_pos
  have h3 := dispK_ge P hCp
  have h4 : 0 ≤ slotGammaMeanConst C_pre P.C_r P.c_A := zero_le_two.trans (le_max_left _ _)
  have h5 : 0 ≤ slotGammaSecConst C_pre P.C_r P.c_A := (by norm_num : (0 : ℝ) ≤ 24).trans (le_max_left _ _)
  have h6 : (0 : ℝ) ≤ (5 * ((B_cap + 1) : ℝ)) ^ 3 := by positivity
  have h7 : 0 ≤ upP P / loP P := zero_le_one.trans (ratio_ge P)
  have h8 : 0 ≤ bmP P := sq_nonneg _
  have h9 : 0 ≤ aP P C_pre := by unfold aP; positivity
  have h10 : 0 ≤ 4 * aP P C_pre * (upP P / loP P) := by positivity
  have h11 : 0 ≤ bmP P * (upP P / loP P) := by positivity
  have h12 : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  unfold AP
  linarith [abs_nonneg (pvK P), abs_nonneg (gainK P C_pre B_cap)]

/-- **The size of the constant.** -/
lemma endErr_le (P : ScaleParams) {C_pre : ℝ} (hC : 1 ≤ C_pre) (B_cap : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    endErr (Cw q) (upP P / loP P) (β / 4) (kerK P C_pre) (bmP P) q ≤ Xq (AP P C_pre B_cap) β q ^ 14 := by
  obtain ⟨b1, b2, ⟨b3, b4⟩, -, b6⟩ := big_X P hC B_cap hβ0 hβ1 hq
  set X := Xq (AP P C_pre B_cap) β q
  have hX := b1.two
  have hbm : 0 ≤ bmP P := sq_nonneg _
  have hbX : bmP P ≤ X := by
    refine le_trans (le_mul_of_one_le_right hbm ?_) b6
    refine one_le_mul_of_one_le_of_one_le ?_ (ratio_ge P)
    rw [inv_div, one_le_div hβ0]; linarith
  have hK := kerK_ge P hC
  have hCw : 0 ≤ Cw q := by unfold Cw; positivity
  have h24 : (24 : ℝ) ≤ X ^ 5 := by
    have : (2 : ℝ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ zero_le_two hX 5
    linarith
  unfold endErr
  calc _ ≤ X ^ 5 * X ^ 4 * X ^ 2 * X ^ 2 * X := by
        have := b1.kK
        gcongr
    _ = _ := by ring

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **The error at the start of a group.** -/
theorem exists_endNum (k : Consts3 ha hab hb) {C_pre Cζ K₀ δ : ℝ} (hCp : 1 ≤ C_pre) (hCζ : 0 ≤ Cζ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ z : Hz k, S₀ ≤ Sz z → ∀ p : ℕ, ((p + 1 : ℕ) : ℝ) ≤ K₀ * Sz z ^ (1 - δ) →
      ∀ s n' : ℕ, s ≤ n' → Sz z / 100 ≤ z.H.zClock s → z.H.clock s ≤ (((p + 1 : ℕ) : ℝ) * Sz z) ^ 40 * z.H.clock n' →
        endErr (Cw (p + 1)) (upP z.P / loP z.P) (z.H.clock n' / z.H.clock s / 4) (kerK z.P C_pre) (bmP z.P) (p + 1) *
          (Cζ * Real.sqrt (z.H.clock s)) ≤ Real.exp (-(1 / 400 * Sz z)) := by
  set A := AP (refP k) C_pre Freedman.BPar
  have hA1 : 1 ≤ A := AP_ge_one (refP k) hCp Freedman.BPar
  obtain ⟨S₁, hS₁, hX⟩ := X_small (A := A) (κ := 1) (K₀ := K₀) hA1 le_rfl hδ hδ1 (show (0 : ℝ) < 1 / 800 by norm_num) 40 14
  have hev : ∀ᶠ S : ℝ in atTop, Cζ * Real.exp (-(1 / 800 * S)) ≤ 1 := by
    have h1 : Tendsto (fun S : ℝ => Cζ * Real.exp (-(1 / 800 * S))) atTop (𝓝 (Cζ * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 800))).const_mul Cζ
    rw [mul_zero] at h1
    exact h1.eventually_le_const one_pos
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.1 hev
  refine ⟨max S₁ S₂, hS₁.trans (le_max_left _ _), fun z hS p hp s n' hsn hzs hcl => ?_⟩
  set S := Sz z
  have hSge : S₁ ≤ S := (le_max_left _ _).trans hS
  have hS0 : 0 < S := by linarith
  have ht0 : 0 < z.H.clock s := z.H.clock_pos _
  have hcn : 0 < z.H.clock n' := z.H.clock_pos _
  set β := z.H.clock n' / z.H.clock s with hβ
  have hβ0 : 0 < β := div_pos hcn ht0
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one ht0, clock_eq_clock0_mul_pow z.P z.H n', clock_eq_clock0_mul_pow z.P z.H s]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.P.hq0.le z.P.hq_lt1.le hsn) (z.H.clock_pos 0).le
  have hβlo : (1 * (((p + 1 : ℕ) : ℝ) * S) ^ 40)⁻¹ ≤ β := by
    rw [one_mul, hβ, inv_le_comm₀ (by positivity) (div_pos hcn ht0), inv_div, div_le_iff₀ hcn]; exact hcl
  have hAz : AP z.P C_pre Freedman.BPar = A := AP_congr rfl C_pre Freedman.BPar
  have h1 := endErr_le z.P hCp Freedman.BPar hβ0 hβ1 (Nat.le_add_left 1 p)
  rw [hAz] at h1
  replace h1 := h1.trans (hX S hSge (p + 1) (Nat.le_add_left 1 p) hp β hβ0 hβlo)
  have h2 : Real.sqrt (z.H.clock s) ≤ Real.exp (-(1 / 200 * S)) := by
    have h3 : z.H.clock s ≤ Real.exp (-(1 / 100 * S)) := (clock_late hzs le_rfl).trans_eq (exp_neg_mul_zClock z.P z.H z.H.m _).symm
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, h3.trans_eq ?_⟩
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (1 / 800 * S) * (Cζ * Real.exp (-(1 / 200 * S))) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hCζ) (mul_nonneg hCζ (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    _ = Cζ * Real.exp (-(1 / 800 * S)) * Real.exp (-(1 / 400 * S)) := by
        have e : Real.exp (1 / 800 * S) * Real.exp (-(1 / 200 * S)) = Real.exp (-(1 / 800 * S)) * Real.exp (-(1 / 400 * S)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination Cζ * e
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hS₂ S ((le_max_right _ _).trans hS)) (Real.exp_pos _).le
    _ = _ := one_mul _

end

end Anderson3D.MomRun
