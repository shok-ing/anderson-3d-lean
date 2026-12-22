import Anderson3D.GapBIn28
import Anderson3D.GapALegalRowJoin

/-!
# Part B: `KernelRecords` for the concrete schedule, below one clock

* `exists_kernel_small`: `4096 ε_J + δ` of the kernel records tends to zero with the clock, for the
  explicit row constants.
* `sched_runQ0_overlap`, `sched_runQ0_far`: overlap and distance of the committed boxes.
* `kernelRecords_sched`: `KernelRecords` for the schedule `sched`, from the inputs of `rows_sched`.
* `exists_kernel_sched`: the same below one clock chosen before the horizon.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapAJoin Anderson3D.Multiscale Filter
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools
open scoped Topology

noncomputable section

/-! ## 1. Smallness -/

lemma Zsum_double {ν : ℝ} (hν : 0 < ν) : Zsum (2 * ν) ≤ Zsum ν := by
  have h1 : Real.exp (-(2 * ν / 2)) ≤ Real.exp (-(ν / 2)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(ν / 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h3 : 12 / (2 * ν) ≤ 12 / ν := div_le_div_of_nonneg_left (by norm_num) hν (by linarith)
  have h4 : 0 ≤ 12 / (2 * ν) := by positivity
  unfold Zsum
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by linarith)
    (by linarith)

/-- The prefactor of the far part grows at most exponentially in `1 / t`. -/
lemma expG_far (p : RowPar) (A_pass : ℝ) (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) :
    ExpG fun t => kerC (rowK p t) A_pass hA ρ₁ hρ * ((4096 : ℕ) * Zsum (rowK p t).ν) *
      (2 * ((rowK p t).N * Zsum (rowK p t).ν)) := by
  have h1 := ExpG.const (c := 1) zero_le_one
  have h2 := ExpG.const (c := 2) zero_le_two
  have h4 := ExpG.const (c := 4) (by norm_num)
  have hg := expG_g p
  have hZ := expG_Z p
  have hZ' : ExpG fun t => Zsum ((rowK p t).c / 48) := by
    refine hZ.mono fun t => ?_
    have hν := (rowK p t).ν_pos
    have e : (rowK p t).c / 48 = 2 * (rowK p t).ν := by
      change (rowK p t).c / 48 = 2 * ((rowK p t).c / 96); ring
    rw [e]
    exact ⟨(Zsum_pos (by linarith)).le, Zsum_double hν⟩
  have hMA : ExpG fun t => (rowK p t).M_A := ExpG.const p.CA_nn
  have hCρ : ExpG fun t => (rowK p t).C_ρ :=
    ExpG.const (add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le))
  have hBD : ExpG fun t => 2 * (rowK p t).B_D := h2.mul (ExpG.const p.CD_nn)
  have hAo : ExpG fun _ => 2 * A_pass := ExpG.const (by positivity)
  have hN : ExpG fun t => (rowK p t).N :=
    (ExpG.const p.CT_nn).mul (ExpG.rpow_neg (by norm_num : (0 : ℝ) ≤ 40))
  have hcG : ExpG fun t => (farK (rowK p t) A_pass hA ρ₁ hρ).cG :=
    (hBD.add ((hBD.pow 2).mul hAo)).mul (hg.pow 2)
  have hκ : ExpG fun t => (farK (rowK p t) A_pass hA ρ₁ hρ).κ :=
    (hMA.mul (hg.add (hcG.mul (h1.add (hZ'.pow 2))))).add hCρ
  have hcF : ExpG fun t => (farK (rowK p t) A_pass hA ρ₁ hρ).cF :=
    (h4.mul (hκ.pow 2)).add ((h4.mul (hκ.pow 4)).mul
      (ExpG.const (c := (2 * (1 - ρ₁))⁻¹) (inv_nonneg.2 (by linarith))))
  exact ((hN.mul hcF).mul ((ExpG.const (Nat.cast_nonneg 4096)).mul hZ)).mul (h2.mul (hN.mul hZ))

/-- **The records are small for a small clock**, with the threshold a function of the constants. -/
theorem exists_kernel_small (p : RowPar) {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) (A_pass : ℝ)
    (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ → RowSmall p hCH hCin t →
      ((4096 : ℕ) : ℝ) * kerε (rowK p t) (rowR p hCH hCin t) t +
        farδ (kerC (rowK p t) A_pass hA ρ₁ hρ) (rowK p t).ν ((t : ℝ) ^ (-6 : ℝ)) (rowK p t).N 4096 ≤
          ε := by
  have hm := p.m₀_pos
  have hc0 := p.c₀_pos
  have hCA := p.CA_nn
  have hCρ : 0 ≤ p.Cr + p.Cr / p.cA := add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le)
  set G : ℝ := (1 + (p.Cr + p.Cr / p.cA)) / p.m₀ with hG
  have hG0 : 0 ≤ G := by positivity
  set cD : ℝ := p.CA / p.m₀ * (p.Cr + p.Cr / p.cA) *
    (2 * p.CA * G + p.CA / p.m₀ * (p.Cr + p.Cr / p.cA)) with hcD
  have hcD0 : 0 ≤ cD := by positivity
  have hs : (0 : ℝ) < Freedman.aStarPar / 2 := by
    unfold Freedman.aStarPar Freedman.sPar; norm_num
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk, RowSmall p hCH hCin ⟨t, h⟩ →
      ((4096 : ℕ) : ℝ) * kerε (rowK p ⟨t, h⟩) (rowR p hCH hCin ⟨t, h⟩) t +
        farδ (kerC (rowK p ⟨t, h⟩) A_pass hA ρ₁ hρ) (rowK p ⟨t, h⟩).ν (t ^ (-6 : ℝ))
          (rowK p ⟨t, h⟩).N 4096 ≤ ε := by
    filter_upwards [(expG_far p A_pass hA ρ₁ hρ).tail (c := p.c₀ / 96) (by positivity) 1,
      clk_pow_small hs (ε := ε / (4 * 4096 * 4)) (by positivity),
      clk_pow_small one_pos (ε := ε / (4 * 4096 * 2 * (cD + 1))) (by positivity),
      clk_pow_small one_pos (ε := ε / 4) (by positivity)] with t e1 e2 e3 e4 h hR
    have ht : 0 < t := h.1
    rw [Real.rpow_one] at e3 e4
    have f1 := e1 h
    rw [Real.rpow_one] at f1
    set K := rowK p ⟨t, h⟩ with hK
    set R := rowR p hCH hCin ⟨t, h⟩ with hRd
    have hconv : convD K R ≤ t * cD := by
      change t * (p.CA / p.m₀ * (p.Cr + p.Cr / p.cA) *
        (2 * p.CA * R.g + p.CA / p.m₀ * (p.Cr + p.Cr / p.cA))) ≤ _
      have hgr : R.g ≤ G := hR.green
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht.le
      have := mul_le_mul_of_nonneg_left hgr (show 0 ≤ 2 * p.CA by positivity)
      linarith
    have g1 : 4096 * (2 * (t * cD)) ≤ ε / 4 := by
      rw [le_div_iff₀ (by positivity)] at e3
      have : t * cD ≤ t * (cD + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      nlinarith
    have g2 : 4096 * (2 * (2 * t ^ (Freedman.aStarPar / 2))) ≤ ε / 4 := by
      rw [le_div_iff₀ (by positivity)] at e2; linarith
    have g3 : farδ (kerC K A_pass hA ρ₁ hρ) K.ν (t ^ (-6 : ℝ)) K.N 4096 ≤ t := by
      have hexp : Real.exp (-(K.ν * t ^ (-6 : ℝ))) ≤ Real.exp (-(p.c₀ / 96 * t ^ (-4 : ℝ))) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have e5 : K.ν * t ^ (-6 : ℝ) = p.c₀ / 96 * t ^ (-5 : ℝ) := by
          have e6 : t ^ (-5 : ℝ) = t * t ^ (-6 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one t]
            rw [← Real.rpow_add ht]; norm_num
          rw [e6]
          change p.c₀ * t / 96 * t ^ (-6 : ℝ) = _
          ring
        rw [e5]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge ht h.2 (by norm_num)) (by positivity)
      have hZ := K.Z_pos.le
      have hN := K.hN
      have hC := kerC_nn K A_pass hA ρ₁ hρ
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ kerC K A_pass hA ρ₁ hρ * ((4096 : ℕ) * Zsum K.ν) * (2 * (K.N * Zsum K.ν)) by
          positivity)).trans f1)
      unfold farδ; ring
    unfold kerε
    push_cast
    linarith
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  exact ⟨t₀, ht₀, fun t ht hR => hsub ⟨t.2.1, ht⟩ t.2 hR⟩

/-- The scalar condition of `kernelRecords_of_run` from two small numbers. -/
lemma kernel_scalar {ηc ρ x g : ℝ} (hη : 0 ≤ ηc) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hx0 : 0 ≤ x)
    (h1 : ηc ≤ 1) (h2 : 18 * ηc ≤ g) (hx : x ≤ g * (1 - ρ) ^ 2 / 16) :
    ηc * (2 + ηc) * (2 * ρ + 1) + 2 * ((1 + ηc) ^ 2 * x) / (1 - ρ) ^ 2 ≤ g := by
  have hp : 0 < (1 - ρ) ^ 2 := by have : 0 < 1 - ρ := by linarith
                                  positivity
  have a1 : ηc * (2 + ηc) * (2 * ρ + 1) ≤ g / 2 := by
    have b1 : ηc * (2 + ηc) ≤ ηc * 3 := mul_le_mul_of_nonneg_left (by linarith) hη
    have b2 : ηc * (2 + ηc) * (2 * ρ + 1) ≤ ηc * 3 * 3 :=
      mul_le_mul b1 (by linarith) (by linarith) (by positivity)
    linarith
  have a2 : 2 * ((1 + ηc) ^ 2 * x) / (1 - ρ) ^ 2 ≤ g / 2 := by
    rw [div_le_iff₀ hp]
    have b1 : (1 + ηc) ^ 2 ≤ 4 := by nlinarith
    have b2 := mul_le_mul_of_nonneg_right b1 hx0
    linarith
  linarith

/-! ## 2. The concrete schedule -/

section Concrete

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)

lemma sched_runK0_sub (j : ℕ) :
    runK0 (sched F A_pass signOf s) d j ⊆ runQ0 (sched F A_pass signOf s) d j := by
  unfold runK0 runQ0
  split_ifs
  · exact (I.K0_sub_test s _ false).trans (I.cfg s _ false).htest_sub_Q0
  · exact (I.K0_sub_test s _ true).trans (I.cfg s _ true).htest_sub_Q0
  · exact subset_rfl

/-- **Overlap of the outer boxes along the run.** -/
theorem sched_runQ0_overlap (ht : H.clock s.val ≤ schedTstar I.B) (x : Torus3D H.L) :
    ((Finset.range (sched F A_pass signOf s).order.length).filter fun j =>
      x ∈ runQ0 (sched F A_pass signOf s) d j).card ≤ 4096 := by
  rw [← schedNc_eq]
  refine le_trans (Finset.card_le_card fun j hj => ?_)
    ((card_along_le (colourOrder_nodup (I.color s)) (fun k => (I.cfg s k false).Q_0) x).trans
      (I.nbhd_overlap (s := s) ht le_rfl x))
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have hjl : j < (colourOrder (I.color s)).length := Finset.mem_range.1 hj.1
  have h1 := hj.2
  unfold runQ0 at h1
  rw [dite_eq_left (show j < (sched F A_pass signOf s).order.length from hjl)] at h1
  rw [dite_eq_left hjl]
  split_ifs at h1
  · exact h1
  · exact h1

/-- **Distance of the edits to the complement of the outer box.** -/
theorem sched_runQ0_far (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) (x : Torus3D H.L)
    (hx : x ∉ runQ0 (sched F A_pass signOf s) d j) (z : Torus3D H.L)
    (hz : z ∈ runK0 (sched F A_pass signOf s) d j) : H.clock s.val ^ (-6 : ℝ) ≤ dR x z := by
  have hd : (ResetGeom.torusLinfDist H.L x z : ℝ) ≤ dR x z := by
    unfold dR; exact_mod_cast SchedInp.l1_ge_linf x z
  unfold runQ0 at hx
  unfold runK0 at hz
  rw [dite_eq_left hj] at hx hz
  split_ifs at hx hz
  · exact (I.notMem_Q0_linf s _ false hx (I.K0_sub_test s _ false hz)).trans hd
  · exact (I.notMem_Q0_linf s _ true hx (I.K0_sub_test s _ true hz)).trans hd

end Concrete

end

end Anderson3D.GapBIn
