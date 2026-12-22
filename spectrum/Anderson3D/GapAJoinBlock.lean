import Anderson3D.GapTransBlk
import Anderson3D.GapAPreStep
import Anderson3D.GapAPassLaw
import Anderson3D.GapACondLBase

/-!
# Join, form records 3: the deleted block of the form is invertible at a good prefix

`GapTrans.blk_of_state` proves that the block of the graph Laplacian on the deleted ports is
invertible from bounds of one state. Here these bounds are derived from the prestate conditions
(`TilePrestateCondP`, `TilePrestateCondKI`), with constants that depend only on the scale parameters,
`C_pre`, `A_pass` and the bound of the cascade cap, and the deleted ports of the steps are shown to be
admissible (`DelP`).
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapTrans
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass
open AndersonTools

noncomputable section

lemma exp_neg_le_sq {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  nlinarith

/-- A power of the clock beats a constant. -/
lemma exists_small_pow (A : ℝ) {a ε : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → A * t ^ a ≤ ε := by
  refine ⟨(ε / (A + 1)) ^ (1 / a), Real.rpow_pos_of_pos (by positivity) _, fun t ht h => ?_⟩
  have h1 := Real.rpow_le_rpow ht.le h ha.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hA
  refine h2.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **Row tail.** With the decay of the prestate conditions, the squared row outside the buffer is at
most a constant times the clock. -/
lemma tail_le {L : ℕ} [NeZero L] {C t : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 8 * C * t ≤ 1) (G : Torus3D L → ℂ) (x : Torus3D L) (S : Finset (Torus3D L))
    (hfar : ∀ y ∈ S, (1 / 2 : ℝ) * t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist L x y : ℝ))
    (hG : ∀ y ∈ S, ‖G y‖ ≤ (C / t) * Real.exp (-(t / C) *
      max 0 ((ResetGeom.torusL1Dist L x y : ℝ) / 2 - C * t ^ (-1.03 : ℝ)))) :
    ∑ y ∈ S, ‖G y‖ ^ 2 ≤ 1024 * C ^ 5 * (49 * C) ^ 3 * t := by
  have hC0 : 0 < C := by linarith
  have h5 : t ^ (-5 : ℝ) = (t ^ 5)⁻¹ := by
    rw [Real.rpow_neg ht.le]; congr 1; exact_mod_cast Real.rpow_natCast t 5
  have h103 : t ^ (-1.03 : ℝ) ≤ (t ^ 2)⁻¹ := by
    have := Real.rpow_le_rpow_of_exponent_ge ht ht1 (show (-2 : ℝ) ≤ -1.03 by norm_num)
    refine this.trans (le_of_eq ?_)
    rw [Real.rpow_neg ht.le]; congr 1; exact_mod_cast Real.rpow_natCast t 2
  set c : ℝ := t / (4 * C) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; linarith
  set E : ℝ := Real.exp (-(c * (1 / 2 * (t ^ 5)⁻¹))) with hE
  have hterm : ∀ y ∈ S, ‖G y‖ ^ 2 ≤ (C / t) ^ 2 * E * Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ))) := by
    intro y hy
    set d : ℝ := (ResetGeom.torusL1Dist L x y : ℝ) with hd
    have hdf := hfar y hy
    rw [h5] at hdf
    have hbig : 4 * (C * t ^ (-1.03 : ℝ)) ≤ d := by
      have e1 : 4 * (C * t ^ (-1.03 : ℝ)) ≤ 4 * (C * (t ^ 2)⁻¹) := by gcongr
      have e2 : 4 * (C * (t ^ 2)⁻¹) ≤ 1 / 2 * (t ^ 5)⁻¹ := by
        have h3 : (t ^ 2)⁻¹ = t ^ 3 * (t ^ 5)⁻¹ := by field_simp
        have h4 : 8 * C * t ^ 3 ≤ 1 := by
          have : t ^ 3 ≤ t := by nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left ht1 ht.le]
          nlinarith
        rw [h3]
        have h6 : 0 < (t ^ 5)⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h4 h6.le]
      linarith
    have hm : d / 4 ≤ max 0 (d / 2 - C * t ^ (-1.03 : ℝ)) := le_max_of_le_right (by linarith)
    have h1 := hG y hy
    have h2 : ‖G y‖ ≤ (C / t) * Real.exp (-(t / C) * (d / 4)) := by
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      have h7 : 0 < t / C := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hm h7.le]
    calc ‖G y‖ ^ 2 ≤ ((C / t) * Real.exp (-(t / C) * (d / 4))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = (C / t) ^ 2 * Real.exp (-(c * d) + -(c * d)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; rw [hc]; push_cast; field_simp; ring
      _ = (C / t) ^ 2 * (Real.exp (-(c * d)) * Real.exp (-(c * d))) := by rw [Real.exp_add]
      _ ≤ (C / t) ^ 2 * (E * Real.exp (-(c * d))) := by
          have h8 : Real.exp (-(c * d)) ≤ E :=
            Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hdf hc0.le))
          gcongr
      _ = _ := by ring
  have hsum := ResetGeom.tail_sum_exp_neg_torusL1Dist_le x hc0 0
  have hsum' : ∑ y ∈ S, Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ))) ≤
      (1 + 12 / c) ^ 3 / (1 - Real.exp (-(c / 2))) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun y _ => ?_) fun _ _ _ => (Real.exp_pos _).le).trans
      (hsum.trans (by simp))
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_le _⟩
  have hden : c / 4 ≤ 1 - Real.exp (-(c / 2)) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := c / 2) (by positivity)
    have h2 : Real.exp (-(c / 2)) ≤ 1 / (1 + c / 2) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (c / 2)])
    have h3 : 1 / (1 + c / 2) ≤ 1 - c / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hsum2 : (1 + 12 / c) ^ 3 / (1 - Real.exp (-(c / 2))) ≤ 16 * C * (49 * C) ^ 3 / t ^ 4 := by
    have h1 : 1 + 12 / c ≤ 49 * C / t := by
      have : 12 / c = 48 * C / t := by rw [hc]; field_simp; ring
      rw [this, show 49 * C / t = 48 * C / t + C / t by ring]
      have : 1 ≤ C / t := by rw [le_div_iff₀ ht]; linarith
      linarith
    calc _ ≤ (49 * C / t) ^ 3 / (c / 4) := by gcongr
      _ = _ := by rw [hc]; field_simp; ring
  have hE2 : E ≤ 128 * C ^ 2 * t ^ 8 := by
    refine (exp_neg_le_sq (y := c * (1 / 2 * (t ^ 5)⁻¹)) (by positivity)).trans (le_of_eq ?_)
    rw [hc]; field_simp; ring
  calc _ ≤ ∑ y ∈ S, (C / t) ^ 2 * E * Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (C / t) ^ 2 * E * ∑ y ∈ S, Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C / t) ^ 2 * (128 * C ^ 2 * t ^ 8) * (16 * C * (49 * C) ^ 3 / t ^ 4) := by
        have := hsum'.trans hsum2
        gcongr
    _ = 2048 * C ^ 5 * (49 * C) ^ 3 * t ^ 2 := by field_simp; ring
    _ ≤ _ := by
        have h1 : t ^ 2 ≤ 1 / 2 * t := by nlinarith
        have h2 : 0 ≤ C ^ 5 * (49 * C) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]

section Prestate

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {st : TileExecState P H T} {A_pass C_pre : ℝ}

/-- The facts of a prestate that the block needs. -/
structure PreFacts (T : TileConfig P H s l) (A_pass C_pre : ℝ) (st : TileExecState P H T) : Prop where
  C_ge : 1 ≤ C_pre
  HG : tilePhysOp T st * st.fullG = 1
  sqA : ∀ i ∈ st.curSt.activeSet, st.sqrtA i * st.sqrtA i = tileSiteA T st i
  mass : ∀ i ∈ st.curSt.activeSet, P.q ≤ st.portMass i ∧ st.portMass i ≤ 1
  r : ∀ i ∈ st.curSt.activeSet, P.c_r ≤ (st.curSt.site i).rExact.im ∧ ‖(st.curSt.site i).rExact‖ ≤ P.C_r
  A : ∀ i ∈ st.curSt.activeSet, P.c_A ≤ ‖tileSiteA T st i‖ ∧ ‖tileSiteA T st i‖ ≤ P.C_A
  U : ∀ i ∈ st.curSt.activeSet, ‖tileDiagU T st i‖ ≤ C_pre * T.t ^ Freedman.aStarPar
  pass : ∀ i ∈ T.K_0, i ∈ st.curSt.activeSet → ∀ j ∈ T.K_0, j ∈ st.curSt.activeSet →
    ‖st.fullG i j‖ ≤ 2 * A_pass
  dec : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    ‖st.fullG i j‖ ≤ (C_pre / T.t) *
      Real.exp (-(T.t / C_pre) * max 0 ((ResetGeom.torusL1Dist H.L i j : ℝ) / 2 - C_pre * T.t ^ (-1.03 : ℝ)))
  buf : ∀ x ∈ T.Q_tile, ∀ y : Torus3D H.L, y ∉ T.Q_0 → T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L x y : ℝ)

lemma preFacts_of_condP (h : TilePrestateCondP P H T A_pass C_pre st) : PreFacts T A_pass C_pre st where
  C_ge := h.hC_ge1
  HG := h.hHG
  sqA := h.hsqA
  mass := h.hpm_act
  r := h.hr_bounds
  A := h.hA_bounds
  U := h.hU_cap
  pass := fun i hi _ j hj _ => h.hG_pass_unw i hi j hj
  dec := h.hG_exp
  buf := h.hQ0_buffer

lemma preFacts_of_condKI {K : Finset (Torus3D H.L)} (h : TilePrestateCondKI P H T K A_pass C_pre st) :
    PreFacts T A_pass C_pre st where
  C_ge := h.hC_ge1
  HG := h.hHG
  sqA := h.hsqA
  mass := h.hpm_act
  r := h.hr_bounds
  A := h.hA_bounds
  U := h.hU_cap
  pass := fun i hi hia j hj hja => h.hG_pass_unw i (h.mem_pass hi hia) j (h.mem_pass hj hja)
  dec := h.hG_exp
  buf := h.hQ0_buffer

/-- Constant of the row tail. -/
def tailC (C : ℝ) : ℝ := 1024 * C ^ 5 * (49 * C) ^ 3

lemma linf_three (L : ℕ) [NeZero L] (x z : Torus3D L) :
    ResetGeom.torusL1Dist L x z ≤ 3 * ResetGeom.torusLinfDist L x z := by
  unfold ResetGeom.torusL1Dist ResetGeom.torusLinfDist
  simp only [Fin.sum_univ_three]
  omega

lemma R0_le (T : TileConfig P H s l) (ht1 : T.t ≤ 1) : (T.R0 : ℝ) ≤ 2 * T.t ^ (-Freedman.uPar) := by
  have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos T.t_pos ht1
    (show -Freedman.uPar ≤ 0 by unfold Freedman.uPar; norm_num)
  have := Nat.ceil_lt_add_one (Real.rpow_nonneg T.t_pos.le (-Freedman.uPar))
  unfold TileConfig.R0; linarith

/-- **The state facts of `blk_of_state` at a prestate.** -/
theorem stF_of_preFacts (h : PreFacts T A_pass C_pre st) (hC : 8 * C_pre * T.t ≤ 1)
    (hcas : 12 * ((T.B_cap : ℝ) + 1) * T.t ^ (5 - Freedman.uPar) ≤ 1) :
    StF T (C_pre * T.t ^ Freedman.aStarPar) (2 * A_pass) (tailC C_pre * T.t) st := by
  have ht := T.t_pos
  have hC1 := h.C_ge
  have ht1 : T.t ≤ 1 := by nlinarith
  refine ⟨fun i hi => (h.r i hi).1, fun i hi => (h.r i hi).2, fun i hi => (h.A i hi).1,
    fun i hi => (h.A i hi).2, fun i hi => (h.mass i hi).1, fun i hi => (h.mass i hi).2,
    fun i _ hi => h.sqA i hi, h.HG, fun i _ hi => h.U i hi,
    fun i hi hia j hj hja => h.pass i (casR_K0 hi) hia j (casR_K0 hj) hja, fun i hi hia => ?_⟩
  refine tail_le hC1 ht ht1 hC (fun j => st.fullG i j) i _ (fun y hy => ?_) fun y hy =>
    h.dec i hia y (Finset.mem_sdiff.1 hy).1
  obtain ⟨x, hx, hd⟩ := mem_casR.1 hi
  have h1 := h.buf x (List.mem_toFinset.2 hx) y (Finset.mem_sdiff.1 hy).2
  have h2 : (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ ResetGeom.torusL1Dist H.L x i + ResetGeom.torusL1Dist H.L i y := by
    exact_mod_cast ResetGeom.torusL1Dist_triangle H.L x i y
  have h3 : (ResetGeom.torusL1Dist H.L x i : ℝ) ≤ 3 * (((T.B_cap : ℝ) + 1) * T.R0) := by
    exact_mod_cast (linf_three H.L x i).trans (Nat.mul_le_mul_left 3 hd)
  have h4 : ((T.B_cap : ℝ) + 1) * T.R0 ≤ ((T.B_cap : ℝ) + 1) * (2 * T.t ^ (-Freedman.uPar)) :=
    mul_le_mul_of_nonneg_left (R0_le T ht1) (by positivity)
  have h5 : 6 * ((T.B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar) ≤ 1 / 2 * T.t ^ (-5 : ℝ) := by
    have h6 := mul_le_mul_of_nonneg_right hcas (Real.rpow_nonneg ht.le (-5 : ℝ))
    have h7 : T.t ^ (5 - Freedman.uPar) * T.t ^ (-5 : ℝ) = T.t ^ (-Freedman.uPar) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [mul_assoc, h7] at h6
    linarith
  linarith

/-- Number of cascade sites. -/
def casN (T : TileConfig P H s l) : ℝ := (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ)

lemma casN_le (T : TileConfig P H s l) (ht1 : T.t ≤ 1) {B_cap : ℕ} (hB : T.B_cap ≤ B_cap) :
    casN T * T.t ≤ 216 * ((B_cap : ℝ) + 1) ^ 3 * T.t ^ (1 / 2 : ℝ) := by
  have ht := T.t_pos
  have h0 : (1 : ℝ) ≤ T.R0 := by exact_mod_cast T.R0_pos
  have hB' : (T.B_cap : ℝ) + 1 ≤ (B_cap : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hB 1
  have hb0 : (0 : ℝ) ≤ T.B_cap := Nat.cast_nonneg _
  have h1 : (2 * (((T.B_cap : ℝ) + 1) * T.R0) + 1) ≤ 6 * ((B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar) := by
    have h2 := R0_le T ht1
    have h3 : 1 ≤ ((T.B_cap : ℝ) + 1) * T.R0 := by nlinarith
    have h4 : ((T.B_cap : ℝ) + 1) * T.R0 ≤ ((B_cap : ℝ) + 1) * (2 * T.t ^ (-Freedman.uPar)) :=
      mul_le_mul hB' h2 (by linarith) (by positivity)
    linarith
  have h5 := pow_le_pow_left₀ (by positivity) h1 3
  have h6 : (T.t ^ (-Freedman.uPar)) ^ 3 * T.t ≤ T.t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    nth_rw 2 [← Real.rpow_one T.t]
    rw [← Real.rpow_add ht]
    refine Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_
    unfold Freedman.uPar; norm_num
  unfold casN
  push_cast
  calc _ ≤ (6 * ((B_cap : ℝ) + 1) * T.t ^ (-Freedman.uPar)) ^ 3 * T.t :=
        mul_le_mul_of_nonneg_right h5 ht.le
    _ = 216 * ((B_cap : ℝ) + 1) ^ 3 * ((T.t ^ (-Freedman.uPar)) ^ 3 * T.t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- **The deleted block at a good prefix.** `X` and `t₀` depend only on the scale parameters, `C_pre`,
`A_pass` and the bound of the cascade cap. -/
theorem blk_of_prestate (P : ScaleParams) (A_pass C_pre : ℝ) (B_cap : ℕ) :
    ∃ X t₀ : ℝ, 2 ≤ X ∧ 0 < t₀ ∧ ∀ (H : HorizonConfig P) (s l : ℕ) (T : TileConfig P H s l)
      (st : TileExecState P H T), T.B_cap ≤ B_cap → T.t ≤ t₀ → PreFacts T A_pass C_pre st →
      ∀ V : Finset (PortIdx T), DelP T st V → BlkOK T X st V := by
  have hcA := P.hcA_pos
  have hcr := P.hcr_pos
  have hCA : 0 < P.C_A := hcA.trans_le P.hcA_le
  have hCr : 0 < P.C_r := hcr.trans_le P.hcr_le
  have hq : 0 < P.q := by linarith [P.hq_lo]
  have hw := P.hw_pos
  set κ : ℝ := P.c_r / P.C_A ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set X : ℝ := 2 + 4 / κ + P.q⁻¹ + P.w⁻¹ + P.c_r⁻¹ with hX
  have i1 : 0 < 4 / κ := by positivity
  have i2 : 0 < P.q⁻¹ := inv_pos.2 hq
  have i3 : 0 < P.w⁻¹ := inv_pos.2 hw
  have i4 : 0 < P.c_r⁻¹ := inv_pos.2 hcr
  have hX2 : 2 ≤ X := by linarith
  have inv_le : ∀ {a : ℝ}, 0 < a → a⁻¹ ≤ X → X⁻¹ ≤ a := fun {a} ha h => by
    have := inv_anti₀ (inv_pos.2 ha) h
    rwa [inv_inv] at this
  set C : ℝ := max C_pre 1 with hC
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  set g : ℝ := 2 * A_pass with hg
  set B3 : ℝ := 216 * ((B_cap : ℝ) + 1) ^ 3 with hB3
  have hB30 : 0 ≤ B3 := by positivity
  obtain ⟨t1, p1, q1⟩ := exists_small_pow (8 * C) (a := 1) (ε := 1) (by positivity) one_pos one_pos
  obtain ⟨t2, p2, q2⟩ := exists_small_pow (12 * ((B_cap : ℝ) + 1)) (a := 5 - Freedman.uPar) (ε := 1)
    (by positivity) (by unfold Freedman.uPar; norm_num) one_pos
  obtain ⟨t3, p3, q3⟩ := exists_small_pow (C / P.c_A) (a := Freedman.aStarPar) (ε := κ / 4)
    (by positivity) (by unfold Freedman.aStarPar Freedman.sPar; norm_num) (by positivity)
  obtain ⟨t4, p4, q4⟩ := exists_small_pow (P.C_r * tailC C) (a := 1) (ε := κ / 4)
    (by unfold tailC; positivity) one_pos (by positivity)
  obtain ⟨t5, p5, q5⟩ := exists_small_pow (B3 * (P.C_r * g ^ 2)) (a := 1 / 2) (ε := κ / 4)
    (by positivity) (by norm_num) (by positivity)
  obtain ⟨t6, p6, q6⟩ := exists_small_pow (4 * (B3 * (P.C_A * g + P.C_r) ^ 2)) (a := 1 / 2) (ε := 1)
    (by positivity) (by norm_num) one_pos
  refine ⟨X, min t1 (min t2 (min t3 (min t4 (min t5 t6)))), hX2, by positivity, ?_⟩
  intro H s l T st hB ht h V hV
  simp only [le_min_iff] at ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
  have t0 := T.t_pos
  have eC : C = C_pre := max_eq_left h.C_ge
  have r1 := q1 _ t0 h1
  have r2 := q2 _ t0 h2
  have r3 := q3 _ t0 h3
  have r4 := q4 _ t0 h4
  have r5 := q5 _ t0 h5
  have r6 := q6 _ t0 h6
  rw [Real.rpow_one] at r1 r4
  rw [eC] at r1 r3 r4
  have hC1 := h.C_ge
  have ht1 : T.t ≤ 1 := by nlinarith
  have hcas : 12 * ((T.B_cap : ℝ) + 1) * T.t ^ (5 - Freedman.uPar) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg t0.le _)) r2
    have : (T.B_cap : ℝ) ≤ B_cap := by exact_mod_cast hB
    linarith
  have hF := stF_of_preFacts h r1 hcas
  have hN := casN_le T ht1 hB
  have hL3 : 3 ≤ H.L := le_trans (by norm_num) H.hL_ge8
  refine blk_of_state (N := casN T) hX2 hF hL3 (inv_le hq (by linarith)) (inv_le hw (by linarith))
    (inv_le hcr (by linarith)) ⟨le_rfl, ?_, ?_⟩ hV
  · have e1 : X⁻¹ ≤ κ / 4 := inv_le (by positivity) (by rw [inv_div]; linarith)
    have e2 : C_pre * T.t ^ Freedman.aStarPar / P.c_A ≤ κ / 4 := by
      refine le_trans (le_of_eq ?_) r3; ring
    have e3 : casN T * (T.t * P.C_r * g ^ 2) ≤ κ / 4 := by
      have := mul_le_mul_of_nonneg_right hN (show 0 ≤ P.C_r * g ^ 2 by positivity)
      linarith
    have e4 : P.C_r * (tailC C_pre * T.t) ≤ κ / 4 := by linarith
    linarith
  · have := mul_le_mul_of_nonneg_right hN (sq_nonneg (P.C_A * g + P.C_r))
    linarith

/-! ### The deleted ports of the steps -/

/-- The coin port of a slot. -/
lemma delP_bit (hrem : ∀ i ∈ st.remSlots, i ∈ T.slotList) {x : Torus3D H.L} (hx : x ∈ st.remSlots)
    (hk : (st.curSt.site x).kind ≠ .terminal) : DelP T st (bitPorts T x) := by
  refine ⟨{x}, fun z hz => ?_, fun p hp => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 hz]; exact ⟨hk, slot_casR (hrem x hx)⟩
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨Finset.mem_singleton.2 h1, ?_⟩
    have ha : x ∈ st.curSt.activeSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
    unfold tilePortMass2
    simp only [h1, ha, hx, ↓reduceIte, h2]
    exact P.hw_pos
  · rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

/-- The ports of a cascade. -/
lemma delP_casc (hrem : ∀ i ∈ st.remSlots, i ∈ T.slotList) {x : Torus3D H.L} (hx : x ∈ st.remSlots)
    (hk : (st.curSt.site x).kind ≠ .terminal) (fin : Torus3D H.L → Bool) :
    DelP T st (cascPorts st (casc st x fin).queried) := by
  have hB : 1 ≤ T.B_cap := le_trans (by norm_num) T.hB_ge
  have hI := bfsCascade_invariants T.B_cap T.R0 hB (st.curSt.activeSet \ st.curSt.pendingSet)
    st.savedSign fin x
  have ha : x ∈ st.curSt.activeSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
  refine ⟨(casc st x fin).queried, fun z hz => ⟨?_, ?_⟩, fun p hp => (Finset.mem_filter.1 hp).2, hI.2.2.2.2⟩
  · exact (Finset.mem_filter.1 (casc_sub_active st x fin ha hz)).2
  · exact mem_casR.2 ⟨x, hrem x hx, hI.2.1 z hz⟩

end Prestate

end

end Anderson3D.GapAJoin
