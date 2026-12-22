import Anderson3D.GapBIn36
import Anderson3D.GapBIn29

/-!
# Part B: the far part of the energy records for the concrete schedule, below one clock

* `cfg_box_diam`: the diameter of the boxes of a tile, a function `farD` of the clock.
* `exists_farTot_small`: the total of the far terms is below any multiple of `formClk` for a small clock.
  The threshold is a function of the row constants.
* `exists_far_sched`: the sum over any list of tiles without repetitions, first trials or retries.
* `exists_far_sweep`: the same along the order of the sweep, for every initial segment of it.
* `trial_far_cfg`: the far part of one trial of a configuration of the schedule.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapAJoin Filter
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools TrialUpdates
open scoped Topology

noncomputable section

/-! ## 1. Smallness -/

/-- Diameter of the boxes of a tile as a function of the cascade cap and the clock. -/
def farD (B : ℕ) (t : ℝ) : ℕ := Nat.ceil (3 * ((4 * (B : ℝ) + 21) * t ^ (-6 : ℝ)))

lemma Zsum_half {ν : ℝ} (hν : 0 < ν) : Zsum (ν / 2) ≤ 16 * Zsum ν := by
  set y := Real.exp (-(ν / 2 / 2)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e1 : Real.exp (-(ν / 2)) = y * y := by rw [hy, ← Real.exp_add]; congr 1; ring
  have h1 : 1 / (1 - y) ≤ 2 * (1 / (1 - y * y)) := by
    have h3 : 0 < 1 - y := by linarith
    have h4 : 0 < 1 - y * y := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ h3 h4]; nlinarith
  have h2 : (1 + 12 / (ν / 2)) ^ 3 ≤ 8 * (1 + 12 / ν) ^ 3 := by
    have h3 : 12 / (ν / 2) = 2 * (12 / ν) := by field_simp
    have h4 : 0 < 12 / ν := by positivity
    calc _ ≤ (2 * (1 + 12 / ν)) ^ 3 := pow_le_pow_left₀ (by positivity) (by rw [h3]; linarith) 3
      _ = _ := by ring
  unfold Zsum
  rw [e1, div_eq_mul_one_div, div_eq_mul_one_div ((1 + 12 / ν) ^ 3)]
  have h5 : 0 ≤ 1 / (1 - y) := by have : 0 < 1 - y := by linarith
                                  positivity
  calc _ ≤ 8 * (1 + 12 / ν) ^ 3 * (2 * (1 / (1 - y * y))) := mul_le_mul h2 h1 h5 (by positivity)
    _ = _ := by ring

/-- Prefactor of `farTot`. -/
def farG (C μ Nk : ℝ) (M_ov D : ℕ) : ℝ :=
  Nk * (C * (4 * (2 * (Nk * Zsum μ)) ^ 2 + 4 * (2 * (Nk * Zsum μ))) *
    (farA1 μ Nk M_ov + farA2 μ Nk M_ov D))

lemma farTot_eq (C μ R Nk : ℝ) (M_ov D : ℕ) :
    farTot C μ R Nk M_ov D = farG C μ Nk M_ov D * Real.exp (-(μ * R)) := by
  unfold farTot farStepC farG; ring

lemma expG_farD (B : ℕ) : ExpG fun t => (farD B t : ℝ) := by
  have h1 := (ExpG.const (c := 3 * (4 * (B : ℝ) + 21)) (by positivity)).mul
    (ExpG.rpow_neg (by norm_num : (0 : ℝ) ≤ 6))
  refine (h1.add (ExpG.const (c := 1) zero_le_one)).mono fun t => ⟨Nat.cast_nonneg _, ?_⟩
  have ht : (0 : ℝ) < t := t.2.1
  have h2 : 0 ≤ 3 * ((4 * (B : ℝ) + 21) * (t : ℝ) ^ (-6 : ℝ)) := by
    have := Real.rpow_nonneg ht.le (-6 : ℝ)
    positivity
  have h3 := (Nat.ceil_lt_add_one h2).le
  unfold farD
  linarith

/-- The prefactor of the total grows at most exponentially in `1 / t`. -/
lemma expG_farG (p : RowPar) (B : ℕ) (A_pass : ℝ) (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) {Pm : ℝ}
    (hPm : 0 ≤ Pm) :
    ExpG fun t => farG (wtC (farK (rowK p t) A_pass hA ρ₁ hρ).κ Pm) (rowK p t).ν (rowK p t).N 4096
      (farD B t) := by
  have h1 := ExpG.const (c := 1) zero_le_one
  have h2 := ExpG.const (c := 2) zero_le_two
  have h4 := ExpG.const (c := 4) (by norm_num)
  have h5 := ExpG.const (c := 5) (by norm_num)
  have hM := ExpG.const (c := ((4096 : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hg := expG_g p
  have hZ := expG_Z p
  have hD := expG_farD B
  have hZ' : ExpG fun t => Zsum ((rowK p t).c / 48) := by
    refine hZ.mono fun t => ?_
    have hν := (rowK p t).ν_pos
    have e : (rowK p t).c / 48 = 2 * (rowK p t).ν := by
      change (rowK p t).c / 48 = 2 * ((rowK p t).c / 96); ring
    rw [e]
    exact ⟨(Zsum_pos (by linarith)).le, Zsum_double hν⟩
  have hZh : ExpG fun t => Zsum ((rowK p t).ν / 2) :=
    ((ExpG.const (c := 16) (by norm_num)).mul hZ).mono fun t =>
      ⟨(Zsum_pos (half_pos (rowK p t).ν_pos)).le, Zsum_half (rowK p t).ν_pos⟩
  have hinv : ExpG fun t => 1 / ((rowK p t).ν / 4) :=
    (h4.mul (expG_invν p)).mono fun t => by
      have hν := (rowK p t).ν_pos
      exact ⟨by positivity, le_of_eq (by field_simp)⟩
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
  have hC : ExpG fun t => wtC (farK (rowK p t) A_pass hA ρ₁ hρ).κ Pm :=
    (h5.mul (hκ.pow 2)).mul ((ExpG.const hPm).pow 2)
  have hw : ExpG fun t => 2 * ((rowK p t).N * Zsum (rowK p t).ν) := h2.mul (hN.mul hZ)
  have hE : ExpG fun t => expB (rowK p t).ν := ((h1.add hinv).pow 2).mul hZh
  have hB : ExpG fun t => ballB (farD B t) := (((h2.mul hD).add h1).pow 3).mul (hD.pow 2)
  have hA1 : ExpG fun t => farA1 (rowK p t).ν (rowK p t).N 4096 :=
    (h2.mul hN).mul ((hM.mul hZ).add hM)
  have hA2 : ExpG fun t => farA2 (rowK p t).ν (rowK p t).N 4096 (farD B t) :=
    h4.mul ((hM.mul hB).add ((h2.mul (hN.mul (hM.mul hE))).add (h2.mul (hZ.mul (hM.mul hB)))))
  exact hN.mul ((hC.mul ((h4.mul (hw.pow 2)).add (h4.mul hw))).mul (hA1.add hA2))

/-- **The total of the far terms is small for a small clock**, with the threshold a function of the
constants. -/
theorem exists_farTot_small (p : RowPar) (B : ℕ) (A_pass : ℝ) (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1)
    {Pm : ℝ} (hPm : 0 ≤ Pm) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ →
      farTot (wtC (farK (rowK p t) A_pass hA ρ₁ hρ).κ Pm) (rowK p t).ν ((t : ℝ) ^ (-6 : ℝ))
        (rowK p t).N 4096 (farD B t) ≤ C₁ * formClk t := by
  have hc0 := p.c₀_pos
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk,
      farTot (wtC (farK (rowK p ⟨t, h⟩) A_pass hA ρ₁ hρ).κ Pm) (rowK p ⟨t, h⟩).ν (t ^ (-6 : ℝ))
        (rowK p ⟨t, h⟩).N 4096 (farD B t) ≤ C₁ * formClk t := by
    filter_upwards [(expG_farG p B A_pass hA ρ₁ hρ hPm).tail (c := p.c₀ / 96) (by positivity)
      (1 + Freedman.aStarPar / 2), Ioo_mem_nhdsGT hC₁] with t e1 e2 h
    have ht : 0 < t := h.1
    have f1 := e1 h
    rw [Real.rpow_add ht, Real.rpow_one] at f1
    set K := rowK p ⟨t, h⟩ with hK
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
    have hG : 0 ≤ farG (wtC (farK K A_pass hA ρ₁ hρ).κ Pm) K.ν K.N 4096 (farD B t) := by
      have h1 := farA1_nn K.ν_pos K.hN 4096
      have h2 := farA2_nn K.ν_pos K.hN 4096 (farD B t)
      have h3 := wtC_nn (farK K A_pass hA ρ₁ hρ).κ Pm
      have h4 := K.Z_pos
      have h5 := K.hN
      unfold farG; positivity
    rw [farTot_eq]
    refine ((mul_le_mul_of_nonneg_left hexp hG).trans f1).trans ?_
    exact mul_le_mul_of_nonneg_right e2.2.le (formClk_pos ht).le
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  exact ⟨t₀, ht₀, fun t ht => hsub ⟨t.2.1, ht⟩ t.2⟩

/-! ## 2. The boxes of the schedule -/

section Sched

variable {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H) (s : Fin H.m)

/-- **Diameter of the boxes of a tile.** -/
theorem cfg_box_diam (k : Fin (I.grid s).nT) (aux : Bool) {z x : Torus3D H.L}
    (hz : z ∈ (I.cfg s k aux).K_0) (hx : x ∈ (I.cfg s k aux).Q_0) :
    dR z x ≤ farD I.B (H.clock s.val) := by
  have hz' : z ∈ (I.cfg s k aux).Q_0 :=
    (I.cfg s k aux).htest_sub_Q0 (I.K0_sub_test s k aux hz)
  have h1 : ResetGeom.torusLinfDist H.L z x ≤
      2 * side H s.val + 2 * (testR H s.val I.B + side H s.val) := (I.grid s).enl_diam hz' hx
  have h2 := diam_real_le H s.val I.B (r := testR H s.val I.B + side H s.val) le_rfl
  have h3 : (ResetGeom.torusLinfDist H.L z x : ℝ) ≤
      ((2 * (2 * side H s.val + (testR H s.val I.B + side H s.val)) + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1.trans (by omega)
  have h4 : dR z x ≤ 3 * (ResetGeom.torusLinfDist H.L z x : ℝ) := by
    unfold dR; exact_mod_cast Multiscale.torusL1Dist_le_three_mul_linf H.L z x
  refine (h4.trans (mul_le_mul_of_nonneg_left (h3.trans h2) (by norm_num))).trans ?_
  exact Nat.le_ceil _

/-- Clock product of the stage records. -/
lemma clk_prod : 0 < H.clock 0 * H.clock s.val ∧ H.clock 0 * H.clock s.val ≤ 1 :=
  ⟨mul_pos (H.clock_pos _) (H.clock_pos _),
    (mul_le_of_le_one_left (H.clock_pos _).le (H.clock_le_one _)).trans (H.clock_le_one _)⟩

variable {A₀ : Finset (Torus3D H.L)}

/-- Sum of the far terms over a list of tiles without repetitions; `farTot` is explicit. -/
theorem far_sched_sum (ht : H.clock s.val ≤ schedTstar I.B) (p : RowPar) (hCT : p.CT = schedC I.B)
    {C : ℝ} (hC : 0 ≤ C) (R : ℝ) {N : ℕ} {e : ℕ → Fin (I.grid s).nT}
    (he : Set.InjOn e (Finset.range N : Set ℕ)) (aux : ℕ → Bool)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) :
    ∑ a ∈ Finset.range N, farT C (rowK p (clkOf H s.val)).ν R (rowK p (clkOf H s.val)).N
        (I.cfg s (e a) (aux a)).K_0 (I.cfg s (e a) (aux a)).Q_0 f v ≤
      farTot C (rowK p (clkOf H s.val)).ν R (rowK p (clkOf H s.val)).N 4096 (farD I.B (H.clock s.val)) *
        splitE portSiteOf (H.clock 0 * H.clock s.val) Finset.univ Finset.univ f v := by
  classical
  refine far_tiles_sum hC (rowK p (clkOf H s.val)).ν_pos (rowK p (clkOf H s.val)).hN (clk_prod s).1
    (clk_prod s).2 (fun a _ => (I.K0_sub_test s _ _).trans (I.cfg s _ _).htest_sub_Q0) (fun a _ => ?_)
    (fun x => ?_) (fun a _ z hz x hx => cfg_box_diam I s _ _ hz hx) f v
  · have h1 := (I.cfg s (e a) (aux a)).hK0_card
    change _ ≤ p.CT * H.clock s.val ^ (-40 : ℝ)
    rw [hCT]; exact h1
  · rw [← schedNc_eq]
    refine le_trans ?_ (I.nbhd_overlap (s := s) ht le_rfl x)
    refine Finset.card_le_card_of_injOn e (fun a ha => ?_) (he.mono fun a ha => ?_)
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2⟩)
    · exact Finset.mem_coe.2 (Finset.mem_filter.1 ha).1

end Sched

/-- **Far part of the records of any list of tiles, below one clock chosen before the horizon.** The
threshold depends on the row constants `p`, the cascade cap `B₀`, `A_pass`, `ρ₁`, `Pm` and `C₁`. The last
tile may be one whose trial is not finished; `aux` chooses first trials or retries. -/
theorem exists_far_sched (p : RowPar) (B₀ : ℕ) (hCT : p.CT = schedC B₀) (A_pass : ℝ) (hA : 0 ≤ A_pass)
    (ρ₁ : ℝ) (hρ : ρ₁ < 1) {Pm : ℝ} (hPm : 0 ≤ Pm) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (I : SchedInp P H) (s : Fin H.m),
      I.B = B₀ → H.clock s.val ≤ t₀ →
      ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ C₁ * formClk (H.clock s.val) ∧
        ∀ (N : ℕ) (e : ℕ → Fin (I.grid s).nT), Set.InjOn e (Finset.range N : Set ℕ) →
        ∀ (aux : ℕ → Bool) (A₀ : Finset (Torus3D H.L)) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ)
          (v : Torus3D H.L → ℂ),
        ∑ a ∈ Finset.range N, farT (wtC (farK (rowK p (clkOf H s.val)) A_pass hA ρ₁ hρ).κ Pm)
            (rowK p (clkOf H s.val)).ν (H.clock s.val ^ (-6 : ℝ)) (rowK p (clkOf H s.val)).N
            (I.cfg s (e a) (aux a)).K_0 (I.cfg s (e a) (aux a)).Q_0 f v ≤
          δ * splitE portSiteOf (H.clock 0 * H.clock s.val) Finset.univ Finset.univ f v := by
  obtain ⟨t₁, h1, h⟩ := exists_farTot_small p B₀ A_pass hA ρ₁ hρ hPm hC₁
  refine ⟨min t₁ (schedTstar B₀), lt_min h1 (schedTstar_pos B₀), ?_⟩
  intro P H I s hB hs
  subst hB
  exact ⟨_, farTot_nn (wtC_nn _ _) (rowK p (clkOf H s.val)).ν_pos (rowK p (clkOf H s.val)).hN _ _,
    h (clkOf H s.val) (hs.trans (min_le_left _ _)), fun N e he aux A₀ f v =>
      far_sched_sum I s (hs.trans (min_le_right _ _)) p hCT (wtC_nn _ _) _ he aux f v⟩

/-! ## 3. Along the sweep -/

section Concrete

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)

/-- The boxes at a position do not depend on the decision. -/
lemma sched_runK0_eq (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) (aux : Bool) :
    runK0 (sched F A_pass signOf s) d j = (I.cfg s (sched F A_pass signOf s).order[j] aux).K_0 := by
  unfold runK0; rw [dite_eq_left hj]; split_ifs <;> rfl

lemma sched_runQ0_eq (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) (aux : Bool) :
    runQ0 (sched F A_pass signOf s) d j = (I.cfg s (sched F A_pass signOf s).order[j] aux).Q_0 := by
  unfold runQ0; rw [dite_eq_left hj]; split_ifs <;> rfl

/-- A list which reads the first `N` positions of the sweep has no repetitions. -/
lemma sched_order_injOn {N : ℕ} {e : ℕ → Fin (I.grid s).nT}
    (hN : N ≤ (sched F A_pass signOf s).order.length)
    (he : ∀ a (ha : a < N), e a = (sched F A_pass signOf s).order[a]) :
    Set.InjOn e (Finset.range N : Set ℕ) := fun a ha b hb hab => by
  have ha' : a < N := by simpa using ha
  have hb' : b < N := by simpa using hb
  rw [he a ha', he b hb'] at hab
  exact ((colourOrder_nodup (I.color s)).getElem_inj_iff).1 hab

end Concrete

/-- **Far part along the sweep**, for the first `N` positions: `N = order.length` is the whole sweep,
`N = j + 1` is the path "tiles before `j`, then a first trial or a retry at `j`" (the boxes at `j` do
not depend on the decision, `sched_runK0_eq`). -/
theorem exists_far_sweep (p : RowPar) (B₀ : ℕ) (hCT : p.CT = schedC B₀) (A_pass : ℝ) (hA : 0 ≤ A_pass)
    (ρ₁ : ℝ) (hρ : ρ₁ < 1) {Pm : ℝ} (hPm : 0 ≤ Pm) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P)
      (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type)
      [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
      (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
      (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m),
      I.B = B₀ → H.clock s.val ≤ t₀ →
      ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ C₁ * formClk (H.clock s.val) ∧
        ∀ (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (N : ℕ),
        N ≤ (sched F A_pass signOf s).order.length →
        ∀ (A₀ : Finset (Torus3D H.L)) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ),
        ∑ a ∈ Finset.range N, farT (wtC (farK (rowK p (clkOf H s.val)) A_pass hA ρ₁ hρ).κ Pm)
            (rowK p (clkOf H s.val)).ν (H.clock s.val ^ (-6 : ℝ)) (rowK p (clkOf H s.val)).N
            (runK0 (sched F A_pass signOf s) d a) (runQ0 (sched F A_pass signOf s) d a) f v ≤
          δ * splitE portSiteOf (H.clock 0 * H.clock s.val) Finset.univ Finset.univ f v := by
  obtain ⟨t₀, h0, h⟩ := exists_far_sched p B₀ hCT A_pass hA ρ₁ hρ hPm hC₁
  refine ⟨t₀, h0, ?_⟩
  intro P H PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf s hB hs
  obtain ⟨δ, h1, h2, h3⟩ := h P H I s hB hs
  refine ⟨δ, h1, h2, fun d N hN A₀ f v => ?_⟩
  rcases Nat.eq_zero_or_pos N with h4 | h4
  · subst h4
    rw [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg h1 (splitE_nonneg portSiteOf (clk_prod s).1.le _ _ f v)
  · have h0' : 0 < (sched F A_pass signOf s).order.length := h4.trans_le hN
    let e : ℕ → Fin (I.grid s).nT := fun a =>
      if ha : a < (sched F A_pass signOf s).order.length then (sched F A_pass signOf s).order[a]
      else (sched F A_pass signOf s).order[0]
    have he : ∀ a (ha : a < N), e a = (sched F A_pass signOf s).order[a] := fun a ha =>
      dite_eq_left (ha.trans_le hN)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
      (h3 N e (sched_order_injOn F A_pass signOf s hN he) (fun _ => false) A₀ f v)
    have ha' := Finset.mem_range.1 ha
    rw [he a ha', sched_runK0_eq F A_pass signOf s d a (ha'.trans_le hN) false,
      sched_runQ0_eq F A_pass signOf s d a (ha'.trans_le hN) false]

/-- **Far part of one trial of a configuration of the schedule**, up to any prefix `k`, in the form
`hfar` of `GapAJoin.trial_energy`. -/
theorem trial_far_cfg {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H) (s : Fin H.m)
    (j : Fin (I.grid s).nT) (aux : Bool) {A₀ : Finset (Torus3D H.L)} (p : RowPar)
    (hCT : p.CT = schedC I.B) {A_pass ρ₁ : ℝ} {hA0 : 0 ≤ A_pass} {hρ : ρ₁ < 1}
    {st1 : GlobalStageState H.L} {mass1 : Torus3D H.L → ℝ} {σ₁ : Torus3D H.L → Bool}
    {ωT : TileOmega P H (I.cfg s j aux)} {base : Torus3D H.L → ℂ} {kM k : ℕ}
    (h : TrialCaps (farK (rowK p (clkOf H s.val)) A_pass hA0 ρ₁ hρ) (I.cfg s j aux) st1 mass1 σ₁ A_pass
      ωT base kM) (hk : k ≤ kM)
    (hP : ∀ i ≤ k, ∀ x ∈ (ofExec _ (runTileFreeM (I.cfg s j aux) st1 mass1 σ₁ A_pass i ωT)).act,
      0 ≤ massP (ofExec _ (runTileFreeM (I.cfg s j aux) st1 mass1 σ₁ A_pass i ωT)) x ∧
        massP (ofExec _ (runTileFreeM (I.cfg s j aux) st1 mass1 σ₁ A_pass i ωT)) x ≤ pCap P)
    {b : ℕ} {Ms : ℕ → MassState H.L}
    (hMs : ∀ m ≤ k, Ms (b + (m + 1)) = ofExec _ (runTileFreeM (I.cfg s j aux) st1 mass1 σ₁ A_pass m ωT))
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) :
    ∃ z : ℂ, ∑ m ∈ Finset.range k,
      (|stepFar (P := P) A₀ (I.cfg s j aux) (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))) f| +
        crossE (boxQ A₀ (I.cfg s j aux)) (stepDel A₀ (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))))
          (portWt (P := P) A₀ (Ms (b + (m + 1)))) (portAlive A₀ (Ms (b + (m + 1 + 1)))) f z) ≤
      farT (wtC (farK (rowK p (clkOf H s.val)) A_pass hA0 ρ₁ hρ).κ (pCap P)) (rowK p (clkOf H s.val)).ν
        (H.clock s.val ^ (-6 : ℝ)) (rowK p (clkOf H s.val)).N (I.cfg s j aux).K_0 (I.cfg s j aux).Q_0
        f v := by
  refine trial_far_le h ((I.K0_sub_test s j aux).trans (I.cfg s j aux).htest_sub_Q0) hk hP ?_
    (fun x hx z hz => ?_) hMs f v
  · have h1 := (I.cfg s j aux).hK0_card
    change _ ≤ p.CT * H.clock s.val ^ (-40 : ℝ)
    rw [hCT]; exact h1
  · refine (I.notMem_Q0_linf s j aux hx (I.K0_sub_test s j aux hz)).trans ?_
    unfold dR; exact_mod_cast SchedInp.l1_ge_linf x z

end

end Anderson3D.GapBIn
