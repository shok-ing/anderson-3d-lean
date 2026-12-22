import Anderson3D.MasterRepair3Guard
import Anderson3D.MasterRepair3Room
import Anderson3D.GapAExec2Conc
import Anderson3D.GapALegalRowConst
import Anderson3D.GapAPreMain
import Anderson3D.GapAPreSweep
import Anderson3D.GapAUniformWire
import Anderson3D.GapCRowRun
import Anderson3D.GapAJoinCore
import Anderson3D.GapBIn17
import Anderson3D.GapALegalRowInput
import Anderson3D.GapAJoinRows
import Anderson3D.GapALegalFormExec

/-!
# The constants of the assembly, in one order, and one `σ`-threshold

Order: `B = BPar`; `Nc = 4096`, `C_tile = schedC B`; the row constants, `C_e`, `A_pass`, `C_pre`
(functions of the band only); `q₀`, `q`; `B0`, `Λ₀`, `C_ρ₀`, `C₁`, …; the constants which the reset and
commit theorems return; `Cθ`; last `σ_exec`.

* `preConst_band`, `passConst_band`: `C_pre` and `A_pass` dominate what `PreConst` and `TileFits` ask.
  They do not depend on `q`.
* `sigmaAll`, `facts3_of_sigma`: every named smallness condition below one `σ`, for every horizon.
* `exists_constants3`: the chain of quantifiers; no constant is asked for before its arguments.
-/

namespace Anderson3D.FullAssemblyRepaired3

open scoped Topology
open Filter
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale AndersonTools
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.GapA.Exec Anderson3D.GapA.Sched

noncomputable section

/-! ## 1. Clock and `λ` conditions from `σ` -/

/-- Below this `σ` every clock is at most `τ` and `λ ≤ ℓ`. -/
def sigmaOf (τ ℓ : ℝ) : ℝ := min (Real.sqrt τ / 2) (ℓ / 2)

lemma sigmaOf_pos {τ ℓ : ℝ} (hτ : 0 < τ) (hℓ : 0 < ℓ) : 0 < sigmaOf τ ℓ :=
  lt_min (half_pos (Real.sqrt_pos.2 hτ)) (half_pos hℓ)

lemma clock_lam_of_sigmaOf {P : ScaleParams} (H : HorizonConfig P) {τ ℓ : ℝ} (hτ : 0 < τ)
    (hσ : P.σ ≤ sigmaOf τ ℓ) : (∀ s, H.clock s ≤ τ) ∧ H.lam ≤ ℓ :=
  ⟨fun s => (GapC.clock_le_zero H s).trans
      (GapC.clock_zero_le_of_sigma H hτ.le (hσ.trans (min_le_left _ _))),
    by linarith [H.lam_le_two_sigma, hσ.trans (min_le_right _ _)]⟩

/-- A condition which holds for all small clocks holds below a threshold. -/
lemma exists_clock_of_eventually {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t ≤ τ → p t := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨u, hu, fun t h1 h2 => hs ⟨h1, h2⟩⟩

/-! ## 2. The constants before `q` -/

section BeforeQ

variable (a b : ℝ)

/-- Lower bound of `Im r` for the band. -/
def crB : ℝ := stage0mR (bandDelta (bandU a b) (bandV a b)) / 2
/-- Upper bound of `|r|` for the band. -/
def CrB : ℝ := 4 * stage0MR

variable {a b}

lemma crB_pos (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : 0 < crB a b := by
  have h := (mkMultiscaleScaleParams ha hab hb (7 / 8) (by norm_num) (by norm_num) 1 le_rfl
    (stage0SigmaThresh a b / 2) (half_pos (stage0SigmaThresh_pos ha hab hb))
    (half_lt_self (stage0SigmaThresh_pos ha hab hb))).hcr_pos
  exact h

lemma CrB_nn : 0 ≤ CrB := by unfold CrB stage0MR; norm_num

/-- Coordinate and metric constants of the band (`Cmet = 2 C_met`); `CD` bounds the diagonal change of a tile. -/
abbrev parB (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {Ap : ℝ} (hAp : 0 ≤ Ap) : RowPar where
  cr := crB a b
  Cr := CrB
  cA := 1 / 2
  CA := 2
  Cmet := 4
  CT := schedC Freedman.BPar
  CD := 2 + 2 * (9 + CrB)
  Ap := Ap
  cr_pos := crB_pos ha hab hb
  Cr_nn := CrB_nn
  cA_pos := by norm_num
  CA_nn := by norm_num
  Cmet_nn := by norm_num
  CT_nn := zero_le_one.trans (one_le_schedC _)
  CD_nn := by linarith [CrB_nn]
  Ap_nn := hAp

/-- **Passive cap of the tile runs**, for the entering cap `Cin` of the weighted pairs. -/
def aPass3 (Cin : ℝ) : ℝ := 2 * (1 + (CrB + 2 * CrB) + 2 * (Cin + 2))

/-- Row cap `C_e` of the accumulators, for the entering caps `CH`, `Cin`. -/
def cE3 (CH Cin : ℝ) : ℝ := 2 * (CH + 1) + 2 * (Cin + 2)

variable (a b) in
/-- **Prestate constant of the tile theorems.** -/
def cPre3 (CH Cin : ℝ) : ℝ :=
  8 + (cE3 CH Cin + 3 + (CrB + 2 * CrB)) + 24 / (3 / 4 * min (crB a b) 12)

lemma aPass3_ge_one {Cin : ℝ} (h : 0 ≤ Cin) : 1 ≤ aPass3 Cin := by
  have := CrB_nn; unfold aPass3; linarith

lemma cE3_nn {CH Cin : ℝ} (h1 : 0 ≤ CH) (h2 : 0 ≤ Cin) : 0 ≤ cE3 CH Cin := by
  unfold cE3; linarith

lemma cPre3_ge_one (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin : ℝ} (h1 : 0 ≤ CH)
    (h2 : 0 ≤ Cin) : 1 ≤ cPre3 a b CH Cin := by
  have h3 := cE3_nn h1 h2
  have h4 := CrB_nn
  have h5 : 0 < min (crB a b) 12 := lt_min (crB_pos ha hab hb) (by norm_num)
  have h6 : 0 ≤ 24 / (3 / 4 * min (crB a b) 12) := by positivity
  unfold cPre3; linarith

/-- **`C_pre` dominates the constants of `PreConst`**, for every `q`, `σ` and clock. -/
theorem preConst_band (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin Ap : ℝ} (h1 : 0 ≤ CH)
    (h2 : 0 ≤ Cin) (hAp : 0 ≤ Ap) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)) (t : Clk) :
    OrdinaryTile.GapAPre.PreConst (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (rowK (parB ha hab hb hAp) t) t 5 (cE3 CH Cin) (parB ha hab hb hAp).c₀ 4
      (cPre3 a b CH Cin) := by
  have h3 := cE3_nn h1 h2
  have h4 := CrB_nn
  have h5 : 0 < (3 / 4 : ℝ) * min (crB a b) 12 :=
    mul_pos (by norm_num) (lt_min (crB_pos ha hab hb) (by norm_num))
  have h6 : 0 ≤ 24 / (3 / 4 * min (crB a b) 12) := by positivity
  have h7 : 2 / (3 / 4 * min (crB a b) 12) ≤ 24 / (3 / 4 * min (crB a b) 12) :=
    div_le_div_of_nonneg_right (by norm_num) h5.le
  refine ⟨cPre3_ge_one ha hab hb h1 h2, (parB ha hab hb hAp).c₀_pos, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (4 : ℝ) * (t : ℝ) ^ (-(103 / 100 : ℝ)) = 4 * (t : ℝ) ^ (-1.03 : ℝ)
    norm_num
  · change (5 : ℝ) + 1 + 2 + 1 ≤ _
    unfold cPre3; linarith
  · change cE3 CH Cin + 1 + 2 + (CrB + CrB / (1 / 2)) ≤ _
    unfold cPre3; linarith
  · change 2 / (3 / 4 * min (crB a b) 12) ≤ _
    unfold cPre3; linarith
  · change 24 / (3 / 4 * min (crB a b) 12) ≤ _
    unfold cPre3; linarith
  · unfold cPre3; linarith

/-- The conversion error of the lag vanishes with the clock. -/
lemma tendsto_rowEU (p : RowPar) : Tendsto (rowEU p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun t : ℝ => t ^ (10 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (10 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have he : Tendsto (rowE p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using rowE_nn p ht
    · exact Eventually.of_forall fun t => min_le_left _ _
  have hF : Continuous fun x : ℝ × ℝ => convU 1 (p.Cr + 1) p.m₀ p.CA x.1 x.2 := by
    unfold convU convA; fun_prop
  have h0 : convU 1 (p.Cr + 1) p.m₀ p.CA (0, 0).1 (0, 0).2 = (0 : ℝ) := by
    unfold convU convA; simp
  have h := (hF.tendsto (0, 0)).comp (hid.prodMk_nhds he)
  rw [h0] at h
  exact h

/-- **The caps of the row induction for a small clock**: `Λ ≤ 1`, `W₀ ≤ 2 (Cin + 2)`,
`H₀ ≤ 2 (CH + 1) t^(1+δ)`, and the relative conversion error is as `rowR_close` asks. -/
theorem rowCaps_small (p : RowPar) {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk,
      (rowR p hCH hCin ⟨t, h⟩).Λ ≤ 1 ∧ (rowR p hCH hCin ⟨t, h⟩).W₀ ≤ 2 * (Cin + 2) ∧
      (rowR p hCH hCin ⟨t, h⟩).H₀ ≤ 2 * (CH + 1) * t ^ (1 + Freedman.deltaPar) ∧
      15 * 4096 * (rowR p hCH hCin ⟨t, h⟩).η ≤ 1 / 2 := by
  have hs : 0 < Freedman.sPar := by unfold Freedman.sPar; positivity
  have hk : 0 < Freedman.kPar / 4 := by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; positivity
  have hd : 0 < Freedman.deltaPar := by unfold Freedman.deltaPar; positivity
  have hd1 : Freedman.deltaPar ≤ 1 := by unfold Freedman.deltaPar; norm_num
  have hcη : 0 < p.cη / p.m₀ := div_pos p.cη_pos p.m₀_pos
  filter_upwards [rowK_tails p 3, clk_pow_small hs (by norm_num : (0 : ℝ) < 1 / 65536),
    clk_pow_small hk (by norm_num : (0 : ℝ) < 1 / 65536),
    (tendsto_rowEU p).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 65536)),
    clk_pow_small (by norm_num : (0 : ℝ) < 10)
      (by positivity : (0 : ℝ) < 1 / (122880 * (p.cη / p.m₀))),
    clk_pow_small one_pos (by norm_num : (0 : ℝ) < 1 / 16)] with t ht h1 h2 h3 h4 h5 h
  obtain ⟨-, g1, g2, -, g3⟩ := ht h _ (Or.inl rfl)
  have ht0 : (0 : ℝ) < t := h.1
  rw [Real.rpow_one] at h5
  have hT0 : 0 < t ^ (1 + Freedman.deltaPar) := Real.rpow_pos_of_pos ht0 _
  have h13 : t ^ (3 : ℝ) ≤ t := by
    calc t ^ (3 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 h.2 (by norm_num)
      _ = t := Real.rpow_one t
  have h32 : t ^ (3 : ℝ) ≤ 1 / 16 * t ^ (1 + Freedman.deltaPar) := by
    have e : t ^ (3 : ℝ) = t * t ^ (2 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]; norm_num
    rw [e]
    exact mul_le_mul h5 (Real.rpow_le_rpow_of_exponent_ge ht0 h.2 (by linarith))
      (Real.rpow_nonneg ht0.le _) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 2 * (4096 * (2 * t ^ Freedman.sPar + rowEU p t) +
      (rowK p ⟨t, h⟩).KU * runTau (rowK p ⟨t, h⟩) 4096 (rowRd t)) ≤ 1
    linarith
  · change 2 * (Cin + 4096 * (2 * t ^ Freedman.sPar) +
      2 * (rowK p ⟨t, h⟩).KW * runTau (rowK p ⟨t, h⟩) 4096 (rowRd t)) ≤ _
    linarith
  · change 2 * (CH * t ^ (1 + Freedman.deltaPar) +
      4096 * (2 * t ^ (1 + Freedman.deltaPar) * t ^ (Freedman.kPar / 4)) +
      (rowK p ⟨t, h⟩).KH * runTau (rowK p ⟨t, h⟩) 4096 (rowRd t)) ≤ _
    have h6 := mul_le_mul_of_nonneg_left h2 hT0.le
    nlinarith
  · have h6 := rowR_η_le p hCH hCin ⟨t, h⟩
    have h7 := mul_le_mul_of_nonneg_left h4 hcη.le
    have h8 : p.cη / p.m₀ * (1 / (122880 * (p.cη / p.m₀))) = 1 / 122880 := by
      have hne := hcη.ne'
      generalize p.cη / p.m₀ = x at hne
      field_simp
    rw [h8] at h7
    have h9 := h6.trans h7
    linarith

/-- **`A_pass` dominates the entering diagonal and pair caps** (`A_diag`, `A_pair` of `TileFits`) for a
small clock. The row constants may contain `A_pass` itself. -/
theorem passConst_band (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin Ap : ℝ} (h1 : 0 ≤ CH)
    (h2 : 0 ≤ Cin) (hAp : 0 ≤ Ap) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk,
      (rowR (parB ha hab hb hAp) h1 h2 ⟨t, h⟩).g ≤ aPass3 Cin ∧
      (rowR (parB ha hab hb hAp) h1 h2 ⟨t, h⟩).W₀ / (rowR (parB ha hab hb hAp) h1 h2 ⟨t, h⟩).m ≤
        aPass3 Cin := by
  have hm : (parB ha hab hb hAp).m₀ = 1 / 2 := min_eq_left (by norm_num)
  have h3 := CrB_nn
  filter_upwards [rowCaps_small (parB ha hab hb hAp) h1 h2] with t ht h
  obtain ⟨g1, g2, -, -⟩ := ht h
  constructor
  · change ((rowR (parB ha hab hb hAp) h1 h2 ⟨t, h⟩).Λ + (CrB + CrB / (1 / 2))) /
      (parB ha hab hb hAp).m₀ ≤ _
    rw [hm, div_le_iff₀ (by norm_num)]; unfold aPass3; linarith
  · change (rowR (parB ha hab hb hAp) h1 h2 ⟨t, h⟩).W₀ / (parB ha hab hb hAp).m₀ ≤ _
    rw [hm, div_le_iff₀ (by norm_num)]; unfold aPass3; linarith

/-! ### Smallness of `λ` and of the clock for the tiles and the sweep end -/

/-- `K x ≤ c` for small `x`. -/
lemma exists_small_mul {M c : ℝ} (hM : 0 < M) (hc : 0 < c) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ x k : ℝ, 0 ≤ x → x ≤ ℓ → k ≤ M → k * x ≤ c :=
  ⟨c / M, div_pos hc hM, fun x k h0 hx hk =>
    (mul_le_mul_of_nonneg_right hk h0).trans (by rw [le_div_iff₀ hM] at hx; linarith)⟩

/-- **The box condition of the form estimate** (`hfit` of `sweepEnd_A`, `small` and `flip` of
`SiteConst`): `λ_m C_r + t C_r²` is small against the box `κ`. -/
theorem exists_box_thresh {Cr m κ : ℝ} (hCr : 0 ≤ Cr) (hm : 0 < m) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma t e : ℝ, 0 ≤ Ma → Ma ≤ δ → 0 ≤ t → t ≤ δ → 0 ≤ e → e ≤ δ →
      convA Ma Cr e ≤ m / 2 ∧ 2 * Ma * Cr < 1 ∧
      (2 * Ma * Cr + t * Cr ^ 2) + (convA Ma Cr e + 2 * (2 * Ma * Cr + t * Cr ^ 2)) / m *
        (1 + (2 * Ma * Cr + t * Cr ^ 2)) ≤ κ := by
  obtain ⟨c, hc, hc1, hcm, hcκ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ c ≤ m / 2 ∧ c * (1 + 6 / m) ≤ κ := by
    refine ⟨min (1 / 2) (min (m / 2) (κ / (1 + 6 / m))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ℓ, hℓ, h⟩ := exists_small_mul (M := 2 * (2 * Cr + Cr ^ 2 + 2 + 1)) (c := c) (by positivity) hc
  refine ⟨min ℓ 1, lt_min hℓ one_pos, fun Ma t e a1 a2 b1 b2 e1 e2 => ?_⟩
  have h1 := h Ma (4 * Cr) a1 (a2.trans (min_le_left _ _)) (by nlinarith [sq_nonneg Cr])
  have h2 := h t (2 * Cr ^ 2) b1 (b2.trans (min_le_left _ _)) (by nlinarith)
  have h3 := h e (2 + 2 * Cr) e1 (e2.trans (min_le_left _ _)) (by nlinarith [sq_nonneg Cr])
  have hMa1 := a2.trans (min_le_right _ _)
  have hA : convA Ma Cr e ≤ c := by
    unfold convA
    refine (mul_le_mul_of_nonneg_right ?_ e1).trans h3
    linarith
  have hA0 : 0 ≤ convA Ma Cr e := by unfold convA; positivity
  have hd : 2 * Ma * Cr + t * Cr ^ 2 ≤ c := by linarith
  have hd0 : 0 ≤ 2 * Ma * Cr + t * Cr ^ 2 := by positivity
  have hflip : 2 * Ma * Cr < 1 := by
    have := mul_nonneg b1 (sq_nonneg Cr); linarith
  generalize 2 * Ma * Cr + t * Cr ^ 2 = d at hd hd0
  refine ⟨hA.trans hcm, hflip, ?_⟩
  have h4 : (convA Ma Cr e + 2 * d) / m ≤ 3 * c / m := div_le_div_of_nonneg_right (by linarith) hm.le
  have h5 : (convA Ma Cr e + 2 * d) / m * (1 + d) ≤ 3 * c / m * 2 :=
    mul_le_mul h4 (by linarith) (by linarith) (by positivity)
  have h6 : c * (1 + 6 / m) = c + 3 * c / m * 2 := by ring
  linarith

/-- **Constants of the form estimate from small `λ` and `t`**: `Ma = λ`, `Cr`, `m`, `e = t^5000`. -/
theorem exists_site_thresh {Cr m κ : ℝ} (hCr : 0 ≤ Cr) (hm : 0 < m) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ Ma : ℝ, 0 ≤ Ma → Ma ≤ δ →
      ∃ c : GapALegalForm.SiteConst, c.Ma = Ma ∧ c.Cr = Cr ∧ c.m = m ∧ c.e = t ^ (5000 : ℕ) ∧
        c.εc ≤ t ^ (Freedman.aStarPar / 2) ∧
        (2 * c.Ma * c.Cr + t * c.Cr ^ 2) + c.ηc t * (1 + (2 * c.Ma * c.Cr + t * c.Cr ^ 2)) ≤ κ := by
  obtain ⟨δ, hδ, hb⟩ := exists_box_thresh hCr hm hκ
  set D : ℝ := 6 * (2 * δ + 2 * Cr) / m + 1 with hD
  have hD0 : 0 < D := by positivity
  have hx : 0 < 1 - Freedman.aStarPar / 2 := by
    unfold Freedman.aStarPar Freedman.sPar; norm_num
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [clk_pow_small hx (by positivity : (0 : ℝ) < 1 / D), Ioc_mem_nhdsGT (zero_lt_one' ℝ),
    Ioc_mem_nhdsGT hδ, Ioc_mem_nhdsGT (by positivity : 0 < 1 / D)] with t h1 h2 h3 h4 Ma hMa hMaδ
  have ht := h2.1
  have he0 : 0 ≤ t ^ (5000 : ℕ) := pow_nonneg ht.le _
  have he : t ^ (5000 : ℕ) ≤ t := by
    calc t ^ (5000 : ℕ) ≤ t ^ 1 := pow_le_pow_of_le_one ht.le h2.2 (by norm_num)
      _ = t := pow_one t
  obtain ⟨g1, g2, g3⟩ := hb Ma t (t ^ (5000 : ℕ)) hMa hMaδ ht.le h3.2 he0 (he.trans h3.2)
  refine ⟨⟨Ma, Cr, m, t ^ (5000 : ℕ), hm, g1, g2⟩, rfl, rfl, rfl, rfl, ?_, g3⟩
  change (1 + 2 * convA Ma Cr (t ^ (5000 : ℕ)) / m) ^ 2 - 1 ≤ _
  have hA : convA Ma Cr (t ^ (5000 : ℕ)) ≤ (2 * δ + 2 * Cr) * t := by
    unfold convA
    exact mul_le_mul (by linarith) he he0 (by positivity)
  have hA0 : 0 ≤ convA Ma Cr (t ^ (5000 : ℕ)) := by unfold convA; positivity
  have hX : 2 * convA Ma Cr (t ^ (5000 : ℕ)) / m ≤ 2 * (2 * δ + 2 * Cr) / m * t := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  have hX0 : 0 ≤ 2 * convA Ma Cr (t ^ (5000 : ℕ)) / m := by positivity
  have hX1 : 2 * convA Ma Cr (t ^ (5000 : ℕ)) / m ≤ 1 := by
    rw [div_le_one hm]; linarith
  have h5 : D * t ≤ t ^ (Freedman.aStarPar / 2) := by
    have e : t = t ^ (1 - Freedman.aStarPar / 2) * t ^ (Freedman.aStarPar / 2) := by
      rw [← Real.rpow_add ht]; simp
    have h6 : D * t ^ (1 - Freedman.aStarPar / 2) ≤ 1 := by
      rw [le_div_iff₀ hD0] at h1; linarith
    calc D * t = D * t ^ (1 - Freedman.aStarPar / 2) * t ^ (Freedman.aStarPar / 2) := by
          rw [mul_assoc, ← e]
      _ ≤ 1 * t ^ (Freedman.aStarPar / 2) :=
          mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg ht.le _)
      _ = _ := one_mul _
  have h7 : 3 * (2 * (2 * δ + 2 * Cr) / m * t) ≤ D * t := by
    have : D * t = 3 * (2 * (2 * δ + 2 * Cr) / m * t) + t := by rw [hD]; ring
    linarith
  generalize 2 * convA Ma Cr (t ^ (5000 : ℕ)) / m = x at hX hX0 hX1
  nlinarith

/-- The factor of the cascade term is `t^(1/2 - 3u)` up to a constant. -/
lemma casc_small (B : ℕ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    A * ((((2 * ((B + 1) * Nat.ceil (t ^ (-Freedman.uPar))) + 1) ^ 3 : ℕ) : ℝ) * (c * Real.sqrt t)) ≤
      1 / 4 := by
  have hu : 0 < 1 / 2 - 3 * Freedman.uPar := by unfold Freedman.uPar; norm_num
  have hu0 : 0 < Freedman.uPar := by unfold Freedman.uPar; positivity
  set N : ℝ := 4 * ((B : ℝ) + 1) + 1 with hN
  have hN0 : 0 < N := by positivity
  filter_upwards [clk_pow_small hu (by positivity : (0 : ℝ) < 1 / (4 * (A * (N ^ 3 * c) + 1))),
    Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t h1 ht
  have ht0 := ht.1
  set x := t ^ (-Freedman.uPar) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht.2 (by linarith)
  have h2 : ((Nat.ceil x : ℕ) : ℝ) ≤ 2 * x := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx1)]
  have h3 : (((2 * ((B + 1) * Nat.ceil x) + 1) ^ 3 : ℕ) : ℝ) ≤ N ^ 3 * x ^ 3 := by
    push_cast
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have : ((B : ℝ) + 1) * (Nat.ceil x : ℝ) ≤ ((B : ℝ) + 1) * (2 * x) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [hN]; linarith
  have h4 : x ^ 3 * Real.sqrt t = t ^ (1 / 2 - 3 * Freedman.uPar) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
    congr 1; push_cast; ring
  have hs := Real.sqrt_nonneg t
  calc _ ≤ A * (N ^ 3 * x ^ 3 * (c * Real.sqrt t)) := by gcongr
    _ = A * (N ^ 3 * c) * t ^ (1 / 2 - 3 * Freedman.uPar) := by rw [← h4]; ring
    _ ≤ A * (N ^ 3 * c) * (1 / (4 * (A * (N ^ 3 * c) + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 1 / 4 := by
        have hy : 0 ≤ A * (N ^ 3 * c) := by positivity
        generalize A * (N ^ 3 * c) = y at hy
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

open Anderson3D.OrdinaryTile.GapAPre in
/-- **Smallness for the tiles**: `CoordSmall`, `SweepRoomSmall`, `TileSmall`, `ConvSmall` for the
coordinate box of the band. `B` bounds the cascade caps, `A` is `A_pass`. -/
theorem exists_tile_small (B : ℕ) {A C0 R₀ R η : ℝ} (hA : 0 ≤ A) (hC0 : 0 ≤ C0) (hR₀ : 0 ≤ R₀)
    (hR : R₀ + 1 ≤ R) (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ Ex : ℝ → Prop, (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex t) ∧
      ∀ P : ScaleParams, P.C_r = CrB → P.c_A = 1 / 2 → P.C_A = 2 → ∀ H : HorizonConfig P,
        H.lam ≤ ℓ → (∀ s, Ex (H.clock s)) →
        CoordSmall P H η ∧ SweepRoomSmall P H R₀ R ∧
        ∀ {s l : ℕ} (T : OrdinaryTile.TileConfig P H s l), T.B_cap ≤ B →
          TileSmall T A C0 ∧ ConvSmall T R η ∧ ConvSmall T R (2 * η) := by
  have hC := CrB_nn
  have hR0 : 0 ≤ R := by linarith
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  set M : ℝ := 1 + 44 * CrB + 4 * CrB ^ 2 + 4 * R₀ + 4 * R₀ ^ 2 + 8 * A + 4 * R + 3 * R ^ 2 + 4 * (A * B)
    with hM
  have p1 := sq_nonneg CrB
  have p2 := sq_nonneg R₀
  have p3 := sq_nonneg R
  obtain ⟨ℓ, hℓ, key⟩ := exists_small_mul (M := M) (c := η) (by linarith) hη
  set D : ℝ := (1 + 2 * CrB) * (4 * A) + 5 / 2 * R + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨ℓ, hℓ, fun t => t ^ (1 / 2 : ℝ) ≤ 1 / (2 * D) ∧ 2 * A * ((((2 * ((B + 1) *
    Nat.ceil (t ^ (-Freedman.uPar))) + 1) ^ 3 : ℕ) : ℝ) * ((C0 + 2 + 1 + 1 + CrB) * Real.sqrt t)) ≤
      1 / 4, (clk_pow_small (by norm_num) (by positivity)).and
        (casc_small B (by positivity) (by positivity)), ?_⟩
  intro P e1 e2 e3 H hlam hEx
  have hl := lam_nonneg H
  have K := fun k => key H.lam k hl hlam
  refine ⟨⟨hη.le, ?_, ?_, ?_⟩, ⟨?_, ?_, hR⟩, fun {s l} T hBc => ?_⟩
  · rw [e1]; linarith [K (4 * CrB) (by linarith)]
  · rw [e1]; linarith [K (4 * CrB ^ 2) (by linarith)]
  · rw [e1, e3]; linarith [K (40 * CrB) (by linarith)]
  · linarith [K (4 * R₀) (by linarith)]
  · linarith [K (4 * R₀ ^ 2) (by linarith)]
  obtain ⟨h1, h2⟩ := hEx s
  rw [← Real.sqrt_eq_rpow, le_div_iff₀ (by positivity)] at h1
  have hs := Real.sqrt_nonneg (H.clock s)
  have hs1 : Real.sqrt (H.clock s) * ((1 + 2 * CrB) * (4 * A)) ≤ 1 / 2 := by
    have := mul_nonneg hs (by positivity : 0 ≤ 5 / 2 * R + 1)
    rw [hD] at h1; linarith
  have hs2 : 5 / 2 * R * Real.sqrt (H.clock s) ≤ 1 := by
    have := mul_nonneg hs (by positivity : 0 ≤ (1 + 2 * CrB) * (4 * A) + 1)
    rw [hD] at h1; linarith
  have hconv : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 / 8 → ConvSmall T R η' := fun η' g1 g2 => by
    have k1 := K R (by linarith)
    have k2 := K (3 * R ^ 2) (by linarith)
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, hs2⟩
    · rw [e2]; linarith [K (3 * R) (by linarith)]
    · rw [e3]; linarith [K (3 * R) (by linarith)]
  refine ⟨⟨?_, ?_, ?_⟩, hconv η le_rfl (by linarith), hconv (2 * η) (by linarith) (by linarith)⟩
  · rw [e1, e3]; linarith [K (8 * A + 2 * CrB) (by linarith)]
  · rw [e1, e2, e3]
    refine le_trans (le_of_eq ?_) hs1
    change Real.sqrt (H.clock s) * _ * _ = _
    ring
  · have hBc' : (T.B_cap : ℝ) ≤ B := Nat.cast_le.2 hBc
    have h3 : (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) ≤
        (((2 * ((B + 1) * Nat.ceil (H.clock s ^ (-Freedman.uPar))) + 1) ^ 3 : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hBc 1))) 1) 3)
    have e4 : cShift P C0 = C0 + 2 + 1 + 1 + CrB := by unfold cShift cAux; rw [e1, e3]
    rw [e4]
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity :
      0 ≤ (C0 + 2 + 1 + 1 + CrB) * Real.sqrt (H.clock s))
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * A)
    have h6 : 2 * A * ((T.B_cap : ℝ) * (2 * H.lam)) ≤ 1 / 16 := by
      have h7 : 2 * A * ((T.B_cap : ℝ) * (2 * H.lam)) ≤ 2 * A * ((B : ℝ) * (2 * H.lam)) := by gcongr
      linarith [K (4 * (A * B)) (by linarith)]
    change 2 * A * ((T.B_cap : ℝ) * (2 * H.lam) + _ * (_ * Real.sqrt (H.clock s))) ≤ 1 / 2
    rw [mul_add]
    linarith

end BeforeQ

/-! ## 3. One `σ`-threshold -/

/-- **Exponent of the budget and of the buffer profile**, `α = aStar / 2`. The form errors at the
sweep end have the size `t^(aStar/2)`, larger than `rootEps`, so the budget exponent is not `rootExp`. -/
def exp3 : ℝ := Freedman.aStarPar / 2

lemma exp3_pos : 0 < exp3 := by unfold exp3 Freedman.aStarPar Freedman.sPar; positivity
lemma exp3_le : exp3 ≤ rootExp := by
  unfold exp3 rootExp lagExp Freedman.aStarPar Freedman.sPar; norm_num
lemma exp3_le_half : exp3 ≤ 1 / 2 := exp3_le.trans (by unfold rootExp; linarith [lagExp_le_one])

/-- The budget covers the form errors `C t^(aStar/2)` as well, at the clock of stage `s`. -/
lemma form_le_budget3 {P : ScaleParams} (H : HorizonConfig P) {C Cθ : ℝ} (hC : 0 ≤ C)
    (hCθ : 2 * C ≤ Cθ * Real.sqrt P.q) (s : ℕ) :
    C * H.clock s ^ (Freedman.aStarPar / 2) ≤ budget3 H exp3 Cθ s := by
  change C * H.clock s ^ exp3 ≤ Cθ * (H.clock (s + 1) ^ exp3 * Real.log (2 / H.clock (s + 1)))
  have ht := H.clock_pos (s + 1)
  have hsq := Real.sqrt_pos.2 P.hq0
  have hCθ0 : 0 ≤ Cθ := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hsq
    linarith
  have hlog : 1 / 2 ≤ Real.log (2 / H.clock (s + 1)) := by
    have h1 : Real.log 2 ≤ Real.log (2 / H.clock (s + 1)) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ ht]; linarith [H.clock_le_one (s + 1)]
    linarith [Real.log_two_gt_d9]
  have h1 : Real.sqrt P.q * H.clock s ^ exp3 ≤ H.clock (s + 1) ^ exp3 := by
    rw [H.clock_succ, Real.mul_rpow P.hq0.le (H.clock_pos s).le, Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge P.hq0 P.hq_lt1.le exp3_le_half)
      (Real.rpow_nonneg (H.clock_pos s).le _)
  have h2 := mul_le_mul_of_nonneg_right hCθ (Real.rpow_nonneg (H.clock_pos s).le exp3)
  have h3 := mul_le_mul_of_nonneg_left h1 hCθ0
  have h4 := mul_le_mul_of_nonneg_left hlog
    (mul_nonneg hCθ0 (Real.rpow_nonneg ht.le exp3))
  linarith

/-- **The smallness facts used by the sweep, the commit, the geometry and the heat trials**, on one
horizon. `B = BPar`; the ordinary groups have the constants `swCord B 4096`, `swSep q`. -/
structure Facts3 {P : ScaleParams} (H : HorizonConfig P) (I : Buf0.Incl P) (π : Buf0.Par) (B0 : ℕ)
    (Cθ C₁ ℓ : ℝ) (Ex : ℝ → Prop) : Prop where
  install : GapCLegal.InstallNumerics P H
    (GapCLegal.stdScales H (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep P.q))
  quarter : H.clock 0 ≤ 1 / 4
  rooms : ∀ s, Buf0.AllRooms P H I π s (budget3 H exp3 Cθ s)
  small : SigmaSmall P H π
  sharp : H.clock 0 ≤ sharpClock P.q C₁
  sched : ∀ s, H.clock s ≤ schedTstar Freedman.BPar
  birth : H.clock 0 ≤ GapCGlue.birthClock P.q P.C_met Freedman.BPar
  sweepClock : H.clock 0 ≤ GapC.Geo.swClock Freedman.BPar 4096
  heatLam : H.lam ≤ (GapB.heatConstsOf P B0).lamStar
  heatClock : H.clock 0 ≤ (GapB.heatConstsOf P B0).tStar
  heatRun : GapBIn.HeatRunSmall P H B0
  lam_le : H.lam ≤ ℓ
  /-- Any further condition which holds for all small clocks. -/
  extra : ∀ s, Ex (H.clock s)

/-- The budget covers `C · rootEps` for every constant `C ≤ Cθ`. -/
lemma Facts3.budget {P : ScaleParams} {H : HorizonConfig P} {I : Buf0.Incl P} {π : Buf0.Par} {B0 : ℕ}
    {Cθ C₁ ℓ : ℝ} {Ex : ℝ → Prop} (F : Facts3 H I π B0 Cθ C₁ ℓ Ex) {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ Cθ)
    (h8 : 2 * P.C_ell ≤ Cθ * Real.sqrt P.q) (s : ℕ) :
    C * rootEps (H.clock (s + 1)) ≤ budget3 H exp3 Cθ s ∧ budget3 H exp3 Cθ s ≤ 1 :=
  have h := budget_ok H exp3_le exp3_le_half hC0 hC h8 (P.hcell_pos.le.trans P.hcell_le) (F.rooms s)
  ⟨h.1, h.2.1⟩

lemma one_le_BPar : 1 ≤ Freedman.BPar := by unfold Freedman.BPar; exact Nat.one_le_pow _ _ (by norm_num)

section AfterQ

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)

/-- `3 (C_r + 1)²` for the band. -/
def KcB : ℝ := 3 * (CrB + 1) ^ 2

/-- **The `σ`-threshold**: the minimum of all named ones. `τ` is the threshold of the further clock
conditions, `ℓ` the one of the further `λ` conditions. -/
def sigmaAll (B0 : ℕ) (Cθ C₁ τ ℓ : ℝ) : ℝ :=
  min (sigma3 ha hab hb q hq_lo hq_lt1 Nc hNc B0 exp3 Cθ KcB (60 * (Freedman.BPar : ℝ))
      (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep q))
    (min (sharpSigma q C₁)
      (min (sigmaOf (min (schedTstar Freedman.BPar) (min (GapCGlue.birthClock q 2 Freedman.BPar)
          (min (GapC.Geo.swClock Freedman.BPar 4096) τ))) ℓ)
        (min (1 / (6000 * (CrB + 1))) (min ((1 - q) / 2)
          (GapBIn.heatSigmaRun ha hab hb q hq_lo hq_lt1 Nc hNc B0)))))

theorem sigmaAll_pos (B0 : ℕ) {Cθ C₁ τ ℓ : ℝ} (hCθ : 0 < Cθ) (hC₁ : 0 < C₁) (hτ : 0 < τ) (hℓ : 0 < ℓ) :
    0 < sigmaAll ha hab hb q hq_lo hq_lt1 Nc hNc B0 Cθ C₁ τ ℓ := by
  have hq0 : 0 < q := by linarith
  have h1 := CrB_nn
  refine lt_min (sigma3_pos ha hab hb q hq_lo hq_lt1 Nc hNc B0 exp3_pos hCθ
    (by unfold KcB; positivity) (by positivity) (GapC.Geo.one_le_swCord one_le_BPar (by norm_num))
    (GapC.Geo.swSep_pos hq0)) (lt_min (sharpSigma_pos hq0 hq_lt1 hC₁) (lt_min (sigmaOf_pos
      (lt_min (schedTstar_pos _) (lt_min (GapCGlue.birthClock_pos hq0 two_pos _)
        (lt_min (GapC.Geo.swClock_pos _ _) hτ))) hℓ) (lt_min (by positivity) (lt_min (by linarith)
        (GapBIn.heatSigmaRun_pos ha hab hb q hq_lo hq_lt1 Nc hNc B0)))))

lemma sigmaAll_le_heat (B0 : ℕ) (Cθ C₁ τ ℓ : ℝ) :
    sigmaAll ha hab hb q hq_lo hq_lt1 Nc hNc B0 Cθ C₁ τ ℓ ≤
      GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 Nc hNc B0 :=
  (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

lemma sigmaAll_le_heatRun (B0 : ℕ) (Cθ C₁ τ ℓ : ℝ) :
    sigmaAll ha hab hb q hq_lo hq_lt1 Nc hNc B0 Cθ C₁ τ ℓ ≤
      GapBIn.heatSigmaRun ha hab hb q hq_lo hq_lt1 Nc hNc B0 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))

lemma sigmaAll_le_geo (B0 : ℕ) (Cθ C₁ τ ℓ : ℝ) :
    sigmaAll ha hab hb q hq_lo hq_lt1 Nc hNc B0 Cθ C₁ τ ℓ ≤ GapC.geoSigma q (60 * (Freedman.BPar : ℝ))
      (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep q) :=
  (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- **Every named smallness condition below `sigmaAll`, for every horizon.** -/
theorem facts3_of_sigma {B0 : ℕ} {Cθ C₁ τ ℓ : ℝ} (hCθ : 0 < Cθ) (hC₁ : 0 < C₁) (hτ : 0 < τ)
    {Ex : ℝ → Prop} (hEx : ∀ t, 0 < t → t ≤ τ → Ex t) {σ_exec σ : ℝ}
    (hσe : σ_exec ≤ sigmaAll ha hab hb q hq_lo hq_lt1 Nc hNc B0 Cθ C₁ τ ℓ) (hσ0 : 0 < σ)
    (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)) :
    Facts3 H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 exp3_pos) B0 Cθ C₁ ℓ Ex := by
  have hq0 : 0 < q := by linarith
  have hCr := CrB_nn
  have hlt : σ < sigmaAll ha hab hb q hq_lo hq_lt1 Nc hNc B0 Cθ C₁ τ ℓ :=
    (lt_of_lt_of_le hσ_lt (min_le_left _ _)).trans_le hσe
  have s1 := hlt.le.trans (min_le_left _ _)
  have r1 := hlt.le.trans (min_le_right _ _)
  have s2 := r1.trans (min_le_left _ _)
  have r2 := r1.trans (min_le_right _ _)
  have s3 := r2.trans (min_le_left _ _)
  have r3 := r2.trans (min_le_right _ _)
  have s4 := r3.trans (min_le_left _ _)
  have s5 := r3.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨g1, g2, g3, g4⟩ := small3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H exp3_pos hCθ
    (by unfold KcB; positivity) (by positivity) (GapC.Geo.one_le_swCord one_le_BPar (by norm_num))
    (GapC.Geo.swSep_pos hq0) (Real.rpow_le_one hq0.le hq_lt1.le (by unfold Freedman.uPar; positivity)) s1
  obtain ⟨hc, hl⟩ := clock_lam_of_sigmaOf H (lt_min (schedTstar_pos _)
    (lt_min (GapCGlue.birthClock_pos hq0 two_pos _) (lt_min (GapC.Geo.swClock_pos _ _) hτ))) s3
  have hheat := GapB.heat_small_of_sigma ha hab hb q hq_lo hq_lt1 Nc hNc B0 σ hσ0
    (lt_of_lt_of_le hσ_lt (min_le_right _ _)) (hlt.trans_le (sigmaAll_le_heat ..)) H
  refine
    { install := g1
      quarter := g2
      rooms := g3
      small := sigmaSmall_of_sigma H (show 0 ≤ CrB from hCr) ?_ ?_ ?_ ?_ g4
      sharp := clock_le_sharpClock H hC₁ s2
      sched := fun s => (hc s).trans (min_le_left _ _)
      birth := (hc 0).trans ((min_le_right _ _).trans (min_le_left _ _))
      sweepClock := (hc 0).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      heatLam := hheat.1
      heatClock := hheat.2
      heatRun := GapBIn.heatRunSmall_band ha hab hb q hq_lo hq_lt1 Nc hNc B0 σ_exec σ hσ0 hσ_lt
        (hlt.le.trans (sigmaAll_le_heatRun ..)) H
      lam_le := hl
      extra := fun s => hEx _ (H.clock_pos s)
        ((hc s).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) }
  · change 3 * ((CrB + 1) * (2 * σ)) ≤ 1 / 1000
    rw [le_div_iff₀ (by positivity)] at s4
    linarith
  · change 2 * σ ≤ 1 - q
    linarith
  · change (1 / 4 : ℝ) ≤ 1 / 2
    norm_num
  · change (3 / 2 : ℝ) ≤ 4
    norm_num

/-- Reference parameters with the same numeric fields; only `σ` differs. -/
abbrev bandRef : ScaleParams :=
  mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc (stage0SigmaThresh a b / 2)
    (half_pos (stage0SigmaThresh_pos ha hab hb)) (half_lt_self (stage0SigmaThresh_pos ha hab hb))

lemma numEq_band (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)) :
    GapCRow.NumEq (bandRef ha hab hb q hq_lo hq_lt1 Nc hNc)
      (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fourth-sum ratio at the end of the sweep. -/
def kappaSw (q : ℝ) : ℝ := 3 / 8 * (1 + q ^ (1 - Freedman.deltaPar))

/-- Shifted cap at the end of the sweep: a quarter of the gain stays above it. -/
def rhoSw (P : ScaleParams) : ℝ := rhoMid P - GapALegalForm.capGain P.w P.ρ_shift / 4

/-- **The stage map of the execution over the band**, with all smallness discharged: what is left is
the schedule, the reset radius and the per-stage inputs `StageIn`. -/
def BandStageMap (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
    (Λ₀ C_ρ₀ C₁ C₀ K C_D Cθ : ℝ) : Prop :=
  ∀ (PrivCoord : Type) (PrivVal : PrivCoord → Type)
    (Qx Qmx : Multiscale.MasterRepair3.FamPred H PrivCoord PrivVal) (D : ExecDataM _ H PrivCoord PrivVal),
    (∀ ω s, SchedOK D ω s) → (∀ s : Fin H.m, D.resetRad s = stdRad H K s) →
    (∀ ω (s : Fin H.m) st_in prevCuts,
      bufC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
        (profile3 q hq_lo hq_lt1 exp3_pos) (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep q)
        (ExtraQ (profile3 q hq_lo hq_lt1 exp3_pos) Qx) s ω st_in prevCuts →
      StageIn D ω s st_in prevCuts (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
        (profile3 q hq_lo hq_lt1 exp3_pos)
        (GapCLegal.stdScales H (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep q))
        (GapAJoin.coreMG Λ₀ (1 / 2) CrB) Λ₀ C_ρ₀ (kappaSw q)
        (rhoSw (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)) C₁ C₀ C_D
        (budget3 H exp3 Cθ s) ∧
      Qmx (s + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts)) →
    StageMap (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 exp3_pos) (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep q)
      (C₁ + 1) Qx Qmx D

/-- **The constants after `q`.** For given constants `Λ₀, C_ρ₀, C₁` of the sweep end, the reset theorem
returns `C₀, K, C_b, C_D`; then `Cθ` is chosen above `C_b` and above any further constant `Cx`; last
one `σ_exec`, for any further clock condition `Ex` and any `λ` bound `ℓ`. -/
theorem exists_after_q (B0 : ℕ) {Λ₀ C_ρ₀ C₁ : ℝ} (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀) (hC₁ : 0 ≤ C₁) :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧ ∀ Cx : ℝ, ∃ Cθ : ℝ, 0 < Cθ ∧ C_b ≤ Cθ ∧
      Cx ≤ Cθ ∧ 8 ≤ Cθ * Real.sqrt q ∧ ∀ (ℓ : ℝ) (Ex : ℝ → Prop), 0 < ℓ → (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex t) →
      ∃ σ_exec : ℝ, 0 < σ_exec ∧
        σ_exec ≤ GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 Nc hNc B0 ∧
        σ_exec ≤ GapC.geoSigma q (60 * (Freedman.BPar : ℝ)) (GapC.Geo.swCord Freedman.BPar 4096)
          (GapC.Geo.swSep q) ∧
        ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
          (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)),
          Facts3 H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
            (profile3 q hq_lo hq_lt1 exp3_pos) B0 Cθ (C₁ + 1) ℓ Ex ∧
          BandStageMap ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H Λ₀ C_ρ₀ C₁ C₀ K C_D Cθ := by
  have hq0 : 0 < q := by linarith
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 Nc hNc
  have hgain : 0 < GapALegalForm.capGain P₀.w P₀.ρ_shift :=
    GapALegalForm.capGain_pos P₀.hw_pos (by linarith [P₀.hw_lt_quarter]) (by linarith [P₀.hρ_lo]) P₀.hρ_lt1
  have hκ0 : 0 ≤ kappaSw q := by
    have := Real.rpow_nonneg hq0.le (1 - Freedman.deltaPar); unfold kappaSw; positivity
  obtain ⟨C₀, K, C_b, C_D, h1, h2, h3, h4, hmap⟩ := stageMap_of_inputs P₀.c_r P₀.c_A
    (GapAJoin.coreMG Λ₀ (1 / 2) CrB) P₀.C_A P₀.M_aux P₀.C_r P₀.ρ_shift P₀.C_met P₀.c_ell Λ₀ C_ρ₀
    (kappaSw q) (kappaMid q) (rhoSw P₀) (rhoMid P₀) C₁ (C₁ + 1) P₀.hcr_pos P₀.hcA_pos
    (GapAJoin.coreMG_nonneg hΛ₀ (by norm_num) CrB_nn) (P₀.hcA_pos.le.trans P₀.hcA_le) P₀.hMaux_pos.le
    (P₀.hcr_pos.le.trans P₀.hcr_le) (by linarith [P₀.hρ_lo]) P₀.hρ_lt1 P₀.hcell_pos hΛ₀ hCρ₀ hκ0
    (kappaSw_lt_kappaMid hq0 hq_lt1) (by unfold rhoSw; linarith) hC₁ (by linarith)
  refine ⟨C₀, K, C_b, C_D, h1, h2, h3, h4, fun Cx => ?_⟩
  have h8 : 8 ≤ max (max C_b Cx) 10 * Real.sqrt q := by
    have hs : (4 / 5 : ℝ) ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by linarith)
    have := le_max_right (max C_b Cx) 10
    nlinarith
  have hCθ : 0 < max (max C_b Cx) 10 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb' : C_b ≤ max (max C_b Cx) 10 := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨max (max C_b Cx) 10, hCθ, hb', (le_max_right _ _).trans (le_max_left _ _), h8, ?_⟩
  intro ℓ Ex hℓ hEx
  obtain ⟨τ, hτ, hE⟩ := exists_clock_of_eventually hEx
  refine ⟨sigmaAll ha hab hb q hq_lo hq_lt1 Nc hNc B0 (max (max C_b Cx) 10) (C₁ + 1) τ ℓ,
    sigmaAll_pos ha hab hb q hq_lo hq_lt1 Nc hNc B0 hCθ (by linarith) hτ hℓ, sigmaAll_le_heat ..,
    sigmaAll_le_geo .., fun σ hσ0 hσ_lt H => ?_⟩
  have F := facts3_of_sigma ha hab hb q hq_lo hq_lt1 Nc hNc (B0 := B0) (ℓ := ℓ) hCθ
    (by linarith : 0 < C₁ + 1) hτ hE le_rfl hσ0 hσ_lt H
  refine ⟨F, fun PrivCoord PrivVal Qx Qmx D hO hrad hin => ?_⟩
  exact hmap _ H le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl _ _ _ _ exp3
    _ PrivCoord PrivVal Qx Qmx D F.small F.rooms exp3_le
    exp3_le_half hb' (show (0 : ℝ) ≤ 4 by norm_num)
    (show 2 * (4 : ℝ) ≤ max (max C_b Cx) 10 * Real.sqrt q by linarith) hO hrad hin

end AfterQ

/-! ## 4. The whole chain -/

/-- Clock conditions and margins of the commit rows at the clock `t`. -/
def CommitClock (P : ScaleParams) (C_out C₀ C_D t : ℝ) : Prop :=
  HeatExec.HeatEntryClockOK P t ∧ GapCRow.RowSmall P t ∧ GapCRow.RowTail P t ∧
    GapCRow.Margins P C_out C₀ C_D (kappaMid P.q) (rhoMid P) t

/-- **All constants of the assembly in one order.**

1. `B = BPar`, `Nc = 4096`, `C_tile = schedC B`, `A_pass = aPass3 Cin`, `C_pre = cPre3 a b CH Cin`: before
   `q`, from the band and the entering row caps `CH`, `Cin`.
2. `q₀`; for `q ≥ q₀` the Gronwall condition holds for every `σ`, hence the tile thresholds exist.
3. `B0`, `Λ₀, C_ρ₀, C₁` of the sweep end and `C_out` of the heat outcome; then `C₀, K, C_b, C_D` of the
   first reset; then `Cx, C₀', C_D'` (constants of the second reset), which may depend on all of these;
   then `Cθ ≥ Cx`.
4. `σ_exec`, last, for any further clock condition `Ex` and `λ` bound `ℓ`.

Below `σ_exec`, for every horizon: `Facts3`, the clock conditions and margins of the commit rows, the
constants of the row induction, and the stage map. -/
theorem exists_constants3 {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin : ℝ}
    (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1), q₀ ≤ q →
      (∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
        let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ hσ0 hσ_lt
        OrdinaryTile.scalarCwS (cPre3 a b CH Cin) P.c_r P.C_r P.c_A P.C_A *
          (22 + Real.log (schedC Freedman.BPar)) * P.w < P.d_col / 4) ∧
      OrdinaryTile.GapACond.UniformTileThresholdsM ha hab hb q hq_lo hq_lt1 4096 (by norm_num)
        (cPre3 a b CH Cin) (schedC Freedman.BPar) Freedman.BPar (aPass3 Cin) ∧
      ∀ (B0 : ℕ) (Λ₀ C_ρ₀ C₁ C_out : ℝ), 0 ≤ Λ₀ → 0 ≤ C_ρ₀ → 0 ≤ C₁ →
      ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ Cx C₀' C_D' : ℝ, ∃ Cθ : ℝ, 0 < Cθ ∧ C_b ≤ Cθ ∧ Cx ≤ Cθ ∧ 8 ≤ Cθ * Real.sqrt q ∧
      ∀ (ℓ : ℝ) (Ex : ℝ → Prop), 0 < ℓ → (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex t) →
      ∃ σ_exec : ℝ, 0 < σ_exec ∧
        σ_exec ≤ GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 4096 (by norm_num) B0 ∧
        σ_exec ≤ GapC.geoSigma q (60 * (Freedman.BPar : ℝ)) (GapC.Geo.swCord Freedman.BPar 4096)
          (GapC.Geo.swSep q) ∧
        ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
          (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)),
          Facts3 H (incl3 ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)
            (profile3 q hq_lo hq_lt1 exp3_pos) B0 Cθ (C₁ + 1) ℓ Ex ∧
          (∀ s, CommitClock (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)
            C_out C₀' C_D' (H.clock s)) ∧
          (∀ s, ∃ h : H.clock s ∈ Clk,
            let R := rowR (parB ha hab hb (Ap := aPass3 Cin)
              (by linarith [aPass3_ge_one hCin])) hCH hCin ⟨H.clock s, h⟩
            R.g ≤ aPass3 Cin ∧ R.W₀ / R.m ≤ aPass3 Cin ∧ R.Λ ≤ 1 ∧ R.W₀ ≤ 2 * (Cin + 2) ∧
              R.H₀ ≤ 2 * (CH + 1) * H.clock s ^ (1 + Freedman.deltaPar) ∧ 15 * 4096 * R.η ≤ 1 / 2) ∧
          BandStageMap ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt H Λ₀ C_ρ₀ C₁ C₀ K
            C_D Cθ := by
  have hN : 1 ≤ 4096 := by norm_num
  have hAp : 0 ≤ aPass3 Cin := by linarith [aPass3_ge_one hCin]
  obtain ⟨q₀, h1, h2, hG⟩ := GapA.mkMultiscale_gronwall ha hab hb 4096 hN (cPre3 a b CH Cin)
    (schedC Freedman.BPar)
  refine ⟨q₀, h1, h2, fun q hq_lo hq_lt1 hq => ⟨hG q hq_lo hq_lt1 hq, ?_, ?_⟩⟩
  · exact OrdinaryTile.GapACond.uniformTileThresholdsM_of_gronwall ha hab hb q hq_lo hq_lt1 4096 hN _ _ _ _
      (by unfold Freedman.BPar; norm_num) (cPre3_ge_one ha hab hb hCH hCin) (aPass3_ge_one hCin)
      (one_le_schedC _) (hG q hq_lo hq_lt1 hq)
  intro B0 Λ₀ C_ρ₀ C₁ C_out hΛ₀ hCρ₀ hC₁
  have hq0 : 0 < q := by linarith
  obtain ⟨C₀, K, C_b, C_D, g1, g2, g3, g4, hrest⟩ :=
    exists_after_q ha hab hb q hq_lo hq_lt1 4096 hN B0 hΛ₀ hCρ₀ hC₁
  refine ⟨C₀, K, C_b, C_D, g1, g2, g3, g4, fun Cx C₀' C_D' => ?_⟩
  obtain ⟨Cθ, k1, k2, k3, k4, hrest⟩ := hrest Cx
  refine ⟨Cθ, k1, k2, k3, k4, fun ℓ Ex hℓ hEx => ?_⟩
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 4096 hN with hP₀
  have hκ0 : 0 ≤ kappaMid q := by
    have := Real.rpow_nonneg hq0.le (1 - Freedman.deltaPar); unfold kappaMid; positivity
  obtain ⟨t₀, ht₀, -, hrows⟩ := GapCRow.exists_commit_thresh P₀ (C_out := C_out) (C₀ := C₀') (C_D := C_D')
    hκ0 (kappaMid_lt hq0 hq_lt1) (rhoMid_lt P₀).2
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ t₀ :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT ht₀) fun _ h => h.2
  obtain ⟨σ_exec, m1, m2, m3, hfin⟩ := hrest ℓ _ hℓ (hEx.and (hle.and
    ((passConst_band ha hab hb hCH hCin hAp).and (rowCaps_small (parB ha hab hb hAp) hCH hCin))))
  refine ⟨σ_exec, m1, m2, m3, fun σ hσ0 hσ_lt H => ?_⟩
  obtain ⟨F, hmap⟩ := hfin σ hσ0 hσ_lt H
  refine ⟨{ F with extra := fun s => (F.extra s).1 }, fun s => ?_, fun s => ?_, hmap⟩
  · exact hrows _ (numEq_band ha hab hb q hq_lo hq_lt1 4096 hN σ_exec σ hσ0 hσ_lt) _ (H.clock_pos s)
      (F.extra s).2.1
  · have h : H.clock s ∈ Clk := ⟨H.clock_pos s, H.clock_le_one s⟩
    obtain ⟨n1, n2⟩ := (F.extra s).2.2.1 h
    obtain ⟨n3, n4, n5, n6⟩ := (F.extra s).2.2.2 h
    exact ⟨h, n1, n2, n3, n4, n5, n6⟩

/-! ## 5. The conditions of the sweep, with the thresholds put in -/

open Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapACond in
/-- The single-tile bound of `UniformTileThresholdsM` for every tile of one horizon, with no
condition on the clock or on `λ` left. -/
def TileBoundAt {P : ScaleParams} (H : HorizonConfig P) (C_pre C_tile : ℝ) (B_cap : ℕ) (A_pass : ℝ) :
    Prop :=
  ∀ [FeedFam] {s l : ℕ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool), T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
    (∀ k < T.numSlots, ∀ ω : TileOmega P H T,
      (GapACond.runTilePrefix T st0 initSign A_pass k ω).stopped = false →
      TilePrestateCondP P H T A_pass C_pre (GapACond.runTilePrefix T st0 initSign A_pass k ω)) →
    (∀ i ∈ T.Q_test, i ∈ (GapACond.initTileExecState T st0 initSign).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (GapACond.initTileExecState T st0 initSign))
        (tileDiagU T (GapACond.initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
    (GapACond.tileP T).eventProb (GapACond.tileNumFailEvent T st0 initSign A_pass) ≤
      Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10))))

/-- **Smallness facts of the tiles, the row induction and the form estimate** on one horizon. `R₀`,
`R`, `η`: box of the coordinates; `κ`: box of `sweepEnd_A`. -/
structure SweepFacts3 {P : ScaleParams} (H : HorizonConfig P) (p : RowPar) {CH Cin : ℝ} (hCH : 0 ≤ CH)
    (hCin : 0 ≤ Cin) (C_pre A_pass R₀ R η κ : ℝ) : Prop where
  tile : TileBoundAt H C_pre (schedC Freedman.BPar) Freedman.BPar A_pass
  coord : OrdinaryTile.GapAPre.CoordSmall P H η
  room : OrdinaryTile.GapAPre.SweepRoomSmall P H R₀ R
  tileSmall : ∀ {s l : ℕ} (T : OrdinaryTile.TileConfig P H s l), T.B_cap ≤ Freedman.BPar →
    OrdinaryTile.GapAPre.TileSmall T A_pass (P.C_A + 3) ∧ OrdinaryTile.GapAPre.ConvSmall T R η ∧
      OrdinaryTile.GapAPre.ConvSmall T R (2 * η)
  row : ∀ s, ∃ h : H.clock s ∈ Clk, GapALegal.RowSmall p hCH hCin ⟨H.clock s, h⟩ ∧
    (rowR p hCH hCin ⟨H.clock s, h⟩).g ≤ A_pass ∧
    (rowR p hCH hCin ⟨H.clock s, h⟩).W₀ / (rowR p hCH hCin ⟨H.clock s, h⟩).m ≤ A_pass
  rowClock : ∀ s, GapAJoin.RowClock P (H.clock s)
  lam_one : H.lam ≤ 1
  lam_half : 4 * H.lam * (P.C_r + 1) ≤ 1
  /-- Constants of the form estimate: `SiteFit` with error `t^(aStar/2)`, and the box `κ`. -/
  site : ∀ s, ∃ c : GapALegalForm.SiteConst, c.Ma = H.lam ∧ c.Cr = P.C_r + 1 ∧ c.m = P.c_A ∧
    c.e = H.clock s ^ (5000 : ℕ) ∧ c.εc ≤ H.clock s ^ (Freedman.aStarPar / 2) ∧
    (2 * c.Ma * c.Cr + H.clock s * c.Cr ^ 2) +
      c.ηc (H.clock s) * (1 + (2 * c.Ma * c.Cr + H.clock s * c.Cr ^ 2)) ≤ κ

/-- The row parameters used here; `Ap = A_pass`. -/
abbrev parB3 {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {Cin : ℝ} (hCin : 0 ≤ Cin) : RowPar :=
  parB ha hab hb (Ap := aPass3 Cin) (by linarith [aPass3_ge_one hCin])

/-- `A_pass` meets the two bounds of `GapALegal.runInputs_sched`. -/
lemma aPass3_row {Cin : ℝ} (hCin : 0 ≤ Cin) :
    (1 + (CrB + CrB / (1 / 2))) / min (1 / 2 : ℝ) 1 ≤ aPass3 Cin ∧
      (2 * Cin + 1) / min (1 / 2 : ℝ) 1 ≤ aPass3 Cin := by
  have := CrB_nn
  rw [min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  unfold aPass3
  constructor
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- **The row parameters of the band are those of `GapALegal.runInputs_sched`.** -/
lemma rowParOf_band {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
    (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ_exec σ : ℝ) (hσ0 : 0 < σ)
    (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)) {Ap : ℝ} (hAp : 0 ≤ Ap)
    (hC : 0 ≤ schedC Freedman.BPar)
    (hD : 0 ≤ rowCD (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)) :
    rowParOf (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) (schedC Freedman.BPar)
      (rowCD (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)) Ap hC hD hAp =
      parB ha hab hb hAp := by
  have h1 : rowCD (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) = 2 + 2 * (9 + CrB) := by
    change 2 + 2 * ((2 + 3) + 2 + 1 + 1 + CrB) = _
    ring
  have h2 : 2 * (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt).C_met = 4 := by
    change (2 : ℝ) * 2 = 4; norm_num
  unfold rowParOf
  simp only [h1, h2]
  rfl

/-- **Joint satisfiability of all named numeric conditions.** One choice of the constants in the order
of `exists_constants3`, and one `σ_exec > 0`, such that for all `σ < σ_exec` and every horizon the
conditions of the buffers, the geometry, the heat trials (`Facts3`), the commit rows (`CommitClock`),
the tiles, the row induction and the form estimate (`SweepFacts3`) hold, and the stage map of the
execution follows from `StageIn`. `Ex` and `ℓ` remain free for conditions not known here. -/
theorem exists_constants3_run {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin : ℝ}
    (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1), q₀ ≤ q →
      (∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
        let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ hσ0 hσ_lt
        OrdinaryTile.scalarCwS (cPre3 a b CH Cin) P.c_r P.C_r P.c_A P.C_A *
          (22 + Real.log (schedC Freedman.BPar)) * P.w < P.d_col / 4) ∧
      ∀ (B0 : ℕ) (Λ₀ C_ρ₀ C₁ C_out R₀ R η κ : ℝ), 0 ≤ Λ₀ → 0 ≤ C_ρ₀ → 0 ≤ C₁ → 0 ≤ R₀ →
        R₀ + 1 ≤ R → 0 < η → η ≤ 1 / 16 → 0 < κ →
      ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ Cx C₀' C_D' : ℝ, ∃ Cθ : ℝ, 0 < Cθ ∧ C_b ≤ Cθ ∧ Cx ≤ Cθ ∧ 8 ≤ Cθ * Real.sqrt q ∧
      ∀ (ℓ : ℝ) (Ex : ℝ → Prop), 0 < ℓ → (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex t) →
      ∃ σ_exec : ℝ, 0 < σ_exec ∧
        σ_exec ≤ GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 4096 (by norm_num) B0 ∧
        σ_exec ≤ GapC.geoSigma q (60 * (Freedman.BPar : ℝ)) (GapC.Geo.swCord Freedman.BPar 4096)
          (GapC.Geo.swSep q) ∧
        ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
          (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)),
          Facts3 H (incl3 ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)
            (profile3 q hq_lo hq_lt1 exp3_pos) B0 Cθ (C₁ + 1) ℓ Ex ∧
          (∀ s, CommitClock (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)
            C_out C₀' C_D' (H.clock s)) ∧
          SweepFacts3 H (parB3 ha hab hb hCin) hCH hCin (cPre3 a b CH Cin) (aPass3 Cin) R₀ R η κ ∧
          BandStageMap ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt H Λ₀ C_ρ₀ C₁ C₀ K
            C_D Cθ := by
  obtain ⟨q₀, h1, h2, h⟩ := exists_constants3 ha hab hb hCH hCin
  refine ⟨q₀, h1, h2, fun q hq_lo hq_lt1 hq => ?_⟩
  obtain ⟨hG, ⟨t₁, l₁, ht₁, hl₁, hT⟩, h⟩ := h q hq_lo hq_lt1 hq
  refine ⟨hG, fun B0 Λ₀ C_ρ₀ C₁ C_out R₀ R η κ k1 k2 k3 k4 k5 k6 k7 k9 => ?_⟩
  obtain ⟨C₀, K, C_b, C_D, g1, g2, g3, g4, h⟩ := h B0 Λ₀ C_ρ₀ C₁ C_out k1 k2 k3
  refine ⟨C₀, K, C_b, C_D, g1, g2, g3, g4, fun Cx C₀' C_D' => ?_⟩
  obtain ⟨Cθ, m1, m2, m3, m4, h⟩ := h Cx C₀' C_D'
  refine ⟨Cθ, m1, m2, m3, m4, fun ℓ Ex hℓ hEx => ?_⟩
  obtain ⟨l₂, hl₂, E₂, hE₂, hS⟩ := exists_tile_small Freedman.BPar (A := aPass3 Cin) (C0 := 2 + 3)
    (by linarith [aPass3_ge_one hCin]) (by norm_num) k4 k5 k6 k7
  have hCr := CrB_nn
  obtain ⟨δ, hδ, hsite⟩ := exists_site_thresh (Cr := CrB + 1) (m := 1 / 2) (by linarith) (by norm_num) k9
  obtain ⟨t₃, ht₃, hrc⟩ := GapAJoin.exists_rowClock q _ 4096 (by linarith) hq_lt1
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)).hd_col_pos
  obtain ⟨t₂, ht₂, -, hrow⟩ := row_small (parB3 ha hab hb hCin) hCH hCin
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  obtain ⟨σ_exec, n1, n2, n3, h⟩ := h (min ℓ (min l₁ (min l₂ (min δ (1 / (4 * (CrB + 1))))))) _
    (lt_min hℓ (lt_min hl₁ (lt_min hl₂ (lt_min hδ (by positivity)))))
    (hEx.and ((small ht₁).and (hE₂.and ((small ht₂).and ((small ht₃).and hsite)))))
  refine ⟨σ_exec, n1, n2, n3, fun σ hσ0 hσ_lt H => ?_⟩
  obtain ⟨F, hc, hr, hm⟩ := h σ hσ0 hσ_lt H
  have L := F.lam_le
  have L1 := L.trans (min_le_right _ _)
  have L2 := L1.trans (min_le_right _ _)
  obtain ⟨s1, s2, s3⟩ := hS _ rfl rfl rfl H (L2.trans (min_le_left _ _)) fun s => (F.extra s).2.2.1
  refine ⟨{ F with lam_le := L.trans (min_le_left _ _), extra := fun s => (F.extra s).1 }, hc, ?_, hm⟩
  have L3 := L2.trans (min_le_right _ _)
  have L4 : 4 * H.lam * (CrB + 1) ≤ 1 := by
    have := L3.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨?_, s1, s2, fun T hB => s3 T hB, fun s => ?_,
    fun s => hrc _ _ rfl rfl rfl (H.clock_pos s) (F.extra s).2.2.2.2.1, ?_, L4,
    fun s => (F.extra s).2.2.2.2.2 H.lam (OrdinaryTile.GapAPre.lam_nonneg H) (L3.trans (min_le_left _ _))⟩
  · intro _ s l T st0 sg b1 b2 b3 b4 b5
    exact hT σ hσ0 (hσ_lt.trans_le (min_le_right _ _)) T st0 sg b1 b2 b3 (F.extra s).2.1
      (L1.trans (min_le_left _ _)) b4 b5
  · obtain ⟨h, r1, r2, -⟩ := hr s
    exact ⟨h, hrow ⟨_, h⟩ (F.extra s).2.2.2.1, r1, r2⟩
  · have := mul_nonneg (OrdinaryTile.GapAPre.lam_nonneg H) hCr
    linarith [OrdinaryTile.GapAPre.lam_nonneg H]

end

end Anderson3D.FullAssemblyRepaired3
