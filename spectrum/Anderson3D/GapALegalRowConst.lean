import Anderson3D.GapALegalRowPrefix

/-!
# Part A, O3: explicit row constants and smallness for a small clock

`rowK p t`, `rowR p CH Cin t` are the constants of the row lemmas as functions of the clock `t`. They
do not depend on `q`, which enters only through `3/4 ≤ q`. The caps `Λ`, `H₀`, `W₀` of the induction
over the tiles are twice the sum of the entering cap, the increments and the tails; the conversion
errors are relative, so they fit into the factor `2`.

* `ExpG`: functions of `t` below `C exp (a / t)`; `ExpG.tail`: they are beaten by `exp (-c t^-4)`.
* `rowK_tails`: all tail terms are below any power of `t`.
* `rowR_close`: `lag_small`, `fourth_small`, `pair_small` of `RunInputs`.
* `row_small`: sizes of the caps and all smallness conditions below one clock `t₀`.
-/

namespace Anderson3D.GapALegal

open scoped BigOperators Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Filter
open AndersonTools

noncomputable section

/-- Clocks. -/
abbrev Clk := Set.Ioc (0 : ℝ) 1

/-! ## 1. Functions of exponential growth in `1 / t` -/

/-- Nonnegative and at most `C exp (a / t)`. -/
def ExpG (f : Clk → ℝ) : Prop :=
  ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ t : Clk, 0 ≤ f t ∧ f t ≤ C * Real.exp (a / t)

namespace ExpG

variable {f g : Clk → ℝ}

lemma const {c : ℝ} (hc : 0 ≤ c) : ExpG fun _ => c :=
  ⟨c, 0, hc, le_rfl, fun t => ⟨hc, by simp⟩⟩

lemma exp {a : ℝ} (ha : 0 ≤ a) : ExpG fun t => Real.exp (a / t) :=
  ⟨1, a, zero_le_one, ha, fun t => ⟨(Real.exp_pos _).le, by rw [one_mul]⟩⟩

lemma mono (hg : ExpG g) (h : ∀ t, 0 ≤ f t ∧ f t ≤ g t) : ExpG f := by
  obtain ⟨C, a, hC, ha, hb⟩ := hg
  exact ⟨C, a, hC, ha, fun t => ⟨(h t).1, (h t).2.trans (hb t).2⟩⟩

lemma add (hf : ExpG f) (hg : ExpG g) : ExpG fun t => f t + g t := by
  obtain ⟨C, a, hC, ha, hb⟩ := hf
  obtain ⟨C', a', hC', ha', hb'⟩ := hg
  refine ⟨C + C', a + a', by positivity, by positivity, fun t => ⟨add_nonneg (hb t).1 (hb' t).1, ?_⟩⟩
  have ht : (0 : ℝ) < t := t.2.1
  have h1 : Real.exp (a / t) ≤ Real.exp ((a + a') / t) := Real.exp_le_exp.2 (by gcongr; linarith)
  have h2 : Real.exp (a' / t) ≤ Real.exp ((a + a') / t) := Real.exp_le_exp.2 (by gcongr; linarith)
  rw [add_mul]
  exact add_le_add ((hb t).2.trans (mul_le_mul_of_nonneg_left h1 hC))
    ((hb' t).2.trans (mul_le_mul_of_nonneg_left h2 hC'))

lemma mul (hf : ExpG f) (hg : ExpG g) : ExpG fun t => f t * g t := by
  obtain ⟨C, a, hC, ha, hb⟩ := hf
  obtain ⟨C', a', hC', ha', hb'⟩ := hg
  refine ⟨C * C', a + a', by positivity, by positivity, fun t => ⟨mul_nonneg (hb t).1 (hb' t).1, ?_⟩⟩
  have e : C * C' * Real.exp ((a + a') / t) = C * Real.exp (a / t) * (C' * Real.exp (a' / t)) := by
    rw [add_div, Real.exp_add]; ring
  rw [e]
  exact mul_le_mul (hb t).2 (hb' t).2 (hb' t).1 (by positivity)

lemma pow (hf : ExpG f) (n : ℕ) : ExpG fun t => f t ^ n := by
  induction n with
  | zero => simpa using const zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Negative powers of the clock. -/
lemma rpow_neg {y : ℝ} (hy : 0 ≤ y) : ExpG fun t => (t : ℝ) ^ (-y) := by
  refine (exp hy).mono fun t => ⟨Real.rpow_nonneg t.2.1.le _, ?_⟩
  have ht : (0 : ℝ) < t := t.2.1
  rw [Real.rpow_def_of_pos ht]
  refine Real.exp_le_exp.2 ?_
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
  rw [Real.log_inv] at h1
  calc Real.log t * -y = -Real.log t * y := by ring
    _ ≤ (t : ℝ)⁻¹ * y := mul_le_mul_of_nonneg_right (by linarith) hy
    _ = y / t := by ring

lemma clk : ExpG fun t => (t : ℝ) := (const zero_le_one).mono fun t => ⟨t.2.1.le, t.2.2⟩

/-- **Exponential growth in `1 / t` is beaten by `exp (-c t^-4)`**, with any power of `t` to spare. -/
theorem tail (hf : ExpG f) {c : ℝ} (hc : 0 < c) (M : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk,
    f ⟨t, h⟩ * Real.exp (-(c * t ^ (-4 : ℝ))) ≤ t ^ M := by
  obtain ⟨C, a, hC, ha, hb⟩ := hf.mul (rpow_neg (abs_nonneg M))
  have hpos : 0 < c / (C + a + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with t ht h
  have ht0 : (0 : ℝ) < t := h.1
  have h1 := (hb ⟨t, h⟩).2
  have h2 : C * Real.exp (a / t) * Real.exp (-(c * t ^ (-4 : ℝ))) ≤ 1 := by
    have h3 : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
    have h4 : C + a / t + -(c * t ^ (-4 : ℝ)) ≤ 0 := by
      have e4 : t ^ (-4 : ℝ) = (t⁻¹) ^ 4 := by
        rw [Real.rpow_neg ht0.le, inv_pow]; norm_num
      have hx : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 h.2
      have h5 : (C + a + 1) * t ≤ c := by
        have := (lt_div_iff₀ (by positivity)).1 ht.2; linarith
      have h6 : C + a + 1 ≤ c * t⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ ht0]; exact h5
      have h7 : t⁻¹ * (c * t⁻¹) ≤ c * (t⁻¹) ^ 4 := by
        have : (t⁻¹) ^ 2 ≤ (t⁻¹) ^ 4 := pow_le_pow_right₀ hx (by norm_num)
        nlinarith
      have h8 : t⁻¹ * (C + a + 1) ≤ t⁻¹ * (c * t⁻¹) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      have h9 : C ≤ t⁻¹ * C := by nlinarith
      rw [e4, div_eq_mul_inv]
      nlinarith
    calc _ ≤ Real.exp C * Real.exp (a / t) * Real.exp (-(c * t ^ (-4 : ℝ))) := by gcongr
      _ = Real.exp (C + a / t + -(c * t ^ (-4 : ℝ))) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := Real.exp_le_one_iff.2 h4
  have h3 : f ⟨t, h⟩ * t ^ (-|M|) * Real.exp (-(c * t ^ (-4 : ℝ))) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
  have h4 : t ^ (-|M|) * t ^ |M| = 1 := by rw [← Real.rpow_add ht0]; simp
  have h5 : t ^ |M| ≤ t ^ M := Real.rpow_le_rpow_of_exponent_ge ht0 h.2 (le_abs_self M)
  have h6 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht0.le |M|)
  calc _ = f ⟨t, h⟩ * t ^ (-|M|) * Real.exp (-(c * t ^ (-4 : ℝ))) * t ^ |M| := by
        linear_combination (-(f ⟨t, h⟩ * Real.exp (-(c * t ^ (-4 : ℝ))))) * h4
    _ ≤ t ^ M := by linarith

end ExpG

/-- Small powers of the clock. -/
lemma clk_pow_small {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ y ≤ ε := by
  have h1 : Tendsto (fun t : ℝ => t ^ y) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 y (Or.inr hy.le)).tendsto
    rw [Real.zero_rpow hy.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact h1.eventually (ge_mem_nhds hε)

/-! ## 2. The row constants -/

/-- Constants which do not depend on the clock: the coordinate caps, the metric constant, the tile
constant `CT`, a bound `CD` of the diagonal change and the passive cap `Ap`. -/
structure RowPar where
  cr : ℝ
  Cr : ℝ
  cA : ℝ
  CA : ℝ
  Cmet : ℝ
  CT : ℝ
  CD : ℝ
  Ap : ℝ
  cr_pos : 0 < cr
  Cr_nn : 0 ≤ Cr
  cA_pos : 0 < cA
  CA_nn : 0 ≤ CA
  Cmet_nn : 0 ≤ Cmet
  CT_nn : 0 ≤ CT
  CD_nn : 0 ≤ CD
  Ap_nn : 0 ≤ Ap

namespace RowPar

variable (p : RowPar)

/-- Rate constant. -/
def c₀ : ℝ := 3 / 4 * min p.cr 12
lemma c₀_pos : 0 < p.c₀ := mul_pos (by norm_num) (lt_min p.cr_pos (by norm_num))
lemma c₀_le : p.c₀ ≤ 12 := by
  have := min_le_right p.cr 12
  unfold c₀; linarith

end RowPar

variable (p : RowPar)

/-- **Row constants at the clock `t`.** -/
def rowK (t : Clk) : RowConst where
  t := t
  c := p.c₀ * t
  b := p.Cmet * (t : ℝ) ^ (-(103 / 100 : ℝ))
  M_A := p.CA
  C_ρ := p.Cr + p.Cr / p.cA
  B_D := p.CD
  A_out := 2 / (p.c₀ * t) + p.Ap
  N := p.CT * (t : ℝ) ^ (-40 : ℝ)
  Δ := 3 * (p.CT * (t : ℝ) ^ (-7 : ℝ))
  ht := t.2.1
  hc := mul_pos p.c₀_pos t.2.1
  hc12 := by have := p.c₀_le; have := p.c₀_pos; have := t.2.1; have := t.2.2; nlinarith
  hMA := p.CA_nn
  hCρ := add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le)
  hBD := p.CD_nn
  hAout := add_nonneg (div_nonneg zero_le_two (mul_pos p.c₀_pos t.2.1).le) p.Ap_nn
  hN := mul_nonneg p.CT_nn (Real.rpow_nonneg t.2.1.le _)
  hΔ := mul_nonneg (by norm_num) (mul_nonneg p.CT_nn (Real.rpow_nonneg t.2.1.le _))

lemma expG_inv : ExpG fun t => ((t : ℝ))⁻¹ := by
  simpa [Real.rpow_neg_one] using ExpG.rpow_neg (y := 1) zero_le_one

lemma expG_g₀ : ExpG fun t => (rowK p t).g₀ := by
  have h := (ExpG.const (c := 2 / p.c₀) (div_nonneg zero_le_two p.c₀_pos.le)).mul expG_inv
  refine h.mono fun t => ⟨(rowK p t).g₀_pos.le, le_of_eq ?_⟩
  change 2 / (p.c₀ * t) = _
  rw [div_mul_eq_div_div, div_eq_mul_inv]

lemma expG_g : ExpG fun t => (rowK p t).g := by
  have h0 : 0 ≤ p.c₀ / 24 * p.Cmet := mul_nonneg (div_nonneg p.c₀_pos.le (by norm_num)) p.Cmet_nn
  refine ((expG_g₀ p).mul (ExpG.exp h0)).mono fun t => ⟨(rowK p t).g_pos.le, ?_⟩
  have ht : (0 : ℝ) < t := t.2.1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (rowK p t).g₀_pos.le
  change p.c₀ * t / 24 * (p.Cmet * (t : ℝ) ^ (-(103 / 100 : ℝ))) ≤ _
  have h1 : (t : ℝ) * (t : ℝ) ^ (-(103 / 100 : ℝ)) ≤ (t : ℝ)⁻¹ := by
    nth_rewrite 1 [← Real.rpow_one (t : ℝ)]
    rw [← Real.rpow_add ht, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge ht t.2.2 (by norm_num)
  calc _ = p.c₀ / 24 * p.Cmet * ((t : ℝ) * (t : ℝ) ^ (-(103 / 100 : ℝ))) := by ring
    _ ≤ p.c₀ / 24 * p.Cmet * (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by rw [div_eq_mul_inv (p.c₀ / 24 * p.Cmet)]

lemma expG_invν : ExpG fun t => 1 / (rowK p t).ν := by
  have h := (ExpG.const (c := 96 / p.c₀) (div_nonneg (by norm_num) p.c₀_pos.le)).mul expG_inv
  refine h.mono fun t => ⟨(div_pos one_pos (rowK p t).ν_pos).le, le_of_eq ?_⟩
  change 1 / (p.c₀ * t / 96) = _
  rw [one_div_div, div_mul_eq_div_div, div_eq_mul_inv]

lemma expG_Z : ExpG fun t => Zsum (rowK p t).ν := by
  have h1 := ExpG.const (c := 1) zero_le_one
  have h12 := (h1.add ((ExpG.const (c := 12) (by norm_num)).mul (expG_invν p))).pow 3
  have h2 := h1.add ((ExpG.const (c := 2) zero_le_two).mul (expG_invν p))
  refine (h12.mul h2).mono fun t => ⟨(rowK p t).Z_pos.le, ?_⟩
  have hν := (rowK p t).ν_pos
  generalize (rowK p t).ν = ν at hν ⊢
  have h3 : 1 / (1 - Real.exp (-(ν / 2))) ≤ 1 + 2 * (1 / ν) := by
    have h4 : 1 + ν / 2 ≤ Real.exp (ν / 2) := by linarith [Real.add_one_le_exp (ν / 2)]
    have h5 : Real.exp (-(ν / 2)) ≤ 1 / (1 + ν / 2) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) h4
    have h6 : (ν / 2) / (1 + ν / 2) ≤ 1 - Real.exp (-(ν / 2)) := by
      have : (ν / 2) / (1 + ν / 2) = 1 - 1 / (1 + ν / 2) := by field_simp; ring
      linarith
    refine (one_div_le_one_div_of_le (by positivity) h6).trans (le_of_eq ?_)
    field_simp
    ring
  unfold Zsum
  rw [div_eq_mul_one_div, show (12 : ℝ) / ν = 12 * (1 / ν) by ring]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The sum of the four tail constants. -/
def tailC (t : Clk) : ℝ :=
  (rowK p t).KU + (rowK p t).KH + (rowK p t).KS + 2 * (rowK p t).KW

/-- Sum of both tail prefactors. -/
def tailN (t : Clk) : ℝ := 4096 * Zsum (rowK p t).ν + (rowK p t).N

lemma expG_tail : ExpG fun t => tailC p t * tailN p t := by
  have h1 := ExpG.const (c := 1) zero_le_one
  have h2 := ExpG.const (c := 2) zero_le_two
  have hg0 := expG_g₀ p
  have hg := expG_g p
  have hZ := expG_Z p
  have hν := expG_invν p
  have hMA : ExpG fun t => (rowK p t).M_A := ExpG.const p.CA_nn
  have hCρ : ExpG fun t => (rowK p t).C_ρ :=
    ExpG.const (add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le))
  have hBD : ExpG fun t => (rowK p t).B_D := ExpG.const p.CD_nn
  have hAo : ExpG fun t => (rowK p t).A_out := hg0.add (ExpG.const p.Ap_nn)
  have hN : ExpG fun t => (rowK p t).N :=
    (ExpG.const p.CT_nn).mul (ExpG.rpow_neg (by norm_num : (0 : ℝ) ≤ 40))
  have hΔ : ExpG fun t => (rowK p t).Δ := (ExpG.const (by norm_num : (0 : ℝ) ≤ 3)).mul
    ((ExpG.const p.CT_nn).mul (ExpG.rpow_neg (by norm_num : (0 : ℝ) ≤ 7)))
  have ht : ExpG fun t => (rowK p t).t := ExpG.clk
  have hB : ExpG fun t => (rowK p t).B := hBD.add ((hBD.pow 2).mul hAo)
  have hBg := hB.mul (hg.pow 2)
  have hV : ExpG fun t => (rowK p t).V := (hMA.mul hg0).add hCρ
  have hKU : ExpG fun t => (rowK p t).KU := hMA.mul (hBg.mul hZ)
  have hKH : ExpG fun t => (rowK p t).KH := (((ht.pow 2).mul (hMA.pow 4)).mul (hg0.pow 3)).mul
    ((((ExpG.const (by norm_num : (0 : ℝ) ≤ 4)).mul hBg).mul (hN.mul hZ)).add hg)
  have hKS : ExpG fun t => (rowK p t).KS := (ht.mul (hMA.pow 2)).mul
    (((((h2.mul hg0).mul (hV.pow 2)).mul hBg).mul (hN.mul hZ)).add
      (((((h2.mul hV).mul hg0).mul hg).mul hKU).mul hZ) |>.add (((hV.pow 2).mul hg0).mul hg))
  have hKW : ExpG fun t => (rowK p t).KW := hMA.mul (((h1.add hν).mul hg).add
    (hBg.mul (((h1.add hΔ).mul ((h1.add hν).pow 2)).mul hZ)))
  exact (((hKU.add hKH).add hKS).add (h2.mul hKW)).mul
    (((ExpG.const (by norm_num : (0 : ℝ) ≤ 4096)).mul hZ).add hN)

/-- Separation of the edits from untested rows. -/
def rowRd (t : ℝ) : ℕ := Nat.ceil (t ^ (-5 : ℝ))

/-- **All tail terms are below any power of the clock**, for the tail of the sweep and for the tail
of one tile. -/
theorem rowK_tails (M : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk, ∀ τ : ℝ,
    (τ = runTau (rowK p ⟨t, h⟩) 4096 (rowRd t) ∨
      τ = (rowK p ⟨t, h⟩).N * Real.exp (-((rowK p ⟨t, h⟩).ν * t ^ (-5 : ℝ)))) →
    0 ≤ τ ∧ (rowK p ⟨t, h⟩).KU * τ ≤ t ^ M ∧ (rowK p ⟨t, h⟩).KH * τ ≤ t ^ M ∧
      (rowK p ⟨t, h⟩).KS * τ ≤ t ^ M ∧ 2 * (rowK p ⟨t, h⟩).KW * τ ≤ t ^ M := by
  have hc : 0 < p.c₀ / 192 := div_pos p.c₀_pos (by norm_num)
  filter_upwards [(expG_tail p).tail hc M] with t ht h τ hτ
  have ht0 : (0 : ℝ) < t := h.1
  have h1 := ht h
  set K := rowK p ⟨t, h⟩ with hK
  set E := Real.exp (-(p.c₀ / 192 * t ^ (-4 : ℝ))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hZ := K.Z_pos
  have hN := K.hN
  have hνt : K.ν / 2 * t ^ (-5 : ℝ) = p.c₀ / 192 * t ^ (-4 : ℝ) := by
    have e : t ^ (-4 : ℝ) = t * t ^ (-5 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]; norm_num
    rw [e]
    change p.c₀ * t / 96 / 2 * t ^ (-5 : ℝ) = _
    ring
  have hν := K.ν_pos
  have h5 := Real.rpow_pos_of_pos ht0 (-5 : ℝ)
  have hτ' : 0 ≤ τ ∧ τ ≤ tailN p ⟨t, h⟩ * E := by
    rcases hτ with rfl | rfl
    · unfold runTau
      refine ⟨by positivity, ?_⟩
      have h2 : Real.exp (-(K.ν / 2 * ((rowRd t : ℕ) : ℝ))) ≤ E := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [← hνt]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
      calc _ ≤ ((4096 : ℕ) : ℝ) * (Zsum K.ν * E) := by gcongr
        _ = 4096 * Zsum K.ν * E := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) hE0.le
    · refine ⟨by positivity, ?_⟩
      have h2 : Real.exp (-(K.ν * t ^ (-5 : ℝ))) ≤ E := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [← hνt]; exact mul_le_mul_of_nonneg_right (by linarith) h5.le
      calc _ ≤ K.N * E := mul_le_mul_of_nonneg_left h2 hN
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE0.le
  have k1 := K.KU_nonneg
  have k2 := K.KH_nonneg
  have k3 := K.KS_nonneg
  have k4 := K.KW_nonneg
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ tailC p ⟨t, h⟩ → x * τ ≤ t ^ M := fun x hx hx' =>
    calc x * τ ≤ tailC p ⟨t, h⟩ * (tailN p ⟨t, h⟩ * E) :=
          mul_le_mul hx' hτ'.2 hτ'.1 (hx.trans hx')
      _ ≤ t ^ M := by rw [← mul_assoc]; exact h1
  have hC : tailC p ⟨t, h⟩ = K.KU + K.KH + K.KS + 2 * K.KW := rfl
  exact ⟨hτ'.1, key _ k1 (by rw [hC]; linarith), key _ k2 (by rw [hC]; linarith),
    key _ k3 (by rw [hC]; linarith), key _ (by positivity) (by rw [hC]; linarith)⟩

/-! ## 3. The caps of the induction over the tiles -/

/-- Lower bound of `|A|`. -/
def RowPar.m₀ : ℝ := min p.cA 1
lemma RowPar.m₀_pos : 0 < p.m₀ := lt_min p.cA_pos one_pos
/-- Relative conversion constant. -/
def RowPar.cη : ℝ := 2 + 2 * (p.Cr + 1)
lemma RowPar.cη_pos : 0 < p.cη := by have := p.Cr_nn; unfold RowPar.cη; positivity
/-- Cap of the stored error. -/
def rowE (t : ℝ) : ℝ := min (t ^ (10 : ℝ)) (p.m₀ / (2 * p.cη))
/-- Additive conversion error of the lag. -/
def rowEU (t : ℝ) : ℝ := convU 1 (p.Cr + 1) p.m₀ p.CA t (rowE p t)

lemma rowE_nn {t : ℝ} (ht : 0 < t) : 0 ≤ rowE p t :=
  le_min (Real.rpow_nonneg ht.le _) (div_nonneg p.m₀_pos.le (by have := p.cη_pos; positivity))

lemma rowEU_nn {t : ℝ} (ht : 0 < t) : 0 ≤ rowEU p t := by
  have := rowE_nn p ht; have := p.Cr_nn; have := p.CA_nn; have := p.m₀_pos
  unfold rowEU convU convA; positivity

variable (CH Cin : ℝ)

/-- Cap of the lag. -/
def rowΛ (t : Clk) : ℝ := 2 * (4096 * (2 * (t : ℝ) ^ Freedman.sPar + rowEU p t) +
  (rowK p t).KU * runTau (rowK p t) 4096 (rowRd t))
/-- Cap of the fourth sum, for the entering cap `CH t^(1+δ)`. -/
def rowH (t : Clk) : ℝ := 2 * (CH * (t : ℝ) ^ (1 + Freedman.deltaPar) +
  4096 * (2 * (t : ℝ) ^ (1 + Freedman.deltaPar) * (t : ℝ) ^ (Freedman.kPar / 4)) +
  (rowK p t).KH * runTau (rowK p t) 4096 (rowRd t))
/-- Cap of the weighted pairs, for the entering cap `Cin`. -/
def rowW (t : Clk) : ℝ := 2 * (Cin + 4096 * (2 * (t : ℝ) ^ Freedman.sPar) +
  2 * (rowK p t).KW * runTau (rowK p t) 4096 (rowRd t))

lemma runTau_nn (K : RowConst) (M Rd : ℕ) : 0 ≤ runTau K M Rd := by
  have := K.Z_pos; unfold runTau; positivity

lemma rowΛ_nn (t : Clk) : 0 ≤ rowΛ p t := by
  have h1 := rowEU_nn p t.2.1
  have h2 := mul_nonneg (rowK p t).KU_nonneg (runTau_nn (rowK p t) 4096 (rowRd t))
  have h3 := Real.rpow_nonneg t.2.1.le Freedman.sPar
  unfold rowΛ; linarith

variable {CH Cin}

/-- **Constants of the preconversion and of the induction.** -/
def rowR (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) (t : Clk) : RunConst where
  M_a := 1
  C_r := p.Cr + 1
  m := p.m₀
  e := rowE p t
  Λ := rowΛ p t
  H₀ := rowH p CH t
  W₀ := rowW p Cin t
  g := (rowΛ p t + (rowK p t).C_ρ) / p.m₀
  m_pos := p.m₀_pos
  m_le := min_le_right _ _
  e_nn := rowE_nn p t.2.1
  M_a_nn := zero_le_one
  C_r_nn := by have := p.Cr_nn; positivity
  Λ_nn := rowΛ_nn p t
  H₀_nn := by
    have h2 := mul_nonneg (rowK p t).KH_nonneg (runTau_nn (rowK p t) 4096 (rowRd t))
    have h3 := t.2.1
    unfold rowH; positivity
  W₀_nn := by
    have h2 := mul_nonneg (rowK p t).KW_nonneg (runTau_nn (rowK p t) 4096 (rowRd t))
    have h3 := Real.rpow_nonneg t.2.1.le Freedman.sPar
    unfold rowW; nlinarith
  small := by
    have h1 : rowE p t ≤ p.m₀ / (2 * p.cη) := min_le_right _ _
    have h2 := p.cη_pos
    rw [le_div_iff₀ (by positivity)] at h1
    unfold convA
    have e : (2 * 1 + 2 * (p.Cr + 1)) * rowE p t = p.cη * rowE p t := by unfold RowPar.cη; ring
    rw [e]; linarith

variable (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin)

lemma rowR_η_le (t : Clk) : (rowR p hCH hCin t).η ≤ p.cη / p.m₀ * (t : ℝ) ^ (10 : ℝ) := by
  have h1 : rowE p t ≤ (t : ℝ) ^ (10 : ℝ) := min_le_left _ _
  have e : (rowR p hCH hCin t).η = p.cη / p.m₀ * rowE p t := by
    change (2 * 1 + 2 * (p.Cr + 1)) * rowE p t / p.m₀ = _
    unfold RowPar.cη; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (div_nonneg p.cη_pos.le p.m₀_pos.le)

/-- **The caps close**, once the relative conversion error is small. -/
theorem rowR_close (t : Clk) (hη : 15 * 4096 * (rowR p hCH hCin t).η ≤ 1 / 2) :
    ((4096 : ℕ) : ℝ) * incU (rowK p t) (rowR p hCH hCin t) +
        (rowK p t).KU * runTau (rowK p t) 4096 (rowRd t) ≤ (rowR p hCH hCin t).Λ ∧
      CH * (t : ℝ) ^ (1 + Freedman.deltaPar) +
        ((4096 : ℕ) : ℝ) * incH (rowK p t) (rowR p hCH hCin t) +
        (rowK p t).KH * runTau (rowK p t) 4096 (rowRd t) ≤ (rowR p hCH hCin t).H₀ ∧
      Cin + ((4096 : ℕ) : ℝ) * incW (rowK p t) (rowR p hCH hCin t) +
        2 * (rowK p t).KW * runTau (rowK p t) 4096 (rowRd t) ≤ (rowR p hCH hCin t).W₀ := by
  have hη0 := (rowR p hCH hCin t).η_nn
  have l1 := (rowR p hCH hCin t).Λ_nn
  have l2 := (rowR p hCH hCin t).H₀_nn
  have l3 := (rowR p hCH hCin t).W₀_nn
  have hU : (rowR p hCH hCin t).eU (rowK p t) = rowEU p t := rfl
  have e1 : (rowR p hCH hCin t).Λ = 2 * (4096 * (2 * (t : ℝ) ^ Freedman.sPar + rowEU p t) +
    (rowK p t).KU * runTau (rowK p t) 4096 (rowRd t)) := rfl
  have e2 : (rowR p hCH hCin t).H₀ = 2 * (CH * (t : ℝ) ^ (1 + Freedman.deltaPar) +
    4096 * (2 * (t : ℝ) ^ (1 + Freedman.deltaPar) * (t : ℝ) ^ (Freedman.kPar / 4)) +
    (rowK p t).KH * runTau (rowK p t) 4096 (rowRd t)) := rfl
  have e3 : (rowR p hCH hCin t).W₀ = 2 * (Cin + 4096 * (2 * (t : ℝ) ^ Freedman.sPar) +
    2 * (rowK p t).KW * runTau (rowK p t) 4096 (rowRd t)) := rfl
  have hK : (rowK p t).t = (t : ℝ) := rfl
  have m1 := mul_le_mul_of_nonneg_right hη l1
  have m2 := mul_le_mul_of_nonneg_right hη l2
  have m3 := mul_le_mul_of_nonneg_right hη l3
  have n1 := mul_nonneg hη0 l1
  have n3 := mul_nonneg hη0 l3
  unfold incU incH incW RunConst.convErrU RunConst.convErrH RunConst.convErrW
  rw [hU, hK]
  push_cast
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ## 4. All conditions below one clock -/

/-- Constant of the additive conversion error of the lag. -/
def RowPar.cU : ℝ := convU 1 (p.Cr + 1) p.m₀ p.CA 1 1

lemma RowPar.cU_nn : 0 ≤ p.cU := by
  have := p.Cr_nn; have := p.CA_nn; have := p.m₀_pos
  unfold RowPar.cU convU convA; positivity

lemma rowEU_le (t : Clk) : rowEU p t ≤ p.cU * t := by
  have ht : (0 : ℝ) < t := t.2.1
  have h0 := rowE_nn p ht
  have h1 : rowE p t ≤ t := by
    refine (min_le_left _ _).trans ?_
    calc (t : ℝ) ^ (10 : ℝ) ≤ (t : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ht t.2.2 (by norm_num)
      _ = t := Real.rpow_one _
  have hC := p.Cr_nn
  have hM := p.CA_nn
  have hm := p.m₀_pos
  have e : p.cU * t = convU 1 (p.Cr + 1) p.m₀ p.CA t t := by unfold RowPar.cU convU convA; ring
  rw [e]
  unfold rowEU convU convA
  gcongr

/-- The sizes of the constants at the clock `t`, and the smallness conditions. -/
structure RowSmall (t : Clk) : Prop where
  η : 15 * 4096 * (rowR p hCH hCin t).η ≤ 1 / 2
  stored : 4 * (t : ℝ) ^ (5000 : ℕ) ≤ rowE p t
  e_le : rowE p t ≤ 1
  lag : (rowR p hCH hCin t).Λ ≤ 33000 * (t : ℝ) ^ Freedman.sPar
  fourth : (rowR p hCH hCin t).H₀ ≤ (2 * CH + 1) * (t : ℝ) ^ (1 + Freedman.deltaPar)
  pair : (rowR p hCH hCin t).W₀ ≤ 2 * Cin + 1
  green : (rowR p hCH hCin t).g ≤ (1 + (p.Cr + p.Cr / p.cA)) / p.m₀
  pass : (rowR p hCH hCin t).W₀ / (rowR p hCH hCin t).m ≤ (2 * Cin + 1) / p.m₀
  convU : (rowR p hCH hCin t).convErrU (rowK p t) ≤ (t : ℝ) ^ (1 / 2 : ℝ)
  convH : (rowR p hCH hCin t).convErrH ≤ (t : ℝ) ^ (2 : ℝ)
  convS : (rowR p hCH hCin t).convErrS (rowK p t) ≤ (t : ℝ) ^ (1 / 2 : ℝ)
  convW : (rowR p hCH hCin t).convErrW ≤ (t : ℝ) ^ (2 : ℝ)
  side : 8 * (rowK p t).b + 18 < (t : ℝ) ^ (-20 : ℝ)
  tail : ∀ τ : ℝ, (τ = runTau (rowK p t) 4096 (rowRd t) ∨
      τ = (rowK p t).N * Real.exp (-((rowK p t).ν * (t : ℝ) ^ (-5 : ℝ)))) →
    0 ≤ τ ∧ (rowK p t).KU * τ ≤ (t : ℝ) ^ (2 : ℝ) ∧ (rowK p t).KH * τ ≤ (t : ℝ) ^ (2 : ℝ) ∧
      (rowK p t).KS * τ ≤ (t : ℝ) ^ (2 : ℝ) ∧ 2 * (rowK p t).KW * τ ≤ (t : ℝ) ^ (2 : ℝ)

set_option maxHeartbeats 4000000 in
/-- **All smallness conditions hold below one clock `t₀`**, which depends only on the constants. -/
theorem row_small : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ →
    RowSmall p hCH hCin t := by
  have hs : (0 : ℝ) < Freedman.sPar := by unfold Freedman.sPar; norm_num
  have hk : (0 : ℝ) < Freedman.kPar / 4 := by
    unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num
  have hm := p.m₀_pos
  have hη0 := p.cη_pos
  have hU0 := p.cU_nn
  have hc0 := p.c₀_pos
  have hCρ : 0 ≤ p.Cr + p.Cr / p.cA := add_nonneg p.Cr_nn (div_nonneg p.Cr_nn p.cA_pos.le)
  set G : ℝ := (1 + (p.Cr + p.Cr / p.cA)) / p.m₀ with hG
  have hG0 : 0 ≤ G := by positivity
  set cS : ℝ := 1 / p.c₀ * p.CA ^ 2 * G * (p.cη / p.m₀ + 16 * p.cU + 4 * p.cU ^ 2) with hcS
  have hcS0 : 0 ≤ cS := by positivity
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < 1 / (x + 1) := fun x hx => by positivity
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : t ∈ Clk, RowSmall p hCH hCin ⟨t, h⟩ := by
    filter_upwards [rowK_tails p 2, clk_pow_small hs (ε := 1 / 33000) (by norm_num),
      clk_pow_small hk (ε := 1 / 65536) (by norm_num),
      clk_pow_small one_pos (hpos (15 * 4096 * 2 * (p.cη / p.m₀)) (by positivity)),
      clk_pow_small one_pos (hpos (4 * (2 * p.cη) / p.m₀) (by positivity)),
      clk_pow_small one_pos (hpos (15 * (p.cη / p.m₀) * (2 * CH + 2 * Cin + 2)) (by positivity)),
      clk_pow_small hhalf (hpos (p.cη / p.m₀ + p.cU) (by positivity)),
      clk_pow_small hhalf (hpos cS hcS0),
      clk_pow_small one_pos (hpos (8 * p.Cmet + 18) (by have := p.Cmet_nn; positivity)),
      clk_pow_small one_pos (ε := 1 / 65536) (by norm_num)]
      with t htail e1 e2 e3 e4 e5 e6 e7 e8 e9 h
    have ht : 0 < t := h.1
    have ht1 : t ≤ 1 := h.2
    rw [Real.rpow_one] at e3 e4 e5 e8 e9
    have hT := htail h
    clear htail
    have hτ := hT _ (Or.inl rfl)
    have mulle : ∀ {x y : ℝ}, 0 ≤ x → y ≤ 1 / (x + 1) → x * y ≤ 1 := fun {x y} hx hy => by
      have h1 := mul_le_mul_of_nonneg_left hy hx
      have h2 : x * (1 / (x + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      linarith
    have pw : ∀ {y z : ℝ}, z ≤ y → t ^ y ≤ t ^ z := fun h' =>
      Real.rpow_le_rpow_of_exponent_ge ht ht1 h'
    have t2 : t ^ (2 : ℝ) = t * t := by rw [Real.rpow_two, sq]
    have hts : t ≤ t ^ Freedman.sPar := by
      nth_rewrite 1 [← Real.rpow_one t]
      exact pw (by unfold Freedman.sPar; norm_num)
    have htp : 0 < t ^ Freedman.sPar := Real.rpow_pos_of_pos ht _
    have htd : 0 < t ^ (1 + Freedman.deltaPar) := Real.rpow_pos_of_pos ht _
    have t2d : t ^ (2 : ℝ) ≤ t ^ (1 + Freedman.deltaPar) :=
      pw (by unfold Freedman.deltaPar; norm_num)
    have th : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
      rw [← Real.rpow_add ht]; norm_num
    have thp : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    have hη := rowR_η_le p hCH hCin ⟨t, h⟩
    have hηn := (rowR p hCH hCin ⟨t, h⟩).η_nn
    have t10 : t ^ (10 : ℝ) ≤ t ^ (2 : ℝ) * t := by
      have : t ^ (2 : ℝ) * t = t ^ (3 : ℝ) := by
        nth_rewrite 2 [← Real.rpow_one t]
        rw [← Real.rpow_add ht]; norm_num
      rw [this]; exact pw (by norm_num)
    have hr0 : 0 ≤ p.cη / p.m₀ := by positivity
    have hη3 : (rowR p hCH hCin ⟨t, h⟩).η ≤ p.cη / p.m₀ * (t ^ (2 : ℝ) * t) :=
      hη.trans (mul_le_mul_of_nonneg_left t10 hr0)
    have ht2p : 0 < t ^ (2 : ℝ) := Real.rpow_pos_of_pos ht _
    have ht2le : t ^ (2 : ℝ) ≤ 1 := by rw [t2]; nlinarith
    have hη2 : (rowR p hCH hCin ⟨t, h⟩).η ≤ p.cη / p.m₀ * t :=
      hη3.trans (mul_le_mul_of_nonneg_left
        (by have := mul_le_mul_of_nonneg_right ht2le ht.le; linarith) hr0)
    have hEU := rowEU_le p ⟨t, h⟩
    have hEUn := rowEU_nn p ht
    dsimp only at hEU
    have m3 := mulle (x := 15 * 4096 * 2 * (p.cη / p.m₀)) (by positivity) e3
    have m4 := mulle (x := 4 * (2 * p.cη) / p.m₀) (by positivity) e4
    have m5 := mulle (x := 15 * (p.cη / p.m₀) * (2 * CH + 2 * Cin + 2)) (by positivity) e5
    have m6 := mulle (x := p.cη / p.m₀ + p.cU) (by positivity) e6
    have m7 := mulle (x := cS) hcS0 e7
    have m8 := mulle (x := 8 * p.Cmet + 18) (by have := p.Cmet_nn; positivity) e8
    have hEU1 : rowEU p t ≤ t ^ (1 / 2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right m6 thp.le
      have h2 : (p.cη / p.m₀ + p.cU) * t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) =
          p.cη / p.m₀ * t + p.cU * t := by rw [mul_assoc, th]; ring
      rw [h2] at h1
      linarith [mul_nonneg hr0 ht.le]
    have hEUs : rowEU p t ≤ t ^ Freedman.sPar := by
      have h1 : t ^ (1 / 2 : ℝ) ≤ t ^ Freedman.sPar := pw (by unfold Freedman.sPar; norm_num)
      linarith
    have hΛ : (rowR p hCH hCin ⟨t, h⟩).Λ ≤ 33000 * t ^ Freedman.sPar := by
      change 2 * (4096 * (2 * t ^ Freedman.sPar + rowEU p t) + (rowK p ⟨t, h⟩).KU *
        runTau (rowK p ⟨t, h⟩) 4096 (rowRd t)) ≤ _
      have h1 := hτ.2.1
      have h2 : t ^ (2 : ℝ) ≤ t ^ Freedman.sPar := pw (by unfold Freedman.sPar; norm_num)
      linarith
    have hΛ1 : (rowR p hCH hCin ⟨t, h⟩).Λ ≤ 1 := by linarith
    have hΛn := (rowR p hCH hCin ⟨t, h⟩).Λ_nn
    have hH : (rowR p hCH hCin ⟨t, h⟩).H₀ ≤ (2 * CH + 1) * t ^ (1 + Freedman.deltaPar) := by
      change 2 * (CH * t ^ (1 + Freedman.deltaPar) + 4096 * (2 * t ^ (1 + Freedman.deltaPar) *
        t ^ (Freedman.kPar / 4)) + (rowK p ⟨t, h⟩).KH * runTau (rowK p ⟨t, h⟩) 4096 (rowRd t)) ≤ _
      have h1 := hτ.2.2.1
      have h2 := mul_le_mul_of_nonneg_left e2 htd.le
      have h3 : t ^ (2 : ℝ) ≤ 1 / 4 * t ^ (1 + Freedman.deltaPar) := by
        have h4 : t ^ (2 : ℝ) = t ^ (1 + Freedman.deltaPar) * t ^ (1 - Freedman.deltaPar) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        have h5 : t ^ (1 - Freedman.deltaPar) ≤ 1 / 4 := by
          have h6 : t ^ (1 - Freedman.deltaPar) ≤ t ^ (1 / 2 : ℝ) :=
            pw (by unfold Freedman.deltaPar; norm_num)
          have h7 : t ^ (1 / 2 : ℝ) ≤ 1 / 4 := le_of_not_gt fun h' => by
            have := mul_lt_mul'' h' h' (by norm_num) (by norm_num)
            rw [th] at this; linarith
          linarith
        rw [h4]; nlinarith
      linarith
    have hHn := (rowR p hCH hCin ⟨t, h⟩).H₀_nn
    have hW : (rowR p hCH hCin ⟨t, h⟩).W₀ ≤ 2 * Cin + 1 := by
      change 2 * (Cin + 4096 * (2 * t ^ Freedman.sPar) + 2 * (rowK p ⟨t, h⟩).KW *
        runTau (rowK p ⟨t, h⟩) 4096 (rowRd t)) ≤ _
      have h1 := hτ.2.2.2.2
      have h2 : t ^ (2 : ℝ) ≤ 1 / 65536 := by rw [t2]; nlinarith
      linarith
    have hWn := (rowR p hCH hCin ⟨t, h⟩).W₀_nn
    have hg : (rowR p hCH hCin ⟨t, h⟩).g ≤ G := by
      change ((rowR p hCH hCin ⟨t, h⟩).Λ + (p.Cr + p.Cr / p.cA)) / p.m₀ ≤ _
      rw [hG]; gcongr
    have hconvU : (rowR p hCH hCin ⟨t, h⟩).convErrU (rowK p ⟨t, h⟩) ≤ t ^ (1 / 2 : ℝ) := by
      change (rowR p hCH hCin ⟨t, h⟩).η * (rowR p hCH hCin ⟨t, h⟩).Λ + rowEU p t ≤ _
      have h1 : (rowR p hCH hCin ⟨t, h⟩).η * (rowR p hCH hCin ⟨t, h⟩).Λ ≤
          p.cη / p.m₀ * t * 1 := mul_le_mul hη2 hΛ1 hΛn (by positivity)
      have h2 := mul_le_mul_of_nonneg_right m6 thp.le
      have h3 : (p.cη / p.m₀ + p.cU) * t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) =
          (p.cη / p.m₀ + p.cU) * t := by rw [mul_assoc, th]
      rw [h3] at h2
      linarith
    have hsmallη : ∀ X : ℝ, 0 ≤ X → X ≤ 2 * CH + 2 * Cin + 2 →
        15 * (rowR p hCH hCin ⟨t, h⟩).η * X ≤ t ^ (2 : ℝ) := fun X hX hX' => by
      calc 15 * (rowR p hCH hCin ⟨t, h⟩).η * X ≤
            15 * (p.cη / p.m₀ * (t ^ (2 : ℝ) * t)) * (2 * CH + 2 * Cin + 2) := by gcongr
        _ = 15 * (p.cη / p.m₀) * (2 * CH + 2 * Cin + 2) * t * t ^ (2 : ℝ) := by ring
        _ ≤ 1 * t ^ (2 : ℝ) := mul_le_mul_of_nonneg_right m5 ht2p.le
        _ = _ := one_mul _
    have htd1 : t ^ (1 + Freedman.deltaPar) ≤ 1 :=
      Real.rpow_le_one ht.le ht1 (by unfold Freedman.deltaPar; norm_num)
    refine ⟨?_, ?_, ?_, hΛ, hH, hW, hg, ?_, hconvU, ?_, ?_, ?_, ?_, hT⟩
    · nlinarith
    · refine le_min ?_ ?_
      · have h1 : t ^ (5000 : ℕ) ≤ t ^ (11 : ℕ) := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
        have h2 : t ^ (10 : ℝ) = t ^ (10 : ℕ) := by
          rw [← Real.rpow_natCast]; norm_num
        have h3 : (0 : ℝ) < t ^ (10 : ℕ) := by positivity
        change 4 * t ^ (5000 : ℕ) ≤ t ^ (10 : ℝ)
        rw [h2]
        have h4 : t ^ (11 : ℕ) = t ^ (10 : ℕ) * t := pow_succ t 10
        first | linarith | nlinarith
      · rw [le_div_iff₀ (by positivity)]
        have h1 : t ^ (5000 : ℕ) ≤ t := by
          simpa using pow_le_pow_of_le_one ht.le ht1 (show 1 ≤ 5000 by norm_num)
        change 4 * t ^ (5000 : ℕ) * (2 * p.cη) ≤ p.m₀
        rw [div_mul_eq_mul_div, div_le_one hm] at m4
        first | linarith | nlinarith
    · exact (min_le_left _ _).trans (Real.rpow_le_one ht.le ht1 (by norm_num))
    · change (rowR p hCH hCin ⟨t, h⟩).W₀ / p.m₀ ≤ _
      gcongr
    · refine hsmallη _ hHn (hH.trans ?_)
      first | linarith | nlinarith
    · change t / (p.c₀ * t) * p.CA ^ 2 * (rowR p hCH hCin ⟨t, h⟩).g *
        (15 * (rowR p hCH hCin ⟨t, h⟩).η * (rowR p hCH hCin ⟨t, h⟩).Λ ^ 2 +
          16 * (rowR p hCH hCin ⟨t, h⟩).Λ * rowEU p t + 4 * rowEU p t ^ 2) ≤ _
      have hgn : 0 ≤ (rowR p hCH hCin ⟨t, h⟩).g := by
        change 0 ≤ ((rowR p hCH hCin ⟨t, h⟩).Λ + (p.Cr + p.Cr / p.cA)) / p.m₀
        positivity
      have e0 : t / (p.c₀ * t) = 1 / p.c₀ := by field_simp
      rw [e0]
      have q1 : 15 * (rowR p hCH hCin ⟨t, h⟩).η * (rowR p hCH hCin ⟨t, h⟩).Λ ^ 2 ≤
          p.cη / p.m₀ * t := by
        have h1 : (rowR p hCH hCin ⟨t, h⟩).Λ ^ 2 ≤ 1 := pow_le_one₀ hΛn hΛ1
        have h2 : 15 * (rowR p hCH hCin ⟨t, h⟩).η ≤ p.cη / p.m₀ * t := by
          have h3 : 15 * t ^ (2 : ℝ) ≤ 1 := by rw [t2]; nlinarith
          have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hr0 ht.le)
          linarith
        first | linarith | nlinarith
      have q2 : 16 * (rowR p hCH hCin ⟨t, h⟩).Λ * rowEU p t ≤ 16 * p.cU * t := by
        nlinarith [mul_nonneg hΛn hEUn]
      have q3 : 4 * rowEU p t ^ 2 ≤ 4 * p.cU ^ 2 * t := by
        have h1 : rowEU p t ^ 2 ≤ (p.cU * t) ^ 2 := pow_le_pow_left₀ hEUn hEU 2
        have h2 : (p.cU * t) ^ 2 ≤ p.cU ^ 2 * t := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        linarith
      calc _ ≤ 1 / p.c₀ * p.CA ^ 2 * G * (p.cη / p.m₀ * t + 16 * p.cU * t + 4 * p.cU ^ 2 * t) := by
            gcongr
        _ = cS * t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by rw [mul_assoc cS, th, hcS]; ring
        _ ≤ 1 * t ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right m7 thp.le
        _ = _ := one_mul _
    · have h1 := hsmallη _ hWn (hW.trans (by linarith))
      change (rowR p hCH hCin ⟨t, h⟩).η * (rowR p hCH hCin ⟨t, h⟩).W₀ ≤ _
      nlinarith [mul_nonneg hηn hWn]
    · change 8 * (p.Cmet * t ^ (-(103 / 100 : ℝ))) + 18 < t ^ (-20 : ℝ)
      have hCm := p.Cmet_nn
      have h1 : t ^ (-(103 / 100 : ℝ)) ≤ t ^ (-2 : ℝ) := pw (by norm_num)
      have h2 : (1 : ℝ) ≤ t ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1
        (by norm_num)
      have h3 : t ^ (-20 : ℝ) = t ^ (-18 : ℝ) * t ^ (-2 : ℝ) := by
        rw [← Real.rpow_add ht]; norm_num
      have h4 : t⁻¹ ≤ t ^ (-18 : ℝ) := by rw [← Real.rpow_neg_one]; exact pw (by norm_num)
      have h5 : 8 * p.Cmet + 18 < t⁻¹ := by
        have h6 : 8 * p.Cmet + 18 + 1 ≤ t⁻¹ := by
          rw [← one_div]
          have := one_div_le_one_div_of_le ht e8
          rwa [one_div_one_div] at this
        linarith
      rw [h3]
      first | linarith | nlinarith
  obtain ⟨t₁, ht₁, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 key
  refine ⟨min (t₁ / 2) 1, lt_min (half_pos ht₁) one_pos, min_le_right _ _, fun t ht => ?_⟩
  exact h ⟨t.2.1, lt_of_le_of_lt (ht.trans (min_le_left _ _)) (half_lt_self ht₁)⟩ t.2

end

end Anderson3D.GapALegal
