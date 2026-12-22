import Anderson3D.GapAJoinNum

/-!
# `PreResetCore` at the sweep end, over the stage buffers

`SweepEndFacts`: what the sweep gives at its end state with the stage-`s` constants of the buffers and
an error `err` in the spatial and broad constants. `exists_preResetCore`: with the
lag bounds `SweepLag`, the rooms `SweepRoom` and the stage room
`RoomGE Bf s Bf (s+1) (C_b (rootEps t_{s+1} + err))`,
there is a `PreResetCore` over the stage-`(s+1)` buffered parameters with the values of `θ₁`, `ψ₁`,
`M_diag` that `GapAReset2.execM_first_reset` prescribes and the uniform diagonal bound `coreMG`.
`C_b` depends only on numeric bounds, not on `σ`, the horizon, the stage, the state or the energy.
-/

namespace Anderson3D.GapAJoin

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapAReset2 Anderson3D.FullAssemblyRepaired3
open AndersonTools

noncomputable section

/-- Uniform bound on the diagonal of the resolvent at the sweep end. -/
def coreMG (Λ₀ c_A C_r : ℝ) : ℝ := (Λ₀ + C_r / c_A + C_r) / c_A

lemma coreMG_nonneg {Λ₀ c_A C_r : ℝ} (h1 : 0 ≤ Λ₀) (h2 : 0 < c_A) (h3 : 0 ≤ C_r) :
    0 ≤ coreMG Λ₀ c_A C_r := by unfold coreMG; positivity

/-- Facts at the sweep end `st`, with the stage-`s` buffers. -/
structure SweepEndFacts {P : ScaleParams} (H : HorizonConfig P) (Bf : StageBuffers P H) (s : ℕ)
    (st : GlobalStageState H.L) (err : ℝ) : Prop where
  stage_eq : st.stage = s + 1
  t_eq : st.t = H.clock (s + 1)
  t0_eq : st.t0 = H.clock 0
  E_mem : st.E ∈ Set.Ioo P.u P.v
  metric : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
    P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist H.L st.terminalSet x y
  frac : H.L ^ 3 ≤ 2 * st.activeSet.card
  term_unit : IsUnit (termBlockReal st).det
  r_buf : ∀ i ∈ st.activeSet, Bf.c_r s ≤ (st.site i).rExact.im ∧
    (st.site i).rExact.im ≤ Bf.C_r s ∧ ‖(st.site i).rExact‖ ≤ Bf.C_r s
  A_buf : ∀ i ∈ st.activeSet, Bf.c_A s ≤ ‖st.siteA i‖ ∧ ‖st.siteA i‖ ≤ Bf.C_A s ∧
    ‖st.siteA i - 1‖ ≤ Bf.A1 s
  spatial : ∀ i ∈ st.activeSet, ∀ j ∈ st.activeSet, i ≠ j → st.activeOffDiagWnorm i j ≤
    (Bf.C_sp s + err) *
      (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)
  broad : ∀ u : {x // x ∈ st.activeSet} → ℂ, (∑ i, u i = 0) →
    (Bf.c_broad s - err) * (Traces.vecNormSq u +
      st.t0 * st.t * TrialUpdates.torusInvLap H.L (st.zeroPadActive u)) ≤ st.activeInvForm u ∧
    st.activeInvForm u ≤ (Bf.C_broad s + err) * (Traces.vecNormSq u +
      st.t0 * st.t * TrialUpdates.torusInvLap H.L (st.zeroPadActive u))

set_option maxHeartbeats 3200000 in
/-- **`PreResetCore` at the sweep end.** -/
theorem exists_preResetCore
    (c_r c_A C_A M_aux C_r C_met C_sp C_br Λ₀ C_ρ₀ C₀ C_D κ_sw γ C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hCm : 0 ≤ C_met) (hCsp : 0 ≤ C_sp) (hCbr : 0 ≤ C_br) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀)
    (hC₀ : 1 ≤ C₀) (hCD : 0 ≤ C_D) (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < 3 / 4)
    (hγ : 0 < γ) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C_b : ℝ, 1 ≤ C_b ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A →
        P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.C_met ≤ C_met → P.C_sp ≤ C_sp → P.C_broad ≤ C_br →
        H.clock 0 ≤ sharpClock P.q C₁' →
        ∀ (Bf : StageBuffers P H) (hO : StageBuffersOrd Bf) (s : ℕ) (st : GlobalStageState H.L)
          (Λ C_ρ ρ_sw D C_s err : ℝ), 0 ≤ err → SweepLag H s st Λ C_ρ Λ₀ C_ρ₀ →
        SweepRoom H s st κ_sw ρ_sw C₁ D C_s → ρ_sw + γ ≤ P.ρ_shift → SweepEndFacts H Bf s st err →
        C_b * (rootEps (H.clock (s + 1)) + err) ≤ 1 →
        Buf0.RoomGE Bf s Bf (s + 1) (C_b * (rootEps (H.clock (s + 1)) + err)) →
        (1 + C_b * (rootEps (H.clock (s + 1)) + err)) * C_s ≤ P.C_sharp →
        ∃ C : PreResetCore (bufP Bf hO (s + 1)) (bufH H hO (s + 1)) s st,
          C.M_G = coreMG Λ₀ c_A C_r ∧
          C.θ₁ = 2 * resetCinv C₀ (H.clock (s + 1)) * (Λ * H.clock s ^ lagExp) ∧
          C.ψ₁ = 2 * resetCinv C₀ (H.clock (s + 1)) * lagBPlus H s Λ C_ρ ∧
          C.M_diag = C_D * C.θ₁ := by
  obtain ⟨M_G, hMGdef⟩ : ∃ M_G : ℝ, M_G = coreMG Λ₀ c_A C_r := ⟨_, rfl⟩
  have hMG : 0 ≤ M_G := hMGdef ▸ coreMG_nonneg hΛ₀ hcA hCr
  let La : ℝ := 2 * M_aux + 2 * C_r + C_r
  let CG : ℝ := Real.sqrt (M_G / c_r)
  let Cw : ℝ := max (1 / c_A) M_G
  let C4 : ℝ := C_A * Real.sqrt (4 * CG * Cw ^ 2 / c_r)
  let B : ℝ := 4 * C₀ * Λ₀
  let Cψ : ℝ := 4 * C₀ * (1 + (Λ₀ + C_ρ₀ + 1) * Λ₀)
  have hLa : 0 ≤ La := by positivity
  have hCG : 0 ≤ CG := Real.sqrt_nonneg _
  have hCw : 0 ≤ Cw := hMG.trans (le_max_right _ _)
  have hC4 : 0 ≤ C4 := by positivity
  have hB : 0 ≤ B := by positivity
  have hCψ : 0 ≤ Cψ := by positivity
  let kq : ℝ := (3 / 4 : ℝ) ^ (1 / 4 : ℝ) - κ_sw ^ (1 / 4 : ℝ)
  have hkq : 0 < kq := sub_pos.2 (Real.rpow_lt_rpow hκ0 hκ (by norm_num))
  have hks : 0 ≤ κ_sw ^ (1 / 4 : ℝ) := Real.rpow_nonneg hκ0 _
  let D₁ : ℝ := (C_D + (4 * (C_A + C_A) * La * CG ^ 2 + 6 * C_A ^ 2 * CG ^ 2 / c_r)) * B
  let D₂ : ℝ := La / c_A * B * κ_sw ^ (1 / 4 : ℝ) + C4 * Cψ
  let F₁ : ℝ := (5 + 12 * (C_r / c_r) ^ 2) / c_r
  let F₂ : ℝ := 2 / c_r + 2 * La / c_A
  have hD₁ : 0 ≤ D₁ := by positivity
  have hD₂ : 0 ≤ D₂ := by positivity
  have hF₁ : 0 ≤ F₁ := by positivity
  have hF₂ : 0 ≤ F₂ := by positivity
  have hdC : 0 < C₁' - C₁ := sub_pos.2 hC₁'
  let a1 := B
  let a2 := 4 * B / c_r
  let a3 := La * B
  let a4 := 2 * (La * B) / c_A
  let a5 := C_r
  let a6 := D₁ / γ
  let a7 := D₂ / kq
  let a8 := La / c_A * B * (C_sp + 1) + 4 * C_A * CG * Cw * Cψ
  let a9 := 8 * C_met
  let a10 := 2 * (C_A * (8 * 384 * 6 * 384 ^ 3) / c_r ^ 5)
  let a11 := 2 * (F₁ * B) * (C_br + 1)
  let a12 := 2 * (F₁ * B)
  let a13 := 2 * (F₂ * B)
  let a14 := (2 * F₁ + 6 * F₂) * B * (2 + C₁) / (C₁' - C₁)
  have p1 : 0 ≤ a1 := hB
  have p2 : 0 ≤ a2 := by positivity
  have p3 : 0 ≤ a3 := by positivity
  have p4 : 0 ≤ a4 := by positivity
  have p5 : 0 ≤ a5 := hCr
  have p6 : 0 ≤ a6 := div_nonneg hD₁ hγ.le
  have p7 : 0 ≤ a7 := div_nonneg hD₂ hkq.le
  have p8 : 0 ≤ a8 := by positivity
  have p9 : 0 ≤ a9 := by positivity
  have p10 : 0 ≤ a10 := by positivity
  have p11 : 0 ≤ a11 := by positivity
  have p12 : 0 ≤ a12 := by positivity
  have p13 : 0 ≤ a13 := by positivity
  have p14 : 0 ≤ a14 := div_nonneg (by positivity) hdC.le
  obtain ⟨C_b, hCbdef⟩ : ∃ C_b : ℝ, C_b = 1 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 +
    a11 + a12 + a13 + a14 := ⟨_, rfl⟩
  have hCb1 : 1 ≤ C_b := by linarith
  refine ⟨C_b, hCb1, ?_⟩
  intro P H g1 g2 g3 g4 g5 g6 g7 g8 hcl Bf hO s st Λ C_ρ ρ_sw D C_s err herr hlag hrm hρ hF hsmall₀ hR₀ hCsh₀
  have hteq := hF.t_eq
  obtain ⟨hθ0, hψ0, hθL, hθx, hψx⟩ := prescribed_sizes H s hC₀ hΛ₀ hCρ₀ hlag.Λ_nn hlag.Λ_le
    hlag.Cρ_nn hlag.Cρ_le
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = 2 * resetCinv C₀ (H.clock (s + 1)) * (Λ * H.clock s ^ lagExp) :=
    ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = 2 * resetCinv C₀ (H.clock (s + 1)) * lagBPlus H s Λ C_ρ := ⟨_, rfl⟩
  rw [← hθdef] at hθ0 hθL hθx
  rw [← hψdef] at hψ0 hψx
  rw [← hteq] at hsmall₀ hR₀ hCsh₀ hθL hθx hψx
  have ht : 0 < st.t := by rw [hteq]; exact H.clock_pos _
  have ht1 : st.t ≤ 1 := by rw [hteq]; exact H.clock_le_one _
  have hx := rootEps_pos ht ht1
  have hx2 := le_two_rootEps ht ht1
  have hFsp := hF.spatial
  have hFbr := hF.broad
  have hψn := psi_near_le ht ht1 hCψ hψx
  have hfm : ∀ a, 0 ≤ a → a ≤ La / c_A * B * rootEps st.t →
      D₂ * rootEps st.t ≤ kq → ((1 + a) * (κ_sw * st.t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) +
        C4 * st.t ^ (1 / 4 : ℝ) * ψ) ^ 4 ≤ (3 / 4 : ℝ) * st.t ^ (1 + Freedman.deltaPar) :=
    fun a h1 h2 h3 => fourth_margin ht ht1 hκ0 h1 hC4 hCψ hψ0 h2 hψx h3
  have hmf := met_far_le ht ht1 hCm
  have hsf : ∀ M c, c_r ≤ c → 0 ≤ M → M ≤ C_A → a10 * rootEps st.t ≤ 1 → _ :=
    fun M c h1 h2 h3 h4 => sp_far_le ht ht1 hcr h1 h2 h3 h4
  have hlogx : st.t ^ lagExp * Real.log (2 / st.t) = st.t ^ rootExp * rootEps st.t := by
    unfold rootEps
    rw [← mul_assoc, ← Real.rpow_add ht]; congr 2; unfold rootExp; ring
  rw [hlogx] at hθL
  generalize rootEps st.t = x at *
  change θ ≤ B * x at hθx
  change θ ≤ B * (st.t ^ rootExp * x) at hθL
  have hCbe : err ≤ C_b * err := le_mul_of_one_le_left herr hCb1
  have hsplit : C_b * (x + err) = C_b * x + C_b * err := by ring
  have hsmall : C_b * x ≤ 1 := by linarith
  have herr1 : err ≤ 1 := by
    have := mul_nonneg (zero_le_one.trans hCb1) hx.le
    linarith
  have hR := hR₀.mono (show C_b * x ≤ C_b * (x + err) by linarith)
  have hCsh : (1 + C_b * x) * C_s ≤ P.C_sharp :=
    (mul_le_mul_of_nonneg_right (by linarith) hrm.Cs_nn).trans hCsh₀
  have sc : ∀ a : ℝ, a ≤ C_b → a * x ≤ C_b * x := fun a h => mul_le_mul_of_nonneg_right h hx.le
  have q1 : a1 * x ≤ C_b * x := sc _ (by linarith)
  have q2 : a2 * x ≤ C_b * x := sc _ (by linarith)
  have q3 : a3 * x ≤ C_b * x := sc _ (by linarith)
  have q4 : a4 * x ≤ C_b * x := sc _ (by linarith)
  have q5 : a5 * x ≤ C_b * x := sc _ (by linarith)
  have q6 : a6 * x ≤ C_b * x := sc _ (by linarith)
  have q7 : a7 * x ≤ C_b * x := sc _ (by linarith)
  have q8 : a8 * x ≤ C_b * x := sc _ (by linarith)
  have q9 : a9 * x ≤ C_b * x := sc _ (by linarith)
  have q10 : a10 * x ≤ C_b * x := sc _ (by linarith)
  have q11 : a11 * x ≤ C_b * x := sc _ (by linarith)
  have q12 : a12 * x ≤ C_b * x := sc _ (by linarith)
  have q13 : a13 * x ≤ C_b * x := sc _ (by linarith)
  have q14 : a14 * x ≤ C_b * x := sc _ (by linarith)
  have q0 : 1 * x ≤ C_b * x := sc _ (by linarith)
  have hx1 : x ≤ 1 := by linarith
  clear hCbdef sc
  -- parameter comparisons
  have b1 : c_r ≤ Bf.c_r s := g1.trans (Bf.hc_r s)
  have b2 : Bf.C_r s ≤ C_r := (Bf.hC_r s).trans g5
  have b3 : c_A ≤ Bf.c_A s := g2.trans (Bf.hc_A s)
  have b4 : Bf.C_A s ≤ C_A := (Bf.hC_A s).trans g3
  have b5 : Bf.C_A (s + 1) ≤ C_A := (Bf.hC_A _).trans g3
  have b6 : Bf.M_aux (s + 1) ≤ M_aux := (Bf.hM_aux _).trans g4
  have b7 : Bf.C_sp s ≤ C_sp := (Bf.hC_sp s).trans g7
  have b8 : Bf.C_broad s ≤ C_br := (Bf.hC_broad s).trans g8
  have z1 : 0 < Bf.c_r s := hcr.trans_le b1
  have z2 : 0 < Bf.c_A s := hcA.trans_le b3
  have z3 : 0 ≤ Bf.C_r s := z1.le.trans (hO.r_le s)
  have z4 : 0 ≤ Bf.C_A s := z2.le.trans (hO.A_le s)
  have z5 : 0 ≤ Bf.C_A (s + 1) := z4.trans (Bf.mono_C_A s)
  have z6 := hO.M_aux_pos (s + 1)
  have z7 := hO.C_sp_ge1 s
  have z8 := hO.C_sp_ge1 (s + 1)
  have z10 : 0 < Bf.C_broad s := P.hcbroad_pos.trans_le ((Bf.hc_broad s).trans (hO.broad_le s))
  have z9 : 0 < Bf.c_broad (s + 1) := P.hcbroad_pos.trans_le (Bf.hc_broad _)
  -- `θ`
  have hθcr : 4 * θ ≤ Bf.c_r s := by
    have h1 : 4 * B / c_r * x ≤ 1 := q2.trans hsmall
    rw [div_mul_eq_mul_div, div_le_one hcr] at h1; linarith
  have hθCr : θ ≤ C_r := by linarith [hO.r_le s]
  have hLA0 : 0 ≤ 2 * Bf.M_aux (s + 1) + 2 * st.t * Bf.C_r s + st.t * θ := by positivity
  have hLA : 2 * Bf.M_aux (s + 1) + 2 * st.t * Bf.C_r s + st.t * θ ≤ La := by
    have e1 : st.t * Bf.C_r s ≤ 1 * C_r := mul_le_mul ht1 b2 z3 zero_le_one
    have e2 : st.t * θ ≤ 1 * C_r := mul_le_mul ht1 hθCr hθ0 zero_le_one
    simp only [La]; linarith
  obtain ⟨LA, hLAdef⟩ : ∃ LA, LA = 2 * Bf.M_aux (s + 1) + 2 * st.t * Bf.C_r s + st.t * θ :=
    ⟨_, rfl⟩
  rw [← hLAdef] at hLA0 hLA
  have hLAθ : LA * θ ≤ La * B * x := by
    calc LA * θ ≤ La * (B * x) := mul_le_mul hLA hθx hθ0 hLa
      _ = _ := by ring
  have hLAε : LA * θ ≤ C_b * x := hLAθ.trans q3
  have hLA2 : LA * θ ≤ Bf.c_A s / 2 := by
    have h1 : 2 * (La * B) / c_A * x ≤ 1 := q4.trans hsmall
    rw [div_mul_eq_mul_div, div_le_one hcA] at h1; linarith
  have hratio : LA / Bf.c_A s * θ ≤ La / c_A * B * x := by
    calc LA / Bf.c_A s * θ ≤ La / c_A * (B * x) := by gcongr
      _ = _ := by ring
  have hratio0 : 0 ≤ LA / Bf.c_A s * θ := by positivity
  have hCGle : Real.sqrt (M_G / Bf.c_r s) ≤ CG :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hMG hcr b1)
  have hCG0 := Real.sqrt_nonneg (M_G / Bf.c_r s)
  have hCwle : max (1 / Bf.c_A s) M_G ≤ Cw := max_le_max (one_div_le_one_div_of_le hcA b3) le_rfl
  have hCw0 : 0 ≤ max (1 / Bf.c_A s) M_G := hMG.trans (le_max_right _ _)
  -- form errors
  have hεf : (5 + 12 * (Bf.C_r s / Bf.c_r s) ^ 2) * (θ / Bf.c_r s) ≤ F₁ * θ := by
    calc _ ≤ (5 + 12 * (C_r / c_r) ^ 2) * (θ / c_r) := by gcongr
      _ = _ := by simp only [F₁]; ring
  have hεp : 2 * θ / Bf.c_r s + 2 * LA * θ / Bf.c_A s ≤ F₂ * θ := by
    calc _ ≤ 2 * θ / c_r + 2 * La * θ / c_A := by gcongr
      _ = _ := by simp only [F₂]; ring
  have hεf0 : 0 ≤ (5 + 12 * (Bf.C_r s / Bf.c_r s) ^ 2) * (θ / Bf.c_r s) := by positivity
  have hεp0 : 0 ≤ 2 * θ / Bf.c_r s + 2 * LA * θ / Bf.c_A s := by positivity
  obtain ⟨εf, hεfdef⟩ : ∃ e, e = (5 + 12 * (Bf.C_r s / Bf.c_r s) ^ 2) * (θ / Bf.c_r s) := ⟨_, rfl⟩
  obtain ⟨εp, hεpdef⟩ : ∃ e, e = 2 * θ / Bf.c_r s + 2 * LA * θ / Bf.c_A s := ⟨_, rfl⟩
  rw [← hεfdef] at hεf hεf0
  rw [← hεpdef] at hεp hεp0
  have hεfx : εf ≤ F₁ * B * x := by
    calc εf ≤ F₁ * (B * x) := hεf.trans (mul_le_mul_of_nonneg_left hθx hF₁)
      _ = _ := by ring
  have hεpx : εp ≤ F₂ * B * x := by
    calc εp ≤ F₂ * (B * x) := hεp.trans (mul_le_mul_of_nonneg_left hθx hF₂)
      _ = _ := by ring
  have hεf2 : εf ≤ 1 / 2 := by
    have h1 : 2 * (F₁ * B) * x ≤ 1 := q12.trans hsmall
    linarith
  have hεp2 : εp ≤ 1 / 2 := by
    have h1 : 2 * (F₂ * B) * x ≤ 1 := q13.trans hsmall
    linarith
  have hFBx : 0 ≤ F₁ * B * x := by positivity
  have hFBy : 0 ≤ F₁ * B * x * (C_br + 1) := by positivity
  have hq11 : err + 2 * (F₁ * B * x * (C_br + 1)) ≤ C_b * (x + err) := by
    have h1 : a11 * x = 2 * (F₁ * B * x * (C_br + 1)) := by simp only [a11]; ring
    linarith
  have hcbpre : 0 < Bf.c_broad s - err := by
    have h1 := hR₀.c_broad
    linarith
  -- the sharp coefficient
  have hTs := H.clock_pos s
  have hTs1 := H.clock_le_one s
  have htT : st.t ≤ H.clock s := by
    rw [hteq, H.clock_succ]; exact mul_le_of_le_one_left hTs.le P.hq_lt1.le
  have hDsharp : (1 - εf)⁻¹ * (1 + εp) ^ 2 * D ≤ 1 + st.t ^ Freedman.kPar := by
    have h1 := sharp_factor_le hεf0 hεf2 hεp0 (hεp2.trans (by norm_num))
    have hTk1 : H.clock s ^ Freedman.kPar ≤ 1 := Real.rpow_le_one hTs.le hTs1
      (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; positivity)
    have hTk0 : 0 ≤ H.clock s ^ Freedman.kPar := Real.rpow_nonneg hTs.le _
    have hTk : P.q * H.clock s ^ Freedman.kPar ≤ 1 := by
      have := mul_le_mul P.hq_lt1.le hTk1 hTk0 zero_le_one
      linarith
    have hTa : H.clock s ^ (Freedman.aStarPar / 2) ≤ 1 :=
      Real.rpow_le_one hTs.le hTs1 (by unfold Freedman.aStarPar Freedman.sPar; positivity)
    have hTa0 : 0 ≤ H.clock s ^ (Freedman.aStarPar / 2) := Real.rpow_nonneg hTs.le _
    have hD2 : D ≤ 2 + C₁ := by
      have := mul_le_mul_of_nonneg_left hTa hC₁
      linarith [hrm.D_le]
    have hθr : θ ≤ B * (H.clock s ^ (Freedman.aStarPar / 2) * x) := by
      refine hθL.trans (mul_le_mul_of_nonneg_left ?_ hB)
      exact mul_le_mul_of_nonneg_right (rootExp_clock_le ht htT hTs1) hx.le
    have h2 : 2 * εf + 6 * εp ≤
        (2 * F₁ + 6 * F₂) * (B * (H.clock s ^ (Freedman.aStarPar / 2) * x)) := by
      have := mul_le_mul_of_nonneg_left hθr (show 0 ≤ 2 * F₁ + 6 * F₂ by positivity)
      linarith
    have h3 : (2 * εf + 6 * εp) * D ≤ (C₁' - C₁) * H.clock s ^ (Freedman.aStarPar / 2) := by
      have h4 : (2 * F₁ + 6 * F₂) * B * (2 + C₁) * x ≤ C₁' - C₁ := by
        have h5 : a14 * x ≤ 1 := q14.trans hsmall
        simp only [a14] at h5
        rwa [div_mul_eq_mul_div, div_le_one hdC] at h5
      calc (2 * εf + 6 * εp) * D
          ≤ (2 * F₁ + 6 * F₂) * (B * (H.clock s ^ (Freedman.aStarPar / 2) * x)) * (2 + C₁) :=
            mul_le_mul h2 hD2 hrm.D_nn (by positivity)
        _ = (2 * F₁ + 6 * F₂) * B * (2 + C₁) * x * H.clock s ^ (Freedman.aStarPar / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hTa0
    have h6 := mul_le_mul_of_nonneg_right h1 hrm.D_nn
    have h7 := SweepCommit.sweep_sharp_diag_half_slack P.hq0 P.hq_lt1 (hC₁.trans_lt hC₁') hTs
      ((GapC.clock_le_zero H s).trans hcl)
    have h8 : 0 ≤ (P.q ^ Freedman.kPar - P.q) / 2 * H.clock s ^ Freedman.kPar :=
      mul_nonneg (half_pos (sharpSlack_pos P.hq0 P.hq_lt1)).le hTk0
    rw [hteq, H.clock_succ]
    linarith [hrm.D_le]
  -- diagonal of the resolvent
  have hGd : ∀ i ∈ st.activeSet, ‖st.fullRes i i‖ ≤ M_G := fun i hi => by
    rw [hMGdef]
    exact hGdiag_of_lag st (M_U := Λ₀) hcA hCr (fun i hi => b3.trans (hF.A_buf i hi).1)
      (fun i hi => (hF.r_buf i hi).2.2.trans b2) (fun i hi => (hlag.sup i hi).trans (by
        have h2 : H.clock s ^ lagExp ≤ 1 := Real.rpow_le_one hTs.le hTs1 lagExp_pos.le
        calc Λ * H.clock s ^ lagExp ≤ Λ₀ * 1 :=
              mul_le_mul hlag.Λ_le h2 (Real.rpow_nonneg hTs.le _) hΛ₀
          _ = Λ₀ := mul_one _)) i hi
  -- the margins
  have m12 : st.t * (Bf.c_r s / 2) ≤ 12 := by
    have h1 : C_r * x ≤ 1 := q5.trans hsmall
    have h2 : st.t * Bf.c_r s ≤ 2 * x * C_r :=
      mul_le_mul hx2 ((hO.r_le s).trans b2) z1.le (by positivity)
    linarith
  have mA : ∀ i ∈ st.activeSet, ‖st.siteA i - 1‖ ≤ 1 / 3 - LA * θ := fun i hi => by
    linarith [(hF.A_buf i hi).2.2, hR.A1, Bf.hA1 (s + 1)]
  have mB : ρ_sw + (st.t * (C_D * θ) + (4 * (Bf.C_A s + Bf.C_A (s + 1)) * LA *
      Real.sqrt (M_G / Bf.c_r s) ^ 2 + 6 * Bf.C_A s ^ 2 * Real.sqrt (M_G / Bf.c_r s) ^ 2 /
        Bf.c_r s) * θ) / 2 ≤ P.ρ_shift := by
    have h1 : st.t * (C_D * θ) ≤ 1 * (C_D * (B * x)) :=
      mul_le_mul ht1 (mul_le_mul_of_nonneg_left hθx hCD) (mul_nonneg hCD hθ0) zero_le_one
    have h2 : (4 * (Bf.C_A s + Bf.C_A (s + 1)) * LA * Real.sqrt (M_G / Bf.c_r s) ^ 2 +
        6 * Bf.C_A s ^ 2 * Real.sqrt (M_G / Bf.c_r s) ^ 2 / Bf.c_r s) * θ ≤
        (4 * (C_A + C_A) * La * CG ^ 2 + 6 * C_A ^ 2 * CG ^ 2 / c_r) * (B * x) := by
      gcongr
    have h3 : D₁ * x ≤ γ := by
      have h4 : D₁ / γ * x ≤ 1 := q6.trans hsmall
      rwa [div_mul_eq_mul_div, div_le_one hγ] at h4
    have h5 : D₁ * x = 1 * (C_D * (B * x)) +
        (4 * (C_A + C_A) * La * CG ^ 2 + 6 * C_A ^ 2 * CG ^ 2 / c_r) * (B * x) := by
      simp only [D₁]; ring
    have h6 : 0 ≤ D₁ * x := by positivity
    linarith
  have mH : ((1 + LA / Bf.c_A s * θ) * (κ_sw * st.t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) +
      Bf.C_A (s + 1) * Real.sqrt (4 * Real.sqrt (M_G / Bf.c_r s) *
        max (1 / Bf.c_A s) M_G ^ 2 / Bf.c_r s) * st.t ^ (1 / 4 : ℝ) * ψ) ^ 4 ≤
      (3 / 4 : ℝ) * st.t ^ (1 + Freedman.deltaPar) := by
    have b9 : Bf.C_A (s + 1) * Real.sqrt (4 * Real.sqrt (M_G / Bf.c_r s) *
        max (1 / Bf.c_A s) M_G ^ 2 / Bf.c_r s) ≤ C4 := by
      simp only [C4]; gcongr
    have h1 := hfm _ hratio0 hratio (by
        have h4 : D₂ / kq * x ≤ 1 := q7.trans hsmall
        rwa [div_mul_eq_mul_div, div_le_one hkq] at h4)
    refine le_trans (pow_le_pow_left₀ ?_ (add_le_add (le_refl _) ?_) 4) h1
    · have := Real.rpow_nonneg (mul_nonneg hκ0 (Real.rpow_nonneg ht.le (1 + Freedman.deltaPar)))
        (1 / 4 : ℝ)
      have := Real.rpow_nonneg ht.le (1 / 4 : ℝ)
      positivity
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right b9 (Real.rpow_nonneg ht.le _)) hψ0
  have mS : (1 + LA / Bf.c_A s * θ) * (Bf.C_sp s + err) + 4 * Bf.C_A (s + 1) *
      Real.sqrt (M_G / Bf.c_r s) * max (1 / Bf.c_A s) M_G * st.t ^ (-3 * Freedman.betaPar) * ψ ≤
        Bf.C_sp (s + 1) := by
    have h1 : LA / Bf.c_A s * θ * (Bf.C_sp s + err) ≤ La / c_A * B * x * (C_sp + 1) :=
      mul_le_mul hratio (by linarith) (by linarith) (by positivity)
    have hn0 : 0 ≤ st.t ^ (-3 * Freedman.betaPar) * ψ :=
      mul_nonneg (Real.rpow_nonneg ht.le _) hψ0
    have h2 : 4 * Bf.C_A (s + 1) * Real.sqrt (M_G / Bf.c_r s) * max (1 / Bf.c_A s) M_G *
        (st.t ^ (-3 * Freedman.betaPar) * ψ) ≤ 4 * C_A * CG * Cw * (Cψ * x) := by
      refine mul_le_mul ?_ hψn hn0 (by positivity)
      gcongr
    have h3 : a8 * x = La / c_A * B * x * (C_sp + 1) +
        4 * C_A * CG * Cw * (Cψ * x) := by simp only [a8]; ring
    have h4 := hR₀.C_sp
    have h5 : 4 * Bf.C_A (s + 1) * Real.sqrt (M_G / Bf.c_r s) * max (1 / Bf.c_A s) M_G *
        st.t ^ (-3 * Freedman.betaPar) * ψ = 4 * Bf.C_A (s + 1) * Real.sqrt (M_G / Bf.c_r s) *
        max (1 / Bf.c_A s) M_G * (st.t ^ (-3 * Freedman.betaPar) * ψ) := by ring
    rw [h5]
    linarith
  have mF : P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * st.t ^ (-3 : ℝ) :=
    (mul_le_mul_of_nonneg_right g6 (Real.rpow_nonneg ht.le _)).trans (hmf (q9.trans hsmall))
  have mSf := (hsf (Bf.C_A (s + 1)) (Bf.c_r s) b1 z5 b5 (q10.trans hsmall)).trans z8
  have mbl : Bf.c_broad (s + 1) ≤ (1 + εf)⁻¹ * (Bf.c_broad s - err) := by
    refine Buf0.lower_mul_margin hcbpre.le hεf0 ?_
    have h1 := hR₀.c_broad
    have h2 : εf * (Bf.c_broad s - err) ≤ F₁ * B * x * (C_br + 1) :=
      mul_le_mul hεfx (by linarith [hO.broad_le s]) hcbpre.le hFBx
    linarith
  have mbu : (1 - εf)⁻¹ * (Bf.C_broad s + err) ≤ Bf.C_broad (s + 1) := by
    refine Buf0.upper_mul_margin (by linarith) hεf0 hεf2 ?_
    have h1 := hR₀.C_broad
    have h2 : εf * (Bf.C_broad s + err) ≤ F₁ * B * x * (C_br + 1) :=
      mul_le_mul hεfx (by linarith) (by linarith) hFBx
    linarith
  have mCs : (1 - εf)⁻¹ * C_s ≤ P.C_sharp := by
    refine le_trans (mul_le_mul_of_nonneg_right ((inv_one_sub_le hεf0 hεf2).trans ?_) hrm.Cs_nn) hCsh
    have h1 : 2 * (F₁ * B) * x ≤ C_b * x := q12
    linarith
  have r1 : Bf.c_r (s + 1) ≤ Bf.c_r s - θ := by linarith [hR.c_r]
  have r2 : Bf.C_r s + θ ≤ Bf.C_r (s + 1) := by linarith [hR.C_r]
  have r3 : Bf.c_A (s + 1) ≤ Bf.c_A s - LA * θ := by linarith [hR.c_A]
  have r4 : Bf.C_A s + LA * θ ≤ Bf.C_A (s + 1) := by linarith [hR.C_A]
  have r5 : θ / Bf.c_r s ≤ 1 / 4 := by rw [div_le_iff₀ z1]; linarith
  have r6 : εf < 1 := hεf2.trans_lt (by norm_num)
  have r7 : εp < 1 := hεp2.trans_lt (by norm_num)
  subst hεfdef hεpdef hLAdef
  exact ⟨{
    hstage_sw := hF.stage_eq
    ht_sw := hteq
    ht0_sw := hF.t0_eq
    hE_sw := hF.E_mem
    hmetric_sw := hF.metric
    hfrac_sw := hF.frac
    hTT_sw := hF.term_unit
    c_r_pre := Bf.c_r s
    C_r_pre := Bf.C_r s
    A_min := Bf.c_A s
    M_A := Bf.C_A s
    M_A' := Bf.C_A (s + 1)
    M_G := M_G
    M_diag := C_D * θ
    ρ_pre := ρ_sw
    H_pre := κ_sw * st.t ^ (1 + Freedman.deltaPar)
    C_sp_pre := Bf.C_sp s + err
    c_broad_pre := Bf.c_broad s - err
    C_broad_pre := Bf.C_broad s + err
    D_sharp_pre := D
    C_sharp_pre := C_s
    D_pre1 := 1 + st.t ^ Freedman.kPar
    C_s_pre1 := P.C_sharp
    θ₁ := θ
    ψ₁ := ψ
    hcr_pos := z1
    hcr_le := hO.r_le s
    hcr12 := m12
    hAmin := z2
    hMA := z4
    hMA' := z5
    hMG := hMG
    hMdiag := mul_nonneg hCD hθ0
    hHpre := mul_nonneg hκ0 (Real.rpow_nonneg ht.le _)
    hCsp_pre := by linarith
    hcb_pre := hcbpre
    hθ0 := hθ0
    hθ4 := r5
    hψ0 := hψ0
    hr_pre := hF.r_buf
    hA_pre := fun i hi => ⟨(hF.A_buf i hi).1, (hF.A_buf i hi).2.1, mA i hi⟩
    hGdiag := hGd
    hr_margin := ⟨r1, r2⟩
    hA_margin := ⟨hLA2, r3, r4, le_refl (Bf.C_A (s + 1))⟩
    hB_pre := hrm.room.shifted
    hB_margin := mB
    hH_in := hrm.room.fourth
    hH_margin := mH
    hsp_pre := hFsp
    hsp_near := mS
    hmet_far := mF
    hsp_far := mSf
    hbroad_pre := hFbr
    hsharp_pre := hrm.room.sharp
    hDsharp_nn := hrm.D_nn
    hform_margin := ⟨r6, r7, mbl, mbu, hDsharp, le_rfl, mCs, le_refl P.C_sharp⟩ },
    hMGdef, hθdef, hψdef, rfl⟩

end

end Anderson3D.GapAJoin
