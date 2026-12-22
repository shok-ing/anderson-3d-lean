import Anderson3D.HeatProcessExec4

/-!
# Part B, section 5: Concrete Adaptive Heat Process Execution, Deterministic No-Numerical-Failure
& Representative Bounds `(2)` off `concreteTotalNumFail`

Section 3D of Part B (`Anderson3D.HeatExec`):
1. **Opaque-Variable Absorption & Counter Helpers**:
   - Unpacks all 9 strict inequalities from `ω ∉ concreteBranchFail ctx a`,
   - Bridges `extraRevCount` to `slotRevInd` via `AdaptiveQueryProcess.nthSelectedSlot`,
   - Proves Stops 1, 2, 3, 8 never fire and `(richRun ctx a ctx.N ω).status ≠ .active`.
2. **Exact Telescoping & Queue-Coverage Invariant (`RichTraceInv`)**:
   - Proves exact step-by-step telescoping for `G_full - G⁰(E_init)`, `frozenRow - initFrozenRow`,
     `safeRowScore` across arbitrary ridge/checkpoint resets, extra-pivot proximity to `revCenters`,
     and survivor separation `⌈t^{-u}⌉ < dist₁(x, c_r)` on every `.completed` branch.
3. **Preparatory tools for the 4-term decomposition** (`he5_prim_cs_sums`, `he5_near_prim_card_le`,
   `he5_nearby_rev_steps_card_le`, `he5_step_pointwise`, `he5_six_term_split`).

Not in this file, but in `GapB7`, `GapB7b`, `GapB8b`, `GapB9a` and the modules `GapBIn*`: the
discharge of `checkP1`/`checkP2`/`checkP4`/`selectPrimaryOrFail`/`advanceChildFail` (Stops P1, P2,
P4, 6) and the five representative bounds `(2)`.


`he5_near_prim_card_le` and
`he5_nearby_rev_steps_card_le` are elaborated under `open Classical` with `HeatStopStatus.active`
spelled out.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.HeatExec

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.ResetGeom
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.AdaptiveHeat
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay
open AndersonTools.Traces

noncomputable section

section DeterministicNoNumFail

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-! ### 5A. Elementary Norm Helpers & Opaque-Variable `HeatExecClockOK` Absorptions -/

lemma he5_lpNorm2_add_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    lpNorm2 (u + v) ≤ lpNorm2 u + lpNorm2 v :=
  Traces.vecNorm_add_le u v

lemma he5_lpNorm2_sum_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℂ) :
    lpNorm2 (∑ k ∈ s, f k) ≤ ∑ k ∈ s, lpNorm2 (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [lpNorm2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (he5_lpNorm2_add_le (f a) (∑ k ∈ s, f k)).trans (add_le_add le_rfl ih)

lemma he5_lpNorm2_smul {ι : Type*} [Fintype ι] (c : ℂ) (u : ι → ℂ) :
    lpNorm2 (c • u) = ‖c‖ * lpNorm2 u := by
  unfold lpNorm2
  rw [← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ => by simp [mul_pow]

lemma he5_lpNorm4_add_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    lpNorm4 (u + v) ≤ lpNorm4 u + lpNorm4 v := by
  have h := SweepCommit.l4_norm_add_le u v
  have hss : ∀ x : ℝ, 0 ≤ x → x ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt x) := fun x hx => by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num
  unfold lpNorm4
  rwa [hss _ (Finset.sum_nonneg fun _ _ => by positivity),
    hss _ (Finset.sum_nonneg fun _ _ => by positivity),
    hss _ (Finset.sum_nonneg fun _ _ => by positivity)] at h

lemma he5_lpNorm4_sum_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℂ) :
    lpNorm4 (∑ k ∈ s, f k) ≤ ∑ k ∈ s, lpNorm4 (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [lpNorm4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (he5_lpNorm4_add_le (f a) (∑ k ∈ s, f k)).trans (add_le_add le_rfl ih)

lemma he5_lpNorm4_smul {ι : Type*} [Fintype ι] (c : ℂ) (u : ι → ℂ) :
    lpNorm4 (c • u) = ‖c‖ * lpNorm4 u := by
  have h4 : (lpNorm4 (c • u)) ^ 4 = (‖c‖ * lpNorm4 u) ^ 4 := by
    rw [mul_pow, lpNorm4_pow4, lpNorm4_pow4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_pow]
  have hle1 : lpNorm4 (c • u) ≤ ‖c‖ * lpNorm4 u :=
    le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (norm_nonneg _) (lpNorm4_nonneg _)) h4.le
  have hle2 : ‖c‖ * lpNorm4 u ≤ lpNorm4 (c • u) :=
    le_of_pow_le_pow_left₀ (by norm_num) (lpNorm4_nonneg _) h4.ge
  exact le_antisymm hle1 hle2

lemma he5_hsNorm_add_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A B : Matrix ι₁ ι₂ ℂ) :
    hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have heq : ∀ M : Matrix ι₁ ι₂ ℂ, hsNorm M = lpNorm2 (fun p : ι₁ × ι₂ => M p.1 p.2) := fun M => by
    unfold hsNorm hsNormSq lpNorm2; rw [Fintype.sum_prod_type]
  rw [heq, heq, heq]
  exact he5_lpNorm2_add_le (fun p : ι₁ × ι₂ => A p.1 p.2) (fun p : ι₁ × ι₂ => B p.1 p.2)

lemma he5_hsNorm_sum_le {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    (s : Finset κ) (f : κ → Matrix ι₁ ι₂ ℂ) :
    hsNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, hsNorm (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hsNorm, hsNormSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (he5_hsNorm_add_le (f a) (∑ k ∈ s, f k)).trans (add_le_add le_rfl ih)

lemma he5_dist_max_weight (L : ℕ) [NeZero L] (i j c : Torus3D L) :
    (1 + (torusL1Dist L i j : ℝ)) ^ betaPar ≤
      2 * max ((1 + (torusL1Dist L i c : ℝ)) ^ betaPar) ((1 + (torusL1Dist L j c : ℝ)) ^ betaPar) := by
  have hβ0 : 0 < betaPar := by unfold betaPar; norm_num
  have hβ1 : betaPar ≤ 1 := by unfold betaPar; norm_num
  have htri : (torusL1Dist L i j : ℝ) ≤ (torusL1Dist L i c : ℝ) + (torusL1Dist L j c : ℝ) := by
    rw [torusL1Dist_comm L j c]; exact_mod_cast torusL1Dist_triangle L i c j
  have h1 : 1 + (torusL1Dist L i j : ℝ) ≤ 2 * max (1 + (torusL1Dist L i c : ℝ)) (1 + (torusL1Dist L j c : ℝ)) := by
    have hmi := le_max_left (1 + (torusL1Dist L i c : ℝ)) (1 + (torusL1Dist L j c : ℝ))
    have hmj := le_max_right (1 + (torusL1Dist L i c : ℝ)) (1 + (torusL1Dist L j c : ℝ))
    linarith only [htri, hmi, hmj]
  have hm_nn : 0 ≤ max (1 + (torusL1Dist L i c : ℝ)) (1 + (torusL1Dist L j c : ℝ)) :=
    le_trans (by positivity) (le_max_left _ _)
  have h2 : (2 : ℝ) ^ betaPar ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1).trans_eq (Real.rpow_one 2)
  calc (1 + (torusL1Dist L i j : ℝ)) ^ betaPar
      ≤ (2 * max (1 + (torusL1Dist L i c : ℝ)) (1 + (torusL1Dist L j c : ℝ))) ^ betaPar :=
        Real.rpow_le_rpow (by positivity) h1 hβ0.le
    _ = (2 : ℝ) ^ betaPar * (max (1 + (torusL1Dist L i c : ℝ)) (1 + (torusL1Dist L j c : ℝ))) ^ betaPar :=
        Real.mul_rpow (by norm_num) hm_nn
    _ ≤ 2 * (max (1 + (torusL1Dist L i c : ℝ)) (1 + (torusL1Dist L j c : ℝ))) ^ betaPar :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hm_nn _)
    _ = 2 * max ((1 + (torusL1Dist L i c : ℝ)) ^ betaPar) ((1 + (torusL1Dist L j c : ℝ)) ^ betaPar) := by
        congr 1; rcases le_total (1 + (torusL1Dist L i c : ℝ)) (1 + (torusL1Dist L j c : ℝ)) with h | h
        · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow (by positivity) h hβ0.le)]
        · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (by positivity) h hβ0.le)]

/-- Named `S` constant appearing inside `HeatExecClockOK` (kept opaque in arithmetic helpers). -/
def he5S (c_D C_in A_bound : ℝ) : ℝ :=
  heCj c_D C_in A_bound + heCsj c_D C_in A_bound + heClin c_D C_in A_bound +
    heC1 C_in + heC2 C_in + heCpt C_in + heCw c_D A_bound + 16 * A_bound ^ 2 + C_in / c_D + 1

lemma he5_S_bounds {c_D C_in C_met A_bound lam t : ℝ} {B0 : ℕ}
    (hcD : 0 < c_D) (hCin : 1 ≤ C_in) (hA : 1 ≤ A_bound) (ht0 : 0 < t)
    (ht_ok : HeatExecClockOK c_D C_in C_met A_bound B0 lam t) :
    let S := he5S c_D C_in A_bound
    (17 : ℝ) ≤ S ∧
    ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 64 ∧
    t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / (10 : ℝ) ^ 7 ∧
    heCpt C_in ≤ S ∧ heC1 C_in ≤ S ∧ heC2 C_in ≤ S ∧ heCw c_D A_bound ≤ S ∧
    heCj c_D C_in A_bound ≤ S ∧ heCsj c_D C_in A_bound ≤ S ∧ heClin c_D C_in A_bound ≤ S ∧
    16 * A_bound ^ 2 ≤ S ∧ C_in / c_D ≤ S ∧ C_in ≤ S ∧ A_bound ≤ S := by
  intro S
  obtain ⟨hCpt, hC1, hC2, _, _, hCw, hCj, _, _, _, _, _, hCsj, _, hClin⟩ := heConsts_pos hcD hCin hA
  have hA2 : (1 : ℝ) ≤ A_bound ^ 2 := by nlinarith only [hA]
  have hdiv : 0 < C_in / c_D := div_pos (by linarith only [hCin]) hcD
  have hS17 : (17 : ℝ) ≤ S := by dsimp only [S, he5S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hClin, hA2, hdiv]
  have hmain : ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 64 := ht_ok.2.2.2.2.2.2.2.2.2.2.2.1
  have htiny : t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / (10 : ℝ) ^ 7 := by
    have hB4 : (4 : ℝ) ≤ ((2 * B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * B0 + 4 by omega)
    have hS4 : (17 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS17 4
    have hprod : (4 : ℝ) * 17 ^ 4 ≤ ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 := mul_le_mul hB4 hS4 (by positivity) (by positivity)
    have hm := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg ht0.le (1 / (10 : ℝ) ^ 26))
    linarith only [hm, hmain]
  have hCpt_le : heCpt C_in ≤ S := by dsimp only [S, he5S]; linarith only [hC1, hC2, hCw, hCj, hCsj, hClin, hA2, hdiv]
  have hCin_le : C_in ≤ S := (by unfold heCpt; linarith only [hCin] : C_in ≤ heCpt C_in).trans hCpt_le
  have hA_le : A_bound ≤ S := (by nlinarith only [hA] : A_bound ≤ 16 * A_bound ^ 2).trans
    (by dsimp only [S, he5S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hClin, hdiv])
  refine ⟨hS17, hmain, htiny, hCpt_le,
    by dsimp only [S, he5S]; linarith only [hCpt, hC2, hCw, hCj, hCsj, hClin, hA2, hdiv],
    by dsimp only [S, he5S]; linarith only [hCpt, hC1, hCw, hCj, hCsj, hClin, hA2, hdiv],
    by dsimp only [S, he5S]; linarith only [hCpt, hC1, hC2, hCj, hCsj, hClin, hA2, hdiv],
    by dsimp only [S, he5S]; linarith only [hCpt, hC1, hC2, hCw, hCsj, hClin, hA2, hdiv],
    by dsimp only [S, he5S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hClin, hA2, hdiv],
    by dsimp only [S, he5S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hA2, hdiv],
    by dsimp only [S, he5S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hClin, hdiv],
    by dsimp only [S, he5S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hClin, hA2],
    hCin_le, hA_le⟩

/-- Opaque-variable absorption: `C_mul * (2 B0 + 4) * S^4 * t^e ≤ (1 / 64) * t^target` when `e ≥ target + 2 · 10^{-26}`. -/
lemma he5_absorb_S4_rpow {S t e target C_mul : ℝ} {B0 : ℕ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (_hS0 : 0 ≤ S) (hC0 : 0 ≤ C_mul)
    (hmain : ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 64)
    (htiny : t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / (10 : ℝ) ^ 7)
    (he : target + 2 / (10 : ℝ) ^ 26 ≤ e) (hC : C_mul ≤ (10 : ℝ) ^ 7) :
    C_mul * ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ e ≤ (1 / 64 : ℝ) * t ^ target := by
  have hpow1 : t ^ e ≤ t ^ (target + 2 / (10 : ℝ) ^ 26) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 he
  have hsplit : t ^ (target + 2 / (10 : ℝ) ^ 26) =
      t ^ (1 / (10 : ℝ) ^ 26) * t ^ (1 / (10 : ℝ) ^ 26) * t ^ target := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
  have hCt : C_mul * t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 := by
    have h1 := mul_le_mul hC htiny (Real.rpow_nonneg ht0.le _) (by positivity)
    linarith only [h1]
  have h1 := mul_le_mul_of_nonneg_left (hpow1.trans_eq hsplit) (by positivity : 0 ≤ C_mul * ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4)
  calc C_mul * ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ e
      ≤ (C_mul * t ^ (1 / (10 : ℝ) ^ 26)) * (((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ (1 / (10 : ℝ) ^ 26)) * t ^ target :=
        h1.trans_eq (by ring)
    _ ≤ (1 * (1 / 64)) * t ^ target := mul_le_mul_of_nonneg_right (mul_le_mul hCt hmain (by positivity) zero_le_one) (Real.rpow_nonneg ht0.le _)
    _ = (1 / 64 : ℝ) * t ^ target := by ring

/-- Opaque-variable absorption without `(2 B0 + 4)` factor: `C_mul * S^4 * t^e ≤ (1 / 64) * t^target`. -/
lemma he5_absorb_S4_plain {S t e target C_mul : ℝ} {B0 : ℕ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hS0 : 0 ≤ S) (hC0 : 0 ≤ C_mul)
    (hmain : ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 64)
    (htiny : t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / (10 : ℝ) ^ 7)
    (he : target + 2 / (10 : ℝ) ^ 26 ≤ e) (hC : C_mul ≤ (10 : ℝ) ^ 7) :
    C_mul * S ^ 4 * t ^ e ≤ (1 / 64 : ℝ) * t ^ target := by
  have hB1 : (1 : ℝ) ≤ ((2 * B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * B0 + 4 by omega)
  have h1 : C_mul * S ^ 4 * t ^ e ≤ C_mul * ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 * t ^ e := by
    have hm := mul_le_mul_of_nonneg_left hB1 hC0; rw [mul_one] at hm
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (pow_nonneg hS0 4)) (Real.rpow_nonneg ht0.le _)
  exact h1.trans (he5_absorb_S4_rpow ht0 ht1 hS0 hC0 hmain htiny he hC)

/-- Opaque-variable `heCsm` absorption for `(P4)` conditional mean sum (`heCsm * (2A)^2 * t^{0.0029} ≤ 1/100`). -/
lemma he5_heCsm_absorb :
    heCsm ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (2 * ctx.D.inp.A_bound) ^ 2 *
      ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) ≤ 1 / 100 := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hcD := ctx.D.hcD_pos; have hCin := ctx.D.hCin_ge1; have hA := ctx.D.inp.hA_ge1
  have ⟨hS17, hSmain, hStiny, _, hC1_le, _, _, _, _, _, h16A_le, hdiv_le, _, _⟩ :=
    he5_S_bounds hcD hCin hA ht0 ctx.ht_ok
  have hL := ctx.ht_ok.2.2.2.2.2.2.2.2.2.1
  set L := heCD1 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound + heCD2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound +
    heCc2 ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.C_in / ctx.D.c_D) * (2 * ctx.D.inp.A_bound) ^ 2 +
    heC4 ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.C_in / ctx.D.c_D) ^ 2 * (2 * ctx.D.inp.A_bound) ^ 4 +
    heCpt ctx.D.C_in * Real.sqrt (ctx.D.C_in / ctx.D.c_D) * heCD0 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound + 1
  have ⟨hCpt, hC1, _, hC4, hCc2, _, _, _, _, hCD0, hCD1, hCD2, _, _, _⟩ := heConsts_pos hcD hCin hA
  have hrat_ge1 : 1 ≤ ctx.D.C_in / ctx.D.c_D := (one_le_div hcD).mpr ctx.D.hCD_le
  have hsqrt_le : Real.sqrt (ctx.D.C_in / ctx.D.c_D) ≤ ctx.D.C_in / ctx.D.c_D := by
    have h1 := Real.one_le_sqrt.mpr hrat_ge1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (ctx.D.C_in / ctx.D.c_D))
    rwa [mul_one, Real.mul_self_sqrt (by positivity)] at h2
  have hA2_ge1 : (1 : ℝ) ≤ (2 * ctx.D.inp.A_bound) ^ 2 := by nlinarith only [hA]
  have hL_ge : heCD1 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound ≤ L ∧
      heCD2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound ≤ L ∧
      heCc2 ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.C_in / ctx.D.c_D) ≤ L ∧
      (1 : ℝ) ≤ L := by
    have hnn1 : 0 ≤ heC4 ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.C_in / ctx.D.c_D) ^ 2 * (2 * ctx.D.inp.A_bound) ^ 4 := by positivity
    have hnn2 : 0 ≤ heCpt ctx.D.C_in * Real.sqrt (ctx.D.C_in / ctx.D.c_D) * heCD0 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := by positivity
    have hnn3 : 0 ≤ heCc2 ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.C_in / ctx.D.c_D) * (2 * ctx.D.inp.A_bound) ^ 2 := by positivity
    have hcc : heCc2 ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.C_in / ctx.D.c_D) ≤
        heCc2 ctx.D.C_in ctx.D.inp.A_bound * (ctx.D.C_in / ctx.D.c_D) * (2 * ctx.D.inp.A_bound) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hA2_ge1
    refine ⟨by dsimp only [L]; linarith only [hCD2, hnn3, hnn1, hnn2],
      by dsimp only [L]; linarith only [hCD1, hnn3, hnn1, hnn2],
      by dsimp only [L]; linarith only [hCD1, hCD2, hcc, hnn1, hnn2],
      by dsimp only [L]; linarith only [hCD1, hCD2, hnn3, hnn1, hnn2]⟩
  have hcross : Real.sqrt (ctx.D.C_in / ctx.D.c_D) * Real.sqrt (8 * heCc2 ctx.D.C_in ctx.D.inp.A_bound * heCD2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ≤
      4 * L := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (ctx.D.C_in / ctx.D.c_D) * (8 * heCc2 ctx.D.C_in ctx.D.inp.A_bound * heCD2 ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ≤
        (4 * L) ^ 2 := by
      have h2 := mul_le_mul hL_ge.2.2.1 hL_ge.2.1 hCD2.le (by positivity : 0 ≤ L)
      nlinarith only [h2, sq_nonneg L]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith only [hL_ge.2.2.2]))
  have hcsm_le : heCsm ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound ≤ 16 * (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 + 230 * L := by
    unfold heCsm
    have hterm1 : heC1 ctx.D.C_in * Real.sqrt (ctx.D.C_in / ctx.D.c_D) ≤ (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 := by
      rw [sq]; exact mul_le_mul hC1_le (hsqrt_le.trans hdiv_le) (Real.sqrt_nonneg _) (by linarith only [hS17])
    linarith only [hterm1, hL_ge.1, hL_ge.2.1, hL_ge.2.2.1, hL_ge.2.2.2, hcross]
  have h4A_le : (2 * ctx.D.inp.A_bound) ^ 2 ≤ he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound :=
    (by nlinarith only [sq_nonneg ctx.D.inp.A_bound] : (2 * ctx.D.inp.A_bound) ^ 2 ≤ 16 * ctx.D.inp.A_bound ^ 2).trans h16A_le
  have hpow1 : ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) =
      ctx.D.inp.t ^ (1 / 10000 : ℝ) * ctx.D.inp.t ^ (28 / 10000 : ℝ) := by
    rw [← Real.rpow_add ht0]; congr 1; unfold deltaPar; norm_num
  have hSt : he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (28 / 10000 : ℝ) ≤ 1 / (10 : ℝ) ^ 7 := by
    have hpow2 : ctx.D.inp.t ^ (28 / 10000 : ℝ) ≤ ctx.D.inp.t ^ (2 / (10 : ℝ) ^ 26) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    have hsplit : ctx.D.inp.t ^ (2 / (10 : ℝ) ^ 26) =
        ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) * ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hS1 : he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 := by
      have hB : (1 : ℝ) ≤ ((2 * ctx.D.inp.B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * ctx.D.inp.B0 + 4 by omega)
      have hS_pow : he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound ≤ (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 4 := by
        have h1 : (1 : ℝ) ≤ he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound := by linarith only [hS17]
        exact le_self_pow₀ h1 (by norm_num)
      have hm := mul_le_mul hB hS_pow (by linarith only [hS17]) (by positivity); rw [one_mul] at hm
      have hm2 := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg ht0.le (1 / (10 : ℝ) ^ 26))
      linarith only [hm2, hSmain]
    calc he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (28 / 10000 : ℝ)
        ≤ (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26)) *
            ctx.D.inp.t ^ (1 / (10 : ℝ) ^ 26) := by
          rw [mul_assoc, ← hsplit]; exact mul_le_mul_of_nonneg_left hpow2 (by linarith only [hS17])
      _ ≤ 1 * (1 / (10 : ℝ) ^ 7) := mul_le_mul hS1 hStiny (Real.rpow_nonneg ht0.le _) zero_le_one
      _ = 1 / (10 : ℝ) ^ 7 := one_mul _
  have hpart1 : 16 * (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 * (2 * ctx.D.inp.A_bound) ^ 2 *
      ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) ≤ 1 / 200 := by
    have hS3 : (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 * (2 * ctx.D.inp.A_bound) ^ 2 ≤
        (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 4 := by
      have h1 : (2 * ctx.D.inp.A_bound) ^ 2 ≤ (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 := by
        nlinarith only [h4A_le, hS17]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound))
      linarith only [h2, show (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 * (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 =
        (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 4 by ring]
    have h2 := he5_absorb_S4_plain (S := he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) (t := ctx.D.inp.t)
      (e := (29 / 100 : ℝ) * deltaPar) (target := 0) (C_mul := 1600) (B0 := ctx.D.inp.B0) ht0 ht1
      (by linarith only [hS17]) (by norm_num) hSmain hStiny (by unfold deltaPar; norm_num) (by norm_num)
    rw [Real.rpow_zero, mul_one] at h2
    have h3 : 16 * ((he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 * (2 * ctx.D.inp.A_bound) ^ 2) *
        ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) ≤
        16 * (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 4 * ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS3 (by norm_num)) (Real.rpow_nonneg ht0.le _)
    linarith only [h2, h3]
  have hpart2 : 230 * L * (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) ≤ 1 / 200 := by
    rw [hpow1]
    have h1 : (230 * L * ctx.D.inp.t ^ (1 / 10000 : ℝ)) * ((2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ (28 / 10000 : ℝ)) ≤
        (230 / 64 * (1 / 8)) * (1 / (10 : ℝ) ^ 7) := by
      refine mul_le_mul (by linarith only [hL]) ?_ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right h4A_le (Real.rpow_nonneg ht0.le _)).trans hSt
    linarith only [h1]
  have htot : heCsm ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound * (2 * ctx.D.inp.A_bound) ^ 2 *
      ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) ≤
      16 * (he5S ctx.D.c_D ctx.D.C_in ctx.D.inp.A_bound) ^ 2 * (2 * ctx.D.inp.A_bound) ^ 2 *
        ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) +
      230 * L * (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcsm_le (sq_nonneg (2 * ctx.D.inp.A_bound)))
      (Real.rpow_nonneg ht0.le ((29 / 100 : ℝ) * deltaPar))
    exact h.trans_eq (by ring)
  linarith only [htot, hpart1, hpart2]

lemma he5_Jmax_le : (ctx.J_max : ℝ) ≤ 10 / ctx.D.inp.t := by
  have ht0 := ctx.D.inp.ht_pos; have htq : ctx.D.inp.t ≤ 1 / 4 := ctx.ht_ok.2.2.1.trans (min_le_left _ _)
  have hinv_ge4 : 4 ≤ 1 / ctx.D.inp.t := by rw [le_div_iff₀ ht0]; linarith only [htq]
  have hlog : logClock ctx.D.inp.t ≤ 1 / ctx.D.inp.t - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht0)
  have hceil : (Nat.ceil (4 * (1 + logClock ctx.D.inp.t)) : ℝ) ≤ 4 * (1 + logClock ctx.D.inp.t) + 1 := by
    rcases le_or_gt (4 * (1 + logClock ctx.D.inp.t)) 0 with h | h
    · rw [Nat.ceil_eq_zero.mpr h]; simp only [Nat.cast_zero]; linarith only [hlog, hinv_ge4,
        show (0 : ℝ) ≤ logClock ctx.D.inp.t from Real.log_nonneg (by linarith only [hinv_ge4])]
    · exact (Nat.ceil_lt_add_one h.le).le
  have h10 : 10 / ctx.D.inp.t = 10 * (1 / ctx.D.inp.t) := by ring
  unfold HeatExecCtx.J_max; push_cast; linarith only [hceil, hlog, hinv_ge4, h10]

lemma he5_Next_lt_N : ctx.N_ext + 2 ≤ ctx.N := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hpow : 10 * ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) := by
    have h1 : ctx.D.inp.t ^ (-(1 + ehPar)) = ctx.D.inp.t ^ (-(995 / 1000 : ℝ) - ehPar) * ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h2 : (10 : ℝ) ≤ ctx.D.inp.t ^ (-(995 / 1000 : ℝ) - ehPar) := by
      have ht_small := (he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok).2.2.1
      have hlt : ctx.D.inp.t ^ (995 / 1000 + ehPar) ≤ 1 / (10 : ℝ) ^ 7 :=
        (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar; norm_num)).trans ht_small
      have hpos := Real.rpow_pos_of_pos ht0 (995 / 1000 + ehPar)
      rw [show -(995 / 1000 : ℝ) - ehPar = -(995 / 1000 + ehPar) by ring, Real.rpow_neg ht0.le,
        le_inv_comm₀ (by norm_num) hpos]
      linarith only [hlt]
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le _)
  have hge1 : (1 : ℝ) ≤ ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
  have hceil : (Nat.ceil (ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) : ℝ) ≤ ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hle : ((ctx.N_ext + 2 : ℕ) : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) := by
    unfold HeatExecCtx.N_ext; push_cast; linarith only [hceil, hge1, hpow]
  exact Nat.le_floor hle

lemma he5_N_eq_add : ctx.N_prim + ctx.N_ext = ctx.N := by
  have h := he5_Next_lt_N ctx; unfold HeatExecCtx.N_prim; omega

lemma he5_centeredMartVec_eq_sum {Coord State ι : Type*} [Fintype Coord] [DecidableEq Coord]
    (proc : AdaptiveQueryProcess Coord State) (P : FiniteProductSpace Coord (fun _ => Bool))
    (raw : State → Bool → (ι → ℂ)) (n : ℕ) (ω : Coord → Bool) :
    proc.centeredMartVec P raw n ω =
      ∑ k ∈ Finset.range n,
        match proc.nextCoord (proc.run k ω) with
        | none => 0
        | some c => raw (proc.run k ω) (ω c) - proc.stepMeanVec P raw (proc.run k ω) := by
  induction n with
  | zero => simp [AdaptiveQueryProcess.centeredMartVec]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-! ### 5B. Unpacking `ω ∉ concreteBranchFail`, Counter Identities & `slotRevInd` Bridge -/

/-- Exact unpacking of all 9 strict inequalities from `ω ∉ concreteBranchFail ctx a`. -/
lemma not_mem_concreteBranchFail_unpack (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) :
    let proc := mkConcreteHeatProc ctx a
    let P := ctx.P_ext
    let N := ctx.N
    (ctx.D.inp.t ^ aPar < ctx.D.inp.lam →
      ∑ k ∈ Finset.range N, proc.stepObs (fun st s => match proc.nextCoord st with
        | none => 0 | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) s then (1 : ℝ) else 0) k ω <
      ctx.D.inp.t ^ (-(4 / 1000 : ℝ))) ∧
    (ctx.D.inp.t ^ aPar < ctx.D.inp.lam →
      ∑ m ∈ Finset.range ctx.N_ext, proc.slotRevInd (fun st => decide (st.status = .active ∧ st.isExtra = true)) N
        (fun st s => match proc.nextCoord st with
          | none => false | some c => heatIsReversal (ctx.D.inp.b_ext c.1) s) m ω <
      ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9))) ∧
    (∀ k ≤ N, lpNorm2 (proc.centeredMartVec P (fun st s =>
      if st.status = .active ∧ st.isExtra = false then
        match proc.nextCoord st with
        | none => 0
        | some c => heatDiagIncVec st.hCur (st.stepCoeff c s) ctx.D.inp.t (extInQ ctx.D c) (st.retSet c)
      else 0) k ω) < ctx.D.inp.t ^ ((-1 + (58 / 100 : ℝ) * deltaPar) / 2) / 10) ∧
    (∀ i : {w // w ∈ ctx.D.inp.Q}, ∀ k ≤ N,
      lpNorm2 (proc.centeredMartVec P (concreteRawRow2 ctx a i) k ω) < ctx.D.inp.t ^ (sPar / 2) / 100) ∧
    (∀ i : {w // w ∈ ctx.D.inp.Q}, ∀ k ≤ N,
      lpNorm4 (proc.centeredMartVec P (concreteRawRow4 ctx a i) k ω) < ctx.D.inp.t ^ (sPar / 2) / 100) ∧
    (∀ i j : {w // w ∈ ctx.D.inp.Q}, ∀ k ≤ N,
      ‖proc.centeredMartVec P (fun st s (_ : Unit) => concreteRawPair ctx a i j st s) k ω ()‖ <
        ctx.D.inp.t ^ (sPar / 2) / 100) ∧
    (∀ k ≤ N, hsNorm (fun i j => proc.centeredMartVec P (fun st s p =>
      (if st.status = HeatStopStatus.active ∧ st.isExtra = false then
        match proc.nextCoord st with
        | none => 0
        | some c => heatSubmatInc st.hCur (st.stepCoeff c s) (extInQ ctx.D c) (st.retSet c)
      else 0) p.1 p.2) k ω (i, j)) < ctx.D.inp.t ^ ((-1 - (1 / 2 : ℝ) * deltaPar) / 2) / 10) ∧
    (∀ i : {w // w ∈ ctx.D.inp.Q}, ∀ k ≤ N,
      ‖proc.centeredMartVec P (fun st s (_ : Unit) => concreteRawScore ctx a i st s) k ω ()‖ < 1 / 10) ∧
    (primSteps ctx a ω).card < ctx.N_prim := by
  unfold concreteBranchFail at hω
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hω
  rcases hω with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4a, h4b⟩, h4c⟩⟩, h5⟩, h6⟩, h7⟩
  refine ⟨fun hlate => ?_, fun hlate => ?_, fun k hk => ?_, fun i k hk => ?_, fun i k hk => ?_,
    fun i j k hk => ?_, fun k hk => ?_, fun i k hk => ?_, ?_⟩
  · rw [ite_eq_left hlate] at h1; exact not_le.mp h1
  · rw [ite_eq_left hlate] at h2; exact not_le.mp h2
  · exact not_le.mp fun hle => h3 k ⟨hk, hle⟩
  · exact not_le.mp fun hle => h4a i k ⟨hk, hle⟩
  · exact not_le.mp fun hle => h4b i k ⟨hk, hle⟩
  · exact not_le.mp fun hle => h4c (i, j) k ⟨hk, hle⟩
  · exact not_le.mp fun hle => h5 k ⟨hk, hle⟩
  · exact not_le.mp fun hle => h6 i k ⟨hk, hle⟩
  · have hlt : (∑ k ∈ Finset.range ctx.N,
        (if ((mkConcreteHeatProc ctx a).run k ω).status = HeatStopStatus.active ∧
            ((mkConcreteHeatProc ctx a).run k ω).isExtra = false then (1 : ℝ) else 0)) < (ctx.N_prim : ℝ) :=
      not_le.mp h7
    have hcard_eq : ((primSteps ctx a ω).card : ℝ) = ∑ k ∈ Finset.range ctx.N,
        (if ((mkConcreteHeatProc ctx a).run k ω).status = HeatStopStatus.active ∧
            ((mkConcreteHeatProc ctx a).run k ω).isExtra = false then (1 : ℝ) else 0) := by
      unfold primSteps; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [concreteProc_run_eq_proj]; dsimp only [projBranchState]; split_ifs with h <;> simp [h]
    rw [← hcard_eq] at hlt; exact_mod_cast hlt

/-- Exact cumulative formulas for `revCenters.card`, `extraRevCount`, and `readSet.card` along `richRun`. -/
lemma richRun_rev_and_read_counts (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) :
    ∀ n : ℕ,
      ((richRun ctx a n ω).revCenters.card : ℝ) =
        ∑ k ∈ Finset.range n,
          (mkConcreteHeatProc ctx a).stepObs (fun st s => match (mkConcreteHeatProc ctx a).nextCoord st with
            | none => 0 | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) s then (1 : ℝ) else 0) k ω ∧
      ((richRun ctx a n ω).extraRevCount : ℝ) =
        ∑ k ∈ (Finset.range n).filter (fun k => (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = true),
          (match (richRun ctx a k ω).nextPivot with
            | none => (0 : ℝ) | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then 1 else 0) ∧
      (richRun ctx a n ω).readSet.card =
        ((Finset.range n).filter (fun k => (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = false)).card +
        ((Finset.range n).filter (fun k => (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = true)).card := by
  have hstep : ∀ (r : RichHeatState ctx) (c : {w // w ∈ ctx.D.extCoords}) (s : Bool),
      (richStepWith ctx a r c s).revCenters = (richStepMid ctx r c s).revCenters ∧
      (richStepWith ctx a r c s).extraRevCount = (richStepMid ctx r c s).extraRevCount := by
    intro r c s; set rMid := richStepMid ctx r c s; dsimp only [richStepWith]
    by_cases h1 : (projBranchState ctx r).spatialStopTriggered c s = true
    · rw [ite_eq_left h1]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h1]
      by_cases h2 : richStepNumFailCond ctx rMid
      · rw [ite_eq_left h2]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right h2]; cases popUnreadQueue ctx rMid.readSet rMid.queue with
        | some q => exact ⟨rfl, rfl⟩
        | none =>
          have hb := advanceLevels_basic ctx a (ctx.J_max - rMid.level) { rMid with status := .active, queue := [], blockRevs := ∅ }
          exact ⟨hb.2.2.2.1, hb.2.2.2.2.2.1⟩
  intro n; induction n with
  | zero =>
    have h0 : (richInit ctx a).revCenters = ∅ ∧ (richInit ctx a).extraRevCount = 0 ∧ (richInit ctx a).readSet = ∅ := by
      unfold richInit; cases ctx.initCells a.1 with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some c =>
        dsimp only; split_ifs
        · exact ⟨(advanceLevels_basic ctx a ctx.J_max _).2.2.2.1,
            (advanceLevels_basic ctx a ctx.J_max _).2.2.2.2.2.1, (advanceLevels_basic ctx a ctx.J_max _).1⟩
        · exact ⟨rfl, rfl, rfl⟩
    simp [richRun, h0.1, h0.2.1, h0.2.2]
  | succ n ih =>
    have hnot : n ∉ Finset.range n := by simp
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    dsimp only [richRun]
    by_cases hact : (richRun ctx a n ω).status = .active
    · rw [ite_eq_left hact]
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a n ω).2.1 hact).2
      have hcn : c ∉ (richRun ctx a n ω).readSet := ((richRun_basic ctx a n ω).1 c hc).2
      have hcn_rev : c ∉ (richRun ctx a n ω).revCenters := fun h => hcn ((richRun_invariant ctx a n ω).hrev_sub h)
      have hnc : (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run n ω) = some c := by
        rw [concreteProc_nextCoord_eq, ite_eq_left hact, hc]
      rw [hc, (hstep _ c _).1, (hstep _ c _).2, (richStepWith_readSet ctx a _ c _).1,
        Finset.card_insert_of_notMem hcn]
      refine ⟨?_, ?_, ?_⟩
      · have hobs : (mkConcreteHeatProc ctx a).stepObs (fun st s => match (mkConcreteHeatProc ctx a).nextCoord st with
            | none => 0 | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) s then (1 : ℝ) else 0) n ω =
            if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then 1 else 0 := by
          unfold AdaptiveQueryProcess.stepObs; simp only [hnc]
        rw [hobs]; change ((if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then insert c (richRun ctx a n ω).revCenters else (richRun ctx a n ω).revCenters).card : ℝ) = _
        split_ifs
        · rw [Finset.card_insert_of_notMem hcn_rev, Nat.cast_add, Nat.cast_one, ih.1]
        · rw [add_zero, ih.1]
      · by_cases hex : (richRun ctx a n ω).isExtra = true
        · rw [ite_eq_left ⟨hact, hex⟩, Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
          change ((if (richRun ctx a n ω).isExtra = true ∧ heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true then (richRun ctx a n ω).extraRevCount + 1 else (richRun ctx a n ω).extraRevCount : ℕ) : ℝ) = _
          rw [hc]; cases hrv : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) <;> simp [hex, ih.2.1, hrv]; ring
        · rw [ite_eq_right (fun h => hex h.2)]
          change ((if (richRun ctx a n ω).isExtra = true ∧ heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true then (richRun ctx a n ω).extraRevCount + 1 else (richRun ctx a n ω).extraRevCount : ℕ) : ℝ) = _
          simp [hex, ih.2.1]
      · by_cases hex : (richRun ctx a n ω).isExtra = true
        · have hnf : ¬ ((richRun ctx a n ω).status = .active ∧ (richRun ctx a n ω).isExtra = false) := by simp [hex]
          rw [ite_eq_right hnf, ite_eq_left ⟨hact, hex⟩,
            Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1), ih.2.2]; omega
        · have hf : (richRun ctx a n ω).isExtra = false := Bool.eq_false_iff.mpr hex
          have hnt : ¬ ((richRun ctx a n ω).status = .active ∧ (richRun ctx a n ω).isExtra = true) := by simp [hf]
          rw [ite_eq_left ⟨hact, hf⟩, ite_eq_right hnt,
            Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1), ih.2.2]; omega
    · have hnc : (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run n ω) = none := by
        rw [concreteProc_nextCoord_eq, ite_eq_right hact]
      have hobs : (mkConcreteHeatProc ctx a).stepObs (fun st s => match (mkConcreteHeatProc ctx a).nextCoord st with
          | none => 0 | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) s then (1 : ℝ) else 0) n ω = 0 := by
        unfold AdaptiveQueryProcess.stepObs; rw [hnc]
      rw [ite_eq_right hact, hobs, add_zero, ite_eq_right (fun h => hact h.1), ite_eq_right (fun h => hact h.1)]
      exact ih

/-- Bridge from `extraRevCount` to Channel 2's `slotRevInd` sum via `nthSelectedSlot`. -/
lemma richRun_extraRevCount_le_slotRevSum (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (hex_le : (extraSteps ctx a ω).card ≤ ctx.N_ext)
    {n : ℕ} (hn : n ≤ ctx.N) :
    ((richRun ctx a n ω).extraRevCount : ℝ) ≤
      ∑ m ∈ Finset.range ctx.N_ext,
        (mkConcreteHeatProc ctx a).slotRevInd
          (fun st => decide (st.status = .active ∧ st.isExtra = true)) ctx.N
          (fun st s => match (mkConcreteHeatProc ctx a).nextCoord st with
            | none => false | some c => heatIsReversal (ctx.D.inp.b_ext c.1) s) m ω := by
  classical
  let proc := mkConcreteHeatProc ctx a
  let sel : HeatBranchState L ctx.D → Bool := fun st => decide (st.status = .active ∧ st.isExtra = true)
  let isRev : HeatBranchState L ctx.D → Bool → Bool := fun st s =>
    match proc.nextCoord st with | none => false | some c => heatIsReversal (ctx.D.inp.b_ext c.1) s
  have hsel_iff : ∀ k, sel (proc.run k ω) = true ↔
      (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = true := fun k => by
    dsimp only [sel, proc]; rw [concreteProc_run_eq_proj, decide_eq_true_eq]; rfl
  let rankOf : ℕ → ℕ := fun k => ((Finset.range k).filter fun j => sel (proc.run j ω) = true).card
  have hnth_eq : ∀ k ∈ extraSteps ctx a ω, proc.nthSelectedSlot sel ctx.N (rankOf k) ω = k := fun k hk => by
    have hkN : k < ctx.N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hks : sel (proc.run k ω) = true := (hsel_iff k).mpr (Finset.mem_filter.mp hk).2
    have hex : ∃ j < ctx.N, sel (proc.run j ω) = true ∧
        ((Finset.range j).filter fun i => sel (proc.run i ω) = true).card = rankOf k :=
      ⟨k, hkN, hks, rfl⟩
    unfold AdaptiveQueryProcess.nthSelectedSlot; rw [dite_eq_left hex]
    refine le_antisymm (Nat.find_min' hex ⟨hkN, hks, rfl⟩) ?_
    by_contra hlt; push Not at hlt
    obtain ⟨_, hjs, hjc⟩ := Nat.find_spec hex
    have hlt_c : ((Finset.range (Nat.find hex)).filter fun i => sel (proc.run i ω) = true).card < rankOf k := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; exact ⟨lt_trans hi.1 hlt, hi.2⟩, fun heq => ?_⟩)
      have hm : Nat.find hex ∈ (Finset.range k).filter (fun i => sel (proc.run i ω) = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hjs⟩
      rw [← heq] at hm; exact (lt_irrefl _) (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    exact ne_of_lt hlt_c hjc
  have hrank_lt : ∀ k ∈ extraSteps ctx a ω, rankOf k < ctx.N_ext := fun k hk => by
    have hsub : (Finset.range k).filter (fun j => sel (proc.run j ω) = true) ⊂ extraSteps ctx a ω := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun heq => ?_⟩
      · have h1 := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp h1.1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)), (hsel_iff j).mp h1.2⟩
      · rw [← heq] at hk; exact (lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    exact (Finset.card_lt_card hsub).trans_le hex_le
  have hinj : Set.InjOn rankOf (extraSteps ctx a ω : Set ℕ) := fun k₁ h1 k₂ h2 heq => by
    have := congrArg (fun m => proc.nthSelectedSlot sel ctx.N m ω) heq
    rwa [hnth_eq k₁ h1, hnth_eq k₂ h2] at this
  have hterm_eq : ∀ k ∈ extraSteps ctx a ω,
      (match (richRun ctx a k ω).nextPivot with
        | none => (0 : ℝ) | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then 1 else 0) =
      proc.slotRevInd sel ctx.N isRev (rankOf k) ω := fun k hk => by
    have hkN : k < ctx.N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hact : (richRun ctx a k ω).status = .active := (Finset.mem_filter.mp hk).2.1
    unfold AdaptiveQueryProcess.slotRevInd; dsimp only
    rw [hnth_eq k hk, ite_eq_left hkN, concreteProc_nextCoord_eq, ite_eq_left hact]
    cases hnp : (richRun ctx a k ω).nextPivot with
    | none => rfl
    | some c =>
      have hpc : proc.nextCoord (proc.run k ω) = some c := by
        rw [concreteProc_nextCoord_eq, ite_eq_left hact, hnp]
      dsimp only [isRev]; simp only [hpc]
  rw [(richRun_rev_and_read_counts ctx a ω n).2.1]
  have hsub_n : (Finset.range n).filter (fun k => (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = true) ⊆
      extraSteps ctx a ω := fun k hk => by
    have h1 := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp h1.1) hn), h1.2⟩
  calc ∑ k ∈ (Finset.range n).filter (fun k => (richRun ctx a k ω).status = .active ∧ (richRun ctx a k ω).isExtra = true), _
      ≤ ∑ k ∈ extraSteps ctx a ω,
          (match (richRun ctx a k ω).nextPivot with
            | none => (0 : ℝ) | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then 1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun k _ _ => by cases (richRun ctx a k ω).nextPivot <;> simp; split_ifs <;> norm_num
    _ = ∑ k ∈ extraSteps ctx a ω, proc.slotRevInd sel ctx.N isRev (rankOf k) ω := Finset.sum_congr rfl hterm_eq
    _ = ∑ m ∈ (extraSteps ctx a ω).image rankOf, proc.slotRevInd sel ctx.N isRev m ω :=
        (Finset.sum_image (f := fun m => proc.slotRevInd sel ctx.N isRev m ω) (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ m ∈ Finset.range ctx.N_ext, proc.slotRevInd sel ctx.N isRev m ω :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm => by rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; exact Finset.mem_range.mpr (hrank_lt k hk))
          (fun m _ _ => by unfold AdaptiveQueryProcess.slotRevInd; dsimp only; split_ifs; cases proc.nextCoord _ <;> simp; split_ifs <;> norm_num; exact le_rfl)

/-! ### 5C. Exact Telescoping & Queue-Coverage Pathwise Invariant (`RichTraceInv`) -/

/-- Exact rank-1 resolvent increment at step `m` of `richRun` (zero if inactive). -/
def activeGInc (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ)
    (i j : {w // w ∈ ctx.D.inp.Q}) : ℂ :=
  let r := richRun ctx a m ω
  if r.status = .active then
    match r.nextPivot with
    | none => 0
    | some c =>
        let cs := (projBranchState ctx r).stepCoeff c (ω c)
        (cs / (Real.sqrt ctx.D.inp.t : ℂ)) * r.liveRow ctx i (extInQ ctx.D c) * r.liveRow ctx j (extInQ ctx.D c)
  else 0

/-- Exact rank-1 frozen-row increment vector at step `m` of `richRun` (zero if inactive). -/
def activeRowInc (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ)
    (i : {w // w ∈ ctx.D.inp.Q}) : {w // w ∈ ctx.D.inp.Q} → ℂ :=
  let r := richRun ctx a m ω
  if r.status = .active then
    match r.nextPivot with
    | none => 0
    | some c =>
        let cs := (projBranchState ctx r).stepCoeff c (ω c)
        fun j =>
          if j ∈ Finset.univ.erase (extInQ ctx.D c) then
            cs * r.liveRow ctx i (extInQ ctx.D c) * r.hCur ctx (extInQ ctx.D c) j
          else 0
  else 0

/-- Exact normalized score increment at step `m` of `richRun` for surviving row `i`. -/
def activeScoreInc (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (m : ℕ)
    (i : {w // w ∈ ctx.D.inp.Q}) : ℝ :=
  let r := richRun ctx a m ω
  if r.status = .active then
    match r.nextPivot with
    | none => 0
    | some c =>
        let rMid := richStepMid ctx r c (ω c)
        if i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ rMid.T_ext) then
          (ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full r.beta (r.rho0 * r.tau) i -
           ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i) / ctx.l
        else 0
  else 0

/-- Initial frozen row at fixed branch initial energy `E_init = (r.initLo + r.initHi) / 2`. -/
def initFrozenRow (r : RichHeatState ctx) (i j : {w // w ∈ ctx.D.inp.Q}) : ℂ :=
  if j.1 ∈ ctx.D.inp.A0 then
    (Real.sqrt ctx.D.inp.t : ℂ) * (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r.initLo + r.initHi) / 2))⁻¹ i j
  else 0

/-- Exact one-step algebraic identities for `richStepMid` (`G_full` and `frozenRow`). -/
private lemma richStepMid_exact_incs (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ}
    (hact : (richRun ctx a m ω).status = .active) {c : {w // w ∈ ctx.D.extCoords}}
    (hnp : (richRun ctx a m ω).nextPivot = some c) :
    let r := richRun ctx a m ω
    let rMid := richStepMid ctx r c (ω c)
    (∀ i j : {w // w ∈ ctx.D.inp.Q}, rMid.G_full i j - r.G_full i j = activeGInc ctx a ω m i j) ∧
    (∀ i j : {w // w ∈ ctx.D.inp.Q}, rMid.frozenRow ctx i j - r.frozenRow ctx i j = activeRowInc ctx a ω m i j) := by
  intro r rMid
  have hr := richRun_invariant ctx a m ω
  have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
  have hGT := (hr.hinv hnd).2.2
  have hcnot : c ∉ r.readSet := ((richRun_basic ctx a m ω).1 c hnp).2
  have hcnotT : c.1 ∉ r.T_ext := fun hT => by
    rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩; exact hcnot (Subtype.ext hweq.symm ▸ hw)
  have hcA : c.1 ∈ ctx.D.inp.A0 \ r.T_ext :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).1, hcnotT⟩
  have hGcc_eq : (projBranchState ctx r).G_cur (extInQ ctx.D c) (extInQ ctx.D c) =
      r.G_full (extInQ ctx.D c) (extInQ ctx.D c) := by
    simp [projBranchState, maskActive, extInQ, hcA]
  have hGcc_le : ‖r.G_full (extInQ ctx.D c) (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound := by
    simpa [torusL1Dist_self] using hr.hP1 (Or.inl hact) (extInQ ctx.D c) (extInQ ctx.D c)
      (Finset.mem_sdiff.mp c.2).1 (Finset.mem_sdiff.mp c.2).1
  have hmom := (heat_prestate_coeff_moments ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1).2.2.2.2.2.2
    ctx.D.inp.ht_pos ctx.ht_ok.2.2.1 ctx.D.hlam_pos ctx.ht_ok.2.1 ctx.D.inp.ht_le_lam
    ctx.D.inp.htf_nn ctx.D.inp.htf_le_sq (ctx.D.hb_ext c.1 c.2)
    (ctx.D.hr_ext c.1 c.2).1 (ctx.D.hr_ext c.1 c.2).2.1 hGcc_le
  set ξ := heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f (ω c)) (ctx.D.inp.r_ext c.1)
  have hden : 1 + ξ * r.G_full (extInQ ctx.D c) (extInQ ctx.D c) ≠ 0 := by
    intro h0; have := (hmom.2.2.1 (ω c)).1; rw [h0, norm_zero] at this; linarith
  have hsqt : (Real.sqrt ctx.D.inp.t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ctx.D.inp.ht_pos).ne'
  have hcs_eq : (projBranchState ctx r).stepCoeff c (ω c) =
      -(ξ / ((Real.sqrt ctx.D.inp.t : ℂ) * (1 + ξ * r.G_full (extInQ ctx.D c) (extInQ ctx.D c)))) := by
    unfold HeatBranchState.stepCoeff heatCoeff; rw [hGcc_eq]
  have hlive_c : ∀ u : {w // w ∈ ctx.D.inp.Q}, r.liveRow ctx u (extInQ ctx.D c) =
      (Real.sqrt ctx.D.inp.t : ℂ) * r.G_full u (extInQ ctx.D c) := fun u => by
    simp [RichHeatState.liveRow, extInQ, hcA]
  have hGinc : ∀ i j : {w // w ∈ ctx.D.inp.Q}, rMid.G_full i j - r.G_full i j = activeGInc ctx a ω m i j := fun i j => by
    unfold activeGInc; dsimp only; rw [ite_eq_left hact, hnp]; dsimp only; rw [hcs_eq, hlive_c i, hlive_c j]
    have hsym : r.G_full (extInQ ctx.D c) j = r.G_full j (extInQ ctx.D c) := congrFun (congrFun hGT j) (extInQ ctx.D c)
    change heatUpdatedG r.G_full (extInQ ctx.D c) ξ i j - r.G_full i j = _
    simp only [heatUpdatedG, Matrix.of_apply, hsym]; field_simp [hsqt, hden]; ring
  refine ⟨hGinc, fun i j => ?_⟩
  have hT'_eq : rMid.T_ext = insert c.1 r.T_ext := Finset.image_insert _ _ _
  unfold activeRowInc; dsimp only; rw [ite_eq_left hact, hnp]; dsimp only
  by_cases hjE : j.1 ∈ ctx.D.extCoords
  · by_cases hjR : ⟨j.1, hjE⟩ ∈ r.readSet
    · have hjR' : ⟨j.1, hjE⟩ ∈ rMid.readSet := Finset.mem_insert_of_mem hjR
      have hjne : (⟨j.1, hjE⟩ : {w // w ∈ ctx.D.extCoords}) ≠ c := fun h => hcnot (h ▸ hjR)
      have hjT : j.1 ∈ r.T_ext := Finset.mem_image.mpr ⟨⟨j.1, hjE⟩, hjR, rfl⟩
      have h0 : r.hCur ctx (extInQ ctx.D c) j = 0 := by simp [RichHeatState.hCur, maskActive, hjT]
      unfold RichHeatState.frozenRow
      rw [dite_eq_left hjE, dite_eq_left hjE, ite_eq_left hjR', ite_eq_left hjR]
      change (if (⟨j.1, hjE⟩ : {w // w ∈ ctx.D.extCoords}) = c then _ else r.histH i ⟨j.1, hjE⟩) - r.histH i ⟨j.1, hjE⟩ = _
      rw [ite_eq_right hjne, sub_self, h0]; simp
    · by_cases hjc : (⟨j.1, hjE⟩ : {w // w ∈ ctx.D.extCoords}) = c
      · have hjQ : j = extInQ ctx.D c := Subtype.ext (show j.1 = c.1 from congrArg Subtype.val hjc)
        have hjR' : ⟨j.1, hjE⟩ ∈ rMid.readSet := by rw [hjc]; exact Finset.mem_insert_self _ _
        unfold RichHeatState.frozenRow
        rw [dite_eq_left hjE, dite_eq_left hjE, ite_eq_left hjR', ite_eq_right hjR]
        change (if (⟨j.1, hjE⟩ : {w // w ∈ ctx.D.extCoords}) = c then r.liveRow ctx i (extInQ ctx.D c) else _) -
          r.liveRow ctx i j = _
        rw [ite_eq_left hjc, hjQ, sub_self, ite_eq_right (Finset.notMem_erase _ _)]
      · have hjR' : ⟨j.1, hjE⟩ ∉ rMid.readSet := fun h => (Finset.mem_insert.mp h).elim hjc hjR
        have hjQne : j ≠ extInQ ctx.D c := fun h => hjc (Subtype.ext (show j.1 = c.1 from congrArg Subtype.val h))
        have hjnotT : j.1 ∉ r.T_ext := fun hT => by
          rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩; exact hjR ((Subtype.ext hweq : w = ⟨j.1, hjE⟩) ▸ hw)
        have hjA0 : j.1 ∈ ctx.D.inp.A0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hjE).1).1
        have hjA : j.1 ∈ ctx.D.inp.A0 \ r.T_ext := Finset.mem_sdiff.mpr ⟨hjA0, hjnotT⟩
        have hjA' : j.1 ∈ ctx.D.inp.A0 \ rMid.T_ext := by
          rw [hT'_eq]; exact Finset.mem_sdiff.mpr ⟨hjA0, fun h => (Finset.mem_insert.mp h).elim (fun he => hjQne (Subtype.ext he)) hjnotT⟩
        unfold RichHeatState.frozenRow
        rw [dite_eq_left hjE, dite_eq_left hjE, ite_eq_right hjR', ite_eq_right hjR,
          ite_eq_left (Finset.mem_erase.mpr ⟨hjQne, Finset.mem_univ _⟩)]
        have hL1 : rMid.liveRow ctx i j - r.liveRow ctx i j =
            (Real.sqrt ctx.D.inp.t : ℂ) * (rMid.G_full i j - r.G_full i j) := by
          simp only [RichHeatState.liveRow, hjA', hjA, ↓reduceIte]; ring
        have hhcur : r.hCur ctx (extInQ ctx.D c) j = r.liveRow ctx j (extInQ ctx.D c) := by
          have hsym : r.G_full (extInQ ctx.D c) j = r.G_full j (extInQ ctx.D c) := congrFun (congrFun hGT j) (extInQ ctx.D c)
          simp [RichHeatState.hCur, RichHeatState.liveRow, maskActive, extInQ, hcA, hjA]; exact Or.inl hsym
        rw [hL1, hGinc i j, hhcur, hlive_c i, hlive_c j, hcs_eq]
        unfold activeGInc; dsimp only; rw [ite_eq_left hact, hnp]; dsimp only
        rw [hcs_eq, hlive_c i, hlive_c j]; field_simp
  · have hjQne : j ≠ extInQ ctx.D c := fun h => hjE (h ▸ c.2)
    have hjnotT : j.1 ∉ r.T_ext := fun h => hjE (hr.hT_sub h)
    have hjnotT' : j.1 ∉ rMid.T_ext := fun h => by
      rw [hT'_eq] at h; exact (Finset.mem_insert.mp h).elim (fun he => hjQne (Subtype.ext he)) hjnotT
    unfold RichHeatState.frozenRow
    rw [dite_eq_right hjE, dite_eq_right hjE, ite_eq_left (Finset.mem_erase.mpr ⟨hjQne, Finset.mem_univ _⟩)]
    by_cases hjA0 : j.1 ∈ ctx.D.inp.A0
    · have hjA : j.1 ∈ ctx.D.inp.A0 \ r.T_ext := Finset.mem_sdiff.mpr ⟨hjA0, hjnotT⟩
      have hjA' : j.1 ∈ ctx.D.inp.A0 \ rMid.T_ext := Finset.mem_sdiff.mpr ⟨hjA0, hjnotT'⟩
      have hL1 : rMid.liveRow ctx i j - r.liveRow ctx i j =
          (Real.sqrt ctx.D.inp.t : ℂ) * (rMid.G_full i j - r.G_full i j) := by
        simp only [RichHeatState.liveRow, hjA', hjA, ↓reduceIte]; ring
      have hhcur : r.hCur ctx (extInQ ctx.D c) j = r.liveRow ctx j (extInQ ctx.D c) := by
        have hsym : r.G_full (extInQ ctx.D c) j = r.G_full j (extInQ ctx.D c) := congrFun (congrFun hGT j) (extInQ ctx.D c)
        simp [RichHeatState.hCur, RichHeatState.liveRow, maskActive, extInQ, hcA, hjA]; exact Or.inl hsym
      rw [hL1, hGinc i j, hhcur, hlive_c i, hlive_c j, hcs_eq]
      unfold activeGInc; dsimp only; rw [ite_eq_left hact, hnp]; dsimp only
      rw [hcs_eq, hlive_c i, hlive_c j]; field_simp
    · simp [RichHeatState.liveRow, RichHeatState.hCur, maskActive, hjA0]

/-- Pathwise telescoping, score-tracking, extra-queue proximity, and completed-survivor-separation invariant. -/
structure RichTraceInv (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ) (r : RichHeatState ctx) : Prop where
  hG_tel : r.status ≠ .deadBranch → ∀ i j : {w // w ∈ ctx.D.inp.Q},
    i.1 ∈ ctx.D.inp.A0 → j.1 ∈ ctx.D.inp.A0 →
    ‖(r.G_full i j - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r.initLo + r.initHi) / 2))⁻¹ i j) -
      ∑ m ∈ Finset.range k, activeGInc ctx a ω m i j‖ ≤ (r.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ)
  hFr_tel : r.status ≠ .deadBranch → ∀ i j : {w // w ∈ ctx.D.inp.Q},
    i.1 ∈ ctx.D.inp.A0 →
    ‖(r.frozenRow ctx i j - initFrozenRow ctx r i j) -
      ∑ m ∈ Finset.range k, activeRowInc ctx a ω m i j‖ ≤ (r.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ)
  hCumScore : ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext) →
    r.cumScoreInc i = ∑ m ∈ Finset.range k, activeScoreInc ctx a ω m i
  hScoreTrack : r.status = .active →
    ∃ k₀ ≤ k, ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext) →
      r.baseScoreInc i = ∑ m ∈ Finset.range k₀, activeScoreInc ctx a ω m i ∧
      ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i ≤
        3 * ctx.l + ctx.l * (r.cumScoreInc i - r.baseScoreInc i)
  hq_near_rev : ∀ e ∈ r.queue, ∃ c_r ∈ r.revCenters,
    (torusL1Dist L e.1.1 c_r.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ)
  hex_near_rev : ∀ m < k, (richRun ctx a m ω).status = .active → (richRun ctx a m ω).isExtra = true →
    ∀ c, (richRun ctx a m ω).nextPivot = some c →
      ∃ c_r ∈ r.revCenters, (torusL1Dist L c.1 c_r.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ)
  hqueue_cov : (r.status = .active ∨ r.status = .completed) →
    ctx.D.inp.t ^ aPar < ctx.D.inp.lam →
    ∀ c_r ∈ r.revCenters, ∀ x : {w // w ∈ ctx.D.extCoords}, x ∉ r.readSet →
      (torusL1Dist L x.1 c_r.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) →
      ∃ d, (x, d) ∈ r.queue
  hcomp_q : r.status = .completed → r.queue = []

/-- Helper: `popUnreadQueue` keeps every unread element of the queue. -/
private lemma popUnreadQueue_preserves_unread (readSet : Finset {x // x ∈ ctx.D.extCoords}) :
    ∀ (q : List ({x // x ∈ ctx.D.extCoords} × ℕ)) (p : {x // x ∈ ctx.D.extCoords} × ℕ)
      (tl : List ({x // x ∈ ctx.D.extCoords} × ℕ)),
      popUnreadQueue ctx readSet q = some (p, tl) →
      ∀ e ∈ q, e.1 ∉ readSet → e = p ∨ e ∈ tl := by
  intro q; induction q with
  | nil => intro _ _ h; simp [popUnreadQueue] at h
  | cons hd rest ih =>
    intro p tl h e he henot
    simp only [popUnreadQueue] at h; split_ifs at h with hhd
    · rcases List.mem_cons.mp he with rfl | hrest
      · exact absurd hhd henot
      · exact ih p tl h e hrest henot
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact List.mem_cons.mp he

private lemma advanceLevels_traceInv (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (k : ℕ) :
    ∀ (fuel : ℕ) (r : RichHeatState ctx),
      RichInvariant ctx r → RichTraceInv ctx a ω k r →
      r.status = .active → r.queue = [] → r.blockRevs = ∅ → r.level + fuel = ctx.J_max →
      RichTraceInv ctx a ω k (advanceLevels ctx a fuel r) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  have hsel : ∀ (r : RichHeatState ctx) (x : {w // w ∈ ctx.D.extCoords}),
      RichTraceInv ctx a ω k r → r.status = .active → r.queue = [] →
      RichTraceInv ctx a ω k (selectPrimaryOrFail ctx r x) := fun r x ht hact hq => by
    have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
    unfold selectPrimaryOrFail; dsimp only; split_ifs
    · exact { hG_tel := fun _ => ht.hG_tel hnd, hFr_tel := fun _ => ht.hFr_tel hnd
              hCumScore := ht.hCumScore, hScoreTrack := fun _ => ht.hScoreTrack hact
              hq_near_rev := fun _ h => by simp at h, hex_near_rev := ht.hex_near_rev
              hqueue_cov := fun _ hl c_r hc x' hx' hd => by
                have := ht.hqueue_cov (Or.inl hact) hl c_r hc x' hx' hd; rw [hq] at this; exact this
              hcomp_q := fun h => by simp at h }
    · exact { hG_tel := fun _ => ht.hG_tel hnd, hFr_tel := fun _ => ht.hFr_tel hnd
              hCumScore := ht.hCumScore, hScoreTrack := fun h => by simp at h
              hq_near_rev := ht.hq_near_rev, hex_near_rev := ht.hex_near_rev
              hqueue_cov := fun h => by simp at h, hcomp_q := fun h => by simp at h }
  intro fuel; induction fuel with
  | zero =>
    intro r _ ht hact hq _ _
    have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
    dsimp only [advanceLevels]; split_ifs with h
    · exact hsel r (Classical.choose h) ht hact hq
    · exact { hG_tel := fun _ => ht.hG_tel hnd, hFr_tel := fun _ => ht.hFr_tel hnd
              hCumScore := ht.hCumScore, hScoreTrack := fun h => by simp at h
              hq_near_rev := ht.hq_near_rev, hex_near_rev := ht.hex_near_rev
              hqueue_cov := fun _ => ht.hqueue_cov (Or.inl hact), hcomp_q := fun _ => hq }
  | succ f ih =>
    intro r hr ht hact hq hbr hsum
    have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
    have hlt : r.level < ctx.J_max := hr.hlev_lt
    dsimp only [advanceLevels]
    cases hfp : findHighScorePivot ctx r with
    | some x => exact hsel r x ht hact hq
    | none =>
      dsimp only; rw [dite_eq_left hlt]
      set τ_next := scheduleTau ctx.D.inp.t (r.level + 1)
      have hτn_pos : 0 < τ_next := by
        dsimp only [τ_next]; rw [scheduleTau_eq_pow ctx.D.inp.t (r.level + 1) (by omega)]; exact pow_pos ht0 _
      by_cases hcond : ∃ (β' τ' : ℝ) (x : {w // w ∈ ctx.D.extCoords}),
          0 ≤ β' ∧ β' ≤ r.beta ∧ τ_next ≤ τ' ∧ τ' ≤ r.tau ∧ x ∉ r.readSet ∧
          (∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full β' (r.rho0 * τ') i ≤ 2 * ctx.l) ∧
          ctx.safeRowScore r.T_ext r.yCur r.G_full β' (r.rho0 * τ') (extInQ ctx.D x) = 2 * ctx.l ∧
          ctx.safeScorePhi r.T_ext r.yCur r.G_full β' (r.rho0 * τ') ≤ r.phiVal
      · rw [dite_eq_left hcond]
        set β' := Classical.choose hcond
        set τ' := Classical.choose (Classical.choose_spec hcond)
        set x := Classical.choose (Classical.choose_spec (Classical.choose_spec hcond))
        have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hcond))
        let r₁ : RichHeatState ctx :=
          { r with beta := β', tau := τ', baseScoreInc := r.cumScoreInc, nextPivot := none,
                   phiVal := ctx.safeScorePhi r.T_ext r.yCur r.G_full β' (r.rho0 * τ') }
        have ht₁ : RichTraceInv ctx a ω k r₁ :=
          { hG_tel := fun _ => ht.hG_tel hnd, hFr_tel := fun _ => ht.hFr_tel hnd
            hCumScore := ht.hCumScore
            hScoreTrack := fun _ => ⟨k, le_rfl, fun i hi => ⟨ht.hCumScore i hi, by
              change ctx.safeRowScore r.T_ext r.yCur r.G_full β' (r.rho0 * τ') i ≤
                3 * ctx.l + ctx.l * (r.cumScoreInc i - r.cumScoreInc i)
              rw [sub_self, mul_zero, add_zero]; linarith only [hsp.2.2.2.2.2.1 i, hl_pos]⟩⟩
            hq_near_rev := ht.hq_near_rev, hex_near_rev := ht.hex_near_rev
            hqueue_cov := fun _ => ht.hqueue_cov (Or.inl hact), hcomp_q := fun h => by simp [r₁, hact] at h }
        exact hsel r₁ x ht₁ hact hq
      · rw [dite_eq_right hcond]
        by_cases hJ : r.level + 1 = ctx.J_max
        · rw [ite_eq_left hJ]
          exact { hG_tel := fun _ => ht.hG_tel hnd, hFr_tel := fun _ => ht.hFr_tel hnd
                  hCumScore := ht.hCumScore, hScoreTrack := fun h => by simp at h
                  hq_near_rev := ht.hq_near_rev, hex_near_rev := ht.hex_near_rev
                  hqueue_cov := fun _ => ht.hqueue_cov (Or.inl hact), hcomp_q := fun _ => hq }
        · rw [ite_eq_right hJ]
          by_cases h0 : (a.2 ⟨r.level, hlt⟩).val = 0
          · rw [ite_eq_left h0]
            exact { hG_tel := fun _ => ht.hG_tel hnd, hFr_tel := fun _ => ht.hFr_tel hnd
                    hCumScore := ht.hCumScore, hScoreTrack := fun h => by simp at h
                    hq_near_rev := ht.hq_near_rev, hex_near_rev := ht.hex_near_rev
                    hqueue_cov := fun _ => ht.hqueue_cov (Or.inl hact), hcomp_q := fun _ => hq }
          · rw [ite_eq_right h0]
            set α_next := r.rho0 * τ_next
            have hαn_pos : 0 < α_next := mul_pos hr.hparams.1 hτn_pos
            cases hch : ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi α_next (a.2 ⟨r.level, hlt⟩) with
            | none =>
              exact { hG_tel := fun h => absurd rfl h, hFr_tel := fun h => absurd rfl h
                      hCumScore := ht.hCumScore, hScoreTrack := fun h => by simp at h
                      hq_near_rev := ht.hq_near_rev, hex_near_rev := ht.hex_near_rev
                      hqueue_cov := fun h => by simp at h, hcomp_q := fun h => by simp at h }
            | some p =>
              dsimp only
              by_cases hE' : ctx.D.E_lo < p.2 ∧ p.1 < ctx.D.E_hi
              · rw [ite_eq_left hE']
                obtain ⟨idx0, hidx0⟩ := hr.hinit_cell hnd
                have hic := ctx.initCells_spec.1 idx0 _ hidx0
                have hcs := hr.hcell_sub hnd
                have hys := hr.ySharp_props ctx
                have hy := hr.y_props ctx
                have hp_sp := (ctx.childSubdivAt_spec r.T_ext r.yCur hr.hT_sub hr.hT_card hr.hT_loc hys.1 hys.2.1 hys.2.2
                  (hic.1.trans hcs.1) hcs.2.1 (hcs.2.2.1.trans hic.2.2.1) hαn_pos).2.1 _ p hch
                set E_next := (p.1 + p.2) / 2
                set G_next := (cutSchrodingerMat L ctx.D.inp.Q r.yCur E_next)⁻¹
                have hEn_Ioo : E_next ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi := by
                  have h1 : ctx.D.E_lo ≤ p.1 := (hic.1.trans hcs.1).trans hp_sp.1
                  have h2 : p.2 ≤ ctx.D.E_hi := hp_sp.2.2.1.trans (hcs.2.2.1.trans hic.2.2.1)
                  exact ⟨by dsimp only [E_next]; linarith, by dsimp only [E_next]; linarith⟩
                have hEn_Icc : E_next ∈ Set.Icc p.1 p.2 := ⟨by dsimp only [E_next]; linarith [hp_sp.2.1], by dsimp only [E_next]; linarith [hp_sp.2.1]⟩
                have hEn_init : E_next ∈ Set.Icc r.initLo r.initHi :=
                  ⟨hcs.1.trans (hp_sp.1.trans hEn_Icc.1), hEn_Icc.2.trans (hp_sp.2.2.1.trans hcs.2.2.1)⟩
                have hEc_init : r.E_cur ∈ Set.Icc r.initLo r.initHi := ⟨hcs.1.trans hcs.2.2.2.2.1, hcs.2.2.2.2.2.trans hcs.2.2.1⟩
                obtain ⟨C_G0, hCG0_nn, hρC0, hG0_op⟩ := hic.2.2.2.2.2.2.1
                have hGeq : r.G_full = (cutSchrodingerMat L ctx.D.inp.Q r.yCur r.E_cur)⁻¹ :=
                  (Matrix.inv_eq_right_inv (hr.hinv hnd).1).symm
                have hwd := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok r.T_ext hr.hT_sub hr.hT_card hr.hT_loc r.yCur
                  hr.hy_out (fun x hx => (hr.hy_T x hx).1) (fun x hx => (hr.hy_T x hx).2)
                  hic.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1 hCG0_nn hρC0 hG0_op hic.2.2.2.2.2.2.2
                  hEc_init hEn_init (hGeq ▸ hr.hP1 (Or.inl hact))
                have hGdiff_pt : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ ctx.D.inp.A0 → j.1 ∈ ctx.D.inp.A0 →
                    ‖G_next i j - r.G_full i j‖ ≤ ctx.D.inp.t ^ (5500 : ℕ) := fun i j hiA hjA => by
                  let iA : {w // w ∈ qFilter ctx.D.inp.Q ctx.D.inp.A0} := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩⟩
                  let jA : {w // w ∈ qFilter ctx.D.inp.Q ctx.D.inp.A0} := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩⟩
                  have h1 := norm_entry_le_of_opNormLe hwd.2.2.2.2.2.2.2 iA jA
                  simpa [submat, Matrix.sub_apply, hGeq, iA, jA, G_next] using h1
                set r_child := advanceChildState ctx r p τ_next
                have hG_ch : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ ctx.D.inp.A0 → j.1 ∈ ctx.D.inp.A0 →
                    ‖(r_child.G_full i j - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r_child.initLo + r_child.initHi) / 2))⁻¹ i j) -
                      ∑ m ∈ Finset.range k, activeGInc ctx a ω m i j‖ ≤ (r_child.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ) := fun i j hiA hjA => by
                  have hsplit : (G_next i j - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r.initLo + r.initHi) / 2))⁻¹ i j) -
                      ∑ m ∈ Finset.range k, activeGInc ctx a ω m i j =
                      (G_next i j - r.G_full i j) +
                      ((r.G_full i j - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r.initLo + r.initHi) / 2))⁻¹ i j) -
                        ∑ m ∈ Finset.range k, activeGInc ctx a ω m i j) := by ring
                  change ‖(G_next i j - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r.initLo + r.initHi) / 2))⁻¹ i j) -
                      ∑ m ∈ Finset.range k, activeGInc ctx a ω m i j‖ ≤ ((r.level + 1 : ℕ) : ℝ) * ctx.D.inp.t ^ (5500 : ℕ)
                  rw [hsplit, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
                  exact (norm_add_le _ _).trans (add_le_add (hGdiff_pt i j hiA hjA) (ht.hG_tel hnd i j hiA hjA) |>.trans_eq (add_comm _ _))
                have hFr_ch : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ ctx.D.inp.A0 →
                    ‖(r_child.frozenRow ctx i j - initFrozenRow ctx r_child i j) -
                      ∑ m ∈ Finset.range k, activeRowInc ctx a ω m i j‖ ≤ (r_child.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ) := fun i j hiA => by
                  have hfr_diff : ‖r_child.frozenRow ctx i j - r.frozenRow ctx i j‖ ≤ ctx.D.inp.t ^ (5500 : ℕ) := by
                    have hlive_diff : ‖r_child.liveRow ctx i j - r.liveRow ctx i j‖ ≤ ctx.D.inp.t ^ (5500 : ℕ) := by
                      have hT : r_child.T_ext = r.T_ext := rfl
                      have hG : r_child.G_full = G_next := rfl
                      unfold RichHeatState.liveRow; rw [hT, hG]
                      by_cases hjA : j.1 ∈ ctx.D.inp.A0 \ r.T_ext
                      · rw [ite_eq_left hjA, ite_eq_left hjA, ← mul_sub, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
                        exact (mul_le_mul (Real.sqrt_le_one.mpr ht1) (hGdiff_pt i j hiA (Finset.mem_sdiff.mp hjA).1)
                          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                      · rw [ite_eq_right hjA, ite_eq_right hjA, sub_self, norm_zero]; positivity
                    unfold RichHeatState.frozenRow
                    by_cases hjE : j.1 ∈ ctx.D.extCoords
                    · rw [dite_eq_left hjE, dite_eq_left hjE]
                      by_cases hjR : ⟨j.1, hjE⟩ ∈ r.readSet
                      · change ‖(if ⟨j.1, hjE⟩ ∈ r.readSet then r.histH i ⟨j.1, hjE⟩ else _) -
                          (if ⟨j.1, hjE⟩ ∈ r.readSet then r.histH i ⟨j.1, hjE⟩ else _)‖ ≤ _
                        rw [ite_eq_left hjR, ite_eq_left hjR, sub_self, norm_zero]; positivity
                      · change ‖(if ⟨j.1, hjE⟩ ∈ r.readSet then _ else r_child.liveRow ctx i j) -
                          (if ⟨j.1, hjE⟩ ∈ r.readSet then _ else r.liveRow ctx i j)‖ ≤ _
                        rw [ite_eq_right hjR, ite_eq_right hjR]
                        exact hlive_diff
                    · rw [dite_eq_right hjE, dite_eq_right hjE]
                      exact hlive_diff
                  have hsplit : (r_child.frozenRow ctx i j - initFrozenRow ctx r_child i j) - ∑ m ∈ Finset.range k, activeRowInc ctx a ω m i j =
                      (r_child.frozenRow ctx i j - r.frozenRow ctx i j) +
                      ((r.frozenRow ctx i j - initFrozenRow ctx r i j) - ∑ m ∈ Finset.range k, activeRowInc ctx a ω m i j) := by
                    change _ = (r_child.frozenRow ctx i j - r.frozenRow ctx i j) + ((r.frozenRow ctx i j - initFrozenRow ctx r_child i j) - _); ring
                  rw [hsplit]; change _ ≤ ((r.level + 1 : ℕ) : ℝ) * ctx.D.inp.t ^ (5500 : ℕ)
                  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
                  exact (norm_add_le _ _).trans (add_le_add hfr_diff (ht.hFr_tel hnd i j hiA) |>.trans_eq (add_comm _ _))
                by_cases hfail' : advanceChildFail ctx r p τ_next
                · rw [ite_eq_left hfail']
                  exact { hG_tel := fun _ => hG_ch, hFr_tel := fun _ => hFr_ch
                          hCumScore := ht.hCumScore, hScoreTrack := fun h => by simp at h
                          hq_near_rev := ht.hq_near_rev, hex_near_rev := ht.hex_near_rev
                          hqueue_cov := fun h => by simp at h, hcomp_q := fun h => by simp at h }
                · rw [ite_eq_right hfail']
                  -- Score at `r_child` is `≤ 2 l + t^{2500} ≤ 3 l` via `heat_checkpoint_score_shift`
                  have hBd : ∀ b ∈ ctx.D.inp.B, 0 < -(r.yCur b).im := fun b hb =>
                    lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ht0) (hy.2.2 b (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hb,
                      fun hT => (Finset.mem_sdiff.mp (hr.hT_sub hT)).2 hb⟩)).1
                  have hchk_sc : ∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full 0 α_next i ≤ 2 * ctx.l := by
                    have hM0 := hr.regMat_posDef ctx hnd
                    have hno_hi : ∀ i : {w // w ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))},
                        rowScore (cutBoxX ctx.D.inp.Q r.yCur _ _ r.G_full) (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) _ r.G_full)
                          r.beta (r.rho0 * r.tau) hM0 i < 2 * ctx.l := fun i => by
                      by_contra hge; push Not at hge
                      have hnear := ctx.hloc_score r.T_ext (hr.hT_sub.trans (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl))
                        hr.hT_card r.yCur r.E_cur r.G_full hr.hparams.2.2.1 (mul_pos hr.hparams.1 hr.hparams.2.2.2.1).le
                        hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 hM0 i hge
                      rcases hnear with ⟨b, hbB, hdist⟩
                      have hiK : i.1.1 ∈ heatNearSet ctx.D.inp := Finset.mem_filter.mpr
                        ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp i.2).2).1, b, hbB, by linarith [Real.rpow_pos_of_pos ht0 (-4 : ℝ)]⟩
                      have hiB : i.1.1 ∉ ctx.D.inp.B := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp i.2).2).2 (Finset.mem_union_left _ h)
                      have hiT : i.1.1 ∉ r.T_ext := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp i.2).2).2 (Finset.mem_union_right _ h)
                      let x : {w // w ∈ ctx.D.extCoords} := ⟨i.1.1, Finset.mem_sdiff.mpr ⟨hiK, hiB⟩⟩
                      have hxnot : x ∉ r.readSet := fun h => hiT (Finset.mem_image.mpr ⟨x, h, rfl⟩)
                      have hex : ∃ w : {u // u ∈ ctx.D.extCoords}, w ∉ r.readSet ∧
                          2 * ctx.l ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) (extInQ ctx.D w) :=
                        ⟨x, hxnot, by
                          have hxeq : extInQ ctx.D x = i.1 := Subtype.ext rfl
                          unfold HeatExecCtx.safeRowScore; dsimp only; rw [hxeq, dite_eq_left hM0, dite_eq_left i.2]; exact hge⟩
                      unfold findHighScorePivot at hfp; rw [dite_eq_left hex] at hfp; simp at hfp
                    have hri := advance_ridge_exists ctx.D r.T_ext hr.hT_sub r.yCur r.E_cur r.G_full hy.2.2 (hr.hinv hnd).1
                      hr.hparams.1 hr.hparams.2.2.1 hτn_pos hr.hparams.2.2.2.2.1
                      (fun i {β' α'} hβ' hα' hM' hsc => ctx.hloc_score r.T_ext
                        (hr.hT_sub.trans (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl))
                        hr.hT_card r.yCur r.E_cur r.G_full hβ' hα' hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 hM' i hsc)
                      (fun i => (hno_hi i).le)
                    rcases hri with ⟨β', τ', hβ'0, _, xR, hβ'le, hτ'lo, hτ'hi, hxext, hxnotT, _, hall', hx', hphi'⟩ | ⟨hall_end, _⟩
                    · exfalso; apply hcond
                      let x' : {w // w ∈ ctx.D.extCoords} := ⟨xR.1.1, hxext⟩
                      have hxnot : x' ∉ r.readSet := fun h => hxnotT (Finset.mem_image.mpr ⟨x', h, rfl⟩)
                      have hM' := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd hβ'0 (mul_pos hr.hparams.1 (hτn_pos.trans_le hτ'lo))
                      refine ⟨β', τ', x', hβ'0, hβ'le, hτ'lo, hτ'hi, hxnot, fun i => ?_, ?_, ?_⟩
                      · unfold HeatExecCtx.safeRowScore; dsimp only; rw [dite_eq_left hM']; split_ifs with hi
                        · exact hall' ⟨i, hi⟩
                        · linarith only [hl_pos]
                      · have hxeq : extInQ ctx.D x' = xR.1 := Subtype.ext rfl
                        unfold HeatExecCtx.safeRowScore; dsimp only; rw [hxeq, dite_eq_left hM', dite_eq_left xR.2]; exact hx'
                      · rw [hr.hphi_eq (Or.inl hact)]; unfold HeatExecCtx.safeScorePhi; dsimp only
                        rw [dite_eq_left hM', dite_eq_left hM0]; exact hphi'
                    · intro i
                      have hMc := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd le_rfl hαn_pos
                      unfold HeatExecCtx.safeRowScore; dsimp only; rw [dite_eq_left hMc]; split_ifs with hi
                      · exact hall_end ⟨i, hi⟩
                      · linarith only [hl_pos]
                  have hsh := heat_checkpoint_score_shift ctx.D ctx.ht_ok r.T_ext hr.hT_sub r.yCur r.E_cur E_next
                    r.G_full G_next hr.hparams.1 r.level
                    ((abs_le.mpr ⟨by linarith [hcs.2.2.2.2.1, hcs.2.2.2.2.2, hp_sp.1, hp_sp.2.2.1, hEn_Icc.1, hEn_Icc.2],
                      by linarith [hcs.2.2.2.2.1, hcs.2.2.2.2.2, hp_sp.1, hp_sp.2.2.1, hEn_Icc.1, hEn_Icc.2]⟩).trans (hr.hcell_len hnd))
                    hy.2.1 (fun x hx => (hy.2.2 x hx).1) (hr.hinv hnd).1 (hr.hinv hnd).2.1 hwd.2.2.2.1 hwd.2.2.2.2.1 hwd.2.2.2.2.2.2.1
                  have hsc_ch : ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore r.T_ext r.yCur G_next 0 α_next i ≤ 3 * ctx.l := fun i => by
                    have hMc := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd le_rfl hαn_pos
                    have hMn := regMat_posDef_cutBox ctx.D r.T_ext r.yCur E_next G_next hwd.2.2.2.1 hBd le_rfl hαn_pos
                    have h1 := hchk_sc i
                    unfold HeatExecCtx.safeRowScore at h1 ⊢; dsimp only at h1 ⊢
                    rw [dite_eq_left hMc] at h1; rw [dite_eq_left hMn]
                    split_ifs with hi
                    · have hdiff := (abs_le.mp (hsh.2.1 ⟨i, hi⟩)).2
                      have ht2500 : ctx.D.inp.t ^ (2500 : ℕ) ≤ ctx.l := by
                        unfold HeatExecCtx.l; rw [← Real.rpow_natCast]
                        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
                      rw [dite_eq_left hi] at h1
                      have key : ∀ a b c d : ℝ, a ≤ 2 * c → b - a ≤ d → d ≤ c → b ≤ 3 * c := fun _ _ _ _ h1 h2 h3 => by
                        linarith only [h1, h2, h3]
                      exact key _ _ _ _ h1 hdiff ht2500
                    · linarith only [hl_pos]
                  unfold advanceChildFail at hfail'; dsimp only at hfail'; push Not at hfail'
                  obtain ⟨hP1b, hP2b, hP4b⟩ := hfail'
                  have hr_child : RichInvariant ctx r_child :=
                    { hinit_cell := fun _ => ⟨idx0, hidx0⟩
                      hcell_sub := fun _ => ⟨hcs.1.trans hp_sp.1, hp_sp.2.1, hp_sp.2.2.1.trans hcs.2.2.1, hEn_Ioo, hEn_Icc⟩
                      hcell_len := fun _ => hp_sp.2.2.2, hlev_lt := by change r.level + 1 < ctx.J_max; omega
                      hparams := ⟨hr.hparams.1, hr.hparams.2.1, le_rfl, hτn_pos,
                        scheduleTau_succ_le ht0 ht1 (r.level + 1), le_rfl⟩
                      hT_sub := hr.hT_sub, hT_card := hr.hT_card, hT_loc := hr.hT_loc, hy_out := hr.hy_out, hy_T := hr.hy_T
                      hinv := fun _ => ⟨hwd.2.2.2.1, hwd.2.2.2.2.1, hwd.2.2.2.2.2.1⟩, hG_op := fun _ => hwd.2.2.2.2.2.2.1
                      hP1 := fun _ => by have ht' := Bool.eq_true_of_not_eq_false hP1b; unfold checkP1 at ht'; exact of_decide_eq_true ht'
                      hP2 := fun _ => by have ht' := Bool.eq_true_of_not_eq_false hP2b; unfold checkP2 at ht'; exact of_decide_eq_true ht'
                      hP4 := fun _ => by have ht' := Bool.eq_true_of_not_eq_false hP4b; unfold checkP4 at ht'; exact of_decide_eq_true ht'
                      hP4_comp := fun h => by change r.status = .completed at h; rw [hact] at h; simp at h
                      hcomp_exit := fun h => by change r.status = .completed at h; rw [hact] at h; simp at h
                      hpiv_loc := fun _ _ hc => by change none = some _ at hc; simp at hc
                      hblock := fun _ => hr.hblock hact, hq_loc := fun _ e he => hr.hq_loc hact e he
                      hcnts := fun _ => hr.hcnts hact
                      hphi_lo := ctx.safeScorePhi_ge r.T_ext r.yCur G_next le_rfl hαn_pos.le
                      hphi_hi := ctx.safeScorePhi_le r.T_ext r.yCur G_next le_rfl hαn_pos.le
                      hphi_eq := fun _ => rfl, hrev_sub := hr.hrev_sub, hprim_def_nn := hr.hprim_def_nn }
                  have ht_child : RichTraceInv ctx a ω k r_child :=
                    { hG_tel := fun _ => hG_ch, hFr_tel := fun _ => hFr_ch
                      hCumScore := ht.hCumScore
                      hScoreTrack := fun _ => ⟨k, le_rfl, fun i hi => ⟨ht.hCumScore i hi, by
                        change ctx.safeRowScore r.T_ext r.yCur G_next 0 α_next i ≤
                          3 * ctx.l + ctx.l * (r.cumScoreInc i - r.cumScoreInc i)
                        rw [sub_self, mul_zero, add_zero]; exact hsc_ch i⟩⟩
                      hq_near_rev := ht.hq_near_rev, hex_near_rev := ht.hex_near_rev
                      hqueue_cov := fun _ => ht.hqueue_cov (Or.inl hact), hcomp_q := fun h => by change r.status = .completed at h; rw [hact] at h; simp at h }
                  exact ih r_child hr_child ht_child hact hq hbr (by change (r.level + 1) + f = ctx.J_max; omega)
              · rw [ite_eq_right hE']
                exact { hG_tel := fun h => absurd rfl h, hFr_tel := fun h => absurd rfl h
                        hCumScore := ht.hCumScore, hScoreTrack := fun h => by simp at h
                        hq_near_rev := ht.hq_near_rev, hex_near_rev := ht.hex_near_rev
                        hqueue_cov := fun h => by simp at h, hcomp_q := fun h => by simp at h }

/-- `RichTraceInv` holds at EVERY step `k : ℕ` and EVERY `ω` along `richRun`. -/
theorem richRun_traceInv (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) :
    ∀ k : ℕ, RichTraceInv ctx a ω k (richRun ctx a k ω) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ht0 _
  intro k; induction k with
  | zero =>
    dsimp only [richRun, richInit]
    cases hc : ctx.initCells a.1 with
    | none =>
      exact { hG_tel := fun h => absurd rfl h, hFr_tel := fun h => absurd rfl h
              hCumScore := fun _ _ => rfl, hScoreTrack := fun h => by simp [deadRichState] at h
              hq_near_rev := fun _ h => by simp [deadRichState] at h
              hex_near_rev := fun _ hm => by omega
              hqueue_cov := fun h => by simp [deadRichState] at h
              hcomp_q := fun h => by simp [deadRichState] at h }
    | some c =>
      dsimp only; split_ifs with hE
      · have hic := ctx.initCells_spec.1 a.1 c hc
        set E0 := (c.1 + c.2.1) / 2
        set G0 := (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E0)⁻¹
        set β0 := ctx.D.inp.t ^ (-10 : ℝ)
        have hE0_Ioo : E0 ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi :=
          ⟨by dsimp only [E0]; linarith [hic.1, hE.1], by dsimp only [E0]; linarith [hic.2.2.1, hE.2]⟩
        have hE0_Icc : E0 ∈ Set.Icc c.1 c.2.1 := ⟨by dsimp only [E0]; linarith [hic.2.1], by dsimp only [E0]; linarith [hic.2.1]⟩
        obtain ⟨C_G0, hCG0_nn, hρC0, hG0_op⟩ := hic.2.2.2.2.2.2.1
        have hP1_0 : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
            (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G0 i j‖ ≤ 2 * ctx.D.inp.A_bound := fun i j hi hj => by
          have h1 := ctx.D.hG0_spatial E0 hE0_Ioo i.1 hi j.1 hj
          have hi_eq : (⟨i.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩ : {w // w ∈ ctx.D.inp.Q}) = i := Subtype.ext rfl
          have hj_eq : (⟨j.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hj).1⟩ : {w // w ∈ ctx.D.inp.Q}) = j := Subtype.ext rfl
          rw [hi_eq, hj_eq] at h1; linarith [ctx.D.inp.hA_ge1]
        have hwd := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok ∅ (Finset.empty_subset _) (by simp; positivity)
          (fun _ h => absurd h (Finset.notMem_empty _)) ctx.D.inp.y0 (fun _ _ => rfl)
          (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
          hic.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1 hCG0_nn hρC0 hG0_op hic.2.2.2.2.2.2.2 hE0_Icc hE0_Icc hP1_0
        let r0 : RichHeatState ctx :=
          { status := .active, readSet := ∅, yCur := ctx.D.inp.y0, initLo := c.1, initHi := c.2.1, rho0 := c.2.2
            E_cur := E0, cellLo := c.1, cellHi := c.2.1, tau := 1, beta := β0, level := 0, G_full := G0
            isExtra := false, nextPivot := none, queue := [], blockOrigin := Classical.choose ctx.D.inp.hB_ne
            blockRevs := ∅, revCenters := ∅, extraCount := 0, extraRevCount := 0, primCount := 0, primDefectSq := 0
            histH := fun _ _ => 0, cumScoreInc := fun _ => 0, baseScoreInc := fun _ => 0
            phiVal := ctx.safeScorePhi ∅ ctx.D.inp.y0 G0 β0 c.2.2, exitExcl := none }
        have hT0 : r0.T_ext = ∅ := by simp [r0, RichHeatState.T_ext]
        have hsc0 : ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore ∅ ctx.D.inp.y0 G0 β0 (c.2.2 * 1) i ≤ 3 * ctx.l := fun i => by
          rw [mul_one]; unfold HeatExecCtx.safeRowScore; dsimp only; split_ifs with hM hi
          · refine (rowScore_le_rowNormSq_div_beta _ _ (Real.rpow_pos_of_pos ht0 _) hic.2.2.2.1.le hM ⟨i, hi⟩).trans ?_
            have h4 := cutBoxX_rowNormSq_le_four ctx.D ∅ (Finset.empty_subset _) ctx.D.inp.y0 E0 G0
              (fun x hxQ hx => ctx.D.hreal_T0 x hxQ (by simpa using hx))
              (fun x hx => (ctx.D.hdamp_A0 x (by simpa using hx)).1) hwd.1 hwd.2.1 ⟨i, hi⟩
            have hinv : (4 : ℝ) / β0 = 4 * ctx.D.inp.t ^ (10 : ℝ) := by
              dsimp only [β0]; rw [div_eq_mul_inv, ← Real.rpow_neg ht0.le, neg_neg]
            have hpow : ctx.D.inp.t ^ (10 : ℝ) ≤ ctx.D.inp.t ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
            have ht2 : 4 * ctx.D.inp.t ^ (2 : ℝ) ≤ ctx.l := by
              have htq : ctx.D.inp.t ≤ 1 / 4 := ctx.ht_ok.2.2.1.trans (min_le_left _ _)
              have hsplit : ctx.D.inp.t ^ (2 : ℝ) = ctx.D.inp.t * ctx.D.inp.t := by
                rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
              have hl_eq : ctx.l = ctx.D.inp.t * ctx.D.inp.t ^ ePar := by
                unfold HeatExecCtx.l; rw [Real.rpow_add ht0, Real.rpow_one]
              have h4t : 4 * ctx.D.inp.t ≤ ctx.D.inp.t ^ ePar := by
                have h1 : ctx.D.inp.t ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
                  have ht_tiny := (he5_S_bounds ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok).2.2.1
                  exact (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 / (10 : ℝ) ^ 26) ≤ 1 / 2)).trans (ht_tiny.trans (by norm_num))
                have h2 : ctx.D.inp.t ^ (1 / 2 : ℝ) ≤ ctx.D.inp.t ^ ePar :=
                  Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
                have hsq : ctx.D.inp.t = ctx.D.inp.t ^ (1 / 2 : ℝ) * ctx.D.inp.t ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_add ht0]; norm_num
                calc 4 * ctx.D.inp.t = (4 * ctx.D.inp.t ^ (1 / 2 : ℝ)) * ctx.D.inp.t ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← hsq]
                  _ ≤ 1 * ctx.D.inp.t ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [h1]) (Real.rpow_nonneg ht0.le _)
                  _ = ctx.D.inp.t ^ (1 / 2 : ℝ) := one_mul _
                  _ ≤ ctx.D.inp.t ^ ePar := h2
              rw [hsplit, hl_eq]
              calc 4 * (ctx.D.inp.t * ctx.D.inp.t) = ctx.D.inp.t * (4 * ctx.D.inp.t) := by ring
                _ ≤ ctx.D.inp.t * ctx.D.inp.t ^ ePar := mul_le_mul_of_nonneg_left h4t ht0.le
            exact (div_le_div_of_nonneg_right h4 (Real.rpow_nonneg ht0.le _)).trans (by linarith only [hinv, hpow, ht2, hl_pos])
          · positivity
          · positivity
        have hP2_0 : ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
            lpNorm4 (r0.frozenRow ctx i) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := fun i hi => by
          have hrow := ctx.D.hG0_row4 E0 hE0_Ioo i.1 hi
          have heq_sum : ∑ j : {w // w ∈ ctx.D.inp.Q}, ‖r0.frozenRow ctx i j‖ ^ 4 =
              ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0.attach,
                ‖G0 ⟨i.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩ ⟨j.1, ctx.D.inp.hA0_sub_Q j.2⟩‖ ^ 4 := by
            have hfr : ∀ j : {w // w ∈ ctx.D.inp.Q}, ‖r0.frozenRow ctx i j‖ ^ 4 =
                if j.1 ∈ ctx.D.inp.A0 then ctx.D.inp.t ^ 2 * ‖G0 i j‖ ^ 4 else 0 := fun j => by
              have h1 : r0.frozenRow ctx i j = r0.liveRow ctx i j := by unfold RichHeatState.frozenRow; split_ifs <;> simp [r0] at *
              rw [h1]; simp only [RichHeatState.liveRow, hT0, Finset.sdiff_empty]
              by_cases hjA : j.1 ∈ ctx.D.inp.A0
              · simp only [hjA, ↓reduceIte, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
                rw [show (Real.sqrt ctx.D.inp.t) ^ 4 = ((Real.sqrt ctx.D.inp.t) ^ 2) ^ 2 by ring, Real.sq_sqrt ht0.le]
              · simp [hjA]
            simp_rw [hfr]; rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : {w // w ∈ ctx.D.inp.A0}))
              (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
              (fun j _ => ⟨⟨j.1, ctx.D.inp.hA0_sub_Q j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
              (fun _ _ => rfl)
          unfold lpNorm4; rw [heq_sum]; refine hrow.trans ?_
          unfold HeatExecCtx.H_val; have hA := ctx.D.inp.hA_ge1; have hH : 0 ≤ (ctx.D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := by positivity
          nlinarith only [hA, hH]
        have hN_pos : 0 < ctx.N := by
          unfold HeatExecCtx.N; refine Nat.floor_pos.mpr ?_
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold ehPar; norm_num)
        have hr0 : RichInvariant ctx r0 :=
          { hinit_cell := fun _ => ⟨a.1, hc⟩, hcell_sub := fun _ => ⟨le_rfl, hic.2.1, le_rfl, hE0_Ioo, hE0_Icc⟩
            hcell_len := fun _ => by simp only [r0, scheduleTau, mul_one]; exact hic.2.2.2.2.2.1
            hlev_lt := by change 0 < ctx.J_max; unfold HeatExecCtx.J_max; omega
            hparams := ⟨hic.2.2.2.1, hic.2.2.2.2.1, Real.rpow_nonneg ht0.le _, zero_lt_one,
              scheduleTau_succ_le ht0 ht1 0, by change 1 ≤ scheduleTau ctx.D.inp.t 0; simp [scheduleTau]⟩
            hT_sub := by rw [hT0]; exact Finset.empty_subset _
            hT_card := by rw [hT0]; simp; positivity
            hT_loc := by rw [hT0]; simp
            hy_out := fun _ _ => rfl, hy_T := by rw [hT0]; simp
            hinv := fun _ => ⟨hwd.1, hwd.2.1, hwd.2.2.1⟩, hG_op := fun _ => hwd.2.2.2.2.2.2.1
            hP1 := fun _ => hP1_0, hP2 := fun _ => hP2_0
            hP4 := fun _ i => by simpa [r0, hT0] using (hsc0 i).trans (by linarith only [hl_pos])
            hP4_comp := fun h => by simp [r0] at h, hcomp_exit := fun h => by simp [r0] at h
            hpiv_loc := fun _ _ h => by simp [r0] at h
            hblock := fun _ => ⟨Finset.empty_subset _, Nat.zero_le _, by simp [r0], by simp [r0]⟩
            hq_loc := fun _ _ h => by simp [r0] at h
            hcnts := fun _ => ⟨by simpa [r0] using hN_pos,
              fun _ => ⟨by simp [r0]; positivity, by simp [r0]; positivity, by simp [r0]; positivity⟩, fun _ => ⟨rfl, rfl⟩⟩
            hphi_lo := ctx.safeScorePhi_ge ∅ ctx.D.inp.y0 G0 (Real.rpow_nonneg ht0.le _) hic.2.2.2.1.le
            hphi_hi := ctx.safeScorePhi_le ∅ ctx.D.inp.y0 G0 (Real.rpow_nonneg ht0.le _) hic.2.2.2.1.le
            hphi_eq := fun _ => by simp [r0, hT0], hrev_sub := Finset.Subset.rfl, hprim_def_nn := le_rfl }
        have ht0_inv : RichTraceInv ctx a ω 0 r0 :=
          { hG_tel := fun _ i j _ _ => by simp [r0, G0, E0]
            hFr_tel := fun _ i j _ => by
              have h1 : r0.frozenRow ctx i j = initFrozenRow ctx r0 i j := by
                have hl : r0.frozenRow ctx i j = r0.liveRow ctx i j := by
                  unfold RichHeatState.frozenRow; split_ifs <;> simp [r0] at *
                rw [hl]; simp only [RichHeatState.liveRow, hT0, Finset.sdiff_empty, initFrozenRow]
                rfl
              rw [h1]; simp [r0]
            hCumScore := fun _ _ => by simp [r0]
            hScoreTrack := fun _ => ⟨0, le_rfl, fun i _ => ⟨by simp [r0], by simpa [r0, hT0] using hsc0 i⟩⟩
            hq_near_rev := fun _ h => by simp [r0] at h, hex_near_rev := fun _ hm => by omega
            hqueue_cov := fun _ _ _ hc => by simp [r0] at hc, hcomp_q := fun h => by simp [r0] at h }
        exact advanceLevels_traceInv ctx a ω 0 ctx.J_max r0 hr0 ht0_inv rfl rfl rfl (zero_add _)
      · exact { hG_tel := fun h => absurd rfl h, hFr_tel := fun h => absurd rfl h
                hCumScore := fun _ _ => rfl, hScoreTrack := fun h => by simp [deadRichState] at h
                hq_near_rev := fun _ h => by simp [deadRichState] at h
                hex_near_rev := fun _ hm => by omega
                hqueue_cov := fun h => by simp [deadRichState] at h
                hcomp_q := fun h => by simp [deadRichState] at h }
  | succ k ih =>
    dsimp only [richRun]
    set r := richRun ctx a k ω
    have hr := richRun_invariant ctx a k ω
    by_cases hact : r.status = .active
    · rw [ite_eq_left hact]
      have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a k ω).2.1 hact).2
      rw [hc]
      set rMid := richStepMid ctx r c (ω c)
      have hincs := richStepMid_exact_incs ctx a ω hact hc
      have hG_mid : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ ctx.D.inp.A0 → j.1 ∈ ctx.D.inp.A0 →
          ‖(rMid.G_full i j - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((rMid.initLo + rMid.initHi) / 2))⁻¹ i j) -
            ∑ m ∈ Finset.range (k + 1), activeGInc ctx a ω m i j‖ ≤ (rMid.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ) := fun i j hiA hjA => by
        rw [Finset.sum_range_succ, ← hincs.1 i j]
        have hrew : (rMid.G_full i j - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r.initLo + r.initHi) / 2))⁻¹ i j) -
            ((∑ m ∈ Finset.range k, activeGInc ctx a ω m i j) + (rMid.G_full i j - r.G_full i j)) =
            (r.G_full i j - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r.initLo + r.initHi) / 2))⁻¹ i j) -
              ∑ m ∈ Finset.range k, activeGInc ctx a ω m i j := by ring
        change ‖(rMid.G_full i j - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((r.initLo + r.initHi) / 2))⁻¹ i j) - _‖ ≤ _
        rw [hrew]; exact ih.hG_tel hnd i j hiA hjA
      have hFr_mid : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ ctx.D.inp.A0 →
          ‖(rMid.frozenRow ctx i j - initFrozenRow ctx rMid i j) -
            ∑ m ∈ Finset.range (k + 1), activeRowInc ctx a ω m i j‖ ≤ (rMid.level : ℝ) * ctx.D.inp.t ^ (5500 : ℕ) := fun i j hiA => by
        rw [Finset.sum_range_succ, ← hincs.2 i j]
        have hrew : (rMid.frozenRow ctx i j - initFrozenRow ctx r i j) -
            ((∑ m ∈ Finset.range k, activeRowInc ctx a ω m i j) + (rMid.frozenRow ctx i j - r.frozenRow ctx i j)) =
            (r.frozenRow ctx i j - initFrozenRow ctx r i j) - ∑ m ∈ Finset.range k, activeRowInc ctx a ω m i j := by ring
        change ‖(rMid.frozenRow ctx i j - initFrozenRow ctx r i j) - _‖ ≤ _
        rw [hrew]; exact ih.hFr_tel hnd i j hiA
      have hT'_eq : rMid.T_ext = insert c.1 r.T_ext := Finset.image_insert _ _ _
      have hCum_mid : ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ rMid.T_ext) →
          rMid.cumScoreInc i = ∑ m ∈ Finset.range (k + 1), activeScoreInc ctx a ω m i := fun i hi => by
        have hi_old : i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext) := by
          rw [hT'_eq] at hi; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hi ⊢
          exact ⟨hi.1, fun h => hi.2 (h.imp id Or.inr)⟩
        rw [Finset.sum_range_succ, ← ih.hCumScore i hi_old]
        have hsc : activeScoreInc ctx a ω k i =
            (ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full r.beta (r.rho0 * r.tau) i -
             ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i) / ctx.l := by
          unfold activeScoreInc; dsimp only; rw [ite_eq_left hact, hc]; dsimp only; exact ite_eq_left hi
        rw [hsc]; change (if i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ rMid.T_ext) then _ else _) = _; exact ite_eq_left hi
      have hSc_mid : ∃ k₀ ≤ k + 1, ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ rMid.T_ext) →
          rMid.baseScoreInc i = ∑ m ∈ Finset.range k₀, activeScoreInc ctx a ω m i ∧
          ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full rMid.beta (rMid.rho0 * rMid.tau) i ≤
            3 * ctx.l + ctx.l * (rMid.cumScoreInc i - rMid.baseScoreInc i) := by
        obtain ⟨k₀, hk₀, htr⟩ := ih.hScoreTrack hact
        refine ⟨k₀, hk₀.trans (Nat.le_succ _), fun i hi => ?_⟩
        have hi_old : i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext) := by
          rw [hT'_eq] at hi; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hi ⊢
          exact ⟨hi.1, fun h => hi.2 (h.imp id Or.inr)⟩
        obtain ⟨hb0, hsc_old⟩ := htr i hi_old
        refine ⟨hb0, ?_⟩
        have hinc_eq : rMid.cumScoreInc i = r.cumScoreInc i +
            (ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full r.beta (r.rho0 * r.tau) i -
             ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i) / ctx.l := by
          change (if i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ rMid.T_ext) then _ else _) = _; exact ite_eq_left hi
        change ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full r.beta (r.rho0 * r.tau) i ≤
          3 * ctx.l + ctx.l * (rMid.cumScoreInc i - r.baseScoreInc i)
        rw [hinc_eq, show r.cumScoreInc i + (ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full r.beta (r.rho0 * r.tau) i -
            ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i) / ctx.l - r.baseScoreInc i =
            (r.cumScoreInc i - r.baseScoreInc i) + (ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full r.beta (r.rho0 * r.tau) i -
              ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i) / ctx.l by ring,
          mul_add, mul_div_cancel₀ _ hl_pos.ne']
        linarith only [hsc_old]
      have hrev_sub : r.revCenters ⊆ rMid.revCenters := by
        change r.revCenters ⊆ if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then insert c r.revCenters else r.revCenters
        split_ifs; exact Finset.subset_insert _ _; exact Subset.rfl
      have hq_mid : ∀ e ∈ rMid.queue, ∃ c_r ∈ rMid.revCenters,
          (torusL1Dist L e.1.1 c_r.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) := fun e he => by
        change e ∈ (if r.isExtra then r.queue.tail else r.queue) ++ _ at he
        rcases List.mem_append.mp he with het | hea
        · have heq : e ∈ r.queue := by split_ifs at het; exact List.mem_of_mem_tail het; exact het
          obtain ⟨c_r, hcr, hd⟩ := ih.hq_near_rev e heq
          exact ⟨c_r, hrev_sub hcr, hd⟩
        · by_cases hlr : ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true
          · rw [ite_eq_left hlr] at hea
            rcases List.mem_map.mp hea with ⟨w, hw, rfl⟩
            have hwf := of_decide_eq_true (List.mem_filter.mp hw).2
            refine ⟨c, ?_, hwf.2⟩
            change c ∈ if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then insert c r.revCenters else r.revCenters
            rw [ite_eq_left hlr.2]; exact Finset.mem_insert_self _ _
          · rw [ite_eq_right hlr] at hea; exact absurd hea List.not_mem_nil
      have hex_mid : ∀ m < k + 1, (richRun ctx a m ω).status = .active → (richRun ctx a m ω).isExtra = true →
          ∀ d, (richRun ctx a m ω).nextPivot = some d →
            ∃ c_r ∈ rMid.revCenters, (torusL1Dist L d.1 c_r.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) := fun m hm ha he d hd => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · obtain ⟨c_r, hcr, hdist⟩ := ih.hex_near_rev m hlt ha he d hd
          exact ⟨c_r, hrev_sub hcr, hdist⟩
        · have hdc : d = c := by rw [hc] at hd; exact Option.some.inj hd.symm
          subst hdc
          obtain ⟨dep, hqeq, _⟩ := (hr.hpiv_loc hact d hc).2.2 he
          have hmem : (d, dep) ∈ r.queue := by rw [← hqeq]; exact List.mem_cons_self
          obtain ⟨c_r, hcr, hdist⟩ := ih.hq_near_rev (d, dep) hmem
          exact ⟨c_r, hrev_sub hcr, hdist⟩
      have hqcov_mid : ctx.D.inp.t ^ aPar < ctx.D.inp.lam →
          ∀ c_r ∈ rMid.revCenters, ∀ x : {w // w ∈ ctx.D.extCoords}, x ∉ rMid.readSet →
            (torusL1Dist L x.1 c_r.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) →
            ∃ d, (x, d) ∈ rMid.queue := fun hlate c_r hcr x hxnot hdist => by
        have hxne : x ≠ c := fun h => hxnot (h ▸ Finset.mem_insert_self c r.readSet)
        have hxold : x ∉ r.readSet := fun h => hxnot (Finset.mem_insert_of_mem h)
        by_cases hcr_old : c_r ∈ r.revCenters
        · obtain ⟨d, hd⟩ := ih.hqueue_cov (Or.inl hact) hlate c_r hcr_old x hxold hdist
          refine ⟨d, List.mem_append_left _ ?_⟩
          by_cases hex : r.isExtra = true
          · rw [ite_eq_left hex]
            obtain ⟨dc, hqeq, _⟩ := (hr.hpiv_loc hact c hc).2.2 hex
            rw [← hqeq] at hd
            rcases List.mem_cons.mp hd with heq | htail
            · exact absurd (congrArg Prod.fst heq) hxne
            · exact htail
          · rw [ite_eq_right hex]; exact hd
        · have hrev_c : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true ∧ c_r = c := by
            change c_r ∈ if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then insert c r.revCenters else r.revCenters at hcr
            split_ifs at hcr with hr'
            · exact ⟨hr', (Finset.mem_insert.mp hcr).resolve_right hcr_old⟩
            · exact absurd hcr hcr_old
          refine ⟨(if r.isExtra then (match r.queue with | [] => 0 | (_, d) :: _ => d) else 0) + 1,
            List.mem_append_right _ ?_⟩
          rw [ite_eq_left ⟨hlate, hrev_c.1⟩, List.mem_map]
          exact ⟨x, List.mem_filter.mpr ⟨ctx.mem_extCoordList x, decide_eq_true ⟨hxnot, hrev_c.2 ▸ hdist⟩⟩, rfl⟩
      dsimp only [richStepWith]
      by_cases hsp : (projBranchState ctx r).spatialStopTriggered c (ω c) = true
      · rw [ite_eq_left hsp]
        exact { hG_tel := fun _ => hG_mid, hFr_tel := fun _ => hFr_mid
                hCumScore := hCum_mid, hScoreTrack := fun h => by simp at h
                hq_near_rev := hq_mid, hex_near_rev := hex_mid
                hqueue_cov := fun h => by simp at h, hcomp_q := fun h => by simp at h }
      · rw [ite_eq_right hsp]
        by_cases hnum : richStepNumFailCond ctx rMid
        · rw [ite_eq_left hnum]
          exact { hG_tel := fun _ => hG_mid, hFr_tel := fun _ => hFr_mid
                  hCumScore := hCum_mid, hScoreTrack := fun h => by simp at h
                  hq_near_rev := hq_mid, hex_near_rev := hex_mid
                  hqueue_cov := fun h => by simp at h, hcomp_q := fun h => by simp at h }
        · rw [ite_eq_right hnum]
          cases hpop : popUnreadQueue ctx rMid.readSet rMid.queue with
          | some q =>
            rcases q with ⟨⟨xNext, dNext⟩, qRest⟩
            have hp := popUnreadQueue_spec ctx rMid.readSet rMid.queue (xNext, dNext) qRest hpop
            exact { hG_tel := fun _ => hG_mid, hFr_tel := fun _ => hFr_mid
                    hCumScore := hCum_mid, hScoreTrack := fun _ => hSc_mid
                    hq_near_rev := fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact hq_mid _ hp.2.1) (fun h => hq_mid e (hp.2.2 e h))
                    hex_near_rev := hex_mid
                    hqueue_cov := fun _ hlate c_r hcr x hxnot hdist => by
                      obtain ⟨d, hd⟩ := hqcov_mid hlate c_r hcr x hxnot hdist
                      exact ⟨d, List.mem_cons.mpr (popUnreadQueue_preserves_unread ctx rMid.readSet rMid.queue _ qRest hpop (x, d) hd hxnot)⟩
                    hcomp_q := fun h => by simp at h }
          | none =>
            have hnone := (popUnreadQueue_none_iff ctx rMid.readSet rMid.queue).mp hpop
            let rBase : RichHeatState ctx := { rMid with status := .active, queue := [], blockRevs := ∅ }
            have hrStep := (richStepWith_invariant ctx a r hr hact c hc ((richRun_basic ctx a k ω).1 c hc).2 (ω c)).1
            have hrBase : RichInvariant ctx rBase := by
              -- extract `RichInvariant` of `rBase` directly from `richStepWith_invariant`'s proof ingredients
              unfold richStepNumFailCond at hnum; push Not at hnum
              obtain ⟨hcnt_ok, hP1b, hP2b, hP4b, hcard_lt⟩ := hnum
              have hP1' : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
                  (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖rMid.G_full i j‖ ≤ 2 * ctx.D.inp.A_bound := by
                have ht' := Bool.eq_true_of_not_eq_false hP1b; unfold checkP1 at ht'; exact of_decide_eq_true ht'
              have hP2' : ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
                  lpNorm4 (rMid.frozenRow ctx i) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := by
                have ht' := Bool.eq_true_of_not_eq_false hP2b; unfold checkP2 at ht'; exact of_decide_eq_true ht'
              have hP4' : ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore rMid.T_ext rMid.yCur rMid.G_full r.beta (r.rho0 * r.tau) i ≤ 8 * ctx.l := by
                have ht' := Bool.eq_true_of_not_eq_false hP4b; unfold checkP4 at ht'; exact of_decide_eq_true ht'
              have hhy := hr.y_props ctx
              have hcnot := ((richRun_basic ctx a k ω).1 c hc).2
              have hcnotT : c.1 ∉ r.T_ext := fun hT => by rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩; exact hcnot (Subtype.ext hweq.symm ▸ hw)
              have hcA : c.1 ∈ ctx.D.inp.A0 \ r.T_ext := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).1, hcnotT⟩
              have hyc : r.yCur c.1 = (ctx.D.inp.b_ext c.1 : ℂ) - (ctx.D.inp.t : ℂ) * ctx.D.inp.r_ext c.1 := by
                rw [hr.hy_out c.1 hcnotT]; exact (ctx.D.hr_ext c.1 c.2).2.2
              have hτ_le1 : r.tau ≤ 1 := hr.hparams.2.2.2.2.2.trans (by
                cases h : r.level with | zero => simp [scheduleTau] | succ j => rw [scheduleTau_eq_pow ctx.D.inp.t (j + 1) (by omega)]; exact pow_le_one₀ ht0.le ht1)
              have hα_pos : 0 < r.rho0 * r.tau := mul_pos hr.hparams.1 hr.hparams.2.2.2.1
              have hαCG : (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) ≤ ctx.D.inp.t ^ (5500 : ℕ) := by
                rw [show (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) = r.tau * ctx.D.inp.t ^ (5500 : ℕ) * (r.rho0 / r.rho0) by ring, div_self hr.hparams.1.ne', mul_one]
                exact mul_le_of_le_one_left (pow_nonneg ht0.le _) hτ_le1
              have hM := hr.regMat_posDef ctx hnd
              have hpkg := (heat_single_step_package ctx.D ctx.ht_ok ctx.hpos r.T_ext hr.hT_sub hr.hT_card r.yCur r.E_cur r.G_full
                (div_nonneg (pow_nonneg ht0.le _) hr.hparams.1.le) hr.hparams.2.2.1 hα_pos hαCG
                hhy.2.1 hhy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 (hr.hinv hnd).2.2 (hr.hG_op (Or.inl hact))
                c hcA hyc (hr.hpiv_loc hact c hc).1 (hr.hP1 (Or.inl hact)) (hr.col_l4_le ctx hact c) hM (fun i => by
                  have h := hr.hP4 (Or.inl hact) i.1; unfold HeatExecCtx.safeRowScore at h; rwa [dite_eq_left hM, dite_eq_left i.2] at h)).1 (ω c)
              have hT'_sub : rMid.T_ext ⊆ ctx.D.extCoords := by rw [hT'_eq]; exact Finset.insert_subset c.2 hr.hT_sub
              have hT'_card : (rMid.T_ext.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) := by
                have h1 : rMid.T_ext.card ≤ ctx.N :=
                  Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (hr.hcnts hact).1)
                exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg ht0.le _))
              have hT'_loc : ∀ x ∈ rMid.T_ext, ∃ b ∈ ctx.D.inp.B, (torusL1Dist L x b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ) := fun x hx => by
                rw [hT'_eq] at hx; rcases Finset.mem_insert.mp hx with rfl | hrest
                · exact (hr.hpiv_loc hact c hc).1
                · exact hr.hT_loc x hrest
              have hy'_out : ∀ x, x ∉ rMid.T_ext → rMid.yCur x = ctx.D.inp.y0 x := fun x hx => by
                rw [hT'_eq] at hx
                have hne : x ≠ c.1 := fun h => hx (Finset.mem_insert.mpr (Or.inl h))
                have hnt : x ∉ r.T_ext := fun h => hx (Finset.mem_insert.mpr (Or.inr h))
                simp only [rMid, richStepMid, Function.update_of_ne hne]; exact hr.hy_out x hnt
              have hy'_T : ∀ x ∈ rMid.T_ext, ‖rMid.yCur x‖ ≤ ctx.D.C_in ∧ (rMid.yCur x).im = 0 := fun x hx => by
                rw [hT'_eq] at hx; rcases Finset.mem_insert.mp hx with rfl | hrest
                · simp only [rMid, richStepMid, Function.update_self, Complex.ofReal_im, and_true]
                  have hmag : heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f ≤ ctx.D.inp.lam := by
                    unfold heatTargetMag; rw [Real.sqrt_le_left ctx.D.hlam_pos.le]; linarith [ctx.D.inp.htf_nn]
                  have hlam1 : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
                  cases ω c <;> simp [Complex.norm_real, abs_of_nonneg (heatTargetMag_pos ctx.hpos).le] <;> linarith [ctx.D.hCin_ge1]
                · have hne : x ≠ c.1 := fun h => hcnotT (h ▸ hrest)
                  simp only [rMid, richStepMid, Function.update_of_ne hne]; exact hr.hy_T x hrest
              obtain ⟨idx0, hidx0⟩ := hr.hinit_cell hnd
              have hic := ctx.initCells_spec.1 idx0 _ hidx0
              have hcs := hr.hcell_sub hnd
              obtain ⟨C_G0, hCG0_nn, hρC0, hG0_op⟩ := hic.2.2.2.2.2.2.1
              have hG'_inv : rMid.G_full = (cutSchrodingerMat L ctx.D.inp.Q rMid.yCur r.E_cur)⁻¹ := (Matrix.inv_eq_right_inv hpkg.2.1).symm
              have hG'_op : OpNormLe rMid.G_full (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) := by
                have hEc_init : r.E_cur ∈ Set.Icc r.initLo r.initHi := ⟨hcs.1.trans hcs.2.2.2.2.1, hcs.2.2.2.2.2.trans hcs.2.2.1⟩
                have hwd := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok rMid.T_ext hT'_sub hT'_card hT'_loc rMid.yCur
                  hy'_out (fun x hx => (hy'_T x hx).1) (fun x hx => (hy'_T x hx).2)
                  hic.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1 hCG0_nn hρC0 hG0_op hic.2.2.2.2.2.2.2
                  hEc_init hEc_init (hG'_inv ▸ hP1')
                exact hG'_inv.symm ▸ hwd.2.2.2.2.2.2.1
              exact { hinit_cell := fun _ => hr.hinit_cell hnd, hcell_sub := fun _ => hr.hcell_sub hnd
                      hcell_len := fun _ => hr.hcell_len hnd, hlev_lt := hr.hlev_lt, hparams := hr.hparams
                      hT_sub := hT'_sub, hT_card := hT'_card, hT_loc := hT'_loc, hy_out := hy'_out, hy_T := hy'_T
                      hinv := fun _ => ⟨hpkg.2.1, hpkg.2.2.1, hpkg.2.2.2⟩, hG_op := fun _ => hG'_op
                      hP1 := fun _ => hP1', hP2 := fun _ => hP2', hP4 := fun _ => hP4'
                      hP4_comp := fun h => by simp [rBase] at h, hcomp_exit := fun h => by simp [rBase] at h
                      hpiv_loc := fun _ _ h => by simp [rBase, rMid, richStepMid] at h
                      hblock := fun _ => ⟨Finset.empty_subset _, Nat.zero_le _, by simp [rBase], by simp [rBase]⟩
                      hq_loc := fun _ _ h => by simp [rBase] at h
                      hcnts := fun _ => ⟨hcard_lt, fun hl => hcnt_ok hl,
                        fun hnl => by
                          have h1 := (hr.hcnts hact).2.2 hnl; change r.extraCount = 0 ∧ r.isExtra = false at h1
                          simp [rBase, rMid, richStepMid, h1.1, h1.2]⟩
                      hphi_lo := ctx.safeScorePhi_ge rMid.T_ext rMid.yCur rMid.G_full hr.hparams.2.2.1 hα_pos.le
                      hphi_hi := ctx.safeScorePhi_le rMid.T_ext rMid.yCur rMid.G_full hr.hparams.2.2.1 hα_pos.le
                      hphi_eq := fun _ => rfl
                      hrev_sub := by change (if heatIsReversal _ _ then insert c r.revCenters else r.revCenters) ⊆ insert c r.readSet; split_ifs; exact Finset.insert_subset_insert c hr.hrev_sub; exact hr.hrev_sub.trans (Finset.subset_insert _ _)
                      hprim_def_nn := by change 0 ≤ if r.isExtra then r.primDefectSq else _; split_ifs; exact hr.hprim_def_nn; linarith [hr.hprim_def_nn, sq_nonneg ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖] }
            have htBase : RichTraceInv ctx a ω (k + 1) rBase :=
              { hG_tel := fun _ => hG_mid, hFr_tel := fun _ => hFr_mid
                hCumScore := hCum_mid, hScoreTrack := fun _ => hSc_mid
                hq_near_rev := fun _ h => by simp [rBase] at h, hex_near_rev := hex_mid
                hqueue_cov := fun _ hlate c_r hcr x hxnot hdist => by
                  obtain ⟨d, hd⟩ := hqcov_mid hlate c_r hcr x hxnot hdist
                  exact absurd (hnone (x, d) hd) hxnot
                hcomp_q := fun h => by simp [rBase] at h }
            exact advanceLevels_traceInv ctx a ω (k + 1) (ctx.J_max - rMid.level) rBase hrBase htBase rfl rfl rfl (by change r.level + (ctx.J_max - r.level) = ctx.J_max; exact Nat.add_sub_of_le hr.hlev_lt.le)
    · rw [ite_eq_right hact]
      have hG0 : ∀ i j, activeGInc ctx a ω k i j = 0 := fun i j => by unfold activeGInc; rw [ite_eq_right hact]
      have hR0 : ∀ i j, activeRowInc ctx a ω k i j = 0 := fun i j => by unfold activeRowInc; rw [ite_eq_right hact]; rfl
      have hS0 : ∀ i, activeScoreInc ctx a ω k i = 0 := fun i => by unfold activeScoreInc; rw [ite_eq_right hact]
      exact { hG_tel := fun hnd i j hi hj => by rw [Finset.sum_range_succ, hG0, add_zero]; exact ih.hG_tel hnd i j hi hj
              hFr_tel := fun hnd i j hi => by rw [Finset.sum_range_succ, hR0, add_zero]; exact ih.hFr_tel hnd i j hi
              hCumScore := fun i hi => by rw [Finset.sum_range_succ, hS0, add_zero]; exact ih.hCumScore i hi
              hScoreTrack := fun h => absurd h hact
              hq_near_rev := ih.hq_near_rev
              hex_near_rev := fun m hm ha he d hd => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
                · exact ih.hex_near_rev m hlt ha he d hd
                · exact absurd ha hact
              hqueue_cov := ih.hqueue_cov, hcomp_q := ih.hcomp_q }

/-- Pathwise geometric extra-step bound: `(extraSteps_before n).card ≤ revCenters_n.card * (2 * ⌈t^{-u}⌉ + 1)³`. -/
lemma richRun_extraCount_le_geom (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (n : ℕ) :
    ((richRun ctx a n ω).extraCount : ℝ) ≤
      ((richRun ctx a n ω).revCenters.card : ℝ) * (2 * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) + 1) ^ 3 := by
  classical
  let E_n := (Finset.range n).filter fun m => (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = true
  have hcnt : (richRun ctx a n ω).extraCount = E_n.card := (richRun_counters_eq ctx a ω n).2
  let R := Nat.ceil (ctx.D.inp.t ^ (-uPar))
  let ball : {w // w ∈ ctx.D.extCoords} → Finset (Torus3D L) := fun c_r =>
    Finset.univ.filter fun u : Torus3D L => torusL1Dist L c_r.1 u ≤ R
  let pivSite : ℕ → Torus3D L := fun m =>
    match (richRun ctx a m ω).nextPivot with | none => Classical.choose ctx.D.inp.hB_ne | some c => c.1
  have hinj : Set.InjOn pivSite (E_n : Set ℕ) := fun m₁ h1 m₂ h2 heq => by
    by_contra hne
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m₁ ω).2.1 (Finset.mem_filter.mp h1).2.1).2
    obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m₂ ω).2.1 (Finset.mem_filter.mp h2).2.1).2
    have hceq : c₁ = c₂ := Subtype.ext (by dsimp only [pivSite] at heq; rwa [hc₁, hc₂] at heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact richRun_pivots_ne_of_lt ctx a ω hlt (Finset.mem_filter.mp h1).2.1 hc₁ hc₂ hceq
    · exact richRun_pivots_ne_of_lt ctx a ω hgt (Finset.mem_filter.mp h2).2.1 hc₂ hc₁ hceq.symm
  have hsub : E_n.image pivSite ⊆ (richRun ctx a n ω).revCenters.biUnion ball := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
    have hm' := Finset.mem_filter.mp hm
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hm'.2.1).2
    obtain ⟨c_r, hcr, hdist⟩ := (richRun_traceInv ctx a ω n).hex_near_rev m (Finset.mem_range.mp hm'.1) hm'.2.1 hm'.2.2 c hc
    refine Finset.mem_biUnion.mpr ⟨c_r, hcr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only [pivSite]; rw [hc, torusL1Dist_comm]
    exact_mod_cast hdist
  have hcard_nat : E_n.card ≤ (richRun ctx a n ω).revCenters.card * (2 * R + 1) ^ 3 := by
    calc E_n.card = (E_n.image pivSite).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((richRun ctx a n ω).revCenters.biUnion ball).card := Finset.card_le_card hsub
      _ ≤ ∑ c_r ∈ (richRun ctx a n ω).revCenters, (ball c_r).card := Finset.card_biUnion_le
      _ ≤ ∑ _c_r ∈ (richRun ctx a n ω).revCenters, (2 * R + 1) ^ 3 :=
          Finset.sum_le_sum fun c_r _ => ResetGeom.card_torus_l1_ball_le c_r.1 R
      _ = (richRun ctx a n ω).revCenters.card * (2 * R + 1) ^ 3 := by simp
  rw [hcnt]; exact_mod_cast hcard_nat

/-- Stops 1, 2, 3, 8 NEVER fire off `concreteBranchFail ctx a`, AND `(richRun ctx a ctx.N ω).status ≠ .active`. -/
lemma richRun_counters_ok_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) :
    ((extraSteps ctx a ω).card < ctx.N_ext) ∧
    (ctx.D.inp.t ^ aPar < ctx.D.inp.lam →
      ∀ n ≤ ctx.N,
        ((richRun ctx a n ω).revCenters.card : ℝ) < ctx.D.inp.t ^ (-(4 / 1000 : ℝ)) ∧
        ((richRun ctx a n ω).extraCount : ℝ) < ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) ∧
        ((richRun ctx a n ω).extraRevCount : ℝ) < ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9))) ∧
    (∀ k < ctx.N, (richRun ctx a k ω).status = .active →
      ∀ c, (richRun ctx a k ω).nextPivot = some c →
        let rMid := richStepMid ctx (richRun ctx a k ω) c (ω c)
        (ctx.D.inp.t ^ aPar < ctx.D.inp.lam →
          (rMid.revCenters.card : ℝ) < ctx.D.inp.t ^ (-(4 / 1000 : ℝ)) ∧
          (rMid.extraCount : ℝ) < ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) ∧
          (rMid.extraRevCount : ℝ) < ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9))) ∧
        rMid.readSet.card < ctx.N) ∧
    (richRun ctx a ctx.N ω).status ≠ .active ∧
    ((richRun ctx a ctx.N ω).T_ext.card : ℝ) < ctx.D.inp.t ^ (-(1 + ehPar)) := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have ⟨hCh1, hCh2, _, _, _, _, _, _, hCh7⟩ := not_mem_concreteBranchFail_unpack ctx a hω
  have hball_le : (2 * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) + 1) ^ 3 ≤ 1000 * ctx.D.inp.t ^ (-3 * uPar) := by
    have h1u : (1 : ℝ) ≤ ctx.D.inp.t ^ (-uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold uPar; norm_num)
    have hceil : (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) ≤ 2 * ctx.D.inp.t ^ (-uPar) := by
      linarith only [(Nat.ceil_lt_add_one (by positivity : 0 ≤ ctx.D.inp.t ^ (-uPar))).le, h1u]
    have hlin : 2 * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) + 1 ≤ 10 * ctx.D.inp.t ^ (-uPar) := by linarith only [hceil, h1u]
    calc (2 * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) + 1) ^ 3
        ≤ (10 * ctx.D.inp.t ^ (-uPar)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
      _ = 1000 * (ctx.D.inp.t ^ (-uPar)) ^ (3 : ℕ) := by ring
      _ = 1000 * ctx.D.inp.t ^ (-3 * uPar) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 2; push_cast; ring
  have hrev_lt : ∀ hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam, ∀ n ≤ ctx.N,
      ((richRun ctx a n ω).revCenters.card : ℝ) < ctx.D.inp.t ^ (-(4 / 1000 : ℝ)) := fun hlate n hn => by
    rw [(richRun_rev_and_read_counts ctx a ω n).1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun m _ _ => ?_).trans_lt (hCh1 hlate)
    unfold AdaptiveQueryProcess.stepObs
    split
    · exact le_rfl
    · dsimp only
      split
      · exact le_rfl
      · split_ifs <;> norm_num
  have hext_lt_all : ∀ hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam, ∀ n ≤ ctx.N,
      ((richRun ctx a n ω).extraCount : ℝ) < ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) := fun hlate n hn => by
    have hg := richRun_extraCount_le_geom ctx a ω n
    have hr := hrev_lt hlate n hn
    have hmul : ((richRun ctx a n ω).revCenters.card : ℝ) * (2 * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) + 1) ^ 3 <
        ctx.D.inp.t ^ (-(4 / 1000 : ℝ)) * (1000 * ctx.D.inp.t ^ (-3 * uPar)) :=
      mul_lt_mul hr hball_le (by positivity) (by positivity)
    have hprod : ctx.D.inp.t ^ (-(4 / 1000 : ℝ)) * (1000 * ctx.D.inp.t ^ (-3 * uPar)) =
        1000 * ctx.D.inp.t ^ (-(4 / 1000 : ℝ) - 3 * uPar) := by
      rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; ring
    exact (hg.trans_lt hmul).trans_le (hprod.symm ▸ ctx.ht_ok.2.2.2.2.2.2.2.2.2.2.2.2)
  have hex_lt_Next : (extraSteps ctx a ω).card < ctx.N_ext := by
    by_cases hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam
    · have h1 := hext_lt_all hlate ctx.N le_rfl
      rw [(richRun_counters_eq ctx a ω ctx.N).2] at h1
      have hceil : ((extraSteps ctx a ω).card : ℝ) < (Nat.ceil (ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) : ℝ) + 1 :=
        h1.trans_le ((Nat.le_ceil _).trans (by linarith))
      exact_mod_cast hceil
    · have hempty : extraSteps ctx a ω = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro m hm
        have hm' := Finset.mem_filter.mp hm
        have h1 := ((richRun_invariant ctx a m ω).hcnts hm'.2.1).2.2 hlate
        rw [h1.2] at hm'; exact absurd hm'.2.2 (by decide)
      rw [hempty, Finset.card_empty]; unfold HeatExecCtx.N_ext; omega
  have hall_n : ctx.D.inp.t ^ aPar < ctx.D.inp.lam → ∀ n ≤ ctx.N,
      ((richRun ctx a n ω).revCenters.card : ℝ) < ctx.D.inp.t ^ (-(4 / 1000 : ℝ)) ∧
      ((richRun ctx a n ω).extraCount : ℝ) < ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) ∧
      ((richRun ctx a n ω).extraRevCount : ℝ) < ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) := fun hlate n hn =>
    ⟨hrev_lt hlate n hn, hext_lt_all hlate n hn,
      (richRun_extraRevCount_le_slotRevSum ctx a ω hex_lt_Next.le hn).trans_lt (hCh2 hlate)⟩
  have hread_lt_N : ∀ n ≤ ctx.N, (richRun ctx a n ω).readSet.card < ctx.N := fun n hn => by
    rw [(richRun_rev_and_read_counts ctx a ω n).2.2]
    have h1 : ((Finset.range n).filter (fun m => (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false)).card ≤
        (primSteps ctx a ω).card := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hn))
    have h2 : ((Finset.range n).filter (fun m => (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = true)).card ≤
        (extraSteps ctx a ω).card := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hn))
    have hNadd := he5_N_eq_add ctx; omega
  refine ⟨hex_lt_Next, hall_n, fun k hk hact c hc => ?_, ?_, ?_⟩
  · have hsucc_eq : richRun ctx a (k + 1) ω = richStepWith ctx a (richRun ctx a k ω) c (ω c) := by
      dsimp only [richRun]; rw [ite_eq_left hact, hc]
    have hfields : (richRun ctx a (k + 1) ω).revCenters = (richStepMid ctx (richRun ctx a k ω) c (ω c)).revCenters ∧
        (richRun ctx a (k + 1) ω).extraCount = (richStepMid ctx (richRun ctx a k ω) c (ω c)).extraCount ∧
        (richRun ctx a (k + 1) ω).extraRevCount = (richStepMid ctx (richRun ctx a k ω) c (ω c)).extraRevCount ∧
        (richRun ctx a (k + 1) ω).readSet = (richStepMid ctx (richRun ctx a k ω) c (ω c)).readSet := by
      rw [hsucc_eq]; set rMid := richStepMid ctx (richRun ctx a k ω) c (ω c); dsimp only [richStepWith]
      split_ifs
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · cases popUnreadQueue ctx rMid.readSet rMid.queue with
        | some q => exact ⟨rfl, rfl, rfl, rfl⟩
        | none =>
          have hb := advanceLevels_basic ctx a (ctx.J_max - rMid.level) { rMid with status := .active, queue := [], blockRevs := ∅ }
          exact ⟨hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.1⟩
    dsimp only
    rw [← hfields.1, ← hfields.2.1, ← hfields.2.2.1, ← hfields.2.2.2]
    exact ⟨fun hlate => hall_n hlate (k + 1) hk, hread_lt_N (k + 1) hk⟩
  · intro hactN
    have hcard := ((richRun_basic ctx a ctx.N ω).2.1 hactN).1
    have hlt := hread_lt_N ctx.N le_rfl
    omega
  · have h1 : (richRun ctx a ctx.N ω).T_ext.card < ctx.N :=
      Finset.card_image_le.trans_lt (hread_lt_N ctx.N le_rfl)
    exact (Nat.cast_lt.mpr h1).trans_le (Nat.floor_le (Real.rpow_nonneg ht0.le _))

/-- On any `.completed` branch in the late regime, every surviving `x ∈ K \ (B ∪ T_ext)` lies at distance `> ⌈t^{-u}⌉` from EVERY reversal center. -/
lemma richRun_completed_survivor_far_from_revs (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (n : ℕ)
    (hcomp : (richRun ctx a n ω).status = .completed) (hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam)
    {x : {w // w ∈ ctx.D.extCoords}} (hxnot : x ∉ (richRun ctx a n ω).readSet)
    {c_r : {w // w ∈ ctx.D.extCoords}} (hcr : c_r ∈ (richRun ctx a n ω).revCenters) :
    ctx.D.inp.t ^ (-uPar) < (torusL1Dist L x.1 c_r.1 : ℝ) := by
  by_contra hle; push Not at hle
  have hceil : (torusL1Dist L x.1 c_r.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) :=
    hle.trans (Nat.le_ceil _)
  have htr := richRun_traceInv ctx a ω n
  obtain ⟨d, hd⟩ := htr.hqueue_cov (Or.inr hcomp) hlate c_r hcr x hxnot hceil
  rw [htr.hcomp_q hcomp] at hd; simp at hd

/-! ### 5D. Deterministic 4-Term Decomposition Bounds (`(P1)`, `(P2)`, `(P4)`, Stop 6, and `(2)`) -/

/-- Shared Cauchy–Schwarz sums over primary steps in `range n` (`n ≤ ctx.N`). -/
lemma he5_prim_cs_sums (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {n : ℕ} (hn : n ≤ ctx.N) :
    let P_n := (Finset.range n).filter fun m => (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false
    let U_of : ℕ → ℝ := fun m => match (richRun ctx a m ω).nextPivot with
      | none => 0
      | some c => ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
          ((richRun ctx a m ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖
    (∑ m ∈ P_n, (U_of m + ctx.D.inp.t) ≤ 2 * ctx.D.inp.t ^ (-1 - ehPar / 2 + (13 / 100 : ℝ) * deltaPar)) ∧
    (∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
      let L_of : ℕ → ℝ := fun m => match (richRun ctx a m ω).nextPivot with
        | none => 0 | some c => ‖(richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)‖
      ∑ m ∈ P_n, Real.sqrt ctx.D.inp.t * (U_of m + ctx.D.inp.t) * L_of m ≤
        4 * ctx.D.inp.A_bound * ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) ∧
      ∑ m ∈ P_n, (U_of m + ctx.D.inp.t) * (L_of m) ^ 2 ≤
        8 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar)) := by
  intro P_n U_of
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1; have hA := ctx.D.inp.hA_ge1
  have hP_sub : P_n ⊆ primSteps ctx a ω := Finset.filter_subset_filter _ (Finset.range_mono hn)
  have hP_card : (P_n.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) := by
    have h1 : P_n.card ≤ ctx.N := (Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_range n).le.trans hn)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg ht0.le _))
  have hU_sq : ∑ m ∈ P_n, (U_of m) ^ 2 ≤ ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => sq_nonneg _).trans ?_
    have heq : ∑ m ∈ primSteps ctx a ω, (U_of m) ^ 2 = ∑ m ∈ primSteps ctx a ω,
        (match (richRun ctx a m ω).nextPivot with
          | none => (0 : ℝ)
          | some c => ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
              ((richRun ctx a m ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ^ 2) :=
      Finset.sum_congr rfl fun m _ => by dsimp only [U_of]; cases (richRun ctx a m ω).nextPivot <;> simp
    rw [heq]; exact richRun_primDefectSq_sum_le ctx a ω
  have hsqrtP : Real.sqrt (P_n.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar) / 2) := by
    refine (Real.sqrt_le_sqrt hP_card).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hsqrtU : Real.sqrt (∑ m ∈ P_n, (U_of m) ^ 2) ≤ ctx.D.inp.t ^ ((-1 + (26 / 100 : ℝ) * deltaPar) / 2) := by
    refine (Real.sqrt_le_sqrt hU_sq).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hcs_1U : ∑ m ∈ P_n, U_of m ≤ Real.sqrt (P_n.card : ℝ) * Real.sqrt (∑ m ∈ P_n, (U_of m) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P_n (fun _ => (1 : ℝ)) U_of
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun m _ => by dsimp only [U_of]; cases (richRun ctx a m ω).nextPivot <;> positivity),
      Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
  have hsumU : ∑ m ∈ P_n, (U_of m + ctx.D.inp.t) ≤ 2 * ctx.D.inp.t ^ (-1 - ehPar / 2 + (13 / 100 : ℝ) * deltaPar) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ m ∈ P_n, U_of m ≤ ctx.D.inp.t ^ (-1 - ehPar / 2 + (13 / 100 : ℝ) * deltaPar) :=
      hcs_1U.trans ((mul_le_mul hsqrtP hsqrtU (Real.sqrt_nonneg _) (Real.rpow_nonneg ht0.le _)).trans_eq (by
        rw [← Real.rpow_add ht0]; congr 1; ring))
    have h2 : (P_n.card : ℝ) * ctx.D.inp.t ≤ ctx.D.inp.t ^ (-1 - ehPar / 2 + (13 / 100 : ℝ) * deltaPar) :=
      (mul_le_mul_of_nonneg_right hP_card ht0.le).trans (by
        rw [← Real.rpow_add_one ht0.ne']; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar deltaPar; norm_num))
    linarith only [h1, h2]
  refine ⟨hsumU, fun i hiK => ?_⟩
  intro L_of
  have hlive := richRun_liveRow_sums_le ctx a ω i hiK
  have hL4 : ∑ m ∈ P_n, (L_of m) ^ 4 ≤ (2 * ctx.D.inp.A_bound) ^ 4 * ctx.H_val := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => by positivity).trans ?_
    exact (Finset.sum_congr rfl fun m _ => by dsimp only [L_of]; cases (richRun ctx a m ω).nextPivot <;> simp).trans_le hlive.1
  have hL2 : ∑ m ∈ P_n, (L_of m) ^ 2 ≤ (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => sq_nonneg _).trans ?_
    exact (Finset.sum_congr rfl fun m _ => by dsimp only [L_of]; cases (richRun ctx a m ω).nextPivot <;> simp).trans_le hlive.2
  have hsqrtL2 : Real.sqrt (∑ m ∈ P_n, (L_of m) ^ 2) ≤ 2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ ((16 / 100 : ℝ) * deltaPar) := by
    refine (Real.sqrt_le_sqrt hL2).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hA]), Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    congr 2; ring
  have hsqrtL4 : Real.sqrt (∑ m ∈ P_n, (L_of m) ^ 4) ≤ (2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((1 + deltaPar) / 2) := by
    refine (Real.sqrt_le_sqrt hL4).trans_eq ?_
    unfold HeatExecCtx.H_val
    rw [Real.sqrt_mul (by positivity), show (2 * ctx.D.inp.A_bound) ^ 4 = ((2 * ctx.D.inp.A_bound) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    congr 2; ring
  have hcs_UL : ∑ m ∈ P_n, U_of m * L_of m ≤ Real.sqrt (∑ m ∈ P_n, (U_of m) ^ 2) * Real.sqrt (∑ m ∈ P_n, (L_of m) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P_n U_of L_of
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun m _ => mul_nonneg (by dsimp only [U_of]; cases (richRun ctx a m ω).nextPivot <;> positivity)
      (by dsimp only [L_of]; cases (richRun ctx a m ω).nextPivot <;> positivity)),
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  have hcs_1L : ∑ m ∈ P_n, L_of m ≤ Real.sqrt (P_n.card : ℝ) * Real.sqrt (∑ m ∈ P_n, (L_of m) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P_n (fun _ => (1 : ℝ)) L_of
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun m _ => by dsimp only [L_of]; cases (richRun ctx a m ω).nextPivot <;> positivity),
      Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
  have hcs_UL2 : ∑ m ∈ P_n, U_of m * (L_of m) ^ 2 ≤ Real.sqrt (∑ m ∈ P_n, (U_of m) ^ 2) * Real.sqrt (∑ m ∈ P_n, (L_of m) ^ 4) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P_n U_of (fun m => (L_of m) ^ 2)
    have hp4 : ∀ m, ((L_of m) ^ 2) ^ 2 = (L_of m) ^ 4 := fun m => by ring
    simp_rw [hp4] at hcs
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun m _ => mul_nonneg (by dsimp only [U_of]; cases (richRun ctx a m ω).nextPivot <;> positivity) (sq_nonneg _)),
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  constructor
  · have hsplit : ∑ m ∈ P_n, Real.sqrt ctx.D.inp.t * (U_of m + ctx.D.inp.t) * L_of m =
        Real.sqrt ctx.D.inp.t * (∑ m ∈ P_n, U_of m * L_of m) +
        (Real.sqrt ctx.D.inp.t * ctx.D.inp.t) * (∑ m ∈ P_n, L_of m) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit]
    have h1 : Real.sqrt ctx.D.inp.t * (∑ m ∈ P_n, U_of m * L_of m) ≤ 2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) := by
      have hm := mul_le_mul_of_nonneg_left (hcs_UL.trans (mul_le_mul hsqrtU hsqrtL2 (Real.sqrt_nonneg _) (Real.rpow_nonneg ht0.le _))) (Real.sqrt_nonneg ctx.D.inp.t)
      refine hm.trans_eq ?_
      rw [Real.sqrt_eq_rpow]
      calc ctx.D.inp.t ^ ((1 : ℝ) / 2) * (ctx.D.inp.t ^ ((-1 + (26 / 100 : ℝ) * deltaPar) / 2) * (2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ ((16 / 100 : ℝ) * deltaPar)))
          = 2 * ctx.D.inp.A_bound * (ctx.D.inp.t ^ ((1 : ℝ) / 2) * ctx.D.inp.t ^ ((-1 + (26 / 100 : ℝ) * deltaPar) / 2) * ctx.D.inp.t ^ ((16 / 100 : ℝ) * deltaPar)) := by ring
        _ = 2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) := by
            rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; ring
    have h2 : (Real.sqrt ctx.D.inp.t * ctx.D.inp.t) * (∑ m ∈ P_n, L_of m) ≤ 2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ ((29 / 100 : ℝ) * deltaPar) := by
      have hm := mul_le_mul_of_nonneg_left (hcs_1L.trans (mul_le_mul hsqrtP hsqrtL2 (Real.sqrt_nonneg _) (Real.rpow_nonneg ht0.le _))) (mul_nonneg (Real.sqrt_nonneg ctx.D.inp.t) ht0.le)
      refine hm.trans ?_
      have heq : Real.sqrt ctx.D.inp.t * ctx.D.inp.t * (ctx.D.inp.t ^ (-(1 + ehPar) / 2) * (2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ ((16 / 100 : ℝ) * deltaPar))) =
          2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ (1 - ehPar / 2 + (16 / 100 : ℝ) * deltaPar) := by
        rw [Real.sqrt_eq_rpow]
        calc ctx.D.inp.t ^ ((1 : ℝ) / 2) * ctx.D.inp.t * (ctx.D.inp.t ^ (-(1 + ehPar) / 2) * (2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ ((16 / 100 : ℝ) * deltaPar)))
            = 2 * ctx.D.inp.A_bound * ((ctx.D.inp.t ^ ((1 : ℝ) / 2) * ctx.D.inp.t ^ (1 : ℝ)) * ctx.D.inp.t ^ (-(1 + ehPar) / 2) * ctx.D.inp.t ^ ((16 / 100 : ℝ) * deltaPar)) := by
              rw [Real.rpow_one]; ring
          _ = 2 * ctx.D.inp.A_bound * ctx.D.inp.t ^ (1 - ehPar / 2 + (16 / 100 : ℝ) * deltaPar) := by
              rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar deltaPar; norm_num)) (by linarith only [hA])
    linarith only [h1, h2]
  · have hsplit : ∑ m ∈ P_n, (U_of m + ctx.D.inp.t) * (L_of m) ^ 2 =
        (∑ m ∈ P_n, U_of m * (L_of m) ^ 2) + ctx.D.inp.t * (∑ m ∈ P_n, (L_of m) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit]
    have h1 : ∑ m ∈ P_n, U_of m * (L_of m) ^ 2 ≤ 4 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar) :=
      hcs_UL2.trans ((mul_le_mul hsqrtU hsqrtL4 (Real.sqrt_nonneg _) (Real.rpow_nonneg ht0.le _)).trans_eq (by
        calc ctx.D.inp.t ^ ((-1 + (26 / 100 : ℝ) * deltaPar) / 2) * ((2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((1 + deltaPar) / 2))
            = 4 * ctx.D.inp.A_bound ^ 2 * (ctx.D.inp.t ^ ((-1 + (26 / 100 : ℝ) * deltaPar) / 2) * ctx.D.inp.t ^ ((1 + deltaPar) / 2)) := by ring
          _ = 4 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar) := by rw [← Real.rpow_add ht0]; congr 2; ring))
    have h2 : ctx.D.inp.t * ∑ m ∈ P_n, (L_of m) ^ 2 ≤ 4 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t ^ ((63 / 100 : ℝ) * deltaPar) :=
      (mul_le_mul_of_nonneg_left hL2 ht0.le).trans (by
        have heq : ctx.D.inp.t * ((2 * ctx.D.inp.A_bound) ^ 2 * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) =
            4 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t ^ (1 + (32 / 100 : ℝ) * deltaPar) := by
          calc _ = 4 * ctx.D.inp.A_bound ^ 2 * (ctx.D.inp.t ^ (1 : ℝ) * ctx.D.inp.t ^ ((32 / 100 : ℝ) * deltaPar)) := by rw [Real.rpow_one]; ring
            _ = _ := by rw [← Real.rpow_add ht0]
        rw [heq]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold deltaPar; norm_num)) (by positivity))
    linarith only [h1, h2]

open Classical in
/-- Cardinality of primary steps whose pivot lies within `2 t^{-χ}` of `u`: at most `125 t^{-3 χ}`. -/
lemma he5_near_prim_card_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (n : ℕ) (u : Torus3D L) :
    (((Finset.range n).filter fun m =>
      (richRun ctx a m ω).status = HeatStopStatus.active ∧ (richRun ctx a m ω).isExtra = false ∧
        match (richRun ctx a m ω).nextPivot with
        | none => False
        | some c => (torusL1Dist L u c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)).card : ℝ) ≤
      125 * ctx.D.inp.t ^ (-3 * chiPar) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  let S := (Finset.range n).filter fun m =>
    (richRun ctx a m ω).status = .active ∧ (richRun ctx a m ω).isExtra = false ∧
      match (richRun ctx a m ω).nextPivot with
      | none => False
      | some c => (torusL1Dist L u c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)
  let R := Nat.floor (2 * ctx.D.inp.t ^ (-chiPar))
  let pivSite : ℕ → Torus3D L := fun m =>
    match (richRun ctx a m ω).nextPivot with | none => u | some c => c.1
  have hinj : Set.InjOn pivSite (S : Set ℕ) := fun m₁ h1 m₂ h2 heq => by
    by_contra hne
    have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m₁ ω).2.1 h1'.1).2
    obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m₂ ω).2.1 h2'.1).2
    have hceq : c₁ = c₂ := Subtype.ext (by dsimp only [pivSite] at heq; rwa [hc₁, hc₂] at heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact richRun_pivots_ne_of_lt ctx a ω hlt h1'.1 hc₁ hc₂ hceq
    · exact richRun_pivots_ne_of_lt ctx a ω hgt h2'.1 hc₂ hc₁ hceq.symm
  have hsub : S.image pivSite ⊆ Finset.univ.filter (fun w : Torus3D L => torusL1Dist L u w ≤ R) := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨m, hm, rfl⟩
    have hm' := (Finset.mem_filter.mp hm).2
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hm'.1).2
    have hdist := hm'.2.2; rw [hc] at hdist
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pivSite]; rw [hc]; exact Nat.le_floor hdist
  have hnat : S.card ≤ (2 * R + 1) ^ 3 := by
    calc S.card = (S.image pivSite).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (fun w : Torus3D L => torusL1Dist L u w ≤ R)).card := Finset.card_le_card hsub
      _ ≤ (2 * R + 1) ^ 3 := ResetGeom.card_torus_l1_ball_le u R
  have h1c : (1 : ℝ) ≤ ctx.D.inp.t ^ (-chiPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold chiPar; norm_num)
  have hRle : (R : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar) := Nat.floor_le (by positivity)
  have hlin : (2 * R + 1 : ℝ) ≤ 5 * ctx.D.inp.t ^ (-chiPar) := by linarith only [hRle, h1c]
  calc (S.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hnat
    _ = (2 * (R : ℝ) + 1) ^ 3 := by push_cast; rfl
    _ ≤ (5 * ctx.D.inp.t ^ (-chiPar)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
    _ = 125 * (ctx.D.inp.t ^ (-chiPar)) ^ (3 : ℕ) := by ring
    _ = 125 * ctx.D.inp.t ^ (-3 * chiPar) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 2; push_cast; ring

open Classical in
/-- Count of reversing steps (primary + extra) in `range n` whose pivot lies within `2 t^{-χ}` of `u ∈ Q`, given the spatial cap at `revCenters`. -/
lemma he5_nearby_rev_steps_card_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (n : ℕ) (u : {w // w ∈ ctx.D.inp.Q})
    (hsp : ∀ center ∈ ctx.D.inp.Q,
      ((richRun ctx a n ω).revCenters.filter fun w => (torusL1Dist L w.1 center : ℝ) ≤ 10 * ctx.D.inp.t ^ (-chiPar)).card ≤ ctx.D.inp.B0) :
    ((Finset.range n).filter fun m =>
      (richRun ctx a m ω).status = HeatStopStatus.active ∧
        match (richRun ctx a m ω).nextPivot with
        | none => False
        | some c => heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true ∧ (torusL1Dist L u.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)).card ≤
      ctx.D.inp.B0 := by
  classical
  have hrev_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → (richRun ctx a m₁ ω).revCenters ⊆ (richRun ctx a m₂ ω).revCenters := by
    intro m₁ m₂ hle; induction m₂, hle using Nat.le_induction with
    | base => exact Subset.rfl
    | succ m _ ih =>
      refine ih.trans ?_; dsimp only [richRun]; split_ifs with ha
      · cases hnp : (richRun ctx a m ω).nextPivot with
        | none => exact Subset.rfl
        | some c =>
          dsimp only [richStepWith]; set rMid := richStepMid ctx (richRun ctx a m ω) c (ω c)
          have hr : (richRun ctx a m ω).revCenters ⊆ rMid.revCenters := by
            change (richRun ctx a m ω).revCenters ⊆
              (if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then insert c (richRun ctx a m ω).revCenters
                else (richRun ctx a m ω).revCenters)
            split_ifs
            · exact Finset.subset_insert _ _
            · exact Subset.rfl
          split_ifs
          · exact hr
          · exact hr
          · cases popUnreadQueue ctx rMid.readSet rMid.queue with
            | some q => exact hr
            | none => rw [(advanceLevels_basic ctx a _ _).2.2.2.1]; exact hr
      · exact Subset.rfl
  let S := (Finset.range n).filter fun m =>
    (richRun ctx a m ω).status = .active ∧
      match (richRun ctx a m ω).nextPivot with
      | none => False
      | some c => heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true ∧ (torusL1Dist L u.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)
  let pivCoord : ℕ → Option {w // w ∈ ctx.D.extCoords} := fun m => (richRun ctx a m ω).nextPivot
  have hinj : Set.InjOn pivCoord (S : Set ℕ) := fun m₁ h1 m₂ h2 heq => by
    by_contra hne
    have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m₁ ω).2.1 h1'.1).2
    obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m₂ ω).2.1 h2'.1).2
    have hceq : c₁ = c₂ := Option.some.inj (hc₁.symm.trans (heq.trans hc₂))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact richRun_pivots_ne_of_lt ctx a ω hlt h1'.1 hc₁ hc₂ hceq
    · exact richRun_pivots_ne_of_lt ctx a ω hgt h2'.1 hc₂ hc₁ hceq.symm
  let B_rev := (richRun ctx a n ω).revCenters.filter fun w => (torusL1Dist L w.1 u.1 : ℝ) ≤ 10 * ctx.D.inp.t ^ (-chiPar)
  have hsub : S.image pivCoord ⊆ B_rev.image some := fun o ho => by
    rcases Finset.mem_image.mp ho with ⟨m, hm, rfl⟩
    have hm' := Finset.mem_filter.mp hm
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hm'.2.1).2
    have hcond := hm'.2.2; rw [hc] at hcond
    have hc_in_succ : c ∈ (richRun ctx a (m + 1) ω).revCenters := by
      dsimp only [richRun]; rw [ite_eq_left hm'.2.1, hc]
      dsimp only [richStepWith]; set rMid := richStepMid ctx (richRun ctx a m ω) c (ω c)
      have hcm : c ∈ rMid.revCenters := by
        change c ∈ if heatIsReversal _ _ then insert c _ else _; rw [ite_eq_left hcond.1]; exact Finset.mem_insert_self _ _
      split_ifs
      · exact hcm
      · exact hcm
      · cases popUnreadQueue ctx rMid.readSet rMid.queue with
        | some q => exact hcm
        | none => rw [(advanceLevels_basic ctx a _ _).2.2.2.1]; exact hcm
    have hc_in_n : c ∈ (richRun ctx a n ω).revCenters := hrev_mono (Finset.mem_range.mp hm'.1) hc_in_succ
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc_in_n, ?_⟩, hc.symm⟩
    rw [torusL1Dist_comm]; linarith only [hcond.2, Real.rpow_pos_of_pos ctx.D.inp.ht_pos (-chiPar)]
  calc S.card = (S.image pivCoord).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (B_rev.image some).card := Finset.card_le_card hsub
    _ ≤ B_rev.card := Finset.card_image_le
    _ ≤ ctx.D.inp.B0 := hsp u.1 u.2

/-- Shared single-step prestate pointwise bounds at any active step `m` with `nextPivot = some c`. -/
lemma he5_step_pointwise (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {m : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c) :
    let r := richRun ctx a m ω
    let st := projBranchState ctx r
    let Uc := heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))
    (∑ s : Bool, ctx.P_ext.margin c s * (if heatIsReversal (ctx.D.inp.b_ext c.1) s then (1 : ℝ) else 0) ≤
      ctx.D.inp.t / ctx.D.inp.lam ^ 2) ∧
    (∀ s : Bool, ‖st.stepCoeff c s‖ ≤ heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t) ∧
    (∀ s : Bool, heatIsReversal (ctx.D.inp.b_ext c.1) s = false → ‖st.stepCoeff c s‖ ≤ heCpt ctx.D.C_in) ∧
    (‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * st.stepCoeff c s‖ ≤
      heC1 ctx.D.C_in * Real.sqrt ctx.D.inp.t * (‖Uc‖ + ctx.D.inp.t)) ∧
    (∀ u : {w // w ∈ ctx.D.inp.Q}, u.1 ∈ heatNearSet ctx.D.inp →
      (1 + (torusL1Dist L u.1 c.1 : ℝ)) ^ betaPar * ‖r.liveRow ctx u (extInQ ctx.D c)‖ ≤
        2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) ∧
    (∀ u : {w // w ∈ ctx.D.inp.Q}, u.1 ∈ heatNearSet ctx.D.inp →
      ‖r.liveRow ctx u (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) ∧
    (lpNorm2 (fun j => r.hCur ctx (extInQ ctx.D c) j) ≤ heCw ctx.D.c_D ctx.D.inp.A_bound) ∧
    (lpNorm4 (fun j => r.hCur ctx (extInQ ctx.D c) j) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)) ∧
    (Real.sqrt (∑ u : {w // w ∈ ctx.D.inp.Q}, ‖r.hCur ctx u (extInQ ctx.D c)‖ ^ 4) ≤
      (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt (ctx.D.inp.t ^ (1 + deltaPar))) ∧
    (∀ u : {w // w ∈ ctx.D.inp.Q}, u.1 ∈ ctx.D.inp.A0 → u.1 ∉ heatNearSet ctx.D.inp →
      ‖r.liveRow ctx u (extInQ ctx.D c)‖ ≤ Real.sqrt ctx.D.inp.t * ctx.D.inp.t ^ (500 : ℕ)) := by
  intro r st Uc
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hr := richRun_invariant ctx a m ω
  have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
  have hy := hr.y_props ctx
  have hGT := (hr.hinv hnd).2.2
  have hcnot : c ∉ r.readSet := ((richRun_basic ctx a m ω).1 c hc).2
  have hcnotT : c.1 ∉ r.T_ext := fun hT => by rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩; exact hcnot (Subtype.ext hweq.symm ▸ hw)
  have hcA : c.1 ∈ ctx.D.inp.A0 \ r.T_ext := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).1, hcnotT⟩
  have hGcc_eq : st.G_cur (extInQ ctx.D c) (extInQ ctx.D c) = r.G_full (extInQ ctx.D c) (extInQ ctx.D c) := by
    simp [st, projBranchState, maskActive, extInQ, hcA]
  have hGcc_le : ‖r.G_full (extInQ ctx.D c) (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound := by
    simpa [torusL1Dist_self] using hr.hP1 (Or.inl hact) (extInQ ctx.D c) (extInQ ctx.D c)
      (Finset.mem_sdiff.mp c.2).1 (Finset.mem_sdiff.mp c.2).1
  have hmom := (heat_prestate_coeff_moments ctx.D.hcD_pos ctx.D.hCin_ge1 hA).2.2.2.2.2.2
    ht0 ctx.ht_ok.2.2.1 ctx.D.hlam_pos ctx.ht_ok.2.1 ctx.D.inp.ht_le_lam
    ctx.D.inp.htf_nn ctx.D.inp.htf_le_sq (ctx.D.hb_ext c.1 c.2)
    (ctx.D.hr_ext c.1 c.2).1 (ctx.D.hr_ext c.1 c.2).2.1 hGcc_le
  have hcs_eq : ∀ s, st.stepCoeff c s =
      heatCoeff ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1)
        (r.G_full (extInQ ctx.D c) (extInQ ctx.D c)) := fun s => by unfold HeatBranchState.stepCoeff; rw [hGcc_eq]
  have hsym_h : ∀ j : {w // w ∈ ctx.D.inp.Q}, r.hCur ctx (extInQ ctx.D c) j = r.hCur ctx j (extInQ ctx.D c) := fun j => by
    simp only [RichHeatState.hCur, maskActive, Matrix.smul_apply, smul_eq_mul, and_comm]
    split_ifs
    · have h1 : r.G_full (extInQ ctx.D c) j = r.G_full j (extInQ ctx.D c) :=
        congrFun (congrFun hGT j) (extInQ ctx.D c)
      exact congrArg (HMul.hMul _) h1
    · rfl
  have hcol4 := hr.col_l4_le ctx hact c
  refine ⟨?_, fun s => by rw [hcs_eq s]; exact (hmom.2.2.1 s).2.2,
    fun s hnr => by rw [hcs_eq s]; exact (hmom.2.2.2.1 s hnr).2,
    ?_, fun u huK => ?_, fun u huK => ?_, ?_, ?_, hcol4, fun u huA huK => ?_⟩
  · change ∑ s : Bool, heatProb (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s * _ ≤ _
    exact hmom.2.2.2.2.1
  · have h1 := hmom.2.2.2.2.2.1
    have heq : (∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * st.stepCoeff c s) =
        ∑ s : Bool, (heatProb (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s : ℂ) *
          heatCoeff ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1)
            (r.G_full (extInQ ctx.D c) (extInQ ctx.D c)) :=
      Finset.sum_congr rfl fun s _ => by rw [hcs_eq s]; rfl
    rw [heq]; exact h1
  · have h1 := hr.hP1 (Or.inl hact) u (extInQ ctx.D c) huK (Finset.mem_sdiff.mp c.2).1
    simp only [RichHeatState.liveRow, extInQ, hcA, ↓reduceIte, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc (1 + (torusL1Dist L u.1 c.1 : ℝ)) ^ betaPar * (Real.sqrt ctx.D.inp.t * ‖r.G_full u (extInQ ctx.D c)‖)
        = ((1 + (torusL1Dist L u.1 c.1 : ℝ)) ^ betaPar * ‖r.G_full u (extInQ ctx.D c)‖) * Real.sqrt ctx.D.inp.t := by ring
      _ ≤ (2 * ctx.D.inp.A_bound) * Real.sqrt ctx.D.inp.t := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  · have h1 : (1 + (torusL1Dist L u.1 c.1 : ℝ)) ^ betaPar * ‖r.G_full u (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound :=
      hr.hP1 (Or.inl hact) u (extInQ ctx.D c) huK (Finset.mem_sdiff.mp c.2).1
    have hw1 : (1 : ℝ) ≤ (1 + (torusL1Dist L u.1 c.1 : ℝ)) ^ betaPar :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (torusL1Dist L u.1 c.1)]) (by unfold betaPar; norm_num)
    have hG : ‖r.G_full u (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound :=
      calc ‖r.G_full u (extInQ ctx.D c)‖ = 1 * ‖r.G_full u (extInQ ctx.D c)‖ := (one_mul _).symm
        _ ≤ (1 + (torusL1Dist L u.1 c.1 : ℝ)) ^ betaPar * ‖r.G_full u (extInQ ctx.D c)‖ :=
          mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
        _ ≤ 2 * ctx.D.inp.A_bound := h1
    simp only [RichHeatState.liveRow, extInQ, hcA, ↓reduceIte, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt ctx.D.inp.t * ‖r.G_full u (extInQ ctx.D c)‖ = ‖r.G_full u (extInQ ctx.D c)‖ * Real.sqrt ctx.D.inp.t := mul_comm _ _
      _ ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t := mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _)
  · exact (heat_ward_col_norm_le ctx.D r.T_ext r.yCur r.E_cur r.G_full
      hy.2.1 (fun w hw => (hy.2.2 w hw).1) (hr.hinv hnd).1 (hr.hinv hnd).2.1 (c := extInQ ctx.D c) hcA hGcc_le).2
  · have h1 : lpNorm4 (fun j => r.hCur ctx (extInQ ctx.D c) j) = Real.sqrt (Real.sqrt (∑ u : {w // w ∈ ctx.D.inp.Q}, ‖r.hCur ctx u (extInQ ctx.D c)‖ ^ 4)) := by
      unfold lpNorm4; congr 2; exact Finset.sum_congr rfl fun j _ => congrArg (fun z => ‖z‖ ^ 4) (hsym_h j)
    rw [h1]
    refine (Real.sqrt_le_sqrt hcol4).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hA]), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Real.rpow_nonneg ht0.le _)]
    unfold HeatExecCtx.H_val; norm_num
  · have hu_notT : u.1 ∉ r.T_ext := fun hT => huK (Finset.mem_sdiff.mp (hr.hT_sub hT)).1
    have hfar := cutBox_far_entry_decay ctx.D ctx.ht_ok r.T_ext hr.hT_sub hr.hT_card r.yCur r.E_cur r.G_full
      hy.2.1 (fun w hw => (hy.2.2 w hw).1) (hr.hinv hnd).1 (hr.hinv hnd).2.1
      (i := u) (c := extInQ ctx.D c) (Finset.mem_sdiff.mpr ⟨huA, hu_notT⟩) huK hcA (hr.hpiv_loc hact c hc).1
    simp only [RichHeatState.liveRow, extInQ, hcA, ↓reduceIte, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hfar (Real.sqrt_nonneg _)

/-- Exact 6-term vector split for truncated step observables (`rawPair`, `rawRow2/4`, `rawScore`). -/
lemma he5_six_term_split {V : Type*} [AddCommGroup V]
    (isAct isExt isOmit isRev : ℕ → Bool)
    (X R E_X E_R E_Omit : ℕ → V)
    (hact_zero : ∀ m, isAct m = false → X m = 0 ∧ R m = 0 ∧ E_R m = 0)
    (hext_zero : ∀ m, isExt m = true → R m = 0 ∧ E_R m = 0)
    (hprim_eq : ∀ m, isAct m = true → isExt m = false →
      R m = (if isOmit m = false then X m else 0) ∧ E_X m = E_R m + E_Omit m)
    (homit_rev : ∀ m, isOmit m = true → isRev m = true)
    (S : Finset ℕ) :
    ∑ m ∈ S, X m =
      (∑ m ∈ S, (R m - E_R m)) +
      (∑ m ∈ S.filter (fun m => isAct m = true ∧ isExt m = false), E_X m) -
      (∑ m ∈ S.filter (fun m => isAct m = true ∧ isExt m = false), E_Omit m) +
      (∑ m ∈ S.filter (fun m => isAct m = true ∧ isOmit m = true), X m) +
      (∑ m ∈ S.filter (fun m => isAct m = true ∧ isExt m = true ∧ isOmit m = false ∧ isRev m = true), X m) +
      (∑ m ∈ S.filter (fun m => isAct m = true ∧ isExt m = true ∧ isRev m = false), X m) := by
  classical
  have hfilter_eq : ∀ (P : ℕ → Prop) [DecidablePred P] (f : ℕ → V),
      ∑ m ∈ S.filter P, f m = ∑ m ∈ S, if P m then f m else 0 := fun P _ f => Finset.sum_filter _ _
  rw [hfilter_eq, hfilter_eq, hfilter_eq, hfilter_eq, hfilter_eq]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  cases ha : isAct m with
  | false =>
    obtain ⟨hX, hR, hER⟩ := hact_zero m ha
    simp [hX, hR, hER]
  | true =>
    cases he : isExt m with
    | false =>
      obtain ⟨hR, hEX⟩ := hprim_eq m ha he
      cases ho : isOmit m with
      | false =>
        simp only [↓reduceIte, Bool.false_eq_true, and_self, and_false, false_and, add_zero]
        rw [hR, ite_eq_left ho, hEX]; abel
      | true =>
        simp only [↓reduceIte, Bool.false_eq_true, and_self, and_false, false_and, add_zero]
        rw [hR, ite_eq_right (by simp [ho]), hEX]; abel
    | true =>
      obtain ⟨hR, hER⟩ := hext_zero m he
      cases ho : isOmit m with
      | true =>
        have hr := homit_rev m ho
        simp [hr, hR, hER]
      | false =>
        cases isRev m with
        | true => simp [hR, hER]
        | false => simp [hR, hER]

end DeterministicNoNumFail

end

end Anderson3D.HeatExec
