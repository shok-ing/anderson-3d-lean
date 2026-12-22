import Anderson3D.BdryStepRun
import Anderson3D.DensHor

/-!
# Step approximants of Green entries, part 3: along an actual sequence of horizons

**`exists_end_step`** : all constants are chosen before the disorder. For every small `σ` there is one sequence of
horizons with depth to infinity such that the mask bounds hold at every horizon, and for every path length `l ≥ 1`
there is a stage `j₀`, the same for all horizons, from which on every masked entry of the endpoint is within `C ρ^j`
of a step function with at most `exp (K (1 + j)^3)` cuts, for all sites outside the masks of `l`. So the conditions on
the horizon used in `pair_freezing` and `finEnt_step` hold together.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.Buf0 Anderson3D.GapC
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open AndersonTools

noncomputable section

variable {a b : ℝ}

lemma clock_le_q_pow {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} (z : Hz k) (n : ℕ) :
    z.H.clock n ≤ k.q ^ n := by
  have hq : 0 < k.q := by linarith [k.hq_lo]
  have h0 : Replay.lambdaSq z.P.σ z.P.q z.H.m ≤ 1 := by
    have h := z.H.clock_le_one 0
    unfold HorizonConfig.clock Replay.clockM at h
    simpa using h
  exact (mul_le_mul_of_nonneg_right h0 (pow_pos hq n).le).trans_eq (one_mul _)

/-- From one stage on, uniformly in the horizon, the stages are late and the clocks are below a given bound. -/
lemma exists_late {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (k : Consts3 ha hab hb) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) : ∃ j₀ : ℕ, ∀ z : Hz k, z.σ = σ → ∀ j, j₀ ≤ j → Late z j ∧ z.H.clock j ≤ τ := by
  have hq : 0 < k.q := by linarith [k.hq_lo]
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le k.hq_lt1
  have h2 : Tendsto (fun n : ℕ => (k.q ^ n) ^ Freedman.aPar) atTop (𝓝 0) := by
    have h := h1.rpow_const (p := Freedman.aPar) (Or.inr Freedman.aPar_pos.le)
    rwa [Real.zero_rpow Freedman.aPar_pos.ne'] at h
  obtain ⟨n₀, h3⟩ := eventually_atTop.1 ((h1.eventually_le_const hτ).and ((h2.eventually_lt_const hσ).and
    (eventually_ge_atTop 1)))
  exact ⟨n₀, fun z hz j hj => ⟨late_of_pow (h3 j hj).2.2 (by rw [hz]; exact (h3 j hj).2.1),
    (clock_le_q_pow z j).trans (h3 j hj).1⟩⟩

/-- **Step approximants of the endpoint entries along a sequence of horizons.** -/
theorem exists_end_step (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (kf : Factor) :
    ∃ (c : Consts4 ha hab hb) (R : Rows c.k) (co cc C_V C_Y c_Y ζ θ C ρ σ₁ : ℝ), 0 ≤ C_V ∧ 0 ≤ C_Y ∧
      0 < c_Y ∧ 0 < ζ ∧ 0 < θ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∃ (zs : ℕ → Hz c.k) (K : ℝ),
        (∀ m, (zs m).σ = σ) ∧
        (∀ m, ((zs m).H.clock (zs m).H.m) ^ (-20 : ℝ) ≤ ((zs m).H.L : ℝ)) ∧
        (∀ m, ((zs m).H.L : ℝ) ≤ 4 * ((zs m).H.clock (zs m).H.m) ^ (-20 : ℝ)) ∧
        Tendsto (fun m => (zs m).H.m) atTop atTop ∧
        Tendsto (fun m => (zs m).H.clock (zs m).H.m) atTop (𝓝 0) ∧
        (∀ m, MaskBounds (R.inp (zs m)) (R.geo (zs m)) co cc C_V C_Y c_Y ζ θ) ∧
        ∀ l : ℕ, 1 ≤ l → ∃ j₀ : ℕ, ∀ m j, j₀ ≤ j → j < (zs m).H.m → ∀ (ω : (zs m).Om) (x y : Torus3D (zs m).H.L),
          x ∉ maskV (zs m).P (zs m).H (coreOfRun _ (R.geo (zs m))) co cc l (fullOmegaFlips ω) ∪
            maskY (zs m).P (zs m).H (coreOfRun _ (R.geo (zs m))) co cc l ω →
          y ∉ maskV (zs m).P (zs m).H (coreOfRun _ (R.geo (zs m))) co cc l (fullOmegaFlips ω) ∪
            maskY (zs m).P (zs m).H (coreOfRun _ (R.geo (zs m))) co cc l ω →
          ∃ (S : Finset ℝ) (g : ℝ → ℂ), (S.card : ℝ) ≤ Real.exp (K * (1 + (j : ℝ)) ^ 3) ∧
            (∀ E E', Replay.sameCell S E E' → g E = g E') ∧
            ∀ E ∈ Ioo (zs m).P.u (zs m).P.v,
              E ∉ (repairedFinalCuts (zs m).P (zs m).H (zs m).S0 (R.inp (zs m)) ω : Set ℝ) → E ∉ S →
              ‖finEnt R (zs m) ω E x y - g E‖ ≤ C * ρ ^ j := by
  obtain ⟨c, R, hR⟩ := exists_rowsGreen ha hab hb
  obtain ⟨t₀, C_V, C_Y, c_Y, ζ, θ, g1, g2, g3, g4, g5, g6, hM⟩ := exists_maskBounds ha hab hb R.fam
  obtain ⟨σ₁, hσ₁, hz⟩ := Dens.exists_horizons c.k g1 kf
  refine ⟨c, R, R.fam.c_ord_cut, R.fam.c_clr_cut, C_V, C_Y, c_Y, ζ, θ, endC c.k, sumRho c.k, σ₁, g2, g3, g4, g5, g6,
    sumRho_pos c.k, sumRho_lt_one c.k, hσ₁, fun σ hσ0 hσ => ?_⟩
  obtain ⟨zs, e1, e2, e3, e4, e5, e6, e7⟩ := hz σ hσ0 hσ
  have hMz : ∀ m, MaskBounds (R.inp (zs m)) (R.geo (zs m)) R.fam.c_ord_cut R.fam.c_clr_cut C_V C_Y c_Y ζ θ :=
    fun m => hM (zs m).σ (zs m).hσ0 (zs m).hσ_lt (zs m).H (zs m).ht0 (e2 m) (e5 m)
  refine ⟨zs, cellC c.k * (1 + |Real.log (σ ^ 2)| + |Real.log c.k.q|) ^ 3, e1, e4, e5, e6, e7, hMz, fun l hl => ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have p1 : 0 < thOrd R.fam.c_ord_cut l := Real.rpow_pos_of_pos (div_pos R.fam.hcord_pos hl0) _
  have p2 : 0 < thClr R.fam.c_clr_cut l := Real.rpow_pos_of_pos (div_pos R.fam.hcclr_pos hl0) _
  obtain ⟨j₀, hj₀⟩ := exists_late c.k hσ0 (lt_min p1 p2)
  refine ⟨j₀, fun m j hj hjm ω x y hx hy => ?_⟩
  obtain ⟨S, g, s1, s2, s3⟩ := finEnt_step R (zs m) (hR (zs m)) (e3 m) (hMz m) ω hjm (hj₀ (zs m) (e1 m) j hj).1
    (fun i hi _ => ⟨((hj₀ (zs m) (e1 m) i (hj.trans hi.le)).2).trans (min_le_left _ _),
      ((hj₀ (zs m) (e1 m) i (hj.trans hi.le)).2).trans (min_le_right _ _)⟩) hx hy
  refine ⟨S, g, s1.trans (Real.exp_le_exp.2 ?_), s2, s3⟩
  rw [e1 m]
  refine cellC_pow σ hσ0 j ?_
  have h1 := sigma_sq_le_lambdaSq (zs m)
  have h0 : σ ^ 2 = (zs m).σ ^ 2 := by rw [e1 m]
  rw [h0]
  have hq : 0 < c.k.q := by linarith [c.k.hq_lo]
  exact (mul_le_mul_of_nonneg_right h1 (pow_pos hq (j + 1)).le).trans ((zs m).H.clock_le_one (j + 1))

end

end Anderson3D.Bdry
