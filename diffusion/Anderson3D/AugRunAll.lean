import Anderson3D.AugRunRows
import Anderson3D.DensHor
import Anderson3D.AugRunResetRun

/-!
# One choice of constants with all rows of the finished proof and (R2), (R8), (R9)

`exists_allRows`: there are constants `c`, chosen before the disorder, the horizon and the volume, such that at every
horizon the rows of the finished proof hold, the three properties `FinR2`, `FinR8`, `FinR9` of `AugSweepIface`
hold with constants depending on `c` only, and the exceptional event of a first trial has the bounds of `ViolRows`.

All conditions on the constants, imposed together (`K1` to `K9` are in the proof of `exists_violRows`):

* K1. `k.CH = 1`, `k.Cin = 2 stage0Csp`, `C_pre = cPre4 a b 1 (2 stage0Csp)`.
* K2. `k.q = q` with `max(q₀, q₁, 7/8) ≤ q < 1`: `q₀` from `exists_consts4`, `q₁ < 1` free.
* K3. `k.C_e` from `energyThm q`, `C_L` from the stage records, `k.κ = 1`.
* K4. `k.R₀ = CrB + 1`, `k.R = CrB + 2`, `k.η = etaB a b`.
* K5. `Cx k.C₀ k.Kr k.C_D ≤ k.Cθ`, with `Cx` from `energyThm`.
* K6. `λ` below the thresholds of: the stage records, the energies, the entering caps, and the free `ℓ`.
* K7. all clocks below the thresholds of: the records, the Green entries, `FinR2`, the entering caps, the alarm.
* K8. all clocks satisfy the conditions of the energies and the free condition `Ex`.
* K9. `σ ≤ τ`, `τ > 0` free.
* `FinR8` (`finR8`) and `FinR9` (`finR9`) hold for every `k`; they add no condition.

The free data `q₁`, `τ`, `ℓ`, `Ex` are chosen before `c`; `ℓ` and `Ex` are functions of `q`, `C₀`, `Kr`, `C_D`, `Cθ`.
`Hz c.k` is the type of horizons for `c`: it carries the disorder, the volume and the length of the run.
`exists_late_stage`: for every small disorder there are arbitrarily long horizons with late stages, so the statements
over `z : Hz c.k` and the late stages of `FinR9` are not empty.
-/

namespace Anderson3D.AugSweep

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.GapAReset2
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open AndersonTools

noncomputable section

/-- **One choice of constants for everything.** -/
theorem exists_allRows {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {q₁ τ : ℝ} (hq₁ : q₁ < 1) (hτ : 0 < τ)
    (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (hℓ : ∀ q x y z w, 0 < ℓ q x y z w)
    (hEx : ∀ q x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex q x y z w t) :
    ∃ c : Consts4 ha hab hb, q₁ ≤ c.k.q ∧ c.k.Cin = 2 * stage0Csp ∧ c.C_pre = cPre4 a b 1 (2 * stage0Csp) ∧
      (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
        ∀ s, Ex c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) ∧
      ViolRows c ∧ FinR2 c.k ∧ FinR8 c.k ∧ FinR9 c.k := by
  obtain ⟨c, h1, h2, h3, h4, V⟩ := exists_violRows ha hab hb hq₁ hτ ℓ Ex hℓ hEx
  exact ⟨c, h1, h2, h3, h4, V, V.r2, V.r8, finR9 c.k⟩

/-- **Late stages exist**, for every choice of constants and every small disorder, in arbitrarily long horizons. -/
theorem exists_late_stage {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (k : Consts3 ha hab hb) (kf : Factor) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ M : ℕ, ∃ z : Hz k, z.σ = σ ∧ M ≤ z.H.m ∧
      n₀ + 1 ≤ z.H.m ∧ ∀ n, n₀ ≤ n → z.H.clock n ^ Freedman.aPar < z.H.lam := by
  obtain ⟨σ₁, h1, h2⟩ := exists_horizons k one_pos kf
  refine ⟨σ₁, h1, fun σ h3 h4 => ?_⟩
  obtain ⟨zs, g1, -, -, -, -, g2, -⟩ := h2 σ h3 h4
  have hq0 : 0 < k.q := by linarith [k.hq_lo]
  have hlim : Tendsto (fun n : ℕ => (k.q ^ n) ^ Freedman.aPar) atTop (𝓝 0) := by
    have h5 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le k.hq_lt1).rpow_const (p := Freedman.aPar)
      (Or.inr (by unfold Freedman.aPar; norm_num))
    rwa [Real.zero_rpow (by unfold Freedman.aPar; norm_num)] at h5
  obtain ⟨n₀, h6, h7⟩ := ((hlim.eventually_lt_const h3).and (eventually_ge_atTop 1)).exists
  refine ⟨n₀, h7, fun M => ?_⟩
  obtain ⟨m, h8⟩ := (g2.eventually_ge_atTop (max M (n₀ + 1))).exists
  have hl : Late (zs m) n₀ := late_of_pow h7 (by rw [g1 m]; exact h6)
  exact ⟨zs m, g1 m, (le_max_left _ _).trans h8, (le_max_right _ _).trans h8, fun n hn => (hl.mono hn).lt_lam⟩

end

end Anderson3D.AugSweep
