import Anderson3D.DensSeq
import Anderson3D.DensStageFreeze

/-!
# Site densities: an actual sequence of horizons

* `mkHz` : the horizon with `M` stages and a torus of side `sideOf t`, `t` the final clock.
* `exists_prec` : `PrecSmall` holds as soon as the first clock is below a constant of `k`.
* `exists_horizons` : for every small `σ` one sequence of horizons satisfies all smallness conditions together,
  for any given bound of the first clock.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.Stage0Discharge
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

lemma sideOf_ge_rpow (t : ℝ) : t ^ (-20 : ℝ) ≤ (sideOf t : ℝ) := by
  have h1 : t ^ (-20 : ℝ) ≤ (Nat.ceil (t ^ (-20 : ℝ)) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (t ^ (-20 : ℝ)) : ℝ) ≤ (max 4 (Nat.ceil (t ^ (-20 : ℝ))) : ℕ) := by
    exact_mod_cast le_max_right 4 _
  have h3 : (0 : ℝ) ≤ (max 4 (Nat.ceil (t ^ (-20 : ℝ))) : ℕ) := Nat.cast_nonneg _
  unfold sideOf; rw [Nat.cast_mul]; push_cast at *; linarith

lemma sideOf_le_rpow {t : ℝ} (ht : 0 < t) (h34 : t ≤ 3 / 4) : (sideOf t : ℝ) ≤ 4 * t ^ (-20 : ℝ) := by
  have h4 : (4 : ℝ) ≤ t ^ (-20 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos ht h34 (by norm_num : (-20 : ℝ) ≤ 0)
    refine le_trans ?_ h1
    rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  have h2 : (Nat.ceil (t ^ (-20 : ℝ)) : ℝ) ≤ 2 * t ^ (-20 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t ^ (-20 : ℝ))]
  have h3 : (max 4 (Nat.ceil (t ^ (-20 : ℝ))) : ℝ) ≤ 2 * t ^ (-20 : ℝ) := max_le (by linarith) h2
  unfold sideOf; push_cast; linarith

variable (k) in
/-- **The horizon with `M` stages** at the disorder `σ`. -/
def mkHz (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min k.σ_exec (stage0SigmaThresh a b)) (h4 : 4 * σ ^ 2 ≤ 1)
    (h0 : 4 * σ ^ 2 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) (M : ℕ) (hM : 0 < M)
    (hq : k.q ^ M ≤ min (3 / 4) (σ ^ 2)) (kf : Factor) : Hz k where
  σ := σ
  hσ0 := hσ0
  hσ_lt := hσ_lt
  H := mkStage0HorizonConfig (bandP ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) k.σ_exec σ hσ0 hσ_lt) h4 M hM hq
    (sideOf (Replay.clockM σ k.q M M)) (sideOf_ge_rpow _) kf
  ht0 := by
    refine le_trans ?_ h0
    have hqm : k.q ^ M ≤ 3 / 4 := hq.trans (min_le_left _ _)
    change Replay.lambdaSq σ k.q M * k.q ^ 0 ≤ 4 * σ ^ 2
    unfold Replay.lambdaSq; rw [pow_zero, mul_one, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg σ]

lemma mkHz_clock0 (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min k.σ_exec (stage0SigmaThresh a b)) (h4 : 4 * σ ^ 2 ≤ 1)
    (h0 : 4 * σ ^ 2 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))) (M : ℕ) (hM : 0 < M)
    (hq : k.q ^ M ≤ min (3 / 4) (σ ^ 2)) (kf : Factor) :
    (mkHz k σ hσ0 hσ_lt h4 h0 M hM hq kf).H.clock 0 ≤ 4 * σ ^ 2 := by
  have hqm : k.q ^ M ≤ 3 / 4 := hq.trans (min_le_left _ _)
  change Replay.lambdaSq σ k.q M * k.q ^ 0 ≤ 4 * σ ^ 2
  unfold Replay.lambdaSq; rw [pow_zero, mul_one, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg σ]

variable (k) in
/-- `PrecSmall` below a constant of `k`. -/
theorem exists_prec : ∃ p : ℝ, 0 < p ∧ ∀ z : Hz k, z.H.clock 0 ≤ p → PrecSmall z.P z.H := by
  set c : ℝ := stage0mR (bandDelta (bandU a b) (bandV a b)) / 2 with hc
  set c' : ℝ := stage0mR (bandDelta (bandU a b) (bandV a b)) / (8 * stage0MR ^ 2) with hc'
  have hm : 0 < stage0mR (bandDelta (bandU a b) (bandV a b)) := by
    have h := bandUV_spec ha hab hb
    exact stage0mR_pos (bandDelta_pos h.1 h.2.2.2.1)
  have hc0 : 0 < c := by positivity
  have hc0' : 0 < c' := by have : 0 < stage0MR := by unfold stage0MR; norm_num
                           positivity
  refine ⟨min 1 (min (c / 2) (c ^ 2 * c' / 4)), by positivity, fun z hz => ?_⟩
  have h0 := z.H.clock_pos 0
  have h1 : z.H.clock 0 ^ (5000 : ℕ) ≤ z.H.clock 0 :=
    pow_le_of_le_one h0.le (hz.trans (min_le_left _ _)) (by norm_num)
  have h2 := hz.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 := hz.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_⟩
  · change 2 * z.H.clock 0 ^ (5000 : ℕ) ≤ c; linarith
  · change 4 * z.H.clock 0 ^ (5000 : ℕ) ≤ c ^ 2 * c'; linarith

lemma clockM_tendsto (σ : ℝ) : Tendsto (fun M : ℕ => Replay.clockM σ k.q M M) atTop (𝓝 0) := by
  have hq0 : 0 < k.q := by linarith [k.hq_lo]
  have h1 : Tendsto (fun M : ℕ => k.q ^ M) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le k.hq_lt1
  have h2 : Tendsto (fun M : ℕ => 1 - k.q ^ M) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub h1
  have h3 : Tendsto (fun M : ℕ => Replay.lambdaSq σ k.q M) atTop (𝓝 (σ ^ 2)) := by
    unfold Replay.lambdaSq
    have h4 := (tendsto_const_nhds (x := σ ^ 2)).div h2 one_ne_zero
    rw [div_one] at h4; exact h4
  simpa [Replay.clockM] using h3.mul h1

variable (k) in
/-- **An actual sequence of horizons** which satisfies all conditions of `Dens` and `Bdry` together. -/
theorem exists_horizons {t₁ : ℝ} (ht₁ : 0 < t₁) (kf : Factor) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∃ zs : ℕ → Hz k,
      (∀ m, (zs m).σ = σ) ∧ (∀ m, (zs m).H.clock 0 ≤ t₁) ∧ (∀ m, PrecSmall (zs m).P (zs m).H) ∧
      (∀ m, ((zs m).H.clock (zs m).H.m) ^ (-20 : ℝ) ≤ ((zs m).H.L : ℝ)) ∧
      (∀ m, ((zs m).H.L : ℝ) ≤ 4 * ((zs m).H.clock (zs m).H.m) ^ (-20 : ℝ)) ∧
      Tendsto (fun m => (zs m).H.m) atTop atTop ∧
      Tendsto (fun m => (zs m).H.clock (zs m).H.m) atTop (𝓝 0) := by
  have hq0 : 0 < k.q := by linarith [k.hq_lo]
  have h := bandUV_spec ha hab hb
  have hth : 0 < stage0TimeThresh (bandDelta (bandU a b) (bandV a b)) :=
    stage0TimeThresh_pos (bandDelta_pos h.1 h.2.2.2.1)
  obtain ⟨p, hp, hprec⟩ := exists_prec k
  set s : ℝ := min 1 (min t₁ (min p (stage0TimeThresh (bandDelta (bandU a b) (bandV a b))))) with hs
  have hs0 : 0 < s := lt_min one_pos (lt_min ht₁ (lt_min hp hth))
  refine ⟨min (min k.σ_exec (stage0SigmaThresh a b)) (Real.sqrt s / 2),
    lt_min (lt_min k.hσ_pos (stage0SigmaThresh_pos ha hab hb)) (by positivity), fun σ hσ0 hσ => ?_⟩
  have h4s : 4 * σ ^ 2 ≤ s := by
    have h1 : 2 * σ ≤ Real.sqrt s := by linarith [hσ.trans_le (min_le_right _ _)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [Real.sq_sqrt hs0.le] at h2; linarith
  have e1 : 4 * σ ^ 2 ≤ 1 := h4s.trans (min_le_left _ _)
  have e2 : 4 * σ ^ 2 ≤ t₁ := h4s.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : 4 * σ ^ 2 ≤ p := h4s.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e4 := h4s.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨m₀, hm₀⟩ := exists_horizon_threshold hq0 k.hq_lt1 hσ0
  have hm : ∀ m, 0 < m₀ + m ∧ k.q ^ (m₀ + m) ≤ min (3 / 4) (σ ^ 2) := fun m => hm₀ _ (Nat.le_add_right _ _)
  let zs : ℕ → Hz k := fun m => mkHz k σ hσ0 (hσ.trans_le (min_le_left _ _)) e1 e4 (m₀ + m) (hm m).1 (hm m).2 kf
  have hc : ∀ m, (zs m).H.clock 0 ≤ 4 * σ ^ 2 := fun m => mkHz_clock0 _ _ _ _ _ _ _ _ _
  refine ⟨zs, fun _ => rfl, fun m => (hc m).trans e2, fun m => hprec _ ((hc m).trans e3),
    fun m => (zs m).H.hL_ge_tm20, fun m => ?_, ?_, ?_⟩
  · refine sideOf_le_rpow ((zs m).H.clock_pos _) ?_
    have h1 : k.q ^ (m₀ + m) ≤ 3 / 4 := (hm m).2.trans (min_le_left _ _)
    have h2 : Replay.lambdaSq σ k.q (m₀ + m) ≤ 1 := by
      unfold Replay.lambdaSq; rw [div_le_one (by linarith)]; linarith
    change Replay.lambdaSq σ k.q (m₀ + m) * k.q ^ (m₀ + m) ≤ 3 / 4
    nlinarith [pow_pos hq0 (m₀ + m)]
  · exact tendsto_atTop_mono (fun m => Nat.le_add_left m m₀) tendsto_id
  · exact (clockM_tendsto (k := k) σ).comp ((tendsto_add_atTop_nat m₀).congr fun m => add_comm m m₀)

end

end Anderson3D.Dens
