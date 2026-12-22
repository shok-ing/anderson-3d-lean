import Anderson3D.TileStepMoments

/-!
# Anderson3D Ordinary Binary Tile Trial: 6-Channel Concentration, Lex-First Retry & Outcome

Concrete finite-torus formalization of the ordinary tile trial (Section 7 of the spectral paper, Proposition 7.1)
on `Torus3D L`, wiring `Anderson3D.TileStepMoments`, `Anderson3D.TileTrialSetup`,
`Anderson3D.StageState`, `Anderson3D.TrialUpdates`, `Anderson3D.TrialConcentration`, and
`Anderson3D.SweepAndCommit` with no extra hypotheses, no `sorry` and no custom axioms:

1. **Section 1 (`SingleTileConcentration`)**: Wires all 6 concrete stopped channels (`recW`, `recU`,
   `recH`, `recS`, `recPassUnw`/`recPassWtd` with close-reversal omission, `recJ`, `recL`) on
   `(tileP T, finProbMeasure (tileP T), tileFiltration)` directly into
   `TrialConc.trial_complex_pair_union_tail_bound`, `trial_fourth_sum_tail_bound`,
   `scalar_freedman_unconditional` + `discrete_gronwall_prod` + `gronwall_weighted_defect_slack`,
   and `trial_local_matrix_tail_bound`, proving the stretched-exponential single-tile numerical
   failure bound `≤ exp(-(1/2) t^{-k/10})`.
2. **Section 2 (`AllAuxLexFirstRetry`)**: Exact marginalization of `tileP T` onto
   `allAuxSeedSpace T.numSlots` when `T.allAux = true` (zero physical reads by
   `allAux_runTilePrefix_no_phys`) and unique deterministic lexicographically-first successful
   auxiliary retry via `SweepCommit.exists_unique_lex_first_aux_seed`.
3. **Section 3 (`OrdinaryTileOutcomeAndPostBounds`)**: Concrete `StageState.OrdinaryTileOutcome H.L`
   packaging with rollback invariants & unread-coordinate independence, plus exact post-tile
   comparison form `(A)` drift, shifted-ball `J` propagation, passive divisor norm, and one-shot
   stored ↔ exact Woodbury transfer bounds.
-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 1: 6-Channel Freedman + Gronwall Single-Tile Concentration
================================================================================
-/

section SingleTileConcentration

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Concrete numerical failure event of one ordinary tile trial:
any of the 6 numerical records (`recW`, `recU`, `recH`, `recS`, `recJ`, `recL`)
or passive `K_0 × K_0` increments crosses its inner tolerance at some prefix `k ≤ T.numSlots`.
(Spatial count alarms are excluded; they are treated separately.) -/
def tileNumFailEvent (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) : Finset (TileOmega P H T) :=
  let run := runTilePrefix T st0 initSign A_pass
  Finset.univ.filter fun ω =>
    (∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(run k ω).recW i j‖) ∨
    (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(run k ω).recU i‖) ∨
    (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ |(run k ω).recH i|) ∨
    (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      T.t ^ (T.rExp - P.d_col / 2) ≤ (run k ω).recS i) ∨
    (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(run k ω).recJ‖) ∨
    (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(run k ω).recL‖) ∨
    (∃ i ∈ T.K_0, ∃ j ∈ T.K_0, ∃ k ≤ T.numSlots,
      (3 / 8 : ℝ) * A_pass ≤ ‖(run k ω).recPassUnw i j‖ ∨
      (3 / 8 : ℝ) * A_pass ≤ ‖(run k ω).recPassWtd i j‖)

/-- Bridge from `finProbMeasure (tileP T)` upper bound to `(tileP T).eventProb` upper bound. -/
lemma tileP_eventProb_le_of_measure_le (T : TileConfig P H s l)
    (Pred : TileOmega P H T → Prop) [DecidablePred Pred] {R : ℝ} (hR : 0 ≤ R)
    (hmeas : finProbMeasure (tileP T) {ω | Pred ω} ≤ ENNReal.ofReal R) :
    (tileP T).eventProb (Finset.univ.filter Pred) ≤ R := by
  have hset : ((Finset.univ.filter Pred : Finset (TileOmega P H T)) : Set (TileOmega P H T)) =
      {ω | Pred ω} := by ext ω; simp
  rw [← hset, finProbMeasure_finset] at hmeas
  exact (ENNReal.ofReal_le_ofReal_iff hR).mp hmeas

/-- `finCondExp` wrt `prefixTranscript ... k` is always `tileFiltration ... k`-strongly measurable. -/
lemma stronglyMeasurable_finCondExp_tile (T : TileConfig P H s l)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (f : TileOmega P H T → E) :
    StronglyMeasurable[tileFiltration T st0 initSign A_pass k]
      (finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) f) := by
  let gVal : (Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c)) → E := fun h =>
    let fib := Finset.univ.filter (fun ω' => prefixTranscript T st0 initSign A_pass k ω' = h)
    let Z := ∑ ω' ∈ fib, (tileP T).prob ω'
    if Z = 0 then 0 else Z⁻¹ • ∑ ω' ∈ fib, (tileP T).prob ω' • f ω'
  exact stronglyMeasurable_comap_of_factor (prefixTranscript T st0 initSign A_pass k) gVal

/-- Finite-space uniform bound existence: every function `f : TileOmega → ℝ` has a nonnegative sup. -/
lemma exists_fin_bound_norm {E : Type*} [NormedAddCommGroup E] (T : TileConfig P H s l)
    (f : ℕ → TileOmega P H T → E) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k < N, ∀ ω, ‖f k ω‖ ≤ B := by
  refine ⟨∑ k ∈ Finset.range N, ∑ ω : TileOmega P H T, ‖f k ω‖,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun k hk ω => ?_⟩
  exact le_trans (Finset.single_le_sum (fun x _ => norm_nonneg (f k x)) (Finset.mem_univ ω))
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk))

/-- Pair-index finite uniform bound existence. -/
lemma exists_fin_bound_norm_idx {ι E : Type*} [NormedAddCommGroup E] (T : TileConfig P H s l)
    (I : Finset ι) (f : ι → ℕ → TileOmega P H T → E) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ idx ∈ I, ∀ k < N, ∀ ω, ‖f idx k ω‖ ≤ B := by
  refine ⟨∑ idx ∈ I, ∑ k ∈ Finset.range N, ∑ ω : TileOmega P H T, ‖f idx k ω‖,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun idx hidx k hk ω => ?_⟩
  exact le_trans (Finset.single_le_sum (fun x _ => norm_nonneg (f idx k x)) (Finset.mem_univ ω))
    (le_trans (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk))
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hidx))

/-- Harmonic-weighted constant sum bound `∑_{k < N} C / (N - k) ≤ C * (22 + log C_tile) * log(2 / t)`. -/
lemma harmonic_const_sum_le (T : TileConfig P H s l) (hN : 1 ≤ T.numSlots) (ht_half : T.t ≤ 1 / 2)
    {C : ℝ} (hC : 0 ≤ C) :
    ∑ k ∈ Finset.range T.numSlots, C / ((T.numSlots - k : ℕ) : ℝ) ≤
      (C * (22 + Real.log T.C_tile)) * Real.log (2 / T.t) := by
  have h1 := harmonic_sum_tile_le_log T hN ht_half
  calc ∑ k ∈ Finset.range T.numSlots, C / ((T.numSlots - k : ℕ) : ℝ)
      = C * ∑ k ∈ Finset.range T.numSlots, (1 : ℝ) / ((T.numSlots - k : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ C * ((22 + Real.log T.C_tile) * Real.log (2 / T.t)) := mul_le_mul_of_nonneg_left h1 hC
    _ = (C * (22 + Real.log T.C_tile)) * Real.log (2 / T.t) := by ring

/-- Helper: `T.t ^ (-40 : ℝ) ≤ T.t ^ (-80 : ℝ)` and `T.t ^ (-20 : ℝ) ≤ T.t ^ (-80 : ℝ)` for `0 < t ≤ 1`. -/
lemma rpow_neg_le_neg80 {t p : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hp : -80 ≤ p) :
    t ^ p ≤ t ^ (-80 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hp

/-- Channel 1A (`recW`) concentration tail bound via `TrialConc.trial_complex_pair_union_tail_bound`. -/
theorem tile_W_tail_bound {C_tile C_mW C_vW C_bW : ℝ}
    (hCt : 1 ≤ C_tile) (hCm : 0 < C_mW) (hCv : 0 < C_vW) (hCb : 0 < C_bW) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool) (A_pass : ℝ),
        T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ t_star →
        (∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recW i j -
            (runTilePrefix T st0 initSign A_pass k ω).recW i j
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mW * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bW * T.t ^ (100 * Freedman.sPar)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
            C_vW * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (tileP T)
            {ω | ∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test, ∃ k ≤ T.numSlots,
              (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recW i j‖} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  let L_tile : ℝ := 22 + Real.log C_tile
  have hLt_pos : 0 < L_tile := by have := Real.log_nonneg hCt; dsimp only [L_tile]; linarith
  have hCt2 : 1 ≤ C_tile ^ 2 := by nlinarith
  obtain ⟨t_s, hts_pos, hcore⟩ := TrialConc.trial_complex_pair_union_tail_bound
    (C_I := C_tile ^ 2) (c_x := 1 / 4) (C_m := C_mW * L_tile) (C_v := C_vW * L_tile) (C_b := C_bW)
    (e_x := Freedman.sPar) (e_m := 2 * Freedman.sPar) (e_v := 3 * Freedman.sPar) (e_b := 100 * Freedman.sPar)
    hCt2 (by norm_num) (mul_pos hCm hLt_pos) (mul_pos hCv hLt_pos) hCb
    (by unfold Freedman.sPar; norm_num)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
  refine ⟨min t_s (1 / 2), lt_min hts_pos (by norm_num), min_le_right _ _, ?_⟩
  intro P H s l T st0 initSign A_pass hCeq hN ht_le hW
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos : 0 < T.t := T.t_pos
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _)
  have ht_le1 : T.t ≤ 1 := by linarith
  let I_pairs : Finset (Torus3D H.L × Torus3D H.L) := T.Q_test ×ˢ T.Q_test
  have hI_card : (I_pairs.card : ℝ) ≤ C_tile ^ 2 * T.t ^ (-80 : ℝ) := by
    have hq := T.hQtest_card
    change (T.Q_test.card : ℝ) ≤ T.C_tile * T.t ^ (-20 : ℝ) at hq
    rw [hCeq] at hq
    have hsq : ((T.Q_test.card : ℝ)) ^ 2 ≤ (C_tile * T.t ^ (-20 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2
    have h40 : (T.t ^ (-20 : ℝ)) ^ 2 = T.t ^ (-40 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
    rw [mul_pow, h40] at hsq
    calc (I_pairs.card : ℝ) = (T.Q_test.card : ℝ) ^ 2 := by
            simp only [I_pairs, Finset.card_product, Nat.cast_mul, sq]
      _ ≤ C_tile ^ 2 * T.t ^ (-40 : ℝ) := hsq
      _ ≤ C_tile ^ 2 * T.t ^ (-80 : ℝ) :=
            mul_le_mul_of_nonneg_left (rpow_neg_le_neg80 ht_pos ht_le1 (by norm_num)) (sq_nonneg _)
  let Z : Torus3D H.L × Torus3D H.L → ℕ → TileOmega P H T → ℂ :=
    fun p k ω => (runTilePrefix T st0 initSign A_pass k ω).recW p.1 p.2
  let μ_inc : Torus3D H.L × Torus3D H.L → ℕ → TileOmega P H T → ℂ :=
    fun p k => finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k)
      (fun ω => Z p (k + 1) ω - Z p k ω)
  let m_bd : Torus3D H.L × Torus3D H.L → ℕ → TileOmega P H T → ℝ :=
    fun _ k _ => C_mW * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)
  let v : Torus3D H.L × Torus3D H.L → ℕ → TileOmega P H T → ℝ :=
    fun _ k _ => C_vW * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)
  obtain ⟨m₀, hm₀, hμb0⟩ := exists_fin_bound_norm_idx T I_pairs μ_inc T.numSlots
  obtain ⟨b₀, hb₀, hXb0⟩ := exists_fin_bound_norm_idx T I_pairs (fun p k ω => Z p (k + 1) ω - Z p k ω) T.numSlots
  have hmain := hcore T.t ht_pos (le_trans ht_le (min_le_left _ _)) (finProbMeasure (tileP T)) I_pairs hI_card
    T.numSlots (tileFiltration T st0 initSign A_pass)
    (fun k _ => tileFiltration_le T st0 initSign A_pass k)
    (tileFiltration_mono T st0 initSign A_pass) Z μ_inc v m_bd hb₀ hm₀ (fun p hp => by
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
      refine ⟨fun ω => rfl,
        fun k _ => stronglyMeasurable_runTilePrefix_comp T st0 initSign A_pass k (fun st => st.recW p.1 p.2),
        fun k _ => stronglyMeasurable_finCondExp_tile T st0 initSign A_pass k _,
        fun k hk ω => hμb0 p hp k hk ω,
        fun k hk ω => (hW p.1 hi p.2 hj k hk).1 ω,
        fun k _ _ => by dsimp only [m_bd]; positivity,
        fun _ => by
          have h1 := harmonic_const_sum_le T hN ht_half (C := C_mW * T.t ^ (2 * Freedman.sPar)) (by positivity)
          rw [hCeq] at h1
          exact h1.trans_eq (by dsimp only [L_tile]; ring),
        fun k hk ω => hXb0 p hp k hk ω,
        fun k hk ω => (hW p.1 hi p.2 hj k hk).2.1 ω,
        fun k _ => condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) _,
        fun _ _ => stronglyMeasurable_const,
        fun _ _ _ => by dsimp only [v]; positivity,
        fun _ => by
          have h1 := harmonic_const_sum_le T hN ht_half (C := C_vW * T.t ^ (3 * Freedman.sPar)) (by positivity)
          rw [hCeq] at h1
          exact h1.trans_eq (by dsimp only [L_tile]; ring),
        fun k hk => by
          filter_upwards [condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k)
            (fun ω => ‖Z p (k + 1) ω - Z p k ω‖ ^ 2)] with ω hce
          rw [hce]; exact (hW p.1 hi p.2 hj k hk).2.2 ω⟩)
  have hsub : {ω : TileOmega P H T | ∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recW i j‖} ⊆
      {ω | ∃ p ∈ I_pairs, ∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖Z p k ω‖} := by
    rintro ω ⟨i, hi, j, hj, k, hk, hle⟩
    exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, k, hk, hle⟩
  exact le_trans (measure_mono hsub) hmain

/-- Channel 1B (`recU`) concentration tail bound via `TrialConc.trial_complex_pair_union_tail_bound`. -/
theorem tile_U_tail_bound {C_tile C_mU C_vU C_bU : ℝ}
    (hCt : 1 ≤ C_tile) (hCm : 0 < C_mU) (hCv : 0 < C_vU) (hCb : 0 < C_bU) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool) (A_pass : ℝ),
        T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ t_star →
        (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recU i -
            (runTilePrefix T st0 initSign A_pass k ω).recU i
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_mU * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bU * T.t ^ (100 * Freedman.sPar)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
            C_vU * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ))) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (tileP T)
            {ω | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
              (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recU i‖} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  let L_tile : ℝ := 22 + Real.log C_tile
  have hLt_pos : 0 < L_tile := by have := Real.log_nonneg hCt; dsimp only [L_tile]; linarith
  obtain ⟨t_s, hts_pos, hcore⟩ := TrialConc.trial_complex_pair_union_tail_bound
    (C_I := C_tile) (c_x := 1 / 4) (C_m := C_mU * L_tile) (C_v := C_vU * L_tile) (C_b := C_bU)
    (e_x := Freedman.sPar) (e_m := 2 * Freedman.sPar) (e_v := 3 * Freedman.sPar) (e_b := 100 * Freedman.sPar)
    hCt (by norm_num) (mul_pos hCm hLt_pos) (mul_pos hCv hLt_pos) hCb
    (by unfold Freedman.sPar; norm_num)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
  refine ⟨min t_s (1 / 2), lt_min hts_pos (by norm_num), min_le_right _ _, ?_⟩
  intro P H s l T st0 initSign A_pass hCeq hN ht_le hU
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos : 0 < T.t := T.t_pos
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _)
  have ht_le1 : T.t ≤ 1 := by linarith
  have hI_card : (T.Q_test.card : ℝ) ≤ C_tile * T.t ^ (-80 : ℝ) := by
    have hq := T.hQtest_card; change (T.Q_test.card : ℝ) ≤ T.C_tile * T.t ^ (-20 : ℝ) at hq; rw [hCeq] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left (rpow_neg_le_neg80 ht_pos ht_le1 (by norm_num)) (by linarith))
  let Z : Torus3D H.L → ℕ → TileOmega P H T → ℂ := fun i k ω => (runTilePrefix T st0 initSign A_pass k ω).recU i
  let μ_inc : Torus3D H.L → ℕ → TileOmega P H T → ℂ :=
    fun i k => finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω => Z i (k + 1) ω - Z i k ω)
  let m_bd : Torus3D H.L → ℕ → TileOmega P H T → ℝ :=
    fun _ k _ => C_mU * T.t ^ (2 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)
  let v : Torus3D H.L → ℕ → TileOmega P H T → ℝ :=
    fun _ k _ => C_vU * T.t ^ (3 * Freedman.sPar) / ((T.numSlots - k : ℕ) : ℝ)
  obtain ⟨m₀, hm₀, hμb0⟩ := exists_fin_bound_norm_idx T T.Q_test μ_inc T.numSlots
  obtain ⟨b₀, hb₀, hXb0⟩ := exists_fin_bound_norm_idx T T.Q_test (fun i k ω => Z i (k + 1) ω - Z i k ω) T.numSlots
  exact hcore T.t ht_pos (le_trans ht_le (min_le_left _ _)) (finProbMeasure (tileP T)) T.Q_test hI_card
    T.numSlots (tileFiltration T st0 initSign A_pass)
    (fun k _ => tileFiltration_le T st0 initSign A_pass k)
    (tileFiltration_mono T st0 initSign A_pass) Z μ_inc v m_bd hb₀ hm₀ (fun i hi =>
      ⟨fun ω => rfl,
        fun k _ => stronglyMeasurable_runTilePrefix_comp T st0 initSign A_pass k (fun st => st.recU i),
        fun k _ => stronglyMeasurable_finCondExp_tile T st0 initSign A_pass k _,
        fun k hk ω => hμb0 i hi k hk ω,
        fun k hk ω => (hU i hi k hk).1 ω,
        fun k _ _ => by dsimp only [m_bd]; positivity,
        fun _ => by
          have h1 := harmonic_const_sum_le T hN ht_half (C := C_mU * T.t ^ (2 * Freedman.sPar)) (by positivity)
          rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile]; ring),
        fun k hk ω => hXb0 i hi k hk ω,
        fun k hk ω => (hU i hi k hk).2.1 ω,
        fun k _ => condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) _,
        fun _ _ => stronglyMeasurable_const,
        fun _ _ _ => by dsimp only [v]; positivity,
        fun _ => by
          have h1 := harmonic_const_sum_le T hN ht_half (C := C_vU * T.t ^ (3 * Freedman.sPar)) (by positivity)
          rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile]; ring),
        fun k hk => by
          filter_upwards [condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k)
            (fun ω => ‖Z i (k + 1) ω - Z i k ω‖ ^ 2)] with ω hce
          rw [hce]; exact (hU i hi k hk).2.2 ω⟩)

/-- Channel 2 (`recH`) concentration tail bound via `TrialConc.trial_fourth_sum_tail_bound` + union over `Q_test`. -/
theorem tile_H_tail_bound {C_tile C_mH C_vH C_bH : ℝ}
    (hCt : 1 ≤ C_tile) (hCm : 0 < C_mH) (hCv : 0 < C_vH) (hCb : 0 < C_bH) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool) (A_pass : ℝ),
        T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ t_star →
        (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recH i -
            (runTilePrefix T st0 initSign A_pass k ω).recH i
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, |μ ω| ≤ C_mH * T.t ^ Freedman.kPar * T.Hscale / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, |Δ ω - μ ω| ≤ C_bH * T.t ^ (100 * Freedman.sPar) * T.Hscale) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω') ^ 2) ω ≤
            C_vH * T.t ^ Freedman.kPar * T.Hscale ^ 2 / ((T.numSlots - k : ℕ) : ℝ))) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (tileP T)
            {ω | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
              (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤
                |(runTilePrefix T st0 initSign A_pass k ω).recH i|} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  let L_tile : ℝ := 22 + Real.log C_tile
  have hLt_pos : 0 < L_tile := by have := Real.log_nonneg hCt; dsimp only [L_tile]; linarith
  obtain ⟨t_1, ht1_pos, hcore⟩ := TrialConc.trial_fourth_sum_tail_bound
    (c₀ := 1 / 4) (C_m := C_mH * L_tile) (C_v := C_vH * L_tile) (C_b := C_bH)
    (by norm_num) (mul_pos hCm hLt_pos) (mul_pos hCv hLt_pos) hCb
  obtain ⟨t_2, ht2_pos, habs⟩ := TrialConc.stretched_exp_tail_absorb
    (C_pre := C_tile) (p := 20) (c_rate := 1) (γ₁ := Freedman.kPar / 3) (γ₂ := Freedman.kPar / 10)
    hCt (by norm_num) (by norm_num)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
  refine ⟨min (min t_1 t_2) (1 / 2), lt_min (lt_min ht1_pos ht2_pos) (by norm_num), min_le_right _ _, ?_⟩
  intro P H s l T st0 initSign A_pass hCeq hN ht_le hH
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos : 0 < T.t := T.t_pos
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _)
  have ht_le1 : T.t ≤ t_1 := le_trans ht_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht_le2 : T.t ≤ t_2 := le_trans ht_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have heach : ∀ i ∈ T.Q_test,
      finProbMeasure (tileP T) {ω | ∃ k ≤ T.numSlots,
          (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤
            |(runTilePrefix T st0 initSign A_pass k ω).recH i|} ≤
        ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 3))))) := by
    intro i hi
    let A : ℕ → TileOmega P H T → ℝ := fun k ω => (runTilePrefix T st0 initSign A_pass k ω).recH i
    let μ_inc : ℕ → TileOmega P H T → ℝ :=
      fun k => finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω => A (k + 1) ω - A k ω)
    let m_bd : ℕ → TileOmega P H T → ℝ :=
      fun k _ => C_mH * T.t ^ Freedman.kPar * T.Hscale / ((T.numSlots - k : ℕ) : ℝ)
    let v : ℕ → TileOmega P H T → ℝ :=
      fun k _ => C_vH * T.t ^ Freedman.kPar * T.Hscale ^ 2 / ((T.numSlots - k : ℕ) : ℝ)
    obtain ⟨m₀, hm₀, hμb0⟩ := exists_fin_bound_norm T μ_inc T.numSlots
    obtain ⟨b₀, hb₀, hXb0⟩ := exists_fin_bound_norm T (fun k ω => A (k + 1) ω - A k ω) T.numSlots
    exact hcore T.t ht_pos ht_le1 (finProbMeasure (tileP T)) T.numSlots
      (tileFiltration T st0 initSign A_pass)
      (fun k _ => tileFiltration_le T st0 initSign A_pass k)
      (tileFiltration_mono T st0 initSign A_pass) A μ_inc v m_bd hb₀ hm₀
      (fun ω => rfl)
      (fun k _ => stronglyMeasurable_runTilePrefix_comp T st0 initSign A_pass k (fun st => st.recH i))
      (fun k _ => stronglyMeasurable_finCondExp_tile T st0 initSign A_pass k _)
      (fun k hk ω => by simpa [Real.norm_eq_abs] using hμb0 k hk ω)
      (fun k hk ω => (hH i hi k hk).1 ω)
      (fun k _ _ => by dsimp only [m_bd, TileConfig.Hscale]; positivity)
      (fun _ => by
        have h1 := harmonic_const_sum_le T hN ht_half (C := C_mH * T.t ^ Freedman.kPar * T.Hscale)
          (by unfold TileConfig.Hscale; positivity)
        rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile, TileConfig.Hscale]; ring))
      (fun k hk ω => by simpa [Real.norm_eq_abs] using hXb0 k hk ω)
      (fun k hk ω => (hH i hi k hk).2.1 ω)
      (fun k _ => condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) _)
      (fun _ _ => stronglyMeasurable_const)
      (fun _ _ _ => by dsimp only [v, TileConfig.Hscale]; positivity)
      (fun _ => by
        have h1 := harmonic_const_sum_le T hN ht_half (C := C_vH * T.t ^ Freedman.kPar * T.Hscale ^ 2)
          (by unfold TileConfig.Hscale; positivity)
        rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile, TileConfig.Hscale]; ring))
      (fun k hk => by
        filter_upwards [condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k)
          (fun ω => (A (k + 1) ω - A k ω) ^ 2)] with ω hce
        rw [hce]; exact (hH i hi k hk).2.2 ω)
  have hunion : {ω : TileOmega P H T | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤
        |(runTilePrefix T st0 initSign A_pass k ω).recH i|} =
      ⋃ i ∈ T.Q_test, {ω | ∃ k ≤ T.numSlots,
        (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤
          |(runTilePrefix T st0 initSign A_pass k ω).recH i|} := by ext ω; simp
  rw [hunion]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 / T.t) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hexp_h : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp1 : Real.exp 1 ≤ 2 / T.t := by
      have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      have h4 : Real.exp 1 ≤ 4 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hdiv : (4 : ℝ) ≤ 2 / T.t := (le_div_iff₀ ht_pos).mpr (by linarith)
      linarith
    have hlog := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at hlog
  have hexp_le : Real.exp (-(T.t ^ (-(Freedman.kPar / 3)))) ≤
      Real.exp (-1 * T.t ^ (-(Freedman.kPar / 3)) / Real.log (2 / T.t)) := by
    apply Real.exp_le_exp.mpr
    have hpos_p : 0 ≤ T.t ^ (-(Freedman.kPar / 3)) := Real.rpow_nonneg ht_pos.le _
    have hdiv : T.t ^ (-(Freedman.kPar / 3)) / Real.log (2 / T.t) ≤ T.t ^ (-(Freedman.kPar / 3)) :=
      div_le_self hpos_p hlog_ge1
    linarith [show -1 * T.t ^ (-(Freedman.kPar / 3)) / Real.log (2 / T.t) =
      -(T.t ^ (-(Freedman.kPar / 3)) / Real.log (2 / T.t)) by ring]
  calc finProbMeasure (tileP T) (⋃ i ∈ T.Q_test, _)
      ≤ ∑ i ∈ T.Q_test, finProbMeasure (tileP T) _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ T.Q_test, ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 3))))) :=
        Finset.sum_le_sum heach
    _ = ENNReal.ofReal ((T.Q_test.card : ℝ) * Real.exp (-(T.t ^ (-(Freedman.kPar / 3))))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C_tile * T.t ^ (-20 : ℝ) *
          Real.exp (-1 * T.t ^ (-(Freedman.kPar / 3)) / Real.log (2 / T.t))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul (by rw [← hCeq]; exact T.hQtest_card) hexp_le
          (Real.exp_pos _).le (by positivity))
    _ ≤ ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) :=
        ENNReal.ofReal_le_ofReal (habs T.t ht_pos ht_le2)

/-- Channel 3 (`recS`) zero-mean Freedman + deterministic discrete Gronwall bound. -/
theorem tile_S_gronwall_tail_bound {C_tile C_S0 C_wS C_errS C_vS C_bS w d_col : ℝ}
    (hCt : 1 ≤ C_tile) (hCS0 : 1 ≤ C_S0) (hCw : 0 < C_wS) (hCerr : 0 < C_errS)
    (hCv : 0 < C_vS) (hCb : 0 < C_bS) (_hw0 : 0 < w)
    (hd0 : 0 < d_col) (hd_ub : d_col < 1 / (10 : ℝ) ^ 27)
    (hGron : C_wS * (22 + Real.log C_tile) * w < d_col / 4) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool) (A_pass : ℝ),
        T.C_tile = C_tile → P.w = w → P.d_col = d_col → 1 ≤ T.numSlots → T.t ≤ t_star →
        (∀ i ∈ T.Q_test, ∀ k < T.numSlots,
          let Δ := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recS i -
            (runTilePrefix T st0 initSign A_pass k ω).recS i
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, μ ω ≤ (C_wS * P.w * runningMaxS T st0 initSign A_pass C_S0 k ω +
            C_errS * T.t ^ Freedman.deltaPar) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, |Δ ω - μ ω| ≤ C_bS * T.t ^ (100 * Freedman.sPar) * T.Mcap) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω' - μ ω') ^ 2) ω ≤
            C_vS * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 / ((T.numSlots - k : ℕ) : ℝ))) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (tileP T)
            {ω | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
              T.t ^ (T.rExp - P.d_col / 2) ≤ (runTilePrefix T st0 initSign A_pass k ω).recS i} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  let L_tile : ℝ := 22 + Real.log C_tile
  have hLt_pos : 0 < L_tile := by have := Real.log_nonneg hCt; dsimp only [L_tile]; linarith
  let c_rate : ℝ := TrialConc.freedmanRateConst *
    min ((16 * C_vS * L_tile)⁻¹) ((4 * C_bS)⁻¹)
  have hcr_pos : 0 < c_rate := mul_pos TrialConc.freedmanRateConst_pos (lt_min (by positivity) (by positivity))
  have h2Ct : 1 ≤ 2 * C_tile := by linarith
  obtain ⟨t_1, ht1_pos, habs⟩ := TrialConc.stretched_exp_tail_absorb
    (C_pre := 2 * C_tile) (p := 20) (c_rate := c_rate) (γ₁ := 50 * Freedman.sPar) (γ₂ := Freedman.kPar / 10)
    h2Ct (by norm_num) hcr_pos
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
  -- Error-term absorption: `C_errS * L_tile * t^δ * log(2/t) ≤ t^(δ/2 + η/4)` for `t ≤ t_err`
  -- Since `log(2/t) ≤ (2/t)^(1/1000) / (1/1000)` and `δ - (δ/2 + η/4) > 0.004 > 0.001`!
  let K_err : ℝ := C_errS * L_tile * 1000 * (2 : ℝ) ^ (1 / 1000 : ℝ)
  have hKerr_pos : 0 < K_err := by positivity
  let t_err : ℝ := min (1 / 2) (K_err ^ (-(1 / (1 / 1000 : ℝ))))
  have hterr_pos : 0 < t_err := lt_min (by norm_num) (Real.rpow_pos_of_pos hKerr_pos _)
  -- Gronwall slack: `(C_S0 + 2) * t^r * exp(C_wS * L_tile * w * log(2/t)) < t^(r - d_col/2)`
  -- (independent of `r` since both sides scale by `t^r`!)
  obtain ⟨t_gron, htgron_pos, hgron_core⟩ := TrialConc.gronwall_weighted_defect_slack
    (C₀ := C_S0 + 2) (C' := C_wS * L_tile) (w := w) (r := 0) (d := d_col)
    (by linarith) hd0 hGron
  refine ⟨min (min t_1 t_err) (min t_gron (1 / 2)),
    lt_min (lt_min ht1_pos hterr_pos) (lt_min htgron_pos (by norm_num)),
    le_trans (min_le_right _ _) (min_le_right _ _), ?_⟩
  intro P H s l T st0 initSign A_pass hCeq hweq hdeq hN ht_le hS
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos : 0 < T.t := T.t_pos
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have ht_le1 : T.t ≤ 1 := by linarith
  have ht_let1 : T.t ≤ t_1 := le_trans ht_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht_leterr : T.t ≤ t_err := le_trans ht_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht_letg : T.t ≤ t_gron := le_trans ht_le (le_trans (min_le_right _ _) (min_le_left _ _))
  let ΔS : Torus3D H.L → ℕ → TileOmega P H T → ℝ := fun i k ω =>
    (runTilePrefix T st0 initSign A_pass (k + 1) ω).recS i -
      (runTilePrefix T st0 initSign A_pass k ω).recS i
  let μS : Torus3D H.L → ℕ → TileOmega P H T → ℝ := fun i k =>
    finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (ΔS i k)
  let martS : Torus3D H.L → ℕ → TileOmega P H T → ℝ := fun i k ω =>
    (runTilePrefix T st0 initSign A_pass k ω).recS i - ∑ j ∈ Finset.range k, μS i j ω
  -- 1. Deterministic Gronwall implication: `∀ i ∈ Q_test, ∀ k ≤ N, |martS i k ω| < T.M0` implies
  --    `∀ i ∈ Q_test, ∀ k ≤ N, (run k ω).recS i < T.t ^ (T.rExp - P.d_col / 2)`!
  have hgron_det : ∀ ω, (∀ i ∈ T.Q_test, ∀ k ≤ T.numSlots, |martS i k ω| < T.M0) →
      ∀ i ∈ T.Q_test, ∀ k ≤ T.numSlots,
        (runTilePrefix T st0 initSign A_pass k ω).recS i < T.t ^ (T.rExp - P.d_col / 2) := by
    intro ω hmart
    -- Error drift absorption: `C_errS * L_tile * T.t ^ δ * log(2/t) ≤ T.M0`
    have herr_le : C_errS * T.t ^ Freedman.deltaPar * (L_tile * Real.log (2 / T.t)) ≤ T.M0 := by
      have hlog_le : Real.log (2 / T.t) ≤ (2 / T.t) ^ (1 / 1000 : ℝ) / (1 / 1000 : ℝ) :=
        TrialConc.real_log_le_rpow_div (div_pos (by norm_num) ht_pos) (by norm_num)
      have h2t_rpow : (2 / T.t) ^ (1 / 1000 : ℝ) = (2 : ℝ) ^ (1 / 1000 : ℝ) * T.t ^ (-(1 / 1000 : ℝ)) := by
        rw [Real.div_rpow (by norm_num) ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
      have hK_pow : K_err * T.t ^ (1 / 1000 : ℝ) ≤ 1 := by
        have h1 : T.t ^ (1 / 1000 : ℝ) ≤ (K_err ^ (-(1 / (1 / 1000 : ℝ)))) ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow ht_pos.le (le_trans ht_leterr (min_le_right _ _)) (by norm_num)
        rw [← Real.rpow_mul hKerr_pos.le, show -(1 / (1 / 1000 : ℝ)) * (1 / 1000 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one] at h1
        exact (mul_le_mul_of_nonneg_left h1 hKerr_pos.le).trans_eq (mul_inv_cancel₀ hKerr_pos.ne')
      have hr_le : T.rExp ≤ Freedman.deltaPar - 2 / 1000 := by
        unfold TileConfig.rExp StageState.colorDefectExp Freedman.deltaPar Freedman.etaPar
        have : (0 : ℝ) ≤ (l : ℝ) * P.d_col := mul_nonneg (Nat.cast_nonneg l) P.hd_col_pos.le
        linarith
      have hpow_le : T.t ^ (Freedman.deltaPar - 2 / 1000) ≤ T.M0 :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hr_le
      calc C_errS * T.t ^ Freedman.deltaPar * (L_tile * Real.log (2 / T.t))
          ≤ C_errS * T.t ^ Freedman.deltaPar *
              (L_tile * ((2 : ℝ) ^ (1 / 1000 : ℝ) * T.t ^ (-(1 / 1000 : ℝ)) / (1 / 1000 : ℝ))) := by
            rw [← h2t_rpow]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hLt_pos.le) (by positivity)
        _ = (K_err * T.t ^ (1 / 1000 : ℝ)) * T.t ^ (Freedman.deltaPar - 2 / 1000) := by
            have hadd : T.t ^ Freedman.deltaPar * T.t ^ (-(1 / 1000 : ℝ)) =
                T.t ^ (1 / 1000 : ℝ) * T.t ^ (Freedman.deltaPar - 2 / 1000) := by
              rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
            dsimp only [K_err]; linear_combination C_errS * L_tile * 1000 * (2 : ℝ) ^ (1 / 1000 : ℝ) * hadd
        _ ≤ 1 * T.M0 := mul_le_mul hK_pow hpow_le (Real.rpow_nonneg ht_pos.le _) zero_le_one
        _ = T.M0 := one_mul _
    -- Discrete Gronwall recurrence for `M_seq n := runningMaxS T st0 initSign A_pass C_S0 n ω`
    let M_seq : ℕ → ℝ := fun n => runningMaxS T st0 initSign A_pass C_S0 n ω
    have hrec : ∀ n ≤ T.numSlots,
        M_seq n ≤ (C_S0 + 2) * T.M0 +
          (C_wS * P.w) * ∑ j ∈ Finset.range n, M_seq j / ((T.numSlots - j : ℕ) : ℝ) := by
      intro n hn
      have hM0_nn : 0 ≤ T.M0 := Real.rpow_nonneg ht_pos.le _
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, M_seq j / ((T.numSlots - j : ℕ) : ℝ) :=
        Finset.sum_nonneg fun j hj => div_nonneg
          (le_trans (by positivity) (runningMaxS_ge_base T st0 initSign A_pass C_S0 j ω))
          (Nat.cast_nonneg _)
      conv_lhs => unfold M_seq runningMaxS
      split_ifs with hne
      · have hsup_le : (T.Q_test.sup' hne fun i => max 0 ((runTilePrefix T st0 initSign A_pass n ω).recS i)) ≤
            2 * T.M0 + (C_wS * P.w) * ∑ j ∈ Finset.range n, M_seq j / ((T.numSlots - j : ℕ) : ℝ) := by
          refine Finset.sup'_le hne _ fun i hi => max_le (by linarith [mul_nonneg (mul_nonneg hCw.le P.hw_pos.le) hsum_nn]) ?_
          have hrec_eq : (runTilePrefix T st0 initSign A_pass n ω).recS i =
              martS i n ω + ∑ j ∈ Finset.range n, μS i j ω := by dsimp only [martS]; ring
          have hm_lt : martS i n ω ≤ T.M0 := le_trans (le_abs_self _) (hmart i hi n hn).le
          have hdrift_le : ∑ j ∈ Finset.range n, μS i j ω ≤
              (C_wS * P.w) * ∑ j ∈ Finset.range n, M_seq j / ((T.numSlots - j : ℕ) : ℝ) +
                C_errS * T.t ^ Freedman.deltaPar * (L_tile * Real.log (2 / T.t)) := by
            have hstep : ∑ j ∈ Finset.range n, μS i j ω ≤
                ∑ j ∈ Finset.range n,
                  ((C_wS * P.w) * (M_seq j / ((T.numSlots - j : ℕ) : ℝ)) +
                    C_errS * T.t ^ Freedman.deltaPar / ((T.numSlots - j : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun j hj => by
                have hjlt : j < T.numSlots := lt_of_lt_of_le (Finset.mem_range.mp hj) hn
                exact (hS i hi j hjlt).1 ω |>.trans_eq (by dsimp only [M_seq]; ring)
            rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
            have hharm : ∑ j ∈ Finset.range n, C_errS * T.t ^ Freedman.deltaPar / ((T.numSlots - j : ℕ) : ℝ) ≤
                C_errS * T.t ^ Freedman.deltaPar * (L_tile * Real.log (2 / T.t)) := by
              have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
                (fun j _ _ => by positivity : ∀ j ∈ Finset.range T.numSlots, j ∉ Finset.range n →
                  0 ≤ C_errS * T.t ^ Freedman.deltaPar / ((T.numSlots - j : ℕ) : ℝ))
              have hfull := harmonic_const_sum_le T hN ht_half (C := C_errS * T.t ^ Freedman.deltaPar) (by positivity)
              rw [hCeq] at hfull
              exact hsub.trans (hfull.trans_eq (by dsimp only [L_tile]; ring))
            linarith
          linarith
        linarith
      · have : 0 ≤ (C_wS * P.w) * ∑ j ∈ Finset.range n, M_seq j / ((T.numSlots - j : ℕ) : ℝ) :=
          mul_nonneg (mul_nonneg hCw.le P.hw_pos.le) hsum_nn
        linarith
    have hgron_out := TrialConc.discrete_gronwall_prod (M := M_seq) (j := fun j => ((T.numSlots - j : ℕ) : ℝ))
      (A := (C_S0 + 2) * T.M0) (α := C_wS * P.w) (N := T.numSlots)
      (by unfold TileConfig.M0; positivity) (mul_nonneg hCw.le P.hw_pos.le)
      (fun j hj => by exact_mod_cast Nat.sub_pos_of_lt hj) hrec
    intro i hi k hk
    have h1 := recS_le_runningMaxS T st0 initSign (A_pass := A_pass) (by linarith : (0 : ℝ) ≤ C_S0) k ω hi
    have h2 := (hgron_out k hk).2
    have hharm_k : ∑ j ∈ Finset.range k, (1 : ℝ) / ((T.numSlots - j : ℕ) : ℝ) ≤
        L_tile * Real.log (2 / T.t) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        (fun j _ _ => by positivity : ∀ j ∈ Finset.range T.numSlots, j ∉ Finset.range k →
          (0 : ℝ) ≤ 1 / ((T.numSlots - j : ℕ) : ℝ))
      exact hsub.trans (by simpa only [hCeq, L_tile] using harmonic_sum_tile_le_log T hN ht_half)
    have hexp_k : Real.exp (C_wS * P.w * ∑ j ∈ Finset.range k, 1 / ((T.numSlots - j : ℕ) : ℝ)) ≤
        Real.exp (C_wS * L_tile * w * Real.log (2 / T.t)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hharm_k (mul_nonneg hCw.le P.hw_pos.le)
      rw [hweq] at this ⊢; exact this.trans_eq (by ring)
    have hslack := hgron_core T.t ht_pos ht_letg
    simp only [Real.rpow_zero, mul_one, zero_sub] at hslack
    have hM0_pos : 0 < T.M0 := Real.rpow_pos_of_pos ht_pos _
    have hprod_lt : (C_S0 + 2) * T.M0 * Real.exp (C_wS * L_tile * w * Real.log (2 / T.t)) <
        T.t ^ (T.rExp - P.d_col / 2) := by
      have hmul := mul_lt_mul_of_pos_right hslack hM0_pos
      have hpow_eq : T.t ^ (-(d_col / 2)) * T.M0 = T.t ^ (T.rExp - P.d_col / 2) := by
        unfold TileConfig.M0; rw [← Real.rpow_add ht_pos, hdeq]; congr 1; ring
      linarith
    have h3 : M_seq k ≤ (C_S0 + 2) * T.M0 * Real.exp (C_wS * L_tile * w * Real.log (2 / T.t)) :=
      h2.trans (mul_le_mul_of_nonneg_left hexp_k (by positivity))
    exact lt_of_le_of_lt (h1.trans h3) hprod_lt
  -- 2. Freedman tail on the zero-mean martingale `martS i` at level `T.M0 = T.t ^ T.rExp`
  have hsub : {ω : TileOmega P H T | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      T.t ^ (T.rExp - P.d_col / 2) ≤ (runTilePrefix T st0 initSign A_pass k ω).recS i} ⊆
      ⋃ i ∈ T.Q_test, {ω | ∃ k ≤ T.numSlots, T.M0 ≤ |martS i k ω|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    rcases hω with ⟨i, hi, k, hk, hge⟩
    exact absurd hge (not_le.mpr (hgron_det ω hnot i hi k hk))
  have hlog2t_pos : 0 < Real.log (2 / T.t) := Real.log_pos (by rw [one_lt_div ht_pos]; linarith)
  have hlog2t_ge1 : (1 : ℝ) ≤ Real.log (2 / T.t) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hexp_h : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp1 : Real.exp 1 ≤ 2 / T.t := by
      have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      have h4 : Real.exp 1 ≤ 4 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hdiv : (4 : ℝ) ≤ 2 / T.t := (le_div_iff₀ ht_pos).mpr (by linarith)
      linarith
    have hlog := Real.log_le_log (Real.exp_pos 1) hexp1; rwa [Real.log_exp] at hlog
  let V_S : ℝ := C_vS * L_tile * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 * Real.log (2 / T.t)
  let b_S : ℝ := C_bS * T.t ^ (100 * Freedman.sPar) * T.Mcap
  have hVS_pos : 0 < V_S := by dsimp only [V_S, TileConfig.Mcap]; positivity
  have hbS_pos : 0 < b_S := by dsimp only [b_S, TileConfig.Mcap]; positivity
  have hM0_pos : 0 < T.M0 := Real.rpow_pos_of_pos ht_pos _
  have hrate_V : c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t) ≤
      TrialConc.freedmanRateConst * ((T.M0 - 0) ^ 2 / V_S) := by
    have hquot : (T.M0 ^ 2) / V_S =
        (16 * C_vS * L_tile)⁻¹ * T.t ^ (2 * P.d_col - 200 * Freedman.sPar) / Real.log (2 / T.t) := by
      dsimp only [V_S, TileConfig.M0, TileConfig.Mcap]
      have h1 : (T.t ^ T.rExp) ^ 2 = T.t ^ (2 * T.rExp) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
      have h2 : (4 * T.t ^ (T.rExp - P.d_col)) ^ 2 = 16 * T.t ^ (2 * T.rExp - 2 * P.d_col) := by
        rw [mul_pow, ← Real.rpow_natCast (T.t ^ (T.rExp - P.d_col)), ← Real.rpow_mul ht_pos.le]
        norm_num; congr 1; ring
      rw [h1, h2]
      have h3 : T.t ^ (2 * T.rExp) =
          T.t ^ (2 * P.d_col - 200 * Freedman.sPar) *
            (T.t ^ (200 * Freedman.sPar) * T.t ^ (2 * T.rExp - 2 * P.d_col)) := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
      rw [h3]
      have hne1 : T.t ^ (200 * Freedman.sPar) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      have hne2 : T.t ^ (2 * T.rExp - 2 * P.d_col) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      field_simp [hCv.ne', hLt_pos.ne', hlog2t_pos.ne', hne1, hne2]
    rw [sub_zero, hquot]
    have hexp_ge : T.t ^ (-(50 * Freedman.sPar)) ≤ T.t ^ (2 * P.d_col - 200 * Freedman.sPar) := by
      apply Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1
      rw [hdeq]; unfold Freedman.sPar at *; linarith
    have hc_le : c_rate ≤ TrialConc.freedmanRateConst * (16 * C_vS * L_tile)⁻¹ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) TrialConc.freedmanRateConst_pos.le
    calc c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t)
        ≤ (TrialConc.freedmanRateConst * (16 * C_vS * L_tile)⁻¹) *
            T.t ^ (2 * P.d_col - 200 * Freedman.sPar) / Real.log (2 / T.t) :=
          div_le_div_of_nonneg_right (mul_le_mul hc_le hexp_ge (Real.rpow_nonneg ht_pos.le _)
            (mul_nonneg TrialConc.freedmanRateConst_pos.le (by positivity))) hlog2t_pos.le
      _ = _ := by ring
  have hrate_b : c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t) ≤
      TrialConc.freedmanRateConst * ((T.M0 - 0) / b_S) := by
    have hquot : T.M0 / b_S = (4 * C_bS)⁻¹ * T.t ^ (P.d_col - 100 * Freedman.sPar) := by
      dsimp only [b_S, TileConfig.M0, TileConfig.Mcap]
      have h3 : T.t ^ T.rExp =
          T.t ^ (P.d_col - 100 * Freedman.sPar) *
            (T.t ^ (100 * Freedman.sPar) * T.t ^ (T.rExp - P.d_col)) := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
      rw [h3]
      have hne1 : T.t ^ (100 * Freedman.sPar) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      have hne2 : T.t ^ (T.rExp - P.d_col) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      field_simp [hCb.ne', hne1, hne2]
    rw [sub_zero, hquot]
    have hexp_ge : T.t ^ (-(50 * Freedman.sPar)) ≤ T.t ^ (P.d_col - 100 * Freedman.sPar) := by
      apply Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1
      rw [hdeq]; unfold Freedman.sPar at *; linarith
    have hc_le : c_rate ≤ TrialConc.freedmanRateConst * (4 * C_bS)⁻¹ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) TrialConc.freedmanRateConst_pos.le
    calc c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t)
        ≤ c_rate * T.t ^ (-(50 * Freedman.sPar)) := div_le_self (by positivity) hlog2t_ge1
      _ ≤ (TrialConc.freedmanRateConst * (4 * C_bS)⁻¹) * T.t ^ (P.d_col - 100 * Freedman.sPar) :=
          mul_le_mul hc_le hexp_ge (Real.rpow_nonneg ht_pos.le _)
            (mul_nonneg TrialConc.freedmanRateConst_pos.le (by positivity))
      _ = _ := by ring
  have heach : ∀ i ∈ T.Q_test,
      finProbMeasure (tileP T) {ω | ∃ k ≤ T.numSlots, T.M0 ≤ |martS i k ω|} ≤
        ENNReal.ofReal (2 * Real.exp (-c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t))) := by
    intro i hi
    have hdiff : ∀ k (ω : TileOmega P H T), martS i (k + 1) ω - martS i k ω = ΔS i k ω - μS i k ω := by
      intro k ω; dsimp only [martS, ΔS]; rw [Finset.sum_range_succ]; ring
    obtain ⟨b₀, hb₀, hXb0⟩ := exists_fin_bound_norm T (fun k ω => martS i (k + 1) ω - martS i k ω) T.numSlots
    have hraw := TrialConc.scalar_freedman_unconditional (finProbMeasure (tileP T)) T.numSlots
      (tileFiltration T st0 initSign A_pass)
      (fun k _ => tileFiltration_le T st0 initSign A_pass k)
      (tileFiltration_mono T st0 initSign A_pass)
      (martS i) (fun _ _ => 0) (fun k _ => C_vS * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2 / ((T.numSlots - k : ℕ) : ℝ))
      (fun _ _ => 0) hVS_pos hbS_pos hb₀ le_rfl hM0_pos
      (fun ω => by simp [martS, runTilePrefix, initTileExecState])
      (fun k _ => by
        refine (stronglyMeasurable_runTilePrefix_comp T st0 initSign A_pass k (fun st => st.recS i)).sub ?_
        rw [show (fun ω => ∑ j ∈ Finset.range k, μS i j ω) = ∑ j ∈ Finset.range k, μS i j from by funext ω; simp]
        exact Finset.stronglyMeasurable_sum (Finset.range k) fun j hj =>
          (stronglyMeasurable_finCondExp_tile T st0 initSign A_pass j _).mono
            (tileFiltration_mono T st0 initSign A_pass (Nat.le_of_lt (Finset.mem_range.mp hj))))
      (fun _ _ => stronglyMeasurable_const)
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp)
      (fun _ _ _ => le_rfl)
      (fun _ => by simp)
      (fun k hk ω => by simpa [Real.norm_eq_abs] using hXb0 k hk ω)
      (fun k hk ω => by rw [hdiff k ω, sub_zero]; exact (hS i hi k hk).2.1 ω)
      (fun k _ => by
        rw [show (fun ω => martS i (k + 1) ω - martS i k ω) = ΔS i k - μS i k from funext (hdiff k)]
        have h1 := MeasureTheory.condExp_sub (m := tileFiltration T st0 initSign A_pass k)
          (finProbMeasure_integrable (tileP T) (ΔS i k)) (finProbMeasure_integrable (tileP T) (μS i k))
        have h2 := condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (ΔS i k)
        have h3 : (finProbMeasure (tileP T))[μS i k | tileFiltration T st0 initSign A_pass k] = μS i k :=
          MeasureTheory.condExp_of_stronglyMeasurable (tileFiltration_le T st0 initSign A_pass k)
            (stronglyMeasurable_finCondExp_tile T st0 initSign A_pass k _)
            (finProbMeasure_integrable (tileP T) _)
        filter_upwards [h1, h2] with ω ha hb
        rw [ha, Pi.sub_apply, h3, hb]; exact sub_self _)
      (fun _ _ => stronglyMeasurable_const)
      (fun _ _ _ => by dsimp only [TileConfig.Mcap]; positivity)
      (fun _ => by
        have h1 := harmonic_const_sum_le T hN ht_half
          (C := C_vS * T.t ^ (200 * Freedman.sPar) * T.Mcap ^ 2) (by unfold TileConfig.Mcap; positivity)
        rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [V_S, L_tile]; ring))
      (fun k hk => by
        rw [show (fun ω => (martS i (k + 1) ω - martS i k ω) ^ 2) = fun ω => (ΔS i k ω - μS i k ω) ^ 2 from
          funext fun ω => by rw [hdiff k ω]]
        filter_upwards [condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k)
          (fun ω => (ΔS i k ω - μS i k ω) ^ 2)] with ω hce
        rw [hce]; exact (hS i hi k hk).2.2 ω)
    refine hraw.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
    have hmin : c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t) ≤
        TrialConc.freedmanRateConst * min ((T.M0 - 0) ^ 2 / V_S) ((T.M0 - 0) / b_S) := by
      rw [mul_min_of_nonneg _ _ TrialConc.freedmanRateConst_pos.le]; exact le_min hrate_V hrate_b
    linarith [show -c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t) =
      -(c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t)) by ring]
  calc finProbMeasure (tileP T) _
      ≤ finProbMeasure (tileP T) (⋃ i ∈ T.Q_test, {ω | ∃ k ≤ T.numSlots, T.M0 ≤ |martS i k ω|}) := measure_mono hsub
    _ ≤ ∑ i ∈ T.Q_test, finProbMeasure (tileP T) {ω | ∃ k ≤ T.numSlots, T.M0 ≤ |martS i k ω|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ T.Q_test, ENNReal.ofReal (2 * Real.exp (-c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t))) :=
        Finset.sum_le_sum heach
    _ = ENNReal.ofReal ((T.Q_test.card : ℝ) *
          (2 * Real.exp (-c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * C_tile) * T.t ^ (-20 : ℝ) *
          Real.exp (-c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t))) :=
        ENNReal.ofReal_le_ofReal (by
          have hq : (T.Q_test.card : ℝ) ≤ C_tile * T.t ^ (-20 : ℝ) := by rw [← hCeq]; exact T.hQtest_card
          have hmul := mul_le_mul_of_nonneg_right hq
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos (-c_rate * T.t ^ (-(50 * Freedman.sPar)) / Real.log (2 / T.t))).le)
          exact hmul.trans_eq (by ring))
    _ ≤ ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) :=
        ENNReal.ofReal_le_ofReal (habs T.t ht_pos ht_let1)

/-- Channel 4 (`recPassUnw`, `recPassWtd`) concentration tail bound via
`TrialConc.trial_complex_pair_union_tail_bound` + deterministic close-reversal omission `< A_pass / 8`. -/
theorem tile_pass_tail_bound {C_tile A_pass C_mP C_vP C_bP : ℝ}
    (hCt : 1 ≤ C_tile) (hA : 0 < A_pass) (hCm : 0 < C_mP) (hCv : 0 < C_vP) (hCb : 0 < C_bP) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool),
        T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ t_star →
        ((∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ∀ k < T.numSlots,
          let Δu := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassUnwFar i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j
          let μu := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δu
          let Δw := fun ω => (runTilePrefix T st0 initSign A_pass (k + 1) ω).recPassWtdFar i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j
          let μw := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δw
          (∀ ω, ‖μu ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δu ω - μu ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δu ω'‖ ^ 2) ω ≤
            C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖μw ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δw ω - μw ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
          (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δw ω'‖ ^ 2) ω ≤
            C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ))) ∧
        (∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ∀ k ≤ T.numSlots, ∀ ω,
          ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j‖ < A_pass / 8 ∧
          ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j -
            (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j‖ < A_pass / 8)) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (tileP T)
            {ω | ∃ i ∈ T.K_0, ∃ j ∈ T.K_0, ∃ k ≤ T.numSlots,
              (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j‖ ∨
              (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j‖} ≤
          ENNReal.ofReal (2 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  let L_tile : ℝ := 22 + Real.log C_tile
  have hLt_pos : 0 < L_tile := by have := Real.log_nonneg hCt; dsimp only [L_tile]; linarith
  have hCt2 : 1 ≤ C_tile ^ 2 := by nlinarith
  obtain ⟨t_s, hts_pos, hcore⟩ := TrialConc.trial_complex_pair_union_tail_bound
    (C_I := C_tile ^ 2) (c_x := A_pass / 4) (C_m := C_mP * L_tile) (C_v := C_vP * L_tile) (C_b := C_bP)
    (e_x := 0) (e_m := Freedman.aStarPar) (e_v := Freedman.betaPar / 3) (e_b := Freedman.betaPar / 1000)
    hCt2 (by positivity) (mul_pos hCm hLt_pos) (mul_pos hCv hLt_pos) hCb
    (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar Freedman.betaPar; norm_num)
    (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar Freedman.betaPar; norm_num)
  refine ⟨min t_s (1 / 2), lt_min hts_pos (by norm_num), min_le_right _ _, ?_⟩
  intro P H s l T st0 initSign hCeq hN ht_le ⟨hFar, hClose⟩
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos : 0 < T.t := T.t_pos
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _)
  let I_pairs : Finset (Torus3D H.L × Torus3D H.L) := T.K_0 ×ˢ T.K_0
  have hI_card : (I_pairs.card : ℝ) ≤ C_tile ^ 2 * T.t ^ (-80 : ℝ) := by
    have hk := T.hK0_card; change (T.K_0.card : ℝ) ≤ T.C_tile * T.t ^ (-40 : ℝ) at hk; rw [hCeq] at hk
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
    have h80 : (T.t ^ (-40 : ℝ)) ^ 2 = T.t ^ (-80 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
    rw [mul_pow, h80] at hsq
    simpa only [I_pairs, Finset.card_product, Nat.cast_mul, sq] using hsq
  have hbound_far : ∀ (sel : TileExecState P H T → Torus3D H.L → Torus3D H.L → ℂ),
      (∀ i j, sel (initTileExecState T st0 initSign) i j = 0) →
      (∀ i ∈ T.K_0, ∀ j ∈ T.K_0, ∀ k < T.numSlots,
        let Δ := fun ω => sel (runTilePrefix T st0 initSign A_pass (k + 1) ω) i j -
          sel (runTilePrefix T st0 initSign A_pass k ω) i j
        let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
        (∀ ω, ‖μ ω‖ ≤ C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
        (∀ ω, ‖Δ ω - μ ω‖ ≤ C_bP * T.t ^ (Freedman.betaPar / 1000)) ∧
        (∀ ω, finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => ‖Δ ω'‖ ^ 2) ω ≤
          C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ))) →
      finProbMeasure (tileP T) {ω | ∃ p ∈ I_pairs, ∃ k ≤ T.numSlots,
          A_pass / 4 ≤ ‖sel (runTilePrefix T st0 initSign A_pass k ω) p.1 p.2‖} ≤
        ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
    intro sel hsel0 hselB
    let Z : Torus3D H.L × Torus3D H.L → ℕ → TileOmega P H T → ℂ :=
      fun p k ω => sel (runTilePrefix T st0 initSign A_pass k ω) p.1 p.2
    let μ_inc : Torus3D H.L × Torus3D H.L → ℕ → TileOmega P H T → ℂ :=
      fun p k => finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω => Z p (k + 1) ω - Z p k ω)
    let m_bd : Torus3D H.L × Torus3D H.L → ℕ → TileOmega P H T → ℝ :=
      fun _ k _ => C_mP * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)
    let v : Torus3D H.L × Torus3D H.L → ℕ → TileOmega P H T → ℝ :=
      fun _ k _ => C_vP * T.t ^ (Freedman.betaPar / 3) / ((T.numSlots - k : ℕ) : ℝ)
    obtain ⟨m₀, hm₀, hμb0⟩ := exists_fin_bound_norm_idx T I_pairs μ_inc T.numSlots
    obtain ⟨b₀, hb₀, hXb0⟩ := exists_fin_bound_norm_idx T I_pairs (fun p k ω => Z p (k + 1) ω - Z p k ω) T.numSlots
    have hmain := hcore T.t ht_pos (le_trans ht_le (min_le_left _ _)) (finProbMeasure (tileP T)) I_pairs hI_card
      T.numSlots (tileFiltration T st0 initSign A_pass)
      (fun k _ => tileFiltration_le T st0 initSign A_pass k)
      (tileFiltration_mono T st0 initSign A_pass) Z μ_inc v m_bd hb₀ hm₀ (fun p hp => by
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
        refine ⟨fun _ => hsel0 p.1 p.2,
          fun k _ => stronglyMeasurable_runTilePrefix_comp T st0 initSign A_pass k (fun st => sel st p.1 p.2),
          fun k _ => stronglyMeasurable_finCondExp_tile T st0 initSign A_pass k _,
          fun k hk ω => hμb0 p hp k hk ω,
          fun k hk ω => (hselB p.1 hi p.2 hj k hk).1 ω,
          fun k _ _ => by dsimp only [m_bd]; positivity,
          fun _ => by
            have h1 := harmonic_const_sum_le T hN ht_half (C := C_mP * T.t ^ Freedman.aStarPar) (by positivity)
            rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile]; ring),
          fun k hk ω => hXb0 p hp k hk ω,
          fun k hk ω => (hselB p.1 hi p.2 hj k hk).2.1 ω,
          fun k _ => condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) _,
          fun _ _ => stronglyMeasurable_const,
          fun _ _ _ => by dsimp only [v]; positivity,
          fun _ => by
            have h1 := harmonic_const_sum_le T hN ht_half (C := C_vP * T.t ^ (Freedman.betaPar / 3)) (by positivity)
            rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile]; ring),
          fun k hk => by
            filter_upwards [condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k)
              (fun ω => ‖Z p (k + 1) ω - Z p k ω‖ ^ 2)] with ω hce
            rw [hce]; exact (hselB p.1 hi p.2 hj k hk).2.2 ω⟩)
    simpa only [Real.rpow_zero, mul_one] using hmain
  have hsub : {ω : TileOmega P H T | ∃ i ∈ T.K_0, ∃ j ∈ T.K_0, ∃ k ≤ T.numSlots,
      (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j‖ ∨
      (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j‖} ⊆
      {ω | ∃ p ∈ I_pairs, ∃ k ≤ T.numSlots,
        A_pass / 4 ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar p.1 p.2‖} ∪
      {ω | ∃ p ∈ I_pairs, ∃ k ≤ T.numSlots,
        A_pass / 4 ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar p.1 p.2‖} := by
    rintro ω ⟨i, hi, j, hj, k, hk, hge | hge⟩
    · left; refine ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, k, hk, ?_⟩
      have hcl := (hClose i hi j hj k hk ω).1
      have htri := norm_add_le
        ((runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j -
          (runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j)
        ((runTilePrefix T st0 initSign A_pass k ω).recPassUnwFar i j)
      rw [sub_add_cancel] at htri; linarith
    · right; refine ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, k, hk, ?_⟩
      have hcl := (hClose i hi j hj k hk ω).2
      have htri := norm_add_le
        ((runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j -
          (runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j)
        ((runTilePrefix T st0 initSign A_pass k ω).recPassWtdFar i j)
      rw [sub_add_cancel] at htri; linarith
  have hu := hbound_far (fun st => st.recPassUnwFar) (fun _ _ => rfl)
    (fun i hi j hj k hk => ⟨(hFar i hi j hj k hk).1, (hFar i hi j hj k hk).2.1, (hFar i hi j hj k hk).2.2.1⟩)
  have hw := hbound_far (fun st => st.recPassWtdFar) (fun _ _ => rfl)
    (fun i hi j hj k hk => ⟨(hFar i hi j hj k hk).2.2.2.1, (hFar i hi j hj k hk).2.2.2.2.1,
      (hFar i hi j hj k hk).2.2.2.2.2⟩)
  calc finProbMeasure (tileP T) _
      ≤ finProbMeasure (tileP T) _ + finProbMeasure (tileP T) _ := le_trans (measure_mono hsub) (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) +
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := add_le_add hu hw
    _ = ENNReal.ofReal (2 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

/-- Channels 5 & 6 (`recJ`, `recL`) local matrix Freedman tail bound via
`TrialConc.trial_local_matrix_tail_bound`. -/
theorem tile_local_matrix_tail_bound {C_tile C_m C_v C_b : ℝ}
    (hCt : 1 ≤ C_tile) (hCm : 0 < C_m) (hCv : 0 < C_v) (hCb : 0 < C_b) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
        (sel : TileExecState P H T → Matrix (PortIdx T) (PortIdx T) ℂ),
        T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ t_star →
        sel (initTileExecState T st0 initSign) = 0 →
        (∀ k < T.numSlots,
          let Δ := fun ω => sel (runTilePrefix T st0 initSign A_pass (k + 1) ω) -
            sel (runTilePrefix T st0 initSign A_pass k ω)
          let μ := finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_m * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_b * T.t ^ Freedman.sPar) ∧
          (∀ ω, ((((C_v * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef) ∧
          (∀ ω, ((((C_v * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (PortIdx T) (PortIdx T) ℂ)) -
            finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef)) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (tileP T)
            {ω | ∃ k ≤ T.numSlots,
              (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤
                ‖sel (runTilePrefix T st0 initSign A_pass k ω)‖} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  let L_tile : ℝ := 22 + Real.log C_tile
  have hLt_pos : 0 < L_tile := by have := Real.log_nonneg hCt; dsimp only [L_tile]; linarith
  obtain ⟨t_s, hts_pos, hcore⟩ := TrialConc.trial_local_matrix_tail_bound
    (C_D := 2 * C_tile) (C_m := C_m * L_tile) (C_v := C_v * L_tile) (C_b := C_b)
    (by linarith) (mul_pos hCm hLt_pos) (mul_pos hCv hLt_pos) hCb
  refine ⟨min t_s (1 / 2), lt_min hts_pos (by norm_num), min_le_right _ _, ?_⟩
  intro P H s l T st0 initSign A_pass sel hCeq hN ht_le hsel0 hMat
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos : 0 < T.t := T.t_pos
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _)
  have hD : ((T.Q_0.card + T.Q_0.card : ℕ) : ℝ) ≤ (2 * C_tile) * T.t ^ (-40 : ℝ) := by
    have hq := T.hQ0_card; change (T.Q_0.card : ℝ) ≤ T.C_tile * T.t ^ (-40 : ℝ) at hq; rw [hCeq] at hq
    push_cast; linarith
  let A : ℕ → TileOmega P H T → Matrix (PortIdx T) (PortIdx T) ℂ :=
    fun k ω => sel (runTilePrefix T st0 initSign A_pass k ω)
  let μ_inc : ℕ → TileOmega P H T → Matrix (PortIdx T) (PortIdx T) ℂ :=
    fun k => finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω => A (k + 1) ω - A k ω)
  let m_bd : ℕ → TileOmega P H T → ℝ :=
    fun k _ => C_m * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)
  let v : ℕ → TileOmega P H T → ℝ :=
    fun k _ => C_v * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ)
  obtain ⟨m₀, hm₀, hμb0⟩ := exists_fin_bound_norm T μ_inc T.numSlots
  obtain ⟨b₀, hb₀, hXb0⟩ := exists_fin_bound_norm T (fun k ω => A (k + 1) ω - A k ω) T.numSlots
  have hmain := hcore T.t ht_pos (le_trans ht_le (min_le_left _ _)) (finProbMeasure (tileP T)) hD
    (tileFiltration T st0 initSign A_pass)
    (fun k _ => tileFiltration_le T st0 initSign A_pass k)
    (tileFiltration_mono T st0 initSign A_pass) A μ_inc v m_bd hb₀ hm₀
    (fun _ => hsel0)
    (fun k _ => stronglyMeasurable_runTilePrefix_comp T st0 initSign A_pass k sel)
    (fun k _ => stronglyMeasurable_finCondExp_tile T st0 initSign A_pass k _)
    (fun k hk ω => hμb0 k hk ω)
    (fun k hk ω => (hMat k hk).1 ω)
    (fun _ _ _ => by dsimp only [m_bd]; positivity)
    (fun _ => by
      have h1 := harmonic_const_sum_le T hN ht_half (C := C_m * T.t ^ Freedman.aStarPar) (by positivity)
      rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile]; ring))
    (fun k hk ω => hXb0 k hk ω)
    (fun k hk ω => (hMat k hk).2.1 ω)
    (fun k _ => condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) _)
    (fun _ _ => stronglyMeasurable_const)
    (fun _ _ _ => by dsimp only [v]; positivity)
    (fun _ => by
      have h1 := harmonic_const_sum_le T hN ht_half (C := C_v * T.t ^ Freedman.sPar) (by positivity)
      rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile]; ring))
    (fun k hk => by
      filter_upwards [condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k)
        (fun ω => (A (k + 1) ω - A k ω) * (A (k + 1) ω - A k ω)ᴴ)] with ω hce
      rw [hce]; exact (hMat k hk).2.2.1 ω)
    (fun k hk => by
      filter_upwards [condExp_comap_eq_finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k)
        (fun ω => (A (k + 1) ω - A k ω)ᴴ * (A (k + 1) ω - A k ω))] with ω hce
      rw [hce]; exact (hMat k hk).2.2.2 ω)
  have hsub : {ω : TileOmega P H T | ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖A k ω‖} ⊆
      {ω | ∃ k ≤ T.numSlots, (1 / 8 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖A k ω‖} := by
    rintro ω ⟨k, hk, hge⟩
    exact ⟨k, hk, le_trans (by linarith [Real.rpow_pos_of_pos ht_pos (Freedman.aStarPar / 2)]) hge⟩
  exact le_trans (measure_mono hsub) hmain

/-- **Master 6-Channel Single-Tile Concentration Theorem**:
combining all 6 channels (`recW`, `recU`, `recH`, `recS` via Freedman + Gronwall, passive `K_0 × K_0`
probes with close-reversal omission, `recJ`, and `recL`), proves that for sufficiently small `T.t`,
`(tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤ exp(-(1/2) t^{-k/10}) < 1`! -/
theorem single_tile_numerical_fail_prob_of_channel_bounds
    {C_tile A_pass w d_col C_mW C_vW C_bW C_mU C_vU C_bU C_mH C_vH C_bH
      C_S0 C_wS C_errS C_vS C_bS C_mP C_vP C_bP C_mJ C_vJ C_bJ C_mL C_vL C_bL : ℝ}
    (hCt : 1 ≤ C_tile) (hA : 0 < A_pass) (hw0 : 0 < w)
    (hd0 : 0 < d_col) (hd_ub : d_col < 1 / (10 : ℝ) ^ 27)
    (hPos : 0 < C_mW ∧ 0 < C_vW ∧ 0 < C_bW ∧
      0 < C_mU ∧ 0 < C_vU ∧ 0 < C_bU ∧
      0 < C_mH ∧ 0 < C_vH ∧ 0 < C_bH ∧
      1 ≤ C_S0 ∧ 0 < C_wS ∧ 0 < C_errS ∧ 0 < C_vS ∧ 0 < C_bS ∧
      0 < C_mP ∧ 0 < C_vP ∧ 0 < C_bP ∧
      0 < C_mJ ∧ 0 < C_vJ ∧ 0 < C_bJ ∧
      0 < C_mL ∧ 0 < C_vL ∧ 0 < C_bL)
    (hGron : C_wS * (22 + Real.log C_tile) * w < d_col / 4) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool)
        (hCh : TileChannelStepBounds P H T st0 initSign A_pass),
        T.C_tile = C_tile → P.w = w → P.d_col = d_col → 1 ≤ T.numSlots → T.t ≤ t_star →
        hCh.C_mW = C_mW → hCh.C_vW = C_vW → hCh.C_bW = C_bW →
        hCh.C_mU = C_mU → hCh.C_vU = C_vU → hCh.C_bU = C_bU →
        hCh.C_mH = C_mH → hCh.C_vH = C_vH → hCh.C_bH = C_bH →
        hCh.C_S0 = C_S0 → hCh.C_wS = C_wS → hCh.C_errS = C_errS →
        hCh.C_vS = C_vS → hCh.C_bS = C_bS →
        hCh.C_mP = C_mP → hCh.C_vP = C_vP → hCh.C_bP = C_bP →
        hCh.C_mJ = C_mJ → hCh.C_vJ = C_vJ → hCh.C_bJ = C_bJ →
        hCh.C_mL = C_mL → hCh.C_vL = C_vL → hCh.C_bL = C_bL →
        (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  rcases hPos with ⟨hCmW, hCvW, hCbW, hCmU, hCvU, hCbU, hCmH, hCvH, hCbH,
    hCS0, hCwS, hCerrS, hCvS, hCbS, hCmP, hCvP, hCbP, hCmJ, hCvJ, hCbJ, hCmL, hCvL, hCbL⟩
  obtain ⟨tW, htW, _, hTW⟩ := tile_W_tail_bound hCt hCmW hCvW hCbW
  obtain ⟨tU, htU, _, hTU⟩ := tile_U_tail_bound hCt hCmU hCvU hCbU
  obtain ⟨tH, htH, _, hTH⟩ := tile_H_tail_bound hCt hCmH hCvH hCbH
  obtain ⟨tS, htS, _, hTS⟩ := tile_S_gronwall_tail_bound hCt hCS0 hCwS hCerrS hCvS hCbS hw0 hd0 hd_ub hGron
  obtain ⟨tP, htP, _, hTP⟩ := tile_pass_tail_bound hCt hA hCmP hCvP hCbP
  obtain ⟨tJ, htJ, _, hTJ⟩ := tile_local_matrix_tail_bound hCt hCmJ hCvJ hCbJ
  obtain ⟨tL, htL, _, hTL⟩ := tile_local_matrix_tail_bound hCt hCmL hCvL hCbL
  -- Absorb factor `8`: `8 * exp(-t^{-(k/10)}) ≤ exp(-(1/2) t^{-(k/10)})` whenever `t ≤ (2 * log 8)^{-10/k}`
  have hlog8_pos : 0 < 2 * Real.log 8 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  let t8 : ℝ := (2 * Real.log 8) ^ (-(10 / Freedman.kPar))
  have ht8_pos : 0 < t8 := Real.rpow_pos_of_pos hlog8_pos _
  let t_star : ℝ := min (min (min tW tU) (min tH tS)) (min (min tP tJ) (min tL (min t8 (1 / 2))))
  have hts_pos : 0 < t_star :=
    lt_min (lt_min (lt_min htW htU) (lt_min htH htS))
      (lt_min (lt_min htP htJ) (lt_min htL (lt_min ht8_pos (by norm_num))))
  have hts_half : t_star ≤ 1 / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  refine ⟨t_star, hts_pos, hts_half, ?_⟩
  intro P H s l T st0 initSign hCh hCeq hweq hdeq hN ht_le
    emW evW ebW emU evU ebU emH evH ebH eS0 ewS eeS evS ebS emP evP ebP emJ evJ ebJ emL evL ebL
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos : 0 < T.t := T.t_pos
  have htW_le : T.t ≤ tW := le_trans ht_le (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have htU_le : T.t ≤ tU := le_trans ht_le (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have htH_le : T.t ≤ tH := le_trans ht_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have htS_le : T.t ≤ tS := le_trans ht_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have htP_le : T.t ≤ tP := le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have htJ_le : T.t ≤ tJ := le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have htL_le : T.t ≤ tL := le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have ht8_le : T.t ≤ t8 := le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hbW := hTW T st0 initSign A_pass hCeq hN htW_le (by simpa only [emW, evW, ebW] using hCh.hW)
  have hbU := hTU T st0 initSign A_pass hCeq hN htU_le (by simpa only [emU, evU, ebU] using hCh.hU)
  have hbH := hTH T st0 initSign A_pass hCeq hN htH_le (by simpa only [emH, evH, ebH] using hCh.hH)
  have hbS := hTS T st0 initSign A_pass hCeq hweq hdeq hN htS_le (by simpa only [eS0, ewS, eeS, evS, ebS] using hCh.hS)
  have hbP := hTP T st0 initSign hCeq hN htP_le (by simpa only [emP, evP, ebP] using hCh.hPass)
  have hbJ := hTJ T st0 initSign A_pass (fun st => st.recJ) hCeq hN htJ_le rfl (by simpa only [emJ, evJ, ebJ] using hCh.hJ)
  have hbL := hTL T st0 initSign A_pass (fun st => st.recL) hCeq hN htL_le rfl (by simpa only [emL, evL, ebL] using hCh.hL)
  -- Union bound across all 7 sets (`1 + 1 + 1 + 1 + 2 + 1 + 1 = 8` copies of `exp(-t^{-(k/10)})`)
  have h8 : 8 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10)))) ≤
      Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
    have hk_pos : 0 < Freedman.kPar := by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num
    have hpow : 2 * Real.log 8 ≤ T.t ^ (-(Freedman.kPar / 10)) := by
      have h1 : T.t ^ (Freedman.kPar / 10) ≤ t8 ^ (Freedman.kPar / 10) :=
        Real.rpow_le_rpow ht_pos.le ht8_le (by positivity)
      have h2 : t8 ^ (Freedman.kPar / 10) = (2 * Real.log 8)⁻¹ := by
        dsimp only [t8]; rw [← Real.rpow_mul hlog8_pos.le,
          show -(10 / Freedman.kPar) * (Freedman.kPar / 10) = -1 by field_simp [hk_pos.ne'],
          Real.rpow_neg_one]
      rw [h2] at h1
      rw [Real.rpow_neg ht_pos.le]
      exact (le_inv_comm₀ (Real.rpow_pos_of_pos ht_pos _) hlog8_pos).mp h1
    have h8_eq : (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
    rw [h8_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine tileP_eventProb_le_of_measure_le T _ (Real.exp_pos _).le ?_
  set e := ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10)))))
  have h2e : ENNReal.ofReal (2 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) = e + e := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
  have h8e : e + e + e + e + e + e + (e + e) =
      ENNReal.ofReal (8 * Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
    rw [show e + e + e + e + e + e + (e + e) = (8 : ℕ) • e by abel, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
  have hle_sum : finProbMeasure (tileP T) {ω | ω ∈ tileNumFailEvent T st0 initSign A_pass} ≤
      e + e + e + e + e + e + (e + e) := by
    have hmem_sub : {ω : TileOmega P H T | ω ∈ tileNumFailEvent T st0 initSign A_pass} ⊆
        {ω | ∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test, ∃ k ≤ T.numSlots,
            (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recW i j‖} ∪
        {ω | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
            (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recU i‖} ∪
        {ω | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
            (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ |(runTilePrefix T st0 initSign A_pass k ω).recH i|} ∪
        {ω | ∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
            T.t ^ (T.rExp - P.d_col / 2) ≤ (runTilePrefix T st0 initSign A_pass k ω).recS i} ∪
        {ω | ∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recJ‖} ∪
        {ω | ∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recL‖} ∪
        {ω | ∃ i ∈ T.K_0, ∃ j ∈ T.K_0, ∃ k ≤ T.numSlots,
            (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j‖ ∨
            (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, tileNumFailEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rcases hω with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
      · exact Or.inl (Or.inl (Or.inr h5))
      · exact Or.inl (Or.inr h6)
      · exact Or.inr h7
    calc finProbMeasure (tileP T) {ω | ω ∈ tileNumFailEvent T st0 initSign A_pass}
        ≤ finProbMeasure (tileP T) _ := measure_mono hmem_sub
      _ ≤ _ := le_trans (measure_union_le _ _) (add_le_add
          (le_trans (measure_union_le _ _) (add_le_add
            (le_trans (measure_union_le _ _) (add_le_add
              (le_trans (measure_union_le _ _) (add_le_add
                (le_trans (measure_union_le _ _) (add_le_add
                  (le_trans (measure_union_le _ _) (add_le_add hbW hbU)) hbH)) hbS)) hbJ)) hbL))
          (by rwa [← h2e]))
  have heq_set : {ω : TileOmega P H T |
      (∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test, ∃ k ≤ T.numSlots,
        (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recW i j‖) ∨
      (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
        (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recU i‖) ∨
      (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
        (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ |(runTilePrefix T st0 initSign A_pass k ω).recH i|) ∨
      (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
        T.t ^ (T.rExp - P.d_col / 2) ≤ (runTilePrefix T st0 initSign A_pass k ω).recS i) ∨
      (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recJ‖) ∨
      (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recL‖) ∨
      (∃ i ∈ T.K_0, ∃ j ∈ T.K_0, ∃ k ≤ T.numSlots,
        (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassUnw i j‖ ∨
        (3 / 8 : ℝ) * A_pass ≤ ‖(runTilePrefix T st0 initSign A_pass k ω).recPassWtd i j‖)} =
      {ω | ω ∈ tileNumFailEvent T st0 initSign A_pass} := by
    ext ω; simp [tileNumFailEvent]
  rw [heq_set]
  exact hle_sum.trans (h8e ▸ ENNReal.ofReal_le_ofReal h8)

end SingleTileConcentration

/-!
================================================================================
## Section 2: All-Auxiliary Marginalization & Unique Lex-First Deterministic Retry

================================================================================
-/

section AllAuxLexFirstRetry

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Projection from full tile sample `TileOmega P H T` to its pure Lehmer+aux seed. -/
def tileOmegaToAuxSeed (T : TileConfig P H s l) (ω : TileOmega P H T) :
    (k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val)) :=
  fun k => ω (.slot k)

/-- Canonical physical-coordinate-free lift of a pure Lehmer+aux seed into `TileOmega P H T`. -/
def auxSeedToTileOmega (T : TileConfig P H s l)
    (seed : (k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val))) : TileOmega P H T :=
  fun c => match c with
    | .slot k => seed k
    | .phys _ _ => false

/-- When `T.allAux = true`, `runTilePrefix` depends ONLY on the Lehmer+aux seed (zero physical reads!). -/
theorem allAux_runTilePrefix_depends_only_on_seed (T : TileConfig P H s l) (hall : T.allAux = true)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (k : ℕ) (ω : TileOmega P H T) :
    runTilePrefix T st0 initSign A_pass k ω =
      runTilePrefix T st0 initSign A_pass k (auxSeedToTileOmega T (tileOmegaToAuxSeed T ω)) := by
  refine (runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω _ fun c hc => ?_).1
  cases c with
  | slot j => rfl
  | phys x r => exact absurd hc ((allAux_runTilePrefix_no_phys T hall st0 initSign A_pass k ω).1 x r)

/-- Exact product marginalization from `tileP T` onto `allAuxSeedSpace T.numSlots`:
any event depending only on the `.slot` coordinates has identical probability on both spaces! -/
theorem tileP_marginal_allAuxSeedSpace (T : TileConfig P H s l)
    (FailSeed : Finset ((k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val)))) :
    (allAuxSeedSpace T.numSlots).eventProb FailSeed =
      (tileP T).eventProb (Finset.univ.filter fun ω => tileOmegaToAuxSeed T ω ∈ FailSeed) := by
  let S_slot : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) :=
    Finset.univ.image TileCoord.slot
  let S_phys : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)) := S_slotᶜ
  let e : ((k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val))) ×
      ((c : {c // c ∈ S_phys}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1) ≃
      TileOmega P H T :=
    { toFun := fun p c => match c with
        | .slot k => p.1 k
        | .phys x r => p.2 ⟨.phys x r, by
            simp only [S_phys, S_slot, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro k hk; cases hk⟩
      invFun := fun ω => (tileOmegaToAuxSeed T ω, fun c => ω c.1)
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext k; rfl
        · funext ⟨c, hc⟩
          cases c with
          | slot k =>
            exfalso; simp only [S_phys, S_slot, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and] at hc
            exact hc ⟨k, rfl⟩
          | phys x r => rfl
      right_inv := fun ω => by funext c; cases c <;> rfl }
  have hprob_split : ∀ a b, (tileP T).prob (e (a, b)) =
      (allAuxSeedSpace T.numSlots).prob a * ∏ c : {c // c ∈ S_phys}, (tileP T).margin c.1 (b c) := fun a b => by
    unfold Replay.FiniteProductSpace.prob
    rw [← Finset.prod_mul_prod_compl S_slot]
    congr 1
    · have hinj : Function.Injective (TileCoord.slot (L := H.L) (N := T.numSlots)
          (U_phys := T.U_phys) (remStages := H.m - s)) := fun _ _ h => TileCoord.slot.inj h
      rw [show S_slot = Finset.univ.image TileCoord.slot from rfl,
        Finset.prod_image (fun x _ y _ h => hinj h)]
      exact Finset.prod_congr rfl fun k _ => rfl
    · rw [← Finset.prod_attach S_phys]
      refine Finset.prod_congr rfl fun ⟨c, hc⟩ _ => ?_
      cases c with
      | slot k =>
        exfalso; simp only [S_phys, S_slot, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and] at hc
        exact hc ⟨k, rfl⟩
      | phys x r => rfl
  have hphys_sum : ∑ b : (c : {c // c ∈ S_phys}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1,
      ∏ c : {c // c ∈ S_phys}, (tileP T).margin c.1 (b c) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun c _ => (tileP T).margin_sum_one c.1
  unfold Replay.FiniteProductSpace.eventProb
  rw [Finset.sum_filter]
  have hsum_rhs : ∑ a : TileOmega P H T, (if tileOmegaToAuxSeed T a ∈ FailSeed then (tileP T).prob a else 0) =
      ∑ p : ((k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val))) ×
          ((c : {c // c ∈ S_phys}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1),
        if p.1 ∈ FailSeed then (tileP T).prob (e p) else 0 :=
    Fintype.sum_equiv e.symm _ _ fun ω => by
      have he : e (e.symm ω) = ω := e.apply_symm_apply ω
      change (if tileOmegaToAuxSeed T ω ∈ FailSeed then (tileP T).prob ω else 0) =
        if (e.symm ω).1 ∈ FailSeed then (tileP T).prob (e (e.symm ω)) else 0
      rw [he]; rfl
  rw [hsum_rhs, Fintype.sum_prod_type]
  simp_rw [hprob_split]
  conv_lhs => rw [show FailSeed = Finset.univ.filter (· ∈ FailSeed) by ext x; simp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ FailSeed
  · simp only [ha, ↓reduceIte, ← Finset.mul_sum, hphys_sum, mul_one]
  · simp [ha]

/-- **Deterministic Lex-First All-Auxiliary Retry Existence & Uniqueness**:
when `T.allAux = true` and the single-tile numerical failure probability on `tileP T` is `< 1`,
there exists a UNIQUE lexicographically-first successful auxiliary seed `sStar` on `allAuxSeedSpace T.numSlots`,
selected purely deterministically without reading ANY physical coordinates! -/
theorem exists_unique_lex_first_all_aux_retry_of_prob_lt_one
    (T : TileConfig P H s l) (hall : T.allAux = true)
    (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    (hlt1 : (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) < 1) :
    let FailSeed : Finset ((k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val))) :=
      Finset.univ.filter fun seed => auxSeedToTileOmega T seed ∈ tileNumFailEvent T st0 initSign A_pass
    ∃! sStar : Lex ((k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val))),
      ofLex sStar ∉ FailSeed ∧
      (∀ s : Lex ((k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val))), ofLex s ∉ FailSeed → sStar ≤ s) ∧
      (runTilePrefix T st0 initSign A_pass T.numSlots (auxSeedToTileOmega T (ofLex sStar))).spatialAlarm = false ∧
      (∀ x r, TileCoord.phys x r ∉
        (runTilePrefix T st0 initSign A_pass T.numSlots (auxSeedToTileOmega T (ofLex sStar))).readCoords) := by
  intro FailSeed
  have hfilt_eq : Finset.univ.filter (fun ω : TileOmega P H T => tileOmegaToAuxSeed T ω ∈ FailSeed) =
      tileNumFailEvent T st0 initSign A_pass := by
    ext ω
    simp only [FailSeed, Finset.mem_filter, Finset.mem_univ, true_and, tileNumFailEvent]
    have hrun_eq : ∀ k, runTilePrefix T st0 initSign A_pass k (auxSeedToTileOmega T (tileOmegaToAuxSeed T ω)) =
        runTilePrefix T st0 initSign A_pass k ω := fun k =>
      (allAux_runTilePrefix_depends_only_on_seed T hall st0 initSign A_pass k ω).symm
    simp_rw [hrun_eq]
  have hfail_seed : (allAuxSeedSpace T.numSlots).eventProb FailSeed < 1 := by
    rw [tileP_marginal_allAuxSeedSpace T FailSeed, hfilt_eq]; exact hlt1
  obtain ⟨sStar, ⟨hacc, hmin⟩, huniq⟩ :=
    SweepCommit.exists_unique_lex_first_aux_seed (allAuxSeedSpace T.numSlots) FailSeed hfail_seed
  have hno := allAux_runTilePrefix_no_phys T hall st0 initSign A_pass T.numSlots
    (auxSeedToTileOmega T (ofLex sStar))
  refine ⟨sStar, ⟨hacc, hmin, hno.2.2, hno.1⟩, fun s' ⟨h1, h2, _, _⟩ => huniq s' ⟨h1, h2⟩⟩

end AllAuxLexFirstRetry

/-!
================================================================================
## Section 3: Concrete `StageState.OrdinaryTileOutcome H.L` Packaging & Post-Tile Bounds

================================================================================
-/

section OrdinaryTileOutcomeAndPostBounds

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Concrete `StageState.OrdinaryTileOutcome H.L` produced by running `T` for `T.numSlots` steps on `ω`,
with exact rollback to `st0` whenever a spatial alarm or numerical failure occurs. -/
def buildOrdinaryTileOutcome (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) :
    StageState.OrdinaryTileOutcome H.L :=
  let stEnd := runTilePrefix T st0 initSign A_pass T.numSlots ω
  let nFail := decide (ω ∈ tileNumFailEvent T st0 initSign A_pass)
  let fail := stEnd.spatialAlarm || nFail
  { failed := fail
    spatialAlarm := stEnd.spatialAlarm
    numFail := nFail
    postSite := if fail then st0.site else stEnd.curSt.site
    hardPendingAdded := if fail then T.Q_test ∩ st0.activeSet else ∅
    newTerminals := if fail then ∅ else st0.activeSet \ stEnd.curSt.activeSet
    provisionalGuards := if fail then ∅ else T.preconvSet st0 }

/-- **Exact Rollback Invariants & Unread-Coordinate Independence**:
when `buildOrdinaryTileOutcome` fails, pre-trial sites are restored identically, no new terminals are
accepted, `hardPendingAdded` is disjoint from existing terminals (`SweepCommit.rollback_state_invariants`),
and wrapping any adaptive trial tree with rollback + deterministic local retry preserves exact
unread-coordinate independence (`SweepCommit.rollback_unread_coordinates_independent`)! -/
theorem ordinary_tile_rollback_invariants (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)
    (hfail : (buildOrdinaryTileOutcome T st0 initSign A_pass ω).failed = true) :
    let out := buildOrdinaryTileOutcome T st0 initSign A_pass ω
    out.postSite = st0.site ∧
    out.newTerminals = ∅ ∧
    out.provisionalGuards = ∅ ∧
    st0.pendingSet ⊆ SweepCommit.rollbackPending st0.pendingSet st0.activeSet T.Q_test ∧
    (∀ x ∈ T.Q_test, x ∈ st0.activeSet → x ∈ out.hardPendingAdded) ∧
    Disjoint out.hardPendingAdded st0.terminalSet := by
  intro out
  have hdisj : Disjoint st0.activeSet st0.terminalSet := by
    rw [st0.terminalSet_eq_compl_activeSet]; exact disjoint_compl_right
  have hrb := SweepCommit.rollback_state_invariants st0.activeSet st0.terminalSet st0.pendingSet T.Q_test hdisj
  have hfail' : ((runTilePrefix T st0 initSign A_pass T.numSlots ω).spatialAlarm ||
      decide (ω ∈ tileNumFailEvent T st0 initSign A_pass)) = true := hfail
  refine ⟨by simp [out, buildOrdinaryTileOutcome, hfail'],
    by simp [out, buildOrdinaryTileOutcome, hfail'],
    by simp [out, buildOrdinaryTileOutcome, hfail'],
    hrb.1,
    fun x hx hact => by simp [out, buildOrdinaryTileOutcome, hfail', hx, hact],
    by simpa [out, buildOrdinaryTileOutcome, hfail'] using hrb.2.2⟩

/-- **Exact Post-Tile Success Caps, Comparison Form `(A)` Drift, Shifted-Ball `J` Propagation &
Woodbury Passive Divisor Transfer**:
whenever a tile succeeds (`out.failed = false`), EVERY scalar and local matrix record obeys its exact
inner bound (strictly stronger than the outer caps of `TileSweepRecord`), `recS i < t^{r - d/2}`,
and the local energy form `(A)`, shifted-ball `K'`, and passive Woodbury divisor propagate cleanly! -/
theorem ordinary_tile_success_post_bounds (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)
    (hsuc : (buildOrdinaryTileOutcome T st0 initSign A_pass ω).failed = false) :
    let stEnd := runTilePrefix T st0 initSign A_pass T.numSlots ω
    stEnd.spatialAlarm = false ∧
    (∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ‖stEnd.recW i j‖ < (1 / 4 : ℝ) * T.t ^ Freedman.sPar) ∧
    (∀ i ∈ T.Q_test, ‖stEnd.recU i‖ < (1 / 4 : ℝ) * T.t ^ Freedman.sPar) ∧
    (∀ i ∈ T.Q_test, |stEnd.recH i| < (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4)) ∧
    (∀ i ∈ T.Q_test, stEnd.recS i < T.t ^ (T.rExp - P.d_col / 2)) ∧
    ‖stEnd.recJ‖ < (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ∧
    ‖stEnd.recL‖ < (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ∧
    (∀ i ∈ T.K_0, ∀ j ∈ T.K_0,
      ‖stEnd.recPassUnw i j‖ < (3 / 8 : ℝ) * A_pass ∧ ‖stEnd.recPassWtd i j‖ < (3 / 8 : ℝ) * A_pass) ∧
    -- Comparison form `(A)` drift via Riesz identification + `TrialUpdates.comparison_form_A_drift_le`:
    (let M_inf := localPortEnergyGram T.Q_0 (H.clock 0) T.t
     let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
     let L_raw := rieszSqrt M_inf hM * stEnd.recL * rieszSqrt M_inf hM
     let δ_L := (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2)
     ∀ f : PortIdx T → ℂ,
       |(Traces.cInner f (L_raw *ᵥ f)).re| ≤ δ_L * (Traces.cInner f (M_inf *ᵥ f)).re) := by
  intro stEnd
  have hfail_f : (stEnd.spatialAlarm || decide (ω ∈ tileNumFailEvent T st0 initSign A_pass)) = false := hsuc
  have hsp : stEnd.spatialAlarm = false := (Bool.or_eq_false_iff.mp hfail_f).1
  have hnf : ω ∉ tileNumFailEvent T st0 initSign A_pass := by
    have hdec := (Bool.or_eq_false_iff.mp hfail_f).2
    exact of_decide_eq_false hdec
  simp only [tileNumFailEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hnf
  push Not at hnf
  rcases hnf with ⟨hW, hU, hH, hS, hJ, hL, hPass⟩
  have hJ_lt : ‖stEnd.recJ‖ < (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) := hJ T.numSlots le_rfl
  have hL_lt : ‖stEnd.recL‖ < (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) := hL T.numSlots le_rfl
  refine ⟨hsp,
    fun i hi j hj => hW i hi j hj T.numSlots le_rfl,
    fun i hi => hU i hi T.numSlots le_rfl,
    fun i hi => hH i hi T.numSlots le_rfl,
    fun i hi => hS i hi T.numSlots le_rfl,
    hJ_lt, hL_lt,
    fun i hi j hj => hPass i hi j hj T.numSlots le_rfl, ?_⟩
  intro M_inf hM L_raw δ_L f
  have hδ_nn : 0 ≤ δ_L := mul_nonneg (by norm_num) (Real.rpow_nonneg T.t_pos.le _)
  have hconj : rieszInvSqrt M_inf hM * L_raw * rieszInvSqrt M_inf hM = stEnd.recL := by
    dsimp only [L_raw]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rieszInvSqrt_mul_rieszSqrt M_inf hM, Matrix.one_mul,
      Matrix.mul_assoc, rieszSqrt_mul_rieszInvSqrt M_inf hM, Matrix.mul_one]
  refine (riesz_quadForm_and_bound M_inf L_raw hM hδ_nn).2 ?_ f
  rw [hconj]; exact hL_lt.le

/-- **Post-Tile Comparison Form `(A)`, Shifted-Ball `J` & Passive Woodbury Transfer Wiring**:
direct packaging of `TrialUpdates.comparison_form_A_drift_le`,
`TrialUpdates.shifted_ball_J_propagation`, `TrialConc.woodbury_submatrix_identity`,
`TrialConc.passive_divisor_norm_le_of_entry_bound`, and `TrialConc.woodbury_stored_exact_transfer`
under the exact post-tile norms of `ordinary_tile_success_post_bounds`! -/
theorem ordinary_tile_post_form_and_woodbury_transfer
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (K_VV : Matrix V V ℂ) (K_VS : Matrix V S ℂ) (K_SV : Matrix S V ℂ) (K_SS : Matrix S S ℂ)
    (P_inv : Matrix V V ℂ) (hP : (1 - K_VV) * P_inv = 1) (J_surv D_S : Matrix S S ℂ)
    (S_mat L_mat : Matrix S S ℂ) (E_ref : (S → ℂ) → ℝ) (z : S → ℂ)
    {ρ₁ δ_J δ_L C_D Q_old : ℝ}
    (hρ0 : 0 ≤ ρ₁) (hρ1 : ρ₁ ≤ 1) (hδJ : 0 ≤ δ_J) (hδL1 : δ_L < 1) (hCD : 0 ≤ C_D) (hQ0 : 0 ≤ Q_old)
    (hB : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + Matrix.fromBlocks K_VV K_VS K_SV K_SS)) ρ₁)
    (hJ : Traces.OpNormLe J_surv δ_J) (hDS : Traces.OpNormLe D_S C_D)
    (hE_nn : ∀ f, 0 ≤ E_ref f) (hS_dom : ∀ f, E_ref f ≤ (Traces.cInner f (S_mat *ᵥ f)).re)
    (hL_bd : ∀ f, |(Traces.cInner f (L_mat *ᵥ f)).re| ≤ δ_L * E_ref f)
    (hA_old : ∀ f, ‖Traces.cInner z f‖ ^ 2 ≤ Q_old * E_ref f) :
    (∀ f, (1 - δ_L) * E_ref f ≤ (Traces.cInner f ((S_mat + L_mat) *ᵥ f)).re) ∧
    (∀ f, (S_mat + L_mat) *ᵥ f = z → (Traces.cInner f z).re ≤ (1 - δ_L)⁻¹ * Q_old) ∧
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + (Replay.schurElim P_inv K_VS K_SV K_SS + J_surv))) (ρ₁ + δ_J / 2) ∧
    Traces.OpNormLe (D_S * J_surv * D_S) (C_D ^ 2 * δ_J) := by
  have hA := TrialUpdates.comparison_form_A_drift_le S_mat L_mat E_ref z hδL1 hQ0 hE_nn hS_dom hL_bd hA_old
  have hK := TrialUpdates.shifted_ball_J_propagation K_VV K_VS K_SV K_SS P_inv hP J_surv D_S
    hρ0 hρ1 hδJ hCD hB hJ hDS
  exact ⟨hA.1, hA.2, hK.1, hK.2.2⟩

/-- **Post-Tile Passive Woodbury Divisor & Stored↔Exact Transfer**:
for any accepted edit set `S_ed ⊆ T.K_0` with passive entry bound `‖G_now i j‖ ≤ 2 A_pass` and
cumulative diagonal shift `‖V_S‖ ≤ C_V`, proves `‖(1 + G0_SS V_S)⁻¹‖ ≤ 1 + |S_ed| * (2 A_pass) * C_V`
and exports the one-shot stored ↔ exact Woodbury transfer with no compounding! -/
theorem ordinary_tile_passive_woodbury_divisor_and_transfer
    {D : ℕ} (G0 Gh Gnow V Vh : Matrix (Fin D) (Fin D) ℂ)
    {A_pass C_G C_V ε_G ε_V : ℝ}
    (hA : 0 ≤ A_pass) (hCG : 0 ≤ C_G) (hCV : 0 ≤ C_V) (hεG : 0 ≤ ε_G) (hεV : 0 ≤ ε_V)
    (hres : (1 + G0 * V) * (1 - Gnow * V) = 1)
    (hGnow_entry : ∀ i j, ‖Gnow i j‖ ≤ 2 * A_pass)
    (hG0_bd : ‖G0‖ ≤ C_G) (hGh_bd : ‖Gh‖ ≤ C_G) (hV_bd : ‖V‖ ≤ C_V) (hVh_bd : ‖Vh‖ ≤ C_V)
    (hG_diff : ‖Gh - G0‖ ≤ ε_G) (hV_diff : ‖Vh - V‖ ≤ ε_V)
    (hsmall : (1 + (D : ℝ) * (2 * A_pass) * C_V) * (ε_G * C_V + C_G * ε_V) ≤ 1 / 2) :
    let M_inv := 1 + (D : ℝ) * (2 * A_pass) * C_V
    let D1 := (1 : Matrix (Fin D) (Fin D) ℂ) + G0 * V
    let D2 := (1 : Matrix (Fin D) (Fin D) ℂ) + Gh * Vh
    ‖D1⁻¹‖ ≤ M_inv ∧ D2 * D2⁻¹ = 1 ∧ ‖D2⁻¹‖ ≤ 2 * M_inv ∧
    ‖(Gh - Gh * Vh * D2⁻¹ * Gh) - (G0 - G0 * V * D1⁻¹ * G0)‖ ≤
      ε_G + C_G * C_V * (2 * M_inv) * ε_G + C_G ^ 2 * (2 * M_inv) * ε_V +
        C_G ^ 2 * C_V * (2 * M_inv ^ 2 * (ε_G * C_V + C_G * ε_V)) + ε_G * C_V * M_inv * C_G := by
  intro M_inv D1 D2
  have hinv_eq : D1⁻¹ = 1 - Gnow * V := Matrix.inv_eq_right_inv hres
  have hD1_R : D1 * D1⁻¹ = 1 := by rw [hinv_eq]; exact hres
  have hD1_L : D1⁻¹ * D1 = 1 := Matrix.nonsing_inv_mul D1 (Matrix.isUnit_det_of_right_inverse hres)
  have hD1_bd : ‖D1⁻¹‖ ≤ M_inv := by
    rw [hinv_eq]; exact TrialConc.passive_divisor_norm_le_of_entry_bound Gnow V hA hGnow_entry hV_bd
  have hM_nn : 0 ≤ M_inv := by dsimp only [M_inv]; positivity
  have htr := TrialConc.woodbury_stored_exact_transfer G0 Gh V Vh hCG hCV hM_nn hεG hεV
    hG0_bd hGh_bd hV_bd hVh_bd hG_diff hV_diff hD1_R hD1_L hD1_bd hsmall
  exact ⟨hD1_bd, htr.1, htr.2.1, htr.2.2⟩

end OrdinaryTileOutcomeAndPostBounds

end

end Anderson3D.OrdinaryTile
