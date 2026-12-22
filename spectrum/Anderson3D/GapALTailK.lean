import Anderson3D.GapALMomentK
import Anderson3D.GapAPassTrial

/-!
# Part A, channel `L` in the potential norm: tail bound for the second record

The increments of `recLN` are summed only as long as the prefix is good (`prefixGood`: unstopped,
second record below its level). This stopped sum is a process adapted to the transcript filtration;
its one-step moments are those of `StepBd`. Freedman's inequality for five times the stopped sum
gives the level `1/20`, and below that level the stopped sum is the record itself. The run is the one over the passive set `KP T`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D Anderson3D.StageState Anderson3D.GapAL
open AndersonTools

noncomputable section

/-- `tile_local_matrix_tail_bound` for a process adapted to the transcript, at level `1/8`. -/
theorem proc_local_matrix_tail_bound {C_tile C_m C_v C_b : ℝ}
    (hCt : 1 ≤ C_tile) (hCm : 0 < C_m) (hCv : 0 < C_v) (hCb : 0 < C_b) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
        (A : ℕ → TileOmega P H T → Matrix (PortIdx T) (PortIdx T) ℂ),
        T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ t_star →
        (∀ ω, A 0 ω = 0) →
        (∀ k ≤ T.numSlots, StronglyMeasurable[tileFiltration T st0 initSign A_pass k] (A k)) →
        (∀ k < T.numSlots,
          let Δ := fun ω => A (k + 1) ω - A k ω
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
            {ω | ∃ k ≤ T.numSlots, (1 / 8 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖A k ω‖} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  let L_tile : ℝ := 22 + Real.log C_tile
  have hLt_pos : 0 < L_tile := by have := Real.log_nonneg hCt; dsimp only [L_tile]; linarith
  obtain ⟨t_s, hts_pos, hcore⟩ := TrialConc.trial_local_matrix_tail_bound
    (C_D := 2 * C_tile) (C_m := C_m * L_tile) (C_v := C_v * L_tile) (C_b := C_b)
    (by linarith) (mul_pos hCm hLt_pos) (mul_pos hCv hLt_pos) hCb
  refine ⟨min t_s (1 / 2), lt_min hts_pos (by norm_num), min_le_right _ _, ?_⟩
  intro _ P H s l T st0 initSign A_pass A hCeq hN ht_le hA0 hAm hMat
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos : 0 < T.t := T.t_pos
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _)
  have hD : ((T.Q_0.card + T.Q_0.card : ℕ) : ℝ) ≤ (2 * C_tile) * T.t ^ (-40 : ℝ) := by
    have hq := T.hQ0_card; change (T.Q_0.card : ℝ) ≤ T.C_tile * T.t ^ (-40 : ℝ) at hq; rw [hCeq] at hq
    push_cast; linarith
  let μ_inc : ℕ → TileOmega P H T → Matrix (PortIdx T) (PortIdx T) ℂ :=
    fun k => finCondExp (tileP T) (prefixTranscript T st0 initSign A_pass k) (fun ω => A (k + 1) ω - A k ω)
  let m_bd : ℕ → TileOmega P H T → ℝ :=
    fun k _ => C_m * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)
  let v : ℕ → TileOmega P H T → ℝ :=
    fun k _ => C_v * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ)
  obtain ⟨m₀, hm₀, hμb0⟩ := exists_fin_bound_norm T μ_inc T.numSlots
  obtain ⟨b₀, hb₀, hXb0⟩ := exists_fin_bound_norm T (fun k ω => A (k + 1) ω - A k ω) T.numSlots
  exact hcore T.t ht_pos (le_trans ht_le (min_le_left _ _)) (finProbMeasure (tileP T)) hD
    (tileFiltration T st0 initSign A_pass)
    (fun k _ => tileFiltration_le T st0 initSign A_pass k)
    (tileFiltration_mono T st0 initSign A_pass) A μ_inc v m_bd hb₀ hm₀ hA0 hAm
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

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

section Run

variable (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
  (A_pass : ℝ)

/-- Samples which agree on the coordinates read up to `k` have the same states up to `k`. -/
lemma runTilePrefix_eq_of_agree {k : ℕ} {ω₁ ω₂ : TileOmega P H T}
    (h : ∀ c ∈ (runTilePrefix T st0 initSign A_pass k ω₁).readCoords, ω₁ c = ω₂ c) :
    ∀ j ≤ k, runTilePrefix T st0 initSign A_pass j ω₁ = runTilePrefix T st0 initSign A_pass j ω₂ := by
  have hmono : Monotone fun j => (runTilePrefix T st0 initSign A_pass j ω₁).readCoords :=
    monotone_nat_of_le_succ fun j => stepTileExecK_readCoords_subset T A_pass ω₁ _
  exact fun j hj => (runTilePrefix_depends_on_readCoords T st0 initSign A_pass j ω₁ ω₂
    fun c hc => h c (hmono hj hc)).1

/-- The transcript determines the states up to `k`. -/
lemma runTilePrefix_eq_of_transcript {k : ℕ} {ω₁ ω₂ : TileOmega P H T}
    (h : prefixTranscript T st0 initSign A_pass k ω₂ = prefixTranscript T st0 initSign A_pass k ω₁) :
    ∀ j ≤ k, runTilePrefix T st0 initSign A_pass j ω₁ = runTilePrefix T st0 initSign A_pass j ω₂ := by
  classical
  refine runTilePrefix_eq_of_agree T st0 initSign A_pass fun c hc => ?_
  have hcyl : ω₂ ∈ Replay.FiniteProductSpace.cylinder
      (runTilePrefix T st0 initSign A_pass k ω₁).readCoords ω₁ := by
    rw [← prefixTranscript_fiber_eq_cylinder]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  exact ((Finset.mem_filter.mp hcyl).2 c hc).symm

/-- A function of the states up to `k` is measurable for the transcript. -/
lemma stronglyMeasurable_of_run {E : Type*} [TopologicalSpace E] [Zero E] (k : ℕ)
    (F : TileOmega P H T → E)
    (hF : ∀ ω₁ ω₂, (∀ j ≤ k, runTilePrefix T st0 initSign A_pass j ω₁ =
      runTilePrefix T st0 initSign A_pass j ω₂) → F ω₁ = F ω₂) :
    StronglyMeasurable[tileFiltration T st0 initSign A_pass k] F := by
  classical
  let tr := prefixTranscript T st0 initSign A_pass k
  let g : (Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c)) → E := fun t =>
    if h : ∃ ω, tr ω = t then F h.choose else 0
  have hfac : F = fun ω => g (tr ω) := by
    funext ω
    have hex : ∃ ω', tr ω' = tr ω := ⟨ω, rfl⟩
    simp only [g, dite_eq_left hex]
    exact hF _ _ (runTilePrefix_eq_of_transcript T st0 initSign A_pass hex.choose_spec)
  rw [hfac]
  exact stronglyMeasurable_comap_of_factor tr g

lemma run_stepOverride_eq (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
    (idx : Fin (T.numSlots - k)) (ξ : Bool) (u : RestU T st0 initSign A_pass k hk ω) :
    ∀ j ≤ k, runTilePrefix T st0 initSign A_pass j (stepOverride T st0 initSign A_pass k hk ω idx ξ u) =
      runTilePrefix T st0 initSign A_pass j ω := by
  refine fun j hj => (runTilePrefix_eq_of_agree T st0 initSign A_pass (k := k) (fun c hc => ?_) j hj).symm
  unfold stepOverride
  have hns : c ≠ TileCoord.slot ⟨k, hk⟩ := fun h =>
    slot_not_mem_readCoords_before T st0 initSign A_pass k ω ⟨k, hk⟩ le_rfl (h ▸ hc)
  have hnr : c ∉ stepRestCoords T st0 initSign A_pass k hk ω := fun hr =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr)).2 hc
  rw [dite_eq_right hns, dite_eq_right hnr]

/-- Good prefix of the run of the sample `ω`. -/
abbrev goodAt (k : ℕ) (ω : TileOmega P H T) : Prop :=
  prefixGood T (fun j => runTilePrefix T st0 initSign A_pass j ω) k

lemma goodAt_congr {k : ℕ} {ω₁ ω₂ : TileOmega P H T}
    (h : ∀ j ≤ k, runTilePrefix T st0 initSign A_pass j ω₁ = runTilePrefix T st0 initSign A_pass j ω₂) :
    goodAt T st0 initSign A_pass k ω₁ ↔ goodAt T st0 initSign A_pass k ω₂ := by
  unfold goodAt prefixGood
  dsimp only
  rw [h k le_rfl]
  exact and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj => by rw [h j hj])

/-- One-step bounds at a state: drift, variance, size. -/
structure StepBd (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T) (K_d K_v K_s : ℝ) : Prop where
  drift : ‖∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
      (∏ c, (tileP T).margin c.1 (u c)) •
        dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
      K_d * T.t ^ Freedman.aStarPar
  var : ∀ b : PortIdx T → ℂ,
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
      (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq
        (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b) ≤
      K_v * T.t ^ Freedman.sPar * Traces.vecNormSq b
  step : ∀ (idx : Fin (T.numSlots - k)) (ξ : Bool) (u : RestU T st0 initSign A_pass k hk ω),
    (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u))ᴴ =
        dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) ∧
      ‖dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
        K_s * T.t ^ Freedman.sPar

open Classical in
/-- Five times the increment of the second record at a good prefix, `0` otherwise. -/
def incS (k : ℕ) (ω : TileOmega P H T) : Matrix (PortIdx T) (PortIdx T) ℂ :=
  if goodAt T st0 initSign A_pass k ω then (5 : ℝ) • dLN T st0 initSign A_pass k ω else 0

/-- The stopped sum. -/
def sumS (k : ℕ) (ω : TileOmega P H T) : Matrix (PortIdx T) (PortIdx T) ℂ :=
  ∑ j ∈ Finset.range k, incS T st0 initSign A_pass j ω

lemma incS_congr {k : ℕ} {ω₁ ω₂ : TileOmega P H T}
    (h : ∀ j ≤ k + 1, runTilePrefix T st0 initSign A_pass j ω₁ = runTilePrefix T st0 initSign A_pass j ω₂) :
    incS T st0 initSign A_pass k ω₁ = incS T st0 initSign A_pass k ω₂ := by
  classical
  unfold incS dLN
  rw [h (k + 1) le_rfl, h k (Nat.le_succ k)]
  exact if_congr (goodAt_congr T st0 initSign A_pass fun j hj => h j (hj.trans (Nat.le_succ k))) rfl rfl

lemma sumS_measurable (k : ℕ) :
    StronglyMeasurable[tileFiltration T st0 initSign A_pass k] (sumS T st0 initSign A_pass k) :=
  stronglyMeasurable_of_run T st0 initSign A_pass k _ fun _ _ h =>
    Finset.sum_congr rfl fun _ hj => incS_congr T st0 initSign A_pass fun i hi =>
      h i (hi.trans (Finset.mem_range.mp hj))

lemma sumS_succ_sub (k : ℕ) (ω : TileOmega P H T) :
    sumS T st0 initSign A_pass (k + 1) ω - sumS T st0 initSign A_pass k ω =
      incS T st0 initSign A_pass k ω := by
  unfold sumS; rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- As long as the record is below its level the stopped sum is five times the record. -/
lemma sumS_eq (ω : TileOmega P H T)
    (hzero : ∀ k < T.numSlots, (runTilePrefix T st0 initSign A_pass k ω).stopped = true →
      dLN T st0 initSign A_pass k ω = 0) (k : ℕ) (hk : k ≤ T.numSlots)
    (hg : ∀ j < k, LNGood T (runTilePrefix T st0 initSign A_pass j ω)) :
    sumS T st0 initSign A_pass k ω = (5 : ℝ) • recLN T (runTilePrefix T st0 initSign A_pass k ω) := by
  classical
  induction k with
  | zero =>
    have h0 : recLN T (runTilePrefix T st0 initSign A_pass 0 ω) = 0 := by
      change convN T 0 = 0; exact convN_zero T
    rw [h0, smul_zero]; exact Finset.sum_range_zero _
  | succ k ih =>
    have hk' : k < T.numSlots := hk
    have h1 := ih hk'.le fun j hj => hg j (hj.trans (Nat.lt_succ_self k))
    have h2 : incS T st0 initSign A_pass k ω = (5 : ℝ) • dLN T st0 initSign A_pass k ω := by
      unfold incS
      cases hs : (runTilePrefix T st0 initSign A_pass k ω).stopped
      · exact ite_eq_left ⟨hs, fun j hj => hg j (Nat.lt_succ_of_le hj)⟩
      · rw [hzero k hk' hs, smul_zero, ite_self]
    have h3 := sumS_succ_sub T st0 initSign A_pass k ω
    rw [sub_eq_iff_eq_add.mp h3, h1, h2, ← smul_add]
    unfold dLN; rw [sub_add_cancel]

end Run

omit [PassFam] in
/-- **Tail of the second record at level `1/20`**, from the one-step bounds at good prefixes. -/
theorem recLN_tail_of_stepBd {C_tile K_d K_v K_s : ℝ}
    (hCt : 1 ≤ C_tile) (hKd : 0 < K_d) (hKv : 0 < K_v) (hKs : 0 < K_s) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool) (A_pass : ℝ),
        T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ t_star →
        (∀ (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T), goodAt T st0 initSign A_pass k ω →
          StepBd T st0 initSign A_pass k hk ω K_d K_v K_s) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (tileP T)
            {ω | ∃ k ≤ T.numSlots, (1 / 20 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤
              ‖recLN T (runTilePrefix T st0 initSign A_pass k ω)‖} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  classical
  obtain ⟨t_star, hts, hth, hcore⟩ := proc_local_matrix_tail_bound (C_m := 5 * K_d) (C_v := 25 * K_v)
    (C_b := 10 * K_s) hCt (by positivity) (by positivity) (by positivity)
  refine ⟨t_star, hts, hth, ?_⟩
  intro _ P H s l T st0 initSign A_pass hCeq hN ht hstep
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos := T.t_pos
  have hya : 0 < T.t ^ Freedman.aStarPar := Real.rpow_pos_of_pos ht_pos _
  have hys : 0 < T.t ^ Freedman.sPar := Real.rpow_pos_of_pos ht_pos _
  have hzero : ∀ (ω : TileOmega P H T), ∀ k < T.numSlots,
      (runTilePrefix T st0 initSign A_pass k ω).stopped = true → dLN T st0 initSign A_pass k ω = 0 := by
    intro ω k hk hs
    rw [dLN_eq, ((tile_step_increment_cases T st0 initSign A_pass k hk ω).1 hs).2, convN_zero]
  have hmain := hcore T st0 initSign A_pass (sumS T st0 initSign A_pass) hCeq hN ht
    (fun ω => Finset.sum_range_zero _) (fun k _ => sumS_measurable T st0 initSign A_pass k) ?_
  · refine (measure_mono ?_).trans hmain
    rintro ω ⟨k, hk, hge⟩
    -- first index at which the level is reached
    have hex : ∃ j, j ≤ T.numSlots ∧ (1 / 20 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤
        ‖recLN T (runTilePrefix T st0 initSign A_pass j ω)‖ := ⟨k, hk, hge⟩
    have hsp := Nat.find_spec hex
    refine ⟨Nat.find hex, hsp.1, ?_⟩
    have hy : 0 < T.t ^ (Freedman.aStarPar / 2) := Real.rpow_pos_of_pos ht_pos _
    rw [sumS_eq T st0 initSign A_pass ω (hzero ω) _ hsp.1 fun j hj => ?_, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    · linarith [hsp.2]
    · have h1 := Nat.find_min hex hj
      have h2 : ‖recLN T (runTilePrefix T st0 initSign A_pass j ω)‖ <
          (1 / 20 : ℝ) * T.t ^ (Freedman.aStarPar / 2) :=
        lt_of_not_ge fun h => h1 ⟨(hj.le.trans hsp.1), h⟩
      unfold LNGood; linarith
  · intro k hk
    dsimp only
    simp only [sumS_succ_sub]
    -- values at the overridden samples
    have hgood : ∀ ω, goodAt T st0 initSign A_pass k ω → ∀ idx ξ u,
        incS T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) =
          (5 : ℝ) • dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) :=
      fun ω hg idx ξ u => ite_eq_left ((goodAt_congr T st0 initSign A_pass
        (run_stepOverride_eq T st0 initSign A_pass k hk ω idx ξ u)).mpr hg)
    have hbad : ∀ ω, ¬ goodAt T st0 initSign A_pass k ω → ∀ idx ξ u,
        incS T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) = 0 :=
      fun ω hg idx ξ u => ite_eq_right fun h => hg ((goodAt_congr T st0 initSign A_pass
        (run_stepOverride_eq T st0 initSign A_pass k hk ω idx ξ u)).mp h)
    have hz : ∀ ω, (runTilePrefix T st0 initSign A_pass k ω).stopped = true →
        incS T st0 initSign A_pass k ω = 0 := fun ω hs => ite_eq_right fun h => by
      have h1 := h.1; dsimp only at h1; rw [hs] at h1; exact absurd h1 (by decide)
    have hpt : ∀ ω, (incS T st0 initSign A_pass k ω)ᴴ = incS T st0 initSign A_pass k ω ∧
        ‖incS T st0 initSign A_pass k ω‖ ≤ (10 * K_s * T.t ^ Freedman.sPar) / 2 := by
      intro ω
      by_cases hg : goodAt T st0 initSign A_pass k ω
      · have h1 := (hstep k hk ω hg).step (omegaLehmer T ω ⟨k, hk⟩) (omegaAuxBit T ω ⟨k, hk⟩)
          (fun c => ω c.1)
        rw [stepOverride_self T st0 initSign A_pass hk ω] at h1
        have h2 : incS T st0 initSign A_pass k ω = (5 : ℝ) • dLN T st0 initSign A_pass k ω :=
          ite_eq_left hg
        rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
          Matrix.conjTranspose_smul, h1.1, star_trivial]
        exact ⟨rfl, by linarith [h1.2]⟩
      · have h2 : incS T st0 initSign A_pass k ω = 0 := ite_eq_right hg
        rw [h2, norm_zero]
        exact ⟨Matrix.conjTranspose_zero, by positivity⟩
    have hvar : ∀ ω, ∀ b : PortIdx T → ℂ,
        ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) * ∑ ξ : Bool, ∑ u : RestU T st0 initSign A_pass k hk ω,
          (∏ c, (tileP T).margin c.1 (u c)) * Traces.vecNormSq
            (incS T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b) ≤
          25 * K_v * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
      intro ω b
      have hb0 : 0 ≤ Traces.vecNormSq b := Finset.sum_nonneg fun _ _ => sq_nonneg _
      by_cases hg : goodAt T st0 initSign A_pass k ω
      · have h1 := mul_le_mul_of_nonneg_left ((hstep k hk ω hg).var b) (by norm_num : (0 : ℝ) ≤ 25)
        have hsq : ∀ M : Matrix (PortIdx T) (PortIdx T) ℂ, Traces.vecNormSq (((5 : ℝ) • M) *ᵥ b) =
            25 * Traces.vecNormSq (M *ᵥ b) := fun M => by
          rw [Matrix.smul_mulVec]
          unfold Traces.vecNormSq
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
          ring
        refine le_trans (le_of_eq ?_) (h1.trans_eq (by ring))
        simp only [hgood ω hg, hsq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun ξ _ =>
          Finset.sum_congr rfl fun u _ => by ring
      · have hv0 : Traces.vecNormSq (0 : PortIdx T → ℂ) = 0 := by simp [Traces.vecNormSq]
        simp only [hbad ω hg, Matrix.zero_mulVec, hv0, mul_zero, Finset.sum_const_zero]
        positivity
    have hpsd := step_PSD_of_quad_sum T st0 initSign A_pass k hk (incS T st0 initSign A_pass k)
      (v := 25 * K_v * T.t ^ Freedman.sPar) (by positivity) hz
      (fun ω _ b => by simp only [(hpt _).1]; exact hvar ω b) (fun ω _ b => hvar ω b)
    refine ⟨fun ω => ?_, centered_jump_le_of_pt T st0 initSign A_pass k _ (by positivity)
      fun ω => (hpt ω).2, fun ω => (hpsd ω).1, fun ω => (hpsd ω).2⟩
    refine (tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk (incS T st0 initSign A_pass k)
      (fun _ => 5 * K_d * T.t ^ Freedman.aStarPar) (fun _ => by positivity) hz (fun ω _ => ?_) ω).trans ?_
    · by_cases hg : goodAt T st0 initSign A_pass k ω
      · have h1 := mul_le_mul_of_nonneg_left (hstep k hk ω hg).drift (by norm_num : (0 : ℝ) ≤ 5)
        refine le_trans (le_of_eq ?_) (h1.trans_eq (by ring))
        rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), ← Real.norm_eq_abs, ← norm_smul]
        refine congrArg _ ?_
        simp only [hgood ω hg, Finset.smul_sum]
        refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun ξ _ =>
          Finset.sum_congr rfl fun u _ => ?_
        rw [smul_comm _ (5 : ℝ), smul_comm (2⁻¹ : ℝ) (5 : ℝ)]
      · simp only [hbad ω hg, smul_zero, Finset.sum_const_zero, norm_zero]
        positivity
    · split_ifs
      · positivity
      · exact le_rfl

end

end Anderson3D.OrdinaryTile.GapAPass
