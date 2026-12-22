import Anderson3D.AugSweepState
import Anderson3D.GapAPassGTrial
import Anderson3D.GapAPassGMatrix
import Anderson3D.GapALegalFormEnd

/-!
# The augmented sweep, part 13: the matrix Freedman inequality for one tile

Section 5.4 of the diffusion paper.

* `procG_tail`: the tail bound for a process of matrices of size at most `C t^-40`, adapted to the transcript of the run.
* `stopG_tail`: the same for the sum of increments which are cut when the run has stopped, from bounds of one slot.
* `tile_freedman`: the records `recSt` of the slots, restricted to a set `B` of at most `C t^-40` indices and cut at the
  first violation, have a sum of norm at most `t^(a*/2)` up to every slot, except with probability
  `exp(-t^(-kPar/10))`.
* `trial_freedman`: the same for the first trial of a tile, for every set of fed sites, with the run `runTilePrefixK` of
  the construction.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

/-! ## Functions of the states -/

section Run

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
  (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)

/-- Samples which agree on the coordinates read up to `k` have the same states up to `k`. -/
lemma runG_eq_of_agree {k : ℕ} {ω₁ ω₂ : TileOmega P H T}
    (h : ∀ c ∈ (slotSt T st0 initSign A_pass k ω₁).readCoords, ω₁ c = ω₂ c) :
    ∀ j ≤ k, slotSt T st0 initSign A_pass j ω₁ = slotSt T st0 initSign A_pass j ω₂ := by
  have hmono : Monotone fun j => (slotSt T st0 initSign A_pass j ω₁).readCoords :=
    monotone_nat_of_le_succ fun j => stepTileExecG_readCoords_subset T A_pass ω₁ _
  exact fun j hj => (GapAPassG.runTilePrefix_depends_on_readCoords T st0 initSign A_pass j ω₁ ω₂
    fun c hc => h c (hmono hj hc)).1

/-- The transcript determines the states up to `k`. -/
lemma runG_eq_of_transcript {k : ℕ} {ω₁ ω₂ : TileOmega P H T}
    (h : GapAPassG.prefixTranscript T st0 initSign A_pass k ω₂ = GapAPassG.prefixTranscript T st0 initSign A_pass k ω₁) :
    ∀ j ≤ k, slotSt T st0 initSign A_pass j ω₁ = slotSt T st0 initSign A_pass j ω₂ := by
  classical
  refine runG_eq_of_agree T st0 initSign A_pass fun c hc => ?_
  have hcyl : ω₂ ∈ Replay.FiniteProductSpace.cylinder (slotSt T st0 initSign A_pass k ω₁).readCoords ω₁ := by
    rw [← GapAPassG.prefixTranscript_fiber_eq_cylinder]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  exact ((Finset.mem_filter.mp hcyl).2 c hc).symm

/-- A function of the states up to `k` is measurable for the transcript. -/
lemma sm_of_runG {E : Type*} [TopologicalSpace E] [Zero E] (k : ℕ) (F : TileOmega P H T → E)
    (hF : ∀ ω₁ ω₂, (∀ j ≤ k, slotSt T st0 initSign A_pass j ω₁ = slotSt T st0 initSign A_pass j ω₂) → F ω₁ = F ω₂) :
    StronglyMeasurable[GapAPassG.tileFiltration T st0 initSign A_pass k] F := by
  classical
  let tr := GapAPassG.prefixTranscript T st0 initSign A_pass k
  let g : (Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c)) → E := fun t =>
    if h : ∃ ω, tr ω = t then F h.choose else 0
  have hfac : F = fun ω => g (tr ω) := by
    funext ω
    have hex : ∃ ω', tr ω' = tr ω := ⟨ω, rfl⟩
    simp only [g, dite_eq_left hex]
    exact hF _ _ (runG_eq_of_transcript T st0 initSign A_pass hex.choose_spec)
  rw [hfac]
  exact stronglyMeasurable_comap_of_factor tr g

lemma runG_ov_eq (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T) (idx : Fin (T.numSlots - k))
    (q : Bool × Rest T st0 initSign A_pass k hk ω) :
    ∀ j ≤ k, slotSt T st0 initSign A_pass j (ov T st0 initSign A_pass k hk ω idx q) = slotSt T st0 initSign A_pass j ω := by
  refine fun j hj => (runG_eq_of_agree T st0 initSign A_pass (k := k) (fun c hc => ?_) j hj).symm
  unfold ov GapAPassG.stepOverride
  have hns : c ≠ TileCoord.slot ⟨k, hk⟩ := fun h =>
    GapAPassG.slot_not_mem_readCoords_before T st0 initSign A_pass k ω ⟨k, hk⟩ le_rfl (h ▸ hc)
  have hnr : c ∉ GapAPassG.stepRestCoords T st0 initSign A_pass k hk ω := fun hr =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr)).2 hc
  rw [dite_eq_right hns, dite_eq_right hnr]

end Run

/-! ## The tail of an adapted process -/

/-- **Freedman's inequality for matrices of size at most `C_D t^-40`**, adapted to the transcript, at level `1/8`. -/
theorem procG_tail {C_tile C_D C_m C_v C_b : ℝ} (hCt : 1 ≤ C_tile) (hCD : 1 ≤ C_D) (hCm : 0 < C_m) (hCv : 0 < C_v)
    (hCb : 0 < C_b) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool) (A_pass : ℝ) {D : ℕ} (A : ℕ → TileOmega P H T → Matrix (Fin D) (Fin D) ℂ),
        (D : ℝ) ≤ C_D * T.t ^ (-40 : ℝ) → T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ t_star →
        (∀ ω, A 0 ω = 0) →
        (∀ k ≤ T.numSlots, StronglyMeasurable[GapAPassG.tileFiltration T st0 initSign A_pass k] (A k)) →
        (∀ k < T.numSlots,
          let Δ := fun ω => A (k + 1) ω - A k ω
          let μ := finCondExp (GapACond.tileP T) (GapAPassG.prefixTranscript T st0 initSign A_pass k) Δ
          (∀ ω, ‖μ ω‖ ≤ C_m * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)) ∧
          (∀ ω, ‖Δ ω - μ ω‖ ≤ C_b * T.t ^ Freedman.sPar) ∧
          (∀ ω, ((((C_v * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (Fin D) (Fin D) ℂ)) - finCondExp (GapACond.tileP T) (GapAPassG.prefixTranscript T st0 initSign A_pass k)
                (fun ω' => Δ ω' * (Δ ω')ᴴ) ω).PosSemidef) ∧
          (∀ ω, ((((C_v * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ) : ℝ) : ℂ) •
              (1 : Matrix (Fin D) (Fin D) ℂ)) - finCondExp (GapACond.tileP T) (GapAPassG.prefixTranscript T st0 initSign A_pass k)
                (fun ω' => (Δ ω')ᴴ * Δ ω') ω).PosSemidef)) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (GapACond.tileP T) {ω | ∃ k ≤ T.numSlots, (1 / 8 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖A k ω‖} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  let L_tile : ℝ := 22 + Real.log C_tile
  have hLt_pos : 0 < L_tile := by have := Real.log_nonneg hCt; dsimp only [L_tile]; linarith
  obtain ⟨t_s, hts_pos, hcore⟩ := TrialConc.trial_local_matrix_tail_bound (C_D := C_D) (C_m := C_m * L_tile)
    (C_v := C_v * L_tile) (C_b := C_b) hCD (mul_pos hCm hLt_pos) (mul_pos hCv hLt_pos) hCb
  refine ⟨min t_s (1 / 2), lt_min hts_pos (by norm_num), min_le_right _ _, ?_⟩
  intro _ P H s l T st0 initSign A_pass D A hD hCeq hN ht_le hA0 hAm hMat
  let _ : MeasurableSpace (TileOmega P H T) := ⊤
  have ht_pos : 0 < T.t := T.t_pos
  have ht_half : T.t ≤ 1 / 2 := le_trans ht_le (min_le_right _ _)
  let μ_inc : ℕ → TileOmega P H T → Matrix (Fin D) (Fin D) ℂ :=
    fun k => finCondExp (GapACond.tileP T) (GapAPassG.prefixTranscript T st0 initSign A_pass k) (fun ω => A (k + 1) ω - A k ω)
  let m_bd : ℕ → TileOmega P H T → ℝ := fun k _ => C_m * T.t ^ Freedman.aStarPar / ((T.numSlots - k : ℕ) : ℝ)
  let v : ℕ → TileOmega P H T → ℝ := fun k _ => C_v * T.t ^ Freedman.sPar / ((T.numSlots - k : ℕ) : ℝ)
  obtain ⟨m₀, hm₀, hμb0⟩ := exists_fin_bound_norm T μ_inc T.numSlots
  obtain ⟨b₀, hb₀, hXb0⟩ := exists_fin_bound_norm T (fun k ω => A (k + 1) ω - A k ω) T.numSlots
  exact hcore T.t ht_pos (le_trans ht_le (min_le_left _ _)) (finProbMeasure (GapACond.tileP T)) hD
    (GapAPassG.tileFiltration T st0 initSign A_pass)
    (fun k _ => GapAPassG.tileFiltration_le T st0 initSign A_pass k)
    (GapAPassG.tileFiltration_mono T st0 initSign A_pass) A μ_inc v m_bd hb₀ hm₀ hA0 hAm
    (fun k _ => GapAPassG.stronglyMeasurable_finCondExp_tile T st0 initSign A_pass k _)
    (fun k hk ω => hμb0 k hk ω)
    (fun k hk ω => (hMat k hk).1 ω)
    (fun _ _ _ => by dsimp only [m_bd]; positivity)
    (fun _ => by
      have h1 := harmonic_const_sum_le T hN ht_half (C := C_m * T.t ^ Freedman.aStarPar) (by positivity)
      rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile]; ring))
    (fun k hk ω => hXb0 k hk ω)
    (fun k hk ω => (hMat k hk).2.1 ω)
    (fun k _ => condExp_comap_eq_finCondExp (GapACond.tileP T) (GapAPassG.prefixTranscript T st0 initSign A_pass k) _)
    (fun _ _ => stronglyMeasurable_const)
    (fun _ _ _ => by dsimp only [v]; positivity)
    (fun _ => by
      have h1 := harmonic_const_sum_le T hN ht_half (C := C_v * T.t ^ Freedman.sPar) (by positivity)
      rw [hCeq] at h1; exact h1.trans_eq (by dsimp only [L_tile]; ring))
    (fun k hk => by
      filter_upwards [condExp_comap_eq_finCondExp (GapACond.tileP T) (GapAPassG.prefixTranscript T st0 initSign A_pass k)
        (fun ω => (A (k + 1) ω - A k ω) * (A (k + 1) ω - A k ω)ᴴ)] with ω hce
      rw [hce]; exact (hMat k hk).2.2.1 ω)
    (fun k hk => by
      filter_upwards [condExp_comap_eq_finCondExp (GapACond.tileP T) (GapAPassG.prefixTranscript T st0 initSign A_pass k)
        (fun ω => (A (k + 1) ω - A k ω)ᴴ * (A (k + 1) ω - A k ω))] with ω hce
      rw [hce]; exact (hMat k hk).2.2.2 ω)

/-! ## The stopped sum -/

section Stop

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
  (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)

/-- The increment `M` of the pair of states `k`, `k + 1`, cut to `0` when the run has stopped. -/
def incG {E : Type*} [Zero E] (M : TileExecState P H T → TileExecState P H T → E) (k : ℕ) (ω : TileOmega P H T) : E :=
  if (slotSt T st0 initSign A_pass k ω).stopped then 0 else
    M (slotSt T st0 initSign A_pass k ω) (slotSt T st0 initSign A_pass (k + 1) ω)

/-- The stopped sum. -/
def sumG {E : Type*} [AddCommMonoid E] (M : TileExecState P H T → TileExecState P H T → E) (k : ℕ)
    (ω : TileOmega P H T) : E :=
  ∑ j ∈ Finset.range k, incG T st0 initSign A_pass M j ω

lemma sumG_measurable {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (M : TileExecState P H T → TileExecState P H T → E) (k : ℕ) :
    StronglyMeasurable[GapAPassG.tileFiltration T st0 initSign A_pass k] (sumG T st0 initSign A_pass M k) :=
  sm_of_runG T st0 initSign A_pass k _ fun _ _ h => Finset.sum_congr rfl fun j hj => by
    have hj' := Finset.mem_range.1 hj
    unfold incG
    rw [h j hj'.le, h (j + 1) hj']

/-- **One-slot bounds** of an increment, at an unstopped prefix. -/
structure SlotBd {D : ℕ} (M : TileExecState P H T → TileExecState P H T → Matrix (Fin D) (Fin D) ℂ) (k : ℕ)
    (hk : k < T.numSlots) (ω : TileOmega P H T) (K : ℝ) : Prop where
  drift : ‖∑ idx : Fin (T.numSlots - k), ∑ q, outW T st0 initSign A_pass k hk ω q •
      M (slotSt T st0 initSign A_pass k ω) (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q))‖ ≤
        K * T.t ^ Freedman.aStarPar
  varL : ∀ b : Fin D → ℂ, ∑ idx : Fin (T.numSlots - k), ∑ q, outW T st0 initSign A_pass k hk ω q * vecNormSq
      ((M (slotSt T st0 initSign A_pass k ω)
        (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)))ᴴ *ᵥ b) ≤
        K * T.t ^ Freedman.sPar * vecNormSq b
  varR : ∀ b : Fin D → ℂ, ∑ idx : Fin (T.numSlots - k), ∑ q, outW T st0 initSign A_pass k hk ω q * vecNormSq
      ((M (slotSt T st0 initSign A_pass k ω)
        (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q))) *ᵥ b) ≤
        K * T.t ^ Freedman.sPar * vecNormSq b
  step : ∀ (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω),
    ‖M (slotSt T st0 initSign A_pass k ω) (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q))‖ ≤
      K * T.t ^ Freedman.sPar

/-- The two ways to write the average over the outcomes. -/
lemma sum_outW {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ} (hk : k < T.numSlots) (ω : TileOmega P H T)
    (f : Fin (T.numSlots - k) → Bool → Rest T st0 initSign A_pass k hk ω → E) :
    ∑ idx : Fin (T.numSlots - k), (2⁻¹ : ℝ) • ∑ ξ : Bool, ∑ u : Rest T st0 initSign A_pass k hk ω,
      (∏ c, (GapACond.tileP T).margin c.1 (u c)) • f idx ξ u =
    ∑ idx : Fin (T.numSlots - k), ∑ q, outW T st0 initSign A_pass k hk ω q • f idx q.1 q.2 := by
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold outW restW
  rw [smul_smul]

end Stop

/-- **The tail of the stopped sum, from the bounds of one slot.** -/
theorem stopG_tail {C_tile C_D K : ℝ} (hCt : 1 ≤ C_tile) (hCD : 1 ≤ C_D) (hK : 0 < K) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
        (initSign : Torus3D H.L → Bool) (A_pass : ℝ) {D : ℕ}
        (M : TileExecState P H T → TileExecState P H T → Matrix (Fin D) (Fin D) ℂ),
        (D : ℝ) ≤ C_D * T.t ^ (-40 : ℝ) → T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ t_star →
        (∀ (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T), (slotSt T st0 initSign A_pass k ω).stopped = false →
          SlotBd T st0 initSign A_pass M k hk ω K) →
        letI : MeasurableSpace (TileOmega P H T) := ⊤
        finProbMeasure (GapACond.tileP T) {ω | ∃ k ≤ T.numSlots, (1 / 8 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤
            ‖sumG T st0 initSign A_pass M k ω‖} ≤
          ENNReal.ofReal (Real.exp (-(T.t ^ (-(Freedman.kPar / 10))))) := by
  obtain ⟨t_star, hts, hth, hcore⟩ := procG_tail (C_tile := C_tile) (C_D := C_D) (C_m := K) (C_v := K) (C_b := 2 * K)
    hCt hCD hK hK (by positivity)
  refine ⟨t_star, hts, hth, ?_⟩
  intro _ P H s l T st0 initSign A_pass D M hD hCeq hN ht hstep
  have ht_pos := T.t_pos
  have hya : 0 < T.t ^ Freedman.aStarPar := Real.rpow_pos_of_pos ht_pos _
  have hys : 0 < T.t ^ Freedman.sPar := Real.rpow_pos_of_pos ht_pos _
  refine hcore T st0 initSign A_pass (sumG T st0 initSign A_pass M) hD hCeq hN ht (fun ω => Finset.sum_range_zero _)
    (fun k _ => sumG_measurable T st0 initSign A_pass M k) fun k hk => ?_
  dsimp only
  have hsub : ∀ ω, sumG T st0 initSign A_pass M (k + 1) ω - sumG T st0 initSign A_pass M k ω =
      incG T st0 initSign A_pass M k ω := fun ω => by
    unfold sumG; rw [Finset.sum_range_succ, add_sub_cancel_left]
  simp only [hsub]
  have hz : ∀ ω, (slotSt T st0 initSign A_pass k ω).stopped = true → incG T st0 initSign A_pass M k ω = 0 :=
    fun ω h => ite_eq_left h
  have hov : ∀ ω, (slotSt T st0 initSign A_pass k ω).stopped = false → ∀ idx ξ (u : Rest T st0 initSign A_pass k hk ω),
      incG T st0 initSign A_pass M k (GapAPassG.stepOverride T st0 initSign A_pass k hk ω idx ξ u) =
        M (slotSt T st0 initSign A_pass k ω)
          (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx (ξ, u))) := by
    intro ω h idx ξ u
    have e := runG_ov_eq T st0 initSign A_pass k hk ω idx (ξ, u) k le_rfl
    unfold incG
    rw [e]
    exact ite_eq_right (by rw [h]; exact Bool.false_ne_true)
  have hpt : ∀ ω, ‖incG T st0 initSign A_pass M k ω‖ ≤ (2 * K * T.t ^ Freedman.sPar) / 2 := by
    intro ω
    cases h : (slotSt T st0 initSign A_pass k ω).stopped
    · have h1 := (hstep k hk ω h).step (omegaLehmer T ω ⟨k, hk⟩) (omegaAuxBit T ω ⟨k, hk⟩, fun c => ω c.1)
      rw [← hov ω h, GapAPassG.stepOverride_self T st0 initSign A_pass hk ω] at h1
      linarith
    · rw [hz ω h, norm_zero]; positivity
  have hpsd := GapAPassG.step_PSD_of_quad_sum T st0 initSign A_pass k hk (incG T st0 initSign A_pass M k)
    (v := K * T.t ^ Freedman.sPar) (by positivity) hz
    (fun ω h b => by
      have h1 := (hstep k hk ω h).varL b
      simp only [← smul_eq_mul] at h1 ⊢
      rw [sum_outW T st0 initSign A_pass hk ω]
      simp only [hov ω h]
      exact h1)
    (fun ω h b => by
      have h1 := (hstep k hk ω h).varR b
      simp only [← smul_eq_mul] at h1 ⊢
      rw [sum_outW T st0 initSign A_pass hk ω]
      simp only [hov ω h]
      exact h1)
  refine ⟨fun ω => ?_, GapAPassG.centered_jump_le_of_pt T st0 initSign A_pass k _ (by positivity) hpt,
    fun ω => (hpsd ω).1, fun ω => (hpsd ω).2⟩
  refine (GapAPassG.tile_condExp_norm_le_of_sum T st0 initSign A_pass k hk (incG T st0 initSign A_pass M k)
    (fun _ => K * T.t ^ Freedman.aStarPar) (fun _ => by positivity) hz (fun ω h => ?_) ω).trans ?_
  · rw [sum_outW T st0 initSign A_pass hk ω]
    simp only [hov ω h]
    exact (hstep k hk ω h).drift
  · split_ifs
    · positivity
    · exact le_rfl

/-! ## Restriction to a set of indices -/

section Box

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma boxM_cut (B : Finset ι) (M : Matrix ι ι ℂ) : boxM B M = cut Bᶜ M := by
  funext i l
  unfold boxM cut
  simp only [Finset.mem_compl]
  by_cases h1 : i ∈ B <;> by_cases h2 : l ∈ B <;> simp [h1, h2]

lemma boxM_norm_le (B : Finset ι) {M : Matrix ι ι ℂ} {C : ℝ} (h : OpNormLe M C) : OpNormLe (boxM B M) C := by
  rw [boxM_cut]; exact opNormLe_cut _ h

omit [Fintype ι] in
lemma boxM_adj (B : Finset ι) (M : Matrix ι ι ℂ) : (boxM B M)ᴴ = boxM B Mᴴ := by
  funext i l
  simp only [Matrix.conjTranspose_apply, boxM, and_comm]
  split_ifs <;> simp

lemma boxM_mulVec_le (B : Finset ι) (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    vecNormSq (boxM B M *ᵥ v) ≤ vecNormSq (M *ᵥ fun x => if x ∈ B then v x else 0) := by
  unfold vecNormSq
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  by_cases hi : i ∈ B
  · refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
    by_cases hl : l ∈ B <;> simp [boxM, hi, hl]
  · refine (le_of_eq ?_).trans (norm_nonneg _)
    simp [Matrix.mulVec, dotProduct, boxM, hi]

/-- A numbering of `B`. -/
def numB (B : Finset ι) (d : Fin B.card) : ι := (B.equivFin.symm d : ι)

omit [Fintype ι] [DecidableEq ι] in
lemma numB_inj (B : Finset ι) : Function.Injective (numB B) :=
  Subtype.val_injective.comp B.equivFin.symm.injective

omit [Fintype ι] [DecidableEq ι] in
lemma sum_numB {E : Type*} [AddCommMonoid E] (B : Finset ι) (f : ι → E) : ∑ d, f (numB B d) = ∑ i ∈ B, f i := by
  rw [← Finset.sum_coe_sort B f]
  exact Equiv.sum_comp B.equivFin.symm fun x : B => f x

/-- A bound of the block of `B` is a bound of the restricted matrix. -/
lemma boxM_norm {B : Finset ι} {M : Matrix ι ι ℂ} {C : ℝ} (h : OpNormLe (M.submatrix (numB B) (numB B)) C) :
    OpNormLe (boxM B M) C := by
  refine (Traces.opNormLe_iff_sq _ h.1).2 fun v => ?_
  have h1 := (Traces.opNormLe_iff_sq _ h.1).1 h fun d => v (numB B d)
  have e : ∀ d, (M.submatrix (numB B) (numB B) *ᵥ fun d => v (numB B d)) d = ∑ l ∈ B, M (numB B d) l * v l := fun d =>
    sum_numB B fun l => M (numB B d) l * v l
  have e1 : vecNormSq (boxM B M *ᵥ v) = vecNormSq (M.submatrix (numB B) (numB B) *ᵥ fun d => v (numB B d)) := by
    unfold vecNormSq
    simp_rw [e]
    rw [sum_numB B fun i => ‖∑ l ∈ B, M i l * v l‖ ^ 2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B),
      Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬ i ∈ B), add_zero]
    · refine Finset.sum_congr (by ext; simp) fun i hi => ?_
      have hi' : i ∈ B := hi
      congr 2
      simp only [Matrix.mulVec, dotProduct, boxM, hi', true_and, ite_mul, zero_mul, Finset.sum_ite_mem,
        Finset.univ_inter]
    · intro i hi
      have hi' : i ∉ B := (Finset.mem_filter.1 hi).2
      simp [Matrix.mulVec, dotProduct, boxM, hi']
  rw [e1]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
  unfold vecNormSq
  rw [sum_numB B fun i => ‖v i‖ ^ 2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

end Box

/-! ## The records of a tile -/

section Rec

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The bounds of one slot for the records**, at an unstopped prefix. `Bs st` is a set of indices fixed before the slot;
it will be the live set. -/
theorem slotBd_rec [PassFam] {st0 : GlobalStageState H.L} {initSign : Torus3D H.L → Bool} {A_pass C_pre : ℝ} {k : ℕ}
    {hk : k < T.numSlots} {ω : TileOmega P H T} (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω)) (hsm : SlotSmall T C_pre)
    {κ : ℂ →+* ℂ} (hκ : (∀ z, κ z = z) ∨ ∀ z, κ z = star z) {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ} (hU : Stack U b)
    {bit : Torus3D H.L → ι} {n₀ : ℕ} (hbit : ∀ x, U (bit x) x ≠ 0)
    (hrow : ∀ i, (Finset.univ.filter fun z => U i z ≠ 0).card ≤ n₀)
    (hcol : ∀ z, (Finset.univ.filter fun i => U i z ≠ 0).card ≤ n₀) {D : ℕ} {f : Fin D → ι}
    (hf : Function.Injective f) (Bs : TileExecState P H T → Finset ι) {c : ℝ} (hc1 : 1 ≤ c) (hc : tileC P C_pre b T.B_cap n₀ ≤ c) :
    SlotBd T st0 initSign A_pass (fun st st' => (boxM (Bs st) (recSt κ U bit st st')).submatrix f f) k hk ω (c ^ 50) := by
  obtain ⟨ix, hix⟩ := exists_ix hns hk
  have h0 : 0 ≤ tileC P C_pre b T.B_cap n₀ := (sizes hpre hU.one_le n₀).c2.trans' zero_le_two
  have ht := T.t_pos
  have ht1 : T.t ≤ 1 := (sizes hpre hU.one_le n₀).t1
  have hp : ∀ {i : ℕ} {e e' : ℝ}, i ≤ 50 → e' ≤ e → tileC P C_pre b T.B_cap n₀ ^ i * T.t ^ e ≤ c ^ 50 * T.t ^ e' :=
    fun hi he => mul_le_mul ((pow_le_pow_left₀ h0 hc _).trans (pow_le_pow_right₀ hc1 hi))
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 he) (Real.rpow_nonneg ht.le _) (by positivity)
  have hs4 : Freedman.sPar ≤ Freedman.deltaPar / 4 := by unfold Freedman.sPar Freedman.deltaPar; norm_num
  have hs5 : Freedman.sPar ≤ Freedman.deltaPar / 5 := by unfold Freedman.sPar Freedman.deltaPar; norm_num
  have hrec := recSt_ov hns hpre hsm.sm hκ U bit hix
  have hsub : ∀ {G : Matrix ι ι ℂ} {C : ℝ}, OpNormLe G C → OpNormLe (G.submatrix f f) C := fun h =>
    GapALegalForm.opNormLe_submatrix hf h
  set B₁ := Bs (slotSt T st0 initSign A_pass k ω)
  -- the square sums
  have hsq : ∀ (V : (Fin D → ℂ) → ι → ℂ), (∀ v, vecNormSq (V v) ≤ vecNormSq v) → ∀ (R : Matrix ι ι ℂ → Matrix ι ι ℂ),
      R 0 = 0 → ∀ C : ℝ, 0 ≤ C → (∀ g : ι → ℂ, ∑ x ∈ (tileData T st0 initSign A_pass k hk ω κ U bit ix).X, ∑ q,
        outW T st0 initSign A_pass k hk ω q * vecNormSq (R (tileRec κ U bit ix x q) *ᵥ g) ≤ C * vecNormSq g) →
      ∀ v, ∑ idx : Fin (T.numSlots - k), ∑ q, outW T st0 initSign A_pass k hk ω q *
        vecNormSq (R (recSt κ U bit (slotSt T st0 initSign A_pass k ω)
          (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q))) *ᵥ V v) ≤ C * vecNormSq v := by
    intro V hV R hR C hC h v
    refine le_trans (le_of_eq ?_) ((h (V v)).trans (mul_le_mul_of_nonneg_left (hV v) hC))
    refine Eq.trans ?_ (sum_slots hns hix fun x idx => ∑ q, outW T st0 initSign A_pass k hk ω q *
      vecNormSq (R (tileRec κ U bit ix x q) *ᵥ V v))
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp_rw [show ∀ q, recSt κ U bit (slotSt T st0 initSign A_pass k ω)
      (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)) = _ from hrec idx]
    split_ifs
    · rfl
    · simp [hR, vecNormSq]
  have hpad : ∀ v, vecNormSq (GapALegalForm.padBy f v) = vecNormSq v := fun v => by
    unfold vecNormSq
    have := GapALegalForm.sum_supp hf (f := fun x => ((‖GapALegalForm.padBy f v x‖ ^ 2 : ℝ) : ℂ))
      fun x hx => by simp [GapALegalForm.padBy_off v hx]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at this
    rw [Complex.ofReal_inj.mp this]
    exact Finset.sum_congr rfl fun b _ => by rw [GapALegalForm.padBy_apply hf]
  have hcomp : ∀ (G : Matrix ι ι ℂ) v, vecNormSq (G.submatrix f f *ᵥ v) ≤ vecNormSq (G *ᵥ GapALegalForm.padBy f v) := by
    intro G v
    have h2 : ∀ d, (G.submatrix f f *ᵥ v) d = (G *ᵥ GapALegalForm.padBy f v) (f d) := fun d => by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [GapALegalForm.sum_supp hf fun x hx => by rw [GapALegalForm.padBy_off v hx, mul_zero]]
      exact Finset.sum_congr rfl fun c _ => by rw [GapALegalForm.padBy_apply hf]
    unfold vecNormSq
    simp_rw [h2]
    rw [← Finset.sum_image (f := fun x => ‖(G *ᵥ GapALegalForm.padBy f v) x‖ ^ 2) (s := Finset.univ) (g := f)
      fun a _ b _ h => hf h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  let V : (Fin D → ℂ) → ι → ℂ := fun v x => if x ∈ B₁ then GapALegalForm.padBy f v x else 0
  have hV : ∀ v, vecNormSq (V v) ≤ vecNormSq v := fun v => by
    rw [← hpad v]
    unfold vecNormSq
    refine Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    dsimp only [V]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hcomp' : ∀ (G : Matrix ι ι ℂ) v, vecNormSq ((boxM B₁ G).submatrix f f *ᵥ v) ≤ vecNormSq (G *ᵥ V v) :=
    fun G v => (hcomp _ v).trans (boxM_mulVec_le B₁ G _)
  have hw : ∀ q, 0 ≤ outW T st0 initSign A_pass k hk ω q := outW_nonneg
  refine ⟨?_, fun v => ?_, fun v => ?_, fun idx q => ?_⟩
  · have hm := tile_record_mean (hk := hk) hns hpre hsm.sm hsm.den hκ hU ix hbit hrow hcol
    have e : ∑ idx : Fin (T.numSlots - k), ∑ q, outW T st0 initSign A_pass k hk ω q •
        (boxM B₁ (recSt κ U bit (slotSt T st0 initSign A_pass k ω)
          (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)))).submatrix f f =
        (boxM B₁ (∑ x ∈ (tileData T st0 initSign A_pass k hk ω κ U bit ix).X,
          ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) • tileRec κ U bit ix x q)).submatrix f f := by
      refine Eq.trans ?_ (congrArg (fun G : Matrix ι ι ℂ => (boxM B₁ G).submatrix f f) (sum_slots hns hix fun x idx =>
        ∑ q, (outW T st0 initSign A_pass k hk ω q : ℂ) • tileRec κ U bit ix x q))
      ext i j
      simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply, boxM]
      split_ifs with hB
      swap
      · simp
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp_rw [show ∀ q, recSt κ U bit (slotSt T st0 initSign A_pass k ω)
        (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)) = _ from hrec idx]
      split_ifs
      · simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      · simp
    rw [e]
    exact ((opNormLe_iff_l2_opNorm_le _ (by positivity)).1 (hsub (boxM_norm_le B₁ hm))).trans (hp le_rfl le_rfl)
  · refine (Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
      (le_trans (le_of_eq (by rw [Matrix.conjTranspose_submatrix, boxM_adj])) (hcomp' (recSt κ U bit _ _)ᴴ v))
      (hw q)).trans ?_
    exact (hsq V hV (fun G => Gᴴ) Matrix.conjTranspose_zero _ (by positivity) (tile_record_sq_adj hns hpre hsm.sm hsm.den hκ hU ix hbit
      hrow hcol) v).trans (mul_le_mul_of_nonneg_right (hp le_rfl hs4) (Traces.vecNormSq_nonneg _))
  · refine (Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
      (hcomp' (recSt κ U bit _ _) v) (hw q)).trans ?_
    exact (hsq V hV (fun G => G) rfl _ (by positivity) (tile_record_sq hns hpre hsm.sm hsm.den hκ hU ix hbit hrow hcol) v).trans
      (mul_le_mul_of_nonneg_right (hp le_rfl hs4) (Traces.vecNormSq_nonneg _))
  · refine le_trans ((opNormLe_iff_l2_opNorm_le _ (by positivity)).1 (hsub (boxM_norm_le B₁ ?_)))
      (hp (i := 15) (by norm_num) hs5)
    rw [show recSt κ U bit (slotSt T st0 initSign A_pass k ω)
      (slotSt T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)) = _ from hrec idx q]
    split_ifs with hx
    · exact tile_record_norm hns hpre hsm.sm hsm.den hκ hU ix hbit hrow hcol
        (Finset.mem_filter.2 ⟨hx, pivX_mem hns idx⟩) q
    · exact Traces.opNormLe_mono HeatScores.opNormLe_zero (by positivity)

/-- The sum of the records of the first `k` slots of a run, each restricted to the indices which are live before its
slot. -/
def recSum (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι) (run : ℕ → TileExecState P H T) (k : ℕ) :
    Matrix ι ι ℂ :=
  ∑ j ∈ Finset.range k, boxM (liveT U bit (run j)) (recSt κ U bit (run j) (run (j + 1)))

/-- **The exceptional event of a tile**, a property of the sequence of states: up to some slot the prefix is good, and
the sum of the records, restricted to `B`, has norm above `t^(a*/2) / 8`. -/
def BadRec (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι) (B : Finset ι)
    (run : ℕ → TileExecState P H T) : Prop :=
  ∃ k ≤ T.numSlots, GapAL.prefixGood T run k ∧
    ¬ OpNormLe (boxM B (recSum κ U bit run k)) (1 / 8 * T.t ^ (Freedman.aStarPar / 2))

end Rec

section First

open Anderson3D.GapAL Anderson3D.GapA.Exec Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAUniform

open Classical in
/-- **Freedman's inequality for the first trial of one tile**. The clock threshold depends only on
the constants `C_tile`, `C_D`, `c`. The law is the one with the fed sites `R`, for every `R`. -/
theorem trial_freedman {C_tile C_D c : ℝ} (hCt : 1 ≤ C_tile) (hCD : 1 ≤ C_D) (hc1 : 1 ≤ c) :
    ∃ t_star : ℝ, 0 < t_star ∧ ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
      (R : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool)
      (A C_pre : ℝ), TrialIn T st0 m σ A C_pre → SlotSmall T C_pre → T.C_tile = C_tile → T.t ≤ t_star →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ℂ →+* ℂ}, ((∀ z, κ z = z) ∨ ∀ z, κ z = star z) →
      ∀ {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ}, Stack U b → ∀ {bit : Torus3D H.L → ι} {n₀ : ℕ},
      (∀ x, U (bit x) x ≠ 0) → (∀ i, (Finset.univ.filter fun z => U i z ≠ 0).card ≤ n₀) →
      (∀ z, (Finset.univ.filter fun i => U i z ≠ 0).card ≤ n₀) → tileC P C_pre b T.B_cap n₀ ≤ c →
      ∀ B : Finset ι, (B.card : ℝ) ≤ C_D * T.t ^ (-40 : ℝ) →
      (@GapACond.tileP (GapACond.feedOf T R m) P H s l T).eventProb (Finset.univ.filter fun ω =>
        BadRec κ U bit B fun k => runTilePrefixK T (passSet T st0) st0 m σ A k ω) ≤
          Real.exp (-(T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, hts, -, hcore⟩ := stopG_tail (K := c ^ 50) hCt hCD (by positivity)
  refine ⟨t_star, hts, ?_⟩
  intro P H s l T R st0 m σ A C_pre hin hsm hCeq ht ι _ _ κ hκ U b hU bit n₀ hbit hrow hcol hc B hB
  have hpos : 0 < 1 / 8 * T.t ^ (Freedman.aStarPar / 2) := by have := T.t_pos; positivity
  rcases Nat.eq_zero_or_pos T.numSlots with hN | hN
  · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
    rw [Finset.filter_eq_empty_iff.2, Replay.FiniteProductSpace.eventProb, Finset.sum_empty]
    rintro ω - ⟨k, hk, -, h⟩
    rw [hN, Nat.le_zero] at hk
    subst hk
    refine h ?_
    have : boxM B (recSum κ U bit (fun k => runTilePrefixK T (passSet T st0) st0 m σ A k ω) 0) = 0 := by
      ext i l; simp [boxM, recSum]
    rw [this]
    exact Traces.opNormLe_mono HeatScores.opNormLe_zero hpos.le
  let F := trialFam T R st0 m
  have hgood : ∀ k ω, (slotSt T st0 σ A k ω).stopped = false → goodM T st0 m σ A k ω := by
    intro k ω h
    have e : slotSt T st0 σ A k ω = runTilePrefixG T (passSet T st0) st0 m σ A k ω := trialFam_run T R st0 m σ A k ω
    rw [e] at h
    exact (runTilePrefixG_unstopped T st0 m σ A ω k h).2
  have hS := hcore T st0 σ A (fun st st' => (boxM (liveT U bit st) (recSt κ U bit st st')).submatrix (numB B) (numB B)) hB hCeq hN ht
    fun k hk ω h => by
      obtain ⟨h1, h2, -⟩ := trial_link (R := R) hin hk (hgood k ω h)
      exact slotBd_rec h1 h2 hsm hκ hU hbit hrow hcol (numB_inj B) (liveT U bit) hc1 hc
  refine le_trans (Replay.FiniteProductSpace.eventProb_mono _ fun ω hω => ?_)
    (GapACond.tileP_eventProb_le_of_measure_le T (fun ω => ∃ k ≤ T.numSlots, (1 / 8 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤
      ‖sumG T st0 σ A (fun st st' => (boxM (liveT U bit st) (recSt κ U bit st st')).submatrix (numB B) (numB B)) k ω‖) (Real.exp_pos _).le hS)
  obtain ⟨k, hk, hg, h⟩ := (Finset.mem_filter.1 hω).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, k, hk, ?_⟩
  by_contra hlt
  refine h (boxM_norm ((opNormLe_iff_l2_opNorm_le _ hpos.le).2 ?_))
  have hgj : ∀ j ≤ k, goodM T st0 m σ A j ω := fun j hj =>
    ⟨runTilePrefixK_unstopped_of_le T st0 m σ A ω hj hg.1, fun i hi => hg.2 i (hi.trans hj)⟩
  have hrun : ∀ j ≤ k, slotSt T st0 σ A j ω = runTilePrefixK T (passSet T st0) st0 m σ A j ω := fun j hj =>
    goodM_run (R := R) (hgj j hj)
  refine le_trans (le_of_eq (congrArg norm ?_)) (not_le.1 hlt).le
  unfold sumG recSum
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.1 hn
  unfold incG
  rw [hrun n hn'.le, hrun (n + 1) hn', ite_eq_right (by rw [(hgj n hn'.le).1]; exact Bool.false_ne_true)]
  rfl

end First

end

end Anderson3D.AugSweep
