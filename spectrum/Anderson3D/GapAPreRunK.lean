import Anderson3D.GapAPreForm

/-!
# Part A, prefix legality for the run with an explicit passive set

An unstopped step of the run over `K` equals the original step with a larger passive cap `A'`: the
cap enters only the stopping flag (`step_big`, `run_big`). So the facts about steps carry over.
`coreK_prefix`: the core facts and the telescoped comparison form at every unstopped prefix of
`runTilePrefixK` with `K = passSet T st0`, for every sample.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.GapA.Exec Anderson3D.GapAL Anderson3D.GapALegal
open AndersonTools

open private rel_dite rel_ite from Anderson3D.GapAPassRun

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- All passive tests over `K_0` are satisfied with the cap `A'`. -/
def BigA (A' : ℝ) (st : TileExecState P H T) : Prop :=
  ∀ i j, ‖st.fullG i j‖ < 2 * A' ∧ torusSpatialWeight H.L i j * ‖st.fullG i j‖ < 2 * A'

lemma exists_bigA (st : TileExecState P H T) : ∃ A₀ : ℝ, ∀ A' ≥ A₀, BigA A' st := by
  refine ⟨1 + ∑ i, ∑ j, (‖st.fullG i j‖ + torusSpatialWeight H.L i j * ‖st.fullG i j‖),
    fun A' hA i j => ?_⟩
  have hw0 : ∀ i j, 0 ≤ torusSpatialWeight H.L i j * ‖st.fullG i j‖ := fun i j =>
    mul_nonneg (wt_nonneg i j) (norm_nonneg _)
  have hw := hw0 i j
  have h0 : ∀ i j, 0 ≤ ‖st.fullG i j‖ + torusSpatialWeight H.L i j * ‖st.fullG i j‖ := fun i j =>
    add_nonneg (norm_nonneg _) (hw0 i j)
  have h1 := (Finset.single_le_sum (fun j _ => h0 i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (‖st.fullG i j‖ +
      torusSpatialWeight H.L i j * ‖st.fullG i j‖)) (fun i _ => Finset.sum_nonneg fun j _ => h0 i j)
      (Finset.mem_univ i))
  have h2 := norm_nonneg (st.fullG i j)
  constructor <;> linarith

/-- Outcomes of the step over `K` with cap `A` and of the original step with cap `A'`. -/
def PairA (K : Finset (Torus3D H.L)) (A A' : ℝ) (st a b : TileExecState P H T) : Prop :=
  b = a ∨ a.stopped = true ∨ ∃ pre V far, a = advanceTileRecordsK T K A st pre V far ∧
    b = advanceTileRecords T A' st pre V far

lemma pairA_step (K : Finset (Torus3D H.L)) (A A' : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) :
    PairA K A A' st (stepTileExecK T K A ω st) (stepTileExec T A' ω st) := by
  unfold stepTileExecK stepTileExec
  refine rel_dite _ (fun hk => ?_) (fun _ => Or.inl rfl)
  refine rel_ite _ (fun _ => Or.inl rfl) (fun _ => ?_)
  refine rel_dite _ (fun hrem => ?_) (fun _ => Or.inl rfl)
  refine rel_ite _ (fun _ => Or.inl rfl) (fun hterm => ?_)
  refine rel_ite _ (fun _ => Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩)) (fun _ => ?_)
  refine rel_ite _ (fun _ => ?_) (fun _ => Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩))
  exact rel_ite _ (fun _ => Or.inr (Or.inl rfl)) (fun _ => Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩))

/-- **An unstopped step over `K` is the original step with a larger cap.** -/
theorem step_big {K : Finset (Torus3D H.L)} {A A' : ℝ} {ω : TileOmega P H T}
    {st : TileExecState P H T} (h : (stepTileExecK T K A ω st).stopped = false)
    (hA : BigA A' (stepTileExecK T K A ω st)) :
    stepTileExec T A' ω st = stepTileExecK T K A ω st := by
  rcases pairA_step K A A' ω st with h1 | h1 | ⟨pre, V, far, h1, h2⟩
  · exact h1
  · rw [h1] at h; cases h
  · rw [h1] at h hA ⊢
    rw [h2]
    have hs : (advanceTileRecords T A' st pre V far).stopped = false := by
      unfold advanceTileRecordsK checkStopThresholdsK at h
      unfold advanceTileRecords checkStopThresholds
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
      refine ⟨h.1, ?_⟩
      rintro ⟨i, _, j, _, h3 | ⟨_, h3⟩⟩
      · exact absurd h3 (not_le.mpr (hA i j).1)
      · exact absurd h3 (not_le.mpr (hA i j).2)
    have e : advanceTileRecords T A' st pre V far =
        { advanceTileRecordsK T K A st pre V far with
          stopped := (advanceTileRecords T A' st pre V far).stopped } := rfl
    rw [e, hs, ← h]

/-- **The run over `K` up to an unstopped prefix is the original run with a larger cap.** -/
theorem run_big {K : Finset (Torus3D H.L)} {A : ℝ} {st0 : GlobalStageState H.L}
    {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T} (k : ℕ)
    (h : (runTilePrefixK T K st0 mass0 σ₀ A k ω).stopped = false) :
    ∃ A₀ : ℝ, ∀ A' ≥ A₀, ∀ j ≤ k, runTilePrefixM T st0 mass0 σ₀ A' j ω =
      runTilePrefixK T K st0 mass0 σ₀ A j ω := by
  induction k with
  | zero => exact ⟨0, fun A' _ j hj => by rw [Nat.le_zero.mp hj]; rfl⟩
  | succ k ih =>
    have h' := stepTileExecK_stopped_false_of_succ T A ω (runTilePrefixK T K st0 mass0 σ₀ A k ω) h
    obtain ⟨A₁, h1⟩ := ih h'
    obtain ⟨A₂, h2⟩ := exists_bigA (runTilePrefixK T K st0 mass0 σ₀ A (k + 1) ω)
    refine ⟨max A₁ A₂, fun A' hA j hj => ?_⟩
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · exact h1 A' ((le_max_left _ _).trans hA) j (by omega)
    · have : j = k + 1 := by omega
      subst this
      change stepTileExec T A' ω (runTilePrefixM T st0 mass0 σ₀ A' k ω) =
        stepTileExecK T K A ω (runTilePrefixK T K st0 mass0 σ₀ A k ω)
      rw [h1 A' ((le_max_left _ _).trans hA) k le_rfl]
      exact step_big h (h2 A' ((le_max_right _ _).trans hA))

/-- **Structure and comparison form at every unstopped prefix of the run over the passive set.** -/
theorem structK_prefix {η C0 A_pass : ℝ} (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T)
    (hA : 1 ≤ A_pass) (hC0 : 0 ≤ C0) (hcs : CoordSmall P H η) (hts : TileSmall T A_pass C0)
    (hent : EntryCoord T η C0 σ₀ (preSiteM T st0 mass0) (preMass st0 mass0))
    (hmat : MatCore (initTileExecStateM T st0 mass0 σ₀))
    (hpas : PassiveOn (passSet T st0) A_pass (initTileExecStateM T st0 mass0 σ₀)) (k : ℕ)
    (hk : k ≤ T.numSlots)
    (hstop : (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω).stopped = false) :
    PreFacts T A_pass σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0)
        (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω) ∧
      FormTel (initTileExecStateM T st0 mass0 σ₀)
        (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω) := by
  have hal : ∀ j, (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω).stopped = false →
      (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω).spatialAlarm = false := by
    intro j hj
    cases ha : (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω).spatialAlarm with
    | false => rfl
    | true => rw [alarm_stoppedK T st0 mass0 σ₀ A_pass ω j ha] at hj; cases hj
  have hinv : ∀ j ≤ T.numSlots,
      (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω).stopped = false →
      StInv T σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0)
        (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω) := by
    intro j hj hs
    have h1 := runTilePrefixK_eq_free T st0 mass0 σ₀ A_pass ω hs
    have h2 := hal j hs
    rw [h1] at h2 ⊢
    exact runTileFreeM_inv T st0 mass0 σ₀ A_pass ω j hj h2
  have hP : ∀ j, (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω).stopped = false →
      Passive A_pass (preSiteM T st0 mass0)
        (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω) := fun j hs =>
    (passiveOn_passSet_iff st0 mass0 A_pass _).mp (runTilePrefixK_passive T st0 mass0 σ₀ A_pass ω hpas j hs)
  induction k with
  | zero =>
    refine ⟨⟨hinv 0 (Nat.zero_le _) hstop, hmat, hP 0 hstop, hal 0 hstop⟩,
      ⟨fun _ _ => 0, fun _ _ => rfl, ?_, fun f => ?_⟩⟩
    · change rawL T (initTileExecStateM T st0 mass0 σ₀) = _
      have h0 : (initTileExecStateM T st0 mass0 σ₀).recL = 0 := rfl
      have h1 : lapC (fun _ _ : PortIdx T => (0 : ℝ)) = 0 := by
        ext a c
        change ((TrialUpdates.graphLaplacian (fun _ _ => (0 : ℝ)) a c : ℝ) : ℂ) = 0
        unfold TrialUpdates.graphLaplacian; simp
      unfold rawL
      dsimp only
      rw [h0, h1, Matrix.mul_zero, Matrix.zero_mul]
    · rw [gForm_zero, add_zero]; exact le_rfl
  | succ k ih =>
    have hs := stepTileExecK_stopped_false_of_succ T A_pass ω
      (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω) hstop
    obtain ⟨hf, hform⟩ := ih (by omega) hs
    obtain ⟨A', hA'⟩ := exists_bigA (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass (k + 1) ω)
    have he : stepTileExec T A' ω (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω) =
        runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass (k + 1) ω :=
      step_big hstop (hA' A' le_rfl)
    have hsh := stepShape_of_unstopped A' ω _ hf.sites.1.rem_nd (he ▸ hstop)
    rw [he] at hsh
    have hmat' := matCore_step hsh hf.mat (stepReady_of hA hC0 hcs hts hent
      (fun v hv h => preSiteM_slot v hv h) hf.sites hf.mat hf.passive)
    refine ⟨⟨hinv (k + 1) hk hstop, hmat', hP _ hstop, hal _ hstop⟩,
      form_step hsh hf.sites.1.rem_nd hf.mat hmat' (fun i hi => ?_) hform⟩
    exact P.hcr_pos.le.trans
      (siteOK_of_stInv hcs hent hf.sites i (Finset.mem_filter.mp hi).2).r_lo

/-- **Core facts at every unstopped prefix**, for every sample. -/
theorem coreK_prefix {K : RowConst} {Rc : RunConst} {A_pass C0 R η C_e : ℝ}
    (hT : TileFits T K Rc A_pass C0 R η) (hCe : 0 ≤ C_e) {σ₀ : Torus3D H.L → Bool}
    {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
    (hE : EntryData T K Rc A_pass C0 R η C_e σ₀ st0 mass0)
    (hmet0 : MetricOK K.b (initTileExecStateM T st0 mass0 σ₀)) (ω : TileOmega P H T) (k : ℕ)
    (hk : k ≤ T.numSlots)
    (hstop : (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω).stopped = false)
    (hmet : MetricOK K.b (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω)) :
    PrefixCore T K A_pass C0 C_e σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0)
        (initTileExecStateM T st0 mass0 σ₀)
        (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω) ∧
      FormTel (initTileExecStateM T st0 mass0 σ₀)
        (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω) := by
  have hL3 : 3 ≤ H.L := by have := hT.L_big; omega
  have hC1 : 0 ≤ C0 + 1 := by linarith [hT.C0_nn]
  have hent := entryCoord_init hT.C0_nn hT.conv hE.sites
  have hfac := fun j hj hs => structK_prefix T st0 mass0 σ₀ ω hT.A_ge hC1 hT.coord hT.tile hent
    (matCore_init hL3 hE.ok σ₀) (passive_init hT hE) j hj hs
  obtain ⟨A₀, hA₀⟩ := run_big k hstop
  have hrun := hA₀ A₀ le_rfl
  have hun : ∀ j ≤ k, (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω).stopped = false :=
    fun j hj => runTilePrefixK_unstopped_of_le T st0 mass0 σ₀ A_pass ω hj hstop
  have hnd : ∀ j ≤ k, (runTilePrefixM T st0 mass0 σ₀ A₀ j ω).remSlots.Nodup := fun j hj => by
    rw [hrun j hj]; exact (hfac j (hj.trans hk) (hun j hj)).1.sites.1.rem_nd
  have hstop' : (runTilePrefixM T st0 mass0 σ₀ A₀ k ω).stopped = false := by
    rw [hrun k le_rfl]; exact hstop
  have hE' := E_prefix T st0 mass0 σ₀ ω k hnd hstop'
  obtain ⟨hr, hc⟩ := rec_prefix T st0 mass0 σ₀ ω k hnd hstop'
  rw [hrun k le_rfl] at hE' hr hc
  exact ⟨core_of_facts hT hCe hE hmet0 (hfac 0 (Nat.zero_le _) (hun 0 (Nat.zero_le _))).1.sites
    (hfac k hk hstop).1 hE' hr hc hmet, (hfac k hk hstop).2⟩

end

end Anderson3D.OrdinaryTile.GapAPre
