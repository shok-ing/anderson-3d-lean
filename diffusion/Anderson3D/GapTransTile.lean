import Anderson3D.GapTransHyp

/-!
# Transfer stored → exact, 18: soundness of the stored decision

`TransSmall`: all numerical inputs of the transfer.  `TrialIn`: the inputs on the entering state of one
trial.  `trial_accept`, `trial_reject`: the two directions for one trial.
`tileSound_locDecision`: `TileSound` for `locDecision`.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.GapALegal Anderson3D.OrdinaryTile.GapAPre
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X η A C1 u0 ρ N : ℝ}
  {K : RowConst}

/-- **All numerical inputs of the transfer** for one tile: `X = t⁻¹`, `u0` bounds the entering lag, `ρ` is
the distance from the cascades to the complement of `Q_0`, `N` bounds the sites of a cascade. -/
structure TransSmall (T : TileConfig P H s l) (X η A C1 u0 ρ N : ℝ) (K : RowConst) : Prop where
  size : SizeC T X η
  gap : GapC T X A
  fix : FixOK T X
  coord : CoordSmall P H η
  rows : RowFits K T A C1
  L_big : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < H.L
  blk : BlkNum T X (u0 + 2 * T.t ^ Freedman.sPar) (5 / 2 * A)
    ((K.g * Real.exp (-(K.ν * ρ))) ^ 2 * Zsum (2 * K.ν)) N
  far : ∀ x ∈ casR T, ∀ y, y ∉ T.Q_0 → ρ ≤ dR x y

/-- **Inputs on the entering state of one trial**: exact data `st, m, σ`, stored data `rec, m', σ'` in the
box `B`, representative energy `Er`. -/
structure TrialIn (T : TileConfig P H s l) (X η A u0 : ℝ) (K : RowConst) (B : Finset (Torus3D H.L)) (Er : ℝ)
    (st : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool)
    (rec : Torus3D H.L → SiteData) (m' : Torus3D H.L → ℝ) (σ' : Torus3D H.L → Bool) : Prop where
  guard : GuardIn T B
  coord : ∃ C0, EntryCoord T η C0 σ (preSiteM T st m) (preMass st m)
  aux : ∀ i ∈ B, (preSiteM T st m i).kind = .auxiliary → |(preSiteM T st m i).a| ≤ X
  /-- Closeness of the stored variables and of the entering inverses. -/
  near : ∃ δ R, 0 ≤ δ ∧ X ^ 4900 * δ ≤ 1 ∧ RecAgree B δ st m m' σ σ' rec ∧
    EntG T X δ B R (initTileExecStateM T st m σ) (locInit T B Er rec m' σ')
  lag : ∀ i ∈ (initTileExecStateM T st m σ : TileExecState P H T).curSt.activeSet,
    ‖tileDiagU T (initTileExecStateM T st m σ) i‖ ≤ u0
  cap : CapK A (passSet T st) (initTileExecStateM T st m σ : TileExecState P H T)
  /-- Metric bound at the prefixes without alarm (`metricOK_free`). -/
  met : ∀ (ω : TileOmega P H T), ∀ k ≤ T.numSlots, (runTileFreeM T st m σ A k ω).spatialAlarm = false →
    MetricOK K.b (runTileFreeM T st m σ A k ω)

/-- The exact entering inverse is symmetric. -/
lemma initG_symm (hL : 3 ≤ H.L) (st : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool) :
    (initTileExecStateM T st m σ : TileExecState P H T).fullGᵀ = (initTileExecStateM T st m σ).fullG := by
  ext i j
  exact MassState.res_symm hL (msOf (initTileExecStateM T st m σ)) j i

/-- The box inverse is symmetric. -/
lemma boxRes_symm {L : ℕ} [NeZero L] (hL : 3 ≤ L) (B : Finset (Torus3D L)) (t : ℝ) (st : GlobalStageState L)
    (m : Torus3D L → ℝ) : (boxRes B t st m)ᵀ = boxRes B t st m := by
  have h1 : (mixedOp t st m)ᵀ = mixedOp t st m := by
    unfold mixedOp
    rw [Matrix.transpose_sub, Matrix.transpose_add, (SweepReset.negTorusAdj3D_props L hL).2.1, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.transpose_apply]
  unfold boxRes
  by_cases h : i ∈ trimBox B st ∧ j ∈ trimBox B st
  · rw [dite_eq_left h, dite_eq_left h.symm]
    have h2 := Matrix.transpose_nonsing_inv
      ((mixedOp t st m).submatrix (Subtype.val : {x // x ∈ trimBox B st} → _) Subtype.val)
    rw [Matrix.transpose_submatrix, h1] at h2
    exact congrFun (congrFun h2 ⟨i, h.1⟩) ⟨j, h.2⟩
  · rw [dite_eq_right h, dite_eq_right fun h' => h h'.symm]

section Trial
variable {B : Finset (Torus3D H.L)} {Er : ℝ} {st : GlobalStageState H.L} {m m' : Torus3D H.L → ℝ}
  {σ σ' : Torus3D H.L → Bool} {rec : Torus3D H.L → SiteData}

/-- The entering comparison, the blocks and the invertibility for one trial. -/
lemma TrialIn.core (I : TrialIn T X η A u0 K B Er st m σ rec m' σ') (h : TransSmall T X η A C1 u0 ρ N K)
    (ω : TileOmega P H T) :
    ∃ δ R, Ent T X δ B R (initTileExecStateM T st m σ) (locInit T B Er rec m' σ') ∧
      BlkHyp T X A (initTileExecStateM T st m σ) ω ∧
      ∀ k ≤ T.numSlots, (iterFree T A ω (initTileExecStateM T st m σ) k).spatialAlarm = false →
        IsUnit (tilePhysOp T (iterFree T A ω (initTileExecStateM T st m σ) k)).det := by
  obtain ⟨C0, hc⟩ := I.coord
  obtain ⟨δ, R, h0, h1, hA, hG⟩ := I.near
  have E : Ent T X δ B R (initTileExecStateM T st m σ) (locInit T B Er rec m' σ') :=
    ⟨entD_init h.size h0 h1 I.guard hA hc (fun v hv hk => preSiteM_slot v hv hk) I.aux, hG,
      entC_init h.size hc, h.fix, recZero_init, recZero_loc, initG_symm (by have := h.L_big; omega) st m σ,
      boxRes_symm (by have := h.L_big; omega) _ _ _ _⟩
  have D : RunData T A η C0 C1 K st m σ ω := ⟨hc, h.coord, h.rows, h.L_big, I.met ω⟩
  refine ⟨δ, R, E, blkHyp_run E D h.size I.lag ?_ h.far h.blk, fun k hk hal => unit_run D hk hal⟩
  have := I.cap
  rwa [passSet_eq_init T st m σ] at this

/-- **One trial, accept**: the stored middle bounds give the exact outer bounds. -/
theorem trial_accept (I : TrialIn T X η A u0 K B Er st m σ rec m' σ') (h : TransSmall T X η A C1 u0 ρ N K)
    (ω : TileOmega P H T) (hm : MidBound T A fun n => locRun T B Er rec m' σ' A n ω) :
    OuterBound T A fun n => runTileFreeM T st m σ A n ω := by
  obtain ⟨δ, R, E, hB, _⟩ := I.core h ω
  exact accept_free E h.gap ω hB hm

/-- **One trial, reject**: if the stored middle bounds fail, the exact trial has a spatial alarm or an
inner numerical failure. -/
theorem trial_reject (I : TrialIn T X η A u0 K B Er st m σ rec m' σ') (h : TransSmall T X η A C1 u0 ρ N K)
    (ω : TileOmega P H T) (hm : ¬ MidBound T A fun n => locRun T B Er rec m' σ' A n ω) :
    (runTilePrefixK T (passSet T st) st m σ A T.numSlots ω).spatialAlarm = true ∨
      ω ∈ trialFailM T st m σ A := by
  obtain ⟨δ, R, E, hB, hinv⟩ := I.core h ω
  exact reject_stopped E h.gap I.cap hB hinv hm

/-- An all-auxiliary trial never raises a spatial alarm, for every passive set. -/
lemma allAuxK_noAlarm (hall : T.allAux = true) (Q : Finset (Torus3D H.L)) (ω : TileOmega P H T) (k : ℕ) :
    (runTilePrefixK T Q st m σ A k ω).spatialAlarm = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans ?_ ih
    change (stepTileExecK T Q A ω (runTilePrefixK T Q st m σ A k ω)).spatialAlarm = _
    unfold stepTileExecK
    simp only [hall, or_true, ↓reduceIte]
    split_ifs <;> rfl

/-- Agreement of the records survives a rejected first trial. -/
lemma recAgree_reject {δ : ℝ} {Q : Finset (Torus3D H.L)} (h : RecAgree B δ st m m' σ σ' rec) :
    RecAgree B δ (markPending st (Q ∩ st.activeSet)) m m' σ σ' (rejectRec Q rec) := by
  have hk := markPending_kind st (Q ∩ st.activeSet)
  refine ⟨fun i hi => ?_, fun i hi hn => h.mass i hi (by rwa [hk i] at hn), h.sign, fun i hi hn => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eraseExact_eq_iff.mp (h.site i hi)
    have hiff : (i ∈ Q ∩ st.activeSet ∧ (st.site i).kind ≠ .terminal) ↔ (i ∈ Q ∧ (rec i).kind ≠ .terminal) := by
      rw [← h1]
      simp only [Finset.mem_inter, GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    unfold markPending rejectRec
    dsimp only
    by_cases hc : i ∈ Q ∧ (rec i).kind ≠ .terminal
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      exact eraseExact_eq_iff.mpr ⟨h1, h2, h3, h4, rfl, h6⟩
    · rw [ite_eq_right (fun hc' => hc (hiff.mp hc')), ite_eq_right hc]
      exact h.site i hi
  · have h1 := h.near i hi (by rwa [hk i] at hn)
    unfold markPending
    dsimp only
    split_ifs <;> exact h1

end Trial

section Sound
variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω} {acc : SweepAccM H.L sch.nT} {k : Fin sch.nT}
  {B : Finset (Torus3D H.L)} {Er : ℝ} {rec : Torus3D H.L → SiteData} {m' : Torus3D H.L → ℝ}
  {σ' : Torus3D H.L → Bool} {X' η' C1' u0' ρ' N' : ℝ} {K' : RowConst}

/-- **Soundness of the stored decision.**  The first trial is compared from the accumulator, the retry
from the rollback state, which is used only after a rejected first trial. -/
theorem tileSound_locDecision (h : TransSmall (sch.cfg k) X η sch.A_pass C1 u0 ρ N K)
    (h' : TransSmall (sch.retryCfg k) X' η' sch.A_pass C1' u0' ρ' N' K')
    (I : TrialIn (sch.cfg k) X η sch.A_pass u0 K B Er acc.st acc.mass (sch.signOf acc.st) rec m' σ')
    (I' : (locDecision sch k B Er rec m' σ' (sch.seed k ω)).accept = false →
      TrialIn (sch.retryCfg k) X' η' sch.A_pass u0' K' B Er (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) (rejectRec (sch.cfg k).Q_test rec) m' σ') :
    TileSound sch ω acc k (locDecision sch k B Er rec m' σ' (sch.seed k ω)) := by
  classical
  refine ⟨fun hacc => ?_, fun hacc ω' hω' => ?_, fun hacc => ?_, fun hacc hnone sd => ?_⟩
  · exact trial_accept I h _ (of_decide_eq_true hacc)
  · refine trial_accept (I' hacc) h' ω' ?_
    unfold locDecision at hω'
    dsimp only at hω'
    split_ifs at hω' with hex
    rw [← Option.some.inj hω']
    exact (SweepCommit.firstAdmissibleAuxSeed_spec _ hex).1
  · exact trial_reject I h _ (of_decide_eq_false hacc)
  · unfold locDecision at hnone
    dsimp only at hnone
    split_ifs at hnone with hex
    refine (trial_reject (I' hacc) h' (auxOmega _ sd) fun hm => hex ⟨sd, hm⟩).resolve_left ?_
    rw [allAuxK_noAlarm (sch.hretry_aux k)]
    exact Bool.false_ne_true

end Sound

end

end Anderson3D.GapTrans
