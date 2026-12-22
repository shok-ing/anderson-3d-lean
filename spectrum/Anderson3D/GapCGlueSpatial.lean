import Anderson3D.GapB8
import Anderson3D.GapBIn7
import Anderson3D.GapAExec2Signs
import Anderson3D.GapCBFS

/-!
# Part C glue: a spatial stop of a heat run is a count alarm

A heat run ends with `.spatialFail` only at a step where more than `B0` contacted sites with a
reversing reply lie within `10 t^{-χ}` of one centre (`spatialFail_witness`). The replies are the true
signs, and the stored value is the report of stage `s + 1`, so a reversal is a true flip after stage
`s + 1` (`flipTail_of_reversal`). So the count alarm `spatialCountAlarmFlipEvent` holds at the centre,
which lies within `t^{-8}` of the component (`spatial_leaf`).
-/

namespace Anderson3D.GapCGlue

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.GapBIn
open AndersonTools
open AndersonTools.Freedman

noncomputable section

section Run

variable {L : ℕ} [NeZero L] {ctx : HeatExecCtx L}

lemma selectPrimary_ne_spatial (r : RichHeatState ctx) (x : {w // w ∈ ctx.D.extCoords}) :
    (selectPrimaryOrFail ctx r x).status ≠ .spatialFail := by
  unfold selectPrimaryOrFail
  dsimp only
  split_ifs <;> (intro h'; cases h')

/-- The level loop never stops spatially. -/
lemma advance_ne_spatial (a : Addr ctx) : ∀ (n : ℕ) (r : RichHeatState ctx), r.status ≠ .spatialFail →
    (advanceLevels ctx a n r).status ≠ .spatialFail := by
  intro n
  induction n with
  | zero =>
    intro r h
    unfold advanceLevels
    split_ifs
    · exact selectPrimary_ne_spatial _ _
    · intro h'; cases h'
  | succ n ih =>
    intro r h
    unfold advanceLevels
    split
    · exact selectPrimary_ne_spatial _ _
    · dsimp only
      split_ifs
      · exact selectPrimary_ne_spatial _ _
      · intro h'; cases h'
      · intro h'; cases h'
      · split
        · intro h'; cases h'
        · split_ifs
          · intro h'; cases h'
          · exact ih _ h
          · intro h'; cases h'
      · intro h'; cases h'

/-- A step stops spatially only when the spatial test fires. -/
lemma step_spatial (a : Addr ctx) (r : RichHeatState ctx) (c : {w // w ∈ ctx.D.extCoords}) (b : Bool)
    (h : (richStepWith ctx a r c b).status = .spatialFail) :
    (projBranchState ctx r).spatialStopTriggered c b = true := by
  by_contra hn
  revert h
  dsimp only [richStepWith]
  rw [ite_eq_right hn]
  split_ifs
  · intro h'; cases h'
  · cases popUnreadQueue ctx (richStepMid ctx r c b).readSet (richStepMid ctx r c b).queue with
    | some q => intro h'; cases h'
    | none => exact advance_ne_spatial a _ _ fun h' => by cases h'

lemma init_facts (a : Addr ctx) (ω : Replies ctx) : (richRun ctx a 0 ω).revCenters = ∅ := by
  have h := (richRun_rev_and_read_counts ctx a ω 0).1
  rw [Finset.range_zero, Finset.sum_empty] at h
  exact Finset.card_eq_zero.mp (by exact_mod_cast h)

lemma init_ne_spatial (a : Addr ctx) (ω : Replies ctx) :
    (richRun ctx a 0 ω).status ≠ .spatialFail := by
  dsimp only [richRun, richInit]
  split
  · intro h'; cases h'
  · split_ifs
    · exact advance_ne_spatial a _ _ fun h' => by cases h'
    · intro h'; cases h'

open Classical in
/-- Every recorded reversal centre was contacted with a reversing reply. -/
lemma rev_of_mem (a : Addr ctx) (ω : Replies ctx) (k : ℕ) :
    ∀ w ∈ (richRun ctx a k ω).revCenters, heatIsReversal (ctx.D.inp.b_ext w.1) (ω w) = true := by
  induction k with
  | zero => intro w hw; rw [init_facts] at hw; simp at hw
  | succ k ih =>
    rcases run_succ a k ω with ⟨_, c, _, h⟩ | ⟨_, h⟩
    · intro w hw
      rw [h, b8_step_revCenters] at hw
      change w ∈ (if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then
        insert c (richRun ctx a k ω).revCenters else (richRun ctx a k ω).revCenters) at hw
      split_ifs at hw with hr
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hr
        · exact ih w hw
      · exact ih w hw
    · rw [h]; exact ih

/-- **Witness of a spatial stop.** -/
theorem spatialFail_witness (a : Addr ctx) (ω : Replies ctx) (k : ℕ)
    (h : (richRun ctx a k ω).status = .spatialFail) :
    ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ ∃ z ∈ ctx.D.inp.Q,
      ∃ S : Finset {w // w ∈ ctx.D.extCoords}, ctx.D.inp.B0 < S.card ∧
        ∀ w ∈ S, (torusL1Dist L w.1 z : ℝ) ≤ 10 * ctx.D.inp.t ^ (-chiPar) ∧
          heatIsReversal (ctx.D.inp.b_ext w.1) (ω w) = true ∧
          ∃ b ∈ ctx.D.inp.B, (torusL1Dist L w.1 b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ) := by
  classical
  induction k with
  | zero => exact absurd h (init_ne_spatial a ω)
  | succ k ih =>
    rcases run_succ a k ω with ⟨_, c, _, hs⟩ | ⟨_, hs⟩
    · have hsp := step_spatial a _ c (ω c) (hs ▸ h)
      have hrc := b8_step_revCenters ctx a (richRun ctx a k ω) c (ω c)
      rw [← hs] at hrc
      unfold HeatBranchState.spatialStopTriggered at hsp
      rw [decide_eq_true_iff] at hsp
      obtain ⟨hlate, z, hz, hcard⟩ := hsp
      refine ⟨hlate, z, hz, ((richRun ctx a (k + 1) ω).revCenters).filter fun w =>
        (torusL1Dist L w.1 z : ℝ) ≤ 10 * ctx.D.inp.t ^ (-chiPar), ?_, fun w hw => ?_⟩
      · rw [hrc]; exact hcard
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hw
        have hinv := richRun_invariant ctx a (k + 1) ω
        exact ⟨h2, rev_of_mem a ω (k + 1) w h1,
          hinv.hT_loc w.1 (Finset.mem_image_of_mem _ (hinv.hrev_sub h1))⟩
    · rw [hs] at h; exact ih h

end Run

/-! ## Reversals are late true flips -/

section Flip

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}

lemma exists_flip_of_suffix {m : ℕ} (f : Fin (m - 1) → Bool) (j : ℕ)
    (h : flipSuffixXor f j = true) : ∃ i : Fin (m - 1), j ≤ i.val + 1 ∧ f i = true := by
  by_contra hn
  push Not at hn
  have hgen : ∀ l : List (Fin (m - 1)),
      l.foldr (fun i acc => if j ≤ i.val + 1 then xor (f i) acc else acc) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldr_cons, ih]
      split_ifs with ha
      · have := hn a ha
        cases hf : f a
        · rfl
        · exact absurd hf this
      · rfl
  unfold flipSuffixXor at h
  rw [hgen] at h
  cases h

/-- **A reversal is a true flip after the stage of the report.** -/
theorem flipTail_of_reversal {ω : FullOmega H.L H.m PrivCoord PrivVal} {x : Torus3D H.L} {j : ℕ}
    (hj : j ≠ 0)
    (h : heatIsReversal (stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x)
      (fun i => ω (.inr (.inl (x, i)))) j) (fullOmegaTrueSign ω x) = true) :
    fullOmegaFlips ω ∈ siteFlipTailEvent H.L H.m j x := by
  have hmag := Anderson3D.GapA.Exec.reportMag_pos P H (n := j) (by omega)
  have hx : flipSuffixXor (fun i => fullOmegaFlips ω (x, i)) j = true := by
    unfold stageReportAt at h
    rw [ite_eq_right hj] at h
    change heatIsReversal (Anderson3D.signVal (reverseSignAt (fullOmegaTrueSign ω x)
      (fun i => fullOmegaFlips ω (x, i)) j) * _) _ = true at h
    unfold reverseSignAt at h
    unfold heatIsReversal at h
    cases hη : fullOmegaTrueSign ω x <;>
      cases hs : flipSuffixXor (fun i => fullOmegaFlips ω (x, i)) j <;>
      rw [hη, hs] at h <;> (simp [Anderson3D.signVal, hmag.le] at h ⊢; try linarith)
  obtain ⟨i, hi, hf⟩ := exists_flip_of_suffix _ _ hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by omega, hf⟩

end Flip

end

end Anderson3D.GapCGlue
