import Anderson3D.MsdTileCon

/-!
# The masses after a slot

Moment proof, step 5, for the actual run.

* `step_mass`: an unstopped step at the site `x`. If `x` is terminal, then nothing changes. Otherwise the active sites after the step were
  active before, the mass of `x` is `q`, and the other masses are unchanged.
* `post_mass`, `post_term`: the same for the outcome `(idx, q)` of slot `k`.
* **`post_bT`**: the diagonal after the slot is at most the one before, minus the weight of the pivot.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open scoped BigOperators Matrix

open private bfsCascade_root_and_unmarked from Anderson3D.TileMatrixMoments

noncomputable section

set_option linter.unusedSectionVars false

section Step

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) {K : Finset (Torus3D H.L)} (A_pass : ℝ)
  (ω : TileOmega P H T) (st : TileExecState P H T)

/-- **The masses after a step.** -/
theorem step_mass (hk : st.stepIdx < T.numSlots) (hs : st.stopped = false)
    (hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length)
    (hs' : (stepTileExecG T K A_pass ω st).stopped = false) {x : Torus3D H.L}
    (hx : x = st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem) :
    ((st.curSt.site x).kind = .terminal → (stepTileExecG T K A_pass ω st).curSt = st.curSt ∧
      (stepTileExecG T K A_pass ω st).portMass = st.portMass ∧ (stepTileExecG T K A_pass ω st).fullG = st.fullG) ∧
    ((st.curSt.site x).kind ≠ .terminal → ∀ i ∈ (stepTileExecG T K A_pass ω st).curSt.activeSet, i ∈ st.curSt.activeSet ∧
      (stepTileExecG T K A_pass ω st).portMass i = if i = x then P.q else st.portMass i) := by
  subst hx
  revert hs'
  unfold stepTileExecG
  simp only [hk, ↓reduceDIte, hs, Bool.false_eq_true, ↓reduceIte, hrem]
  set x := st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'hrem
  by_cases hterm : (st.curSt.site x).kind = .terminal
  · simp only [hterm, ↓reduceIte]
    exact fun _ => by simp
  · simp only [hterm, ↓reduceIte]
    refine fun hs' => ⟨fun h => h.elim, fun _ i hi => ?_⟩
    have hact : ∀ (st₁ : GlobalStageState H.L), i ∈ st₁.activeSet → (st₁.site i).kind ≠ .terminal := fun st₁ h => (mem_filter.1 h).2
    have hact' : (st.curSt.site i).kind ≠ .terminal → i ∈ st.curSt.activeSet := fun h => mem_filter.2 ⟨mem_univ _, h⟩
    by_cases haux : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
    · simp only [haux, ↓reduceIte] at hi ⊢
      refine ⟨hact' ?_, rfl⟩
      have h1 := hact _ hi
      change (if i = x then (auxSlotUpdate P T.t (st.curSt.site x) (omegaAuxBit T ω ⟨st.stepIdx, hk⟩) (st.fullG x x)).1
        else st.curSt.site i).kind ≠ .terminal at h1
      by_cases e : i = x
      · rw [e]; exact hterm
      · rwa [ite_eq_right e] at h1
    · simp only [haux, ↓reduceIte] at hi hs' ⊢
      by_cases hrev : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω x = true
      · simp only [hrev, and_self, ↓reduceIte] at hi hs' ⊢
        have hroot := (bfsCascade_root_and_unmarked T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
          (omegaFinalSign T st.savedSign ω) x).2.1
        cases hab : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
          (omegaFinalSign T st.savedSign ω) x).aborted
        · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          have h1 := hact _ hi
          change (if i ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
            (omegaFinalSign T st.savedSign ω) x).queried then _ else st.curSt.site i).kind ≠ .terminal at h1
          by_cases hz : i ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
            (omegaFinalSign T st.savedSign ω) x).queried
          · rw [ite_eq_left hz] at h1
            exact absurd rfl h1
          · rw [ite_eq_right hz] at h1
            refine ⟨hact' h1, ?_⟩
            have e : i ≠ x := fun e => hz (by rw [e]; exact hroot)
            rw [ite_eq_right e]
            exact ite_eq_right hz
        · simp only [hab, ↓reduceIte] at hs'
          exact absurd hs' (by decide)
      · simp only [hrev, ↓reduceIte] at hi ⊢
        refine ⟨hact' ?_, rfl⟩
        have h1 := hact _ hi
        change (if i = x then (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) (omegaNextFlip T ω x)).1
          else st.curSt.site i).kind ≠ .terminal at h1
        by_cases e : i = x
        · rw [e]; exact hterm
        · rwa [ite_eq_right e] at h1

end Step

section Post

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {st0 : GlobalStageState H.L} {initSign : Torus3D H.L → Bool} {A_pass C_pre : ℝ} {k : ℕ} {hk : k < T.numSlots}
  {ω : TileOmega P H T} (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)

/-- The masses after the outcome `(idx, q)`. -/
theorem post_mass (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω)
    (hs : (postSt T st0 initSign A_pass k hk ω idx q).stopped = false) :
    (((slotSt T st0 initSign A_pass k ω).curSt.site (pivX hns hk idx)).kind = .terminal →
      (postSt T st0 initSign A_pass k hk ω idx q).curSt = (slotSt T st0 initSign A_pass k ω).curSt ∧
      (postSt T st0 initSign A_pass k hk ω idx q).portMass = (slotSt T st0 initSign A_pass k ω).portMass ∧
      (postSt T st0 initSign A_pass k hk ω idx q).fullG = (slotSt T st0 initSign A_pass k ω).fullG) ∧
    (((slotSt T st0 initSign A_pass k ω).curSt.site (pivX hns hk idx)).kind ≠ .terminal →
      ∀ i ∈ (postSt T st0 initSign A_pass k hk ω idx q).curSt.activeSet, i ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet ∧
        (postSt T st0 initSign A_pass k hk ω idx q).portMass i =
          if i = pivX hns hk idx then P.q else (slotSt T st0 initSign A_pass k ω).portMass i) := by
  have hov := GapAPassG.runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx q.1 q.2
  dsimp only at hov
  have hi : (slotSt T st0 initSign A_pass k ω).stepIdx = k := GapAPassG.runTilePrefix_stepIdx T st0 initSign A_pass k ω
  have hk' : (slotSt T st0 initSign A_pass k ω).stepIdx < T.numSlots := by rw [hi]; exact hk
  have e : (omegaLehmer T (ov T st0 initSign A_pass k hk ω idx q) ⟨_, hk'⟩).val = idx.val := by
    have : (⟨_, hk'⟩ : Fin T.numSlots) = ⟨k, hk⟩ := Fin.ext hi
    rw [this, hov.2.1]
  have hp : postSt T st0 initSign A_pass k hk ω idx q =
      stepTileExecG T (KP T) A_pass (ov T st0 initSign A_pass k hk ω idx q) (slotSt T st0 initSign A_pass k ω) := hov.2.2.2
  rw [hp] at hs ⊢
  refine step_mass T A_pass (ov T st0 initSign A_pass k hk ω idx q) (slotSt T st0 initSign A_pass k ω) hk' hns
    (by rw [e]; exact slot_len hns hk idx) hs ?_
  unfold pivX
  simp only [e]

/-- At a terminal pivot nothing changes. -/
lemma post_term (av : Torus3D H.L → ℝ) (β : ℝ) (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω)
    (hs : (postSt T st0 initSign A_pass k hk ω idx q).stopped = false)
    (hx : pivX hns hk idx ∉ (slotSt T st0 initSign A_pass k ω).curSt.activeSet) :
    rawH T (postSt T st0 initSign A_pass k hk ω idx q) = rawH T (slotSt T st0 initSign A_pass k ω) ∧
      bT T av β (postSt T st0 initSign A_pass k hk ω idx q) = bT T av β (slotSt T st0 initSign A_pass k ω) := by
  have ht : ((slotSt T st0 initSign A_pass k ω).curSt.site (pivX hns hk idx)).kind = .terminal := by
    by_contra h
    exact hx (mem_filter.2 ⟨mem_univ _, h⟩)
  obtain ⟨h1, h2, h3⟩ := (post_mass hns idx q hs).1 ht
  constructor
  · unfold rawH; rw [h1, h3]
  · unfold bT; rw [h1, h2]

variable (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω))
include hpre

/-- **The diagonal after the slot.** -/
theorem post_bT {av : Torus3D H.L → ℝ} {β ζ : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ P.q) (hζ : 0 ≤ ζ)
    (hav : AvOk T av ζ (slotSt T st0 initSign A_pass k ω)) (idx : Fin (T.numSlots - k))
    (q : Bool × Rest T st0 initSign A_pass k hk ω) (hs : (postSt T st0 initSign A_pass k hk ω idx q).stopped = false)
    (hx : pivX hns hk idx ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet) (i : Torus3D H.L) :
    0 ≤ bT T av β (postSt T st0 initSign A_pass k hk ω idx q) i ∧
      bT T av β (postSt T st0 initSign A_pass k hk ω idx q) i ≤ bT T av β (slotSt T st0 initSign A_pass k ω) i -
        if i = pivX hns hk idx then thT T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) else 0 := by
  have hm := (post_mass hns idx q hs).2 (mem_filter.1 hx).2
  have hr := pivX_mem hns (hk := hk) idx
  obtain ⟨t1, t2⟩ := bT_theta hpre hβ hav hx hr
  by_cases hi : i ∈ (postSt T st0 initSign A_pass k hk ω idx q).curSt.activeSet
  · obtain ⟨ha, e⟩ := hm i hi
    unfold bT
    rw [ite_eq_left hi, ite_eq_left ha, e]
    by_cases hix : i = pivX hns hk idx
    · rw [ite_eq_left hix, ite_eq_left hix]
      refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
      rw [hix, hpre.hpm_rem _ hr hx]
      have e2 : av (pivX hns hk idx) ^ 2 * (1 - β) =
          av (pivX hns hk idx) ^ 2 * (P.q - β) + av (pivX hns hk idx) ^ 2 * P.w := by unfold ScaleParams.w; ring
      linarith
    · rw [ite_eq_right hix, ite_eq_right hix, sub_zero]
      have := (hpre.hpm_act i ha).1
      exact ⟨mul_nonneg (sq_nonneg _) (by linarith), le_rfl⟩
  · have e : bT T av β (postSt T st0 initSign A_pass k hk ω idx q) i = 0 := by unfold bT; exact ite_eq_right hi
    rw [e]
    refine ⟨le_rfl, ?_⟩
    split_ifs with hix
    · rw [hix]; linarith
    · rw [sub_zero]; exact (bT_bd hpre hβ0 hβ hζ hav i).1

end Post

end

end Anderson3D.Msd
