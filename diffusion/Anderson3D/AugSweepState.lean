import Anderson3D.AugSweepLink

/-!
# The augmented sweep, part 12: the record of a slot, read from the states

`recSt κ U bit st st'` is the error of the augmented one-update identity between the
states `st` and `st'` before and after a slot: the difference of `h κ(h)`, `h = U √t G Uᵀ`, minus the pivot term, at the
index pairs which are alive after the slot. It is a function of the two states, not of the sample.

* `boxM`, `liveS`: restriction to an index set; the indices which are live at a state.
* `recSt_congr`: it uses only the lists of slots, the active sets and the Green matrices.
* `recSt_ov`: at the sample with a prescribed outcome it is the record `tileRec` of `AugSweepTile`, or `0` if the site of
  the slot is terminal.
* `sum_slots`: a sum over the numbers of the remaining slots is a sum over the pivots.
* `recSt_step`: the runs with the two stopping rules have the same record at a common state.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

section Def

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The active site whose slot was used between the two states. -/
def usedX (st st' : TileExecState P H T) : Finset (Torus3D H.L) :=
  (st.remSlots.toFinset \ st'.remSlots.toFinset) ∩ st.curSt.activeSet

/-- The stacked kernel `h κ(h)`. -/
def stackK (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (st : TileExecState P H T) : Matrix ι ι ℂ := fun i l =>
  (U * rawH T st * Uᵀ) i l * κ ((U * rawH T st * Uᵀ) i l)

/-- The pivot column `p κ(p)`. -/
def stackP (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (st : TileExecState P H T) : Matrix ι (Torus3D H.L) ℂ :=
  fun i x => (U * rawH T st) i x * κ ((U * rawH T st) i x)

/-- The indices lost between the two states: the bit row of the pivot and the rows which touch a removed site. -/
def lostIx (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι) (st st' : TileExecState P H T) : Finset ι :=
  (usedX st st').image bit ∪ touch U (st.curSt.activeSet \ st'.curSt.activeSet)

/-- **The record of a slot from the states.** -/
def recSt (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι) (st st' : TileExecState P H T) :
    Matrix ι ι ℂ :=
  cut (lostIx U bit st st') fun i l => stackK κ U st' i l - stackK κ U st i l -
    ∑ x ∈ usedX st st', stackP κ U st i x * pivC T κ st x * stackP κ U st l x

/-- The matrix restricted to the index set `B`, extended by `0`. -/
def boxM (B : Finset ι) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := fun i l => if i ∈ B ∧ l ∈ B then M i l else 0

/-- **The live indices** at a state with active set `act` and masses `mass`: the rows which touch active sites only, and
of the bits only those whose site has mass `1`, that is, has not been visited. -/
def liveS {L : ℕ} [NeZero L] (U : Matrix ι (Torus3D L) ℂ) (bit : Torus3D L → ι) (act : Finset (Torus3D L))
    (mass : Torus3D L → ℝ) : Finset ι :=
  open Classical in Finset.univ.filter fun i => (∀ z, U i z ≠ 0 → z ∈ act) ∧ ∀ x, i = bit x → mass x = 1

/-- The live indices of a tile state. -/
abbrev liveT (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι) (st : TileExecState P H T) : Finset ι :=
  liveS U bit st.curSt.activeSet st.portMass

lemma rawH_congr {st₁ st₂ : TileExecState P H T} (ha : st₁.curSt.activeSet = st₂.curSt.activeSet)
    (hG : st₁.fullG = st₂.fullG) : rawH T st₁ = rawH T st₂ := by
  funext i j; unfold rawH; rw [ha, hG]

/-- The record uses only three fields of the later state. -/
theorem recSt_congr (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι)
    (st : TileExecState P H T) {st₁ st₂ : TileExecState P H T} (hr : st₁.remSlots = st₂.remSlots)
    (ha : st₁.curSt.activeSet = st₂.curSt.activeSet) (hG : st₁.fullG = st₂.fullG) :
    recSt κ U bit st st₁ = recSt κ U bit st st₂ := by
  have h1 : usedX st st₁ = usedX st st₂ := by unfold usedX; rw [hr]
  have h2 : lostIx U bit st st₁ = lostIx U bit st st₂ := by unfold lostIx; rw [h1, ha]
  have h3 : stackK κ U st₁ = stackK κ U st₂ := by unfold stackK; rw [rawH_congr ha hG]
  unfold recSt
  rw [h1, h2, h3]

/-- The runs with the two stopping rules have the same record at a common state. -/
theorem recSt_step (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι) (K : Finset (Torus3D H.L))
    (A : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T) :
    recSt κ U bit st (stepTileExecG T K A ω st) = recSt κ U bit st (stepTileExecK T K A ω st) := by
  rcases stepTileExecG_pair T K A ω st with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨pre, V, far, h1, h2⟩
  · rw [h]
  · rw [h]
  · rw [h1, h2]
    exact recSt_congr κ U bit st rfl rfl rfl

/-- The coefficients of a slot live on the active sites. -/
lemma stepDispC_zero {st : TileExecState P H T} {x : Torus3D H.L} {ξ : Bool} {ω' : TileOmega P H T} {δ δ' : Torus3D H.L}
    (h : ¬ (x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet)) : stepDispC T st x ξ ω' δ δ' = 0 := by
  by_cases ht : (st.curSt.site x).kind = .terminal
  · unfold stepDispC; exact ite_eq_left ht
  have hx : x ∈ st.curSt.activeSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
  have h0 : ¬ (δ = 0 ∧ δ' = 0) := fun h' => h (by rw [h'.1, h'.2, add_zero]; exact ⟨hx, hx⟩)
  have hq : ∀ (sv fs : Torus3D H.L → Bool), ∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
      sv fs x).queried, z ∈ st.curSt.activeSet := fun sv fs z hz => by
    rcases (bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge) _ sv fs x).1 z hz with e | e
    · rw [e]; exact hx
    · exact (Finset.mem_sdiff.1 e).1
  unfold stepDispC
  dsimp only
  split_ifs with h2 h3 h4 h5 h6
  all_goals first
    | rfl
    | exact absurd ⟨hq _ _ _ (by assumption), hq _ _ _ (by assumption)⟩ h

end Def

/-! ## The step at a prescribed outcome -/

section Step

variable [PassFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

omit [PassFam] in
/-- The list of slots after an unstopped step. -/
lemma stepG_remSlots {K : Finset (Torus3D H.L)} (A : ℝ) (ω : TileOmega P H T) (st : TileExecState P H T)
    (hns : st.stopped = false) (hk : st.stepIdx < T.numSlots)
    (hr : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length) :
    (stepTileExecG T K A ω st).remSlots = st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val := by
  unfold stepTileExecG
  simp only [hk, hns, hr, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
  split_ifs <;> rfl

variable {st0 : GlobalStageState H.L} {initSign : Torus3D H.L → Bool} {A_pass C_pre : ℝ} {k : ℕ} {hk : k < T.numSlots}
  {ω : TileOmega P H T} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (hns : (slotSt T st0 initSign A_pass k ω).stopped = false)

include hns in
lemma slot_len (hk : k < T.numSlots) (idx : Fin (T.numSlots - k)) :
    idx.val < (slotSt T st0 initSign A_pass k ω).remSlots.length := by
  rw [(GapAPassG.runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hns hk.le]; exact idx.isLt

/-- The site of the remaining slot with number `idx`. -/
def pivX (hns : (slotSt T st0 initSign A_pass k ω).stopped = false) (hk : k < T.numSlots) (idx : Fin (T.numSlots - k)) :
    Torus3D H.L :=
  (slotSt T st0 initSign A_pass k ω).remSlots[idx.val]'(slot_len hns hk idx)

lemma pivX_mem (idx : Fin (T.numSlots - k)) : pivX hns hk idx ∈ (slotSt T st0 initSign A_pass k ω).remSlots :=
  List.getElem_mem _

lemma pivX_inj : Function.Injective (pivX hns hk) := fun i j h => by
  have hnd := (GapAPassG.runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h)

lemma pivX_surj {x : Torus3D H.L} (hx : x ∈ (slotSt T st0 initSign A_pass k ω).remSlots) :
    ∃ idx, pivX hns hk idx = x := by
  obtain ⟨n, hn, h⟩ := List.getElem_of_mem hx
  have hn' := hn
  rw [(GapAPassG.runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).1 hns hk.le] at hn'
  exact ⟨⟨n, hn'⟩, h⟩

/-- A numbering of the sites which inverts `pivX`. -/
lemma exists_ix (hk : k < T.numSlots) :
    ∃ ix : Torus3D H.L → Fin (T.numSlots - k), ∀ idx, ix (pivX hns hk idx) = idx := by
  have : Nonempty (Fin (T.numSlots - k)) := ⟨⟨0, Nat.sub_pos_of_lt hk⟩⟩
  exact ⟨Function.invFun (pivX hns hk), Function.leftInverse_invFun (pivX_inj hns)⟩

/-- **A sum over the numbers of the remaining slots is a sum over the pivots.** -/
theorem sum_slots {E : Type*} [AddCommMonoid E] {ix : Torus3D H.L → Fin (T.numSlots - k)}
    (hix : ∀ idx, ix (pivX hns hk idx) = idx) (f : Torus3D H.L → Fin (T.numSlots - k) → E) :
    ∑ idx, (if pivX hns hk idx ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet then f (pivX hns hk idx) idx else 0) =
      ∑ x ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet.filter
        (· ∈ (slotSt T st0 initSign A_pass k ω).remSlots), f x (ix x) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun idx _ => pivX hns hk idx) (fun idx h => ?_) (fun i _ j _ h => pivX_inj hns h)
    (fun x hx => ?_) (fun idx _ => by rw [hix])
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h).2, pivX_mem hns idx⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨idx, rfl⟩ := pivX_surj (hk := hk) hns h2
    exact ⟨idx, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩

include hns in
/-- The slots after the step with the outcome `(idx, q)`. -/
lemma ov_remSlots (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω) :
    (GapAPassG.runTilePrefix T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)).remSlots =
      (slotSt T st0 initSign A_pass k ω).remSlots.eraseIdx idx.val := by
  have hov := GapAPassG.runTilePrefix_stepOverride_eq T st0 initSign A_pass hk ω idx q.1 q.2
  dsimp only at hov
  have hi : (slotSt T st0 initSign A_pass k ω).stepIdx = k := GapAPassG.runTilePrefix_stepIdx T st0 initSign A_pass k ω
  have hk' : (slotSt T st0 initSign A_pass k ω).stepIdx < T.numSlots := by rw [hi]; exact hk
  have e : (omegaLehmer T (ov T st0 initSign A_pass k hk ω idx q) ⟨_, hk'⟩).val = idx.val := by
    have : (⟨_, hk'⟩ : Fin T.numSlots) = ⟨k, hk⟩ := Fin.ext hi
    rw [this, hov.2.1]
  have h := stepG_remSlots (K := KP T) A_pass (ov T st0 initSign A_pass k hk ω idx q) (slotSt T st0 initSign A_pass k ω)
    hns hk' (by rw [e]; exact slot_len hns hk idx)
  rw [e] at h
  exact (congrArg TileExecState.remSlots hov.2.2.2).trans h

/-- The used site is the pivot. -/
lemma used_ov (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω) :
    usedX (slotSt T st0 initSign A_pass k ω)
        (GapAPassG.runTilePrefix T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)) =
      if pivX hns hk idx ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet then {pivX hns hk idx} else ∅ := by
  have hnd := (GapAPassG.runTilePrefix_remSlots_invariants T st0 initSign A_pass k ω).2
  have key : ∀ y, y ∈ (slotSt T st0 initSign A_pass k ω).remSlots.toFinset \
      ((slotSt T st0 initSign A_pass k ω).remSlots.eraseIdx idx.val).toFinset ↔ y = pivX hns hk idx := by
    intro y
    rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ := pivX_surj (hk := hk) hns h1
      by_contra h
      refine h2 (List.mem_eraseIdx_iff_getElem.2 ⟨j.val, slot_len hns hk j, fun h3 => h ?_, rfl⟩)
      rw [Fin.ext h3]
    · rintro rfl
      refine ⟨pivX_mem hns idx, fun h => ?_⟩
      obtain ⟨j, hj, h1, h2⟩ := List.mem_eraseIdx_iff_getElem.1 h
      exact h1 ((List.Nodup.getElem_inj_iff hnd).1 h2)
  unfold usedX
  rw [ov_remSlots hns]
  ext y
  rw [Finset.mem_inter, key]
  split_ifs with h
  · rw [Finset.mem_singleton]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', h' ▸ h⟩⟩
  · exact ⟨fun h' => absurd (h'.1 ▸ h'.2) h, fun h' => absurd h' (Finset.notMem_empty _)⟩

variable (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (slotSt T st0 initSign A_pass k ω))
  (hsm : TileStepSmallParams P H T C_pre)

omit [DecidableEq ι] in
include hpre in
/-- The change of the stacked kernel at an index pair which touches no removed site. -/
lemma stack_diff (U : Matrix ι (Torus3D H.L) ℂ) {st' : TileExecState P H T} {x : Torus3D H.L} {ξ : Bool}
    {ω' : TileOmega P H T} {Z : Finset (Torus3D H.L)}
    (ha : st'.curSt.activeSet = (slotSt T st0 initSign A_pass k ω).curSt.activeSet \ Z)
    (hG : ∀ i j, st'.fullG i j - (slotSt T st0 initSign A_pass k ω).fullG i j =
      stepFillG T (slotSt T st0 initSign A_pass k ω) x ξ ω' i j) {i l : ι} (hi : i ∉ touch U Z) (hl : l ∉ touch U Z) :
    (U * rawH T st' * Uᵀ) i l = (U * rawH T (slotSt T st0 initSign A_pass k ω) * Uᵀ) i l -
      ∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, coef T (slotSt T st0 initSign A_pass k ω) x ξ ω' p *
        ((U * rawH T (slotSt T st0 initSign A_pass k ω)) i (x + p.1) *
          (U * rawH T (slotSt T st0 initSign A_pass k ω)) l (x + p.2)) := by
  have hsy := (rawH_ker hpre).symm
  clear hpre
  generalize slotSt T st0 initSign A_pass k ω = st at *
  have hU : ∀ {j : ι}, j ∉ touch U Z → ∀ z, U j z ≠ 0 → z ∉ Z := fun hj z hz h => hj (mem_touch.2 ⟨z, h, hz⟩)
  -- the entries of the kernel
  have h1 : ∀ z z', U i z * rawH T st' z z' * U l z' = U i z * rawH T st z z' * U l z' -
      ∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, coef T st x ξ ω' p *
        ((U i z * rawH T st z (x + p.1)) * (U l z' * rawH T st z' (x + p.2))) := by
    intro z z'
    by_cases hz : U i z = 0
    · simp only [hz, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
    by_cases hz' : U l z' = 0
    · simp only [hz', zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
    have e1 : z ∈ st'.curSt.activeSet ↔ z ∈ st.curSt.activeSet := by
      rw [ha, Finset.mem_sdiff]; exact and_iff_left (hU hi z hz)
    have e2 : z' ∈ st'.curSt.activeSet ↔ z' ∈ st.curSt.activeSet := by
      rw [ha, Finset.mem_sdiff]; exact and_iff_left (hU hl z' hz')
    by_cases hA : z ∈ st.curSt.activeSet ∧ z' ∈ st.curSt.activeSet
    · have e3 : rawH T st' z z' = rawH T st z z' + (Real.sqrt T.t : ℂ) * stepFillG T st x ξ ω' z z' := by
        have := hG z z'
        unfold rawH
        rw [ite_eq_left (show _ ∧ _ from ⟨e1.2 hA.1, e2.2 hA.2⟩), ite_eq_left hA, ← this]; ring
      have e4 : (Real.sqrt T.t : ℂ) * stepFillG T st x ξ ω' z z' =
          -∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, coef T st x ξ ω' p *
            (rawH T st z (x + p.1) * rawH T st z' (x + p.2)) := by
        unfold stepFillG
        rw [Finset.sum_product, mul_neg, Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun δ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ' _ => ?_
        dsimp only
        rw [hsy z' (x + δ')]
        unfold coef actA rawH
        by_cases q : x + δ ∈ st.curSt.activeSet ∧ x + δ' ∈ st.curSt.activeSet
        · simp only [q.1, q.2, hA.1, hA.2, and_self, ↓reduceIte]; ring
        · simp only [stepDispC_zero q, mul_zero, zero_mul]
      rw [e3, mul_add, add_mul, sub_eq_add_neg, e4]
      congr 1
      rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun p _ => by ring)
    · have e3 : rawH T st' z z' = 0 := by
        unfold rawH; exact ite_eq_right fun h => hA ⟨e1.1 h.1, e2.1 h.2⟩
      have e4 : rawH T st z z' = 0 := by unfold rawH; exact ite_eq_right hA
      have e5 : ∀ p : Torus3D H.L × Torus3D H.L, rawH T st z (x + p.1) * rawH T st z' (x + p.2) = 0 := by
        intro p
        rcases not_and_or.1 hA with h | h
        · rw [show rawH T st z (x + p.1) = 0 by unfold rawH; exact ite_eq_right fun q => h q.1, zero_mul]
        · rw [show rawH T st z' (x + p.2) = 0 by unfold rawH; exact ite_eq_right fun q => h q.1, mul_zero]
      rw [e3, e4, Finset.sum_eq_zero fun p _ => by
        rw [show U i z * rawH T st z (x + p.1) * (U l z' * rawH T st z' (x + p.2)) =
          U i z * U l z' * (rawH T st z (x + p.1) * rawH T st z' (x + p.2)) by ring, e5, mul_zero, mul_zero]]
      simp
  have h2 : ∀ h : Matrix (Torus3D H.L) (Torus3D H.L) ℂ, (U * h * Uᵀ) i l = ∑ z', ∑ z, U i z * h z z' * U l z' := by
    intro h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have h3 : ∀ p : Torus3D H.L × Torus3D H.L, (U * rawH T st) i (x + p.1) * (U * rawH T st) l (x + p.2) =
      ∑ z', ∑ z, (U i z * rawH T st z (x + p.1)) * (U l z' * rawH T st z' (x + p.2)) := by
    intro p
    simp only [Matrix.mul_apply]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [h2, h2]
  simp_rw [h1, Finset.sum_sub_distrib]
  refine congrArg _ ?_
  simp_rw [h3, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun z' _ => Finset.sum_comm).trans Finset.sum_comm

include hpre hsm in
/-- **The record from the states at a prescribed outcome is the record of the slot.** -/
theorem recSt_ov {κ : ℂ →+* ℂ} (hκ : (∀ z, κ z = z) ∨ ∀ z, κ z = star z) (U : Matrix ι (Torus3D H.L) ℂ)
    (bit : Torus3D H.L → ι) {ix : Torus3D H.L → Fin (T.numSlots - k)} (hix : ∀ idx, ix (pivX hns hk idx) = idx)
    (idx : Fin (T.numSlots - k)) (q : Bool × Rest T st0 initSign A_pass k hk ω) :
    recSt κ U bit (slotSt T st0 initSign A_pass k ω)
        (GapAPassG.runTilePrefix T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)) =
      if pivX hns hk idx ∈ (slotSt T st0 initSign A_pass k ω).curSt.activeSet then
        tileRec κ U bit ix (pivX hns hk idx) q else 0 := by
  obtain ⟨-, inv, -⟩ := kap hκ
  have hD := stepTileExecG_step_decomp st0 initSign hk ω hns hpre hsm idx q.1 q.2
  dsimp only at hD
  obtain ⟨ha, hZ, -, -, -, -, -, hG, -, -⟩ := hD
  have hu := used_ov hns idx q
  have hlost : (slotSt T st0 initSign A_pass k ω).curSt.activeSet \
      (GapAPassG.runTilePrefix T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)).curSt.activeSet =
        stepZdel T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) (ov T st0 initSign A_pass k hk ω idx q) := by
    refine (congrArg _ ha).trans ?_
    exact Finset.sdiff_sdiff_eq_self hZ
  unfold recSt lostIx
  rw [hu, hlost]
  split_ifs with hx
  · funext i l
    unfold tileRec StepData.record
    have hW : (tileData T st0 initSign A_pass k hk ω κ U bit ix).W (pivX hns hk idx) q =
        ({pivX hns hk idx} : Finset (Torus3D H.L)).image bit ∪ touch U (stepZdel T (slotSt T st0 initSign A_pass k ω)
          (pivX hns hk idx) (ov T st0 initSign A_pass k hk ω idx q)) := by
      unfold tileData
      dsimp only
      rw [hix, Finset.image_singleton]; rfl
    rw [hW]
    unfold cut
    dsimp only
    split_ifs with h
    · rfl
    · rw [not_or] at h
      have hi : i ∉ touch U _ := fun h' => h.1 (Finset.mem_union_right _ h')
      have hl : l ∉ touch U _ := fun h' => h.2 (Finset.mem_union_right _ h')
      have e := stack_diff (x := pivX hns hk idx) (ξ := q.1) (ω' := ov T st0 initSign A_pass k hk ω idx q) hpre U ha hG hi hl
      have e' := StepData.record_eq (tileData T st0 initSign A_pass k hk ω κ U bit ix) κ
        (U * rawH T (slotSt T st0 initSign A_pass k ω)) (U * rawH T (slotSt T st0 initSign A_pass k ω) * Uᵀ) inv
        (Finset.mk_mem_product (zero_mem_cascadeDispBall T) (zero_mem_cascadeDispBall T)) (pivX hns hk idx) q
        (H' := U * rawH T (GapAPassG.runTilePrefix T st0 initSign A_pass (k + 1) (ov T st0 initSign A_pass k hk ω idx q)) * Uᵀ)
        (i := i) (l := l) (by
          refine e.trans ?_
          unfold tileData
          dsimp only
          rw [hix])
      rw [Finset.sum_singleton]
      unfold stackK stackP
      rw [e']
      change _ + _ * pivC T κ _ _ * _ + _ - _ - _ = _
      ring
  · -- a terminal site: nothing changes
    have hterm : ((slotSt T st0 initSign A_pass k ω).curSt.site (pivX hns hk idx)).kind = .terminal := by
      by_contra h
      exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hZ0 : stepZdel T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) (ov T st0 initSign A_pass k hk ω idx q) = ∅ := by
      unfold stepZdel; exact ite_eq_left (Or.inl hterm)
    have hC0 : ∀ δ δ', stepDispC T (slotSt T st0 initSign A_pass k ω) (pivX hns hk idx) q.1
        (ov T st0 initSign A_pass k hk ω idx q) δ δ' = 0 := fun δ δ' => by
      unfold stepDispC; exact ite_eq_left hterm
    have hnt : ∀ i : ι, i ∉ touch U (∅ : Finset (Torus3D H.L)) := fun i h => by
      obtain ⟨z, hz, -⟩ := mem_touch.1 h; exact absurd hz (Finset.notMem_empty _)
    funext i l
    have e := stack_diff (x := pivX hns hk idx) (ξ := q.1) (ω' := ov T st0 initSign A_pass k hk ω idx q) hpre U (Z := ∅) (by rw [← hZ0]; exact ha) hG (hnt i) (hnt l)
    rw [Finset.sum_eq_zero fun p _ => by unfold coef; rw [hC0, mul_zero, zero_mul], sub_zero] at e
    unfold cut
    dsimp only
    split_ifs
    · rfl
    · rw [Finset.sum_empty, sub_zero]
      unfold stackK
      rw [e, sub_self]; rfl

end Step

end

end Anderson3D.AugSweep
