import Anderson3D.GapAExec2Sweep
import Anderson3D.GapAProb

/-!
# Part A: the planned signs of a full sample and the tile seeds

`planSign ω j x` is the sign of the stage-`j` report of `x` (`false` at `j = 0`, where the report is
`0`).  The flip read at stage `j` (`planFlip`; the initial sign at `j = 0`) is the difference of two
consecutive planned signs, and the planned sign at the horizon is `fullOmegaTrueSign`.  Hence a tile
seed that reads the coordinates of the full sample (`SeedReads`, true for `toFull0` and `toFull`)
satisfies the fields `next` and `final` of `SweepTruth`.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapAProb
open Anderson3D.Multiscale
open AndersonTools

noncomputable section

/-! ## 1. Suffix flips -/

private lemma foldr_suffix {n : ℕ} (f : Fin n → Bool) (j : ℕ) (i₀ : Fin n) (h0 : i₀.val + 1 = j) :
    ∀ l : List (Fin n), l.Nodup →
      l.foldr (fun i acc => if j ≤ i.val + 1 then xor (f i) acc else acc) false =
        xor (if i₀ ∈ l then f i₀ else false)
          (l.foldr (fun i acc => if j + 1 ≤ i.val + 1 then xor (f i) acc else acc) false) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hnd
    obtain ⟨hal, hnd'⟩ := List.nodup_cons.1 hnd
    simp only [List.foldr_cons]
    rw [ih hnd']
    by_cases ha : a = i₀
    · subst ha
      rw [ite_eq_left (show j ≤ a.val + 1 by omega), ite_eq_right (show ¬ j + 1 ≤ a.val + 1 by omega),
        ite_eq_right hal, ite_eq_left List.mem_cons_self, Bool.false_xor]
    · have hv : a.val ≠ i₀.val := fun h => ha (Fin.ext h)
      have hm : (i₀ ∈ a :: l) ↔ i₀ ∈ l := by
        rw [List.mem_cons]; exact ⟨fun h => h.resolve_left fun h => ha h.symm, Or.inr⟩
      simp only [hm]
      by_cases hj : j ≤ a.val + 1
      · rw [ite_eq_left hj, ite_eq_left (show j + 1 ≤ a.val + 1 by omega)]
        exact Bool.xor_left_comm _ _ _
      · rw [ite_eq_right hj, ite_eq_right (show ¬ j + 1 ≤ a.val + 1 by omega)]

/-- One step of the suffix flips. -/
lemma flipSuffixXor_step {m : ℕ} (f : Fin (m - 1) → Bool) {j : ℕ} (hj : j < m - 1) :
    flipSuffixXor f (j + 1) = xor (f ⟨j, hj⟩) (flipSuffixXor f (j + 2)) := by
  unfold flipSuffixXor
  rw [foldr_suffix f (j + 1) ⟨j, hj⟩ rfl _ (List.nodup_finRange _),
    ite_eq_left (List.mem_finRange _)]

/-- Telescoping of the horizon flip. -/
lemma horizonFlipXor_telescope (g sg : ℕ → Bool) (M : ℕ)
    (hstep : ∀ j < M, sg (j + 1) = xor (sg j) (g j)) :
    ∀ k s, s + k ≤ M → horizonFlipXor (fun r : Fin k => g (s + r.val)) = xor (sg s) (sg (s + k)) := by
  intro k
  induction k with
  | zero => intro s _; simp [horizonFlipXor]
  | succ k ih =>
    intro s hs
    have h1 : horizonFlipXor (fun r : Fin (k + 1) => g (s + r.val)) =
        xor (g s) (horizonFlipXor (fun r : Fin k => g (s + 1 + r.val))) := by
      unfold horizonFlipXor
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
      congr 1
      refine congrArg (fun φ => (List.finRange k).foldr φ false) ?_
      funext r acc
      simp only [Fin.val_succ]
      rw [show s + (r.val + 1) = s + 1 + r.val by omega]
    rw [h1, ih (s + 1) (by omega), hstep s (by omega), show s + 1 + k = s + (k + 1) by omega]
    cases g s <;> cases sg s <;> cases sg (s + (k + 1)) <;> rfl

/-! ## 2. Planned signs -/

variable {L m : ℕ} {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- Planned sign of `x` at stage `j`. -/
def planSign (ω : FullOmega L m PrivCoord PrivVal) (j : ℕ) (x : Torus3D L) : Bool :=
  if j = 0 then false
  else reverseSignAt (fullOmegaTrueSign ω x) (fun i => fullOmegaFlips ω (x, i)) j

/-- The initial sign, as a `Bool`. -/
def planInit (ω : FullOmega L m PrivCoord PrivVal) (x : Torus3D L) : Bool := ω (.inl x)

/-- Flip read at stage `j`: the initial sign at `j = 0`, the flip `(x, j - 1)` later. -/
def planFlip (ω : FullOmega L m PrivCoord PrivVal) (x : Torus3D L) (j : ℕ) : Bool :=
  if h : 1 ≤ j ∧ j - 1 < m - 1 then fullOmegaFlips ω (x, ⟨j - 1, h.2⟩) else planInit ω x

lemma planFlip_zero (ω : FullOmega L m PrivCoord PrivVal) (x : Torus3D L) :
    planFlip ω x 0 = planInit ω x := dite_eq_right (by omega)

lemma planFlip_of (ω : FullOmega L m PrivCoord PrivVal) (x : Torus3D L) {j i : ℕ} (hj : j = i + 1)
    (hi : i < m - 1) : planFlip ω x j = fullOmegaFlips ω (x, ⟨i, hi⟩) := by
  subst hj
  exact dite_eq_left (show 1 ≤ i + 1 ∧ i + 1 - 1 < m - 1 from ⟨by omega, by simpa using hi⟩)

lemma planSign_succ (ω : FullOmega L m PrivCoord PrivVal) (x : Torus3D L) {j : ℕ} (hj : j < m) :
    planSign ω (j + 1) x = xor (planSign ω j x) (planFlip ω x j) := by
  unfold planSign
  rw [ite_eq_right (Nat.succ_ne_zero j)]
  cases j with
  | zero =>
    rw [ite_eq_left rfl, Bool.false_xor, planFlip_zero]
    change xor (xor (planInit ω x) (flipSuffixXor (fun i => fullOmegaFlips ω (x, i)) 1))
      (flipSuffixXor (fun i => fullOmegaFlips ω (x, i)) 1) = _
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    have hj' : j < m - 1 := by omega
    rw [planFlip_of ω x rfl hj']
    unfold reverseSignAt
    rw [flipSuffixXor_step (fun i => fullOmegaFlips ω (x, i)) hj']
    generalize fullOmegaFlips ω (x, ⟨j, hj'⟩) = p
    generalize flipSuffixXor (fun i => fullOmegaFlips ω (x, i)) (j + 2) = r
    generalize fullOmegaTrueSign ω x = u
    cases p <;> cases r <;> cases u <;> rfl

lemma planSign_horizon (ω : FullOmega L m PrivCoord PrivVal) (x : Torus3D L) (hm : 0 < m) :
    planSign ω m x = fullOmegaTrueSign ω x := by
  unfold planSign; rw [ite_eq_right hm.ne', reverseSignAt_terminal]

/-- The planned sign is the sign of the planned report. -/
lemma decide_stageReportAt (P : ScaleParams) (H : HorizonConfig P)
    (ω : FullOmega L H.m PrivCoord PrivVal) (x : Torus3D L) (j : ℕ) :
    decide (0 < stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x)
      (fun i => fullOmegaFlips ω (x, i)) j) = planSign ω j x := by
  unfold stageReportAt planSign
  by_cases hj : j = 0
  · rw [ite_eq_left hj, ite_eq_left hj]; simp
  · rw [ite_eq_right hj, ite_eq_right hj]
    exact decide_signVal _ (reportMag_pos P H (by omega))

/-- The planned report of stage `j ≥ 1`. -/
lemma stageReportAt_eq_planSign (P : ScaleParams) (H : HorizonConfig P)
    (ω : FullOmega L H.m PrivCoord PrivVal) (x : Torus3D L) {j : ℕ} (hj : j ≠ 0) :
    stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x) (fun i => fullOmegaFlips ω (x, i)) j =
      Anderson3D.signVal (planSign ω j x) * Replay.reportMag P.σ P.q H.m j := by
  unfold stageReportAt planSign
  rw [ite_eq_right hj, ite_eq_right hj]

/-! ## 3. Tile seeds -/

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The physical coordinates of a tile sample are the unread flips of the full sample. -/
def SeedReads (T : TileConfig P H s l) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (ω' : TileOmega P H T) : Prop :=
  ∀ (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)), ω' (.phys x r) = planFlip ω x.1 (s + r.val)

section Embedding

variable [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

lemma seedReads_toFull {T : TileConfig P H s l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (hs1 : 1 ≤ s)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) : SeedReads T ω ((S.toFull hs1).pull ω) := by
  intro x r
  rw [S.toFull_pull_phys hs1]
  exact (planFlip_of ω x.1 (by omega) _).symm

lemma seedReads_toFull0 {T : TileConfig P H 0 l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) : SeedReads T ω (S.toFull0.pull ω) := by
  rintro x ⟨r, hr⟩
  cases r with
  | zero => rw [S.toFull0_pull_phys_zero]; exact (planFlip_zero ω x.1).symm
  | succ r =>
    rw [S.toFull0_pull_phys_succ]
    exact (planFlip_of ω x.1 (by simp only; omega) _).symm

end Embedding

/-- **The next flip of a tile seed.** -/
theorem SeedReads.next {T : TileConfig P H s l} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {ω' : TileOmega P H T} (h : SeedReads T ω ω') {v : Torus3D H.L} (hv : v ∈ T.U_phys) :
    omegaNextFlip T ω' v = xor (planSign ω s v) (planSign ω (s + 1) v) := by
  have h1 : omegaNextFlip T ω' v = ω' (.phys ⟨v, hv⟩ ⟨0, Nat.sub_pos_of_lt T.hs_lt⟩) := dite_eq_left hv
  rw [h1, h, planSign_succ ω v T.hs_lt, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  rfl

/-- **The sign revealed by a tile is the true horizon sign.** -/
theorem SeedReads.final {T : TileConfig P H s l} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {ω' : TileOmega P H T} (h : SeedReads T ω ω') {v : Torus3D H.L} (hv : v ∈ T.U_phys)
    (f : Torus3D H.L → Bool) :
    omegaFinalSign T f ω' v = xor (f v) (xor (planSign ω s v) (fullOmegaTrueSign ω v)) := by
  unfold omegaFinalSign
  rw [dite_eq_left hv]
  congr 1
  have h1 : (fun r : Fin (H.m - s) => ω' (.phys ⟨v, hv⟩ r)) = fun r => planFlip ω v (s + r.val) :=
    funext fun r => h ⟨v, hv⟩ r
  rw [h1, horizonFlipXor_telescope (planFlip ω v) (fun j => planSign ω j v) H.m
    (fun j hj => planSign_succ ω v hj) (H.m - s) s (by have := T.hs_lt; omega)]
  rw [show s + (H.m - s) = H.m by have := T.hs_lt; omega, planSign_horizon ω v H.hm_pos]

/-- If the saved sign is the planned one, the revealed sign equals `fullOmegaTrueSign`. -/
theorem SeedReads.final_true {T : TileConfig P H s l} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {ω' : TileOmega P H T} (h : SeedReads T ω ω') {v : Torus3D H.L} (hv : v ∈ T.U_phys)
    {f : Torus3D H.L → Bool} (hf : f v = planSign ω s v) :
    omegaFinalSign T f ω' v = fullOmegaTrueSign ω v := by
  rw [h.final hv, hf, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

end

end Anderson3D.GapA.Exec
