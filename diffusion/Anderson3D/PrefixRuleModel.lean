import Anderson3D.GapLocIface
import Anderson3D.PrefixRuleSign

/-!
# One stored tile trial in a finite window: the part before any inverse

A trial of the copy is a sequence of states on a torus which grows with the horizon. Here the fields which do not contain an inverse
are written as a state on a fixed finite window `W`:

* `TrD`, `TrR` : the parameters of a trial (integers and answers; real numbers);
* `MD`, `MR` : the discrete and the real part of a state; `dstep`, `rstep` : one step, by the formulas of `stepTileExec`;
* `InWin` : the parameters of a trial are described in a chart `c : W → torus`; `RelM` : so is a state;
* `relM_step`, `relM_run` : the trial follows the model, at every horizon, exactly.

No inverse and no test occur in this part, so the model state after `n` steps is a fixed function of the entering state.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## The cascade -/

/-- State of a cascade in the window. -/
structure CasW (W : Type*) where
  marked : Finset W
  frontier : Finset W
  queried : Finset W
  aborted : Bool

/-- One wave (`bfsCascadeWave`). -/
def waveW (dist : W → W → ℕ) (bcap rad : ℕ) (el : Finset W) (rev : W → Bool) (cs : CasW W) : CasW W :=
  if cs.aborted = true ∨ cs.frontier = ∅ then cs
  else
    let newQ := el.filter fun z => z ∉ cs.queried ∧ ∃ u ∈ cs.frontier, dist u z ≤ rad
    let newM := newQ.filter fun z => rev z = true
    if bcap < (cs.marked ∪ newM).card then ⟨cs.marked ∪ newM, ∅, cs.queried ∪ newQ, true⟩
    else ⟨cs.marked ∪ newM, newM, cs.queried ∪ newQ, false⟩

/-- The cascade (`bfsCascade`). -/
def casW (dist : W → W → ℕ) (bcap rad : ℕ) (el : Finset W) (rev : W → Bool) (x : W) : CasW W :=
  Nat.rec ⟨{x}, {x}, {x}, false⟩ (fun _ prev => waveW dist bcap rad el rev prev) (bcap + 1)

/-- The two cascades agree. -/
structure RelC {L : ℕ} [NeZero L] (c : W ↪ Torus3D L) (cs : CascadeState L) (cw : CasW W) : Prop where
  marked : cs.marked = cw.marked.map c
  frontier : cs.frontier = cw.frontier.map c
  queried : cs.queried = cw.queried.map c
  aborted : cs.aborted = cw.aborted

omit [Fintype W] in
lemma relC_wave {L : ℕ} [NeZero L] {c : W ↪ Torus3D L} {dist : W → W → ℕ} (hd : ∀ i j, ResetGeom.torusLinfDist L (c i) (c j) = dist i j)
    (bcap rad : ℕ) {el : Finset W} {sv fin : Torus3D L → Bool} {rev : W → Bool} (hr : ∀ i, rev i = true ↔ fin (c i) ≠ sv (c i))
    {cs : CascadeState L} {cw : CasW W} (h : RelC c cs cw) :
    RelC c (bfsCascadeWave bcap rad (el.map c) sv fin cs) (waveW dist bcap rad el rev cw) := by
  obtain ⟨m, f, q, a⟩ := cs
  obtain ⟨m', f', q', a'⟩ := cw
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  unfold bfsCascadeWave waveW
  dsimp only
  by_cases h0 : a = true ∨ f' = ∅
  · rw [ite_eq_left h0, ite_eq_left (h0.imp_right fun h => by rw [h, Finset.map_empty])]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right h0, ite_eq_right (fun h' => h0 (h'.imp_right fun h => Finset.map_eq_empty.1 h))]
    have hQ : ((el.map c).filter fun z => z ∉ q'.map c ∧ ∃ u ∈ f'.map c, ResetGeom.torusLinfDist L u z ≤ rad) =
        (el.filter fun z => z ∉ q' ∧ ∃ u ∈ f', dist u z ≤ rad).map c := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, h1, u, ⟨j, hj, rfl⟩, h2⟩
        exact ⟨i, ⟨hi, fun h => h1 ⟨i, h, rfl⟩, j, hj, by rwa [← hd]⟩, rfl⟩
      · rintro ⟨i, ⟨hi, h1, j, hj, h2⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, fun ⟨i', h, h'⟩ => h1 (c.injective h' ▸ h), c j, ⟨j, hj, rfl⟩, by rwa [hd]⟩
    have hM : ((el.filter fun z => z ∉ q' ∧ ∃ u ∈ f', dist u z ≤ rad).map c).filter (fun z => fin z ≠ sv z) =
        ((el.filter fun z => z ∉ q' ∧ ∃ u ∈ f', dist u z ≤ rad).filter fun z => rev z = true).map c := by
      rw [Finset.filter_map]
      refine congrArg (Finset.map c) (Finset.filter_congr fun i _ => ?_)
      exact (hr i).symm
    rw [hQ, hM, ← Finset.map_union, ← Finset.map_union, Finset.card_map]
    split_ifs
    · exact ⟨rfl, (Finset.map_empty _).symm, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

omit [Fintype W] in
/-- A cascade stays in its root and the eligible sites. -/
lemma casW_queried (dist : W → W → ℕ) (bcap rad : ℕ) (el : Finset W) (rev : W → Bool) (x : W) :
    ∀ i ∈ (casW dist bcap rad el rev x).queried, i = x ∨ i ∈ el := by
  have h : ∀ n : ℕ, ∀ i ∈ (Nat.rec (⟨{x}, {x}, {x}, false⟩ : CasW W) (fun _ prev => waveW dist bcap rad el rev prev) n : CasW W).queried,
      i = x ∨ i ∈ el := by
    intro n
    induction n with
    | zero => exact fun i hi => .inl (Finset.mem_singleton.1 hi)
    | succ n ih =>
      dsimp only
      generalize (Nat.rec (⟨{x}, {x}, {x}, false⟩ : CasW W) (fun _ prev => waveW dist bcap rad el rev prev) n : CasW W) = cs at ih ⊢
      intro i hi
      unfold waveW at hi
      dsimp only at hi
      split_ifs at hi
      · exact ih i hi
      all_goals
        rcases Finset.mem_union.1 hi with h | h
        · exact ih i h
        · exact .inr (Finset.mem_filter.1 h).1
  exact h (bcap + 1)

omit [Fintype W] in
lemma relC_cas {L : ℕ} [NeZero L] {c : W ↪ Torus3D L} {dist : W → W → ℕ} (hd : ∀ i j, ResetGeom.torusLinfDist L (c i) (c j) = dist i j)
    (bcap rad : ℕ) {el : Finset W} {sv fin : Torus3D L → Bool} {rev : W → Bool} (hr : ∀ i, rev i = true ↔ fin (c i) ≠ sv (c i)) (x : W) :
    RelC c (bfsCascade bcap rad (el.map c) sv fin (c x)) (casW dist bcap rad el rev x) := by
  have h : ∀ n : ℕ, RelC c (Nat.rec ⟨{c x}, {c x}, {c x}, false⟩ (fun _ prev => bfsCascadeWave bcap rad (el.map c) sv fin prev) n)
      (Nat.rec ⟨{x}, {x}, {x}, false⟩ (fun _ prev => waveW dist bcap rad el rev prev) n) := by
    intro n
    induction n with
    | zero => refine ⟨?_, ?_, ?_, rfl⟩ <;> exact (Finset.map_singleton c x).symm
    | succ n ih => exact relC_wave hd bcap rad hr ih
  exact h (bcap + 1)

/-! ## The model -/

/-- Discrete parameters of a trial. -/
structure TrD (W : Type*) where
  /-- the slots, in order -/
  slots : List W
  /-- number of slots -/
  N : ℕ
  allAux : Bool
  late : Bool
  bcap : ℕ
  rad : ℕ
  alarmRad : ℕ
  test : Finset W
  dist : W → W → ℕ
  draw : ℕ → ℕ
  aux : ℕ → Bool
  flip : W → Bool
  /-- final sign relative to the saved sign -/
  fin : W → Bool

/-- Real parameters of a trial. -/
structure TrR where
  t : ℝ
  w : ℝ
  q : ℝ
  mag : ℝ
  σ : ℝ

/-- Discrete part of a state. -/
structure MD (W : Type*) where
  idx : ℕ
  rem : List W
  kind : W → SiteKind
  pend : W → Bool
  sgn : W → Bool
  ed : Finset W
  mks : Finset W
  alarm : Bool

/-- Real part of a state. -/
structure MR (W : Type*) where
  a : W → ℝ
  ℓ : W → ℝ
  r : W → ℂ
  sA : W → ℂ
  m : W → ℝ
  cum : W → ℂ

/-- What a step does. -/
inductive Ev (W : Type*) where
  | none
  | quiet
  | aux (x : W) (ξ : Bool)
  | abort
  | casc (Z M : Finset W) (f : W → Bool)
  | flip (x : W) (s' : Bool)

/-- Sites which a cascade may reach. -/
def MD.elig (d : MD W) : Finset W := Finset.univ.filter fun i => d.kind i ≠ .terminal ∧ d.pend i = false

/-- The event of the next step and the remaining slots after it. -/
def ev (p : TrD W) (d : MD W) : Ev W × List W :=
  if d.idx < p.N then
    if d.alarm = true then (.none, d.rem)
    else if h : p.draw d.idx < d.rem.length then
      let x := d.rem[p.draw d.idx]
      let rem' := d.rem.eraseIdx (p.draw d.idx)
      if d.kind x = .terminal then (.quiet, rem')
      else if d.kind x = .auxiliary ∨ p.allAux = true then (.aux x (p.aux d.idx), rem')
      else if p.late = true ∧ p.flip x = true then
        let cs := casW p.dist p.bcap p.rad d.elig p.fin x
        if cs.aborted = true then (.abort, rem') else (.casc cs.queried cs.marked fun i => xor (d.sgn i) (p.fin i), rem')
      else (.flip x (xor (d.sgn x) (p.flip x)), rem')
    else (.none, d.rem)
  else (.none, d.rem)

/-- The discrete part after an event. -/
def dact (p : TrD W) (d : MD W) (rem' : List W) : Ev W → MD W
  | .none => { d with idx := d.idx + 1, rem := rem' }
  | .quiet => { d with idx := d.idx + 1, rem := rem' }
  | .aux x _ => { d with idx := d.idx + 1, rem := rem', ed := insert x d.ed }
  | .abort => { d with idx := d.idx + 1, rem := rem', alarm := true }
  | .casc Z M _ => { d with
      idx := d.idx + 1
      rem := rem'
      kind := fun i => if i ∈ Z then .terminal else d.kind i
      ed := d.ed ∪ Z
      mks := d.mks ∪ M
      alarm := decide (∃ i ∈ p.test, p.bcap < ((d.mks ∪ M).filter fun z => p.dist i z ≤ p.alarmRad).card) }
  | .flip x s' => { d with
      idx := d.idx + 1, rem := rem', sgn := fun i => if i = x then s' else d.sgn i, ed := insert x d.ed }

/-- One step of the discrete part. -/
def dstep (p : TrD W) (d : MD W) : MD W := dact p d (ev p d).2 (ev p d).1

/-- Diagonal of the operator (`tilePhysDiag`). -/
def MR.diag (p : TrR) (kind : W → SiteKind) (ρ : MR W) (i : W) : ℂ :=
  match kind i with
  | .terminal => (ρ.a i : ℂ)
  | _ => (ρ.a i : ℂ) - ((ρ.m i * p.t : ℝ) : ℂ) * ρ.r i

/-- One step of the real part. -/
def rstep (p : TrR) (kind : W → SiteKind) : Ev W → MR W → MR W
  | .none, ρ => ρ
  | .quiet, ρ => ρ
  | .abort, ρ => ρ
  | .aux x ξ, ρ =>
    let v : ℂ := ((Anderson3D.signVal ξ * Real.sqrt (p.w * p.t) : ℝ) : ℂ) + ((p.w * p.t : ℝ) : ℂ) * ρ.r x / (ρ.ℓ x : ℂ)
    { ρ with
      a := fun i => if i = x then ρ.a x + Anderson3D.signVal ξ * ρ.ℓ x * Real.sqrt (p.w * p.t) else ρ.a i
      m := fun i => if i = x then p.q else ρ.m i
      cum := fun i => ρ.cum i + if i = x then (ρ.ℓ x : ℂ) * v else 0 }
  | .casc Z _ f, ρ =>
    { ρ with
      a := fun i => if i ∈ Z then p.σ * Anderson3D.signVal (f i) else ρ.a i
      m := fun i => if i ∈ Z then 0 else ρ.m i
      cum := fun i => ρ.cum i + if i ∈ Z then ((p.σ * Anderson3D.signVal (f i) : ℝ) : ℂ) - ρ.diag p kind i else 0 }
  | .flip x s', ρ =>
    let Δ : ℝ := Anderson3D.signVal s' * p.mag - ρ.a x
    { ρ with
      a := fun i => if i = x then Anderson3D.signVal s' * p.mag else ρ.a i
      r := fun i => if i = x then ρ.r x / (1 - (Δ : ℂ) * ρ.r x) else ρ.r i
      sA := fun i => if i = x then ρ.sA x / (1 - (Δ : ℂ) * ρ.r x) else ρ.sA i
      m := fun i => if i = x then p.q else ρ.m i
      cum := fun i => ρ.cum i + if i = x then Replay.A_coupled (ρ.a x) p.t (ρ.r x) * (Δ : ℂ) / (1 - (Δ : ℂ) * ρ.r x) else 0 }

/-- State after `n` steps. -/
def drun (p : TrD W) (d : MD W) : ℕ → MD W
  | 0 => d
  | n + 1 => dstep p (drun p d n)

/-- State after `n` steps, real part. -/
def rrun (p : TrD W) (pR : TrR) (d : MD W) (ρ : MR W) : ℕ → MR W
  | 0 => ρ
  | n + 1 => rstep pR (drun p d n).kind (ev p (drun p d n)).1 (rrun p pR d ρ n)

/-! ## The trial in the window -/

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- The parameters of the trial `T` with the sample `ω` are described by `p`, `pR` in the chart `c`. -/
structure InWin (T : TileConfig P H s l) (ω : TileOmega P H T) (c : W ↪ Torus3D H.L) (p : TrD W) (pR : TrR) : Prop where
  slots : T.slotList = p.slots.map c
  N : T.numSlots = p.N
  allAux : T.allAux = p.allAux
  late : p.late = true ↔ (T.isLate = true ∧ 1 ≤ s)
  bcap : T.B_cap = p.bcap
  rad : T.R0 = p.rad
  alarmRad : T.Ralarm = p.alarmRad
  test : T.Q_test = p.test.map c
  dist : ∀ i j, ResetGeom.torusLinfDist H.L (c i) (c j) = p.dist i j
  draw : ∀ k (hk : k < T.numSlots), (omegaLehmer T ω ⟨k, hk⟩).val = p.draw k
  aux : ∀ k (hk : k < T.numSlots), omegaAuxBit T ω ⟨k, hk⟩ = p.aux k
  flip : ∀ i, omegaNextFlip T ω (c i) = p.flip i
  fin : ∀ sv i, omegaFinalSign T sv ω (c i) = xor (sv (c i)) (p.fin i)
  t : H.clock s = pR.t
  w : P.w = pR.w
  q : P.q = pR.q
  mag : Replay.reportMag P.σ P.q H.m (s + 1) = pR.mag
  σ : P.σ = pR.σ

/-- The state `st` is described by `d`, `ρ` in the chart `c`. The saved signs agree where the trial may read them (`lt` : late regime). -/
structure RelM (lt : Bool) (c : W ↪ Torus3D H.L) (st : TileExecState P H T) (d : MD W) (ρ : MR W) : Prop where
  idx : st.stepIdx = d.idx
  stop : st.stopped = d.alarm
  alarm : st.spatialAlarm = d.alarm
  rem : st.remSlots = d.rem.map c
  off : ∀ z, z ∉ Set.range c → (st.curSt.site z).kind = .terminal
  kind : ∀ i, (st.curSt.site (c i)).kind = d.kind i
  pend : ∀ i, (st.curSt.site (c i)).pending = d.pend i
  sgn : ∀ i, sread lt (d.kind i) (d.pend i) = true → st.savedSign (c i) = d.sgn i
  ed : st.editedSet = d.ed.map c
  mks : st.marksSet = d.mks.map c
  a : ∀ i, (st.curSt.site (c i)).a = ρ.a i
  ℓ : ∀ i, (st.curSt.site (c i)).ℓ = ρ.ℓ i
  r : ∀ i, (st.curSt.site (c i)).rExact = ρ.r i
  sA : ∀ i, d.kind i ≠ .terminal → st.sqrtA (c i) = ρ.sA i
  m : ∀ i, st.portMass (c i) = ρ.m i
  cum : ∀ i, st.cumDiagShift (c i) = ρ.cum i

omit [DecidableEq W] in
lemma RelM.elig {lt : Bool} {c : W ↪ Torus3D H.L} {st : TileExecState P H T} {d : MD W} {ρ : MR W} (h : RelM lt c st d ρ) :
    st.curSt.activeSet \ st.curSt.pendingSet = d.elig.map c := by
  ext z
  simp only [Finset.mem_sdiff, GlobalStageState.activeSet, GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, MD.elig]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, rfl⟩ : z ∈ Set.range c := by by_contra hz; exact h1 (h.off z hz)
    refine ⟨i, ⟨by rwa [← h.kind], ?_⟩, rfl⟩
    rw [← h.pend, ← Bool.not_eq_true]; exact fun h3 => h2 ⟨h1, h3⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    rw [h.kind, h.pend, h2]
    exact ⟨h1, fun h3 => Bool.false_ne_true h3.2⟩

omit [Fintype W] [DecidableEq W] in
lemma RelM.diag {lt : Bool} {ω : TileOmega P H T} {c : W ↪ Torus3D H.L} {p : TrD W} {pR : TrR} (hp : InWin T ω c p pR)
    {st : TileExecState P H T} {d : MD W} {ρ : MR W} (h : RelM lt c st d ρ) (i : W) : tilePhysDiag T st (c i) = ρ.diag pR d.kind i := by
  have ht : T.t = pR.t := hp.t
  unfold tilePhysDiag MR.diag
  rw [h.kind, h.a, h.m, h.r, ht]
  cases d.kind i <;> rfl

/-- **One step of the trial is one step of the model.** -/
theorem relM_step {ω : TileOmega P H T} {c : W ↪ Torus3D H.L} {p : TrD W} {pR : TrR} (hp : InWin T ω c p pR) (A : ℝ)
    {st : TileExecState P H T} {d : MD W} {ρ : MR W} (h : RelM p.late c st d ρ) :
    RelM p.late c (clearStop (stepTileExec T A ω st)) (dstep p d) (rstep pR d.kind (ev p d).1 ρ) := by
  have hel := h.elig
  have hdg := h.diag hp
  have hinj : ∀ i j, c i = c j ↔ i = j := fun i j => c.injective.eq_iff
  have hnone : ∀ (rem' : List W) (R : List (Torus3D H.L)) (rc), R = rem'.map c →
      RelM p.late c (clearStop { st with stepIdx := st.stepIdx + 1, remSlots := R, readCoords := rc })
        { d with idx := d.idx + 1, rem := rem' } ρ := fun rem' R rc hR =>
    ⟨congrArg (· + 1) h.idx, h.alarm, h.alarm, hR, h.off, h.kind, h.pend, h.sgn, h.ed, h.mks, h.a, h.ℓ, h.r, h.sA, h.m, h.cum⟩
  unfold stepTileExec dstep ev
  by_cases hk : st.stepIdx < T.numSlots
  swap
  · have hk' : ¬ d.idx < p.N := by rw [← h.idx, ← hp.N]; exact hk
    rw [dite_eq_right hk, ite_eq_right hk']
    exact hnone d.rem _ _ h.rem
  have hk' : d.idx < p.N := by rw [← h.idx, ← hp.N]; exact hk
  rw [dite_eq_left hk, ite_eq_left hk']
  by_cases h1 : st.stopped = true
  · rw [ite_eq_left h1, ite_eq_left (h.stop ▸ h1)]
    exact hnone d.rem _ _ h.rem
  rw [ite_eq_right h1, ite_eq_right (h.stop ▸ h1)]
  dsimp only
  have hdr : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val = p.draw d.idx := by rw [hp.draw, h.idx]
  by_cases h2 : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length
  swap
  · have h2' : ¬ p.draw d.idx < d.rem.length := by rw [← hdr]; rwa [h.rem, List.length_map] at h2
    rw [dite_eq_right h2, dite_eq_right h2']
    exact hnone d.rem _ _ h.rem
  have h2' : p.draw d.idx < d.rem.length := by rw [← hdr]; rwa [h.rem, List.length_map] at h2
  rw [dite_eq_left h2, dite_eq_left h2']
  obtain ⟨x, hx⟩ : ∃ x, x = d.rem[p.draw d.idx] := ⟨_, rfl⟩
  have hx' : st.remSlots[(omegaLehmer T ω ⟨st.stepIdx, hk⟩).val]'h2 = c x := by
    rw [hx]
    simp only [h.rem, hdr, List.getElem_map]
  have hrem : st.remSlots.eraseIdx (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val = (d.rem.eraseIdx (p.draw d.idx)).map c := by
    rw [h.rem, hdr, List.eraseIdx_map]
  have hax : omegaAuxBit T ω ⟨st.stepIdx, hk⟩ = p.aux d.idx := by rw [hp.aux, h.idx]
  rw [hx', ← hx, hrem, hax]
  by_cases h3 : (st.curSt.site (c x)).kind = .terminal
  · rw [ite_eq_left h3, ite_eq_left (h.kind x ▸ h3)]
    exact hnone _ _ _ rfl
  have h3' : ¬ d.kind x = .terminal := h.kind x ▸ h3
  rw [ite_eq_right h3, ite_eq_right h3']
  have hinsert : insert (c x) st.editedSet = (insert x d.ed).map c := by rw [h.ed, Finset.map_insert]
  have hoff : ∀ (f : Torus3D H.L → SiteData), (∀ z, z ∉ Set.range c → f z = st.curSt.site z) → ∀ z, z ∉ Set.range c →
      (f z).kind = .terminal := fun f hf z hz => by rw [hf z hz]; exact h.off z hz
  have hne : ∀ z, z ∉ Set.range c → z ≠ c x := fun z hz hz' => hz ⟨x, hz'.symm⟩
  by_cases h4 : (st.curSt.site (c x)).kind = .auxiliary ∨ T.allAux = true
  · have h4' : d.kind x = .auxiliary ∨ p.allAux = true := by rwa [h.kind, hp.allAux] at h4
    rw [ite_eq_left h4, ite_eq_left h4']
    refine ⟨congrArg (· + 1) h.idx, h.alarm, h.alarm, rfl, ?_, ?_, ?_, h.sgn, hinsert, h.mks, ?_, ?_, ?_, h.sA, ?_, ?_⟩
    · exact hoff _ fun z hz => ite_eq_right (hne z hz)
    · intro i
      change (if c i = c x then _ else _ : SiteData).kind = d.kind i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl]; exact h.kind _
      · rw [ite_eq_right (mt (hinj _ _).1 hi)]; exact h.kind i
    · intro i
      change (if c i = c x then _ else _ : SiteData).pending = d.pend i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl]; exact h.pend _
      · rw [ite_eq_right (mt (hinj _ _).1 hi)]; exact h.pend i
    · intro i
      change (if c i = c x then _ else _ : SiteData).a = if i = x then _ else _
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, ← h.a, ← h.ℓ, ← hp.w, ← hp.t]; rfl
      · rw [ite_eq_right (mt (hinj _ _).1 hi), ite_eq_right hi]; exact h.a i
    · intro i
      change (if c i = c x then _ else _ : SiteData).ℓ = ρ.ℓ i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl]; exact h.ℓ _
      · rw [ite_eq_right (mt (hinj _ _).1 hi)]; exact h.ℓ i
    · intro i
      change (if c i = c x then _ else _ : SiteData).rExact = ρ.r i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl]; exact h.r _
      · rw [ite_eq_right (mt (hinj _ _).1 hi)]; exact h.r i
    · intro i
      change (if c i = c x then P.q else st.portMass (c i)) = if i = x then pR.q else ρ.m i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, hp.q]
      · rw [ite_eq_right (mt (hinj _ _).1 hi), ite_eq_right hi]; exact h.m i
    · intro i
      change st.cumDiagShift (c i) + (if c i = c x then _ else 0) = ρ.cum i + if i = x then _ else 0
      rw [h.cum]
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, ← h.ℓ, ← h.r, ← hp.w, ← hp.t]; rfl
      · rw [ite_eq_right (mt (hinj _ _).1 hi), ite_eq_right hi]
  have h4' : ¬ (d.kind x = .auxiliary ∨ p.allAux = true) := by rwa [h.kind, hp.allAux] at h4
  rw [ite_eq_right h4, ite_eq_right h4']
  by_cases h5 : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω (c x) = true
  · have h5' : p.late = true ∧ p.flip x = true := ⟨hp.late.2 ⟨h5.1, h5.2.1⟩, hp.flip x ▸ h5.2.2⟩
    rw [ite_eq_left h5, ite_eq_left h5']
    have hcs := relC_cas (c := c) hp.dist p.bcap p.rad (el := d.elig) (sv := st.savedSign) (fin := omegaFinalSign T st.savedSign ω)
      (rev := p.fin) (fun i => by rw [hp.fin]; cases st.savedSign (c i) <;> cases p.fin i <;> decide) x
    rw [← hel, ← hp.bcap, ← hp.rad] at hcs
    rw [← hp.bcap, ← hp.rad]
    set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω) (c x)
    set cw := casW p.dist T.B_cap T.R0 d.elig p.fin x
    by_cases h6 : cs.aborted = true
    · rw [ite_eq_left h6, ite_eq_left (hcs.aborted ▸ h6)]
      exact ⟨congrArg (· + 1) h.idx, rfl, rfl, rfl, h.off, h.kind, h.pend, h.sgn, h.ed, h.mks, h.a, h.ℓ, h.r, h.sA, h.m, h.cum⟩
    rw [ite_eq_right h6, ite_eq_right (hcs.aborted ▸ h6)]
    have hQ : ∀ i, c i ∈ cs.queried ↔ i ∈ cw.queried := fun i => by rw [hcs.queried, Finset.mem_map' c]
    have hQn : ∀ z, z ∉ Set.range c → z ∉ cs.queried := fun z hz hz' => by
      rw [hcs.queried] at hz'
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hz'
      exact hz ⟨i, hi⟩
    have hmk : st.marksSet ∪ cs.marked = (d.mks ∪ cw.marked).map c := by rw [h.mks, hcs.marked, Finset.map_union]
    have hal : checkSpatialAlarm T (st.marksSet ∪ cs.marked) =
        decide (∃ i ∈ p.test, p.bcap < ((d.mks ∪ cw.marked).filter fun z => p.dist i z ≤ p.alarmRad).card) := by
      unfold checkSpatialAlarm
      refine decide_eq_decide.2 ?_
      have hcard : ∀ i, (((d.mks ∪ cw.marked).map c).filter fun z => ResetGeom.torusLinfDist H.L (c i) z ≤ T.Ralarm).card =
          ((d.mks ∪ cw.marked).filter fun z => p.dist i z ≤ p.alarmRad).card := fun i => by
        rw [Finset.filter_map, Finset.card_map]
        refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
        change ResetGeom.torusLinfDist H.L (c i) (c z) ≤ T.Ralarm ↔ _
        rw [hp.dist, hp.alarmRad]
      rw [hmk, hp.test, hp.bcap]
      constructor
      · rintro ⟨z, hz, h7⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hz
        exact ⟨i, hi, by rwa [← hcard]⟩
      · rintro ⟨i, hi, h7⟩
        exact ⟨c i, Finset.mem_map_of_mem c hi, by rwa [hcard]⟩
    have hread : ∀ i ∈ cw.queried, st.savedSign (c i) = d.sgn i := fun i hi => h.sgn i <| by
      rcases casW_queried _ _ _ _ _ _ i hi with rfl | hi
      · cases hkx : d.kind i with
        | coupled => rfl
        | auxiliary => exact absurd (.inl hkx) h4'
        | terminal => exact absurd hkx h3'
      · obtain ⟨g1, g2⟩ := (Finset.mem_filter.1 hi).2
        rw [h5'.1, g2]
        cases hkx : d.kind i with
        | coupled => rfl
        | auxiliary => rfl
        | terminal => exact absurd hkx g1
    refine ⟨congrArg (· + 1) h.idx, hal, hal, rfl, ?_, ?_, ?_, ?_, ?_, hmk, ?_, ?_, ?_, fun i hk => h.sA i fun h' => hk ?_, ?_, ?_⟩
    · exact hoff _ fun z hz => ite_eq_right (hQn z hz)
    · intro i
      change (if c i ∈ cs.queried then _ else _ : SiteData).kind = if i ∈ cw.queried then _ else d.kind i
      by_cases hi : i ∈ cw.queried
      · rw [ite_eq_left ((hQ i).2 hi), ite_eq_left hi]
      · rw [ite_eq_right (mt (hQ i).1 hi), ite_eq_right hi]; exact h.kind i
    · intro i
      change (if c i ∈ cs.queried then _ else _ : SiteData).pending = d.pend i
      by_cases hi : i ∈ cw.queried
      · rw [ite_eq_left ((hQ i).2 hi)]; exact h.pend i
      · rw [ite_eq_right (mt (hQ i).1 hi)]; exact h.pend i
    · intro i hi
      refine h.sgn i ?_
      change sread p.late (if i ∈ cw.queried then _ else d.kind i) (d.pend i) = true at hi
      by_cases hiq : i ∈ cw.queried
      · rw [ite_eq_left hiq] at hi; exact absurd hi Bool.false_ne_true
      · rwa [ite_eq_right hiq] at hi
    · change st.editedSet ∪ cs.queried = (d.ed ∪ cw.queried).map c
      rw [h.ed, hcs.queried, Finset.map_union]
    · intro i
      change (if c i ∈ cs.queried then _ else _ : SiteData).a = if i ∈ cw.queried then _ else ρ.a i
      by_cases hi : i ∈ cw.queried
      · rw [ite_eq_left ((hQ i).2 hi), ite_eq_left hi, ← hp.σ]
        dsimp only
        rw [← hread i hi, ← hp.fin]
      · rw [ite_eq_right (mt (hQ i).1 hi), ite_eq_right hi]; exact h.a i
    · intro i
      change (if c i ∈ cs.queried then _ else _ : SiteData).ℓ = ρ.ℓ i
      by_cases hi : i ∈ cw.queried
      · rw [ite_eq_left ((hQ i).2 hi)]; exact h.ℓ i
      · rw [ite_eq_right (mt (hQ i).1 hi)]; exact h.ℓ i
    · intro i
      change (if c i ∈ cs.queried then _ else _ : SiteData).rExact = ρ.r i
      by_cases hi : i ∈ cw.queried
      · rw [ite_eq_left ((hQ i).2 hi)]; exact h.r i
      · rw [ite_eq_right (mt (hQ i).1 hi)]; exact h.r i
    · change (if i ∈ cw.queried then _ else d.kind i) = _
      rw [h']; split_ifs <;> rfl
    · intro i
      change (if c i ∈ cs.queried then 0 else st.portMass (c i)) = if i ∈ cw.queried then 0 else ρ.m i
      by_cases hi : i ∈ cw.queried
      · rw [ite_eq_left ((hQ i).2 hi), ite_eq_left hi]
      · rw [ite_eq_right (mt (hQ i).1 hi), ite_eq_right hi]; exact h.m i
    · intro i
      change st.cumDiagShift (c i) + (if c i ∈ cs.queried then _ else 0) = ρ.cum i + if i ∈ cw.queried then _ else 0
      rw [h.cum]
      by_cases hi : i ∈ cw.queried
      · rw [ite_eq_left ((hQ i).2 hi), ite_eq_left hi, ← hp.σ]
        dsimp only
        rw [← hread i hi, ← hp.fin, hdg]
      · rw [ite_eq_right (mt (hQ i).1 hi), ite_eq_right hi]
  · have h5' : ¬ (p.late = true ∧ p.flip x = true) := fun h' => h5 ⟨(hp.late.1 h'.1).1, (hp.late.1 h'.1).2, (hp.flip x).trans h'.2⟩
    rw [ite_eq_right h5, ite_eq_right h5']
    have hs' : xor (st.savedSign (c x)) (omegaNextFlip T ω (c x)) = xor (d.sgn x) (p.flip x) := by
      rw [h.sgn x, hp.flip]
      cases hkx : d.kind x with
      | coupled => rfl
      | auxiliary => exact absurd (.inl hkx) h4'
      | terminal => exact absurd hkx h3'
    refine ⟨congrArg (· + 1) h.idx, h.alarm, h.alarm, rfl, ?_, ?_, ?_, ?_, hinsert, h.mks, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hoff _ fun z hz => ite_eq_right (hne z hz)
    · intro i
      change (if c i = c x then _ else _ : SiteData).kind = d.kind i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl]; exact h.kind _
      · rw [ite_eq_right (mt (hinj _ _).1 hi)]; exact h.kind i
    · intro i
      change (if c i = c x then _ else _ : SiteData).pending = d.pend i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl]; exact h.pend _
      · rw [ite_eq_right (mt (hinj _ _).1 hi)]; exact h.pend i
    · intro i hread
      change (if c i = c x then _ else st.savedSign (c i)) = if i = x then _ else d.sgn i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]; exact hs'
      · rw [ite_eq_right (mt (hinj _ _).1 hi), ite_eq_right hi]; exact h.sgn i hread
    · intro i
      change (if c i = c x then _ else _ : SiteData).a = if i = x then _ else ρ.a i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, ← hs', ← hp.mag]; rfl
      · rw [ite_eq_right (mt (hinj _ _).1 hi), ite_eq_right hi]; exact h.a i
    · intro i
      change (if c i = c x then _ else _ : SiteData).ℓ = ρ.ℓ i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl]; exact h.ℓ _
      · rw [ite_eq_right (mt (hinj _ _).1 hi)]; exact h.ℓ i
    · intro i
      change (if c i = c x then _ else _ : SiteData).rExact = if i = x then _ else ρ.r i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, ← hs', ← hp.mag, ← h.r, ← h.a]; rfl
      · rw [ite_eq_right (mt (hinj _ _).1 hi), ite_eq_right hi]; exact h.r i
    · intro i hk
      change (if c i = c x then _ else st.sqrtA (c i)) = if i = x then _ else ρ.sA i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, ← hs', ← hp.mag, ← h.r, ← h.a, ← h.sA _ hk]; rfl
      · rw [ite_eq_right (mt (hinj _ _).1 hi), ite_eq_right hi]; exact h.sA i hk
    · intro i
      change (if c i = c x then P.q else st.portMass (c i)) = if i = x then pR.q else ρ.m i
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, hp.q]
      · rw [ite_eq_right (mt (hinj _ _).1 hi), ite_eq_right hi]; exact h.m i
    · intro i
      change st.cumDiagShift (c i) + (if c i = c x then _ else 0) = ρ.cum i + if i = x then _ else 0
      rw [h.cum]
      by_cases hi : i = x
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, ← hs', ← hp.mag, ← hp.t, ← h.r, ← h.a]; rfl
      · rw [ite_eq_right (mt (hinj _ _).1 hi), ite_eq_right hi]

/-- **The trial follows the model.** -/
theorem relM_run {ω : TileOmega P H T} {c : W ↪ Torus3D H.L} {p : TrD W} {pR : TrR} (hp : InWin T ω c p pR) (A : ℝ)
    (B : Finset (Torus3D H.L)) (E : ℝ) (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool)
    {d : MD W} {ρ : MR W} (h : RelM p.late c (locInit T B E rec mass sgn) d ρ) (n : ℕ) :
    RelM p.late c (locRun T B E rec mass sgn A n ω) (drun p d n) (rrun p pR d ρ n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact relM_step hp A ih

end

end Anderson3D.PrefixRule
