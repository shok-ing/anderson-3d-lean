import Anderson3D.GapBIn2

/-!
# Part B inputs, section 3: what the sweep side must supply (R0)–(R5)

`PostSweepReplay` is the only hypothesis about the run used to build `GapB.HeatTrialInputs`. It
speaks of the family `pre ω s` of states after the sweep and first reset of stage `s + 1` (legal off
its cuts by its type) and of the cuts `node ω s y` of the predecessors of the DAG node
`clearingAnchor s y`; nothing in it mentions a heat trial, a heat input or a success event.

The *discrete/stored record* of a site is `(kind, a, rStored, pending)`. `rExact` is not part of it:
it solves the reset equation at its own energy, and is only tied to the record by
`LegalStageBoundary.stored_prec`: `‖rStored - rExact‖ ≤ t^5000`.
-/

namespace Anderson3D.GapBIn

open scoped BigOperators
open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open AndersonTools

noncomputable section

/-- The two states have the same record (kind, report, stored variable, pending flag) on `W`. -/
def RecAgree {L : ℕ} [NeZero L] (W : Finset (Torus3D L)) (st st' : GlobalStageState L) : Prop :=
  ∀ x ∈ W, (st.site x).kind = (st'.site x).kind ∧ (st.site x).a = (st'.site x).a ∧
    (st.site x).rStored = (st'.site x).rStored ∧ (st.site x).pending = (st'.site x).pending

/-- Left endpoints of the open cells of the cut set `U` in `(P.u, P.v)`. -/
def cellIdx (P : ScaleParams) (U : Finset ℝ) : Finset ℝ :=
  insert P.u (U.filter fun c => P.u < c ∧ c < P.v)

/-- Right endpoint of the cell of `U` in `(P.u, P.v)` starting at `lo`. -/
def cellEnd (P : ScaleParams) (U : Finset ℝ) (lo : ℝ) : ℝ :=
  (insert P.v (U.filter fun c => lo < c ∧ c < P.v)).min' (Finset.insert_nonempty _ _)

/-- `(lo, hi)` is a cell of the cut set `U` in `(P.u, P.v)`. -/
def IsCell (P : ScaleParams) (U : Finset ℝ) (lo hi : ℝ) : Prop :=
  lo ∈ cellIdx P U ∧ hi = cellEnd P U lo

/-- Ball `B₁(y, t_{s+1}^{-10})` in which the clearing step at anchor `y` reads records. -/
def recBall {P : ScaleParams} (H : HorizonConfig P) (s : Fin H.m) (y : Torus3D H.L) :
    Finset (Torus3D H.L) :=
  Finset.univ.filter fun u => (torusL1Dist H.L y u : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ)

/-- **Sweep-side replay facts at the clearing anchors**, for the post-first-reset family `pre` and the
node cuts `node`. All are asked at clearing stages only. -/
structure PostSweepReplay (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type)
    (privSite : PrivCoord → Torus3D H.L)
    (pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) : Prop where
  /-- (R0) The state at `E` carries the energy label `E`. -/
  energy : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ E ∈ Ioo P.u P.v, E ∉ (pre ω s).stageCuts →
    ((pre ω s).nextState E).E = E
  /-- (R1) Records near `y` are constant on each cell of the node cuts at `y`. -/
  cell_const : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ y lo hi, IsCell P (node ω s y) lo hi →
    ∀ E ∈ Ioo lo hi, E ∉ (pre ω s).stageCuts → ∀ E' ∈ Ioo lo hi, E' ∉ (pre ω s).stageCuts →
      RecAgree (recBall H s y) ((pre ω s).nextState E) ((pre ω s).nextState E')
  /-- (R2) The node cuts at `y` and the records near `y` are functions of the sample in
  `B₁(y, t_{s+1}^{-11})`. -/
  loc : ∀ ω ω' (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ y,
    (∀ c ∈ fullSpatialSupport (m := H.m) privSite (GapB.heatBall H s y), ω c = ω' c) →
    node ω s y = node ω' s y ∧
    ∀ E ∈ Ioo P.u P.v, E ∉ node ω s y → E ∉ (pre ω s).stageCuts → E ∉ (pre ω' s).stageCuts →
      RecAgree (recBall H s y) ((pre ω s).nextState E) ((pre ω' s).nextState E)
  /-- (R3) Unread flips. If the sites of `S` are coupled and not pending throughout a cell of the node
  cuts along `ω`, their flips from stage `s + 1` on have not been read in that cell: for a sample
  `ω'` differing from `ω` only in these flips it is again a cell, with the same records. -/
  unread : ∀ ω ω' (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ y lo hi, IsCell P (node ω s y) lo hi →
    ∀ S ⊆ recBall H s y,
    (∀ E ∈ Ioo lo hi, E ∉ (pre ω s).stageCuts → ∀ x ∈ S,
      (((pre ω s).nextState E).site x).kind = .coupled ∧ x ∉ ((pre ω s).nextState E).pendingSet) →
    (∀ c ∉ futureFlipCoords S (s.val + 1), ω c = ω' c) →
    IsCell P (node ω' s y) lo hi ∧
    ∀ E ∈ Ioo lo hi, E ∉ (pre ω s).stageCuts → E ∉ (pre ω' s).stageCuts →
      RecAgree (recBall H s y) ((pre ω s).nextState E) ((pre ω' s).nextState E)
  /-- (R4) A coupled non-pending site carries the report of stage `s + 1`. -/
  report : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ E ∈ Ioo P.u P.v, E ∉ (pre ω s).stageCuts →
    ∀ x, (((pre ω s).nextState E).site x).kind = .coupled → x ∉ ((pre ω s).nextState E).pendingSet →
      (((pre ω s).nextState E).site x).a = stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x)
        (fun i => ω (.inr (.inl (x, i)))) (s.val + 1)
  /-- (R5) An active site which is not pending is coupled. -/
  coupled : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ E ∈ Ioo P.u P.v, E ∉ (pre ω s).stageCuts →
    ∀ x ∈ ((pre ω s).nextState E).activeSet, x ∉ ((pre ω s).nextState E).pendingSet →
      (((pre ω s).nextState E).site x).kind = .coupled

end

end Anderson3D.GapBIn
