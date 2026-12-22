import Anderson3D.TileStepMoments
import Anderson3D.GapATileMass
import Anderson3D.GapAPreCond

/-!
# Part A, conditional tile bound, part 1: the fed tile law

A later-colour tile can query a site whose `r = 0` flip was already read (value `false`: a value
`true` would have triggered a cascade and removed the site) by an earlier-colour tile. The
conditional law of the tile sample is then the product law in which these `r = 0` coordinates
have a point mass at `false` instead of the margin `flipStepWeight q s`; this is the statement
"for previously processed sites the conditional law is `μ_{j+1}`, for unprocessed ones `μ_j`".


`FeedFam` assigns to every tile a set of processed sites. It is a class only so that it can be
passed silently: inside the namespace `GapACond`, `tileP T` denotes the fed law, and the moment
and concentration proofs, which use the margins of the physical coordinates only through the
cascade-reversal probability, elaborate again for it. Sites of the tile itself are never fed.
-/

namespace Anderson3D.OrdinaryTile.GapACond

open scoped BigOperators
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-- A site queried by a cascade is the coupled root or not pending. So an auxiliary one is not
pending, and `TilePrestateCondP.haux_saved` applies. -/
lemma aux_not_pending_of_queried {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}
    {T : TileConfig P H s l} {st : TileExecState P H T} {x z : Torus3D H.L}
    (hx : (st.curSt.site x).kind = .coupled)
    (hz : z = x ∨ z ∈ st.curSt.activeSet \ st.curSt.pendingSet)
    (hk : (st.curSt.site z).kind = .auxiliary) : (st.curSt.site z).pending = false := by
  rcases hz with rfl | hz
  · rw [hx] at hk; exact absurd hk (by decide)
  · refine Bool.eq_false_iff.mpr fun hp => (Finset.mem_sdiff.mp hz).2 ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk]; decide, hp⟩

/-- The history a tile starts from: for every tile, the set of sites processed before it and the port
masses of the active sites. A site updated earlier in the same sweep enters with mass `q`, at the clock
`q t`, so the masses are not a function of the stage state. They are arbitrary here; what the
estimates need about them (slots at mass `1`, masses in `[q, 1]`) is in `TilePrestateCond`. -/
class FeedFam where
  proc : ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}, TileConfig P H s l → Finset (Torus3D H.L)
  mass : ∀ {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}, TileConfig P H s l → Torus3D H.L → ℝ

variable [F : FeedFam] {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The fed coordinates: `r = 0` flips of processed sites outside the tile. -/
def IsFed (T : TileConfig P H s l) : TileCoord H.L T.numSlots T.U_phys (H.m - s) → Prop
  | .slot _ => False
  | .phys x r => r.val = 0 ∧ x.1 ∈ F.proc T ∧ x.1 ∉ T.Q_tile

instance instDecidablePredIsFed (T : TileConfig P H s l) : DecidablePred (IsFed T) := fun c => by
  cases c <;> unfold IsFed <;> infer_instance

/-- Point mass at `false`. -/
def falseMass (b : Bool) : ℝ := if b = false then 1 else 0

/-- The tile law with point masses at `false` on the fed coordinates. -/
def fedSpace (T : TileConfig P H s l) :
    Replay.FiniteProductSpace (TileCoord H.L T.numSlots T.U_phys (H.m - s))
      (TileVal H.L T.numSlots T.U_phys (H.m - s)) where
  margin := fun c v => match c, v with
    | .slot k, _ => ((2 * (T.numSlots - k.val) : ℕ) : ℝ)⁻¹
    | .phys x r, b => if IsFed T (.phys x r) then falseMass b
        else Replay.flipStepWeight P.q (s + r.val) b
  margin_nonneg := fun c v => match c, v with
    | .slot _, _ => by positivity
    | .phys x r, b => by
        dsimp only
        split_ifs
        · unfold falseMass; split_ifs <;> norm_num
        · exact Replay.flipStepWeight_nonneg P.hq0 P.hq_lt1 (s + r.val) b
  margin_sum_one := fun c => match c with
    | .slot k => (allAuxSeedSpace T.numSlots).margin_sum_one k
    | .phys x r => by
        change ∑ b : Bool, (if IsFed T (.phys x r) then falseMass b
          else Replay.flipStepWeight P.q (s + r.val) b) = 1
        by_cases h : IsFed T (.phys x r)
        · simp [h, falseMass]
        · simp only [h, ite_false]; exact Replay.flipStepWeight_sum P.q (s + r.val)

/-- Inside this namespace, `tileP T` is the fed law. -/
abbrev tileP (T : TileConfig P H s l) := fedSpace T

lemma margin_phys_unfed (T : TileConfig P H s l) (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s))
    (h : ¬ IsFed T (.phys x r)) (b : Bool) :
    (tileP T).margin (.phys x r) b = Replay.flipStepWeight P.q (s + r.val) b := by
  change (if IsFed T (.phys x r) then falseMass b
    else Replay.flipStepWeight P.q (s + r.val) b) = _
  simp only [h, ite_false]

lemma margin_phys_fed_true (T : TileConfig P H s l) (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s))
    (h : IsFed T (.phys x r)) : (tileP T).margin (.phys x r) true = 0 := by
  change (if IsFed T (.phys x r) then falseMass true
    else Replay.flipStepWeight P.q (s + r.val) true) = _
  simp [h, falseMass]

lemma margin_phys_fed_false (T : TileConfig P H s l) (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s))
    (h : IsFed T (.phys x r)) : (tileP T).margin (.phys x r) false = 1 := by
  change (if IsFed T (.phys x r) then falseMass false
    else Replay.flipStepWeight P.q (s + r.val) false) = _
  simp [h, falseMass]

/-- Fed weights vanish as soon as one fed coordinate is `true`. -/
lemma fed_false_of_weight_ne_zero (T : TileConfig P H s l)
    (S : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)))
    (u : (c : {c // c ∈ S}) → TileVal H.L T.numSlots T.U_phys (H.m - s) c.1)
    (hu : ∏ c : {c // c ∈ S}, (tileP T).margin c.1 (u c) ≠ 0)
    (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)) (hx : IsFed T (.phys x r))
    (hc : TileCoord.phys x r ∈ S) : (u ⟨.phys x r, hc⟩ : Bool) = false := by
  have h1 := Finset.prod_ne_zero_iff.mp hu ⟨.phys x r, hc⟩ (Finset.mem_univ _)
  cases hb : (u ⟨.phys x r, hc⟩ : Bool) with
  | false => rfl
  | true =>
    exact absurd (by
      change (tileP T).margin (.phys x r) (u ⟨.phys x r, hc⟩) = 0
      rw [show u ⟨.phys x r, hc⟩ = true from hb]; exact margin_phys_fed_true T x r hx) h1

lemma not_isFed_of_mem_tile (T : TileConfig P H s l) (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s))
    (hx : x.1 ∈ T.Q_tile) : ¬ IsFed T (.phys x r) := fun h => h.2.2 hx

lemma not_isFed_of_pos (T : TileConfig P H s l) (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s))
    (hr : 0 < r.val) : ¬ IsFed T (.phys x r) := fun h => absurd h.1 hr.ne'

/-- **With nothing fed, the fed law is the original tile law.** -/
theorem fedSpace_eq_of_no_feed (T : TileConfig P H s l) (h : ∀ c, ¬ IsFed T c) :
    tileP T = Anderson3D.OrdinaryTile.tileP T := by
  have hm : (tileP T).margin = (Anderson3D.OrdinaryTile.tileP T).margin := by
    funext c v
    cases c with
    | slot k => rfl
    | phys x r => exact margin_phys_unfed T x r (h _) v
  unfold tileP fedSpace Anderson3D.OrdinaryTile.tileP tileProbSpace at *
  congr 1

/-- Special case: no processed site. -/
theorem fedSpace_empty (T : TileConfig P H s l) (h : F.proc T = ∅) :
    tileP T = Anderson3D.OrdinaryTile.tileP T :=
  fedSpace_eq_of_no_feed T fun c hc => by
    cases c with
    | slot k => exact hc
    | phys x r => exact absurd (h ▸ hc.2.1) (Finset.notMem_empty _)

/-- The initial tile state with the entering masses of the family. This is
`initTileExecStateM T st0 (F.mass T) initSign` with its fields written out (`initTileExecState_eq`). -/
def initTileExecState (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) : TileExecState P H T :=
  let stConv := preconvertStateM T.t st0 (F.mass T) (T.preconvSet st0)
  let pm : Torus3D H.L → ℝ := fun i => if i ∈ stConv.activeSet then F.mass T i else 0
  { stepIdx := 0
    remSlots := T.slotList
    curSt := stConv
    portMass := pm
    sqrtA := fun i => cSqrt (if (stConv.site i).kind = .coupled then
      Replay.A_coupled (stConv.site i).a (pm i * T.t) (stConv.site i).rExact
      else ((stConv.site i).ℓ : ℂ))
    savedSign := initSign
    editedSet := ∅
    cumDiagShift := fun _ => 0
    fullG := (mixedOp T.t stConv pm)⁻¹
    marksSet := ∅
    spatialAlarm := false
    stopped := false
    readCoords := ∅
    recW := fun _ _ => 0
    recU := fun _ => 0
    recH := fun _ => 0
    recS := fun _ => 0
    recJ := 0
    recL := 0
    recPassUnw := fun _ _ => 0
    recPassWtd := fun _ _ => 0
    recPassUnwFar := fun _ _ => 0
    recPassWtdFar := fun _ _ => 0 }

/-- The initial state is the mass-aware one of `GapATileMass`. -/
theorem initTileExecState_eq (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (initSign : Torus3D H.L → Bool) :
    initTileExecState T st0 initSign = initTileExecStateM T st0 (F.mass T) initSign := rfl

omit F in
/-- A family with prescribed values at one tile. -/
@[reducible] def feedOf (_T0 : TileConfig P H s l) (R : Finset (Torus3D H.L))
    (m : Torus3D H.L → ℝ) : FeedFam where
  proc := fun {_ H' _ _} _ => if h : H'.L = H.L then h ▸ R else ∅
  mass := fun {_ H' _ _} _ => if h : H'.L = H.L then h ▸ m else fun _ => 1

end

end Anderson3D.OrdinaryTile.GapACond
