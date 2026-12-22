import Anderson3D.GapLocClear
import Anderson3D.GapBIn5

/-!
# Replay locality: the replay facts used by the heat step

`postSweepReplay_of_run`: the structure `GapBIn.PostSweepReplay` for a state family which carries the
records of the stored run after the first reset, with node cuts the union of the cuts of the sites in a
set containing the ball of the anchor.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapBIn Anderson3D.StageTrans Anderson3D.Multiscale Anderson3D.HeatExec
open AndersonTools

noncomputable section

section Cells

variable {P : ScaleParams} {U U' : Finset ℝ} {lo hi lo' hi' E : ℝ}

/-- Two points of an open cell are in one half-open cell. -/
lemma sameCell_of_isCell (h : IsCell P U lo hi) {E E' : ℝ} (hE : E ∈ Ioo lo hi) (hE' : E' ∈ Ioo lo hi) :
    Replay.sameCell U E E' := fun c hc => by
  have hn : ¬ (lo < c ∧ c < hi) := fun h' => h.not_mem h' hc
  constructor
  · intro h1; by_contra h2
    exact hn ⟨hE'.1.trans_le (not_lt.mp h2), h1.trans hE.2⟩
  · intro h1; by_contra h2
    exact hn ⟨hE.1.trans_le (not_lt.mp h2), h1.trans hE'.2⟩

lemma isCell_unique (h : IsCell P U lo hi) (h' : IsCell P U lo' hi') (hE : E ∈ Ioo lo hi)
    (hE' : E ∈ Ioo lo' hi') : lo = lo' ∧ hi = hi' := by
  have key : ∀ {a b a' b' : ℝ}, IsCell P U a b → IsCell P U a' b' → E ∈ Ioo a b → E ∈ Ioo a' b' → ¬ a < a' := by
    intro a b a' b' h1 h2 h3 h4 hlt
    rcases Finset.mem_insert.mp h2.1 with h5 | h5
    · exact absurd (h5 ▸ hlt) (not_lt.mpr h1.bounds.1)
    · exact h1.not_mem ⟨hlt, h4.1.trans h3.2⟩ (Finset.mem_filter.mp h5).1
  have hlo : lo = lo' := le_antisymm (not_lt.mp (key h' h hE' hE)) (not_lt.mp (key h h' hE hE'))
  subst hlo
  exact ⟨rfl, h.2.trans h'.2.symm⟩

/-- A cut set with the same half-open cell at an interior energy has the same open cell there. -/
lemma isCell_of_cellOf (h : IsCell P U lo hi) (hE : E ∈ Ioo lo hi) (hc : cellOf U E = cellOf U' E) :
    IsCell P U' lo hi := by
  have hEU' : E ∉ U' := by
    intro hm
    obtain ⟨e, he1, he2⟩ := exists_between hE.2
    have h1 : e ∈ cellOf U E := sameCell_of_isCell h hE ⟨hE.1.trans he1, he2⟩
    rw [hc] at h1
    exact lt_irrefl E ((h1 E hm).mpr he1)
  obtain ⟨g1, g2⟩ := cell_of_sameCell (h.sub hE) (h.not_mem hE)
  obtain ⟨g3, _⟩ := cell_of_sameCell (h.sub hE) hEU'
  obtain ⟨e1, e2⟩ := isCell_unique h g1 hE g2
  have hc' : {e | Replay.sameCell U E e} = {e | Replay.sameCell U' E e} := hc
  rw [← hc', ← e1, ← e2] at g3
  exact g3

end Cells

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type}

section

variable {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  (D : RunLoc sch)

/-- Cuts of the sites after the first reset of stage `s + 1`. -/
def midCuts (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (x : Torus3D H.L) : Finset ℝ :=
  (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1 x

/-- Stored records after the first reset of stage `s + 1`. -/
def midRec (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ) (x : Torus3D H.L) : SRec :=
  (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).2 E x

variable {D}

lemma recAgree_of_hasRec {W : Finset (Torus3D H.L)} {st st' : GlobalStageState H.L}
    {r r' : Torus3D H.L → SRec} (h : HasRec st r) (h' : HasRec st' r') (hr : ∀ x ∈ W, r x = r' x) :
    RecAgree W st st' := by
  intro x hx
  have h1 : eraseExact (st.site x) = eraseExact (st'.site x) := (h x).trans ((hr x hx ▸ rfl : _ = _).trans (h' x).symm)
  obtain ⟨g1, g2, _, g4, g5, _⟩ := eraseExact_eq_iff.mp h1
  exact ⟨g1, g2, g4, g5⟩

lemma fresh_of_hasRec {st : GlobalStageState H.L} {r : Torus3D H.L → SRec} (h : HasRec st r)
    {x : Torus3D H.L} (hk : (st.site x).kind = .coupled) (hp : x ∉ st.pendingSet) : Fresh (r x) := by
  obtain ⟨g1, _, _, _, g5, _⟩ := eraseExact_eq_iff.mp (h x)
  have hk' : (st.site x).kind ≠ .terminal := fun h' => SiteKind.noConfusion (hk.symm.trans h')
  refine ⟨fun h' => hk' (g1.trans h'), ?_⟩
  cases hq : (r x).site.pending with
  | false => rfl
  | true => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk', g5.trans hq⟩) hp

omit [Fintype PrivCoord] in
/-- The true sign of a site outside `S` does not depend on the later flips of `S`. -/
lemma trueSign_of_flips {S : Finset (Torus3D H.L)} {j : ℕ} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (h : ∀ c ∉ futureFlipCoords S j, ω c = ω' c) {x : Torus3D H.L} (hx : x ∉ S) :
    fullOmegaTrueSign ω x = fullOmegaTrueSign ω' x := by
  have h1 : ω (.inl x) = ω' (.inl x) := h _ fun hm => by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm; cases hp
  have h2 : (fun i => ω (.inr (.inl (x, i)))) = fun i => ω' (.inr (.inl (x, i))) := funext fun i =>
    h _ fun hm => by
      obtain ⟨p, hp1, hp⟩ := Finset.mem_image.mp hm
      have h3 : p = (x, i) := by injection hp with h4; injection h4
      rw [h3] at hp1
      exact hx (Finset.mem_product.mp hp1).1
  unfold fullOmegaTrueSign
  rw [h1, h2]

omit [Fintype PrivCoord] in
/-- **(R3) for the node cuts and records after the first reset.** -/
theorem mid_unread (hD : RunLocOK D P.u P.v)
    (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
    (hU : ∀ s k, ((sch s).cfg k).U_phys ⊆ ((sch s).cfg k).Q_test) {s : Fin H.m}
    {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} {S : Finset (Torus3D H.L)}
    (hag : ∀ c ∉ futureFlipCoords S (s.val + 1), ω c = ω' c)
    (hseed : ∀ s' : Fin H.m, s'.val ≤ s.val → SeedDiff (sch s') S ω ω')
    {W : Finset (Torus3D H.L)} {lo hi : ℝ} (hcell : IsCell P (W.biUnion (midCuts D ω s)) lo hi)
    (F : Finset ℝ) (hS : ∀ E ∈ Ioo lo hi, E ∉ F → ∀ x ∈ S, Fresh (midRec D ω s E x)) :
    IsCell P (W.biUnion (midCuts D ω' s)) lo hi ∧
      ∀ E ∈ Ioo lo hi, ∀ x ∈ W, midRec D ω s E x = midRec D ω' s E x := by
  classical
  let G : Finset ℝ := Finset.univ.biUnion fun s' : Fin H.m => Finset.univ.biUnion fun c =>
    ancCuts (clearLayer (D.clear s')) ω (midPair D P.u P.v ω s' (runPair D P.u P.v ω s'.val)).1
      (midPair D P.u P.v ω s' (runPair D P.u P.v ω s'.val)).2 c
  obtain ⟨E0, hE0, hF⟩ := (Ioo_infinite hcell.bounds.2.1).exists_notMem_finset (F ∪ G)
  rw [Finset.notMem_union] at hF
  have hoff : ClearOff D P.u P.v ω s.val E0 := fun s' _ c hm => hF.2
    (Finset.mem_biUnion.mpr ⟨s', Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hm⟩⟩)
  have hsame := midPair_unread hD hU (hcell.sub hE0) s
    ⟨hseed, fun s' _ x hx => by rw [hη, hη]; exact trueSign_of_flips hag hx⟩ hoff (hS E0 hE0 hF.1)
  have hcellEq : cellOf (W.biUnion (midCuts D ω s)) E0 = cellOf (W.biUnion (midCuts D ω' s)) E0 := by
    rw [cellOf_biUnion, cellOf_biUnion]
    ext e
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    rw [show cellOf (midCuts D ω s x) E0 = cellOf (midCuts D ω' s x) E0 from (hsame x).1]
  have hcell' := isCell_of_cellOf hcell hE0 hcellEq
  refine ⟨hcell', fun E hE x hx => ?_⟩
  have c1 := midPair_const ω hD s (runPair_const ω hD s.val)
  have c2 := midPair_const ω' hD s (runPair_const ω' hD s.val)
  exact (c1 x E E0 (sameCell_biUnion.mp (sameCell_of_isCell hcell hE hE0) x hx)).trans
    ((hsame x).2.trans (c2 x E0 E (sameCell_biUnion.mp (sameCell_of_isCell hcell' hE0 hE) x hx)))

/-- **The replay facts for the heat step** from a state family carrying the records of the stored run.
`hloc`, `hdom`: locality of the stored run in the sample (domains inside the ball of radius
`t_{s+1}^{-11}`); `hrep`, `hcoup`: reports and kinds at the end of the exact sweep. -/
theorem postSweepReplay_of_run (hD : RunLocOK D P.u P.v)
    (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
    (hU : ∀ s k, ((sch s).cfg k).U_phys ⊆ ((sch s).cfg k).Q_test)
    (hseed : ∀ (s s' : Fin H.m), s'.val ≤ s.val → ∀ (S : Finset (Torus3D H.L))
      (ω ω' : FullOmega H.L H.m PrivCoord PrivVal),
      (∀ c ∉ futureFlipCoords S (s.val + 1), ω c = ω' c) → SeedDiff (sch s') S ω ω')
    {privSite : PrivCoord → Torus3D H.L}
    {Dom : Fin H.m → Torus3D H.L → Finset (FullCoord H.L H.m PrivCoord)}
    (hloc : ∀ s, NodeLoc (Dom s) (fun ω => midCuts D ω s) (fun ω => midRec D ω s))
    {W : Fin H.m → Torus3D H.L → Finset (Torus3D H.L)} (hW : ∀ s y, recBall H s y ⊆ W s y)
    (hdom : ∀ s y, ∀ x ∈ W s y, Dom s x ⊆ fullSpatialSupport (m := H.m) privSite (GapB.heatBall H s y))
    (pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (henergy : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ E ∈ Ioo P.u P.v, E ∉ (pre ω s).stageCuts →
      ((pre ω s).nextState E).E = E)
    (hrec : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ E ∈ Ioo P.u P.v, E ∉ (pre ω s).stageCuts →
      HasRec ((pre ω s).nextState E) (midRec D ω s E))
    (hrep : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ E ∈ Ioo P.u P.v, E ∉ (pre ω s).stageCuts →
      ∀ x, (((pre ω s).nextState E).site x).kind = .coupled → x ∉ ((pre ω s).nextState E).pendingSet →
        (((pre ω s).nextState E).site x).a = stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x)
          (fun i => ω (.inr (.inl (x, i)))) (s.val + 1))
    (hcoup : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ E ∈ Ioo P.u P.v, E ∉ (pre ω s).stageCuts →
      ∀ x ∈ ((pre ω s).nextState E).activeSet, x ∉ ((pre ω s).nextState E).pendingSet →
        (((pre ω s).nextState E).site x).kind = .coupled) :
    PostSweepReplay P H PrivCoord PrivVal privSite pre
      (fun ω s y => (W s y).biUnion (midCuts D ω s)) where
  energy := henergy
  cell_const ω s hs y lo hi hc E hE hF E' hE' hF' := by
    refine recAgree_of_hasRec (hrec ω s hs E (hc.sub hE) hF) (hrec ω s hs E' (hc.sub hE') hF') fun x hx => ?_
    exact midPair_const ω hD s (runPair_const ω hD s.val) x E E'
      (sameCell_biUnion.mp (sameCell_of_isCell hc hE hE') x (hW s y hx))
  loc ω ω' s hs y hag := by
    have h : ∀ x ∈ W s y, midCuts D ω s x = midCuts D ω' s x ∧ ∀ E, midRec D ω s E x = midRec D ω' s E x :=
      fun x hx => hloc s x ω ω' fun c hc => hag c (hdom s y x hx hc)
    refine ⟨Finset.biUnion_congr rfl fun x hx => (h x hx).1, fun E hE _ hF hF' => ?_⟩
    exact recAgree_of_hasRec (hrec ω s hs E hE hF) (hrec ω' s hs E hE hF') fun x hx => (h x (hW s y hx)).2 E
  unread ω ω' s hs y lo hi hc S _ hS hag := by
    obtain ⟨h1, h2⟩ := mid_unread hD hη hU hag (fun s' hs' => hseed s s' hs' S ω ω' hag) hc
      (pre ω s).stageCuts fun E hE hF x hx =>
        fresh_of_hasRec (hrec ω s hs E (hc.sub hE) hF) (hS E hE hF x hx).1 (hS E hE hF x hx).2
    exact ⟨h1, fun E hE hF hF' => recAgree_of_hasRec (hrec ω s hs E (hc.sub hE) hF)
      (hrec ω' s hs E (hc.sub hE) hF') fun x hx => h2 E hE x (hW s y hx)⟩
  report := hrep
  coupled := hcoup

end

end

end Anderson3D.GapLoc
