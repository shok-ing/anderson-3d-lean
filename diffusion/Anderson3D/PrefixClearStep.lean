import Anderson3D.PrefixCommitState
import Anderson3D.GapLocClear

/-!
# The clearing layer along the limit, for general clearing data

* `recOn_commit` : records after a commit, for stable installed and failed flags and stable signs.
* `AnchorLaw` : what the study of one anchor must give: stable added cuts, stable installed and failed sites.
* `clear_step` : a clearing layer keeps the form `StateOn`.
-/

namespace Anderson3D.PrefixClear

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.GapLoc Anderson3D.GapA.Exec
open Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixCommit
open AndersonTools

noncomputable section

variable {X Z : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {u v : ℝ} {𝓔 : Set ℝ}

/-! ## 1. The commit -/

open Classical in
/-- **Records after a commit.** -/
theorem recOn_commit {r : ℝ → X → SRec} (h : RecOn l C r) {σ : ℝ} {sg : ℝ → X → ℝ} (hs : ∀ κ ∈ C, ∀ᶠ x in l κ, sg κ x = σ)
    {b : ℝ → X → Bool} (hb : StableOn l C b) {iV iF : ℝ → X → Prop} (hV : StableOn l C fun κ x => decide (iV κ x))
    (hF : StableOn l C fun κ x => decide (iF κ x)) : RecOn l C fun κ x => commitRec (sg κ x) (b κ x) (iV κ x) (iF κ x) (r κ x) := by
  let d : ℝ → X → Bool × Bool × Bool := fun κ x => (decide (iV κ x), decide (iF κ x), b κ x)
  have hd : StableIn l C univ d :=
    let ⟨B, hB, h⟩ := hV.prodMk (hF.prodMk hb); ⟨B, hB, fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ hn; ⟨s, mem_univ _, hs⟩⟩
  refine (recOn_bind hd countable_univ (G := fun s κ x => commitRec σ s.2.2 (s.1 = true) (s.2.1 = true) (r κ x)) fun s _ => ?_).congr
    fun κ hκ => (hs κ hκ).mono fun x hx => ?_
  · have h0 : RecOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} r := h.mono fun _ hκ => hκ.1
    obtain ⟨p, q, β⟩ := s
    cases p with
    | true =>
      simp only [commitRec, ite_true]
      exact ⟨stableOn_const _, stableOn_const _, h0.guard, stableOn_const (decide (SiteKind.terminal ≠ .auxiliary ∧ 0 < σ * signVal β)),
        TameOn.const _, h0.ell, h0.rStored, h0.mass⟩
    | false =>
      cases q with
      | true =>
        simp only [commitRec, ite_true, Bool.false_eq_true, ite_false]
        exact ⟨h0.kind, stableOn_const _, h0.guard, h0.sign, h0.a, h0.ell, h0.rStored, h0.mass⟩
      | false =>
        simp only [commitRec, Bool.false_eq_true, ite_false]
        exact h0
  · simp only [d, hx, commitRec, decide_eq_true_eq]

/-! ## 2. The step -/

/-- Input cuts of an anchor. -/
def inC {Ω Y : Type} [DecidableEq Y] (Q : ClearLoc Ω Y) (p : (Y → Finset ℝ) × (ℝ → Y → SRec)) (c : Y) : Finset ℝ := (Q.Nb c).biUnion p.1

/-- Cuts of an anchor after its decision. -/
def outC {Ω Y : Type} [DecidableEq Y] (Q : ClearLoc Ω Y) (ω : Ω) (p : (Y → Finset ℝ) × (ℝ → Y → SRec)) (c : Y) : Finset ℝ :=
  ancCuts (clearLayer Q) ω p.1 p.2 c

variable {Y Ω : ℝ → X → Type} [∀ κ x, DecidableEq (Y κ x)]

/-- Installed and failed flags of the site `y` at the anchor `c`, with records and cell at `m` and representative energy `m`. -/
def flags {Ω Y : Type} [DecidableEq Y] (Q : ClearLoc Ω Y) (ω : Ω) (p : (Y → Finset ℝ) × (ℝ → Y → SRec)) (c y : Y) (m : ℝ) : Bool × Bool :=
  (decide (y ∈ (Q.dec c ω (p.2 m) (cellOf (inC Q p c) m) m).1), decide (y ∈ (Q.dec c ω (p.2 m) (cellOf (inC Q p c) m) m).2))

/-- **What the study of one anchor must give** for the site `z`: at every energy `e ∈ 𝓔` of the band, where `e` is the midpoint of its
cell, the cuts added by the anchor `c` are stable, and it is stable whether `z` is installed and whether it has failed. -/
structure AnchorLaw (l : ℝ → Filter X) (C : Set ℝ) (u v : ℝ) (𝓔 : Set ℝ) (Q : ∀ κ x, ClearLoc (Ω κ x) (Y κ x)) (ω : ∀ κ x, Ω κ x)
    (f : ∀ κ x, Z → Y κ x) (c z : Z) (p : ∀ κ x, (Y κ x → Finset ℝ) × (ℝ → Y κ x → SRec)) : Prop where
  cuts : ∀ e ∈ 𝓔, e ∈ Ioo u v → CutsBand l (OwnMid l C u v (fun κ x => inC (Q κ x) (p κ x) (f κ x c)) e) u v 𝓔
    fun κ x => (Q κ x).sub (f κ x c) (ω κ x) ((p κ x).2 e) (cellOf (inC (Q κ x) (p κ x) (f κ x c)) e)
  flag : ∀ e ∈ 𝓔, e ∈ Ioo u v → StableOn l (OwnMid l C u v (fun κ x => outC (Q κ x) (ω κ x) (p κ x) (f κ x c)) e)
    fun κ x => flags (Q κ x) (ω κ x) (p κ x) (f κ x c) (f κ x z) e

variable [∀ κ, NeBot (l κ)] {Q : ∀ κ x, ClearLoc (Ω κ x) (Y κ x)} {ω : ∀ κ x, Ω κ x} {f : ∀ κ x, Z → Y κ x} {W W' : Set Z}
  {p : ∀ κ x, (Y κ x → Finset ℝ) × (ℝ → Y κ x → SRec)}

/-- **A clearing layer keeps the form of the state.** -/
theorem clear_step (h𝓔 : Energies u v 𝓔) (hQ : ∀ κ ∈ C, ∀ᶠ x in l κ, ClearLocOK (Q κ x) u v) (hp : StateOn l C u v 𝓔 W f p)
    {σ : ℝ} (hσ : ∀ κ ∈ C, ∀ᶠ x in l κ, (Q κ x).σ = σ) (hW : W' ⊆ W) (hη : ∀ z ∈ W', StableOn l C fun κ x => (Q κ x).η (ω κ x) (f κ x z))
    (hA : ∀ z ∈ W', ∃ M : Finset Z, (∀ κ ∈ C, ∀ᶠ x in l κ, (Q κ x).nb' (f κ x z) = M.image (f κ x)) ∧ ∀ c ∈ M,
      CutsBand l C u v 𝓔 (fun κ x => inC (Q κ x) (p κ x) (f κ x c)) ∧ AnchorLaw l C u v 𝓔 Q ω f c z p) :
    StateOn l C u v 𝓔 W' f fun κ x => stepPair (clearLayer (Q κ x)) u v (ω κ x) (p κ x) := by
  classical
  have hrd : ∀ κ ∈ C, ∀ᶠ x in l κ, StepReads (clearLayer (Q κ x)) ∧ NodeConst (p κ x).1 (p κ x).2 := fun κ hκ => by
    filter_upwards [hQ κ hκ, hp.const κ hκ] with x h1 h2
    exact ⟨clearLayer_reads h1, h2⟩
  have hout : ∀ c, CutsBand l C u v 𝓔 (fun κ x => inC (Q κ x) (p κ x) (f κ x c)) → ∀ z, AnchorLaw l C u v 𝓔 Q ω f c z p →
      CutsBand l C u v 𝓔 fun κ x => outC (Q κ x) (ω κ x) (p κ x) (f κ x c) := fun c hc z hz =>
    CutsBand.anc h𝓔 (L := fun κ x => clearLayer (Q κ x)) (S := fun κ x => (p κ x).1) (r := fun κ x => (p κ x).2)
      (c := fun κ x => f κ x c) hrd hc hz.cuts
  refine ⟨fun z hz => ?_, fun z hz e he h' => ?_, fun κ hκ => (hrd κ hκ).mono fun x hx => nodeConst_step hx.1 hx.2⟩
  · obtain ⟨M, hM, h1⟩ := hA z hz
    exact CutsBand.window (N := M) (f := f) (nb := fun κ x => (Q κ x).nb' (f κ x z))
      (S := fun κ x => ancCuts (clearLayer (Q κ x)) (ω κ x) (p κ x).1 (p κ x).2) hM fun c hc => hout c (h1 c hc).1 z (h1 c hc).2
  · obtain ⟨M, hM, h1⟩ := hA z hz
    -- the decision of each anchor
    let D : ∀ κ x, Y κ x → Finset (Y κ x) × Finset (Y κ x) := fun κ x =>
      ancDec (clearLayer (Q κ x)) u v (ω κ x) (p κ x).1 (p κ x).2 e
    have hfl : ∀ c ∈ M, StableOn l C fun κ x => (decide (f κ x z ∈ (D κ x (f κ x c)).1), decide (f κ x z ∈ (D κ x (f κ x c)).2)) :=
        fun c hc => by
      let d : ℝ → X → ℝ := fun κ x => mid u v (bandF u v (outC (Q κ x) (ω κ x) (p κ x) (f κ x c))) e
      have hd : StableIn l C (𝓔 ∩ Ioo u v) d := CutsBand.rep h𝓔 (hout c (h1 c hc).1 z (h1 c hc).2) h'
      have h2 : StableOn l C fun κ x => flags (Q κ x) (ω κ x) (p κ x) (f κ x c) (f κ x z) (d κ x) := by
        refine hd.bindOn (h𝓔.cnt.mono inter_subset_left)
          (G := fun m κ x => flags (Q κ x) (ω κ x) (p κ x) (f κ x c) (f κ x z) m) fun m hm => ?_
        refine ((h1 c hc).2.flag m hm.1 hm.2).mono fun κ hκ => ⟨hκ.1, hκ.2.mono fun x hx => ?_⟩
        obtain ⟨h8, -, h9⟩ := mid_cell (F := bandF u v (outC (Q κ x) (ω κ x) (p κ x) (f κ x c))) h'.1 h'.2.le
        rw [← mid_same (u := u) (v := v) (hx ▸ h9 : Replay.sameCell _ e m)]
        exact hx
      refine h2.congr fun κ hκ => ?_
      filter_upwards [hQ κ hκ, hrd κ hκ] with x h3 h4
      have h5 : Replay.sameCell (outC (Q κ x) (ω κ x) (p κ x) (f κ x c)) e (d κ x) := by
        obtain ⟨h8, -, h9⟩ := mid_cell (F := bandF u v (outC (Q κ x) (ω κ x) (p κ x) (f κ x c))) h'.1 h'.2.le
        exact (sameCell_band h' h8).1 h9
      have h6 : Replay.sameCell (inC (Q κ x) (p κ x) (f κ x c)) e (d κ x) := ((sameCell_ancCuts h4.1 h4.2 (f κ x c) e (d κ x)).1 h5).1
      have h7 : (Q κ x).dec (f κ x c) (ω κ x) ((p κ x).2 e) = (Q κ x).dec (f κ x c) (ω κ x) ((p κ x).2 (d κ x)) :=
        h3.dec _ _ _ _ fun y hy => h4.2 y e _ (sameCell_biUnion.1 h6 y hy)
      have h8 : D κ x (f κ x c) = (Q κ x).dec (f κ x c) (ω κ x) ((p κ x).2 (d κ x)) (cellOf (inC (Q κ x) (p κ x) (f κ x c)) (d κ x)) (d κ x) := by
        rw [← h7, ← cellOf_eq_of_sameCell h6]
        change (Q κ x).dec _ _ _ _ (ancRep (clearLayer (Q κ x)) u v (ω κ x) (p κ x).1 (p κ x).2 e (f κ x c)) = _
        rw [ancRep_eq_mid h']; rfl
      rw [h8]; rfl
    have hall : StableOn l C fun κ x => fun c : {c // c ∈ M} =>
        (decide (f κ x z ∈ (D κ x (f κ x c.1)).1), decide (f κ x z ∈ (D κ x (f κ x c.1)).2)) := StableOn.pi fun c => hfl c.1 c.2
    have hV : StableOn l C fun κ x => decide (∃ c ∈ (Q κ x).nb' (f κ x z), f κ x z ∈ (D κ x c).1) := by
      refine (hall.map fun g => decide (∃ c, (g c).1 = true)).congr fun κ hκ => (hM κ hκ).mono fun x hx => decide_eq_decide.2 ?_
      simp only [hx, Finset.mem_image, exists_exists_and_eq_and, decide_eq_true_eq, Subtype.exists, exists_prop]
    have hF : StableOn l C fun κ x => decide (∃ c ∈ (Q κ x).nb' (f κ x z), f κ x z ∈ (D κ x c).2) := by
      refine (hall.map fun g => decide (∃ c, (g c).2 = true)).congr fun κ hκ => (hM κ hκ).mono fun x hx => decide_eq_decide.2 ?_
      simp only [hx, Finset.mem_image, exists_exists_and_eq_and, decide_eq_true_eq, Subtype.exists, exists_prop]
    exact recOn_commit (hp.recs z (hW hz) e he h') hσ (hη z hz) (by convert hV) (by convert hF)

end

end Anderson3D.PrefixClear
