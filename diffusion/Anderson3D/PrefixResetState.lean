import Anderson3D.PrefixCommitState

/-!
# The state after a stored reset, along the limit

* `recOn_promote`, `recOn_putR` : the two operations on records;
* `reset_step` : **a stored reset carries the form `StateOn` to the smaller set of positions `W'`**, if at every energy `e ∈ 𝓔` of the band
  its cuts are stable where `e` is the midpoint of its input cell, and its values converge where `e` is the midpoint of its output cell;
* `cutsBand_ball` : the input cuts over a ball whose radius is only eventually constant.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixReset

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.GapLoc Anderson3D.PrefixTree Anderson3D.PrefixLim
open Anderson3D.PrefixCommit
open AndersonTools

noncomputable section

variable {X Z : Type*} {l : ℝ → Filter X} {C : Set ℝ} {u v : ℝ} {𝓔 : Set ℝ}

/-! ## 1. Records -/

lemma promote_eq (q : SRec) : promote q =
    ⟨{ q.site with pending := q.site.pending || (q.guard && decide (q.site.kind ≠ .terminal)) }, 1, false⟩ := by
  unfold promote
  by_cases h : q.guard = true ∧ q.site.kind ≠ .terminal
  · rw [ite_eq_left h, h.1, decide_eq_true h.2, Bool.and_self, Bool.or_true]
  · have h1 : (q.guard && decide (q.site.kind ≠ .terminal)) = false := by
      rw [Bool.eq_false_iff]
      exact fun h2 => h ⟨(Bool.and_eq_true_iff.1 h2).1, of_decide_eq_true (Bool.and_eq_true_iff.1 h2).2⟩
    rw [ite_eq_right h, h1, Bool.or_false]

/-- The promotion of the guards. -/
theorem recOn_promote {r : ℝ → X → SRec} (h : RecOn l C r) : RecOn l C fun κ x => promote (r κ x) := by
  simp only [promote_eq]
  exact ⟨h.kind, (h.pending.prodMk (h.guard.prodMk h.kind)).map fun q => q.1 || (q.2.1 && decide (q.2.2 ≠ .terminal)),
    stableOn_const false, h.sign, h.a, h.ell, h.rStored, TameOn.const 1⟩

lemma putR_eq (q : SRec) (z : ℂ) : putR q z =
    ⟨{ q.site with rStored := if decide (q.site.kind = .terminal) = true then q.site.rStored else z }, q.mass, q.guard⟩ := by
  unfold putR
  by_cases h : q.site.kind = .terminal
  · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]

/-- The new stored value. -/
theorem recOn_putR {r : ℝ → X → SRec} (h : RecOn l C r) {w : ℝ → X → ℂ} (hw : TameOn l C w) :
    RecOn l C fun κ x => putR (r κ x) (w κ x) := by
  simp only [putR_eq]
  exact ⟨h.kind, h.pending, h.guard, h.sign, h.a, h.ell,
    TameOn.ite (h.kind.map fun k => decide (k = .terminal)) (h.rStored.mono fun _ hκ => hκ.1) (hw.mono fun _ hκ => hκ.1), h.mass⟩

/-! ## 2. The layer -/

variable {Y : ℝ → X → Type} [∀ κ x, DecidableEq (Y κ x)] {Ω : ℝ → X → Type} {ω : ∀ κ x, Ω κ x} {f : ∀ κ x, Z → Y κ x}
  {p : ∀ κ x, (Y κ x → Finset ℝ) × (ℝ → Y κ x → SRec)} {W W' : Set Z} {R : ∀ κ x, ResetLoc (Y κ x)} {g : SRec → SRec}

/-- Input cuts of the reset at `y`. -/
def resetIn {Y : Type} [DecidableEq Y] (R : ResetLoc Y) (p : (Y → Finset ℝ) × (ℝ → Y → SRec)) (y : Y) : Finset ℝ :=
  (R.Nb y).biUnion p.1

/-- Cuts of the reset at `y`. -/
def resetOut {Y : Type} [DecidableEq Y] (R : ResetLoc Y) {Ω : Type} (g : SRec → SRec) (ω : Ω)
    (p : (Y → Finset ℝ) × (ℝ → Y → SRec)) (y : Y) : Finset ℝ := ancCuts (R.layer Ω g) ω p.1 p.2 y

variable [∀ κ, NeBot (l κ)]

/-- **A stored reset keeps the form of the state.** -/
theorem reset_step (h𝓔 : Energies u v 𝓔) (hR : ∀ κ ∈ C, ∀ᶠ x in l κ, ResetLocOK (R κ x))
    (hg : ∀ r : ℝ → X → SRec, RecOn l C r → RecOn l C fun κ x => g (r κ x)) (hp : StateOn l C u v 𝓔 W f p) (hW : W' ⊆ W)
    (hin : ∀ z ∈ W', CutsBand l C u v 𝓔 fun κ x => resetIn (R κ x) (p κ x) (f κ x z))
    (hcut : ∀ z ∈ W', ∀ e ∈ 𝓔, e ∈ Ioo u v →
      CutsBand l (OwnMid l C u v (fun κ x => resetIn (R κ x) (p κ x) (f κ x z)) e) u v 𝓔 fun κ x =>
        (R κ x).sub (f κ x z) (fun y => g ((p κ x).2 e y)) (cellOf (resetIn (R κ x) (p κ x) (f κ x z)) e))
    (hval : ∀ z ∈ W', ∀ e ∈ 𝓔, e ∈ Ioo u v →
      TameOn l (OwnMid l C u v (fun κ x => resetOut (R κ x) g (ω κ x) (p κ x) (f κ x z)) e) fun κ x =>
        (R κ x).val (f κ x z) (fun y => g ((p κ x).2 e y)) e) :
    StateOn l C u v 𝓔 W' f fun κ x => stepPair ((R κ x).layer (Ω κ x) g) u v (ω κ x) (p κ x) := by
  have hout : ∀ z ∈ W', CutsBand l C u v 𝓔 fun κ x => resetOut (R κ x) g (ω κ x) (p κ x) (f κ x z) := fun z hz => by
    refine CutsBand.anc h𝓔 (L := fun κ x => (R κ x).layer (Ω κ x) g) (S := fun κ x => (p κ x).1) (r := fun κ x => (p κ x).2)
      (c := fun κ x => f κ x z) (fun κ hκ => ?_) (hin z hz) (hcut z hz)
    filter_upwards [hR κ hκ, hp.const κ hκ] with x h1 h2
    exact ⟨h1.reads _ g, h2⟩
  refine ⟨fun z hz => (hout z hz).congr fun κ _ => Eventually.of_forall fun x => ?_, fun z hz e he h' => ?_, fun κ hκ => ?_⟩
  · exact (Finset.singleton_biUnion (t := ancCuts ((R κ x).layer (Ω κ x) g) (ω κ x) (p κ x).1 (p κ x).2)).symm
  · let d : ℝ → X → ℝ := fun κ x => mid u v (bandF u v (resetOut (R κ x) g (ω κ x) (p κ x) (f κ x z))) e
    have hd : StableIn l C (𝓔 ∩ Ioo u v) d := CutsBand.rep h𝓔 (hout z hz) h'
    have h1 : TameOn l C fun κ x => (R κ x).val (f κ x z) (fun y => g ((p κ x).2 e y)) (d κ x) := by
      refine hd.bindTame (h𝓔.cnt.mono inter_subset_left)
        (G := fun m κ x => (R κ x).val (f κ x z) (fun y => g ((p κ x).2 e y)) m) fun m hm => ?_
      have hsame : ∀ κ x, d κ x = m → Replay.sameCell (resetOut (R κ x) g (ω κ x) (p κ x) (f κ x z)) m e := fun κ x hx => by
        obtain ⟨h8, -, h9⟩ := mid_cell (F := bandF u v (resetOut (R κ x) g (ω κ x) (p κ x) (f κ x z))) h'.1 h'.2.le
        exact sameCell_symm' (hx ▸ (sameCell_band h' h8).1 h9)
      have hsub : {κ ∈ C | ∀ᶠ x in l κ, d κ x = m} ⊆
          OwnMid l C u v (fun κ x => resetOut (R κ x) g (ω κ x) (p κ x) (f κ x z)) m := by
        intro κ hκ
        refine ⟨hκ.1, hκ.2.mono fun x hx => ?_⟩
        have h2 := (sameCell_band (S := resetOut (R κ x) g (ω κ x) (p κ x) (f κ x z)) hm.2 h').2 (hsame κ x hx)
        exact (mid_same (u := u) (v := v) h2).trans hx
      refine ((hval z hz m hm.1 hm.2).mono hsub).congr fun κ hκ => ?_
      · filter_upwards [hR κ hκ.1, hp.const κ hκ.1, hκ.2] with x h3 h4 h5
        have h6 := ((sameCell_ancCuts (h3.reads (Ω κ x) g) h4 (f κ x z) m e).1 (hsame κ x h5)).1
        exact congrFun (h3.val (f κ x z) _ _ fun y hy => congrArg g (h4 y m e (sameCell_biUnion.1 h6 y hy))) m
    refine (recOn_putR (hg _ (hp.recs z (hW hz) e he h')) h1).congr fun κ _ => Eventually.of_forall fun x => ?_
    have h2 : ancRep ((R κ x).layer (Ω κ x) g) u v (ω κ x) (p κ x).1 (p κ x).2 e (f κ x z) = d κ x := ancRep_eq_mid h'
    rw [← h2]
    rfl
  · filter_upwards [hR κ hκ, hp.const κ hκ] with x h1 h2
    exact nodeConst_step (h1.reads _ g) h2

omit [∀ κ, NeBot (l κ)] [∀ κ x, DecidableEq (Y κ x)] in
/-- **The input cuts over a neighbourhood** whose shape `N` depends on a number which is eventually constant. -/
theorem cutsBand_ball [∀ κ x, DecidableEq (Y κ x)] {S : ∀ κ x, Y κ x → Finset ℝ} {nb : ∀ κ x, Finset (Y κ x)} {ρ : ℝ → X → ℕ}
    (hρ : StableOn l C ρ) (h : ∀ r : ℕ, ∃ N : Finset Z, (∀ κ ∈ C, ∀ᶠ x in l κ, ρ κ x = r → nb κ x = N.image (f κ x)) ∧
      ∀ z ∈ N, CutsBand l C u v 𝓔 fun κ x => S κ x (f κ x z)) : CutsBand l C u v 𝓔 fun κ x => (nb κ x).biUnion (S κ x) := by
  have hρ' : StableIn l C univ ρ := let ⟨B, hB, h⟩ := hρ; ⟨B, hB, fun κ hκ hn => let ⟨s, hs⟩ := h κ hκ hn; ⟨s, mem_univ _, hs⟩⟩
  refine hρ'.bind countable_univ (G := fun _ κ x => bandF u v ((nb κ x).biUnion (S κ x))) fun r _ => ?_
  obtain ⟨N, h1, h2⟩ := h r
  exact CutsBand.window (N := N) (f := f) (fun κ hκ => by filter_upwards [hκ.2, h1 κ hκ.1] with x h3 h4 using h4 h3)
    fun z hz => (h2 z hz).mono fun _ hκ => hκ.1

end

end Anderson3D.PrefixReset
