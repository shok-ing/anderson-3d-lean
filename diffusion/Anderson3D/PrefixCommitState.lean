import Anderson3D.PrefixCommitTile
import Anderson3D.PrefixCommitColour

/-!
# The state between layers along the limit, and one colour of a sweep

`StateOn l C u v 𝓔 W f p` : at the positions `W` (chart `f`), the cuts in the band are stable and lie in the countable set `𝓔`, and the
records at every energy of `𝓔` in the band have the form `RecOn`; records are constant on cells.

* `RecOn` for an energy outside `𝓔` follows from constancy on cells (`StateOn.record`), off a countable set of factors which does not
  depend on the energy (`StateOn.exc`);
* `tile_step` : cuts and records written by one tile;
* `colour_step` : one colour.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.PrefixTree Anderson3D.PrefixLim
open AndersonTools

noncomputable section

variable {X Z : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {u v : ℝ} {𝓔 : Set ℝ}

/-- **The state between layers.** -/
structure StateOn {Y : ℝ → X → Type} (l : ℝ → Filter X) (C : Set ℝ) (u v : ℝ) (𝓔 : Set ℝ) (W : Set Z) (f : ∀ κ x, Z → Y κ x)
    (p : ∀ κ x, (Y κ x → Finset ℝ) × (ℝ → Y κ x → SRec)) : Prop where
  cuts : ∀ z ∈ W, CutsBand l C u v 𝓔 fun κ x => (p κ x).1 (f κ x z)
  recs : ∀ z ∈ W, ∀ e ∈ 𝓔, e ∈ Ioo u v → RecOn l C fun κ x => (p κ x).2 e (f κ x z)
  const : ∀ κ ∈ C, ∀ᶠ x in l κ, NodeConst (p κ x).1 (p κ x).2

section State

variable {Y : ℝ → X → Type} {W W' : Set Z} {f : ∀ κ x, Z → Y κ x} {p : ∀ κ x, (Y κ x → Finset ℝ) × (ℝ → Y κ x → SRec)}

lemma StateOn.mono (h : StateOn l C u v 𝓔 W f p) (hC : C' ⊆ C) (hW : W' ⊆ W) : StateOn l C' u v 𝓔 W' f p :=
  ⟨fun z hz => (h.cuts z (hW hz)).mono hC, fun z hz e he h' => (h.recs z (hW hz) e he h').mono hC, fun κ hκ => h.const κ (hC hκ)⟩

/-- The records at any energy of the band are those at a stable energy of `𝓔`. -/
theorem StateOn.record (h : StateOn l C u v 𝓔 W f p) (h𝓔 : Energies u v 𝓔) {z : Z} (hz : z ∈ W) {E : ℝ} (hE : E ∈ Ioo u v) :
    RecOn l C fun κ x => (p κ x).2 E (f κ x z) := by
  refine (recOn_bind (CutsBand.rep h𝓔 (h.cuts z hz) hE) (h𝓔.cnt.mono inter_subset_left) (G := fun e κ x => (p κ x).2 e (f κ x z))
    fun e he => (h.recs z hz e he.1 he.2).mono fun _ hκ => hκ.1).congr fun κ hκ => (h.const κ hκ).mono fun x hx => ?_
  obtain ⟨h1, -, h2⟩ := mid_cell (F := bandF u v ((p κ x).1 (f κ x z))) hE.1 hE.2.le
  exact (hx _ _ _ ((sameCell_band hE h1).1 h2)).symm

/-- One exceptional set of factors for all energies: off it, the cuts and the records at `𝓔` have a fixed form. -/
theorem StateOn.exc (h : StateOn l C u v 𝓔 W f p) (h𝓔 : Energies u v 𝓔) {z : Z} (hz : z ∈ W) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ κ ∈ C, κ ∉ B → ∀ E ∈ Ioo u v, ∃ e ∈ 𝓔 ∩ Ioo u v,
      ∀ᶠ x in l κ, (p κ x).2 E (f κ x z) = (p κ x).2 e (f κ x z) := by
  obtain ⟨B, hB, h1⟩ := h.cuts z hz
  refine ⟨B, hB, fun κ hκ hn E hE => ?_⟩
  obtain ⟨F, hF, h2⟩ := h1 κ hκ hn
  refine ⟨mid u v F E, ⟨mid_mem h𝓔.left h𝓔.right h𝓔.half hF E, (mid_cell hE.1 hE.2.le).1⟩, ?_⟩
  filter_upwards [h2, h.const κ hκ] with x h3 hx
  obtain ⟨h4, -, h5⟩ := mid_cell (F := F) hE.1 hE.2.le
  refine hx _ _ _ ((sameCell_band hE h4).1 ?_)
  rw [h3]; exact h5

end State

/-! ## One tile -/

section Tile

variable {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)} {Ω : ℝ → X → Type} {s : ℝ → X → ℕ}
  {sch : ∀ κ x, SweepSchedule (P κ x) (H κ x) (Ω κ x) (s κ x)} {D : ∀ κ x, SweepLoc (sch κ x)} {ω : ∀ κ x, Ω κ x}
  {f : ∀ κ x, Z → Torus3D (H κ x).L} {W : Set Z}

/-- Input cuts of the anchor of tile `k`. -/
def inCuts {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (k : Fin sch.nT) (p : Pr H) :
    Finset ℝ := (D.B k).biUnion p.1

/-- Cuts of the anchor of tile `k`. -/
def outCuts {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (k : Fin sch.nT) (ω : Ω)
    (p : Pr H) : Finset ℝ := ancCuts (tileLayer D k) ω p.1 p.2 (D.anc k)

/-- **What the study of one tile must give** at the entering state `p`: at every energy `e ∈ 𝓔` of the band, on the factors where `e` is
the midpoint of its cell, the cuts added by the tile are stable, and the trials have the output form `TrialOn` at the positions `N`. -/
structure TileLaw (l : ℝ → Filter X) (C : Set ℝ) (u v : ℝ) (𝓔 : Set ℝ) (D : ∀ κ x, SweepLoc (sch κ x)) (k : ∀ κ x, Fin (sch κ x).nT)
    (ω : ∀ κ x, Ω κ x) (f : ∀ κ x, Z → Torus3D (H κ x).L) (N : Finset Z) (p : ∀ κ x, Pr (H κ x)) : Prop where
  cuts : ∀ e ∈ 𝓔, e ∈ Ioo u v → CutsBand l (OwnMid l C u v (fun κ x => inCuts (D κ x) (k κ x) (p κ x)) e) u v 𝓔
    fun κ x => (D κ x).tsub (k κ x) ((p κ x).2 e) (cellOf (inCuts (D κ x) (k κ x) (p κ x)) e)
  trial : ∀ e ∈ 𝓔, e ∈ Ioo u v → TrialOn sch (fun κ x => (D κ x).sg) k (fun κ x => (D κ x).B (k κ x)) e (fun κ x => (p κ x).2 e) ω l
    (OwnMid l C u v (fun κ x => outCuts (D κ x) (k κ x) (ω κ x) (p κ x)) e) N f

/-- The guard flags at the positions `N` are stable. -/
def GuardLaw (l : ℝ → Filter X) (C : Set ℝ) (u v : ℝ) (𝓔 : Set ℝ) (D : ∀ κ x, SweepLoc (sch κ x)) (k : ∀ κ x, Fin (sch κ x).nT)
    (f : ∀ κ x, Z → Torus3D (H κ x).L) (N : Finset Z) (p : ∀ κ x, Pr (H κ x)) : Prop :=
  ∀ z ∈ N, ∀ e ∈ 𝓔, e ∈ Ioo u v → StableOn l C fun κ x => decide (f κ x z ∈ ((sch κ x).cfg (k κ x)).preconvSet
      (locState ((D κ x).B (k κ x)) (s κ x) ((H κ x).clock (s κ x)) ((H κ x).clock 0) e fun i => ((p κ x).2 e i).site))

variable [∀ κ, NeBot (l κ)]

/-- **One tile.** The box is the image of the fixed set `M`. -/
theorem tile_step (h𝓔 : Energies u v 𝓔) (hD : ∀ κ ∈ C, ∀ᶠ x in l κ, SweepLocOK (D κ x)) {k : ∀ κ x, Fin (sch κ x).nT}
    {p : ∀ κ x, Pr (H κ x)} (hp : StateOn l C u v 𝓔 W f p) {M N : Finset Z} (hM : (M : Set Z) ⊆ W) (hNM : N ⊆ M)
    (hbox : ∀ κ ∈ C, ∀ᶠ x in l κ, (D κ x).B (k κ x) = M.image (f κ x)) (hT : TileLaw l C u v 𝓔 D k ω f N p)
    (hg : GuardLaw l C u v 𝓔 D k f N p) {z : Z} (hz : z ∈ N) (hQ : ∀ κ ∈ C, ∀ᶠ x in l κ, f κ x z ∈ ((sch κ x).cfg (k κ x)).Q_test) :
    CutsBand l C u v 𝓔 (fun κ x => (stepPair (tileLayer (D κ x) (k κ x)) u v (ω κ x) (p κ x)).1 (f κ x z)) ∧
    ∀ e ∈ 𝓔, e ∈ Ioo u v → RecOn l C fun κ x =>
      (stepPair (tileLayer (D κ x) (k κ x)) u v (ω κ x) (p κ x)).2 e (f κ x z) := by
  have hin : ∀ κ x, ((tileLayer (D κ x) (k κ x)).nb ((D κ x).anc (k κ x))).biUnion (p κ x).1 = inCuts (D κ x) (k κ x) (p κ x) :=
    fun κ x => by rw [nb_anc]; rfl
  have hcut : CutsBand l C u v 𝓔 fun κ x => outCuts (D κ x) (k κ x) (ω κ x) (p κ x) := by
    refine CutsBand.anc h𝓔 (L := fun κ x => tileLayer (D κ x) (k κ x)) (S := fun κ x => (p κ x).1) (r := fun κ x => (p κ x).2)
      (c := fun κ x => (D κ x).anc (k κ x)) (fun κ hκ => ?_) ?_ fun e he h' => ?_
    · filter_upwards [hD κ hκ, hp.const κ hκ] with x h1 h2
      exact ⟨tileLayer_reads h1 _, h2⟩
    · exact CutsBand.window (N := M) (f := f) (fun κ hκ => (hbox κ hκ).mono fun x hx => by rw [nb_anc, hx])
        fun z hz => hp.cuts z (hM hz)
    · simp only [hin, sub_anc]
      exact hT.cuts e he h'
  constructor
  · refine hcut.congr fun κ hκ => ?_
    filter_upwards [hD κ hκ, hQ κ hκ] with x h1 h2
    exact (stepPair_tile u v (ω κ x) h1 (p κ x) (k κ x) h2 0).1.symm
  · intro e he h'
    -- the representative energy
    let d : ℝ → X → ℝ := fun κ x => mid u v (bandF u v (outCuts (D κ x) (k κ x) (ω κ x) (p κ x))) e
    have hd : StableIn l C (𝓔 ∩ Ioo u v) d := CutsBand.rep h𝓔 hcut h'
    refine (recOn_bind hd (h𝓔.cnt.mono inter_subset_left) (G := fun m κ x =>
      tileOut (sch κ x) (D κ x).sg (k κ x) ((D κ x).B (k κ x)) m ((p κ x).2 e) (ω κ x)
        (tileDec (sch κ x) (D κ x).sg (k κ x) ((D κ x).B (k κ x)) m ((p κ x).2 e) (ω κ x)) (f κ x z)) fun m hm => ?_).congr
      fun κ hκ => ?_
    · have hown : ∀ κ ∈ {κ ∈ C | ∀ᶠ x in l κ, d κ x = m},
          κ ∈ OwnMid l C u v (fun κ x => outCuts (D κ x) (k κ x) (ω κ x) (p κ x)) m := fun κ hκ => by
        refine ⟨hκ.1, hκ.2.mono fun x hx => ?_⟩
        have h1 := (mid_cell (F := bandF u v (outCuts (D κ x) (k κ x) (ω κ x) (p κ x))) h'.1 h'.2.le).2.2
        rw [← mid_same (u := u) (v := v) (hx ▸ h1 : Replay.sameCell _ e m)]
        exact hx
      have hC : {κ ∈ C | ∀ᶠ x in l κ, d κ x = m} ⊆ C := fun _ hκ => hκ.1
      have h1 : TrialOn sch (fun κ x => (D κ x).sg) k (fun κ x => (D κ x).B (k κ x)) m (fun κ x => (p κ x).2 m) ω l _ N f :=
        hT.trial m hm.1 hm.2
      have h2 := recOn_tileOut h1 hz (fun κ hκ => hQ κ hκ.1) ((hp.recs z (hM (hNM hz)) m hm.1 hm.2).mono fun _ hκ => hκ.1)
        ((hg z hz m hm.1 hm.2).mono fun _ hκ => hκ.1)
      refine (h2.mono hown).congr fun κ hκ => ?_
      filter_upwards [hD κ hκ.1, hp.const κ hκ.1, hκ.2, hQ κ hκ.1] with x h3 h4 h5 h6
      have h7 : Replay.sameCell (outCuts (D κ x) (k κ x) (ω κ x) (p κ x)) m e := by
        obtain ⟨h8, -, h9⟩ := mid_cell (F := bandF u v (outCuts (D κ x) (k κ x) (ω κ x) (p κ x))) h'.1 h'.2.le
        have h10 := (sameCell_band h' h8).1 h9
        exact sameCell_symm' (h5 ▸ h10)
      have h8 : ∀ i ∈ (D κ x).B (k κ x), (p κ x).2 m i = (p κ x).2 e i := fun i hi => by
        have h9 := ((sameCell_ancCuts (tileLayer_reads h3 (k κ x)) h4 ((D κ x).anc (k κ x)) m e).1 h7).1
        rw [nb_anc] at h9
        exact h4 i m e (sameCell_biUnion.1 h9 i hi)
      rw [tileDec_congr (sch κ x) (D κ x).sg (k κ x) _ m h8,
        tileOut_congr (sch κ x) (D κ x).sg (k κ x) m h8 _ _ ((h3.box (k κ x)).test h6)]
    · filter_upwards [hD κ hκ, hQ κ hκ] with x h1 h2
      have h3 := (stepPair_tile u v (ω κ x) h1 (p κ x) (k κ x) h2 e).2
      rw [ancRep_eq_mid h'] at h3
      exact h3.symm

/-! ## One colour -/

variable {nc : ℕ} {col : ∀ κ x, Fin (sch κ x).nT → Fin nc}

/-- **One colour.** Every position of `W'` lies either in the tested region of a tile of this colour which has a `TileLaw`, or in no
tested region of this colour. -/
theorem colour_step (h𝓔 : Energies u v 𝓔) (hD : ∀ κ ∈ C, ∀ᶠ x in l κ, ColourOK (D κ x) (col κ x)) {a : Fin nc}
    {p : ∀ κ x, Pr (H κ x)} (hp : StateOn l C u v 𝓔 W f p) {W' : Set Z}
    (hcase : ∀ z ∈ W', (z ∈ W ∧ ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ k, col κ x k = a → f κ x z ∉ ((sch κ x).cfg k).Q_test) ∨
      ∃ (k : ∀ κ x, Fin (sch κ x).nT) (M N : Finset Z), z ∈ N ∧ N ⊆ M ∧ (M : Set Z) ⊆ W ∧ TileLaw l C u v 𝓔 D k ω f N p ∧
        GuardLaw l C u v 𝓔 D k f N p ∧ ∀ κ ∈ C, ∀ᶠ x in l κ, col κ x (k κ x) = a ∧ (D κ x).B (k κ x) = M.image (f κ x) ∧
          f κ x z ∈ ((sch κ x).cfg (k κ x)).Q_test) :
    StateOn l C u v 𝓔 W' f fun κ x => colStep (D κ x) u v (ω κ x) (col κ x) a (p κ x) := by
  have key : ∀ z ∈ W', CutsBand l C u v 𝓔 (fun κ x => (colStep (D κ x) u v (ω κ x) (col κ x) a (p κ x)).1 (f κ x z)) ∧
      ∀ e ∈ 𝓔, e ∈ Ioo u v → RecOn l C fun κ x => (colStep (D κ x) u v (ω κ x) (col κ x) a (p κ x)).2 e (f κ x z) := by
    intro z hz
    rcases hcase z hz with ⟨hzW, h1⟩ | ⟨k, M, N, hzN, hNM, hM, hT, hg, h1⟩
    · have h2 : ∀ κ ∈ C, ∀ᶠ x in l κ, pairEv (colStep (D κ x) u v (ω κ x) (col κ x) a (p κ x)) (f κ x z) = pairEv (p κ x) (f κ x z) :=
        fun κ hκ => by
          filter_upwards [hD κ hκ, h1 κ hκ] with x h3 h4
          exact colStep_out u v (ω κ x) h3 (p κ x) h4
      exact ⟨(hp.cuts z hzW).congr fun κ hκ => (h2 κ hκ).mono fun x hx => (congrArg Prod.fst hx).symm,
        fun e he h' => (hp.recs z hzW e he h').congr fun κ hκ => (h2 κ hκ).mono fun x hx => (congrFun (congrArg Prod.snd hx) e).symm⟩
    · have h2 : ∀ κ ∈ C, ∀ᶠ x in l κ, pairEv (stepPair (tileLayer (D κ x) (k κ x)) u v (ω κ x) (p κ x)) (f κ x z) =
          pairEv (colStep (D κ x) u v (ω κ x) (col κ x) a (p κ x)) (f κ x z) := fun κ hκ => by
        filter_upwards [hD κ hκ, h1 κ hκ] with x h3 h4
        rw [← h4.1]
        exact (colStep_in u v (ω κ x) h3 (p κ x) (k κ x) h4.2.2).symm
      obtain ⟨h3, h4⟩ := tile_step h𝓔 (fun κ hκ => (hD κ hκ).mono fun x hx => hx.loc) hp hM hNM
        (fun κ hκ => (h1 κ hκ).mono fun x hx => hx.2.1) hT hg hzN fun κ hκ => (h1 κ hκ).mono fun x hx => hx.2.2
      exact ⟨h3.congr fun κ hκ => (h2 κ hκ).mono fun x hx => congrArg Prod.fst hx,
        fun e he h' => (h4 e he h').congr fun κ hκ => (h2 κ hκ).mono fun x hx => congrFun (congrArg Prod.snd hx) e⟩
  refine ⟨fun z hz => (key z hz).1, fun z hz => (key z hz).2, fun κ hκ => ?_⟩
  filter_upwards [hD κ hκ, hp.const κ hκ] with x h1 h2
  unfold colStep
  generalize ((List.finRange (sch κ x).nT).filter fun k => col κ x k = a) = ks
  revert h2
  generalize p κ x = q
  induction ks generalizing q with
  | nil => exact fun h => h
  | cons k ks ih => exact fun h => ih _ (nodeConst_step (tileLayer_reads h1.loc k) h)

end Tile

end

end Anderson3D.PrefixCommit
