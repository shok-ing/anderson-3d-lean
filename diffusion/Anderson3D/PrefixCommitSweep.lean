import Anderson3D.PrefixCommitCfg
import Anderson3D.PrefixCommitState
import Anderson3D.PrefixCouplingRun

/-!
# The state after a sweep of the concrete schedule, along the limit

Induction over the colours. `Far M` are the positions with all coordinates `≥ M`; each colour costs the fixed margin `c.margin`.

* `colourOK_sched` : boxes of one colour are disjoint;
* `guardLaw_sched` : the guard flags are stable;
* `SweepLaw` : what the study of the single tiles must give: cuts and trials of every tile at the state before its colour, from the form
  of this state on the box of the tile;
* `sweep_state` : the state after the sweep has the form `StateOn`.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.PrefixTree Anderson3D.PrefixLim
open AndersonTools

noncomputable section

/-- Positions with all coordinates `≥ M`. -/
def Far (M : ℕ) : Set (Fin 3 → ℤ) := {z | ∀ a, (M : ℤ) ≤ z a}

lemma far_anti {M M' : ℕ} (h : M ≤ M') : Far M' ⊆ Far M := fun z hz a => by have := hz a; omega

/-- Positions near a far position are far. -/
lemma far_of_dZ {M r : ℕ} {z w : Fin 3 → ℤ} (hz : z ∈ Far (M + r)) (h : dZ z w ≤ r) : w ∈ Far M := fun a => by
  have h1 := hz a
  have h2 := dZ_le.1 h a
  push_cast at h1; omega

/-- Positions of the box of the tile at `w` and their neighbours. -/
def nbox (c : ShapeConst) (w : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) := enlZ (tileZ c.b w) (c.box + 1)

lemma enlZ_mono (A : Finset (Fin 3 → ℤ)) {r r' : ℕ} (h : r ≤ r') : enlZ A r ⊆ enlZ A r' := fun _ hz =>
  let ⟨u, hu, h1⟩ := mem_enlZ.1 hz; mem_enlZ.2 ⟨u, hu, h1.trans h⟩

lemma box_sub_nbox (c : ShapeConst) (w : Fin 3 → ℤ) : enlZ (tileZ c.b w) c.box ⊆ nbox c w := enlZ_mono _ (Nat.le_succ _)

/-- Margin lost in one colour. -/
def ShapeConst.margin (c : ShapeConst) : ℕ := c.test + (c.b + (c.box + 1))


/-- Unused colours change nothing. -/
lemma colourOrder_castLE {n c c' : ℕ} (h : c ≤ c') (col : Fin n → Fin c) :
    colourOrder (fun k => Fin.castLE h (col k)) = colourOrder col := by
  have key : ∀ (m : ℕ) (g : Fin n → Fin m), colourOrder g =
      (List.range m).flatMap fun a => (List.finRange n).filter fun k => (g k).val = a := fun m g => by
    unfold colourOrder
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    simp only [Fin.ext_iff]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [key, key, List.range_add, List.flatMap_append, List.flatMap_map]
  have h1 : (List.range d).flatMap (fun a => (List.finRange n).filter fun k => (Fin.castLE h (col k)).val = c + a) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro a _
    rw [List.filter_eq_nil_iff]
    intro k _
    have := (col k).isLt
    simp only [Fin.val_castLE, decide_eq_true_eq]
    omega
  rw [h1, List.append_nil]
  rfl

/-- Boxes of one colour are disjoint and anchors are tested sites. -/
theorem colourOK_sched {P : ScaleParams} {H : HorizonConfig P} {I : SchedInp P H} (A : ℝ) (s : Fin H.m) (ht : H.clock s.val ≤ schedTstar I.B)
    {tsub : Fin (I.grid s).nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ}
    (hs : ∀ k r r', (∀ y ∈ schedBox I s k, r y = r' y) → tsub k r = tsub k r') :
    ColourOK (schedLoc (privFam I) A s tsub) (I.grid s).colour where
  loc := schedLocOK (privFam I) A s hs
  anc := fun k => (I.cfg s k false).hslots_sub_test (anchor_mem_tile I s k false)
  order := colourOrder_castLE I.hNc (I.grid s).colour
  disj := fun _ _ hne hc => schedBox_disjoint I s ht hne (congrArg (Fin.castLE I.hNc) hc)

section Family

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {u v : ℝ} {𝓔 : Set ℝ} {P : ℝ → X → ScaleParams}
  {H : ∀ κ x, HorizonConfig (P κ x)}
  {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} {A : ℝ → X → ℝ}
  {tsub : ∀ κ x, Fin ((I κ x).grid (s κ x)).nT → (Torus3D (H κ x).L → SRec) → Set ℝ → Finset ℝ}
  {ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))} {p : ∀ κ x, Pr (H κ x)}

/-- The chart of the stage for the family. -/
abbrev chartF (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m) : ∀ κ x, (Fin 3 → ℤ) → Torus3D (H κ x).L :=
  fun κ x => chartOf (I κ x) (s κ x)

/-- **The guard flags of a tile are stable.** -/
theorem guardLaw_sched (hS : StageShape l C I s c) {w : Fin 3 → ℤ} (hw : ∀ a, 0 ≤ w a)
    (hp : StateOn l C u v 𝓔 (enlZ (tileZ c.b w) c.box : Set (Fin 3 → ℤ)) (chartF I s) p) :
    GuardLaw l C u v 𝓔 (fun κ x => schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)) (fun κ x => tileK (I κ x) (s κ x) w)
      (chartF I s) (enlZ (tileZ c.b w) c.test) p := by
  intro z hz e he h'
  have hG : ∀ v ∈ enlZ {z} (10 * c.Bc * c.R0), v ∈ enlZ (tileZ c.b w) c.box := fun v hv => by
    obtain ⟨z', hz', h1⟩ := mem_enlZ.1 hv
    obtain rfl := Finset.mem_singleton.1 hz'
    obtain ⟨u', hu', h2⟩ := mem_enlZ.1 hz
    refine mem_enlZ.2 ⟨u', hu', (dZ_triangle h2 h1).trans ?_⟩
    have h3 : 10 * c.Bc * c.R0 ≤ 10 * c.casc := by
      unfold ShapeConst.casc
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    unfold ShapeConst.box; omega
  have hzz : z ∈ enlZ {z} (10 * c.Bc * c.R0) := mem_enlZ.2 ⟨z, Finset.mem_singleton_self z, by rw [dZ_self]; exact Nat.zero_le _⟩
  have hsh := fun κ (hκ : κ ∈ C) => hS.tile hw (enlZ (tileZ c.b w) c.box) hκ
  refine stableOn_preconv (T := fun κ x => (I κ x).cfg (s κ x) (tileK (I κ x) (s κ x) w) false) (f := chartF I s)
    (r := fun κ x => (p κ x).2 e) (G := enlZ {z} (10 * c.Bc * c.R0)) hzz (stableOn_const false) ?_ (fun κ hκ => ?_) (fun κ hκ => ?_)
    fun v hv => hp.recs v (hG v hv) e he h'
  · refine (stableOn_const (decide (z ∈ tileZ c.b w))).congr fun κ hκ => (hsh κ hκ).mono fun x hx => decide_eq_decide.2 ?_
    rw [(hx false).tile, Finset.mem_image]
    constructor
    · exact fun h => ⟨z, h, rfl⟩
    · rintro ⟨z', h1, h2⟩
      have h3 : z' = z := (hx false).inj (mem_enlZ.2 ⟨z', h1, by rw [dZ_self]; exact Nat.zero_le _⟩) (hG z hzz) h2
      exact h3 ▸ h1
  · filter_upwards [hsh κ hκ] with x hx y
    rw [(hx false).cap, (hx false).R0]
    refine (linf_chart_iff _ 0 z _ y).trans (exists_congr fun v => and_congr_left fun _ => ?_)
    rw [mem_enlZ]
    simp only [Finset.mem_singleton, exists_eq_left]
  · filter_upwards [hsh κ hκ] with x hx v hv
    change _ ∈ schedBox (I κ x) (s κ x) _
    rw [(hx false).box]
    exact Finset.mem_image_of_mem _ (hG v hv)

/-- **What the study of the single tiles must give**, for the sweep which starts in the state `p`: for every tile, at the state before its
colour, from the form of this state on the box and its neighbours, if these have coordinates `≥ 0`. -/
def SweepLaw (l : ℝ → Filter X) (C : Set ℝ) (u v : ℝ) (𝓔 : Set ℝ) (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m)
    (c : ShapeConst) (A : ℝ → X → ℝ)
    (tsub : ∀ κ x, Fin ((I κ x).grid (s κ x)).nT → (Torus3D (H κ x).L → SRec) → Set ℝ → Finset ℝ)
    (ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))) (p : ∀ κ x, Pr (H κ x)) : Prop :=
  ∀ w : Fin 3 → ℤ, (∀ a, 0 ≤ w a) → (∀ z ∈ nbox c w, ∀ a, 0 ≤ z a) →
    let D := fun κ x => schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)
    let q := fun κ x => colPre (D κ x) u v (ω κ x) ((I κ x).grid (s κ x)).colour (p κ x) (colZ c.b w).val
    StateOn l C u v 𝓔 (nbox c w : Set (Fin 3 → ℤ)) (chartF I s) q →
      TileLaw l C u v 𝓔 D (fun κ x => tileK (I κ x) (s κ x) w) ω (chartF I s) (enlZ (tileZ c.b w) c.test) q

variable [∀ κ, NeBot (l κ)]

/-- **Before each colour.** -/
theorem colPre_state (h𝓔 : Energies u v 𝓔) (hS : StageShape l C I s c)
    (hsub : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ k r r', (∀ y ∈ schedBox (I κ x) (s κ x) k, r y = r' y) → tsub κ x k r = tsub κ x k r') {M : ℕ}
    (hp : StateOn l C u v 𝓔 (Far M) (chartF I s) p) (hlaw : SweepLaw l C u v 𝓔 I s c A tsub ω p) (j : ℕ) (hj : j ≤ schedNc) :
    StateOn l C u v 𝓔 (Far (M + j * c.margin)) (chartF I s) fun κ x =>
      colPre (schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)) u v (ω κ x) ((I κ x).grid (s κ x)).colour (p κ x) j := by
  induction j with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; exact hp
  | succ j ih =>
    have ih := ih (by omega)
    have hj' : j < schedNc := by omega
    have hsucc : ∀ κ x, colPre (schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)) u v (ω κ x) ((I κ x).grid (s κ x)).colour (p κ x)
        (j + 1) = colStep (schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)) u v (ω κ x) ((I κ x).grid (s κ x)).colour ⟨j, hj'⟩
        (colPre (schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)) u v (ω κ x) ((I κ x).grid (s κ x)).colour (p κ x) j) :=
      fun κ x => colPre_succ _ u v _ _ _ hj'
    simp only [hsucc]
    have hOK : ∀ κ ∈ C, ∀ᶠ x in l κ, ColourOK (schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)) ((I κ x).grid (s κ x)).colour :=
      fun κ hκ => by
        filter_upwards [hS.small κ hκ, hsub κ hκ] with x h1 h2
        exact colourOK_sched (A κ x) (s κ x) h1 h2
    refine colour_step h𝓔 hOK ih fun z hz => ?_
    have hz' : z ∈ Far ((M + j * c.margin) + c.margin) := by
      have h1 : M + (j + 1) * c.margin = (M + j * c.margin) + c.margin := by ring
      rwa [h1] at hz
    by_cases hex : ∃ w, dZ z w ≤ c.test ∧ (colZ c.b w).val = j
    · right
      obtain ⟨w, hzw, hcol⟩ := hex
      have hw : ∀ a, 0 ≤ w a := fun a => by
        have h1 : w ∈ Far (M + j * c.margin) := far_of_dZ hz' (hzw.trans (Nat.le_add_right _ _))
        have := h1 a; omega
      have hNW : (nbox c w : Set (Fin 3 → ℤ)) ⊆ Far (M + j * c.margin) := fun y hy =>
        far_of_dZ hz' (dZ_triangle hzw (dZ_of_mem_enlZ hS.hb hy))
      have hMW : (enlZ (tileZ c.b w) c.box : Set (Fin 3 → ℤ)) ⊆ Far (M + j * c.margin) := fun y hy => hNW (box_sub_nbox c w hy)
      have hq := ih.mono subset_rfl hMW
      have h0 : ∀ y ∈ nbox c w, ∀ a, 0 ≤ y a := fun y hy a => by have := hNW hy a; omega
      have hzN : z ∈ enlZ (tileZ c.b w) c.test := mem_enlZ.2 ⟨w, self_mem_tileZ hS.hb w, by rwa [dZ_comm]⟩
      subst hcol
      refine ⟨fun κ x => tileK (I κ x) (s κ x) w, enlZ (tileZ c.b w) c.box, enlZ (tileZ c.b w) c.test, hzN, fun y hy => ?_, hMW,
        hlaw w hw h0 (ih.mono subset_rfl hNW), guardLaw_sched hS hw hq, fun κ hκ => ?_⟩
      · obtain ⟨u', hu', h1⟩ := mem_enlZ.1 hy
        exact mem_enlZ.2 ⟨u', hu', h1.trans (Nat.le_add_right _ _)⟩
      · filter_upwards [hS.tile hw ∅ hκ] with x hx
        refine ⟨(hx false).colour, (hx false).box, ?_⟩
        change _ ∈ ((I κ x).cfg (s κ x) (tileK (I κ x) (s κ x) w) false).Q_test
        rw [(hx false).test]
        exact Finset.mem_image_of_mem _ hzN
    · left
      refine ⟨far_anti (Nat.le_add_right _ _) hz', fun κ hκ => ?_⟩
      -- the finitely many tiles which touch `z`
      have h1 : ∀ᶠ x in l κ, ∀ w ∈ enlZ {z} c.test, ∀ aux, TileShape (I κ x) (s κ x) c w ∅ aux :=
        (Filter.eventually_all_finset _).2 fun w hw => by
          obtain ⟨z', hz'', h2⟩ := mem_enlZ.1 hw
          obtain rfl := Finset.mem_singleton.1 hz''
          refine hS.tile (fun a => ?_) ∅ hκ
          have h1 : w ∈ Far (M + j * c.margin) := far_of_dZ hz' (h2.trans (Nat.le_add_right _ _))
          have := h1 a; omega
      filter_upwards [h1, hS.R0 κ hκ, hS.buf κ hκ, hS.cap κ hκ] with x h2 h3 h4 h5 k hk hmem
      have hte : testR (H κ x) (s κ x).val (I κ x).B = c.test := by
        unfold testR cascR ShapeConst.test ShapeConst.casc; rw [h3, h4, h5]
      have h6 : coordChart ((I κ x).grid (s κ x)).o 0 z ∈ enl (((I κ x).grid (s κ x)).tile k) c.test := by
        rw [← hte]; exact hmem
      obtain ⟨w, hzw, rfl⟩ := (mem_enl_tile_iff z c.test k).1 h6
      refine hex ⟨w, hzw, ?_⟩
      have h7 := (h2 w (mem_enlZ.2 ⟨z, Finset.mem_singleton_self z, hzw⟩) false).colour
      exact congrArg Fin.val (h7.symm.trans hk)

/-- **The state after the sweep.** -/
theorem sweep_state (h𝓔 : Energies u v 𝓔) (hS : StageShape l C I s c)
    (hsub : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ k r r', (∀ y ∈ schedBox (I κ x) (s κ x) k, r y = r' y) → tsub κ x k r = tsub κ x k r') {M : ℕ}
    (hp : StateOn l C u v 𝓔 (Far M) (chartF I s) p) (hlaw : SweepLaw l C u v 𝓔 I s c A tsub ω p) :
    StateOn l C u v 𝓔 (Far (M + schedNc * c.margin)) (chartF I s) fun κ x =>
      sweepPre (schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)) u v (ω κ x) (p κ x)
        (sched (privFam (I κ x)) (A κ x) stageSign (s κ x)).order.length := by
  have h := colPre_state h𝓔 hS hsub hp hlaw schedNc le_rfl
  have he : ∀ κ x, sweepPre (schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)) u v (ω κ x) (p κ x)
      (sched (privFam (I κ x)) (A κ x) stageSign (s κ x)).order.length = _ := fun κ x =>
    sweepPre_length (schedLoc (privFam (I κ x)) (A κ x) (s κ x) (tsub κ x)) u v (ω κ x) ((I κ x).grid (s κ x)).colour
      (colourOrder_castLE (I κ x).hNc _) (p κ x)
  simp only [he]
  exact h

end Family

end

end Anderson3D.PrefixCommit
