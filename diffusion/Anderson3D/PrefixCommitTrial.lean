import Anderson3D.PrefixCommitSweep
import Anderson3D.PrefixRuleEntry
import Anderson3D.PrefixRuleSched
import Anderson3D.PrefixRuleSign

/-!
# The trials of one tile in the chart of the box

* `Win c w` : the positions of the box of the tile at `w`; `winE` : the chart, if it is injective;
* `pD` : the discrete parameters of a trial in this chart, `inWin_pD` : they describe the trial (`PrefixRule.InWin`);
* `SeedOn` : the sample of the tile is eventually constant in the chart; `stableOn_pD` : hence the parameters are;
* `ClockOn` : the clocks converge;
* `GapOn` : the gap of the sign at converted sites, which only a late trial needs;
* `trialW_ent` : **the hypotheses `TrialW` of the study of one trial**, for the first trial and for the retry, from the form of the
  records on the box and its neighbours;
* `adj_win`, `cov_win` : adjacency in the chart is stable, and the chart contains the neighbours of the box.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixRule
open Anderson3D.AugSweep Anderson3D.GapTrans
open AndersonTools

noncomputable section

/-- Positions of the box of the tile at `w` and their neighbours. -/
abbrev Win (c : ShapeConst) (w : Fin 3 → ℤ) : Type := {z // z ∈ nbox c w}

lemma test_sub_nbox (c : ShapeConst) (w : Fin 3 → ℤ) : enlZ (tileZ c.b w) c.test ⊆ nbox c w :=
  enlZ_mono _ ((Nat.le_add_right _ _).trans (Nat.le_succ _))

lemma tileZ_sub_enlZ (A : Finset (Fin 3 → ℤ)) (r : ℕ) : A ⊆ enlZ A r := fun z hz =>
  mem_enlZ.2 ⟨z, hz, by rw [dZ_self]; exact Nat.zero_le _⟩

/-! ## 1. One trial -/

section One

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The chart is injective on the box and its neighbours. -/
def Good (I : SchedInp P H) (s : Fin H.m) (c : ShapeConst) (w : Fin 3 → ℤ) : Prop :=
  Set.InjOn (chartOf I s) (nbox c w : Set (Fin 3 → ℤ))

/-- The chart of the box. -/
def winE {I : SchedInp P H} {s : Fin H.m} {c : ShapeConst} {w : Fin 3 → ℤ} (h : Good I s c w) : Win c w ↪ Torus3D H.L :=
  ⟨fun z => chartOf I s z.1, fun a b hab => Subtype.ext (h a.2 b.2 hab)⟩

/-- **Discrete parameters of a trial in the chart of the box.** -/
def pD (c : ShapeConst) (w : Fin 3 → ℤ) (aux late : Bool) {s l : ℕ} (T : TileConfig P H s l) (ω : TileOmega P H T)
    (f : Win c w → Torus3D H.L) : TrD (Win c w) where
  slots := (slotsZ (tileZ c.b w)).pmap Subtype.mk fun _ hz => test_sub_nbox c w (tileZ_sub_enlZ _ _ (mem_slotsZ.1 hz))
  N := (tileZ c.b w).card
  allAux := aux
  late := late
  bcap := c.Bc
  rad := c.R0
  alarmRad := c.Ra
  test := Finset.univ.filter fun z => z.1 ∈ enlZ (tileZ c.b w) c.test
  dist i j := dZ i.1 j.1
  draw k := if hk : k < T.numSlots then (omegaLehmer T ω ⟨k, hk⟩).val else 0
  aux k := if hk : k < T.numSlots then omegaAuxBit T ω ⟨k, hk⟩ else false
  flip i := omegaNextFlip T ω (f i)
  fin i := omegaFinalSign T (fun _ => false) ω (f i)

/-- Real parameters of a trial. -/
def pRe (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) : TrR := ⟨H.clock s, P.w, P.q, Replay.reportMag P.σ P.q H.m (s + 1), P.σ⟩

theorem inWin_pD {I : SchedInp P H} {s : Fin H.m} {c : ShapeConst} {w : Fin 3 → ℤ} (h : Good I s c w) {aux late : Bool}
    (hT : TileShape I s c w (nbox c w) aux)
    (hl : late = true ↔ (c.late = true ∧ 1 ≤ s.val)) (ω : TileOmega P H (I.cfg s (tileK I s w) aux)) :
    InWin (I.cfg s (tileK I s w) aux) ω (winE h) (pD c w aux late (I.cfg s (tileK I s w) aux) ω (winE h)) (pRe P H s.val) where
  slots := by
    rw [hT.slots]
    unfold pD
    dsimp only
    rw [List.map_pmap]
    exact (List.pmap_eq_map _).symm
  N := hT.num
  allAux := hT.allAux
  late := by rw [hT.isLate]; exact hl
  bcap := hT.cap
  rad := hT.R0
  alarmRad := hT.Ralarm
  test := by
    rw [hT.test]
    ext y
    unfold pD
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, test_sub_nbox c w hz⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.1, hz, rfl⟩
  dist := fun i j => hT.dist i.1 i.2 j.1 j.2
  draw := fun k hk => by unfold pD; dsimp only; rw [dite_eq_left hk]
  aux := fun k hk => by unfold pD; dsimp only; rw [dite_eq_left hk]
  flip := fun _ => rfl
  fin := fun sv i => by
    unfold pD omegaFinalSign
    dsimp only
    split_ifs <;> simp
  t := rfl
  w := rfl
  q := rfl
  mag := rfl
  σ := rfl

/-- The slot values of a tile sample, as a sequence. -/
def seedSeq {s l : ℕ} {T : TileConfig P H s l} (ω : TileOmega P H T) (k : ℕ) : ℕ :=
  if hk : k < T.numSlots then (seedAt ω ⟨k, hk⟩).val else 0

lemma draw_eq {s l : ℕ} {T : TileConfig P H s l} (ω : TileOmega P H T) (k : ℕ) :
    (if hk : k < T.numSlots then (omegaLehmer T ω ⟨k, hk⟩).val else 0) = seedSeq ω k / 2 := by
  unfold seedSeq
  split_ifs <;> rfl

lemma aux_eq {s l : ℕ} {T : TileConfig P H s l} (ω : TileOmega P H T) (k : ℕ) :
    (if hk : k < T.numSlots then omegaAuxBit T ω ⟨k, hk⟩ else false) = decide (seedSeq ω k % 2 = 1) := by
  unfold seedSeq
  split_ifs <;> rfl

/-- The auxiliary seed of a sequence. -/
def seqSeed {s l : ℕ} (T : TileConfig P H s l) (d : ℕ → ℕ) : AuxSeed T :=
  toLex fun k => ⟨min (d k.val) (2 * (T.numSlots - k.val) - 1), by have := k.isLt; omega⟩

lemma seedSeq_aux {s l : ℕ} (T : TileConfig P H s l) (d : ℕ → ℕ) (k : ℕ) :
    seedSeq (auxOmega T (seqSeed T d)) k = if k < T.numSlots then min (d k) (2 * (T.numSlots - k) - 1) else 0 := by
  unfold seedSeq
  split_ifs <;> rfl

lemma nextFlip_aux {s l : ℕ} (T : TileConfig P H s l) (sd : AuxSeed T) (y : Torus3D H.L) : omegaNextFlip T (auxOmega T sd) y = false := by
  by_cases h : y ∈ T.U_phys
  · exact (dite_eq_left h).trans rfl
  · exact dite_eq_right h

lemma horizonFlipXor_false (k : ℕ) : horizonFlipXor (fun _ : Fin k => false) = false := by
  unfold horizonFlipXor
  induction List.finRange k with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons, ih]; rfl

lemma finalSign_aux {s l : ℕ} (T : TileConfig P H s l) (sd : AuxSeed T) (y : Torus3D H.L) :
    omegaFinalSign T (fun _ => false) (auxOmega T sd) y = false := by
  unfold omegaFinalSign
  split_ifs with h
  · exact (Bool.false_xor _).trans (horizonFlipXor_false _)
  · rfl

end One

/-! ## 2. Along the limit -/

section Family

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}

/-- **The sample of a trial is eventually constant** at the positions `f`. -/
structure SeedOn {Z : Type*} (l : ℝ → Filter X) (C : Set ℝ) {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)}
    (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)) (f : ∀ κ x, Z → Torus3D (H κ x).L) : Prop where
  seq : StableOn l C fun κ x => seedSeq (ω κ x)
  flip : ∀ z, StableOn l C fun κ x => omegaNextFlip (T κ x) (ω κ x) (f κ x z)
  fin : ∀ z, StableOn l C fun κ x => omegaFinalSign (T κ x) (fun _ => false) (ω κ x) (f κ x z)

lemma SeedOn.mono {Z : Type*} {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)}
    {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)} {f : ∀ κ x, Z → Torus3D (H κ x).L} (h : SeedOn l C ω f) (hC : C' ⊆ C) :
    SeedOn l C' ω f :=
  ⟨h.seq.mono hC, fun z => (h.flip z).mono hC, fun z => (h.fin z).mono hC⟩

/-- **The retry with a fixed seed.** -/
theorem seedOn_aux {Z : Type*} {s j : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)}
    (f : ∀ κ x, Z → Torus3D (H κ x).L) (hN : StableOn l C fun κ x => (T κ x).numSlots) (d : ℕ → ℕ) :
    SeedOn l C (fun κ x => auxOmega (T κ x) (seqSeed (T κ x) d)) f where
  seq := (hN.map fun N k => if k < N then min (d k) (2 * (N - k) - 1) else 0).congr fun κ _ => .of_forall fun x =>
    funext fun k => (seedSeq_aux (T κ x) d k).symm
  flip := fun _ => (stableOn_const false).congr fun _ _ => .of_forall fun _ => (nextFlip_aux _ _ _).symm
  fin := fun _ => (stableOn_const false).congr fun _ _ => .of_forall fun _ => (finalSign_aux _ _ _).symm

theorem stableOn_pD {c : ShapeConst} {w : Fin 3 → ℤ} (aux late : Bool) {s j : ℝ → X → ℕ}
    {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (j κ x)} {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (T κ x)}
    {f : ∀ κ x, Win c w → Torus3D (H κ x).L} (h : SeedOn l C ω f) : StableOn l C fun κ x => pD c w aux late (T κ x) (ω κ x) (f κ x) := by
  refine ((h.seq.prodMk ((StableOn.pi h.flip).prodMk (StableOn.pi h.fin))).map
    fun q : (ℕ → ℕ) × (Win c w → Bool) × (Win c w → Bool) =>
      ({ slots := (slotsZ (tileZ c.b w)).pmap Subtype.mk fun _ hz => test_sub_nbox c w (tileZ_sub_enlZ _ _ (mem_slotsZ.1 hz)), N := (tileZ c.b w).card,
         allAux := aux, late := late, bcap := c.Bc, rad := c.R0, alarmRad := c.Ra,
         test := Finset.univ.filter fun z => z.1 ∈ enlZ (tileZ c.b w) c.test, dist := fun i j => dZ i.1 j.1,
         draw := fun k => q.1 k / 2, aux := fun k => decide (q.1 k % 2 = 1), flip := q.2.1, fin := q.2.2 } : TrD (Win c w))).congr
    fun κ _ => .of_forall fun x => ?_
  unfold pD
  simp only [draw_eq, aux_eq]

/-- **The clocks and the parameters converge**, the stage is eventually `s₀`. -/
structure ClockOn (l : ℝ → Filter X) (C : Set ℝ) (H : ∀ κ x, HorizonConfig (P κ x)) (s : ∀ κ x, Fin (H κ x).m) (s₀ : ℕ) (t₀ : ℝ → ℝ) :
    Prop where
  stage : ∀ κ ∈ C, ∀ᶠ x in l κ, (s κ x).val = s₀
  pos : ∀ κ ∈ C, 0 < t₀ κ
  t : ∀ κ ∈ C, Tendsto (fun x => (H κ x).clock (s κ x).val) (l κ) (𝓝 (t₀ κ))
  pR : TameP l C fun κ x => pRe (P κ x) (H κ x) (s κ x).val
  dcol : ∃ d : ℝ, ∀ κ ∈ C, ∀ᶠ x in l κ, (P κ x).d_col = d

lemma ClockOn.mono {s : ∀ κ x, Fin (H κ x).m} {s₀ : ℕ} {t₀ : ℝ → ℝ} (h : ClockOn l C H s s₀ t₀) (hC : C' ⊆ C) : ClockOn l C' H s s₀ t₀ :=
  ⟨fun κ hκ => h.stage κ (hC hκ), fun κ hκ => h.pos κ (hC hκ), fun κ hκ => h.t κ (hC hκ), h.pR.mono hC,
    h.dcol.imp fun _ hd κ hκ => hd κ (hC hκ)⟩

variable {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} {w : Fin 3 → ℤ}
  {r : ∀ κ x, Torus3D (H κ x).L → SRec} {A E : ℝ → X → ℝ}

/-- Configuration of a trial of the tile at `w`. -/
abbrev cfgF (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m) (w : Fin 3 → ℤ) (aux : Bool) :=
  fun κ x => (I κ x).cfg (s κ x) (tileK (I κ x) (s κ x) w) aux

/-- Box of the tile at `w`. -/
abbrev boxF (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m) (w : Fin 3 → ℤ) :
    ∀ κ x, Finset (Torus3D (H κ x).L) := fun κ x => schedBox (I κ x) (s κ x) (tileK (I κ x) (s κ x) w)

/-- Entering records of a trial: those of the state, and the rejected ones for the retry. -/
def entRec (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m) (w : Fin 3 → ℤ) (r : ∀ κ x, Torus3D (H κ x).L → SRec)
    (aux : Bool) (κ : ℝ) (x : X) : Torus3D (H κ x).L → SiteData :=
  if aux = true then rejectRec (cfgF I s w false κ x).Q_test (fun i => (r κ x i).site) else fun i => (r κ x i).site

lemma entRec_kind (aux : Bool) (κ : ℝ) (x : X) (i : Torus3D (H κ x).L) : (entRec I s w r aux κ x i).kind = (r κ x i).site.kind := by
  unfold entRec rejectRec
  split_ifs
  · dsimp only; split_ifs <;> rfl
  · rfl

lemma entRec_a (aux : Bool) (κ : ℝ) (x : X) (i : Torus3D (H κ x).L) : (entRec I s w r aux κ x i).a = (r κ x i).site.a := by
  unfold entRec rejectRec
  split_ifs
  · dsimp only; split_ifs <;> rfl
  · rfl

lemma entRec_ell (aux : Bool) (κ : ℝ) (x : X) (i : Torus3D (H κ x).L) : (entRec I s w r aux κ x i).ℓ = (r κ x i).site.ℓ := by
  unfold entRec rejectRec
  split_ifs
  · dsimp only; split_ifs <;> rfl
  · rfl

lemma entRec_rStored (aux : Bool) (κ : ℝ) (x : X) (i : Torus3D (H κ x).L) :
    (entRec I s w r aux κ x i).rStored = (r κ x i).site.rStored := by
  unfold entRec rejectRec
  split_ifs
  · dsimp only; split_ifs <;> rfl
  · rfl

/-- Rejection only adds pending flags. -/
lemma entRec_pending (aux : Bool) (κ : ℝ) (x : X) (i : Torus3D (H κ x).L) : (entRec I s w r aux κ x i).pending =
    if (aux = true ∧ i ∈ (cfgF I s w false κ x).Q_test) ∧ (r κ x i).site.kind ≠ .terminal then true else (r κ x i).site.pending := by
  unfold entRec rejectRec
  cases aux
  · simp
  · simp only [true_and, ite_true]
    split_ifs <;> rfl

/-- The box in the chart. -/
lemma mem_box_win {P : ScaleParams} {H : HorizonConfig P} {I : SchedInp P H} {s : Fin H.m} {aux : Bool}
    (hx : TileShape I s c w (nbox c w) aux) {i : Fin 3 → ℤ} (hi : i ∈ nbox c w) :
    chartOf I s i ∈ schedBox I s (tileK I s w) ↔ i ∈ enlZ (tileZ c.b w) c.box := by
  rw [hx.box, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, h2⟩
    have h3 : z = i := hx.inj (box_sub_nbox c w hz) hi h2
    exact h3 ▸ hz
  · exact fun h => ⟨i, h, rfl⟩

/-- The tested box in the chart. -/
lemma mem_test_win {P : ScaleParams} {H : HorizonConfig P} {I : SchedInp P H} {s : Fin H.m} {aux : Bool}
    (hx : TileShape I s c w (nbox c w) aux) {i : Fin 3 → ℤ} (hi : i ∈ nbox c w) :
    chartOf I s i ∈ (I.cfg s (tileK I s w) aux).Q_test ↔ i ∈ enlZ (tileZ c.b w) c.test := by
  rw [hx.test, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, h2⟩
    have h3 : z = i := hx.inj (test_sub_nbox c w hz) hi h2
    exact h3 ▸ hz
  · exact fun h => ⟨i, h, rfl⟩

/-- **Gap of the converted sites**, where a late trial reads the sign (`PrefixRuleSign`). -/
def GapOn (l : ℝ → Filter X) (C : Set ℝ) (lt : Bool) (N : Finset (Fin 3 → ℤ)) (I : ∀ κ x, SchedInp (P κ x) (H κ x))
    (s : ∀ κ x, Fin (H κ x).m) (r : ∀ κ x, Torus3D (H κ x).L → SRec) : Prop :=
  lt = true → ∀ z ∈ N, ∀ κ ∈ C, ∃ g > 0, ∀ᶠ x in l κ, (r κ x (chartF I s κ x z)).site.kind = .auxiliary →
    (r κ x (chartF I s κ x z)).site.pending = false → g ≤ |(r κ x (chartF I s κ x z)).site.a|

/-- **The records of a trial converge in the chart of the box.** -/
theorem recW_ent (hS : StageShape l C I s c) (hw : ∀ a, 0 ≤ w a) (hg : ∀ κ x, Good (I κ x) (s κ x) c w)
    (hr : ∀ z ∈ nbox c w, RecOn l C fun κ x => r κ x (chartF I s κ x z)) {lt : Bool} (hgap : GapOn l C lt (nbox c w) I s r) (aux : Bool) :
    RecW l C (fun _ _ => lt) (boxF I s w) (entRec I s w r aux) (fun κ x i => (r κ x i).mass) (fun κ x i => decide (0 < (r κ x i).site.a))
      fun κ x => winE (hg κ x) := by
  have hsh := fun κ (hκ : κ ∈ C) => hS.tile hw (nbox c w) hκ
  have hall : ∀ i : Win c w, RecOn l C fun κ x => r κ x (winE (hg κ x) i) := fun i => hr i.1 i.2
  have hpend : ∀ i : Win c w, StableOn l C fun κ x => (entRec I s w r aux κ x (winE (hg κ x) i)).pending := fun i => by
    refine (((hall i).kind.prodMk (hall i).pending).map fun q : SiteKind × Bool =>
      if (aux = true ∧ i.1 ∈ enlZ (tileZ c.b w) c.test) ∧ q.1 ≠ .terminal then true else q.2).congr fun κ hκ =>
        (hsh κ hκ).mono fun x hx => ?_
    rw [entRec_pending]
    simp only [show winE (hg κ x) i ∈ (cfgF I s w false κ x).Q_test ↔ _ from mem_test_win (hx false) i.2]
  refine ⟨fun i => ?_, fun i => ?_, hpend, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => (hall i).mass⟩
  · refine (stableOn_const (decide (i.1 ∈ enlZ (tileZ c.b w) c.box))).congr fun κ hκ => (hsh κ hκ).mono fun x hx => ?_
    exact decide_eq_decide.2 (mem_box_win (hx false) i.2).symm
  · simp only [entRec_kind]; exact (hall i).kind
  · have h := stable_sread (lt := fun _ _ => lt) (d := fun κ x => entRec I s w r aux κ x (winE (hg κ x) i)) (stableOn_const lt)
      (by simp only [entRec_kind]; exact (hall i).kind) (hpend i)
      (by unfold sgnR; simp only [entRec_kind, entRec_a]; exact (hall i).sign) (by simp only [entRec_a]; exact (hall i).a)
      fun κ hκ => ?_
    · simpa only [entRec_a] using h
    · by_cases hlt : lt = true
      · obtain ⟨g, hg0, h1⟩ := hgap hlt i.1 i.2 κ hκ
        refine ⟨g, hg0, h1.mono fun x hx _ hk hp => ?_⟩
        rw [entRec_kind] at hk
        rw [entRec_a]
        refine hx hk ?_
        rw [entRec_pending] at hp
        split_ifs at hp
        exact hp
      · exact ⟨1, one_pos, .of_forall fun x h => absurd h hlt⟩
  · simp only [entRec_a]; exact (hall i).a
  · simp only [entRec_ell]; exact (hall i).ell
  · simp only [entRec_rStored]; exact (hall i).rStored

/-- **The hypotheses of the study of one trial.** -/
theorem trialW_ent (hS : StageShape l C I s c) (hw : ∀ a, 0 ≤ w a) (hg : ∀ κ x, Good (I κ x) (s κ x) c w) {s₀ : ℕ} {t₀ : ℝ → ℝ}
    (hc : ClockOn l C H s s₀ t₀) (hr : ∀ z ∈ nbox c w, RecOn l C fun κ x => r κ x (chartF I s κ x z))
    (hgap : GapOn l C (c.late && decide (1 ≤ s₀)) (nbox c w) I s r) (aux : Bool)
    {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w aux κ x)} (hω : SeedOn l C ω fun κ x => winE (hg κ x))
    (hE : ∀ κ ∈ C, ∀ᶠ x in l κ, StoredEntry (cfgF I s w aux κ x) ((H κ x).clock (s κ x).val)⁻¹ (A κ x) (boxF I s w κ x) (E κ x)
      (entRec I s w r aux κ x) (fun i => (r κ x i).mass) fun i => decide (0 < (r κ x i).site.a)) :
    TrialW l C (cfgF I s w aux) (boxF I s w) E A (entRec I s w r aux) (fun κ x i => (r κ x i).mass)
      (fun κ x i => decide (0 < (r κ x i).site.a)) ω (fun κ x => winE (hg κ x))
      (fun κ x => pD c w aux (c.late && decide (1 ≤ s₀)) (cfgF I s w aux κ x) (ω κ x) (winE (hg κ x)))
      (fun κ x => pRe (P κ x) (H κ x) (s κ x).val) t₀ where
  win := fun κ hκ => by
    filter_upwards [hS.tile hw (nbox c w) hκ, hc.stage κ hκ] with x h1 h2
    refine inWin_pD (hg κ x) (h1 aux) ?_ _
    rw [h2, Bool.and_eq_true, decide_eq_true_iff]
  box := fun κ hκ => by
    filter_upwards [hS.tile hw (nbox c w) hκ] with x h1 z hz
    change z ∈ schedBox _ _ _ at hz
    rw [(h1 false).box] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨⟨y, box_sub_nbox c w hy⟩, rfl⟩
  recs := recW_ent hS hw hg hr hgap aux
  p := stableOn_pD _ _ hω
  pR := hc.pR
  t := fun κ hκ => ⟨hc.pos κ hκ, hc.t κ hκ⟩
  entry := hE

/-- **Adjacency in the chart** is eventually that of the positions. -/
theorem adj_win (hS : StageShape l C I s c) (hw : ∀ a, 0 ≤ w a) :
    StableOn l C fun κ x (i j : Win c w) => decide (ResetGeom.torusAdj (H κ x).L (chartF I s κ x i.1) (chartF I s κ x j.1)) :=
  (stableOn_const fun i j : Win c w => decide (∑ a : Fin 3, (i.1 a - j.1 a).natAbs = 1)).congr fun _ hκ =>
    (hS.tile hw (nbox c w) hκ).mono fun _ hx => funext fun i => funext fun j => decide_eq_decide.2 ((hx false).adj i.1 i.2 j.1 j.2).symm

/-- Neighbours of a point of a chart are points of the chart. -/
lemma chart_nbr {L : ℕ} [NeZero L] (hL : 3 ≤ L) (o : Torus3D L) (z : Fin 3 → ℤ) {y : Torus3D L}
    (h : ResetGeom.torusAdj L (coordChart o 0 z) y) : ∃ z', dZ z z' ≤ 1 ∧ coordChart o 0 z' = y := by
  obtain ⟨k, rfl⟩ := (ResetGeom.torusAdj_iff_exists_step hL _ _).1 h
  refine ⟨z + unitStep3D k, dZ_le.2 fun a => ?_, ?_⟩
  · have h1 : ∀ (k : Fin 6) (a : Fin 3), (unitStep3D k a).natAbs ≤ 1 := by decide
    have h2 := h1 k a
    rw [Pi.add_apply]
    omega
  · funext a
    simp only [coordChart, ResetGeom.torusStep, Pi.add_apply, Pi.zero_apply]
    push_cast
    ring

/-- **The chart contains the neighbours of the box.** -/
theorem cov_win (hS : StageShape l C I s c) (hw : ∀ a, 0 ≤ w a) : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ z ∈ boxF I s w κ x, ∀ y,
    ResetGeom.torusAdj (H κ x).L z y → ∃ i : Win c w, chartF I s κ x i.1 = y := fun κ hκ => by
  filter_upwards [hS.tile hw (nbox c w) hκ, (hS.L_top κ hκ).eventually_ge_atTop 3] with x hx hL z hz y hy
  change z ∈ schedBox _ _ _ at hz
  rw [(hx false).box] at hz
  obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨z₂, h1, rfl⟩ := chart_nbr hL _ z₁ hy
  obtain ⟨u, hu, h2⟩ := mem_enlZ.1 hz₁
  exact ⟨⟨z₂, mem_enlZ.2 ⟨u, hu, dZ_triangle h2 h1⟩⟩, rfl⟩

end Family

end

end Anderson3D.PrefixCommit
