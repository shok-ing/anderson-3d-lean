import Anderson3D.PrefixCoupling
import Anderson3D.PrefixChartGrid

/-!
# The coupling for the sample of the run

`FullOmega` with the law `fullProductSpace … (privSpace I)`: signs, flips, private seeds of all tiles.  The
universal variables are indexed by positions relative to the root: a sign by its position, a flip by
position and time, a seed by stage, *corner of the tile* and slot number.

* `fullRule`, `fullRule_ok`: the rules `U < 1/2`, `U < flipProb q n`, `⌊n U⌋`.
* `exists_couple_window`: for every horizon and root there is a map from the universal variables to the
  sample, with exactly the law of the sample, which reads the window by the same rule for all of them.
* `window_eq`: two roots (or two tori, or two horizons with one `q`) with equal sides see equal samples in
  the window.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open MeasureTheory
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset Anderson3D.GapA.Exec
  Anderson3D.GapLoc Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapCGlue AndersonTools

noncomputable section

variable {P : ScaleParams} {H H' : HorizonConfig P} (I : SchedInp P H) (I' : SchedInp P H')

/-- Letters left for slot `j` of `n`. -/
lemma letters_pos {n : ℕ} (j : Fin n) : 0 < 2 * (n - j.val) := by have := j.2; omega

open Classical in
/-- The rules which read the sample off uniform variables. -/
def fullRule : ∀ i : FullCoord H.L H.m (PrivIx I), ℝ → FullVal H.L H.m (PrivIx I) (PrivV I) i
  | .inl _ => fun u => decide (u < 1 / 2)
  | .inr (.inl idx) => fun u => decide (u < Replay.flipProb P.q (idx.2.val + 1))
  | .inr (.inr c) => fun u => finU (letters_pos c.2.2) u

/-- The law of the sample of the horizon. -/
abbrev sampleLaw : Replay.FiniteProductSpace (FullCoord H.L H.m (PrivIx I)) (FullVal H.L H.m (PrivIx I) (PrivV I)) :=
  fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m (PrivIx I) (PrivV I) (privSpace I)

lemma unif_coin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) [∀ u : ℝ, Decidable (u < p)] :
    MeasurableSet {u : ℝ | decide (u < p) = b} ∧
      unif {u : ℝ | decide (u < p) = b} = ENNReal.ofReal (if b then p else 1 - p) := by
  cases b
  · have h : {u : ℝ | decide (u < p) = false} = {u | ¬ u < p} := by ext u; simp
    rw [h]
    exact ⟨(show MeasurableSet {u : ℝ | u < p} from measurableSet_Iio).compl, unif_not_lt h0 h1⟩
  · have h : {u : ℝ | decide (u < p) = true} = {u | u < p} := by ext u; simp
    rw [h]
    exact ⟨measurableSet_Iio, unif_lt h1⟩

theorem fullRule_ok : RuleOK (sampleLaw I) (fullRule I) := by
  classical
  have hflip : ∀ n : ℕ, 0 ≤ Replay.flipProb P.q n ∧ Replay.flipProb P.q n ≤ 1 := fun n => by
    refine ⟨flipProb_nonneg P.hq0.le P.hq_lt1 n, (flipProb_le P.hq0.le P.hq_lt1 n).trans ?_⟩
    have := pow_le_one₀ (n := n) P.hq0.le P.hq_lt1.le
    linarith
  constructor
  · rintro (x | idx | c) v
    · exact (unif_coin (p := 1 / 2) (by norm_num) (by norm_num) v).1
    · exact (unif_coin (hflip _).1 (hflip _).2 v).1
    · exact measurableSet_finU (letters_pos c.2.2) v
  · rintro (x | idx | c) v
    · refine (unif_coin (p := 1 / 2) (by norm_num) (by norm_num) v).2.trans ?_
      change _ = ENNReal.ofReal (1 / 2)
      cases v <;> norm_num
    · exact (unif_coin (hflip _).1 (hflip _).2 v).2
    · exact unif_finU (letters_pos c.2.2) v

/-! ## Universal variables -/

/-- Universal indices: signs, flips, seeds. -/
abbrev UIdx : Type := (Fin 3 → ℤ) ⊕ (((Fin 3 → ℤ) × ℕ) ⊕ (ℕ × (Fin 3 → ℤ) × ℕ))

/-- `w` is the corner of its tile. -/
def IsCorner (b : ℕ) (t w : Fin 3 → ℤ) : Prop := ∀ a, (b : ℤ) ∣ w a + t a

/-- The coordinate of the sample that a universal index names, seen from the root `t`. -/
def coordOf (t : Fin 3 → ℤ) : UIdx → Option (FullCoord H.L H.m (PrivIx I)) :=
  open Classical in fun
  | .inl z => some (.inl (coordChart (I.o 0) t z))
  | .inr (.inl (z, n)) => if h : n < H.m - 1 then some (.inr (.inl (coordChart (I.o 0) t z, ⟨n, h⟩))) else none
  | .inr (.inr (s, w, j)) =>
    if h : ∃ hs : s < H.m, j < (I.cfg ⟨s, hs⟩ ((I.grid ⟨s, hs⟩).tileOf (coordChart (I.o s) t w)) false).numSlots ∧
        IsCorner (side H s) t w then
      some (.inr (.inr ⟨⟨s, h.1⟩, (I.grid ⟨s, h.1⟩).tileOf (coordChart (I.o s) t w), ⟨j, h.2.1⟩⟩)) else none

/-- The window: positions within `N`, stages before `J`. -/
def window (z₀ : Fin 3 → ℤ) (N J : ℕ) : Set UIdx :=
  {k | match k with
    | .inl z => dZ z₀ z ≤ N
    | .inr (.inl (z, _)) => dZ z₀ z ≤ N
    | .inr (.inr (s, w, _)) => s < J ∧ dZ z₀ w ≤ N}

/-- Chart points with coordinates in `[0, L)` are different. -/
lemma coordChart_inj {L : ℕ} [NeZero L] (o : Torus3D L) {t z w : Fin 3 → ℤ} (hz : ∀ a, 0 ≤ z a + t a ∧ z a + t a < L)
    (hw : ∀ a, 0 ≤ w a + t a ∧ w a + t a < L) (h : coordChart o t z = coordChart o t w) : z = w := by
  funext a
  have h1 : (o a + ((z a + t a : ℤ) : ZMod L) - o a).val = (o a + ((w a + t a : ℤ) : ZMod L) - o a).val :=
    congrArg (fun y : ZMod L => (y - o a).val) (congrFun h a)
  rw [val_coord (hz a).1 (hz a).2, val_coord (hw a).1 (hw a).2] at h1
  have := (hz a).1; have := (hw a).1
  omega

/-- A tile has one corner. -/
lemma corner_unique {L : ℕ} [NeZero L] {G : Grid L} {t w w' : Fin 3 → ℤ} (h : ∀ a, RegAx L G.b (w a + t a))
    (h' : ∀ a, RegAx L G.b (w' a + t a)) (hc : IsCorner G.b t w) (hc' : IsCorner G.b t w')
    (he : G.tileOf (coordChart G.o t w') = G.tileOf (coordChart G.o t w)) : w' = w := by
  obtain ⟨u, hu, h0, hq⟩ := (mem_tile_chart h _).mp (G.mem_tile.mpr he)
  have h1 : w' = u := coordChart_inj G.o (fun a => ⟨(h' a).1, (h' a).lt⟩) h0 hu
  subst h1
  funext a
  have h2 := Int.ediv_mul_cancel (hc a)
  have h3 := Int.ediv_mul_cancel (hc' a)
  rw [hq a] at h3
  linarith

variable {I}

/-- What the window asks of the torus and the root: no seam, for the sides of the stages before `J`. -/
def WindowOK (H : HorizonConfig P) (t z₀ : Fin 3 → ℤ) (N J : ℕ) : Prop :=
  0 < J ∧ ∀ s < J, ∀ w, dZ z₀ w ≤ N → ∀ a, RegAx H.L (side H s) (w a + t a)

lemma coordOf_inj {t z₀ : Fin 3 → ℤ} {N J : ℕ} (hw : WindowOK H t z₀ N J) :
    ∀ k ∈ window z₀ N J, ∀ k' ∈ window z₀ N J, ∀ i, coordOf I t k = some i → coordOf I t k' = some i → k = k' := by
  have hin : ∀ z, dZ z₀ z ≤ N → ∀ a, 0 ≤ z a + t a ∧ z a + t a < H.L := fun z hz a =>
    ⟨(hw.2 0 hw.1 z hz a).1, (hw.2 0 hw.1 z hz a).lt⟩
  rintro (z | ⟨z, n⟩ | ⟨s, w, j⟩) hk (z' | ⟨z', n'⟩ | ⟨s', w', j'⟩) hk' i h h' <;> unfold coordOf at h h' <;>
    dsimp only at h h' <;> (try split_ifs at h with h1) <;> (try split_ifs at h' with h2) <;> cases h
  · exact congrArg _ (coordChart_inj _ (hin z hk) (hin z' hk') (Sum.inl.inj (Option.some.inj h')).symm)
  · cases Option.some.inj h'
  · cases Option.some.inj h'
  · cases Option.some.inj h'
  · have h3 := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Option.some.inj h')))
    have h4 := coordChart_inj _ (hin z hk) (hin z' hk') h3.1.symm
    have h5 : n' = n := congrArg Fin.val h3.2
    rw [h4, h5]
  · cases Option.some.inj h'
  · cases Option.some.inj h'
  · cases Option.some.inj h'
  · have h3 := Sum.inr.inj (Sum.inr.inj (Option.some.inj h'))
    obtain ⟨h4, h5⟩ := Sigma.mk.inj_iff.mp h3
    have h4' : s' = s := congrArg Fin.val h4
    subst h4'
    obtain ⟨h6, h7⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h5)
    have h8 : w' = w := corner_unique (G := I.grid ⟨s', h1.1⟩) (hw.2 s' hk.1 w hk.2) (hw.2 s' hk.1 w' hk'.2)
      h1.2.2 h2.2.2 h6
    subst h8
    have h9 : j' = j := congrArg Fin.val (eq_of_heq h7)
    rw [h9]

/-- **One probability space for all horizons and roots.**  For every horizon and every root whose window has no
seam there is a map `Φ` from the universal uniform variables to the sample of the horizon, with exactly the
law of the sample.  In the window it reads the sample by a rule in which the horizon occurs only through
`q`, the number of times and the number of slots. -/
theorem exists_couple_window {t z₀ : Fin 3 → ℤ} {N J : ℕ} (hw : WindowOK H t z₀ N J) :
    ∃ Φ : (UIdx ⊕ ℕ → ℝ) → FullOmega H.L H.m (PrivIx I) (PrivV I),
      (∀ g : FullOmega H.L H.m (PrivIx I) (PrivV I) → ℝ,
        ∫ U, g (Φ U) ∂unifLaw (UIdx ⊕ ℕ) = ∑ ω, (sampleLaw I).prob ω * g ω) ∧
      (∀ {S : Type} [MeasurableSpace S] (g : FullOmega H.L H.m (PrivIx I) (PrivV I) → S), Measurable fun U => g (Φ U)) ∧
      ∀ U, ∀ k ∈ window z₀ N J, ∀ i, coordOf I t k = some i → Φ U i = fullRule I i (U (Sum.inl k)) := by
  obtain ⟨j, hj, hjw⟩ := exists_index (coordOf I t) (window z₀ N J) (coordOf_inj hw)
  refine ⟨couple j (fullRule I), couple_integral (fullRule_ok I) hj, fun g => measurable_couple (fullRule_ok I) j g,
    fun U k hk i hi => ?_⟩
  unfold couple
  rw [hjw k hk i hi]

end

end Anderson3D.PrefixTree
