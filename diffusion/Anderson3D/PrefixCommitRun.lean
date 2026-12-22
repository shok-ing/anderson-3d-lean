import Anderson3D.PrefixCommitLaw

/-!
# The law of a sweep from the law of one trial

* `RunIn` : what the sweep needs of the run, beside the form of the state before it: shape of the stage, clocks, parameters of the cuts,
  entering data off the cuts, gap of the converted sites, samples;
* `RunIn.tileIn` : the inputs `TileIn` of every tile, at every energy of the band; `RunIn.tileIn_mid` : at an energy which is the midpoint
  of its cell for the cuts of the tile, with the entering data at this energy;
* `TrialRule` : **the study of one trial, as it is used**: for a family whose chart is injective for all members, `TileIn` gives `TrialOn`;
* `RunIn.sweepLaw` : with it the sweep satisfies `SweepLaw`.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixRule
open Anderson3D.AugSweep Anderson3D.GapTrans
open AndersonTools

noncomputable section

section Rule

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}

/-- The schedule of the stage for the family. -/
abbrev schF (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (A : ℝ → X → ℝ) (s : ∀ κ x, Fin (H κ x).m) := fun κ x =>
  sched (privFam (I κ x)) (A κ x) stageSign (s κ x)

/-- Sample of the first trial of the tile at `w`. -/
abbrev seedF (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (A : ℝ → X → ℝ) (s : ∀ κ x, Fin (H κ x).m) (w : Fin 3 → ℤ)
    (ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))) :
    ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w false κ x) := fun κ x =>
  (schF I A s κ x).seed (tileK (I κ x) (s κ x) w) (ω κ x)

/-- The output of the trials of the tile at `w`, with the entering records `r` at the energy `e`. -/
abbrev TrialAt (l : ℝ → Filter X) (C : Set ℝ) (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (A : ℝ → X → ℝ) (s : ∀ κ x, Fin (H κ x).m)
    (c : ShapeConst) (w : Fin 3 → ℤ) (e : ℝ) (r : ∀ κ x, Torus3D (H κ x).L → SRec)
    (ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))) : Prop :=
  TrialOn (schF I A s) (fun _ _ a => decide (0 < a)) (fun κ x => tileK (I κ x) (s κ x) w) (boxF I s w) e r ω l C
    (enlZ (tileZ c.b w) c.test) (chartF I s)

variable {ρ : ℝ → X → ℝ × X}

lemma Unseen.set_eq (h : Unseen l C ρ) (φ : ℝ → X → Prop) :
    {κ ∈ C | ∀ᶠ x in l κ, φ (ρ κ x).1 (ρ κ x).2} = {κ ∈ C | ∀ᶠ x in l κ, φ κ x} := by
  ext κ
  refine and_congr_right fun hκ => eventually_congr ((h κ hκ).mono fun x hx => ?_)
  rw [hx]

lemma Unseen.stable' (h : Unseen l C ρ) {S : Type*} {d : ℝ → X → S} (hd : StableOn l C fun κ x => d (ρ κ x).1 (ρ κ x).2) :
    StableOn l C d := hd.congr fun κ hκ => (h.eq d κ hκ).mono fun _ e => e.symm

lemma Unseen.rec' (h : Unseen l C ρ) {d : ℝ → X → SRec} (hd : RecOn l C fun κ x => d (ρ κ x).1 (ρ κ x).2) : RecOn l C d :=
  hd.congr fun κ hκ => (h.eq d κ hκ).mono fun _ e => e.symm

variable {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} {w : Fin 3 → ℤ}
  {r : ∀ κ x, Torus3D (H κ x).L → SRec} {A : ℝ → X → ℝ} {e : ℝ}
  {ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))}

/-- The output for the changed family gives the output. -/
theorem trialAt_of_reindex (hρ : Unseen l C ρ)
    (h : TrialAt (P := fun κ x => P (ρ κ x).1 (ρ κ x).2) (H := fun κ x => H (ρ κ x).1 (ρ κ x).2) l C (fun κ x => I (ρ κ x).1 (ρ κ x).2)
      (fun κ x => A (ρ κ x).1 (ρ κ x).2) (fun κ x => s (ρ κ x).1 (ρ κ x).2) c w e (fun κ x => r (ρ κ x).1 (ρ κ x).2)
      (fun κ x => ω (ρ κ x).1 (ρ κ x).2)) : TrialAt l C I A s c w e r ω := by
  let dec := fun κ x => tileDec (schF I A s κ x) (fun a => decide (0 < a)) (tileK (I κ x) (s κ x) w) (boxF I s w κ x) e (r κ x) (ω κ x)
  have e1 := hρ.set_eq fun κ x => (dec κ x).accept = true
  have e2 := hρ.set_eq fun κ x => (dec κ x).accept = false
  have hs : ∀ φ : ℝ → X → Prop, {κ ∈ C | ∀ᶠ x in l κ, φ κ x} ⊆ C := fun _ _ hκ => hκ.1
  refine ⟨hρ.stable' (d := fun κ x => (dec κ x).accept) h.accept, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := h.retry
    refine (hρ.mono (hs _)).stable' (d := fun κ x => (dec κ x).retry.isSome) ?_
    rw [← e2]; exact h1
  · refine (hρ.mono (hs _)).rec' (d := fun κ x => firstRec (schF I A s κ x) (fun a => decide (0 < a)) (tileK (I κ x) (s κ x) w)
      (boxF I s w κ x) e (r κ x) (ω κ x) (chartF I s κ x z)) ?_
    rw [← e1]; exact h.first z hz
  · have e3 := (hρ.mono (hs fun κ x => (dec κ x).accept = false)).set_eq fun κ x => (dec κ x).retry.isSome = true
    refine (hρ.mono fun _ hκ => hκ.1.1).rec' (d := fun κ x => retryRec (schF I A s κ x) (fun a => decide (0 < a))
      (tileK (I κ x) (s κ x) w) (boxF I s w κ x) e (r κ x) (dec κ x).retry (chartF I s κ x z)) ?_
    refine (h.second z hz).mono ?_
    rw [← e3]
    intro κ hκ
    refine ⟨?_, hκ.2⟩
    rw [← e2] at hκ
    exact hκ.1

/-- **The study of one trial, as it is used in the sweep.** -/
def TrialRule (X : Type*) : Prop :=
  ∀ {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
    {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} {w : Fin 3 → ℤ}
    {r : ∀ κ x, Torus3D (H κ x).L → SRec} {A : ℝ → X → ℝ} {e : ℝ} {s₀ : ℕ} {t₀ : ℝ → ℝ}
    {ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))}, (∀ a, 0 ≤ w a) →
    (∀ κ x, Good (I κ x) (s κ x) c w) → TileIn l C I s c w r A (fun _ _ => e) s₀ t₀ (seedF I A s w ω) → TrialAt l C I A s c w e r ω

theorem TileIn.trialAt [∀ κ, NeBot (l κ)] {s₀ : ℕ} {t₀ : ℝ → ℝ} (hR : TrialRule X)
    (h : TileIn l C I s c w r A (fun _ _ => e) s₀ t₀ (seedF I A s w ω)) (hw : ∀ a, 0 ≤ w a) : TrialAt l C I A s c w e r ω := by
  rcases C.eq_empty_or_nonempty with hC | hC
  · subst hC
    have h0 : ∀ {S : Type} (d : ℝ → X → S) (φ : ℝ → X → Prop), StableOn l {κ ∈ (∅ : Set ℝ) | ∀ᶠ x in l κ, φ κ x} d := fun _ _ =>
      ⟨∅, countable_empty, fun κ hκ => absurd hκ.1 (notMem_empty κ)⟩
    have h1 : ∀ {D : Set ℝ} (d : ℝ → X → SRec), D ⊆ ∅ → RecOn l D d := fun d hD => by
      have h2 : ∀ {S : Type} (d : ℝ → X → S), StableOn l _ d := fun _ => ⟨∅, countable_empty, fun κ hκ => absurd (hD hκ) (notMem_empty κ)⟩
      have h3 : ∀ {S : Type} [TopologicalSpace S] (d : ℝ → X → S), TameOn l _ d := fun _ =>
        ⟨∅, ∅, countable_empty, countable_empty, fun κ hκ => absurd (hD hκ) (notMem_empty κ)⟩
      exact ⟨h2 _, h2 _, h2 _, h2 _, h3 _, h3 _, h3 _, h3 _⟩
    exact ⟨⟨∅, countable_empty, fun κ hκ => absurd hκ (notMem_empty κ)⟩, h0 _ _, fun _ _ => h1 _ fun _ hκ => hκ.1,
      fun _ _ => h1 _ fun _ hκ => hκ.1.1⟩
  · obtain ⟨ρ, hg, hρ⟩ := h.exists_good hw hC
    exact trialAt_of_reindex hρ (hR hw hg (h.reindex hρ))

end Rule

/-! ## The sweep -/

section Sweep

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {u v : ℝ} {𝓔 : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} {A : ℝ → X → ℝ}
  {Kg : ∀ κ x, Fin (H κ x).m → ℕ} {δg : ∀ κ x, Fin (H κ x).m → ℝ}
  {ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))} {p : ∀ κ x, Pr (H κ x)} {s₀ : ℕ} {t₀ : ℝ → ℝ}

/-- Data of the sweep. -/
abbrev swF (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (A : ℝ → X → ℝ) (s : ∀ κ x, Fin (H κ x).m) (Kg : ∀ κ x, Fin (H κ x).m → ℕ)
    (δg : ∀ κ x, Fin (H κ x).m → ℝ) := fun κ x =>
  schedLoc (privFam (I κ x)) (A κ x) (s κ x) (schedTsub (I κ x) (Kg κ x) (δg κ x) (s κ x))

/-- The state before the colour of the tile at `w`. -/
abbrev preF (u v : ℝ) (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (A : ℝ → X → ℝ) (s : ∀ κ x, Fin (H κ x).m) (Kg : ∀ κ x, Fin (H κ x).m → ℕ)
    (δg : ∀ κ x, Fin (H κ x).m → ℝ) (ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))) (p : ∀ κ x, Pr (H κ x))
    (c : ShapeConst) (w : Fin 3 → ℤ) : ∀ κ x, Pr (H κ x) := fun κ x =>
  colPre (swF I A s Kg δg κ x) u v (ω κ x) ((I κ x).grid (s κ x)).colour (p κ x) (colZ c.b w).val

/-- **What the sweep needs of the run**, beside the form of the state before it. -/
structure RunIn (l : ℝ → Filter X) (C : Set ℝ) (u v : ℝ) (𝓔 : Set ℝ) (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m)
    (c : ShapeConst) (A : ℝ → X → ℝ) (Kg : ∀ κ x, Fin (H κ x).m → ℕ) (δg : ∀ κ x, Fin (H κ x).m → ℝ)
    (ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))) (p : ∀ κ x, Pr (H κ x)) (s₀ : ℕ) (t₀ : ℝ → ℝ) : Prop where
  shape : StageShape l C I s c
  clock : ClockOn l C H s s₀ t₀
  cut : CutOn l C H s (fun κ x => Kg κ x (s κ x)) fun κ x => δg κ x (s κ x)
  pass : TameOn l C A
  const : ∀ κ ∈ C, ∀ᶠ x in l κ, NodeConst (p κ x).1 (p κ x).2
  entry : ∀ κ ∈ C, ∀ᶠ x in l κ, ∃ S : Finset ℝ, ∀ E ∈ Ioo u v, E ∉ S →
    SweepEntries (X := ((H κ x).clock (s κ x).val)⁻¹) (ω := ω κ x) (D := swF I A s Kg δg κ x) (u := u) (v := v) (En := E) (p0 := p κ x)
  gap : ∀ w, (∀ a, 0 ≤ w a) → (∀ z ∈ nbox c w, ∀ a, 0 ≤ z a) → ∀ e ∈ 𝓔, e ∈ Ioo u v →
    GapOn l C (c.late && decide (1 ≤ s₀)) (nbox c w) I s fun κ x => (preF u v I A s Kg δg ω p c w κ x).2 e
  seed : ∀ w, (∀ a, 0 ≤ w a) → (∀ z ∈ nbox c w, ∀ a, 0 ≤ z a) →
    SeedOn l C (seedF I A s w ω) fun κ x (i : Win c w) => chartF I s κ x i.1

variable (h : RunIn l C u v 𝓔 I s c A Kg δg ω p s₀ t₀) {w : Fin 3 → ℤ} (hw : ∀ a, 0 ≤ w a) (h0 : ∀ z ∈ nbox c w, ∀ a, 0 ≤ z a)
include h

lemma RunIn.colOK {κ : ℝ} (hκ : κ ∈ C) : ∀ᶠ x in l κ, ColourOK (swF I A s Kg δg κ x) ((I κ x).grid (s κ x)).colour :=
  (h.shape.small κ hκ).mono fun _ hx => colourOK_sched _ _ hx (schedTsub_local _ _ _)

include hw h0

/-- **The inputs of a tile**, at any energy of the band; the entering data are those at the representative. -/
theorem RunIn.tileIn (hq : StateOn l C u v 𝓔 (nbox c w : Set (Fin 3 → ℤ)) (chartF I s) (preF u v I A s Kg δg ω p c w)) {e : ℝ}
    (he : e ∈ 𝓔) (he' : e ∈ Ioo u v) :
    TileIn l C I s c w (fun κ x => (preF u v I A s Kg δg ω p c w κ x).2 e) A
      (fun κ x => mid u v (bandF u v (outCuts (swF I A s Kg δg κ x) (tileK (I κ x) (s κ x) w) (ω κ x)
        (preF u v I A s Kg δg ω p c w κ x))) e) s₀ t₀ (seedF I A s w ω) where
  shape := h.shape
  clock := h.clock
  damp := h.cut.damp
  fac := h.cut.fac
  pass := h.pass
  recs := fun z hz => hq.recs z hz e he he'
  gap := h.gap w hw h0 e he he'
  seed := h.seed w hw h0
  entry := fun aux κ hκ => by
    filter_upwards [h.colOK hκ, h.const κ hκ, h.entry κ hκ, h.shape.tile hw ∅ hκ] with x h1 h2 ⟨S, h3⟩ h4
    have h5 := entries_rep h1 h2 h3 (tileK (I κ x) (s κ x) w) he'
    have h6 : (((I κ x).grid (s κ x)).colour (tileK (I κ x) (s κ x) w)) = colZ c.b w := (h4 false).colour
    simp only [h6] at h5
    cases aux
    · exact h5.1
    · exact h5.2

/-- The same at an energy which is its own representative. -/
theorem RunIn.tileIn_mid (hq : StateOn l C u v 𝓔 (nbox c w : Set (Fin 3 → ℤ)) (chartF I s) (preF u v I A s Kg δg ω p c w)) {e : ℝ}
    (he : e ∈ 𝓔) (he' : e ∈ Ioo u v) :
    TileIn l (OwnMid l C u v (fun κ x => outCuts (swF I A s Kg δg κ x) (tileK (I κ x) (s κ x) w) (ω κ x)
      (preF u v I A s Kg δg ω p c w κ x)) e) I s c w (fun κ x => (preF u v I A s Kg δg ω p c w κ x).2 e) A (fun _ _ => e) s₀ t₀
      (seedF I A s w ω) := by
  have h1 := (h.tileIn hw h0 hq he he').mono (C' := OwnMid l C u v (fun κ x => outCuts (swF I A s Kg δg κ x) (tileK (I κ x) (s κ x) w)
    (ω κ x) (preF u v I A s Kg δg ω p c w κ x)) e) fun κ hκ => hκ.1
  exact { h1 with
    entry := fun aux κ hκ => by
      filter_upwards [h1.entry aux κ hκ, hκ.2] with x h2 h3
      rwa [h3] at h2 }

omit hw h0 in
/-- **The law of the sweep**, from the law of one trial. -/
theorem RunIn.sweepLaw [∀ κ, NeBot (l κ)] (hR : TrialRule X) (hmesh : meshSet ⊆ 𝓔) (hu : -8 ≤ u) (hv : v ≤ 8) :
    SweepLaw l C u v 𝓔 I s c A (fun κ x => schedTsub (I κ x) (Kg κ x) (δg κ x) (s κ x)) ω p := by
  intro w hw h0 D q hq
  exact
    { cuts := fun e he he' => ((h.tileIn hw h0 hq he he').cuts hw hmesh hu hv h.cut fun κ x =>
        cellOf (inCuts (swF I A s Kg δg κ x) (tileK (I κ x) (s κ x) w) (preF u v I A s Kg δg ω p c w κ x)) e).mono fun κ hκ => hκ.1
      trial := fun e he he' => (h.tileIn_mid hw h0 hq he he').trialAt hR hw }

end Sweep

end

end Anderson3D.PrefixCommit
