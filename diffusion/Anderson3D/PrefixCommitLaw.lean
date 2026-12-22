import Anderson3D.PrefixCommitTileCuts
import Anderson3D.PrefixCommitEntry

/-!
# The cuts of a tile along the limit

* `exists_reindex` : a property which holds eventually may be assumed for all members of a family, after a change of the family which is
  not seen by the filters. It is used for `Good`: the chart of a tile must be injective for all members;
* `TileIn` : the inputs of the study of one tile, at one energy; `TileIn.reindex`, `TileIn.exists_good`, `TileIn.trialW`;
* `TileIn.cuts` : **the cuts of the first trial and of the retry are eventually constant in the band**, with values in `𝓔`.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixRule
open Anderson3D.AugSweep Anderson3D.GapTrans
open AndersonTools

noncomputable section

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ}

/-! ## 1. Change of the family -/

/-- `ρ` changes the family only where the filters do not see it. -/
def Unseen (l : ℝ → Filter X) (C : Set ℝ) (ρ : ℝ → X → ℝ × X) : Prop := ∀ κ ∈ C, ∀ᶠ x in l κ, ρ κ x = (κ, x)

theorem exists_reindex [∀ κ, NeBot (l κ)] {G : ℝ → X → Prop} (h : ∀ κ ∈ C, ∀ᶠ x in l κ, G κ x) (hC : C.Nonempty) :
    ∃ ρ : ℝ → X → ℝ × X, (∀ κ x, G (ρ κ x).1 (ρ κ x).2) ∧ Unseen l C ρ := by
  classical
  obtain ⟨κ₀, hκ₀⟩ := hC
  obtain ⟨x₀, hx₀⟩ := (h κ₀ hκ₀).exists
  refine ⟨fun κ x => if G κ x then (κ, x) else (κ₀, x₀), fun κ x => ?_, fun κ hκ => (h κ hκ).mono fun x hx => ite_eq_left hx⟩
  dsimp only
  split_ifs with hx
  · exact hx
  · exact hx₀

section Re

variable {ρ : ℝ → X → ℝ × X}

lemma Unseen.mono (h : Unseen l C ρ) (hC : C' ⊆ C) : Unseen l C' ρ := fun κ hκ => h κ (hC hκ)

lemma Unseen.ev (h : Unseen l C ρ) {φ : ℝ → X → Prop} {κ : ℝ} (hκ : κ ∈ C) (hφ : ∀ᶠ x in l κ, φ κ x) :
    ∀ᶠ x in l κ, φ (ρ κ x).1 (ρ κ x).2 := by
  filter_upwards [hφ, h κ hκ] with x h1 h2
  rw [h2]; exact h1

lemma Unseen.eq (h : Unseen l C ρ) {S : Type*} (d : ℝ → X → S) : ∀ κ ∈ C, ∀ᶠ x in l κ, d κ x = d (ρ κ x).1 (ρ κ x).2 := fun κ hκ =>
  (h κ hκ).mono fun x hx => by rw [hx]

lemma Unseen.stable (h : Unseen l C ρ) {S : Type*} {d : ℝ → X → S} (hd : StableOn l C d) :
    StableOn l C fun κ x => d (ρ κ x).1 (ρ κ x).2 := hd.congr (h.eq d)

lemma Unseen.tame (h : Unseen l C ρ) {S : Type*} [TopologicalSpace S] {d : ℝ → X → S} (hd : TameOn l C d) :
    TameOn l C fun κ x => d (ρ κ x).1 (ρ κ x).2 := hd.congr (h.eq d)

lemma Unseen.tendsto (h : Unseen l C ρ) {S : Type*} {d : ℝ → X → S} {F : Filter S} {κ : ℝ} (hκ : κ ∈ C) (hd : Tendsto (d κ) (l κ) F) :
    Tendsto (fun x => d (ρ κ x).1 (ρ κ x).2) (l κ) F := hd.congr' (h.eq d κ hκ)

lemma Unseen.rec (h : Unseen l C ρ) {d : ℝ → X → SRec} (hd : RecOn l C d) : RecOn l C fun κ x => d (ρ κ x).1 (ρ κ x).2 :=
  hd.congr (h.eq d)

end Re

/-! ## 2. The inputs of one tile -/

section Tile

variable {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)} {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m}
  {c : ShapeConst} {w : Fin 3 → ℤ} {r : ∀ κ x, Torus3D (H κ x).L → SRec} {A E : ℝ → X → ℝ} {s₀ : ℕ} {t₀ : ℝ → ℝ}
  {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w false κ x)}

/-- **The inputs of the study of one tile**: shape of the stage, clocks, records at one energy on the box and its neighbours, sample of the
first trial, entering data of the run for both trials at the energies `E`. -/
structure TileIn (l : ℝ → Filter X) (C : Set ℝ) (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m) (c : ShapeConst)
    (w : Fin 3 → ℤ) (r : ∀ κ x, Torus3D (H κ x).L → SRec) (A E : ℝ → X → ℝ) (s₀ : ℕ) (t₀ : ℝ → ℝ)
    (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w false κ x)) : Prop where
  shape : StageShape l C I s c
  clock : ClockOn l C H s s₀ t₀
  damp : ∀ κ ∈ C, ∃ c₀ > 0, Tendsto (fun x => (P κ x).q * (H κ x).clock (s κ x).val * ((P κ x).c_r / 2)) (l κ) (𝓝 c₀)
  fac : ∀ κ ∈ C, ∀ᶠ x in l κ, (H κ x).κ.val = κ
  pass : TameOn l C A
  recs : ∀ z ∈ nbox c w, RecOn l C fun κ x => r κ x (chartF I s κ x z)
  gap : GapOn l C (c.late && decide (1 ≤ s₀)) (nbox c w) I s r
  seed : SeedOn l C ω fun κ x (i : Win c w) => chartF I s κ x i.1
  entry : ∀ aux, ∀ κ ∈ C, ∀ᶠ x in l κ, StoredEntry (cfgF I s w aux κ x) ((H κ x).clock (s κ x).val)⁻¹ (A κ x) (boxF I s w κ x) (E κ x)
      (entRec I s w r aux κ x) (fun i => (r κ x i).mass) fun i => decide (0 < (r κ x i).site.a)

theorem TileIn.mono (h : TileIn l C I s c w r A E s₀ t₀ ω) (hC : C' ⊆ C) : TileIn l C' I s c w r A E s₀ t₀ ω where
  shape := h.shape.mono hC
  clock := h.clock.mono hC
  damp := fun κ hκ => h.damp κ (hC hκ)
  fac := fun κ hκ => h.fac κ (hC hκ)
  pass := h.pass.mono hC
  recs := fun z hz => (h.recs z hz).mono hC
  gap := fun hlt z hz κ hκ => h.gap hlt z hz κ (hC hκ)
  seed := h.seed.mono hC
  entry := fun aux κ hκ => h.entry aux κ (hC hκ)

theorem TileIn.reindex {ρ : ℝ → X → ℝ × X} (hρ : Unseen l C ρ) (h : TileIn l C I s c w r A E s₀ t₀ ω) :
    TileIn (P := fun κ x => P (ρ κ x).1 (ρ κ x).2) (H := fun κ x => H (ρ κ x).1 (ρ κ x).2) l C (fun κ x => I (ρ κ x).1 (ρ κ x).2)
      (fun κ x => s (ρ κ x).1 (ρ κ x).2) c w (fun κ x => r (ρ κ x).1 (ρ κ x).2) (fun κ x => A (ρ κ x).1 (ρ κ x).2)
      (fun κ x => E (ρ κ x).1 (ρ κ x).2) s₀ t₀ (fun κ x => ω (ρ κ x).1 (ρ κ x).2) where
  shape :=
    { hb := h.shape.hb
      L_top := fun κ hκ => hρ.tendsto (d := fun κ x => (H κ x).L) hκ (h.shape.L_top κ hκ)
      side := fun κ hκ => hρ.ev (φ := fun κ x => Anderson3D.GapA.Sched.side (H κ x) (s κ x).val = c.b) hκ (h.shape.side κ hκ)
      R0 := fun κ hκ => hρ.ev (φ := fun κ x => Nat.ceil ((H κ x).clock (s κ x).val ^ (-Freedman.uPar)) = c.R0) hκ (h.shape.R0 κ hκ)
      buf := fun κ hκ => hρ.ev (φ := fun κ x => buf5 (H κ x) (s κ x).val = c.β) hκ (h.shape.buf κ hκ)
      cap := fun κ hκ => hρ.ev (φ := fun κ x => (I κ x).B = c.Bc) hκ (h.shape.cap κ hκ)
      alarm := fun κ hκ => hρ.ev (φ := fun κ x => Nat.ceil (10 * (H κ x).clock (s κ x).val ^ (-Freedman.chiPar)) = c.Ra) hκ
        (h.shape.alarm κ hκ)
      late := fun κ hκ => hρ.ev (φ := fun κ x => decide ((H κ x).lam > (H κ x).clock (s κ x).val ^ Freedman.aPar) = c.late) hκ
        (h.shape.late κ hκ)
      small := fun κ hκ => hρ.ev (φ := fun κ x => (H κ x).clock (s κ x).val ≤ schedTstar (I κ x).B) hκ (h.shape.small κ hκ) }
  clock :=
    { stage := fun κ hκ => hρ.ev (φ := fun κ x => (s κ x).val = s₀) hκ (h.clock.stage κ hκ)
      pos := h.clock.pos
      t := fun κ hκ => hρ.tendsto (d := fun κ x => (H κ x).clock (s κ x).val) hκ (h.clock.t κ hκ)
      pR := ⟨hρ.tame h.clock.pR.t, hρ.tame h.clock.pR.w, hρ.tame h.clock.pR.q, hρ.tame h.clock.pR.mag, hρ.tame h.clock.pR.σ⟩
      dcol := h.clock.dcol.imp fun d hd κ hκ => hρ.ev (φ := fun κ x => (P κ x).d_col = d) hκ (hd κ hκ) }
  damp := fun κ hκ => let ⟨c₀, h0, h1⟩ := h.damp κ hκ
    ⟨c₀, h0, hρ.tendsto (d := fun κ x => (P κ x).q * (H κ x).clock (s κ x).val * ((P κ x).c_r / 2)) hκ h1⟩
  fac := fun κ hκ => by
    filter_upwards [h.fac κ hκ, hρ κ hκ] with x h1 h2
    rw [h2]; exact h1
  pass := hρ.tame h.pass
  recs := fun z hz => hρ.rec (h.recs z hz)
  gap := fun hlt z hz κ hκ => let ⟨g, hg, h1⟩ := h.gap hlt z hz κ hκ
    ⟨g, hg, hρ.ev (φ := fun κ x => (r κ x (chartF I s κ x z)).site.kind = .auxiliary → (r κ x (chartF I s κ x z)).site.pending = false →
      g ≤ |(r κ x (chartF I s κ x z)).site.a|) hκ h1⟩
  seed := ⟨hρ.stable h.seed.seq, fun z => hρ.stable (h.seed.flip z), fun z => hρ.stable (h.seed.fin z)⟩
  entry := fun aux κ hκ => hρ.ev (φ := fun κ x => StoredEntry (cfgF I s w aux κ x) ((H κ x).clock (s κ x).val)⁻¹ (A κ x)
      (boxF I s w κ x) (E κ x) (entRec I s w r aux κ x) (fun i => (r κ x i).mass) fun i => decide (0 < (r κ x i).site.a)) hκ
    (h.entry aux κ hκ)

/-- **The chart may be assumed to be injective for all members.** -/
theorem TileIn.exists_good [∀ κ, NeBot (l κ)] (h : TileIn l C I s c w r A E s₀ t₀ ω) (hw : ∀ a, 0 ≤ w a) (hC : C.Nonempty) :
    ∃ ρ : ℝ → X → ℝ × X, (∀ κ x, Good (I (ρ κ x).1 (ρ κ x).2) (s (ρ κ x).1 (ρ κ x).2) c w) ∧ Unseen l C ρ :=
  exists_reindex (G := fun κ x => Good (I κ x) (s κ x) c w) (fun _ hκ => (h.shape.tile hw (nbox c w) hκ).mono fun _ hx => (hx false).inj) hC

/-- **The hypotheses for the first trial.** -/
theorem TileIn.trialW_first (h : TileIn l C I s c w r A E s₀ t₀ ω) (hw : ∀ a, 0 ≤ w a) (hg : ∀ κ x, Good (I κ x) (s κ x) c w) :
    TrialW l C (cfgF I s w false) (boxF I s w) E A (entRec I s w r false) (fun κ x i => (r κ x i).mass)
      (fun κ x i => decide (0 < (r κ x i).site.a)) ω (fun κ x => winE (hg κ x))
      (fun κ x => pD c w false (c.late && decide (1 ≤ s₀)) (cfgF I s w false κ x) (ω κ x) (winE (hg κ x)))
      (fun κ x => pRe (P κ x) (H κ x) (s κ x).val) t₀ :=
  trialW_ent h.shape hw hg h.clock h.recs h.gap false h.seed (h.entry false)

/-- **The hypotheses for the retry** with the seed `d`. -/
theorem TileIn.trialW_retry (h : TileIn l C I s c w r A E s₀ t₀ ω) (hw : ∀ a, 0 ≤ w a) (hg : ∀ κ x, Good (I κ x) (s κ x) c w)
    (d : ℕ → ℕ) :
    TrialW l C (cfgF I s w true) (boxF I s w) E A (entRec I s w r true) (fun κ x i => (r κ x i).mass)
      (fun κ x i => decide (0 < (r κ x i).site.a)) (fun κ x => auxOmega (cfgF I s w true κ x) (seqSeed (cfgF I s w true κ x) d))
      (fun κ x => winE (hg κ x))
      (fun κ x => pD c w true (c.late && decide (1 ≤ s₀)) (cfgF I s w true κ x)
        (auxOmega (cfgF I s w true κ x) (seqSeed (cfgF I s w true κ x) d)) (winE (hg κ x)))
      (fun κ x => pRe (P κ x) (H κ x) (s κ x).val) t₀ := by
  refine trialW_ent h.shape hw hg h.clock h.recs h.gap true (seedOn_aux _ ?_ d) (h.entry true)
  exact (stableOn_const (tileZ c.b w).card).congr fun κ hκ => (h.shape.tile hw (nbox c w) hκ).mono fun x hx => (hx true).num.symm

variable [∀ κ, NeBot (l κ)]

/-- **The cuts of the tile in the band are eventually constant.** The entering data may be those at any energies `E`. -/
theorem TileIn.cuts {u v : ℝ} {𝓔 : Set ℝ} (h : TileIn l C I s c w r A E s₀ t₀ ω) (hw : ∀ a, 0 ≤ w a) (hmesh : meshSet ⊆ 𝓔) (hu : -8 ≤ u)
    (hv : v ≤ 8) {Kg : ∀ κ x, Fin (H κ x).m → ℕ} {δg : ∀ κ x, Fin (H κ x).m → ℝ}
    (hc : CutOn l C H s (fun κ x => Kg κ x (s κ x)) fun κ x => δg κ x (s κ x)) (cell : ℝ → X → Set ℝ) :
    CutsBand l C u v 𝓔 fun κ x =>
      schedTsub (I κ x) (Kg κ x) (δg κ x) (s κ x) (tileK (I κ x) (s κ x) w) (r κ x) (cell κ x) := by
  have key : CutsOn l C fun κ x =>
      schedTsub (I κ x) (Kg κ x) (δg κ x) (s κ x) (tileK (I κ x) (s κ x) w) (r κ x) (cell κ x) := by
    rcases C.eq_empty_or_nonempty with hC | hC
    · subst hC
      exact ⟨∅, ∅, countable_empty, countable_empty, fun κ hκ => absurd hκ (notMem_empty κ)⟩
    obtain ⟨ρ, hg, hρ⟩ := h.exists_good hw hC
    have h' := h.reindex hρ
    have hc' : CutOn (P := fun κ x => P (ρ κ x).1 (ρ κ x).2) l C (fun κ x => H (ρ κ x).1 (ρ κ x).2) (fun κ x => s (ρ κ x).1 (ρ κ x).2)
        (fun κ x => Kg (ρ κ x).1 (ρ κ x).2 (s (ρ κ x).1 (ρ κ x).2)) fun κ x => δg (ρ κ x).1 (ρ κ x).2 (s (ρ κ x).1 (ρ κ x).2) :=
      { damp := h'.damp
        fac := h'.fac
        res := hρ.tame hc.res
        res_low := fun κ hκ => let ⟨g, hg, h1⟩ := hc.res_low κ hκ
          ⟨g, hg, hρ.ev (φ := fun κ x => g ≤ δg κ x (s κ x)) hκ h1⟩
        lev := hρ.stable hc.lev }
    have h1 := cutsOn_trial h'.shape hw hg h'.recs false (h'.trialW_first hw hg) hc'
    have h2 := cutsOn_trial h'.shape hw hg h'.recs true (h'.trialW_retry hw hg fun _ => 0) hc'
    exact (h1.union h2).congr fun κ hκ => (hρ.eq (fun κ x =>
      schedTsub (I κ x) (Kg κ x) (δg κ x) (s κ x) (tileK (I κ x) (s κ x) w) (r κ x) (cell κ x)) κ hκ).mono fun x e => e.symm
  exact cutsBand_mesh hmesh hu hv key fun κ x => (meshCuts_matCuts _ _ _ _ _).union (meshCuts_matCuts _ _ _ _ _)

end Tile

end

end Anderson3D.PrefixCommit
