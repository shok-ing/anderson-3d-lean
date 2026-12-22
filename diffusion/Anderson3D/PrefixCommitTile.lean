import Anderson3D.PrefixCommitCuts
import Anderson3D.PrefixResetForm

/-!
# The records written by one tile, along the limit

One energy `e`, one tile. `TrialOn` is what the study of the trials gives: the acceptance test and the existence of a retry are
stable, and the end records of the accepted trial and of the chosen retry have the form `RecOn`, each on the factors where it is used.

* `RecOn.ite` : case distinction for records;
* `recOn_reject` : the records of a tile without an accepted trial;
* `stableOn_preconv` : the guard flag;
* `recOn_tileOut` : the records written by the tile.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.PrefixTree Anderson3D.PrefixLim
open AndersonTools

noncomputable section

variable {X Z : Type*} {l : ℝ → Filter X} {C C' : Set ℝ}

/-! ## 1. Records -/

lemma StableOn.ite' {S : Type*} {d : ℝ → X → Bool} (h : StableOn l C d) {F G : ℝ → X → S}
    (hF : StableOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = true} F) (hG : StableOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = false} G) :
    StableOn l C fun κ x => if d κ x = true then F κ x else G κ x := by
  refine StableOn.bind (G := fun s κ x => if s = true then F κ x else G κ x) h fun s => ?_
  cases s
  · simpa using hG
  · simpa using hF

/-- **Case distinction for records.** -/
theorem recOn_ite {d : ℝ → X → Bool} (h : StableOn l C d) {r r' : ℝ → X → SRec}
    (hr : RecOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = true} r) (hr' : RecOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = false} r') :
    RecOn l C fun κ x => if d κ x = true then r κ x else r' κ x := by
  constructor
  · simpa only [apply_ite SRec.site, apply_ite SiteData.kind] using StableOn.ite' h hr.kind hr'.kind
  · simpa only [apply_ite SRec.site, apply_ite SiteData.pending] using StableOn.ite' h hr.pending hr'.pending
  · simpa only [apply_ite SRec.guard] using StableOn.ite' h hr.guard hr'.guard
  · refine (StableOn.ite' h hr.sign hr'.sign).congr fun κ _ => Eventually.of_forall fun x => ?_
    split_ifs <;> rfl
  · simpa only [apply_ite SRec.site, apply_ite SiteData.a] using TameOn.ite h hr.a hr'.a
  · simpa only [apply_ite SRec.site, apply_ite SiteData.ℓ] using TameOn.ite h hr.ell hr'.ell
  · simpa only [apply_ite SRec.site, apply_ite SiteData.rStored] using TameOn.ite h hr.rStored hr'.rStored
  · simpa only [apply_ite SRec.mass] using TameOn.ite h hr.mass hr'.mass

/-- Another guard flag. -/
lemma _root_.Anderson3D.PrefixLim.RecOn.withGuard {r : ℝ → X → SRec} (h : RecOn l C r) {g : ℝ → X → Bool} (hg : StableOn l C g) :
    RecOn l C fun κ x => ⟨(r κ x).site, (r κ x).mass, g κ x⟩ :=
  ⟨h.kind, h.pending, hg, h.sign, h.a, h.ell, h.rStored, h.mass⟩

/-- Case distinction over a countable set of values. -/
theorem recOn_bind {S : Type*} {K : Set S} {d : ℝ → X → S} (h : StableIn l C K d) (hK : K.Countable) {G : S → ℝ → X → SRec}
    (hG : ∀ s ∈ K, RecOn l {κ ∈ C | ∀ᶠ x in l κ, d κ x = s} (G s)) : RecOn l C fun κ x => G (d κ x) κ x where
  kind := h.bindOn hK (G := fun s κ x => (G s κ x).site.kind) fun s hs => (hG s hs).kind
  pending := h.bindOn hK (G := fun s κ x => (G s κ x).site.pending) fun s hs => (hG s hs).pending
  guard := h.bindOn hK (G := fun s κ x => (G s κ x).guard) fun s hs => (hG s hs).guard
  sign := h.bindOn hK (G := fun s κ x => PrefixRule.sgnR (G s κ x).site) fun s hs => (hG s hs).sign
  a := h.bindTame hK (G := fun s κ x => (G s κ x).site.a) fun s hs => (hG s hs).a
  ell := h.bindTame hK (G := fun s κ x => (G s κ x).site.ℓ) fun s hs => (hG s hs).ell
  rStored := h.bindTame hK (G := fun s κ x => (G s κ x).site.rStored) fun s hs => (hG s hs).rStored
  mass := h.bindTame hK (G := fun s κ x => (G s κ x).mass) fun s hs => (hG s hs).mass

lemma recOn_const (q : SRec) : RecOn l C fun _ _ => q :=
  ⟨stableOn_const _, stableOn_const _, stableOn_const _, stableOn_const _, .const _, .const _, .const _, .const _⟩

/-- **Records after a rejected trial.** -/
theorem recOn_reject {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)} {Q : ∀ κ x, Finset (Torus3D (H κ x).L)}
    {r : ∀ κ x, Torus3D (H κ x).L → SRec} {y : ∀ κ x, Torus3D (H κ x).L} (hQ : ∀ κ ∈ C, ∀ᶠ x in l κ, y κ x ∈ Q κ x)
    (h : RecOn l C fun κ x => r κ x (y κ x)) :
    RecOn l C fun κ x => ⟨eraseExact (rejectRec (Q κ x) (fun i => (r κ x i).site) (y κ x)), (r κ x (y κ x)).mass,
      (r κ x (y κ x)).guard⟩ := by
  have key : RecOn l C fun κ x => ⟨{ (r κ x (y κ x)).site with
      pending := if (r κ x (y κ x)).site.kind = .terminal then (r κ x (y κ x)).site.pending else true }, (r κ x (y κ x)).mass,
      (r κ x (y κ x)).guard⟩ :=
    ⟨h.kind, (h.kind.prodMk h.pending).map fun q => if q.1 = .terminal then q.2 else true, h.guard, h.sign, h.a, h.ell,
      h.rStored, h.mass⟩
  have key' : RecOn l C fun κ x => ⟨eraseExact { (r κ x (y κ x)).site with
      pending := if (r κ x (y κ x)).site.kind = .terminal then (r κ x (y κ x)).site.pending else true }, (r κ x (y κ x)).mass,
      (r κ x (y κ x)).guard⟩ :=
    ⟨key.kind, key.pending, key.guard, key.sign, key.a, key.ell, key.rStored, key.mass⟩
  refine key'.congr fun κ hκ => (hQ κ hκ).mono fun x hx => ?_
  unfold rejectRec
  by_cases hk : (r κ x (y κ x)).site.kind = .terminal
  · rw [ite_eq_left hk, ite_eq_right fun h' => h'.2 hk]
  · rw [ite_eq_right hk, ite_eq_left ⟨hx, hk⟩]

/-! ## 2. The guard flag -/

section Guard

variable {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)} {s m : ℝ → X → ℕ} {T : ∀ κ x, TileConfig (P κ x) (H κ x) (s κ x) (m κ x)}
  {B : ∀ κ x, Finset (Torus3D (H κ x).L)} {f : ∀ κ x, Z → Torus3D (H κ x).L} {t t₀ : ℝ → X → ℝ} {e : ℝ → X → ℝ}
  {r : ∀ κ x, Torus3D (H κ x).L → SRec}

/-- **The preconverted set** at the position `z`; `G` are the positions within the guard distance. -/
theorem stableOn_preconv {z : Z} {G : Finset Z} (hz : z ∈ G) (haux : StableOn l C fun κ x => (T κ x).allAux)
    (hQ : StableOn l C fun κ x => decide (f κ x z ∈ (T κ x).Q_tile))
    (hG : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ y, ResetGeom.torusLinfDist (H κ x).L (f κ x z) y ≤ 10 * (T κ x).B_cap * (T κ x).R0 ↔
      ∃ w ∈ G, y = f κ x w)
    (hB : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ w ∈ G, f κ x w ∈ B κ x) (hr : ∀ w ∈ G, RecOn l C fun κ x => r κ x (f κ x w)) :
    StableOn l C fun κ x => decide (f κ x z ∈ (T κ x).preconvSet
      (locState (B κ x) (s κ x) (t κ x) (t₀ κ x) (e κ x) fun i => (r κ x i).site)) := by
  classical
  have h1 : StableOn l C fun κ x (w : G) => ((r κ x (f κ x w)).site.kind, (r κ x (f κ x w)).site.pending) :=
    StableOn.pi fun w => (hr w w.2).kind.prodMk (hr w w.2).pending
  refine ((haux.prodMk hQ).prodMk h1).map (fun q : (Bool × Bool) × (G → SiteKind × Bool) => decide (q.1.2 = true ∧
    if q.1.1 = true then (q.2 ⟨z, hz⟩).1 ≠ .terminal else ((q.2 ⟨z, hz⟩).1 ≠ .terminal ∧ (q.2 ⟨z, hz⟩).2 = true) ∨
      ((q.2 ⟨z, hz⟩).1 ≠ .terminal ∧ ∃ w, (q.2 w).1 ≠ .terminal ∧ (q.2 w).2 = true))) |>.congr fun κ hκ => ?_
  filter_upwards [hG κ hκ, hB κ hκ] with x h2 h3
  obtain ⟨st, hst⟩ : ∃ st, st = locState (B κ x) (s κ x) (t κ x) (t₀ κ x) (e κ x) fun i => (r κ x i).site := ⟨_, rfl⟩
  have hsite : ∀ w ∈ G, st.site (f κ x w) = { (r κ x (f κ x w)).site with rExact := (r κ x (f κ x w)).site.rStored } :=
    fun w hw => by rw [hst]; exact ite_eq_left (h3 w hw)
  have hact : ∀ w ∈ G, f κ x w ∈ st.activeSet ↔ (r κ x (f κ x w)).site.kind ≠ .terminal := fun w hw => by
    simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, hsite w hw]
  have hpen : ∀ w ∈ G, f κ x w ∈ st.pendingSet ↔ (r κ x (f κ x w)).site.kind ≠ .terminal ∧ (r κ x (f κ x w)).site.pending = true :=
    fun w hw => by simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and, hsite w hw]
  rw [← hst]
  refine decide_eq_decide.2 ?_
  unfold TileConfig.preconvSet
  have hgu : f κ x z ∈ (T κ x).guardSet st ↔ (r κ x (f κ x z)).site.kind ≠ .terminal ∧ ∃ w : G,
      (r κ x (f κ x w)).site.kind ≠ .terminal ∧ (r κ x (f κ x w)).site.pending = true := by
    unfold TileConfig.guardSet
    rw [Finset.mem_filter, hact z hz]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨p, hp, hd⟩
      obtain ⟨w, hw, rfl⟩ := (h2 p).1 hd
      exact ⟨⟨w, hw⟩, (hpen w hw).1 hp⟩
    · rintro ⟨w, hw⟩
      exact ⟨_, (hpen w w.2).2 hw, (h2 _).2 ⟨w, w.2, rfl⟩⟩
  cases (T κ x).allAux
  · simp only [Bool.false_eq_true, ite_false, Finset.mem_inter, Finset.mem_union, hpen z hz, hgu, decide_eq_true_eq]
  · simp only [ite_true, Finset.mem_inter, hact z hz, decide_eq_true_eq]

end Guard

/-! ## 3. The records of the tile -/

section Tile

variable {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)} {Ω : ℝ → X → Type} {s : ℝ → X → ℕ}
  (sch : ∀ κ x, SweepSchedule (P κ x) (H κ x) (Ω κ x) (s κ x)) (sg : ℝ → X → ℝ → Bool) (k : ∀ κ x, Fin (sch κ x).nT)
  (B : ∀ κ x, Finset (Torus3D (H κ x).L)) (e : ℝ) (r : ∀ κ x, Torus3D (H κ x).L → SRec) (ω : ∀ κ x, Ω κ x)

/-- End record of the first trial at one site, without the guard flag. -/
def firstRec {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (sg : ℝ → Bool) (k : Fin sch.nT)
    (B : Finset (Torus3D H.L)) (e : ℝ) (r : Torus3D H.L → SRec) (ω : Ω) (i : Torus3D H.L) : SRec :=
  let fin := locRun (sch.cfg k) B e (fun i => (r i).site) (fun i => (r i).mass) (fun i => sg (r i).site.a) sch.A_pass
    (sch.cfg k).numSlots (sch.seed k ω)
  ⟨eraseExact (fin.curSt.site i), fin.portMass i, false⟩

/-- End record of the retry with the seed `ω'`. -/
def retryRec {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (sg : ℝ → Bool) (k : Fin sch.nT)
    (B : Finset (Torus3D H.L)) (e : ℝ) (r : Torus3D H.L → SRec) (ω' : Option (TileOmega P H (sch.retryCfg k))) (i : Torus3D H.L) :
    SRec :=
  match ω' with
  | some ω' =>
    let fin := locRun (sch.retryCfg k) B e (rejectRec (sch.cfg k).Q_test fun i => (r i).site) (fun i => (r i).mass)
      (fun i => sg (r i).site.a) sch.A_pass (sch.retryCfg k).numSlots ω'
    ⟨eraseExact (fin.curSt.site i), fin.portMass i, false⟩
  | none => voidRec

/-- **Output of the trials of one tile along the limit**, at the energy `e` and the entering records `r`, for the positions `N`. -/
structure TrialOn (l : ℝ → Filter X) (C : Set ℝ) (N : Finset Z) (f : ∀ κ x, Z → Torus3D (H κ x).L) : Prop where
  accept : StableOn l C fun κ x => (tileDec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x)).accept
  retry : StableOn l {κ ∈ C | ∀ᶠ x in l κ, (tileDec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x)).accept = false}
    fun κ x => (tileDec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x)).retry.isSome
  first : ∀ z ∈ N, RecOn l {κ ∈ C | ∀ᶠ x in l κ, (tileDec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x)).accept = true}
    fun κ x => firstRec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x) (f κ x z)
  second : ∀ z ∈ N, RecOn l {κ ∈ {κ ∈ C | ∀ᶠ x in l κ, (tileDec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x)).accept = false} |
      ∀ᶠ x in l κ, (tileDec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x)).retry.isSome = true}
    fun κ x => retryRec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x)
      (tileDec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x)).retry (f κ x z)

variable {sch sg k B e r ω}

/-- **The records written by the tile.** -/
theorem recOn_tileOut {N : Finset Z} {f : ∀ κ x, Z → Torus3D (H κ x).L} (h : TrialOn sch sg k B e r ω l C N f) {z : Z}
    (hz : z ∈ N) (hQ : ∀ κ ∈ C, ∀ᶠ x in l κ, f κ x z ∈ ((sch κ x).cfg (k κ x)).Q_test)
    (hr : RecOn l C fun κ x => r κ x (f κ x z))
    (hg : StableOn l C fun κ x => decide (f κ x z ∈ ((sch κ x).cfg (k κ x)).preconvSet
      (locState (B κ x) (s κ x) ((H κ x).clock (s κ x)) ((H κ x).clock 0) e fun i => (r κ x i).site))) :
    RecOn l C fun κ x => tileOut (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x)
      (tileDec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x)) (f κ x z) := by
  refine (recOn_ite h.accept ((h.first z hz).withGuard (((hr.guard.prodMk hg).map fun q => q.1 || q.2).mono fun _ hκ => hκ.1))
    (recOn_ite h.retry ((h.second z hz).withGuard (hr.guard.mono fun _ hκ => hκ.1.1))
      ((recOn_reject hQ hr).mono fun _ hκ => hκ.1.1))).congr fun κ _ => Eventually.of_forall fun x => ?_
  dsimp only
  generalize tileDec (sch κ x) (sg κ x) (k κ x) (B κ x) e (r κ x) (ω κ x) = d
  obtain ⟨a, o⟩ := d
  cases a
  · cases o with
    | none => rfl
    | some ω' => rfl
  · rfl

end Tile

end

end Anderson3D.PrefixCommit
