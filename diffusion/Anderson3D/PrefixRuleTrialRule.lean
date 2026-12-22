import Anderson3D.PrefixRuleTrialEnd
import Anderson3D.PrefixRuleTrialPortRun
import Anderson3D.PrefixRuleThr
import Anderson3D.PrefixCommitRun

/-!
# From the study of one trial to the output of the trials of a tile

* `SeedN N`, `firstS`, `retry_eq` : the seeds of a retry with `N` slots, independent of the horizon, and the first accepted one;
* `TileIn.stable_mid` : the middle test of the first trial and of every seed of the retry is stable;
* `TileIn.recOn_end` : the end record of every trial of the tile converges;
* `trialAt_of` : **the output `TrialOn` of the trials of a tile**: the first trial is accepted or not, there is an accepted seed or not, and
  the end records converge;
* `trialRule` : the statement `TrialRule` which `PrefixCommitRun` uses.
-/

namespace Anderson3D.PrefixCommit

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixRule
open Anderson3D.AugSweep Anderson3D.GapTrans
open AndersonTools

noncomputable section

/-! ## Seeds -/

/-- Seeds of a retry with `N` slots, in lexicographic order. -/
abbrev SeedN (N : ℕ) : Type := Lex ((k : Fin N) → Fin (2 * (N - k.val)))

/-- A seed as a sequence. -/
def extS {N : ℕ} (d : SeedN N) (k : ℕ) : ℕ := if hk : k < N then (ofLex d ⟨k, hk⟩).val else 0

lemma seqSeed_extS {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) (d : SeedN T.numSlots) :
    seqSeed T (extS d) = d := by
  refine funext fun k => Fin.ext ?_
  change min (extS d k.val) _ = _
  unfold extS
  rw [dite_eq_left k.isLt]
  have h : (ofLex d k).val < 2 * (T.numSlots - k.val) := (ofLex d k).isLt
  exact min_eq_left (show (ofLex d k).val ≤ _ by omega)

open Classical in
/-- The first seed with a property. -/
def firstS {S : Type*} [Fintype S] [LinearOrder S] (Q : S → Prop) : Option S :=
  if h : ∃ d, Q d then some (SweepCommit.firstAdmissibleAuxSeed Q h) else none

open Classical in
/-- **The search over the seeds of the horizon is a search over a fixed set.** -/
theorem retry_eq {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) {N : ℕ} (hN : T.numSlots = N)
    (Q : AuxSeed T → Prop) : (if h : ∃ sd, Q sd then some (auxOmega T (SweepCommit.firstAdmissibleAuxSeed Q h)) else none) =
      (firstS fun d : SeedN N => Q (seqSeed T (extS d))).map fun d => auxOmega T (seqSeed T (extS d)) := by
  subst hN
  simp only [seqSeed_extS]
  unfold firstS
  split_ifs <;> rfl

/-! ## The trials of a tile -/

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} {w : Fin 3 → ℤ}
  {r : ∀ κ x, Torus3D (H κ x).L → SRec} {A E : ℝ → X → ℝ} {e : ℝ} {s₀ : ℕ} {t₀ : ℝ → ℝ}

/-- Sample of the retry with the seed `d`. -/
abbrev omR (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m) (w : Fin 3 → ℤ) (d : ℕ → ℕ) :
    ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w true κ x) := fun κ x =>
  auxOmega (cfgF I s w true κ x) (seqSeed (cfgF I s w true κ x) d)

/-- Stored trial of the tile at `w`. -/
abbrev runF (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m) (w : Fin 3 → ℤ) (r : ∀ κ x, Torus3D (H κ x).L → SRec)
    (A E : ℝ → X → ℝ) (aux : Bool) (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w aux κ x)) (κ : ℝ) (x : X) (n : ℕ) :
    TileExecState (P κ x) (H κ x) (cfgF I s w aux κ x) :=
  locRun (cfgF I s w aux κ x) (boxF I s w κ x) (E κ x) (entRec I s w r aux κ x) (fun i => (r κ x i).mass)
    (fun i => decide (0 < (r κ x i).site.a)) (A κ x) n (ω κ x)

/-- End record of a trial at the position `z`. -/
abbrev endF (I : ∀ κ x, SchedInp (P κ x) (H κ x)) (s : ∀ κ x, Fin (H κ x).m) (w : Fin 3 → ℤ) (r : ∀ κ x, Torus3D (H κ x).L → SRec)
    (A E : ℝ → X → ℝ) (aux : Bool) (ω : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w aux κ x)) (z : Fin 3 → ℤ) (κ : ℝ) (x : X) : SRec :=
  ⟨eraseExact ((runF I s w r A E aux ω κ x (cfgF I s w aux κ x).numSlots).curSt.site (chartF I s κ x z)),
    (runF I s w r A E aux ω κ x (cfgF I s w aux κ x).numSlots).portMass (chartF I s κ x z), false⟩

section Trials

variable {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w false κ x)} [∀ κ, NeBot (l κ)]

/-- **The middle test of a trial of a tile is stable.** -/
theorem TileIn.stable_mid (h : TileIn l C I s c w r A E s₀ t₀ ω) (hw : ∀ a, 0 ≤ w a)
    (hg : ∀ κ x, Good (I κ x) (s κ x) c w) (hE : TameOn l C E)
    {aux : Bool} {ω' : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w aux κ x)} {p : ℝ → X → TrD (Win c w)} {pR : ℝ → X → TrR}
    (h' : TrialW l C (cfgF I s w aux) (boxF I s w) E A (entRec I s w r aux) (fun κ x i => (r κ x i).mass)
      (fun κ x i => decide (0 < (r κ x i).site.a)) ω' (fun κ x => winE (hg κ x)) p pR t₀) :
    StQ l C fun κ x => MidBound (cfgF I s w aux κ x) (A κ x) (runF I s w r A E aux ω' κ x) := by
  have hX := h.trialX hw hg hE h'
  refine hX.stable_mid (fun κ hκ => ⟨by linarith [(h.fac_mem hκ).1], (h.fac_mem hκ).2⟩) h.fac (fun i => ?_) (h.thrOn hw h.clock.dcol aux)
    (h.portLim hw hg hX)
  refine (stableOn_const (decide (i.1 ∈ enlZ (tileZ c.b w) c.casc))).congr fun κ hκ => ?_
  filter_upwards [h.shape.tile hw (nbox c w) hκ] with x hx
  refine decide_eq_decide.2 ?_
  rw [(hx aux).K0, Finset.mem_image]
  constructor
  · exact fun h => ⟨i.1, h, rfl⟩
  · rintro ⟨z, hz, h2⟩
    have hz' : z ∈ nbox c w := enlZ_mono _ ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_succ _))) hz
    exact hg κ x hz' i.2 h2 ▸ hz

/-- **The end record of a trial of a tile converges.** -/
theorem TileIn.recOn_end (h : TileIn l C I s c w r A E s₀ t₀ ω) (hg : ∀ κ x, Good (I κ x) (s κ x) c w)
    {aux : Bool} {ω' : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w aux κ x)} {p : ℝ → X → TrD (Win c w)} {pR : ℝ → X → TrR}
    (h' : TrialW l C (cfgF I s w aux) (boxF I s w) E A (entRec I s w r aux) (fun κ x i => (r κ x i).mass)
      (fun κ x i => decide (0 < (r κ x i).site.a)) ω' (fun κ x => winE (hg κ x)) p pR t₀) {z : Fin 3 → ℤ} (hz : z ∈ nbox c w) :
    RecOn l C (endF I s w r A E aux ω' z) := by
  refine h'.recOn_end (fun i => ?_) ⟨z, hz⟩
  refine (h.recs i.1 i.2).sign.congr fun κ _ => .of_forall fun x => ?_
  change _ = sgnR (entRec I s w r aux κ x (chartF I s κ x i.1))
  unfold sgnR
  rw [entRec_kind, entRec_a]

end Trials

open Classical in
/-- **The output of the trials of a tile.** -/
theorem trialAt_of [∀ κ, NeBot (l κ)] {ω : ∀ κ x, FullOmega (H κ x).L (H κ x).m (PrivIx (I κ x)) (PrivV (I κ x))} (hw : ∀ a, 0 ≤ w a)
    (hg : ∀ κ x, Good (I κ x) (s κ x) c w) (h : TileIn l C I s c w r A (fun _ _ => e) s₀ t₀ (seedF I A s w ω)) :
    TrialAt l C I A s c w e r ω := by
  set N := (tileZ c.b w).card
  have hN : ∀ κ ∈ C, ∀ᶠ x in l κ, (cfgF I s w true κ x).numSlots = N := fun κ hκ =>
    (h.shape.tile hw (nbox c w) hκ).mono fun x hx => (hx true).num
  let dec := fun κ x => tileDec (schF I A s κ x) (fun a => decide (0 < a)) (tileK (I κ x) (s κ x) w) (boxF I s w κ x) e (r κ x) (ω κ x)
  let QR : SeedN N → ℝ → X → Prop := fun d κ x =>
    MidBound (cfgF I s w true κ x) (A κ x) (runF I s w r A (fun _ _ => e) true (omR I s w (extS d)) κ x)
  let sel : ℝ → X → Option (SeedN N) := fun κ x => firstS fun d => QR d κ x
  have hret : ∀ κ ∈ C, ∀ᶠ x in l κ, (dec κ x).retry = (sel κ x).map fun d => omR I s w (extS d) κ x := fun κ hκ =>
    (hN κ hκ).mono fun x hx => retry_eq (cfgF I s w true κ x) hx fun sd =>
      MidBound (cfgF I s w true κ x) (A κ x) fun n => locRun (cfgF I s w true κ x) (boxF I s w κ x) e (entRec I s w r true κ x)
        (fun i => (r κ x i).mass) (fun i => decide (0 < (r κ x i).site.a)) (A κ x) n (auxOmega (cfgF I s w true κ x) sd)
  have hsel : StableOn l C sel := by
    have h1 : ∀ d, StQ l C (QR d) := fun d => h.stable_mid hw hg (.const e) (h.trialW_retry hw hg (extS d))
    refine ((StableOn.pi fun d => (h1 d).dec).map fun q : SeedN N → Bool => firstS fun d => q d = true).congr
      fun κ _ => .of_forall fun x => ?_
    simp only [decide_eq_true_eq]
    rfl
  have hN' : ∀ z ∈ enlZ (tileZ c.b w) c.test, z ∈ nbox c w := fun z hz => test_sub_nbox c w hz
  refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact (h.stable_mid hw hg (.const e) (h.trialW_first hw hg)).dec.congr fun _ _ => .of_forall fun _ => rfl
  · refine ((hsel.map Option.isSome).congr fun κ hκ => (hret κ hκ).mono fun x hx => ?_).mono fun κ hκ => hκ.1
    change (sel κ x).isSome = (dec κ x).retry.isSome
    rw [hx]
    cases sel κ x <;> rfl
  · exact (h.recOn_end hg (h.trialW_first hw hg) (hN' z hz)).mono fun κ hκ => hκ.1
  · let G : Option (SeedN N) → ℝ → X → SRec := fun o κ x => match o with
      | some d => endF I s w r A (fun _ _ => e) true (omR I s w (extS d)) z κ x
      | none => voidRec
    have h1 : RecOn l C fun κ x => G (sel κ x) κ x := by
      refine PrefixRule.recOn_bind hsel fun o => ?_
      cases o with
      | none => exact recOn_const _
      | some d => exact (h.recOn_end hg (h.trialW_retry hw hg (extS d)) (hN' z hz)).mono fun κ hκ => hκ.1
    refine (h1.mono fun κ hκ => hκ.1.1).congr fun κ hκ => (hret κ hκ.1.1).mono fun x hx => ?_
    change G (sel κ x) κ x = retryRec _ _ _ _ _ _ (dec κ x).retry _
    rw [hx]
    cases sel κ x <;> rfl

/-- **The law of one trial**, for every family. -/
theorem trialRule (X : Type*) : TrialRule X := fun hw hg h => trialAt_of hw hg h

end

end Anderson3D.PrefixCommit
