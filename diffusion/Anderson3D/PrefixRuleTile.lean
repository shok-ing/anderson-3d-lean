import Anderson3D.PrefixRuleTest

/-!
# Decision and written records of two translated tiles

* `tests_shift`: the middle test of a stored trial.
* `first_cast`, `pickSeed_shift`: the first admissible retry seed.
* `tileDec_shift`: acceptance and retry seed.
* `tileOut_shift`: the records written by the tile.
* `tileRes_shift`: the same if the records agree on the box of the tile only.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapLoc
  Anderson3D.GapA.Exec AndersonTools
open scoped BigOperators Matrix

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l l' : ℕ}
variable {d : Torus3D H.L} {T : TileConfig P H s l} {T' : TileConfig P H s l'}

/-- **Acceptance.**  Two translated tiles with equal seeds and translated data give the same answer. -/
theorem tests_shift (hT : CfgM d T T') {ω : TileOmega P H T} {ω' : TileOmega P H T'} (hω : SeedM d ω ω')
    {B B' : Finset (Torus3D H.L)} (hB : Sh d B B') {rec rec' : Torus3D H.L → SiteData} (hr : ShF d rec rec')
    {mass mass' : Torus3D H.L → ℝ} (hm : ShF d mass mass') {sgn sgn' : Torus3D H.L → Bool} (hσ : ShF d sgn sgn')
    (E A : ℝ) : MidBound T' A (fun n => locRun T' B' E rec' mass' sgn' A n ω') ↔
      MidBound T A fun n => locRun T B E rec mass sgn A n ω := by
  have h := run_shift hT hω hB hr hm hσ E A
  exact trialBound_shift hT h (ports_shift hT hω E A h) A _ _ _ _

/-! ## The first admissible seed -/

/-- Seeds of `n` slots. -/
abbrev LexSeed (n : ℕ) : Type := Lex ((k : Fin n) → Fin (2 * (n - k.val)))

/-- Equal seeds. -/
def SeedEq {n n' : ℕ} (sd : LexSeed n) (sd' : LexSeed n') : Prop :=
  ∀ (k : Fin n) (k' : Fin n'), k'.val = k.val → (ofLex sd' k').val = (ofLex sd k).val

open Classical in
lemma first_cast {n n' : ℕ} (hn : n' = n) (q : LexSeed n → Prop) (q' : LexSeed n' → Prop)
    (hq : ∀ sd sd', SeedEq sd sd' → (q' sd' ↔ q sd)) :
    ((∃ sd, q' sd) ↔ ∃ sd, q sd) ∧ ∀ (hex : ∃ sd, q sd) (hex' : ∃ sd, q' sd),
      SeedEq (SweepCommit.firstAdmissibleAuxSeed q hex) (SweepCommit.firstAdmissibleAuxSeed q' hex') := by
  subst hn
  obtain rfl : q' = q := funext fun sd => propext (hq sd sd fun k k' h => by rw [Fin.ext h])
  exact ⟨Iff.rfl, fun _ _ k k' h => by rw [Fin.ext h]⟩

lemma seedM_aux {sd : AuxSeed T} {sd' : AuxSeed T'} (h : SeedEq (n := T.numSlots) (n' := T'.numSlots) sd sd') :
    SeedM d (auxOmega T sd) (auxOmega T' sd') := ⟨h, fun _ _ _ _ => rfl⟩

/-- Equal retry seeds. -/
def RetryM (d : Torus3D H.L) : Option (TileOmega P H T) → Option (TileOmega P H T') → Prop
  | none, none => True
  | some ω, some ω' => SeedM d ω ω'
  | _, _ => False

theorem pickSeed_shift (hT : CfgM d T T') {q : AuxSeed T → Prop} {q' : AuxSeed T' → Prop}
    (hq : ∀ sd sd', SeedM d (auxOmega T sd) (auxOmega T' sd') → (q' sd' ↔ q sd)) :
    RetryM d (pickSeed T q) (pickSeed T' q') := by
  classical
  obtain ⟨h1, h2⟩ := first_cast hT.num q q' fun sd sd' h => hq sd sd' (seedM_aux h)
  unfold pickSeed
  by_cases hex : ∃ sd, q sd
  · rw [dite_eq_left hex, dite_eq_left (h1.2 hex)]
    exact seedM_aux (h2 hex (h1.2 hex))
  · rw [dite_eq_right hex, dite_eq_right (mt h1.1 hex)]; trivial

/-! ## The decision -/

section Sweep

variable {Ω Ω' : Type} {sch : SweepSchedule P H Ω s} {sch' : SweepSchedule P H Ω' s}

/-- Two translated tiles of two schedules, with their retries and seeds. -/
structure TileM (d : Torus3D H.L) (sch : SweepSchedule P H Ω s) (sch' : SweepSchedule P H Ω' s) (k : Fin sch.nT)
    (k' : Fin sch'.nT) (ω : Ω) (ω' : Ω') : Prop where
  main : CfgM d (sch.cfg k) (sch'.cfg k')
  retry : CfgM d (sch.retryCfg k) (sch'.retryCfg k')
  seed : SeedM d (sch.seed k ω) (sch'.seed k' ω')
  A : sch'.A_pass = sch.A_pass

variable {k : Fin sch.nT} {k' : Fin sch'.nT} {ω : Ω} {ω' : Ω'}

lemma reject_shift {Q Q' : Finset (Torus3D H.L)} (hQ : Sh d Q Q') {rec rec' : Torus3D H.L → SiteData}
    (hr : ShF d rec rec') : ShF d (rejectRec Q rec) (rejectRec Q' rec') := fun x => by
  unfold rejectRec
  rw [hr x]; exact if_congr (and_congr (hQ x) Iff.rfl) rfl rfl

variable {B B' : Finset (Torus3D H.L)} {r r' : Torus3D H.L → SRec}

lemma site_shift (hr : ShF d r r') : ShF d (fun i => (r i).site) (fun i => (r' i).site) := fun x =>
  congrArg SRec.site (hr x)

lemma recMass_shift (hr : ShF d r r') : ShF d (fun i => (r i).mass) (fun i => (r' i).mass) := fun x =>
  congrArg SRec.mass (hr x)

lemma sign_shift (sg : ℝ → Bool) (hr : ShF d r r') : ShF d (fun i => sg (r i).site.a) (fun i => sg (r' i).site.a) :=
  fun x => congrArg (fun q : SRec => sg q.site.a) (hr x)

/-- **Equal decisions.** -/
theorem tileDec_shift (h : TileM d sch sch' k k' ω ω') (sg : ℝ → Bool) (hB : Sh d B B') (e : ℝ) (hr : ShF d r r') :
    (tileDec sch' sg k' B' e r' ω').accept = (tileDec sch sg k B e r ω).accept ∧
      RetryM d (tileDec sch sg k B e r ω).retry (tileDec sch' sg k' B' e r' ω').retry := by
  rw [tileDec_eq, tileDec_eq, h.A]
  refine ⟨decide_eq_decide.2 (tests_shift h.main h.seed hB (site_shift hr) (recMass_shift hr) (sign_shift sg hr) e _),
    pickSeed_shift h.retry fun sd sd' hs => ?_⟩
  exact tests_shift h.retry hs hB (reject_shift h.main.test (site_shift hr)) (recMass_shift hr) (sign_shift sg hr) e _

/-- **Translated written records.** -/
theorem tileOut_shift (h : TileM d sch sch' k k' ω ω') (sg : ℝ → Bool) (hB : Sh d B B') (e : ℝ) (hr : ShF d r r')
    {D : TileDecision sch k} {D' : TileDecision sch' k'} (ha : D'.accept = D.accept) (hs : RetryM d D.retry D'.retry) :
    ShF d (tileOut sch sg k B e r ω D) (tileOut sch' sg k' B' e r' ω' D') := fun x => by
  have hsite := site_shift hr
  have hmass := recMass_shift hr
  have hsg := sign_shift sg hr
  have hrej := reject_shift h.main.test hsite
  unfold tileOut
  rw [ha]
  by_cases h1 : D.accept = true
  · rw [ite_eq_left h1, ite_eq_left h1]
    have hrun := run_shift h.main h.seed hB hsite hmass hsg e sch.A_pass (sch.cfg k).numSlots
    have hp := preconvSet_shift h.main (locState_shift (s := s) hB hsite (H.clock s) (H.clock 0) e) x
    rw [h.A, h.main.num]
    dsimp only
    rw [hrun.site x, hrun.mass x, hr x]
    exact congrArg (fun b => SRec.mk _ _ ((r x).guard || b)) (decide_eq_decide.2 hp)
  · rw [ite_eq_right h1, ite_eq_right h1]
    obtain ⟨a, o⟩ := D
    obtain ⟨a', o'⟩ := D'
    dsimp only at hs ⊢
    cases o with
    | none => cases o' with
      | none => dsimp only; rw [hrej x, hr x]
      | some _ => exact hs.elim
    | some σ => cases o' with
      | none => exact hs.elim
      | some σ' =>
        have hrun := run_shift h.retry (show SeedM d σ σ' from hs) hB hrej hmass hsg e sch.A_pass
          (sch.retryCfg k).numSlots
        dsimp only
        rw [h.A, h.retry.num, hrun.site x, hrun.mass x, hr x]

/-- **One tile.**  If the records agree on the box of the tile, the decisions and the written records agree. -/
theorem tileRes_shift {D : SweepLoc sch} {D' : SweepLoc sch'} (h : TileM d sch sch' k k' ω ω') (hsg : D'.sg = D.sg)
    (hB : Sh d (D.B k) (D'.B k')) (e : ℝ) (hr : ∀ x ∈ D.B k, r' (x + d) = r x) :
    ((tileRes D' k' ω' r' e).1.accept = (tileRes D k ω r e).1.accept ∧
      RetryM d (tileRes D k ω r e).1.retry (tileRes D' k' ω' r' e).1.retry) ∧
    ShF d (tileRes D k ω r e).2 (tileRes D' k' ω' r' e).2 := by
  have h1 : ShF d r fun y => r (y - d) := fun x => by dsimp only; rw [add_sub_cancel_right]
  have h2 : tileRes D' k' ω' r' e = tileRes D' k' ω' (fun y => r (y - d)) e := tileRes_congr D' k' ω' (fun y hy => by
    obtain ⟨x, rfl⟩ := exists_shift d y
    rw [hr x ((hB x).1 hy), add_sub_cancel_right]) e
  rw [h2]
  have h3 := tileDec_shift h D.sg hB e h1
  refine ⟨by unfold tileRes; rw [hsg]; exact h3, fun x => ?_⟩
  unfold tileRes
  dsimp only
  rw [hsg, tileOut_shift h D.sg hB e h1 h3.1 h3.2 x]
  exact if_congr (hB x) rfl rfl

end Sweep

end

end Anderson3D.PrefixRule
