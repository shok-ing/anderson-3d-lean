import Anderson3D.PrefixClearAnchor
import Anderson3D.PrefixClearReplay
import Anderson3D.PrefixClearStage
import Anderson3D.PrefixStageRun

/-!
# Layers 7 and 8: the clearing step

`clearInput` : the clearing step keeps the form of the state, with no further hypothesis.
-/

namespace Anderson3D.PrefixClear

open Filter Topology Set Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapBIn Anderson3D.GapLoc Anderson3D.Multiscale
open Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixCommit Anderson3D.PrefixStage Anderson3D.BdryRun Anderson3D.Dens
open Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

/-! ## 1. The true sign of a finite pattern -/

/-- The parity of the flips of a finite pattern does not depend on the horizon. -/
lemma flips_stable (F : Finset (P3 × ℕ)) (z : P3) : ∃ (N : ℕ) (b : Bool), ∀ {m : ℕ} (f : Fin (m - 1) → Bool), N < m →
    (∀ n, f n = decide ((z, n.val) ∈ F)) → flipSuffixXor f 1 = b := by
  classical
  let g : ℕ → Bool := fun n => decide ((z, n) ∈ F)
  let S : ℕ → Bool := fun M => (List.range M).foldr (fun n acc => xor (g n) acc) false
  let N := (F.image Prod.snd).sup id + 1
  have hg : ∀ n, N ≤ n → g n = false := fun n hn => decide_eq_false fun h => by
    have h1 : n ≤ (F.image Prod.snd).sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd h)
    omega
  have hS : ∀ k, S (N + k) = S N := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (List.range (N + k + 1)).foldr _ false = _
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, hg _ (Nat.le_add_right N k)]
      exact ih
  refine ⟨N, S N, fun {m} f hm hf => ?_⟩
  have h1 : flipSuffixXor f 1 = S (m - 1) := by
    unfold flipSuffixXor
    change _ = (List.range (m - 1)).foldr (fun n acc => xor (g n) acc) false
    rw [← List.map_coe_finRange_eq_range, List.foldr_map]
    congr 1
    funext i acc
    rw [ite_eq_left (Nat.le_add_left 1 i.val), hf i]
  rw [h1, ← hS (m - 1 - N)]
  congr 1; omega

/-! ## 2. Balls in positions -/

/-- Positions at distance at most `ρ`. -/
def ballP (c : P3) (ρ : ℕ) : Finset P3 := (cube c ρ).filter fun z => d1 c z ≤ ρ

lemma ballP_dZ {c z : P3} {ρ : ℕ} (h : z ∈ ballP c ρ) : dZ c z ≤ ρ := mem_cube.1 (Finset.mem_filter.1 h).1

lemma ball_chart {L ρ : ℕ} [NeZero L] (hL : 18 * ρ < L) (c : P3) {A : Finset (Torus3D L)}
    (hA : ∀ x, x ∈ A ↔ torusL1Dist L (ph L c) x ≤ ρ) : A = (ballP c ρ).image (ph L) := by
  ext x
  rw [hA, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := exists_pos 0 h
    have hw' : w ∈ cube c ρ := mem_cube.2 hw
    exact ⟨w, Finset.mem_filter.2 ⟨hw', by rwa [chart_d1 0 hL (self_mem_cube c ρ) hw'] at h⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    rwa [chart_d1 0 hL (self_mem_cube c ρ) h1]

/-! ## 3. The clearing step -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β σ t₁ : ℝ}

/-- The true signs are eventually constant. -/
lemma trueSign_stable {qs : ℝ} {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} (h : Approach l C qs) {ω : Smp ha hab hb D N β σ t₁}
    {ξ : Pat} (hω : SampleOn l C ω ξ) {z : P3} (hz : ∀ i, 0 ≤ z i) : StableOn l C fun κ x => fullOmegaTrueSign (ω κ x) (ph x.d.H.L z) := by
  obtain ⟨M, b', h1⟩ := flips_stable ξ.2.1 z
  refine (stableOn_const (xor (decide (z ∈ ξ.1)) b')).congr fun κ hκ => ?_
  filter_upwards [hω.sign z hz κ hκ, hω.flip z hz κ hκ, (h.m κ hκ).eventually_gt_atTop M] with x h2 h3 h4
  unfold fullOmegaTrueSign reverseSignAt
  rw [h1 (m := x.d.H.m) (fun n => ω κ x (.inr (.inl (ph x.d.H.L z, n)))) h4 h3]
  exact congrArg (fun q => xor q b') h2.symm

/-- The clearing data of the members. -/
abbrev clearQ (s : ℕ) (_ : ℝ) (x : Mem ha hab hb D N β σ t₁) : ClearLoc x.d.Om (Torus3D x.d.H.L) :=
  clearLoc (x.d.p.P ha hab hb) x.d.H (PrivIx x.d.I) (PrivV x.d.I) x.d.p.B0 x.d.p.C₅ (stg s x)

lemma clearQ_ok (s : ℕ) (κ : ℝ) (x : Mem ha hab hb D N β σ t₁) : ClearLocOK (clearQ s κ x) (bandU a b) (bandV a b) :=
  clearLocOK (P := x.d.p.P ha hab hb) (H := x.d.H) x.d.p.B0 x.d.p.C₅ (stg s x)

lemma clrAt_eq (ω : Smp ha hab hb D N β σ t₁) (s : ℕ) : clrAt ω s =
    fun κ x => stepPair (clearLayer (clearQ s κ x)) (bandU a b) (bandV a b) (ω κ x) (midAt ω s κ x) := rfl

section Step

variable {qs : ℝ} {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {s ρ rc ri rn : ℕ}

/-- The numbers of the stage for the members. -/
abbrev MemNums (l : ℝ → Filter (Mem ha hab hb D N β σ t₁)) (C : Set ℝ) (s ρ rc ri rn : ℕ) : Prop :=
  StageNums (P := fun _ x => x.d.p.P ha hab hb) l C (bandU a b) (bandV a b) (fun _ x => x.d.H) (fun _ x => stg s x) (fun _ x => x.d.p.B0)
    (fun _ x => x.d.p.C₅) σ ρ rc ri rn

lemma ball_ev (hs : MemNums l C s ρ rc ri rn) (c : P3) : ∀ κ ∈ C, ∀ᶠ x in l κ,
    recBall x.d.H (stg s x) (ph x.d.H.L c) = (ballP c ρ).image (ph x.d.H.L) := fun κ hκ => by
  filter_upwards [hs.big (18 * ρ) κ hκ, hs.rad κ hκ] with x h1 h2
  exact ball_chart h1 c fun y => by rw [PrefixRule.mem_recBall_iff, h2.2.2.2]

lemma nb_ev (hs : MemNums l C s ρ rc ri rn) (z : P3) : ∀ κ ∈ C, ∀ᶠ x in l κ,
    (clearQ s κ x).nb' (ph x.d.H.L z) = (ballP z ρ).image (ph x.d.H.L) := fun κ hκ => by
  filter_upwards [hs.big (18 * ρ) κ hκ, hs.rad κ hκ] with x h1 h2
  refine ball_chart h1 z fun y => ?_
  unfold clearQ clearLoc
  dsimp only
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), PrefixRule.mem_recBall_iff, h2.2.2.2, ResetGeom.torusL1Dist_comm]

lemma far_nonneg {M : ℕ} {w : P3} (hw : w ∈ Far M) (i : Fin 3) : 0 ≤ w i := (Int.natCast_nonneg _).trans (hw i)

/-- The form of the test of an anchor, for the run. -/
lemma decForm_ev (h : Approach l C qs) (ω : Smp ha hab hb D N β σ t₁) (s : ℕ) (c : P3) {e : ℝ} (he : e ∈ Ioo (bandU a b) (bandV a b)) :
    ∀ κ ∈ C, ∀ᶠ x in l κ, e ∉ inA (P := x.d.p.P ha hab hb) (H := x.d.H) (stg s x) (midAt ω s κ x) c →
      DecForm (P := x.d.p.P ha hab hb) (H := x.d.H) x.d.p.B0 (stg s x) (midAt ω s κ x) c e := fun κ hκ =>
  ((h.m κ hκ).eventually_gt_atTop s).mono fun _ hx hU => decOK_mem ω hx he hU

/-- The input cuts of the anchor `c`, for the run. -/
lemma cuts_anchor (hs : MemNums l C s ρ rc ri rn) {ω : Smp ha hab hb D N β σ t₁} {M : ℕ} (hp : St l C M (midAt ω s)) {c : P3}
    (hfar : ∀ w, dZ c w ≤ ρ + ri + 1 → w ∈ Far M) :
    CutsBand l C (bandU a b) (bandV a b) (PrefixZero.cutSet (bandU a b) (bandV a b))
      fun κ x => inA (P := x.d.p.P ha hab hb) (H := x.d.H) (stg s x) (midAt ω s κ x) c := by
  have h1 : ∀ w ∈ ballP c ρ, CutsBand l C (bandU a b) (bandV a b) (PrefixZero.cutSet (bandU a b) (bandV a b))
      fun κ x => (midAt ω s κ x).1 (ph x.d.H.L w) := fun w hw => hp.cuts w (hfar w ((ballP_dZ hw).trans (by omega)))
  refine (CutsBand.biUnion (ballP c ρ) h1).congr fun κ hκ => (ball_ev hs c κ hκ).mono fun x hx => ?_
  unfold inA
  rw [hx]
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_image, exists_exists_and_eq_and]

/-- What is read around the anchor `c`, for the run. -/
lemma read_anchor (h : Approach l C qs) {ω : Smp ha hab hb D N β σ t₁} {ξ : Pat}
    (hω : SampleOn l C ω ξ) {M : ℕ} (hp : St l C M (midAt ω s)) {c : P3} (hfar : ∀ w, dZ c w ≤ ρ + ri + 1 → w ∈ Far M) :
    ∀ e ∈ PrefixZero.cutSet (bandU a b) (bandV a b), e ∈ Ioo (bandU a b) (bandV a b) →
      ReadOK (P := fun _ x => x.d.p.P ha hab hb) (H := fun _ x => x.d.H) l C (ρ + ri + 1) c e (midAt ω s) ω := by
  intro e he h'
  constructor
  · intro w hw
    exact hp.recs w (hfar w (mem_cube.1 hw)) e he h'
  · intro w hw
    exact trueSign_stable h hω (far_nonneg (hfar w (mem_cube.1 hw)))

/-- The law of the anchor `c`, for the run. -/
lemma law_anchor [∀ κ, NeBot (l κ)] (h : Approach l C qs) (hs : MemNums l C s ρ rc ri rn) {ω : Smp ha hab hb D N β σ t₁} {ξ : Pat}
    (hω : SampleOn l C ω ξ) {M : ℕ} (hp : St l C M (midAt ω s)) {c : P3} (hfar : ∀ w, dZ c w ≤ ρ + ri + 1 → w ∈ Far M) {z : P3}
    (hz : z ∈ cube c (ρ + ri + 1)) :
    AnchorLaw l C (bandU a b) (bandV a b) (PrefixZero.cutSet (bandU a b) (bandV a b)) (clearQ s) ω (fun _ x => ph x.d.H.L) c z (midAt ω s) := by
  have hd : ∀ e ∈ PrefixZero.cutSet (bandU a b) (bandV a b), e ∈ Ioo (bandU a b) (bandV a b) → ∀ κ ∈ C, ∀ᶠ x in l κ,
      e ∉ inA (P := x.d.p.P ha hab hb) (H := x.d.H) (stg s x) (midAt ω s κ x) c →
      DecForm (P := x.d.p.P ha hab hb) (H := x.d.H) x.d.p.B0 (stg s x) (midAt ω s κ x) c e := by
    intro e _ h'
    exact decForm_ev h ω s c h'
  have hr := read_anchor h hω hp hfar
  have hin := cuts_anchor hs hp hfar
  have h𝓔 := energies_cutSet (PrefixZero.band_lt ha hab hb).2.2
  generalize midAt ω s = p at hd hr hin ⊢
  exact anchorLaw h𝓔 hs hr hin hd hz

lemma inC_eq (ω : Smp ha hab hb D N β σ t₁) (s : ℕ) (c : P3) (κ : ℝ) (x : Mem ha hab hb D N β σ t₁) :
    inA (P := x.d.p.P ha hab hb) (H := x.d.H) (stg s x) (midAt ω s κ x) c = inC (clearQ s κ x) (midAt ω s κ x) (ph x.d.H.L c) := by
  unfold inA inC clearQ clearLoc
  rfl

/-- What the anchor `c` reads, for the run. -/
theorem mem_anchor [∀ κ, NeBot (l κ)] (h : Approach l C qs) (hs : MemNums l C s ρ rc ri rn) {ω : Smp ha hab hb D N β σ t₁} {ξ : Pat}
    (hω : SampleOn l C ω ξ) {M : ℕ} (hp : St l C M (midAt ω s)) {c : P3} (hfar : ∀ w, dZ c w ≤ ρ + ri + 1 → w ∈ Far M) {z : P3} (hz : dZ c z ≤ ρ) :
    CutsBand l C (bandU a b) (bandV a b) (PrefixZero.cutSet (bandU a b) (bandV a b))
        (fun κ x => inC (clearQ s κ x) (midAt ω s κ x) (ph x.d.H.L c)) ∧
      AnchorLaw l C (bandU a b) (bandV a b) (PrefixZero.cutSet (bandU a b) (bandV a b)) (clearQ s) ω (fun _ x => ph x.d.H.L) c z (midAt ω s) :=
  ⟨(cuts_anchor hs hp hfar).congr fun κ _ => .of_forall fun x => inC_eq ω s c κ x,
    law_anchor h hs hω hp hfar (mem_cube.2 (hz.trans (by omega)))⟩

/-- The clearing step for a given stage. -/
theorem clear_St [∀ κ, NeBot (l κ)] (h : Approach l C qs) (hs : MemNums l C s ρ rc ri rn) {ω : Smp ha hab hb D N β σ t₁} {ξ : Pat}
    (hω : SampleOn l C ω ξ) {M : ℕ} (hp : St l C M (midAt ω s)) : St l C (M + (ρ + (ρ + ri + 1))) (clrAt ω s) := by
  classical
  rw [clrAt_eq]
  exact clear_step (Q := clearQ s) (ω := ω) (f := ch0) (W := Far M) (p := midAt ω s) (energies_cutSet (PrefixZero.band_lt ha hab hb).2.2)
    (fun κ _ => .of_forall fun x => clearQ_ok s κ x) hp (σ := σ) hs.hσ (far_anti (Nat.le_add_right _ _))
    (fun z hz => trueSign_stable h hω (far_nonneg hz)) fun z hz => ⟨ballP z ρ, nb_ev hs z, fun c hc => mem_anchor h hs hω hp
      (fun w hw => far_of_dZ hz (dZ_triangle (ballP_dZ hc) hw)) (by rw [dZ_comm]; exact ballP_dZ hc)⟩

end Step

/-- **The clearing step keeps the form of the state.** -/
theorem clear_keeps : KeepsAt (ha := ha) (hab := hab) (hb := hb) (D := D) (N := N) (β := β) (σ := σ) (t₁ := t₁) midAt clrAt := by
  intro qs l C _ h s
  obtain ⟨ρ, rc, ri, rn, hs⟩ := stageNums_of h s
  exact ⟨ρ + (ρ + ri + 1), fun ω ξ hω M hp => clear_St h hs hω hp⟩

/-- **Layers 7 and 8.** -/
theorem clearInput (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : ClearInput ha hab hb :=
  ⟨fun _ _ => 1, fun _ _ => one_pos, fun _ => clear_keeps⟩

end

end Anderson3D.PrefixClear

