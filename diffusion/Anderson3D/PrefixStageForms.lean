import Anderson3D.PrefixStageBase
import Anderson3D.DiffuLocRun
import Anderson3D.PrefixZeroStart
import Anderson3D.PrefixRuleSign

/-!
# The parts of the limit law, in the form in which they are used

The four statements below are what the study of the single layers must give. Common to all: the family of horizons and factors
(`Approach l C qs`), samples which show a finite pattern (`SampleOn l C ω ξ`), the chart with root `0`, the countable set
`𝓔 = cutSet (bandU a b) (bandV a b)` of energies, and the form `StateOn` of cuts and records at the positions `Far M`.

* `SweepInput` : one tile of a sweep (layers 1 to 3 and 5), as `SweepLaw`;
* `ResetInput₁`, `ResetInput₂` : the two stored resets (layers 5 and 6);
* `ClearInput` : the clearing step (layers 7 and 8);
* `MarkInput` : at an energy which is good for all horizons the local marks converge if the stored records do.

In the layers the loss `r` of positions is given before the sample, since the root must not depend on the pattern.
-/

namespace Anderson3D.PrefixStage

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Sched Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.Multiscale Anderson3D.VarStep
open Anderson3D.PrefixTree Anderson3D.PrefixCommit Anderson3D.PrefixLim Anderson3D.BdryRun Anderson3D.DiffuEx Anderson3D.AugSweep
open Anderson3D.Diffu
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β σ t₁ : ℝ}

/-! ## 1. The states of one stage -/

/-- The data of the stored run of a member. -/
abbrev Mem.RL (x : Mem ha hab hb D N β σ t₁) : RunLoc fun s : Fin x.d.H.m => sched (privFam x.d.I) (aPass3 x.d.p.Cin) stageSign s :=
  schedRunLoc (privFam x.d.I) (aPass3 x.d.p.Cin) x.d.p.B0 x.d.p.C₅ (stdStored x.d.I (x.d.p.q * crB a b) x.d.p.D x.d.p.D) x.d.S0

/-- Samples for all factors and members. -/
abbrev Smp (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (D N : ℕ) (β σ t₁ : ℝ) : Type :=
  ∀ (_ : ℝ) (x : Mem ha hab hb D N β σ t₁), x.d.Om

variable (ω : Smp ha hab hb D N β σ t₁) (s : ℕ) (κ : ℝ) (x : Mem ha hab hb D N β σ t₁)

/-- Cuts and records after `s` stages. -/
def runAt : Pr x.d.H := x.d.run (bandU a b) (bandV a b) (ω κ x) s

/-- After the sweep of stage `s`. -/
def sweptAt : Pr x.d.H := sweepPre (x.RL.sweep (stg s x)) (bandU a b) (bandV a b) (ω κ x) (runAt ω s κ x)
  (sched (privFam x.d.I) (aPass3 x.d.p.Cin) stageSign (stg s x)).order.length

/-- After the first reset. -/
def midAt : Pr x.d.H :=
  stepPair ((x.RL.reset1 (stg s x)).layer x.d.Om promote) (bandU a b) (bandV a b) (ω κ x) (sweptAt ω s κ x)

/-- After the clearing step. -/
def clrAt : Pr x.d.H := stepPair (clearLayer (x.RL.clear (stg s x))) (bandU a b) (bandV a b) (ω κ x) (midAt ω s κ x)

/-- After the second reset. -/
def rstAt : Pr x.d.H :=
  stepPair ((x.RL.reset2 (stg s x)).layer x.d.Om id) (bandU a b) (bandV a b) (ω κ x) (clrAt ω s κ x)

/-- The chart with root `0`. -/
abbrev ch0 (_ : ℝ) (x : Mem ha hab hb D N β σ t₁) : (Fin 3 → ℤ) → Torus3D x.d.H.L := coordChart 0 0

/-- **The form of a state** at the positions `Far M`. -/
def St (l : ℝ → Filter (Mem ha hab hb D N β σ t₁)) (C : Set ℝ) (M : ℕ) (p : ∀ (_ : ℝ) (x : Mem ha hab hb D N β σ t₁), Pr x.d.H) : Prop :=
  StateOn l C (bandU a b) (bandV a b) (PrefixZero.cutSet (bandU a b) (bandV a b)) (Far M) ch0 p

/-! ## 2. The layers -/

/-- A statement for all sequences whose first clocks are below a threshold which depends on `D` and `N` (and the band) only. The
threshold `t₁` of the clocks is chosen after `D` and `N`. -/
def Below (F : ℕ → ℕ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ τ : ℕ → ℕ → ℝ, (∀ D N, 0 < τ D N) ∧ ∀ {D N : ℕ} {β σ t₁ : ℝ}, t₁ ≤ τ D N → F D N β σ t₁

/-- The statement about the tiles of a sweep at fixed parameters. -/
def SweepAt (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (D N : ℕ) (β σ t₁ : ℝ) : Prop :=
  ∀ {qs : ℝ} {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} [∀ κ, NeBot (l κ)], Approach l C qs →
    ∀ (s : ℕ) (c : ShapeConst), StageShape l C (fun _ x => x.d.I) (fun _ x => stg s x) c →
      ∀ (ω : Smp ha hab hb D N β σ t₁) (ξ : Pat), SampleOn l C ω ξ → ∀ M : ℕ, St l C M (runAt ω s) →
        SweepLaw l C (bandU a b) (bandV a b) (PrefixZero.cutSet (bandU a b) (bandV a b)) (fun _ x => x.d.I) (fun _ x => stg s x) c
          (fun _ x => aPass3 x.d.p.Cin)
          (fun _ x => (stdStored x.d.I (x.d.p.q * crB a b) x.d.p.D x.d.p.D).tsub (stg s x)) ω (runAt ω s)

/-- States of the run during a stage. -/
abbrev StageSt (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (D N : ℕ) (β σ t₁ : ℝ) : Type :=
  Smp ha hab hb D N β σ t₁ → ℕ → ∀ (_ : ℝ) (x : Mem ha hab hb D N β σ t₁), Pr x.d.H

/-- One layer of stage `s` keeps the form of the state, at the cost of `r` positions, at fixed parameters. -/
def KeepsAt (p p' : StageSt ha hab hb D N β σ t₁) : Prop :=
  ∀ {qs : ℝ} {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} [∀ κ, NeBot (l κ)], Approach l C qs →
    ∀ s : ℕ, ∃ r : ℕ, ∀ (ω : Smp ha hab hb D N β σ t₁) (ξ : Pat), SampleOn l C ω ξ → ∀ M : ℕ,
      St l C M (p ω s) → St l C (M + r) (p' ω s)

/-- **Layers 1 to 3 and 5: the tiles of a sweep.** -/
def SweepInput (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : Prop := Below fun D N β σ t₁ => SweepAt ha hab hb D N β σ t₁

/-- **Layers 5 and 6: the first reset.** -/
def ResetInput₁ (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : Prop :=
  Below fun D N β σ t₁ => KeepsAt (ha := ha) (hab := hab) (hb := hb) (D := D) (N := N) (β := β) (σ := σ) (t₁ := t₁) sweptAt midAt

/-- **Layers 7 and 8: the clearing step.** -/
def ClearInput (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : Prop :=
  Below fun D N β σ t₁ => KeepsAt (ha := ha) (hab := hab) (hb := hb) (D := D) (N := N) (β := β) (σ := σ) (t₁ := t₁) midAt clrAt

/-- **Layers 5 and 6: the second reset.** -/
def ResetInput₂ (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : Prop :=
  Below fun D N β σ t₁ => KeepsAt (ha := ha) (hab := hab) (hb := hb) (D := D) (N := N) (β := β) (σ := σ) (t₁ := t₁) clrAt rstAt

/-- The four statements at fixed parameters. -/
def Layers (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (D N : ℕ) (β σ t₁ : ℝ) : Prop :=
  SweepAt ha hab hb D N β σ t₁ ∧ KeepsAt (ha := ha) (hab := hab) (hb := hb) (D := D) (N := N) (β := β) (σ := σ) (t₁ := t₁) sweptAt midAt ∧
    KeepsAt (ha := ha) (hab := hab) (hb := hb) (D := D) (N := N) (β := β) (σ := σ) (t₁ := t₁) midAt clrAt ∧ KeepsAt (ha := ha) (hab := hab) (hb := hb) (D := D) (N := N) (β := β) (σ := σ) (t₁ := t₁) clrAt rstAt

/-! ## 3. The marks -/

/-- A stored record converges along one filter. -/
structure RecLim {ι : Type*} (l : Filter ι) (r : ι → SRec) : Prop where
  kind : ∃ k, ∀ᶠ n in l, (r n).site.kind = k
  pending : ∃ k, ∀ᶠ n in l, (r n).site.pending = k
  sign : ∃ k, ∀ᶠ n in l, PrefixRule.sgnR (r n).site = k
  a : ∃ y, Tendsto (fun n => (r n).site.a) l (𝓝 y)
  ell : ∃ y, Tendsto (fun n => (r n).site.ℓ) l (𝓝 y)
  rStored : ∃ y, Tendsto (fun n => (r n).site.rStored) l (𝓝 y)

/-- **The local marks converge** if the stored records at the positions which they read converge. It is asked only for pairs `R`, `Q`
with bounds along the iterates (`StageTame`); `exists_locX` delivers such pairs. -/
def MarkInput (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : Prop :=
  ∀ {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ} (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M), β < 1 →
    ∀ E : ℝ, (∀ n, E ∈ goodE S n) → ∀ (w : ∀ n, (S.z n).Om) (j R Q : ℕ), StageTame S j R Q → ∀ (z : Fin 3 → ℤ) (i : MarkIx),
      (∀ v, dZ z v ≤ markReach R Q i → RecLim atTop fun n => stRecs S n (w n) j E (coordChart 0 0 v)) →
        ∃ y : ℂ, Tendsto (fun n => locMark (recEnv ((S.z n).H.clock j) E (stRecs S n (w n) j E)) R Q (coordChart 0 0 z) i)
          atTop (𝓝 y)

end

end Anderson3D.PrefixStage
