import Anderson3D.PrefixZeroMesh
import Anderson3D.PrefixResetForm
import Anderson3D.VarStepData

/-!
# Stage 0 along the limit

`d κ x` are the data of stored runs, one family for each factor `κ`. Used of the horizons (`ZeroLim`): the factor is `κ`, the torus
grows, and the first clock converges to a positive number `t₀`, the same for all `κ`.

* `r0_lim` : the exact start value converges, at energies which converge inside the band, for every `κ`; the limit does not depend on
  `κ`.
* `stable_initCuts`, `cutsOn_zero` : the finite set of the initial cuts is eventually constant.
* `tame_r0Hat`, `tame_r0Hat_mid` : the rounded table converges at an energy, and at the representative of its cell.
* `recOn_zero` : the record of every site at the start of the run has the form `RecOn`. With `cutsOn_zero` this is the base case of the
  induction over the stages.
* `cutSet` : a countable set, closed under midpoints, which contains the initial cuts and all cuts of the later steps (`meshSet`). The
  initial cuts are dyadic in the band, not in `[-8, 8]`, so `meshSet` alone is not enough.
-/

namespace Anderson3D.PrefixZero

open Filter Topology Set
open Anderson3D Anderson3D.StageState Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixGreen Anderson3D.Stage0Discharge
open Anderson3D.GapLoc Anderson3D.VarStep
open AndersonTools

noncomputable section

/-! ## One countable set for all cuts -/

/-- Rational combinations of `1`, `u`, `v`. -/
def cutSet (u v : ℝ) : Set ℝ := range fun p : ℚ × ℚ × ℚ => (p.1 : ℝ) + p.2.1 * u + p.2.2 * v

lemma countable_cutSet (u v : ℝ) : (cutSet u v).Countable := countable_range _

lemma left_mem_cutSet (u v : ℝ) : u ∈ cutSet u v := ⟨(0, 1, 0), by simp⟩

lemma right_mem_cutSet (u v : ℝ) : v ∈ cutSet u v := ⟨(0, 0, 1), by simp⟩

lemma half_mem_cutSet {u v a b : ℝ} (ha : a ∈ cutSet u v) (hb : b ∈ cutSet u v) : (a + b) / 2 ∈ cutSet u v := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨p', rfl⟩ := hb
  refine ⟨((p.1 + p'.1) / 2, (p.2.1 + p'.2.1) / 2, (p.2.2 + p'.2.2) / 2), ?_⟩
  push_cast
  ring

lemma dyad_subset_cutSet (u v : ℝ) : dyad u v ⊆ cutSet u v := by
  rintro _ ⟨p, rfl⟩
  refine ⟨(0, 1 - p.1 / 2 ^ p.2, p.1 / 2 ^ p.2), ?_⟩
  push_cast
  ring

lemma meshSet_subset_cutSet (u v : ℝ) : meshSet ⊆ cutSet u v := by
  intro c hc
  obtain ⟨n, k, rfl⟩ := mem_iUnion.1 hc
  refine ⟨(-8 + 16 * k / 2 ^ n, 0, 0), ?_⟩
  unfold GreedyCuts.mesh
  push_cast
  ring

/-- Representative energies for cuts in `cutSet` lie in `cutSet`. -/
theorem mid_mem_cutSet {u v : ℝ} {F : Finset ℝ} (hF : (F : Set ℝ) ⊆ cutSet u v) (E : ℝ) : mid u v F E ∈ cutSet u v :=
  mid_mem (left_mem_cutSet u v) (right_mem_cutSet u v) (fun _ ha _ hb => half_mem_cutSet ha hb) hF E

/-! ## The start of the run -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {X : Type*} {l : ℝ → Filter X} {C : Set ℝ}
  {d : ℝ → X → RuleData ha hab hb} {t₀ : ℝ}

/-- What stage 0 needs of the horizons. -/
structure ZeroLim (l : ℝ → Filter X) (C : Set ℝ) (d : ℝ → X → RuleData ha hab hb) (t₀ : ℝ) : Prop where
  pos : C ⊆ Ioi 0
  kap : ∀ κ ∈ C, ∀ᶠ x in l κ, (d κ x).H.κ.val = κ
  side : ∀ κ ∈ C, Tendsto (fun x => (d κ x).H.L) (l κ) atTop
  clk : ∀ κ ∈ C, Tendsto (fun x => (d κ x).H.clock 0) (l κ) (𝓝 t₀)
  t₀_pos : 0 < t₀

lemma ZeroLim.mono {C' : Set ℝ} (h : ZeroLim l C d t₀) (hC : C' ⊆ C) : ZeroLim l C' d t₀ :=
  ⟨hC.trans h.pos, fun κ hκ => h.kap κ (hC hκ), fun κ hκ => h.side κ (hC hκ), fun κ hκ => h.clk κ (hC hκ), h.t₀_pos⟩

/-- The band of the run. -/
lemma band_lt (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : -6 < bandU a b ∧ bandV a b < 6 ∧ bandU a b < bandV a b :=
  let h := bandUV_spec ha hab hb
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩

lemma initCuts_eq (e : RuleData ha hab hb) :
    e.S0.initCuts = gridCuts (bandU a b) (bandV a b) (lev e.H.κ (bandU a b) (bandV a b) (e.H.clock 0)) :=
  meshCuts_eq _ _ _ _

lemma r0Hat_eq (e : RuleData ha hab hb) (E : ℝ) :
    e.S0.r0Hat E = e.S0.r0 (sample (bandU a b) (bandV a b) (lev e.H.κ (bandU a b) (bandV a b) (e.H.clock 0)) E) :=
  meshApprox_eq e.H.κ (bandU a b) (bandV a b) (e.H.clock 0) e.S0.r0 E

/-- The record at the start. -/
lemma run_zero (e : RuleData ha hab hb) (ω : e.Om) (E : ℝ) (x : Torus3D e.H.L) :
    (e.run (bandU a b) (bandV a b) ω 0).1 x = e.S0.initCuts ∧
      (e.run (bandU a b) (bandV a b) ω 0).2 E x =
        ⟨⟨.coupled, 0, 1 / 4, 0, e.S0.r0Hat (repOf (bandU a b) (bandV a b) (cellOf e.S0.initCuts E)), false, 0⟩, 1, false⟩ :=
  ⟨rfl, rfl⟩

/-- The start data of the run are those of `mkStage0StartData`. -/
lemma S0_spec (e : RuleData ha hab hb) : ∃ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
    e.S0 = mkStage0StartData (e.p.P ha hab hb) e.H h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 := by
  let P := e.p.P ha hab hb
  have hδ : 0 < bandDelta P.u P.v := bandDelta_pos P.hu_gt P.hv_lt
  exact ⟨e.ht0,
    (by change stage0mR (bandDelta P.u P.v) / 2 ≤ stage0mR (bandDelta P.u P.v)
        linarith [stage0mR_pos hδ]),
    (by change 2 * stage0MR ≤ 4 * stage0MR; unfold stage0MR; norm_num),
    (by change (1 / 2 : ℝ) ≤ 999 / 1000; norm_num),
    (by change (1001 / 1000 : ℝ) ≤ 2; norm_num),
    (by change stage0mR (bandDelta P.u P.v) / (8 * stage0MR ^ 2) ≤
          stage0mR (bandDelta P.u P.v) / (4 * stage0MR ^ 2)
        have := stage0mR_pos hδ; unfold stage0MR
        exact div_le_div_of_nonneg_left this.le (by positivity) (by norm_num)),
    (by change (stage0mR (bandDelta P.u P.v))⁻¹ ≤ 2 * (stage0mR (bandDelta P.u P.v))⁻¹
        have := inv_pos.mpr (stage0mR_pos hδ); linarith),
    (by change (9 / 10 : ℝ) ≤ 95 / 100; norm_num),
    (by change stage0Csp ≤ 2 * stage0Csp; unfold stage0Csp stage0Cdec; norm_num),
    (by change stage0CbroadLo (bandDelta P.u P.v) / 2 ≤ stage0CbroadLo (bandDelta P.u P.v)
        linarith [stage0CbroadLo_pos hδ]),
    (by change stage0CbroadHi (bandDelta P.u P.v) ≤ 2 * stage0CbroadHi (bandDelta P.u P.v)
        have := (stage0CbroadLo_pos hδ).le.trans (stage0Cbroad_le hδ); linarith),
    (by change stage0Csharp (bandDelta P.u P.v) ≤ 2 * stage0Csharp (bandDelta P.u P.v)
        linarith [stage0Csharp_pos hδ]),
    rfl⟩

variable [∀ κ, NeBot (l κ)]

/-- **The exact start value converges**, for every factor, with a limit which does not depend on the factor. -/
theorem r0_lim (h : ZeroLim l C d t₀) {E : ℝ → X → ℝ} {E₀ : ℝ} (hE₀ : E₀ ∈ Ioo (bandU a b) (bandV a b)) {κ : ℝ} (hκ : κ ∈ C)
    (hE : Tendsto (E κ) (l κ) (𝓝 E₀)) :
    Tendsto (fun x => (d κ x).S0.r0 (E κ x)) (l κ) (𝓝 (startLim (bandDelta (bandU a b) (bandV a b)) t₀ E₀)) := by
  obtain ⟨h1, h2, -⟩ := band_lt ha hab hb
  have h3 : t₀ ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b)) :=
    le_of_tendsto (h.clk κ hκ) (Eventually.of_forall fun x => (d κ x).ht0)
  exact r0_tendsto (P := fun x => (d κ x).p.P ha hab hb) (H := fun x => (d κ x).H) h1 h2 hE₀ h.t₀_pos h3 (fun _ => rfl)
    (fun _ => rfl) (h.side κ hκ) (h.clk κ hκ) hE (S := fun x => (d κ x).S0) fun x => S0_spec (d κ x)

/-- The level of the mesh of the run. -/
lemma stable_level (h : ZeroLim l C d t₀) :
    StableOn l C fun κ x => lev (d κ x).H.κ (bandU a b) (bandV a b) ((d κ x).H.clock 0) :=
  stable_lev h.pos h.kap h.t₀_pos h.clk (band_lt ha hab hb).2.2

/-- **The initial cuts are eventually constant.** -/
theorem stable_initCuts (h : ZeroLim l C d t₀) : StableOn l C fun κ x => (d κ x).S0.initCuts :=
  ((stable_level h).map fun n => gridCuts (bandU a b) (bandV a b) n).congr fun κ _ => Eventually.of_forall fun x =>
    (initCuts_eq (d κ x)).symm

lemma initCuts_subset (e : RuleData ha hab hb) : (e.S0.initCuts : Set ℝ) ⊆ cutSet (bandU a b) (bandV a b) := by
  rw [initCuts_eq]
  exact (gridCuts_subset_dyad _).trans (dyad_subset_cutSet _ _)

/-- The rounded table at an energy which depends on the level only. -/
theorem tame_r0Hat_level (h : ZeroLim l C d t₀) {e : ℕ → ℝ} (he : ∀ n, e n ∈ Ioo (bandU a b) (bandV a b)) :
    TameOn l C fun κ x => (d κ x).S0.r0Hat (e (lev (d κ x).H.κ (bandU a b) (bandV a b) ((d κ x).H.clock 0))) := by
  refine (TameOn.at_stable (stable_level h) countable_univ (fun _ _ => Eventually.of_forall fun _ => mem_univ _)
    (G := fun n κ x => (d κ x).S0.r0 (sample (bandU a b) (bandV a b) n (e n))) fun n _ => ?_).congr
      fun κ _ => Eventually.of_forall fun x => (r0Hat_eq (d κ x) _).symm
  exact tame_of_lim fun κ hκ => r0_lim h (E := fun _ _ => sample (bandU a b) (bandV a b) n (e n)) (sample_mem_Ioo n (he n)) hκ
    tendsto_const_nhds

/-- **The rounded table converges** at every energy of the band. -/
theorem tame_r0Hat (h : ZeroLim l C d t₀) {E : ℝ} (hE : E ∈ Ioo (bandU a b) (bandV a b)) :
    TameOn l C fun κ x => (d κ x).S0.r0Hat E := tame_r0Hat_level h (e := fun _ => E) fun _ => hE

/-- The rounded table at an eventually constant energy, for instance at a representative after later cuts. -/
theorem tame_r0Hat_stable (h : ZeroLim l C d t₀) {E : ℝ → X → ℝ} (hE : StableOn l C E) {K : Set ℝ} (hK : K.Countable)
    (hEK : ∀ κ ∈ C, ∀ᶠ x in l κ, E κ x ∈ K ∩ Ioo (bandU a b) (bandV a b)) : TameOn l C fun κ x => (d κ x).S0.r0Hat (E κ x) :=
  TameOn.at_stable hE (hK.mono inter_subset_left) hEK (G := fun e κ x => (d κ x).S0.r0Hat e) fun _ he => tame_r0Hat h he.2

/-- The rounded table at the representative of the cell of `E`. -/
theorem tame_r0Hat_mid (h : ZeroLim l C d t₀) {E : ℝ} (hE : E ∈ Ioo (bandU a b) (bandV a b)) :
    TameOn l C fun κ x => (d κ x).S0.r0Hat (repOf (bandU a b) (bandV a b) (cellOf (d κ x).S0.initCuts E)) := by
  refine (tame_r0Hat_level h (e := fun n => mid (bandU a b) (bandV a b) (gridCuts (bandU a b) (bandV a b) n) E)
    fun n => mid_mem_Ioo hE).congr fun κ _ => Eventually.of_forall fun x => ?_
  rw [repOf_eq_mid _ hE, initCuts_eq]

/-! ## The base case -/

/-- **The cuts at the start.** -/
theorem cutsOn_zero (h : ZeroLim l C d t₀) (ω : ∀ κ x, (d κ x).Om) (z : ∀ κ x, Torus3D (d κ x).H.L) :
    CutsOn l C fun κ x => ((d κ x).run (bandU a b) (bandV a b) (ω κ x) 0).1 (z κ x) := by
  refine ((cellOn_of_stable (stable_level h)).map fun n => (gridCuts (bandU a b) (bandV a b) n).filter fun c => |c| ≤ 8).congr
    fun κ _ => Eventually.of_forall fun x => ?_
  dsimp only
  rw [(run_zero (d κ x) (ω κ x) 0 (z κ x)).1, initCuts_eq]

/-- The cuts at the start lie in the countable set `cutSet`. -/
theorem zero_subset_cutSet (e : RuleData ha hab hb) (ω : e.Om) (z : Torus3D e.H.L) :
    ((e.run (bandU a b) (bandV a b) ω 0).1 z : Set ℝ) ⊆ cutSet (bandU a b) (bandV a b) := initCuts_subset e

/-- **The records at the start**, at every site and every energy of the band. -/
theorem recOn_zero (h : ZeroLim l C d t₀) (ω : ∀ κ x, (d κ x).Om) (z : ∀ κ x, Torus3D (d κ x).H.L) {E : ℝ}
    (hE : E ∈ Ioo (bandU a b) (bandV a b)) :
    RecOn l C fun κ x => ((d κ x).run (bandU a b) (bandV a b) (ω κ x) 0).2 E (z κ x) := by
  have h1 : RecOn l C fun κ x => (⟨⟨.coupled, 0, 1 / 4, 0,
      (d κ x).S0.r0Hat (repOf (bandU a b) (bandV a b) (cellOf (d κ x).S0.initCuts E)), false, 0⟩, 1, false⟩ : SRec) :=
    ⟨stableOn_const _, stableOn_const _, stableOn_const _,
      ⟨∅, countable_empty, fun _ _ _ => ⟨false, Eventually.of_forall fun _ => decide_eq_false fun h => lt_irrefl _ h.2⟩⟩,
      TameOn.const _, TameOn.const _,
      tame_r0Hat_mid h hE, TameOn.const _⟩
  exact h1.congr fun κ _ => Eventually.of_forall fun x => (run_zero (d κ x) (ω κ x) E (z κ x)).2.symm

end

end Anderson3D.PrefixZero
