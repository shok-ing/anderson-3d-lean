import Anderson3D.PrefixStageForms

/-!
# All stages: the form of the state, and one countable set of factors

* `state_zero` : the state at the start has the form `St`, by the study of stage 0.
* `state_all` : from the four statements about the layers, the state after `s` stages has the form `St` at the positions `Far M`,
  where `M` depends on `s` only, not on the pattern of the sample.
* `exists_T` : **one countable set `T` of factors**, for all patterns, stages, positions and energies, outside which the stored records
  converge.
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

/-! ## 1. Stage 0 -/

lemma energies_cutSet {u v : ℝ} (h : u < v) : Energies u v (PrefixZero.cutSet u v) :=
  ⟨h, PrefixZero.countable_cutSet u v, PrefixZero.left_mem_cutSet u v, PrefixZero.right_mem_cutSet u v,
    fun _ h1 _ h2 => PrefixZero.half_mem_cutSet h1 h2⟩

section Start

variable {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ}

/-- Stage `0` along the approach. -/
theorem Approach.zeroLim (h : Approach l C qs) : PrefixZero.ZeroLim l C (fun _ x => x.d) (σ ^ 2) where
  pos := fun κ hκ => lt_trans (by norm_num) (h.sub hκ).1
  kap := h.kap
  side := h.L
  clk := fun κ hκ => by simpa using h.clock hκ 0
  t₀_pos := pow_pos h.σ_pos 2

lemma RL_ok (x : Mem ha hab hb D N β σ t₁) : RunLocOK x.RL (bandU a b) (bandV a b) :=
  schedRunLocOK _ _ _ _ (stdStored_ok x.d.I _ _ _) _

lemma runAt_const (ω : Smp ha hab hb D N β σ t₁) (s : ℕ) (κ : ℝ) (x : Mem ha hab hb D N β σ t₁) :
    NodeConst (runAt ω s κ x).1 (runAt ω s κ x).2 := runPair_const (ω κ x) (RL_ok x) s

variable [∀ κ, NeBot (l κ)]

/-- **The start.** -/
theorem state_zero (h : Approach l C qs) (ω : Smp ha hab hb D N β σ t₁) : St l C 0 (runAt ω 0) := by
  have hz := h.zeroLim
  refine ⟨fun z _ => ?_, fun z _ e _ he => ?_, fun κ _ => .of_forall fun x => runAt_const ω 0 κ x⟩
  · obtain ⟨B, hB, h1⟩ := PrefixZero.stable_initCuts hz
    refine ⟨B, hB, fun κ hκ hn => ?_⟩
    obtain ⟨F, hF⟩ := h1 κ hκ hn
    refine ⟨bandF (bandU a b) (bandV a b) F, ?_, hF.mono fun x hx => ?_⟩
    · obtain ⟨x, hx⟩ := hF.exists
      have hx : x.d.S0.initCuts = F := hx
      intro c hc
      have h2 : c ∈ F := (Finset.mem_filter.1 hc).1
      exact PrefixZero.initCuts_subset x.d (by rw [hx]; exact h2)
    · have hx : x.d.S0.initCuts = F := hx
      change bandF (bandU a b) (bandV a b) x.d.S0.initCuts = _
      rw [hx]
  · exact PrefixZero.recOn_zero hz (fun κ x => ω κ x) (fun κ x => ch0 κ x z) he

end Start

/-! ## 2. One stage -/

section Step

variable {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ}

lemma St.congr {M : ℕ} {p p' : ∀ (_ : ℝ) (x : Mem ha hab hb D N β σ t₁), Pr x.d.H} (h : St l C M p)
    (he : ∀ κ ∈ C, ∀ᶠ x in l κ, p κ x = p' κ x) : St l C M p' :=
  ⟨fun z hz => (h.cuts z hz).congr fun κ hκ => (he κ hκ).mono fun x hx => by rw [hx],
    fun z hz e he' h' => (h.recs z hz e he' h').congr fun κ hκ => (he κ hκ).mono fun x hx => by rw [hx],
    fun κ hκ => by filter_upwards [he κ hκ, h.const κ hκ] with x h1 h2; rw [← h1]; exact h2⟩

/-- The state after stage `s` is the state after the second reset, eventually. -/
lemma runAt_succ (h : Approach l C qs) (ω : Smp ha hab hb D N β σ t₁) (s : ℕ) {κ : ℝ} (hκ : κ ∈ C) :
    ∀ᶠ x in l κ, rstAt ω s κ x = runAt ω (s + 1) κ x := by
  filter_upwards [(h.m κ hκ).eventually_gt_atTop s, h.clear_ev s hκ] with x h1 h2
  have h3 : runAt ω (s + 1) κ x = stagePair x.RL (bandU a b) (bandV a b) (ω κ x) ⟨s, h1⟩ (runAt ω s κ x) :=
    runPair_succ (D := x.RL) (u := bandU a b) (v := bandV a b) (ω κ x) ⟨s, h1⟩
  rw [h3]
  unfold stagePair rstAt clrAt midAt sweptAt
  rw [stg_val h1, ite_eq_left (show s + 1 ≤ x.d.H.J_clear from h2)]
  rfl

variable [∀ κ, NeBot (l κ)]

omit [∀ κ, NeBot (l κ)] in
/-- One threshold for the four statements. -/
theorem exists_layers (hS : SweepInput ha hab hb) (h1 : ResetInput₁ ha hab hb) (hC : ClearInput ha hab hb) (h2 : ResetInput₂ ha hab hb) :
    Below fun D N β σ t₁ => Layers ha hab hb D N β σ t₁ := by
  obtain ⟨τ₁, p₁, g₁⟩ := hS
  obtain ⟨τ₂, p₂, g₂⟩ := h1
  obtain ⟨τ₃, p₃, g₃⟩ := hC
  obtain ⟨τ₄, p₄, g₄⟩ := h2
  refine ⟨fun D N => min (min (τ₁ D N) (τ₂ D N)) (min (τ₃ D N) (τ₄ D N)),
    fun D N => lt_min (lt_min (p₁ D N) (p₂ D N)) (lt_min (p₃ D N) (p₄ D N)), fun {D N β σ t₁} ht => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact g₁ (ht.trans ((min_le_left _ _).trans (min_le_left _ _)))
  · exact g₂ (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  · exact g₃ (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact g₄ (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- **All stages.** The positions do not depend on the pattern. -/
theorem state_all (hL : Layers ha hab hb D N β σ t₁) (h : Approach l C qs) (s : ℕ) :
    ∃ M : ℕ, ∀ (ω : Smp ha hab hb D N β σ t₁) (ξ : Pat), SampleOn l C ω ξ → St l C M (runAt ω s) := by
  obtain ⟨hS, h1, hC, h2⟩ := hL
  induction s with
  | zero => exact ⟨0, fun ω _ _ => state_zero h ω⟩
  | succ s ih =>
    obtain ⟨M, ih⟩ := ih
    obtain ⟨c, hc⟩ := h.stageShape s
    obtain ⟨r₁, g1⟩ := h1 h s
    obtain ⟨r₂, g2⟩ := hC h s
    obtain ⟨r₃, g3⟩ := h2 h s
    refine ⟨M + schedNc * c.margin + r₁ + r₂ + r₃, fun ω ξ hω => ?_⟩
    have hp := ih ω ξ hω
    have h3 : St l C (M + schedNc * c.margin) (sweptAt ω s) :=
      sweep_state (energies_cutSet (PrefixZero.band_lt ha hab hb).2.2) hc
        (fun κ _ => .of_forall fun x => (stdStored_ok x.d.I _ _ _).tsub (stg s x)) hp (hS h s c hc ω ξ hω M hp)
    exact (g3 ω ξ hω _ (g2 ω ξ hω _ (g1 ω ξ hω _ h3))).congr fun κ hκ => runAt_succ h ω s hκ

end Step

/-! ## 3. One countable set of factors -/

section Records

variable {ι ι' : Type*} {f : Filter ι} {f' : Filter ι'} {r r' : ι → SRec}

lemma RecLim.congr (h : RecLim f r) (he : ∀ᶠ n in f, r' n = r n) : RecLim f r' := by
  obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩, ⟨k₆, h₆⟩, ⟨y₃, h₃⟩, ⟨y₄, h₄⟩, ⟨y₅, h₅⟩⟩ := h
  exact ⟨⟨k₁, by filter_upwards [h₁, he] with n e1 e2; rw [e2]; exact e1⟩,
    ⟨k₂, by filter_upwards [h₂, he] with n e1 e2; rw [e2]; exact e1⟩,
    ⟨k₆, by filter_upwards [h₆, he] with n e1 e2; rw [e2]; exact e1⟩,
    ⟨y₃, h₃.congr' (he.mono fun n e => by dsimp only; rw [e])⟩, ⟨y₄, h₄.congr' (he.mono fun n e => by dsimp only; rw [e])⟩,
    ⟨y₅, h₅.congr' (he.mono fun n e => by dsimp only; rw [e])⟩⟩

lemma RecLim.comp (h : RecLim f r) {g : ι' → ι} (hg : Tendsto g f' f) : RecLim f' fun n => r (g n) := by
  obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩, ⟨k₆, h₆⟩, ⟨y₃, h₃⟩, ⟨y₄, h₄⟩, ⟨y₅, h₅⟩⟩ := h
  exact ⟨⟨k₁, hg.eventually h₁⟩, ⟨k₂, hg.eventually h₂⟩, ⟨k₆, hg.eventually h₆⟩, ⟨y₃, h₃.comp hg⟩, ⟨y₄, h₄.comp hg⟩,
    ⟨y₅, h₅.comp hg⟩⟩

lemma recLim_of_recOn {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {r : ℝ → X → SRec} (h : RecOn l C r) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ κ ∈ C, κ ∉ B → RecLim (l κ) (r κ) := by
  obtain ⟨B₁, c₁, g₁⟩ := h.kind
  obtain ⟨B₂, c₂, g₂⟩ := h.pending
  obtain ⟨B₆, c₆, g₆⟩ := h.sign
  obtain ⟨B₃, _, c₃, _, g₃⟩ := h.a
  obtain ⟨B₄, _, c₄, _, g₄⟩ := h.ell
  obtain ⟨B₅, _, c₅, _, g₅⟩ := h.rStored
  refine ⟨B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ (B₅ ∪ B₆)))), c₁.union (c₂.union (c₃.union (c₄.union (c₅.union c₆)))), fun κ hκ hn => ?_⟩
  simp only [mem_union, not_or] at hn
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hn
  obtain ⟨y₃, -, k₃⟩ := g₃ κ hκ n₃
  obtain ⟨y₄, -, k₄⟩ := g₄ κ hκ n₄
  obtain ⟨y₅, -, k₅⟩ := g₅ κ hκ n₅
  exact ⟨g₁ κ hκ n₁, g₂ κ hκ n₂, g₆ κ hκ n₆, ⟨y₃, k₃⟩, ⟨y₄, k₄⟩, ⟨y₅, k₅⟩⟩

end Records

section All

variable {l : ℝ → Filter (Mem ha hab hb D N β σ t₁)} {C : Set ℝ} {qs : ℝ}

/-- At one position: one countable set for all energies of the band. -/
theorem St.recLim {M : ℕ} {p : ∀ (_ : ℝ) (x : Mem ha hab hb D N β σ t₁), Pr x.d.H} (h : St l C M p) {z : Fin 3 → ℤ} (hz : z ∈ Far M) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ κ ∈ C, κ ∉ B → ∀ E ∈ Ioo (bandU a b) (bandV a b),
      RecLim (l κ) fun x => (p κ x).2 E (ch0 κ x z) := by
  have h𝓔 := energies_cutSet (PrefixZero.band_lt ha hab hb).2.2
  obtain ⟨B, hB, h1⟩ := h.exc h𝓔 hz
  choose! Be hBe h2 using fun (e : ℝ) (he : e ∈ PrefixZero.cutSet (bandU a b) (bandV a b) ∩ Ioo (bandU a b) (bandV a b)) =>
    recLim_of_recOn (h.recs z hz e he.1 he.2)
  refine ⟨B ∪ ⋃ e ∈ PrefixZero.cutSet (bandU a b) (bandV a b) ∩ Ioo (bandU a b) (bandV a b), Be e,
    hB.union ((h𝓔.cnt.mono inter_subset_left).biUnion hBe), fun κ hκ hn E hE => ?_⟩
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
  obtain ⟨e, he, h3⟩ := h1 κ hκ hn.1 E hE
  exact (h2 e he κ hκ (hn.2 e he)).congr h3

/-- **One countable set `T` of factors** for all patterns, stages, positions and energies. The positions `M s` do not depend on the
pattern. -/
theorem exists_T [∀ κ, NeBot (l κ)] (hL : Layers ha hab hb D N β σ t₁) (h : Approach l C qs) : ∃ T : Set ℝ, T.Countable ∧ ∃ M : ℕ → ℕ, ∀ κ ∈ C, κ ∉ T →
      ∀ (ξ : Pat) (s : ℕ), ∀ z ∈ Far (M s), ∀ E ∈ Ioo (bandU a b) (bandV a b),
        RecLim (l κ) fun x => (runAt (fun _ x => smp ξ x) s κ x).2 E (ch0 κ x z) := by
  choose M hM using state_all hL h
  have key : ∀ i : Pat × ℕ × (Fin 3 → ℤ), ∃ B : Set ℝ, B.Countable ∧ (i.2.2 ∈ Far (M i.2.1) → ∀ κ ∈ C, κ ∉ B →
      ∀ E ∈ Ioo (bandU a b) (bandV a b), RecLim (l κ) fun x => (runAt (fun _ x => smp i.1 x) i.2.1 κ x).2 E (ch0 κ x i.2.2)) := by
    rintro ⟨ξ, s, z⟩
    by_cases hz : z ∈ Far (M s)
    · obtain ⟨B, hB, h3⟩ := (hM s _ ξ (sampleOn_smp h ξ)).recLim hz
      exact ⟨B, hB, fun _ => h3⟩
    · exact ⟨∅, countable_empty, fun h => absurd h hz⟩
  choose B hB hB' using key
  refine ⟨⋃ i, B i, countable_iUnion hB, M, fun κ hκ hn ξ s z hz E hE => ?_⟩
  exact hB' (ξ, s, z) hz κ hκ (fun h => hn (mem_iUnion.2 ⟨_, h⟩)) E hE

end All

end

end Anderson3D.PrefixStage
