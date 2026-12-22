import Anderson3D.GapCSorted

/-!
# Part C: retained families from per-stage installation groups

Reduces `RetainedFamilyCover` to

* `RunOrdInstallGroups Mo Do` (Part A, run-restricted): the sites newly made terminal by the run's
  sweep at stage `k + 1` are covered by groups of at most `Mo (k+1)` sites, pairwise separated by
  `Do (k+1)` ("unions of requested ordinary balls in those components are groups with nominal
  `M = C'_B t^{-3u}, Δ = c'_B t^{-6u}`");
* `RunClrInstallGroups Mc Dc` (commit, run-restricted): likewise for the sites installed by the
  clearing commit at stage `k + 1 ≤ J_clear` ("`M = 3t^{-1-e_h}, Δ = t^{-8}/2`");
* `RetainedFamilyNumerics`: the purely deterministic clock inequalities for the index set
  `retainedFamilyIndex k₁ k₂` of early families (ordinary stages `< k₁`, clearing stages `< k₂`).

The combinatorial step is `run_terminal_first_install`: every terminal of the run was installed at
some stage, by the sweep or by a clearing commit (stage-0 states have no terminals).
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

/-! ## 1. Every terminal of the run was installed at some stage -/

lemma run_zero_terminal_empty (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (h0 : 0 ≤ H.m)
    (E : ℝ) : ((repairedRun P H S0 I ω 0 h0).state E).terminalSet = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  simp [repairedRun, stage0ExecAcc, initStageState, GlobalStageState.terminalSet] at hx

lemma repairedStep_eq_sweep_of_not_clear (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ)
    (hk : k + 1 ≤ H.m) (h : ¬ k + 1 ≤ H.J_clear) :
    repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
      (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)) = runSweepOut P H S0 I ω k hk := by
  unfold repairedStep
  exact dite_eq_right_iff.mpr (fun hc => absurd hc h)

/-- **First installation.** A terminal of the stage-`k` run state was installed at an earlier
stage, by the sweep (an ordinary installation) or by a clearing commit. -/
theorem run_terminal_first_install (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (E : ℝ)
    (v : Torus3D H.L) :
    ∀ (k : ℕ) (hk : k ≤ H.m), v ∈ ((repairedRun P H S0 I ω k hk).state E).terminalSet →
      ∃ (k' : ℕ) (hk' : k' + 1 ≤ H.m), k' + 1 ≤ k ∧
        ((v ∉ ((repairedRun P H S0 I ω k' (Nat.le_of_succ_le hk')).state E).terminalSet ∧
          v ∈ ((runSweepOut P H S0 I ω k' hk').nextState E).terminalSet) ∨
         (k' + 1 ≤ H.J_clear ∧
          v ∉ ((runSweepOut P H S0 I ω k' hk').nextState E).terminalSet ∧
          v ∈ ((repairedRun P H S0 I ω (k' + 1) hk').state E).terminalSet)) := by
  intro k
  induction k with
  | zero =>
    intro h0 hv
    rw [run_zero_terminal_empty ω h0 E] at hv
    exact absurd hv (Finset.notMem_empty v)
  | succ k ih =>
    intro hk hv
    by_cases hprev : v ∈ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).terminalSet
    · obtain ⟨k', hk', hle, hcase⟩ := ih (Nat.le_of_succ_le hk) hprev
      exact ⟨k', hk', by omega, hcase⟩
    · by_cases hsw : v ∈ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet
      · exact ⟨k, hk, le_rfl, Or.inl ⟨hprev, hsw⟩⟩
      · by_cases hc : k + 1 ≤ H.J_clear
        · exact ⟨k, hk, le_rfl, Or.inr ⟨hc, hsw, hv⟩⟩
        · exfalso
          have heq := repairedStep_eq_sweep_of_not_clear (S0 := S0) ω k hk hc
          have hv' : v ∈ ((repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
              (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk))).nextState E).terminalSet := hv
          rw [heq] at hv'
          exact hsw hv'

/-! ## 2. Per-stage installation groups -/

/-- (Part A, run-restricted) Ordinary installations of the run's sweep at stage `k + 1` are covered
by groups of size `≤ Mo (k+1)`, separated by `Do (k+1)`. -/
def RunOrdInstallGroups (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (Mo : ℕ → ℕ) (Do : ℕ → ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ),
    ∃ G : Finset (Finset (Torus3D H.L)),
      E ∈ Set.Ioo P.u P.v → E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) →
      (∀ v, v ∈ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet →
        v ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).terminalSet →
        ∃ B ∈ G, v ∈ B) ∧
      (∀ B ∈ G, B.card ≤ Mo (k + 1)) ∧
      (∀ B₁ ∈ G, ∀ B₂ ∈ G, B₁ ≠ B₂ → ∀ u ∈ B₁, ∀ w ∈ B₂,
        Do (k + 1) ≤ (ResetGeom.torusL1Dist H.L u w : ℝ))

/-- (Commit, run-restricted) Clearing installations at stage `k + 1 ≤ J_clear` are covered by
groups of size `≤ Mc (k+1)`, separated by `Dc (k+1)`. -/
def RunClrInstallGroups (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (Mc : ℕ → ℕ) (Dc : ℕ → ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ),
    ∃ G : Finset (Finset (Torus3D H.L)),
      k + 1 ≤ H.J_clear → E ∈ Set.Ioo P.u P.v →
      E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ) →
      (∀ v, v ∉ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet →
        v ∈ ((repairedRun P H S0 I ω (k + 1) hk).state E).terminalSet →
        ∃ B ∈ G, v ∈ B) ∧
      (∀ B ∈ G, B.card ≤ Mc (k + 1)) ∧
      (∀ B₁ ∈ G, ∀ B₂ ∈ G, B₁ ≠ B₂ → ∀ u ∈ B₁, ∀ w ∈ B₂,
        Dc (k + 1) ≤ (ResetGeom.torusL1Dist H.L u w : ℝ))

/-- Index set of the early (retained) families: `(false, j)` ordinary at `1 ≤ j < k₁`, `j ≤ m`;
`(true, j)` clearing at `1 ≤ j < k₂`, `j ≤ J_clear`. -/
def retainedFamilyIndex (H : HorizonConfig P) (k₁ k₂ : ℕ) : Finset (Bool × ℕ) :=
  ((Finset.range k₁).filter (fun j => 1 ≤ j ∧ j ≤ H.m)).image (fun j => (false, j)) ∪
    ((Finset.range k₂).filter (fun j => 1 ≤ j ∧ j ≤ H.J_clear)).image (fun j => (true, j))

/-- Nominal size of a family. -/
def famM (Mo Mc : ℕ → ℕ) (f : Bool × ℕ) : ℕ := if f.1 then Mc f.2 else Mo f.2

/-- Separation of a family. -/
def famD (Do Dc : ℕ → ℝ) (f : Bool × ℕ) : ℝ := if f.1 then Dc f.2 else Do f.2

/-- **Deterministic clock numerics** for the early families. -/
def RetainedFamilyNumerics (P : ScaleParams) (H : HorizonConfig P) (Mo Mc : ℕ → ℕ)
    (Do Dc : ℕ → ℝ) (c_ord_cut c_clr_cut : ℝ) : Prop :=
  ∀ (n k₁ k₂ : ℕ), 1 ≤ n →
    (∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
    (∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
    let F := retainedFamilyIndex H k₁ k₂
    (∀ f ∈ F, 0 < famD Do Dc f) ∧
    (∀ f ∈ F, ∑ f' ∈ (F.erase f).filter (fun f' => famM Mo Mc f' ≤ famM Mo Mc f),
      2 * (famM Mo Mc f' : ℝ) ≤ famD Do Dc f / 6) ∧
    (∀ f ∈ F, 2 * (famM Mo Mc f : ℝ) < famD Do Dc f / 3) ∧
    (∑ f ∈ F, 6 * (famM Mo Mc f : ℝ) / famD Do Dc f ≤ 1 / 2) ∧
    (∑ f ∈ F, 2 * (famM Mo Mc f : ℝ) ≤ (n : ℝ) / 4)

open Classical in
/-- The groups of family `f` at `(ω, E)`, chosen from the provenance predicates. -/
def famGroups {Mo Mc : ℕ → ℕ} {Do Dc : ℕ → ℝ} (hO : RunOrdInstallGroups P H S0 I Mo Do)
    (hC : RunClrInstallGroups P H S0 I Mc Dc) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (E : ℝ) (f : Bool × ℕ) : Finset (Finset (Torus3D H.L)) :=
  if hj : 1 ≤ f.2 ∧ f.2 ≤ H.m then
    (if f.1 then Classical.choose (hC ω (f.2 - 1) (by omega) E)
      else Classical.choose (hO ω (f.2 - 1) (by omega) E))
  else ∅

lemma famGroups_false {Mo Mc : ℕ → ℕ} {Do Dc : ℕ → ℝ} (hO : RunOrdInstallGroups P H S0 I Mo Do)
    (hC : RunClrInstallGroups P H S0 I Mc Dc) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (E : ℝ) {k : ℕ} (hk : k + 1 ≤ H.m) :
    famGroups hO hC ω E (false, k + 1) = Classical.choose (hO ω k hk E) := by
  unfold famGroups
  rw [dite_eq_left (⟨by omega, hk⟩ : 1 ≤ (false, k + 1).2 ∧ (false, k + 1).2 ≤ H.m)]
  rfl

lemma famGroups_true {Mo Mc : ℕ → ℕ} {Do Dc : ℕ → ℝ} (hO : RunOrdInstallGroups P H S0 I Mo Do)
    (hC : RunClrInstallGroups P H S0 I Mc Dc) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (E : ℝ) {k : ℕ} (hk : k + 1 ≤ H.m) :
    famGroups hO hC ω E (true, k + 1) = Classical.choose (hC ω k hk E) := by
  unfold famGroups
  rw [dite_eq_left (⟨by omega, hk⟩ : 1 ≤ (true, k + 1).2 ∧ (true, k + 1).2 ≤ H.m)]
  rfl

/-- **Installation groups + numerics ⇒ retained family cover.** -/
theorem retainedFamilyCover_of_groups {Mo Mc : ℕ → ℕ} {Do Dc : ℕ → ℝ} {c_ord_cut c_clr_cut : ℝ}
    (hO : RunOrdInstallGroups P H S0 I Mo Do) (hC : RunClrInstallGroups P H S0 I Mc Dc)
    (hnum : RetainedFamilyNumerics P H Mo Mc Do Dc c_ord_cut c_clr_cut) :
    RetainedFamilyCover P H S0 I c_ord_cut c_clr_cut := by
  classical
  intro ω _ n k₁ k₂ hn hk₁ hk₂ E hE hnc
  obtain ⟨hDpos, hb, hM, hslope, hdef⟩ := hnum n k₁ k₂ hn hk₁ hk₂
  have hJm := StageTrans.J_clear_lt_m P H
  -- specification of the chosen groups at a family index
  have hspec : ∀ f ∈ retainedFamilyIndex H k₁ k₂,
      (∀ B ∈ famGroups hO hC ω E f, B.card ≤ famM Mo Mc f) ∧
      (∀ B₁ ∈ famGroups hO hC ω E f, ∀ B₂ ∈ famGroups hO hC ω E f, B₁ ≠ B₂ →
        ∀ u ∈ B₁, ∀ w ∈ B₂, famD Do Dc f ≤ (ResetGeom.torusL1Dist H.L u w : ℝ)) := by
    intro f hf
    rcases f with ⟨b, j⟩
    have hj : 1 ≤ j ∧ j ≤ H.m ∧ (b = true → j ≤ H.J_clear) := by
      unfold retainedFamilyIndex at hf
      rcases Finset.mem_union.mp hf with h | h
      · obtain ⟨j', hj', he⟩ := Finset.mem_image.mp h
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj' |>.imp_left Finset.mem_range.mp |>
          fun ⟨a, b⟩ => (⟨a, b.1, b.2⟩ : _ ∧ _ ∧ _)
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨h1, h2, fun h => absurd h (by simp)⟩
      · obtain ⟨j', hj', he⟩ := Finset.mem_image.mp h
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj' |>.imp_left Finset.mem_range.mp |>
          fun ⟨a, b⟩ => (⟨a, b.1, b.2⟩ : _ ∧ _ ∧ _)
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨h1, by omega, fun _ => h2⟩
    obtain ⟨hj1, hjm, hjc⟩ := hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k + 1 ≤ H.m := hjm
    have hnck1 : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ) :=
      fun h => hnc (final_cuts_sub (k + 1) hk h)
    have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
      fun h => hnck1 (runSweepOut_cuts_sub ω k hk h)
    cases b with
    | false =>
      have hG := Classical.choose_spec (hO ω k hk E) hE hnc_sw
      rw [famGroups_false hO hC ω E hk]
      exact ⟨hG.2.1, hG.2.2⟩
    | true =>
      have hG := Classical.choose_spec (hC ω k hk E) (hjc rfl) hE hnck1
      rw [famGroups_true hO hC ω E hk]
      exact ⟨hG.2.1, hG.2.2⟩
  refine ⟨Bool × ℕ, Finset (Torus3D H.L), inferInstance, inferInstance,
    retainedFamilyIndex H k₁ k₂, famGroups hO hC ω E, fun _ B => B, famM Mo Mc, famD Do Dc,
    hDpos, fun f hf => (hspec f hf).1, fun f hf => (hspec f hf).2, hb, hM, hslope, hdef, ?_⟩
  -- cover of the retained terminals
  intro v hv
  obtain ⟨hvfin, hnotlate⟩ := Finset.mem_filter.mp hv
  obtain ⟨k, hk, _, hcase⟩ := run_terminal_first_install (S0 := S0) ω E v H.m le_rfl hvfin
  have hnck1 : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ) :=
    fun h => hnc (final_cuts_sub (k + 1) hk h)
  have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
    fun h => hnck1 (runSweepOut_cuts_sub ω k hk h)
  rcases hcase with ⟨hvnot, hvin⟩ | ⟨hclr, hvnot, hvin⟩
  · have hk1 : k + 1 < k₁ := by
      by_contra hcon
      exact hnotlate (Or.inl ⟨k, hk, by omega, hvnot, hvin⟩)
    have hG := Classical.choose_spec (hO ω k hk E) hE hnc_sw
    obtain ⟨B, hB, hvB⟩ := hG.1 v hvin hvnot
    refine ⟨(false, k + 1), ?_, B, ?_, hvB⟩
    · unfold retainedFamilyIndex
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k + 1,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, by omega, hk⟩, rfl⟩)
    · rw [famGroups_false hO hC ω E hk]
      exact hB
  · have hk2 : k + 1 < k₂ := by
      by_contra hcon
      exact hnotlate (Or.inr ⟨k, hk, by omega, hclr, hvnot, hvin⟩)
    have hG := Classical.choose_spec (hC ω k hk E) hclr hE hnck1
    obtain ⟨B, hB, hvB⟩ := hG.1 v hvnot hvin
    refine ⟨(true, k + 1), ?_, B, ?_, hvB⟩
    · unfold retainedFamilyIndex
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k + 1,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, by omega, hclr⟩, rfl⟩)
    · rw [famGroups_true hO hC ω E hk]
      exact hB

end

end Anderson3D.GapC
