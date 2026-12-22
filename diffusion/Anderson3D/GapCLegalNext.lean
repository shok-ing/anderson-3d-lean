import Anderson3D.GapCLegal
import Anderson3D.GapCGroups
import Anderson3D.GapCMetric

/-!
# Part C: the metric clause of the two-level buffered invariant (G2, G5)

`LegalStageBoundary.collapsed_metric` (slope exactly `1/2`) and `active_frac` (exactly `L³/2`)
have no room for the groups installed by a later sweep or commit. A
stage-indexed clause `a_k dist - b_k ≤ d_T` with `a_k > 1/2` cannot be propagated by
the group step: after one commit `b_k ≥ 2 M ≥ 4 t^{-1-e_h}`, while ordinary groups are separated only
by `c t^{-6u}`, so the gap `2M < a D - b` fails at the next sweep (`group_gap_fails`).

The proof avoids this by sorting **all** additions by nominal size, independently of the
chronology ("the metric depends only on the terminal union"). So the clause carried here is the
history: the terminals are covered by per-stage families of separated groups (`InstallCover`), and
the metric and the active fraction are read off with `GapC.sorted_families_collapsed_metric`.

* `InstallScales`, `InstallCover`, `outIndex`, `midIndex`, `InstallNumerics`;
* `BufLegalM` (stage boundary) and `BufLegalMMid` (after the sweep, before the commit): `BufferedLegal`
  plus the cover;
* `cover_metric`, `cover_active_frac` (and `cover_active_strong`, `11/12`): the two geometric clauses of `LegalStageBoundary`;
* `OrdInstall`: the exact sweep obligation; `sweep_cover`, `sweep_bufLegalMMid`,
  `bufLegalM_of_mid` (the field `buf_noclear`), `sweep_metric`;
* `bufLegalM_zero`: stage `0`.
-/

namespace Anderson3D.GapCLegal

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools

noncomputable section

/-- The gap hypothesis of the group step fails as soon as the additive term reaches the separation
of the new groups (slope `≤ 1`). -/
theorem group_gap_fails {a b D : ℝ} {M : ℕ} (ha : a ≤ 1) (hD : 0 ≤ D) (hb : D ≤ b) :
    ¬ 2 * (M : ℝ) < a * D - b := by
  have h1 : a * D ≤ 1 * D := mul_le_mul_of_nonneg_right ha hD
  have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  linarith

/-! ## 1. Installation families -/

/-- Nominal group sizes and separations per stage: ordinary (`Mo, Do`) and clearing (`Mc, Dc`). -/
structure InstallScales where
  Mo : ℕ → ℕ
  Mc : ℕ → ℕ
  Do : ℕ → ℝ
  Dc : ℕ → ℝ

/-- Nominal size of the family `f`. -/
abbrev InstallScales.M (Sc : InstallScales) (f : Bool × ℕ) : ℕ := GapC.famM Sc.Mo Sc.Mc f
/-- Separation of the family `f`. -/
abbrev InstallScales.D (Sc : InstallScales) (f : Bool × ℕ) : ℝ := GapC.famD Sc.Do Sc.Dc f

/-- `G` is a set of groups of size `≤ M`, pairwise at distance `≥ D`. -/
def SepGroups (L : ℕ) [NeZero L] (M : ℕ) (D : ℝ) (G : Finset (Finset (Torus3D L))) : Prop :=
  (∀ B ∈ G, B.card ≤ M) ∧
  ∀ B₁ ∈ G, ∀ B₂ ∈ G, B₁ ≠ B₂ → ∀ u ∈ B₁, ∀ w ∈ B₂, D ≤ (ResetGeom.torusL1Dist L u w : ℝ)

/-- **The metric clause.** `T` is covered by families of groups indexed by `F`; the family `f` has
sizes `≤ Sc.M f` and separation `≥ Sc.D f`. -/
def InstallCover (L : ℕ) [NeZero L] (Sc : InstallScales) (F : Finset (Bool × ℕ))
    (T : Finset (Torus3D L)) : Prop :=
  ∃ G : Bool × ℕ → Finset (Finset (Torus3D L)),
    (∀ f ∈ F, SepGroups L (Sc.M f) (Sc.D f) (G f)) ∧ ∀ v ∈ T, ∃ f ∈ F, ∃ B ∈ G f, v ∈ B

/-- Families present at the stage-`k` boundary: ordinary and clearing stages `1..k`. -/
def outIndex {P : ScaleParams} (H : HorizonConfig P) (k : ℕ) : Finset (Bool × ℕ) :=
  GapC.retainedFamilyIndex H (k + 1) (k + 1)

/-- Families present at stage `k` after the sweep, before the commit: ordinary `1..k`, clearing
`1..k-1`. -/
def midIndex {P : ScaleParams} (H : HorizonConfig P) (k : ℕ) : Finset (Bool × ℕ) :=
  GapC.retainedFamilyIndex H (k + 1) k

lemma mem_famIndex {P : ScaleParams} {H : HorizonConfig P} {k₁ k₂ : ℕ} {f : Bool × ℕ} :
    f ∈ GapC.retainedFamilyIndex H k₁ k₂ ↔
      (f.1 = false ∧ f.2 < k₁ ∧ 1 ≤ f.2 ∧ f.2 ≤ H.m) ∨
      (f.1 = true ∧ f.2 < k₂ ∧ 1 ≤ f.2 ∧ f.2 ≤ H.J_clear) := by
  obtain ⟨b, j⟩ := f
  cases b <;> simp [GapC.retainedFamilyIndex]

lemma midIndex_sub_outIndex {P : ScaleParams} (H : HorizonConfig P) (k : ℕ) :
    midIndex H k ⊆ outIndex H k := by
  intro f hf
  rw [midIndex, mem_famIndex] at hf
  rw [outIndex, mem_famIndex]
  rcases hf with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega, h3⟩

lemma outIndex_sub_midIndex_succ {P : ScaleParams} (H : HorizonConfig P) (s : ℕ) :
    outIndex H s ⊆ midIndex H (s + 1) := by
  intro f hf
  rw [outIndex, mem_famIndex] at hf
  rw [midIndex, mem_famIndex]
  rcases hf with ⟨h1, h2, h3⟩ | h
  · exact Or.inl ⟨h1, by omega, h3⟩
  · exact Or.inr h

theorem InstallCover.empty (L : ℕ) [NeZero L] (Sc : InstallScales) (F : Finset (Bool × ℕ)) :
    InstallCover L Sc F ∅ :=
  ⟨fun _ => ∅, fun _ _ => ⟨by simp, by simp⟩, by simp⟩

/-- Adding one family `f₀` (index not used before) that covers the new terminals. -/
theorem InstallCover.add {L : ℕ} [NeZero L] {Sc : InstallScales} {F F' : Finset (Bool × ℕ)}
    {T T' : Finset (Torus3D L)} (h : InstallCover L Sc F T) (hF : F ⊆ F') {f₀ : Bool × ℕ}
    (h0 : f₀ ∉ F) (h0' : f₀ ∈ F') {G₀ : Finset (Finset (Torus3D L))}
    (hG₀ : SepGroups L (Sc.M f₀) (Sc.D f₀) G₀)
    (hT : ∀ v ∈ T', v ∉ T → ∃ B ∈ G₀, v ∈ B) : InstallCover L Sc F' T' := by
  classical
  obtain ⟨G, hG, hc⟩ := h
  refine ⟨fun f => if f = f₀ then G₀ else if f ∈ F then G f else ∅, fun f _ => ?_, fun v hv => ?_⟩
  · dsimp only
    split_ifs with h1 h2
    · subst h1; exact hG₀
    · exact hG f h2
    · exact ⟨by simp, by simp⟩
  · by_cases hvT : v ∈ T
    · obtain ⟨f, hf, B, hB, hvB⟩ := hc v hvT
      have hne : f ≠ f₀ := fun h => h0 (h ▸ hf)
      exact ⟨f, hF hf, B, by simpa [hne, hf] using hB, hvB⟩
    · obtain ⟨B, hB, hvB⟩ := hT v hv hvT
      exact ⟨f₀, h0', B, by simpa using hB, hvB⟩

/-- The cover is monotone in the index set and antitone in the terminals. -/
theorem InstallCover.mono {L : ℕ} [NeZero L] {Sc : InstallScales} {F F' : Finset (Bool × ℕ)}
    {T T' : Finset (Torus3D L)} (h : InstallCover L Sc F T) (hF : F ⊆ F') (hT : T' ⊆ T) :
    InstallCover L Sc F' T' := by
  classical
  obtain ⟨G, hG, hc⟩ := h
  refine ⟨fun f => if f ∈ F then G f else ∅, fun f _ => ?_, fun v hv => ?_⟩
  · dsimp only
    split_ifs with h2
    · exact hG f h2
    · exact ⟨by simp, by simp⟩
  · obtain ⟨f, hf, B, hB, hvB⟩ := hc v (hT hv)
    exact ⟨f, hF hf, B, by simpa [hf] using hB, hvB⟩

/-! ## 2. The deterministic numerics and the two geometric clauses -/

/-- **Clock numerics for the families present at each stage boundary** (no randomness, no state).
`prev_le`, `size_lt`, `slope` are the hypotheses of the sorted-family metric, `add_le` matches the
additive term of `LegalStageBoundary.collapsed_metric`, and `sep_ge`, `sep_le` are used for sphere
packing. -/
structure InstallNumerics (P : ScaleParams) (H : HorizonConfig P) (Sc : InstallScales) : Prop where
  sep_ge : ∀ k ≤ H.m, ∀ f ∈ outIndex H k, 48 ≤ Sc.D f
  sep_le : ∀ k ≤ H.m, ∀ f ∈ outIndex H k, Sc.D f ≤ 4 * (H.L : ℝ)
  prev_le : ∀ k ≤ H.m, ∀ f ∈ outIndex H k,
    ∑ f' ∈ ((outIndex H k).erase f).filter (fun f' => Sc.M f' ≤ Sc.M f), 2 * (Sc.M f' : ℝ) ≤
      Sc.D f / 6
  size_lt : ∀ k ≤ H.m, ∀ f ∈ outIndex H k, 2 * (Sc.M f : ℝ) < Sc.D f / 3
  slope : ∀ k ≤ H.m, ∑ f ∈ outIndex H k, 6 * (Sc.M f : ℝ) / Sc.D f ≤ 1 / 2
  add_le : ∀ k ≤ H.m, ∑ f ∈ outIndex H k, 2 * (Sc.M f : ℝ) ≤
    P.C_met * H.clock k ^ (-(103 / 100 : ℝ))

/-- **Collapsed metric from the cover**, in the exact form of `LegalStageBoundary`. -/
theorem cover_metric {P : ScaleParams} {H : HorizonConfig P} {Sc : InstallScales}
    (hNum : InstallNumerics P H Sc) {k : ℕ} (hk : k ≤ H.m) {T : Finset (Torus3D H.L)}
    (hc : InstallCover H.L Sc (outIndex H k) T) (x y : Torus3D H.L) :
    (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - P.C_met * H.clock k ^ (-(103 / 100 : ℝ)) ≤
      ResetGeom.collapsedDist H.L T x y := by
  classical
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  obtain ⟨G, hG, hcov⟩ := hc
  have hmet := GapC.sorted_families_collapsed_metric hL3 G (fun _ B => B) Sc.M Sc.D (outIndex H k)
    (fun f hf => by linarith [hNum.sep_ge k hk f hf]) (fun f hf => (hG f hf).1)
    (fun f hf => (hG f hf).2) (hNum.prev_le k hk) (hNum.size_lt k hk) (hNum.slope k hk) x y
  have hsub : T ⊆ (outIndex H k).biUnion fun f => (G f).biUnion fun B => B := by
    intro v hv
    obtain ⟨f, hf, B, hB, hvB⟩ := hcov v hv
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_biUnion.mpr ⟨B, hB, hvB⟩⟩
  have hanti := GapC.collapsedDist_antitone hL3 hsub x y
  have hadd := hNum.add_le k hk
  linarith

/-- Sphere packing for one family: at most `(M/D) L³` sites, once `D ≥ 48`. -/
lemma sepGroups_card {L : ℕ} [NeZero L] {M : ℕ} {D : ℝ} {G : Finset (Finset (Torus3D L))}
    (hG : SepGroups L M D G) (hD : 48 ≤ D) (hDL : D ≤ 4 * (L : ℝ)) :
    ((G.biUnion fun B => B).card : ℝ) ≤ (M : ℝ) / D * (L : ℝ) ^ 3 := by
  classical
  set s : ℕ := ⌊D / 8⌋₊ with hs
  have hD0 : 0 < D := by linarith
  have hsle : (s : ℝ) ≤ D / 8 := Nat.floor_le (by positivity)
  have hs6 : 6 ≤ s := Nat.le_floor (by push_cast; linarith)
  have hsge : D / 16 ≤ (s : ℝ) := by
    have := Nat.lt_floor_add_one (D / 8)
    rw [← hs] at this
    linarith
  have hsL : 2 * s ≤ L := by
    have : (2 * s : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hpack := (StageTrans.separated_groups_volume_packing (G.filter fun B => B.Nonempty)
    (fun B => B) M s (by omega) hsL (fun B hB => (Finset.mem_filter.1 hB).2)
    (fun B hB => hG.1 B (Finset.mem_filter.1 hB).1)
    (fun B₁ h1 B₂ h2 hne u hu v hv => by
      have h := hG.2 B₁ (Finset.mem_filter.1 h1).1 B₂ (Finset.mem_filter.1 h2).1 hne u hu v hv
      have : ((6 * s : ℕ) : ℝ) < (ResetGeom.torusL1Dist L u v : ℝ) := by push_cast; linarith
      exact_mod_cast this)).2
  have hU : (G.filter fun B => B.Nonempty).biUnion (fun B => B) = G.biUnion fun B => B := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨B, ⟨h1, _⟩, h3⟩; exact ⟨B, h1, h3⟩
    · rintro ⟨B, h1, h3⟩; exact ⟨B, ⟨h1, ⟨v, h3⟩⟩, h3⟩
  rw [hU] at hpack
  have hpR : ((G.biUnion fun B => B).card : ℝ) * (s : ℝ) ^ 3 ≤ (M : ℝ) * (L : ℝ) ^ 3 := by
    exact_mod_cast hpack
  have hs6' : (6 : ℝ) ≤ s := by exact_mod_cast hs6
  have hs3 : D ≤ (s : ℝ) ^ 3 := by nlinarith [sq_nonneg ((s : ℝ) - 6)]
  have hcard0 : (0 : ℝ) ≤ ((G.biUnion fun B => B).card : ℝ) := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
  exact (mul_le_mul_of_nonneg_left hs3 hcard0).trans hpR

/-- **Active fraction from the cover, with room**: at least `11/12` of the sites are active, strictly
more than the `1/2` recorded in `LegalStageBoundary`. -/
theorem cover_active_strong {P : ScaleParams} {H : HorizonConfig P} {Sc : InstallScales}
    (hNum : InstallNumerics P H Sc) {k : ℕ} (hk : k ≤ H.m) (st : GlobalStageState H.L)
    (hc : InstallCover H.L Sc (outIndex H k) st.terminalSet) :
    11 * H.L ^ 3 ≤ 12 * st.activeSet.card := by
  classical
  obtain ⟨G, hG, hcov⟩ := hc
  have hsub : st.terminalSet ⊆ (outIndex H k).biUnion fun f => (G f).biUnion fun B => B := by
    intro v hv
    obtain ⟨f, hf, B, hB, hvB⟩ := hcov v hv
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_biUnion.mpr ⟨B, hB, hvB⟩⟩
  have h1 : (st.terminalSet.card : ℝ) ≤
      ∑ f ∈ outIndex H k, (((G f).biUnion fun B => B).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ f ∈ outIndex H k, (((G f).biUnion fun B => B).card : ℝ) ≤
      ∑ f ∈ outIndex H k, (Sc.M f : ℝ) / Sc.D f * (H.L : ℝ) ^ 3 :=
    Finset.sum_le_sum fun f hf =>
      sepGroups_card (hG f hf) (hNum.sep_ge k hk f hf) (hNum.sep_le k hk f hf)
  rw [← Finset.sum_mul] at h2
  have h3 : ∑ f ∈ outIndex H k, (Sc.M f : ℝ) / Sc.D f ≤ 1 / 12 := by
    have h := hNum.slope k hk
    have he : ∑ f ∈ outIndex H k, 6 * (Sc.M f : ℝ) / Sc.D f =
        6 * ∑ f ∈ outIndex H k, (Sc.M f : ℝ) / Sc.D f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [he] at h
    linarith
  have hL3 : (0 : ℝ) ≤ (H.L : ℝ) ^ 3 := by positivity
  have h4 := mul_le_mul_of_nonneg_right h3 hL3
  have hpart : st.activeSet.card + st.terminalSet.card = H.L ^ 3 := by
    have hdis : st.terminalSet = st.activeSetᶜ := by
      ext v; simp [GlobalStageState.terminalSet, GlobalStageState.activeSet]
    rw [hdis, Finset.card_add_card_compl, TraceBridge.card_torus3D]
  have hpartR : (st.activeSet.card : ℝ) + st.terminalSet.card = (H.L : ℝ) ^ 3 := by
    exact_mod_cast hpart
  have : 11 * (H.L : ℝ) ^ 3 ≤ 12 * (st.activeSet.card : ℝ) := by linarith
  exact_mod_cast this

/-- The active fraction in the exact form of `LegalStageBoundary`. -/
theorem cover_active_frac {P : ScaleParams} {H : HorizonConfig P} {Sc : InstallScales}
    (hNum : InstallNumerics P H Sc) {k : ℕ} (hk : k ≤ H.m) (st : GlobalStageState H.L)
    (hc : InstallCover H.L Sc (outIndex H k) st.terminalSet) :
    H.L ^ 3 ≤ 2 * st.activeSet.card := by
  have := cover_active_strong hNum hk st hc
  omega

/-! ## 3. The two predicates of the two-level run (G2) -/

/-- **Stage-boundary predicate** (`Buf` of `MasterRepair3`): buffered legality over `Bf` and the
cover by ordinary and clearing families `1..k`. -/
structure BufLegalM (P : ScaleParams) (H : HorizonConfig P) (Bf : StageBuffers P H)
    (Sc : InstallScales) (k : ℕ) (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) : Prop where
  buf : BufferedLegal P H Bf k η st
  met : InstallCover H.L Sc (outIndex H k) st.terminalSet

/-- **After-sweep predicate** (`BufMid` of `MasterRepair3`): buffered legality over `BfMid` and the
cover by ordinary families `1..k` and clearing families `1..k-1`. -/
structure BufLegalMMid (P : ScaleParams) (H : HorizonConfig P) (BfMid : StageBuffers P H)
    (Sc : InstallScales) (k : ℕ) (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) : Prop where
  buf : BufferedLegal P H BfMid k η st
  met : InstallCover H.L Sc (midIndex H k) st.terminalSet

/-- Stage `0`: there are no terminals, so the metric clause is free. -/
theorem bufLegalM_zero {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
    (Sc : InstallScales) (S0 : Stage0StartData P H) {η : Torus3D H.L → Bool} {E : ℝ}
    (hb : BufferedLegal P H Bf 0 η (initStageState P H S0 E)) :
    BufLegalM P H Bf Sc 0 η (initStageState P H S0 E) where
  buf := hb
  met := by
    have h : (initStageState P H S0 E).terminalSet = ∅ := by
      ext i; simp [initStageState, GlobalStageState.terminalSet]
    rw [h]
    exact InstallCover.empty _ _ _

/-! ## 4. The sweep's obligation (G5) -/

/-- **Exactly what the sweep must prove for the metric clause** at output stage `k = s + 1`: the
sites that are terminal in the output and not in the input lie in ordinary groups of at most
`Sc.Mo k` sites, pairwise at distance `≥ Sc.Do k`. Per energy this is the body of
`GapC.RunOrdInstallGroups`. -/
def OrdInstall (L : ℕ) [NeZero L] (Sc : InstallScales) (k : ℕ) (T_in T_out : Finset (Torus3D L)) :
    Prop :=
  ∃ G : Finset (Finset (Torus3D L)), SepGroups L (Sc.Mo k) (Sc.Do k) G ∧
    ∀ v ∈ T_out, v ∉ T_in → ∃ B ∈ G, v ∈ B

/-- The metric clause through the sweep. No numerical hypothesis is needed. -/
theorem sweep_cover {P : ScaleParams} {H : HorizonConfig P} {Sc : InstallScales} {s : ℕ}
    (hs : s < H.m) {T_in T_out : Finset (Torus3D H.L)}
    (hin : InstallCover H.L Sc (outIndex H s) T_in) (hO : OrdInstall H.L Sc (s + 1) T_in T_out) :
    InstallCover H.L Sc (midIndex H (s + 1)) T_out := by
  obtain ⟨G₀, hG₀, hcov⟩ := hO
  refine hin.add (outIndex_sub_midIndex_succ H s) (f₀ := (false, s + 1)) ?_ ?_ ?_ hcov
  · rw [outIndex, mem_famIndex]; simp
  · rw [midIndex, mem_famIndex]; exact Or.inl ⟨rfl, by simp, by simp, hs⟩
  · simpa [InstallScales.M, InstallScales.D, GapC.famM, GapC.famD] using hG₀

/-- `updateActiveR` keeps the terminals, so the first reset does not touch the metric clause. -/
lemma updateActiveR_terminalSet {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (r rs : {i // i ∈ st.activeSet} → ℂ) : (updateActiveR st r rs).terminalSet = st.terminalSet := rfl

/-- **`buf_mid` of `BufferedSweep3`, per energy**, for the first-reset state. -/
theorem sweep_bufLegalMMid {P : ScaleParams} {H : HorizonConfig P} {Bf BfMid : StageBuffers P H}
    {Sc : InstallScales} {s : ℕ} (hs : s < H.m) {η : Torus3D H.L → Bool}
    {st_in st_sw : GlobalStageState H.L} (hin : BufLegalM P H Bf Sc s η st_in)
    (hO : OrdInstall H.L Sc (s + 1) st_in.terminalSet st_sw.terminalSet)
    {r rs : {i // i ∈ st_sw.activeSet} → ℂ}
    (hb : BufferedLegal P H BfMid (s + 1) η (updateActiveR st_sw r rs)) :
    BufLegalMMid P H BfMid Sc (s + 1) η (updateActiveR st_sw r rs) where
  buf := hb
  met := by rw [updateActiveR_terminalSet]; exact sweep_cover hs hin.met hO

/-- The sweep state's own `collapsed_metric` and `active_frac` inputs (`hmetric_sw`, `hfrac_sw`). -/
theorem sweep_metric {P : ScaleParams} {H : HorizonConfig P} {Sc : InstallScales}
    (hNum : InstallNumerics P H Sc) {s : ℕ} (hs : s < H.m) {T_in : Finset (Torus3D H.L)}
    (st_sw : GlobalStageState H.L) (hin : InstallCover H.L Sc (outIndex H s) T_in)
    (hO : OrdInstall H.L Sc (s + 1) T_in st_sw.terminalSet) :
    (∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
      P.C_met * H.clock (s + 1) ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist H.L st_sw.terminalSet x y) ∧
    H.L ^ 3 ≤ 2 * st_sw.activeSet.card := by
  have hc := (sweep_cover hs hin hO).mono (midIndex_sub_outIndex H (s + 1)) (le_refl _)
  exact ⟨cover_metric hNum hs hc, cover_active_frac hNum hs st_sw hc⟩

/-- The sweep state has at least `11/12` active sites (strictly more than half). -/
theorem sweep_active_strong {P : ScaleParams} {H : HorizonConfig P} {Sc : InstallScales}
    (hNum : InstallNumerics P H Sc) {s : ℕ} (hs : s < H.m) {T_in : Finset (Torus3D H.L)}
    (st_sw : GlobalStageState H.L) (hin : InstallCover H.L Sc (outIndex H s) T_in)
    (hO : OrdInstall H.L Sc (s + 1) T_in st_sw.terminalSet) :
    11 * H.L ^ 3 ≤ 12 * st_sw.activeSet.card :=
  cover_active_strong hNum hs st_sw
    ((sweep_cover hs hin hO).mono (midIndex_sub_outIndex H (s + 1)) (le_refl _))

/-- Nested buffers: buffered legality passes from the inner to the outer level. -/
theorem bufferedLegal_mid_to_out {P : ScaleParams} {H : HorizonConfig P} {Bi Bo : StageBuffers P H}
    (hO : StageBuffersOrd Bo) {k : ℕ} (hN : BufNested Bi Bo k) {η : Torus3D H.L → Bool}
    {st : GlobalStageState H.L} (hb : BufferedLegal P H Bi k η st) : BufferedLegal P H Bo k η st :=
  buffered_of_legal_bufP hO k η st (legal_bufP_of_nested hO hN hb) hb.stage_eq
    fun i hi => (hb.A_buf i hi).2.2.trans hN.A1

/-- **`buf_noclear` of `BufferedSweep3`, per energy.** The after-sweep predicate already implies the
stage-boundary predicate, so the sweep has nothing extra to prove on stages without a commit. -/
theorem bufLegalM_of_mid {P : ScaleParams} {H : HorizonConfig P} {Bf BfMid : StageBuffers P H}
    {Sc : InstallScales} (hO : StageBuffersOrd Bf) {k : ℕ} (hN : BufNested BfMid Bf k)
    {η : Torus3D H.L → Bool} {st : GlobalStageState H.L} (h : BufLegalMMid P H BfMid Sc k η st) :
    BufLegalM P H Bf Sc k η st where
  buf := bufferedLegal_mid_to_out hO hN h.buf
  met := h.met.mono (midIndex_sub_outIndex H k) (le_refl _)

end

end Anderson3D.GapCLegal
