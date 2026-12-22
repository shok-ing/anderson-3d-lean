import Anderson3D.MasterRepair3Family
import Anderson3D.GapALegalBuffer

/-!
# Master repair 3: the family clauses `FamRegular`, and combining family predicates

* `FamPred.and`: conjunction, so the pointwise clauses (buffered legality, metric slack,
  `κ⁻¹` for coupled sites, …) enter unchanged as `FamPred.ofPointwise _` next to `FamRegular`.
* `FamRegular`: the clauses on the whole energy family that cannot be stated pointwise in
  `(η, state)`.  They come from the clearing step (stored reports, scales,
  labels and parameters after the preliminary reset are piecewise constant on the input
  partition) and the coupled reports of the reverse coupling.
* `famRegular_stage0`: the stage-0 family of EVERY `Stage0StartData` satisfies `FamRegular 0` with its
  initial cuts, for every sample `ω`; `buf0_of_pointwise` combines it with a pointwise stage-0 fact.

`Buf` and `BufMid` stay free in the assembly; `FamRegular` is the clause list the suppliers are
expected to carry, not a hypothesis of the master theorem.

Who preserves what (`s → s + 1`):

| clause | sweep (`Buf s → BufMid (s+1)`) | commit (`BufMid (s+1) → Buf (s+1)`) |
|---|---|---|
| `energy` | `evalE` | `GapC.commitOfData_E` |
| `kind_const`, `pending_const` | tile decisions and failures constant on cells | `V_del`, `failPending` constant on cells |
| `a_const`, `ell_const`, `clock_const` | reports and scales read stored data only | untouched on survivors |
| `stored_const` | `rStored₁` constant on cells | `rStored₂` constant on cells |
| `stored_prec` | first reset | second reset |
| `clock_eq` | every surviving active slot is advanced once | untouched on survivors |
| `sign_cons` | seed truth (`stageReportAt` recursion) | untouched on survivors |
-/

namespace Anderson3D.Multiscale.MasterRepair3

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- Conjunction of family predicates. -/
def FamPred.and (A B : FamPred H PrivCoord PrivVal) : FamPred H PrivCoord PrivVal :=
  fun s ω st cuts => A s ω st cuts ∧ B s ω st cuts

/-- A pointwise conjunction is the conjunction of the family predicates. -/
theorem FamPred.ofPointwise_and (A B : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop)
    (s : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) (st : ℝ → GlobalStageState H.L)
    (cuts : Finset ℝ) :
    FamPred.ofPointwise (fun s η x => A s η x ∧ B s η x) s ω st cuts ↔
      ((FamPred.ofPointwise A).and (FamPred.ofPointwise B)) s ω st cuts :=
  ⟨fun h => ⟨fun E hE hc => (h E hE hc).1, fun E hE hc => (h E hE hc).2⟩,
    fun h E hE hc => ⟨h.1 E hE hc, h.2 E hE hc⟩⟩

/-- Pointwise implication lifts to families (e.g. `BufMid → Buf` for `buf_noclear`). -/
theorem FamPred.ofPointwise_mono {A B : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    {s : ℕ} (hAB : ∀ η x, A s η x → B s η x) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} (h : FamPred.ofPointwise A s ω st cuts) :
    FamPred.ofPointwise B s ω st cuts :=
  fun E hE hc => hAB _ _ (h E hE hc)

/-- **Family clauses at stage `s` along `ω`**: energy labels, stored site data constant on the
cells of the cuts, coupled reports equal to the stage-`s` reports of `ω`. -/
structure FamRegular (s : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (st : ℝ → GlobalStageState H.L) (cuts : Finset ℝ) : Prop where
  /-- Energy label off the cuts. -/
  energy : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → (st E).E = E
  /-- Site kinds (hence the active and terminal sets) are constant on cells. -/
  kind_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    ∀ x, ((st E₁).site x).kind = ((st E₂).site x).kind
  pending_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    ∀ x, ((st E₁).site x).pending = ((st E₂).site x).pending
  /-- Reports. -/
  a_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    ∀ x, ((st E₁).site x).a = ((st E₂).site x).a
  /-- Scales. -/
  ell_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    ∀ x, ((st E₁).site x).ℓ = ((st E₂).site x).ℓ
  clock_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    ∀ x, ((st E₁).site x).clockIdx = ((st E₂).site x).clockIdx
  /-- Stored active variables (NOT `rExact`, which varies with `E`). -/
  stored_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    ∀ x, ((st E₁).site x).rStored = ((st E₂).site x).rStored
  /-- The exact active variable is only within `t^5000` of the stored one (also part of
  `LegalStageBoundary`). -/
  stored_prec : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → ∀ x ∈ (st E).activeSet,
    ‖((st E).site x).rStored - ((st E).site x).rExact‖ ≤ (st E).t ^ (5000 : ℕ)
  /-- Active sites are at clock index `s` (`TilePrestateCond.hclock_rem` / `hclock_act` at entry). -/
  clock_eq : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → ∀ x ∈ (st E).activeSet,
    ((st E).site x).clockIdx = s
  /-- A coupled site carries the stage-`s` report of `ω`. -/
  sign_cons : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → ∀ x, ((st E).site x).kind = .coupled →
    ((st E).site x).a = StageState.stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x)
      (fun i => fullOmegaFlips ω (x, i)) s

namespace FamRegular

variable {s : ℕ} {ω : FullOmega H.L H.m PrivCoord PrivVal} {st : ℝ → GlobalStageState H.L}
  {cuts : Finset ℝ}

theorem activeSet_const (h : FamRegular s ω st cuts) {E₁ E₂ : ℝ} (h1 : E₁ ∈ Set.Ioo P.u P.v)
    (h2 : E₂ ∈ Set.Ioo P.u P.v) (hs : Replay.sameCell cuts E₁ E₂) :
    (st E₁).activeSet = (st E₂).activeSet := by
  ext x; simp only [GlobalStageState.activeSet, Finset.mem_filter, h.kind_const E₁ h1 E₂ h2 hs x]

theorem terminalSet_const (h : FamRegular s ω st cuts) {E₁ E₂ : ℝ} (h1 : E₁ ∈ Set.Ioo P.u P.v)
    (h2 : E₂ ∈ Set.Ioo P.u P.v) (hs : Replay.sameCell cuts E₁ E₂) :
    (st E₁).terminalSet = (st E₂).terminalSet := by
  ext x; simp only [GlobalStageState.terminalSet, Finset.mem_filter, h.kind_const E₁ h1 E₂ h2 hs x]

theorem pendingSet_const (h : FamRegular s ω st cuts) {E₁ E₂ : ℝ} (h1 : E₁ ∈ Set.Ioo P.u P.v)
    (h2 : E₂ ∈ Set.Ioo P.u P.v) (hs : Replay.sameCell cuts E₁ E₂) :
    (st E₁).pendingSet = (st E₂).pendingSet := by
  ext x
  simp only [GlobalStageState.pendingSet, Finset.mem_filter, h.kind_const E₁ h1 E₂ h2 hs x,
    h.pending_const E₁ h1 E₂ h2 hs x]

/-- Adding cuts preserves the clauses. -/
theorem mono (h : FamRegular s ω st cuts) {cuts' : Finset ℝ} (hc : cuts ⊆ cuts') :
    FamRegular s ω st cuts' where
  energy := fun E hE hn => h.energy E hE (fun hh => hn (hc hh))
  kind_const := fun E₁ h1 E₂ h2 hs => h.kind_const E₁ h1 E₂ h2 (GapC.sameCell_mono hc hs)
  pending_const := fun E₁ h1 E₂ h2 hs => h.pending_const E₁ h1 E₂ h2 (GapC.sameCell_mono hc hs)
  a_const := fun E₁ h1 E₂ h2 hs => h.a_const E₁ h1 E₂ h2 (GapC.sameCell_mono hc hs)
  ell_const := fun E₁ h1 E₂ h2 hs => h.ell_const E₁ h1 E₂ h2 (GapC.sameCell_mono hc hs)
  clock_const := fun E₁ h1 E₂ h2 hs => h.clock_const E₁ h1 E₂ h2 (GapC.sameCell_mono hc hs)
  stored_const := fun E₁ h1 E₂ h2 hs => h.stored_const E₁ h1 E₂ h2 (GapC.sameCell_mono hc hs)
  stored_prec := fun E hE hn => h.stored_prec E hE (fun hh => hn (hc hh))
  clock_eq := fun E hE hn => h.clock_eq E hE (fun hh => hn (hc hh))
  sign_cons := fun E hE hn => h.sign_cons E hE (fun hh => hn (hc hh))

end FamRegular

/-- **The stage-0 family satisfies the family clauses with its initial cuts**, for every start
datum (in particular the canonical one) and every sample. -/
theorem famRegular_stage0 (S0 : Stage0StartData P H) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    FamRegular 0 ω (initStageState P H S0) S0.initCuts where
  energy := fun _ _ _ => rfl
  kind_const := fun _ _ _ _ _ _ => rfl
  pending_const := fun _ _ _ _ _ _ => rfl
  a_const := fun _ _ _ _ _ _ => rfl
  ell_const := fun _ _ _ _ _ _ => rfl
  clock_const := fun _ _ _ _ _ _ => rfl
  stored_const := fun E₁ h1 E₂ h2 hs _ => S0.r0Hat_const_on_cells E₁ h1 E₂ h2 hs
  stored_prec := fun E hE _ _ _ => S0.stored_prec E hE
  clock_eq := fun _ _ _ _ _ => rfl
  sign_cons := fun _ _ _ _ _ => rfl

/-! ## Clauses with each node's own cuts

The heat step counts its inputs by the cells of the predecessor nodes' cuts, so a single global cut
set is too coarse there.  `FamNode c` says that the stored data of site `x` is constant on the cells
of `c s ω x`, a subset of the global cuts.  `c` is a parameter, so this is a `FamPred` for any choice
of node cuts; the cuts must be defined before `Buf` (not from a run that already uses `Buf`). -/

/-- Cuts of the node holding site `x` at stage boundary `k` (after the commit). -/
def nodeCutsOut (N : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ) :
    ℕ → FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → Finset ℝ
  | 0, ω, x => N ω (.init x)
  | k + 1, ω, x => if h : k < H.m then N ω (.secondReset ⟨k, h⟩ x) else N ω (.init x)

/-- Cuts of the node holding site `x` after the sweep and first reset (before the commit). -/
def nodeCutsMid (N : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ) :
    ℕ → FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → Finset ℝ
  | 0, ω, x => N ω (.init x)
  | k + 1, ω, x => if h : k < H.m then N ω (.prelimReset ⟨k, h⟩ x) else N ω (.init x)

/-- **Node clauses**: the stored data of `x` is constant on the cells of `x`'s own node cuts. -/
structure FamNode (c : ℕ → FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → Finset ℝ)
    (s : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) (st : ℝ → GlobalStageState H.L)
    (cuts : Finset ℝ) : Prop where
  sub : ∀ x, c s ω x ⊆ cuts
  site_const : ∀ x, ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
    Replay.sameCell (c s ω x) E₁ E₂ →
    ((st E₁).site x).kind = ((st E₂).site x).kind ∧
    ((st E₁).site x).pending = ((st E₂).site x).pending ∧
    ((st E₁).site x).a = ((st E₂).site x).a ∧
    ((st E₁).site x).ℓ = ((st E₂).site x).ℓ ∧
    ((st E₁).site x).clockIdx = ((st E₂).site x).clockIdx ∧
    ((st E₁).site x).rStored = ((st E₂).site x).rStored

/-- The node clauses imply the constancy clauses of `FamRegular`; only the clauses at a single
energy remain. -/
theorem FamNode.toRegular {c : ℕ → FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → Finset ℝ}
    {s : ℕ} {ω : FullOmega H.L H.m PrivCoord PrivVal} {st : ℝ → GlobalStageState H.L}
    {cuts : Finset ℝ} (h : FamNode c s ω st cuts)
    (energy : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → (st E).E = E)
    (stored_prec : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → ∀ x ∈ (st E).activeSet,
      ‖((st E).site x).rStored - ((st E).site x).rExact‖ ≤ (st E).t ^ (5000 : ℕ))
    (clock_eq : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → ∀ x ∈ (st E).activeSet,
      ((st E).site x).clockIdx = s)
    (sign_cons : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → ∀ x, ((st E).site x).kind = .coupled →
      ((st E).site x).a = StageState.stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x)
        (fun i => fullOmegaFlips ω (x, i)) s) :
    FamRegular s ω st cuts :=
  have hh := fun x E₁ h1 E₂ h2 (hs : Replay.sameCell cuts E₁ E₂) =>
    h.site_const x E₁ h1 E₂ h2 (GapC.sameCell_mono (h.sub x) hs)
  { energy := energy
    kind_const := fun E₁ h1 E₂ h2 hs x => (hh x E₁ h1 E₂ h2 hs).1
    pending_const := fun E₁ h1 E₂ h2 hs x => (hh x E₁ h1 E₂ h2 hs).2.1
    a_const := fun E₁ h1 E₂ h2 hs x => (hh x E₁ h1 E₂ h2 hs).2.2.1
    ell_const := fun E₁ h1 E₂ h2 hs x => (hh x E₁ h1 E₂ h2 hs).2.2.2.1
    clock_const := fun E₁ h1 E₂ h2 hs x => (hh x E₁ h1 E₂ h2 hs).2.2.2.2.1
    stored_const := fun E₁ h1 E₂ h2 hs x => (hh x E₁ h1 E₂ h2 hs).2.2.2.2.2
    stored_prec := stored_prec
    clock_eq := clock_eq
    sign_cons := sign_cons }

/-- Stage `0`: the node clauses hold when every site's stage-0 cuts are the initial cuts. -/
theorem famNode_stage0 (S0 : Stage0StartData P H) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    {c : ℕ → FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → Finset ℝ}
    (hc : ∀ x, c 0 ω x = S0.initCuts) :
    FamNode c 0 ω (initStageState P H S0) S0.initCuts where
  sub := fun x => (hc x).subset
  site_const := fun x E₁ h1 E₂ h2 hs =>
    ⟨rfl, rfl, rfl, rfl, rfl, S0.r0Hat_const_on_cells E₁ h1 E₂ h2 (hc x ▸ hs)⟩

/-- The expected `Buf`: a pointwise predicate `B` together with the family clauses. -/
def FamPred.regularOf (B : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop) :
    FamPred H PrivCoord PrivVal :=
  (FamPred.ofPointwise B).and FamRegular

/-- `FamPred.regularOf` is monotone in the pointwise part. -/
theorem FamPred.regularOf_mono {A B : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    {s : ℕ} (hAB : ∀ η x, A s η x → B s η x) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} (h : FamPred.regularOf A s ω st cuts) :
    FamPred.regularOf B s ω st cuts :=
  ⟨FamPred.ofPointwise_mono hAB h.1, h.2⟩

/-- `hbuf0` for `FamPred.regularOf B` from the pointwise stage-0 fact for `B`. -/
theorem buf0_of_pointwise {B : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop}
    (S0 : Stage0StartData P H)
    (h : ∀ η : Torus3D H.L → Bool,
      MasterRepair2.BufIn P H B 0 η (initStageState P H S0) S0.initCuts)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    FamPred.regularOf B 0 ω (initStageState P H S0) S0.initCuts :=
  ⟨h (fullOmegaTrueSign ω), famRegular_stage0 S0 ω⟩

/-- The same for the stage buffers of Part A (`GapALegal.BufferedIn`). -/
theorem buf0_of_bufferedIn {Bf : GapALegal.StageBuffers P H} (S0 : Stage0StartData P H)
    (h : ∀ η : Torus3D H.L → Bool,
      GapALegal.BufferedIn P H Bf 0 η (initStageState P H S0) S0.initCuts)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    FamPred.regularOf (GapALegal.BufferedLegal P H Bf) 0 ω (initStageState P H S0) S0.initCuts :=
  buf0_of_pointwise S0 h ω

end

end Anderson3D.Multiscale.MasterRepair3
