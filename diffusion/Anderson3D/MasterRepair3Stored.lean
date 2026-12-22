import Anderson3D.MasterRepair3FamRegular

/-!
# Master repair 3: the clause tying a family to the stored layer

The stored layer computes, by recursion over the replay nodes from `ω` alone, a record
`rec s ω E x : SiteData` for every stage boundary.  `FamStored rec` says that the family `st` carries
exactly these records (all fields except `rExact`, which belongs to the exact layer).  With it, a
decision taken from the stored records is the decision for ANY input family of the sweep, not only
for the run's own.

`rec` is a parameter: it must be defined before `Buf`, not from a run that already uses `Buf`.
-/

namespace Anderson3D.Multiscale.MasterRepair3

open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- Equality of all stored fields (everything except `rExact`). -/
structure SameRecord (d e : SiteData) : Prop where
  kind : d.kind = e.kind
  a : d.a = e.a
  ell : d.ℓ = e.ℓ
  rStored : d.rStored = e.rStored
  pending : d.pending = e.pending
  clockIdx : d.clockIdx = e.clockIdx

theorem SameRecord.refl (d : SiteData) : SameRecord d d := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameRecord.symm {d e : SiteData} (h : SameRecord d e) : SameRecord e d :=
  ⟨h.kind.symm, h.a.symm, h.ell.symm, h.rStored.symm, h.pending.symm, h.clockIdx.symm⟩

theorem SameRecord.trans {d e f : SiteData} (h : SameRecord d e) (h' : SameRecord e f) :
    SameRecord d f :=
  ⟨h.kind.trans h'.kind, h.a.trans h'.a, h.ell.trans h'.ell, h.rStored.trans h'.rStored,
    h.pending.trans h'.pending, h.clockIdx.trans h'.clockIdx⟩

/-- **The records of the family are those of the stored layer at stage boundary `s`.** -/
def FamStored (rec : ℕ → FullOmega H.L H.m PrivCoord PrivVal → ℝ → Torus3D H.L → SiteData) :
    FamPred H PrivCoord PrivVal :=
  fun s ω st _ => ∀ E ∈ Set.Ioo P.u P.v, ∀ x, SameRecord ((st E).site x) (rec s ω E x)

/-- Stage `0`: the stored layer starts from the records of the stage-0 family. -/
theorem famStored_stage0 (S0 : Stage0StartData P H)
    {rec : ℕ → FullOmega H.L H.m PrivCoord PrivVal → ℝ → Torus3D H.L → SiteData}
    (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (h0 : ∀ E ∈ Set.Ioo P.u P.v, ∀ x, SameRecord ((initStageState P H S0 E).site x) (rec 0 ω E x)) :
    FamStored rec 0 ω (initStageState P H S0) S0.initCuts := h0

/-- If the stored records of `x` are constant on the cells of `x`'s node cuts, every family carrying
them satisfies the node clauses. -/
theorem FamStored.toNode
    {rec : ℕ → FullOmega H.L H.m PrivCoord PrivVal → ℝ → Torus3D H.L → SiteData}
    {c : ℕ → FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → Finset ℝ} {s : ℕ}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ}
    (h : FamStored rec s ω st cuts) (hsub : ∀ x, c s ω x ⊆ cuts)
    (hrec : ∀ x, ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell (c s ω x) E₁ E₂ → SameRecord (rec s ω E₁ x) (rec s ω E₂ x)) :
    FamNode c s ω st cuts where
  sub := hsub
  site_const := fun x E₁ h1 E₂ h2 hs => by
    have k := (h E₁ h1 x).trans ((hrec x E₁ h1 E₂ h2 hs).trans (h E₂ h2 x).symm)
    exact ⟨k.kind, k.pending, k.a, k.ell, k.clockIdx, k.rStored⟩

/-- **Every auxiliary site is pending at a stage boundary** (off the cuts).  The pointwise clause is
`GapA.Exec.AuxPending`, spelled out here so that this file does not import the sweep. -/
def FamAuxPending : FamPred H PrivCoord PrivVal :=
  FamPred.ofPointwise fun _ _ st => ∀ i, (st.site i).kind = .auxiliary → (st.site i).pending = true

/-- Stage `0`: every site is coupled. -/
theorem famAuxPending_stage0 (S0 : Stage0StartData P H) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    FamAuxPending 0 ω (initStageState P H S0) S0.initCuts :=
  fun _ _ _ _ h => nomatch h

end

end Anderson3D.Multiscale.MasterRepair3
