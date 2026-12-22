import Anderson3D.GapCCoreRun

/-!
# Part C, commit core: stored records of the committed state

* `hasRec_cst` : off the cuts, the committed state carries the records of the stored run after the
  clearing step (`clearPair`).
* `runNst_env` : the state at the exact root has the
  kinds, potentials and `ℓ` of these records, and its exact values are within the start distance of
  their stored values.
-/

namespace Anderson3D.GapCCore

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapCLegal Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapLoc Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

/-- A reset changes neither kinds nor potentials nor `ℓ`. -/
lemma updateActiveR_env {L : ℕ} [NeZero L] (st : GlobalStageState L) (rE rS) (i : Torus3D L) :
    ((updateActiveR st rE rS).site i).kind = (st.site i).kind ∧
      ((updateActiveR st rE rS).site i).a = (st.site i).a ∧
        ((updateActiveR st rE rS).site i).ℓ = (st.site i).ℓ := ⟨rfl, rfl, rfl⟩

/-- The commit does not change stored values. -/
lemma applySimultaneousCommit_rStored {L : ℕ} [NeZero L] (st : GlobalStageState L) (σ : ℝ)
    (η : Torus3D L → Bool) (V F : Finset (Torus3D L)) (i : Torus3D L) :
    ((applySimultaneousCommit st σ η V F).site i).rStored = (st.site i).rStored := by
  dsimp only [applySimultaneousCommit]
  split_ifs <;> rfl

/-- **The commit of the stored run carries the records of `clearPair`.** -/
theorem hasRec_clear {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} (s : Fin H.m) (p : Pr H) (E : ℝ)
    {st : GlobalStageState H.L} (h : HasRec st ((midPair RL P.u P.v ω s p).2 E)) :
    HasRec (applySimultaneousCommit st (RL.clear s).σ ((RL.clear s).η ω) (clearV RL P.u P.v ω s p E)
      (clearF RL P.u P.v ω s p E)) ((clearPair RL P.u P.v ω s p).2 E) := by
  classical
  intro x
  set d := ancDec (clearLayer (RL.clear s)) P.u P.v ω (midPair RL P.u P.v ω s p).1
    (midPair RL P.u P.v ω s p).2 E with hd
  have hr : ∀ c, x ∈ (d c).1 ∨ x ∈ (d c).2 → c ∈ (RL.clear s).nb' x := fun c hc =>
    (hD.clear s).range _ _ _ _ _ x hc
  have e1 : x ∈ clearV RL P.u P.v ω s p E ↔ ∃ c ∈ (RL.clear s).nb' x, x ∈ (d c).1 := by
    unfold clearV
    rw [Finset.mem_biUnion]
    exact ⟨fun ⟨c, _, hc⟩ => ⟨c, hr c (Or.inl hc), hc⟩, fun ⟨c, _, hc⟩ => ⟨c, Finset.mem_univ _, hc⟩⟩
  have e2 : x ∈ clearF RL P.u P.v ω s p E ↔ ∃ c ∈ (RL.clear s).nb' x, x ∈ (d c).2 := by
    unfold clearF
    rw [Finset.mem_biUnion]
    exact ⟨fun ⟨c, _, hc⟩ => ⟨c, hr c (Or.inr hc), hc⟩, fun ⟨c, _, hc⟩ => ⟨c, Finset.mem_univ _, hc⟩⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := eraseExact_eq_iff.mp (h x)
  change _ = eraseExact (commitRec (RL.clear s).σ ((RL.clear s).η ω x)
    (∃ c ∈ (RL.clear s).nb' x, x ∈ (d c).1) (∃ c ∈ (RL.clear s).nb' x, x ∈ (d c).2)
    ((midPair RL P.u P.v ω s p).2 E x)).site
  unfold commitRec applySimultaneousCommit
  dsimp only
  by_cases hV : x ∈ clearV RL P.u P.v ω s p E
  · rw [ite_eq_left hV, ite_eq_left (e1.mp hV)]
    exact eraseExact_eq_iff.mpr ⟨rfl, rfl, g3, g4, rfl, g6⟩
  · rw [ite_eq_right hV, ite_eq_right fun h' => hV (e1.mpr h')]
    by_cases hF : x ∈ clearF RL P.u P.v ω s p E
    · rw [ite_eq_left hF, ite_eq_left (e2.mp hF)]
      exact eraseExact_eq_iff.mpr ⟨g1, g2, g3, g4, rfl, g6⟩
    · rw [ite_eq_right hF, ite_eq_right fun h' => hF (e2.mpr h')]
      exact h x

variable [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)]

/-- **The committed state carries the records of `clearPair`**, off the cuts of the commit. -/
theorem hasRec_cst {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v) {B0 : ℕ} {C : ℝ}
    (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    (hr : RecQm RL (s.val + 1) ω pre.nextState pre.stageCuts) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hc : E ∉ allCuts RL B0 C ω s pre) :
    HasRec (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (runV RL B0 C ω s pre E)
      (runF RL B0 C ω s pre E))
      ((clearPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).2 E) := by
  have hsub : clrCuts pre (GapCCore.runNode RL ω s) B0 ⊆ allCuts RL B0 C ω s pre :=
    Finset.subset_union_left
  have hF : E ∉ pre.stageCuts := fun h => hc (hsub (stageCuts_sub_clrCuts h))
  obtain ⟨h1, h2⟩ := clearVF_eq hD (hcl s) (runPair_const ω hD s.val) (hasRec_of_recQm hr) hE hsub hc
  have hσ : (RL.clear s).σ = P.σ := by rw [hcl s]; rfl
  have hη : (RL.clear s).η ω = fullOmegaTrueSign ω := by rw [hcl s]; rfl
  have h := hasRec_clear hD s (runPair RL P.u P.v ω s.val) E (hasRec_of_recQm hr E hE hF)
  rw [h1, h2, hσ, hη] at h
  exact h

/-- **The state at the exact root against the stored records.** -/
theorem runNst_env {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v) {B0 : ℕ} {C K d : ℝ}
    (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    (hr : RecQm RL (s.val + 1) ω pre.nextState pre.stageCuts) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hc : E ∉ allCuts RL B0 C ω s pre) (r₂)
    (hroot : RootState P H s.val (pre.nextState E) (runNst RL B0 C K ω s pre E r₂) d) :
    let r := (clearPair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).2 E
    let S := runNst RL B0 C K ω s pre E r₂
    (∀ i, (r i).site.kind = (S.site i).kind ∧ (r i).site.a = (S.site i).a ∧
      (r i).site.ℓ = (S.site i).ℓ) ∧
      ∀ i ∈ S.activeSet, ‖(r i).site.rStored - (S.site i).rExact‖ ≤ d := by
  have hrec := hasRec_cst hD hcl hr hE hc
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · obtain ⟨g1, g2, g3, -⟩ := eraseExact_eq_iff.mp (hrec i)
    obtain ⟨k1, k2, k3⟩ := updateActiveR_env (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E)
      (runV RL B0 C ω s pre E) (runF RL B0 C ω s pre E)) (fun j =>
        ((cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (runV RL B0 C ω s pre E)
          (runF RL B0 C ω s pre E)).site j.1).rExact +
          secondResetZ (P := P) (H := H) (coreRad H K s.val) (fullOmegaTrueSign ω) (pre.nextState E)
            (runV RL B0 C ω s pre E) (runF RL B0 C ω s pre E) j) r₂ i
    exact ⟨g1.symm.trans k1.symm, g2.symm.trans k2.symm, g3.symm.trans k3.symm⟩
  · obtain ⟨-, -, -, g4, -⟩ := eraseExact_eq_iff.mp (hrec i)
    rw [← g4, applySimultaneousCommit_rStored]
    exact hroot.start i hi

end

end Anderson3D.GapCCore
