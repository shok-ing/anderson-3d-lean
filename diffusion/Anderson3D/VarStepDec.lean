import Anderson3D.GapBIn10

/-!
# When a clearing anchor acts: only discrete tests

`DecOK` asks that a heat context exists for all admissible core values. A context contains many inequalities between real numbers, so
`DecOK` looks like a test on real numbers without a factor. `decOK_iff` : along the run it is equivalent to discrete conditions on
the records in the ball of the anchor (stage, pending, anchor of its component) and one comparison of an integer with a power of
the clock (the size of the component). The bounds on real numbers never decide.
-/

namespace Anderson3D.VarStep

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.HeatExec Anderson3D.ResetGeom
open Anderson3D.Multiscale Anderson3D.GapB Anderson3D.GapBIn
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {privSite : PrivCoord → Torus3D H.L}
    {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}

/-- **An anchor acts if and only if** the stage is a clearing stage, the site is pending, it is the anchor of its component in the
records of the ball, and this component has at most `t^(-ν)` sites. -/
theorem decOK_iff (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre node) {B0 : ℕ}
    (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))
    {s : Fin H.m} {ω : FullOmega H.L H.m PrivCoord PrivVal} {E : ℝ} (hE : E ∈ Ioo P.u P.v) (hF : E ∉ (pre ω s).stageCuts)
    (hlam : H.lam ≤ (heatConstsOf P B0).lamStar) (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar)
    {y : Torus3D H.L} (hU : E ∉ node ω s y) :
    let R := cutRec H s y (recFull ((pre ω s).nextState E))
    DecOK P H B0 s y R (kLo P (inCell node ω s y E)) (kHi P (inCell node ω s y E)) ↔
      s.val + 1 ≤ H.J_clear ∧ y ∈ recPend R ∧ y = compAnchor (recCore R (H.clock (s.val + 1)) y) ∧
        ((recCore R (H.clock (s.val + 1)) y).card : ℝ) ≤ H.clock (s.val + 1) ^ (-Freedman.nuPar) := by
  classical
  intro R
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    obtain ⟨ctx, hc⟩ := h4 (fun _ => 0) fun _ => by rw [abs_zero]; exact P.hσ0.le
    exact ⟨h1, hc.pend, h2, hc.small⟩
  · rintro ⟨hJ, hyR, hanc, hsm⟩
    obtain ⟨hst, hleg⟩ := (pre ω s).legal_next E hE hF
    obtain ⟨hcell, hEc⟩ := cell_of_sameCell hE hU
    have hR : R = recOf (recBall H s y) ((pre ω s).nextState E) := cutRec_recFull s y _
    rw [hR] at hyR hanc hsm ⊢
    have hyP : y ∈ ((pre ω s).nextState E).pendingSet := by
      rw [recPend_recOf] at hyR; exact (Finset.mem_inter.mp hyR).1
    obtain ⟨-, -, h3⟩ := recCore_eq hleg hst (hok s hJ) hyP hsm
    refine ⟨hJ, hanc, h3, fun c hc => ?_⟩
    exact exists_localCtx (pre ω s).nextState hJ (hok s hJ) B0 hlam hsmall (pre ω s).stageCuts
      hcell.bounds.2.1 hcell.bounds.1 hcell.bounds.2.2
      (fun E' g1 g2 => (pre ω s).legal_next E' (hcell.sub g1) g2)
      (fun E' g1 g2 => hrep.energy ω s hJ E' (hcell.sub g1) g2)
      (fun E' g1 g2 => hrep.coupled ω s hJ E' (hcell.sub g1) g2)
      (fun E' g1 g2 => (recAt_eq hrep hJ hcell g1 g2).trans (recAt_eq hrep hJ hcell hEc hF).symm)
      hyR hsm fun b _ => hc b

end

end Anderson3D.VarStep
