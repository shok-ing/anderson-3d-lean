import Anderson3D.GapBIn23

/-!
# Part C glue: the support clause of `ordFail` for the concrete stored run

The geometry of the boxes and the sum of the radii are `runGeom_sched` and `hrad_sched` (`GapBIn23`);
the only smallness condition is `clock 0 ≤ radT B Nc q`.
-/

namespace Anderson3D.GapCGlue

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapBIn
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}

/-- **Clause `ordNumFail_supp` for the concrete run**, for resets of range `t_{s+1}^-10`. -/
theorem schedOrdFail_supp (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (C : ℝ)
    {T : StoredData I} (hT : StoredDataOK T) (S0 : Stage0StartData P H)
    (ht : H.clock 0 ≤ radT I.B P.Nc P.q)
    (h1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ))
    (h2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ))
    (s : Fin H.m) (y : Torus3D H.L) :
    ResetGeom.dependsOnlyOn
      (fullSpatialSupport (m := H.m) privSite
        (Finset.univ.filter fun u : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)))
      (ordFail (schedRunLoc F A_pass B0 C T S0) s y) := by
  refine ordFail_supp (runGeom_sched F A_pass B0 C hT S0 (ht.trans (min_le_left _ _)) h1 h2)
    (schedRunLocOK F A_pass B0 C hT S0) s y ?_
  have h3 := hrad_sched H I.B ht s
  have h4 : 0 ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) := Real.rpow_nonneg (H.clock_pos _).le _
  have h5 : (schedRad H I.B s).r1 = (H.clock (s.val + 1)) ^ (-10 : ℝ) := rfl
  unfold midRad at h3
  linarith

end

end Anderson3D.GapCGlue
