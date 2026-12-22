import Anderson3D.GapLocRun
import Anderson3D.GapBIn9

/-!
# Replay locality: the clearing decisions of the heat step as stored data

`clearLoc`: the cuts `decCuts` and decisions `decAt` of the heat step, read from the stored records in
the ball `recBall H s y`, as clearing data of the stored run.

* `clearLocOK`: they read only the records in the ball, concern only its sites, and do not see signs
  outside the installed and failed sets (`dec_unread`).
* `clearLoc_sample`: they read the sample only over the ball.
* `clearLoc_count`: number of cuts.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.HeatExec Anderson3D.HeatDynamics Anderson3D.AdaptiveHeat
open Anderson3D.GapBIn Anderson3D.HeatScores Anderson3D.StageTrans Anderson3D.ResetGeom
open Anderson3D.Multiscale Anderson3D.GapB
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- Record read by the heat step. -/
def toSiteRec (q : SRec) : SiteRec := ⟨q.site.kind, q.site.a, q.site.rStored, q.site.pending⟩

lemma self_mem_recBall (s : Fin H.m) (y : Torus3D H.L) : y ∈ recBall H s y := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [ResetGeom.torusL1Dist_self, Nat.cast_zero]
  exact Real.rpow_nonneg (H.clock_pos _).le _

variable (P H PrivCoord PrivVal) in
open Classical in
/-- **Clearing data of stage `s + 1`** from the heat step. -/
def clearLoc (B0 : ℕ) (C : ℝ) (s : Fin H.m) :
    ClearLoc (FullOmega H.L H.m PrivCoord PrivVal) (Torus3D H.L) where
  Nb := recBall H s
  sub y ω r K := decCuts P H B0 s y ω (fun x => toSiteRec (r x)) K
  dec y ω r K e := ((decAt P H B0 C s y ω (fun x => toSiteRec (r x)) K e).V,
    (decAt P H B0 C s y ω (fun x => toSiteRec (r x)) K e).F)
  nb' x := Finset.univ.filter fun y => x ∈ recBall H s y
  η ω := fullOmegaTrueSign ω
  σ := P.σ

/-- Installed and failed sites lie in the ball of the anchor. -/
lemma decAt_range {B0 : ℕ} {C : ℝ} {s : Fin H.m} {y : Torus3D H.L}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {R : Torus3D H.L → SiteRec} {K : Set ℝ} {e : ℝ}
    {x : Torus3D H.L}
    (h : x ∈ (decAt P H B0 C s y ω R K e).V ∪ (decAt P H B0 C s y ω R K e).F) : x ∈ recBall H s y := by
  classical
  rcases decCtxs_cases P H B0 s y ω R K with ⟨_, h1⟩ | ⟨hok, ctx, h1, hctx⟩
  · rw [decAt_empty h1] at h; simp at h
  · rw [decAt_eq h1, ctxDec_union] at h
    rcases Finset.mem_union.mp h with h | h
    · rw [hctx.inp.B_eq] at h
      exact recCore_cutRec_sub _ h
    · obtain ⟨hx, _⟩ := mem_T_ext.mp h
      exact hok.2.2.1 (hctx.inp.Q_eq ▸ ctx.D.inp.hA0_sub_Q
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)

theorem clearLocOK (B0 : ℕ) (C : ℝ) (s : Fin H.m) :
    ClearLocOK (clearLoc P H PrivCoord PrivVal B0 C s) P.u P.v where
  self := self_mem_recBall s
  self' x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, self_mem_recBall s x⟩
  sub c ω r r' h := by
    funext K
    exact decCuts_rec fun x hx => congrArg toSiteRec (h x hx)
  dec c ω r r' h := by
    funext K e
    have h' := decAt_rec (P := P) (B0 := B0) (C := C) (ω := ω) (K := K)
      (R := fun x => toSiteRec (r x)) (R' := fun x => toSiteRec (r' x)) (s := s) (y := c)
      fun x hx => congrArg toSiteRec (h x hx)
    change ((decAt P H B0 C s c ω (fun x => toSiteRec (r x)) K e).V, _) = _
    rw [h']
    rfl
  range c ω r K e x h :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, decAt_range (Finset.mem_union.mpr h)⟩
  unread c ω ω' r I e he hI hsub h := by
    obtain ⟨_, h2⟩ := cell_of_sameCell he hI
    obtain ⟨_, g2, g3⟩ := dec_unread (ω' := ω') (C := C) h2 hsub fun x hx => h x (Finset.mem_union.mp hx)
    exact ⟨Set.ext g2, (congrArg (fun d : HeatDecision H.L => (d.V, d.F)) g3).symm⟩

section Sample

variable [Fintype PrivCoord] [DecidableEq PrivCoord]

/-- **The heat step reads the sample only over its ball.** -/
theorem clearLoc_sample (privSite : PrivCoord → Torus3D H.L) (B0 : ℕ) (C : ℝ) (s : Fin H.m) :
    StepSample (clearLayer (clearLoc P H PrivCoord PrivVal B0 C s))
      (fun y => fullSpatialSupport (m := H.m) privSite (recBall H s y))
      (fun y => fullSpatialSupport (m := H.m) privSite (recBall H s y)) where
  sub c ω ω' r h := funext fun _ => decCuts_sample h
  dec c ω ω' r h := by
    funext K e
    have h' := decAt_sample (P := P) (B0 := B0) (C := C) (K := K)
      (R := fun x => toSiteRec (r x)) (s := s) (y := c) h
    change ((decAt P H B0 C s c ω (fun x => toSiteRec (r x)) K e).V, _) = _
    rw [h']
    rfl
  out x ω ω' r h := by
    funext d
    change commitRec _ (fullOmegaTrueSign ω x) _ _ _ = commitRec _ (fullOmegaTrueSign ω' x) _ _ _
    rw [HeatTrialInputs.trueSign_eq_of_agree _ h (self_mem_recBall s x)]

end Sample

theorem clearLoc_count (B0 : ℕ) (C : ℝ) (s : Fin H.m) (y : Torus3D H.L)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (r : Torus3D H.L → SRec) (K : Set ℝ) :
    ((clearLoc P H PrivCoord PrivVal B0 C s).sub y ω r K).card ≤ decBound P H s.val :=
  card_decCuts_le ω _ K

end

end Anderson3D.GapLoc
