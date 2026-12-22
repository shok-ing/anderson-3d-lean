import Anderson3D.GapACondBridge
import Anderson3D.GapACondPos
import Anderson3D.GapLocIface
import Anderson3D.GapACondReadsK

/-!
# Part A: conditional law of every event determined by the run

The identity `tileP(E ∩ cyl(R0, v)) = fedP(E) * tileP(cyl(R0, v))` of `GapACondBridge` holds for
every event `E` that is a function of the states `runTilePrefixK T K st0 m initSign A_pass k ω` of
the run over a passive set `K ⊆ T.K_0` (`RunDet`). With `K = passSet T st0` it is applied to `GapLoc.trialFailM`, the numerical failure event together with the
second Laplacian record.
-/

namespace Anderson3D.OrdinaryTile.GapACond

open scoped BigOperators
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The family that feeds `R` and has entering masses `m` and passive set `T.K_0 ∩ K` at `T`. -/
@[reducible] def passFeedOf (T : TileConfig P H s l) (R : Finset (Torus3D H.L)) (m : Torus3D H.L → ℝ)
    (K : Finset (Torus3D H.L)) : GapAPass.PassFam :=
  { feedOf T R m with
    pass := fun {_ H' _ _} T' => T'.K_0 ∩ (if h : H'.L = H.L then h ▸ K else ∅)
    pass_sub := fun _ => Finset.inter_subset_left }

lemma passFeedOf_pass (T : TileConfig P H s l) (R : Finset (Torus3D H.L)) (m : Torus3D H.L → ℝ)
    {K : Finset (Torus3D H.L)} (hK : K ⊆ T.K_0) : (passFeedOf T R m K).pass T = K :=
  (congrArg (T.K_0 ∩ ·) (dite_eq_left (c := H.L = H.L) rfl)).trans (Finset.inter_eq_right.mpr hK)

/-- `E` only depends on the states of the run over the passive set `K`. -/
def RunDet (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (E : Finset (TileOmega P H T)) : Prop :=
  ∀ ω₁ ω₂ : TileOmega P H T, (∀ k,
    runTilePrefixK T K st0 m initSign A_pass k ω₁ =
      runTilePrefixK T K st0 m initSign A_pass k ω₂) → (ω₁ ∈ E ↔ ω₂ ∈ E)

/-- A run-determined event does not read coordinates of sites that are terminal or pending at the
start, nor, outside the late regime, of sites that are not slots of the tile. -/
theorem runDet_dependsOnlyOn (T : TileConfig P H s l) {K : Finset (Torus3D H.L)}
    (hK0 : K ⊆ T.K_0) (st0 : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    {E : Finset (TileOmega P H T)} (hE : RunDet T K st0 m initSign A_pass E)
    (B : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s)))
    (hslot : ∀ k, TileCoord.slot k ∉ B)
    (hB : ∀ (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)), TileCoord.phys x r ∈ B →
      x.1 ∉ st0.activeSet \ st0.pendingSet ∨ (x.1 ∉ T.Q_tile ∧ ¬ (T.isLate = true ∧ 1 ≤ s))) :
    ResetGeom.dependsOnlyOn (Finset.univ \ B) E := by
  intro ω₁ ω₂ hag
  let F : GapAPass.PassFam := passFeedOf T ∅ m K
  have hm : F.mass T = m := feedOf_mass T _ m
  have hK : F.pass T = K := passFeedOf_pass T _ m hK0
  refine hE ω₁ ω₂ fun k => ?_
  have h := (GapAPass.runTilePrefix_depends_on_readCoords T st0 initSign A_pass k ω₁ ω₂ fun c hc =>
      hag c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcB => by
        cases c with
        | slot j => exact hslot j hcB
        | phys x r =>
          obtain ⟨h1, h2⟩ := GapAPass.Reads.runTilePrefix_phys_read T st0 initSign A_pass k ω₁ x r hc
          rcases hB x r hcB with h3 | ⟨h3, h4⟩
          · exact h3 h1
          · exact h2.elim h3 h4⟩)).1
  change runTilePrefixK T (F.pass T) st0 (F.mass T) initSign A_pass k ω₁ =
    runTilePrefixK T (F.pass T) st0 (F.mass T) initSign A_pass k ω₂ at h
  rwa [hm, hK] at h

/-- **Exact conditional law of a run-determined event.** -/
theorem runDet_inter_cylinder_eq (T : TileConfig P H s l) {K : Finset (Torus3D H.L)}
    (hK0 : K ⊆ T.K_0) (st0 : GlobalStageState H.L)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (hist : HistOK T st0 R0 v) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    {E : Finset (TileOmega P H T)} (hE : RunDet T K st0 m initSign A_pass E) :
    (Anderson3D.OrdinaryTile.tileP T).eventProb (E ∩ Replay.FiniteProductSpace.cylinder R0 v) =
      (@tileP (histFeed T st0 R0 m) P H s l T).eventProb E *
        (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  classical
  let _ : FeedFam := histFeed T st0 R0 m
  have hproc : FeedFam.proc T = fedSites T st0 R0 := feedOf_proc T _ m
  -- the fed coordinates and the ones the run cannot read
  set A := R0.filter fun c => IsFed T c with hA
  have hfed_iff : ∀ (x : {x // x ∈ T.U_phys}) (r : Fin (H.m - s)), IsFed T (.phys x r) →
      TileCoord.phys x r ∈ R0 ∧ v (.phys x r) = false := by
    rintro x r ⟨hr, hx, -⟩
    rw [hproc] at hx
    obtain ⟨⟨hl, hs1⟩, hel, hz, r', hr'⟩ := (Finset.mem_filter.mp hx).2
    rcases hist.phys _ r' hr' with h | ⟨_, h⟩
    · exact absurd hel h
    · obtain ⟨h0, hv⟩ := h hl hs1
      have hrr : r' = r := Fin.ext (h0.trans hr.symm)
      rw [hrr] at hr' hv
      exact ⟨hr', hv⟩
  have hmemA : ∀ c, IsFed T c → c ∈ A := fun c hc => Finset.mem_filter.mpr ⟨by
    cases c with
    | slot k => exact absurd hc id
    | phys x r => exact (hfed_iff x r hc).1, hc⟩
  have hdepE : ResetGeom.dependsOnlyOn (Finset.univ \ (R0 \ A)) E := by
    refine runDet_dependsOnlyOn T hK0 st0 m initSign A_pass hE (R0 \ A)
      (fun k hk => hist.slot k (Finset.mem_sdiff.mp hk).1) fun x r hxr => ?_
    obtain ⟨hR, hnA⟩ := Finset.mem_sdiff.mp hxr
    rcases hist.phys x r hR with h | ⟨h1, h2⟩
    · exact Or.inl h
    · by_cases hel : x.1 ∈ st0.activeSet \ st0.pendingSet
      swap
      · exact Or.inl hel
      refine Or.inr ⟨h1, fun hl => hnA (hmemA _ ⟨(h2 hl.1 hl.2).1, ?_, h1⟩)⟩
      rw [hproc]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hel, x.2, r, hR⟩
  have hsplit : Replay.FiniteProductSpace.cylinder R0 v =
      Replay.FiniteProductSpace.cylinder A v ∩ Replay.FiniteProductSpace.cylinder (R0 \ A) v := by
    ext ω
    simp only [Replay.FiniteProductSpace.cylinder, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    refine ⟨fun h => ⟨fun i hi => h i (Finset.mem_filter.mp hi).1, fun i hi => h i hi.1⟩,
      fun h i hi => ?_⟩
    by_cases hiA : i ∈ A
    · exact h.1 i hiA
    · exact h.2 i ⟨hi, hiA⟩
  have hdcyl : ∀ (S : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))),
      ResetGeom.dependsOnlyOn S (Replay.FiniteProductSpace.cylinder S v) := by
    intro S ω₁ ω₂ h
    simp only [Replay.FiniteProductSpace.cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 i hi => (h i hi).symm.trans (h1 i hi), fun h2 i hi => (h i hi).trans (h2 i hi)⟩
  have hdA : ResetGeom.dependsOnlyOn (Finset.univ \ (R0 \ A)) (Replay.FiniteProductSpace.cylinder A v) := by
    intro ω₁ ω₂ h
    exact hdcyl A ω₁ ω₂ fun i hi => h i (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h' => (Finset.mem_sdiff.mp h').2 hi⟩)
  have hdEA : ResetGeom.dependsOnlyOn (Finset.univ \ (R0 \ A))
      (E ∩ Replay.FiniteProductSpace.cylinder A v) := by
    intro ω₁ ω₂ h
    rw [Finset.mem_inter, Finset.mem_inter]
    exact and_congr (hdepE ω₁ ω₂ h) (hdA ω₁ ω₂ h)
  have hlaw := eventProb_inter_cylinder_eq_pointMass (tileP T) (Anderson3D.OrdinaryTile.tileP T) A v
    (fun c hc => by
      have hf := (Finset.mem_filter.mp hc).2
      cases c with
      | slot k => exact absurd hf id
      | phys x r => rw [(hfed_iff x r hf).2]; exact margin_phys_fed_false T x r hf)
    (fun c hc y hy => by
      have hf := (Finset.mem_filter.mp hc).2
      cases c with
      | slot k => exact absurd hf id
      | phys x r =>
        rw [(hfed_iff x r hf).2] at hy
        rw [show y = true from Bool.eq_true_of_not_eq_false hy]
        exact margin_phys_fed_true T x r hf)
    (fun c hc y => by
      cases c with
      | slot k => rfl
      | phys x r => exact margin_phys_unfed T x r (fun h => hc (hmemA _ h)) y) E
  rw [hsplit, ← Finset.inter_assoc,
    ResetGeom.eventProb_inter_disjoint_supp _ Finset.sdiff_disjoint _ _ hdEA (hdcyl _),
    ResetGeom.eventProb_inter_disjoint_supp _ Finset.sdiff_disjoint _ _ hdA (hdcyl _), hlaw]
  ring

/-! ## The failure event with the second Laplacian record -/

lemma tileNumFailEventK_runDet (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) :
    RunDet T K st0 m initSign A_pass (tileNumFailEventK T K st0 m initSign A_pass) :=
    fun ω₁ ω₂ h => by
  simp only [tileNumFailEventK, Finset.mem_filter, Finset.mem_univ, true_and, h]

lemma trialFailM_runDet (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) :
    RunDet T (passSet T st0) st0 m initSign A_pass (GapLoc.trialFailM T st0 m initSign A_pass) := fun ω₁ ω₂ h => by
  unfold GapLoc.trialFailM trialFailK
  rw [Finset.mem_union, Finset.mem_union,
    tileNumFailEventK_runDet T (passSet T st0) st0 m initSign A_pass ω₁ ω₂ h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

/-- Conditional bound for `trialFailM` from the bound under the fed law. -/
theorem trialFailM_inter_cylinder_le (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (hist : HistOK T st0 R0 v) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ)
    {b : ℝ} (hb : (@tileP (histFeed T st0 R0 m) P H s l T).eventProb
      (GapLoc.trialFailM T st0 m initSign A_pass) ≤ b) :
    (Anderson3D.OrdinaryTile.tileP T).eventProb
        (GapLoc.trialFailM T st0 m initSign A_pass ∩ Replay.FiniteProductSpace.cylinder R0 v) ≤
      b * (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  rw [runDet_inter_cylinder_eq T (passSet_sub_K0 T st0) st0 R0 v hist m initSign A_pass
    (trialFailM_runDet T st0 m initSign A_pass)]
  exact mul_le_mul_of_nonneg_right hb (Replay.FiniteProductSpace.eventProb_nonneg _ _)

section FullSpace

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

/-- **Full-space bound for `trialFailM`**: `P_full(C ∩ {fail}) ≤ b P_full(C)` for a history cylinder
`C` that fixes the tile coordinates `R0` to `v` and reads no other coordinate of the tile, if `b`
bounds the failure probability under the fed law. -/
theorem trialFailM_piece_prob_le {T : TileConfig P H s l}
    (E : GapAProb.TileFullEmbedding P H PrivCoord PrivVal P_priv T)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (C : Finset (Multiscale.FullOmega H.L H.m PrivCoord PrivVal))
    (hfix : ∀ ω ∈ C, ∀ c ∈ R0, E.pull ω c = v c)
    (hfresh : ResetGeom.dependsOnlyOn (Finset.univ \ E.freshReadCoords R0) C)
    (st0 : GlobalStageState H.L) (hist : HistOK T st0 R0 v) (m : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) {b : ℝ}
    (hb : (@tileP (histFeed T st0 R0 m) P H s l T).eventProb
      (GapLoc.trialFailM T st0 m initSign A_pass) ≤ b) :
    (Multiscale.fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => E.pull ω ∈ GapLoc.trialFailM T st0 m initSign A_pass) ≤
      b * (Multiscale.fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C :=
  E.cyl_fail_le_of_fixed R0 v C hfix hfresh _ hist.cylinder_pos
    (trialFailM_inter_cylinder_le T st0 R0 v hist m initSign A_pass hb)

end FullSpace

end

end Anderson3D.OrdinaryTile.GapACond
