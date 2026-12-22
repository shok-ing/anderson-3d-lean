import Anderson3D.GapARetryRecSmall
import Anderson3D.GapAPreCapsRun

/-!
# Part A, form records of the path to a trial: assembly

* `tileAt`: the tile at a position of the order.
* **`trialRecordsStep_of_blocks`**: `TrialRecordsStep` at position `j` from the record bounds of the finished tiles
  before `j`, of the trial at `j` at its good prefixes, and the far sum of these `j + 1` tiles.
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapA.Exec
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin Anderson3D.GapA.Sched
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass
open Anderson3D.Multiscale AndersonTools

noncomputable section

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P : ScaleParams} {H : HorizonConfig P}
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

/-- Larger error. -/
lemma energyRecords_mono {st_in : GlobalStageState H.L} {n : ℕ} {Ms : ℕ → MassState H.L}
    {Cb m₀ ε ε' : ℝ} (h : EnergyRecords P st_in n Ms Cb m₀ ε) (hε : ε ≤ ε') :
    EnergyRecords P st_in n Ms Cb m₀ ε' := by
  obtain ⟨N, M, bd, Qa, Ra, Fa, δ, ε_a, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨N, M, bd, Qa, Ra, Fa, δ, ε_a, h1, h2, h3, h4, h5, h6.trans hε⟩

variable (F : SeedFam P_priv I pSite) (A_pass : ℝ)
  (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)

/-- The tile at position `a`, and the tile at position `j` beyond the end. -/
def tileAt (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) (a : ℕ) : Fin (I.grid s).nT :=
  if h : a < (sched F A_pass signOf s).order.length then (sched F A_pass signOf s).order[a]
  else (sched F A_pass signOf s).order[j]

lemma tileAt_eq (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) {a : ℕ}
    (ha : a < (sched F A_pass signOf s).order.length) :
    tileAt F A_pass signOf s j hj a = (sched F A_pass signOf s).order[a] := by
  unfold tileAt; exact dite_eq_left ha

lemma tileAt_inj (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length) :
    Set.InjOn (tileAt F A_pass signOf s j hj) (Finset.range (j + 1) : Set ℕ) := by
  intro a ha b hb h
  have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
  have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
  rw [tileAt_eq F A_pass signOf s j hj (by omega), tileAt_eq F A_pass signOf s j hj (by omega)] at h
  exact ((sched_valid F A_pass signOf s).order_nodup.getElem_inj_iff).1 h

variable {F A_pass signOf s} {ω : FullOmega H.L H.m PrivCoord PrivVal}
  {d : ∀ k, TileDecision (sched F A_pass signOf s) k} {st0 : GlobalStageState H.L}
  {ηs : Torus3D H.L → Bool}

/-- **Form records along the path "tiles before `j`, then a trial at `j`".** Inputs: the record bound of
each finished tile before `j`, the record bound of the trial at its good prefixes (which may use the
prestate condition at the good prefixes before), the far sum. -/
theorem trialRecordsStep_of_blocks {j : ℕ} (hj : j < (sched F A_pass signOf s).order.length)
    (ht : H.clock s.val ≤ schedTstar I.B) (hleg : LegalStageBoundary P H ηs st0)
    (hst : st0.stage = s.val) (aux : ℕ → Bool)
    {σ₁ : Torus3D H.L → Bool} {st1 : GlobalStageState H.L} {C₀ C₁ C_pre δ : ℝ} (hC0 : 0 ≤ C₀)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ C₁ * formClk (H.clock s.val))
    {Fa : ℕ → ({i // i ∈ st0.activeSet} ⊕ {i // i ∈ st0.activeSet} → ℂ) →
      (Torus3D H.L → ℂ) → ℝ}
    (hfin : ∀ a < j, BlockRec P st0.activeSet (H.clock 0 * H.clock s.val)
      (sweepSeq (sched F A_pass signOf s) ω d st0) (sweepBd (sched F A_pass signOf s) d a)
      (sweepBd (sched F A_pass signOf s) d (a + 1))
      (boxQ st0.activeSet (I.cfg s (tileAt F A_pass signOf s j hj a) (aux a)))
      (boxRa I s (tileAt F A_pass signOf s j hj a)) (C₀ * formClk (H.clock s.val)) (Fa a))
    (hlast : ∀ (ωT : TileOmega P H (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j))) (k : ℕ),
      k < (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j)).numSlots →
      prefixGood (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j))
        (fun i => runTilePrefixK (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j))
          (passSet (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j)) st1) st1
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) k →
      (∀ i < k, prefixGood (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j))
          (fun i => runTilePrefixK (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j))
            (passSet (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j)) st1) st1
            (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) i →
        TilePrestateCondKS P H (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j))
          (passSet (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j)) st1) A_pass C_pre
          (runTilePrefixK (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j))
            (passSet (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j)) st1) st1
            (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT)) →
      BlockRec P st0.activeSet (H.clock 0 * H.clock s.val)
        (trialSeq (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j)) st1
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass ωT
          (sweepSeq (sched F A_pass signOf s) ω d st0 (sweepBd (sched F A_pass signOf s) d j)))
        0 (k + 1) (boxQ st0.activeSet (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j)))
        (boxRa I s (tileAt F A_pass signOf s j hj j)) (C₀ * formClk (H.clock s.val)) (Fa j))
    (hfar : ∀ f v, ∑ a ∈ Finset.range (j + 1), Fa a f v ≤
      δ * splitE portSiteOf (H.clock 0 * H.clock s.val) Finset.univ Finset.univ f v) :
    TrialRecordsStep F A_pass signOf s ω d st0 j
      (I.cfg s (tileAt F A_pass signOf s j hj j) (aux j)) σ₁ st1 C_pre
      (recC P C₀ C₁ P.C_broad ((P.c_r / P.C_A) ^ 2) * formClk (H.clock s.val)) := by
  intro ωT k hk hg hpre
  have hCA : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  have hcr := P.hcr_pos
  have hcb : 0 ≤ P.C_broad := (P.hcbroad_pos.trans_le P.hcbroad_le).le
  exact path_energyRecords I s ht hleg.t0_eq (by rw [hleg.t_eq, hst]) (by unfold sweepBd; rfl) sweepBd_mono
    (tileAt_inj F A_pass signOf s j hj) aux hC0 hcb le_rfl (by positivity) hδ hδ1 hfin k
    (hlast ωT k hk hg hpre) hfar

end

end Anderson3D.OrdinaryTile.GapARetry
