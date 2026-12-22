import Anderson3D.GapARetryRecTrial
import Anderson3D.GapBIn37

/-!
# Part A, form records of the path to a trial, below one clock

* `tileFar`: the far term of one tile (`GapBIn.farT` with the row constants of the clock).
* **`exists_trialRecordsStep`**: one clock `t₀`, chosen before the scale parameters and the horizon, below
  which the record bounds of the tiles give `TrialRecordsStep` with error `recC .. * formClk`; the
  tile at `j` may be a first trial or a retry (`aux`).
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapA.Exec
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin Anderson3D.GapA.Sched
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapBIn
open Anderson3D.Multiscale AndersonTools

noncomputable section

/-- Far term of one tile. It does not depend on the trial, on its sample or on the prefix. -/
def tileFar {P : ScaleParams} {H : HorizonConfig P} (p : RowPar) (A_pass : ℝ) (hA : 0 ≤ A_pass) (ρ₁ : ℝ)
    (hρ : ρ₁ < 1) (Pm : ℝ) (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT)
    {A₀ : Finset (Torus3D H.L)} (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) : ℝ :=
  farT (wtC (farK (rowK p (clkOf H s.val)) A_pass hA ρ₁ hρ).κ Pm) (rowK p (clkOf H s.val)).ν
    (H.clock s.val ^ (-6 : ℝ)) (rowK p (clkOf H s.val)).N (I.cfg s k false).K_0 (I.cfg s k false).Q_0 f v

/-- **Form records of the path to a trial**, first trial (`aux = false`) or retry (`aux = true`). -/
theorem exists_trialRecordsStep (p : RowPar) (B₀ : ℕ) (hCT : p.CT = schedC B₀) (A_pass : ℝ)
    (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) {Pm : ℝ} (hPm : 0 ≤ Pm) {C₀ : ℝ} (hC0 : 0 ≤ C₀) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P)
      (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type)
      [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
      (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
      (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
      (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
      (st0 : GlobalStageState H.L) (ηs : Torus3D H.L → Bool) (j : ℕ)
      (hj : j < (sched F A_pass signOf s).order.length) (aux : Bool) (σ₁ : Torus3D H.L → Bool)
      (st1 : GlobalStageState H.L) (C_pre : ℝ),
      I.B = B₀ → H.clock s.val ≤ t₀ → LegalStageBoundary P H ηs st0 → st0.stage = s.val →
      (∀ (a : ℕ) (ha : a < (sched F A_pass signOf s).order.length), a < j →
        BlockRec P st0.activeSet (H.clock 0 * H.clock s.val)
          (sweepSeq (sched F A_pass signOf s) ω d st0) (sweepBd (sched F A_pass signOf s) d a)
          (sweepBd (sched F A_pass signOf s) d (a + 1))
          (boxQ st0.activeSet (I.cfg s (sched F A_pass signOf s).order[a] false))
          (boxRa I s (sched F A_pass signOf s).order[a]) (C₀ * formClk (H.clock s.val))
          (tileFar p A_pass hA ρ₁ hρ Pm I s (sched F A_pass signOf s).order[a])) →
      (∀ (ωT : TileOmega P H (I.cfg s (sched F A_pass signOf s).order[j] aux)) (k : ℕ),
        k < (I.cfg s (sched F A_pass signOf s).order[j] aux).numSlots →
        prefixGood (I.cfg s (sched F A_pass signOf s).order[j] aux) (fun i =>
          runTilePrefixK (I.cfg s (sched F A_pass signOf s).order[j] aux)
            (passSet (I.cfg s (sched F A_pass signOf s).order[j] aux) st1) st1
            (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) k →
        (∀ i < k, prefixGood (I.cfg s (sched F A_pass signOf s).order[j] aux) (fun i =>
            runTilePrefixK (I.cfg s (sched F A_pass signOf s).order[j] aux)
              (passSet (I.cfg s (sched F A_pass signOf s).order[j] aux) st1) st1
              (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT) i →
          TilePrestateCondKS P H (I.cfg s (sched F A_pass signOf s).order[j] aux)
            (passSet (I.cfg s (sched F A_pass signOf s).order[j] aux) st1) A_pass C_pre
            (runTilePrefixK (I.cfg s (sched F A_pass signOf s).order[j] aux)
              (passSet (I.cfg s (sched F A_pass signOf s).order[j] aux) st1) st1
              (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass i ωT)) →
        BlockRec P st0.activeSet (H.clock 0 * H.clock s.val)
          (trialSeq (I.cfg s (sched F A_pass signOf s).order[j] aux) st1
            (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass σ₁ A_pass ωT
            (sweepSeq (sched F A_pass signOf s) ω d st0 (sweepBd (sched F A_pass signOf s) d j)))
          0 (k + 1) (boxQ st0.activeSet (I.cfg s (sched F A_pass signOf s).order[j] aux))
          (boxRa I s (sched F A_pass signOf s).order[j]) (C₀ * formClk (H.clock s.val))
          (tileFar p A_pass hA ρ₁ hρ Pm I s (sched F A_pass signOf s).order[j])) →
      TrialRecordsStep F A_pass signOf s ω d st0 j (I.cfg s (sched F A_pass signOf s).order[j] aux) σ₁
        st1 C_pre (recC P C₀ 1 P.C_broad ((P.c_r / P.C_A) ^ 2) * formClk (H.clock s.val)) := by
  obtain ⟨t₁, h1, hfar⟩ := exists_far_sched p B₀ hCT A_pass hA ρ₁ hρ hPm one_pos
  refine ⟨min t₁ (schedTstar B₀), lt_min h1 (schedTstar_pos B₀), ?_⟩
  intro P H PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf s ω d st0 ηs j hj aux σ₁ st1 C_pre hB hs
    hleg hst hfin hlast
  subst hB
  obtain ⟨δ, hδ, hδ1, hsum⟩ := hfar P H I s rfl (hs.trans (min_le_left _ _))
  have hej := tileAt_eq F A_pass signOf s j hj hj
  have key := trialRecordsStep_of_blocks (ω := ω) (d := d) (st1 := st1) (σ₁ := σ₁) (C_pre := C_pre) hj
    (hs.trans (min_le_right _ _)) hleg hst (fun _ => aux) hC0 hδ hδ1
    (Fa := fun a => tileFar p A_pass hA ρ₁ hρ Pm I s (tileAt F A_pass signOf s j hj a))
    (fun a ha => by
      rw [tileAt_eq F A_pass signOf s j hj (ha.trans hj)]
      exact hfin a (ha.trans hj) ha)
    (by rw [hej]; exact hlast)
    (hsum (j + 1) _ (tileAt_inj F A_pass signOf s j hj) (fun _ => false) st0.activeSet)
  rw [hej] at key
  exact key

end

end Anderson3D.OrdinaryTile.GapARetry
