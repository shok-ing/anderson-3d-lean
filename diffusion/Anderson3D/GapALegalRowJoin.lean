import Anderson3D.GapALegalRowInput
import Anderson3D.GapALegalRowStage
import Anderson3D.GapAJoinRows

/-!
# Part A, O3: the row statement of the sweep, for the join of the exports

* `rows_sched`: for the concrete schedule, row constants with `RunInputs` and `RowTails` exist, from
  the buffered legal entering state, the truth of the seeds, sound tiles and the metric data.
* `exists_rows_sched`: the same below one clock chosen before the horizon.
* `rowRho_mono`: the cap of the second-row constant is monotone in the outer constants.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools

noncomputable section

lemma rowRho_mono {Cr Cr' cA cA' : ℝ} (hCr : 0 ≤ Cr) (h1 : Cr ≤ Cr') (hcA : 0 < cA')
    (h2 : cA' ≤ cA) : Cr + Cr / cA ≤ Cr' + Cr' / cA' :=
  add_le_add h1 (div_le_div₀ (hCr.trans h1) h1 hcA h2)

section Concrete

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
  (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)

/-- **The row constants of one sweep of the concrete schedule.** -/
theorem rows_sched {hC : 0 ≤ schedC I.B} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp}
    {Bf : StageBuffers P H} {Rv η : ℝ} {B N : ℕ} {τ τ' hz ηs : Torus3D H.L → Bool}
    (hS : RowSmall (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) CH_nn hCsp
      (clkOf H s.val))
    (ht : H.clock s.val ≤ schedTstar I.B) (hA : 1 ≤ A_pass)
    (hAg : (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass)
    (hAw : (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass)
    (hlam : H.lam ≤ 1) (hhalf : 4 * H.lam * (P.C_r + 1) ≤ 1)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H (P.C_r + 1) Rv)
    (hsm : ∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
      ConvSmall (I.cfg s k aux) Rv (2 * η))
    (hb : BufferedLegal P H Bf s.val ηs st0) (hm : CoordMargin Bf s.val η)
    (hck : ∀ v ∈ st0.activeSet, (st0.site v).clockIdx = s.val)
    (hT : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hCm : TrialsCommitted (sched F A_pass signOf s) ω d st0)
    (hSound : ∀ j (hj : j < (sched F A_pass signOf s).order.length),
      GapLoc.TileSound (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j] (d (sched F A_pass signOf s).order[j]))
    (hM : MetricSweep (sched F A_pass signOf s) ω d st0 B N) :
    ∃ (K : RowConst) (R : RunConst) (Rd : ℕ) (H_in C_in : ℝ),
      RunInputs (sched F A_pass signOf s) ω d st0 K R 4096 Rd H_in C_in ∧ RowTails K R Rd ∧
        K.C_ρ ≤ P.C_r + P.C_r / P.c_A :=
  ⟨_, _, _, _, _,
    runInputs_sched F A_pass signOf s ω d st0 hS ht hA hAg hAw hlam hhalf
      (rowCD_ge H s.val hlam) hcs hrm hsm hb.legal hb.stage_eq
      (stageSites_of_buffered hb hm hck hT.entry_aux) hT hCm hSound hM,
    rowTails_of_rowSmall hS, le_rfl⟩

end Concrete

/-- **The row constants of a sweep, below one clock chosen before the horizon.** The clock depends on
the constants `c_r`, `C_r`, `c_A`, `C_A`, `C_met`, `C_sp`, on the test radius `B₀` and on `A_pass`. -/
theorem exists_rows_sched (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 →
      ∀ (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type)
        [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
        (ω : FullOmega H.L H.m PrivCoord PrivVal)
        (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)
        (Bf : StageBuffers P H) (Rv η : ℝ) (B N : ℕ) (τ τ' hz ηs : Torus3D H.L → Bool),
        I.B = B₀ → H.clock s.val ≤ t₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        BufferedLegal P H Bf s.val ηs st0 → CoordMargin Bf s.val η →
        (∀ v ∈ st0.activeSet, (st0.site v).clockIdx = s.val) →
        SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz →
        TrialsCommitted (sched F A_pass signOf s) ω d st0 →
        (∀ j (hj : j < (sched F A_pass signOf s).order.length),
          GapLoc.TileSound (sched F A_pass signOf s) ω
            (prefixAccM (sched F A_pass signOf s) ω d st0 j)
            (sched F A_pass signOf s).order[j] (d (sched F A_pass signOf s).order[j])) →
        MetricSweep (sched F A_pass signOf s) ω d st0 B N →
        (∃ (K : RowConst) (R : RunConst) (Rd : ℕ) (H_in C_in : ℝ),
          RunInputs (sched F A_pass signOf s) ω d st0 K R 4096 Rd H_in C_in ∧ RowTails K R Rd ∧
            K.C_ρ ≤ P.C_r + P.C_r / P.c_A) ∧
        ∀ j < (sched F A_pass signOf s).order.length,
          ∀ j' < (sched F A_pass signOf s).order.length, j ≠ j' →
            runCol (sched F A_pass signOf s) j = runCol (sched F A_pass signOf s) j' →
              Disjoint (runTest (sched F A_pass signOf s) d j)
                (runTest (sched F A_pass signOf s) d j') := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hA
  have hC₀ : 0 ≤ schedC B₀ := zero_le_one.trans (one_le_schedC B₀)
  obtain ⟨t₀, h0, h1, h⟩ := exists_rowSmall P₀ (schedC B₀) A_pass hC₀ hA0 hCsp₀
  refine ⟨min t₀ (schedTstar B₀), lt_min h0 (schedTstar_pos B₀), (min_le_left _ _).trans h1, ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 hAg hAw hlam hhalf PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf s ω
    d st0 Bf Rv η B N τ τ' hz ηs hIB hs hcs hrm hsm hb hm hck hT hCm hSound hM
  subst hIB
  have ht : H.clock s.val ≤ schedTstar I.B := hs.trans (min_le_right _ _)
  have hCsp : 0 ≤ P.C_sp := by rw [e6]; exact hCsp₀
  exact ⟨rows_sched F A_pass signOf s ω d st0
      (h P H s.val hCsp e1 e2 e3 e4 e5 e6 (hs.trans (min_le_left _ _)))
      ht hA hAg hAw hlam hhalf hcs hrm hsm hb hm hck hT hCm hSound hM,
    sched_runDisjoint F A_pass signOf s d ht⟩

end

end Anderson3D.GapALegal
