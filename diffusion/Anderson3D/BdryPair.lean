import Anderson3D.BdryLate
import Anderson3D.DensRows

/-!
# Boundary values, step (11), part 12: pairs of sites on the finished run

This file joins two results on the SAME run, for the bundled rows `R : Rows k` of `DensStageFreeze`:
freezing of labels off the masks (`Rows.stage_freezing`), and the change of Green entries (`run_green_late`).

* `exists_rowsGreen` : there are constants `c` and `R : Rows c.k` for which `SweepGreenRow` holds too.
* `finEnt`, `stEnt` : the Green entry of the endpoint, resp. of stage `j`, set to zero unless both sites are active at the endpoint, resp. coupled in their stored records of stage `j`.
* **`pair_freezing`** : for two sites outside the two masks of a path length and a late stage `j` with later clocks below the thresholds, `‖finEnt - stEnt j‖ ≤ C ρ^j`.
* **`exists_pair_freezing`** : the same with the mask probabilities, for constants chosen before the disorder.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0 Anderson3D.GapC
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.OrdinaryTile.GapARetry (recStepC_pos exists_stageRecords)
open Anderson3D.OrdinaryTile.GapAPre (FirstRecords)
open AndersonTools

noncomputable section

variable {a b : ℝ}

/-- The rows of the finished proof together with the row for the Green entries. -/
theorem exists_rowsGreen (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ (c : Consts4 ha hab hb) (R : Rows c.k), ∀ z : Hz c.k, SweepGreenRow z (R.T z) := by
  have hCsp : 2 * stage0Csp ≤ 2 * stage0Csp := le_rfl
  have h0 : (0 : ℝ) ≤ 2 * stage0Csp := mul_nonneg zero_le_two stage0Csp_nn
  obtain ⟨q₀, -, hq0, hex⟩ := exists_consts4 ha hab hb (CH := 1) (Cin := 2 * stage0Csp) le_rfl hCsp le_rfl
  obtain ⟨q, g1, hq_lo, hq_lt1⟩ : ∃ q : ℝ, q₀ ≤ q ∧ 3 / 4 < q ∧ q < 1 :=
    ⟨max q₀ (7 / 8), le_max_left _ _, lt_max_of_lt_right (by norm_num), max_lt hq0 (by norm_num)⟩
  obtain ⟨C_L, t₁, hCL, h1, h2⟩ : ∃ C_L t₁ : ℝ, 0 < C_L ∧ 0 < t₁ ∧
      OrdinaryTile.GapAPre.StageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar
        (aPass3 (2 * stage0Csp)) (cPre4 a b 1 (2 * stage0Csp)) C_L t₁ := by
    obtain ⟨t₁, h1, h2⟩ := exists_stageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) h0
      Freedman.BPar (zero_le_one.trans (aPass3_ge_one h0)) (cPre4 a b 1 (2 * stage0Csp))
    exact ⟨_, t₁, recStepC_pos _ (by norm_num), h1, h2⟩
  obtain ⟨ℓ₁, t₀, h3, h4, hrec⟩ := exists_records3 ha hab hb _ hq_lo hq_lt1 hCsp hCL h1 h2
  obtain ⟨C_e, h5, Cx, ℓ₂, Ex₂, h6, h7, hE⟩ := energyThm ha hab hb 1 _ hCsp _ hq_lo hq_lt1
  obtain ⟨tg, h8, hg⟩ := exists_sweepGreenRow (ha := ha) (hab := hab) (hb := hb) q hq_lo hq_lt1 h0 hCsp
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  obtain ⟨c, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    hex q hq_lo hq_lt1 g1 C_e C_L 1 h5 hCL one_pos Cx
      (fun x y z w => min ℓ₁ (ℓ₂ x y z w))
      (fun x y z w t => (t ≤ t₀ ∧ t ≤ tg) ∧ Ex₂ x y z w t) 1
      (fun x y z w => lt_min h3 (h6 x y z w))
      (fun x y z w => ((small h4).and (small h8)).and (h7 x y z w)) one_pos
  have hz := fun z : Hz c.k => hrec c.k c4 c2 z (stdT c.k c.D z)
    ((c12 z).1.trans (min_le_left _ _)) fun s => ((c12 z).2.2 s).1.1
  have hEn := hE c c1 c2 c3 c4 c5 c7 c8 c9 c11 fun z =>
    ⟨(c12 z).1.trans (min_le_right _ _), fun s => ((c12 z).2.2 s).2⟩
  have HR := fun z => c.rows z (c.retry z (by rw [c3, c6]; exact (hz z).2))
  have hF : ∀ z : Hz c.k, FirstRecords (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val)
      (Buf3 z (stdT c.k c.D z)) c.C_pre c.C_L := fun z => by rw [c3, c6]; exact (hz z).1
  have hJ := fun z => c.join z (HR z).1 (HR z).2 (hEn z (HR z).1 (HR z).2)
  choose G hG using c.dag
  have hD := fun z => dagRow_of c z (G z) (hG z)
  exact ⟨c, ⟨fun z => stdT c.k c.D z, fun z => (G z).dagCuts, fun z => (G z).dagBound,
    fun z => bad3 (c.loc z) (HR z).1 (HR z).2 (firstNear_std c z) (hJ z) (c.second z) (hD z), c.loc,
    fun z => (HR z).1, fun z => (HR z).2, firstNear_std c, hJ, c.second, hD, fun z =>
      c.trial1 z _ (first_std c z (HR z).1 (HR z).2 (hJ z) (hD z) (c.first z (hF z)))⟩,
    fun z => hg c.k c4 c2 c7 c9 z _ ((c12 z).2.2 0).1.2 (HR z).1 (HR z).2⟩

section Pair

variable {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} (R : Rows k)

/-- The state of the finished run after stage `n`. -/
abbrev finSt (z : Hz k) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) (E : ℝ) : GlobalStageState z.H.L :=
  (repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E

open Classical in
/-- Endpoint entry, zero unless both sites are active at the endpoint. -/
def finEnt (z : Hz k) (ω : z.Om) (E : ℝ) (x y : Torus3D z.H.L) : ℂ :=
  if x ∈ (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).activeSet ∧
      y ∈ (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).activeSet then
    (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).fullRes x y else 0

open Classical in
/-- Entry after stage `j`, zero unless both stored records of stage `j` are coupled. -/
def stEnt (z : Hz k) (ω : z.Om) (j : ℕ) (hj : j ≤ z.H.m) (E : ℝ) (x y : Torus3D z.H.L) : ℂ :=
  if (stRec z (R.T z) ω j E x).kind = .coupled ∧ (stRec z (R.T z) ω j E y).kind = .coupled then
    (finSt R z ω j hj E).fullRes x y else 0

/-- `run_green_late` for the finished run of `R`, from a late stage to the endpoint. -/
theorem fin_green_late (z : Hz k) (hSw : SweepGreenRow z (R.T z)) (ω : z.Om) {j : ℕ} (hj : j ≤ z.H.m)
    (hl : Late z j) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ (repairedFinalCuts z.P z.H z.S0 (R.inp z) ω : Set ℝ)) {x y : Torus3D z.H.L}
    (hx : ((repairedFinalState z.P z.H z.S0 (R.inp z) ω E).site x).kind = .coupled)
    (hy : ((repairedFinalState z.P z.H z.S0 (R.inp z) ω E).site y).kind = .coupled) :
    ‖(repairedFinalState z.P z.H z.S0 (R.inp z) ω E).fullRes x y - (finSt R z ω j hj E).fullRes x y‖ ≤
      greenK k / (1 - sumRho k) * sumRho k ^ j := by
  have e := fun n hn => fin3_eq (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
    (R.dag z) (R.hDag z).mid ω n hn
  have key : ∀ (N : StageExecAcc z.P z.H (fullOmegaTrueSign ω) z.H.m)
      (M : StageExecAcc z.P z.H (fullOmegaTrueSign ω) j),
      N = (run3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω
        z.H.m le_rfl).toStageExecAcc →
      M = (run3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω
        j hj).toStageExecAcc →
      E ∉ (N.cuts : Set ℝ) → ((N.state E).site x).kind = .coupled → ((N.state E).site y).kind = .coupled →
      ‖(N.state E).fullRes x y - (M.state E).fullRes x y‖ ≤ greenK k / (1 - sumRho k) * sumRho k ^ j := by
    rintro _ _ rfl rfl g1 g2 g3
    exact (run_green_late (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
      (R.dag z) hSw ω z.H.m hj le_rfl hl hE g1 g2 g3).trans (greenStep_sum_le z j z.H.m)
  exact key _ _ (e _ _) (e _ _) hc hx hy

/-- **Freezing for a pair of sites**: outside the two masks the endpoint entry and the entry after a late stage
`j` agree up to `C ρ^j`, labels included. -/
theorem pair_freezing (z : Hz k) (hSw : SweepGreenRow z (R.T z)) (hp : PrecSmall z.P z.H)
    {co cc C_V C_Y c_Y ζ θ : ℝ} (hM : MaskBounds (R.inp z) (R.geo z) co cc C_V C_Y c_Y ζ θ)
    (ω : z.Om) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hnc : E ∉ (repairedFinalCuts z.P z.H z.S0 (R.inp z) ω : Set ℝ)) {j l : ℕ} (hj : j ≤ z.H.m) (hl : Late z j)
    (hth : ∀ i, j < i → i ≤ z.H.m → z.H.clock i ≤ thOrd co l ∧ z.H.clock i ≤ thClr cc l)
    {x y : Torus3D z.H.L}
    (hx : x ∉ maskV z.P z.H (coreOfRun _ (R.geo z)) co cc l (fullOmegaFlips ω) ∪
      maskY z.P z.H (coreOfRun _ (R.geo z)) co cc l ω)
    (hy : y ∉ maskV z.P z.H (coreOfRun _ (R.geo z)) co cc l (fullOmegaFlips ω) ∪
      maskY z.P z.H (coreOfRun _ (R.geo z)) co cc l ω) :
    ‖finEnt R z ω E x y - stEnt R z ω j hj E x y‖ ≤ greenK k / (1 - sumRho k) * sumRho k ^ j := by
  have hpend : (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).pendingSet = ∅ := by
    rcases hM.bad ω with h | h
    · exact absurd (Finset.mem_union_right _ (by rw [h l]; exact Finset.mem_univ x)) hx
    · exact (h E hE hnc).1
  have fx := (R.stage_freezing z hp hM ω hE hnc hj hth hx).1
  have fy := (R.stage_freezing z hp hM ω hE hnc hj hth hy).1
  obtain ⟨hs, hL⟩ := repairedFinal_legal z.P z.H z.S0 (R.inp z) ω hE hnc
  have hcl := hL.endpoint_clean hs hpend
  unfold finEnt stEnt
  by_cases h : x ∈ (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).activeSet ∧
      y ∈ (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).activeSet
  · rw [ite_eq_left h, ite_eq_left ⟨fx.1 h.1, fy.1 h.2⟩]
    exact fin_green_late R z hSw ω hj hl hE hnc (hcl x h.1).1 (hcl y h.2).1
  · rw [ite_eq_right h, ite_eq_right fun g => h ⟨fx.2 g.1, fy.2 g.2⟩, sub_zero, norm_zero]
    exact mul_nonneg (div_nonneg (greenK_nonneg k) (sub_pos.2 (sumRho_lt_one k)).le)
      (pow_nonneg (sumRho_pos k).le j)

end Pair

/-- **Pairs of sites, for constants chosen before the disorder.** The masks have the probabilities in
`MaskBounds`; `C`, `ρ < 1` and the constants of the masks do not depend on the disorder, the horizon or the volume. -/
theorem exists_pair_freezing (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ (c : Consts4 ha hab hb) (R : Rows c.k) (t₀ co cc C_V C_Y c_Y ζ θ C ρ : ℝ), 0 < t₀ ∧ 0 ≤ C_V ∧ 0 ≤ C_Y ∧
      0 < c_Y ∧ 0 < ζ ∧ 0 < θ ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ z : Hz c.k, z.H.clock 0 ≤ t₀ → PrecSmall z.P z.H →
      (z.H.L : ℝ) ≤ 4 * (z.H.clock z.H.m) ^ (-20 : ℝ) →
      MaskBounds (R.inp z) (R.geo z) co cc C_V C_Y c_Y ζ θ ∧
      ∀ (ω : z.Om), ∀ E ∈ Ioo z.P.u z.P.v, E ∉ (repairedFinalCuts z.P z.H z.S0 (R.inp z) ω : Set ℝ) →
      ∀ (j l : ℕ) (hj : j ≤ z.H.m), Late z j →
        (∀ i, j < i → i ≤ z.H.m → z.H.clock i ≤ thOrd co l ∧ z.H.clock i ≤ thClr cc l) →
        ∀ x y, x ∉ maskV z.P z.H (coreOfRun _ (R.geo z)) co cc l (fullOmegaFlips ω) ∪
            maskY z.P z.H (coreOfRun _ (R.geo z)) co cc l ω →
          y ∉ maskV z.P z.H (coreOfRun _ (R.geo z)) co cc l (fullOmegaFlips ω) ∪
            maskY z.P z.H (coreOfRun _ (R.geo z)) co cc l ω →
          ‖finEnt R z ω E x y - stEnt R z ω j hj E x y‖ ≤ C * ρ ^ j := by
  obtain ⟨c, R, hR⟩ := exists_rowsGreen ha hab hb
  obtain ⟨t₀, C_V, C_Y, c_Y, ζ, θ, g1, g2, g3, g4, g5, g6, hM⟩ := exists_maskBounds ha hab hb R.fam
  refine ⟨c, R, t₀, R.fam.c_ord_cut, R.fam.c_clr_cut, C_V, C_Y, c_Y, ζ, θ, _, sumRho c.k, g1, g2, g3, g4, g5, g6,
    div_nonneg (greenK_nonneg c.k) (sub_pos.2 (sumRho_lt_one c.k)).le, sumRho_pos c.k, sumRho_lt_one c.k,
    fun z h0 hp hLz => ?_⟩
  have hMz : MaskBounds (R.inp z) (R.geo z) R.fam.c_ord_cut R.fam.c_clr_cut C_V C_Y c_Y ζ θ :=
    hM z.σ z.hσ0 z.hσ_lt z.H z.ht0 h0 hLz
  exact ⟨hMz, fun ω E hE hnc j l hj hl hth x y hx hy => pair_freezing R z (hR z) hp hMz ω hE hnc hj hl hth hx hy⟩

end

end Anderson3D.Bdry
