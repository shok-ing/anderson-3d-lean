import Anderson3D.DensStageFreeze
import Anderson3D.GapAPreTarget
import Anderson3D.MasterRepair3Final

/-!
# Site densities: the rows exist

`exists_rows`: for every band there are constants `c` with `Rows c.k`. So every statement about a `R : Rows k` in the files
`Dens…` is about the finished run of the finished proof. The proof is that of `anderson3d_pure_AC_of_stage` and
`anderson3d_pure_AC_target`, stopped before the skeleton theorem.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.OrdinaryTile.GapARetry (recStepC_pos exists_stageRecords)
open Anderson3D.OrdinaryTile.GapAPre (FirstRecords)
open AndersonTools

noncomputable section

variable {a b : ℝ}

/-- **The rows of the finished proof hold** for constants which are chosen before the disorder. -/
theorem exists_rows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ c : Consts4 ha hab hb, Nonempty (Rows c.k) := by
  have hCsp : 2 * stage0Csp ≤ 2 * stage0Csp := le_rfl
  have h0 : (0 : ℝ) ≤ 2 * stage0Csp := mul_nonneg zero_le_two stage0Csp_nn
  obtain ⟨q₀, -, hq0, hex⟩ := exists_consts4 ha hab hb (CH := 1) (Cin := 2 * stage0Csp) le_rfl hCsp le_rfl
  obtain ⟨q, g1, hq_lo, hq_lt1⟩ : ∃ q : ℝ, q₀ ≤ q ∧ 3 / 4 < q ∧ q < 1 :=
    ⟨max q₀ (7 / 8), le_max_left _ _, lt_max_of_lt_right (by norm_num), max_lt hq0 (by norm_num)⟩
  obtain ⟨t₁, h1, h2⟩ := exists_stageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) h0
    Freedman.BPar (zero_le_one.trans (aPass3_ge_one h0)) (cPre4 a b 1 (2 * stage0Csp))
  obtain ⟨ℓ₁, t₀, h3, h4, hrec⟩ := exists_records3 ha hab hb _ hq_lo hq_lt1 hCsp
    (recStepC_pos _ (by norm_num)) h1 h2
  obtain ⟨C_e, h5, Cx, ℓ₂, Ex₂, h6, h7, hE⟩ := energyThm ha hab hb 1 _ hCsp _ hq_lo hq_lt1
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  obtain ⟨c, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    hex q hq_lo hq_lt1 g1 C_e
      (OrdinaryTile.GapARetry.recStepC (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) 327)
      1 h5 (recStepC_pos _ (by norm_num)) one_pos Cx
      (fun x y z w => min ℓ₁ (ℓ₂ x y z w)) (fun x y z w t => t ≤ t₀ ∧ Ex₂ x y z w t) 1
      (fun x y z w => lt_min h3 (h6 x y z w)) (fun x y z w => (small h4).and (h7 x y z w)) one_pos
  have hz := fun z : Hz c.k => hrec c.k c4 c2 z (stdT c.k c.D z)
    ((c12 z).1.trans (min_le_left _ _)) fun s => ((c12 z).2.2 s).1
  have hEn := hE c c1 c2 c3 c4 c5 c7 c8 c9 c11 fun z =>
    ⟨(c12 z).1.trans (min_le_right _ _), fun s => ((c12 z).2.2 s).2⟩
  have HR := fun z => c.rows z (c.retry z (by rw [c3, c6]; exact (hz z).2))
  have hF : ∀ z : Hz c.k, FirstRecords (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val)
      (Buf3 z (stdT c.k c.D z)) c.C_pre c.C_L := fun z => by rw [c3, c6]; exact (hz z).1
  have hJ := fun z => c.join z (HR z).1 (HR z).2 (hEn z (HR z).1 (HR z).2)
  choose G hG using c.dag
  have hD := fun z => dagRow_of c z (G z) (hG z)
  exact ⟨c, ⟨⟨fun z => stdT c.k c.D z, fun z => (G z).dagCuts, fun z => (G z).dagBound,
    fun z => bad3 (c.loc z) (HR z).1 (HR z).2 (firstNear_std c z) (hJ z) (c.second z) (hD z), c.loc,
    fun z => (HR z).1, fun z => (HR z).2, firstNear_std c, hJ, c.second, hD, fun z =>
      c.trial1 z _ (first_std c z (HR z).1 (HR z).2 (hJ z) (hD z) (c.first z (hF z)))⟩⟩⟩

end

end Anderson3D.Dens
