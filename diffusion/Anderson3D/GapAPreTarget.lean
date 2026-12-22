import Anderson3D.GapAPreRecords
import Anderson3D.MasterRepair3Target

/-!
# The target theorem from the records at one stage

* **`exists_records3`**: `FirstRecords` and `RetryRecordsRow` in the objects of the skeleton, from
  `StageRecords`, below thresholds which depend on `a, b, q, Cin, C_L` and the clock of `StageRecords`.
* `EnergyThm`: the energy row of the finished sweep, with its constants in the order of `Consts4`.
* **`anderson3d_pure_AC_of_stage`**: the target theorem from `StageRecords` and `EnergyThm`.
-/

namespace Anderson3D.FullAssemblyRepaired3

open scoped BigOperators
open MeasureTheory
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans Anderson3D.Operator
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.OrdinaryTile.GapAPre (FirstRecords RetryRecordsRow StageRecords exists_recordRows_band)
open AndersonTools

noncomputable section

variable {a b : ℝ}

/-- **Both record rows in the objects of the skeleton.** -/
theorem exists_records3 (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
    (hq_lt1 : q < 1) {Cin C_pre C_L t₁ : ℝ} (hsp : 2 * stage0Csp ≤ Cin) (hC_L : 0 < C_L) (ht₁ : 0 < t₁)
    (hR : StageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin)
      C_pre C_L t₁) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      ∀ (z : Hz k) (T : StoredData z.I), z.H.lam ≤ ℓ → (∀ s, z.H.clock s ≤ t₀) →
        FirstRecords (RL3 z T) (stdRad z.H k.Kr ·.val) (Buf3 z T) C_pre C_L ∧
        RetryRecordsRow (RL3 z T) (stdRad z.H k.Kr ·.val) (Buf3 z T) C_pre C_L := by
  have hCin : 0 ≤ Cin := le_trans (mul_nonneg zero_le_two stage0Csp_nn) hsp
  obtain ⟨ℓ, t₀, hℓ, ht₀, h⟩ := exists_recordRows_band ha hab hb q hq_lo hq_lt1 4096 (by norm_num) hCin
    hsp hC_L ht₁ hR
  refine ⟨ℓ, t₀, hℓ, ht₀, ?_⟩
  intro k hq hCin' z T hl hs
  subst hq hCin'
  exact h k.σ_exec z.σ z.hσ0 z.hσ_lt z.H z.Ic k.B0 k.Cθ (10 * k.C_e + 1) k.ℓ _ z.facts hl hs _ _ _ z.I _
    (privFam z.I) (RL3 z T) _ _ rfl

/-- **The energy row of the finished sweep** for the constants of the target, with the order of choice:
`q`, `C_e`, then the bound `Cx` for `Cθ` and the conditions `ℓ`, `Ex`, then `σ` and the horizon. -/
def EnergyThm (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (CH Cin C_pre : ℝ) : Prop :=
  ∀ q : ℝ, 3 / 4 < q → q < 1 → ∃ C_e : ℝ, 0 < C_e ∧
    ∃ (Cx : ℝ → ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → Prop),
      (∀ x y z w, 0 < ℓ x y z w) ∧ (∀ x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex x y z w t) ∧
      ∀ c : Consts4 ha hab hb, c.k.CH = CH → c.k.Cin = Cin → c.C_pre = C_pre → c.k.q = q →
        c.k.C_e = C_e → c.k.R₀ = CrB + 1 → c.k.R = CrB + 2 → c.k.η = etaB a b →
        Cx c.k.C₀ c.k.Kr c.k.C_D ≤ c.k.Cθ →
        (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧
          ∀ s, Ex c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) →
        ∀ z : Hz c.k, SoundRow z (stdT c.k c.D z) → RetryRow z (stdT c.k c.D z) →
          EnergyRow z (stdT c.k c.D z) c.k.C_e

/-- **The target theorem from the records at one stage and the energy row.** -/
theorem anderson3d_pure_AC_of_stage (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin C_pre : ℝ}
    (hCH1 : 1 ≤ CH) (hCsp : 2 * stage0Csp ≤ Cin) (hC_pre : cPre4 a b CH Cin ≤ C_pre)
    (hStage : ∀ (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1), ∃ C_L t₁ : ℝ, 0 < C_L ∧ 0 < t₁ ∧
      StageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin)
        C_pre C_L t₁)
    (hEnergy : EnergyThm ha hab hb CH Cin C_pre) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) := by
  refine anderson3d_pure_AC_of_records ha hab hb hCH1 hCsp hC_pre fun q₀ hq₀ => ?_
  have hq_lo : (3 / 4 : ℝ) < max q₀ (7 / 8) := lt_max_of_lt_right (by norm_num)
  have hq_lt1 : max q₀ (7 / 8) < (1 : ℝ) := max_lt hq₀ (by norm_num)
  obtain ⟨C_L, t₁, h1, h2, hR⟩ := hStage _ hq_lo hq_lt1
  obtain ⟨ℓ₁, t₀, h3, h4, hrec⟩ := exists_records3 ha hab hb _ hq_lo hq_lt1 hCsp h1 h2 hR
  obtain ⟨C_e, h5, Cx, ℓ, Ex, h6, h7, hE⟩ := hEnergy _ hq_lo hq_lt1
  refine ⟨_, le_max_left _ _, hq_lo, hq_lt1, C_e, C_L, 1, h5, h1, one_pos, Cx,
    fun x y z w => min ℓ₁ (ℓ x y z w), fun x y z w t => t ≤ t₀ ∧ Ex x y z w t, 1,
    fun x y z w => lt_min h3 (h6 x y z w), fun x y z w => ?_, one_pos, ?_⟩
  · have h8 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ t₀ :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT h4) fun _ h => h.2
    exact h8.and (h7 x y z w)
  · intro c c1 c2 c3 c4 c5 c6 c7 c8 c9 _ c11 c12
    have hz := fun z : Hz c.k => hrec c.k c4 c2 z (stdT c.k c.D z)
      ((c12 z).1.trans (min_le_left _ _)) fun s => ((c12 z).2.2 s).1
    refine ⟨fun z => ?_, fun z => ?_, hE c c1 c2 c3 c4 c5 c7 c8 c9 c11 fun z =>
      ⟨(c12 z).1.trans (min_le_right _ _), fun s => ((c12 z).2.2 s).2⟩⟩
    · rw [c3, c6]; exact (hz z).1
    · rw [c3, c6]; exact (hz z).2

end

end Anderson3D.FullAssemblyRepaired3
