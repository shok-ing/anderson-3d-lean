import Anderson3D.VarStepHorizon
import Anderson3D.AugRunRows

/-!
# The rows for the violations of the run, at a given depth, for every large step

`exists_violRows_ge` : `AugSweep.exists_violRows` (`AugRunRows.lean`, same proof) at every `q ≥ q₀` and every depth
`D ≥ D₀(q)`, together with `AllRows`. `ℓ`, `Ex`, `τ` are free further conditions on `λ`, the clocks and `σ`. So every theorem which
takes its constants from `exists_violRows` with such conditions has a version with uniform constants:
`source_of_violRows` puts its conclusion in the predicate `X` of `exists_horSeq`.
-/

namespace Anderson3D.VarStep

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.OrdinaryTile.GapARetry (recStepC_pos exists_stageRecords)
open Anderson3D.OrdinaryTile.GapAPre (FirstRecords)
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **All rows, and the rows for the violations, at every large step and every large depth.** -/
theorem exists_violRows_ge (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ ≤ q → q < 1 → ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (τ : ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → Prop), 0 < τ → (∀ x y z w, 0 < ℓ x y z w) →
        (∀ x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex x y z w t) →
        ∃ c : Consts4 ha hab hb, c.k.q = q ∧ c.D = D ∧ c.k.Cin = 2 * stage0Csp ∧
          c.C_pre = cPre4 a b 1 (2 * stage0Csp) ∧ AllRows c ∧ ViolRows c ∧
          ∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
            ∀ s, Ex c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s) := by
  have hCsp : 2 * stage0Csp ≤ 2 * stage0Csp := le_rfl
  have h0 : (0 : ℝ) ≤ 2 * stage0Csp := mul_nonneg zero_le_two stage0Csp_nn
  obtain ⟨q₀, hq34, hq0, hex⟩ := exists_consts4_ge ha hab hb (CH := 1) (Cin := 2 * stage0Csp) le_rfl hCsp le_rfl
  refine ⟨q₀, hq34, hq0, fun q g1 hq_lt1 => ?_⟩
  have hq_lo : 3 / 4 < q := hq34.trans_le g1
  obtain ⟨D₀, hD₀, hexD⟩ := hex q hq_lo hq_lt1 g1
  refine ⟨D₀, hD₀, fun D hD τ ℓ Ex hτ hℓ hEx => ?_⟩
  have hq00 : 0 < q := by linarith
  obtain ⟨C_L, t₁, hCL, h1, h2⟩ : ∃ C_L t₁ : ℝ, 0 < C_L ∧ 0 < t₁ ∧
      OrdinaryTile.GapAPre.StageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar
        (aPass3 (2 * stage0Csp)) (cPre4 a b 1 (2 * stage0Csp)) C_L t₁ := by
    obtain ⟨t₁, h1, h2⟩ := exists_stageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) h0
      Freedman.BPar (zero_le_one.trans (aPass3_ge_one h0)) (cPre4 a b 1 (2 * stage0Csp))
    exact ⟨_, t₁, recStepC_pos _ (by norm_num), h1, h2⟩
  obtain ⟨ℓ₁, t₀, h3, h4, hrec⟩ := exists_records3 ha hab hb _ hq_lo hq_lt1 hCsp hCL h1 h2
  obtain ⟨C_e, h5, Cx, ℓ₂, Ex₂, h6, h7, hE⟩ := energyThm ha hab hb 1 _ hCsp _ hq_lo hq_lt1
  obtain ⟨tg, h8, hg⟩ := exists_sweepGreenRow (ha := ha) (hab := hab) (hb := hb) q hq_lo hq_lt1 h0 hCsp
  obtain ⟨tc, h9, hcaps⟩ := exists_finR2_at ha hab hb q hq_lo hq_lt1 h0 hCsp
  obtain ⟨ℓ₃, te, h10, h11, hent⟩ := exists_entryCapRow_at ha hab hb q hq_lo hq_lt1 h0 hCsp
  obtain ⟨ta, h12, halarm⟩ := exists_alarmRow (ha := ha) (hab := hab) (hb := hb) q hq00 hq_lt1
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  obtain ⟨c, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, b0, b5, c11, c12⟩ :=
    hexD D hD C_e C_L 1 h5 hCL one_pos Cx
      (fun x y z w => min (min ℓ₁ ℓ₃) (min (ℓ₂ x y z w) (ℓ x y z w)))
      (fun x y z w t => ((t ≤ t₀ ∧ t ≤ tg) ∧ t ≤ tc ∧ t ≤ te ∧ t ≤ ta) ∧ Ex₂ x y z w t ∧ Ex x y z w t) τ
      (fun x y z w => lt_min (lt_min h3 h10) (lt_min (h6 x y z w) (hℓ x y z w)))
      (fun x y z w => (((small h4).and (small h8)).and ((small h9).and ((small h11).and (small h12)))).and
        ((h7 x y z w).and (hEx x y z w))) hτ
  have hz := fun z : Hz c.k => hrec c.k c4 c2 z (stdT c.k c.D z)
    ((c12 z).1.trans ((min_le_left _ _).trans (min_le_left _ _))) fun s => ((c12 z).2.2 s).1.1.1
  have hEn := hE c c1 c2 c3 c4 c5 c7 c8 c9 c11 fun z =>
    ⟨(c12 z).1.trans ((min_le_right _ _).trans (min_le_left _ _)), fun s => ((c12 z).2.2 s).2.1⟩
  have HR := fun z => c.rows z (c.retry z (by rw [c3, c6]; exact (hz z).2))
  have hF : ∀ z : Hz c.k, FirstRecords (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val)
      (Buf3 z (stdT c.k c.D z)) c.C_pre c.C_L := fun z => by rw [c3, c6]; exact (hz z).1
  have hJ := fun z => c.join z (HR z).1 (HR z).2 (hEn z (HR z).1 (HR z).2)
  have hrows : ∀ z : Hz c.k, RowsAt c z := fun z => ⟨(HR z).1, (HR z).2, hJ z,
    hg c.k c4 c2 c7 c9 z _ ((c12 z).2.2 0).1.1.2 (HR z).1 (HR z).2⟩
  refine ⟨c, c4, c0, c2, c3, ⟨hrows, ?_, ⟨b0, b5, c2⟩⟩, ?_, fun z =>
    ⟨(c12 z).1.trans ((min_le_right _ _).trans (min_le_right _ _)), (c12 z).2.1, fun s => ((c12 z).2.2 s).2.2⟩⟩
  · choose G hG using c.dag
    have hDg := fun z => dagRow_of c z (G z) (hG z)
    exact ⟨⟨fun z => stdT c.k c.D z, fun z => (G z).dagCuts, fun z => (G z).dagBound,
      fun z => bad3 (c.loc z) (HR z).1 (HR z).2 (firstNear_std c z) (hJ z) (c.second z) (hDg z), c.loc,
      fun z => (HR z).1, fun z => (HR z).2, firstNear_std c, hJ, c.second, hDg, fun z =>
        c.trial1 z _ (first_std c z (HR z).1 (HR z).2 (hJ z) (hDg z) (c.first z (hF z)))⟩, fun _ => rfl⟩
  · exact {
      rows := hrows
      r2 := hcaps c.k c4 c2 c7 c9 fun z => ((c12 z).2.2 0).1.2.1
      r8 := finR8 c.k
      hCin := by rw [c2]; exact h0
      first := fun z => c.first z (hF z)
      entry := fun z => hent c.k c4 c2 c7 c9 z _ ((c12 z).1.trans ((min_le_left _ _).trans (min_le_right _ _)))
        ((c12 z).2.2 0).1.2.2.1
      alarm := fun z => halarm c.k c4 z ((c12 z).2.2 0).1.2.2.2
      trial := fun z h1 h2 h4 N n G => c.trial1 z _ (first_std c z h1 h2 h4 G (c.first z (hF z))) }

/-- A condition `X` has a source if it holds for all large `N` at the constants of `exists_violRows_ge`, for some choice of the
free conditions. The choice may depend on the step and the depth. -/
theorem source_of_violRows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (X : Extra ha hab hb) (D₁ : ℝ → ℝ) {q₁ : ℝ}
    (hq₁ : q₁ < 1)
    (hX : ∀ q D : ℝ, 3 / 4 < q → q₁ ≤ q → q < 1 → D₁ q ≤ D → ∃ (τ : ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ)
      (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → Prop), 0 < τ ∧ (∀ x y z w, 0 < ℓ x y z w) ∧
      (∀ x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex x y z w t) ∧ ∀ (c : Consts4 ha hab hb) (R : Rows c.k), c.k.q = q → c.D = D →
        c.k.Cin = 2 * stage0Csp → c.C_pre = cPre4 a b 1 (2 * stage0Csp) → (∀ z, R.T z = stdT c.k c.D z) → ViolRows c →
        (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
          ∀ s, Ex c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → X c R N) :
    Source X := by
  obtain ⟨q₀, h1, h2, h⟩ := exists_violRows_ge ha hab hb
  refine ⟨max q₀ q₁, h1.trans_le (le_max_left _ _), max_lt h2 hq₁, fun q hq hq1 => ?_⟩
  have hq0 : q₀ ≤ q := (le_max_left _ _).trans hq
  obtain ⟨D₀, -, hD⟩ := h q hq0 hq1
  refine ⟨max D₀ (D₁ q), fun D hDD => ?_⟩
  obtain ⟨τ, ℓ, Ex, e1, e2, e3, e4⟩ := hX q D (h1.trans_le hq0) ((le_max_right _ _).trans hq) hq1
    ((le_max_right _ _).trans hDD)
  obtain ⟨c, c1, c2, c3, c4, c5, c6, c7⟩ := hD D ((le_max_left _ _).trans hDD) τ ℓ Ex e1 e2 e3
  obtain ⟨R, hR⟩ := c5.rows
  exact ⟨c, R, c1, c2, hR, c5.fixed, c5.rowsAt, e4 c R c1 c2 c3 c4 hR c6 c7⟩

/-- The rows for the violations have a source. With `exists_horSeq` they hold along a sequence with uniform constants. -/
theorem source_viol (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    Source (fun (c : Consts4 ha hab hb) (_ : Rows c.k) (_ : ℕ) => ViolRows c) :=
  source_of_violRows ha hab hb _ (fun _ => 0) zero_lt_one fun _ _ _ _ _ _ =>
    ⟨1, fun _ _ _ _ => 1, fun _ _ _ _ _ => True, one_pos, fun _ _ _ _ => one_pos,
      fun _ _ _ _ => Eventually.of_forall fun _ => trivial, fun _ _ _ _ _ _ _ V _ => ⟨0, fun _ _ => V⟩⟩

end

end Anderson3D.VarStep
