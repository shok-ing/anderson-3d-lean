import Anderson3D.BdryStage
import Anderson3D.GapAPreTarget
import Anderson3D.MasterRepair3Final

/-!
# All rows of the run are theorems, for constants chosen before the disorder

* `exists_rows4` : for the band there are constants `c : Consts4` such that at EVERY horizon `z : Hz c.k`
  (every small disorder, every number of stages, every volume) the rows `SoundRow`, `RetryRow`, `JoinRow`
  and `SweepGreenRow` hold for the stored data `stdT c.k c.D z`. The other rows are `c.loc z`,
  `firstNear_std c z`, `c.second z`, `c.dag z`. Further conditions on `q`, `λ`, `σ` and the clocks may be
  added; those on `λ` and the clocks may depend on `q, C₀, Kr, C_D, Cθ`.
* **`exists_stage_green`** : the one-stage theorem without any row in the hypotheses.
* **`exists_sum_green`** : the same for any number of consecutive stages.

The proof of `exists_rows4` follows `anderson3d_pure_AC_of_stage` and `anderson3d_pure_AC_target`, with one
more condition on the clock.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.OrdinaryTile.GapARetry (recStepC_pos exists_stageRecords)
open AndersonTools

noncomputable section

variable {a b : ℝ}

/-- The rows which are not fields of `Consts4`, at one horizon. -/
structure RowsAt {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (c : Consts4 ha hab hb) (z : Hz c.k) : Prop where
  sound : SoundRow z (stdT c.k c.D z)
  retry : RetryRow z (stdT c.k c.D z)
  join : JoinRow z (stdT c.k c.D z)
  green : SweepGreenRow z (stdT c.k c.D z)

/-- **All rows hold at every horizon**, for constants chosen before the disorder. -/
theorem exists_rows4 (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {q₁ τ : ℝ} (hq₁ : q₁ < 1) (hτ : 0 < τ)
    (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (hℓ : ∀ q x y z w, 0 < ℓ q x y z w)
    (hEx : ∀ q x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex q x y z w t) :
    ∃ c : Consts4 ha hab hb, q₁ ≤ c.k.q ∧
      (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
        ∀ s, Ex c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) ∧
      ∀ z : Hz c.k, RowsAt c z := by
  have hCsp : 2 * stage0Csp ≤ 2 * stage0Csp := le_rfl
  have h0 : (0 : ℝ) ≤ 2 * stage0Csp := mul_nonneg zero_le_two stage0Csp_nn
  obtain ⟨q₀, -, hq0, hex⟩ := exists_consts4 ha hab hb (CH := 1) (Cin := 2 * stage0Csp) le_rfl hCsp le_rfl
  obtain ⟨q, g1, g2, hq_lo, hq_lt1⟩ : ∃ q : ℝ, q₀ ≤ q ∧ q₁ ≤ q ∧ 3 / 4 < q ∧ q < 1 :=
    ⟨max (max q₀ q₁) (7 / 8), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), lt_max_of_lt_right (by norm_num),
      max_lt (max_lt hq0 hq₁) (by norm_num)⟩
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
      (fun x y z w => min ℓ₁ (min (ℓ₂ x y z w) (ℓ q x y z w)))
      (fun x y z w t => (t ≤ t₀ ∧ t ≤ tg) ∧ Ex₂ x y z w t ∧ Ex q x y z w t) τ
      (fun x y z w => lt_min h3 (lt_min (h6 x y z w) (hℓ q x y z w)))
      (fun x y z w => ((small h4).and (small h8)).and ((h7 x y z w).and (hEx q x y z w))) hτ
  have hz := fun z : Hz c.k => hrec c.k c4 c2 z (stdT c.k c.D z)
    ((c12 z).1.trans (min_le_left _ _)) fun s => ((c12 z).2.2 s).1.1
  have hEn := hE c c1 c2 c3 c4 c5 c7 c8 c9 c11 fun z =>
    ⟨(c12 z).1.trans ((min_le_right _ _).trans (min_le_left _ _)), fun s => ((c12 z).2.2 s).2.1⟩
  have HR := fun z => c.rows z (c.retry z (by rw [c3, c6]; exact (hz z).2))
  refine ⟨c, by rw [c4]; exact g2, fun z => ?_, fun z => ⟨(HR z).1, (HR z).2,
    c.join z (HR z).1 (HR z).2 (hEn z (HR z).1 (HR z).2),
    hg c.k c4 c2 c7 c9 z _ ((c12 z).2.2 0).1.2 (HR z).1 (HR z).2⟩⟩
  have key : ∀ q' : ℝ, q' = q → z.H.lam ≤ ℓ q' c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
      ∀ s, Ex q' c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s) := by
    rintro _ rfl
    exact ⟨(c12 z).1.trans ((min_le_right _ _).trans (min_le_right _ _)), (c12 z).2.1,
      fun s => ((c12 z).2.2 s).2.2⟩
  exact key _ c4

section Run

variable {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb} {z : Hz c.k}

/-- **The honest run of the horizon** for the concrete stored data. -/
abbrev runOf (h : RowsAt c z) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (ω : z.Om)
    (n : ℕ) (hn : n ≤ z.H.m) :=
  run3 (c.loc z) h.sound h.retry (firstNear_std c z) h.join (c.second z) G ω n hn

/-- One stage at one horizon. -/
theorem runOf_green (h : RowsAt c z) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((runOf h G ω (n + 1) hn).cuts : Set ℝ)) {i j : Torus3D z.H.L}
    (hi : i ∈ ((runOf h G ω (n + 1) hn).state E).activeSet)
    (hj : j ∈ ((runOf h G ω (n + 1) hn).state E).activeSet)
    (hsi : planSign ω n i = planSign ω (n + 1) i) (hsj : planSign ω n j = planSign ω (n + 1) j) :
    ‖((runOf h G ω (n + 1) hn).state E).fullRes i j -
      ((runOf h G ω n (Nat.le_of_succ_le hn)).state E).fullRes i j‖ ≤
      greenK c.k * z.H.clock n ^ (exp3 / 2) :=
  (run_green_step (c.loc z) h.sound h.retry (firstNear_std c z) h.join (c.second z) G h.green ω n hn hE hc
    hi hj hsi hsj).2.trans (greenStep_le z n)

/-- Any number of consecutive stages at one horizon. -/
theorem runOf_green_sum (h : RowsAt c z) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (ω : z.Om) {n m : ℕ} (hnm : n ≤ m) (hm : m ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : ∀ (l : ℕ) (hl : l ≤ z.H.m), l ≤ m → E ∉ ((runOf h G ω l hl).cuts : Set ℝ)) {i j : Torus3D z.H.L}
    (hi : i ∈ ((runOf h G ω m hm).state E).activeSet) (hj : j ∈ ((runOf h G ω m hm).state E).activeSet)
    (hsi : ∀ l, n ≤ l → l < m → planSign ω l i = planSign ω (l + 1) i)
    (hsj : ∀ l, n ≤ l → l < m → planSign ω l j = planSign ω (l + 1) j) :
    ‖((runOf h G ω m hm).state E).fullRes i j - ((runOf h G ω n (hnm.trans hm)).state E).fullRes i j‖ ≤
      greenK c.k / (1 - sumRho c.k) * sumRho c.k ^ n :=
  (run_green_sum (c.loc z) h.sound h.retry (firstNear_std c z) h.join (c.second z) G h.green ω m hnm hm hE hc
    hi hj hsi hsj).trans (greenStep_sum_le z n m)

end Run

/-- **THE ONE-STAGE THEOREM, unconditional.** For `-6 < a ≤ b < 6` there are constants `c`, and `C ≥ 0`, such
that at every horizon (disorder below the threshold of `c`, any number of stages, any volume), for the exact
run of the finished proof, EVERY sample, every stage `n`, every energy off the finitely many cuts, and every
two sites active after the stage and without a planned sign flip in it: the whole stage (sweep, first reset,
commit, second reset) moves the entry of the full inverse by at most `C · t_n ^ (exp3 / 2)`. -/
theorem exists_stage_green (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ (c : Consts4 ha hab hb) (C : ℝ), 0 ≤ C ∧ ∀ z : Hz c.k, ∃ h : RowsAt c z,
      ∀ (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (ω : z.Om) (n : ℕ)
        (hn : n + 1 ≤ z.H.m), ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((runOf h G ω (n + 1) hn).cuts : Set ℝ) →
        ∀ i ∈ ((runOf h G ω (n + 1) hn).state E).activeSet,
        ∀ j ∈ ((runOf h G ω (n + 1) hn).state E).activeSet,
          planSign ω n i = planSign ω (n + 1) i → planSign ω n j = planSign ω (n + 1) j →
          ‖((runOf h G ω (n + 1) hn).state E).fullRes i j -
            ((runOf h G ω n (Nat.le_of_succ_le hn)).state E).fullRes i j‖ ≤
            C * z.H.clock n ^ (exp3 / 2) := by
  obtain ⟨c, -, -, h⟩ := exists_rows4 ha hab hb (q₁ := 0) (τ := 1) one_pos one_pos (fun _ _ _ _ _ => 1)
    (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ => one_pos) fun _ _ _ _ _ => Filter.Eventually.of_forall
      fun _ => trivial
  exact ⟨c, greenK c.k, greenK_nonneg c.k, fun z => ⟨h z, fun G ω n hn E hE hc i hi j hj hsi hsj =>
    runOf_green (h z) G ω n hn hE hc hi hj hsi hsj⟩⟩

/-- **The sum over stages, unconditional**: `ρ < 1` and `C` are chosen before the disorder, the horizon and
the volume. -/
theorem exists_sum_green (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ (c : Consts4 ha hab hb) (C ρ : ℝ), 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ z : Hz c.k, ∃ h : RowsAt c z,
      ∀ (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (ω : z.Om) (n m : ℕ) (hnm : n ≤ m)
        (hm : m ≤ z.H.m), ∀ E ∈ Ioo z.P.u z.P.v,
        (∀ (l : ℕ) (hl : l ≤ z.H.m), l ≤ m → E ∉ ((runOf h G ω l hl).cuts : Set ℝ)) →
        ∀ i ∈ ((runOf h G ω m hm).state E).activeSet, ∀ j ∈ ((runOf h G ω m hm).state E).activeSet,
          (∀ l, n ≤ l → l < m → planSign ω l i = planSign ω (l + 1) i) →
          (∀ l, n ≤ l → l < m → planSign ω l j = planSign ω (l + 1) j) →
          ‖((runOf h G ω m hm).state E).fullRes i j -
            ((runOf h G ω n (hnm.trans hm)).state E).fullRes i j‖ ≤ C * ρ ^ n := by
  obtain ⟨c, -, -, h⟩ := exists_rows4 ha hab hb (q₁ := 0) (τ := 1) one_pos one_pos (fun _ _ _ _ _ => 1)
    (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ => one_pos) fun _ _ _ _ _ => Filter.Eventually.of_forall
      fun _ => trivial
  have h1 := sub_pos.2 (sumRho_lt_one c.k)
  exact ⟨c, _, sumRho c.k, div_nonneg (greenK_nonneg c.k) h1.le, sumRho_pos c.k, sumRho_lt_one c.k,
    fun z => ⟨h z, fun G ω n m hnm hm E hE hc i hi j hj hsi hsj =>
      runOf_green_sum (h z) G ω hnm hm hE hc hi hj hsi hsj⟩⟩

end

end Anderson3D.Bdry
