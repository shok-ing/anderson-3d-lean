import Anderson3D.AugRunAlarm
import Anderson3D.AugRunRemoved
import Anderson3D.BdryRows

/-!
# One choice of constants with all rows, and the violations of the finished run without further hypotheses

* `ViolRows c`: at every horizon the rows of the finished proof, `FinR2`, `FinR8`, the entering passive caps, the alarm
  bound, and the bound `TrialRow` of the inner failures off the cuts `bad3`.
* `exists_violRows`: such constants exist. They are chosen before the disorder, the horizon and the volume. The
  conditions on the constants are `K1` to `K9` in the comment before the theorem.
* `ViolRows.viol_cond`, `ViolRows.bad_prob`: the two bounds for `Dens.run3`, conditional for the inner violations without
  alarm and not conditional for the whole exceptional event. The exceptional energies `excE` are finitely many. They
  contain `bad3` of all samples.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.OrdinaryTile.GapARetry (recStepC_pos exists_stageRecords)
open Anderson3D.OrdinaryTile.GapAPre (FirstRecords)
open AndersonTools

noncomputable section

variable {a b : ℝ}

/-- `EntryCapRow` at one horizon, from the conditions on its `λ` and its first clock. -/
theorem exists_entryCapRow_at (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ ℓ₀ t₀ : ℝ, 0 < ℓ₀ ∧ 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      k.R₀ = CrB + 1 → k.η = etaB a b → ∀ (z : Hz k) (T : StoredData z.I), z.H.lam ≤ ℓ₀ → z.H.clock 0 ≤ t₀ →
        EntryCapRow z T := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨ℓ₀, t₀, h0, h1, h⟩ := exists_entryCap_stored
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin) (aPass3_ge_one hCin) hsp0
  refine ⟨ℓ₀, t₀, h0, h1, ?_⟩
  intro k eq ei hR hη z T hl ht
  subst eq ei
  have hSF := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
  rw [hR, hη] at hSF
  have hF := z.facts
  have hw : (2 * z.P.C_sp + 1) / min z.P.c_A 1 ≤ aPass3 k.Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  exact h z.P z.H rfl rfl rfl rfl rfl rfl rfl rfl g1 hw hl ht z.Ic
    k.π _ _ _ z.I _ (privFam z.I) (RL3 z T) (stdRad z.H k.Kr ·.val) _ k.R (etaB a b) rfl hSF.coord
    hSF.room (fun s j aux => hSF.tileSmall (z.I.cfg s j aux) le_rfl)
    (etaB_margin ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) exp3_pos z.σ z.hσ0
      (z.hσ_lt.trans_le (min_le_right _ _))) hF.small.sweep hF.install

/-- `FinR2` from the condition on the first clock of every horizon. -/
theorem exists_finR2_at (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      k.R₀ = CrB + 1 → k.η = etaB a b → (∀ z : Hz k, z.H.clock 0 ≤ t₀) → FinR2 k := by
  obtain ⟨t₀, h0, h⟩ := exists_capsRow (ha := ha) (hab := hab) (hb := hb) q hq_lo hq_lt1 hCin hsp
  refine ⟨t₀, h0, fun k eq ei hR hη hEx => ?_⟩
  refine ⟨runC (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) (aPass3 Cin),
    one_le_runC _ (zero_le_one.trans (aPass3_ge_one hCin)), ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn E hE hc
  have q3 := (run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc).caps (h k eq ei hR hη z T (hEx z) h1 h2) hE
  with_reducible exact q3

/-- All rows of the constants `c`, at every horizon. -/
structure ViolRows {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (c : Consts4 ha hab hb) : Prop where
  /-- Soundness, retries, join, Green entries. The other rows are the fields of `c`. -/
  rows : ∀ z : Hz c.k, RowsAt c z
  r2 : FinR2 c.k
  r8 : FinR8 c.k
  hCin : 0 ≤ c.k.Cin
  /-- Soundness of the first trials along the buffered families. -/
  first : ∀ z : Hz c.k, FirstStep (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val) (Buf3 z (stdT c.k c.D z)) c.C_pre
  entry : ∀ z : Hz c.k, EntryCapRow z (stdT c.k c.D z)
  alarm : ∀ z : Hz c.k, AlarmRow z
  /-- Inner failures of the first trials, off the final cuts of the first pass. -/
  trial : ∀ (z : Hz c.k) (h1 : SoundRow z (stdT c.k c.D z)) (h2 : RetryRow z (stdT c.k c.D z))
    (h4 : JoinRow z (stdT c.k c.D z)) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
    {n : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G : DagRow z (stdT c.k c.D z) N n),
    TrialRow z (stdT c.k c.D z) (bad3 (c.loc z) h1 h2 (firstNear_std c z) h4 (c.second z) G)

/-
Conditions on the constants, all imposed at once in the proof below. All are chosen before the disorder.
K1. `k.CH = 1`, `k.Cin = 2 stage0Csp`, `C_pre = cPre4 a b 1 (2 stage0Csp)`.
K2. `k.q = q` with `max(q₀, q₁, 7/8) ≤ q < 1`: `q₀` from `exists_consts4`, `q₁` free.
K3. `k.C_e` from `energyThm q`, `C_L` from the stage records, `k.κ = 1`.
K4. `k.R₀ = CrB + 1`, `k.R = CrB + 2`, `k.η = etaB a b`.
K5. `Cx k.C₀ k.Kr k.C_D ≤ k.Cθ`, with `Cx` from `energyThm`.
K6. `λ ≤ ℓ₁` (records), `λ ≤ ℓ₂` (energies), `λ ≤ ℓ₃` (entering caps), `λ ≤ ℓ` (free).
K7. clocks at most `t₀` (records), `tg` (Green entries), `tc` (`FinR2`), `te` (entering caps), `ta` (alarm).
K8. clocks satisfy `Ex₂` (energies) and `Ex` (free).
K9. `σ ≤ τ` (free).
-/
/-- **One choice of constants with all rows.** `q₁`, `τ`, `ℓ`, `Ex` are free further conditions. -/
theorem exists_violRows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {q₁ τ : ℝ} (hq₁ : q₁ < 1) (hτ : 0 < τ)
    (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (hℓ : ∀ q x y z w, 0 < ℓ q x y z w)
    (hEx : ∀ q x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex q x y z w t) :
    ∃ c : Consts4 ha hab hb, q₁ ≤ c.k.q ∧ c.k.Cin = 2 * stage0Csp ∧ c.C_pre = cPre4 a b 1 (2 * stage0Csp) ∧
      (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
        ∀ s, Ex c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) ∧ ViolRows c := by
  have hCsp : 2 * stage0Csp ≤ 2 * stage0Csp := le_rfl
  have h0 : (0 : ℝ) ≤ 2 * stage0Csp := mul_nonneg zero_le_two stage0Csp_nn
  obtain ⟨q₀, -, hq0, hex⟩ := exists_consts4 ha hab hb (CH := 1) (Cin := 2 * stage0Csp) le_rfl hCsp le_rfl
  obtain ⟨q, g1, g2, hq_lo, hq_lt1⟩ : ∃ q : ℝ, q₀ ≤ q ∧ q₁ ≤ q ∧ 3 / 4 < q ∧ q < 1 :=
    ⟨max (max q₀ q₁) (7 / 8), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), lt_max_of_lt_right (by norm_num),
      max_lt (max_lt hq0 hq₁) (by norm_num)⟩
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
  obtain ⟨c, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    hex q hq_lo hq_lt1 g1 C_e C_L 1 h5 hCL one_pos Cx
      (fun x y z w => min (min ℓ₁ ℓ₃) (min (ℓ₂ x y z w) (ℓ q x y z w)))
      (fun x y z w t => ((t ≤ t₀ ∧ t ≤ tg) ∧ t ≤ tc ∧ t ≤ te ∧ t ≤ ta) ∧ Ex₂ x y z w t ∧ Ex q x y z w t) τ
      (fun x y z w => lt_min (lt_min h3 h10) (lt_min (h6 x y z w) (hℓ q x y z w)))
      (fun x y z w => (((small h4).and (small h8)).and ((small h9).and ((small h11).and (small h12)))).and
        ((h7 x y z w).and (hEx q x y z w))) hτ
  have hz := fun z : Hz c.k => hrec c.k c4 c2 z (stdT c.k c.D z)
    ((c12 z).1.trans ((min_le_left _ _).trans (min_le_left _ _))) fun s => ((c12 z).2.2 s).1.1.1
  have hEn := hE c c1 c2 c3 c4 c5 c7 c8 c9 c11 fun z =>
    ⟨(c12 z).1.trans ((min_le_right _ _).trans (min_le_left _ _)), fun s => ((c12 z).2.2 s).2.1⟩
  have HR := fun z => c.rows z (c.retry z (by rw [c3, c6]; exact (hz z).2))
  have hF : ∀ z : Hz c.k, FirstRecords (RL3 z (stdT c.k c.D z)) (stdRad z.H c.k.Kr ·.val)
      (Buf3 z (stdT c.k c.D z)) c.C_pre c.C_L := fun z => by rw [c3, c6]; exact (hz z).1
  refine ⟨c, by rw [c4]; exact g2, c2, c3, fun z => ?_, ?_⟩
  · have key : ∀ q' : ℝ, q' = q → z.H.lam ≤ ℓ q' c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
        ∀ s, Ex q' c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s) := by
      rintro _ rfl
      exact ⟨(c12 z).1.trans ((min_le_right _ _).trans (min_le_right _ _)), (c12 z).2.1,
        fun s => ((c12 z).2.2 s).2.2⟩
    exact key _ c4
  · exact {
      rows := fun z => ⟨(HR z).1, (HR z).2, c.join z (HR z).1 (HR z).2 (hEn z (HR z).1 (HR z).2),
        hg c.k c4 c2 c7 c9 z _ ((c12 z).2.2 0).1.1.2 (HR z).1 (HR z).2⟩
      r2 := hcaps c.k c4 c2 c7 c9 fun z => ((c12 z).2.2 0).1.2.1
      r8 := finR8 c.k
      hCin := by rw [c2]; exact h0
      first := fun z => c.first z (hF z)
      entry := fun z => hent c.k c4 c2 c7 c9 z _ ((c12 z).1.trans ((min_le_left _ _).trans (min_le_right _ _)))
        ((c12 z).2.2 0).1.2.2.1
      alarm := fun z => halarm c.k c4 z ((c12 z).2.2 0).1.2.2.2
      trial := fun z h1 h2 h4 N n G => c.trial1 z _ (first_std c z h1 h2 h4 G (c.first z (hF z))) }

section Run

variable {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- **The exceptional energies** of a horizon: `offSet` over `bad3`, and the cuts of all samples of the run. -/
def excE (V : ViolRows c) (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
    {n : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G₀ : DagRow z (stdT c.k c.D z) N n)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) : Finset ℝ :=
  offSet (RL3 z (stdT c.k c.D z)) (bad3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z)
      (V.rows z).join (c.second z) G₀) ∪
    Finset.univ.biUnion fun ω : z.Om => Finset.univ.biUnion fun i : Fin (z.H.m + 1) =>
      (runOf (V.rows z) G ω i.val (Nat.le_of_lt_succ i.isLt)).cuts

variable (V : ViolRows c) (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
  {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G₀ : DagRow z (stdT c.k c.D z) N n₀)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)

/-- The cuts `bad3` of every sample are exceptional energies. -/
theorem bad3_sub_excE (ω : z.Om) : bad3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z)
    (V.rows z).join (c.second z) G₀ ω ⊆ excE V z G₀ G := fun x hx => by
  by_contra h
  exact off_bad (fun h' => h (Finset.mem_union_left _ h')) ω hx

lemma excE_cuts {E : ℝ} (h : E ∉ excE V z G₀ G) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) :
    E ∉ ((runOf (V.rows z) G ω n hn).cuts : Set ℝ) := fun hE =>
  h (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨ω, Finset.mem_univ _,
    Finset.mem_biUnion.2 ⟨⟨n, Nat.lt_succ_of_le hn⟩, Finset.mem_univ _, hE⟩⟩))

/-- **Inner violations without alarm along the finished run, conditional on the past, without further hypotheses.** -/
theorem ViolRows.viol_cond (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hoff : E ∉ excE V z G₀ G) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length) (ω : z.Om) :
    (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
        (tileAtom (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩
            (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order[j] E ω ∩
          violAt (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩ j hj
            (runAcc3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
              n hn E j)) ≤
      Real.exp (-c.k.KS.c_fail * (z.H.clock (n + 1)) ^ (-c.k.KS.γ_fail)) *
        (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
          (tileAtom (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩
            (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order[j] E ω) :=
  runViol_cond_prob _ _ _ _ _ _ G (V.entry z) (init_sub_bad3 _ _ _ _ _ _ G₀) (exSound3 _ _ _ _ _ _ G₀)
    (V.trial z _ _ _ G₀) V.hCin n hn hE (fun h => hoff (Finset.mem_union_left _ h))
    (fun ω => excE_cuts V z G₀ G hoff ω (n + 1) hn) j hj ω

/-- **The exceptional event of a first trial along the finished run, not conditional, without further hypotheses.** -/
theorem ViolRows.bad_prob (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hoff : E ∉ excE V z G₀ G) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length) :
    (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
        (badAt (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩ j hj
          (runAcc3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
            n hn E j)) ≤
      schedC Freedman.BPar * (z.H.clock n) ^ (100 : ℝ) +
        Real.exp (-c.k.KS.c_fail * (z.H.clock (n + 1)) ^ (-c.k.KS.γ_fail)) :=
  runBad_prob _ _ _ _ _ _ G (V.alarm z) (init_sub_bad3 _ _ _ _ _ _ G₀) (exSound3 _ _ _ _ _ _ G₀)
    (V.trial z _ _ _ G₀) n hn hE (fun h => hoff (Finset.mem_union_left _ h))
    (fun ω => excE_cuts V z G₀ G hoff ω (n + 1) hn) j hj

/-- **Power form**: one constant for all horizons, volumes, disorders below the threshold of `c`, stages and tiles. -/
theorem ViolRows.bad_prob_pow (V : ViolRows c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Hz c.k)
    {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G₀ : DagRow z (stdT c.k c.D z) N n₀) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (n : ℕ) (hn : n + 1 ≤ z.H.m), ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G → ∀ (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length),
    (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
        (badAt (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩ j hj
          (runAcc3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
            n hn E j)) ≤ C * (z.H.clock n) ^ (100 : ℝ) := by
  obtain ⟨t₀, h0, h1, h⟩ := exp_neg_rpow_le_exp_neg_mul_log (P_exp := 100) c.k.KS.hc_pos c.k.KS.hγ_pos
    (by norm_num)
  have hx : 0 < t₀ ^ (-(100 : ℝ)) := Real.rpow_pos_of_pos h0 _
  have hS := one_le_schedC Freedman.BPar
  refine ⟨schedC Freedman.BPar + (1 + t₀ ^ (-(100 : ℝ))), by linarith, ?_⟩
  intro z N n₀ G₀ G n hn E hE hoff j hj
  refine (V.bad_prob z G₀ G n hn hE hoff j hj).trans ?_
  have p1 := z.H.clock_pos (n + 1)
  have p0 := z.H.clock_pos n
  have hle := clock_step_le z.H n
  have hp : 0 ≤ (z.H.clock n) ^ (100 : ℝ) := Real.rpow_nonneg p0.le _
  have key : Real.exp (-c.k.KS.c_fail * (z.H.clock (n + 1)) ^ (-c.k.KS.γ_fail)) ≤
      (1 + t₀ ^ (-(100 : ℝ))) * (z.H.clock n) ^ (100 : ℝ) := by
    by_cases ht : z.H.clock (n + 1) ≤ t₀
    · have h2 := h _ p1 ht
      have h3 : Real.exp (-(100 * Replay.logClock (z.H.clock (n + 1)))) = (z.H.clock (n + 1)) ^ (100 : ℝ) :=
        exp_neg_mul_zClock z.P z.H (n + 1) 100
      rw [h3] at h2
      have h4 := Real.rpow_le_rpow p1.le hle (show (0 : ℝ) ≤ 100 by norm_num)
      exact (h2.trans h4).trans (le_mul_of_one_le_left hp (by linarith))
    · have h2 : t₀ ^ (100 : ℝ) ≤ (z.H.clock n) ^ (100 : ℝ) :=
        Real.rpow_le_rpow h0.le ((not_le.1 ht).le.trans hle) (by norm_num)
      have h3 : t₀ ^ (-(100 : ℝ)) * t₀ ^ (100 : ℝ) = 1 := by rw [← Real.rpow_add h0]; norm_num
      have h4 := mul_le_mul_of_nonneg_left h2 hx.le
      have h5 : Real.exp (-c.k.KS.c_fail * (z.H.clock (n + 1)) ^ (-c.k.KS.γ_fail)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg c.k.KS.hc_pos.le (Real.rpow_nonneg p1.le (-c.k.KS.γ_fail))
        linarith
      rw [h3] at h4
      rw [add_mul, one_mul]
      exact h5.trans (h4.trans (le_add_of_nonneg_left hp))
  rw [add_mul]
  exact add_le_add le_rfl key

/-- The data `G₀` of the exceptional energies exists for the constants `c`. -/
theorem exists_dagRow (c : Consts4 ha hab hb) (z : Hz c.k) :
    ∃ G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS,
      DagRow z (stdT c.k c.D z) G.dagCuts G.dagBound := by
  obtain ⟨G, hG⟩ := c.dag z
  exact ⟨G, dagRow_of c z G hG⟩

end Run

end

end Anderson3D.AugSweep
