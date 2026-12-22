import Anderson3D.AugRunStoredBlk
import Anderson3D.AugRunAll

/-!
# Deleted blocks of the stored trials along the finished run

* `sweepEntries_std`: `SweepEntries` (`StoredEntry` for all first trials and retries) for one stage of the concrete
  stored run at a buffered entering family, from `TrialInputs`, `SoundRow`, `RetryRow`.
* `EntryRow`, `exists_entryRow`: this for the stored data `stdT` below one `λ` and one clock, which depend on the band,
  `q`, `Cin` only.
* `FinStored c`: along `Dens.run3`, off its cuts, `SweepEntries` at every stage. With `StoredEntry.blk` the deleted blocks
  of every stored trial are invertible with inverses at most `4` and `t^-63` at every prefix up to which its tests hold.
* `exists_storedRows`: the constants of `exists_allRows` with `FinStored` in addition.
-/

namespace Anderson3D.AugSweep

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapTrans
open Anderson3D.GapALegal Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.OrdinaryTile.GapAPre
open Anderson3D.Multiscale.MasterRepair3 Anderson3D.FullAssemblyRepaired3 Anderson3D.Buf0 Anderson3D.Stage0Discharge
open Anderson3D.Dens
open AndersonTools

noncomputable section

section Gen

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}

/-- **The stored entering data of all trials of one stage** of the concrete stored run. -/
theorem sweepEntries_std (F : SeedFam P_priv I privSite) {A_pass : ℝ} {B0 : ℕ} {C c' D₁ D₂ Kr : ℝ}
    {S0 : Stage0StartData P H} {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ}
    {Qf : FamPred H PrivCoord PrivVal} (hS : SweepSmall P H)
    (hin : TrialInputs (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr c'
      (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf))))
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) {st_in : ℝ → GlobalStageState H.L}
    {prevCuts : Finset ℝ}
    (hb : bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf)) s ω st_in prevCuts)
    {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ (execCutsM (storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) (stdRad H Kr ·.val)) ω s st_in prevCuts :
      Set ℝ))
    (h1 : SoundPrefixes (sched F A_pass stageSign s) ω
        (sweepDec ((stdRun F A_pass B0 C c' D₁ D₂ S0).sweep s) P.u P.v ω
          (runPair (stdRun F A_pass B0 C c' D₁ D₂ S0) P.u P.v ω s.val) E) (st_in E))
    (h2 : TrialsCommitted (sched F A_pass stageSign s) ω
        (sweepDec ((stdRun F A_pass B0 C c' D₁ D₂ S0).sweep s) P.u P.v ω
          (runPair (stdRun F A_pass B0 C c' D₁ D₂ S0) P.u P.v ω s.val) E) (st_in E)) :
    SweepEntries (X := (H.clock s.val)⁻¹) (ω := ω) (D := (stdRun F A_pass B0 C c' D₁ D₂ S0).sweep s) (u := P.u)
      (v := P.v) (En := E) (p0 := runPair (stdRun F A_pass B0 C c' D₁ D₂ S0) P.u P.v ω s.val) := by
  obtain ⟨Xt, δ, η, C1, u0, ρ₀, N, K, c, ν, ρ, r, nB, hF, he⟩ := hin ω s st_in prevCuts hb E hE hn
  have hD := stdRun_ok F A_pass B0 C c' D₁ D₂ S0
  have hn' : E ∉ (prevCuts : Set ℝ) := mem_execCuts_of_prev hn
  have hreg : FamRegular s.val ω st_in prevCuts := hb.1.2
  have hbl := (hb.1.1 E hE hn').1.buf
  have ht : (st_in E).t = H.clock s.val := by rw [hbl.legal.t_eq, hbl.stage_eq]
  have hCr := P.hcr_pos.le.trans P.hcr_le
  have hT : SweepTruth (sched F A_pass stageSign s) ω (st_in E) (planSign ω s) (planSign ω (s + 1))
      (fullOmegaTrueSign ω) :=
    sweepTruth_of_entry _ ω hS hbl (fun _ _ => rfl) (seedReads_sched F A_pass stageSign s ω)
      (hreg.sign_cons E hE hn') (hb.2.aux E hE hn')
  have h0 : StageSites P H s.val (P.C_r + 1) 0 (st_in E) :=
    stageSites_of_buffered hbl (coordMargin_Bf Ic π s (by
      rw [mul_zero]
      exact mul_nonneg (half_pos (sub_pos.2 π.hτ1)).le (gapMin_nn Ic))) (hreg.clock_eq E hE hn') (hb.2.aux E hE hn')
  intro j hj q
  obtain ⟨t1, t2⟩ := trialIn_sweep s.isLt (hD.valid s) (hD.sweep s)
    (storedEq_start _ (hb.2.rest.1.1 E hE hn') (runPair_clean ω s.val E)) (hreg.energy E hE hn') hT le_rfl h0
    (by linarith) (by linarith [hS.small]) (pow_nonneg (H.clock_pos _).le _)
    (fun i hi => by have := hbl.legal.stored_prec i hi; rwa [ht] at this)
    (fun k => hF k false) (fun k => hF k true)
    (stdRun_cell F A_pass B0 C c' D₁ D₂ S0 (stdRad H Kr ·.val) ω s st_in prevCuts hE hn)
    (fun j hj hB => (he j hj hB).1) (fun j hj hB => (he j hj hB).2) h1 h2 j hj
  have e : ∀ aux, Xt = (H.clock s.val)⁻¹ := fun aux =>
    (hF ((sched F A_pass stageSign s).order[j]) aux).small.gap.hXt
  obtain rfl := e false
  exact ⟨⟨_, _, _, _, _, _, _, _, _, t1, (hF _ false).small⟩, ⟨_, _, _, _, _, _, _, _, _, t2, (hF _ true).small⟩⟩

/-- The same from the rows `SoundFor`, `RetryFor`, at all entering families. -/
theorem sweepEntries_for (F : SeedFam P_priv I privSite) {A_pass : ℝ} {B0 : ℕ} {C c' D₁ D₂ Kr : ℝ}
    {S0 : Stage0StartData P H} {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ}
    {Qf : FamPred H PrivCoord PrivVal} (hS : SweepSmall P H)
    (hin : TrialInputs (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr c'
      (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf))))
    (h1 : SoundFor (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr
      (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf))))
    (h2 : RetryFor (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr
      (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf)))) :
    ∀ ω (s : Fin H.m) st_in prevCuts,
      bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf)) s ω st_in prevCuts →
      ∀ E ∈ Ioo P.u P.v, E ∉ (execCutsM (storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) (stdRad H Kr ·.val)) ω s
        st_in prevCuts : Set ℝ) →
      SweepEntries (X := (H.clock s.val)⁻¹) (ω := ω) (D := (stdRun F A_pass B0 C c' D₁ D₂ S0).sweep s) (u := P.u)
        (v := P.v) (En := E) (p0 := runPair (stdRun F A_pass B0 C c' D₁ D₂ S0) P.u P.v ω s.val) :=
  fun ω s st_in prevCuts hB E hE hn =>
    sweepEntries_std F hS hin ω s hB hE hn (h1 ω s st_in prevCuts hB E hE hn)
      (committed_rows (K := Kr) (h1 ω s st_in prevCuts hB E hE hn) (h2 ω s st_in prevCuts hB E hE hn))

end Gen

section Skel

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Row: the stored entering data of all trials** at every entering family with the buffer. -/
def EntryRow {k : Consts3 ha hab hb} (z : Hz k) (T : StoredData z.I) : Prop :=
  ∀ ω (s : Fin z.H.m) st_in prevCuts, Buf3 z T s ω st_in prevCuts → ∀ E ∈ Ioo z.P.u z.P.v,
    E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) →
    SweepEntries (X := (z.H.clock s.val)⁻¹) (ω := ω) (D := (RL3 z T).sweep s) (u := z.P.u) (v := z.P.v) (En := E)
      (p0 := runPair (RL3 z T) z.P.u z.P.v ω s.val)

/-- **`EntryRow` in full** for the stored data `stdStored`, from soundness and retry. The conditions on `λ` and on the
clocks depend on the band, `q`, `Cin` only. -/
theorem exists_entryRow (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ (ℓ₀ : ℝ) (Ex₀ : ℝ → Prop), 0 < ℓ₀ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex₀ t) ∧
      ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      ∀ (z : Hz k) (c' D₁ D₂ : ℝ), 0 < c' → c' ≤ z.P.q * z.P.c_r → z.H.lam ≤ ℓ₀ → (∀ s, Ex₀ (z.H.clock s)) →
        SoundRow z (stdStored z.I c' D₁ D₂) → RetryRow z (stdStored z.I c' D₁ D₂) →
        EntryRow z (stdStored z.I c' D₁ D₂) := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨ℓ₁, t₁, l1, h1, H1⟩ := GapTrans.exists_trialInputs
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin) (aPass3_ge_one hCin) hsp0
  obtain ⟨η, ℓ₂, -, -, hℓ, Ex₁, hEx, hη⟩ := exists_eta_band ha hab hb q hq_lo hq_lt1 4096 (by norm_num)
    (zero_le_one.trans (aPass3_ge_one hCin))
  refine ⟨min ℓ₁ ℓ₂, fun t => Ex₁ t ∧ t ≤ t₁, lt_min l1 hℓ, hEx.and
    (Filter.mem_of_superset (Ioc_mem_nhdsGT h1) fun _ h => h.2), ?_⟩
  intro k eq ei z c' D₁ D₂ hc hc' hl ht hsound hretry
  subst eq ei
  have hF := z.facts
  have hw : (2 * z.P.C_sp + 1) / min z.P.c_A 1 ≤ aPass3 k.Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  obtain ⟨r1, r2⟩ := hη exp3 exp3_pos z.σ z.hσ0 (z.hσ_lt.trans_le (min_le_right _ _)) z.H
  obtain ⟨r3, r4, r5⟩ := r2 (hl.trans (min_le_right _ _)) fun s => (ht s).1
  have hin : TrialInputs (RL3 z (stdStored z.I c' D₁ D₂)) k.Kr c' (Buf3 z (stdStored z.I c' D₁ D₂)) :=
    H1 z.P z.H rfl rfl rfl rfl rfl g1 hw (hl.trans (min_le_left _ _)) (ht 0).2 z.Ic k.π _ _ _ z.I _ (privFam z.I)
      (recAnd (RL3 z (stdStored z.I c' D₁ D₂)) (Pin3 z (stdStored z.I c' D₁ D₂))) _ η rfl r3 r4
      (fun s j aux => r5 (z.I.cfg s j aux) le_rfl) r1 hF.small.sweep hF.install hF.sweepClock
      (RL3 z (stdStored z.I c' D₁ D₂)) k.Kr c' hc hc'
  exact sweepEntries_for (privFam z.I) hF.small.sweep hin hsound hretry

/-- The numbers `stdT` meets the condition on the level of its cuts. -/
lemma stdT_level (k : Consts3 ha hab hb) (z : Hz k) : 0 < k.q * crB a b ∧ k.q * crB a b ≤ z.P.q * z.P.c_r := by
  have h1 : 0 < crB a b := z.P.hcr_pos
  have h2 : 0 < k.q := by linarith [k.hq_lo]
  exact ⟨mul_pos h2 h1, le_rfl⟩

/-- **The stored entering data of all trials along the finished run**, off its cuts. -/
def FinStored {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} (c : Consts4 ha hab hb) : Prop :=
  ∀ (z : Hz c.k) (L : LocalRow z (stdT c.k c.D z)) (h1 : SoundRow z (stdT c.k c.D z))
    (h2 : RetryRow z (stdT c.k c.D z)) (h3 : FirstNearRow z (stdT c.k c.D z)) (h4 : JoinRow z (stdT c.k c.D z))
    (h5 : SecondNearRow z (stdT c.k c.D z))
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m),
    ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      SweepEntries (X := (z.H.clock n)⁻¹) (ω := ω) (D := (RL3 z (stdT c.k c.D z)).sweep ⟨n, hn⟩) (u := z.P.u)
        (v := z.P.v) (En := E) (p0 := runPair (RL3 z (stdT c.k c.D z)) z.P.u z.P.v ω n)

/-- **One choice of constants with all rows and `FinStored`.** `q₁`, `τ`, `ℓ`, `Ex` are free. -/
theorem exists_storedRows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {q₁ τ : ℝ} (hq₁ : q₁ < 1) (hτ : 0 < τ)
    (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (hℓ : ∀ q x y z w, 0 < ℓ q x y z w)
    (hEx : ∀ q x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex q x y z w t) :
    ∃ c : Consts4 ha hab hb, q₁ ≤ c.k.q ∧ c.k.Cin = 2 * stage0Csp ∧ c.C_pre = cPre4 a b 1 (2 * stage0Csp) ∧
      (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
        ∀ s, Ex c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) ∧
      ViolRows c ∧ FinR2 c.k ∧ FinR8 c.k ∧ FinR9 c.k ∧ FinStored c := by
  have key : ∀ q : ℝ, ∃ (ℓ₀ : ℝ) (Ex₀ : ℝ → Prop), 0 < ℓ₀ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex₀ t) ∧
      ∀ (_ : 3 / 4 < q) (_ : q < 1) (k : Consts3 ha hab hb), k.q = q → k.Cin = 2 * stage0Csp →
        ∀ (z : Hz k) (c' D₁ D₂ : ℝ), 0 < c' → c' ≤ z.P.q * z.P.c_r → z.H.lam ≤ ℓ₀ → (∀ s, Ex₀ (z.H.clock s)) →
          SoundRow z (stdStored z.I c' D₁ D₂) → RetryRow z (stdStored z.I c' D₁ D₂) →
          EntryRow z (stdStored z.I c' D₁ D₂) := fun q => by
    by_cases h : 3 / 4 < q ∧ q < 1
    · obtain ⟨ℓ₀, Ex₀, p1, p2, p3⟩ := exists_entryRow ha hab hb q h.1 h.2 (mul_nonneg zero_le_two stage0Csp_nn) le_rfl
      exact ⟨ℓ₀, Ex₀, p1, p2, fun _ _ => p3⟩
    · exact ⟨1, fun _ => True, one_pos, Filter.Eventually.of_forall fun _ => trivial, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ℓ₀ Ex₀ p1 p2 p3 using key
  obtain ⟨c, c1, c2, c3, c4, V, r2, r8, r9⟩ := exists_allRows ha hab hb hq₁ hτ
    (fun q x y z w => min (ℓ₀ q) (ℓ q x y z w)) (fun q x y z w t => Ex₀ q t ∧ Ex q x y z w t)
    (fun q x y z w => lt_min (p1 q) (hℓ q x y z w)) fun q x y z w => (p2 q).and (hEx q x y z w)
  refine ⟨c, c1, c2, c3, fun z => ⟨(c4 z).1.trans (min_le_right _ _), (c4 z).2.1, fun s => ((c4 z).2.2 s).2⟩, V, r2, r8,
    r9, ?_⟩
  intro z L h1 h2 h3 h4 h5 G ω n hn E hE hc
  have W := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  have q0 := stdT_level c.k z
  exact p3 c.k.q c.k.hq_lo c.k.hq_lt1 c.k rfl c2 z _ _ _ q0.1 q0.2 ((c4 z).1.trans (min_le_left _ _))
    (fun s => ((c4 z).2.2 s).1) h1 h2 ω ⟨n, hn⟩ _ _ W.buf E hE W.off

end Skel

end

end Anderson3D.AugSweep
