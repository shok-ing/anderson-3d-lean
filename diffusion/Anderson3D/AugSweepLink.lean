import Anderson3D.AugSweepTile
import Anderson3D.AugSweepIface
import Anderson3D.AugSweepLaw
import Anderson3D.AugRunAll

/-!
# The augmented sweep, part 11: one tile of the finished run

The slot bounds of `AugSweepTile` are stated for a run with a `PassFam`.
Here they are linked to the first trial of a tile, at the state `(st0, m)` before it.

* `trial_link`: with the inputs `TrialIn`, for every set of fed sites, at every good prefix (`prefixGood`) the run with
  the family `trialFam` is not stopped, satisfies `TilePrestateCondKI`, and is the free run of the construction.
* `trial_slot_norm`, `trial_slot_sq`, `trial_slot_sq_adj`, `trial_slot_mean`: the bounds of one slot there.
* `exists_slotSmall`: the smallness conditions, below one clock and one `λ` chosen after `fld P`, `C_pre`, `B_cap`.
* `TileLink`, **`run_tileLink`**: for one tile of `Dens.run3`: the inputs `TrialIn` at every sample, the bad event with
  its probability, good prefixes and acceptance off the bad event, and `PreCaps` for the committed trials always.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapAL Anderson3D.GapA.Exec
open Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAUniform
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

/-! ## The first trial of a tile -/

section Trial

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The family with the masses `m`, the passive set of the entering state, and the fed sites `R`. Given a history which
has read the coordinates `R0`, the law of the first trial is the one with `R = GapACond.fedSites T st0 R0`. -/
@[reducible] def trialFam (T : TileConfig P H s l) (R : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L)
    (m : Torus3D H.L → ℝ) : PassFam :=
  famOf (GapACond.feedOf T R m) (passSet T st0)

variable (T : TileConfig P H s l) (R : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ)
  (σ : Torus3D H.L → Bool) (A : ℝ)

lemma trialFam_pass : (trialFam T R st0 m).pass T = passSet T st0 := famOf_pass _ T (passSet_sub_K0 T st0)

lemma trialFam_mass : (trialFam T R st0 m).mass T = m := GapACond.feedOf_mass T R m

lemma trialFam_run (k : ℕ) (ω : TileOmega P H T) :
    @GapAPassG.runTilePrefix (trialFam T R st0 m) P H s l T st0 σ A k ω =
      runTilePrefixG T (passSet T st0) st0 m σ A k ω := by
  change runTilePrefixG T ((trialFam T R st0 m).pass T) st0 ((trialFam T R st0 m).mass T) σ A k ω = _
  rw [trialFam_pass, trialFam_mass]

/-- Good prefix of the first trial with the seed `ω`. -/
abbrev goodM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool)
    (A : ℝ) (k : ℕ) (ω : TileOmega P H T) : Prop :=
  prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 m σ A j ω) k

variable {T R st0 m σ A} {C_pre : ℝ} {k : ℕ} {ω : TileOmega P H T}

lemma goodM_run (hg : goodM T st0 m σ A k ω) :
    @GapAPassG.runTilePrefix (trialFam T R st0 m) P H s l T st0 σ A k ω =
      runTilePrefixK T (passSet T st0) st0 m σ A k ω := by
  rw [trialFam_run T R]
  exact runTilePrefixG_eq T st0 m σ A ω k hg.2

/-- **The link for one slot.** -/
theorem trial_link (hin : TrialIn T st0 m σ A C_pre) (hk : k < T.numSlots) (hg : goodM T st0 m σ A k ω) :
    (@slotSt (trialFam T R st0 m) P H s l T st0 σ A k ω).stopped = false ∧
      TilePrestateCondKI P H T ((trialFam T R st0 m).pass T) A C_pre (@slotSt (trialFam T R st0 m) P H s l T st0 σ A k ω) ∧
      @slotSt (trialFam T R st0 m) P H s l T st0 σ A k ω = runTileFreeM T st0 m σ A k ω := by
  have h1 := goodM_run (R := R) hg
  refine ⟨?_, ?_, ?_⟩
  · unfold slotSt; rw [h1]; exact hg.1
  · unfold slotSt; rw [h1, trialFam_pass]
    exact ⟨(hin.pre k hk ω hg).1, runTilePrefixK_active_sub_passSet T st0 m σ A ω k⟩
  · unfold slotSt; rw [h1]
    exact runTilePrefixK_eq_free T st0 m σ A ω hg.1

/-- The smallness conditions of a slot. -/
structure SlotSmall (T : TileConfig P H s l) (C_pre : ℝ) : Prop where
  sm : TileStepSmallParams P H T C_pre
  den : 2 * (P.C_A ^ 2 * (kerK P C_pre ^ 2 * T.t)) ≤ 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (hin : TrialIn T st0 m σ A C_pre) (hsm : SlotSmall T C_pre)
  (hk : k < T.numSlots) (hg : goodM T st0 m σ A k ω)
  {κ : ℂ →+* ℂ} (hκ : (∀ z, κ z = z) ∨ ∀ z, κ z = star z) {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ}
  (hU : Stack U b) {bit : Torus3D H.L → ι} (ix : Torus3D H.L → Fin (T.numSlots - k)) {n₀ : ℕ}
  (hbit : ∀ x, U (bit x) x ≠ 0) (hrow : ∀ i, (Finset.univ.filter fun z => U i z ≠ 0).card ≤ n₀)
  (hcol : ∀ z, (Finset.univ.filter fun i => U i z ≠ 0).card ≤ n₀)

include hin hsm hg hκ hbit hrow hcol

/-- **`Ok` for a slot of a first trial at a good prefix.** -/
theorem trial_slot_ok :
    let _ := trialFam T R st0 m
    (tileData T st0 σ A k hk ω κ U bit ix).Ok κ (P.C_A * dispC P C_pre * T.t ^ (-(1 / 2 : ℝ))) (okS T C_pre)
      (2 * P.C_A ^ 2) (n₀ * ballN T) (okE1 T C_pre) (okE2 T C_pre) := by
  intro F
  obtain ⟨h1, h2, -⟩ := trial_link (R := R) hin hk hg
  exact tile_ok (hk := hk) h1 h2 hsm.sm hsm.den hκ ix hbit hrow hcol

include hU

/-- (4.4) at a good prefix of a first trial. -/
theorem trial_slot_norm :
    let _ := trialFam T R st0 m
    ∀ x ∈ (tileData T st0 σ A k hk ω κ U bit ix).X, ∀ q : Bool × Rest T st0 σ A k hk ω,
      OpNormLe (tileRec κ U bit ix x q) (tileC P C_pre b T.B_cap n₀ ^ 15 * T.t ^ (Freedman.deltaPar / 5)) := by
  intro F x hx q
  obtain ⟨h1, h2, -⟩ := trial_link (R := R) hin hk hg
  exact tile_record_norm h1 h2 hsm.sm hsm.den hκ hU ix hbit hrow hcol hx q

/-- (4.9) at a good prefix of a first trial. -/
theorem trial_slot_sq (f : ι → ℂ) :
    let _ := trialFam T R st0 m
    ∑ x ∈ (tileData T st0 σ A k hk ω κ U bit ix).X, ∑ q, outW T st0 σ A k hk ω q *
      vecNormSq (tileRec κ U bit ix x q *ᵥ f) ≤
        tileC P C_pre b T.B_cap n₀ ^ 50 * T.t ^ (Freedman.deltaPar / 4) * vecNormSq f := by
  intro F
  obtain ⟨h1, h2, -⟩ := trial_link (R := R) hin hk hg
  exact tile_record_sq h1 h2 hsm.sm hsm.den hκ hU ix hbit hrow hcol f

/-- (4.9) for the adjoint. -/
theorem trial_slot_sq_adj (f : ι → ℂ) :
    let _ := trialFam T R st0 m
    ∑ x ∈ (tileData T st0 σ A k hk ω κ U bit ix).X, ∑ q, outW T st0 σ A k hk ω q *
      vecNormSq ((tileRec κ U bit ix x q)ᴴ *ᵥ f) ≤
        tileC P C_pre b T.B_cap n₀ ^ 50 * T.t ^ (Freedman.deltaPar / 4) * vecNormSq f := by
  intro F
  obtain ⟨h1, h2, -⟩ := trial_link (R := R) hin hk hg
  exact tile_record_sq_adj h1 h2 hsm.sm hsm.den hκ hU ix hbit hrow hcol f

/-- (4.10) at a good prefix of a first trial. -/
theorem trial_slot_mean :
    let _ := trialFam T R st0 m
    OpNormLe (∑ x ∈ (tileData T st0 σ A k hk ω κ U bit ix).X, ∑ q, (outW T st0 σ A k hk ω q : ℂ) • tileRec κ U bit ix x q)
      (tileC P C_pre b T.B_cap n₀ ^ 50 * T.t ^ Freedman.aStarPar) := by
  intro F
  obtain ⟨h1, h2, -⟩ := trial_link (R := R) hin hk hg
  exact tile_record_mean h1 h2 hsm.sm hsm.den hκ hU ix hbit hrow hcol

end Trial

open Classical in
lemma mem_violM_of_bad {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
    {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ} {σ : Torus3D H.L → Bool} {A : ℝ} {k : ℕ} {ω : TileOmega P H T}
    (hk : k ≤ T.numSlots) (h : ¬ goodM T st0 m σ A k ω) : ω ∈ violM T st0 m σ A :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, k, hk, h⟩

/-! ## Smallness -/

lemma kerK_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre : ℝ) : kerK P C_pre = kerK P₀ C_pre := by
  have h1 : P.C_r = P₀.C_r := congrArg Fld.C_r h
  have h2 : P.c_r = P₀.c_r := congrArg Fld.c_r h
  have h3 : P.C_A = P₀.C_A := congrArg Fld.C_A h
  have h4 : P.c_A = P₀.c_A := congrArg Fld.c_A h
  unfold kerK; rw [h1, h2, h3, h4]

/-- **The smallness conditions hold below one clock and one `λ`.** -/
theorem exists_slotSmall (P₀ : ScaleParams) (B_cap : ℕ) {C_pre : ℝ} (hC : 1 ≤ C_pre) :
    ∃ t₀ ℓ₀ : ℝ, 0 < t₀ ∧ 0 < ℓ₀ ∧ ∀ (P : ScaleParams), fld P = fld P₀ → ∀ {H : HorizonConfig P} {s l : ℕ}
      (T : TileConfig P H s l), T.B_cap ≤ B_cap → T.t ≤ t₀ → H.lam ≤ ℓ₀ → SlotSmall T C_pre := by
  obtain ⟨g0, g1, h⟩ := GapAPassG.exists_tileStepSmallParams_u B_cap C_pre 1 hC le_rfl
  obtain ⟨_, _, ⟨rfl, rfl⟩, p0, p1, -⟩ := h P₀
  set K := 2 * (P₀.C_A ^ 2 * kerK P₀ C_pre ^ 2) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (g0 (fld P₀)) K⁻¹, g1 (fld P₀), lt_min p0 (inv_pos.2 hK0), p1, ?_⟩
  intro P hP H s l T hB ht hl
  obtain ⟨_, _, ⟨rfl, rfl⟩, -, -, h2⟩ := h P
  let _ : PassFam := famOf (GapACond.feedOf T ∅ fun _ => 1) (H := H) ∅
  refine ⟨(h2 T hB (by rw [hP]; exact ht.trans (min_le_left _ _)) (by rw [hP]; exact hl)).1, ?_⟩
  have h3 : P.C_A = P₀.C_A := congrArg Fld.C_A hP
  rw [kerK_fld hP, h3]
  have h4 := mul_le_mul_of_nonneg_left (ht.trans (min_le_right _ _)) hK0.le
  rw [mul_inv_cancel₀ hK0.ne'] at h4
  have h5 := T.t_pos
  rw [hK] at h4
  nlinarith

lemma PreCaps.mono {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {C C' : ℝ}
    {st : TileExecState P H T} (h : PreCaps T C st) (h0 : 0 < C) (hC : C ≤ C') : PreCaps T C' st := by
  have h0' := h0.trans_le hC
  have hi : C'⁻¹ ≤ C⁻¹ := inv_anti₀ h0 hC
  have ht := T.t_pos
  refine ⟨h.inv, h.symm, h.mass_rem, h.mass, fun i hi' => hi.trans (h.r_im i hi'), fun i hi' => (h.r_norm i hi').trans hC,
    fun i hi' => hi.trans (h.A_lo i hi'), fun i hi' => (h.A_hi i hi').trans hC,
    fun i hi' j hj => (h.entry i hi' j hj).trans hC,
    fun i hi' => (h.lag i hi').trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.le _)),
    fun i hi' j hj => (h.decay i hi' j hj).trans ?_⟩
  refine mul_le_mul (div_le_div_of_nonneg_right hC ht.le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (div_pos h0' ht).le
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  refine mul_le_mul (div_le_div_of_nonneg_left ht.le h0 hC) (max_le_max le_rfl ?_) (le_max_left _ _) (div_pos ht h0).le
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.le _)) _

theorem CommittedCaps.mono {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s}
    {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {C C' : ℝ} (h : CommittedCaps sch ω d st0 C)
    (h0 : 0 < C) (hC : C ≤ C') : CommittedCaps sch ω d st0 C' :=
  ⟨fun j hj ha n hn => (h.first j hj ha n hn).mono h0 hC, fun j hj ha ω' hr n hn => (h.retry j hj ha ω' hr n hn).mono h0 hC⟩

/-! ## One tile of the finished run -/

section Sched

open Anderson3D.GapA.Sched Anderson3D.Multiscale

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

/-- **One tile of a sweep**, at position `j`, for the accumulators `acc` before it and the decisions `d`. `atom ω` is
the history cylinder of the sample before the tile and `fed ω` the set of sites whose flip the past has read. -/
structure TileLink (F : SeedFam P_priv I pSite) (A_pass C_pre : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
    (s : Fin H.m) (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT)
    (d : FullOmega H.L H.m PrivCoord PrivVal → ∀ k, TileDecision (sched F A_pass signOf s) k)
    (atom : FullOmega H.L H.m PrivCoord PrivVal → Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (fed : FullOmega H.L H.m PrivCoord PrivVal → Finset (Torus3D H.L)) : Prop where
  /-- the inputs of the first trial, at every sample; so `trial_link` holds for every seed and every fed set -/
  input : ∀ ω, TrialIn ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st (acc ω).mass
    (signOf (acc ω).st) A_pass C_pre
  small : SlotSmall ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) C_pre
  /-- off the bad event all prefixes are good -/
  good : ∀ ω, ω ∉ badAt F A_pass signOf s j hj acc →
    ∀ k ≤ ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]).numSlots,
      goodM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st (acc ω).mass
        (signOf (acc ω).st) A_pass k ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)
  /-- off the bad event the first trial is the committed one -/
  accept : ∀ ω, ω ∉ badAt F A_pass signOf s j hj acc → (d ω (sched F A_pass signOf s).order[j]).accept = true
  self : ∀ ω, ω ∈ atom ω
  /-- the cylinders are a partition, and the state before the tile is constant on each -/
  part : ∀ ω, ∀ ω' ∈ atom ω, atom ω' = atom ω ∧ acc ω' = acc ω
  /-- **the law given the past**: an event of the states of the trial has, on the cylinder of `ω`, the probability of the
  tile law with the fed sites `fed ω`, the law of the family `trialFam _ (fed ω) _ _` -/
  law : ∀ ω (ev : SweepAccM H.L (sched F A_pass signOf s).nT →
      Finset (TileOmega P H ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]))),
    GapACond.RunDet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (passSet ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st) (acc ω).st (acc ω).mass
      (signOf (acc ω).st) A_pass (ev (acc ω)) →
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (atom ω ∩ evAt F A_pass signOf s j hj acc ev) =
      (@GapACond.tileP (GapACond.feedOf ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (fed ω)
          (acc ω).mass) P H _ _ ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
        (ev (acc ω)) *
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (atom ω)

end Sched

section Run

open Set Filter Topology
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- The state of `Dens.run3` before position `j` is the one of the exact run. -/
theorem runAcc3_eq {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I} (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v)
    (hcuts : ∀ ω, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ)) (j : ℕ) :
    runAcc3 L h1 h2 h3 h4 h5 G n hn E j = runAcc (privFam z.I) (aPass3 k.Cin) stageSign (RL3 z T) z.P.u z.P.v (rst1 z)
      (rst2 z) (initStageState z.P z.H z.S0 E) E ⟨n, hn⟩ j := by
  funext ω
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE (hcuts ω)
  exact congrArg (fun x => prefixAccM (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩) ω
    (sweepDec ((RL3 z T).sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω n) E) x j)
    (Pin.exAt (s := ⟨n, hn⟩) V.buf.2.rest.2 hE (mem_execCuts_of_prev V.off))

variable {c : Consts4 ha hab hb}

/-- The inputs of a first trial along `Dens.run3`. -/
theorem run_trialIn (V : ViolRows c) (z : Hz c.k) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v) (ω : z.Om)
    (hc : E ∉ ((runOf (V.rows z) G ω (n + 1) hn).cuts : Set ℝ)) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length) :
    let acc := runAcc3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
      n hn E j ω
    TrialIn ((sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).cfg
      (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order[j]) acc.st acc.mass (stageSign acc.st)
      (aPass3 c.k.Cin) c.C_pre := by
  have W := run_stageView (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join
    (c.second z) G ω n hn hE hc
  exact V.first z ω ⟨n, hn⟩ _ _ W.buf E hE W.off j hj
    (soundBefore_rows (V.rows z).sound (V.rows z).retry ω ⟨n, hn⟩ _ _ W.buf E hE W.off j)

/-- **The link for one tile of `Dens.run3`.** One constant for all horizons, volumes, stages, tiles and samples. The
energy avoids the finite set `excE`. `hsm`: the smallness of the slots, supplied by `exists_slotRows`. -/
theorem run_tileLink (V : ViolRows c) (hsm : ∀ (z : Hz c.k) (s : Fin z.H.m) i, SlotSmall (z.I.cfg s i false) c.C_pre) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
      {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G₀ : DagRow z (stdT c.k c.D z) N n₀)
      (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (n : ℕ) (hn : n + 1 ≤ z.H.m),
      ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G →
      let acc := fun j => runAcc3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join
        (c.second z) G n hn E j
      let st := fun ω => (runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state
      (∀ j (hj : j < (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length),
        TileLink (privFam z.I) (aPass3 c.k.Cin) c.C_pre stageSign ⟨n, hn⟩ j hj (acc j)
          (fun ω => (Ex3 z (stdT c.k c.D z)).dec ω ⟨n, hn⟩ (st ω) E)
          (tileAtom (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩
            (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order[j] E)
          (runFed (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩ E j hj) ∧
        (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
          (badAt (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩ j hj (acc j)) ≤ C * (z.H.clock n) ^ (100 : ℝ)) ∧
      ∀ ω, CommittedCaps ((Ex3 z (stdT c.k c.D z)).sched ⟨n, hn⟩) ω ((Ex3 z (stdT c.k c.D z)).dec ω ⟨n, hn⟩ (st ω) E)
        (st ω E) C := by
  obtain ⟨C₁, h1, hbad⟩ := V.bad_prob_pow
  obtain ⟨C₂, h2, hcaps⟩ := V.r2
  refine ⟨max C₁ C₂, h1.trans (le_max_left _ _), ?_⟩
  intro z N n₀ G₀ G n hn E hE hoff acc st
  have hc := fun ω => excE_cuts V z G₀ G hoff ω (n + 1) hn
  have W := fun ω => run_stageView (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join
    (c.second z) G ω n hn hE (hc ω)
  have e := runAcc3_eq (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join
    (c.second z) G n hn hE hc
  have hD := schedRunLocOK (privFam z.I) (aPass3 c.k.Cin) c.k.B0 c.k.C₅ (c.loc z).ok z.S0
  have hS : ∀ ω, ∀ E ∈ Ioo z.P.u z.P.v, E ∉ bad3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z)
      (V.rows z).join (c.second z) G₀ ω → HasRec (initStageState z.P z.H z.S0 E)
        (fun x => ⟨eraseExact ((RL3 z (stdT c.k c.D z)).r0 E x), 1, false⟩) := fun ω E hE hn => (sched_start0 (privFam z.I) (aPass3 c.k.Cin) c.k.B0 c.k.C₅ (stdT c.k c.D z)
    z.S0 ω).1 E hE fun h => hn (init_sub_bad3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z)
      (V.rows z).join (c.second z) G₀ ω h)
  have hsnd := exSound3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G₀
  have hoff' := fun h => hoff (Finset.mem_union_left _ h)
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun ω => ?_⟩
  · refine ⟨fun ω => ?_, hsm z _ _, fun ω hω k hk => ?_, fun ω hω => ?_, fun ω => self_mem_histCyl ω _,
      fun ω ω' h => ?_, fun ω ev hev => ?_⟩
    · exact run_trialIn V z G n hn hE ω (hc ω) j hj
    · by_contra h
      exact runViol_subset_badAt _ _ _ _ _ _ G (V.entry z) V.hCin n hn hE (hc ω) j hj hω
        (mem_violM_of_bad hk h)
    · exact runAccept_of_not_badAt _ _ _ _ _ _ G n hn hE (hc ω) j hj hω
    · have q := tileAtom_part hD (fun _ _ => rfl) hS hE hoff' j hj ω ω' h
      change _ ∧ runAcc3 _ _ _ _ _ _ G n hn E j ω' = runAcc3 _ _ _ _ _ _ G n hn E j ω
      rw [e j]
      exact q
    · have e' : acc j = _ := e j
      rw [e'] at hev ⊢
      exact tileEv_eq hD (fun _ _ => rfl) hS hsnd hE hoff' j hj ω ev hev
  · exact (hbad z G₀ G n hn E hE hoff j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (z.H.clock_pos n).le _))
  · have q := (hcaps z _ (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
      ω n hn E hE (hc ω)).mono (zero_lt_one.trans_le h2) (le_max_right C₁ C₂)
    with_reducible exact q

/-- **Constants for which every tile of the finished run has the link, without further hypotheses.** `q₁`, `τ`, `ℓ`, `Ex` are
free further conditions, as in `exists_violRows`. -/
theorem exists_slotRows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {q₁ τ : ℝ} (hq₁ : q₁ < 1) (hτ : 0 < τ)
    (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (hℓ : ∀ q x y z w, 0 < ℓ q x y z w)
    (hEx : ∀ q x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex q x y z w t) :
    ∃ c : Consts4 ha hab hb, q₁ ≤ c.k.q ∧ c.k.Cin = 2 * stage0Csp ∧ c.C_pre = cPre4 a b 1 (2 * stage0Csp) ∧
      (∀ z : Hz c.k, z.H.lam ≤ ℓ c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ ∧ z.σ ≤ τ ∧
        ∀ s, Ex c.k.q c.k.C₀ c.k.Kr c.k.C_D c.k.Cθ (z.H.clock s)) ∧ ViolRows c ∧ FinR9 c.k ∧
      ∀ (z : Hz c.k) (s : Fin z.H.m) i, SlotSmall (z.I.cfg s i false) c.C_pre := by
  classical
  have hCp : 1 ≤ cPre4 a b 1 (2 * stage0Csp) :=
    (cPre3_ge_one ha hab hb zero_le_one (mul_nonneg zero_le_two stage0Csp_nn)).trans (cPre3_le_cPre4 ha hab hb _ _)
  have key : ∀ q : ℝ, ∃ t₀ ℓ₀ : ℝ, 0 < t₀ ∧ 0 < ℓ₀ ∧ ∀ (h1 : 3 / 4 < q) (h2 : q < 1) (P : ScaleParams),
      fld P = fld (bandRef ha hab hb q h1 h2 4096 (by norm_num)) → ∀ {H : HorizonConfig P} {s l : ℕ}
        (T : TileConfig P H s l), T.B_cap ≤ Freedman.BPar → T.t ≤ t₀ → H.lam ≤ ℓ₀ →
          SlotSmall T (cPre4 a b 1 (2 * stage0Csp)) := fun q => by
    by_cases h : 3 / 4 < q ∧ q < 1
    · obtain ⟨t₀, ℓ₀, p1, p2, p3⟩ := exists_slotSmall (bandRef ha hab hb q h.1 h.2 4096 (by norm_num)) Freedman.BPar hCp
      exact ⟨t₀, ℓ₀, p1, p2, fun _ _ => p3⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose t₀ ℓ₀ p1 p2 p3 using key
  obtain ⟨c, c1, c2, c3, c4, V, -, -, r9⟩ := exists_allRows ha hab hb hq₁ hτ (fun q x y z w => min (ℓ₀ q) (ℓ q x y z w))
    (fun q x y z w t => t ≤ t₀ q ∧ Ex q x y z w t) (fun q x y z w => lt_min (p2 q) (hℓ q x y z w))
    fun q x y z w => Filter.Eventually.and (Filter.mem_of_superset (Ioc_mem_nhdsGT (p1 q)) fun _ h => h.2)
      (hEx q x y z w)
  refine ⟨c, c1, c2, c3, fun z => ⟨(c4 z).1.trans (min_le_right _ _), (c4 z).2.1, fun s => ((c4 z).2.2 s).2⟩, V, r9,
    fun z s i => ?_⟩
  rw [c3]
  exact p3 c.k.q c.k.hq_lo c.k.hq_lt1 z.P rfl (z.I.cfg s i false) le_rfl ((c4 z).2.2 s).1
    ((c4 z).1.trans (min_le_left _ _))

end Run

end

end Anderson3D.AugSweep
