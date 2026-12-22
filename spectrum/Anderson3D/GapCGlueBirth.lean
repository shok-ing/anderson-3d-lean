import Anderson3D.GapASchedRun
import Anderson3D.GapCGeoBirth
import Anderson3D.GapCGeoMass
import Anderson3D.GapCGlueBig
import Anderson3D.GapCGlueSweep

/-!
# Part C glue: guard provenance of the run's sweep (birth form)

For the concrete schedule `runSched` and sound decisions, the sweep of the run satisfies
`RunSweepBirthProvenance` with guard radius `60 B t^-u`, leaf radius `t^-(8+ν)` and component radius
`⌊t^-8⌋`. The large component of a birth is proved from the failure rule (all active sites of the
tested region become pending) and the collapsed metric of the legal output.

Inputs that remain: the run's sweep output has the pending and terminal sets of the execution
(`RunSweepSets`), soundness of the decisions at every prefix, the charge of numerical failures to
`ordNumFail`, `BPar ≤ B` (one cap is used for the trials and the count alarm),
`6 (B + 1) ≤ C_chi`, and a clock threshold depending on `q`, `C_met`, `B` only.
-/

namespace Anderson3D.GapCGlue

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapC Anderson3D.GapC.Geo
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Clock arithmetic -/

lemma clock_step_le (H : HorizonConfig P) (s : ℕ) : H.clock (s + 1) ≤ H.clock s := by
  rw [H.clock_succ]; exact mul_le_of_le_one_left (H.clock_pos s).le P.hq_lt1.le

/-- Negative powers grow with the stage. -/
lemma clock_rpow_step (H : HorizonConfig P) (s : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (H.clock s) ^ (-a) ≤ (H.clock (s + 1)) ^ (-a) :=
  Real.rpow_le_rpow_of_nonpos (H.clock_pos _) (clock_step_le H s) (by linarith)

lemma gRad_sched_le {J : RepairedStageReplayInputs P H} {I : SchedInp P H}
    (F : SeedFam J.P_priv I J.privSite) (A_pass : ℝ)
    (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m) :
    ((3 * gRad (runSched F A_pass signOf s) : ℕ) : ℝ) ≤
      60 * (I.B : ℝ) * (H.clock (s.val + 1)) ^ (-Freedman.uPar) := by
  have h1 : gRad (runSched F A_pass signOf s) ≤
      10 * I.B * Nat.ceil ((H.clock s.val) ^ (-Freedman.uPar)) :=
    Finset.sup_le fun _ _ => le_rfl
  have h2 := ceil_rpow_le H s.val uPar_bounds.1
  have h3 := clock_rpow_step H s.val uPar_bounds.1
  have h4 : ((3 * gRad (runSched F A_pass signOf s) : ℕ) : ℝ) ≤
      3 * (10 * (I.B : ℝ) * (Nat.ceil ((H.clock s.val) ^ (-Freedman.uPar)) : ℝ)) := by
    exact_mod_cast Nat.mul_le_mul_left 3 h1
  have hB : (0 : ℝ) ≤ I.B := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
    (show (0 : ℝ) ≤ 30 * I.B by positivity)
  linarith

/-- Diameter of the tested region. -/
lemma Qtest_diam (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    {p w : Torus3D H.L} (hp : p ∈ (I.cfg s k aux).Q_test) (hw : w ∈ (I.cfg s k aux).Q_test) :
    (ResetGeom.torusL1Dist H.L p w : ℝ) ≤
      (12 * (I.B : ℝ) + 36) * (H.clock (s.val + 1)) ^ (-6 : ℝ) := by
  have h1 : ResetGeom.torusLinfDist H.L p w ≤ 2 * side H s.val + 2 * testR H s.val I.B :=
    (I.grid s).enl_diam hp hw
  have h2 : (ResetGeom.torusL1Dist H.L p w : ℝ) ≤
      3 * (2 * side H s.val + 2 * testR H s.val I.B) := by
    exact_mod_cast (torusL1Dist_le_three_mul_linf H.L p w).trans (Nat.mul_le_mul_left 3 h1)
  have h3 := side_le H s.val
  have h4 := (testR_le H s.val I.B).trans (mul_le_mul_of_nonneg_left
    (clock_rpow_le H s.val (show (5 : ℝ) ≤ 6 by norm_num)) (by positivity))
  have h5 := clock_rpow_step H s.val (show (0 : ℝ) ≤ 6 by norm_num)
  have hB : (0 : ℝ) ≤ I.B := Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 12 * I.B + 36 by positivity)
  linarith

/-- Clock threshold of the birth provenance; it depends on `q`, `C_met` and `B` only. -/
def birthClock (q C_met : ℝ) (B : ℕ) : ℝ :=
  min (1 / (72 * (B : ℝ) + 36)) (q ^ 5 / (4 * (1 + C_met)))

lemma birthClock_pos {q C_met : ℝ} (hq : 0 < q) (hC : 0 < C_met) (B : ℕ) :
    0 < birthClock q C_met B :=
  lt_min (by positivity) (by positivity)

/-- A site near the tested region is within `⌊t^-8⌋` of all of it. -/
lemma near_region (I : SchedInp P H) (hsmall : H.clock 0 ≤ birthClock P.q P.C_met I.B)
    (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) {r : ℕ}
    (hr : (r : ℝ) ≤ 60 * (I.B : ℝ) * (H.clock (s.val + 1)) ^ (-Freedman.uPar))
    {y p w : Torus3D H.L} (hp : p ∈ (I.cfg s k aux).Q_test)
    (hyp : ResetGeom.torusL1Dist H.L y p ≤ r) (hw : w ∈ (I.cfg s k aux).Q_test) :
    (ResetGeom.torusL1Dist H.L y w : ℝ) ≤ (H.clock (s.val + 1)) ^ (-(8 : ℝ)) := by
  have hB : (0 : ℝ) ≤ I.B := Nat.cast_nonneg _
  have h1 : (ResetGeom.torusL1Dist H.L y w : ℝ) ≤
      ResetGeom.torusL1Dist H.L y p + ResetGeom.torusL1Dist H.L p w := by
    exact_mod_cast ResetGeom.torusL1Dist_triangle H.L y p w
  have h2 := Qtest_diam I s k aux hp hw
  have h3 : (ResetGeom.torusL1Dist H.L y p : ℝ) ≤ r := by exact_mod_cast hyp
  have h4 : (H.clock (s.val + 1)) ^ (-Freedman.uPar) ≤ (H.clock (s.val + 1)) ^ (-(6 : ℝ)) :=
    clock_rpow_neg_mono H (by unfold Freedman.uPar; norm_num) _
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 60 * I.B by positivity)
  have h6 : (72 * (I.B : ℝ) + 36) * H.clock 0 ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 72 * I.B + 36)).1 (hsmall.trans (min_le_left _ _))
    linarith
  have h7 := const_mul_clock_rpow_neg_le H (x := 6) (y := 8) (by positivity) (by norm_num) h6
    (s.val + 1)
  linarith

/-- The tested region of a tile holds a segment of `⌈t^-5⌉` steps. -/
lemma region_segment (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    (hL : 2 * buf5 H s.val ≤ H.L) :
    ∃ x, ∀ i < buf5 H s.val, lineSite x i ∈ (I.cfg s k aux).Q_test := by
  obtain ⟨x, hx⟩ := (I.grid s).tile_nonempty k
  refine ⟨x, fun i hi => mem_enl.2 ⟨x, hx, ?_⟩⟩
  rw [torusLinfDist_line x (by omega)]
  unfold testR
  omega

lemma buf5_le_L (H : HorizonConfig P) {s : ℕ} (hs : s ≤ H.m) (h4 : 4 * H.clock 0 ≤ 1) :
    2 * buf5 H s ≤ H.L := by
  have h1 : (buf5 H s : ℝ) ≤ 2 * (H.clock s) ^ (-5 : ℝ) := ceil_rpow_le H s (by norm_num)
  have h2 := const_mul_clock_rpow_neg_le H (A := 4) (x := 5) (y := 20) (by norm_num) (by norm_num)
    h4 s
  have h3 : (H.clock s) ^ (-(20 : ℝ)) ≤ (H.clock H.m) ^ (-(20 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (H.clock_pos _) (sched_clock_anti H hs) (by norm_num)
  have h5 : ((2 * buf5 H s : ℕ) : ℝ) ≤ (H.L : ℝ) := by
    push_cast
    have := H.hL_ge_tm20
    change (H.clock H.m) ^ (-20 : ℝ) ≤ _ at this
    linarith
  exact_mod_cast h5

/-- The segment beats the size of a small component. -/
lemma segment_large (H : HorizonConfig P)
    (hsmall : H.clock 0 ≤ P.q ^ 5 / (4 * (1 + P.C_met))) (s : ℕ) :
    Real.exp (Freedman.nuPar * H.zClock (s + 1)) <
      (buf5 H s : ℝ) / 2 - P.C_met * (H.clock (s + 1)) ^ (-(103 / 100 : ℝ)) := by
  have hC := P.hCmet_pos
  have hq := P.hq0
  have ht := H.clock_pos (s + 1)
  have ht0 := H.clock_pos s
  rw [GapC.exp_mul_zClock P H]
  have h1 : (H.clock (s + 1)) ^ (-Freedman.nuPar) ≤ (H.clock (s + 1)) ^ (-(2 : ℝ)) :=
    clock_rpow_neg_mono H (by unfold Freedman.nuPar; norm_num) _
  have h2 : (H.clock (s + 1)) ^ (-(103 / 100 : ℝ)) ≤ (H.clock (s + 1)) ^ (-(2 : ℝ)) :=
    clock_rpow_neg_mono H (by norm_num) _
  have h3 := le_buf5 H s
  have h4 : (H.clock s) ^ (-5 : ℝ) = P.q ^ 5 * (H.clock (s + 1)) ^ (-(5 : ℝ)) := by
    rw [H.clock_succ, Real.mul_rpow hq.le ht0.le, ← mul_assoc, ← Real.rpow_natCast P.q 5,
      ← Real.rpow_add hq]
    norm_num
  have h6 : 4 * (1 + P.C_met) / P.q ^ 5 * H.clock 0 ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + P.C_met))).1 hsmall
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  have h7 := const_mul_clock_rpow_neg_le H (x := 2) (y := 5) (by positivity) (by norm_num) h6 (s + 1)
  have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ P.q ^ 5 by positivity)
  have h9 : P.q ^ 5 * (4 * (1 + P.C_met) / P.q ^ 5 * (H.clock (s + 1)) ^ (-(2 : ℝ))) =
      4 * (1 + P.C_met) * (H.clock (s + 1)) ^ (-(2 : ℝ)) := by
    field_simp
  rw [h9, ← h4] at h8
  have h10 := mul_le_mul_of_nonneg_left h2 hC.le
  have h11 : 0 < (H.clock (s + 1)) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos ht _
  have h12 := mul_pos hC h11
  linarith

/-- The alarm radius is covered by the ball of the count alarm event. -/
lemma alarmRad_le (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) {C : ℝ}
    (hC : 6 * ((I.B : ℝ) + 1) ≤ C) :
    3 * alarmRad (I.cfg s k aux) ≤ Nat.ceil (C * (H.clock (s.val + 1)) ^ (-Freedman.chiPar)) := by
  have hB : (100 : ℝ) ≤ I.B := by exact_mod_cast I.hB
  have hchi : 0 ≤ Freedman.chiPar := by unfold Freedman.chiPar; norm_num
  have h1 := one_le_clock_rpow H s.val hchi
  have h2 := clock_rpow_step H s.val hchi
  have h3 : (Nat.ceil (10 * (H.clock s.val) ^ (-Freedman.chiPar)) : ℝ) ≤
      11 * (H.clock s.val) ^ (-Freedman.chiPar) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 10 * (H.clock s.val) ^ (-Freedman.chiPar) by linarith)
    linarith
  have h4 : ((((I.B + 1) * Nat.ceil ((H.clock s.val) ^ (-Freedman.uPar)) : ℕ)) : ℝ) ≤
      2 * ((I.B : ℝ) + 1) * (H.clock s.val) ^ (-Freedman.chiPar) := by
    have h5 := (ceil_rpow_le H s.val uPar_bounds.1).trans (mul_le_mul_of_nonneg_left
      (clock_rpow_le H s.val (show Freedman.uPar ≤ Freedman.chiPar by
        unfold Freedman.uPar Freedman.chiPar; norm_num)) (by norm_num))
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ (I.B : ℝ) + 1 by linarith)
    push_cast
    linarith
  have h7 : (alarmRad (I.cfg s k aux) : ℝ) ≤
      2 * ((I.B : ℝ) + 1) * (H.clock s.val) ^ (-Freedman.chiPar) := by
    change ((max (Nat.ceil (10 * (H.clock s.val) ^ (-Freedman.chiPar)))
      ((I.B + 1) * Nat.ceil ((H.clock s.val) ^ (-Freedman.uPar))) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    refine max_le (h3.trans ?_) h4
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h8 : ((3 * alarmRad (I.cfg s k aux) : ℕ) : ℝ) ≤
      C * (H.clock (s.val + 1)) ^ (-Freedman.chiPar) := by
    push_cast
    have h9 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 6 * ((I.B : ℝ) + 1) by linarith)
    have h10 := mul_le_mul_of_nonneg_right hC (show 0 ≤ (H.clock (s.val + 1)) ^
      (-Freedman.chiPar) by linarith)
    linarith
  exact_mod_cast h8.trans (Nat.le_ceil _)

/-! ## 2. The run -/

variable {S0 : Stage0StartData P H} {J : RepairedStageReplayInputs P H}

/-- The run's sweep output has the terminal and pending sets of `out`. -/
def RunSweepSets (S0 : Stage0StartData P H)
    (out : FullOmega H.L H.m J.PrivCoord J.PrivVal → Fin H.m → (ℝ → GlobalStageState H.L) → ℝ →
      GlobalStageState H.L) : Prop :=
  RunSweepTerminals S0 out ∧
  ∀ (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ),
    E ∈ Set.Ioo P.u P.v → E ∉ ((runSweepOut P H S0 J ω k hk).stageCuts : Set ℝ) →
    ((runSweepOut P H S0 J ω k hk).nextState E).pendingSet =
      (out ω ⟨k, Nat.lt_of_succ_le hk⟩
        (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E).pendingSet

variable {I : SchedInp P H} (F : SeedFam J.P_priv I J.privSite) (A_pass : ℝ)
  (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (dec : FullOmega H.L H.m J.PrivCoord J.PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) →
    ℝ → ∀ k, TileDecision (runSched F A_pass signOf s) k)

/-- Soundness of the run's decisions at every prefix, off the cuts of the sweep. -/
def RunSound (S0 : Stage0StartData P H) : Prop :=
  ∀ (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ),
    E ∈ Set.Ioo P.u P.v → E ∉ ((runSweepOut P H S0 J ω k hk).stageCuts : Set ℝ) →
    SoundPrefixes (runSched F A_pass signOf ⟨k, Nat.lt_of_succ_le hk⟩) ω
      (dec ω ⟨k, Nat.lt_of_succ_le hk⟩ (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E)
      ((repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E)

/-- **Named input**: on the run, a numerical failure of a first trial is charged to `ordNumFail` at
a site of the tested region of the tile. -/
def RunNumFailCharged (S0 : Stage0StartData P H) : Prop :=
  ∀ (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ),
    E ∈ Set.Ioo P.u P.v → E ∉ ((runSweepOut P H S0 J ω k hk).stageCuts : Set ℝ) →
    NumFailCharged (runSched F A_pass signOf ⟨k, Nat.lt_of_succ_le hk⟩) ω
      (dec ω ⟨k, Nat.lt_of_succ_le hk⟩ (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E)
      ((repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E)
      fun c => ω ∈ J.sw.ordNumFail ⟨k, Nat.lt_of_succ_le hk⟩ c

/-- **Guard provenance of the run's sweep, birth form (P1).** -/
theorem runSweepBirthProvenance_of_exec
    (hrun : RunSweepSets (J := J) S0 fun ω s st E =>
      sweepEndM (runSched F A_pass signOf s) ω (dec ω s st E) (st E))
    (hsound : RunSound F A_pass signOf dec S0) (hnum : RunNumFailCharged F A_pass signOf dec S0)
    (hBR : Freedman.BPar ≤ I.B) (hCchi : 6 * ((I.B : ℝ) + 1) ≤ J.sw.C_chi)
    (hsmall : H.clock 0 ≤ birthClock P.q P.C_met I.B) :
    RunSweepBirthProvenance P H S0 J (geoGuard H (60 * (I.B : ℝ))) (geoRf H) (geoRc H) := by
  intro ω k hk E y hE hnc hy
  have hyp := hy
  rw [hrun.2 ω k hk E hE hnc] at hy
  have hg := gRad_sched_le F A_pass signOf ⟨k, Nat.lt_of_succ_le hk⟩
  rcases sweep_births _ ω _ _ hy with ⟨y', hy', hd⟩ | ⟨i, hi, p, hp, hd⟩
  · exact Or.inl ⟨y', hy', le_trans (by exact_mod_cast hd) hg⟩
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · obtain ⟨c, hc, hleaf⟩ := failed_leaf _ ω _ _ (hsound ω k hk E hE hnc) (hnum ω k hk E hE hnc)
      (f := fullOmegaFlips ω) (fun k' => fullEmb_readsTrueFlips _ ω)
      (fun k' => alarmRad_le I ⟨k, Nat.lt_of_succ_le hk⟩ k' false hCchi)
      (fun _ => hBR) hi
    refine ⟨c, (near_region I hsmall ⟨k, Nat.lt_of_succ_le hk⟩ i false hg hp hd hc).trans ?_, ?_⟩
    · exact clock_rpow_neg_mono H (by unfold Freedman.nuPar; norm_num) _
    · exact hleaf.elim Or.inl fun h => Or.inr (Or.inr h)
  · have hB : (100 : ℝ) ≤ I.B := by exact_mod_cast I.hB
    have h4 : 4 * H.clock 0 ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 72 * I.B + 36)).1
        (hsmall.trans (min_le_left _ _))
      have := H.clock_pos 0
      nlinarith
    have hL := buf5_le_L H (Nat.le_of_succ_le hk) h4
    obtain ⟨x, hx⟩ := region_segment I ⟨k, Nat.lt_of_succ_le hk⟩ i false hL
    obtain ⟨hst, hleg⟩ := (runSweepOut P H S0 J ω k hk).legal_next E hE hnc
    have ht : ((runSweepOut P H S0 J ω k hk).nextState E).t = H.clock (k + 1) := by
      rw [hleg.t_eq, hst]
    have hmet := hleg.collapsed_metric
    rw [ht] at hmet
    have hact : ((runSweepOut P H S0 J ω k hk).nextState E).activeSet =
        (sweepEndM (runSched F A_pass signOf ⟨k, Nat.lt_of_succ_le hk⟩) ω
          (dec ω ⟨k, Nat.lt_of_succ_le hk⟩
            (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E)
          ((repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E)).activeSet := by
      have h := hrun.1 ω k hk E hE hnc
      rw [GlobalStageState.terminalSet_eq_compl_activeSet,
        GlobalStageState.terminalSet_eq_compl_activeSet] at h
      exact compl_injective h
    refine (segment_large H (hsmall.trans (min_le_right _ _)) k).trans_le
      (pendComp_large (by have := H.hL_ge8; omega) _
        (I.cfg ⟨k, Nat.lt_of_succ_le hk⟩ i false).Q_test _ hmet (fun v hv ha => ?_) x _ hL hx hyp
        fun w hw => Nat.le_floor ?_)
    · rw [hact] at ha
      rw [hrun.2 ω k hk E hE hnc]
      exact failed_region_pending _ ω _ _ hi hv ha
    · exact near_region I hsmall ⟨k, Nat.lt_of_succ_le hk⟩ i false hg hp hd hw

/-- **The run is rooted**, for the concrete schedule and sound decisions. -/
theorem runRooted_of_exec (ht : ∀ s : Fin H.m, H.clock s.val ≤ schedTstar I.B)
    (hrun : RunSweepSets (J := J) S0 fun ω s st E =>
      sweepEndM (runSched F A_pass signOf s) ω (dec ω s st E) (st E))
    (hsound : RunSound F A_pass signOf dec S0) : RunRooted P H S0 J I.B 4096 :=
  runRooted_of_execM (runSched_geom F A_pass signOf ht) (runSched_seed F A_pass signOf) dec hrun.1
    fun ω k hk E hE hnc => alarmSound_of_sound _ ω _ _ (hsound ω k hk E hE hnc)

end

end Anderson3D.GapCGlue
