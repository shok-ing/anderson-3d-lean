import Anderson3D.GapALegalRowReal
import Anderson3D.GapALegalRowConst
import Anderson3D.GapAJoinMetric

/-!
# Part A, O3: the inputs of the row sweep for the concrete schedule

* `rowParOf`: the constants of `P` for the explicit row constants; `runFits_row`: they fit a tile.
* `siteOK_start`: coordinate caps at the start of a stage from `GapAPre.StageSites` and the stored
  precision.
* `metric_sweepRun`: the metric bound after the sweep, from `GapAJoin.MetricSweep`.
* `sched_runDisjoint`: tested regions of one colour are disjoint along the run.
* `exists_rowSmall`: `RowSmall` below one clock, uniformly in `σ`, `q`, the horizon and the stage.
* `runInputs_sched`: **`RunInputs` for the concrete schedule** below one clock, from the legal
  entering state, the coordinates at the start of the stage, `TileSound` at every position, the metric
  data and smallness of `λ`.
-/

namespace Anderson3D.GapALegal

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The clock of a stage as an element of `(0, 1]`. -/
def clkOf (H : HorizonConfig P) (s : ℕ) : Clk := ⟨H.clock s, H.clock_pos s, H.clock_le_one s⟩

/-- Row constants of the scale parameters, for the tile constant `CT`, a bound `CD` of the diagonal
change and the passive cap `Ap`. The metric constant is that of the prefixes of a sweep. -/
def rowParOf (P : ScaleParams) (CT CD Ap : ℝ) (hCT : 0 ≤ CT) (hCD : 0 ≤ CD) (hAp : 0 ≤ Ap) :
    RowPar where
  cr := P.c_r
  Cr := P.C_r
  cA := P.c_A
  CA := P.C_A
  Cmet := 2 * P.C_met
  CT := CT
  CD := CD
  Ap := Ap
  cr_pos := P.hcr_pos
  Cr_nn := (C_r_pos P).le
  cA_pos := P.hcA_pos
  CA_nn := (C_A_pos P).le
  Cmet_nn := mul_nonneg zero_le_two P.hCmet_pos.le
  CT_nn := hCT
  CD_nn := hCD
  Ap_nn := hAp

variable {CT CD Ap : ℝ} {hCT : 0 ≤ CT} {hCD : 0 ≤ CD} {hAp : 0 ≤ Ap} {CH Cin : ℝ} {hCH : 0 ≤ CH}
  {hCin : 0 ≤ Cin}

lemma row_c_le (s : ℕ) : (rowK (rowParOf P CT CD Ap hCT hCD hAp) (clkOf H s)).c ≤
    P.q * H.clock s * P.c_r := by
  change 3 / 4 * min P.c_r 12 * H.clock s ≤ _
  have h1 := min_le_left P.c_r 12
  have h2 : 0 < min P.c_r 12 := lt_min P.hcr_pos (by norm_num)
  have h3 : 3 / 4 * min P.c_r 12 ≤ P.q * P.c_r :=
    mul_le_mul P.hq_lo.le h1 h2.le P.hq0.le
  calc _ ≤ P.q * P.c_r * H.clock s := mul_le_mul_of_nonneg_right h3 (H.clock_pos s).le
    _ = _ := by ring

lemma row_CA : P.C_r ≤ P.C_r + P.C_r / P.c_A ∧ P.C_r / P.c_A ≤ P.C_r + P.C_r / P.c_A := by
  have h1 := (C_r_pos P).le
  have h2 := div_nonneg h1 P.hcA_pos.le
  constructor <;> linarith

/-- The explicit constants fit a tile. -/
lemma runFits_row {s l : ℕ} (T : TileConfig P H s l) (C0 : ℝ) (hlam : H.lam ≤ 1)
    (hhalf : 4 * H.lam * (P.C_r + 1) ≤ 1)
    (hD : 2 * H.lam + 2 * cShift P C0 * Real.sqrt (H.clock s) ≤ CD)
    (hS : RowSmall (rowParOf P CT CD Ap hCT hCD hAp) hCH hCin (clkOf H s)) :
    RunFits (rowK (rowParOf P CT CD Ap hCT hCD hAp) (clkOf H s))
      (rowR (rowParOf P CT CD Ap hCT hCD hAp) hCH hCin (clkOf H s)) T C0 where
  c_le := row_c_le s
  MA := le_rfl
  rho := row_CA.1
  rho' := row_CA.2
  BD := hD
  Ma := hlam
  Cr := by
    have := hS.e_le
    change P.C_r + rowE _ _ ≤ P.C_r + 1
    linarith
  half := hhalf
  m := min_le_left _ _

/-- **Coordinate caps at the start of a stage.** -/
theorem siteOK_start {s : ℕ} {R₀ η : ℝ} {st0 : GlobalStageState H.L} (hη : 0 ≤ η)
    (hlam : H.lam ≤ 1) (h : StageSites P H s R₀ η st0)
    (hprec : ∀ i ∈ st0.activeSet,
      ‖(st0.site i).rStored - (st0.site i).rExact‖ ≤ (H.clock s) ^ (5000 : ℕ))
    (hS : RowSmall (rowParOf P CT CD Ap hCT hCD hAp) hCH hCin (clkOf H s)) (i : Torus3D H.L) :
    SiteOK (rowK (rowParOf P CT CD Ap hCT hCD hAp) (clkOf H s))
      (rowR (rowParOf P CT CD Ap hCT hCD hAp) hCH hCin (clkOf H s)) (H.clock s) st0
      (fun _ => 1) i := by
  have hact : i ∈ st0.activeSet → (st0.site i).kind ≠ .terminal :=
    fun hi => (Finset.mem_filter.1 hi).2
  have ht := H.clock_pos s
  have hAeq : ∀ hi : i ∈ st0.activeSet, (ofAcc (H.clock s) st0 (fun _ => 1)).A i =
      siteAv (H.clock s) (st0.site i) 1 := fun hi => by
    unfold MassState.A siteAv
    change (if (st0.site i).kind = .coupled then Replay.A_coupled (st0.site i).a
      ((if i ∈ st0.activeSet then 1 else 0) * H.clock s) (st0.site i).rExact else _) = _
    rw [ite_eq_left hi]
    rfl
  have he0 : (0 : ℝ) ≤ H.clock s ^ (5000 : ℕ) := pow_nonneg ht.le _
  have he4 : 4 * H.clock s ^ (5000 : ℕ) ≤ rowE (rowParOf P CT CD Ap hCT hCD hAp) (H.clock s) :=
    hS.stored
  have he1 : rowE (rowParOf P CT CD Ap hCT hCD hAp) (H.clock s) ≤ 1 := hS.e_le
  refine ⟨fun _ => ⟨one_pos, le_rfl⟩, fun hk => ?_, fun hi => ?_, fun hi => ?_⟩
  · have hnt : (st0.site i).kind ≠ .terminal := by rw [hk]; decide
    have hi : i ∈ st0.activeSet := by simp [GlobalStageState.activeSet, hk]
    have h1 := h.site i hnt
    have hr : ‖(st0.site i).rExact‖ ≤ P.C_r := h1.r_hi.trans (by linarith)
    have h2 := hprec i hi
    refine ⟨?_, ?_, ?_, ?_, fun _ => ?_⟩
    · change |(st0.site i).a| ≤ 1
      refine le_trans ?_ hlam
      have h3 := h1.cons hk
      exact Real.abs_le_sqrt (by linarith)
    · change _ ≤ P.C_r + 1
      linarith
    · change _ ≤ P.C_r + 1
      have h3 := norm_sub_norm_le (st0.site i).rStored (st0.site i).rExact
      linarith
    · change _ ≤ rowE (rowParOf P CT CD Ap hCT hCD hAp) (H.clock s)
      linarith
    · change _ ≤ rowE (rowParOf P CT CD Ap hCT hCD hAp) (H.clock s) / 4
      linarith
  · rw [hAeq hi]
    change min P.c_A 1 ≤ _
    exact (min_le_left _ _).trans (le_trans (by linarith) (h.site i (hact hi)).A_lo)
  · have h1 := h.site i (hact hi)
    have hr : ‖(st0.site i).rExact‖ ≤ P.C_r := h1.r_hi.trans (by linarith)
    have hAl : P.c_A ≤ ‖siteAv (H.clock s) (st0.site i) 1‖ := le_trans (by linarith) h1.A_lo
    refine ⟨?_, ?_, ?_⟩
    · rw [hAeq hi]
      change _ ≤ P.C_A
      exact h1.A_hi.trans (by linarith)
    · change ‖(if (st0.site i).kind = .coupled then (st0.site i).rExact
        else (st0.site i).rExact / ((st0.site i).ℓ : ℂ))‖ ≤ P.C_r + P.C_r / P.c_A
      split_ifs with hk
      · exact hr.trans row_CA.1
      · unfold siteAv at hAl; rw [ite_eq_right hk] at hAl
        rw [norm_div]
        exact (div_le_div₀ (C_r_pos P).le hr P.hcA_pos hAl).trans row_CA.2
    · refine (row_c_le s).trans ?_
      have h2 : P.c_r ≤ (st0.site i).rExact.im := le_trans (by linarith) h1.r_lo
      have h3 : P.q * H.clock s ≤ 1 * H.clock s :=
        mul_le_mul_of_nonneg_right P.hq_lt1.le ht.le
      exact mul_le_mul h3 h2 P.hcr_pos.le (by linarith)

/-- A bound of the diagonal change of a tile, uniform in the clock and in `λ ≤ 1`. -/
def rowCD (P : ScaleParams) : ℝ := 2 + 2 * cShift P (P.C_A + 3)

lemma cShift_nn (P : ScaleParams) : 0 ≤ cShift P (P.C_A + 3) := by
  have := C_A_pos P; have := C_r_pos P
  unfold cShift cAux; linarith

lemma rowCD_nn (P : ScaleParams) : 0 ≤ rowCD P := by
  have := cShift_nn P; unfold rowCD; linarith

lemma rowCD_ge (H : HorizonConfig P) (s : ℕ) (hlam : H.lam ≤ 1) :
    2 * H.lam + 2 * cShift P (P.C_A + 3) * Real.sqrt (H.clock s) ≤ rowCD P := by
  have h1 : Real.sqrt (H.clock s) ≤ 1 := Real.sqrt_le_one.2 (H.clock_le_one s)
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (cShift_nn P))
  unfold rowCD; linarith

/-- The entering constant of the fourth sum. -/
lemma CH_nn : (0 : ℝ) ≤ 3 / 4 := by norm_num

/-- **`RowSmall` below one clock**: the threshold depends only on the constants `c_r`, `C_r`, `c_A`,
`C_A`, `C_met`, `C_sp`, the tile constant and `A_pass`, not on `σ`, `q`, the horizon or the stage. -/
theorem exists_rowSmall (P₀ : ScaleParams) (CT Ap : ℝ) (hCT : 0 ≤ CT) (hAp : 0 ≤ Ap)
    (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ)
      (hCsp : 0 ≤ P.C_sp), P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A →
        P.C_met = P₀.C_met → P.C_sp = P₀.C_sp → H.clock s ≤ t₀ →
        RowSmall (rowParOf P CT (rowCD P) Ap hCT (rowCD_nn P) hAp) CH_nn hCsp (clkOf H s) := by
  obtain ⟨t₀, h0, h1, h⟩ :=
    row_small (rowParOf P₀ CT (rowCD P₀) Ap hCT (rowCD_nn P₀) hAp) CH_nn hCsp₀
  refine ⟨t₀, h0, h1, fun P H s hCsp e1 e2 e3 e4 e5 e6 hs => ?_⟩
  have hp : rowParOf P CT (rowCD P) Ap hCT (rowCD_nn P) hAp =
      rowParOf P₀ CT (rowCD P₀) Ap hCT (rowCD_nn P₀) hAp := by
    have hD : rowCD P = rowCD P₀ := by unfold rowCD cShift cAux; rw [e2, e4]
    unfold rowParOf
    simp only [e1, e2, e3, e4, e5, hD]
  rw [hp]
  have key : ∀ (x : ℝ) (hx : 0 ≤ x), x = P₀.C_sp →
      RowSmall (rowParOf P₀ CT (rowCD P₀) Ap hCT (rowCD_nn P₀) hAp) CH_nn hx (clkOf H s) := by
    rintro x hx rfl
    exact h _ hs
  exact key _ hCsp e6

section Metric

variable {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
  {st0 : GlobalStageState H.L} {B N : ℕ}

/-- **The metric bound after the sweep**, with the constant of its prefixes. -/
theorem metric_sweepRun (h : MetricSweep sch ω d st0 B N) (hn : 0 < sch.order.length)
    (x y : Torus3D H.L) :
    (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - 2 * P.C_met * H.clock s ^ (-(103 / 100 : ℝ)) ≤
      ResetGeom.collapsedDist H.L (sweepRunM sch ω d st0).st.activeSetᶜ x y := by
  rw [← GlobalStageState.terminalSet_eq_compl_activeSet, ← prefixAccM_length sch ω d st0]
  have hj : sch.order.length - 1 < sch.order.length := by omega
  have e : sch.order.length = sch.order.length - 1 + 1 := by omega
  refine stageRooted_metric h.hs h.num h.overlap h.small h.cover
    (stageRooted_extend h.cap h.nodup h.alarm hj ?_) x y
  rw [show prefixAccM sch ω d st0 sch.order.length =
    prefixAccM sch ω d st0 (sch.order.length - 1 + 1) by rw [← e],
    prefixAccM_succ sch ω d st0 _ hj]
  obtain ⟨X, hX, hXv⟩ := Anderson3D.GapC.Geo.stepRoots_tileStepM sch ω
    (prefixAccM sch ω d st0 (sch.order.length - 1)) sch.order[sch.order.length - 1] (d _)
    (h.alarm _ hj)
  refine ⟨X, sparse_uniform (h.cap _) subset_rfl hX, fun v hv hv0 => ?_⟩
  obtain ⟨z, hz, hdz⟩ := hXv v hv hv0
  exact ⟨z, hz, hdz.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (h.cap _)))⟩

end Metric

/-- The side of the torus is large against the metric constant. -/
lemma side_large {s : ℕ} (hs : s ≤ H.m)
    (hS : RowSmall (rowParOf P CT CD Ap hCT hCD hAp) hCH hCin (clkOf H s)) :
    4 * (Nat.ceil (2 * (rowK (rowParOf P CT CD Ap hCT hCD hAp) (clkOf H s)).b) + 2) + 2 < H.L := by
  set b := (rowK (rowParOf P CT CD Ap hCT hCD hAp) (clkOf H s)).b with hb
  have hb0 : 0 ≤ b := mul_nonneg (RowPar.Cmet_nn _) (Real.rpow_nonneg (H.clock_pos s).le _)
  have h1 := Nat.ceil_lt_add_one (a := 2 * b) (by positivity)
  have h2 : 8 * b + 18 < H.clock s ^ (-20 : ℝ) := hS.side
  have h3 : H.clock s ^ (-20 : ℝ) ≤ H.L :=
    (Real.rpow_le_rpow_of_nonpos (H.clock_pos _) (sched_clock_anti H hs) (by norm_num)).trans
      H.hL_ge_tm20
  have h4 : ((4 * (Nat.ceil (2 * b) + 2) + 2 : ℕ) : ℝ) < H.L := by push_cast; linarith
  exact_mod_cast h4

section Concrete

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
  (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)

/-- **Tested regions of one colour are disjoint along the run.** -/
theorem sched_runDisjoint (ht : H.clock s.val ≤ schedTstar I.B) :
    ∀ j < (sched F A_pass signOf s).order.length, ∀ j' < (sched F A_pass signOf s).order.length,
      j ≠ j' → runCol (sched F A_pass signOf s) j = runCol (sched F A_pass signOf s) j' →
        Disjoint (runTest (sched F A_pass signOf s) d j) (runTest (sched F A_pass signOf s) d j') := by
  intro j hj j' hj' hne hc
  unfold runCol at hc
  rw [dite_eq_left hj, dite_eq_left hj'] at hc
  exact (sched_order_disjoint I s ht (runAux F A_pass signOf s d) hj hj' hne (Fin.ext hc)).mono
    (runTest_sub_ordTest F A_pass signOf s d j) (runTest_sub_ordTest F A_pass signOf s d j')

/-- A tile of the schedule fits the explicit constants. -/
theorem trialFits_sched {hC : 0 ≤ schedC I.B} {hA0 : 0 ≤ A_pass} {Rv η : ℝ} (hlam : H.lam ≤ 1)
    (hhalf : 4 * H.lam * (P.C_r + 1) ≤ 1)
    (hD : 2 * H.lam + 2 * cShift P (P.C_A + 3) * Real.sqrt (H.clock s.val) ≤ CD)
    (hS : RowSmall (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) hCH hCin (clkOf H s.val))
    (k : Fin (I.grid s).nT) (aux : Bool)
    (hT : TileSmall (I.cfg s k aux) A_pass (P.C_A + 3)) (hc1 : ConvSmall (I.cfg s k aux) Rv η)
    (hc2 : ConvSmall (I.cfg s k aux) Rv (2 * η)) :
    TrialFits (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) hCH hCin (clkOf H s.val))
      (I.cfg s k aux) A_pass Rv η where
  test := I.K0_sub_test s k aux
  card := (I.cfg s k aux).hK0_card
  diam := fun a ha b hb => by
    have h1 := I.K0_diam s k aux a ha b hb
    have h2 : dR a b ≤ 3 * (ResetGeom.torusLinfDist H.L a b : ℝ) := by
      unfold dR; exact_mod_cast torusL1Dist_le_three_mul_linf H.L a b
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  small := hT
  fits := runFits_row _ _ hlam hhalf hD hS
  conv := hc1
  conv2 := hc2

/-- **`RunInputs` for the concrete schedule.** Everything about the state is a fact at the start of
the stage; the trials enter only through `TileSound`. -/
theorem runInputs_sched {hC : 0 ≤ schedC I.B} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp}
    {R₀ Rv η : ℝ} {B N : ℕ} {τ τ' hz : Torus3D H.L → Bool} {ηs : Torus3D H.L → Bool}
    (hS : RowSmall (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
    (ht : H.clock s.val ≤ schedTstar I.B) (hA : 1 ≤ A_pass)
    (hAg : (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass)
    (hAw : (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass)
    (hlam : H.lam ≤ 1) (hhalf : 4 * H.lam * (P.C_r + 1) ≤ 1)
    (hD : 2 * H.lam + 2 * cShift P (P.C_A + 3) * Real.sqrt (H.clock s.val) ≤ CD)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv)
    (hsm : ∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
      ConvSmall (I.cfg s k aux) Rv (2 * η))
    (hleg : LegalStageBoundary P H ηs st0) (hst : st0.stage = s.val)
    (h0 : StageSites P H s.val R₀ η st0)
    (hT : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hCm : TrialsCommitted (sched F A_pass signOf s) ω d st0)
    (hSound : ∀ j (hj : j < (sched F A_pass signOf s).order.length),
      GapLoc.TileSound (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j] (d (sched F A_pass signOf s).order[j]))
    (hM : MetricSweep (sched F A_pass signOf s) ω d st0 B N) :
    RunInputs (sched F A_pass signOf s) ω d st0
      (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      4096 (rowRd (H.clock s.val)) (3 / 4 * H.clock s.val ^ (1 + Freedman.deltaPar)) P.C_sp := by
  have hV := sched_valid F A_pass signOf s
  have hst_t : st0.t = H.clock s.val := by rw [hleg.t_eq, hst]
  have hclose := rowR_close _ CH_nn hCsp (clkOf H s.val) hS.η
  have hL := side_large s.isLt.le hS
  have hAp : max (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val)).g
      ((rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val)).W₀ /
        (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val)).m) ≤
        (sched F A_pass signOf s).A_pass := max_le (hS.green.trans hAg) (hS.pass.trans hAw)
  have hfit : ∀ k aux, TrialFits (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0)
      (clkOf H s.val)) (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp
      (clkOf H s.val)) (I.cfg s k aux) A_pass Rv η := fun k aux =>
    trialFits_sched A_pass s hlam hhalf hD hS k aux (hsm k aux).1 (hsm k aux).2.1 (hsm k aux).2.2
  have hpos : 0 < (sched F A_pass signOf s).order.length := by
    obtain ⟨k, -⟩ := hV.slots_cover 0
    exact List.length_pos_of_mem (hV.order_mem k)
  exact
    { clock := rfl
      hL := hL
      st_t := hst_t
      site := siteOK_start hcs.eta hlam h0 (fun i hi => by
        rw [← hst_t]; exact hleg.stored_prec i hi) hS
      reset := hleg.exact_reset
      fourth := fun i => by rw [← hst_t]; exact hleg.fourth_cap i
      spatial := hleg.spatial_decay
      data := fun j hj hE => stepData_of_sound (by omega) hV hT hCm hA hAp hcs hrm h0
        (fun k => hfit k false) (fun k => hfit k true) j hj (hSound j hj) hE
      overlap := sched_runOverlap F A_pass signOf s d ht
      sep := sched_runSep F A_pass signOf s ω d st0
      metric := metric_sweepRun hM hpos
      hAout := le_rfl
      hg := le_rfl
      lag_small := hclose.1
      fourth_small := hclose.2.1
      pair_small := hclose.2.2 }

end Concrete

end

end Anderson3D.GapALegal
