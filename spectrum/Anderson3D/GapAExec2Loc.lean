import Anderson3D.GapAExec2StoredRun
import Anderson3D.GapCGlueOrd
import Anderson3D.GapLocClear

/-!
# Part A: the data of the stored run for the concrete schedule

* `schedLoc`: sign rule `0 < a`, anchor `chargeSite`, box `schedBox` = `L∞` enlargement of the slots by
  `boxR`; the cuts `tsub` of a tile are a parameter.  `schedLocOK`: `SweepLocOK` if `tsub` reads the box
  only.  `anchor_mem_tile`, `schedBox_margin`, `schedBox_margin_Q0`, `schedBox_reach`: position of the
  anchor, margin `t^-6` around the tested region and around `Q_0`, range `O(t^-6)`.
  `schedBox_disjoint`: boxes of one colour are disjoint.
* `schedRunLoc`, `schedRunLocOK`: all stages, with the clearing data `clearLoc` and the two stored
  resets as parameters, started from the stage-zero family.
* `recQ_start`: the initial clause `RecQ 0` from the regularity of the initial family.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.Multiscale Anderson3D.GapA.Sched Anderson3D.GapCGlue Anderson3D.GapLoc
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}

/-! ## 1. The sweep -/

/-- **Box radius** `10 (B + 1) R_0` + tested radius + two sides of a tile, of order `t^-6`.  The outer
box `Q_0` has radius `testR + side`, so the box contains the `t^-6` neighbourhood of `Q_0`. -/
def boxR (H : HorizonConfig P) (s B : ℕ) : ℕ := testR H s B + (10 * cascR H s B + 2 * side H s)

/-- Size of the box radius together with two sides. -/
lemma two_side_add_boxR_le (H : HorizonConfig P) (s B : ℕ) :
    ((2 * side H s + boxR H s B : ℕ) : ℝ) ≤ (22 * (B : ℝ) + 50) * (H.clock s) ^ (-6 : ℝ) := by
  have h1 : 2 * side H s + boxR H s B ≤ 4 * side H s + 11 * cascR H s B + buf5 H s := by
    unfold boxR testR; omega
  have h2 : ((2 * side H s + boxR H s B : ℕ) : ℝ) ≤ 4 * side H s + 11 * cascR H s B + buf5 H s := by
    exact_mod_cast h1
  have h3 := side_le H s
  have h4 : (buf5 H s : ℝ) ≤ 2 * (H.clock s) ^ (-6 : ℝ) :=
    (ceil_rpow_le H s (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (clock_rpow_le H s (by norm_num)) (by norm_num))
  have h5 : (cascR H s B : ℝ) ≤ ((B : ℝ) + 1) * (2 * (H.clock s) ^ (-6 : ℝ)) := by
    unfold cascR; push_cast
    refine mul_le_mul_of_nonneg_left ((ceil_rpow_le H s uPar_bounds.1).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (clock_rpow_le H s (uPar_bounds.2.trans (by norm_num)))
      (by norm_num)
  have h6 : 0 ≤ (H.clock s) ^ (-6 : ℝ) := Real.rpow_nonneg (H.clock_pos s).le _
  linarith

lemma boxR_guard (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) :
    10 * (I.cfg s k aux).B_cap * (I.cfg s k aux).R0 ≤ boxR H s.val I.B := by
  have h1 : 10 * (I.cfg s k aux).B_cap * (I.cfg s k aux).R0 ≤
      10 * (((I.cfg s k aux).B_cap + 1) * (I.cfg s k aux).R0) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [I.cfg_casc] at h1
  unfold boxR; omega

/-- Box of tile `k`: the slots enlarged by `boxR`. -/
def schedBox (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) : Finset (Torus3D H.L) :=
  I.nbhd s k (boxR H s.val I.B)

/-- The anchor of a tile is one of its slots. -/
lemma anchor_mem_tile (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool) :
    chargeSite I s k ∈ (I.cfg s k aux).Q_tile := by
  rw [I.cfg_Qtile]; exact chargeSite_mem I s k

/-- **Margin of the box**: a site outside is at distance `≥ t^-6` from the tested region (which
contains `K_0`). -/
theorem schedBox_margin (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    {y z : Torus3D H.L} (hy : y ∉ schedBox I s k) (hz : z ∈ (I.cfg s k aux).Q_test) :
    (H.clock s.val) ^ (-6 : ℝ) ≤ (ResetGeom.torusL1Dist H.L y z : ℝ) := by
  have h1 : 10 * cascR H s.val I.B + 2 * side H s.val < ResetGeom.torusLinfDist H.L y z :=
    lt_linf_of_notMem_enl hy hz
  have h2 := torusLinfDist_le_torusL1Dist H.L y z
  exact (le_side H s.val).trans (by exact_mod_cast (by omega : side H s.val ≤ ResetGeom.torusL1Dist H.L y z))

/-- **Margin of the box beyond `Q_0`**: more than `t^-6` in `L∞`. -/
theorem schedBox_margin_Q0 (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) (aux : Bool)
    {y z : Torus3D H.L} (hy : y ∉ schedBox I s k) (hz : z ∈ (I.cfg s k aux).Q_0) :
    (H.clock s.val) ^ (-6 : ℝ) < (ResetGeom.torusLinfDist H.L y z : ℝ) := by
  have h0 : boxR H s.val I.B =
      testR H s.val I.B + side H s.val + (10 * cascR H s.val I.B + side H s.val) := by
    unfold boxR; omega
  have h1 : 10 * cascR H s.val I.B + side H s.val < ResetGeom.torusLinfDist H.L y z := by
    unfold schedBox at hy
    rw [h0] at hy
    exact lt_linf_of_notMem_enl hy hz
  exact (le_side H s.val).trans_lt
    (by exact_mod_cast (by omega : side H s.val < ResetGeom.torusLinfDist H.L y z))

/-- **Range of the box**: a site of the box is within `(22 B + 50) t^-6` of the anchor, in `L∞`. -/
theorem schedBox_reach (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) {z : Torus3D H.L}
    (hz : z ∈ schedBox I s k) : (ResetGeom.torusLinfDist H.L (chargeSite I s k) z : ℝ) ≤
      (22 * (I.B : ℝ) + 50) * (H.clock s.val) ^ (-6 : ℝ) := by
  have h1 : ResetGeom.torusLinfDist H.L (chargeSite I s k) z ≤ 2 * side H s.val + boxR H s.val I.B :=
    (I.grid s).enl_sub_ball (chargeSite_mem I s k) hz
  exact (Nat.cast_le.mpr h1).trans (two_side_add_boxR_le H s.val I.B)

/-- The same in `L¹`. -/
theorem schedBox_reach_l1 (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) {z : Torus3D H.L}
    (hz : z ∈ schedBox I s k) : (ResetGeom.torusL1Dist H.L (chargeSite I s k) z : ℝ) ≤
      (66 * (I.B : ℝ) + 150) * (H.clock s.val) ^ (-6 : ℝ) := by
  have h1 : (ResetGeom.torusL1Dist H.L (chargeSite I s k) z : ℝ) ≤
      3 * ResetGeom.torusLinfDist H.L (chargeSite I s k) z := by
    exact_mod_cast torusL1Dist_le_three_mul_linf H.L (chargeSite I s k) z
  linarith [schedBox_reach I s k hz]

/-- **The boxes of two tiles of one colour are disjoint.** -/
theorem schedBox_disjoint (I : SchedInp P H) (s : Fin H.m) (ht : H.clock s.val ≤ schedTstar I.B)
    {k k' : Fin (I.grid s).nT} (hne : k ≠ k') (hc : I.color s k = I.color s k') :
    Disjoint (schedBox I s k) (schedBox I s k') := by
  have h2 := testR_side ht
  refine (I.grid s).enl_disjoint hne (I.colour_eq_of_color hc) (r := boxR H s.val I.B) ?_
  change _ ≤ 7 * side H s.val
  unfold boxR
  unfold testR at h2 ⊢
  omega

/-- **Data of the stored sweep for the concrete schedule.** -/
def schedLoc (F : SeedFam P_priv I privSite) (A_pass : ℝ) (s : Fin H.m)
    (tsub : Fin (I.grid s).nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ) :
    SweepLoc (sched F A_pass stageSign s) where
  sg := fun a => decide (0 < a)
  B := schedBox I s
  anc := chargeSite I s
  tsub := tsub

/-- **The box conditions** hold for the concrete schedule. -/
theorem boxOK_sched (F : SeedFam P_priv I privSite) (A_pass : ℝ) (s : Fin H.m)
    (k : Fin (sched F A_pass stageSign s).nT) : BoxOK (sched F A_pass stageSign s) k (schedBox I s k) where
  main := fun x hx _ hz =>
    mem_enl.2 ⟨x, by rwa [← I.cfg_Qtile s k false], hz.trans (boxR_guard I s k false)⟩
  retry := fun x hx _ hz =>
    mem_enl.2 ⟨x, by rwa [← I.cfg_Qtile s k true], hz.trans (boxR_guard I s k true)⟩
  test := enl_mono _ (Nat.le_add_right _ _)
  casc := (sched_valid F A_pass stageSign s).cascade_test k
  casc' := sched_casc F A_pass stageSign s k

/-- **`SweepLocOK` for the concrete schedule**; the cuts of a tile must read its box only. -/
theorem schedLocOK (F : SeedFam P_priv I privSite) (A_pass : ℝ) (s : Fin H.m)
    {tsub : Fin (I.grid s).nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ}
    (ht : ∀ k r r', (∀ y ∈ schedBox I s k, r y = r' y) → tsub k r = tsub k r') :
    SweepLocOK (schedLoc F A_pass s tsub) where
  sign := fun _ _ => rfl
  box := boxOK_sched F A_pass s
  anc := fun k => subset_enl _ _ (chargeSite_mem I s k)
  tsub := ht

/-! ## 2. All stages -/

/-- Parameters of the stored run: cuts of the tiles and the two stored resets. -/
structure StoredData (I : SchedInp P H) where
  tsub : ∀ s : Fin H.m, Fin (I.grid s).nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ
  reset1 : Fin H.m → ResetLoc (Torus3D H.L)
  reset2 : Fin H.m → ResetLoc (Torus3D H.L)

/-- What the parameters must satisfy: locality only. -/
structure StoredDataOK (T : StoredData I) : Prop where
  tsub : ∀ s k r r', (∀ y ∈ schedBox I s k, r y = r' y) → T.tsub s k r = T.tsub s k r'
  reset1 : ∀ s, ResetLocOK (T.reset1 s)
  reset2 : ∀ s, ResetLocOK (T.reset2 s)

/-- **The stored run of the concrete schedule**, with the clearing step `clearLoc`.  The initial
records at `E` are those at the representative energy of its cell. -/
def schedRunLoc (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (C : ℝ) (T : StoredData I)
    (S0 : Stage0StartData P H) : RunLoc fun s : Fin H.m => sched F A_pass stageSign s where
  sweep := fun s => schedLoc F A_pass s (T.tsub s)
  reset1 := T.reset1
  clear := fun s => clearLoc P H PrivCoord PrivVal B0 C s
  reset2 := T.reset2
  C0 := S0.initCuts
  r0 := fun E x => (initStageState P H S0 (repOf P.u P.v (cellOf S0.initCuts E))).site x

/-- **`RunLocOK` for the concrete schedule.** -/
theorem schedRunLocOK (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (C : ℝ) {T : StoredData I}
    (hT : StoredDataOK T) (S0 : Stage0StartData P H) :
    RunLocOK (schedRunLoc F A_pass B0 C T S0) P.u P.v where
  valid := fun s => sched_valid F A_pass stageSign s
  sweep := fun s => schedLocOK F A_pass s (hT.tsub s)
  reset1 := hT.reset1
  clear := fun s => clearLocOK B0 C s
  reset2 := hT.reset2
  init := fun x E E' h => by
    change eraseExact ((initStageState P H S0 (repOf P.u P.v (cellOf S0.initCuts E))).site x) =
      eraseExact ((initStageState P H S0 (repOf P.u P.v (cellOf S0.initCuts E'))).site x)
    have h' : cellOf S0.initCuts E = cellOf S0.initCuts E' := cellOf_eq_of_sameCell h
    rw [h']

/-- **The initial clause.** -/
theorem recQ_start (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (C : ℝ) (T : StoredData I)
    (S0 : Stage0StartData P H) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    (hF : FamRegular 0 ω (initStageState P H S0) S0.initCuts) :
    RecQ (schedRunLoc F A_pass B0 C T S0) 0 ω (initStageState P H S0) S0.initCuts := by
  refine ⟨fun E hE hn x => ?_, fun _ => Finset.Subset.refl _⟩
  obtain ⟨h1, h2, -⟩ := repOf_spec hE hn
  change eraseExact ((initStageState P H S0 E).site x) = eraseExact (eraseExact
    ((initStageState P H S0 (repOf P.u P.v (cellOf S0.initCuts E))).site x))
  rw [eraseExact_idem]
  exact famRegular_eraseExact hF hE h2 h1 x

end

end Anderson3D.GapA.Exec
