import Anderson3D.GapAExec2Loc
import Anderson3D.GapCGlueLoc

/-!
# Part B inputs, section 23: the geometry of the stored run

* `swGeom_schedLoc` : the boxes of the concrete sweep have diameter `≤ swR B t_s^-6`, and are disjoint
  from the tested regions of the other tiles of their colour.
* `runGeom_sched` : `GapCGlue.RunGeom` for `schedRunLoc`, if the two resets read within `t_{s+1}^-10`.
* `runRad_sched_le`, `hrad_sched` : all radii up to stage `s + 1` add up to at most
  `radC · t_{s+1}^-10`, hence `t^-10 + midRad ≤ t^-11` below the clock `radT B Nc q`.
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.GapLoc
open Anderson3D.GapCGlue
open Anderson3D.GapA.Exec
open Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Diameter constant of the boxes. -/
def swR (B : ℕ) : ℝ := 2 * (66 * (B : ℝ) + 150)

lemma swR_nn (B : ℕ) : 0 ≤ swR B := by unfold swR; positivity

/-- Radii of the stages of the stored run. -/
def schedRad (H : HorizonConfig P) (B : ℕ) (s : Fin H.m) : LayerRad where
  sw := swR B * H.clock s.val ^ (-6 : ℝ)
  r1 := H.clock (s.val + 1) ^ (-10 : ℝ)
  cl := H.clock (s.val + 1) ^ (-10 : ℝ)
  r2 := H.clock (s.val + 1) ^ (-10 : ℝ)

section Geom

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {I : SchedInp P H} (F : SeedFam P_priv I privSite) (A_pass : ℝ)

/-- **Geometry of the boxes of the concrete sweep.** -/
theorem swGeom_schedLoc (s : Fin H.m) (ht : H.clock s.val ≤ schedTstar I.B)
    {tsub : Fin (I.grid s).nT → (Torus3D H.L → SRec) → Set ℝ → Finset ℝ}
    (hts : ∀ k r r', (∀ y ∈ schedBox I s k, r y = r' y) → tsub k r = tsub k r') :
    SwGeom privSite (schedLoc F A_pass s tsub) (swR I.B * H.clock s.val ^ (-6 : ℝ)) := by
  refine swGeom_sched (schedLocOK F A_pass s hts) (fun k => chargeSite_mem_Qtest I s k false)
    (fun k x hx y hy => ?_) fun k k' hne hc => ?_
  · have h1 := schedBox_reach_l1 I s k hx
    have h2 := schedBox_reach_l1 I s k hy
    rw [torusL1Dist_comm] at h1
    have h3 : (torusL1Dist H.L x y : ℝ) ≤
        torusL1Dist H.L x (chargeSite I s k) + torusL1Dist H.L (chargeSite I s k) y := by
      exact_mod_cast torusL1Dist_triangle H.L x (chargeSite I s k) y
    unfold swR
    linarith
  · refine Finset.disjoint_left.2 fun z hz hz' => ?_
    have h1 : 7 * side H s.val < torusLinfDist H.L z z + boxR H s.val I.B + testR H s.val I.B :=
      (I.grid s).enl_sep hne (I.colour_eq_of_color hc) hz hz'
    have h2 := testR_side ht
    rw [show torusLinfDist H.L z z = 0 from OrdinaryTile.torusLinfDist_self H.L z] at h1
    unfold boxR at h1
    unfold testR at h1 h2
    omega

/-- **`RunGeom` for the stored run of the concrete schedule.** -/
theorem runGeom_sched (B0 : ℕ) (C : ℝ) {T : StoredData I} (hT : StoredDataOK T)
    (S0 : Stage0StartData P H) (ht : H.clock 0 ≤ schedTstar I.B)
    (h1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x, (torusL1Dist H.L x y : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ))
    (h2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x, (torusL1Dist H.L x y : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ)) :
    RunGeom privSite (schedRunLoc F A_pass B0 C T S0) P.Nc (schedRad H I.B) where
  sw := fun s => swGeom_schedLoc F A_pass s ((sched_clock_anti H (Nat.zero_le _)).trans ht) (hT.tsub s)
  colours := fun s k => (I.color s k).isLt
  sw_nn := fun s => mul_nonneg (swR_nn _) (Real.rpow_nonneg (H.clock_pos _).le _)
  r1_nn := fun s => Real.rpow_nonneg (H.clock_pos _).le _
  cl_nn := fun s => Real.rpow_nonneg (H.clock_pos _).le _
  r2_nn := fun s => Real.rpow_nonneg (H.clock_pos _).le _
  r1 := h1
  r2 := h2
  clN := fun _ _ _ hy => (Finset.mem_filter.mp hy).2
  clN' := fun s x y hy => by
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
    rwa [torusL1Dist_comm] at h
  clS := fun s => clearLoc_sample privSite B0 C s

end Geom

/-! ## The sum of the radii -/

/-- Constant of the total radius. -/
def radC (B Nc : ℕ) (q : ℝ) : ℝ := (swR B * Nc + 4) / (1 - q)

lemma radC_nn (P : ScaleParams) (B Nc : ℕ) : 0 ≤ radC B Nc P.q :=
  div_nonneg (add_nonneg (mul_nonneg (swR_nn B) (Nat.cast_nonneg _)) (by norm_num))
    (by linarith [P.hq_lt1])

/-- Clock threshold for the radii. -/
def radT (B Nc : ℕ) (q : ℝ) : ℝ := min (schedTstar B) (1 / (1 + radC B Nc q))

lemma radT_pos (P : ScaleParams) (B Nc : ℕ) : 0 < radT B Nc P.q :=
  lt_min (schedTstar_pos B) (one_div_pos.mpr (by linarith [radC_nn P B Nc]))

/-- One stage back costs a factor `q`. -/
lemma clock_rpow_back (H : HorizonConfig P) (n : ℕ) :
    H.clock n ^ (-10 : ℝ) ≤ P.q * H.clock (n + 1) ^ (-10 : ℝ) := by
  have h0 := H.clock_pos n
  have hq := P.hq0
  have h1 : H.clock (n + 1) ^ (-10 : ℝ) = P.q ^ (-10 : ℝ) * H.clock n ^ (-10 : ℝ) := by
    rw [H.clock_succ, Real.mul_rpow hq.le h0.le]
  have h2 : (1 : ℝ) ≤ P.q * P.q ^ (-10 : ℝ) := by
    rw [← Real.rpow_one_add' hq.le (by norm_num)]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq P.hq_lt1.le (by norm_num)
  have h3 := Real.rpow_nonneg h0.le (-10 : ℝ)
  rw [h1]
  nlinarith

lemma stage_rad_le (H : HorizonConfig P) (B : ℕ) (s : Fin H.m) :
    (schedRad H B s).sw * P.Nc ≤ swR B * P.Nc * H.clock (s.val + 1) ^ (-10 : ℝ) := by
  have h1 : H.clock s.val ^ (-6 : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos (H.clock_pos _) (sched_clock_anti H (Nat.le_succ _))
      (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge (H.clock_pos _) (H.clock_le_one _) (by norm_num))
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (swR_nn B) (Nat.cast_nonneg (α := ℝ) P.Nc))
  change swR B * H.clock s.val ^ (-6 : ℝ) * P.Nc ≤ _
  linarith

theorem runRad_sched_le (H : HorizonConfig P) (B : ℕ) : ∀ n ≤ H.m,
    runRad P.Nc (schedRad H B) n ≤ radC B P.Nc P.q * H.clock n ^ (-10 : ℝ) := by
  have hq1 : 0 < 1 - P.q := by linarith [P.hq_lt1]
  have hC := radC_nn P B P.Nc
  have hCe : radC B P.Nc P.q * (1 - P.q) = swR B * P.Nc + 4 := div_mul_cancel₀ _ hq1.ne'
  intro n
  induction n with
  | zero => intro _; exact mul_nonneg hC (Real.rpow_nonneg (H.clock_pos _).le _)
  | succ n ih =>
    intro hn
    have h := ih (Nat.le_of_succ_le hn)
    have e : runRad P.Nc (schedRad H B) (n + 1) =
        midRad P.Nc (schedRad H B ⟨n, hn⟩) (runRad P.Nc (schedRad H B) n) +
          2 * (schedRad H B ⟨n, hn⟩).cl + (schedRad H B ⟨n, hn⟩).r2 := dite_eq_left hn
    have h1 := stage_rad_le H B ⟨n, hn⟩
    have h2 := mul_le_mul_of_nonneg_left (clock_rpow_back H n) hC
    have h3 : (schedRad H B ⟨n, hn⟩).r1 = H.clock (n + 1) ^ (-10 : ℝ) := rfl
    have h4 : (schedRad H B ⟨n, hn⟩).cl = H.clock (n + 1) ^ (-10 : ℝ) := rfl
    have h5 : (schedRad H B ⟨n, hn⟩).r2 = H.clock (n + 1) ^ (-10 : ℝ) := rfl
    rw [e, h4, h5]
    unfold midRad
    rw [h3]
    change _ ≤ swR B * P.Nc * H.clock (n + 1) ^ (-10 : ℝ) at h1
    have h6 : radC B P.Nc P.q * H.clock (n + 1) ^ (-10 : ℝ) =
        radC B P.Nc P.q * (P.q * H.clock (n + 1) ^ (-10 : ℝ)) +
          (swR B * P.Nc + 4) * H.clock (n + 1) ^ (-10 : ℝ) := by rw [← hCe]; ring
    linarith

/-- **The radius condition of `postSweepReplay_fam`.** -/
theorem hrad_sched (H : HorizonConfig P) (B : ℕ) (ht : H.clock 0 ≤ radT B P.Nc P.q) (s : Fin H.m) :
    H.clock (s.val + 1) ^ (-10 : ℝ) +
        midRad P.Nc (schedRad H B s) (runRad P.Nc (schedRad H B) s.val) ≤
      H.clock (s.val + 1) ^ (-11 : ℝ) := by
  have hC := radC_nn P B P.Nc
  have h0 := H.clock_pos (s.val + 1)
  have hT := Real.rpow_nonneg h0.le (-10 : ℝ)
  have h1 : midRad P.Nc (schedRad H B s) (runRad P.Nc (schedRad H B) s.val) ≤
      radC B P.Nc P.q * H.clock (s.val + 1) ^ (-10 : ℝ) := by
    have h2 := runRad_sched_le H B (s.val + 1) s.isLt
    have e : runRad P.Nc (schedRad H B) (s.val + 1) =
        midRad P.Nc (schedRad H B s) (runRad P.Nc (schedRad H B) s.val) +
          2 * (schedRad H B s).cl + (schedRad H B s).r2 := dite_eq_left s.isLt
    have h4 : (schedRad H B s).cl = H.clock (s.val + 1) ^ (-10 : ℝ) := rfl
    have h5 : (schedRad H B s).r2 = H.clock (s.val + 1) ^ (-10 : ℝ) := rfl
    rw [e, h4, h5] at h2
    linarith
  have h3 : (1 + radC B P.Nc P.q) * H.clock (s.val + 1) ≤ 1 := by
    have h4 : H.clock (s.val + 1) ≤ 1 / (1 + radC B P.Nc P.q) :=
      (sched_clock_anti H (Nat.zero_le _)).trans (ht.trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at h4
    linarith
  have h6 : H.clock (s.val + 1) ^ (-10 : ℝ) =
      H.clock (s.val + 1) * H.clock (s.val + 1) ^ (-11 : ℝ) := by
    rw [← Real.rpow_one_add' h0.le (by norm_num)]; norm_num
  have h7 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg h0.le (-11 : ℝ))
  rw [mul_assoc, ← h6] at h7
  linarith

end

end Anderson3D.GapBIn
