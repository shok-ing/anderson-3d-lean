import Anderson3D.MomLocStage

/-!
# The contraction at the two ends of a sweep, with bounds

Moment proof, steps 13 to 15.

* `start_con_bd`, `SweepIn.con_start`: at the start of a sweep, with the bounds `loP`, `upP` of the vector and the row sums of the kernel.
* `SweepIn.con_end`: at the end of a sweep, with the bounds `C⁻³`, `C³`.
* **`start_data`**: at a boundary of the run, in the form of `start_fwd`.
* `Con.anti`: a contraction with a smaller rate.
-/

namespace Anderson3D.Msd

open Finset Filter
open Anderson3D.AugSweep
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapLoc Anderson3D.GapAL Anderson3D.GapAUniform
open AndersonTools
open scoped BigOperators Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false

lemma Con.anti {V : Type*} [Fintype V] {A : Matrix V V ℝ} {v : V → ℝ} {η η' : ℝ} (h : Con A v η) (h0 : 0 < η') (h1 : η' ≤ η) :
    Con A v η' :=
  ⟨h.nn, h.v0, h0, fun i => (h.le i).trans (mul_le_mul_of_nonneg_right (by linarith) (h.v0 i).le)⟩

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A C_pre : ℝ} {σ : Torus3D H.L → Bool}
  {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ}

/-- The bounds that go with `start_con`. -/
lemma start_con_bd (hin : TrialIn T st0 m σ A C_pre) (hN : 1 ≤ T.numSlots) (ω : TileOmega P H T) :
    (∀ i, loP P ≤ vT T (initTileExecStateM T st0 m σ) i ∧ vT T (initTileExecStateM T st0 m σ) i ≤ upP P) ∧
      ∀ i, ∑ j, kerE T (initTileExecStateM T st0 m σ) i j ≤ kerK P C_pre := by
  classical
  let F := trialFam T ∅ st0 m
  have hg := goodM_zero (T := T) (st0 := st0) (m := m) (σ := σ) (A := A) ω
  obtain ⟨-, hp, hrun⟩ := trial_link (R := ∅) hin hN hg
  have e : slotSt T st0 σ A 0 ω = initTileExecStateM T st0 m σ := hrun
  have h1 := fun i => vT_bd hp i
  have h2 := (rawH_ker hp).row
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

end Tile

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass C_pre : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {acc : ℕ → FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT} {d st atom fed}
  {A : ℕ → Finset (FullOmega H.L H.m PrivCoord PrivVal)} {av : FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → ℝ}
  {B_cap : ℕ} {C β ζ η lo up bm : ℝ} (hI : SweepIn C F A_pass C_pre signOf s acc d st atom fed A av B_cap β ζ η lo up bm)

include hI

/-- **The start of a sweep.** -/
theorem SweepIn.con_start (hlen : 0 < (sched F A_pass signOf s).order.length) {ω : FullOmega H.L H.m PrivCoord PrivVal} (hω : ω ∈ A 0) :
    (∃ v, Con (accK (H.clock s) (acc 0 ω).st (acc 0 ω).mass * Matrix.diagonal (accB (av ω) β (acc 0 ω).st (acc 0 ω).mass)) v η ∧
      ∀ i, loP P ≤ v i ∧ v i ≤ upP P) ∧ ∀ i, ∑ j, accK (H.clock s) (acc 0 ω).st (acc 0 ω).mass i j ≤ kerK P C_pre := by
  have hin := (hI.link 0 hlen).input ω
  have hN := hI.slots (sched F A_pass signOf s).order[0]
  set w := (sched F A_pass signOf s).seed (sched F A_pass signOf s).order[0] ω with hw
  have h1 := first_eq (sch := sched F A_pass signOf s) (acc := acc 0 ω) ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[0])
    (signOf (acc 0 ω).st) w (start_mass hin hN w) (start_pre hin hN w).hHG (av ω) β
  have h2 := start_con hin (hI.sm _) hN w (hI.avOk 0 hlen ω hω 0 (Nat.zero_le _) w (goodM_zero w))
  have h3 := start_con_bd hin hN w
  rw [h1.1, h1.2]
  exact ⟨⟨_, h2.1, h3.1⟩, h3.2⟩

/-- **The end of a sweep.** -/
theorem SweepIn.con_end (hC : 1 ≤ C) (hη : 0 < η) (hlen : 0 < (sched F A_pass signOf s).order.length)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} (hω : ω ∈ A (sched F A_pass signOf s).order.length) :
    ∃ v, Con (accK (H.clock s) (acc (sched F A_pass signOf s).order.length ω).st (acc (sched F A_pass signOf s).order.length ω).mass *
      Matrix.diagonal (accB (av ω) β (acc (sched F A_pass signOf s).order.length ω).st (acc (sched F A_pass signOf s).order.length ω).mass))
        v η ∧ ∀ i, (C ^ 3)⁻¹ ≤ v i ∧ v i ≤ C ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, (sched F A_pass signOf s).order.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hlen).symm⟩
  have hn' : n < (sched F A_pass signOf s).order.length := by omega
  have hω' : ω ∈ A (n + 1) := hn ▸ hω
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI.trial n hn' ω hω'
  obtain ⟨e3, e4⟩ := end_eq h1 (h2.caps _ le_rfl).inv (av ω) β
  have hs := hI.sm (sched F A_pass signOf s).order[n]
  rw [hn, e3, e4]
  exact ⟨_, caps_con hC (h2.caps _ le_rfl) hs.β0 hs.βq hs.ζ0 h5 hη hI.num, caps_v hC (h2.caps _ le_rfl)⟩

end Sweep

end

end Anderson3D.Msd

namespace Anderson3D.MomRun

open scoped BigOperators Topology
open Finset Filter
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools
open Anderson3D.Operator Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAL Anderson3D.GapAUniform
open Anderson3D.Multiscale Anderson3D.SweepReset Anderson3D.Stage0Discharge
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapALegal

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

lemma sched_pos (z : Hz c.k) (n : ℕ) (hn : n + 1 ≤ z.H.m) : 0 < (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length := by
  obtain ⟨k, -⟩ := (sched_valid (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).slots_cover 0
  exact List.length_pos_of_mem ((sched_valid (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order_mem k)

lemma sit_small {c : Consts4 ha hab hb} {t : ℝ} (h1 : zeS c.k t ≤ 1) : sitC (refP c.k) * Real.sqrt t ≤ (refP c.k).c_A / 2 := by
  unfold zeS at h1
  rw [div_le_one (refP c.k).hcA_pos] at h1
  have h2 : 0 ≤ sitC (refP c.k) * Real.sqrt t := mul_nonneg (sitC_nonneg _) (Real.sqrt_nonneg _)
  linarith

/-- The hypotheses on the constants and on one horizon with one energy. -/
structure RunIn (V : ViolRows c) (R : Rows c.k) (z : Hz c.k) (C E : ℝ) : Prop where
  hT : ∀ z, R.T z = stdT c.k c.D z
  hsm : SmallSlots c
  hC : 1 ≤ C
  hF : FinTail C c.k
  hE : E ∈ Set.Ioo z.P.u z.P.v
  hoff : ∀ (G₀ : DagRow z (stdT c.k c.D z) (R.N z) (R.n z)), E ∉ excE V z G₀ (R.dag z)

variable {V : ViolRows c} {R : Rows c.k} {z : Hz c.k} {C E : ℝ} (hR : RunIn V R z C E)

include hR

theorem RunIn.sweep {j₀ n : ℕ} (hj₀ : j₀ ≤ n) (hn : n + 1 ≤ z.H.m) (hl : Late z n) {EQ : Type} [Fintype EQ]
    {Q : CutSys (Torus3D z.H.L) EQ} {β S W C₁ K₂ κ : ℝ} {p : ℕ} (SC : StageK c z ⟨n, hn⟩ C β κ p Q C₁ K₂ S W) :
    SweepIn C (privFam z.I) (aPass3 c.k.Cin) c.C_pre stageSign ⟨n, hn⟩ (accR V z (R.dag z) n hn E)
      (fun ω => (Ex3 z (stdT c.k c.D z)).dec ω ⟨n, hn⟩ (runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E)
      (fun ω => (runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E)
      (fun j hj => tileAtom (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩
            (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order[j] E)
      (fun j hj => runFed (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩ E j hj)
      (AlT V z (R.dag z) E j₀ n hn)
      (fun ω => avS c.k (z.H.clock n) ((runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E))
      Freedman.BPar β (zeS c.k (z.H.clock n)) (β / 4) (loP z.P) (upP z.P) (bmP z.P) :=
  run_sweepIn V z (R.dag z) hR.hsm hR.hF (std_run V R hR.hT z).1 n hn hl (sit_small SC.ζ1) hR.hE (hR.hoff _) hj₀ SC.sm SC.ζ1 SC.η0
    SC.num SC.tst

lemma RunIn.acc0 {n : ℕ} (hn : n + 1 ≤ z.H.m) (ω : z.Om) (β : ℝ) :
    accK (z.H.clock n) (accR V z (R.dag z) n hn E 0 ω).st (accR V z (R.dag z) n hn E 0 ω).mass = kerSt (stR R z E n ω) ∧
      accB (avS c.k (z.H.clock n) ((runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E)) β
        (accR V z (R.dag z) n hn E 0 ω).st (accR V z (R.dag z) n hn E 0 ω).mass =
      endB (stR R z E n ω) (avS c.k (z.H.clock n) (stR R z E n ω)) β := by
  have hstn := stR_eq V R z hR.hT E (Nat.le_of_succ_le hn) ω
  have e0 : accR V z (R.dag z) n hn E 0 ω = SweepAccM.init _ ((runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E) := by
    unfold accR; rw [runAcc3_def]; rfl
  have et : ((runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E).t = z.H.clock n := by
    rw [← hstn]; exact stR_t V R z hR.hT (std_run V R hR.hT z).1 hR.hE (hR.hoff _) (Nat.le_of_succ_le hn) ω
  rw [e0, hstn, ← kerSt_start (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩) et]
  exact ⟨rfl, rfl⟩

/-- **The contraction at a boundary.** -/
theorem RunIn.start_data {j₀ n : ℕ} (hj₀ : j₀ ≤ n) (hn : n + 1 ≤ z.H.m) (hl : Late z n) {EQ : Type} [Fintype EQ]
    {Q : CutSys (Torus3D z.H.L) EQ} {β S W C₁ K₂ κ : ℝ} {p : ℕ} (SC : StageK c z ⟨n, hn⟩ C β κ p Q C₁ K₂ S W) {ω : z.Om}
    (hω : ω ∈ Al R z E j₀ n) :
    (∃ v, Con (kerSt (stR R z E n ω) * Matrix.diagonal (endB (stR R z E n ω) (avS c.k (z.H.clock n) (stR R z E n ω)) β)) v (β / 4) ∧
      ∀ i, loP z.P ≤ v i ∧ v i ≤ upP z.P) ∧ ∀ i, ∑ j, kerSt (stR R z E n ω) i j ≤ kerK z.P c.C_pre := by
  rw [Al_start V R z hR.hT hn] at hω
  have h := (hR.sweep hj₀ hn hl SC).con_start (sched_pos z n hn) hω
  have e := hR.acc0 hn ω β
  dsimp only at h
  rw [e.1, e.2] at h
  exact h

/-- The moduli at a boundary, and the bound of the diagonal. -/
theorem RunIn.start_av {n : ℕ} (hn : n ≤ z.H.m) (hz : zeS c.k (z.H.clock n) ≤ 1) (ω : z.Om) {i : Torus3D z.H.L}
    (hi : i ∈ (stR R z E n ω).activeSet) :
    ‖(stR R z E n ω).siteA i‖ ≤ avS c.k (z.H.clock n) (stR R z E n ω) i ∧
      avS c.k (z.H.clock n) (stR R z E n ω) i ≤ (1 + zeS c.k (z.H.clock n)) * ‖(stR R z E n ω).siteA i‖ ∧
      ‖(stR R z E n ω).siteA i‖ ≤ z.P.C_A := by
  rw [stR_eq V R z hR.hT E hn ω] at hi ⊢
  obtain ⟨-, h2⟩ := (runOf (V.rows z) (R.dag z) ω n hn).legal E hR.hE (excE_cuts V z (std_run V R hR.hT z).1 (R.dag z) (hR.hoff _) ω n hn)
  obtain ⟨p1, p2, -⟩ := h2.A_bounds i hi
  have h0 : 0 ≤ sitC (refP c.k) * Real.sqrt (z.H.clock n) := mul_nonneg (sitC_nonneg _) (Real.sqrt_nonneg _)
  have h3 := av_real (x := ‖((runOf (V.rows z) (R.dag z) ω n hn).state E).siteA i‖) (cA := (refP c.k).c_A) (refP c.k).hcA_pos h0
    (sit_small hz) p1 (by rw [sub_self, abs_zero]; exact h0)
  exact ⟨h3.1, h3.2, p2⟩

end

end Anderson3D.MomRun
