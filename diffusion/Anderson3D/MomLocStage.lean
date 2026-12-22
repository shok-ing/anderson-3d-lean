import Anderson3D.MomLocRun
import Anderson3D.MsdTileX
import Anderson3D.MsdEnds

/-!
# One stage of a group

Moment proof, steps 12 to 15.

* `kerSt_start`: at a boundary the kernel between two tiles is `kerSt`.
* `std_run`: the run with rows `R` whose data are the standard ones is the run of `MomLocRun`.
* `obsR`: the weighted potential of the state at a boundary, for the cuts `Q`. `YR`: its mean over the alive samples, times `t n' / t n`.
* **`stage_step`**: `YR (n + 1) ≤ YR n + (κ + 2 κ') (YR n + L³)`, from the sweep (`κ`) and the passage to the next boundary (`κ'`, a hypothesis).
* `start_data`: contraction, row sums and moduli at a boundary, in the form of `start_fwd`.
-/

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

set_option linter.unusedSectionVars false

/-- **At a boundary the kernel between two tiles is `kerSt`.** -/
lemma kerSt_start {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} (sch : SweepSchedule P H Ω s) {st : GlobalStageState H.L}
    (h : st.t = H.clock s) : accK (H.clock s) st (fun _ => 1) = kerSt st := by
  have h1 := matches_start (sch := sch) h
  have h2 : accM sch (SweepAccM.init sch.nT st) = ofAcc (H.clock s) st (fun _ => 1) := rfl
  rw [h2] at h1
  rw [← sqM_rawG (by rw [h]; exact (H.clock_pos s).le)]
  unfold accK
  congr 1
  ext i j
  unfold rawM rawG
  rw [h1.act_eq, h1.res_eq, h]
  rfl

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- The run with standard data. -/
theorem std_run (V : ViolRows c) (R : Rows c.k) (hT : ∀ z, R.T z = stdT c.k c.D z) (z : Hz c.k) :
    DagRow z (stdT c.k c.D z) (R.N z) (R.n z) ∧
    (∀ ω n hn E, (runR R z ω n hn).state E = (runOf (V.rows z) (R.dag z) ω n hn).state E) ∧
    ∀ E n hn j hj, badR R z E n hn j hj = badAt (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩ j hj (accR V z (R.dag z) n hn E j) := by
  obtain ⟨T, N, n, bad, r1, r2, r3, r4, r5, r6, r7, r8⟩ := R
  obtain rfl : T = fun z => stdT c.k c.D z := funext hT
  exact ⟨r7 z, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- **All conditions on numbers for the sweep of the stage `s`**, with `η = β / 4` and `ζ = zeS`. `κ` bounds the drift of the sweep. -/
structure StageK (c : Consts4 ha hab hb) (z : Hz c.k) (s : Fin z.H.m) (C β κ : ℝ) (p : ℕ) {EQ : Type} [Fintype EQ]
    (Q : CutSys (Torus3D z.H.L) EQ) (C₁ K₂ S W : ℝ) : Prop where
  β0 : 0 < β
  βq : β ≤ z.P.q
  wt : WtIn (privFam z.I) (aPass3 c.k.Cin) c.C_pre stageSign s Freedman.BPar (β / 4) (loP z.P) (upP z.P) (bmP z.P) Q (Rm z) C₁ K₂ S W p
  sm : ∀ i, TileSm ((sched (privFam z.I) (aPass3 c.k.Cin) stageSign s).cfg i) c.C_pre Freedman.BPar β (zeS c.k (z.H.clock s)) (β / 4)
    (loP z.P) (upP z.P) (bmP z.P)
  ζ1 : zeS c.k (z.H.clock s) ≤ 1
  η0 : z.H.clock s ^ (1 / 2 : ℝ) ≤ β / 4
  num : (1 + zeS c.k (z.H.clock s)) ^ 2 * (1 - β) * (1 + xiC C (z.H.clock s)) ≤ 1 - β / 4
  tst : z.H.clock s ≤ schedTstar z.I.B
  drift : 2 * (4096 * (2 * S * (2 + C₁))) ≤ κ
  err : (sched (privFam z.I) (aPass3 c.k.Cin) stageSign s).order.length * ((2 * S + 1) *
    ((sched (privFam z.I) (aPass3 c.k.Cin) stageSign s).order.length * errT (Fintype.card (Torus3D z.H.L)) W (z.H.clock s))) ≤
      2 * S * Fintype.card (Torus3D z.H.L)

section Stage

variable (V : ViolRows c) (R : Rows c.k) (z : Hz c.k)

lemma stR_eq (hT : ∀ z, R.T z = stdT c.k c.D z) (E : ℝ) {n : ℕ} (hn : n ≤ z.H.m) (ω : z.Om) :
    stR R z E n ω = (runOf (V.rows z) (R.dag z) ω n hn).state E := by
  rw [← (std_run V R hT z).2.1 ω n hn E]
  have h : ∀ (m' : ℕ) (_ : m' = n) (h' : m' ≤ z.H.m), (runR R z ω m' h').state E = (runR R z ω n hn).state E := by
    rintro _ rfl _; rfl
  exact h _ (min_eq_left hn) _

/-- Alive at a boundary, in terms of the tiles of the next stage. -/
lemma Al_start (hT : ∀ z, R.T z = stdT c.k c.D z) {E : ℝ} {j₀ n : ℕ} (hn : n + 1 ≤ z.H.m) :
    Al R z E j₀ n = AlT V z (R.dag z) E j₀ n hn 0 := by
  classical
  have h1 := fun i (hi : i ≤ n) ω => stR_eq V R z hT E (hi.trans (Nat.le_of_succ_le hn)) ω
  have h2 := (std_run V R hT z).2.2 E
  ext ω
  rw [mem_AlT]
  unfold Al
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, q1, q2⟩
    refine ⟨fun i hi hj => by rw [← h1 i hi]; exact q1 i hj hi, fun i hi hj l hl => ?_, fun l hl h => absurd h (Nat.not_lt_zero l)⟩
    have q := q2 i (Nat.succ_le_of_lt (lt_of_lt_of_le hi (Nat.le_of_succ_le hn))) hj hi l hl
    rwa [h2] at q
  · rintro ⟨q1, q2, -⟩
    refine ⟨Finset.mem_univ _, fun i hj hi => by rw [h1 i hi]; exact q1 i hi hj, fun i hi' hj hi l hl => ?_⟩
    rw [h2]; exact q2 i hi hj l hl

/-- Alive at the next boundary: no bad trial in the stage. -/
lemma Al_end (hT : ∀ z, R.T z = stdT c.k c.D z) {E : ℝ} {j₀ n : ℕ} (hj₀ : j₀ ≤ n) (hn : n + 1 ≤ z.H.m) (j : ℕ) :
    Al R z E j₀ (n + 1) ⊆ AlT V z (R.dag z) E j₀ n hn j := by
  classical
  have h1 := fun i (hi : i ≤ n) ω => stR_eq V R z hT E (hi.trans (Nat.le_of_succ_le hn)) ω
  have h2 := (std_run V R hT z).2.2 E
  intro ω hω
  rw [mem_AlT]
  unfold Al at hω
  rw [Finset.mem_filter] at hω
  obtain ⟨-, q1, q2⟩ := hω
  refine ⟨fun i hi hj => by rw [← h1 i hi]; exact q1 i hj (hi.trans (Nat.le_succ n)), fun i hi hj l hl => ?_, fun l hl _ => ?_⟩
  · have q := q2 i (Nat.succ_le_of_lt (lt_of_lt_of_le hi (Nat.le_of_succ_le hn))) hj (hi.trans (Nat.lt_succ_self n)) l hl
    rwa [h2] at q
  · have q := q2 n hn hj₀ (Nat.lt_succ_self n) l hl
    rwa [h2] at q

/-- The clock of the state. -/
lemma stR_t (hT : ∀ z, R.T z = stdT c.k c.D z) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
    {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G₀ : DagRow z (stdT c.k c.D z) N n₀) {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v)
    (hoff : E ∉ excE V z G₀ (R.dag z)) {n : ℕ} (hn : n ≤ z.H.m) (ω : z.Om) : (stR R z E n ω).t = z.H.clock n := by
  rw [stR_eq V R z hT E hn ω]
  obtain ⟨h1, h2⟩ := (runOf (V.rows z) (R.dag z) ω n hn).legal E hE (excE_cuts V z G₀ (R.dag z) hoff ω n hn)
  rw [h2.t_eq, h1]

variable {EQ : Type} [Fintype EQ] (Q : CutSys (Torus3D z.H.L) EQ)

/-- The weighted potential at the boundary `n`. -/
def obsR (E β : ℝ) (n : ℕ) (ω : z.Om) : ℝ :=
  wsum Q.tot (pot (kerSt (stR R z E n ω)) (endB (stR R z E n ω) (avS c.k (z.H.clock n) (stR R z E n ω)) β))

/-- Its mean over the alive samples, times `t n' / t n`. -/
def YR (E : ℝ) (j₀ n' n : ℕ) : ℝ :=
  z.H.clock n' / z.H.clock n * ∑ ω ∈ Al R z E j₀ n, pr z ω * obsR R z Q E (z.H.clock n' / z.H.clock n) n ω

lemma pr_nn (ω : z.Om) : 0 ≤ pr z ω := (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).prob_nonneg ω

lemma pr_sum : ∑ ω : z.Om, pr z ω = 1 := (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).sum_prob_eq_one

/-- The value of the potential before the tile at position `j`. -/
def endX (E β : ℝ) (n : ℕ) (hn : n + 1 ≤ z.H.m) (j : ℕ) (ω : z.Om) : ℝ :=
  wsum Q.tot (pot (accK (z.H.clock n) (accR V z (R.dag z) n hn E j ω).st (accR V z (R.dag z) n hn E j ω).mass)
    (accB (avS c.k (z.H.clock n) (stR R z E n ω)) β (accR V z (R.dag z) n hn E j ω).st (accR V z (R.dag z) n hn E j ω).mass))

lemma stage_real {β q x0 y1 m κ κ' D : ℝ} (hq : 0 < q) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hD : 0 ≤ D) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ' : 0 ≤ κ') (hx0 : 0 ≤ x0) (h1 : m ≤ x0 + κ * (x0 + D)) (h2 : y1 ≤ q * (m + κ' * (m + D))) :
    β / q * y1 ≤ β * x0 + (κ + 2 * κ') * (β * x0 + D) := by
  have a1 : m + κ' * (m + D) ≤ x0 + (κ + 2 * κ') * (x0 + D) := by
    have b1 : κ' * m ≤ κ' * (x0 + κ * (x0 + D)) := mul_le_mul_of_nonneg_left h1 hκ'
    have b2 : κ' * (κ * (x0 + D)) ≤ κ' * (1 * (x0 + D)) := by gcongr
    linarith
  have a2 : β / q * y1 ≤ β * (m + κ' * (m + D)) := by
    calc β / q * y1 ≤ β / q * (q * (m + κ' * (m + D))) := mul_le_mul_of_nonneg_left h2 (div_nonneg hβ0 hq.le)
      _ = β * (m + κ' * (m + D)) := by field_simp
  have a3 : β * D ≤ D := by nlinarith
  have a4 : (κ + 2 * κ') * (β * D) ≤ (κ + 2 * κ') * D := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left a1 hβ0]

lemma stage_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {A A' : Finset Ω} {w X Y : Ω → ℝ} {β q x0 κ κ' D : ℝ} (hq : 0 < q) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hD : 0 ≤ D) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ' : 0 ≤ κ') (hx0 : 0 ≤ x0) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hA : A' ⊆ A)
    (hX : ∀ ω ∈ A, 0 ≤ X ω) (h1 : ∑ ω ∈ A, w ω * X ω ≤ x0 + κ * (x0 + D)) (h2 : ∀ ω ∈ A', Y ω ≤ q * (X ω + κ' * (X ω + D))) :
    β / q * ∑ ω ∈ A', w ω * Y ω ≤ β * x0 + (κ + 2 * κ') * (β * x0 + D) := by
  refine stage_real hq hβ0 hβ1 hD hκ0 hκ1 hκ' hx0 h1 ?_
  have hS1 : ∑ ω ∈ A', w ω * X ω ≤ ∑ ω ∈ A, w ω * X ω :=
    sum_le_sum_of_subset_of_nonneg hA fun ω hω _ => mul_nonneg (hw ω) (hX ω hω)
  have hS2 : ∑ ω ∈ A', w ω ≤ 1 := by
    rw [← hw1]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => hw ω
  calc _ ≤ ∑ ω ∈ A', w ω * (q * (X ω + κ' * (X ω + D))) := sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h2 ω hω) (hw ω)
    _ = q * ((1 + κ') * ∑ ω ∈ A', w ω * X ω + κ' * D * ∑ ω ∈ A', w ω) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun ω _ => by ring
    _ ≤ q * ((1 + κ') * ∑ ω ∈ A, w ω * X ω + κ' * D * 1) := by gcongr
    _ = _ := by ring

/-- **One stage of a group.** -/
theorem stage_step {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {c : Consts4 ha hab hb} (V : ViolRows c) (R : Rows c.k) (_ : ∀ z, R.T z = stdT c.k c.D z)
      (_ : ∀ (z : Hz c.k) (s : Fin z.H.m) i, SlotSmall (z.I.cfg s i false) c.C_pre) (_ : FinTail C c.k) (z : Hz c.k)
      {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
      (G₀ : DagRow z (stdT c.k c.D z) N n₀) {E : ℝ} (_ : E ∈ Set.Ioo z.P.u z.P.v) (_ : E ∉ excE V z G₀ (R.dag z)) {j₀ n n' p : ℕ}
      (_ : j₀ ≤ n) (hn : n + 1 ≤ z.H.m) (_ : Late z n) (_ : z.H.clock n = t) {EQ : Type} [Fintype EQ] (Q : CutSys (Torus3D z.H.L) EQ)
      {S W C₁ K₂ κ κ' : ℝ} (_ : StageK c z ⟨n, hn⟩ C (z.H.clock n' / z.H.clock n) κ p Q C₁ K₂ S W)
      (_ : 0 ≤ κ') (_ : κ ≤ 1)
      (_ : ∀ ω ∈ Al R z E j₀ (n + 1), obsR R z Q E (z.H.clock n' / z.H.clock (n + 1)) (n + 1) ω ≤
        z.P.q * (endX V R z Q E (z.H.clock n' / z.H.clock n) n hn
            (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length ω +
          κ' * (endX V R z Q E (z.H.clock n' / z.H.clock n) n hn
            (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length ω + (z.H.L : ℝ) ^ 3))),
      YR R z Q E j₀ n' (n + 1) ≤ YR R z Q E j₀ n' n + (κ + 2 * κ') * (YR R z Q E j₀ n' n + (z.H.L : ℝ) ^ 3) := by
  filter_upwards [sweep_obs hC] with t hsw
  intro c V R hT hsm hF z N n₀ G₀ E hE hoff j₀ n n' p hj₀ hn hl ht EQ _ Q S W C₁ K₂ κ κ' SC hκ' hκ1 hpass
  subst ht
  classical
  set β := z.H.clock n' / z.H.clock n with hβ
  have htn := z.H.clock_pos n
  have he : sitC (refP c.k) * Real.sqrt (z.H.clock n) ≤ (refP c.k).c_A / 2 := by
    have h1 : zeS c.k (z.H.clock n) ≤ 1 := SC.ζ1
    unfold zeS at h1
    rw [div_le_one (refP c.k).hcA_pos] at h1
    have h2 : 0 ≤ sitC (refP c.k) * Real.sqrt (z.H.clock n) := mul_nonneg (sitC_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hI := run_sweepIn V z (R.dag z) hsm hF G₀ n hn hl he hE hoff hj₀ SC.sm SC.ζ1 SC.η0 SC.num SC.tst
  have hpos : 0 < (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length := by
    obtain ⟨k, -⟩ := (sched_valid (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).slots_cover 0
    exact List.length_pos_of_mem ((sched_valid (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order_mem k)
  have hS0 := SC.wt.S0
  have hCw : 0 ≤ C₁ := le_trans (by positivity) SC.wt.pC
  have hκ0 : 0 ≤ κ := le_trans (by positivity) SC.drift
  have hdr : 4096 * (2 * S * (2 + C₁)) ≤ 1 := by
    have := SC.drift
    have h0 : 0 ≤ 4096 * (2 * S * (2 + C₁)) := by positivity
    linarith
  have key := hsw hI SC.wt rfl hpos hdr SC.err
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length := ⟨_, rfl⟩
  rw [← hℓ] at key hpass
  have hη : 0 < β / 4 := by have := SC.β0; linarith
  have hstn := fun ω => stR_eq V R z hT E (Nat.le_of_succ_le hn) ω
  have htot : ∀ i j, 0 ≤ Q.tot i j := fun i j => sum_nonneg fun e _ => mul_nonneg (SC.wt.Qok.w0 e)
    (mul_nonneg (SC.wt.Qok.φ0 e i) (SC.wt.Qok.ψ0 e j))
  -- the end
  have hX : ∀ ω ∈ AlT V z (R.dag z) E j₀ n hn ℓ, 0 ≤ endX V R z Q E β n hn ℓ ω := fun ω hω => by
    obtain ⟨⟨v, h1⟩, h2⟩ := hI.con hC hη hpos ℓ hℓ.le ω hω
    unfold endX
    rw [hstn ω]
    exact wsum_nn htot (h1.pot_nn fun i j => sqM_nn _ _)
  -- the start
  have hM0 : meanP Q (AlT V z (R.dag z) E j₀ n hn 0)
      (fun ω => accK (z.H.clock n) (accR V z (R.dag z) n hn E 0 ω).st (accR V z (R.dag z) n hn E 0 ω).mass)
      (fun ω => accB (avS c.k (z.H.clock n) ((runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E)) β
        (accR V z (R.dag z) n hn E 0 ω).st (accR V z (R.dag z) n hn E 0 ω).mass) (privSpace z.I) =
      ∑ ω ∈ Al R z E j₀ n, pr z ω * obsR R z Q E β n ω := by
    rw [Al_start V R z hT hn]
    unfold meanP
    refine sum_congr rfl fun ω _ => ?_
    have e0 : accR V z (R.dag z) n hn E 0 ω = SweepAccM.init _ ((runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E) := by
      unfold accR; rw [runAcc3_def]; rfl
    have et : ((runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E).t = z.H.clock n := by
      rw [← hstn ω]; exact stR_t V R z hT G₀ hE hoff (Nat.le_of_succ_le hn) ω
    unfold obsR
    dsimp only
    rw [e0]
    rw [hstn ω, ← kerSt_start (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩) et]
    rfl
  have hx0 : 0 ≤ ∑ ω ∈ Al R z E j₀ n, pr z ω * obsR R z Q E β n ω := by
    rw [← hM0]
    refine sum_nonneg fun ω hω => mul_nonneg (pr_nn z ω) ?_
    obtain ⟨⟨v, h1⟩, h2⟩ := hI.con hC hη hpos 0 (Nat.zero_le _) ω hω
    exact wsum_nn htot (h1.pot_nn fun i j => sqM_nn _ _)
  have hD : (Fintype.card (Torus3D z.H.L) : ℝ) = (z.H.L : ℝ) ^ 3 := by simp [Torus3D, ZMod.card]
  have hD0 : (0 : ℝ) ≤ (z.H.L : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
  have hclk : z.H.clock n' / z.H.clock (n + 1) = β / z.P.q := by
    rw [hβ, div_div]
    congr 1
    rw [z.H.clock_succ]; exact mul_comm _ _
  unfold YR
  rw [hclk] at hpass ⊢
  refine stage_sum (A := AlT V z (R.dag z) E j₀ n hn ℓ) (X := endX V R z Q E β n hn ℓ) z.P.hq0 SC.β0.le
    (SC.βq.trans z.P.hq_lt1.le) hD0 hκ0 hκ1 hκ' hx0 (pr_nn z) (pr_sum z) (Al_end V R z hT hj₀ hn ℓ) hX ?_ hpass
  have e1 : ∑ ω ∈ AlT V z (R.dag z) E j₀ n hn ℓ, pr z ω * endX V R z Q E β n hn ℓ ω =
      meanP Q (AlT V z (R.dag z) E j₀ n hn ℓ)
      (fun ω => accK (z.H.clock n) (accR V z (R.dag z) n hn E ℓ ω).st (accR V z (R.dag z) n hn E ℓ ω).mass)
      (fun ω => accB (avS c.k (z.H.clock n) ((runOf (V.rows z) (R.dag z) ω n (Nat.le_of_succ_le hn)).state E)) β
        (accR V z (R.dag z) n hn E ℓ ω).st (accR V z (R.dag z) n hn E ℓ ω).mass) (privSpace z.I) := by
    unfold meanP
    refine sum_congr rfl fun ω _ => ?_
    unfold endX
    rw [hstn ω]
    rfl
  rw [e1, ← hM0, ← hD]
  refine key.trans (add_le_add_right (mul_le_mul_of_nonneg_right SC.drift ?_) _)
  rw [hM0, hD]
  exact add_nonneg hx0 hD0

end Stage

end

end Anderson3D.MomRun
