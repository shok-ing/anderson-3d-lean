import Anderson3D.GapAExec2DagSched
import Anderson3D.GapASchedCuts3

/-!
# Part A: the sweep data of the stored run with the concrete stored data

* `stdDagData`: for `stdStored` (tile cuts, two stored resets) the sweep data `SweepDagData` exist, with
  constants which depend on `B`, `c_r`, `D₁`, `D₂`, the exponent of the initial cut count and an upper
  bound of `heatEntryCin P` only.
* `ordData_of_dag`: the same data with the numerical failure event `ordFail`; the inputs are `ExSound`
  and `TrialFailBound`.
-/

namespace Anderson3D.GapA.Exec

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.Multiscale Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapA.Sched
open Anderson3D.GapBIn Anderson3D.HeatExec
open AndersonTools

noncomputable section

/-- **`SweepDagData` for the stored run**, with the empty failure event. -/
theorem stdDagData (B : ℕ) {c_r D₁ D₂ Cin a : ℝ} (hc : 0 < c_r) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hCin : 1 ≤ Cin) (ha : 0 ≤ a) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ t₀ ≤ dagT B ∧
    ∀ (P : ScaleParams) (H : HorizonConfig P) (PrivCoord : Type) [Fintype PrivCoord]
      [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (privSite : PrivCoord → Torus3D H.L)
      (I : SchedInp P H) (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (Cc : ℝ)
      (S0 : Stage0StartData P H) (K : SweepConsts),
      I.B = B → heatEntryCin P ≤ Cin → H.clock 0 ≤ t₀ →
      (S0.initCuts.card : ℝ) ≤ H.clock 0 ^ (-a) → C ≤ K.C_ord_cut → C ≤ K.C_heat_cut →
      ∃ G : SweepDagData P H P_priv privSite K,
        G.dagCuts = dagCutsOf (schedRunLoc F A_pass B0 Cc (stdStored I c_r D₁ D₂) S0) ∧
        G.ordNumFail = fun _ _ => ∅ := by
  obtain ⟨C₁, t₁, hC₁, ht₁, h1⟩ := stdRun_cutBd_log B hc hD₁ hD₂ hCin
  obtain ⟨t₂, ht₂, h2⟩ := stdStored_reach_half (c_r := c_r) hD₁ hD₂
  have hb := boxCountC_nn B
  refine ⟨2 * (C₁ + (1 + a)) + boxCountC B, min (min t₁ t₂) (dagT B), by linarith,
    lt_min (lt_min ht₁ ht₂) (dagT_pos B), min_le_right _ _, ?_⟩
  intro P H PrivCoord _ _ PrivVal _ _ P_priv privSite I F A_pass B0 Cc S0 K hB hP ht hn hKo hKh
  subst hB
  obtain ⟨g1, g2, g3, g4⟩ := h1 P H I rfl hP (ht.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨r1, r2⟩ := h2 P H I (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hz : ∀ n, 0 ≤ 1 + H.zClock n := fun n => by linarith [zClock_nonneg P H n]
  have hC : C₁ ≤ C₁ + (1 + a) := by linarith
  have hhalf : ∀ n, 1 / 2 * H.clock n ^ (-10 : ℝ) = H.clock n ^ (-10 : ℝ) / 2 := fun n => by ring
  refine ⟨schedDagData F A_pass B0 Cc (stdStored_ok I c_r D₁ D₂) S0 (ht.trans (min_le_right _ _))
    (fun s x y hy => (r1 s x y hy).trans_eq (hhalf _)) (fun s x y hy => (r2 s x y hy).trans_eq (hhalf _))
    (stdRun_cutBd F A_pass B0 Cc c_r D₁ D₂ S0) (C := C₁ + (1 + a)) (by linarith) ?_ (fun s => ?_)
    (fun s => ?_) (fun n _ => ?_) (fun s => ?_) hKo (by linarith), rfl, rfl⟩
  · exact (log_initCuts ha hn).trans (mul_le_mul_of_nonneg_right (by linarith) (hz _))
  · have h := g1 s
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right hC (hz _))
  · have h := g2 (s.val + 1)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right hC (hz _))
  · have h := g4 n
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right hC (hz _))
  · have h := g3 s.val
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right hC (by positivity))

section Ord

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}

/-- **The sweep data with the event `ordFail`**, from sweep data with the node cuts `dagCutsOf`. -/
theorem ordData_of_dag {K : SweepConsts} (G : SweepDagData P H P_priv privSite K) (B0 : ℕ) (Cc : ℝ)
    {T : StoredData I} (hT : StoredDataOK T) (S0 : Stage0StartData P H)
    (hG : G.dagCuts = dagCutsOf (schedRunLoc F A_pass B0 Cc T S0))
    (ht : H.clock 0 ≤ radT I.B P.Nc P.q) (ht' : H.clock 0 ≤ dagT I.B)
    (h1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ))
    (h2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ))
    {e1 e2 : ResetFun H} {st0 : ℝ → GlobalStageState H.L}
    {bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ}
    (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω → HasRec (st0 E)
      fun x => ⟨eraseExact ((schedRunLoc F A_pass B0 Cc T S0).r0 E x), 1, false⟩)
    (hsnd : ExSound (schedRunLoc F A_pass B0 Cc T S0) e1 e2 st0 bad)
    (hb : TrialFailBound (schedRunLoc F A_pass B0 Cc T S0) e1 e2 st0 bad
      fun s => Real.exp (-K.c_fail * (H.clock (s.val + 1)) ^ (-K.γ_fail))) :
    ∃ G' : SweepDagData P H P_priv privSite K, G'.dagCuts = G.dagCuts ∧ G'.dagBound = G.dagBound ∧
      G'.ordNumFail = ordFail (schedRunLoc F A_pass B0 Cc T S0) :=
  ⟨schedOrdData G B0 Cc hT S0 ht h1 h2 h0 hsnd hb fun ω s y => by
    rw [hG]; exact runTileCuts_sub_dag F A_pass B0 Cc hT S0 ht' ω s y, rfl, rfl, rfl⟩

end Ord

end

end Anderson3D.GapA.Exec
