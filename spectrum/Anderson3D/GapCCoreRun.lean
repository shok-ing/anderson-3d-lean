import Anderson3D.GapCCoreJoin
import Anderson3D.GapCCoreRoot

/-!
# Part C, commit core: the root state of the second reset along the run

* `rootState_run` : `RootState` at every energy off the cuts of the commit, for the displacement
  `secondResetZ (coreRad H K s)` and any stored vector, with start distance
  `budget3 H α Cθ s + clock (s+1) ^ 5000`.
* `exists_start_clockA` : this distance is at most `κ / log (2/t)` for all small `t`.
* `secondNear_of_root` : `SecondNear` from the precision of the box iteration at every `RootState`.
-/

namespace Anderson3D.GapCCore

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapCLegal Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapLoc Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

/-- **The start of the stored iteration is close enough** below a clock which depends on `α`, `Cθ` and
the radius `κ` only. -/
theorem exists_start_clockA {α Cθ κ : ℝ} (hα : 0 < α) (hα1 : α ≤ rootExp) (hCθ : 0 ≤ Cθ)
    (hκ : 0 < κ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      Cθ * (t ^ α * Real.log (2 / t)) + t ^ (5000 : ℕ) ≤ κ / Real.log (2 / t) := by
  have hr1 : α ≤ 1 := by
    have := lagExp_pos; have := lagExp_le_one; unfold rootExp at hα1; linarith
  obtain ⟨t₀, ht₀, -, h⟩ := exists_log_sq_le (K := 1) hα (by positivity : 0 < κ / (Cθ + 2))
  refine ⟨min t₀ (1 / 4), by positivity, min_le_right _ _, fun t ht htt => ?_⟩
  have ht4 := htt.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hℓ := log_two_div_ge ht ht1
  have hx := h t ht (htt.trans (min_le_left _ _))
  rw [one_mul] at hx
  set ℓ := Real.log (2 / t)
  set x := t ^ α with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht.le _
  have h5 : t ^ (5000 : ℕ) ≤ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (hr1.trans (by norm_num))
  have h6 : x * ℓ ≤ 2 * (ℓ ^ 2 * x) := by nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ ℓ)]
  have hℓ0 : 0 < ℓ := by linarith
  rw [le_div_iff₀ hℓ0]
  have hC2 : 0 < Cθ + 2 := by linarith
  calc (Cθ * (x * ℓ) + t ^ (5000 : ℕ)) * ℓ ≤ (Cθ * (x * ℓ) + x) * ℓ :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl h5) hℓ0.le
    _ = Cθ * (ℓ ^ 2 * x) + x * ℓ := by ring
    _ ≤ (Cθ + 2) * (ℓ ^ 2 * x) := by linarith
    _ ≤ (Cθ + 2) * (κ / (Cθ + 2)) := mul_le_mul_of_nonneg_left hx hC2.le
    _ = κ := by field_simp

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  {I : Buf0.Incl P} {π : Buf0.Par}

/-- Installed set of the commit of the stored run. -/
abbrev runV (RL : RunLoc sch) (B0 : ℕ) (C : ℝ) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) (E : ℝ) : Finset (Torus3D H.L) :=
  clrV pre (GapCCore.runNode RL ω s) B0 C (allCuts RL B0 C ω s pre) E

/-- Failed set of the commit of the stored run. -/
abbrev runF (RL : RunLoc sch) (B0 : ℕ) (C : ℝ) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) (E : ℝ) : Finset (Torus3D H.L) :=
  clrF pre (GapCCore.runNode RL ω s) B0 C (allCuts RL B0 C ω s pre) E

/-- The state after the commit and the exact second reset, with stored vector `r₂`. -/
abbrev runNst (RL : RunLoc sch) (B0 : ℕ) (C K : ℝ) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (s : Fin H.m) (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) (E : ℝ)
    (r₂ : {i // i ∈ (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (runV RL B0 C ω s pre E)
      (runF RL B0 C ω s pre E)).activeSet} → ℂ) : GlobalStageState H.L :=
  nst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (runV RL B0 C ω s pre E) (runF RL B0 C ω s pre E)
    (secondResetZ (P := P) (H := H) (coreRad H K s.val) (fullOmegaTrueSign ω) (pre.nextState E)
      (runV RL B0 C ω s pre E) (runF RL B0 C ω s pre E)) r₂

/-- **`RootState` along the run.** -/
theorem rootState_run {P₀ : ScaleParams} {C C₁ K α Cθ t₀ C_ord c_o : ℝ} (hα : α ≤ rootExp)
    (hCθ : 0 ≤ Cθ) (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀)
    (N : CoreNumA P₀ α Cθ t₀ H I π C_ord c_o) (hC : 0 ≤ C) {RL : RunLoc sch}
    (hD : RunLocOK RL P.u P.v) {Qfm : FamPred H PrivCoord PrivVal} (B0 : ℕ)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} (hJ : s.val + 1 ≤ H.J_clear)
    {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    (hb : bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm)) (s.val + 1) ω pre.nextState
      pre.stageCuts) {E : ℝ} (hE : E ∈ Ioo P.u P.v) (hc : E ∉ allCuts RL B0 C ω s pre) (r₂) :
    RootState P H s.val (pre.nextState E) (runNst RL B0 C K ω s pre E r₂)
      (budget3 H α Cθ s.val + H.clock (s.val + 1) ^ (5000 : ℕ)) := by
  have hrc : RecConst pre (GapCCore.runNode RL ω s) := recConst_run hD hb.2.rest.1
  have hsub : clrCuts pre (GapCCore.runNode RL ω s) B0 ⊆ allCuts RL B0 C ω s pre :=
    Finset.subset_union_left
  have hF : E ∉ pre.stageCuts := fun h => hc (hsub (stageCuts_sub_clrCuts h))
  have hbE := (hb.1.1 E hE (by exact_mod_cast hF)).1
  have ht : (pre.nextState E).t = H.clock (s.val + 1) := by rw [hbE.buf.legal.t_eq, hbE.buf.stage_eq]
  obtain ⟨R⟩ := commitRows_of_buf N.num N.h4 (N.entry _) hJ (N.small _) (N.tail _) hb hrc hC hsub hE hc
  have hfr := (clr_geometry (C := C) N.num N.h4 (N.entry _) hJ hb hrc hsub hE hc).2
  have hTT := termBlock_of_poleCuts (C := C) hb.1.2 hrc hsub hE hc
    fun h => hc (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  obtain ⟨X, R_F, C_inv, J, h1, h2, -⟩ := hK P N.par H I π s.val (fullOmegaTrueSign ω) (pre.nextState E)
    _ _ _ _ ((GapC.clock_le_zero H s.val).trans N.clock) R hfr hTT hbE.buf
    (hb.2.room E hE (by exact_mod_cast hF)) (N.rooms s.val)
    (by rw [ht]; exact rootEps_le_budget3 H hα hCθ s.val)
  have hrad : 1 / (K * Real.log (2 / (pre.nextState E).t)) = coreRad H K s.val := by rw [ht]; rfl
  rw [hrad] at J
  have hrule := clrRule (C := C) (leaf := fun _ => True) (N.entry _) hE hrc hsub hc
    fun B hB _ => ⟨compAnchor B, compAnchor_mem (comp_nonempty (Finset.mem_filter.mp hB).1),
      compAnchor B, by
        rw [ResetGeom.torusL1Dist_self, Nat.cast_zero, ht]
        exact Real.rpow_nonneg (H.clock_pos _).le _, trivial⟩
  obtain ⟨Q⟩ := hrule
  exact rootState_of_core N.num hJ hbE (clrInstall_std Q ht N.h4) (N.rooms s.val) X J h1 h2 r₂

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- The exact value at the root, at an active site. -/
lemma runNst_rExact {RL : RunLoc sch} {B0 : ℕ} {C K : ℝ} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {s : Fin H.m} {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val} {E : ℝ} (r₂)
    (i : {i // i ∈ (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (runV RL B0 C ω s pre E)
      (runF RL B0 C ω s pre E)).activeSet}) :
    ((runNst RL B0 C K ω s pre E r₂).site i.1).rExact =
      ((cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (runV RL B0 C ω s pre E)
        (runF RL B0 C ω s pre E)).site i.1).rExact +
        secondResetZ (P := P) (H := H) (coreRad H K s.val) (fullOmegaTrueSign ω) (pre.nextState E)
          (runV RL B0 C ω s pre E) (runF RL B0 C ω s pre E) i := by
  dsimp only [runNst, nst, updateActiveR]
  exact dite_eq_left i.2

/-- **`SecondNear` from the precision at every `RootState`**: `X` is the statement about the box
iteration of the stored run, with the old stored values as start. -/
theorem secondNear_of_root {P₀ : ScaleParams} {C C₁ K α Cθ t₀ C_ord c_o : ℝ} (hα : α ≤ rootExp)
    (hCθ : 0 ≤ Cθ) (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀)
    (N : CoreNumA P₀ α Cθ t₀ H I π C_ord c_o) (hC : 0 ≤ C) {RL : RunLoc sch}
    (hD : RunLocOK RL P.u P.v) {Qfm : FamPred H PrivCoord PrivVal} (B0 : ℕ)
    (X : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm)) (s.val + 1) ω pre.nextState
        pre.stageCuts →
      ∀ E ∈ Ioo P.u P.v, E ∉ allCuts RL B0 C ω s pre → ∀ r₂,
        RootState P H s.val (pre.nextState E) (runNst RL B0 C K ω s pre E r₂)
          (budget3 H α Cθ s.val + H.clock (s.val + 1) ^ (5000 : ℕ)) →
        ∀ i ∈ (runNst RL B0 C K ω s pre E r₂).activeSet,
          ‖mid2Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E i -
            ((runNst RL B0 C K ω s pre E r₂).site i).rExact‖ ≤ H.clock (s.val + 1) ^ (5000 : ℕ)) :
    SecondNear RL B0 C K (bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))) := by
  intro ω s hJ pre hb E hE hc V F i
  have hc' : E ∉ allCuts RL B0 C ω s pre := by exact_mod_cast hc
  have hroot := rootState_run hα hCθ hK N hC hD B0 hJ hb hE hc' (fun _ => 0)
  have h := X ω s hJ pre hb E hE hc' (fun _ => 0) hroot i.1 i.2
  rw [runNst_rExact (fun _ => 0) i, ← hroot.t_eq] at h
  exact h

end

end Anderson3D.GapCCore
