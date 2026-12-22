import Anderson3D.GapCRowHeat
import Anderson3D.GapCRowCore
import Anderson3D.GapCGlueClear

/-!
# Part C, rows after a commit, part 10: `CommitRows` for the installed set of the glue

* `lattice_size` : the size condition of `CommitRows` follows from `L ≥ t_m^{-20}`.
* `commitRows_of_clr` : `CommitRows` for `V = clrV`, `F = clrF` (cuts `U ⊇ clrCuts`) along the run.
  The remaining hypotheses are the replay clauses, the uniform smallness, and the collapsed metric
  after the commit (`GapCLegal.cover_metric`).
* `termBlock_unit` : the terminal block of the committed state off its poles (`hTT_comm`).
-/

namespace Anderson3D.GapCRow

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.AdaptiveHeat
open Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.ResetGeom Anderson3D.Multiscale Anderson3D.GapB Anderson3D.GapBIn
open Anderson3D.GapCGlue Anderson3D.GapALegal Anderson3D.GapCLegal
open AndersonTools AndersonTools.Freedman

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The box of `CommitRows.size` fits into the torus. -/
lemma lattice_size {k : ℕ} (hk : k ≤ H.m) (hok : HeatEntryClockOK P (H.clock k)) :
    4 * (Nat.ceil (2 * (P.C_met * H.clock k ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L := by
  obtain ⟨ht4, -, -, hmet, -⟩ := hok
  have ht := H.clock_pos k
  have htm := H.clock_pos H.m
  have hle : H.clock H.m ≤ H.clock k := clock_antitone H hk
  have h20 : H.clock H.m ^ (-20 : ℝ) ≤ (H.L : ℝ) := H.hL_ge_tm20
  have h1 : H.clock k ^ (-20 : ℝ) ≤ H.clock H.m ^ (-20 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos htm hle (by norm_num)
  have hX := (rpow_four_facts ht ht4).1
  have h2 : 256 * H.clock k ^ (-4 : ℝ) ≤ H.clock k ^ (-20 : ℝ) := by
    calc 256 * H.clock k ^ (-4 : ℝ) ≤ H.clock k ^ (-4 : ℝ) * H.clock k ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right hX (by linarith)
      _ = H.clock k ^ (-8 : ℝ) := by rw [← Real.rpow_add ht]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht (by linarith) (by norm_num)
  have h3 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * (P.C_met * H.clock k ^ (-(103 / 100 : ℝ))) by
    have := P.hCmet_pos; positivity)).le
  have h4 : ((4 * (Nat.ceil (2 * (P.C_met * H.clock k ^ (-(103 / 100 : ℝ)))) + 2) + 2 : ℕ) : ℝ) <
      (H.L : ℝ) := by
    push_cast; linarith
  exact_mod_cast h4

/-- The clock conditions depend on the numeric constants only. -/
lemma clockOK_congr {P₀ P : ScaleParams} (N : NumEq P₀ P) {t : ℝ} (h : HeatEntryClockOK P₀ t) :
    HeatEntryClockOK P t := by
  unfold HeatEntryClockOK clearingRPad at h ⊢
  rw [N.c_r, N.C_r, N.c_A, N.C_A, N.M_aux, N.C_met]
  exact h

/-- **All smallness conditions of the commit rows below one uniform clock.** -/
theorem exists_commit_thresh (P₀ : ScaleParams) {C_out C₀ C_D κ ρ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 3 / 4)
    (hρ : ρ < P₀.ρ_shift) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ P : ScaleParams, NumEq P₀ P → ∀ t : ℝ, 0 < t → t ≤ t₀ →
      HeatEntryClockOK P t ∧ RowSmall P t ∧ RowTail P t ∧ Margins P C_out C₀ C_D κ ρ t := by
  obtain ⟨a, ha, -, h1⟩ := exists_heatEntry_thresh P₀
  obtain ⟨b, hb, hb4, h2⟩ := exists_row_thresh P₀.hcr_pos P₀.hCmet_pos.le
  obtain ⟨c, hc, -, h3⟩ := exists_margins P₀ (C_out := C_out) (C₀ := C₀) (C_D := C_D) hκ0 hκ hρ
  refine ⟨min a (min b c), by positivity, (min_le_right _ _).trans ((min_le_left _ _).trans hb4),
    fun P N t ht htt => ?_⟩
  simp only [le_min_iff] at htt
  have hok := clockOK_congr N (h1 ht htt.1)
  obtain ⟨g1, g2⟩ := h2 P N.c_r.ge N.C_met.le t ht htt.2.1 hok
  exact ⟨hok, g1, g2, h3 P N t ht htt.2.2⟩

/-- **`hTT_comm`** off the terminal poles of the committed state. -/
lemma termBlock_unit {L : ℕ} [NeZero L] {σ : ℝ} {η : Torus3D L → Bool} {st : GlobalStageState L}
    {V F : Finset (Torus3D L)} (h : st.E ∉ termPoles (cst σ η st V F)) :
    IsUnit (termBlockReal (cst σ η st V F)).det := (termBlock_isUnit_off_poles _).2 h

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {privSite : PrivCoord → Torus3D H.L}
  {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
  {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}

/-- **`CommitRows` for the installed and failed sets of the glue.** -/
theorem commitRows_of_clr (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre node) {B0 : ℕ}
    {C : ℝ} (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))
    {s : Fin H.m} {ω : FullOmega H.L H.m PrivCoord PrivVal} (hJ : s.val + 1 ≤ H.J_clear)
    {U : Finset ℝ} (hsub : clrCuts (pre ω s) (node ω s) B0 ⊆ U) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hEU : E ∉ U) (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) (hC : 0 ≤ C)
    (hS : RowSmall P (H.clock (s.val + 1))) (hT : RowTail P (H.clock (s.val + 1)))
    (hmet : ∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 - P.C_met * H.clock (s.val + 1) ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L (applySimultaneousCommit ((pre ω s).nextState E) P.σ (fullOmegaTrueSign ω)
          (clrV (pre ω s) (node ω s) B0 C U E) (clrF (pre ω s) (node ω s) B0 C U E)).terminalSet x y) :
    Nonempty (CommitRows P H (fullOmegaTrueSign ω) ((pre ω s).nextState E)
      (clrV (pre ω s) (node ω s) B0 C U E) (clrF (pre ω s) (node ω s) B0 C U E) (fun _ => True)
      (cOut P C)) := by
  have hF : E ∉ (pre ω s).stageCuts := fun h => hEU (hsub (stageCuts_sub_clrCuts h))
  have hU : ∀ y, E ∉ node ω s y := fun y h => hEU (hsub (node_sub_clrCuts y h))
  have hrc : RecConst (pre ω s) (node ω s) := hrep.cell_const ω s hJ
  have hV : clrV (pre ω s) (node ω s) B0 C U E = runV pre node B0 C ω s E :=
    clrV_eq hrc hsub hE hEU
  have hFe : clrF (pre ω s) (node ω s) B0 C U E = runF pre node B0 C ω s E :=
    clrF_eq hrc hsub hE hEU
  obtain ⟨hst, hleg⟩ := (pre ω s).legal_next E hE hF
  have ht : ((pre ω s).nextState E).t = H.clock (s.val + 1) := by rw [hleg.t_eq, hst]
  rw [hV, hFe] at hmet ⊢
  refine commitRows_of_run hrep hok hE hF hlam hsmall hC hJ hU (fun B hB _ => ?_) (ht ▸ hS) (ht ▸ hT)
    (by rw [ht]; exact lattice_size s.isLt (hok s hJ)) (by rw [ht]; exact hmet)
  exact ⟨compAnchor B, compAnchor_mem (comp_nonempty (Finset.mem_filter.mp hB).1), compAnchor B, by
    rw [torusL1Dist_self, Nat.cast_zero, ht]
    exact Real.rpow_nonneg (H.clock_pos _).le _, trivial⟩

end

end Anderson3D.GapCRow
