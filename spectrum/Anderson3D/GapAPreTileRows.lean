import Anderson3D.GapAPreVol
import Anderson3D.GapAJoinRows
import Anderson3D.GapALegalRowInput
import Anderson3D.GapALegalFormLegal

/-!
# Part A, prefix legality: the rows, the geometry and the path before a tile of the concrete schedule

* `TileClock`, `exists_tileClock`: smallness of the clock used at one tile, besides `RowSmall`.
* `colour_before`: a tile processed before `j` that tests a site at distance `≤ t^-3` from the
  tested region of tile `j` has a smaller colour.
* `rowsBefore_sched`: `RowsBefore` at the accumulator before tile `j`, for both configurations.
* `tileFits_sched`: `TileFits` for the explicit row constants.
* `acc_abs`, `pre_aux_abs`: the field at the auxiliary sites of an accumulator.
* `sweepPath_before`: the step path up to tile `j`, from facts about the tiles before `j`.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Topology
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale AndersonTools Filter

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ### The clock -/

/-- Smallness of the clock at one tile. `CT` is the tile constant, `Ap` the passive cap. -/
structure TileClock (P : ScaleParams) (CT Ap t : ℝ) : Prop where
  colour : t ^ P.d_col ≤ 1 / 5
  defect : ((P.Nc : ℝ) + 1) * t ^ (1 / 2 : ℝ) ≤ 1 / 4 * t ^ colorDefectExp P 0
  vol : CT * t ^ (20 : ℝ) ≤ 1 / 2
  pass : 12 * Ap * t ≤ 2
  lag : 33000 * t ^ Freedman.sPar ≤ t ^ Freedman.aStarPar

/-- **`TileClock` below one clock**, which depends on `d_col`, `N_c`, the tile constant and `A_pass`
only. -/
theorem exists_tileClock (d : ℝ) (Nc : ℕ) (CT Ap : ℝ) (hd : 0 < d) (hCT : 0 ≤ CT) (hAp : 0 ≤ Ap) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (t : ℝ), P.d_col = d → P.Nc = Nc → 0 < t → t ≤ t₀ →
      TileClock P CT Ap t := by
  have hD : (0 : ℝ) < 1 / 2 - (Freedman.deltaPar / 2 + Freedman.etaPar / 4) := by
    unfold Freedman.deltaPar Freedman.etaPar; norm_num
  have hA : (0 : ℝ) < Freedman.sPar - Freedman.aStarPar := by
    unfold Freedman.aStarPar Freedman.sPar; norm_num
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ d ≤ 1 / 5 ∧
      t ^ (1 / 2 - (Freedman.deltaPar / 2 + Freedman.etaPar / 4)) ≤ 1 / (4 * ((Nc : ℝ) + 1)) ∧
      t ^ (20 : ℝ) ≤ 1 / (2 * (CT + 1)) ∧ t ^ (1 : ℝ) ≤ 1 / (6 * (Ap + 1)) ∧
      t ^ (Freedman.sPar - Freedman.aStarPar) ≤ 1 / 33000 := by
    filter_upwards [clk_pow_small hd (ε := 1 / 5) (by norm_num),
      clk_pow_small hD (ε := 1 / (4 * ((Nc : ℝ) + 1))) (by positivity),
      clk_pow_small (y := 20) (by norm_num) (ε := 1 / (2 * (CT + 1))) (by positivity),
      clk_pow_small one_pos (ε := 1 / (6 * (Ap + 1))) (by positivity),
      clk_pow_small hA (ε := 1 / 33000) (by norm_num)] with t h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨t₁, ht₁, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 key
  refine ⟨t₁ / 2, half_pos ht₁, fun P t hPd hPN ht htt => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h ⟨ht, lt_of_le_of_lt htt (half_lt_self ht₁)⟩
  have e0 : colorDefectExp P 0 = Freedman.deltaPar / 2 + Freedman.etaPar / 4 := by
    unfold colorDefectExp; simp
  refine ⟨by rw [hPd]; exact h1, ?_, ?_, ?_, ?_⟩
  · have hp := Real.rpow_pos_of_pos ht (Freedman.deltaPar / 2 + Freedman.etaPar / 4)
    have e1 : t ^ (1 / 2 : ℝ) = t ^ (1 / 2 - (Freedman.deltaPar / 2 + Freedman.etaPar / 4)) *
        t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 4) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [e0, e1, hPN, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  · rw [le_div_iff₀ (by positivity)] at h3
    have := Real.rpow_nonneg ht.le (20 : ℝ)
    nlinarith
  · rw [Real.rpow_one, le_div_iff₀ (by positivity)] at h4
    nlinarith
  · have e1 : t ^ Freedman.sPar = t ^ (Freedman.sPar - Freedman.aStarPar) * t ^ Freedman.aStarPar := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hp := Real.rpow_pos_of_pos ht Freedman.aStarPar
    rw [e1]
    nlinarith

/-! ### Rows before a tile -/

section Concrete

variable {CD : ℝ} {hCD : 0 ≤ CD}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  {s : Fin H.m} {ω : FullOmega H.L H.m PrivCoord PrivVal}
  {d : ∀ k, TileDecision (sched F A_pass signOf s) k} {st0 : GlobalStageState H.L}

/-- **Colours before tile `j`.** -/
theorem colour_before (ht : H.clock s.val ≤ schedTstar I.B) {j : ℕ}
    (hj : j < (sched F A_pass signOf s).order.length) (aux : Bool) {i x : Torus3D H.L}
    (hx : x ∈ (I.cfg s (sched F A_pass signOf s).order[j] aux).Q_test)
    (hix : (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ (H.clock s.val) ^ (-3 : ℝ)) :
    ∀ k < j, i ∈ runTest (sched F A_pass signOf s) d k →
      runCol (sched F A_pass signOf s) k < (I.color s (sched F A_pass signOf s).order[j]).val := by
  intro k hkj hik
  have hk : k < (sched F A_pass signOf s).order.length := hkj.trans hj
  have hle : I.color s (sched F A_pass signOf s).order[k] ≤
      I.color s (sched F A_pass signOf s).order[j] :=
    List.pairwise_iff_getElem.1 (sched_order_colour F A_pass signOf s) k j hk hj hkj
  have hcol : runCol (sched F A_pass signOf s) k =
      (I.color s (sched F A_pass signOf s).order[k]).val := by
    unfold runCol; rw [dite_eq_left hk]; rfl
  rw [hcol]
  refine lt_of_le_of_ne hle fun he => ?_
  have hne : (sched F A_pass signOf s).order[k] ≠ (sched F A_pass signOf s).order[j] := fun h' =>
    absurd (((sched_valid F A_pass signOf s).order_nodup.getElem_inj_iff (hi := hk) (hj := hj)).1 h')
      (by omega)
  have h1 := runTest_sub_ordTest F A_pass signOf s d k hik
  rw [ordTest, dite_eq_left (show k < (colourOrder (I.color s)).length from hk)] at h1
  have sub : ∀ (k : Fin (I.grid s).nT) (aux : Bool), (I.cfg s k aux).Q_test ⊆ (I.cfg s k aux).Q_1 :=
    fun k aux => (I.cfg s k aux).htest_sub_Q0.trans (I.cfg s k aux).hQ0_sub_Q1
  have h2 := I.Q1_sep ht hne (Fin.ext he) (sub _ _ h1) (sub _ _ hx)
  have ht0 := H.clock_pos s.val
  have h3 : (H.clock s.val) ^ (-3 : ℝ) ≤ (H.clock s.val) ^ (-5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 (H.clock_le_one _) (by norm_num)
  have h4 := Real.rpow_pos_of_pos ht0 (-5 : ℝ)
  linarith

variable {hC : 0 ≤ schedC I.B} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp}

/-- **Weighted defect before tile `j`** at the rows within `t^-3` of its tested region. -/
theorem defect_before {d' : ∀ k, TileDecision (sched F A_pass signOf s) k}
    (hS : RowSmall (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
    (h : RunInputs (sched F A_pass signOf s) ω d' st0
      (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      4096 (rowRd (H.clock s.val)) (3 / 4 * H.clock s.val ^ (1 + Freedman.deltaPar)) P.C_sp)
    (hc : TileClock P (schedC I.B) A_pass (H.clock s.val)) (ht : H.clock s.val ≤ schedTstar I.B)
    {j : ℕ} (hj : j < (sched F A_pass signOf s).order.length) (aux : Bool) {i x : Torus3D H.L}
    (hi : i ∈ (runM (sched F A_pass signOf s) ω d' st0 j).act)
    (hx : x ∈ (I.cfg s (sched F A_pass signOf s).order[j] aux).Q_test)
    (hix : (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ (H.clock s.val) ^ (-3 : ℝ)) :
    (runM (sched F A_pass signOf s) ω d' st0 j).S2 i ≤
      H.clock s.val ^ colorDefectExp P (I.color s (sched F A_pass signOf s).order[j]).val := by
  have hT := rowTails_of_rowSmall hS
  have ht0 := H.clock_pos s.val
  have ht1 := H.clock_le_one s.val
  have hh : 0 < H.clock s.val ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht0 _
  set l := (I.color s (sched F A_pass signOf s).order[j]).val with hl
  have hlN : (l : ℝ) ≤ P.Nc := by exact_mod_cast (Fin.is_lt _).le
  refine h.sweep.defect_colour_pow P hc.colour (fun i hi => ?_) (runCol (sched F A_pass signOf s))
    (ε := H.clock s.val ^ (1 / 2 : ℝ)) hh.le (sched_runDisjoint F A_pass signOf s d' ht)
    (fun k _ => add_le_add le_rfl hT.convS) (m := j) hj.le hi (colour_before ht hj aux hx hix) ?_
  · have hi' : i ∈ st0.activeSet := by rw [← h.matches_in.act_eq]; exact hi
    exact (h.matches_in.U_eq hi').trans (h.reset i hi')
  · have h1 : (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)).KS *
        h.sweep.tau ≤ H.clock s.val ^ (2 : ℝ) := hT.tailS
    have h2 : H.clock s.val ^ (2 : ℝ) ≤ H.clock s.val ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    have h3 : H.clock s.val ^ colorDefectExp P 0 ≤ H.clock s.val ^ colorDefectExp P l :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) P.hd_col_pos.le
        unfold colorDefectExp; push_cast; linarith)
    have h4 := mul_le_mul_of_nonneg_right hlN hh.le
    have h5 := hc.defect
    change (l : ℝ) * H.clock s.val ^ (1 / 2 : ℝ) + _ ≤ 1 / 4 * H.clock s.val ^ colorDefectExp P l
    linarith

/-- Constant of the entering rows. It involves neither `q`, `σ` nor a clock. -/
def cRows (P : ScaleParams) : ℝ := 2 * (1 + 1) + 2 * (P.C_sp + 2)

/-- **`RowsBefore` at the accumulator before tile `j`**, for both configurations of the tile. -/
theorem rowsBefore_sched {d' : ∀ k, TileDecision (sched F A_pass signOf s) k}
    (hS : RowSmall (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
    (h : RunInputs (sched F A_pass signOf s) ω d' st0
      (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      4096 (rowRd (H.clock s.val)) (3 / 4 * H.clock s.val ^ (1 + Freedman.deltaPar)) P.C_sp)
    (hc : TileClock P (schedC I.B) A_pass (H.clock s.val)) (ht : H.clock s.val ≤ schedTstar I.B)
    {j : ℕ} (hj : j < (sched F A_pass signOf s).order.length) (aux : Bool) :
    RowsBefore (I.cfg s (sched F A_pass signOf s).order[j] aux) (cRows P)
      (runM (sched F A_pass signOf s) ω d' st0 j) := by
  have hE := h.entry_all j hj.le
  have hact : (runM (sched F A_pass signOf s) ω d' st0 j).act =
      (prefixAccM (sched F A_pass signOf s) ω d' st0 j).st.activeSet := ofAcc_act _ _ _
  have ht0 := H.clock_pos s.val
  have ht1 := H.clock_le_one s.val
  have hC1 : (3 : ℝ) ≤ cRows P := by unfold cRows; linarith
  set l := (I.color s (sched F A_pass signOf s).order[j]).val with hl
  have h3 : (1 : ℝ) ≤ H.clock s.val ^ (-3 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hq hi => ?_, fun i hi hq hx => ?_,
    fun i hi k hk hik => ?_⟩
  · rw [hact] at hi
    refine (hE.lag_le i hi).trans (hS.lag.trans (hc.lag.trans ?_))
    exact le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _) (by linarith)
  · rw [hact] at hi
    refine (hE.fourth_le i hi).trans (hS.fourth.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht0.le _)
  · have h1 := defect_before hS h hc ht hj aux hi hq (by
      rw [OrdinaryTile.torusLinfDist_self, Nat.cast_zero]; linarith)
    refine h1.trans ?_
    have h2 : H.clock s.val ^ colorDefectExp P l ≤ H.clock s.val ^ (colorDefectExp P l - P.d_col) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith [P.hd_col_pos])
    have h4 := Real.rpow_nonneg ht0.le (colorDefectExp P l - P.d_col)
    change _ ≤ 2 * H.clock s.val ^ (colorDefectExp P l - P.d_col)
    linarith
  · obtain ⟨x, hxq, hxd⟩ := hx
    refine (defect_before hS h hc ht hj aux hi hxq hxd).trans ?_
    have h4 := Real.rpow_nonneg ht0.le (colorDefectExp P l)
    change _ ≤ cRows P * H.clock s.val ^ colorDefectExp P l
    nlinarith
  · rw [hact] at hi hk
    refine (hE.pair_le i hi k hk hik).trans (hS.pair.trans ?_)
    unfold cRows; linarith

/-- **`TileFits` for a tile of the schedule.** -/
theorem tileFits_sched {Rv η : ℝ}
    (hS : RowSmall (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
    (hc : TileClock P (schedC I.B) A_pass (H.clock s.val)) (hA : 1 ≤ A_pass)
    (hAg : (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass)
    (hAw : (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass)
    (hD : 2 * H.lam + 2 * cShift P (P.C_A + 3) * Real.sqrt (H.clock s.val) ≤ CD)
    (hcs : CoordSmall P H η) (k : Fin (I.grid s).nT) (aux : Bool)
    (hT : TileSmall (I.cfg s k aux) A_pass (P.C_A + 3)) (hc1 : ConvSmall (I.cfg s k aux) Rv η) :
    TileFits (I.cfg s k aux) (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      A_pass (P.C_A + 2) Rv η := by
  have ht0 := H.clock_pos s.val
  have ht1 := H.clock_le_one s.val
  have hCA := C_A_pos P
  have e3 : P.C_A + 2 + 1 = P.C_A + 3 := by ring
  have hp : ∀ {a b : ℝ}, a ≤ b → H.clock s.val ^ b ≤ H.clock s.val ^ a := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hab
  have ea : Freedman.aStarPar ≤ 1 / 2 := by unfold Freedman.aStarPar Freedman.sPar; norm_num
  have eδ : 1 + Freedman.deltaPar ≤ 2 := by unfold Freedman.deltaPar; norm_num
  have er : colorDefectExp P (I.color s k).val ≤ 1 / 2 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (I.color s k).val) P.hd_col_pos.le
    have h2 : Freedman.deltaPar / 2 + Freedman.etaPar / 4 ≤ 1 / 2 := by
      unfold Freedman.deltaPar Freedman.etaPar; norm_num
    unfold colorDefectExp; linarith
  obtain ⟨hτ, t1, t2, t3, t4⟩ := hS.tail _ (Or.inr rfl)
  have h21 : H.clock s.val ^ (2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by norm_num)
  exact
    { A_ge := hA
      A_diag := hS.green.trans hAg
      A_pair := hS.pass.trans hAw
      C0_nn := by linarith
      L_big := side_large s.isLt.le hS
      K0_test := I.K0_sub_test s k aux
      buf := fun i hi z hz => by
        have h1 := I.notMem_Qtest_nat s k aux hi hz
        have h2 : (buf5 H s.val : ℝ) ≤ dR i z := by
          unfold dR
          exact_mod_cast h1.le.trans (torusLinfDist_le_torusL1Dist H.L i z)
        exact (le_buf5 H s.val).trans h2
      coord := hcs
      tile := by rw [e3]; exact hT
      conv := hc1
      rows :=
        { t_eq := rfl
          c_le := row_c_le s.val
          MA := le_rfl
          rho := row_CA.1
          rho' := row_CA.2
          BD := by rw [e3]; exact hD
          Aout := by
            have hc0 := (rowParOf P (schedC I.B) CD A_pass hC hCD hA0).c₀_pos
            have hc12 := (rowParOf P (schedC I.B) CD A_pass hC hCD hA0).c₀_le
            change 2 * A_pass ≤ 2 / ((rowParOf P (schedC I.B) CD A_pass hC hCD hA0).c₀ *
              H.clock s.val) + A_pass
            have h1 : A_pass ≤ 2 / ((rowParOf P (schedC I.B) CD A_pass hC hCD hA0).c₀ *
                H.clock s.val) := by
              rw [le_div_iff₀ (mul_pos hc0 ht0)]
              have h2 := mul_le_mul_of_nonneg_right hc12 (mul_nonneg hA0 ht0.le)
              have h3 := hc.pass
              nlinarith
            linarith
          N := (I.cfg s k aux).hK0_card
          diam := fun a ha b hb => by
            have h1 := I.K0_diam s k aux a ha b hb
            have h2 : dR a b ≤ 3 * (ResetGeom.torusLinfDist H.L a b : ℝ) := by
              unfold dR; exact_mod_cast torusL1Dist_le_three_mul_linf H.L a b
            exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) }
      tail :=
        { U := t1.trans (hp (by linarith))
          H4 := t2.trans (hp eδ)
          S2 := t3.trans (hp (show (I.cfg s k aux).rExp ≤ 2 from er.trans (by norm_num)))
          W := by
            have key : ∀ w x : ℝ, 0 ≤ w * x → 2 * w * x ≤ 1 → w * x ≤ 1 := fun w x h1 h2 => by
              rw [mul_assoc] at h2; linarith
            exact key _ _ (mul_nonneg (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0)
              (clkOf H s.val)).KW_nonneg hτ) (t4.trans h21) }
      convErr :=
        { U := hS.convU.trans (hp ea)
          H4 := hS.convH.trans (hp eδ)
          S2 := hS.convS.trans (hp er)
          W := hS.convW.trans h21 } }

end Concrete

/-! ### The field at auxiliary sites -/

section Aux

variable {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {st0 : GlobalStageState H.L}
  {τ τ' hz : Torus3D H.L → Bool} {j : ℕ} {acc : SweepAccM H.L sch.nT}

/-- The preconversion moves the field by at most one. -/
lemma conv_field {l : ℕ} {T : TileConfig P H s l} {R η : ℝ} (hconv : ConvSmall T R η) :
    5 / 2 * (R * H.clock s) ≤ 1 ∧ H.lam ≤ 1 := by
  have ht := H.clock_pos s
  have hsq := Real.mul_self_sqrt ht.le
  have h7 := Real.sqrt_nonneg (H.clock s)
  have h8 : 5 / 2 * R * Real.sqrt (H.clock s) ≤ 1 := hconv.a
  have h9 : Real.sqrt (H.clock s) ≤ 1 := Real.sqrt_le_one.2 (H.clock_le_one s)
  refine ⟨?_, by nlinarith [hconv.hR, hconv.small, GapAPre.lam_nonneg H]⟩
  calc _ = (5 / 2 * R * Real.sqrt (H.clock s)) * Real.sqrt (H.clock s) := by
        linear_combination (-(5 / 2 * R)) * hsq
    _ ≤ 1 * 1 := mul_le_mul h8 h9 h7 zero_le_one
    _ = 1 := one_mul 1

/-- **The field at every survivor of an accumulator** is bounded, pending or not. `M` bounds it at
the start of the stage. -/
theorem acc_abs {l : ℕ} (T : TileConfig P H s l) {R₀ R η M : ℝ} (hcs : CoordSmall P H η)
    (hconv : ConvSmall T R (2 * η)) (hrm : SweepRoomSmall P H R₀ R) (h0 : StageSites P H s R₀ η st0)
    (hM : ∀ i ∈ st0.activeSet, |(st0.site i).a| ≤ M)
    (hI : SwInv sch st0 τ τ' hz j acc) (v : Torus3D H.L) (hv : (acc.st.site v).kind ≠ .terminal) :
    |(acc.st.site v).a| ≤ M + P.C_A + 3 := by
  have hη := hcs.eta
  have hs := T.hs_lt
  have hCA := C_A_pos P
  have hR0R : R₀ ≤ R := by linarith [hrm.room]
  obtain ⟨g5, hl1⟩ := conv_field hconv
  have ht := H.clock_pos s
  have hw : Real.sqrt (P.w * H.clock s) ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    have h1 : P.w ≤ 1 := by unfold ScaleParams.w; linarith [P.hq0]
    have h2 := mul_le_mul_of_nonneg_right h1 ht.le
    linarith [H.clock_le_one s]
  have hw0 := Real.sqrt_nonneg (P.w * H.clock s)
  have hS := hI v
  revert hS hv
  generalize acc.st.site v = cur
  generalize acc.mass v = m
  intro hv hS
  have hnt := hS.e_nonterm hv
  have hMv := hM v (by simpa [GlobalStageState.activeSet] using hnt)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hMv
  have h1 := h0.site v hnt
  cases hS with
  | old hk m => exact absurd hk hv
  | fresh hk ht p hp =>
    change |(st0.site v).a| ≤ _
    linarith
  | coup hk ht p hl =>
    change |Anderson3D.signVal (xor (τ v) (xor (τ v) (τ' v))) *
      Replay.reportMag P.σ P.q H.m (s + 1)| ≤ _
    have h2 := abs_reportVal_le H hs (Nat.succ_le_of_lt hs) (xor (τ v) (xor (τ v) (τ' v)))
    unfold Replay.reportVal at h2
    linarith
  | aux hk ht' ξ p hp =>
    change |(auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ).a| ≤ _
    by_cases hkc : (st0.site v).kind = .coupled
    · have ha : |(st0.site v).a| ≤ H.lam := by
        rw [h1.rep hkc]
        refine abs_reportVal_le H hs ?_ _
        rw [h0.clock v hnt]; exact hs.le
      obtain ⟨g1, g2, g3, -⟩ := preconvert_bounds hconv.hR hconv.small s (st0.site v) hkc
        ((h0.stored v hkc).trans hR0R) ha
      have g4 := auxUpd_a_sub (P := P) (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ
        (by linarith)
      have g6 : (preconvertSite (H.clock s) (st0.site v)).ℓ * Real.sqrt (P.w * H.clock s) ≤
          3 / 2 * 1 := mul_le_mul g2 hw hw0 (by norm_num)
      have g7 := abs_sub_abs_le_abs_sub (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ).a
        (preconvertSite (H.clock s) (st0.site v)).a
      have g8 := abs_sub_abs_le_abs_sub (preconvertSite (H.clock s) (st0.site v)).a (st0.site v).a
      linarith
    · have hka : (st0.site v).kind = .auxiliary := by
        cases hx : (st0.site v).kind with
        | terminal => exact absurd hx hk
        | coupled => exact absurd hx hkc
        | auxiliary => rfl
      rw [preconvertSite_of_ne _ _ hkc]
      have hℓ := h1.ell_nn hka
      have hℓ2 : (st0.site v).ℓ ≤ P.C_A := by
        have h5 := h1.A_hi
        unfold siteAv at h5
        rw [ite_eq_right hkc, Complex.norm_of_nonneg hℓ] at h5
        linarith
      have g4 := auxUpd_a_sub (P := P) (H.clock s) (st0.site v) ξ hℓ
      have g6 : (st0.site v).ℓ * Real.sqrt (P.w * H.clock s) ≤ P.C_A * 1 :=
        mul_le_mul hℓ2 hw hw0 hCA.le
      have g7 := abs_sub_abs_le_abs_sub (auxUpd P (H.clock s) (st0.site v) ξ).a (st0.site v).a
      linarith
  | term hk sd h1 h3 m => exact absurd h1 hv

/-- The field at the auxiliary sites after the preconversion of the trial. -/
theorem pre_aux_abs {l : ℕ} {T : TileConfig P H s l} {R η C0 X : ℝ} {σ₀ : Torus3D H.L → Bool}
    {st1 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ} (hconv : ConvSmall T R η)
    (hE : EntrySites T R η C0 σ₀ st1 mass0) (hX : 2 ≤ X)
    (ha : ∀ v, (st1.site v).kind ≠ .terminal → |(st1.site v).a| ≤ X) (v : Torus3D H.L)
    (hv : (preSiteM T st1 mass0 v).kind = .auxiliary) : |(preSiteM T st1 mass0 v).a| ≤ X := by
  have hs := T.hs_lt
  have hv0 : (st1.site v).kind ≠ .terminal := fun h' => by
    rw [(preSiteM_terminal T st1 mass0 v).2 h'] at hv; cases hv
  by_cases hk : (st1.site v).kind = .coupled
  · unfold preSiteM at hv ⊢
    split_ifs at hv ⊢ with hp
    · have hsl : v ∈ T.slotList := by
        unfold TileConfig.preconvSet at hp
        split_ifs at hp <;> exact List.mem_toFinset.mp (Finset.mem_inter.mp hp).1
      rw [(hE.slot v hsl hv0).1, one_mul]
      have h1 := hE.site v hv0
      have hab : |(st1.site v).a| ≤ H.lam := by
        rw [h1.rep hk]
        refine abs_reportVal_le H hs ?_ _
        rw [(hE.slot v hsl hv0).2]; exact hs.le
      obtain ⟨-, -, g3, -⟩ := preconvert_bounds hconv.hR hconv.small s (st1.site v) hk
        (hE.stored v hk) hab
      obtain ⟨g5, hl1⟩ := conv_field hconv
      have g8 := abs_sub_abs_le_abs_sub (preconvertSite (H.clock s) (st1.site v)).a (st1.site v).a
      change |(preconvertSite (H.clock s) (st1.site v)).a| ≤ X
      linarith
    · rw [hk] at hv; cases hv
  · unfold preSiteM
    split_ifs with hp
    · rw [preconvertSite_of_ne _ _ hk]; exact ha v hv0
    · exact ha v hv0

end Aux

/-! ### The path before a tile -/

section Path

variable {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {ω : Ω} {st0 : GlobalStageState H.L}
  {d : ∀ k, TileDecision sch k} {τ τ' hz : Torus3D H.L → Bool}

/-- **The step path up to tile `j`** (`GapALegalForm.sweepSeq_path`), from the site invariant and the
commitment of the tiles before `j` only. -/
theorem sweepPath_before {c : SiteConst} (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma)
    (hV : SweepScheduleValid sch) {j : ℕ} (hj : j ≤ sch.order.length)
    (hI : ∀ i < j, SwInv sch st0 τ τ' hz i (prefixAccM sch ω d st0 i))
    (hal : ∀ i (hi : i < sch.order.length), i < j → (d sch.order[i]).accept = true →
      (mainEndM sch ω (prefixAccM sch ω d st0 i) sch.order[i]).spatialAlarm = false)
    (hre : ∀ i (hi : i < sch.order.length), i < j → (d sch.order[i]).accept = false →
      (d sch.order[i]).retry ≠ none)
    (hD : ∀ v ∈ st0.activeSet, SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) (H.clock s) (st0.site v)) :
    StepPath st0.activeSet (sweepBd sch d j) (sweepSeq sch ω d st0) (c.ηc (H.clock s)) c.εc := by
  have hstep := glue_step (N := j)
    (R := fun M M' : MassState H.L => M'.t = M.t ∧ ∀ v, SiteStep (c.ηc (H.clock s)) c.εc M M' v)
    (sweepLen_pos (sch := sch) (d := d)) (sweepBlk_glue (ω := ω) (st0 := st0)) (fun i hij m hm => by
      have hi : i < sch.order.length := hij.trans_le hj
      unfold sweepLen at hm; rw [dite_eq_left hi] at hm
      unfold sweepBlk; rw [dite_eq_left hi]
      refine tileSeq_step hMa hV _ _ _ (fun v hv hnt => ?_) (hal i hi hij) (hre i hi hij) m hm
      have hS := hI i hij v
      obtain ⟨p, h1, -, h2⟩ := hS.fresh_of (todoAt_slot hV hi hv).1 hnt
      have h3 := hD v (by simpa [GlobalStageState.activeSet] using hS.e_nonterm hnt)
      rw [h1]
      exact ⟨h2, h3.congr ⟨rfl, rfl, rfl, rfl⟩ rfl⟩)
  have h0 : sweepSeq sch ω d st0 0 = ofAcc (H.clock s) st0 (fun _ => 1) :=
    sweepSeq_bd 0 (Nat.zero_le _)
  have hA : ∀ i ∈ st0.activeSet, (sweepSeq sch ω d st0 0).A i ≠ 0 := fun i hi => by
    have hk : (st0.site i).kind ≠ .terminal := by simpa [GlobalStageState.activeSet] using hi
    rw [h0]; unfold MassState.A
    rw [ofAcc_mass hk]
    change (if (st0.site i).kind = .coupled then
      Replay.A_coupled (st0.site i).a (1 * H.clock s) (st0.site i).rExact else _) ≠ 0
    split_ifs with hc
    · rw [one_mul]; exact norm_pos_iff.1 (c.m_pos.trans_le ((hD i hi).A_ge hc))
    · exact Complex.ofReal_ne_zero.2 ((hD i hi).ell hc).ne'
  refine ⟨by rw [h0]; exact ofAcc_act _ _ _, fun i hi => ?_, hA, fun i hi => ?_,
    fun k hk => (hstep k hk).1, fun k hk => (hstep k hk).2⟩
  · rw [h0]; exact ofAcc_mass (by simpa [GlobalStageState.activeSet] using hi)
  · change 0 ≤ _ / _
    refine div_nonneg ?_ (norm_nonneg _)
    rw [h0]; exact (hD i hi).im_nn

end Path

end

end Anderson3D.OrdinaryTile.GapAPre
