import Anderson3D.VarStepBasic
import Anderson3D.AugRunRemoved
import Anderson3D.AugRunMeas
import Anderson3D.DiffuMean

/-!
# Removed sites and covering, along a sequence of horizons

* `finSt_removed` : (R8) for `finSt`, one stage.
* `removed_sum` : the sites active after stage `s` and removed up to stage `m` have density at most `remTail β s`, a number
  which depends on the bound `β` of the steps only and tends to `0`; for every sample and every energy off the cuts.
* `exists_cover_run` : after a fixed stage, one radius `r` for almost all horizons such that every ball of radius `r` holds an
  active site.
* `meanLe_of_le` : a pointwise bound on the retained pairs gives the integrated bound.
-/

open scoped BigOperators Matrix Topology
open Set Filter
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.GapC Anderson3D.OrdinaryTile.GapAPre Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.GapCGlue
open AndersonTools Anderson3D.Operator

namespace Anderson3D.DiffuEx

noncomputable section

/-! ## 1. Removal -/

/-- The exponent of the density of the sites removed in one stage. -/
def remU : ℝ := 3 * Freedman.uPar

lemma remU_pos : 0 < remU := by unfold remU Freedman.uPar; norm_num

/-- Density of the sites removed from stage `s` on, for all steps in `[3/4, β]`. -/
def remTail (β : ℝ) (s : ℕ) : ℝ := remC (3 / 4) / (1 - β ^ remU) * (β ^ remU) ^ s

lemma remC_anti {q q' : ℝ} (hq : 0 < q) (h : q ≤ q') : remC q' ≤ remC q := by
  unfold remC
  have h1 : 0 ≤ GapC.Geo.swCord Freedman.BPar 4096 := by unfold GapC.Geo.swCord; positivity
  have h2 : GapC.Geo.swSep q ≤ GapC.Geo.swSep q' := by
    unfold GapC.Geo.swSep
    exact Real.rpow_le_rpow hq.le h (by unfold Freedman.uPar; norm_num)
  have h3 := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1) (GapC.Geo.swSep_pos hq) h2
  linarith

lemma rate_mem {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : 0 < β ^ remU ∧ β ^ remU < 1 :=
  ⟨Real.rpow_pos_of_pos h0 _, Real.rpow_lt_one h0.le h1 remU_pos⟩

lemma remTail_nonneg {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (s : ℕ) : 0 ≤ remTail β s := by
  obtain ⟨g1, g2⟩ := rate_mem h0 h1
  have h2 := one_le_remC (q := 3 / 4) (by norm_num)
  have h3 : 0 < 1 - β ^ remU := by linarith
  unfold remTail; positivity

lemma remTail_lim {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : Tendsto (remTail β) atTop (𝓝 0) := by
  obtain ⟨g1, g2⟩ := rate_mem h0 h1
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one g1.le g2).const_mul (remC (3 / 4) / (1 - β ^ remU))
  rwa [mul_zero] at h

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-- (R8) for one stage of the finished run. -/
theorem finSt_removed (R : Rows k) (z : Hz k) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω (n + 1) hn).cuts : Set ℝ)) :
    RemovedLe (remC k.q) (finSt R z ω n (Nat.le_of_succ_le hn) E) (finSt R z ω (n + 1) hn E) := by
  have e := fun n hn => fin3_eq (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
    (R.dag z) (R.hDag z).mid ω n hn
  have key : ∀ (N : StageExecAcc z.P z.H (fullOmegaTrueSign ω) (n + 1))
      (M : StageExecAcc z.P z.H (fullOmegaTrueSign ω) n),
      N = (run3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω
        (n + 1) hn).toStageExecAcc →
      M = (run3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω
        n (Nat.le_of_succ_le hn)).toStageExecAcc →
      E ∉ (N.cuts : Set ℝ) → RemovedLe (remC k.q) (M.state E) (N.state E) := by
    rintro _ _ rfl rfl g1
    have V := run_stageView (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
      (R.dag z) ω n hn hE g1
    have h := V.removedLe (R.hJoin z) hE
    with_reducible exact h
  exact key _ _ (e _ _) (e _ _) hc

/-- The clock of a state of the finished run. -/
lemma finSt_time (R : Rows k) (z : Hz k) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).cuts : Set ℝ)) :
    (finSt R z ω n hn E).t = z.H.clock n := by
  obtain ⟨h1, h2⟩ := (repairedRun z.P z.H z.S0 (R.inp z) ω n hn).legal E hE hc
  rw [h2.t_eq, h1]

/-- **The removed sites from stage `s` to stage `m`.** -/
theorem removed_sum (R : Rows k) (z : Hz k) {β : ℝ} (hq : k.q ≤ β) (hβ : β < 1) (ω : z.Om) {s m : ℕ} (hsm : s ≤ m)
    (hm : m ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω m hm).cuts : Set ℝ)) :
    (finSt R z ω m hm E).activeSet ⊆ (finSt R z ω s (hsm.trans hm) E).activeSet ∧
      (((finSt R z ω s (hsm.trans hm) E).activeSet \ (finSt R z ω m hm E).activeSet).card : ℝ) ≤
        remTail β s * (z.H.L : ℝ) ^ 3 := by
  have hq0 : 3 / 4 < k.q := k.hq_lo
  have hβ0 : 0 < β := by linarith
  obtain ⟨g1, g2⟩ := rate_mem hβ0 hβ
  have hC := one_le_remC (q := 3 / 4) (by norm_num)
  have main : (finSt R z ω m hm E).activeSet ⊆ (finSt R z ω s (hsm.trans hm) E).activeSet ∧
      (((finSt R z ω s (hsm.trans hm) E).activeSet \ (finSt R z ω m hm E).activeSet).card : ℝ) ≤
        (∑ i ∈ Finset.Ico s m, remC (3 / 4) * (β ^ remU) ^ i) * (z.H.L : ℝ) ^ 3 := by
    induction m, hsm using Nat.le_induction with
    | base => simp
    | succ m hsm ih =>
      have hc' : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω m (Nat.le_of_succ_le hm)).cuts : Set ℝ) :=
        fun h => hc (run_cuts_mono (P := z.P) (H := z.H) (S0 := z.S0) (I := R.inp z) ω m (Nat.le_of_succ_le hm) (m + 1) (Nat.le_succ m) hm h)
      obtain ⟨i1, i2⟩ := ih (Nat.le_of_succ_le hm) hc'
      have h := finSt_removed R z ω m hm hE hc
      have ht := finSt_time R z ω m (Nat.le_of_succ_le hm) hE hc'
      generalize finSt R z ω m (Nat.le_of_succ_le hm) E = Q at i1 i2 h ht
      generalize finSt R z ω (m + 1) hm E = Q' at h
      generalize finSt R z ω s _ E = Q₀ at i1 i2
      refine ⟨h.sub.trans i1, ?_⟩
      have h2 := h.card
      rw [ht] at h2
      have h3 : z.H.clock m ^ (3 * Freedman.uPar) ≤ (β ^ remU) ^ m := by
        have h4 : z.H.clock m ≤ β ^ m := (clock_le_q_pow z m).trans (pow_le_pow_left₀ (by linarith) hq m)
        calc z.H.clock m ^ (3 * Freedman.uPar) ≤ (β ^ m) ^ remU :=
              Real.rpow_le_rpow (z.H.clock_pos m).le h4 remU_pos.le
          _ = (β ^ remU) ^ m := by
            rw [← Real.rpow_natCast β m, ← Real.rpow_mul hβ0.le, ← Real.rpow_natCast (β ^ remU) m,
              ← Real.rpow_mul hβ0.le, mul_comm]
      have h5 : remC k.q * z.H.clock m ^ (3 * Freedman.uPar) ≤ remC (3 / 4) * (β ^ remU) ^ m :=
        mul_le_mul (remC_anti (by norm_num) hq0.le) h3 (Real.rpow_nonneg (z.H.clock_pos m).le _) (by linarith)
      have h6 : Q₀.activeSet \ Q'.activeSet ⊆ (Q₀.activeSet \ Q.activeSet) ∪ (Q.activeSet \ Q'.activeSet) := by
        intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_union] at hv ⊢
        by_cases hv' : v ∈ Q.activeSet
        · exact Or.inr ⟨hv', hv.2⟩
        · exact Or.inl ⟨hv.1, hv'⟩
      have h7 : ((Q₀.activeSet \ Q'.activeSet).card : ℝ) ≤
          ((Q₀.activeSet \ Q.activeSet).card : ℝ) + ((Q.activeSet \ Q'.activeSet).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card h6).trans (Finset.card_union_le _ _)
      rw [Finset.sum_Ico_succ_top hsm, add_mul]
      exact h7.trans (add_le_add i2 (h2.trans (mul_le_mul_of_nonneg_right h5 (by positivity))))
  refine ⟨main.1, main.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one g1.le g2) (by linarith)).trans (le_of_eq ?_)
  unfold remTail; ring

/-- The same in the form of an average over the torus. -/
theorem removed_avg (R : Rows k) (z : Hz k) {β : ℝ} (hq : k.q ≤ β) (hβ : β < 1) (ω : z.Om) {s m : ℕ} (hsm : s ≤ m)
    (hm : m ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω m hm).cuts : Set ℝ)) :
    Diffu.avg z.H.L (fun x => if x ∈ (recOf (finSt R z ω s (hsm.trans hm) E)).D ∧ x ∉ (recOf (finSt R z ω m hm E)).D
      then 1 else 0) ≤ remTail β s := by
  have h := (removed_sum R z hq hβ ω hsm hm hE hc).2
  have hL : (0 : ℝ) < (z.H.L : ℝ) ^ 3 := by have := z.H.hL_ge8; positivity
  change ((z.H.L : ℝ) ^ 3)⁻¹ * ∑ x, (if x ∈ (finSt R z ω s (hsm.trans hm) E).activeSet ∧
    x ∉ (finSt R z ω m hm E).activeSet then (1 : ℝ) else 0) ≤ _
  generalize (finSt R z ω s (hsm.trans hm) E).activeSet = A at h ⊢
  generalize (finSt R z ω m hm E).activeSet = B at h ⊢
  have e : (∑ x, if x ∈ A ∧ x ∉ B then (1 : ℝ) else 0) = ((A \ B).card : ℝ) := by
    rw [Finset.sum_boole]; congr 2; ext x; simp
  rw [e, inv_mul_le_iff₀ hL, mul_comm]
  exact h

/-! ## 2. Covering -/

/-- The displacement `i` in the first direction. -/
def lineU (i : ℕ) : Site3D := Function.update 0 0 (i : ℤ)

lemma siteNorm_lineU (i : ℕ) : Diffu.siteNorm (lineU i) = i := by
  unfold Diffu.siteNorm lineU
  rw [Fin.sum_univ_three]; simp

lemma add_lineU {L : ℕ} [NeZero L] (x : Torus3D L) (i : ℕ) : x + projTorus L (lineU i) = lineSite x i := by
  funext j
  by_cases hj : j = 0
  · subst hj; simp [lineSite, projTorus, lineU]
  · simp [lineSite, projTorus, lineU, Function.update_of_ne hj]

/-- A legal state has an active site on every segment longer than twice the metric defect. -/
lemma active_on_line {L : ℕ} [NeZero L] (hL : 3 ≤ L) (S : GlobalStageState L) {B : ℝ}
    (hmet : ∀ x y : Torus3D L, (torusL1Dist L x y : ℝ) / 2 - B ≤ collapsedDist L S.terminalSet x y) {n : ℕ}
    (hn : 2 * n ≤ L) (hB : 2 * B < n) (x : Torus3D L) : ∃ i < n, lineSite x i ∈ S.activeSet := by
  by_contra h
  push Not at h
  have h1 := collapsedDist_line_le hL S.terminalSet x n
  have h2 : ((Finset.range n).filter fun i => lineSite x i ∉ S.terminalSet) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    have := h i (Finset.mem_range.1 hi)
    rw [S.terminalSet_eq_compl_activeSet, Finset.mem_compl, not_not]
    exact this
  rw [h2, Finset.card_empty, Nat.cast_zero] at h1
  have h3 := hmet x (lineSite x n)
  rw [torusL1Dist_line x hn] at h3
  linarith

/-- **Covering along a sequence of horizons.**  After the fixed stage `j` one radius serves almost all horizons, every sample
and every energy off the cuts of the run up to stage `j`. -/
theorem exists_cover_run {X : VarStep.Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {Z : Set ℝ}
    (S : VarStep.HorSeq X D N β qs σ t₁ kf Z) (hβ : β < 1) (hσ : 0 < σ) (j : ℕ) :
    ∃ r : ℕ, ∀ᶠ n in atTop, ∀ (hj : j ≤ (S.z n).H.m) (ω : (S.z n).Om) (E : ℝ), E ∈ Ioo (S.z n).P.u (S.z n).P.v →
      E ∉ ((repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω j hj).cuts : Set ℝ) →
      ∀ x : Torus3D (S.z n).H.L, ∃ w : Site3D, Diffu.siteNorm w ≤ r ∧
        x + projTorus (S.z n).H.L w ∈ (recOf (finSt (S.R n) (S.z n) ω j hj E)).D := by
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ScaleParams, P₀ = bandRef ha hab hb (7 / 8) (by norm_num) (by norm_num) 4096 (by norm_num) :=
    ⟨_, rfl⟩
  have hT := S.clock_lim_pos hσ j
  have hlim := S.clock_lim hβ j
  generalize σ ^ 2 * qs ^ j = T at hT hlim
  have hCm := P₀.hCmet_pos
  obtain ⟨B, hB⟩ : ∃ B, B = P₀.C_met * (2 / 3 * T) ^ (-(103 / 100 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * B)
  refine ⟨r, ?_⟩
  filter_upwards [S.side_big.eventually_gt_atTop ((2 * r : ℕ) : ℝ),
    hlim.eventually_const_le (show 2 / 3 * T < T by linarith)] with n hn h1 hj ω E hE hc x
  have hL : 2 * r ≤ (S.z n).H.L := by
    have h1 : (S.z n).H.clock (S.z n).H.m ^ 4 ≤ 1 := pow_le_one₀ ((S.z n).H.clock_pos _).le ((S.z n).H.clock_le_one _)
    have h2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (S.z n).H.L) h1
    exact_mod_cast (hn.trans_le h2).le
  obtain ⟨hst, hleg⟩ := VarStep.finSt_legal (S.R n) (S.z n) ω j hj hE hc
  change ∃ w : Site3D, Diffu.siteNorm w ≤ r ∧ x + projTorus (S.z n).H.L w ∈ (finSt (S.R n) (S.z n) ω j hj E).activeSet
  generalize finSt (S.R n) (S.z n) ω j hj E = Q at hst hleg
  have hQt : Q.t = (S.z n).H.clock j := by rw [hleg.t_eq, hst]
  rw [← hQt] at h1
  have e7 : (S.z n).P.C_met = P₀.C_met := by rw [hP₀]; rfl
  have hmet : ∀ x y : Torus3D (S.z n).H.L, (torusL1Dist (S.z n).H.L x y : ℝ) / 2 - B ≤
      collapsedDist (S.z n).H.L Q.terminalSet x y := fun x y => by
    refine le_trans ?_ (hleg.collapsed_metric x y)
    have h3 : Q.t ^ (-(103 / 100 : ℝ)) ≤ (2 / 3 * T) ^ (-(103 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    rw [hB, e7]; linarith [mul_le_mul_of_nonneg_left h3 hCm.le]
  obtain ⟨i, hi, hi'⟩ := active_on_line (by have := (S.z n).H.hL_ge8; omega) Q hmet hL hr x
  refine ⟨lineU i, ?_, by rw [add_lineU]; exact hi'⟩
  rw [siteNorm_lineU]; exact_mod_cast hi.le

/-! ## 3. From pointwise to integrated bounds -/

/-- A bound at all retained pairs is a bound in the mean. -/
lemma meanLe_of_le {σ u v : ℝ} {R : Diffu.RunData σ u v} (hB : R.Basic) (n : ℕ) {f : R.Ω → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ R.S n, f z.1 z.2 ≤ c) : R.MeanLe n f (c * R.ℓ) :=
  (Diffu.RunData.MeanLe.const hB n hc).mono h le_rfl

end

end Anderson3D.DiffuEx
