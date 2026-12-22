import Anderson3D.AugRunStage
import Anderson3D.BdryLate

/-!
# (R9), generic part: rows of the inverse and moduli through resets and one late sweep

* `reset_row_legal`: an exact reset which ends at a legal state moves every row of the full inverse, on the active
  sites, by at most `resetRowC P` times the maximum norm of the correction, in `√t ℓ²`.
* `A_move`: the factor `A = 1 + 2 a r - t r²` is Lipschitz in `(a, t, r)`.
* `reset_A_legal`: the change of the factors in a reset.
* `sweep_A_change`: the change of the moduli of the factors in a late sweep, at every site active after it: coupled
  sites, sites which were auxiliary, and sites converted during the stage. At most `sitC P · √t`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.OrdinaryTile Anderson3D.GapCRow
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

section Rows

variable {L : ℕ} [NeZero L]

/-- **Rows, exact reset, from the maximum norm of the correction.** -/
theorem reset_row_change_sup (hL : 3 ≤ L) (st : GlobalStageState L) (ht : 0 < st.t)
    (hℓ : ∀ i ∈ st.activeSet, 0 < (st.site i).ℓ) (hTT : IsUnit (termBlockReal st).det)
    (z rStoredNew : {i // i ∈ st.activeSet} → ℂ) {c_r A_min M_G R_F ε : ℝ} (hcr : 0 < c_r)
    (hAmin : 0 < A_min) (hMG : 0 ≤ M_G) (hz : ‖z‖ ≤ c_r / 2) (hzε : ‖z‖ ≤ ε)
    (hFrow : ∀ i : {x // x ∈ st.activeSet}, ∑ j, st.activeF i j ≤ R_F)
    (hr_im : ∀ i ∈ st.activeSet, c_r ≤ (st.site i).rExact.im)
    (hA_lo : ∀ i ∈ st.activeSet, A_min ≤ ‖st.siteA i‖)
    (hGdiag : ∀ i ∈ st.activeSet, ‖st.fullRes i i‖ ≤ M_G) {i : Torus3D L} (hi : i ∈ st.activeSet) :
    st.t * ∑ j ∈ st.activeSet, ‖(updateActiveR st ((fun k => (st.site k.1).rExact) + z) rStoredNew).fullRes i j -
      st.fullRes i j‖ ^ 2 ≤ (2 / c_r * max (1 / A_min) M_G * ((Real.sqrt R_F + Real.sqrt st.t) * ε)) ^ 2 := by
  set r : {x // x ∈ st.activeSet} → ℂ := fun k => (st.site k.1).rExact with hr
  set P_r := stageResetParams st ht hℓ hTT with hP
  have hpos : ∀ k : {x // x ∈ st.activeSet}, 0 < ((r + z) k).im := fun k => by
    simp only [Pi.add_apply, Complex.add_im]
    linarith [hr_im k.1 k.2, (abs_le.1 (Complex.abs_im_le_norm (z k))).1,
      (norm_le_pi_norm z k).trans hz]
  have hb := stage_schur_bridge hL st ht hℓ hTT (fun k hk => lt_of_lt_of_le hcr (hr_im k hk))
  have hb' := updateActiveR_schur_bridge hL st ht hℓ hTT (r + z) rStoredNew hpos
  have hd := (P_r.matG_diff_l2_and_max_le r z hcr hAmin hMG (fun k => hr_im k.1 k.2) hz
    (fun k => by rw [← hb.2.2.2.1 k]; exact hA_lo k.1 k.2)
    (fun k => by rw [← hb.2.2.1 k k]; exact hGdiag k.1 k.2)).1 ⟨i, hi⟩
  have hPt : P_r.t = st.t := rfl
  have hBP : ResetGeom.ResetParams.weightedBPlus (P_r.matF r) P_r.t z ≤
      (Real.sqrt R_F + Real.sqrt st.t) * ε := by
    rw [← hb.2.2.2.2.2.2.2.1, hPt]
    exact (weightedBPlus_le_norm _ (fun _ _ => norm_nonneg _) _ z hFrow).trans
      (mul_le_mul_of_nonneg_left hzε (by positivity))
  have hC : 0 ≤ 2 / c_r * max (1 / A_min) M_G := mul_nonneg (by positivity) (le_max_of_le_right hMG)
  have h1 := hd.trans (mul_le_mul_of_nonneg_left hBP hC)
  have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h1 2
  have h3 : (Real.sqrt P_r.t * Traces.vecNorm fun j => P_r.matG (r + z) ⟨i, hi⟩ j - P_r.matG r ⟨i, hi⟩ j) ^ 2 =
      st.t * ∑ j ∈ st.activeSet, ‖(updateActiveR st (r + z) rStoredNew).fullRes i j - st.fullRes i j‖ ^ 2 := by
    rw [mul_pow, hPt, Real.sq_sqrt ht.le]
    unfold Traces.vecNorm Traces.vecNormSq
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Finset.sum_coe_sort st.activeSet]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 := hb.2.2.1 ⟨i, hi⟩ j
    have e2 := hb'.2.2.1 ⟨i, hi⟩ j
    exact congrArg (fun x : ℂ => ‖x‖ ^ 2) (congrArg₂ (· - ·) e2 e1).symm
  exact h3.symm.trans_le h2

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}

/-- Constant of the rows in an exact reset; it depends on the band constants only. -/
def resetRowC (P : ScaleParams) : ℝ :=
  2 / P.c_r * max (1 / P.c_A) (diagC P) * (Real.sqrt (rowF P) + 1)

lemma resetRowC_nonneg (P : ScaleParams) : 0 ≤ resetRowC P := by
  have h := (diagC_pos P).le
  have h1 := P.hcr_pos
  have : 0 ≤ max (1 / P.c_A) (diagC P) := le_max_of_le_right h
  unfold resetRowC; positivity

lemma resetRow_num (P : ScaleParams) {x ε : ℝ} (hε : 0 ≤ ε) (h4 : Real.sqrt x ≤ 1) :
    (2 / P.c_r * max (1 / P.c_A) (diagC P) * ((Real.sqrt (rowF P) + Real.sqrt x) * ε)) ^ 2 ≤
      (resetRowC P * ε) ^ 2 := by
  have hM : 0 ≤ max (1 / P.c_A) (diagC P) := le_max_of_le_right (diagC_pos P).le
  have hcr := P.hcr_pos
  have h5 : (Real.sqrt (rowF P) + Real.sqrt x) * ε ≤ (Real.sqrt (rowF P) + 1) * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  unfold resetRowC; ring

/-- **Rows, exact reset ending at a legal state.** -/
theorem reset_row_legal (st : GlobalStageState H.L) (hTT : IsUnit (termBlockReal st).det)
    (z rS : {i // i ∈ st.activeSet} → ℂ)
    (hleg : LegalStageBoundary P H η (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS))
    {ε : ℝ} (hz : ‖z‖ ≤ P.c_r / 2) (hzε : ‖z‖ ≤ ε) {i : Torus3D H.L} (hi : i ∈ st.activeSet) :
    st.t * ∑ j ∈ st.activeSet, ‖(updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).fullRes i j -
      st.fullRes i j‖ ^ 2 ≤ (resetRowC P * ε) ^ 2 := by
  set st' := updateActiveR st (fun k => (st.site k.1).rExact + z k) rS with hst
  have ht' : st'.t = st.t := rfl
  have ht : 0 < st'.t := hleg.t_eq ▸ H.clock_pos st'.stage
  have ht1 : st'.t ≤ 1 := by rw [hleg.t_eq]; exact H.clock_le_one _
  have hTT' : IsUnit (termBlockReal st').det := hTT
  let w : {k // k ∈ st'.activeSet} → ℂ := fun k => -z k
  have hw : ‖w‖ = ‖z‖ := norm_neg z
  have h := reset_row_change_sup (by have := H.hL_ge8; omega) st' ht
    (fun k hk => P.hcell_pos.trans_le (hleg.ell_bounds k hk).1) hTT' w
    (fun k => (st.site k.1).rStored) P.hcr_pos P.hcA_pos (diagC_pos P).le (hw.le.trans hz)
    (hw.le.trans hzε) (legal_row_sum hleg) (fun k hk => (hleg.r_bounds k hk).1)
    (fun k hk => (hleg.A_bounds k hk).1) (fun k hk => pre_diag_le hleg hk) (i := i) hi
  have hback : (updateActiveR st' ((fun k => (st'.site k.1).rExact) + w)
      fun k => (st.site k.1).rStored).fullRes = st.fullRes := by
    have hd : (updateActiveR st' ((fun k => (st'.site k.1).rExact) + w)
        fun k => (st.site k.1).rStored).physDiag = st.physDiag := by
      funext x
      by_cases hx : x ∈ st.activeSet
      · have h1 := updateActiveR_rExact st' ((fun k => (st'.site k.1).rExact) + w)
          (fun k => (st.site k.1).rStored) x hx
        have h2 : (st'.site x).rExact = (st.site x).rExact + z ⟨x, hx⟩ :=
          updateActiveR_rExact st _ rS x hx
        have h3 : ((updateActiveR st' ((fun k => (st'.site k.1).rExact) + w)
            fun k => (st.site k.1).rStored).site x).rExact = (st.site x).rExact := by
          rw [h1]
          change (st'.site x).rExact + -z ⟨x, hx⟩ = _
          rw [h2]; ring
        have hk : (st.site x).kind ≠ .terminal := (Finset.mem_filter.1 hx).2
        unfold GlobalStageState.physDiag
        rw [h3]
        change (match (st.site x).kind with
          | .terminal => ((st.site x).a : ℂ)
          | _ => ((st.site x).a : ℂ) - (st.t : ℂ) * (st.site x).rExact) = _
        rfl
      · have hk : (st.site x).kind = .terminal := by
          by_contra h; exact hx (by simp [GlobalStageState.activeSet, h])
        unfold GlobalStageState.physDiag
        change (match (st.site x).kind with
          | .terminal => ((st.site x).a : ℂ)
          | _ => _) = _
        rw [hk]
    unfold GlobalStageState.fullRes GlobalStageState.fullOp
    rw [hd]
    rfl
  rw [hback, ht'] at h
  have h4 : Real.sqrt st.t ≤ 1 := Real.sqrt_le_one.2 (ht' ▸ ht1)
  have h7 : ∑ j ∈ st.activeSet, ‖st'.fullRes i j - st.fullRes i j‖ ^ 2 =
      ∑ j ∈ st.activeSet, ‖st.fullRes i j - st'.fullRes i j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
  rw [h7]
  exact h.trans (resetRow_num P ((norm_nonneg z).trans hzε) h4)

end Rows

/-! ## The factors -/

/-- `A = 1 + 2 a r - t r²` is Lipschitz in all its variables. -/
theorem A_move {a a' t t' : ℝ} {r r' : ℂ} {R M κ δ : ℝ} (hr : ‖r‖ ≤ R) (hr' : ‖r'‖ ≤ R) (ha : |a| ≤ M)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hda : |a' - a| ≤ δ) (hdt : |t' - t| ≤ δ) (hdr : ‖r' - r‖ ≤ κ * δ) :
    ‖Replay.A_coupled a' t' r' - Replay.A_coupled a t r‖ ≤ (2 * R + 2 * M * κ + R ^ 2 + 2 * κ * R) * δ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hr
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  have hκδ : 0 ≤ κ * δ := (norm_nonneg _).trans hdr
  have e : Replay.A_coupled a' t' r' - Replay.A_coupled a t r =
      2 * ((a' - a : ℝ) : ℂ) * r' + 2 * (a : ℂ) * (r' - r) - ((t' - t : ℝ) : ℂ) * r' ^ 2 -
        (t : ℂ) * ((r' - r) * (r' + r)) := by
    unfold Replay.A_coupled; push_cast; ring
  have n1 : ‖2 * ((a' - a : ℝ) : ℂ) * r'‖ ≤ 2 * δ * R := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by simp]
    exact mul_le_mul (by linarith) hr' (norm_nonneg _) (by linarith [abs_nonneg (a' - a)])
  have n2 : ‖2 * (a : ℂ) * (r' - r)‖ ≤ 2 * M * (κ * δ) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by simp]
    exact mul_le_mul (by linarith) hdr (norm_nonneg _) (by linarith)
  have n3 : ‖((t' - t : ℝ) : ℂ) * r' ^ 2‖ ≤ δ * R ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hdt (pow_le_pow_left₀ (norm_nonneg _) hr' 2) (sq_nonneg _) ((abs_nonneg _).trans hdt)
  have n4 : ‖(t : ℂ) * ((r' - r) * (r' + r))‖ ≤ 1 * (κ * δ * (2 * R)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    refine mul_le_mul ht1 (mul_le_mul hdr ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) hκδ)
      (by positivity) zero_le_one
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add n1 n2)) n3)) n4).trans (le_of_eq (by ring)))

/-- The constant for the factors; it depends on the band constants only. -/
def sitC (P : ScaleParams) : ℝ :=
  2 * (2 * P.C_r + 1) + 2 * P.M_aux * (1 + 2 * P.C_r ^ 2) + (2 * P.C_r + 1) ^ 2 +
    2 * (1 + 2 * P.C_r ^ 2) * (2 * P.C_r + 1)

section Factors

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}

/-- **Factors, exact reset ending at a legal state.** -/
theorem reset_A_legal (st : GlobalStageState H.L) (z rS : {i // i ∈ st.activeSet} → ℂ)
    (hleg : LegalStageBoundary P H η (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS))
    {ε : ℝ} (hz : ‖z‖ ≤ P.c_r / 2) (hzε : ‖z‖ ≤ ε) {i : Torus3D H.L} (hi : i ∈ st.activeSet) :
    ‖(updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).siteA i - st.siteA i‖ ≤ sitC P * ε := by
  have hε : 0 ≤ ε := (norm_nonneg z).trans hzε
  have hCr := P.hcr_pos.le.trans P.hcr_le
  have hMa : 0 ≤ P.M_aux := (abs_nonneg _).trans (hleg.a_bound i hi)
  have hr0 := (hleg.r_bounds i hi).2.2
  have ha0 := hleg.a_bound i hi
  have ht : 0 ≤ st.t := by
    have : 0 < (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).t := hleg.t_eq ▸ H.clock_pos _
    exact this.le
  have ht1 : st.t ≤ 1 := by
    have : (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).t ≤ 1 := by
      rw [hleg.t_eq]; exact H.clock_le_one _
    exact this
  have hr := updateActiveR_rExact st (fun k => (st.site k.1).rExact + z k) rS i hi
  have hk : ((updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).site i).kind = (st.site i).kind := by
    unfold updateActiveR; dsimp only
  have hae : ((updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).site i).a = (st.site i).a := by
    unfold updateActiveR; dsimp only
  have hle : ((updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).site i).ℓ = (st.site i).ℓ := by
    unfold updateActiveR; dsimp only
  have hte : (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).t = st.t := rfl
  rw [hae] at ha0
  rw [hr] at hr0
  dsimp only at hr0
  have hzi := norm_le_pi_norm z ⟨i, hi⟩
  unfold GlobalStageState.siteA
  rw [hk, hae, hle, hr, hte]
  dsimp only
  by_cases hc : (st.site i).kind = .coupled
  · rw [ite_eq_left hc, ite_eq_left hc]
    have h1 : ‖(st.site i).rExact‖ ≤ 2 * P.C_r + 1 := by
      have h2 := norm_sub_le ((st.site i).rExact + z ⟨i, hi⟩) (z ⟨i, hi⟩)
      rw [add_sub_cancel_right] at h2
      have := P.hcr_le
      linarith
    refine (A_move (R := 2 * P.C_r + 1) (M := P.M_aux) (κ := 1 + 2 * P.C_r ^ 2) (δ := ε) h1
      (hr0.trans (by linarith)) ha0 ht ht1 (by rw [sub_self, abs_zero]; exact hε)
      (by rw [sub_self, abs_zero]; exact hε) ?_).trans (le_of_eq (by unfold sitC; ring))
    rw [add_sub_cancel_left]
    exact (hzi.trans hzε).trans (le_mul_of_one_le_left hε (by nlinarith))
  · rw [ite_eq_right hc, ite_eq_right hc, sub_self, norm_zero]
    have : 0 ≤ sitC P := by unfold sitC; positivity
    positivity

/-- The factor of a record at the clock `t`. -/
def recA (t : ℝ) (sd : SiteData) : ℂ :=
  if sd.kind = .coupled then Replay.A_coupled sd.a t sd.rExact else (sd.ℓ : ℂ)

/-- **The modulus of the factor through one sweep**, at one site without a change of the planned sign if it stays
coupled. -/
theorem swSite_A {s : ℕ} {e sd : SiteData} {b b' h : Bool} {g t : Prop} {m : ℝ}
    (hsw : SwSite P H s e b b' h g t sd m) (ht : ¬t) (hn : sd.kind ≠ .terminal) (hb : sd.kind = .coupled → b = b')
    (he : e.kind = .coupled → e.a = Anderson3D.signVal b * Replay.reportMag P.σ P.q H.m s)
    (hr : ‖e.rExact‖ ≤ P.C_r) (hrS : ‖e.rStored - e.rExact‖ ≤ H.clock s ^ (5000 : ℕ)) (ha : |e.a| ≤ P.M_aux)
    (hsm : sd.kind = .coupled → |sd.a - e.a| * P.C_r ≤ 1 / 2) :
    |‖recA (H.clock (s + 1)) sd‖ - ‖recA (H.clock s) e‖| ≤ sitC P * Real.sqrt (H.clock s) := by
  have t0 := H.clock_pos s
  have t1 := H.clock_pos (s + 1)
  have l1 := H.clock_le_one s
  have hCr := P.hcr_pos.le.trans P.hcr_le
  have hMa : 0 ≤ P.M_aux := (abs_nonneg _).trans ha
  have hC : 0 ≤ sitC P := by unfold sitC; positivity
  have hs0 : 0 ≤ Real.sqrt (H.clock s) := Real.sqrt_nonneg _
  have hs1 : H.clock s ≤ Real.sqrt (H.clock s) := by
    have h2 := Real.sq_sqrt t0.le
    have h3 : Real.sqrt (H.clock s) ≤ 1 := Real.sqrt_le_one.2 l1
    nlinarith
  have hform : (2 * (2 * P.C_r + 1) + 2 * P.M_aux * (1 + 2 * P.C_r ^ 2) + (2 * P.C_r + 1) ^ 2 +
      2 * (1 + 2 * P.C_r ^ 2) * (2 * P.C_r + 1)) * Real.sqrt (H.clock s) = sitC P * Real.sqrt (H.clock s) := rfl
  cases hsw with
  | old hk => exact absurd hk hn
  | fresh hk ht' p hp => exact absurd ht' ht
  | term hk sd h1 h3 => exact absurd h1 hn
  | coup hk ht' p hl =>
    have hbb : b = b' := hb hk
    have hA : (withP (coupUpd P H s e b (xor b b')) p).a =
        Anderson3D.signVal b * Replay.reportMag P.σ P.q H.m (s + 1) := by
      change Anderson3D.signVal (xor b (xor b b')) * _ = _
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hbb]
    have hsm' := hsm hk
    have hD : |(withP (coupUpd P H s e b (xor b b')) p).a - e.a| ≤ Real.sqrt (H.clock s) := by
      rw [hA, he hk, ← mul_sub, abs_mul]
      have hsg : |Anderson3D.signVal b| = 1 := by cases b <;> simp [Anderson3D.signVal]
      rw [hsg, one_mul]
      exact reportMag_step.trans reportStep_le_sqrt
    have hr' : (withP (coupUpd P H s e b (xor b b')) p).rExact =
        e.rExact / (1 - (((withP (coupUpd P H s e b (xor b b')) p).a - e.a : ℝ) : ℂ) * e.rExact) := rfl
    have hk' : (withP (coupUpd P H s e b (xor b b')) p).kind = .coupled := hk
    set new := withP (coupUpd P H s e b (xor b b')) p with hnew
    set D : ℝ := new.a - e.a with hDd
    have hDr : ‖(D : ℂ) * e.rExact‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans hsm'
    have hden : 1 / 2 ≤ ‖1 - (D : ℂ) * e.rExact‖ := by
      have h4 := norm_sub_norm_le (1 : ℂ) ((D : ℂ) * e.rExact)
      rw [norm_one] at h4
      linarith
    have hden0 : 0 < ‖1 - (D : ℂ) * e.rExact‖ := by linarith
    have hne : 1 - (D : ℂ) * e.rExact ≠ 0 := norm_pos_iff.1 hden0
    have q1 : ‖new.rExact‖ ≤ 2 * P.C_r := by
      rw [hr', norm_div, div_le_iff₀ hden0]
      nlinarith
    have q2 : ‖new.rExact - e.rExact‖ ≤ (1 + 2 * P.C_r ^ 2) * Real.sqrt (H.clock s) := by
      have e1 : new.rExact - e.rExact = (D : ℂ) * e.rExact ^ 2 / (1 - (D : ℂ) * e.rExact) := by
        rw [hr', eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
      rw [e1, norm_div, div_le_iff₀ hden0, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have h5 : |D| * ‖e.rExact‖ ^ 2 ≤ Real.sqrt (H.clock s) * P.C_r ^ 2 :=
        mul_le_mul hD (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) hs0
      have h6 : (1 + 2 * P.C_r ^ 2) * Real.sqrt (H.clock s) * (1 / 2) ≤
          (1 + 2 * P.C_r ^ 2) * Real.sqrt (H.clock s) * ‖1 - (D : ℂ) * e.rExact‖ :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      linarith
    have q3 : |H.clock (s + 1) - H.clock s| ≤ Real.sqrt (H.clock s) := by
      have h7 : H.clock (s + 1) ≤ H.clock s := clock_succ_le H s
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    refine (abs_norm_sub_norm_le _ _).trans ?_
    unfold recA
    rw [ite_eq_left hk', ite_eq_left hk, ← hform]
    exact A_move (hr.trans (by linarith)) (q1.trans (by linarith)) ha t0.le l1 hD q3 q2
  | aux hk ht' ξ p hp =>
    by_cases hc : e.kind = .coupled
    · have e1 : (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ) p).kind = .auxiliary := by
        change (preconvertSite (H.clock s) e).kind = _
        unfold preconvertSite; rw [ite_eq_left hc]
      have e2 : (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ) p).ℓ =
          ‖Replay.A_coupled e.a (H.clock s) e.rStored‖ := by
        change (preconvertSite (H.clock s) e).ℓ = _
        unfold preconvertSite; rw [ite_eq_left hc]
      have hpow : H.clock s ^ (5000 : ℕ) ≤ Real.sqrt (H.clock s) :=
        (pow_le_of_le_one t0.le l1 (by norm_num)).trans hs1
      have h1 : ‖e.rStored‖ ≤ 2 * P.C_r + 1 := by
        have h2 := norm_add_le (e.rStored - e.rExact) e.rExact
        rw [sub_add_cancel] at h2
        have h3 : H.clock s ^ (5000 : ℕ) ≤ 1 := pow_le_one₀ t0.le l1
        linarith
      unfold recA
      rw [ite_eq_right (by rw [e1]; decide), ite_eq_left hc, e2, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← hform]
      refine A_move (hr.trans (by linarith)) h1 ha t0.le l1 (by rw [sub_self, abs_zero]; exact hs0)
        (by rw [sub_self, abs_zero]; exact hs0) ?_
      exact (hrS.trans hpow).trans (le_mul_of_one_le_left hs0 (by nlinarith))
    · have e1 : (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ) p).kind ≠ .coupled := by
        change (preconvertSite (H.clock s) e).kind ≠ _
        rwa [preconvertSite_of_ne _ _ hc]
      have e2 : (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ) p).ℓ = e.ℓ := by
        change (preconvertSite (H.clock s) e).ℓ = _
        rw [preconvertSite_of_ne _ _ hc]
      unfold recA
      rw [ite_eq_right e1, ite_eq_right hc, e2, sub_self, abs_zero]
      positivity

variable {I : Incl P} {π : Par} {X : Type} {V : X → Type}
  {Qx : FamPred H X V} {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V} {s : Fin H.m}
  {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} {C_ord c_o : ℝ}

/-- **The moduli of the factors through a late sweep**, at every site active after it. -/
theorem sweep_A_change (hS : SigmaSmall P H π) (hO : SchedOK D ω s)
    (hin : bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (hCom : TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E))
    (hmid : LegalStageBoundary P H (fullOmegaTrueSign ω) (execNextM D ω s st_in E))
    (hl : H.lam > (H.clock s) ^ Freedman.aPar) (hs : 1 ≤ s.val) {i : Torus3D H.L}
    (hi : i ∈ (execSweepStateM D ω s st_in E).activeSet) :
    |‖(execSweepStateM D ω s st_in E).siteA i‖ - ‖(st_in E).siteA i‖| ≤ sitC P * Real.sqrt (H.clock s) := by
  have hn' := mem_execCuts_of_prev hn
  have hb := (hin.1.1 E hE hn').1.buf
  have hleg := hb.legal
  have hst : (st_in E).t = H.clock s := by rw [hleg.t_eq, hb.stage_eq]
  have hT := sweepTruth_of_entry (D.sched s) ω hS.sweep hb hO.rule hO.seed
    (hin.1.2.sign_cons E hE hn') (hin.2.aux E hE hn')
  have h := swInv_prefixAccM (D.sched s) ω (D.dec ω s st_in E) (st_in E) _ _ _ hO.valid hT hCom _ le_rfl i
  rw [prefixAccM_length] at h
  obtain ⟨⟨c1, c2, c3, c4⟩, -⟩ := markPending_core (sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).st
    (sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).guards i
  have htd := not_todoAt_end (sch := D.sched s) hO.valid i
  have hia : i ∈ (st_in E).activeSet := activeSet_sweepEndM_subset _ _ _ _ hi
  have hkn : ((execSweepStateM D ω s st_in E).site i).kind ≠ .terminal := (Finset.mem_filter.1 hi).2
  set sd := (sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).st.site i with hsd
  have k1 : ((execSweepStateM D ω s st_in E).site i).kind = sd.kind := c1
  have k2 : ((execSweepStateM D ω s st_in E).site i).a = sd.a := c2
  have k3 : ((execSweepStateM D ω s st_in E).site i).ℓ = sd.ℓ := c3
  have k4 : ((execSweepStateM D ω s st_in E).site i).rExact = sd.rExact := c4
  have q1 : (execSweepStateM D ω s st_in E).siteA i = recA (H.clock (s + 1)) sd := by
    unfold GlobalStageState.siteA recA
    rw [k1, k2, k3, k4]
    rfl
  have q2 : (st_in E).siteA i = recA (H.clock s) ((st_in E).site i) := by
    unfold GlobalStageState.siteA recA
    rw [hst]
  have hCr : 0 ≤ P.C_r := P.hcr_pos.le.trans P.hcr_le
  have hlam : 0 ≤ H.lam := Real.sqrt_nonneg _
  rw [q1, q2]
  have hkn' : sd.kind ≠ .terminal := by rw [← k1]; exact hkn
  refine swSite_A h htd hkn' (fun hc => ?_) (fun hc => ?_) (hleg.r_bounds i hia).2.2
    (by have := hleg.stored_prec i hia; rwa [hst] at this) (hleg.a_bound i hia) (fun hc => ?_)
  · exact sweep_noflip hS hO hin hE hn hCom (k1.trans hc) hl hs
  · have hcons := hleg.coupled_cons i hia hc
    rw [hst] at hcons
    have hb := eq_reportVal_of_cons H hcons
    rw [hT.entry i hc] at hb
    exact hb
  · have hec : ((st_in E).site i).kind = .coupled := by
      clear_value sd
      clear k1 k2 k3 k4 q1 q2 c1 c2 c3 c4 hkn'
      generalize (sweepRunM (D.sched s) ω (D.dec ω s st_in E) (st_in E)).mass i = m at h
      cases h with
      | old hk => exact absurd (hk.symm.trans hc) (by decide)
      | fresh hk ht p hp => exact absurd ht htd
      | coup hk ht p hl => exact hk
      | aux hk ht ξ p hp =>
        by_contra hcc
        have h2 : (preconvertSite (H.clock s) ((st_in E).site i)).kind = .coupled := hc
        rw [preconvertSite_of_ne _ _ hcc] at h2
        exact hcc h2
      | term hk sd' h1 h3 => exact absurd (h1.symm.trans hc) (by decide)
    have h1 := abs_le_lam H (by rw [hst]; exact (H.clock_pos _).le) (hleg.coupled_cons i hia hec)
    have ht2 : 0 ≤ (execNextM D ω s st_in E).t := by rw [hmid.t_eq]; exact (H.clock_pos _).le
    have h2 := abs_le_lam H ht2 (hmid.coupled_cons i (mem_next_iff.2 hi) (k1.trans hc))
    have h2' : |sd.a| ≤ H.lam := by rw [← k2]; exact h2
    have h3 := abs_sub sd.a ((st_in E).site i).a
    have hsmall := hS.sweep.small
    nlinarith

end Factors

end

end Anderson3D.AugSweep
