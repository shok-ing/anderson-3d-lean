import Anderson3D.AugSweepState
import Anderson3D.MsdLocTile
import Anderson3D.MsdSlot

/-!
# The coefficients of a slot of a tile

Moment proof, steps 5 to 9, at a prestate of a trial.

* `stepDispC_symm`: the coefficients of a slot are symmetric in the two displacements.
* `stepDispC_off`: outside the removed set only the displacement `0` contributes; `stepDispC_pivot`: and it is small there.
* `maskM`: a kernel restricted to a box. `Ker.mask`: all bounds pass to the restriction.
* **`coef_gain`**, `coef_gain'`: at a surviving site the coefficients times the entries of a row are small.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.AugSweep
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPassG
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix

open private bfsCascade_root_and_unmarked from Anderson3D.TileMatrixMoments

noncomputable section

set_option linter.unusedSectionVars false

/-- `D (1 + G D)⁻¹` is symmetric if `G` is. -/
lemma diag_res_symm {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ} (hG : Gᵀ = G) (d : n → ℂ) :
    (Matrix.diagonal d * (1 + G * Matrix.diagonal d)⁻¹)ᵀ = Matrix.diagonal d * (1 + G * Matrix.diagonal d)⁻¹ := by
  set D := Matrix.diagonal d with hD
  set A := 1 + G * D with hA
  have hA' : Aᵀ = 1 + D * G := by
    rw [hA, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hG, hD, Matrix.diagonal_transpose]
  have hc : Aᵀ * D = D * A := by rw [hA', hA]; noncomm_ring
  rw [Matrix.transpose_mul, hD, Matrix.diagonal_transpose, ← hD, Matrix.transpose_nonsing_inv]
  by_cases hu : IsUnit A.det
  · have hu' : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
    calc Aᵀ⁻¹ * D = Aᵀ⁻¹ * (D * (A * A⁻¹)) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = Aᵀ⁻¹ * (Aᵀ * D) * A⁻¹ := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = D * A⁻¹ := by rw [← Matrix.mul_assoc Aᵀ⁻¹, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]
  · have e : A⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hu
    rw [← Matrix.transpose_nonsing_inv, e, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero]

section Point

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}

lemma stepDispC_symm (hG : st.fullGᵀ = st.fullG) (x : Torus3D H.L) (ξ : Bool) (ω' : TileOmega P H T)
    (δ δ' : Torus3D H.L) : stepDispC T st x ξ ω' δ δ' = stepDispC T st x ξ ω' δ' δ := by
  unfold stepDispC
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 <;> first
    | rfl
    | tauto
    | skip
  have hs := diag_res_symm (G := TrialUpdates.blockSub st.fullG (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet)
      st.savedSign (omegaFinalSign T st.savedSign ω') x).queried) (by
        ext a b; exact congrFun (congrFun hG a.1) b.1) (fun z => if z.1 ∈ (bfsCascade T.B_cap T.R0
          (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried then
            ((P.σ * Anderson3D.signVal (omegaFinalSign T st.savedSign ω' z.1) : ℝ) : ℂ) - tilePhysDiag T st z.1 else 0)
  have := congrFun (congrFun hs ⟨x + δ, by assumption⟩) ⟨x + δ', by assumption⟩
  rw [Matrix.transpose_apply] at this
  rw [this]
  ring

/-- Outside the removed set only the displacement zero contributes. -/
lemma stepDispC_off {x : Torus3D H.L} {ξ : Bool} {ω' : TileOmega P H T} {δ δ' : Torus3D H.L}
    (h : x + δ ∉ stepZdel T st x ω') (h0 : ¬(δ = 0 ∧ δ' = 0)) : stepDispC T st x ξ ω' δ δ' = 0 := by
  unfold stepDispC stepZdel at *
  dsimp only at *
  split_ifs at * <;> first
    | rfl
    | tauto

/-- Outside the removed set the pivot is not reversed, or the cascade is aborted. -/
lemma stepDispC_pivot {x : Torus3D H.L} {ξ : Bool} {ω' : TileOmega P H T} (h : x ∉ stepZdel T st x ω') :
    stepDispC T st x ξ ω' 0 0 = 0 ∨ (stepDispC T st x ξ ω' 0 0 = slotGamma T st x ξ (omegaNextFlip T ω' x) / (Real.sqrt T.t : ℂ) ∧
      ¬(¬((st.curSt.site x).kind = .auxiliary ∨ T.allAux = true) ∧ T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true)) := by
  have hq : ∀ (el : Finset (Torus3D H.L)) (sv fs : Torus3D H.L → Bool), x ∈ (bfsCascade T.B_cap T.R0 el sv fs x).queried :=
    fun el sv fs => (bfsCascade_root_and_unmarked T.B_cap T.R0 el sv fs x).2.1
  by_cases ht : (st.curSt.site x).kind = .terminal
  · left; unfold stepDispC; exact ite_eq_left ht
  by_cases ha : (st.curSt.site x).kind = .auxiliary ∨ T.allAux = true
  · right
    refine ⟨?_, fun h' => h'.1 ha⟩
    unfold stepDispC slotGamma
    simp only [ht, ha, ite_false, ite_true, and_self]
  by_cases hr : T.isLate = true ∧ 1 ≤ s ∧ omegaNextFlip T ω' x = true
  · left
    have ha' := not_or.1 ha
    unfold stepZdel at h
    unfold stepDispC
    simp only [ht, ha'.1, ha'.2, hr, and_self, ite_false, ite_true] at h ⊢
    by_cases h1 : (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
        (omegaFinalSign T st.savedSign ω') x).aborted = true
    · exact ite_eq_left h1
    · rw [ite_eq_right h1] at h
      exact absurd (hq _ _ _) h
  · right
    refine ⟨?_, fun h' => hr h'.2⟩
    unfold stepDispC
    simp only [ht, ha, hr, ite_false, ite_true, and_self]

end Point

/-! ### Kernels in a box -/

section Mask

variable {V : Type*} [Fintype V] [DecidableEq V] {h : Matrix V V ℂ} {a R W O : ℝ}

/-- Restriction of a complex kernel to a box. -/
def maskM (B : Finset V) (h : Matrix V V ℂ) : Matrix V V ℂ := fun i j => if i ∈ B ∧ j ∈ B then h i j else 0

lemma maskM_le (B : Finset V) (i j : V) : ‖maskM B h i j‖ ≤ ‖h i j‖ := by
  unfold maskM; split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

lemma sqM_mask (B : Finset V) : sqM (maskM B h) = boxK B (sqM h) := by
  ext i j
  unfold sqM maskM boxK
  split_ifs
  · rfl
  · rw [norm_zero, zero_pow two_ne_zero]

lemma _root_.Anderson3D.AugSweep.Ker.mask (H : Ker h a R W O) (B : Finset V) : Ker (maskM B h) a R W O where
  a0 := H.a0
  R0 := H.R0
  V0 := H.V0
  symm x y := by unfold maskM; rw [H.symm x y]; simp only [and_comm]
  entry x y := (maskM_le B x y).trans (H.entry x y)
  row x := (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (maskM_le B x y) 2).trans (H.row x)
  row4 x := (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (maskM_le B x y) 4).trans (H.row4 x)
  op := by
    refine ⟨H.op.1, fun v => ?_⟩
    set w : V → ℂ := fun j => if j ∈ B then v j else 0 with hw
    have e : maskM B h *ᵥ v = fun i => if i ∈ B then (h *ᵥ w) i else 0 := by
      funext i
      change ∑ j, maskM B h i j * v j = _
      split_ifs with hi
      · change _ = ∑ j, h i j * w j
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ B <;> simp [maskM, hw, hi, hj]
      · exact sum_eq_zero fun j _ => by simp [maskM, hi]
    have cutle : ∀ u : V → ℂ, vecNorm (fun i => if i ∈ B then u i else 0) ≤ vecNorm u := fun u => by
      unfold vecNorm vecNormSq
      refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
      dsimp only
      split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    rw [e]
    exact (cutle _).trans ((H.op.2 w).trans (mul_le_mul_of_nonneg_left (cutle v) H.op.1))

end Mask

/-! ### The gain at survivors -/

section Gain

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T}
  [PassFam] {A_pass C_pre : ℝ} (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre st)
  (hsm : TileStepSmallParams P H T C_pre) {x : Torus3D H.L} (hx_rem : x ∈ st.remSlots) (hx_act : x ∈ st.curSt.activeSet)
  {ξ : Bool} {ω' : TileOmega P H T}

lemma coef_symm (hG : st.fullGᵀ = st.fullG) (p : Torus3D H.L × Torus3D H.L) :
    coef T st x ξ ω' p.swap = coef T st x ξ ω' p := by
  unfold coef
  rw [Prod.fst_swap, Prod.snd_swap, stepDispC_symm hG x ξ ω' p.2 p.1]
  ring

lemma coef_off {p : Torus3D H.L × Torus3D H.L} (h : x + p.1 ∉ stepZdel T st x ω') (hp : p ≠ 0) :
    coef T st x ξ ω' p = 0 := by
  unfold coef
  rw [stepDispC_off h fun h0 => hp (Prod.ext h0.1 h0.2), mul_zero]

/-- Constant of the coefficient of a pivot which is not reversed. -/
def pvK (P : ScaleParams) : ℝ := P.C_A * slotGammaMaxConst P.C_r P.c_A

/-- Constant of the gain. -/
def gainK (P : ScaleParams) (C_pre : ℝ) (B_cap : ℕ) : ℝ :=
  P.C_A * P.c_A⁻¹ * (stepGainConst B_cap C_pre P.C_r P.c_A + slotGammaMaxConst P.C_r P.c_A * P.C_r)

include hpre hsm hx_rem hx_act

lemma disp_pivot (h : x ∉ stepZdel T st x ω') :
    ‖stepDispC T st x ξ ω' 0 0‖ ≤ slotGammaMaxConst P.C_r P.c_A * T.t ^ Freedman.aPar / Real.sqrt T.t := by
  have hg : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have ht := T.t_pos
  rcases stepDispC_pivot (ξ := ξ) h with h1 | ⟨h1, h2⟩
  · rw [h1, norm_zero]; positivity
  · rw [h1, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (slotGamma_noncascade_norm_le hpre hsm hx_rem hx_act ξ _ h2) (Real.sqrt_nonneg _)

lemma coef_pivot (h : x ∉ stepZdel T st x ω') :
    ‖coef T st x ξ ω' 0‖ ≤ pvK P * T.t ^ Freedman.aPar / Real.sqrt T.t := by
  unfold coef pvK
  rw [norm_mul]
  refine (mul_le_mul (actA_mul hpre _ _) (disp_pivot hpre hsm hx_rem hx_act h) (norm_nonneg _)
    (P.hcA_pos.le.trans P.hcA_le)).trans_eq (by ring)

/-- **The gain**: the coefficients of a slot times the entries of the row of a survivor. -/
theorem coef_gain {B_cap : ℕ} (hB : T.B_cap ≤ B_cap)
    (hguard : (st.curSt.site x).kind = .coupled → ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p)
    {i : Torus3D H.L} (hi : i ∉ stepZdel T st x ω') :
    ∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, ‖coef T st x ξ ω' p‖ * ‖rawH T st i (x + p.1)‖ ≤
      gainK P C_pre B_cap * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
  have ht0 := T.t_pos
  have ht1 := T.t_le_one
  have hs0 : 0 < Real.sqrt T.t := Real.sqrt_pos.2 ht0
  have hcA := P.hcA_pos
  have hCA : 0 ≤ P.C_A := hcA.le.trans P.hcA_le
  have hCr : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hg : 0 ≤ slotGammaMaxConst P.C_r P.c_A := le_trans (by norm_num) (le_max_left _ _)
  have hS := stepGainConst_pos B_cap hpre.hC_ge1 hCr hcA
  have htb : 0 ≤ T.t ^ (Freedman.betaPar * Freedman.uPar) := Real.rpow_nonneg ht0.le _
  by_cases hiA : i ∈ st.curSt.activeSet
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun p _ => ?_)) (by unfold gainK; positivity)
    rw [show rawH T st i (x + p.1) = 0 by unfold rawH; exact ite_eq_right fun h => hiA h.1, norm_zero, mul_zero]
  have hga : T.t ^ Freedman.aPar ≤ T.t ^ (Freedman.betaPar * Freedman.uPar) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.betaPar Freedman.uPar Freedman.aPar; norm_num)
  have h1 : ∀ p : Torus3D H.L × Torus3D H.L, ‖coef T st x ξ ω' p‖ * ‖rawH T st i (x + p.1)‖ ≤
      P.C_A * P.c_A⁻¹ * (‖stepDispC T st x ξ ω' p.1 p.2‖ * ‖tilePhysH T st i (x + p.1)‖ +
        if p = 0 then slotGammaMaxConst P.C_r P.c_A * P.C_r * T.t ^ (Freedman.betaPar * Freedman.uPar) else 0) := by
    intro p
    have e1 : ‖coef T st x ξ ω' p‖ ≤ P.C_A * ‖stepDispC T st x ξ ω' p.1 p.2‖ := by
      unfold coef; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (actA_mul hpre _ _) (norm_nonneg _)
    have e2 : ‖rawH T st i (x + p.1)‖ ≤ P.c_A⁻¹ * (‖tilePhysH T st i (x + p.1)‖ + if i = x + p.1 then P.C_r * Real.sqrt T.t else 0) := by
      refine (rawH_norm_le hpre i _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
        (inv_nonneg.2 hcA.le))
      split_ifs
      · exact diagR_le hpre i
      · rw [norm_zero]
    have e3 : ‖stepDispC T st x ξ ω' p.1 p.2‖ * (if i = x + p.1 then P.C_r * Real.sqrt T.t else 0) ≤
        if p = 0 then slotGammaMaxConst P.C_r P.c_A * P.C_r * T.t ^ (Freedman.betaPar * Freedman.uPar) else 0 := by
      by_cases hix : i = x + p.1
      · rw [ite_eq_left hix]
        by_cases hp : p = 0
        · subst hp
          rw [ite_eq_left rfl]
          have hxZ : x ∉ stepZdel T st x ω' := by rw [hix, Prod.fst_zero, add_zero] at hi; exact hi
          calc _ ≤ slotGammaMaxConst P.C_r P.c_A * T.t ^ Freedman.aPar / Real.sqrt T.t * (P.C_r * Real.sqrt T.t) :=
                mul_le_mul_of_nonneg_right (disp_pivot hpre hsm hx_rem hx_act hxZ) (by positivity)
            _ = slotGammaMaxConst P.C_r P.c_A * P.C_r * T.t ^ Freedman.aPar := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hga (by positivity)
        · rw [ite_eq_right hp, stepDispC_off (hix ▸ hi) fun h0 => hp (Prod.ext h0.1 h0.2), norm_zero, zero_mul]
      · rw [ite_eq_right hix, mul_zero]
        split_ifs
        · positivity
        · exact le_rfl
    calc _ ≤ (P.C_A * ‖stepDispC T st x ξ ω' p.1 p.2‖) *
          (P.c_A⁻¹ * (‖tilePhysH T st i (x + p.1)‖ + if i = x + p.1 then P.C_r * Real.sqrt T.t else 0)) :=
          mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
      _ = P.C_A * P.c_A⁻¹ * (‖stepDispC T st x ξ ω' p.1 p.2‖ * ‖tilePhysH T st i (x + p.1)‖ +
          ‖stepDispC T st x ξ ω' p.1 p.2‖ * (if i = x + p.1 then P.C_r * Real.sqrt T.t else 0)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl e3) (by positivity)
  refine (sum_le_sum fun p _ => h1 p).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have h2 := stepFillH_row_gain_B_le hpre hsm hB hx_rem hx_act hguard ξ ω' (mem_sdiff.2 ⟨hiA, hi⟩)
  rw [← Finset.sum_product'] at h2
  have h3 : ∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, (if p = 0 then slotGammaMaxConst P.C_r P.c_A * P.C_r *
      T.t ^ (Freedman.betaPar * Freedman.uPar) else 0) ≤ slotGammaMaxConst P.C_r P.c_A * P.C_r *
      T.t ^ (Freedman.betaPar * Freedman.uPar) := by
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity)).trans_eq (by unfold gainK; ring)

/-- The gain with the other displacement. -/
theorem coef_gain' {B_cap : ℕ} (hB : T.B_cap ≤ B_cap)
    (hguard : (st.curSt.site x).kind = .coupled → ∀ p ∈ st.curSt.pendingSet, 10 * T.B_cap * T.R0 < ResetGeom.torusLinfDist H.L x p)
    {i : Torus3D H.L} (hi : i ∉ stepZdel T st x ω') :
    ∑ p ∈ cascadeDispBall T ×ˢ cascadeDispBall T, ‖coef T st x ξ ω' p‖ * ‖rawH T st i (x + p.2)‖ ≤
      gainK P C_pre B_cap * T.t ^ (Freedman.betaPar * Freedman.uPar) := by
  refine le_trans (le_of_eq ?_) (coef_gain (ξ := ξ) hpre hsm hx_rem hx_act hB hguard hi)
  refine sum_equiv (Equiv.prodComm _ _) (fun p => ?_) fun p _ => ?_
  · simp only [mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, and_comm]
  · rw [Equiv.prodComm_apply, coef_symm hpre.hGsym, Prod.fst_swap]

end Gain

end

end Anderson3D.Msd
