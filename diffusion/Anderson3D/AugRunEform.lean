import Anderson3D.AugRunReset
import Anderson3D.AugSweepStmt
import Anderson3D.GapCFormGroup

/-!
# Two-sided comparison of the energy forms, generic part

All inverse forms are read on functions `f` on the torus which vanish off the smaller active set.

* `resF st f`: the restriction of `f` to the active set of `st`; `recOf_inv`: the inverse form of the record of a state.
* `reset_form_legal`: an exact reset which ends at a legal state changes the inverse form by a factor `1 ± resetE P ε`,
  where `ε` bounds the correction.
* `commit_form`: a commit changes it by the factors `(1 ± ε)⁻¹`, `ε ≤ C t^(s/2)`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.OrdinaryTile Anderson3D.GapCRow
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.SweepCommit Anderson3D.GapCForm
open AndersonTools TrialUpdates

noncomputable section

section Restrict

variable {L : ℕ} [NeZero L]

/-- Restriction of a function to the active set. -/
def resF (st : GlobalStageState L) (f : Torus3D L → ℂ) : {i // i ∈ st.activeSet} → ℂ := fun i => f i.1

/-- The inverse form of a state on functions on the torus; only the values on the active set matter. -/
def invF (st : GlobalStageState L) (f : Torus3D L → ℂ) : ℝ := st.activeInvForm (resF st f)

/-- Extension by zero. -/
def extF (S : Finset (Torus3D L)) (g : {i // i ∈ S} → ℂ) : Torus3D L → ℂ := fun x => if h : x ∈ S then g ⟨x, h⟩ else 0

omit [NeZero L] in
lemma extF_mem {S : Finset (Torus3D L)} (g : {i // i ∈ S} → ℂ) (i : {i // i ∈ S}) : extF S g i.1 = g i := by
  unfold extF; rw [dite_eq_left i.2]

lemma sum_resF {S : Finset (Torus3D L)} {R : Type} [AddCommMonoid R] (h : Torus3D L → R) (h0 : ∀ x, x ∉ S → h x = 0) :
    ∑ i : {i // i ∈ S}, h i.1 = ∑ x, h x := by
  rw [Finset.sum_coe_sort S h]
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => h0 x hx

lemma cInner_resF {S : Finset (Torus3D L)} {f : Torus3D L → ℂ} (hf : ∀ x, x ∉ S → f x = 0) (g : Torus3D L → ℂ) :
    Traces.cInner (fun i : {i // i ∈ S} => f i.1) (fun i => g i.1) = Traces.cInner f g :=
  sum_resF (S := S) (fun x => star (f x) * g x) fun x hx => by rw [hf x hx, star_zero, zero_mul]

/-- **The dual form does not see sites at which the charge vanishes and on which the form does not depend.** -/
lemma dualForm_univ {S : Finset (Torus3D L)} (D : ({i // i ∈ S} → ℂ) → ℝ) {f : Torus3D L → ℂ}
    (hf : ∀ x, x ∉ S → f x = 0) :
    dualForm D (fun i => f i.1) = dualForm (fun g : Torus3D L → ℂ => D fun i => g i.1) f := by
  unfold dualForm
  congr 1
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    have e : (fun i : {i // i ∈ S} => extF S g i.1) = g := funext (extF_mem g)
    refine ⟨extF S g, ?_⟩
    have e1 := cInner_resF hf (extF S g)
    rw [e] at e1
    dsimp only
    rw [e, ← e1]
  · rintro ⟨g, rfl⟩
    exact ⟨fun i => g i.1, by rw [cInner_resF hf]⟩

/-- The Dirichlet form of the record. -/
lemma recOf_dir (st : GlobalStageState L) (ht : 0 < st.t) (hA : ∀ i ∈ st.activeSet, st.siteA i ≠ 0)
    (g : Torus3D L → ℂ) : (recOf st).dir st.t g = st.activeDirichlet (resF st g) := by
  have hd : ∀ x, x ∉ st.activeSet → (recOf st).d x = 0 := fun x hx => ite_eq_right hx
  rw [activeDirichlet_eq_dirichletFormC st ht hA]
  unfold Diffu.StageRec.dir dirichletFormC
  congr 1
  rw [← sum_resF (S := st.activeSet) (fun i => ∑ l, st.t * (recOf st).d i * (recOf st).d l *
    ‖(recOf st).g i l‖ ^ 2 * ‖g i - g l‖ ^ 2) fun x hx => Finset.sum_eq_zero fun j _ => by rw [hd x hx]; ring]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_resF (S := st.activeSet) (fun l => st.t * (recOf st).d i.1 * (recOf st).d l *
    ‖(recOf st).g i.1 l‖ ^ 2 * ‖g i.1 - g l‖ ^ 2) fun x hx => by rw [hd x hx]; ring]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ‖(Real.sqrt st.t : ℂ) * st.fullRes i.1 j.1‖ ^ 2 = st.t * ‖st.fullRes i.1 j.1‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht.le]
  dsimp only [recOf, resF]
  rw [e, ite_eq_left i.2, ite_eq_left j.2, ite_eq_left (And.intro i.2 j.2)]
  ring

/-- **The inverse form of the record.** -/
lemma recOf_inv (st : GlobalStageState L) (ht : 0 < st.t) (hA : ∀ i ∈ st.activeSet, st.siteA i ≠ 0)
    {f : Torus3D L → ℂ} (hf : ∀ x, x ∉ st.activeSet → f x = 0) :
    (recOf st).inv st.t f = invF st f := by
  have h := dualForm_univ st.activeDirichlet hf
  refine Eq.trans ?_ h.symm
  unfold Diffu.StageRec.inv
  exact congrArg (fun D => dualForm D f) (funext fun g => recOf_dir st ht hA g)

lemma recOf_p (st : GlobalStageState L) {x : Torus3D L} (hx : x ∈ st.activeSet) : (recOf st).p x = st.siteP x := by
  unfold Diffu.StageRec.p recOf GlobalStageState.siteP pSite
  dsimp only
  rw [ite_eq_left hx, ite_eq_left hx]

lemma updateActiveR_back (st : GlobalStageState L) (r1 s1 r0 s0 : {i // i ∈ st.activeSet} → ℂ) :
    updateActiveR (updateActiveR st r1 s1) r0 s0 = updateActiveR st r0 s0 := by
  have h : ∀ x (hx : x ∉ st.activeSet), (updateActiveR st r1 s1).site x = st.site x := fun x hx => by
    unfold updateActiveR; simp [hx]
  have e : (updateActiveR (updateActiveR st r1 s1) r0 s0).site = (updateActiveR st r0 s0).site := by
    funext x
    by_cases hx : x ∈ st.activeSet
    · have hx' : x ∈ (updateActiveR st r1 s1).activeSet := hx
      change SiteData.mk _ _ _ _ _ _ _ = SiteData.mk _ _ _ _ _ _ _
      rw [dite_eq_left hx', dite_eq_left hx', dite_eq_left hx, dite_eq_left hx]
      rfl
    · have hx' : x ∉ (updateActiveR st r1 s1).activeSet := hx
      change SiteData.mk _ _ _ _ _ _ _ = SiteData.mk _ _ _ _ _ _ _
      rw [dite_eq_right hx', dite_eq_right hx', dite_eq_right hx, dite_eq_right hx, h x hx]
  exact congrArg (GlobalStageState.mk st.stage st.t st.t0 st.E) e

end Restrict

/-! ## The resets -/

section Reset

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}

/-- The constant of a reset in the forms. -/
def resetE (P : ScaleParams) : ℝ := (5 + 12 * (P.C_r / P.c_r) ^ 2) / P.c_r

lemma resetE_nonneg (P : ScaleParams) : 0 ≤ resetE P := by
  have := P.hcr_pos
  unfold resetE; positivity

lemma inv_flip {e X Y : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : (1 + e)⁻¹ * Y ≤ X ∧ X ≤ (1 - e)⁻¹ * Y) :
    (1 - e) * X ≤ Y ∧ Y ≤ (1 + e) * X := by
  obtain ⟨g1, g2⟩ := h
  have h2 : 0 < 1 - e := by linarith
  have h3 : 0 < 1 + e := by linarith
  constructor
  · have := mul_le_mul_of_nonneg_left g2 h2.le
    rwa [mul_inv_cancel_left₀ h2.ne'] at this
  · have := mul_le_mul_of_nonneg_left g1 h3.le
    rwa [mul_inv_cancel_left₀ h3.ne'] at this

lemma legal_invForm_low {N : GlobalStageState H.L} (hleg : LegalStageBoundary P H η N)
    (u : {i // i ∈ N.activeSet} → ℂ) (hu : ∑ i, u i = 0) : P.c_broad * Traces.vecNormSq u ≤ N.activeInvForm u := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ P.hcbroad_pos.le) (hleg.form_broad u hu).1
  have h1 : 0 ≤ N.t0 := by rw [hleg.t0_eq]; exact (H.clock_pos 0).le
  have h2 : 0 ≤ N.t := by rw [hleg.t_eq]; exact (H.clock_pos _).le
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg h1 h2) (GapALegal.invLap_nonneg H.L _))

/-- The comparison of the forms for a reset which starts at a legal state. -/
lemma reset_form_from {N : GlobalStageState H.L} (hleg : LegalStageBoundary P H η N)
    (hTT : IsUnit (termBlockReal N).det) {ε : ℝ} (hε : 0 ≤ ε) (h1 : ε / P.c_r ≤ 1 / 4) (h3 : resetE P * ε < 1)
    (w s0 : {i // i ∈ N.activeSet} → ℂ) (hw : ‖w‖ ≤ ε)
    (hpos : ∀ i : {i // i ∈ N.activeSet}, 0 < ((N.site i.1).rExact + w i).im)
    (hA0 : ∀ i : {i // i ∈ N.activeSet}, (updateActiveR N (fun k => (N.site k.1).rExact + w k) s0).siteA i.1 ≠ 0)
    (f : Torus3D H.L → ℂ) (hv : ∑ i : {i // i ∈ N.activeSet}, f i.1 = 0) :
    (1 + resetE P * ε)⁻¹ * invF N f ≤ invF (updateActiveR N (fun k => (N.site k.1).rExact + w k) s0) f ∧
      invF (updateActiveR N (fun k => (N.site k.1).rExact + w k) s0) f ≤ (1 - resetE P * ε)⁻¹ * invF N f := by
  have hcr := P.hcr_pos
  have ht : 0 < N.t := by rw [hleg.t_eq]; exact H.clock_pos _
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hℓ : ∀ i ∈ N.activeSet, 0 < (N.site i).ℓ := fun i hi => P.hcell_pos.trans_le (hleg.ell_bounds i hi).1
  have hr0 := fun i hi => (hleg.r_bounds i hi).1
  have hb := stage_schur_bridge hL3 N ht hℓ hTT fun i hi => hcr.trans_le (hr0 i hi)
  have hb' := updateActiveR_schur_bridge hL3 N ht hℓ hTT (fun k => (N.site k.1).rExact + w k) s0 hpos
  dsimp only at hb hb'
  have f1 : ∀ y : {i // i ∈ N.activeSet} → ℂ, N.activeInvForm y = dualForm (portDirichlet
      ((stageResetParams N ht hℓ hTT).pVec fun i => (N.site i.1).rExact)
      ((stageResetParams N ht hℓ hTT).matF fun i => (N.site i.1).rExact)) y := fun y => by
    unfold GlobalStageState.activeInvForm GlobalStageState.activeDirichlet
    rw [hb.2.2.2.2.2.2.2.1]
    congr 1; funext g; congr 1; funext i
    exact hb.2.2.2.2.2.2.2.2 i
  have f2 : invF (updateActiveR N (fun k => (N.site k.1).rExact + w k) s0) f = dualForm (portDirichlet
      ((stageResetParams N ht hℓ hTT).pVec fun k => (N.site k.1).rExact + w k)
      ((stageResetParams N ht hℓ hTT).matF fun k => (N.site k.1).rExact + w k)) (resF N f) := by
    have hF := hb'.2.2.2.2.2.2.2.1
    unfold invF GlobalStageState.activeInvForm GlobalStageState.activeDirichlet
    rw [hF]
    congr 1; funext g; congr 1; funext i
    exact hb'.2.2.2.2.2.2.2.2 i
  have e : (5 + 12 * (P.C_r / P.c_r) ^ 2) * (ε / P.c_r) = resetE P * ε := by unfold resetE; ring
  have h := (postReset_comparison_form_A (stageResetParams N ht hℓ hTT) (fun i => (N.site i.1).rExact) w hcr
    P.hcr_le hε h1 P.hcbroad_pos hw (fun i => hr0 i.1 i.2) (fun i => (hleg.r_bounds i.1 i.2).2.1)
    (fun i => by
      rw [← hb.2.2.2.1 i]
      exact norm_pos_iff.1 (P.hcA_pos.trans_le (hleg.A_bounds i.1 i.2).1))
    (fun i h0 => hA0 i ((hb'.2.2.2.1 i).trans h0)) (by rw [e]; exact h3)
    (fun y hy => by rw [← f1 y]; exact legal_invForm_low hleg y hy)).2 (resF N f) hv
  rw [e] at h
  have f3 : invF N f = _ := f1 (resF N f)
  rw [f3, f2]
  exact h

/-- **The inverse form through an exact reset which ends at a legal state.** -/
theorem reset_form_legal (st : GlobalStageState H.L) (hTT : IsUnit (termBlockReal st).det)
    (z rS : {i // i ∈ st.activeSet} → ℂ)
    (hleg : LegalStageBoundary P H η (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS))
    {ε : ℝ} (hzε : ‖z‖ ≤ ε) (h1 : ε / P.c_r ≤ 1 / 4) (h2 : sitC P * ε < P.c_A) (h3 : resetE P * ε < 1)
    (f : Torus3D H.L → ℂ) (hu : ∑ i : {i // i ∈ st.activeSet}, f i.1 = 0) :
    (1 - resetE P * ε) * invF st f ≤ invF (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS) f ∧
      invF (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS) f ≤ (1 + resetE P * ε) * invF st f := by
  have hcr := P.hcr_pos
  have hε : 0 ≤ ε := (norm_nonneg z).trans hzε
  have h1' : ε ≤ P.c_r / 4 := by rw [div_le_iff₀ hcr] at h1; linarith
  have hz2 : ‖z‖ ≤ P.c_r / 2 := by linarith
  have hAc := fun i hi => reset_A_legal st z rS hleg hz2 hzε (i := i) hi
  have hback : updateActiveR (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS)
      (fun k => ((updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).site k.1).rExact + -z k)
      (fun k => (st.site k.1).rStored) = st := by
    refine (updateActiveR_back st _ _ _ _).trans ?_
    have e : (fun k : {i // i ∈ st.activeSet} =>
        ((updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).site k.1).rExact + -z k) =
        fun k => (st.site k.1).rExact := funext fun k => by
      rw [updateActiveR_rExact st _ rS k.1 k.2]; ring
    exact (congrArg (fun r => updateActiveR st r fun k => (st.site k.1).rStored) e).trans (updateActiveR_self st)
  have q := reset_form_from hleg hTT hε h1 h3 (fun k => -z k) (fun k => (st.site k.1).rStored)
    ((norm_neg z).le.trans hzε)
    (fun i => by
      have h5 := (hleg.r_bounds i.1 i.2).1
      have h6 := (abs_le.1 (Complex.abs_im_le_norm (z i))).2
      have h7 := norm_le_pi_norm z i
      rw [Complex.add_im, Complex.neg_im]; linarith)
    (fun i => by
      rw [hback]
      have h5 := (hleg.A_bounds i.1 i.2).1
      have h6 := hAc i.1 i.2
      intro h0
      rw [h0, sub_zero] at h6; linarith) f hu
  rw [hback] at q
  exact inv_flip (mul_nonneg (resetE_nonneg P) hε) h3 q

end Reset

/-! ## The commit -/

section Commit

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}

/-- **The inverse form through a commit**, from the primal bounds for the surviving sites. -/
theorem commit_two_sided {st : GlobalStageState H.L} (hleg : LegalStageBoundary P H η st) (V F : Finset (Torus3D H.L))
    {ε₃ ε₄ : ℝ} (hε₃ : 0 ≤ ε₃) (hε₄ : 0 ≤ ε₄)
    (hprim : let R_sub : Finset {x // x ∈ st.activeSet} :=
        Finset.univ.filter (fun i => i.1 ∈ (cst P.σ η st V F).activeSet)
      let p : {x // x ∈ st.activeSet} → ℝ := fun i => (st.site i.1).rExact.im
      let h₀ : Matrix {x // x ∈ st.activeSet} {x // x ∈ st.activeSet} ℂ :=
        fun i j => (Real.sqrt st.t : ℂ) * st.fullRes i.1 j.1
      let h₁ : Matrix {x // x ∈ st.activeSet} {x // x ∈ st.activeSet} ℂ :=
        fun i j => (Real.sqrt st.t : ℂ) * (cst P.σ η st V F).fullRes i.1 j.1
      ∀ f : {x // x ∈ st.activeSet} → ℂ, ∃ (delMean : {x // x ∈ st.activeSet} → ℂ) (E_b : ℝ), 0 ≤ E_b ∧
        survFormC R_sub (fun i j => p i * p j * ‖h₁ i j - h₀ i j‖ ^ 2) f ≤ ε₃ * E_b ∧
        incidentFormC R_sub (fun i j => p i * p j * ‖h₀ i j‖ ^ 2) (gridCubeMeanExtension R_sub delMean f) ≤ ε₄ * E_b ∧
        traceFormC R_sub (fun i j => p i * p j * ‖h₀ i j‖ ^ 2) f ≤ P.c_broad⁻¹ * E_b ∧
        E_b ≤ P.C_broad * traceFormC R_sub (fun i j => p i * p j * ‖h₀ i j‖ ^ 2) f)
    (hε : commitEps P ε₃ ε₄ < 1) {f : Torus3D H.L → ℂ} (hf : ∀ x, x ∉ (cst P.σ η st V F).activeSet → f x = 0)
    (hf0 : ∑ x, f x = 0) :
    (1 + commitEps P ε₃ ε₄)⁻¹ * invF st f ≤ invF (cst P.σ η st V F) f ∧
      invF (cst P.σ η st V F) f ≤ (1 - commitEps P ε₃ ε₄)⁻¹ * invF st f := by
  classical
  have ht : 0 < st.t := hleg.t_eq ▸ H.clock_pos st.stage
  have hsub : (cst P.σ η st V F).activeSet ⊆ st.activeSet := by
    rw [cst, applySimultaneousCommit_activeSet]; exact Finset.sdiff_subset
  let R_sub : Finset {x // x ∈ st.activeSet} := Finset.univ.filter (fun i => i.1 ∈ (cst P.σ η st V F).activeSet)
  let p : {x // x ∈ st.activeSet} → ℝ := fun i => (st.site i.1).rExact.im
  let h₀ : Matrix {x // x ∈ st.activeSet} {x // x ∈ st.activeSet} ℂ :=
    fun i j => (Real.sqrt st.t : ℂ) * st.fullRes i.1 j.1
  let h₁ : Matrix {x // x ∈ st.activeSet} {x // x ∈ st.activeSet} ℂ :=
    fun i j => (Real.sqrt st.t : ℂ) * (cst P.σ η st V F).fullRes i.1 j.1
  let w₀ : {x // x ∈ st.activeSet} → {x // x ∈ st.activeSet} → ℝ := fun i j => p i * p j * ‖h₀ i j‖ ^ 2
  let w₁ : {x // x ∈ st.activeSet} → {x // x ∈ st.activeSet} → ℝ := fun i j => p i * p j * ‖h₁ i j‖ ^ 2
  have hp_nn : ∀ i, 0 ≤ p i := fun i => P.hcr_pos.le.trans (hleg.r_bounds i.1 i.2).1
  have hw₀_nn : ∀ i j, 0 ≤ w₀ i j := fun i j => mul_nonneg (mul_nonneg (hp_nn i) (hp_nn j)) (sq_nonneg _)
  have hA_ne : ∀ i ∈ st.activeSet, st.siteA i ≠ 0 := fun i hi =>
    norm_pos_iff.mp (lt_of_lt_of_le P.hcA_pos (hleg.A_bounds i hi).1)
  have hA_ne' : ∀ i ∈ (cst P.σ η st V F).activeSet, (cst P.σ η st V F).siteA i ≠ 0 := fun i hi => by
    rw [cst, applySimultaneousCommit_siteA_surv st P.σ η V F hi]
    exact hA_ne i (hsub hi)
  have hCb : 0 < P.C_broad := P.hcbroad_pos.trans_le P.hcbroad_le
  have hcb := P.hcbroad_pos
  have hε_nn : 0 ≤ commitEps P ε₃ ε₄ := by unfold commitEps; positivity
  have hprimal : ∀ f : {x // x ∈ st.activeSet} → ℂ,
      (1 - commitEps P ε₃ ε₄) * traceFormC R_sub w₀ f ≤ survFormC R_sub w₁ f ∧
      survFormC R_sub w₁ f ≤ (1 + commitEps P ε₃ ε₄) * traceFormC R_sub w₀ f := by
    intro f
    rcases hprim f with ⟨delMean, E_b, hEb, heq3, heq4, hb_hi, hb_lo⟩
    have hcomp := (simultaneous_real_form_comparison R_sub p hp_nn h₀ h₁ delMean f
      hEb hε₃ hε₄ (inv_nonneg.2 hcb.le) heq3 heq4 hb_hi hb_lo).2
    have habs := abs_le.mp hcomp
    change -(commitEps P ε₃ ε₄ * _) ≤ _ ∧ _ ≤ commitEps P ε₃ ε₄ * _ at habs
    exact ⟨by linarith, by linarith⟩
  have hDir0 : ∀ g : {x // x ∈ st.activeSet} → ℂ, st.activeDirichlet g = dirichletFormC w₀ g := fun g =>
    activeDirichlet_eq_dirichletFormC st ht hA_ne g
  have hDir1 : ∀ g : {x // x ∈ st.activeSet} → ℂ, survFormC R_sub w₁ g =
      (cst P.σ η st V F).activeDirichlet (fun i => g ⟨i.1, hsub i.2⟩) := fun g => by
    rw [activeDirichlet_eq_dirichletFormC (cst P.σ η st V F) ht hA_ne']
    unfold survFormC dirichletFormC
    congr 1
    let eR : {x // x ∈ (cst P.σ η st V F).activeSet} ≃ {i : {x // x ∈ st.activeSet} // i ∈ R_sub} :=
      { toFun := fun i => ⟨⟨i.1, hsub i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        invFun := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.sum_coe_sort R_sub (fun i => ∑ j ∈ R_sub, w₁ i j * ‖g i - g j‖ ^ 2)]
    refine (Fintype.sum_equiv eR _ _ fun i => ?_).symm
    rw [← Finset.sum_coe_sort R_sub (fun j => w₁ (eR i).1 j * ‖g (eR i).1 - g j‖ ^ 2)]
    refine Fintype.sum_equiv eR _ _ fun j => ?_
    have hri := (applySimultaneousCommit_site_surv st P.σ η V F i.2).2.2.2.2.2.1
    have hrj := (applySimultaneousCommit_site_surv st P.σ η V F j.2).2.2.2.2.2.1
    dsimp only [eR, w₁, p, h₁, cst]; rw [hri, hrj]; rfl
  have hfst : ∀ x, x ∉ st.activeSet → f x = 0 := fun x hx => hf x fun h => hx (hsub h)
  have hX1 : invF (cst P.σ η st V F) f = dualForm (survFormC R_sub w₁) (resF st f) := by
    refine (dualForm_univ (cst P.σ η st V F).activeDirichlet hf).trans
      (Eq.trans ?_ (dualForm_univ (survFormC R_sub w₁) hfst).symm)
    exact congrArg (fun D => dualForm D f) (funext fun g => (hDir1 fun i => g i.1).symm)
  have hpad : zeroPad R_sub (resF st f) = resF st f := funext fun i => by
    unfold zeroPad resF
    by_cases hi : i.1 ∈ (cst P.σ η st V F).activeSet
    · have hm : i ∈ R_sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact ite_eq_left hm
    · have hm : i ∉ R_sub := fun h => hi (Finset.mem_filter.mp h).2
      rw [ite_eq_right hm, hf i.1 hi]
  have hneut : ∑ i, resF st f i = 0 := (sum_resF f hfst).trans hf0
  have hbdd0 : BddAbove { y : ℝ | ∃ g : {x // x ∈ st.activeSet} → ℂ,
      y = 2 * (Traces.cInner (resF st f) g).re - dirichletFormC w₀ g } := by
    have hD_eq : dirichletFormC w₀ = st.activeDirichlet := funext fun g => (hDir0 g).symm
    rw [hD_eq]
    exact dualForm_bddAbove_of_lower_bound st.activeDirichlet hcb
      (fun g => by rw [← hD_eq]; exact dirichletFormC_nonneg hw₀_nn g)
      (fun u hu => legal_invForm_low hleg u hu) _ hneut
  have htr : dualForm (traceFormC R_sub w₀) (resF st f) = invF st f := by
    have h1 := dualForm_traceFormC_eq_zeroPad R_sub hw₀_nn (resF st f) (by rwa [hpad])
    rw [hpad] at h1; rw [h1]
    unfold invF GlobalStageState.activeInvForm; congr 1; exact funext fun g => (hDir0 g).symm
  have hbdd_tr : BddAbove { y : ℝ | ∃ g : {x // x ∈ st.activeSet} → ℂ,
      y = 2 * (Traces.cInner (resF st f) g).re - traceFormC R_sub w₀ g } := by
    rcases hbdd0 with ⟨M, hM⟩
    refine ⟨M, fun _ ⟨g, hy⟩ => ?_⟩
    rw [hy]
    have hle : 2 * (Traces.cInner (resF st f) g).re - M ≤ traceFormC R_sub w₀ g := by
      unfold traceFormC
      refine le_csInf ⟨dirichletFormC w₀ g, g, fun _ _ => rfl, rfl⟩ ?_
      rintro _ ⟨g', hgf, rfl⟩
      have hin : Traces.cInner (resF st f) g' = Traces.cInner (resF st f) g :=
        Finset.sum_congr rfl fun i _ => by
          by_cases hi : i.1 ∈ (cst P.σ η st V F).activeSet
          · rw [hgf i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
          · rw [show resF st f i = 0 from hf i.1 hi, star_zero, zero_mul, zero_mul]
      have hMg := hM ⟨g', rfl⟩; rw [hin] at hMg; linarith
    linarith
  have h := dualForm_comparison_of_primal (survFormC R_sub w₁) (traceFormC R_sub w₀) (resF st f)
    hε_nn hε (fun a g => traceFormC_smul_real R_sub hw₀_nn a g)
    (fun g => (hprimal g).1) (fun g => (hprimal g).2) hbdd_tr
  rw [← hX1, htr] at h
  exact h

/-- **The inverse form through a commit of the run.** `C` and `t₁` are the constants of `commitEps_le`; the hypothesis
`hmain` is its statement, so that one pair serves all parameters with the same numerical constants. -/
theorem commit_form {C_out C t₁ : ℝ} (hCo : 0 ≤ C_out) (hC : 0 < C)
    (hmain : ∀ t t0 : ℝ, 0 < t → t ≤ t₁ → 0 < t0 → t0 ≤ 1 →
      commitEps P (e3 P (GapCForm.rowC C_out) t t0) (e4 P t t0) ≤ C * t ^ (Freedman.sPar / 2))
    {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop}
    (R : CommitRows P H η st V F leaf C_out) (hne : (cst P.σ η st V F).activeSet.Nonempty)
    (htle : st.t ≤ min t₁ (min (min (1 / 100) (12 / P.c_r)) ((1 / (4 * C)) ^ (Freedman.sPar / 2)⁻¹))) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ C * st.t ^ (Freedman.sPar / 2) ∧ ε ≤ 1 / 4 ∧
      ∀ f : Torus3D H.L → ℂ, (∀ x, x ∉ (cst P.σ η st V F).activeSet → f x = 0) → ∑ x, f x = 0 →
        (1 + ε)⁻¹ * invF st f ≤ invF (cst P.σ η st V F) f ∧ invF (cst P.σ η st V F) f ≤ (1 - ε)⁻¹ * invF st f := by
  have hloc := locC_nonneg hCo
  have hrC : 0 ≤ GapCForm.rowC C_out := by unfold GapCForm.rowC; positivity
  have hs2 : 0 < Freedman.sPar / 2 := by unfold Freedman.sPar; norm_num
  have ht := R.t_pos
  have hta : st.t ≤ t₁ := htle.trans (min_le_left _ _)
  have htb : st.t ≤ 1 / 100 := htle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htd : st.t ≤ 12 / P.c_r :=
    htle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htc : st.t ≤ (1 / (4 * C)) ^ (Freedman.sPar / 2)⁻¹ :=
    htle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht1 : st.t ≤ 1 := by linarith
  have hleg := R.leg
  have ht0 : 0 < st.t0 := hleg.t0_eq ▸ H.clock_pos 0
  have ht01 : st.t0 ≤ 1 := hleg.t0_eq ▸ H.ht0_le1
  obtain ⟨hinv1, hinv2, -⟩ := R.decay_post
  set u : ℝ := st.t⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr ht
  have hu1 : 100 ≤ u := by
    have := one_div_le_one_div_of_le ht htb
    rw [one_div_one_div, one_div] at this; exact this
  have hRle := cubeR_le ht ht1
  rw [← hu] at hRle
  have hpw : ∀ n : ℕ, st.t ^ (-(n : ℝ)) = u ^ n := fun n => by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, hu, inv_pow]
  have hp8 : st.t ^ (-(8 : ℝ)) = u ^ 8 := by simpa using hpw 8
  have hp5 : st.t ^ (-5 : ℝ) = u ^ 5 := by simpa using hpw 5
  have hu4 : 0 < u ^ 4 := by positivity
  have h5 : 18 * (cubeR st.t : ℝ) ≤ u ^ 5 := by
    calc _ ≤ 36 * u ^ 4 := by linarith
      _ ≤ u * u ^ 4 := mul_le_mul_of_nonneg_right (by linarith) hu4.le
      _ = _ := by ring
  have h8 : 18 * (cubeR st.t : ℝ) < 1 / 2 * st.t ^ (-(8 : ℝ)) := by
    rw [hp8]
    have h1 : (100 : ℝ) * u ^ 5 ≤ u ^ 8 := by
      calc (100 : ℝ) * u ^ 5 ≤ u ^ 3 * u ^ 5 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [mul_le_mul hu1 hu1 (by norm_num) hu0.le]
        _ = _ := by ring
    have h2 : 0 < u ^ 5 := by positivity
    linarith
  have hL6 : 6 * cubeR st.t < H.L := by
    have h1 : st.t ^ (-(20 : ℝ)) ≤ (H.L : ℝ) := by
      have hm : H.clock H.m ≤ st.t := by
        rw [hleg.t_eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hleg.stage_le)
          (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
      refine le_trans ?_ H.hL_ge_tm20
      exact Real.rpow_le_rpow_of_nonpos (H.clock_pos _) hm (by norm_num)
    have h2 : st.t ^ (-(20 : ℝ)) = u ^ 20 := by simpa using hpw 20
    rw [h2] at h1
    have h3 : u ^ 5 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : (1 : ℝ) ≤ cubeR st.t := by exact_mod_cast cubeR_pos ht
    have : 6 * (cubeR st.t : ℝ) < H.L := by linarith
    exact_mod_cast this
  have hn0 : 0 ≤ 2 * st.t ^ (-(1 + Freedman.ehPar)) := mul_nonneg zero_le_two (Real.rpow_nonneg ht.le _)
  have hcr := P.hcr_pos
  have h12 : st.t * P.c_r ≤ 12 := by rwa [le_div_iff₀ hcr] at htd
  have D := commit_edgeData hleg V F h12 ⟨hinv1, hinv2⟩ R.met (R := cubeR st.t) hn0
    (fun S hS => count_cube R.rule ht R.t_le4 h8 S hS)
    (m₁ := GapCForm.rowC C_out * st.t ^ Freedman.sPar)
    (n₁ := GapCForm.rowC C_out * st.t ^ (-(1 + Freedman.deltaPar / 2)))
    (fun i hi => (R.h1_row_sq hi).trans (mul_le_mul_of_nonneg_right (by unfold GapCForm.rowC; linarith)
      (Real.rpow_nonneg ht.le _)))
    (fun S hS => by
      have h := R.h2_cube_sq S fun x hx y hy => by
        rw [hp5]; refine le_trans ?_ h5; exact_mod_cast hS x hx y hy
      rwa [show (1 / 2 : ℝ) * Freedman.deltaPar = Freedman.deltaPar / 2 by ring] at h)
  have he := hmain st.t st.t0 ht hta ht0 ht01
  have hK0 : 0 ≤ P.C_r ^ 2 * (st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2) := by
    positivity
  have hc0 : 0 < st.t * P.c_r / 24 := by positivity
  have hW := wardW_nonneg P
  have hMa : 0 ≤ P.C_r ^ 2 * (Real.sqrt (2 * st.t ^ (-(1 + Freedman.ehPar)) *
      ((3 / 4 : ℝ) * st.t ^ (1 + Freedman.deltaPar))) / P.c_A ^ 2 +
      st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2 *
        expT (st.t * P.c_r / 24) (cubeR st.t)) := by
    have := expT_nonneg hc0 (cubeR st.t); positivity
  have hM3 : 0 ≤ P.C_r ^ 2 * (GapCForm.rowC C_out * st.t ^ Freedman.sPar) := by positivity
  have hN3 : 0 ≤ P.C_r ^ 2 * (GapCForm.rowC C_out * st.t ^ (-(1 + Freedman.deltaPar / 2))) := by positivity
  have hq : C * st.t ^ (Freedman.sPar / 2) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow ht.le htc hs2.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs2.ne', Real.rpow_one] at h1
    calc _ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = _ := by field_simp
  have he0 : 0 ≤ commitEps P (e3 P (GapCForm.rowC C_out) st.t st.t0) (e4 P st.t st.t0) := by
    have hb : 0 ≤ st.t0 * st.t := by positivity
    have h3 := edgeC_nonneg hM3 hN3 (by positivity : (0 : ℝ) ≤
      4 * (P.C_r ^ 2 * (st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2))) hc0 (cubeR st.t)
    have h4 := edgeC_nonneg (by positivity : 0 ≤ P.C_r ^ 2 * wardW P)
      (by positivity : 0 ≤ 2 * (2 * st.t ^ (-(1 + Freedman.ehPar))) * (P.C_r ^ 2 * wardW P)) hK0 hc0
      (cubeR st.t)
    have hCb : 0 < P.C_broad := P.hcbroad_pos.trans_le P.hcbroad_le
    unfold commitEps e3 e4 eps3 eps4
    positivity
  have hK3 : 0 ≤ 4 * (P.C_r ^ 2 * (st.t * decG st.t P.c_r (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ^ 2)) := by
    positivity
  have hP0 : 0 ≤ P.C_r ^ 2 * wardW P := by positivity
  have hb : 0 ≤ st.t0 * st.t := by positivity
  have hE3 : 0 ≤ e3 P (GapCForm.rowC C_out) st.t st.t0 := by
    have h3 := edgeC_nonneg hM3 hN3 hK3 hc0 (cubeR st.t)
    unfold e3 eps3; positivity
  have hE4 : 0 ≤ e4 P st.t st.t0 := by
    have h4 := edgeC_nonneg hP0 (by positivity : 0 ≤ 2 * (2 * st.t ^ (-(1 + Freedman.ehPar))) * (P.C_r ^ 2 * wardW P))
      hK0 hc0 (cubeR st.t)
    unfold e4 eps4; positivity
  refine ⟨_, he0, he, he.trans hq, fun f hf hf0 => ?_⟩
  exact commit_two_sided hleg V F hE3 hE4
    (fun f => commit_primal hleg V F hne D (cubeR_pos ht) hL6 (by positivity) hMa hn0 hK0 hM3 hN3 hK3 hc0 f)
    ((he.trans hq).trans_lt (by norm_num)) hf hf0

end Commit

end

end Anderson3D.AugSweep
