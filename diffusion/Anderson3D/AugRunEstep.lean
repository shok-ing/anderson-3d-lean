import Anderson3D.AugRunEform
import Anderson3D.AugRunKclose

/-!
# The weights and the energy form through one stage

* `sweep_compare`: through one sweep the weights `p` change by a factor `1 ± e`, and the inverse form is, up to `1 ± e`,
  the affine expression `q X + w ∑ p⁻² |f|²` of the entering state. Input: the form exports of the finished sweep.
* `StageView.p_step`: `|p_{n+1} - p_n| ≤ pstepK k · x_n · p_n` at every survivor and every stage, `x_n = clock n ^ rateExp`.
* `StageView.energy`: the inverse form of the next state against the affine expression, with the factor
  `1 ± affK · x_n`, below a threshold for the clock.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.OrdinaryTile Anderson3D.GapCRow
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.GapALegalForm Anderson3D.GapAJoin
open Anderson3D.GapBIn (cOut)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open Anderson3D.SweepCommit Anderson3D.GapCForm
open AndersonTools TrialUpdates

noncomputable section

/-! ## The sweep -/

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s}
  {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {τ τ' η : Torus3D H.L → Bool}

/-- The affine expression of the entering state. -/
def affY (q w : ℝ) {L : ℕ} [NeZero L] (st : GlobalStageState L) (f : Torus3D L → ℂ) : ℝ :=
  q * invF st f + w * ∑ x, (st.siteP x)⁻¹ ^ 2 * ‖f x‖ ^ 2

/-- The comparison of the state `sw` after a sweep with the entering state `st0`, with relative error `e`: weights, and
the inverse form. -/
def SweepCmp (P : ScaleParams) (e : ℝ) {L : ℕ} [NeZero L] (st0 sw : GlobalStageState L) : Prop :=
  sw.activeSet ⊆ st0.activeSet ∧
    (∀ i ∈ sw.activeSet, 0 < st0.siteP i ∧ 0 < sw.siteP i ∧
      (1 - e) * st0.siteP i ≤ sw.siteP i ∧ sw.siteP i ≤ (1 + e) * st0.siteP i) ∧
    (e < 1 → ∀ f : Torus3D L → ℂ, (∀ x, x ∉ sw.activeSet → f x = 0) → ∑ x, f x = 0 →
      (1 + e)⁻¹ * affY P.q P.w st0 f ≤ invF sw f ∧ invF sw f ≤ (1 - e)⁻¹ * affY P.q P.w st0 f)

lemma weight_num {a b κ e : ℝ} (ha : 0 < a) (h1 : a ≤ (1 + κ) * b) (hκ : 0 ≤ κ) (hκe : κ ≤ e)
    (h2 : a⁻¹ ^ 2 ≤ (1 + e) * b⁻¹ ^ 2) : 0 < b ∧ (1 - e) * a ≤ b ∧ b ≤ (1 + e) * a := by
  have hb : 0 < b := by
    by_contra h
    have h5 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + κ) (not_lt.1 h)
    linarith
  refine ⟨hb, ?_, ?_⟩
  · have h3 : (1 - e) * a ≤ (1 - κ) * a := mul_le_mul_of_nonneg_right (by linarith) ha.le
    by_cases h4 : κ ≤ 1
    · have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - κ)
      nlinarith [mul_nonneg (mul_nonneg hκ hκ) hb.le]
    · have h5 := mul_nonneg (by linarith : 0 ≤ κ - 1) ha.le
      linarith
  · have h3 : b ^ 2 ≤ (1 + e) * a ^ 2 := by
      rw [inv_pow, inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)] at h2
      linarith
    have h4 : (1 + e) * a ^ 2 ≤ ((1 + e) * a) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)
    exact (pow_le_pow_iff_left₀ hb.le (by nlinarith) two_ne_zero).1 (h3.trans h4)

/-- **Weights and forms through one sweep.** -/
theorem sweep_compare (hW : WeightRoom P) (I : Incl P) (p : Profile) (hV : SweepScheduleValid sch)
    (hT : SweepTruth sch ω st0 τ τ' η) (hC : TrialsCommitted sch ω d st0)
    (hb : BufferedLegal P H (bufOf P H I p) s η st0) {c : SiteConst} {e : ℝ} (hc : SiteFit P H s c e)
    (hR : EnergyRecords P st0 (sweepN sch d) (sweepSeq sch ω d st0) ((bufOf P H I p).C_broad s)
      ((P.c_r / P.C_A) ^ 2) e) :
    SweepCmp P e st0 (sweepEndM sch ω d st0) := by
  classical
  have hleg := hb.legal
  have ht := H.clock_pos s
  have ht1 := H.clock_le_one s
  have hst : st0.t = H.clock s := by rw [hleg.t_eq, hb.stage_eq]
  have hrS : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored‖ ≤ c.Cr := fun i hi => by
    have h1 := hleg.stored_prec i hi
    have h2 := (hleg.r_bounds i hi).2.2
    have h3 : st0.t ^ (5000 : ℕ) ≤ 1 := by rw [hst]; exact pow_le_one₀ ht.le ht1
    have h4 := norm_sub_norm_le (st0.site i).rStored (st0.site i).rExact
    linarith [hc.Cr]
  have hD0 := siteData_of_legal hleg c hc.Ma (by linarith [hc.Cr]) hc.m hrS
    (fun i hi => (hleg.stored_prec i hi).trans (by rw [hst]; exact hc.e_ge))
  rw [hst] at hD0
  have hMa := (reportMag_le_lam H (s + 1)).trans hc.Ma
  have hE := sweepSeq_ends τ τ' η hMa hV hT hC hst hD0
  have hS := sweepSeq_path τ τ' η hMa hV hT hC hD0
  have hCN := sweepSeq_convNorm τ τ' η hV hT hC hD0
  have hce : 0 ≤ c.e := (pow_nonneg ht.le _).trans hc.e_ge
  have hcMa : 0 ≤ c.Ma := (lam_nonneg' H).trans hc.Ma
  have hcCr : 0 ≤ c.Cr := by have := hc.Cr; have := P.hcr_pos; have := P.hcr_le; linarith
  obtain ⟨hκ0, hκe⟩ := κc_le_εc c (by unfold convA; positivity)
  have hε0 : 0 ≤ c.εc := by linarith
  have he0 : 0 ≤ e := hε0.trans hc.εc_le
  have hbox := portWeight_box hW I p hb
  have hweight : ∀ i ∈ (sweepEndM sch ω d st0).activeSet, 0 < st0.siteP i ∧ 0 < (sweepEndM sch ω d st0).siteP i ∧
      (1 - e) * st0.siteP i ≤ (sweepEndM sch ω d st0).siteP i ∧
      (sweepEndM sch ω d st0).siteP i ≤ (1 + e) * st0.siteP i := by
    intro i hi
    have hi' : i ∈ (sweepSeq sch ω d st0 (sweepN sch d)).act := by rw [hE.exit.act_eq]; exact hi
    have h1 := (hCN.p_le hS hκ0 _ le_rfl hi').2
    have h2 := hS.p_ratio hε0 hi'
    rw [show massP (sweepSeq sch ω d st0 0) i = st0.siteP i from massP_eq hE.entry (hE.sub hi),
      show massP (sweepSeq sch ω d st0 (sweepN sch d)) i = (sweepEndM sch ω d st0).siteP i from massP_eq hE.exit hi]
      at h1 h2
    have h3 := (hbox i (hE.sub hi)).1
    obtain ⟨g1, g2, g3⟩ := weight_num (e := e) h3 h1 hκ0 (by linarith [hc.εc_le])
      (h2.trans (mul_le_mul_of_nonneg_right (by linarith [hc.εc_le]) (sq_nonneg _)))
    exact ⟨h3, g1, g2, g3⟩
  refine ⟨hE.sub, hweight, fun he1 f hf hf0 => ?_⟩
  obtain ⟨N, M_ov, bd, Qa, Ra, Fa, δ, ε_a, e1, e2, e3, e4, e5, e6⟩ := hR
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht0' : 0 < st0.t := by rw [hst]; exact ht
  have ht00 : 0 < st0.t0 := by rw [hleg.t0_eq]; exact H.clock_pos _
  have hne : st0.activeSet.Nonempty := by
    rw [← Finset.card_pos]
    have h1 := hleg.active_frac
    have h2 : 0 < H.L ^ 3 := by have := H.hL_ge8; positivity
    omega
  have hcb : 0 < (bufOf P H I p).c_broad s := P.hcbroad_pos.trans_le (le_lin_down I.hcbroad (p.le_one s))
  have hCb : 0 < (bufOf P H I p).C_broad s := by
    obtain ⟨i, hi⟩ := hne
    exact hcb.trans_le ((hbox i hi).2.2.1.trans (hbox i hi).2.2.2)
  have hCA : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  have hA : ∀ i ∈ st0.activeSet, st0.siteA i ≠ 0 := fun i hi =>
    norm_pos_iff.1 (P.hcA_pos.trans_le (hleg.A_bounds i hi).1)
  have hU : IsUnit st0.fullOp.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ hleg.inv_right)
  have hM := portMass_eq_sq hL3 st0 hU ht0'.le hA hleg.exact_reset
  have hsym := activeF_symm hL3 st0 hleg.inv_left
  have hwq' : P.w ≤ P.q := by have := P.hwq; have := P.hq_lo; linarith
  have hX := hX_rel_of_mass hwq' hE hne (mul_pos ht00 ht0')
    (fun k hk i hi => (hS.A_p k hk i hi).2) (m₀ := (P.c_r / P.C_A) ^ 2)
    (by have := P.hcr_pos; positivity) hcb hCb (fun i hi => (hbox i hi).1) hsym
    (fun i => by rw [hM i]; exact (hbox i.1 i.2).2.1) hb.broad_buf e1 e2 e3 e4 e5 e6 he1
    (resF (sweepEndM sch ω d st0) f) ((sum_resF f hf).trans hf0)
  have hz : (fun i : {i // i ∈ st0.activeSet} => if hi : i.1 ∈ (sweepEndM sch ω d st0).activeSet then
      resF (sweepEndM sch ω d st0) f ⟨i.1, hi⟩ else 0) = resF st0 f := funext fun i => by
    by_cases hi : i.1 ∈ (sweepEndM sch ω d st0).activeSet
    · rw [dite_eq_left hi]; rfl
    · rw [dite_eq_right hi]; exact (hf i.1 hi).symm
  have hfst : ∀ x, x ∉ st0.activeSet → f x = 0 := fun x hx => hf x fun h => hx (hE.sub h)
  have hneut : ∑ i, resF st0 f i = 0 := (sum_resF f hfst).trans hf0
  have hDnn : ∀ g, 0 ≤ portDirichlet (fun i : {i // i ∈ st0.activeSet} => st0.siteP i.1) st0.activeF g :=
    activeDirichlet_nonneg st0 fun i hi => (hbox i hi).1.le
  have hdual := twoPort_dualForm_exact_decomp P.hw_pos P.hq0 P.hwq
    (fun i : {i // i ∈ st0.activeSet} => st0.siteP i.1) st0.activeF hsym
    (fun i => by rw [hM i]; exact pow_pos (hbox i.1 i.2).1 2) 0 (resF st0 f)
    (by
      rw [zero_add]
      exact dualForm_bddAbove_of_lower_bound _ P.hcbroad_pos hDnn (fun u hu => legal_invForm_low hleg u hu) _ hneut)
  have hval : P.q * dualForm (twoPortDirichlet P.w P.q (fun i => st0.siteP i.1) st0.activeF)
      (Sum.elim 0 (resF st0 f)) = affY P.q P.w st0 f := by
    dsimp only at hdual
    rw [hdual, zero_add, mul_add]
    unfold affY
    refine congrArg₂ (· + ·) rfl ?_
    rw [← sum_resF (S := st0.activeSet) (fun x => (st0.siteP x)⁻¹ ^ 2 * ‖f x‖ ^ 2)
      fun x hx => by rw [hfst x hx, norm_zero]; ring, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hM i, Pi.zero_apply, norm_zero, zero_add]
    have h1 : P.w = 1 - P.q := by linarith [P.hwq]
    have h2 := (hbox i.1 i.2).1.ne'
    have h3 := P.hq0.ne'
    have h4 : resF st0 f i = f i.1 := rfl
    rw [h1, h4]; field_simp; ring
  dsimp only at hX
  rw [hz, hval] at hX
  exact hX

end Sweep

/-! ## Relative errors -/

/-- `X` is `Y` up to a factor `1 ± a`. -/
def Cmp (a Y X : ℝ) : Prop := (1 - a) * Y ≤ X ∧ X ≤ (1 + a) * Y

lemma Cmp.trans {a b Y X Z : ℝ} (h1 : Cmp a Y X) (h2 : Cmp b X Z) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (hY : 0 ≤ Y) : Cmp (a + 2 * b) Y Z := by
  constructor
  · have e1 := mul_le_mul_of_nonneg_left h1.1 (by linarith : 0 ≤ 1 - b)
    have e2 := mul_nonneg (mul_nonneg ha hb) hY
    have e3 := mul_nonneg hb hY
    refine le_trans ?_ (e1.trans h2.1)
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_left h1.2 (by linarith : 0 ≤ 1 + b)
    have e2 := mul_nonneg (mul_nonneg hb (by linarith : 0 ≤ 1 - a)) hY
    refine (h2.2.trans e1).trans ?_
    nlinarith

lemma Cmp.mono {a a' Y X : ℝ} (h : Cmp a Y X) (ha : a ≤ a') (hY : 0 ≤ Y) : Cmp a' Y X :=
  ⟨(mul_le_mul_of_nonneg_right (by linarith) hY).trans h.1, h.2.trans (mul_le_mul_of_nonneg_right (by linarith) hY)⟩

lemma Cmp.nonneg {a Y X : ℝ} (h : Cmp a Y X) (ha : a ≤ 1) (hY : 0 ≤ Y) : 0 ≤ X :=
  (mul_nonneg (by linarith) hY).trans h.1

lemma cmp_of_inv {e Y X : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) (hY : 0 ≤ Y)
    (h : (1 + e)⁻¹ * Y ≤ X ∧ X ≤ (1 - e)⁻¹ * Y) : Cmp (2 * e) Y X := by
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ hY) h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (inv_one_sub_le' h0 h1) hY)⟩
  rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith

/-! ## One stage of an abstract stored run -/

section Exec

variable {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type}

lemma exec_compare {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V} {s : Fin H.m}
    {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} {E : ℝ} {I : Incl P} {π : Par} {C_ord c_o C_ρ₀ e : ℝ}
    {Qx : Multiscale.MasterRepair3.FamPred H X V} (hW : WeightRoom P) (hO : SchedOK D ω s) (hS : SweepSmall P H)
    (hin : bufC I π C_ord c_o (ExtraQ π Qx) s ω st cuts) (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ (execCutsM D ω s st cuts : Set ℝ))
    (hcom : TrialsCommitted (D.sched s) ω (D.dec ω s st E) (st E))
    (hJ : JoinIn (D.sched s) ω (D.dec ω s st E) (st E) (stdScales H C_ord c_o) C_ρ₀ ((BfSplice P H I π s).C_broad s) e) :
    SweepCmp P e (st E) (execSweepStateM D ω s st E) := by
  have hn' := mem_execCuts_of_prev hn
  have hbB := hin.1.1 E hE hn'
  have hb : BufferedLegal P H (BfSplice P H I π s) s (fullOmegaTrueSign ω) (st E) := splice_input hbB.1.buf
  have hT := sweepTruth_of_entry (D.sched s) ω hS hbB.1.buf hO.rule hO.seed
    (hin.1.2.sign_cons E hE hn') (hin.2.aux E hE hn')
  obtain ⟨c, hc, hEn, -⟩ := hJ.forms
  exact sweep_compare hW I (π.splice s) hO.valid hT hcom hb hc hEn

/-- The first reset of an abstract stored run. -/
lemma next_form {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V} {s : Fin H.m}
    {st : ℝ → GlobalStageState H.L} {E e₀ : ℝ}
    (hTT : IsUnit (termBlockReal (execSweepStateM D ω s st E)).det)
    (hleg : LegalStageBoundary P H (fullOmegaTrueSign ω) (execNextM D ω s st E))
    (hz : ‖execZM D ω s st E‖ ≤ e₀) (h1 : e₀ / P.c_r ≤ 1 / 4) (h2 : sitC P * e₀ < P.c_A) (h3 : resetE P * e₀ < 1)
    (f : Torus3D H.L → ℂ) (hf : ∑ i : {i // i ∈ (execSweepStateM D ω s st E).activeSet}, f i.1 = 0) :
    Cmp (resetE P * e₀) (invF (execSweepStateM D ω s st E) f) (invF (execNextM D ω s st E) f) :=
  reset_form_legal (H := H) (execSweepStateM D ω s st E) hTT (execZM D ω s st E) _ hleg hz h1 h2 h3 f hf

lemma invF_nonneg {η : Torus3D H.L → Bool} {st : GlobalStageState H.L} (hleg : LegalStageBoundary P H η st)
    {f : Torus3D H.L → ℂ} (hf : ∀ x, x ∉ st.activeSet → f x = 0) (hf0 : ∑ x, f x = 0) : 0 ≤ invF st f :=
  (mul_nonneg P.hcbroad_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (legal_invForm_low hleg (resF st f) ((sum_resF f hf).trans hf0))

end Exec

/-! ## One stage of the run -/

section Stage

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

lemma weightRoom_z (z : Hz k) : WeightRoom z.P :=
  weightRoom_multiscale ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) z.σ z.hσ0
    (z.hσ_lt.trans_le (min_le_right _ _))

/-- The sweep of a stage of the run. -/
theorem StageView.sweep {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L}
    {cuts : Finset ℝ} {E : ℝ} {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N)
    (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (hE : E ∈ Ioo z.P.u z.P.v) :
    SweepCmp z.P (k.C_e * formClk (z.H.clock n)) (st E) (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E) := by
  have hCom := (stageInS3 L h1 h2 h3 h4 V.buf).committed E hE V.off
  have hJ := h4 ω ⟨n, hn⟩ st cuts V.buf E hE V.off
  have hO : SchedOK (Ex3 z T) ω ⟨n, hn⟩ := schedOK_stored ω _
  with_reducible exact exec_compare (weightRoom_z z) hO z.facts.small.sweep V.buf hE V.off hCom hJ

lemma formClk_le_errClk (z : Hz k) (n : ℕ) : formClk (z.H.clock n) ≤ errClk z n := by
  unfold formClk errClk
  exact Real.rpow_le_rpow_of_exponent_ge (z.H.clock_pos n) (z.H.clock_le_one n)
    (by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num)

/-- Constant of `StageView.p_step`. -/
def pstepK (k : Consts3 ha hab hb) : ℝ :=
  k.C_e + closeK k * ((refP k).C_A / (refP k).c_r + 1 + k.C_e) / (refP k).c_A

/-- The weights from the sweep end to the next state. -/
lemma p_num (z : Hz k) (n : ℕ) {η η' : Torus3D z.H.L → Bool} {st0 se N : GlobalStageState z.H.L}
    (hleg0 : LegalStageBoundary z.P z.H η st0) (hleg : LegalStageBoundary z.P z.H η' N)
    (hS : SweepCmp z.P (k.C_e * formClk (z.H.clock n)) st0 se) (hsub : N.activeSet ⊆ se.activeSet)
    (hA : ∀ i ∈ N.activeSet, ‖N.siteA i - se.siteA i‖ ≤ closeK k * errClk z n)
    (hr : ∀ i ∈ N.activeSet, ‖(N.site i).rExact - (se.site i).rExact‖ ≤ closeK k * errClk z n) :
    ∀ i ∈ N.activeSet, |N.siteP i - st0.siteP i| ≤ pstepK k * errClk z n * st0.siteP i := by
  intro i hi
  have hx := errClk_nn z n
  have hx1 := errClk_le_one z n
  have hf := formClk_le_errClk z n
  have hCe := k.hC_e
  have hK : 0 ≤ closeK k := zero_le_one.trans (one_le_closeK k)
  obtain ⟨p0, p1, p2, p3⟩ := hS.2.1 i (hsub hi)
  have hi0 := hS.1 (hsub hi)
  have c1 : 0 < (refP k).c_r := (refP k).hcr_pos
  have c2 : 0 < (refP k).c_A := (refP k).hcA_pos
  have a0 := hleg0.A_bounds i hi0
  have r0 := hleg0.r_bounds i hi0
  have aN : (refP k).c_A ≤ ‖N.siteA i‖ := (hleg.A_bounds i hi).1
  have hCA : 0 < (refP k).C_A := (refP k).hcA_pos.trans_le (refP k).hcA_le
  have low : (refP k).c_r / (refP k).C_A ≤ st0.siteP i :=
    div_le_div₀ (c1.le.trans r0.1) r0.1 (c2.trans_le a0.1) a0.2.1
  have hone : 1 ≤ (refP k).C_A / (refP k).c_r * st0.siteP i := by
    have := mul_le_mul_of_nonneg_left low (div_nonneg hCA.le c1.le)
    rwa [div_mul_div_cancel₀ c1.ne', div_self hCA.ne'] at this
  have e1 : k.C_e * formClk (z.H.clock n) ≤ k.C_e * errClk z n := mul_le_mul_of_nonneg_left hf hCe
  have e2 : k.C_e * errClk z n ≤ k.C_e := mul_le_of_le_one_right hCe hx1
  set y := closeK k * errClk z n with hy
  have hy0 : 0 ≤ y := mul_nonneg hK hx
  -- the products
  have hAN : 0 < ‖N.siteA i‖ := c2.trans_le aN
  have hAs : 0 < ‖se.siteA i‖ := by
    rcases (norm_nonneg (se.siteA i)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : se.siteP i = 0 := by
        unfold GlobalStageState.siteP pSite; rw [← h, div_zero]
      linarith
  have f1 : N.siteP i * ‖N.siteA i‖ = (N.site i).rExact.im := div_mul_cancel₀ _ hAN.ne'
  have f2 : se.siteP i * ‖se.siteA i‖ = (se.site i).rExact.im := div_mul_cancel₀ _ hAs.ne'
  have g1 : |(N.site i).rExact.im - (se.site i).rExact.im| ≤ y := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hr i hi)
  have g2 : |‖N.siteA i‖ - ‖se.siteA i‖| ≤ y := (abs_norm_sub_norm_le _ _).trans (hA i hi)
  have g3 : (N.siteP i - se.siteP i) * ‖N.siteA i‖ =
      ((N.site i).rExact.im - (se.site i).rExact.im) - se.siteP i * (‖N.siteA i‖ - ‖se.siteA i‖) := by
    rw [← f1, ← f2]; ring
  have g4 : |N.siteP i - se.siteP i| * (refP k).c_A ≤ y * (1 + se.siteP i) := by
    refine (mul_le_mul_of_nonneg_left aN (abs_nonneg _)).trans ?_
    rw [← abs_of_pos hAN, ← abs_mul, g3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos p1]
    nlinarith
  have g5 : 1 + se.siteP i ≤ ((refP k).C_A / (refP k).c_r + 1 + k.C_e) * st0.siteP i := by
    have : k.C_e * formClk (z.H.clock n) * st0.siteP i ≤ k.C_e * st0.siteP i :=
      mul_le_mul_of_nonneg_right (e1.trans e2) p0.le
    linarith
  have g6 : |N.siteP i - se.siteP i| ≤
      closeK k * ((refP k).C_A / (refP k).c_r + 1 + k.C_e) / (refP k).c_A * errClk z n * st0.siteP i := by
    rw [← le_div_iff₀ c2] at g4
    refine g4.trans ?_
    rw [div_le_iff₀ c2]
    refine (mul_le_mul_of_nonneg_left g5 hy0).trans (le_of_eq ?_)
    rw [hy]; field_simp
  have g7 : |se.siteP i - st0.siteP i| ≤ k.C_e * errClk z n * st0.siteP i := by
    have := mul_le_mul_of_nonneg_right e1 p0.le
    rw [abs_le]; constructor <;> linarith
  refine (abs_sub_le _ (se.siteP i) _).trans ((add_le_add g6 g7).trans (le_of_eq ?_))
  unfold pstepK; ring

/-- **The weights through one stage**, at every stage. -/
theorem StageView.p_step {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L}
    {cuts : Finset ℝ} {E : ℝ} {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N)
    (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (hE : E ∈ Ioo z.P.u z.P.v) : N.activeSet ⊆ (st E).activeSet ∧
      ∀ i ∈ N.activeSet, |N.siteP i - (st E).siteP i| ≤ pstepK k * errClk z n * (st E).siteP i := by
  obtain ⟨-, g2, g3⟩ := V.close_all L h1 h2 h3 h4 hE
  have hS := V.sweep L h1 h2 h3 h4 hE
  have a1 : ∀ i ∈ N.activeSet, ‖N.siteA i - (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).siteA i‖ ≤
      closeK k * errClk z n := fun i hi => (g3 i hi).2.1
  have a2 : ∀ i ∈ N.activeSet, ‖(N.site i).rExact - ((execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).site i).rExact‖ ≤
      closeK k * errClk z n := fun i hi => (g3 i hi).2.2
  have h := by with_reducible exact p_num z n (V.in_legal hE).1 V.legal hS g2 a1 a2
  exact ⟨g2.trans hS.1, h⟩

/-- Constant of the energy comparison; `Cc` is the constant of the commit. It also carries the smallness conditions of the
resets, so that `affK k Cc * x ≤ 1` is the only condition on `x`. -/
def affK (k : Consts3 ha hab hb) (Cc : ℝ) : ℝ :=
  2 * k.C_e + 4 * (resetE (refP k) * (logK k + 16)) + 4 * Cc + 4 * (logK k + 16) / (refP k).c_r +
    2 * (sitC (refP k) * (logK k + 16)) / (refP k).c_A

/-- The commit constants of the band. -/
structure ComOK (k : Consts3 ha hab hb) (Cc t₁ : ℝ) : Prop where
  pos : 0 < Cc
  le : ∀ t t0 : ℝ, 0 < t → t ≤ t₁ → 0 < t0 → t0 ≤ 1 → commitEps (refP k)
    (e3 (refP k) (GapCForm.rowC (cOut (refP k) k.C₅)) t t0) (e4 (refP k) t t0) ≤ Cc * t ^ (Freedman.sPar / 2)

/-- The clock threshold of the commit. -/
def comT (k : Consts3 ha hab hb) (Cc t₁ : ℝ) : ℝ :=
  min t₁ (min (min (1 / 100) (12 / (refP k).c_r)) ((1 / (4 * Cc)) ^ (Freedman.sPar / 2)⁻¹))

/-- Smallness of a reset with correction at most `θ`. -/
lemma reset_small {Cc : ℝ} (hCc : 0 ≤ Cc) {x θ : ℝ} (hx : 0 ≤ x) (hθ : θ ≤ (logK k + 16) * x) (h : affK k Cc * x ≤ 1) :
    θ / (refP k).c_r ≤ 1 / 4 ∧ sitC (refP k) * θ < (refP k).c_A ∧ resetE (refP k) * θ < 1 := by
  have c1 : 0 < (refP k).c_r := (refP k).hcr_pos
  have c2 : 0 < (refP k).c_A := (refP k).hcA_pos
  have h1 := resetE_nonneg (refP k)
  have h2 := sitC_nonneg k
  have h3 := logK_nonneg k
  have h4 := k.hC_e
  have u1 : 0 ≤ 2 * k.C_e * x := by positivity
  have u2 : 0 ≤ 4 * (resetE (refP k) * (logK k + 16)) * x := by positivity
  have u3 : 0 ≤ 4 * Cc * x := by positivity
  have u4 : 0 ≤ 4 * (logK k + 16) / (refP k).c_r * x := by positivity
  have u5 : 0 ≤ 2 * (sitC (refP k) * (logK k + 16)) / (refP k).c_A * x := by positivity
  have h5 : 2 * k.C_e * x + 4 * (resetE (refP k) * (logK k + 16)) * x + 4 * Cc * x +
      4 * (logK k + 16) / (refP k).c_r * x + 2 * (sitC (refP k) * (logK k + 16)) / (refP k).c_A * x ≤ 1 :=
    (le_of_eq (by unfold affK; ring)).trans h
  refine ⟨?_, ?_, ?_⟩
  · have e : 4 * (logK k + 16) / (refP k).c_r * x = 4 * ((logK k + 16) * x / (refP k).c_r) := by ring
    have := div_le_div_of_nonneg_right hθ c1.le
    linarith
  · have e : 2 * (sitC (refP k) * (logK k + 16)) / (refP k).c_A * x =
        2 * (sitC (refP k) * ((logK k + 16) * x)) / (refP k).c_A := by ring
    have h6 : 2 * (sitC (refP k) * ((logK k + 16) * x)) / (refP k).c_A ≤ 1 := by rw [← e]; linarith
    rw [div_le_one c2] at h6
    have := mul_le_mul_of_nonneg_left hθ h2
    linarith
  · have := mul_le_mul_of_nonneg_left hθ h1
    linarith

/-- **The inverse form through commit and second reset.** -/
theorem HalfView.energy {Cc t₁ : ℝ} (hK : ComOK k Cc t₁) {ω : z.Om} {n : ℕ} {mid N : GlobalStageState z.H.L}
    (V : HalfView z ω n mid N) (hmt : mid.t = z.H.clock (n + 1)) (hmleg : LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) mid)
    (hleg : LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) N) (hclk : z.H.clock (n + 1) ≤ comT k Cc t₁)
    (hx : affK k Cc * errClk z n ≤ 1) {f : Torus3D z.H.L → ℂ} (hf : ∀ x, x ∉ N.activeSet → f x = 0)
    (hf0 : ∑ x, f x = 0) :
    Cmp (2 * (Cc * errClk z n) + 2 * (resetE (refP k) * (logK k * errClk z n))) (invF mid f) (invF N f) := by
  have hx0 := errClk_nn z n
  have r1 := resetE_nonneg (refP k)
  have r2 := logK_nonneg k
  have hCc := hK.pos
  obtain ⟨b1, -, b3⟩ := stage_budgets z n
  have hb0 := budget3_nonneg z n
  cases V with
  | noclear =>
    have h0 : 0 ≤ invF mid f := invF_nonneg hmleg hf hf0
    have h1 : 0 ≤ 2 * (Cc * errClk z n) + 2 * (resetE (refP k) * (logK k * errClk z n)) := by positivity
    have h2 := mul_nonneg h1 h0
    constructor <;> linarith
  | clear V F hcl R hTT zz rs hz =>
    obtain ⟨s1, s2, s3⟩ := reset_small (k := k) hCc.le hx0 (θ := budget3 z.H exp3 k.Cθ n)
      (b1.trans (mul_le_mul_of_nonneg_right (by linarith) hx0)) hx
    have hfc : ∀ x, x ∉ (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).activeSet → f x = 0 := hf
    have hne : (cst z.P.σ (fullOmegaTrueSign ω) mid V F).activeSet.Nonempty := by
      have h1 := hleg.active_frac
      have h2 : 0 < z.H.L ^ 3 := by have := z.H.hL_ge8; positivity
      have h3 : 0 < (updateActiveR (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F)
        (fun i => ((applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).site i.1).rExact + zz i) rs).activeSet.card := by
        omega
      exact Finset.card_pos.1 h3
    obtain ⟨ε, e0, e1, e2, e3⟩ := commit_form (C := Cc) (t₁ := t₁) (P := z.P) (H := z.H)
      (show 0 ≤ cOut z.P k.C₅ from le_max_of_le_right (by positivity)) hCc hK.le R hne (by rw [hmt]; exact hclk)
    have q1 := reset_form_legal (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F) hTT zz rs hleg hz s1 s2 s3 f
      ((sum_resF f hfc).trans hf0)
    have hsub : (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).activeSet ⊆ mid.activeSet :=
      CommitRows.surv_sub (P := z.P) (H := z.H) (η := fullOmegaTrueSign ω) (st := mid) (V := V) (F := F)
    have h0 : 0 ≤ invF mid f := invF_nonneg hmleg (fun x hx => hf x fun h => hx (hsub h)) hf0
    have q2 : Cmp (2 * ε) (invF mid f) (invF (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F) f) :=
      cmp_of_inv e0 (by linarith) h0 (e3 f hfc hf0)
    have q3 : Cmp (resetE (refP k) * budget3 z.H exp3 k.Cθ n)
      (invF (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F) f) (invF (updateActiveR (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F)
        (fun i => ((applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).site i.1).rExact + zz i) rs) f) := q1
    refine (q2.trans q3 (by linarith) (by linarith) (mul_nonneg r1 hb0) s3.le h0).mono ?_ h0
    have e4 : ε ≤ Cc * errClk z n := by
      refine e1.trans (mul_le_mul_of_nonneg_left ?_ hCc.le)
      rw [hmt]
      have t1 := z.H.clock_pos (n + 1)
      refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg t1.le _) hx0 two_ne_zero).1 (le_trans (le_of_eq ?_) b3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul t1.le]; congr 1; push_cast; ring
    have e5 := mul_le_mul_of_nonneg_left b1 r1
    linarith

/-- The errors of sweep, first reset, commit and second reset together. -/
lemma energy_num (z : Hz k) (n : ℕ) {Cc : ℝ} (hCc : 0 ≤ Cc) {η : Torus3D z.H.L → Bool} {st0 se mid N : GlobalStageState z.H.L}
    (hleg0 : LegalStageBoundary z.P z.H η st0) (hx : affK k Cc * errClk z n ≤ 1)
    (hS : SweepCmp z.P (k.C_e * formClk (z.H.clock n)) st0 se) (hsub : N.activeSet ⊆ se.activeSet)
    {f : Torus3D z.H.L → ℂ} (hf : ∀ x, x ∉ N.activeSet → f x = 0) (hf0 : ∑ x, f x = 0)
    (q1 : Cmp (resetE (refP k) * (budget3 z.H exp3 k.Cθ n + precBd z.H n)) (invF se f) (invF mid f))
    (q2 : Cmp (2 * (Cc * errClk z n) + 2 * (resetE (refP k) * (logK k * errClk z n))) (invF mid f) (invF N f)) :
    Cmp (2 * affK k Cc * errClk z n) (affY z.P.q z.P.w st0 f) (invF N f) := by
  have hx0 := errClk_nn z n
  have r1 := resetE_nonneg (refP k)
  have r2 := logK_nonneg k
  have r3 := sitC_nonneg k
  have hCe := k.hC_e
  have c1 : 0 < (refP k).c_r := (refP k).hcr_pos
  have c2 : 0 < (refP k).c_A := (refP k).hcA_pos
  obtain ⟨b1, b2, -⟩ := stage_budgets z n
  have hb0 := budget3_nonneg z n
  have hb1 := precBd_nonneg z.H n
  have hf1 : k.C_e * formClk (z.H.clock n) ≤ k.C_e * errClk z n :=
    mul_le_mul_of_nonneg_left (formClk_le_errClk z n) hCe
  have hf2 : 0 ≤ k.C_e * formClk (z.H.clock n) := mul_nonneg hCe (formClk_pos (z.H.clock_pos n)).le
  set R := resetE (refP k) with hR
  have u1 : 0 ≤ k.C_e * errClk z n := by positivity
  have u2 : 0 ≤ R * ((logK k + 16) * errClk z n) := by positivity
  have u3 : 0 ≤ Cc * errClk z n := by positivity
  have u4 : 0 ≤ 4 * (logK k + 16) / (refP k).c_r * errClk z n := by positivity
  have u5 : 0 ≤ 2 * (sitC (refP k) * (logK k + 16)) / (refP k).c_A * errClk z n := by positivity
  have u6 : 0 ≤ R * errClk z n := by positivity
  have hsum : affK k Cc * errClk z n = 2 * (k.C_e * errClk z n) + 4 * (R * ((logK k + 16) * errClk z n)) +
      4 * (Cc * errClk z n) + 4 * (logK k + 16) / (refP k).c_r * errClk z n +
      2 * (sitC (refP k) * (logK k + 16)) / (refP k).c_A * errClk z n := by unfold affK; ring
  have hfs : ∀ x, x ∉ se.activeSet → f x = 0 := fun x hx => hf x fun h => hx (hsub h)
  have hf0' : ∀ x, x ∉ st0.activeSet → f x = 0 := fun x hx => hfs x fun h => hx (hS.1 h)
  have hY : 0 ≤ affY z.P.q z.P.w st0 f :=
    add_nonneg (mul_nonneg z.P.hq0.le (invF_nonneg hleg0 hf0' hf0)) (mul_nonneg z.P.hw_pos.le
      (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have q0 : Cmp (2 * (k.C_e * formClk (z.H.clock n))) (affY z.P.q z.P.w st0 f) (invF se f) :=
    cmp_of_inv hf2 (by linarith) hY (hS.2.2 (by linarith) f hfs hf0)
  have b4 : R * (budget3 z.H exp3 k.Cθ n + precBd z.H n) ≤ R * ((logK k + 16) * errClk z n) :=
    mul_le_mul_of_nonneg_left (by linarith) r1
  have b5 : 0 ≤ R * (budget3 z.H exp3 k.Cθ n + precBd z.H n) := by positivity
  have b6 : R * (logK k * errClk z n) ≤ R * ((logK k + 16) * errClk z n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hx0) r1
  have b7 : 0 ≤ R * (logK k * errClk z n) := by positivity
  have q3 := q0.trans q1 (by linarith) (by linarith) b5 (by linarith) hY
  exact (q3.trans q2 (by linarith) (by linarith) (by linarith) (by linarith) hY).mono (by linarith) hY

/-- **The energy comparison through one stage.** -/
theorem StageView.energy {Cc t₁ : ℝ} (hK : ComOK k Cc t₁) {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m}
    {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} {E : ℝ} {N : GlobalStageState z.H.L}
    (V : StageView z T ω n hn st cuts E N) (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T)
    (h3 : FirstNearRow z T) (h4 : JoinRow z T) (hE : E ∈ Ioo z.P.u z.P.v)
    (hclk : z.H.clock (n + 1) ≤ comT k Cc t₁) (hx : affK k Cc * errClk z n ≤ 1) {f : Torus3D z.H.L → ℂ}
    (hf : ∀ x, x ∉ N.activeSet → f x = 0) (hf0 : ∑ x, f x = 0) :
    Cmp (2 * affK k Cc * errClk z n) (affY z.P.q z.P.w (st E) f) (invF N f) := by
  obtain ⟨hmleg, hmt⟩ := V.mid_legal L h1 h2 h3 h4 hE
  obtain ⟨-, g2, -⟩ := V.close_all L h1 h2 h3 h4 hE
  have hS := V.sweep L h1 h2 h3 h4 hE
  have hin := V.buf
  have hnp := mem_execCuts_of_prev V.off
  have hD : RunLocOK (RL3 z T) z.P.u z.P.v := schedRunLocOK _ _ _ _ L.ok z.S0
  have hTT := termBlock_storedExec (rad := (stdRad z.H k.Kr ·.val)) hD hin.2.rest.1 hE
    (hin.1.2.energy E hE hnp) V.off
  have hz0 : 0 ≤ budget3 z.H exp3 k.Cθ n + precBd z.H n := add_nonneg (budget3_nonneg z n) (precBd_nonneg z.H n)
  have hz : ‖execZM (Ex3 z T) ω ⟨n, hn⟩ st E‖ ≤ budget3 z.H exp3 k.Cθ n + precBd z.H n :=
    (pi_norm_le_iff_of_nonneg hz0).2 fun x => root_small (s := ⟨n, hn⟩) L h1 h2 h3 h4 hin hE V.off x
  obtain ⟨b1, b2, -⟩ := stage_budgets z n
  obtain ⟨s1, s2, s3⟩ := reset_small (k := k) hK.pos.le (errClk_nn z n)
    (θ := budget3 z.H exp3 k.Cθ n + precBd z.H n) (by linarith) hx
  have q1 : Cmp (resetE z.P * (budget3 z.H exp3 k.Cθ n + precBd z.H n))
      (invF (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E) f) (invF (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E) f) :=
    next_form (P := z.P) (H := z.H) (D := Ex3 z T) hTT hmleg hz s1 s2 s3 f
      ((sum_resF f fun x hx => hf x fun h => hx (g2 h)).trans hf0)
  rw [show resetE z.P = resetE (refP k) from rfl] at q1
  have q2 := V.half.energy hK hmt hmleg V.legal hclk hx hf hf0
  with_reducible exact energy_num z n hK.pos.le (V.in_legal hE).1 hx hS g2 hf hf0 q1 q2

end Stage

end

end Anderson3D.AugSweep
