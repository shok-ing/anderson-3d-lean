import Anderson3D.GapALegalFormStepE
import Anderson3D.GapALegalFormVar
import Anderson3D.GapAJoinStep
import Anderson3D.GapAJoinBox

/-!
# Join, form records 5: the energy record of one committed trial (step 6)

* `conv_energy`: the preconversion step changes the port form by at most `4 Cp² D` times the `ℓ²` part on
  `Q_0`.
* `trial_energy`: the sum of the energy records of a trial up to a prefix, preconversion included, is
  bounded by the split energy on `Q_0` and the gradient region, plus the far edges.
-/

namespace Anderson3D.GapAJoin

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec Anderson3D.GapALegalForm
open Anderson3D.GapTrans (DelP dVV)
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

/-- The trace of a form which depends only on the kept coordinates is the form. -/
lemma trForm_of_dep {Ω : Type*} {S : Finset Ω} {D : (Ω → ℂ) → ℝ} (h : DepOn S D) (f : Ω → ℂ) :
    trForm S D f = D f := by
  have : {y : ℝ | ∃ g : Ω → ℂ, (∀ i ∈ S, g i = f i) ∧ y = D g} = {D f} := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩; exact h g f hg
    · rintro rfl; exact ⟨f, fun _ _ => rfl, rfl⟩
  unfold trForm; rw [this, csInf_singleton]

section Conv

variable {P : ScaleParams} {H : HorizonConfig P} {A₀ : Finset (Torus3D H.L)}

/-- Site part of the edge weight. -/
def siteE (M : MassState H.L) (i j : Torus3D H.L) : ℝ := massP M i * massP M j * ‖massK M i j‖

lemma wt_siteE (w q : ℝ) {M : MassState H.L} {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}}
    (h : p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M) :
    portP A₀ w q M p * portP A₀ w q M p' * portF A₀ w q M p p' =
      (Real.sqrt (portMu w q p) * Real.sqrt (portMu w q p')) ^ 2 *
        siteE M (portSiteOf p) (portSiteOf p') := by
  unfold GapALegalForm.portP portF portK siteE
  simp only [Matrix.of_apply]
  rw [ite_eq_left h, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  ring

lemma siteE_conv {Q0 : Finset (Torus3D H.L)} {D Cp : ℝ} {M M' : MassState H.L} (h : ConvStep Q0 D M M')
    (him : ∀ i ∈ M.act, (M'.site i).rExact.im = (M.site i).rExact.im)
    (hA : ∀ i ∈ M.act, M.A i ≠ 0) (hA' : ∀ i ∈ M.act, M'.A i ≠ 0)
    (hP : ∀ i ∈ M.act, |massP M' i| ≤ Cp) {i j : Torus3D H.L} (hi : i ∈ M.act) (hj : j ∈ M.act) :
    |siteE M' i j - siteE M i j| ≤ if i = j ∧ i ∈ Q0 then Cp ^ 2 * D else 0 := by
  have hPA : ∀ i ∈ M.act, massP M' i * ‖M'.A i‖ = massP M i * ‖M.A i‖ := fun i hi => by
    unfold massP pSite
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hA' i hi)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hA i hi)),
      him i hi]
  by_cases hij : i = j
  · subst hij
    set γ : ℂ := if M.mass i = 1 then M'.A i / M.A i else 1 with hγ
    have hg : γ * M.A i = M'.A i := h.gauge i hi
    have h1 : massP M i = massP M' i * ‖γ‖ := by
      have h2 := hPA i hi
      rw [← hg, norm_mul, ← mul_assoc] at h2
      exact (mul_right_cancel₀ (norm_ne_zero_iff.2 (hA i hi)) h2).symm
    have e1 : siteE M' i i = massP M' i ^ 2 * ‖(M.t : ℂ) * massWd M' i ^ 2‖ := by
      unfold siteE massK; rw [ite_eq_left rfl, h.t_eq]; ring
    have e0 : siteE M i i = massP M' i ^ 2 * ‖(M.t : ℂ) * (γ * massWd M i) ^ 2‖ := by
      unfold siteE massK; rw [ite_eq_left rfl, h1]; simp only [norm_mul, norm_pow]; ring
    rw [e1, e0, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (massP M' i))]
    by_cases hQ : i ∈ Q0
    · rw [ite_eq_left ⟨rfl, hQ⟩]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (sq_nonneg _)
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hP i hi) 2
      · refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [← mul_sub]; exact h.diag i hi
    · rw [ite_eq_right fun hc => hQ hc.2, h.off i hi hQ, sub_self, abs_zero, mul_zero]
  · rw [ite_eq_right fun hc => hij hc.1]
    have e : ∀ N : MassState H.L, siteE N i j =
        (massP N i * ‖N.A i‖) * (massP N j * ‖N.A j‖) * (‖(N.t : ℂ)‖ * ‖N.res i j‖ ^ 2) := fun N => by
      unfold siteE massK; rw [ite_eq_right hij]; simp only [norm_mul, norm_pow]; ring
    rw [e, e, hPA i hi, hPA j hj, h.t_eq, h.res, sub_self, abs_zero]

/-- **The preconversion step.** -/
theorem conv_energy {Q0 : Finset (Torus3D H.L)} {D Cp : ℝ} (hD : 0 ≤ D) {M M' : MassState H.L}
    (h : ConvStep Q0 D M M')
    (him : ∀ i ∈ M.act, (M'.site i).rExact.im = (M.site i).rExact.im)
    (hA : ∀ i ∈ M.act, M.A i ≠ 0) (hA' : ∀ i ∈ M.act, M'.A i ≠ 0)
    (hP : ∀ i ∈ M.act, |massP M' i| ≤ Cp) {w q : ℝ} (hw : w ≤ 1) (hq : q ≤ 1)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) :
    |portForm A₀ w q M' f - trForm (portAlive A₀ M') (portForm A₀ w q M) f| ≤
      4 * (Cp ^ 2 * D) * ∑ p ∈ Finset.univ.filter (fun p => portSiteOf p ∈ Q0),
        ‖f p - v (portSiteOf p)‖ ^ 2 := by
  classical
  have hS : portAlive A₀ M' = portAlive A₀ M := by
    refine Finset.Subset.antisymm (alive_mono h.act.le fun i _ hi => by rwa [← h.mass i])
      (alive_mono h.act.ge fun i _ hi => by rwa [h.mass i])
  set E : ℝ := Cp ^ 2 * D with hE
  have hE0 : 0 ≤ E := mul_nonneg (sq_nonneg _) hD
  rw [hS, trForm_of_dep (portForm_dep w q)]
  set a : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℝ := fun p => ‖f p - v (portSiteOf p)‖ ^ 2 with ha
  let B : Torus3D H.L → Torus3D H.L → ℝ := fun i j => if i = j ∧ i ∈ Q0 then E else 0
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => by simp only [B]; split_ifs; exacts [hE0, le_rfl]
  have hBs : ∀ i j, B i j = B j i := fun i j => by
    simp only [B]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right fun hc => hij hc.1, ite_eq_right fun hc => hij hc.1.symm]
  have hwt : ∀ p p', |portP A₀ w q M' p * portP A₀ w q M' p' * portF A₀ w q M' p p' -
      portP A₀ w q M p * portP A₀ w q M p' * portF A₀ w q M p p'| ≤ B (portSiteOf p) (portSiteOf p') := by
    intro p p'
    by_cases hp : p ∈ portAlive A₀ M ∧ p' ∈ portAlive A₀ M
    · rw [wt_siteE w q hp, wt_siteE w q (by rw [hS]; exact hp), ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h1 : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, Real.sqrt (portMu w q p) ≤ 1 := fun p =>
        Real.sqrt_le_one.2 (by rcases p with p | p; exacts [hw, hq])
      have h2 : (Real.sqrt (portMu w q p) * Real.sqrt (portMu w q p')) ^ 2 ≤ 1 :=
        pow_le_one₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          ((mul_le_mul (h1 p) (h1 p') (Real.sqrt_nonneg _) zero_le_one).trans (one_mul 1).le)
      exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans
        (siteE_conv h him hA hA' hP (alive_act hp.1) (alive_act hp.2))
    · have h0 : ∀ N : MassState H.L, portAlive A₀ N = portAlive A₀ M → portF A₀ w q N p p' = 0 := fun N hN => by
        by_contra hc; exact hp (hN ▸ portF_supp hc)
      rw [h0 M' hS, h0 M rfl, mul_zero, mul_zero, sub_self, abs_zero]
      exact hB0 _ _
  have hrow : ∀ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, ∑ p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀},
      B (portSiteOf p) (portSiteOf p') ≤ if portSiteOf p ∈ Q0 then 2 * E else 0 := fun p => by
    have h1 := sum_ports_le (V := (Finset.univ : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀})))
      (Z := Finset.univ) (fun _ _ => Finset.mem_univ _) (f := fun z => B (portSiteOf p) z)
      (fun z => hB0 _ _)
    refine h1.trans (le_of_eq ?_)
    by_cases hQ : portSiteOf p ∈ Q0
    · simp [B, hQ]
    · simp [B, hQ]
  have ha0 : ∀ p, 0 ≤ a p := fun p => sq_nonneg _
  have hside : ∑ p, ∑ p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, B (portSiteOf p) (portSiteOf p') * a p ≤
      2 * E * ∑ p ∈ Finset.univ.filter (fun p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} => portSiteOf p ∈ Q0), a p := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (hrow p) (ha0 p)).trans (le_of_eq ?_)
    split_ifs <;> ring
  have hside' : ∑ p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}, ∑ p', B (portSiteOf p) (portSiteOf p') * a p' ≤
      2 * E * ∑ p ∈ Finset.univ.filter (fun p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} => portSiteOf p ∈ Q0), a p := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hside
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by rw [hBs]
  have hpt : ∀ p p', |(portP A₀ w q M' p * portP A₀ w q M' p' * portF A₀ w q M' p p' -
      portP A₀ w q M p * portP A₀ w q M p' * portF A₀ w q M p p') * ‖f p - f p'‖ ^ 2| ≤
      2 * (B (portSiteOf p) (portSiteOf p') * a p) + 2 * (B (portSiteOf p) (portSiteOf p') * a p') := by
    intro p p'
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f p - f p'‖)]
    refine (mul_le_mul_of_nonneg_right (hwt p p') (sq_nonneg _)).trans ?_
    by_cases hs : portSiteOf p = portSiteOf p'
    · have h1 : ‖f p - f p'‖ ^ 2 ≤ 2 * a p + 2 * a p' := by
        have h2 : f p - f p' = (f p - v (portSiteOf p)) - (f p' - v (portSiteOf p')) := by rw [hs]; ring
        have h3 := norm_sub_le (f p - v (portSiteOf p)) (f p' - v (portSiteOf p'))
        rw [← h2] at h3
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        simp only [ha]
        nlinarith [sq_nonneg (‖f p - v (portSiteOf p)‖ - ‖f p' - v (portSiteOf p')‖)]
      have := mul_le_mul_of_nonneg_left h1 (hB0 (portSiteOf p) (portSiteOf p'))
      linarith
    · have : B (portSiteOf p) (portSiteOf p') = 0 := ite_eq_right fun hc => hs hc.1
      rw [this]; simp
  unfold portForm portDirichlet
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  have h1 : |∑ p, ∑ p', (portP A₀ w q M' p * portP A₀ w q M' p' * portF A₀ w q M' p p' -
      portP A₀ w q M p * portP A₀ w q M p' * portF A₀ w q M p p') * ‖f p - f p'‖ ^ 2| ≤
      ∑ p, ∑ p', (2 * (B (portSiteOf p) (portSiteOf p') * a p) +
        2 * (B (portSiteOf p) (portSiteOf p') * a p')) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p' _ => hpt p p'))
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith

/-- Preconversion keeps the imaginary part of the exact coordinate. -/
lemma preconvertSite_im {t : ℝ} (ht : t ≠ 0) (sd : SiteData) :
    (preconvertSite t sd).rExact.im = sd.rExact.im := by
  unfold preconvertSite
  split_ifs
  · dsimp only
    rw [Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]
    field_simp
    ring
  · rfl

end Conv

/-! ### One committed trial -/

section Trial

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {c : FarConst} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool}
  {A_pass : ℝ} {ω : TileOmega P H T} {base : Torus3D H.L → ℂ} {kM : ℕ} {A₀ : Finset (Torus3D H.L)}

/-- Weights of a step with the admissible deleted ports. -/
def StepD (T : TileConfig P H s l) (e : Torus3D H.L → ℝ) (st st' : TileExecState P H T)
    (w : PortIdx T → PortIdx T → ℝ) : Prop :=
  (ofExec T st' = ofExec T st ∧ w = fun _ _ => 0) ∨
    ∃ pre V Z, StepData st pre V Z ∧ DelP T st V ∧ ExecOK T pre ∧ SlotInv T e pre ∧
      ofExec T st' = ofExec T pre ∧ w = stepW T st pre V

/-- Two weights of the same step have the same form. -/
lemma gForm_eq_of_stepW (hL : 3 ≤ H.L) {e : Torus3D H.L → ℝ} {st st' : TileExecState P H T}
    {w w' : PortIdx T → PortIdx T → ℝ} (h : StepW T e st st' w) (h' : StepW T e st st' w')
    (hO : ExecOK T st) (hI : SlotInv T e st) (g : PortIdx T → ℂ) :
    GapAPre.gForm w g = GapAPre.gForm w' g := by
  obtain ⟨h1, h2⟩ := h.raw hL hO hI
  obtain ⟨h3, h4⟩ := h'.raw hL hO hI
  have h5 : GapAL.lapC w = GapAL.lapC w' := add_left_cancel (h1.symm.trans h3)
  have h6 := GapAL.cInner_lapC h2 g
  rw [h5, GapAL.cInner_lapC h4 g] at h6
  exact (Complex.ofReal_injective h6).symm

/-- **Step 3 with admissible deleted ports.** -/
theorem rec_form_del (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) :
    ∃ W : ℕ → PortIdx T → PortIdx T → ℝ,
      (∀ k < kM, StepD T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
        (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) (W k)) ∧
      ∀ k ≤ kM, GapAL.LNGood T (runTileFreeM T st0 mass0 σ₀ A_pass k ω) → ∀ g v,
        |∑ j ∈ Finset.range k, GapAPre.gForm (W j) g| ≤
          (1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2) * GapAL.tEnergy T g v := by
  obtain ⟨W, h1, h2⟩ := rec_form_le hL h
  have hex : ∀ k, ∃ w, k < kM → StepD T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
      (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) w ∧
      StepW T mass0 (runTileFreeM T st0 mass0 σ₀ A_pass k ω)
        (runTileFreeM T st0 mass0 σ₀ A_pass (k + 1) ω) w := fun k => by
    by_cases hk : k < kM
    · rcases trial_step_del h hk with ⟨g1, -, g3⟩ | ⟨pre, V, Z, g1, gd, g2, g3, g4, -, g6, -⟩
      · exact ⟨_, fun _ => ⟨Or.inl ⟨g1, rfl⟩, Or.inl ⟨g1, g3, rfl⟩⟩⟩
      · exact ⟨_, fun _ => ⟨Or.inr ⟨pre, V, Z, g1, gd, g2, g3, g4, rfl⟩,
          Or.inr ⟨pre, V, Z, g1, g2, g3, g4, g6, rfl⟩⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose W' hW' using hex
  refine ⟨W', fun k hk => (hW' k hk).1, fun k hk hg g v => ?_⟩
  refine le_trans (le_of_eq ?_) (h2 k hk hg g v)
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  have hj' : j < kM := (Finset.mem_range.1 hj).trans_le hk
  exact gForm_eq_of_stepW hL (hW' j hj').2 (h1 j hj') (h.ok j hj'.le)
    (slotInv_run h.slot_one h.two (hj'.le.trans h.le) (h.no_alarm j hj'.le)) g

/-- One slot of a trial: the global record in terms of the tile weights. -/
theorem slot_energy (hL : 3 ≤ H.L) (hKQ : T.K_0 ⊆ T.Q_0) {e : Torus3D H.L → ℝ} (a0 : PortIdx T)
    {st st' : TileExecState P H T} {w : PortIdx T → PortIdx T → ℝ} (h : StepD T e st st' w)
    (hO : ExecOK T st) (hO' : ExecOK T st') (hI : SlotInv T e st) (hI' : SlotInv T e st')
    (hA : st.curSt.activeSet ⊆ A₀) (hr : ∀ i ∈ st.curSt.activeSet, 0 ≤ (st.curSt.site i).rExact.im)
    (hdet : ∀ V, DelP T st V → IsUnit (dVV T st V).det)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) (z : ℂ) :
    |portForm A₀ P.w P.q (ofExec T st') f -
        trForm (portAlive A₀ (ofExec T st')) (portForm A₀ P.w P.q (ofExec T st)) f -
        (GapAPre.gForm w (boxF T e a0 f v) + stepVar T e a0 st st' f)| ≤
      |stepFar (P := P) A₀ T (ofExec T st) (ofExec T st') f| +
        crossE (boxQ A₀ T) (stepDel A₀ (ofExec T st) (ofExec T st')) (portWt (P := P) A₀ (ofExec T st))
          (portAlive A₀ (ofExec T st')) f z := by
  rcases h with ⟨h1, rfl⟩ | ⟨pre, V, Z, h1, hD, hOp, hIp, h2, rfl⟩
  · have e1 : stepVar T e a0 st st' f = 0 := by
      rw [stepVar_congr hO hO' hI hI' h1]
      unfold stepVar; simp
    have e2 : stepFar (P := P) A₀ T (ofExec T st) (ofExec T st) f = 0 := by unfold stepFar; ring
    have e3 : stepDel A₀ (ofExec T st) (ofExec T st) = ∅ := by unfold stepDel; simp
    rw [e1, h1, e2, e3, trForm_of_dep (portForm_dep _ _), GapAPre.gForm_zero]
    simp [crossE]
  · rw [h2]
    have hact : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
    have hB := boxStep_of_pull (A₀ := A₀) (a0 := a0) hL h1 hKQ (execOK_symm hL hO) (execOK_symm hL hOp)
      hI hIp hr (fun i hi => div_nonneg (hr i (hact ▸ hi)) (norm_nonneg _))
      (boxPull_of_exec hO hI hA a0) (boxPull_of_exec hOp hIp (h1.act.trans hA) a0) (hdet V hD)
    obtain ⟨x, hx0, hx1, hx2⟩ := hB f v z
    rw [stepVar_congr hOp hO' hIp hI' h2, hx2]
    set F := stepFar (P := P) A₀ T (ofExec T st) (ofExec T pre) f
    have h3 : ∀ G S : ℝ, G + S + F - x - (G + S) = F - x := fun G S => by ring
    rw [h3]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hx0]
    linarith

/-- **Energy record of one trial up to a prefix.** `Ms b` is the state before the tile. The gradient
region `R` and the factor of step 4 enter through `hloc`, the preconversion through `hconv`, the change
of the row sums through `hrow`, the edges leaving `Q_0` through `hfar`. -/
theorem trial_energy (hL : 3 ≤ H.L) (h : TrialCaps c T st0 mass0 σ₀ A_pass ω base kM) {k : ℕ}
    (hk : k ≤ kM) (hLN : GapAL.LNGood T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) (hKQ : T.K_0 ⊆ T.Q_0)
    (hA0 : st0.activeSet ⊆ A₀) (a0 : PortIdx T)
    (hr : ∀ j < k, ∀ i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.activeSet,
      0 ≤ ((runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.site i).rExact.im)
    (hdet : ∀ j < k, ∀ V, DelP T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) V →
      IsUnit (dVV T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) V).det)
    {R : Finset (Torus3D H.L)} {B Cl : ℝ} (hB : 0 ≤ B)
    (hloc : ∀ (w : PortIdx T → PortIdx T → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ g v, |GapAPre.gForm w g| ≤ ε * GapAL.tEnergy T g v) →
      ∀ g v, |GapAPre.gForm w g| ≤ Cl * ε * splitE (portSite T) B Finset.univ R g v) (hCl : 0 ≤ Cl)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ j ≤ k, ∀ a, 0 < tilePortMass2 T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a →
      portSite T a ∉ T.slotList →
      |tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a -
        tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω) a| ≤ ρ)
    {n b : ℕ} {Ms : ℕ → MassState H.L}
    (hMs : ∀ m ≤ k, Ms (b + (m + 1)) = ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ)
    (hconv : |(portEnergy A₀ P.w P.q n Ms).stepRec b f| ≤
      Cv * ∑ p ∈ boxQ A₀ T, ‖f p - v (portSiteOf p)‖ ^ 2)
    {Far : ℝ}
    (hfar : ∃ z : ℂ, ∑ m ∈ Finset.range k,
      (|stepFar (P := P) A₀ T (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))) f| +
        crossE (boxQ A₀ T) (stepDel A₀ (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))))
          (portWt (P := P) A₀ (Ms (b + (m + 1)))) (portAlive A₀ (Ms (b + (m + 1 + 1)))) f z) ≤ Far) :
    |∑ i ∈ Finset.Ico b (b + (k + 1)), (portEnergy A₀ P.w P.q n Ms).stepRec i f| ≤
      (Cv + Cl * ((1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2)) + ρ) *
        splitE portSiteOf B (boxQ A₀ T) R f v + Far := by
  classical
  set run := fun k => runTileFreeM T st0 mass0 σ₀ A_pass k ω with hrun
  set Q := portEnergy A₀ P.w P.q n Ms with hQ
  obtain ⟨W, hW, hsum⟩ := rec_form_del hL h
  obtain ⟨z, hz⟩ := hfar
  have hS : ∀ j ≤ k, SlotInv T mass0 (run j) := fun j hj =>
    slotInv_run h.slot_one h.two ((hj.trans hk).trans h.le) (h.no_alarm j (hj.trans hk))
  have hact : ∀ j, (run j).curSt.activeSet ⊆ A₀ := fun j => by
    have h1 := (tracked_runTileFreeM T st0 mass0 σ₀ A_pass j ω).act
    rw [init_act] at h1
    exact h1.trans hA0
  have hslot : ∀ m < k,
      |Q.stepRec (b + (m + 1)) f - (GapAPre.gForm (W m) (boxF T mass0 a0 f v) +
        stepVar T mass0 a0 (run m) (run (m + 1)) f)| ≤
      |stepFar (P := P) A₀ T (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))) f| +
        crossE (boxQ A₀ T) (stepDel A₀ (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))))
          (portWt (P := P) A₀ (Ms (b + (m + 1)))) (portAlive A₀ (Ms (b + (m + 1 + 1)))) f z := by
    intro m hm
    have key := slot_energy (A₀ := A₀) hL hKQ a0 (hW m (hm.trans_le hk)) (h.ok m (hm.le.trans hk))
      (h.ok (m + 1) (le_trans hm hk)) (hS m hm.le) (hS (m + 1) hm) (hact m) (hr m hm) (hdet m hm) f v z
    have e : Q.stepRec (b + (m + 1)) f = portForm A₀ P.w P.q (Ms (b + (m + 1 + 1))) f -
        trForm (portAlive A₀ (Ms (b + (m + 1 + 1)))) (portForm A₀ P.w P.q (Ms (b + (m + 1)))) f := rfl
    rw [e, hMs m hm.le, hMs (m + 1) hm]
    exact key
  set S2 := ∑ p ∈ boxQ A₀ T, ‖f p - v (portSiteOf p)‖ ^ 2 with hS2
  set G := B⁻¹ * ∑ x ∈ R, ∑ d : Fin 3, ‖v (x + torusBasis H.L d) - v x‖ ^ 2 with hG
  have hG0 : 0 ≤ G := mul_nonneg (inv_nonneg.2 hB)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsE : splitE portSiteOf B (boxQ A₀ T) R f v = S2 + G := rfl
  have hbox := boxF_split_le mass0 a0 f v
  set F2 := ∑ a, ‖boxF T mass0 a0 f v a - v (portSite T a)‖ ^ 2 with hF2
  set V2 := ∑ a, fibVar (boxL T a0) (boxG T mass0) f a with hV2
  have hF20 : 0 ≤ F2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV20 : 0 ≤ V2 := Finset.sum_nonneg fun a _ => fibVar_nonneg (boxG_nn mass0) f a
  set ε : ℝ := (1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2) with hε
  have hε0 : 0 ≤ ε := mul_nonneg (by norm_num) (Real.rpow_nonneg T.t_pos.le _)
  have b1 : |∑ m ∈ Finset.range k, GapAPre.gForm (W m) (boxF T mass0 a0 f v)| ≤
      Cl * ε * (F2 + G) := by
    have h1 := hloc (fun a c => ∑ m ∈ Finset.range k, W m a c) ε hε0 (fun g u => by
      rw [gForm_sum]; exact hsum k hk hLN g u) (boxF T mass0 a0 f v) v
    rw [gForm_sum] at h1
    exact h1
  have b2 := stepVar_sum_le (A₀ := A₀) h a0 hk hρ hrow f
  have b3 : |∑ m ∈ Finset.range k, (Q.stepRec (b + (m + 1)) f -
      (GapAPre.gForm (W m) (boxF T mass0 a0 f v) + stepVar T mass0 a0 (run m) (run (m + 1)) f))| ≤ Far :=
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m hm => hslot m (Finset.mem_range.1 hm))).trans hz
  have b0 := hconv
  have hI : ∑ i ∈ Finset.Ico b (b + (k + 1)), Q.stepRec i f =
      ∑ m ∈ Finset.range k, Q.stepRec (b + (m + 1)) f + Q.stepRec b f := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_range_succ']
    rfl
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at b3
  rw [hI, hsE]
  set x1 := ∑ m ∈ Finset.range k, Q.stepRec (b + (m + 1)) f
  set x2 := ∑ m ∈ Finset.range k, GapAPre.gForm (W m) (boxF T mass0 a0 f v)
  set x3 := ∑ m ∈ Finset.range k, stepVar T mass0 a0 (run m) (run (m + 1)) f
  have t1 : |x1 + Q.stepRec b f| ≤ |x1 - (x2 + x3)| + |x2| + |x3| + |Q.stepRec b f| := by
    have e : x1 + Q.stepRec b f = (x1 - (x2 + x3)) + x2 + x3 + Q.stepRec b f := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have c1 : Cl * ε * (F2 + G) ≤ Cl * ε * (S2 + G) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCl hε0)
  have c2 : ρ * V2 ≤ ρ * (S2 + G) := mul_le_mul_of_nonneg_left (by linarith) hρ
  have c3 : Cv * S2 ≤ Cv * (S2 + G) := mul_le_mul_of_nonneg_left (by linarith) hCv
  have e : (Cv + Cl * ε + ρ) * (S2 + G) = Cv * (S2 + G) + Cl * ε * (S2 + G) + ρ * (S2 + G) := by ring
  rw [e]
  linarith [t1, b0, b1, b2, b3, c1, c2, c3]

end Trial

end

end Anderson3D.GapAJoin
