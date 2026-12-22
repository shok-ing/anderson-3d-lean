import Anderson3D.VarStepSweep
import Anderson3D.GapALegalFormMid
import Anderson3D.GapLocRstep
import Anderson3D.OmitTailSeq
import Anderson3D.PrefixCoupling
import Anderson3D.DiffuIface
import Anderson3D.BdryPair
import Anderson3D.VarStepBasic

/-! The finished runs along a sequence of horizons as `Diffu.RunData`, on one sample space; basic properties. -/

namespace Anderson3D.BdryRun

open scoped BigOperators Matrix
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.AugSweep Anderson3D.Diffu Anderson3D.SweepReset
open AndersonTools

noncomputable section

/-! ## 3. Consequences of legality for the record of one state -/

section Legal

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}

lemma three_le (H : HorizonConfig P) : 3 ≤ H.L := by have := H.hL_ge8; omega

lemma rec_symm (h : LegalStageBoundary P H η st) : (recOf st).gᵀ = (recOf st).g := by
  have h1 := fullRes_transpose (three_le H) st h.inv_left
  ext i j
  have h2 : st.fullRes j i = st.fullRes i j := congrFun (congrFun h1 i) j
  change (if j ∈ st.activeSet ∧ i ∈ st.activeSet then st.fullRes j i else 0) =
    if i ∈ st.activeSet ∧ j ∈ st.activeSet then st.fullRes i j else 0
  rw [h2]
  by_cases hi : i ∈ st.activeSet <;> by_cases hj : j ∈ st.activeSet <;> simp [hi, hj]

lemma matIm_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (h : Mᵀ = M) (i j : ι) :
    Traces.matIm M i j = ((M i j).im : ℂ) := by
  have h1 : M j i = M i j := congrFun (congrFun h i) j
  unfold Traces.matIm
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul, h1]
  have hsub : M i j - star (M i j) = (2 * Complex.I) * ((M i j).im : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [hsub, ← mul_assoc, inv_mul_cancel₀ (by simp [Complex.I_ne_zero]), one_mul]

lemma diag_im (st : GlobalStageState H.L) (k : Torus3D H.L) :
    (-st.physDiag k).im = if k ∈ st.activeSet then st.t * (st.site k).rExact.im else 0 := by
  split_ifs with hk
  · rw [GapLoc.physDiag_active hk]; simp
  · rw [GapLoc.physDiag_terminal hk]; simp

/-- Ward identity of the record. -/
lemma rec_ward (h : LegalStageBoundary P H η st) : Traces.matIm (recOf st).g =
    (st.t : ℂ) • ((recOf st).g * Matrix.diagonal (fun x => ((recOf st).d x : ℂ)) * (recOf st).gᴴ) := by
  have hR := h.inv_right
  have hL := h.inv_left
  rw [fullOp_eq_negAdj_sub_diag] at hR hL
  ext i j
  rw [matIm_symm (rec_symm h)]
  rw [Matrix.smul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, smul_eq_mul]
  by_cases hij : i ∈ st.activeSet ∧ j ∈ st.activeSet
  · have hw := (TrialUpdates.ward_complex_symm_entry_eq (negTorusAdj3D_props H.L (three_le H)).1 st.E
      (fullRes_transpose (three_le H) st h.inv_left) hR hL i j).2
    have e : (recOf st).g i j = st.fullRes i j := ite_eq_left hij
    rw [e, hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diag_im]
    by_cases hk : k ∈ st.activeSet
    · simp only [recOf, hij.1, hij.2, hk, and_self, ↓reduceIte]; push_cast; ring
    · simp [recOf, hk]
  · have e : (recOf st).g i j = 0 := ite_eq_right hij
    rw [e, Complex.zero_im, Complex.ofReal_zero]
    symm
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hi : i ∈ st.activeSet
    · have hj : j ∉ st.activeSet := fun hj => hij ⟨hi, hj⟩
      simp [recOf, hj]
    · simp [recOf, hi]

lemma rec_p {x : Torus3D H.L} (hx : x ∈ st.activeSet) : (recOf st).p x = st.siteP x := by
  simp only [StageRec.p, recOf, hx, ↓reduceIte, GlobalStageState.siteP, TrialUpdates.pSite]

/-- The reset, with the exact error `t |r|² p²` at coupled sites. -/
lemma rec_reset (h : LegalStageBoundary P H η st) (x : Torus3D H.L) :
    |(recOf st).d x * ((recOf st).g x x).im - (recOf st).p x ^ 2| ≤ P.C_r ^ 2 * st.t * (recOf st).p x ^ 2 := by
  have ht : 0 < st.t := h.t_eq ▸ H.clock_pos st.stage
  by_cases hx : x ∈ st.activeSet
  · have hU := h.exact_reset x hx
    have hA : 0 < ‖st.siteA x‖ := P.hcA_pos.trans_le (h.A_bounds x hx).1
    have hr := (h.r_bounds x hx).2.2
    rw [rec_p hx]
    simp only [recOf, hx, and_self, ↓reduceIte]
    set r := (st.site x).rExact with hrdef
    by_cases hk : (st.site x).kind = .coupled
    · have hAe : st.siteA x = Replay.A_coupled (st.site x).a st.t r := by
        unfold GlobalStageState.siteA; rw [ite_eq_left hk]
      have h1 : st.siteA x * st.fullRes x x = r := by
        unfold GlobalStageState.siteU at hU
        rw [ite_eq_left hk] at hU
        rw [hAe]; exact sub_eq_zero.1 hU
      have h2 : st.fullRes x x = r / st.siteA x := by
        rw [eq_div_iff (norm_pos_iff.1 hA), mul_comm]; exact h1
      have h3 := GapALegal.im_div_A (st.site x).a st.t r
      rw [← hAe] at h3
      have h4 : r.im * (st.fullRes x x).im - st.siteP x ^ 2 = st.t * ‖r‖ ^ 2 * st.siteP x ^ 2 := by
        rw [h2, h3]
        unfold GlobalStageState.siteP TrialUpdates.pSite
        rw [← hrdef]; field_simp; ring
      rw [h4, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) ht.le
    · have hAe : st.siteA x = ((st.site x).ℓ : ℂ) := by
        unfold GlobalStageState.siteA; rw [ite_eq_right hk]
      have hℓ : ((st.site x).ℓ : ℂ) ≠ 0 := hAe ▸ norm_pos_iff.1 hA
      have hℓr : (st.site x).ℓ ≠ 0 := by exact_mod_cast hℓ
      have h2 : st.fullRes x x = r / (((st.site x).ℓ ^ 2 : ℝ) : ℂ) := by
        unfold GlobalStageState.siteU at hU
        rw [ite_eq_right hk] at hU
        unfold Replay.U_aux at hU
        have h3 := sub_eq_zero.1 hU
        push_cast
        field_simp at h3 ⊢
        linear_combination h3
      have h4 : r.im * (st.fullRes x x).im - st.siteP x ^ 2 = 0 := by
        rw [h2, Complex.div_ofReal_im]
        unfold GlobalStageState.siteP TrialUpdates.pSite
        rw [hAe, Complex.norm_real, Real.norm_eq_abs, ← hrdef, div_pow, sq_abs]
        ring
      rw [h4, abs_zero]; positivity
  · simp [recOf, hx, StageRec.p]

/-- Dirichlet form of the record. -/
lemma rec_dir (h : LegalStageBoundary P H η st) (f : Torus3D H.L → ℂ) :
    (recOf st).dir st.t f = st.activeDirichlet fun i => f i.1 := by
  have ht : 0 < st.t := h.t_eq ▸ H.clock_pos st.stage
  unfold StageRec.dir GlobalStageState.activeDirichlet TrialUpdates.portDirichlet
  congr 1
  have key : ∀ i l, st.t * (recOf st).d i * (recOf st).d l * ‖(recOf st).g i l‖ ^ 2 * ‖f i - f l‖ ^ 2 =
      if i ∈ st.activeSet then (if l ∈ st.activeSet then
        st.t * (st.site i).rExact.im * (st.site l).rExact.im * ‖st.fullRes i l‖ ^ 2 * ‖f i - f l‖ ^ 2 else 0) else 0 :=
    fun i l => by
      by_cases hi : i ∈ st.activeSet <;> by_cases hl : l ∈ st.activeSet <;> simp [recOf, hi, hl]
  simp only [key]
  have e1 : ∀ g : Torus3D H.L → ℝ, ∑ i, (if i ∈ st.activeSet then g i else 0) = ∑ i : {i // i ∈ st.activeSet}, g i.1 :=
    fun g => by rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort]
  have e2 : ∀ i, ∑ l, (if i ∈ st.activeSet then (if l ∈ st.activeSet then
        st.t * (st.site i).rExact.im * (st.site l).rExact.im * ‖st.fullRes i l‖ ^ 2 * ‖f i - f l‖ ^ 2 else 0) else 0) =
      if i ∈ st.activeSet then ∑ l : {l // l ∈ st.activeSet},
        st.t * (st.site i).rExact.im * (st.site l.1).rExact.im * ‖st.fullRes i l.1‖ ^ 2 * ‖f i - f l.1‖ ^ 2 else 0 := fun i => by
    split_ifs with hi
    · exact e1 _
    · exact Finset.sum_const_zero
  simp only [e2]
  rw [e1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hil : i = l
  · subst hil; simp
  · have hAi : ‖st.siteA i.1‖ ≠ 0 := (P.hcA_pos.trans_le (h.A_bounds i.1 i.2).1).ne'
    have hAl : ‖st.siteA l.1‖ ≠ 0 := (P.hcA_pos.trans_le (h.A_bounds l.1 l.2).1).ne'
    unfold GlobalStageState.activeF GlobalStageState.activeK GlobalStageState.siteP TrialUpdates.pSite
    rw [ite_eq_right hil, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    field_simp

lemma sum_supp {z : Torus3D H.L → ℂ} (hz : ∀ i, i ∉ st.activeSet → z i = 0) {M : Type*} [AddCommMonoid M]
    (g : Torus3D H.L → ℂ → M) (hg : ∀ i, g i 0 = 0) :
    ∑ i, g i (z i) = ∑ i : {i // i ∈ st.activeSet}, g i.1 (z i.1) := by
  rw [Finset.sum_coe_sort st.activeSet fun i => g i (z i)]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hz i hi, hg]).symm

/-- Inverse form of the record. -/
lemma rec_inv (h : LegalStageBoundary P H η st) {z : Torus3D H.L → ℂ} (hz : ∀ i, i ∉ st.activeSet → z i = 0) :
    (recOf st).inv st.t z = st.activeInvForm fun i => z i.1 := by
  have e1 : ∀ f : Torus3D H.L → ℂ, Traces.cInner z f = Traces.cInner (fun i : {i // i ∈ st.activeSet} => z i.1) fun i => f i.1 :=
    fun f => sum_supp (st := st) hz (fun i w => star w * f i) fun i => by simp
  unfold StageRec.inv GlobalStageState.activeInvForm SweepCommit.dualForm
  congr 1
  ext y
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun i => f i.1, by rw [e1, rec_dir h]⟩
  · rintro ⟨f, rfl⟩
    classical
    refine ⟨fun x => if hx : x ∈ st.activeSet then f ⟨x, hx⟩ else 0, ?_⟩
    have e2 : (fun i : {i // i ∈ st.activeSet} => (if hx : i.1 ∈ st.activeSet then f ⟨i.1, hx⟩ else 0)) = f :=
      funext fun i => dite_eq_left i.2
    rw [e1, rec_dir h, e2]

lemma invLap_nonneg (L : ℕ) [NeZero L] (f : Torus3D L → ℂ) : 0 ≤ TrialUpdates.torusInvLap L f :=
  Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _)
    ((div_nonneg (by positivity) (by positivity)).trans (TrialUpdates.torusLapSymbol_ge k))

/-- The broad comparison with a lower bound `θ` of `t₀`, `t₀ ≤ 4 θ`. -/
lemma rec_broad (h : LegalStageBoundary P H η st) {θ : ℝ} (h1 : θ ≤ H.clock 0) (h2 : H.clock 0 ≤ 4 * θ)
    {f : Torus3D H.L → ℂ} (hf : (recOf st).Neutral f) :
    P.c_broad * (Traces.vecNormSq f + θ * st.t * TrialUpdates.torusInvLap H.L f) ≤ (recOf st).inv st.t f ∧
      (recOf st).inv st.t f ≤ 4 * P.C_broad * (Traces.vecNormSq f + θ * st.t * TrialUpdates.torusInvLap H.L f) := by
  obtain ⟨hs, h0⟩ := hf
  have hs' : ∀ i, i ∉ st.activeSet → f i = 0 := hs
  have ht : 0 < st.t := h.t_eq ▸ H.clock_pos st.stage
  have e0 : ∑ i : {i // i ∈ st.activeSet}, f i.1 = 0 := by
    rw [← sum_supp (st := st) hs' (fun _ w => w) fun _ => rfl]; exact h0
  have e1 : Traces.vecNormSq (fun i : {i // i ∈ st.activeSet} => f i.1) = Traces.vecNormSq f :=
    (sum_supp (st := st) hs' (fun _ w => ‖w‖ ^ 2) fun _ => by simp).symm
  have e2 : (st.zeroPadActive fun i => f i.1) = f := by
    funext x
    unfold GlobalStageState.zeroPadActive
    split_ifs with hx
    · rfl
    · exact (hs' x hx).symm
  obtain ⟨k1, k2⟩ := h.form_broad (fun i => f i.1) e0
  rw [e1, e2, h.t0_eq, ← rec_inv h hs'] at k1 k2
  have hX : 0 ≤ st.t * TrialUpdates.torusInvLap H.L f := mul_nonneg ht.le (invLap_nonneg _ _)
  have hV := Traces.vecNormSq_nonneg f
  have hc := P.hcbroad_pos
  have hC := hc.trans_le P.hcbroad_le
  refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) k1, k2.trans ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right h1 hX]
  · rw [show 4 * P.C_broad * (Traces.vecNormSq f + θ * st.t * TrialUpdates.torusInvLap H.L f) =
      P.C_broad * (4 * (Traces.vecNormSq f + θ * st.t * TrialUpdates.torusInvLap H.L f)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    nlinarith [mul_le_mul_of_nonneg_right h2 hX]

lemma rec_bounds (h : LegalStageBoundary P H η st) {x : Torus3D H.L} (hx : x ∈ (recOf st).D) :
    P.c_A ≤ (recOf st).a x ∧ (recOf st).a x ≤ P.C_A ∧ P.c_r ≤ (recOf st).d x ∧ (recOf st).d x ≤ P.C_r := by
  have hx' : x ∈ st.activeSet := hx
  simp only [recOf, hx', ↓reduceIte]
  exact ⟨(h.A_bounds x hx').1, (h.A_bounds x hx').2.1, (h.r_bounds x hx').1, (h.r_bounds x hx').2.1⟩

lemma rec_supp (st : GlobalStageState H.L) {x : Torus3D H.L} (hx : x ∉ (recOf st).D) :
    (recOf st).a x = 0 ∧ (recOf st).d x = 0 ∧ ∀ y, (recOf st).g x y = 0 ∧ (recOf st).g y x = 0 := by
  have hx' : x ∉ st.activeSet := hx
  simp [recOf, hx']

end Legal

end

end Anderson3D.BdryRun

namespace Anderson3D.BdryRun

open scoped BigOperators ENNReal
open Set Filter Topology MeasureTheory
open Anderson3D Anderson3D.StageState Anderson3D.TraceBridge Anderson3D.VarStep Anderson3D.AugSweep
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.Dens.OmitTail Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Sched Anderson3D.GapCGlue
open AndersonTools

noncomputable section

/-! ## 4. All horizons on one probability space -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {X : Extra ha hab hb} {D N : ℕ}
  {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}

/-- Law of the samples of one horizon. -/
abbrev smpLaw {k : Consts3 ha hab hb} (z : Hz k) :
    Replay.FiniteProductSpace (FullCoord z.H.L z.H.m (PrivIx z.I)) (FullVal z.H.L z.H.m (PrivIx z.I) (PrivV z.I)) :=
  fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)

/-- **A coupling of the samples of all horizons of a sequence.** Only the law of each single sample matters. -/
structure Coup (S : HorSeq X D N β qs σ t₁ kf M) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  prob : IsProbabilityMeasure P
  π : ∀ n, Ω → (S.z n).Om
  meas : ∀ n w, MeasurableSet (π n ⁻¹' ({w} : Set (S.z n).Om))
  law : ∀ n w, P (π n ⁻¹' ({w} : Set (S.z n).Om)) = ENNReal.ofReal ((smpLaw (S.z n)).prob w)

attribute [instance] Coup.mΩ Coup.prob

/-- Such couplings exist: independent samples. -/
theorem exists_coup (S : HorSeq X D N β qs σ t₁ kf M) : Nonempty (Coup S) := by
  classical
  let mS : ∀ n, MeasurableSpace (S.z n).Om := fun n => ⊤
  let μ : ∀ n, Measure (S.z n).Om := fun n => ∑ w, ENNReal.ofReal ((smpLaw (S.z n)).prob w) • Measure.dirac w
  have h1 : ∀ n (s : Set (S.z n).Om), μ n s = ∑ w, if w ∈ s then ENNReal.ofReal ((smpLaw (S.z n)).prob w) else 0 :=
    fun n s => by
      simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (show MeasurableSet s from trivial), Set.indicator]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ s <;> simp [hw]
  have h2 : ∀ n, IsProbabilityMeasure (μ n) := fun n => ⟨by
    rw [h1]
    simp only [mem_univ, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => (smpLaw (S.z n)).prob_nonneg w, (smpLaw (S.z n)).sum_prob_eq_one,
      ENNReal.ofReal_one]⟩
  refine ⟨⟨∀ n, (S.z n).Om, Measure.infinitePi μ, inferInstance, fun n ω => ω n, fun n w => ?_, fun n w => ?_⟩⟩
  · exact measurable_pi_apply n (show MeasurableSet ({w} : Set (S.z n).Om) from trivial)
  · have h3 := (measurePreserving_eval_infinitePi μ n).measure_preimage
      (show MeasurableSet ({w} : Set (S.z n).Om) from trivial).nullMeasurableSet
    rw [show (fun ω : ∀ n, (S.z n).Om => ω n) ⁻¹' ({w} : Set (S.z n).Om) = Function.eval n ⁻¹' ({w} : Set (S.z n).Om) from rfl, h3, h1]
    simp

namespace Coup

variable {S : HorSeq X D N β qs σ t₁ kf M} (K : Coup S)

lemma meas_fun {α : Type*} [MeasurableSpace α] (n : ℕ) (g : (S.z n).Om → α) : Measurable fun ω => g (K.π n ω) := by
  intro A _
  have h : (fun ω => g (K.π n ω)) ⁻¹' A = ⋃ w ∈ {w | g w ∈ A}, K.π n ⁻¹' ({w} : Set (S.z n).Om) := by ext ω; simp
  rw [h]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun w _ => K.meas n w

/-- Joint measurability with the energy. -/
lemma meas_prod {α : Type*} [MeasurableSpace α] (n : ℕ) {g : (S.z n).Om → ℝ → α} (hg : ∀ w, Measurable (g w)) :
    Measurable fun z : K.Ω × ℝ => g (K.π n z.1) z.2 := by
  intro A hA
  have h : (fun z : K.Ω × ℝ => g (K.π n z.1) z.2) ⁻¹' A = ⋃ w, (K.π n ⁻¹' ({w} : Set (S.z n).Om)) ×ˢ (g w ⁻¹' A) := by
    ext z; simp
  rw [h]
  exact MeasurableSet.iUnion fun w => (K.meas n w).prod (hg w hA)

/-- Integrals over the coupling are sums over the samples. -/
lemma lint (n : ℕ) (g : (S.z n).Om → ℝ≥0∞) :
    ∫⁻ ω, g (K.π n ω) ∂K.P = ∑ w, ENNReal.ofReal ((smpLaw (S.z n)).prob w) * g w := by
  classical
  have h1 : ∀ ω, g (K.π n ω) = ∑ w, (K.π n ⁻¹' ({w} : Set (S.z n).Om)).indicator (fun _ => g w) ω := fun ω => by
    rw [Finset.sum_eq_single (K.π n ω)]
    · simp
    · intro w _ hne
      exact indicator_of_notMem (fun h : ω ∈ K.π n ⁻¹' ({w} : Set (S.z n).Om) => hne h.symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [lintegral_finsetSum _ fun w _ => measurable_const.indicator (K.meas n w)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lintegral_indicator (K.meas n w), lintegral_const, Measure.restrict_apply_univ, K.law, mul_comm]

/-- Signs and seeds of a sample. -/
abbrev sg (n : ℕ) (w : (S.z n).Om) : Torus3D (S.z n).H.L → Bool := fullOmegaTrueSign w

/-- The seeds of a sample, in the form used by the density interface. -/
abbrev ax (n : ℕ) (w : (S.z n).Om) : (seqHz S n).Aux := (fullOmegaFlips w, fullOmegaPriv w)

lemma smp_eq (n : ℕ) (w : (S.z n).Om) : (S.R n).smp (S.z n) (sg n w) (ax n w) = w :=
  (fullReverseCouplingEquiv (S.z n).H.L (S.z n).H.m _ _).right_inv w

/-- Signs and seeds are independent, the signs are fair. -/
lemma sum_split (n : ℕ) (g : (Torus3D (S.z n).H.L → Bool) → (seqHz S n).Aux → ℝ≥0∞) :
    ∑ w, ENNReal.ofReal ((smpLaw (S.z n)).prob w) * g (sg n w) (ax n w) =
      ∑ η, ∑ x, ENNReal.ofReal ((torusProductSpace (S.z n).H.L).prob η * (seqHz S n).w x) * g η x := by
  rw [← Fintype.sum_prod_type' (f := fun η x => ENNReal.ofReal ((torusProductSpace (S.z n).H.L).prob η * (seqHz S n).w x) * g η x)]
  refine (Fintype.sum_equiv (fullReverseCouplingEquiv (S.z n).H.L (S.z n).H.m _ _) _ _ fun p => ?_).symm
  have h1 := fullReverseCoupling_preserves_prob (S.z n).H.L (S.z n).P.q (S.z n).P.hq0 (S.z n).P.hq_lt1 (S.z n).H.m
    (privSpace (S.z n).I) p.1 p.2
  have h2 : (sg n (fullReverseCouplingEquiv (S.z n).H.L (S.z n).H.m (PrivIx (S.z n).I) (PrivV (S.z n).I) p),
      ax n (fullReverseCouplingEquiv (S.z n).H.L (S.z n).H.m (PrivIx (S.z n).I) (PrivV (S.z n).I) p)) = p :=
    (fullReverseCouplingEquiv (S.z n).H.L (S.z n).H.m (PrivIx (S.z n).I) (PrivV (S.z n).I)).left_inv p
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
  dsimp only at h3 h4
  rw [h3, h4]
  congr 2

lemma w_sum (n : ℕ) : ∑ x, (seqHz S n).w x = 1 := (seqHz_bounds S n).w_sum

lemma w_nn (n : ℕ) (x) : 0 ≤ (seqHz S n).w x := (seqHz_bounds S n).w_nn x

/-- **The signs of one horizon are fair and independent.** -/
theorem sgn_law (n : ℕ) : K.P.map (fun ω => sg n (K.π n ω)) = torusBernoulliMeasure (S.z n).H.L := by
  classical
  refine Measure.ext_of_singleton fun η => ?_
  rw [Measure.map_apply (K.meas_fun n _) (measurableSet_singleton η)]
  have h1 : K.P ((fun ω => sg n (K.π n ω)) ⁻¹' {η}) =
      ∫⁻ ω, (fun w => if sg n w = η then (1 : ℝ≥0∞) else 0) (K.π n ω) ∂K.P := by
    rw [← lintegral_indicator_one (K.meas_fun n (sg n) (measurableSet_singleton η))]
    refine lintegral_congr fun ω => ?_
    simp [Set.indicator]
  rw [h1, K.lint n (fun w => if sg n w = η then (1 : ℝ≥0∞) else 0), sum_split n fun η' _ => if η' = η then 1 else 0, torusBernoulliMeasure_singleton_eq_ofReal_prob,
    Finset.sum_eq_single η]
  · simp only [↓reduceIte, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg ((torusProductSpace _).prob_nonneg _) (w_nn n x),
      ← Finset.mul_sum, w_sum, mul_one]
  · intro η' _ h; simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Means over the signs and the seeds are integrals over the coupling. -/
theorem lint_ex (n : ℕ) {f : (Torus3D (S.z n).H.L → Bool) → (seqHz S n).Aux → ℝ} (hf : ∀ η x, 0 ≤ f η x) :
    ∫⁻ ω, ENNReal.ofReal (f (sg n (K.π n ω)) (ax n (K.π n ω))) ∂K.P = ENNReal.ofReal ((seqHz S n).ex f) := by
  rw [K.lint n fun w => ENNReal.ofReal (f (sg n w) (ax n w)), sum_split n fun η x => ENNReal.ofReal (f η x)]
  have h0 : ∀ η, 0 ≤ (torusProductSpace (S.z n).H.L).prob η := (torusProductSpace _).prob_nonneg
  unfold Horizon.ex signE
  rw [ENNReal.ofReal_sum_of_nonneg fun η _ => mul_nonneg (h0 η)
    (Finset.sum_nonneg fun x _ => mul_nonneg (w_nn n x) (hf η x))]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (h0 η) (mul_nonneg (w_nn n x) (hf η x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (h0 η) (w_nn n x)), mul_assoc]

/-- The discard event of horizon `n`. -/
def bad (n : ℕ) : Set K.Ω :=
  {ω | (S.R n).disc (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut (S.z n) (K.π n ω)}

/-- The cover of horizon `n` for path length `r`. -/
def cov (n r : ℕ) (ω : K.Ω) : Finset (Torus3D (S.z n).H.L) := seqCover S n r (sg n (K.π n ω)) (ax n (K.π n ω))

lemma bad_meas (n : ℕ) : MeasurableSet (K.bad n) :=
  K.meas_fun n (fun w => (S.R n).disc (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut (S.z n) w)
    (MeasurableSet.of_discrete (s := {p : Prop | p}))

lemma cov_meas (n r : ℕ) (x) : MeasurableSet {ω | x ∈ K.cov n r ω} :=
  K.meas_fun n (fun w => x ∈ seqCover S n r (sg n w) (ax n w)) (MeasurableSet.of_discrete (s := {p : Prop | p}))

/-- **Density of the cover.** -/
theorem cov_small (r : ℕ) : ∀ᶠ n in atTop,
    ∫⁻ ω, ENNReal.ofReal (((K.cov n r ω).card : ℝ) / ((S.z n).H.L : ℝ) ^ 3) ∂K.P ≤ ENNReal.ofReal (seqTail N r) := by
  filter_upwards [seqCover_density S r] with n hn
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hn)
  exact K.lint_ex n (f := fun η x => ((seqCover S n r η x).card : ℝ) / ((S.z n).H.L : ℝ) ^ 3) fun η x => by positivity

lemma cov_of_bad {n : ℕ} {ω : K.Ω} (h : ω ∈ K.bad n) (r : ℕ) : K.cov n r ω = Finset.univ := by
  unfold cov seqCover
  split_ifs with h1
  · refine Finset.eq_univ_iff_forall.2 fun x => Finset.mem_union_right _ ?_
    change x ∈ (S.R n).mY _ _ (S.z n) r ((S.R n).smp (S.z n) (sg n (K.π n ω)) (ax n (K.π n ω)))
    rw [smp_eq, h r]; exact Finset.mem_univ x
  · rfl

/-- **The discard events have small probability.** -/
theorem bad_lim : Tendsto (fun n => K.P (K.bad n)) atTop (𝓝 0) := by
  have h1 : ∀ r, ∀ᶠ n in atTop, K.P (K.bad n) ≤ ENNReal.ofReal (seqTail N r) := fun r => by
    filter_upwards [K.cov_small r] with n hn
    refine le_trans ?_ hn
    rw [← lintegral_indicator_one (K.bad_meas n)]
    refine lintegral_mono fun ω => ?_
    by_cases h : ω ∈ K.bad n
    · have hL : ((S.z n).H.L : ℝ) ^ 3 ≠ 0 := by have := (S.z n).H.hL_ge8; positivity
      have hc : ((Finset.univ : Finset (Torus3D (S.z n).H.L)).card : ℝ) = ((S.z n).H.L : ℝ) ^ 3 := by
        rw [Finset.card_univ, card_torus3D]; push_cast; rfl
      rw [indicator_of_mem h, K.cov_of_bad h, hc, div_self hL, ENNReal.ofReal_one]; rfl
    · rw [indicator_of_notMem h]; exact bot_le
  have h2 : Tendsto (fun r => ENNReal.ofReal (seqTail N r)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp (seqTail_lim S)
    rwa [ENNReal.ofReal_zero] at this
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := (ENNReal.tendsto_nhds_zero.1 h2 ε hε).exists
  exact (h1 r).mono fun n hn => hn.trans hr

/-- The two hypotheses on the coupling in the theorems on local fields (`PrefixCouplingLim.lean`). -/
theorem local_inputs : (∀ n, ∀ h : (S.z n).Om → ℝ, Measurable fun ω => h (K.π n ω)) ∧
    ∀ n, ∀ h : (S.z n).Om → ℝ, ∫ ω, h (K.π n ω) ∂K.P = ∑ w, (smpLaw (S.z n)).prob w * h w := by
  classical
  refine ⟨fun n h => K.meas_fun n h, fun n h => ?_⟩
  have h1 : ∀ ω, h (K.π n ω) = ∑ w, (K.π n ⁻¹' ({w} : Set (S.z n).Om)).indicator (fun _ => h w) ω := fun ω => by
    rw [Finset.sum_eq_single (K.π n ω)]
    · simp
    · intro w _ hne
      exact indicator_of_notMem (fun h : ω ∈ K.π n ⁻¹' ({w} : Set (S.z n).Om) => hne h.symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [integral_finsetSum _ fun w _ => (integrable_const _).indicator (K.meas n w)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_indicator (K.meas n w), setIntegral_const, smul_eq_mul, measureReal_def, K.law,
    ENNReal.toReal_ofReal ((smpLaw (S.z n)).prob_nonneg w)]

end Coup

/-! ### Later members of a sequence -/

/-- The sequence without its first `n₀` members. -/
def shift (S : HorSeq X D N β qs σ t₁ kf M) (n₀ : ℕ) : HorSeq X D N β qs σ t₁ kf M where
  c n := S.c (n + n₀)
  R n := S.R (n + n₀)
  z n := S.z (n + n₀)
  kappa n := S.kappa _
  depth n := S.depth _
  unif n := S.unif _
  extra n := S.extra _
  q_lt n := S.q_lt _
  q_avoid n := S.q_avoid _
  sigma n := S.sigma _
  clock_le n := S.clock_le _
  clock_le_inv n := S.clock_le_inv _
  L_ge n := S.L_ge _
  L_le n := S.L_le _
  q_lim := S.q_lim.comp (tendsto_add_atTop_nat n₀)
  m_lim := S.m_lim.comp (tendsto_add_atTop_nat n₀)
  T_lim := S.T_lim.comp (tendsto_add_atTop_nat n₀)
  reach := fun ε hε => by
    set T : ℕ → ℝ := fun n => (S.z n).H.clock (S.z n).H.m with hT
    have hT0 : ∀ n, 0 < T n := fun n => (S.z n).H.clock_pos _
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range n₀, (1 + ε) * s < T n := by
      refine (Finset.eventually_all _).2 fun n _ => ?_
      have h2 : Tendsto (fun s : ℝ => (1 + ε) * s) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun s : ℝ => (1 + ε) * s) (𝓝 0) (𝓝 ((1 + ε) * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact h2.eventually (gt_mem_nhds (hT0 n))
    filter_upwards [S.reach ε hε, h1, self_mem_nhdsWithin] with s h2 h3 hs
    obtain ⟨n, hn⟩ := h2
    have hs0 : 0 < s := hs
    have h4 : n₀ ≤ n := by
      by_contra h
      have h5 := h3 n (Finset.mem_range.2 (not_le.1 h))
      have h6 := (abs_le.1 hn).2
      have h7 : T n / s ≤ 1 + ε := by linarith
      rw [div_le_iff₀ hs0] at h7
      linarith
    exact ⟨n - n₀, by rw [Nat.sub_add_cancel h4]; exact hn⟩

end

end Anderson3D.BdryRun

namespace Anderson3D.BdryRun

open scoped BigOperators ENNReal Matrix
open Set Filter Topology MeasureTheory ProbabilityTheory
open Anderson3D Anderson3D.StageState Anderson3D.TraceBridge Anderson3D.VarStep Anderson3D.AugSweep Anderson3D.Operator
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.Dens.OmitTail Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Sched Anderson3D.GapC Anderson3D.GapCGlue Anderson3D.GapA.Exec Anderson3D.Buf0 Anderson3D.Bdry Anderson3D.Diffu
open AndersonTools

noncomputable section

/-! ## 5. The run along a sequence of horizons as `RunData` -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}

section States

variable (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M)

/-- The replay data of horizon `n` at the stored data of the run. -/
lemma dag0 (n : ℕ) : DagRow (S.z n) (stdT (S.c n).k (S.c n).D (S.z n)) ((S.R n).N (S.z n)) ((S.R n).n (S.z n)) :=
  (S.unif n).T_eq (S.z n) ▸ (S.R n).hDag (S.z n)

/-- Exceptional energies of horizon `n`: a finite set, the same for all samples. -/
def excS (n : ℕ) : Finset ℝ := excE (S.extra n).viol (S.z n) (dag0 S n) ((S.R n).dag (S.z n))

/-- Energies of the band off the exceptional set. -/
def goodE (n : ℕ) : Set ℝ := Ioo (bandU a b) (bandV a b) \ (excS S n : Set ℝ)

lemma goodE_meas (n : ℕ) : MeasurableSet (goodE S n) := measurableSet_Ioo.diff (excS S n).measurableSet

/-- State of horizon `n` after stage `j` (after the last stage if `j` is larger). -/
def runS (n : ℕ) (ω : (S.z n).Om) (j : ℕ) : ℝ → GlobalStageState (S.z n).H.L :=
  (runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) ω (min j (S.z n).H.m) (min_le_right _ _)).state

lemma runS_eq {n j : ℕ} (hj : j ≤ (S.z n).H.m) (ω : (S.z n).Om) :
    runS S n ω j = (runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) ω j hj).state := by
  unfold runS
  have : ∀ i (hi : i ≤ (S.z n).H.m), i = j →
      (runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) ω i hi).state =
        (runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) ω j hj).state := by
    rintro i hi rfl; rfl
  exact this _ _ (min_eq_left hj)

lemma runS_exact (n : ℕ) (ω : (S.z n).Om) (j : ℕ) : ExactMeas (runS S n ω j) (goodE S n) :=
  (run_exactMeas (S.extra n).viol (S.extra n).exact (S.z n) (dag0 S n) ((S.R n).dag (S.z n)) ω _ _).2

/-- **Legality** at every stage, off the exceptional energies. -/
lemma runS_legal {n j : ℕ} (hj : j ≤ (S.z n).H.m) (ω : (S.z n).Om) {E : ℝ} (hE : E ∈ goodE S n) :
    (runS S n ω j E).stage = j ∧ LegalStageBoundary (S.z n).P (S.z n).H (fullOmegaTrueSign ω) (runS S n ω j E) := by
  rw [runS_eq S hj]
  exact (runOf _ _ ω j hj).legal E hE.1 (excE_cuts (S.extra n).viol (S.z n) (dag0 S n) ((S.R n).dag (S.z n))
    (by exact_mod_cast hE.2) ω j hj)

lemma runS_t {n j : ℕ} (hj : j ≤ (S.z n).H.m) (ω : (S.z n).Om) {E : ℝ} (hE : E ∈ goodE S n) :
    (runS S n ω j E).t = (S.z n).H.clock j := by
  obtain ⟨h1, h2⟩ := runS_legal S hj ω hE
  rw [h2.t_eq, h1]

lemma run3_congr {k : Consts3 ha hab hb} {z : Hz k} {T T' : StoredData z.I} (e : T = T')
    (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (h5 : SecondNearRow z T) (L' : LocalRow z T') (h1' : SoundRow z T') (h2' : RetryRow z T') (h3' : FirstNearRow z T')
    (h4' : JoinRow z T') (h5' : SecondNearRow z T') (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)
    (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) :
    (run3 L h1 h2 h3 h4 h5 G ω n hn).toStageExecAcc = (run3 L' h1' h2' h3' h4' h5' G ω n hn).toStageExecAcc := by
  subst e; rfl

/-- The last state is the final state of the finished run, and the exceptional energies contain its cuts. -/
lemma runS_final (n : ℕ) (ω : (S.z n).Om) :
    repairedFinalState (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω = runS S n ω (S.z n).H.m ∧
      ∀ E ∈ goodE S n, E ∉ (repairedFinalCuts (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω : Set ℝ) := by
  have e : repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω (S.z n).H.m le_rfl =
      (runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) ω (S.z n).H.m le_rfl).toStageExecAcc :=
    (fin3_eq _ _ _ _ _ _ ((S.R n).dag (S.z n)) ((S.R n).hDag (S.z n)).mid ω _ le_rfl).trans
      (run3_congr ((S.unif n).T_eq (S.z n)) _ _ _ _ _ _ _ _ _ _ _ _ _ ω _ le_rfl)
  constructor
  · rw [runS_eq S le_rfl]
    exact congrArg (fun A : StageExecAcc (S.z n).P (S.z n).H (fullOmegaTrueSign ω) (S.z n).H.m => A.state) e
  · intro E hE h
    refine excE_cuts (S.extra n).viol (S.z n) (dag0 S n) ((S.R n).dag (S.z n)) (by exact_mod_cast hE.2) ω _ le_rfl ?_
    have h1 := congrArg (fun A : StageExecAcc (S.z n).P (S.z n).H (fullOmegaTrueSign ω) (S.z n).H.m => A.cuts) e
    have h2 : E ∈ (repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω (S.z n).H.m le_rfl).cuts := h
    rw [h1] at h2
    exact h2

/-- The states are those of the finished run (`Bdry.finSt`), and good energies are off its cuts, at every stage. -/
lemma runS_finSt {n j : ℕ} (hj : j ≤ (S.z n).H.m) (ω : (S.z n).Om) :
    (∀ E, finSt (S.R n) (S.z n) ω j hj E = runS S n ω j E) ∧ ∀ E ∈ goodE S n, E ∈ Ioo (S.z n).P.u (S.z n).P.v ∧
      E ∉ ((repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω j hj).cuts : Set ℝ) := by
  have e : repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω j hj =
      (runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) ω j hj).toStageExecAcc :=
    (fin3_eq _ _ _ _ _ _ ((S.R n).dag (S.z n)) ((S.R n).hDag (S.z n)).mid ω _ hj).trans
      (run3_congr ((S.unif n).T_eq (S.z n)) _ _ _ _ _ _ _ _ _ _ _ _ _ ω _ hj)
  constructor
  · intro E
    rw [runS_eq S hj]
    exact congrArg (fun A : StageExecAcc (S.z n).P (S.z n).H (fullOmegaTrueSign ω) j => A.state E) e
  · intro E hE
    refine ⟨hE.1, fun h => ?_⟩
    refine excE_cuts (S.extra n).viol (S.z n) (dag0 S n) ((S.R n).dag (S.z n)) (by exact_mod_cast hE.2) ω _ hj ?_
    have h1 := congrArg (fun A : StageExecAcc (S.z n).P (S.z n).H (fullOmegaTrueSign ω) j => A.cuts) e
    have h2 : E ∈ (repairedRun (S.z n).P (S.z n).H (S.z n).S0 ((S.R n).inp (S.z n)) ω j hj).cuts := h
    rw [h1] at h2
    exact h2

end States

end

end Anderson3D.BdryRun

namespace Anderson3D.BdryRun

open scoped BigOperators ENNReal Matrix
open Set Filter Topology MeasureTheory ProbabilityTheory
open Anderson3D Anderson3D.StageState Anderson3D.TraceBridge Anderson3D.VarStep Anderson3D.AugSweep Anderson3D.Operator
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.Dens.OmitTail Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Sched Anderson3D.GapC Anderson3D.GapCGlue Anderson3D.GapA.Exec Anderson3D.Buf0 Anderson3D.Bdry Anderson3D.Diffu
open AndersonTools

noncomputable section

/-- **Environment data** for runs on tori of sides `L n`: a compact space with an action of `ℤ³`, the environment seen from
each site, and the continuous marks. No property is contained. -/
structure EnvD (Ω : Type) (L : ℕ → ℕ) [∀ n, NeZero (L n)] where
  Env : Type
  [tE : TopologicalSpace Env]
  [cE : CompactSpace Env]
  [t2E : T2Space Env]
  [scE : SecondCountableTopology Env]
  [mE : MeasurableSpace Env]
  [bE : BorelSpace Env]
  [aE : AddAction Site3D Env]
  [cvE : ContinuousConstVAdd Site3D Env]
  X : ∀ n, Ω → ℝ → Torus3D (L n) → Env
  mD : ℕ → C(Env, ℝ)
  mA : ℕ → C(Env, ℝ)
  md : ℕ → C(Env, ℝ)
  mg : ℕ → Site3D → C(Env, ℂ)
  mW : ℕ → C(Env, ℂ)
  mV : ℕ → C(Env, ℝ)

attribute [instance] EnvD.tE EnvD.cE EnvD.t2E EnvD.scE EnvD.mE EnvD.bE EnvD.aE EnvD.cvE

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}
variable (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M)

/-- Sides of the horizons. -/
abbrev side (n : ℕ) : ℕ := (S.z n).H.L

/-- Final damping in units of the final clock, zero off the final active set and off the good energies. -/
def runW (n : ℕ) (ω : (S.z n).Om) (E : ℝ) (x : Torus3D (side S n)) : ℂ :=
  (goodE S n).indicator (fun E => if x ∈ (runS S n ω (S.z n).H.m E).activeSet then
    ((runS S n ω (S.z n).H.m E).site x).rExact else 0) E

/-- **The run along the sequence, from stage `j₀` on, as `RunData`.** -/
def theRun (j₀ : ℕ) (K : Coup S) (Y : EnvD K.Ω (side S)) (law : Kernel ℝ Y.Env) : RunData σ (bandU a b) (bandV a b) where
  Ω := K.Ω
  P := K.P
  L := side S
  sgn n ω := fullOmegaTrueSign (K.π n ω)
  M n := (S.z n).H.m - j₀
  t n j := (S.z n).H.clock (j₀ + j)
  τ j := σ ^ 2 * qs ^ (j₀ + j)
  st n j ω E := recOn (runS S n (K.π n ω) (j₀ + j)) (goodE S n) E
  W n ω E := runW S n (K.π n ω) E
  S n := {z | z.1 ∉ K.bad n ∧ z.2 ∈ goodE S n}
  Bad n := K.bad n
  U n r ω := K.cov n r ω
  Env := Y.Env
  X := Y.X
  law := law
  mD := Y.mD
  mA := Y.mA
  md := Y.md
  mg := Y.mg
  mW := Y.mW
  mV := Y.mV

variable {S} {j₀ : ℕ} {K : Coup S} {Y : EnvD K.Ω (side S)} {law : Kernel ℝ Y.Env}

lemma sig_pos (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) : 0 < σ := S.sigma 0 ▸ (S.z 0).hσ0

lemma run_T (hj : ∀ n, j₀ ≤ (S.z n).H.m) (n : ℕ) : (theRun S j₀ K Y law).T n = (S.z n).H.clock (S.z n).H.m := by
  change (S.z n).H.clock (j₀ + ((S.z n).H.m - j₀)) = _
  rw [Nat.add_sub_cancel' (hj n)]

lemma goodE_compl (n : ℕ) : (volume.restrict (Ioo (bandU a b) (bandV a b))) (goodE S n)ᶜ = 0 := by
  rw [Measure.restrict_apply (goodE_meas S n).compl]
  refine measure_mono_null (fun E hE => ?_) ((excS S n).finite_toSet.measure_zero volume)
  by_contra h
  exact hE.1 ⟨hE.2, h⟩

/-- **Basic properties of the run.** Only the measurability of the environment is an assumption. -/
theorem run_basic (hβ : β < 1) (hj : ∀ n, j₀ ≤ (S.z n).H.m)
    (hX : ∀ n x, Measurable fun z : K.Ω × ℝ => Y.X n z.1 z.2 x) : (theRun S j₀ K Y law).Basic where
  prob := K.prob
  sgn_meas n := K.meas_fun n fun w => fullOmegaTrueSign w
  sgn_law n := K.sgn_law n
  t_pos n j := (S.z n).H.clock_pos _
  q_bounds := by
    refine ⟨3 / 4, 1 - β, by norm_num, by linarith, fun n j => ?_⟩
    exact S.step_bounds n (j₀ + j)
  t_lim j := S.clock_lim hβ (j₀ + j)
  τ_pos j := S.clock_lim_pos (sig_pos S) (j₀ + j)
  M_lim := (tendsto_sub_atTop_nat j₀).comp S.m_lim
  T_lim := by
    rw [show (theRun S j₀ K Y law).T = fun n => (S.z n).H.clock (S.z n).H.m from funext (run_T hj)]
    exact S.T_lim
  L_big := by simp only [run_T hj]; exact S.side_big
  reach ε hε := by simp only [run_T hj]; exact S.reach ε hε
  S_meas n := ((K.bad_meas n).compl.preimage measurable_fst).inter ((goodE_meas S n).preimage measurable_snd)
  Bad_meas n := K.bad_meas n
  Bad_lim := K.bad_lim
  S_lim := by
    have h : ∀ n, (theRun S j₀ K Y law).Q ({z | z.1 ∉ (theRun S j₀ K Y law).Bad n} \ (theRun S j₀ K Y law).S n) = 0 := fun n => by
      refine measure_mono_null (t := univ ×ˢ (goodE S n)ᶜ) (fun z hz => ⟨mem_univ _, fun h => hz.2 ⟨hz.1, h⟩⟩) ?_
      have h1 : (K.P.prod (volume.restrict (Ioo (bandU a b) (bandV a b)))) ((univ : Set K.Ω) ×ˢ (goodE S n)ᶜ) = 0 := by
        rw [Measure.prod_prod, goodE_compl, mul_zero]
      exact h1
    simp only [h, ENNReal.zero_div]
    exact tendsto_const_nhds
  D_meas n j x := K.meas_prod n (α := Prop) (g := fun w E => x ∈ (recOn (runS S n w (j₀ + j)) (goodE S n) E).D)
    (fun w => measurableSet_setOfPred.1 ((runS_exact S n w _).recMeas.D x)) (MeasurableSet.of_discrete (s := {p : Prop | p}))
  a_meas n j x := K.meas_prod n (g := fun w E => (recOn (runS S n w (j₀ + j)) (goodE S n) E).a x) fun w => (runS_exact S n w _).recMeas.a x
  d_meas n j x := K.meas_prod n (g := fun w E => (recOn (runS S n w (j₀ + j)) (goodE S n) E).d x) fun w => (runS_exact S n w _).recMeas.d x
  g_meas n j x y := K.meas_prod n (g := fun w E => (recOn (runS S n w (j₀ + j)) (goodE S n) E).g x y) fun w => (runS_exact S n w _).recMeas.g x y
  W_meas n x := K.meas_prod n (g := fun w E => runW S n w E x) fun w => (runS_exact S n w _).r x
  X_meas := hX
  U_meas n r x := K.cov_meas n r x

/-! ### Records on retained pairs -/

lemma run_st {n j : ℕ} {z : K.Ω × ℝ} (hz : z ∈ (theRun S j₀ K Y law).S n) :
    (theRun S j₀ K Y law).st n j z.1 z.2 = recOf (runS S n (K.π n z.1) (j₀ + j) z.2) := recOn_of_mem hz.2

lemma le_m {n j : ℕ} (hj : ∀ n, j₀ ≤ (S.z n).H.m) (h : j ≤ (S.z n).H.m - j₀) : j₀ + j ≤ (S.z n).H.m := by
  have h2 := hj n
  omega

lemma run_leg {n j : ℕ} (hj : ∀ n, j₀ ≤ (S.z n).H.m) (h : j ≤ (theRun S j₀ K Y law).M n) {z : K.Ω × ℝ}
    (hz : z ∈ (theRun S j₀ K Y law).S n) :
    LegalStageBoundary (S.z n).P (S.z n).H (fullOmegaTrueSign (K.π n z.1)) (runS S n (K.π n z.1) (j₀ + j) z.2) ∧
      (runS S n (K.π n z.1) (j₀ + j) z.2).t = (theRun S j₀ K Y law).t n j :=
  ⟨(runS_legal S (le_m hj h) _ hz.2).2, runS_t S (le_m hj h) _ hz.2⟩

/-- The constants of the band are the same for all horizons. -/
lemma band_same (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) (n : ℕ) :
    (S.z n).P.c_A = (S.z 0).P.c_A ∧ (S.z n).P.C_A = (S.z 0).P.C_A ∧ (S.z n).P.c_r = (S.z 0).P.c_r ∧
    (S.z n).P.C_r = (S.z 0).P.C_r ∧ (S.z n).P.c_broad = (S.z 0).P.c_broad ∧ (S.z n).P.C_broad = (S.z 0).P.C_broad :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The active sets decrease. -/
lemma run_anti {n j : ℕ} (hj : j + 1 ≤ (S.z n).H.m) (ω : (S.z n).Om) {E : ℝ} (hE : E ∈ goodE S n) :
    (runS S n ω (j + 1) E).activeSet ⊆ (runS S n ω j E).activeSet := by
  obtain ⟨C, -, h⟩ := (S.extra n).viol.r8
  rw [runS_eq S hj, runS_eq S (Nat.le_of_succ_le hj)]
  exact (h (S.z n) _ _ _ _ _ _ _ _ ω j hj E hE.1 (excE_cuts (S.extra n).viol (S.z n) (dag0 S n) ((S.R n).dag (S.z n))
    (by exact_mod_cast hE.2) ω (j + 1) hj)).sub

end Run

end

end Anderson3D.BdryRun
