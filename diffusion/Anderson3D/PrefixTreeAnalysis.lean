import Anderson3D.PrefixTree
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Operations of the run which are continuous along the limit history

* Inverses: `isUnit_det_of_tendsto`, `tendsto_inv`, `TameOn.matrix_inv`.  If the matrices are invertible with
  bounded inverses along the sequence, the limit is invertible and the inverses converge.  The bound comes
  from a passed divisor test or from the legality of the run.
* Inverse roots of positive matrices: `tendsto_posSemidef_root`, `TameOn.root`.
* Smallest singular value `sMin` and its infimum `sMinOn` over an energy interval: continuous everywhere,
  also at singular matrices, and `le_sMin_iff`, `isUnit_of_sMin_pos`, `inv_le_of_le_sMin`.
* Acceptance of a trial with several steps: `trial_accept_stable`; retries are `StableOn.find?` on top of it.
* Oscillation on a cell, the property used for the level cuts: `oscOn_le_iff`, `continuousAt_oscOn`,
  `stableOn_osc`.
* Least index in an increasing family of scores: `StableOn.leastD_mono` (ridge point on a geometric grid).
* Greedy cuts on a mesh: `StableOn.gidx`.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open Filter Topology Set Matrix
open scoped ComplexOrder

variable {X S : Type*} {l : ℝ → Filter X} {l₀ : Filter X} {C : Set ℝ} {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Inverses -/

theorem continuousAt_matrix_inv {M : Matrix n n ℂ} (h : IsUnit M.det) :
    ContinuousAt (fun M : Matrix n n ℂ => M⁻¹) M := by
  have h1 : (fun M : Matrix n n ℂ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h1]
  exact ((Continuous.matrix_det continuous_id).continuousAt.inv₀ h.ne_zero).smul
    (Continuous.matrix_adjugate continuous_id).continuousAt

/-- **Invertibility passes to the limit** if the inverses are bounded entry by entry. -/
theorem isUnit_det_of_tendsto [NeBot l₀] {M : X → Matrix n n ℂ} {M₀ : Matrix n n ℂ}
    (hM : Tendsto M l₀ (𝓝 M₀)) (hu : ∀ᶠ x in l₀, IsUnit (M x).det) {K : ℝ}
    (hK : ∀ᶠ x in l₀, ∀ i j, ‖(M x)⁻¹ i j‖ ≤ K) : IsUnit M₀.det := by
  have hc : IsCompact {N : Matrix n n ℂ | ∀ i j, N i j ∈ Metric.closedBall (0 : ℂ) K} := by
    have := isCompact_univ_pi (X := fun _ : n => n → ℂ) fun _ : n =>
      isCompact_univ_pi (X := fun _ : n => ℂ) fun _ : n => isCompact_closedBall (0 : ℂ) K
    refine this.of_isClosed_subset ?_ fun N hN i _ j _ => hN i j
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      Metric.isClosed_closedBall.preimage (continuous_id.matrix_elem i j)
  obtain ⟨R, hR⟩ := (hc.image (Continuous.matrix_det continuous_id)).isBounded.exists_norm_le
  have hdet := ((Continuous.matrix_det continuous_id).tendsto M₀).comp hM
  have h1 : ∀ᶠ x in l₀, 1 ≤ R * ‖(M x).det‖ := by
    filter_upwards [hu, hK] with x h1 h2
    have h3 : ‖((M x)⁻¹).det‖ ≤ R := hR _ ⟨(M x)⁻¹, fun i j => by
      rw [mem_closedBall_zero_iff]; exact h2 i j, rfl⟩
    have h4 : ((M x)⁻¹).det * (M x).det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ h1, Matrix.det_one]
    calc (1 : ℝ) = ‖((M x)⁻¹).det‖ * ‖(M x).det‖ := by rw [← norm_mul, h4, norm_one]
      _ ≤ R * ‖(M x).det‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have h2 : 1 ≤ R * ‖M₀.det‖ := ge_of_tendsto (hdet.norm.const_mul R) h1
  refine isUnit_iff_ne_zero.2 fun h => ?_
  rw [h, norm_zero, mul_zero] at h2
  linarith

theorem tendsto_inv [NeBot l₀] {M : X → Matrix n n ℂ} {M₀ : Matrix n n ℂ}
    (hM : Tendsto M l₀ (𝓝 M₀)) (hu : ∀ᶠ x in l₀, IsUnit (M x).det) {K : ℝ}
    (hK : ∀ᶠ x in l₀, ∀ i j, ‖(M x)⁻¹ i j‖ ≤ K) : Tendsto (fun x => (M x)⁻¹) l₀ (𝓝 M₀⁻¹) :=
  (continuousAt_matrix_inv (isUnit_det_of_tendsto hM hu hK)).tendsto.comp hM

/-- Inverses in the run.  The bound may depend on `κ`. -/
theorem TameOn.matrix_inv [∀ κ, NeBot (l κ)] {M : ℝ → X → Matrix n n ℂ} (hM : TameOn l C M)
    (h : ∀ κ ∈ C, ∃ K : ℝ, ∀ᶠ x in l κ, IsUnit (M κ x).det ∧ ∀ i j, ‖(M κ x)⁻¹ i j‖ ≤ K) :
    TameOn l C fun κ x => (M κ x)⁻¹ :=
  hM.map fun κ hκ _ ht => let ⟨_, hK⟩ := h κ hκ
    continuousAt_matrix_inv (isUnit_det_of_tendsto ht (hK.mono fun _ h => h.1) (hK.mono fun _ h => h.2))

/-! ## Roots of positive matrices -/

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite matrix has one positive semidefinite root. -/
theorem posSemidef_root_unique {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : A * A = B * B) : A = B :=
  (CFC.mul_self_eq_mul_self_iff A B hA.nonneg hB.nonneg).1 h

omit [DecidableEq n] in
lemma isClosed_posSemidef : IsClosed {A : Matrix n n ℂ | A.PosSemidef} := by
  have h : {A : Matrix n n ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ v : n → ℂ, {A | 0 ≤ star v ⬝ᵥ (A *ᵥ v)} := by
    ext A
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact Matrix.posSemidef_iff_dotProduct_mulVec
  rw [h]
  refine (isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id).inter
    (isClosed_iInter fun v => ?_)
  exact isClosed_le continuous_const
    (Continuous.dotProduct continuous_const (Continuous.matrix_mulVec continuous_id continuous_const))

/-- **The positive root is continuous.**  `S x` is a positive root of `A x`, and `A x → S₀ S₀`. -/
theorem tendsto_posSemidef_root {A S' : X → Matrix n n ℂ} {S₀ : Matrix n n ℂ} (hS₀ : S₀.PosSemidef)
    (hA : Tendsto A l₀ (𝓝 (S₀ * S₀))) (hS : ∀ᶠ x in l₀, (S' x).PosSemidef ∧ S' x * S' x = A x) :
    Tendsto S' l₀ (𝓝 S₀) := by
  -- the roots are bounded
  have hent : ∀ i j, ∀ᶠ x in l₀, ‖S' x i j‖ ≤ ‖(S₀ * S₀) i i‖ + 2 := fun i j => by
    have h1 : Tendsto (fun x => A x i i) l₀ (𝓝 ((S₀ * S₀) i i)) :=
      ((continuous_id.matrix_elem i i).tendsto _).comp hA
    filter_upwards [h1.norm.eventually_lt_const (lt_add_one ‖(S₀ * S₀) i i‖), hS] with x h2 h3
    have h4 : A x i i = ((∑ k, ‖S' x i k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h3.2, Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      have : S' x k i = star (S' x i k) := by
        conv_lhs => rw [← h3.1.isHermitian.eq]
        rfl
      rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have h5 : ‖S' x i j‖ ^ 2 ≤ ∑ k, ‖S' x i k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖S' x i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have h6 : (0 : ℝ) ≤ ∑ k, ‖S' x i k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    rw [h4, Complex.norm_real, Real.norm_of_nonneg h6] at h2
    nlinarith [norm_nonneg (S' x i j), sq_nonneg (‖S' x i j‖ - 1)]
  set K : ℝ := ∑ i, (‖(S₀ * S₀) i i‖ + 2)
  have hc : IsCompact {N : Matrix n n ℂ | ∀ i j, N i j ∈ Metric.closedBall (0 : ℂ) K} := by
    have := isCompact_univ_pi (X := fun _ : n => n → ℂ) fun _ : n =>
      isCompact_univ_pi (X := fun _ : n => ℂ) fun _ : n => isCompact_closedBall (0 : ℂ) K
    refine this.of_isClosed_subset ?_ fun N hN i _ j _ => hN i j
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      Metric.isClosed_closedBall.preimage (continuous_id.matrix_elem i j)
  refine hc.tendsto_nhds_of_unique_mapClusterPt ?_ fun N _ hN => ?_
  · filter_upwards [eventually_all.2 fun i => eventually_all.2 (hent i)] with x hx i j
    rw [mem_closedBall_zero_iff]
    refine (hx i j).trans ?_
    exact Finset.single_le_sum (f := fun i => ‖(S₀ * S₀) i i‖ + 2) (fun i _ => by positivity)
      (Finset.mem_univ i)
  · obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.1 hN
    have h1 : N.PosSemidef := isClosed_posSemidef.mem_of_tendsto ht (hU (hS.mono fun x h => h.1))
    have h2 : Tendsto (fun x => S' x * S' x) U (𝓝 (N * N)) := by
      have : Continuous fun M : Matrix n n ℂ => M * M := continuous_id.matrix_mul continuous_id
      exact (this.tendsto N).comp ht
    have h3 : Tendsto (fun x => S' x * S' x) U (𝓝 (S₀ * S₀)) :=
      (hA.mono_left hU).congr' (hU (hS.mono fun x h => h.2.symm))
    exact posSemidef_root_unique h1 hS₀ (tendsto_nhds_unique h2 h3)

/-- Positive roots in the run: `R κ x` is the positive root of `A κ x`. -/
theorem TameOn.root [∀ κ, NeBot (l κ)] {A R : ℝ → X → Matrix n n ℂ} (hA : TameOn l C A)
    (hR : ∀ κ ∈ C, ∀ᶠ x in l κ, (R κ x).PosSemidef ∧ R κ x * R κ x = A κ x) : TameOn l C R := by
  classical
  obtain ⟨B, D, hB, hD, h⟩ := hA
  have hroot : ∀ κ ∈ C, ∀ Y, Tendsto (A κ) (l κ) (𝓝 Y) → ∃ S₀ : Matrix n n ℂ, S₀.PosSemidef ∧ S₀ * S₀ = Y :=
    fun κ hκ Y hY => by
      have h1 : Y.PosSemidef := isClosed_posSemidef.mem_of_tendsto hY <| (hR κ hκ).mono fun x hx => by
        have h2 := Matrix.posSemidef_conjTranspose_mul_self (R κ x)
        rwa [hx.1.isHermitian.eq, hx.2] at h2
      open scoped MatrixOrder Matrix.Norms.L2Operator in
      exact ⟨CFC.sqrt Y, (CFC.sqrt_nonneg Y).posSemidef, CFC.sqrt_mul_sqrt_self Y h1.nonneg⟩
  let r : Matrix n n ℂ → Matrix n n ℂ := fun Y =>
    if h : ∃ S₀ : Matrix n n ℂ, S₀.PosSemidef ∧ S₀ * S₀ = Y then h.choose else 0
  refine ⟨B, r '' D, hB, hD.image r, fun κ hκ hn => ?_⟩
  obtain ⟨Y, hYD, hY⟩ := h κ hκ hn
  have h1 := hroot κ hκ Y hY
  refine ⟨r Y, mem_image_of_mem r hYD, ?_⟩
  have h2 : (r Y).PosSemidef ∧ r Y * r Y = Y := by
    change (dite _ _ _ : Matrix n n ℂ).PosSemidef ∧ (dite _ _ _ : Matrix n n ℂ) * dite _ _ _ = Y
    rw [dite_eq_left h1]
    exact h1.choose_spec
  exact tendsto_posSemidef_root h2.1 (by rw [h2.2]; exact hY) (hR κ hκ)

/-! ## Smallest singular value -/

/-- `inf ‖M v‖` over unit vectors `v`. -/
noncomputable def sMin (M : Matrix n n ℂ) : ℝ :=
  sInf ((fun v : EuclideanSpace ℂ n => ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖) '' Metric.sphere 0 1)

omit [DecidableEq n] in
private lemma continuous_mulVec_norm :
    Continuous fun p : Matrix n n ℂ × EuclideanSpace ℂ n => ‖WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)‖ := by
  refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp ?_)
  exact Continuous.matrix_mulVec continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

omit [DecidableEq n] in
theorem continuous_sMin : Continuous (sMin : Matrix n n ℂ → ℝ) :=
  (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).continuous_sInf continuous_mulVec_norm

omit [DecidableEq n] in
theorem le_sMin_iff [Nonempty n] {M : Matrix n n ℂ} {c : ℝ} :
    c ≤ sMin M ↔ ∀ v : EuclideanSpace ℂ n, c * ‖v‖ ≤ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty := by
    have : Nontrivial (EuclideanSpace ℂ n) := inferInstance
    exact NormedSpace.sphere_nonempty.2 zero_le_one
  constructor
  · intro h v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hbdd : BddBelow ((fun v : EuclideanSpace ℂ n => ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖) ''
          Metric.sphere 0 1) := ⟨0, by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg _⟩
      have h1 := h.trans (csInf_le hbdd ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ hv'.ne'], rfl⟩)
      dsimp only at h1
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, Complex.norm_real, norm_inv,
        norm_norm, ← div_eq_inv_mul, le_div_iff₀ hv'] at h1
      exact h1
  · intro h
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    have := h v
    rwa [mem_sphere_zero_iff_norm.1 hv, mul_one] at this

/-- The test "invertible and `‖M⁻¹‖ ≤ 1/c`" is the test `c ≤ sMin M`. -/
theorem isUnit_of_sMin_pos [Nonempty n] {M : Matrix n n ℂ} (h : 0 < sMin M) : IsUnit M.det := by
  by_contra hd
  rw [isUnit_iff_ne_zero, not_not] at hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have h1 := le_sMin_iff.1 (le_refl (sMin M)) (WithLp.toLp 2 v)
  change sMin M * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (M *ᵥ v)‖ at h1
  rw [hv, WithLp.toLp_zero, norm_zero] at h1
  have h2 : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.2 fun h => hv0 (by
    have := congrArg WithLp.ofLp h; simpa using this)
  nlinarith

theorem inv_le_of_le_sMin [Nonempty n] {M : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (h : c ≤ sMin M)
    (v : EuclideanSpace ℂ n) : ‖WithLp.toLp 2 (M⁻¹ *ᵥ v.ofLp)‖ ≤ c⁻¹ * ‖v‖ := by
  have h1 := le_sMin_iff.1 h (WithLp.toLp 2 (M⁻¹ *ᵥ v.ofLp))
  dsimp only at h1
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_of_sMin_pos (hc.trans_le h)),
    Matrix.one_mulVec] at h1
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact h1

/-- Smallest singular value of `M - E` over an energy interval. -/
noncomputable def sMinOn (a b : ℝ) (M : Matrix n n ℂ) : ℝ :=
  sInf ((fun E : ℝ => sMin (M - (E : ℂ) • (1 : Matrix n n ℂ))) '' Icc a b)

/-- Continuous in the matrix, for a fixed interval.  The intervals of the run are dyadic. -/
theorem continuous_sMinOn (a b : ℝ) : Continuous (sMinOn a b : Matrix n n ℂ → ℝ) := by
  refine (isCompact_Icc (a := a) (b := b)).continuous_sInf (f := fun (M : Matrix n n ℂ) (E : ℝ) => sMin (M - (E : ℂ) • (1 : Matrix n n ℂ)))
    (continuous_sMin.comp ?_)
  exact continuous_fst.sub ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)

theorem le_sMinOn_iff {a b : ℝ} (hab : a ≤ b) {M : Matrix n n ℂ} {c : ℝ} :
    c ≤ sMinOn a b M ↔ ∀ E ∈ Icc a b, c ≤ sMin (M - (E : ℂ) • (1 : Matrix n n ℂ)) := by
  have hc : Continuous fun E : ℝ => sMin (M - (E : ℂ) • (1 : Matrix n n ℂ)) :=
    continuous_sMin.comp (continuous_const.sub (Complex.continuous_ofReal.smul continuous_const))
  constructor
  · exact fun h E hE => h.trans (csInf_le (isCompact_Icc.image hc).bddBelow (mem_image_of_mem _ hE))
  · intro h
    refine le_csInf ((nonempty_Icc.2 hab).image _) ?_
    rintro _ ⟨E, hE, rfl⟩
    exact h E hE

/-! ## Acceptance of a trial -/

open Classical in
/-- **Acceptance test of a trial of `n` steps.**  At step `k` the divisor `Dv k` must be invertible with inverse
at most `κ / d` (`d ≤ κ sMin (Dv k)`), and the records `r k i` are compared with `c i / κ`.  The divisor of
step `k` has to be tame only for those `κ` for which all steps before `k` pass, and the records of step `k`
only if its divisor passes as well: they may blow up at a singular divisor.  Then the answer is stable. -/
theorem trial_accept_stable [∀ κ, NeBot (l κ)] {ι : Type*} [Finite ι] {ν : ℕ → Type*} [∀ k, Fintype (ν k)]
    {r : ℕ → ι → ℝ → X → ℝ} {c : ι → X → ℝ} {c₀ : ι → ℝ} {Dv : ∀ k, ℝ → X → Matrix (ν k) (ν k) ℂ}
    {d : X → ℝ} {d₀ : ℝ} (n : ℕ) (hc : ∀ i, ∀ κ ∈ C, Tendsto (c i) (l κ) (𝓝 (c₀ i))) (hc0 : ∀ i, c₀ i ≠ 0)
    (hd : ∀ κ ∈ C, Tendsto d (l κ) (𝓝 d₀)) (hd0 : d₀ ≠ 0)
    (hD : ∀ k < n, TameOn l {κ ∈ C | ∀ᶠ x in l κ, ∀ j < k,
      d x ≤ κ * sMin (Dv j κ x) ∧ ∀ i, κ * r j i κ x ≤ c i x} (Dv k))
    (hr : ∀ k < n, ∀ i, TameOn l {κ ∈ C | ∀ᶠ x in l κ, (∀ j < k,
      d x ≤ κ * sMin (Dv j κ x) ∧ ∀ i, κ * r j i κ x ≤ c i x) ∧ d x ≤ κ * sMin (Dv k κ x)} (r k i)) :
    StableOn l C fun κ x => decide (∀ k < n, d x ≤ κ * sMin (Dv k κ x) ∧ ∀ i, κ * r k i κ x ≤ c i x) := by
  refine (StableOn.allBelow (p := fun k κ x =>
    decide (d x ≤ κ * sMin (Dv k κ x) ∧ ∀ i, κ * r k i κ x ≤ c i x)) n fun k hk => ?_).congr
      fun κ _ => Eventually.of_forall fun x => by simp only [decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  set C' := {κ ∈ C | ∀ᶠ x in l κ, ∀ j < k, d x ≤ κ * sMin (Dv j κ x) ∧ ∀ i, κ * r j i κ x ≤ c i x}
  have h4 : StableOn l C' fun κ x => decide (d x ≤ κ * sMin (Dv k κ x)) :=
    stableOn_le (TameOn.of_tendsto fun κ hκ => hd κ hκ.1) ((hD k hk).map_continuous continuous_sMin)
      fun κ hκ h' => hd0 (tendsto_nhds_unique (hd κ hκ.1) h'.1)
  refine (StableOn.bind (G := fun b κ x => b && decide (∀ i, decide (κ * r k i κ x ≤ c i x) = true)) h4
    fun b => ?_).congr fun κ _ => Eventually.of_forall fun x => by
      simp only [decide_eq_true_eq, Bool.decide_and]
  cases b
  · exact (stableOn_const false).congr fun κ _ => Eventually.of_forall fun x => by simp
  · refine (StableOn.forall fun i => stableOn_ge (TameOn.of_tendsto fun κ hκ => hc i κ hκ.1.1)
      ((hr k hk i).mono fun κ hκ => ⟨hκ.1.1, ?_⟩)
      fun κ hκ h' => hc0 i (tendsto_nhds_unique (hc i κ hκ.1.1) h'.1)).congr
        fun κ _ => Eventually.of_forall fun x => by simp
    have h5 : ∀ᶠ x in l κ, ∀ j < k, d x ≤ κ * sMin (Dv j κ x) ∧ ∀ i, κ * r j i κ x ≤ c i x := hκ.1.2
    have h6 : ∀ᶠ x in l κ, decide (d x ≤ κ * sMin (Dv k κ x)) = true := hκ.2
    filter_upwards [h5, h6] with x h7 h8
    exact ⟨h7, of_decide_eq_true h8⟩

/-! ## First grid point at which a score reaches the threshold -/

open Classical in
/-- **Ridge point.**  The scores `v k` rise with `k` to `w` (the score at the end of the path) and the
threshold is `u / κ`.  Then the least `k` with `u ≤ κ v k`, or the fact that there is none, is stable:
only the values `v k`, `w` in the limit must not be tied, and these are countably many conditions on `κ`. -/
theorem StableOn.leastD_mono {u : ℝ → X → ℝ} {v : ℕ → ℝ → X → ℝ} {w : ℝ → X → ℝ} (hC : C ⊆ Ioi 0)
    (hu : TameOn l C u) (hv : ∀ k, TameOn l C (v k)) (hw : TameOn l C w)
    (h0 : ∀ κ ∈ C, ¬ Tendsto (u κ) (l κ) (𝓝 0)) (hle : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ k, v k κ x ≤ w κ x)
    (hlim : ∀ κ ∈ C, ∀ (a : ℕ → ℝ) (b : ℝ), (∀ k, Tendsto (v k κ) (l κ) (𝓝 (a k))) → Tendsto (w κ) (l κ) (𝓝 b) →
      Tendsto a atTop (𝓝 b)) :
    StableOn l C fun κ x => (decide (∃ k, u κ x ≤ κ * v k κ x),
      PrefixTree.leastD fun k => decide (u κ x ≤ κ * v k κ x)) := by
  have h1 : ∀ k, StableOn l C fun κ x => decide (u κ x ≤ κ * v k κ x) := fun k =>
    stableOn_le hu (hv k) fun κ hκ h => h0 κ hκ h.1
  have h2 : StableOn l C fun κ x => decide (u κ x ≤ κ * w κ x) := stableOn_le hu hw fun κ hκ h => h0 κ hκ h.1
  obtain ⟨B, D, hB, hD, hu'⟩ := hu
  obtain ⟨B', D', hB', hD', hw'⟩ := hw
  choose Bv Dv hBv hDv hv' using hv
  choose B1 hB1 h1' using h1
  refine ⟨((B ∪ B') ∪ ((⋃ k, Bv k) ∪ ⋃ k, B1 k)) ∪
    {κ : ℝ | ∃ a ∈ D, ∃ b ∈ D', ¬ (a = 0 ∧ b = 0) ∧ a = κ * b},
    ((hB.union hB').union ((countable_iUnion hBv).union (countable_iUnion hB1))).union
      (countable_ties hD hD'), fun κ hκ hn => ?_⟩
  obtain ⟨a, haD, ha⟩ := hu' κ hκ fun h => hn (Or.inl (Or.inl (Or.inl h)))
  obtain ⟨b, hbD, hb⟩ := hw' κ hκ fun h => hn (Or.inl (Or.inl (Or.inr h)))
  choose y _ hy using fun k => hv' k κ hκ fun h => hn (Or.inl (Or.inr (Or.inl (mem_iUnion.2 ⟨k, h⟩))))
  choose s hs using fun k => h1' k κ hκ fun h => hn (Or.inl (Or.inr (Or.inr (mem_iUnion.2 ⟨k, h⟩))))
  have ha0 : a ≠ 0 := fun h => h0 κ hκ (h ▸ ha)
  have hab : a ≠ κ * b := fun h => hn (Or.inr ⟨a, haD, b, hbD, fun h' => ha0 h'.1, h⟩)
  have hκ0 : 0 < κ := hC hκ
  rcases lt_or_gt_of_ne hab with h | h
  · -- the threshold is reached at some grid point
    have hy' := (hlim κ hκ y b hy hb).const_mul κ
    obtain ⟨k, hk⟩ := (hy'.eventually_const_lt h).exists
    have h3 : ∀ᶠ x in l κ, u κ x ≤ κ * v k κ x :=
      (ha.eventually_lt ((hy k).const_mul κ) hk).mono fun _ hx => hx.le
    rcases (l κ).eq_or_neBot with hl | hl
    · exact ⟨(true, 0), by rw [hl]; exact eventually_bot⟩
    have h4 : s k = true := by
      obtain ⟨x, hx, hx'⟩ := (h3.and (hs k)).exists
      rw [← hx']; exact decide_eq_true hx
    obtain ⟨m, -, -, hm⟩ := PrefixLemma.find_eventually (fun x k => decide (u κ x ≤ κ * v k κ x) = true)
      (fun k => s k = true) ⟨k, h4⟩ fun k => (hs k).mono fun x hx => by rw [← hx]
    refine ⟨(true, m), ?_⟩
    filter_upwards [hm] with x hx
    have hex : ∃ k, decide (u κ x ≤ κ * v k κ x) = true := ⟨m, hx.1⟩
    refine Prod.ext (decide_eq_true ⟨m, of_decide_eq_true hx.1⟩) ?_
    exact (dite_eq_left hex).trans ((Nat.find_eq_iff hex).2 ⟨hx.1, fun j hj => hx.2 j hj⟩)
  · -- it is reached nowhere, also near the limit, because the scores stay below `w`
    refine ⟨(false, 0), ?_⟩
    filter_upwards [(hb.const_mul κ).eventually_lt ha h, hle κ hκ] with x h3 h4
    have h5 : ¬ ∃ k, u κ x ≤ κ * v k κ x := fun ⟨k, hk⟩ =>
      absurd (hk.trans (mul_le_mul_of_nonneg_left (h4 k) hκ0.le)) (not_le.2 h3)
    refine Prod.ext (decide_eq_false h5) (dite_eq_right fun h => h5 ?_)
    obtain ⟨k, hk⟩ := h
    exact ⟨k, of_decide_eq_true hk⟩

/-! ## Greedy cuts -/

open PrefixLemma in
lemma gidx_congr {P P' : ℝ → ℝ → Prop} {x : ℕ → ℝ} {m : ℕ}
    (h : ∀ i < m, ∀ j ≤ m, (P (x i) (x j) ↔ P' (x i) (x j))) (k : ℕ) : gidx P x m k = gidx P' x m k := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    change gstep P x m (gidx P x m k) = gstep P' x m (gidx P' x m k)
    rw [ih]
    unfold gstep
    split_ifs with hi
    · have h1 : ∀ N ≤ m, Nat.findGreatest (fun j => gidx P' x m k < j ∧ P (x (gidx P' x m k)) (x j)) N =
          Nat.findGreatest (fun j => gidx P' x m k < j ∧ P' (x (gidx P' x m k)) (x j)) N := fun N => by
        induction N with
        | zero => intro _; simp
        | succ N ihN =>
          intro hN
          rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ihN (Nat.le_of_succ_le hN)]
          have := h _ hi _ hN
          by_cases hp : P (x (gidx P' x m k)) (x (N + 1)) <;> simp_all
      exact h1 m le_rfl
    · rfl

/-- **Greedy cuts are stable** on a fixed mesh, if the property is stable on the finitely many intervals of
the mesh.  The depth of the mesh is found with `StableOn.leastD` and passed on with `StableOn.bind`. -/
theorem StableOn.gidx {P : ℝ → X → ℝ → ℝ → Prop} [∀ κ x a b, Decidable (P κ x a b)] {mesh : ℕ → ℝ} {m : ℕ}
    (h : ∀ i < m, ∀ j ≤ m, StableOn l C fun κ x => decide (P κ x (mesh i) (mesh j))) :
    StableOn l C fun κ x k => PrefixLemma.gidx (P κ x) mesh m k := by
  have h1 : StableOn l C fun κ x (p : Fin m × Fin (m + 1)) => decide (P κ x (mesh p.1) (mesh p.2)) :=
    StableOn.pi fun p => h _ p.1.2 _ (Nat.lt_succ_iff.1 p.2.2)
  obtain ⟨B, hB, h1⟩ := h1
  refine ⟨B, hB, fun κ hκ hn => ?_⟩
  obtain ⟨T, hT⟩ := h1 κ hκ hn
  rcases (l κ).eq_or_neBot with hl | hl
  · exact ⟨fun _ => 0, by rw [hl]; exact eventually_bot⟩
  obtain ⟨x₀, hx₀⟩ := hT.exists
  refine ⟨fun k => PrefixLemma.gidx (P κ x₀) mesh m k, ?_⟩
  filter_upwards [hT] with x hx
  funext k
  refine gidx_congr (fun i hi j hj => ?_) k
  have := congrFun (hx.trans hx₀.symm) (⟨i, hi⟩, ⟨j, Nat.lt_succ_iff.2 hj⟩)
  exact decide_eq_decide.1 this

/-! ## Oscillation on a cell -/

/-- Oscillation of `f` on `[a, b]`. -/
noncomputable def oscOn (a b : ℝ) (f : ℝ → ℝ) : ℝ := sSup ((fun p : ℝ × ℝ => f p.1 - f p.2) '' (Icc a b ×ˢ Icc a b))

lemma bddAbove_osc {a b K : ℝ} {f : ℝ → ℝ} (hf : ∀ E ∈ Icc a b, |f E| ≤ K) :
    BddAbove ((fun p : ℝ × ℝ => f p.1 - f p.2) '' (Icc a b ×ˢ Icc a b)) := by
  refine ⟨2 * K, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 := abs_le.1 (hf _ hp.1)
  have h2 := abs_le.1 (hf _ hp.2)
  change f p.1 - f p.2 ≤ _
  linarith [h1.2, h2.1]

/-- The test on the oscillation is the test on all pairs of energies. -/
theorem oscOn_le_iff {a b K c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ∀ E ∈ Icc a b, |f E| ≤ K) :
    oscOn a b f ≤ c ↔ ∀ E ∈ Icc a b, ∀ e ∈ Icc a b, |f E - f e| ≤ c := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  constructor
  · intro h E hE e he
    have h1 : ∀ p ∈ Icc a b ×ˢ Icc a b, f p.1 - f p.2 ≤ c := fun p hp =>
      (le_csSup (bddAbove_osc hf) ⟨p, hp, rfl⟩).trans h
    exact abs_le.2 ⟨by linarith [h1 (e, E) ⟨he, hE⟩], h1 (E, e) ⟨hE, he⟩⟩
  · intro h
    refine csSup_le ⟨_, (a, a), ⟨ha, ha⟩, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (abs_le.1 (h _ hp.1 _ hp.2)).2

/-- **The oscillation on a compact interval is continuous** at a parameter `y₀` at which the function is jointly
continuous at every energy of the interval. -/
theorem continuousAt_oscOn {Y : Type*} [TopologicalSpace Y] {F : Y → ℝ → ℝ} {y₀ : Y} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ E ∈ Icc a b, ContinuousAt (fun p : Y × ℝ => F p.1 p.2) (y₀, E)) :
    ContinuousAt (fun y => oscOn a b (F y)) y₀ := by
  have hc : ContinuousOn (F y₀) (Icc a b) := fun E hE =>
    (ContinuousAt.comp (f := fun E : ℝ => (y₀, E)) (hF E hE) (by fun_prop)).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  simp only [Real.norm_eq_abs] at hK
  have key : ∀ ε > 0, ∀ᶠ y in 𝓝 y₀, ∀ E ∈ Icc a b, |F y E - F y₀ E| < ε := fun ε hε => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun E hE => ?_
    have h1 : ContinuousAt (fun p : Y × ℝ => F y₀ p.2) (y₀, E) := by
      have h2 : ContinuousAt (fun p : Y × ℝ => (y₀, p.2)) (y₀, E) := by fun_prop
      exact Tendsto.comp (g := fun p : Y × ℝ => F p.1 p.2) (hF E hE) h2
    have h3 := ((hF E hE).sub h1).abs
    refine h3.eventually_lt continuousAt_const ?_
    simpa using hε
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [key (ε / 3) (by positivity)] with y hy
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hK' : ∀ E ∈ Icc a b, |F y E| ≤ K + ε / 3 := fun E hE => by
    have h1 := abs_sub_abs_le_abs_sub (F y E) (F y₀ E)
    linarith [hK E hE, (hy E hE).le]
  have h1 : oscOn a b (F y) ≤ oscOn a b (F y₀) + 2 * (ε / 3) := by
    refine csSup_le ⟨_, (a, a), ⟨ha, ha⟩, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have h2 : F y₀ p.1 - F y₀ p.2 ≤ oscOn a b (F y₀) := le_csSup (bddAbove_osc hK) ⟨p, hp, rfl⟩
    have h3 := abs_lt.1 (hy _ hp.1)
    have h4 := abs_lt.1 (hy _ hp.2)
    change F y p.1 - F y p.2 ≤ _
    linarith [h3.2, h4.1]
  have h2 : oscOn a b (F y₀) ≤ oscOn a b (F y) + 2 * (ε / 3) := by
    refine csSup_le ⟨_, (a, a), ⟨ha, ha⟩, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have h2 : F y p.1 - F y p.2 ≤ oscOn a b (F y) := le_csSup (bddAbove_osc hK') ⟨p, hp, rfl⟩
    have h3 := abs_lt.1 (hy _ hp.1)
    have h4 := abs_lt.1 (hy _ hp.2)
    change F y₀ p.1 - F y₀ p.2 ≤ _
    linarith [h3.1, h4.2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The cell property of the greedy cuts is stable.**  On `[a, b]` the real and the imaginary part of an
entry of `(M - E)⁻¹` vary by at most `κ δ`.  No bound on the inverse near the limit is needed, only that the
limit matrix is invertible at every energy of the interval. -/
theorem stableOn_osc {M : ℝ → X → Matrix n n ℂ} (hM : TameOn l C M) {δ : X → ℝ} {δ₀ : ℝ}
    (hδ : ∀ κ ∈ C, Tendsto δ (l κ) (𝓝 δ₀)) (hδ0 : δ₀ ≠ 0) [∀ κ, NeBot (l κ)] {a b : ℝ} (hab : a ≤ b)
    (hU : ∀ κ ∈ C, ∀ M₀, Tendsto (M κ) (l κ) (𝓝 M₀) → ∀ E ∈ Icc a b, IsUnit (M₀ - (E : ℂ) • 1).det) (i j : n) :
    (StableOn l C fun κ x => decide (oscOn a b (fun E => ((M κ x - (E : ℂ) • 1)⁻¹ i j).re) ≤ κ * δ x)) ∧
    StableOn l C fun κ x => decide (oscOn a b (fun E => ((M κ x - (E : ℂ) • 1)⁻¹ i j).im) ≤ κ * δ x) := by
  have hinv : ∀ (M₀ : Matrix n n ℂ) (E : ℝ), IsUnit (M₀ - (E : ℂ) • 1).det →
      ContinuousAt (fun p : Matrix n n ℂ × ℝ => (p.1 - (p.2 : ℂ) • (1 : Matrix n n ℂ))⁻¹ i j) (M₀, E) := by
    intro M₀ E h
    have h1 : ContinuousAt (fun p : Matrix n n ℂ × ℝ => p.1 - (p.2 : ℂ) • (1 : Matrix n n ℂ)) (M₀, E) :=
      (continuous_fst.sub ((Complex.continuous_ofReal.comp continuous_snd).smul
        continuous_const)).continuousAt
    have h2 := Tendsto.comp (g := fun M : Matrix n n ℂ => M⁻¹) (continuousAt_matrix_inv h) h1
    exact ((continuous_apply_apply i j).tendsto _).comp h2
  refine ⟨stableOn_le (hM.map (g := fun M => oscOn a b fun E => ((M - (E : ℂ) • 1)⁻¹ i j).re)
      fun κ hκ M₀ h₀ => ?_) (.of_tendsto hδ) ?_,
    stableOn_le (hM.map (g := fun M => oscOn a b fun E => ((M - (E : ℂ) • 1)⁻¹ i j).im)
      fun κ hκ M₀ h₀ => ?_) (.of_tendsto hδ) ?_⟩
  · exact continuousAt_oscOn (F := fun (M : Matrix n n ℂ) (E : ℝ) => ((M - (E : ℂ) • 1)⁻¹ i j).re) hab fun E hE =>
      (Complex.continuous_re.tendsto _).comp (hinv M₀ E (hU κ hκ M₀ h₀ E hE))
  · exact fun κ hκ h => hδ0 (tendsto_nhds_unique (hδ κ hκ) h.2)
  · exact continuousAt_oscOn (F := fun (M : Matrix n n ℂ) (E : ℝ) => ((M - (E : ℂ) • 1)⁻¹ i j).im) hab fun E hE =>
      (Complex.continuous_im.tendsto _).comp (hinv M₀ E (hU κ hκ M₀ h₀ E hE))
  · exact fun κ hκ h => hδ0 (tendsto_nhds_unique (hδ κ hκ) h.2)

end Anderson3D.PrefixTree
