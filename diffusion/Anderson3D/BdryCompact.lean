import Anderson3D.BdryWeak
import Anderson3D.BdryMeas

/-!
# Compactness of the class of functions with few cells, and passage from events to almost sure statements

* `CellUpTo f u v A κ M N j₀ m` : the cell approximation of `BdryCells`, for the scales `j₀ ≤ j < m` only.
* **`cell_compact`** : a bounded sequence `f i` with the approximation up to scale `i` has a subsequence which converges, tested against functions, to a function with the approximation at all scales.
* **`class_of_events`** : let `F ω` be functions of class `HalfPlane` on a finite measure space. Suppose that for every finite set of test functions and every error, at all late scales `m`, outside a set of measure at most `ε + δ` the pairings of `F ω` at the height `t m` are within `δ` of the pairings of some function with the approximation up to `m`. Then outside a set of measure at most `ε`, `F ω` has a weak boundary value with the approximation at all scales. No relation between different `m` is assumed, and no measurability.
-/

namespace Anderson3D.Bdry

open Set Filter Topology MeasureTheory

noncomputable section

/-- The cell approximation at the scales `j₀ ≤ j < m`. -/
def CellUpTo (f : ℝ → ℂ) (u v A κ M : ℝ) (N j₀ m : ℕ) : Prop :=
  ∀ j : ℕ, j₀ ≤ j → j < m → ∃ (S : Finset ℝ) (g : ℝ → ℂ), (S.card : ℝ) ≤ M * Real.exp (A * (1 + (j : ℝ)) ^ 3) ∧
    CellPoly S N M g ∧ ∀ᵐ E : ℝ, E ∈ Ioo u v → ‖f E - g E‖ ≤ M * Real.exp (-(κ * j))

/-- Bounded measurable functions on `(u, v)`. -/
structure BddOn (f : ℝ → ℂ) (u v M : ℝ) : Prop where
  meas : AEStronglyMeasurable f (volume.restrict (Ioo u v))
  bound : ∀ᵐ E : ℝ, E ∈ Ioo u v → ‖f E‖ ≤ M

variable {u v A κ M : ℝ} {N j₀ : ℕ}

lemma CellPoly.aesm {S : Finset ℝ} {K : ℝ} {g : ℝ → ℂ} (hK : 0 ≤ K) (h : CellPoly S N K g) (huv : u ≤ v) :
    AEStronglyMeasurable g (volume.restrict (Ioo u v)) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  set R : ℝ := max |u| |v| with hR
  have hRu : -R ≤ u := by have := neg_abs_le u; have := le_max_left |u| |v|; linarith
  have hRv : v ≤ R := (le_abs_self v).trans (le_max_right _ _)
  have key : ∀ n : ℕ, IntervalIntegrable (fun E : ℝ => c n E * (E : ℂ) ^ n) volume u v := fun n =>
    (cell_int (R := R) (B := R ^ n * (2 * R)) (h := fun E : ℝ => (E : ℂ) ^ n) (by fun_prop) (fun a b ha hab hb => by
      have hR0 : 0 ≤ R := (abs_nonneg u).trans (le_max_left _ _)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R ^ n) fun E hE => ?_).trans ?_
      · rw [uIoc_of_le hab] at hE
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨ha.trans hE.1.le, hE.2.trans hb⟩) n
      · rw [abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hK S (c n) (h1 n) (h2 n) u v hRu huv hRv).1
  have h4 : AEStronglyMeasurable (fun E : ℝ => ∑ n ∈ Finset.range N, c n E * (E : ℂ) ^ n) (volume.restrict (Ioo u v)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le huv).1 (key n)).aestronglyMeasurable
  exact h4.congr (Eventually.of_forall fun E => (h3 E).symm)

/-- Every cell contains a rational number which is not a cut. -/
lemma exists_rat_cell (S : Finset ℝ) (E : ℝ) : ∃ q : ℚ, (q : ℝ) ∉ S ∧ SameCell S E q := by
  obtain ⟨r, hr, -, h2⟩ := exists_gap S E
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show E - r < E by linarith)
  refine ⟨q, fun hq => ?_, fun p hp => ?_⟩
  · rcases h2 _ hq with h | h <;> linarith
  · rcases h2 p hp with h | h
    · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- A choice of such a number which depends on the cell only. -/
def cellRep (S : Finset ℝ) (E : ℝ) : ℚ :=
  @Classical.epsilon ℚ ⟨0⟩ fun q : ℚ => (q : ℝ) ∉ S ∧ SameCell S E q

lemma cellRep_spec (S : Finset ℝ) (E : ℝ) : (cellRep S E : ℝ) ∉ S ∧ SameCell S E (cellRep S E) :=
  Classical.epsilon_spec (exists_rat_cell S E)

lemma cellRep_congr {S : Finset ℝ} {E E' : ℝ} (h : SameCell S E E') : cellRep S E = cellRep S E' := by
  unfold cellRep
  congr 1
  funext q
  exact propext (and_congr_right fun _ => forall₂_congr fun p hp => by rw [h p hp])

set_option maxHeartbeats 1600000 in
/-- **Compactness.** -/
theorem cell_compact (huv : u < v) (hA : 0 < A) (hκ : 0 < κ) (hM : 0 ≤ M) {f : ℕ → ℝ → ℂ}
    (hf : ∀ i, BddOn (f i) u v M) (hc : ∀ i, CellUpTo (f i) u v A κ M N j₀ i) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ f' : ℝ → ℂ, BddOn f' u v M ∧ CellApprox f' u v A κ (M + 2) N j₀ ∧
      ∀ φ : ℝ → ℝ, IsTest φ → tsupport φ ⊆ Ioo u v →
        Tendsto (fun i => ∫ E : ℝ, (φ E : ℂ) * f (θ i) E) atTop (𝓝 (∫ E : ℝ, (φ E : ℂ) * f' E)) := by
  classical
  -- the approximants, with dummy values outside the range of scales
  have hex : ∀ i j : ℕ, ∃ (S : Finset ℝ) (c : ℕ → ℝ → ℂ), (S.card : ℝ) ≤ M * Real.exp (A * (1 + (j : ℝ)) ^ 3) ∧
      (∀ n E E', SameCell S E E' → c n E = c n E') ∧ (∀ n E, ‖c n E‖ ≤ M) ∧
      (j₀ ≤ j → j < i → ∀ᵐ E : ℝ, E ∈ Ioo u v →
        ‖f i E - ∑ n ∈ Finset.range N, c n E * (E : ℂ) ^ n‖ ≤ M * Real.exp (-(κ * j))) := fun i j => by
    by_cases h : j₀ ≤ j ∧ j < i
    · obtain ⟨S, g, h1, ⟨c, h2, h3, h4⟩, h5⟩ := hc i j h.1 h.2
      refine ⟨S, c, h1, h2, h3, fun _ _ => ?_⟩
      filter_upwards [h5] with E hE hEI
      rw [← h4 E]; exact hE hEI
    · exact ⟨∅, fun _ _ => 0, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, fun _ _ _ _ => rfl,
        fun _ _ => by rw [norm_zero]; exact hM, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose S c k1 k2 k3 k4 using hex
  -- positions of the cuts in `[u, v]`
  let l : ℕ → ℕ → List ℝ := fun i j => ((S i j).filter fun p => p ∈ Icc u v).toList
  let s : ℕ → ℕ × ℕ → ℝ := fun i a => (l i a.1).getD a.2 u
  let w : ℕ → ℕ × ℕ × ℚ → ℂ := fun i a => c i a.1 a.2.1 a.2.2
  have hs : ∀ i, s i ∈ Set.pi univ fun _ : ℕ × ℕ => Icc u v := fun i a _ => by
    by_cases h : a.2 < (l i a.1).length
    · have h1 : s i a = (l i a.1)[a.2] := List.getD_eq_getElem _ _ h
      have h2 := List.getElem_mem h
      rw [← h1] at h2
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 h2)).2
    · have h1 : s i a = u := List.getD_eq_default _ _ (not_lt.1 h)
      rw [h1]; exact left_mem_Icc.2 huv.le
  have hw : ∀ i, w i ∈ Set.pi univ fun _ : ℕ × ℕ × ℚ => Metric.closedBall (0 : ℂ) M := fun i a _ => by
    rw [mem_closedBall_zero_iff]; exact k3 _ _ _ _
  obtain ⟨⟨p, w'⟩, hpw, θ, hθ, hlim⟩ := ((isCompact_univ_pi fun _ : ℕ × ℕ => isCompact_Icc (a := u) (b := v)).prod
    (isCompact_univ_pi fun _ : ℕ × ℕ × ℚ => isCompact_closedBall (0 : ℂ) M)).tendsto_subseq
      (x := fun i => (s i, w i)) fun i => ⟨hs i, hw i⟩
  have ls : ∀ a, Tendsto (fun i => s (θ i) a) atTop (𝓝 (p a)) := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hlim)
  have lw : ∀ a, Tendsto (fun i => w (θ i) a) atTop (𝓝 (w' a)) := tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hlim)
  have hw' : ∀ a, ‖w' a‖ ≤ M := fun a => mem_closedBall_zero_iff.1 (hpw.2 a (mem_univ a))
  -- the limits of the approximants
  let Nb : ℕ → ℕ := fun j => ⌊M * Real.exp (A * (1 + (j : ℝ)) ^ 3)⌋₊
  let T : ℕ → Finset ℝ := fun j => insert u (insert v ((Finset.range (Nb j)).image fun k => p (j, k)))
  let cc : ℕ → ℕ → ℝ → ℂ := fun j n E => w' (j, n, cellRep (T j) E)
  let g : ℕ → ℝ → ℂ := fun j E => ∑ n ∈ Finset.range N, cc j n E * (E : ℂ) ^ n
  have hgc : ∀ j, CellPoly (T j) N M (g j) := fun j =>
    ⟨cc j, fun n E E' h => by simp only [cc, cellRep_congr h], fun n E => hw' _, fun E => rfl⟩
  have hTc : ∀ j, ((T j).card : ℝ) ≤ (M + 2) * Real.exp (A * (1 + (j : ℝ)) ^ 3) := fun j => by
    have h1 : (T j).card ≤ Nb j + 2 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have h2 := Finset.card_insert_le v ((Finset.range (Nb j)).image fun k => p (j, k))
      have h3 := Finset.card_image_le (s := Finset.range (Nb j)) (f := fun k => p (j, k))
      rw [Finset.card_range] at h3
      omega
    have h2 : (Nb j : ℝ) ≤ M * Real.exp (A * (1 + (j : ℝ)) ^ 3) := Nat.floor_le (by positivity)
    have h3 : 1 ≤ Real.exp (A * (1 + (j : ℝ)) ^ 3) := Real.one_le_exp (by positivity)
    have h4 : ((T j).card : ℝ) ≤ Nb j + 2 := by exact_mod_cast h1
    linarith
  let G : ℕ → ℕ → ℝ → ℂ := fun i j E => ∑ n ∈ Finset.range N, c i j n E * (E : ℂ) ^ n
  have hG : ∀ i j, CellPoly (S i j) N M (G i j) := fun i j => ⟨c i j, k2 i j, k3 i j, fun _ => rfl⟩
  -- convergence off the cuts
  have conv : ∀ j, ∀ E ∈ Ioo u v, E ∉ T j → Tendsto (fun i => G (θ i) j E) atTop (𝓝 (g j E)) := by
    intro j E hE hET
    obtain ⟨q1, q2⟩ := cellRep_spec (T j) E
    set q : ℚ := cellRep (T j) E with hq
    have hqu : u < q := (q2 u (Finset.mem_insert_self _ _)).1 hE.1
    have hqv : (q : ℝ) ≤ v := not_lt.1 fun h =>
      absurd ((q2 v (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2 h) (not_lt.2 hE.2.le)
    have ev : ∀ᶠ i in atTop, SameCell (S (θ i) j) E q := by
      have h1 : ∀ᶠ i in atTop, ∀ k ∈ Finset.range (Nb j), (s (θ i) (j, k) < E ↔ s (θ i) (j, k) < q) := by
        rw [Finset.eventually_all]
        intro k hk
        have hpT : p (j, k) ∈ T j :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
        rcases lt_or_ge (p (j, k)) E with h | h
        · filter_upwards [(ls (j, k)).eventually_lt_const h, (ls (j, k)).eventually_lt_const ((q2 _ hpT).1 h)]
            with i h2 h3 using ⟨fun _ => h3, fun _ => h2⟩
        · have h' : E < p (j, k) := lt_of_le_of_ne h fun e => hET (e ▸ hpT)
          have h'' : (q : ℝ) < p (j, k) :=
            lt_of_le_of_ne (not_lt.1 fun h2 => absurd ((q2 _ hpT).2 h2) (not_lt.2 h)) fun e => q1 (e ▸ hpT)
          filter_upwards [(ls (j, k)).eventually_const_lt h', (ls (j, k)).eventually_const_lt h''] with i h2 h3
            using ⟨fun h4 => absurd h4 (not_lt.2 h2.le), fun h4 => absurd h4 (not_lt.2 h3.le)⟩
      filter_upwards [h1] with i hi x hx
      by_cases hxI : x ∈ Icc u v
      · have hxl : x ∈ l (θ i) j := Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hx, hxI⟩)
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxl
        have h2 : s (θ i) (j, k) = x := (List.getD_eq_getElem _ _ hk).trans hkx
        have h3 : (l (θ i) j).length ≤ Nb j := by
          refine Nat.le_floor ?_
          refine le_trans ?_ (k1 (θ i) j)
          have h4 : (l (θ i) j).length ≤ (S (θ i) j).card := by
            simp only [l, Finset.length_toList]; exact Finset.card_filter_le _ _
          exact_mod_cast h4
        have h5 := hi k (Finset.mem_range.2 (hk.trans_le h3))
        rwa [h2] at h5
      · rcases lt_or_ge x u with h | h
        · exact ⟨fun _ => h.trans hqu, fun _ => h.trans hE.1⟩
        · have h2 : v < x := not_le.1 fun h3 => hxI ⟨h, h3⟩
          exact ⟨fun h3 => absurd h3 (not_lt.2 (hE.2.le.trans h2.le)), fun h3 => absurd h3 (not_lt.2 (hqv.trans h2.le))⟩
    refine tendsto_finsetSum _ fun n _ => Tendsto.mul_const _ ?_
    refine (lw (j, n, q)).congr' ?_
    filter_upwards [ev] with i hi
    exact (k2 (θ i) j n _ _ hi).symm
  have convae : ∀ᵐ E : ℝ, E ∈ Ioo u v → ∀ j, Tendsto (fun i => G (θ i) j E) atTop (𝓝 (g j E)) := by
    have h1 : ∀ᵐ E : ℝ, ∀ j, E ∉ T j := ae_all_iff.2 fun j => by
      have : volume ((T j : Finset ℝ) : Set ℝ) = 0 := (T j).finite_toSet.measure_zero _
      exact measure_eq_zero_iff_ae_notMem.1 this
    filter_upwards [h1] with E hE hEI j using conv j E hEI (hE j)
  have hfae : ∀ᵐ E : ℝ, E ∈ Ioo u v → ∀ i, ‖f i E‖ ≤ M := by
    filter_upwards [ae_all_iff.2 fun i => (hf i).bound] with E hE hEI i using hE i hEI
  have hdae : ∀ᵐ E : ℝ, E ∈ Ioo u v → ∀ i j, j₀ ≤ j → j < i → ‖f i E - G i j E‖ ≤ M * Real.exp (-(κ * j)) := by
    have h1 : ∀ᵐ E : ℝ, ∀ i j, j₀ ≤ j → j < i → E ∈ Ioo u v → ‖f i E - G i j E‖ ≤ M * Real.exp (-(κ * j)) := by
      simp_rw [ae_all_iff]
      exact fun i j h1 h2 => k4 i j h1 h2
    filter_upwards [h1] with E hE hEI i j h2 h3 using hE i j h2 h3 hEI
  have hθi : ∀ j, ∀ᶠ i in atTop, j < θ i := fun j => hθ.tendsto_atTop.eventually_gt_atTop j
  have t0 : Tendsto (fun j : ℕ => M * Real.exp (-(κ * j))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)).const_mul M
    rwa [mul_zero] at this
  -- the approximants of the limit are uniformly close to each other
  have hcau : ∀ᵐ E : ℝ, E ∈ Ioo u v → (∀ j, j₀ ≤ j → ‖g j E‖ ≤ M + M * Real.exp (-(κ * j))) ∧
      ∀ j j', j₀ ≤ j → j₀ ≤ j' → ‖g j E - g j' E‖ ≤ M * Real.exp (-(κ * j)) + M * Real.exp (-(κ * j')) := by
    filter_upwards [convae, hfae, hdae] with E h1 h2 h3 hEI
    refine ⟨fun j hj => ?_, fun j j' hj hj' => ?_⟩
    · refine le_of_tendsto (h1 hEI j).norm ?_
      filter_upwards [hθi j] with i hi
      have e1 := norm_sub_norm_le (G (θ i) j E) (f (θ i) E)
      have e2 := h3 hEI (θ i) j hj hi
      rw [norm_sub_rev] at e2
      linarith [h2 hEI (θ i)]
    · refine le_of_tendsto ((h1 hEI j).sub (h1 hEI j')).norm ?_
      filter_upwards [hθi j, hθi j'] with i hi hi'
      have e1 := norm_sub_le_norm_sub_add_norm_sub (G (θ i) j E) (f (θ i) E) (G (θ i) j' E)
      have e2 := h3 hEI (θ i) j hj hi
      rw [norm_sub_rev] at e2
      linarith [h3 hEI (θ i) j' hj' hi']
  let f' : ℝ → ℂ := fun E => limUnder atTop fun j => g j E
  have hf'l : ∀ᵐ E : ℝ, E ∈ Ioo u v → Tendsto (fun j => g j E) atTop (𝓝 (f' E)) := by
    filter_upwards [hcau] with E h1 hEI
    have h2 := (h1 hEI).2
    refine CauchySeq.tendsto_limUnder ?_
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨J, hJ1, hJ2⟩ := ((eventually_ge_atTop j₀).and
      (eventually_forall_ge_atTop.2 (t0.eventually_lt_const (half_pos hε)))).exists
    refine ⟨J, fun j hj => ?_⟩
    rw [dist_eq_norm]
    linarith [h2 j J (hJ1.trans hj) hJ1, hJ2 j hj, hJ2 J le_rfl]
  have hf'd : ∀ᵐ E : ℝ, E ∈ Ioo u v → ∀ j, j₀ ≤ j → ‖f' E - g j E‖ ≤ M * Real.exp (-(κ * j)) := by
    filter_upwards [hcau, hf'l] with E h1 h2 hEI j hj
    have h3 := ((h2 hEI).sub_const (g j E)).norm
    have h4 := t0.add_const (M * Real.exp (-(κ * j)))
    rw [zero_add] at h4
    refine le_of_tendsto_of_tendsto h3 h4 ?_
    filter_upwards [eventually_ge_atTop j₀] with j' hj' using (h1 hEI).2 j' j hj' hj
  have hgm : ∀ j, AEStronglyMeasurable (g j) (volume.restrict (Ioo u v)) := fun j => (hgc j).aesm hM huv.le
  have hf'm : AEStronglyMeasurable f' (volume.restrict (Ioo u v)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hgm ((ae_restrict_iff' measurableSet_Ioo).2 hf'l)
  have hf'b : ∀ᵐ E : ℝ, E ∈ Ioo u v → ‖f' E‖ ≤ M := by
    filter_upwards [hcau, hf'l] with E h1 h2 hEI
    have h4 := t0.const_add M
    rw [add_zero] at h4
    refine le_of_tendsto_of_tendsto (h2 hEI).norm h4 ?_
    filter_upwards [eventually_ge_atTop j₀] with j hj using (h1 hEI).1 j hj
  refine ⟨θ, hθ, f', ⟨hf'm, hf'b⟩, fun j hj => ⟨T j, g j, hTc j, ?_, ?_⟩, fun φ hφ hsφ => ?_⟩
  · obtain ⟨c', h1, h2, h3⟩ := hgc j
    exact ⟨c', h1, fun n E => (h2 n E).trans (by linarith), h3⟩
  · filter_upwards [hf'd] with E hE hEI
    refine (hE hEI j hj).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · -- weak convergence
    have loc : ∀ {h : ℝ → ℂ} {K : ℝ}, AEStronglyMeasurable h (volume.restrict (Ioo u v)) →
        (∀ᵐ E : ℝ, E ∈ Ioo u v → ‖h E‖ ≤ K) → Integrable fun E : ℝ => (φ E : ℂ) * h E := fun {h K} h1 h2 => by
      have h3 : IntegrableOn h (Ioo u v) := Integrable.of_bound h1 K ((ae_restrict_iff' measurableSet_Ioo).2 h2)
      exact hφ.integrable_loc h3.locallyIntegrableOn hsφ
    have diff : ∀ {h h' : ℝ → ℂ} {K K' δ : ℝ}, AEStronglyMeasurable h (volume.restrict (Ioo u v)) →
        (∀ᵐ E : ℝ, E ∈ Ioo u v → ‖h E‖ ≤ K) → AEStronglyMeasurable h' (volume.restrict (Ioo u v)) →
        (∀ᵐ E : ℝ, E ∈ Ioo u v → ‖h' E‖ ≤ K') → (∀ᵐ E : ℝ, E ∈ Ioo u v → ‖h E - h' E‖ ≤ δ) →
        ‖(∫ E : ℝ, (φ E : ℂ) * h E) - ∫ E : ℝ, (φ E : ℂ) * h' E‖ ≤ (∫ E, |φ E|) * δ := fun {h h' K K' δ} a1 a2 b1 b2 d => by
      rw [← integral_sub (loc a1 a2) (loc b1 b2), ← integral_mul_const]
      refine norm_integral_le_of_norm_le (hφ.integrable_abs.mul_const δ) ?_
      filter_upwards [d] with E hE
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hEI : E ∈ Ioo u v
      · exact mul_le_mul_of_nonneg_left (hE hEI) (abs_nonneg _)
      · rw [zero_out hsφ hEI, abs_zero, zero_mul, zero_mul]
    have hexp1 : ∀ j : ℕ, M * Real.exp (-(κ * j)) ≤ M := fun j =>
      mul_le_of_le_one_right hM (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    have hGb : ∀ i j, j₀ ≤ j → j < i → ∀ᵐ E : ℝ, E ∈ Ioo u v → ‖G i j E‖ ≤ 2 * M := fun i j hj hji => by
      filter_upwards [hfae, hdae] with E h1 h2 hEI
      have e1 := norm_sub_norm_le (G i j E) (f i E)
      have e2 := h2 hEI i j hj hji
      rw [norm_sub_rev] at e2
      linarith [h1 hEI i, hexp1 j]
    have hgb : ∀ j, j₀ ≤ j → ∀ᵐ E : ℝ, E ∈ Ioo u v → ‖g j E‖ ≤ 2 * M := fun j hj => by
      filter_upwards [hcau] with E h1 hEI
      linarith [(h1 hEI).1 j hj, hexp1 j]
    have mid : ∀ j, j₀ ≤ j → Tendsto (fun i => ∫ E : ℝ, (φ E : ℂ) * G (θ i) j E) atTop (𝓝 (∫ E : ℝ, (φ E : ℂ) * g j E)) :=
      fun j hj => by
        refine tendsto_integral_filter_of_dominated_convergence (fun E => |φ E| * (2 * M)) ?_ ?_
          (hφ.integrable_abs.mul_const _) ?_
        · filter_upwards [hθi j] with i hi
          exact (loc ((hG (θ i) j).aesm hM huv.le) (hGb (θ i) j hj hi)).aestronglyMeasurable
        · filter_upwards [hθi j] with i hi
          filter_upwards [hGb (θ i) j hj hi] with E hE
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          by_cases hEI : E ∈ Ioo u v
          · exact mul_le_mul_of_nonneg_left (hE hEI) (abs_nonneg _)
          · rw [zero_out hsφ hEI, abs_zero, zero_mul, zero_mul]
        · filter_upwards [convae] with E hE
          by_cases hEI : E ∈ Ioo u v
          · exact (hE hEI j).const_mul _
          · rw [zero_out hsφ hEI]; simp
    rw [Metric.tendsto_nhds]
    intro ε hε
    have t1 := t0.const_mul (∫ E, |φ E|)
    rw [mul_zero] at t1
    obtain ⟨j, hj, hj2⟩ := ((eventually_ge_atTop j₀).and (t1.eventually_lt_const (show 0 < ε / 3 by positivity))).exists
    filter_upwards [hθi j, (Metric.tendsto_nhds.1 (mid j hj)) (ε / 3) (by positivity)] with i hi h1
    have d1 := diff (hf (θ i)).meas (hf (θ i)).bound ((hG (θ i) j).aesm hM huv.le) (hGb (θ i) j hj hi) (k4 (θ i) j hj hi)
    have d2 := diff (hgm j) (hgb j hj) hf'm hf'b (δ := M * Real.exp (-(κ * j))) (by
      filter_upwards [hf'd] with E hE hEI
      rw [norm_sub_rev]; exact hE hEI j hj)
    rw [dist_eq_norm] at h1 ⊢
    have e : (∫ E : ℝ, (φ E : ℂ) * f (θ i) E) - ∫ E : ℝ, (φ E : ℂ) * f' E =
        ((∫ E : ℝ, (φ E : ℂ) * f (θ i) E) - ∫ E : ℝ, (φ E : ℂ) * G (θ i) j E) +
          ((∫ E : ℝ, (φ E : ℂ) * G (θ i) j E) - ∫ E : ℝ, (φ E : ℂ) * g j E) +
            ((∫ E : ℝ, (φ E : ℂ) * g j E) - ∫ E : ℝ, (φ E : ℂ) * f' E) := by ring
    rw [e]
    refine (norm_add₃_le).trans_lt ?_
    linarith

/-- **From events at each scale to a boundary value outside a small set.** -/
theorem class_of_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℂ → ℂ) {C : ℝ}
    (hF : ∀ ω, HalfPlane (F ω) C) (huv : u < v) (hA : 0 < A) (hκ : 0 < κ) (hM : 0 ≤ M) {t : ℕ → ℝ} (ht0 : ∀ m, 0 < t m)
    (ht : Tendsto t atTop (𝓝 0)) {ε : ENNReal}
    (h : ∀ (n : ℕ) (φ : ℕ → ℝ → ℝ), (∀ k, IsTest (φ k) ∧ tsupport (φ k) ⊆ Ioo u v) → ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop,
      μ {ω | ¬ ∃ f, BddOn f u v M ∧ CellUpTo f u v A κ M N j₀ m ∧
        ∀ k < n, ‖(∫ E : ℝ, (φ k E : ℂ) * f E) - pair (φ k) (F ω) (t m)‖ ≤ δ} ≤ ε + ENNReal.ofReal δ) :
    μ {ω | ¬ ∃ f, BddOn f u v M ∧ CellApprox f u v A κ (M + 2) N j₀ ∧ WeakBdry (F ω) f u v} ≤ ε := by
  obtain ⟨φ, hφ, hd⟩ := exists_dense_tests huv.le
  have hδ : ∀ i : ℕ, (0 : ℝ) < 1 / ((i : ℝ) + 1) := fun i => by positivity
  choose m hm1 hm2 using fun i : ℕ => ((h i φ hφ _ (hδ i)).and (eventually_ge_atTop i)).exists
  set B : ℕ → Set Ω := fun i => {ω | ¬ ∃ f, BddOn f u v M ∧ CellUpTo f u v A κ M N j₀ (m i) ∧
        ∀ k < i, ‖(∫ E : ℝ, (φ k E : ℂ) * f E) - pair (φ k) (F ω) (t (m i))‖ ≤ 1 / ((i : ℝ) + 1)} with hB
  have hsub : {ω | ¬ ∃ f, BddOn f u v M ∧ CellApprox f u v A κ (M + 2) N j₀ ∧ WeakBdry (F ω) f u v} ⊆
      ⋃ n, ⋂ i, ⋂ (_ : n ≤ i), B i := by
    intro ω hω
    by_contra hcon
    simp only [mem_iUnion, mem_iInter, not_exists, not_forall] at hcon
    have hfr : ∃ᶠ i in atTop, ω ∉ B i := frequently_atTop.2 fun n => by
      obtain ⟨i, hi, h1⟩ := hcon n
      exact ⟨i, hi, h1⟩
    obtain ⟨ρ, hρ, h1⟩ := extraction_of_frequently_atTop hfr
    have h2 : ∀ i, ∃ f, BddOn f u v M ∧ CellUpTo f u v A κ M N j₀ (m (ρ i)) ∧
        ∀ k < ρ i, ‖(∫ E : ℝ, (φ k E : ℂ) * f E) - pair (φ k) (F ω) (t (m (ρ i)))‖ ≤ 1 / ((ρ i : ℝ) + 1) := fun i =>
      not_not.1 (h1 i)
    choose f f1 f2 f3 using h2
    obtain ⟨θ, hθ, f', g1, g2, g3⟩ := cell_compact huv hA hκ hM f1 fun i j hj hji =>
      f2 i j hj (hji.trans_le ((hρ.id_le i).trans (hm2 (ρ i))))
    refine hω ⟨f', g1, g2, ?_⟩
    have tm : Tendsto (fun i => m (ρ (θ i))) atTop atTop :=
      tendsto_atTop_mono (fun i => hm2 _) (hρ.tendsto_atTop.comp hθ.tendsto_atTop)
    refine weakBdry_of_dense (hF ω) hφ hd g1.meas g1.bound (fun i => ht0 (m (ρ (θ i)))) (ht.comp tm) fun k => ?_
    have h3 : Tendsto (fun i => 1 / ((ρ (θ i) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (hρ.tendsto_atTop.comp hθ.tendsto_atTop)
    have h4 : Tendsto (fun i => (∫ E : ℝ, (φ k E : ℂ) * f (θ i) E) - pair (φ k) (F ω) (t (m (ρ (θ i))))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [(hρ.tendsto_atTop.comp hθ.tendsto_atTop).eventually_gt_atTop k] with i hi using f3 (θ i) k hi
    have h5 := (g3 (φ k) (hφ k).1 (hφ k).2).sub h4
    rw [sub_zero] at h5
    exact h5.congr fun i => sub_sub_cancel _ _
  refine (measure_mono hsub).trans ?_
  have hmono : Monotone fun n => ⋂ i, ⋂ (_ : n ≤ i), B i := fun n n' hn =>
    iInter_mono fun i => iInter_mono' fun hi => ⟨hn.trans hi, subset_rfl⟩
  rw [hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  have h1 : ∀ i, n ≤ i → μ (⋂ i, ⋂ (_ : n ≤ i), B i) ≤ ε + ENNReal.ofReal (1 / ((i : ℝ) + 1)) := fun i hi =>
    (measure_mono (iInter₂_subset i hi)).trans (hm1 i)
  have h2 : Tendsto (fun i : ℕ => ε + ENNReal.ofReal (1 / ((i : ℝ) + 1))) atTop (𝓝 (ε + 0)) := by
    refine tendsto_const_nhds.add ?_
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_ge_atTop n] with i hi using h1 i hi

end

end Anderson3D.Bdry
