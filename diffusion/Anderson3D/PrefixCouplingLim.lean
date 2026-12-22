import Anderson3D.PrefixCouplingMean

/-!
# All horizons on one probability space: the limit of the means

* `WindowRule`: the sample is read off the universal variables by a rule without the horizon.
* `exists_coupled_runs`: for a sequence of horizons and roots there are maps `Φ n` with the exact laws of the
  samples, such that from some `n` on the window of every sample obeys `WindowRule` with the same variables.
* `ae_finite_flips`, `ae_flips_eventually` (steps `q n → q₀`): almost surely only finitely many flips occur in the window, at all times together.  So the
  whole window, with its infinitely many times, is almost surely constant from some horizon on.
* `means_tendsto`: if the output converges almost surely along the coupled samples, its means converge.  This
  is the hypothesis `hlim` of `localField_of_run`.
* `localField_sign`: a small instance of `localField_of_run`: the sign at a site.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open MeasureTheory Set Filter Topology
open Anderson3D Anderson3D.Operator Anderson3D.Diffu
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset Anderson3D.GapA.Exec
  Anderson3D.GapLoc Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapCGlue AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} (I : SchedInp P H)

open Classical in
/-- The window of the sample `ω`, seen from the root `t`, is read off `U` by a rule in which the horizon occurs
only through the step `q`; `b s` are the sides. -/
structure WindowRule (t z₀ : Fin 3 → ℤ) (N J : ℕ) (b : ℕ → ℕ) (U : UIdx ⊕ ℕ → ℝ)
    (ω : FullOmega H.L H.m (PrivIx I) (PrivV I)) : Prop where
  sign : ∀ z, dZ z₀ z ≤ N → ω (.inl (coordChart (I.o 0) t z)) = decide (U (.inl (.inl z)) < 1 / 2)
  flip : ∀ z, dZ z₀ z ≤ N → ∀ n : Fin (H.m - 1), ω (.inr (.inl (coordChart (I.o 0) t z, n))) =
    decide (U (.inl (.inr (.inl (z, n.val)))) < Replay.flipProb P.q (n.val + 1))
  seed : ∀ w, dZ z₀ w ≤ N → ∀ s : Fin H.m, s.val < J → IsCorner (b s.val) t w →
    ∀ j : Fin (I.cfg s ((I.grid s).tileOf (coordChart (I.o s) t w)) false).numSlots,
      (ω (.inr (.inr ⟨s, (I.grid s).tileOf (coordChart (I.o s) t w), j⟩))).val =
        min ⌊U (.inl (.inr (.inr (s.val, w, j.val)))) * ((2 * (b s.val ^ 3 - j.val) : ℕ) : ℝ)⌋₊
          (2 * (b s.val ^ 3 - j.val) - 1)

variable {I}

/-- One horizon. -/
theorem exists_windowRule {t z₀ : Fin 3 → ℤ} {N J : ℕ} {b : ℕ → ℕ} :
    ∃ Φ : (UIdx ⊕ ℕ → ℝ) → FullOmega H.L H.m (PrivIx I) (PrivV I),
      (∀ g : FullOmega H.L H.m (PrivIx I) (PrivV I) → ℝ,
        ∫ U, g (Φ U) ∂unifLaw (UIdx ⊕ ℕ) = ∑ ω, (sampleLaw I).prob ω * g ω) ∧
      (∀ g : FullOmega H.L H.m (PrivIx I) (PrivV I) → ℝ, Measurable fun U => g (Φ U)) ∧
      (WindowOK H t z₀ N J → (∀ s < J, 0 < b s ∧ side H s = b s) → ∀ U, WindowRule I t z₀ N J b U (Φ U)) := by
  by_cases hw : WindowOK H t z₀ N J
  · obtain ⟨Φ, h1, h2, h3⟩ := exists_couple_window (I := I) hw
    refine ⟨Φ, h1, fun g => h2 g, fun _ hb U => ⟨fun z hz => ?_, fun z hz n => ?_, fun w hz s hsJ hc j => ?_⟩⟩
    · rw [h3 U (.inl z) hz _ rfl]; rfl
    · have e : coordOf I t (.inr (.inl (z, n.val))) = some (.inr (.inl (coordChart (I.o 0) t z, n))) :=
        dite_eq_left n.2
      rw [h3 U _ (show _ ∈ window z₀ N J from hz) _ e]; rfl
    · obtain ⟨s, hsm⟩ := s
      obtain ⟨j, hj⟩ := j
      have hc' : IsCorner (side H s) t w := by rw [(hb s hsJ).2]; exact hc
      have e : coordOf I t (.inr (.inr (s, w, j))) = some (.inr (.inr
          ⟨⟨s, hsm⟩, (I.grid ⟨s, hsm⟩).tileOf (coordChart (I.o s) t w), ⟨j, hj⟩⟩)) :=
        dite_eq_left ⟨hsm, hj, hc'⟩
      have hk : (.inr (.inr (s, w, j)) : UIdx) ∈ window z₀ N J := ⟨hsJ, hz⟩
      rw [h3 U _ hk _ e]
      have h4 := numSlots_regular I ⟨s, hsm⟩ (by rw [(hb s hsJ).2]; exact (hb s hsJ).1) (hw.2 s hsJ w hz) hc'
      have h5 : side H s ^ 3 = b s ^ 3 := by rw [(hb s hsJ).2]
      have hpos : 0 < 2 * (b s ^ 3 - j) := by
        have := letters_pos ⟨j, hj⟩
        have h6 := h4.trans h5
        have h7 : j < _ := hj
        rw [h6] at h7
        omega
      exact finU_val_congr (letters_pos ⟨j, hj⟩) hpos (congrArg (fun k => 2 * (k - j)) (h4.trans h5)) _
  · obtain ⟨j, hj, -⟩ := exists_index (coordOf I t) ∅ (fun k hk => absurd hk (notMem_empty k))
    exact ⟨couple j (fullRule I), couple_integral (fullRule_ok I) hj, fun g => measurable_couple (fullRule_ok I) j g,
      fun h => absurd h hw⟩

lemma finite_dZ (z₀ : Fin 3 → ℤ) (N : ℕ) : {z : Fin 3 → ℤ | dZ z₀ z ≤ N}.Finite := by
  refine (Set.Finite.pi' fun a => Set.finite_Icc (z₀ a - N) (z₀ a + N)).subset fun z hz a => ?_
  have h := dZ_le.mp hz a
  exact ⟨by omega, by omega⟩

/-- **Almost surely the window contains only finitely many flips**, at all times together. -/
theorem ae_finite_flips (P : ScaleParams) (z₀ : Fin 3 → ℤ) (N : ℕ) :
    ∀ᵐ U ∂unifLaw (UIdx ⊕ ℕ), {i : (Fin 3 → ℤ) × ℕ | dZ z₀ i.1 ≤ N ∧
      U (.inl (.inr (.inl i))) < Replay.flipProb P.q (i.2 + 1)}.Finite := by
  have hfin : Finite {z : Fin 3 → ℤ | dZ z₀ z ≤ N} := (finite_dZ z₀ N).to_subtype
  have hF : Fintype {z : Fin 3 → ℤ | dZ z₀ z ≤ N} := Fintype.ofFinite _
  have h1 : ∀ i : {z : Fin 3 → ℤ | dZ z₀ z ≤ N} × ℕ, unifLaw (UIdx ⊕ ℕ)
      {U | U (.inl (.inr (.inl (i.1.val, i.2)))) < Replay.flipProb P.q (i.2 + 1)} ≤ ENNReal.ofReal (P.q ^ i.2) := by
    intro i
    have hm := measurePreserving_eval_infinitePi (fun _ : UIdx ⊕ ℕ => unif) (.inl (.inr (.inl (i.1.val, i.2))))
    have h2 := hm.measure_preimage (s := {u : ℝ | u < Replay.flipProb P.q (i.2 + 1)})
      (measurableSet_Iio (a := Replay.flipProb P.q (i.2 + 1))).nullMeasurableSet
    refine (show _ = _ from h2).trans_le ((unif_lt_le _).trans (ENNReal.ofReal_le_ofReal ?_))
    refine (flipProb_le P.hq0.le P.hq_lt1 _).trans ?_
    have h3 := pow_nonneg P.hq0.le i.2
    have h4 := mul_le_mul_of_nonneg_left P.hq_lt1.le h3
    rw [pow_succ]
    linarith
  have hsum : Summable fun i : {z : Fin 3 → ℤ | dZ z₀ z ≤ N} × ℕ => P.q ^ i.2 :=
    (summable_prod_of_nonneg fun i => pow_nonneg P.hq0.le _).2
      ⟨fun _ => summable_geometric_of_lt_one P.hq0.le P.hq_lt1, Summable.of_finite⟩
  have h2 := ae_finite_setOfPred_mem (μ := unifLaw (UIdx ⊕ ℕ))
    (s := fun i : {z : Fin 3 → ℤ | dZ z₀ z ≤ N} × ℕ =>
      {U : UIdx ⊕ ℕ → ℝ | U (.inl (.inr (.inl (i.1.val, i.2)))) < Replay.flipProb P.q (i.2 + 1)})
    (ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg P.hq0.le _) hsum]
      exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum h1))
  filter_upwards [h2] with U hU
  refine (hU.image fun i => (i.1.val, i.2)).subset ?_
  rintro ⟨z, n⟩ ⟨hz, hn⟩
  exact ⟨(⟨z, hz⟩, n), hn, rfl⟩

variable {ι : Type*} {l : Filter ι} {Pn : ι → ScaleParams} {Hn : ∀ n, HorizonConfig (Pn n)}
  {In : ∀ n, SchedInp (Pn n) (Hn n)}

/-- **Steps `q n → q₀ < 1`.**  Almost surely the window has finitely many flips in the limit, and from some `n` on
its flips, at all times, are those of the limit. -/
theorem ae_flips_eventually {q₀ : ℝ} (h0 : 0 ≤ q₀) (h1 : q₀ < 1) (hq : Tendsto (fun n => (Pn n).q) l (𝓝 q₀))
    (z₀ : Fin 3 → ℤ) (N : ℕ) :
    ∀ᵐ U ∂unifLaw (UIdx ⊕ ℕ),
      {i : (Fin 3 → ℤ) × ℕ | dZ z₀ i.1 ≤ N ∧ U (.inl (.inr (.inl i))) < Replay.flipProb q₀ (i.2 + 1)}.Finite ∧
      ∀ᶠ n in l, ∀ z, dZ z₀ z ≤ N → ∀ k, (U (.inl (.inr (.inl (z, k)))) < Replay.flipProb (Pn n).q (k + 1) ↔
        U (.inl (.inr (.inl (z, k)))) < Replay.flipProb q₀ (k + 1)) := by
  obtain ⟨r, hr0, hr1⟩ := exists_between h1
  have hr : 0 ≤ r := h0.trans hr0.le
  have hfin : Finite {z : Fin 3 → ℤ | dZ z₀ z ≤ N} := (finite_dZ z₀ N).to_subtype
  have hF : Fintype {z : Fin 3 → ℤ | dZ z₀ z ≤ N} := Fintype.ofFinite _
  let e : {z : Fin 3 → ℤ | dZ z₀ z ≤ N} × ℕ → UIdx ⊕ ℕ := fun i => .inl (.inr (.inl (i.1.val, i.2)))
  have hm : ∀ i, ∀ s, MeasurableSet s → unifLaw (UIdx ⊕ ℕ) {U | U (e i) ∈ s} = unif s := fun i s hs =>
    (measurePreserving_eval_infinitePi (fun _ : UIdx ⊕ ℕ => unif) (e i)).measure_preimage hs.nullMeasurableSet
  have hpow : ∀ (s : ℝ) (n : ℕ), 0 ≤ s → s ≤ r → s < 1 → Replay.flipProb s (n + 1) ≤ r ^ n := fun s n hs hsr hs1 => by
    refine (flipProb_le hs hs1 _).trans ?_
    have h2 := pow_le_pow_left₀ hs hsr n
    have h3 := pow_nonneg hs n
    have h4 := mul_le_mul_of_nonneg_left hs1.le h3
    rw [pow_succ]
    linarith
  have h2 := flips_eventually (μ := unifLaw (UIdx ⊕ ℕ)) (U := fun i U => U (e i)) (l := l)
    (p := fun n i => Replay.flipProb (Pn n).q (i.2 + 1)) (p₀ := fun i => Replay.flipProb q₀ (i.2 + 1))
    (b := fun i => r ^ i.2) (fun i c => (hm i _ measurableSet_Iio).trans_le (unif_lt_le c))
    (fun i c => (hm i _ (measurableSet_singleton c)).trans (unif_eq c))
    (fun i => (continuousAt_flipProb h0 h1 _).tendsto.comp hq) (fun i => pow_nonneg hr _)
    ((summable_prod_of_nonneg fun i => pow_nonneg hr _).2
      ⟨fun _ => summable_geometric_of_lt_one hr hr1, Summable.of_finite⟩)
    ((hq.eventually_lt_const hr0).mono fun n hn i => hpow _ _ (Pn n).hq0.le hn.le (Pn n).hq_lt1)
    (fun i => hpow _ _ h0 hr0.le h1)
  filter_upwards [h2] with U hU
  refine ⟨(hU.1.image fun i => (i.1.val, i.2)).subset ?_, hU.2.mono fun n hn z hz k => hn (⟨z, hz⟩, k)⟩
  rintro ⟨z, n⟩ ⟨hz, hn⟩
  exact ⟨(⟨z, hz⟩, n), hn, rfl⟩

/-- **All horizons on one space.** -/
theorem exists_coupled_runs {t : ι → Fin 3 → ℤ} {z₀ : Fin 3 → ℤ} {N J : ℕ} {b : ℕ → ℕ}
    (hw : ∀ᶠ n in l, WindowOK (Hn n) (t n) z₀ N J) (hb : ∀ᶠ n in l, ∀ s < J, 0 < b s ∧ side (Hn n) s = b s) :
    ∃ Φ : ∀ n, (UIdx ⊕ ℕ → ℝ) → FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)),
      (∀ n, ∀ g : FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → ℝ,
        ∫ U, g (Φ n U) ∂unifLaw (UIdx ⊕ ℕ) = ∑ ω, (sampleLaw (In n)).prob ω * g ω) ∧
      (∀ n, ∀ g : FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → ℝ, Measurable fun U => g (Φ n U)) ∧
      ∀ᶠ n in l, ∀ U, WindowRule (In n) (t n) z₀ N J b U (Φ n U) := by
  choose Φ h1 h2 h3 using fun n => exists_windowRule (I := In n) (t := t n) (z₀ := z₀) (N := N) (J := J) (b := b)
  exact ⟨Φ, h1, h2, (hw.and hb).mono fun n h => h3 n h.1 h.2⟩

/-- **The means converge** if the output converges almost surely for the coupled samples. -/
theorem means_tendsto [l.IsCountablyGenerated] {Φ : ∀ n, (UIdx ⊕ ℕ → ℝ) → FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n))}
    (h1 : ∀ n, ∀ g : FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → ℝ,
        ∫ U, g (Φ n U) ∂unifLaw (UIdx ⊕ ℕ) = ∑ ω, (sampleLaw (In n)).prob ω * g ω)
    (h2 : ∀ n, ∀ g : FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → ℝ, Measurable fun U => g (Φ n U))
    {g : ∀ n, FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → ℝ} {M : ℝ} (hM : ∀ n ω, |g n ω| ≤ M)
    {G : (UIdx ⊕ ℕ → ℝ) → ℝ}
    (hG : ∀ᵐ U ∂unifLaw (UIdx ⊕ ℕ), Tendsto (fun n => g n (Φ n U)) l (𝓝 (G U))) :
    Tendsto (fun n => ∑ ω, (sampleLaw (In n)).prob ω * g n ω) l (𝓝 (∫ U, G U ∂unifLaw (UIdx ⊕ ℕ))) := by
  simp only [← h1]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Filter.Eventually.of_forall fun n => (h2 n (g n)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun n => ae_of_all _ fun U => hM n _) (integrable_const M) hG

/-- `1` for `true`, `0` for `false`. -/
def bit (b : Bool) : ℝ := if b = true then 1 else 0

lemma bit_le (b : Bool) : |bit b| ≤ 1 := by cases b <;> simp [bit]

/-- **An instance**: the indicator of a positive sign is a local field with mean value `1/2`.  All hypotheses of
`localField_of_run` are met; the sides are those of stage `0`. -/
theorem localField_sign {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {pr : ∀ n, Ω → FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n))}
    (hpm : ∀ n, ∀ h : FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → ℝ, Measurable fun ω => h (pr n ω))
    (hpr : ∀ n, ∀ h : FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → ℝ,
      ∫ ω, h (pr n ω) ∂Pr = ∑ w, (sampleLaw (In n)).prob w * h w)
    (hL : Tendsto (fun n => (Hn n).L) l atTop) {b : ℕ} (hb : 0 < b) (hside : ∀ᶠ n in l, side (Hn n) 0 = b)
    (ho : ∀ n a, (In n).o 0 a = 0) :
    LocalField l Pr (fun n => (Hn n).L) (fun n ω x => bit (pr n ω (.inl x))) 1 (1 / 2) := by
  have hpt : ∀ n (t : Fin 3 → ℤ), projTorus (Hn n).L t = coordChart ((In n).o 0) t 0 := fun n t => by
    funext a
    change ((t a : ℤ) : ZMod (Hn n).L) = (In n).o 0 a + (((0 : ℤ) + t a : ℤ) : ZMod (Hn n).L)
    rw [ho, zero_add, zero_add]
  have h := localField_of_run (l := l) (Pr := Pr) (pr := pr) hpm hpr hL (b := fun _ => b) (p := 8 * b) (N := 0) (K := 0)
    (J := 1) (B := b) (by omega) one_pos (fun s _ => ⟨hb, le_rfl, dvd_rfl⟩)
    (hside.mono fun n hn s hs => by rw [Nat.lt_one_iff.mp hs]; exact hn)
    (g := fun n ω x => bit (ω (.inl x))) (M := 1)
    (fun n ω x => bit_le _)
    (.of_forall fun n x ω ω' h => by
      have h1 := h (.inl x) (show ResetGeom.torusLinfDist (Hn n).L x x ≤ 0 by
        simp [ResetGeom.torusLinfDist, ResetGeom.zmodDist])
      change bit (ω (.inl x)) = bit (ω' (.inl x))
      rw [h1])
    (.of_forall fun n t t' _ _ _ ω ω' h => by
      have h1 := h.sign 0 (dZ_le.mpr fun a => by simp)
      change bit (ω (.inl (projTorus (Hn n).L t))) = bit (ω' (.inl (projTorus (Hn n).L t')))
      rw [hpt, hpt, h1])
    (a₀ := fun _ => 1 / 2) (fun o => by
      refine (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr' ?_
      filter_upwards [hside, hL.eventually_ge_atTop (2 * (0 + 9 * b) + 8 * b)] with n hn hLn
      set t := repr0 (8 * b) (0 + 9 * b) o with ht
      have : NeZero (8 * b) := ⟨by omega⟩
      have hw : WindowOK (Hn n) t 0 0 1 := ⟨one_pos, fun s hs w hw a => by
        have h1 := dZ_le.mp hw a
        have h2 := ZMod.val_lt (o a - ((0 + 9 * b : ℕ) : ZMod (8 * b)))
        rw [Nat.lt_one_iff.mp hs, hn]
        have h4 : (0 - w a).natAbs ≤ 0 := h1
        have h5 : t a = ((0 + 9 * b : ℕ) : ℤ) + ((o a - ((0 + 9 * b : ℕ) : ZMod (8 * b))).val : ℤ) := rfl
        refine regAx_of_lt hb ?_ ?_ <;> omega⟩
      obtain ⟨Φ, h1, -, h3⟩ := exists_windowRule (I := In n) (t := t) (z₀ := 0) (N := 0) (J := 1) (b := fun _ => b)
      have h4 := h3 hw fun s hs => ⟨hb, by rw [Nat.lt_one_iff.mp hs]; exact hn⟩
      rw [← h1 fun ω => bit (ω (.inl (projTorus (Hn n).L t)))]
      have h5 : ∀ U, bit (Φ U (.inl (projTorus (Hn n).L t))) =
          {U : UIdx ⊕ ℕ → ℝ | U (.inl (.inl 0)) < 1 / 2}.indicator (fun _ => 1) U := fun U => by
        rw [hpt, (h4 U).sign 0 (dZ_le.mpr fun a => by simp)]
        by_cases h6 : U (.inl (.inl 0)) < 1 / 2
        · refine Eq.trans ?_ (indicator_of_mem (s := {U : UIdx ⊕ ℕ → ℝ | U (.inl (.inl 0)) < 1 / 2}) h6 _).symm; exact ite_eq_left (decide_eq_true h6)
        · refine Eq.trans ?_ (indicator_of_notMem (s := {U : UIdx ⊕ ℕ → ℝ | U (.inl (.inl 0)) < 1 / 2}) h6 _).symm; exact ite_eq_right (by simpa using h6)
      simp only [h5]
      have hm := measurePreserving_eval_infinitePi (fun _ : UIdx ⊕ ℕ => unif) (.inl (.inl 0))
      have hS : MeasurableSet {U : UIdx ⊕ ℕ → ℝ | U (.inl (.inl 0)) < 1 / 2} := hm.measurable measurableSet_Iio
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have h7 : unifLaw (UIdx ⊕ ℕ) {U : UIdx ⊕ ℕ → ℝ | U (.inl (.inl 0)) < 1 / 2} = unif {u : ℝ | u < 1 / 2} :=
        hm.measure_preimage (s := {u : ℝ | u < 1 / 2}) measurableSet_Iio.nullMeasurableSet
      rw [h7, unif_lt (by norm_num), ENNReal.toReal_ofReal (by norm_num)])
  have : NeZero (8 * b) := ⟨by omega⟩
  have h8 : (((8 * b : ℕ) : ℝ) ^ 3)⁻¹ * ∑' _ : Fin 3 → ZMod (8 * b), (1 / 2 : ℝ) = 1 / 2 := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_torus3 (8 * b), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  rwa [h8] at h

end

end Anderson3D.PrefixTree
