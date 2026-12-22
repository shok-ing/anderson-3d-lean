import Anderson3D.DensHor
import Anderson3D.DensIface
import Anderson3D.DensEnd

/-!
# Site densities: one horizon of the finished run as a `Horizon`

`Rows.hz` turns one horizon `z` of the finished run into the data of the interface: seeds are the flips and the
private seeds, the active set and the damping are read off the stored records of the last stage, the frozen data
of index `l` are read off the stored records of stage `J l`. On the discard event the active set is empty.
`hz_bounds`, `hz_endpoint`, `hz_certified`, `hz_frozen` prove the clauses of the interface.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.TraceBridge
open AndersonTools

noncomputable section

open Classical in
lemma measurableSet_cell {S : Finset ℝ} {p : ℝ → Prop}
    (h : ∀ x y, Replay.sameCell S x y → (p x ↔ p y)) : MeasurableSet {x | p x} := by
  let c : ℝ → (S → Prop) := fun x s => (s : ℝ) < x
  have hc : Measurable c := Measurable.of_eval fun s => measurableSet_setOfPred.mp measurableSet_Ioi
  have e : {x | p x} = c ⁻¹' (c '' {x | p x}) := by
    ext x
    refine ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => ?_⟩
    exact (h y x fun s hs => iff_of_eq (congrFun hxy ⟨s, hs⟩)).mp hy
  rw [e]
  exact hc (Set.toFinite _).measurableSet

lemma measurable_cell {S : Finset ℝ} {f : ℝ → ℂ} (h : ∀ x y, Replay.sameCell S x y → f x = f y) :
    Measurable f := fun B _ => measurableSet_cell (p := fun x => f x ∈ B) fun x y hxy => by rw [h x y hxy]

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

namespace Rows

variable (R : Rows k)

/-- Sample of the signs `η` at the end and the seeds `a`. -/
abbrev smp (z : Hz k) (η : Torus3D z.H.L → Bool)
    (a : AuxSpace z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal) : z.Om :=
  fullReverseCouplingEquiv z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal (η, a)

lemma smp_sign (z : Hz k) (η a) : fullOmegaTrueSign (R.smp z η a) = η :=
  congrArg Prod.fst ((fullReverseCouplingEquiv z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal).left_inv (η, a))

/-- First and second mask on one horizon. -/
abbrev mV (co cc : ℝ) (z : Hz k) (n : ℕ) (f : (Torus3D z.H.L × Fin (z.H.m - 1)) → Bool) : Finset (Torus3D z.H.L) :=
  maskV z.P z.H (coreOfRun _ (R.geo z)) co cc n f

@[inherit_doc mV]
abbrev mY (co cc : ℝ) (z : Hz k) (n : ℕ) (ω : z.Om) : Finset (Torus3D z.H.L) :=
  maskY z.P z.H (coreOfRun _ (R.geo z)) co cc n ω

/-- The discard event of the masks. -/
def disc (co cc : ℝ) (z : Hz k) (ω : z.Om) : Prop := ∀ n, R.mY co cc z n ω = Finset.univ

open Classical in
/-- Final active set read off the stored records; empty on the discard event. -/
def endA (co cc : ℝ) (z : Hz k) (ω : z.Om) (E : ℝ) : Finset (Torus3D z.H.L) :=
  Finset.univ.filter fun i => ¬ R.disc co cc z ω ∧ (stRec z (R.T z) ω z.H.m E i).kind = .coupled

open Classical in
/-- Final damping divided by the clock, read off the stored records. -/
def endR (co cc : ℝ) (z : Hz k) (ω : z.Om) (E : ℝ) (i : Torus3D z.H.L) : ℂ :=
  if i ∈ R.endA co cc z ω E ∧ z.P.c_r / 2 ≤ (stRec z (R.T z) ω z.H.m E i).rStored.im ∧
      ‖(stRec z (R.T z) ω z.H.m E i).rStored‖ ≤ 2 * z.P.C_r then (stRec z (R.T z) ω z.H.m E i).rStored else 0

open Classical in
/-- **The horizon `z` as data of the interface**; `J l` is the frozen stage of index `l`. -/
def hz (co cc : ℝ) (J : ℕ → ℕ) (z : Hz k) : Horizon z.H.L where
  Aux := AuxSpace z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal
  fin := inferInstance
  w := auxWeight z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m (R.inp z).P_priv
  A η a := R.endA co cc z (R.smp z η a)
  r η a := R.endR co cc z (R.smp z η a)
  V n a := R.mV co cc z n a.1
  Y n η a := R.mY co cc z n (R.smp z η a)
  Af l η a E := Finset.univ.filter fun i => (stRec z (R.T z) (R.smp z η a) (J l) E i).kind = .coupled
  rf l η a E i := frozenR z.P (finRep (R.smp z η a) i) (stRec z (R.T z) (R.smp z η a) (J l) E i)

variable {R} {co cc : ℝ} {J : ℕ → ℕ} {z : Hz k}

lemma mem_endA {ω : z.Om} {E : ℝ} {i : Torus3D z.H.L} : i ∈ R.endA co cc z ω E ↔
    ¬ R.disc co cc z ω ∧ (stRec z (R.T z) ω z.H.m E i).kind = .coupled := by
  simp [endA]

lemma hz_bounds {C : ℝ} (h1 : 2 * z.P.C_r ≤ C) (h2 : 2 / z.P.c_κ ≤ C) : (R.hz co cc J z).Bounds C := by
  have hC : 0 ≤ C := by have := z.P.hcr_pos; have := z.P.hcr_le; linarith
  have hck : 0 < z.P.c_r := z.P.hcr_pos
  have hconst : ∀ ω i, ∀ x y, Replay.sameCell (siteCuts z (R.T z) ω z.H.m i) x y →
      stRec z (R.T z) ω z.H.m x i = stRec z (R.T z) ω z.H.m y i := fun ω i x y h =>
    stRec_const (R.hLocal z) ω z.H.m i h
  have hA : ∀ ω i, ∀ x y, Replay.sameCell (siteCuts z (R.T z) ω z.H.m i) x y →
      (i ∈ R.endA co cc z ω x ↔ i ∈ R.endA co cc z ω y) := fun ω i x y h => by
    simp only [endA, Finset.mem_filter, hconst ω i x y h]
  refine ⟨fun a => auxWeight_nonneg _ _ _ _ _ _ a, sum_auxWeight_eq_one _ _ _ _ _ _, fun η a E i hi => ?_,
    fun η a E i => ?_, fun η a E i => ?_, fun η a i => ?_, fun η a i => ?_, fun l η a E i hi => ?_,
    fun l η a E i => ((frozenR_bounds _ _ _).2).trans h2, fun l η a E i => (frozenR_bounds _ _ _).1⟩
  · exact ite_eq_right fun h => hi h.1
  · change ‖R.endR co cc z _ E i‖ ≤ C
    unfold endR; split_ifs with h
    · exact h.2.2.trans h1
    · rwa [norm_zero]
  · change 0 ≤ (R.endR co cc z _ E i).im
    unfold endR; split_ifs with h
    · linarith [h.2.1]
    · exact le_rfl
  · refine measurable_cell (S := siteCuts z (R.T z) (R.smp z η a) z.H.m i) fun x y h => ?_
    change R.endR co cc z _ x i = R.endR co cc z _ y i
    simp only [endR, hconst _ i x y h, hA _ i x y h]
  · exact measurableSet_cell (S := siteCuts z (R.T z) (R.smp z η a) z.H.m i) fun x y h => hA _ i x y h
  · change frozenR _ _ _ = 0
    unfold frozenR
    exact ite_eq_right fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)

lemma ae_cut (S : Finset ℝ) (u v : ℝ) :
    ∀ᵐ E ∂(volume.restrict (Ioo u v)), E ∈ Ioo u v ∧ E ∉ (S : Set ℝ) := by
  refine (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae ?_)
  exact measure_eq_zero_iff_ae_notMem.mp (S.finite_toSet.measure_zero _)

/-- At an energy off the final cuts and off the discard event the stored records of the last stage are those of
the final state, and no site is pending. -/
lemma final_eq (hp : PrecSmall z.P z.H) {C_V C_Y c_Y ζ θ : ℝ}
    (hM : MaskBounds (R.inp z) (R.geo z) co cc C_V C_Y c_Y ζ θ) (ω : z.Om) (hd : ¬ R.disc co cc z ω) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hnc : E ∉ (repairedFinalCuts z.P z.H z.S0 (R.inp z) ω : Set ℝ)) :
    (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).pendingSet = ∅ ∧
    (repairedFinalState z.P z.H z.S0 (R.inp z) ω E).activeSet = R.endA co cc z ω E ∧
    ∀ i, ((repairedFinalState z.P z.H z.S0 (R.inp z) ω E).site i).rStored =
      (stRec z (R.T z) ω z.H.m E i).rStored := by
  have hpend := ((hM.bad ω).resolve_left hd E hE hnc).1
  refine ⟨hpend, ?_, fun i => (stRec_eq (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z)
    (R.hSecond z) (R.dag z) (R.hDag z).mid ω z.H.m le_rfl hE hnc i).2.2⟩
  ext i
  have key := (fin_freeze (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
    (R.dag z) (R.hDag z).mid hp (fun _ _ => Finset.Subset.refl _) ω hE hnc hpend le_rfl (i := i)
    (fun j h1 h2 _ => absurd h2 (not_le.mpr h1))).1
  simp only [endA, Finset.mem_filter, Finset.mem_univ, true_and]
  exact key.trans ⟨fun h => ⟨hd, h⟩, fun h => h.2⟩

lemma hz_certified (hp : PrecSmall z.P z.H) {C_V C_Y c_Y ζ θ : ℝ}
    (hM : MaskBounds (R.inp z) (R.geo z) co cc C_V C_Y c_Y ζ θ) {n : ℕ} (hn : 1 ≤ n) (hL : 4 * n + 4 < z.H.L) :
    (R.hz co cc J z).Certified z.P.u z.P.v n := by
  intro η (a : AuxSpace z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal)
  filter_upwards [ae_cut (repairedFinalCuts z.P z.H z.S0 (R.inp z) (R.smp z η a)) z.P.u z.P.v] with E hE
  by_cases hd : R.disc co cc z (R.smp z η a)
  · exact fun i _ => Finset.mem_union_right _ (by change i ∈ R.mY co cc z n _; rw [hd n]; exact Finset.mem_univ i)
  · have h1 := ((hM.bad (R.smp z η a)).resolve_left hd E hE.1 hE.2).2 n hn hL
    rw [(final_eq hp hM _ hd hE.1 hE.2).2.1] at h1
    exact h1

lemma hz_frozen (hp : PrecSmall z.P z.H) {C_V C_Y c_Y ζ θ : ℝ}
    (hM : MaskBounds (R.inp z) (R.geo z) co cc C_V C_Y c_Y ζ θ) {l T : ℕ} (hj : J l < z.H.m)
    (hth : ∀ i, J l < i → i ≤ z.H.m → z.H.clock i ≤ thOrd co l ∧ z.H.clock i ≤ thClr cc l)
    (herr : freezeErr z (J l) ≤ 1 / l) (hT : cellMax k z.σ (J l) ≤ T) :
    (R.hz co cc J z).Frozen z.P.u z.P.v l T := by
  constructor
  · intro η (a : AuxSpace z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal)
    filter_upwards [ae_cut (repairedFinalCuts z.P z.H z.S0 (R.inp z) (R.smp z η a)) z.P.u z.P.v] with E hE i hi
    have hd : ¬ R.disc co cc z (R.smp z η a) := fun hd => hi (Finset.mem_union_right _ (by
      change i ∈ R.mY co cc z l _; rw [hd l]; exact Finset.mem_univ i))
    obtain ⟨-, f2, f3⟩ := final_eq hp hM _ hd hE.1 hE.2
    obtain ⟨g1, g2⟩ := R.stage_freezing z hp hM (R.smp z η a) hE.1 hE.2 hj.le hth hi
    rw [f2] at g1 g2
    have e1 : i ∈ (R.hz co cc J z).A η a E ↔ i ∈ (R.hz co cc J z).Af l η a E := by
      refine g1.trans ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    refine ⟨e1, ?_⟩
    by_cases hiA : i ∈ (R.hz co cc J z).A η a E
    · have h3 := (g2 hiA).trans herr
      rw [f3 i] at h3
      have hleg := (repairedFinal_legal z.P z.H z.S0 (R.inp z) (R.smp z η a) hE.1 hE.2)
      have hiA' : i ∈ (repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).activeSet := by rw [f2]; exact hiA
      have h4 := hleg.2.r_bounds i hiA'
      have h5 := hleg.2.stored_prec i hiA'
      rw [f3 i, hleg.2.t_eq, hleg.1] at h5
      have h6 := (PrecSmall.at (hp := hp) z.H.m).1
      have h7 := (Complex.abs_im_le_norm _).trans h5
      rw [Complex.sub_im] at h7
      have h8 : (R.hz co cc J z).r η a E i = (stRec z (R.T z) (R.smp z η a) z.H.m E i).rStored := by
        refine ite_eq_left ⟨hiA, by linarith [(abs_le.mp h7).1, h4.1], ?_⟩
        have h9 := norm_sub_norm_le (stRec z (R.T z) (R.smp z η a) z.H.m E i).rStored
          ((repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).site i).rExact
        have := z.P.hcr_pos; have := z.P.hcr_le
        linarith [h4.2.2]
      rw [h8]; exact h3
    · have hB := hz_bounds (R := R) (co := co) (cc := cc) (J := J) (z := z) (le_max_left _ (2 / z.P.c_κ))
        (le_max_right _ _)
      rw [hB.r_off η a E i hiA, hB.rf_off l η a E i (fun h => hiA (e1.mpr h)), sub_zero, norm_zero]
      positivity
  · intro η (a : AuxSpace z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal) i
    refine ⟨siteCuts z (R.T z) (R.smp z η a) (J l) i, ?_, fun x y h => ?_⟩
    · exact_mod_cast (R.siteCuts_card_le z (R.smp z η a) ⟨J l, hj⟩ i).trans hT
    · have h1 := stRec_const (T := R.T z) (R.hLocal z) (R.smp z η a) (J l) i h
      refine ⟨?_, ?_⟩
      · simp only [hz, Finset.mem_filter, h1]
      · change frozenR _ _ _ = frozenR _ _ _; rw [h1]

lemma hz_endpoint (hp : PrecSmall z.P z.H) {C_V C_Y c_Y ζ θ : ℝ}
    (hM : MaskBounds (R.inp z) (R.geo z) co cc C_V C_Y c_Y ζ θ)
    (hs : 8 * z.H.clock z.H.m ^ (5000 : ℕ) ≤ z.P.c_r) :
    (R.hz co cc J z).Endpoint z.σ (z.H.clock z.H.m) z.P.u z.P.v (z.P.c_r / 2) (2 * z.P.C_U) := by
  intro η (a : AuxSpace z.H.L z.H.m (R.inp z).PrivCoord (R.inp z).PrivVal)
  filter_upwards [ae_cut (repairedFinalCuts z.P z.H z.S0 (R.inp z) (R.smp z η a)) z.P.u z.P.v] with E hE
  by_cases hd : R.disc co cc z (R.smp z η a)
  · have h0 : ∀ i, i ∉ (R.hz co cc J z).A η a E := fun i hi => (mem_endA.mp hi).1 hd
    exact ⟨fun i hi => absurd hi (h0 i), fun ⟨i, hi⟩ => absurd hi (h0 i)⟩
  obtain ⟨f1, f2, f3⟩ := final_eq hp hM _ hd hE.1 hE.2
  have hleg := repairedFinal_legal z.P z.H z.S0 (R.inp z) (R.smp z η a) hE.1 hE.2
  have hev := repairedFinal_evalE z.P z.H z.S0 (R.inp z) (R.smp z η a) hE.1 hE.2
  have ht := z.H.clock_pos z.H.m
  have hcr := z.P.hcr_pos
  have hAeq : (R.hz co cc J z).A η a E = R.endA co cc z (R.smp z η a) E := rfl
  have key : ∀ i ∈ R.endA co cc z (R.smp z η a) E,
      (R.hz co cc J z).r η a E i = (stRec z (R.T z) (R.smp z η a) z.H.m E i).rStored ∧
      z.P.c_r / 2 ≤ ((R.hz co cc J z).r η a E i).im ∧
      ‖(R.hz co cc J z).r η a E i -
        ((repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).site i).rExact‖ ≤ z.P.c_r / 8 := by
    intro i hi
    have hiA' : i ∈ (repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).activeSet := by rw [f2]; exact hi
    have h4 := hleg.2.r_bounds i hiA'
    have h5 := hleg.2.stored_prec i hiA'
    rw [f3 i, hleg.2.t_eq, hleg.1] at h5
    have h7 := (Complex.abs_im_le_norm _).trans h5
    rw [Complex.sub_im] at h7
    have h9 := norm_sub_norm_le (stRec z (R.T z) (R.smp z η a) z.H.m E i).rStored
      ((repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E).site i).rExact
    have := z.P.hcr_le
    have g1 : z.P.c_r / 2 ≤ (stRec z (R.T z) (R.smp z η a) z.H.m E i).rStored.im := by
      linarith [(abs_le.mp h7).1, h4.1]
    have h8 : (R.hz co cc J z).r η a E i = (stRec z (R.T z) (R.smp z η a) z.H.m E i).rStored :=
      ite_eq_left ⟨hi, g1, by linarith [h4.2.2]⟩
    refine ⟨h8, by rw [h8]; exact g1, by rw [h8]; linarith⟩
  refine ⟨fun i hi => (key i hi).2.1, fun _ => ?_⟩
  have hleg' : LegalStageBoundary z.P z.H η (repairedFinalState z.P z.H z.S0 (R.inp z) (R.smp z η a) E) :=
    Eq.mp (congrArg (fun s => LegalStageBoundary z.P z.H s _) (R.smp_sign z η a)) hleg.2
  obtain ⟨e1, -, -, e4, e5, e6, e7⟩ := legal_endpoint_implies_realize z.P z.H _ _ hleg' hleg.1 f1
  rw [hev] at e5 e6
  rw [f2] at e1 e4 e5 e6 e7
  refine endpoint_perturb (show (torusHam3DOf z.H.L z.σ η).IsHermitian by
    rw [torusHam3DOf_eq_torusHam3D]; exact Operator.torusHam3D_isHermitian _ _ _) E (A := R.endA co cc z (R.smp z η a) E)
    (s := z.P.c_r * z.H.clock z.H.m) (by positivity)
    e5 e6 e1 (fun i hi => ?_) e4 (fun i hi => ?_) e7
  · rw [(hz_bounds (R := R) (co := co) (cc := cc) (J := J) (z := z) (le_max_left _ (2 / z.P.c_κ))
        (le_max_right _ _)).r_off η a E i hi, mul_zero]
  · have h1 := (key i hi).2.2
    rw [ite_eq_left (show i ∈ R.endA co cc z (R.smp z η a) E from hi), ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith

end Rows

end

end Anderson3D.Dens
