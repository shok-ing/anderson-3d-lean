import Anderson3D.GapAJoinForms
import Anderson3D.GapALegalFormSite
import Anderson3D.GapCFormDual

/-!
# Part A, prefix legality: the global port form at any step of a sweep

The comparison of the port forms at an arbitrary step instead of the sweep end. `n` is the number of steps done,
so the sequence may end inside a tile.

* `sharp_path`: dual (sharp) upper bound of the port form after `n` steps, for every charge on alive
  ports, from the entering stage boundary and the form records of the steps.
* `broad_path`: primal (broad) upper bound by the split energy, for every lattice function.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapALegalForm Anderson3D.GapAJoin
open AndersonTools TrialUpdates

noncomputable section

/-- Young inequality at one port. -/
lemma young_re {x a : ℂ} {c : ℝ} (hc : 0 < c) :
    2 * (star x * a).re ≤ c * ‖a‖ ^ 2 + c⁻¹ * ‖x‖ ^ 2 := by
  have h1 : (star x * a).re ≤ ‖x‖ * ‖a‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
  have h2 : 0 ≤ c * (‖a‖ - c⁻¹ * ‖x‖) ^ 2 := by positivity
  have h3 : c * (‖a‖ - c⁻¹ * ‖x‖) ^ 2 = c * ‖a‖ ^ 2 + c⁻¹ * ‖x‖ ^ 2 - 2 * (‖x‖ * ‖a‖) := by
    field_simp; ring
  linarith

/-- The fluctuation of the two ports at one site. -/
lemma pair_point {w q m : ℝ} (hw : 0 < w) (hq : 0 < q) (hwq : w + q = 1) (hm : 0 < m) (z₁ z₂ f₁ f₂ : ℂ) :
    let e := (w : ℂ) * f₁ + (q : ℂ) * f₂
    2 * (star z₁ * (f₁ - e) + star z₂ * (f₂ - e)).re - m * (w * ‖f₁ - e‖ ^ 2 + q * ‖f₂ - e‖ ^ 2) ≤
      m⁻¹ * (‖z₁‖ ^ 2 / w + ‖z₂‖ ^ 2 / q - ‖z₁ + z₂‖ ^ 2) := by
  intro e
  have hwc : (w : ℂ) = 1 - q := by rw [eq_sub_iff_add_eq]; exact_mod_cast hwq
  have h0 : (w : ℂ) * (f₁ - e) + (q : ℂ) * (f₂ - e) = 0 := by
    simp only [e]; rw [hwc]; ring
  have h1 := young_re (x := z₁ - w * (z₁ + z₂)) (a := f₁ - e) (mul_pos hm hw)
  have h2 := young_re (x := z₂ - q * (z₁ + z₂)) (a := f₂ - e) (mul_pos hm hq)
  have h3 : star (z₁ - w * (z₁ + z₂)) * (f₁ - e) + star (z₂ - q * (z₁ + z₂)) * (f₂ - e) =
      star z₁ * (f₁ - e) + star z₂ * (f₂ - e) := by
    have : star (z₁ - w * (z₁ + z₂)) * (f₁ - e) + star (z₂ - q * (z₁ + z₂)) * (f₂ - e) =
        star z₁ * (f₁ - e) + star z₂ * (f₂ - e) -
          star (z₁ + z₂) * ((w : ℂ) * (f₁ - e) + (q : ℂ) * (f₂ - e)) := by
      simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    rw [this, h0, mul_zero, sub_zero]
  have h4 : (m * w)⁻¹ * ‖z₁ - w * (z₁ + z₂)‖ ^ 2 + (m * q)⁻¹ * ‖z₂ - q * (z₁ + z₂)‖ ^ 2 =
      m⁻¹ * (‖z₁‖ ^ 2 / w + ‖z₂‖ ^ 2 / q - ‖z₁ + z₂‖ ^ 2) := by
    have hq' : q = 1 - w := by linarith
    have hw1 : (1 : ℝ) - w ≠ 0 := by rw [← hq']; exact hq.ne'
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
    subst hq'
    field_simp
    ring
  rw [← h3, Complex.add_re, ← h4]
  linarith

/-- **Dual bound of the duplicated form** from the one of the single form. -/
theorem twoPort_point {Ω : Type*} [Fintype Ω] {w q : ℝ} (hw : 0 < w) (hq : 0 < q) (hwq : w + q = 1)
    (p : Ω → ℝ) (F : Matrix Ω Ω ℝ) (hF : ∀ i j, F i j = F j i) (hp : ∀ i, 0 < p i)
    (hM : ∀ i, p i * ∑ j, F i j * p j = p i ^ 2) (z : Ω ⊕ Ω → ℂ) {X : ℝ}
    (hX : ∀ h : Ω → ℂ, 2 * (Traces.cInner (fun i => z (.inl i) + z (.inr i)) h).re -
      portDirichlet p F h ≤ X) (g : Ω ⊕ Ω → ℂ) :
    2 * (Traces.cInner z g).re - twoPortDirichlet w q p F g ≤
      X + ∑ i, (p i)⁻¹ ^ 2 * (‖z (.inl i)‖ ^ 2 / w + ‖z (.inr i)‖ ^ 2 / q -
        ‖z (.inl i) + z (.inr i)‖ ^ 2) := by
  obtain ⟨f₁, f₂, rfl⟩ : ∃ f₁ f₂ : Ω → ℂ, g = Sum.elim f₁ f₂ :=
    ⟨fun i => g (.inl i), fun i => g (.inr i), by funext x; cases x <;> rfl⟩
  have hdec := twoPort_dirichlet_decomp hw.le hq.le hwq p F hF f₁ f₂
  dsimp only at hdec
  have h1 := hX fun i => (w : ℂ) * f₁ i + (q : ℂ) * f₂ i
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset Ω)) =>
    pair_point hw hq hwq (pow_pos (hp i) 2) (z (.inl i)) (z (.inr i)) (f₁ i) (f₂ i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum] at h2
  have h3 : (Traces.cInner z (Sum.elim f₁ f₂)).re =
      (Traces.cInner (fun i => z (.inl i) + z (.inr i)) fun i => (w : ℂ) * f₁ i + (q : ℂ) * f₂ i).re +
      (∑ i, (star (z (.inl i)) * (f₁ i - ((w : ℂ) * f₁ i + (q : ℂ) * f₂ i)) +
        star (z (.inr i)) * (f₂ i - ((w : ℂ) * f₁ i + (q : ℂ) * f₂ i)))).re := by
    rw [← Complex.add_re]
    congr 1
    unfold Traces.cInner
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, star_add]; ring
  rw [hdec, h3]
  simp_rw [hM]
  simp_rw [inv_pow]
  linarith

/-- **Dual bound of a form at a prefix** from the one of the entering form. -/
theorem prefix_dual {Ω : Type*} [Fintype Ω] (Q : EnergySeq Ω) (hL : Q.Laws) {ε X : ℝ} (hε1 : ε < 1)
    (h2 : ∀ (a : ℝ) (f : Ω → ℂ), Q.D 0 ((a : ℂ) • f) = a ^ 2 * Q.D 0 f)
    (hΛ : ∀ f, |∑ k ∈ Finset.range Q.n, Q.stepRec k f| ≤ ε * Q.D 0 f) {z : Ω → ℂ}
    (hz : ∀ i ∉ Q.S Q.n, z i = 0) (hX : ∀ g, 2 * (Traces.cInner z g).re - Q.D 0 g ≤ X) (f : Ω → ℂ) :
    2 * (Traces.cInner z f).re - Q.D Q.n f ≤ (1 - ε)⁻¹ * X := by
  have h1ε : 0 < 1 - ε := by linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨g, hg, hD⟩ := (Q.traceRel_prefix hL Q.n le_rfl).2 f η hη
  have hin : Traces.cInner z g = Traces.cInner z f := by
    unfold Traces.cInner
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ Q.S Q.n
    · rw [hg i hi]
    · rw [hz i hi, star_zero, zero_mul, zero_mul]
  have h3 := hX (((1 - ε : ℝ) : ℂ) • g)
  rw [h2] at h3
  have h4 : Traces.cInner z (((1 - ε : ℝ) : ℂ) • g) = ((1 - ε : ℝ) : ℂ) * Traces.cInner z g := by
    unfold Traces.cInner
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h4, Complex.re_ofReal_mul, hin] at h3
  have h5 := (abs_le.mp (hΛ g)).1
  have h6 : 2 * (Traces.cInner z f).re - (1 - ε) * Q.D 0 g ≤ (1 - ε)⁻¹ * X := by
    rw [inv_mul_eq_div, le_div_iff₀ h1ε]
    linarith
  linarith

/-- **Primal bound of a form at a prefix.** -/
theorem prefix_primal {Ω : Type*} (Q : EnergySeq Ω) (hL : Q.Laws) (f : Ω → ℂ) :
    Q.D Q.n f ≤ Q.D 0 f + ∑ k ∈ Finset.range Q.n, Q.stepRec k f :=
  (Q.traceRel_prefix hL Q.n le_rfl).1 f f fun _ _ => rfl

section Path

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st0 : GlobalStageState H.L}
  {n : ℕ} {Ms : ℕ → MassState H.L} {ηp εp ε_L : ℝ}

/-- Facts at the entering stage boundary. -/
structure EntryPorts (P : ScaleParams) {H : HorizonConfig P} (st0 : GlobalStageState H.L) : Prop where
  b_pos : 0 < st0.t0 * st0.t
  p_pos : ∀ i ∈ st0.activeSet, 0 < st0.siteP i
  p_lo : ∀ i ∈ st0.activeSet, (P.c_r / P.C_A) ^ 2 ≤ st0.siteP i ^ 2
  p_hi : ∀ i ∈ st0.activeSet, st0.siteP i ≤ P.C_r / P.c_A
  mass : ∀ i : {i // i ∈ st0.activeSet},
    st0.siteP i.1 * ∑ j, st0.activeF i j * st0.siteP j.1 = st0.siteP i.1 ^ 2
  sym : ∀ i j, st0.activeF i j = st0.activeF j i

lemma entryPorts (hL : 3 ≤ H.L) (hleg : LegalStageBoundary P H η st0) : EntryPorts P st0 := by
  have ht : 0 < st0.t := by rw [hleg.t_eq]; exact H.clock_pos _
  have hCA : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  have hA0 : ∀ i ∈ st0.activeSet, 0 < ‖st0.siteA i‖ := fun i hi =>
    P.hcA_pos.trans_le (hleg.A_bounds i hi).1
  have hlo : ∀ i ∈ st0.activeSet, P.c_r / P.C_A ≤ st0.siteP i := fun i hi =>
    div_le_div₀ (P.hcr_pos.le.trans (hleg.r_bounds i hi).1) (hleg.r_bounds i hi).1 (hA0 i hi)
      (hleg.A_bounds i hi).2.1
  have h0 : 0 < P.c_r / P.C_A := div_pos P.hcr_pos hCA
  refine ⟨mul_pos (by rw [hleg.t0_eq]; exact H.clock_pos _) ht, fun i hi => h0.trans_le (hlo i hi),
    fun i hi => pow_le_pow_left₀ h0.le (hlo i hi) 2, fun i hi => ?_, ?_, activeF_symm hL st0 hleg.inv_left⟩
  · exact div_le_div₀ ((P.hcr_pos.le.trans (hleg.r_bounds i hi).1).trans (hleg.r_bounds i hi).2.1)
      (hleg.r_bounds i hi).2.1 P.hcA_pos (hleg.A_bounds i hi).1
  · exact portMass_eq_sq hL st0
      ((Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ hleg.inv_right)) ht.le
      (fun i hi => norm_pos_iff.1 (hA0 i hi)) hleg.exact_reset

/-- Sum of the charges at a site. -/
def pushZ {A : Finset (Torus3D H.L)} (z : {i // i ∈ A} ⊕ {i // i ∈ A} → ℂ) : Torus3D H.L → ℂ :=
  fun x => if hx : x ∈ A then z (.inl ⟨x, hx⟩) + z (.inr ⟨x, hx⟩) else 0

/-- The records are small relatively to the entering form. -/
lemma records_rel (hL : 3 ≤ H.L) (hleg : LegalStageBoundary P H η st0) (hne : st0.activeSet.Nonempty)
    (hS : StepPath st0.activeSet n Ms ηp εp) (hmt : (Ms 0).Matches st0) (ht : st0.t = (Ms 0).t)
    (hR : EnergyRecords P st0 n Ms P.C_broad ((P.c_r / P.C_A) ^ 2) ε_L) :
    (portEnergy st0.activeSet P.w P.q n Ms).Laws ∧
    (portEnergy st0.activeSet P.w P.q n Ms).D 0 =
      twoPortDirichlet P.w P.q (fun i => st0.siteP i.1) st0.activeF ∧
    (∀ f, |∑ k ∈ Finset.range n, (portEnergy st0.activeSet P.w P.q n Ms).stepRec k f| ≤
      ε_L * twoPortDirichlet P.w P.q (fun i => st0.siteP i.1) st0.activeF f) := by
  obtain ⟨N, M_ov, bd, Qa, Ra, Fa, δ, ε_a, hεa, hδ, hT, hovQ, hovR, hε⟩ := hR
  have hE := entryPorts hL hleg
  have hlaw := portEnergy_laws P.w P.q hS.massPath fun k hk i hi => (hS.A_p k hk i hi).2
  have h0 : (portEnergy st0.activeSet P.w P.q n Ms).D 0 =
      twoPortDirichlet P.w P.q (fun i => st0.siteP i.1) st0.activeF :=
    portForm_entry P.hw_pos.le P.hq0.le hmt (fun i hi => hS.mass₀ i hi) ht
  refine ⟨hlaw, h0, fun f => ?_⟩
  have hDnn : ∀ f, 0 ≤ portDirichlet (fun i : {i // i ∈ st0.activeSet} => st0.siteP i.1) st0.activeF f :=
    activeDirichlet_nonneg st0 fun i hi => (hE.p_pos i hi).le
  have hbdd := fun z hz => dualForm_bddAbove_of_lower_bound _ P.hcbroad_pos hDnn (fun z hz => by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ P.hcbroad_pos.le) (hleg.form_broad z hz).1
    have := mul_nonneg hE.b_pos.le (GapALegal.invLap_nonneg H.L (st0.zeroPadActive z))
    linarith) z hz
  have hm : 0 < (P.c_r / P.C_A) ^ 2 := pow_pos (div_pos P.hcr_pos (P.hcA_pos.trans_le P.hcA_le)) 2
  have hwq' : P.w ≤ P.q := by have := P.hwq; have := P.hq_lo; linarith
  have hCb : 0 < P.C_broad := P.hcbroad_pos.trans_le P.hcbroad_le
  obtain ⟨v, hv⟩ := two_port_split_le hne P.hw_pos hwq' P.hwq hE.b_pos hCb hm _ st0.activeF hE.sym
    (fun i => by rw [hE.mass i]; exact hE.p_lo i.1 i.2) hDnn hbdd
    (fun z hz => (hleg.form_broad z hz).2) f
  have hs0 : 0 ≤ (M_ov : ℝ) * ε_a + δ := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hεa) hδ
  have hD0 : 0 ≤ twoPortDirichlet P.w P.q (fun i : {i // i ∈ st0.activeSet} => st0.siteP i.1) st0.activeF f := by
    rw [← h0]; exact hlaw.nonneg 0 (Nat.zero_le _) f
  calc _ ≤ _ := (portEnergy st0.activeSet P.w P.q n Ms).records_le hE.b_pos.le hεa hT hovQ hovR f v
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hs0
    _ = ((M_ov * ε_a + δ) * (4 * P.C_broad + 2 / (P.w * (P.c_r / P.C_A) ^ 2))) *
        twoPortDirichlet P.w P.q (fun i => st0.siteP i.1) st0.activeF f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hε hD0

/-- **Sharp dual bound after `n` steps.** -/
theorem sharp_path (hL : 3 ≤ H.L) (hleg : LegalStageBoundary P H η st0) (hne : st0.activeSet.Nonempty)
    (hS : StepPath st0.activeSet n Ms ηp εp) (hmt : (Ms 0).Matches st0) (ht : st0.t = (Ms 0).t)
    (hεp : 0 ≤ εp) (hR : EnergyRecords P st0 n Ms P.C_broad ((P.c_r / P.C_A) ^ 2) ε_L) (hε1 : ε_L < 1)
    {z : {i // i ∈ st0.activeSet} ⊕ {i // i ∈ st0.activeSet} → ℂ}
    (hz : ∀ p ∉ portAlive st0.activeSet (Ms n), z p = 0) (hneut : ∑ p, z p = 0)
    (f : {i // i ∈ st0.activeSet} ⊕ {i // i ∈ st0.activeSet} → ℂ) :
    2 * (Traces.cInner z f).re - portForm st0.activeSet P.w P.q (Ms n) f ≤
      (1 - ε_L)⁻¹ * ((1 + εp) * (1 + st0.t ^ Freedman.kPar) *
          (∑ p, (portMu P.w P.q p)⁻¹ * ((massP (Ms n) (portSiteOf p))⁻¹ ^ 2 * ‖z p‖ ^ 2)) +
        P.C_sharp * st0.t * torusInvLap H.L (pushZ z)) := by
  obtain ⟨hlaw, h0, hΛ⟩ := records_rel hL hleg hne hS hmt ht hR
  have hE := entryPorts hL hleg
  have ht0 : 0 < st0.t := by rw [hleg.t_eq]; exact H.clock_pos _
  set Q := portEnergy st0.activeSet P.w P.q n Ms with hQ
  set p : {i // i ∈ st0.activeSet} → ℝ := fun i => st0.siteP i.1 with hp
  have hppos : ∀ i, 0 < p i := fun i => hE.p_pos i.1 i.2
  have hDnn : ∀ f, 0 ≤ portDirichlet p st0.activeF f :=
    activeDirichlet_nonneg st0 fun i hi => (hE.p_pos i hi).le
  let y : {i // i ∈ st0.activeSet} → ℂ := fun i => z (.inl i) + z (.inr i)
  have hy : ∑ i, y i = 0 := by
    rw [← hneut, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hpush : st0.zeroPadActive y = pushZ z := rfl
  have hX : ∀ h : {i // i ∈ st0.activeSet} → ℂ,
      2 * (Traces.cInner y h).re - portDirichlet p st0.activeF h ≤ st0.activeInvForm y := fun h =>
    le_csSup (dualForm_bddAbove_of_lower_bound _ P.hcbroad_pos hDnn (fun z hz => by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ P.hcbroad_pos.le) (hleg.form_broad z hz).1
      have := mul_nonneg hE.b_pos.le (GapALegal.invLap_nonneg H.L (st0.zeroPadActive z))
      linarith) y hy) ⟨h, rfl⟩
  have h1 := twoPort_point P.hw_pos P.hq0 P.hwq p st0.activeF hE.sym hppos hE.mass z hX
  have h2 := prefix_dual Q hlaw hε1 (by rw [h0]; exact twoPort_smul _ _ _ _) (by rw [h0]; exact hΛ)
    (z := z) hz (by rw [h0]; exact h1) f
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith)))
  have h3 := hleg.form_sharp y hy
  rw [hpush] at h3
  have htk : 0 ≤ st0.t ^ Freedman.kPar := Real.rpow_nonneg ht0.le _
  -- the entering diagonal in terms of the ports
  have h4 : (1 + st0.t ^ Freedman.kPar) * (∑ i, (p i)⁻¹ ^ 2 * ‖y i‖ ^ 2) +
      ∑ i, (p i)⁻¹ ^ 2 * (‖z (.inl i)‖ ^ 2 / P.w + ‖z (.inr i)‖ ^ 2 / P.q -
        ‖z (.inl i) + z (.inr i)‖ ^ 2) ≤
      (1 + st0.t ^ Freedman.kPar) *
        ∑ a, (portMu P.w P.q a)⁻¹ * ((st0.siteP (portSiteOf a))⁻¹ ^ 2 * ‖z a‖ ^ 2) := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 := pair_point P.hw_pos P.hq0 P.hwq (pow_pos (hppos i) 2) (z (.inl i)) (z (.inr i)) 0 0
    simp only [mul_zero, add_zero, sub_zero, Complex.zero_re, norm_zero] at h5
    norm_num at h5
    have h6 : (p i ^ 2)⁻¹ = (p i)⁻¹ ^ 2 := (inv_pow _ _).symm
    rw [h6] at h5
    change (1 + st0.t ^ Freedman.kPar) * ((p i)⁻¹ ^ 2 * ‖z (.inl i) + z (.inr i)‖ ^ 2) + _ ≤
      (1 + st0.t ^ Freedman.kPar) * (P.w⁻¹ * ((p i)⁻¹ ^ 2 * ‖z (.inl i)‖ ^ 2) +
        P.q⁻¹ * ((p i)⁻¹ ^ 2 * ‖z (.inr i)‖ ^ 2))
    have h7 : P.w⁻¹ * ((p i)⁻¹ ^ 2 * ‖z (.inl i)‖ ^ 2) + P.q⁻¹ * ((p i)⁻¹ ^ 2 * ‖z (.inr i)‖ ^ 2) =
        (p i)⁻¹ ^ 2 * ‖z (.inl i) + z (.inr i)‖ ^ 2 +
        (p i)⁻¹ ^ 2 * (‖z (.inl i)‖ ^ 2 / P.w + ‖z (.inr i)‖ ^ 2 / P.q -
          ‖z (.inl i) + z (.inr i)‖ ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [h7]
    nlinarith [mul_nonneg htk h5]
  have h8 : ∑ a, (portMu P.w P.q a)⁻¹ * ((st0.siteP (portSiteOf a))⁻¹ ^ 2 * ‖z a‖ ^ 2) ≤
      (1 + εp) * ∑ a, (portMu P.w P.q a)⁻¹ * ((massP (Ms n) (portSiteOf a))⁻¹ ^ 2 * ‖z a‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hmu : 0 ≤ (portMu P.w P.q a)⁻¹ := by
      cases a
      · exact (inv_pos.2 P.hw_pos).le
      · exact (inv_pos.2 P.hq0).le
    by_cases ha : a ∈ portAlive st0.activeSet (Ms n)
    · have hact := alive_act ha
      have h9 := hS.p_ratio hεp hact
      have hain : portSiteOf a ∈ st0.activeSet := by cases a <;> exact Subtype.property _
      rw [massP_eq hmt hain] at h9
      have h10 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h9 (sq_nonneg ‖z a‖)) hmu
      linarith
    · rw [hz a ha]; simp
  have h11 := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ 1 + st0.t ^ Freedman.kPar)
  change st0.activeInvForm y + _ ≤ _
  change st0.activeInvForm y ≤ (1 + st0.t ^ Freedman.kPar) * (∑ i, (p i)⁻¹ ^ 2 * ‖y i‖ ^ 2) + _ at h3
  linarith

/-- **Broad primal bound after `n` steps**, for every lattice function. -/
theorem broad_path (hL : 3 ≤ H.L) (hleg : LegalStageBoundary P H η st0) (hne : st0.activeSet.Nonempty)
    (hS : StepPath st0.activeSet n Ms ηp εp) (hmt : (Ms 0).Matches st0) (ht : st0.t = (Ms 0).t)
    (hR : EnergyRecords P st0 n Ms P.C_broad ((P.c_r / P.C_A) ^ 2) ε_L) (hε0 : 0 ≤ ε_L) (hε1 : ε_L ≤ 1)
    (f : {i // i ∈ st0.activeSet} ⊕ {i // i ∈ st0.activeSet} → ℂ) (v : Torus3D H.L → ℂ) :
    portForm st0.activeSet P.w P.q (Ms n) f ≤ 2 * (P.c_broad⁻¹ + (P.C_r / P.c_A) ^ 2) *
      ((∑ p, portMu P.w P.q p * ‖f p - v (portSiteOf p)‖ ^ 2) +
        (st0.t0 * st0.t)⁻¹ * torusGradNormSq H.L v) := by
  obtain ⟨hlaw, h0, hΛ⟩ := records_rel hL hleg hne hS hmt ht hR
  have hE := entryPorts hL hleg
  have h1 : portForm st0.activeSet P.w P.q (Ms n) f ≤
      twoPortDirichlet P.w P.q (fun i => st0.siteP i.1) st0.activeF f +
        ∑ k ∈ Finset.range n, (portEnergy st0.activeSet P.w P.q n Ms).stepRec k f := by
    have h := prefix_primal _ hlaw f
    rw [h0] at h; exact h
  have h2 := (abs_le.mp (hΛ f)).2
  obtain ⟨f₁, f₂, rfl⟩ : ∃ f₁ f₂ : {i // i ∈ st0.activeSet} → ℂ, f = Sum.elim f₁ f₂ :=
    ⟨fun i => f (.inl i), fun i => f (.inr i), by funext x; cases x <;> rfl⟩
  have hdec := twoPort_dirichlet_decomp P.hw_pos.le P.hq0.le P.hwq
    (fun i : {i // i ∈ st0.activeSet} => st0.siteP i.1) st0.activeF hE.sym f₁ f₂
  dsimp only at hdec
  simp_rw [hE.mass] at hdec
  set fb : {i // i ∈ st0.activeSet} → ℂ := fun i => (P.w : ℂ) * f₁ i + (P.q : ℂ) * f₂ i with hfb
  set D2 := twoPortDirichlet P.w P.q (fun i : {i // i ∈ st0.activeSet} => st0.siteP i.1) st0.activeF
    (Sum.elim f₁ f₂) with hD2
  set G := (st0.t0 * st0.t)⁻¹ * torusGradNormSq H.L v with hG
  have hG0 : 0 ≤ G := mul_nonneg (inv_pos.2 hE.b_pos).le (GapALegalForm.grad_nonneg v)
  have hDir : SweepCommit.dirichletFormC (fun i j : {i // i ∈ st0.activeSet} =>
      st0.siteP i.1 * st0.siteP j.1 * st0.activeF i j) = st0.activeDirichlet := rfl
  have h3 : st0.activeDirichlet fb ≤ P.c_broad⁻¹ * ((∑ i, ‖fb i - v i.1‖ ^ 2) + G) := by
    rw [← hDir]
    refine GapCForm.dirichlet_le_split hE.b_pos P.hcbroad_pos _ (fun i j => mul_nonneg
      (mul_nonneg (hE.p_pos i.1 i.2).le (hE.p_pos j.1 j.2).le) (norm_nonneg _))
      (fun i j => ?_) (fun z hz => (hleg.form_broad z hz).1) fb v
    change st0.siteP i.1 * st0.siteP j.1 * st0.activeF i j = st0.siteP j.1 * st0.siteP i.1 * st0.activeF j i
    rw [hE.sym i j]; ring
  -- variance decomposition at one site
  have h4 : ∀ i, P.w * ‖f₁ i - v i.1‖ ^ 2 + P.q * ‖f₂ i - v i.1‖ ^ 2 =
      ‖fb i - v i.1‖ ^ 2 + (P.w * ‖f₁ i - fb i‖ ^ 2 + P.q * ‖f₂ i - fb i‖ ^ 2) := by
    intro i
    have hq' : P.q = 1 - P.w := by linarith [P.hwq]
    simp only [hfb, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
    rw [hq']; ring
  set A := ∑ i, ‖fb i - v i.1‖ ^ 2 with hA
  set B := ∑ i, (P.w * ‖f₁ i - fb i‖ ^ 2 + P.q * ‖f₂ i - fb i‖ ^ 2) with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ =>
    add_nonneg (mul_nonneg P.hw_pos.le (sq_nonneg _)) (mul_nonneg P.hq0.le (sq_nonneg _))
  have h5 : ∑ p, portMu P.w P.q p * ‖(Sum.elim f₁ f₂ : _ ⊕ _ → ℂ) p - v (portSiteOf p)‖ ^ 2 = A + B := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, hA, hB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h4 i
  have h6 : ∑ i : {i // i ∈ st0.activeSet}, st0.siteP i.1 ^ 2 *
      (P.w * ‖f₁ i - fb i‖ ^ 2 + P.q * ‖f₂ i - fb i‖ ^ 2) ≤ (P.C_r / P.c_A) ^ 2 * B := by
    rw [hB, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hE.p_pos i.1 i.2).le (hE.p_hi i.1 i.2) 2)
      (add_nonneg (mul_nonneg P.hw_pos.le (sq_nonneg _)) (mul_nonneg P.hq0.le (sq_nonneg _)))
  have hD : D2 ≤ P.c_broad⁻¹ * (A + G) + (P.C_r / P.c_A) ^ 2 * B := by
    rw [hdec]; exact add_le_add h3 h6
  have hc0 : 0 ≤ P.c_broad⁻¹ := (inv_pos.2 P.hcbroad_pos).le
  have hp0 : 0 ≤ (P.C_r / P.c_A) ^ 2 := sq_nonneg _
  have hD' : D2 ≤ (P.c_broad⁻¹ + (P.C_r / P.c_A) ^ 2) * (A + B + G) := by
    nlinarith [mul_nonneg hc0 hB0, mul_nonneg hp0 (add_nonneg hA0 hG0)]
  have hR0 : 0 ≤ (P.c_broad⁻¹ + (P.C_r / P.c_A) ^ 2) * (A + B + G) :=
    mul_nonneg (add_nonneg hc0 hp0) (by linarith)
  have hfin : portForm st0.activeSet P.w P.q (Ms n) (Sum.elim f₁ f₂) ≤ (1 + ε_L) * D2 := by
    linarith [show (1 + ε_L) * D2 = D2 + ε_L * D2 by ring]
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_left hD' (by linarith : 0 ≤ 1 + ε_L), mul_nonneg (sub_nonneg.2 hε1) hR0]

end Path

end

end Anderson3D.OrdinaryTile.GapAPre
