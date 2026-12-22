import Anderson3D.DensDecomp
import Anderson3D.DensInst

/-!
# Site densities: the difference tested in the energy, for one sample

`sample_weak` : bound of `Σ_x |∫ ψ wdiff_x|` for one sample of signs and seeds, by the sizes of two masks and the
level tail `lvl` of `Im R_ii`; `sample_ui` : the same for `Σ_x ∫ |wdiff_x| 1{|wdiff_x| > 2 c K}`.

-/

namespace Anderson3D.Dens

open scoped BigOperators Matrix ContDiff
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator
open AndersonTools

noncomputable section

/-- Level tail of `Im R_ii` on `(u, v)` for one configuration. -/
def lvl (L : ℕ) [NeZero L] (σ t u v K : ℝ) (η : Torus3D L → Bool) (i : Torus3D L) : ℝ :=
  ∫ E in Ioo u v, if K < qT L σ t η i E then qT L σ t η i E else 0

lemma integral_add3 {μ : Measure ℝ} {f g h : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ E, (f E + g E + h E) ∂μ = (∫ E, f E ∂μ) + (∫ E, g E ∂μ) + ∫ E, h E ∂μ := by
  rw [← integral_add hf hg]; exact integral_add (hf.add hg) hh

lemma integral_add4 {μ : Measure ℝ} {f g h k : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hk : Integrable k μ) : ∫ E, (f E + g E + h E + k E) ∂μ =
      (∫ E, f E ∂μ) + (∫ E, g E ∂μ) + (∫ E, h E ∂μ) + ∫ E, k E ∂μ := by
  rw [← integral_add3 hf hg hh]; exact integral_add ((hf.add hg).add hh) hk

section Lvl

variable {L : ℕ} [NeZero L] {σ t u v K : ℝ} (ht : 0 < t) (η : Torus3D L → Bool) (i : Torus3D L)

include ht in
lemma lvl_integrableOn : IntegrableOn (fun E => if K < qT L σ t η i E then qT L σ t η i E else 0) (Ioo u v) volume :=
  Integrable.mono (qT_integrableOn L σ ht η i u v)
    (Measurable.ite (measurableSet_lt measurable_const (qT_continuous L σ ht η i).measurable)
      (qT_continuous L σ ht η i).measurable measurable_const).aestronglyMeasurable
    (ae_of_all _ fun E => by
      have h0 := qT_nonneg L σ ht η i E
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _)

include ht in
lemma lvl_nonneg : 0 ≤ lvl L σ t u v K η i :=
  integral_nonneg fun E => by
    dsimp only; split_ifs
    · exact qT_nonneg L σ ht η i E
    · exact le_rfl

variable (M : Finset (Torus3D L)) (S : Torus3D L → Finset ℝ) (Δ : ℝ) (j : Torus3D L)

include ht in
lemma badq_integrableOn : IntegrableOn (fun E => badI M S Δ j E * qT L σ t η i E) (Ioo u v) volume :=
  Integrable.mono (qT_integrableOn L σ ht η i u v)
    ((badI_measurable M S Δ j).mul (qT_continuous L σ ht η i).measurable).aestronglyMeasurable
    (ae_of_all _ fun E => by
      rw [norm_mul, Real.norm_of_nonneg (badI_nonneg _ _ _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (badI_le_one _ _ _ _ _))

include ht in
/-- (2.c) for one sample. -/
lemma badq_le (huv : u ≤ v) (hK : 0 ≤ K) {T : ℕ} (hS : (S j).card ≤ T) (hΔ : 0 ≤ Δ) :
    ∫ E in Ioo u v, badI M S Δ j E * qT L σ t η i E ≤
      (if j ∈ M then Real.pi else 0) + K * (T * (2 * Δ)) + lvl L σ t u v K η i := by
  have hl := lvl_nonneg (u := u) (v := v) (K := K) (σ := σ) ht η i
  by_cases hj : j ∈ M
  · have e : ∀ E, badI M S Δ j E = 1 := fun E => by unfold badI; rw [ite_eq_left hj]
    simp only [e, one_mul]
    rw [ite_eq_left hj]
    have := qT_setIntegral_le L σ ht η i huv
    have : 0 ≤ K * (T * (2 * Δ)) := by positivity
    linarith
  · have e : ∀ E, badI M S Δ j E = (nearCut (S j) Δ).indicator (fun _ => 1) E := fun E => by
      unfold badI; rw [ite_eq_right hj]
    rw [ite_eq_right hj, zero_add]
    have hv : volume (nearCut (S j) Δ) ≤ ENNReal.ofReal (T * (2 * Δ)) :=
      (nearCut_volume _ _).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)))
    have hvt : volume (nearCut (S j) Δ) < ⊤ := hv.trans_lt ENNReal.ofReal_lt_top
    have hi : Integrable (fun E => K * (nearCut (S j) Δ).indicator (fun _ => (1 : ℝ)) E) volume :=
      ((integrable_indicator_iff (nearCut_measurable _ _)).mpr (integrableOn_const hvt.ne)).const_mul K
    calc ∫ E in Ioo u v, badI M S Δ j E * qT L σ t η i E
        ≤ ∫ E in Ioo u v, (K * (nearCut (S j) Δ).indicator (fun _ => (1 : ℝ)) E +
            if K < qT L σ t η i E then qT L σ t η i E else 0) := by
          refine setIntegral_mono (badq_integrableOn ht η i M S Δ j) (hi.integrableOn.add (lvl_integrableOn ht η i))
            fun E => ?_
          dsimp only
          rw [e]
          have h0 := qT_nonneg L σ ht η i E
          by_cases h : E ∈ nearCut (S j) Δ
          · rw [indicator_of_mem h]
            split_ifs with h2
            · linarith
            · linarith
          · rw [indicator_of_notMem h]
            split_ifs
            · linarith
            · linarith
      _ = (∫ E in Ioo u v, K * (nearCut (S j) Δ).indicator (fun _ => (1 : ℝ)) E) + lvl L σ t u v K η i :=
          integral_add hi.integrableOn (lvl_integrableOn ht η i)
      _ ≤ K * (T * (2 * Δ)) + lvl L σ t u v K η i := by
          refine add_le_add ?_ le_rfl
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ hK
          rw [integral_indicator_const _ (nearCut_measurable _ _), smul_eq_mul, mul_one]
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
          exact (Measure.restrict_apply_le _ _).trans hv

end Lvl

namespace Horizon

variable {L : ℕ} [NeZero L] {Rh : Horizon L} {σ t u v c_W C_W C_U ε : ℝ}

lemma wdiff_measurable (hB : Rh.Bounds C_W) (ht : 0 < t) (η : Torus3D L → Bool) (a : Rh.Aux)
    (π : Torus3D L → Torus3D L) (x : Torus3D L) : Measurable fun E => Rh.wdiff σ t η a π E x := by
  unfold wdiff
  refine Measurable.ite ((hB.A_meas η a x).inter (hB.A_meas η a (π x))) ?_ measurable_const
  simp only [dres_end, ← dres_R_eq]
  exact (dres_measurable _ (fun i => (hB.r_meas η a i).const_mul _) _ _).sub
    (dres_continuous (torusHam_herm L σ η) (fun _ => by simpa using ht) _ _).measurable

/-- Sum over the torus of one bad term. -/
lemma sum_badq_le (ht : 0 < t) (huv : u ≤ v) (η : Torus3D L → Bool) (M : Finset (Torus3D L))
    {S : Torus3D L → Finset ℝ} {K Δ : ℝ} (hK : 0 ≤ K) {T : ℕ} (hS : ∀ i, (S i).card ≤ T) (hΔ : 0 ≤ Δ)
    {f g : Torus3D L → Torus3D L} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∑ x, ∫ E in Ioo u v, badI M S Δ (f x) E * qT L σ t η (g x) E ≤
      Real.pi * M.card + Fintype.card (Torus3D L) * (K * (T * (2 * Δ))) + ∑ i, lvl L σ t u v K η i := by
  refine (Finset.sum_le_sum fun x _ => badq_le ht η (g x) M S Δ (f x) huv hK (hS _) hΔ).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e1 : ∑ x, (if f x ∈ M then Real.pi else 0) = Real.pi * M.card := by
    rw [(Finite.injective_iff_bijective.mp hf).sum_comp fun y => if y ∈ M then Real.pi else 0]
    simp [mul_comm]
  have e2 : ∑ x, lvl L σ t u v K η (g x) = ∑ i, lvl L σ t u v K η i :=
    (Finite.injective_iff_bijective.mp hg).sum_comp fun y => lvl L σ t u v K η y
  rw [e1, e2]

lemma uvE_integrableOn (ht : 0 < t) (e : ℝ) (n : ℕ) (η : Torus3D L → Bool) (a : Rh.Aux) :
    IntegrableOn (Rh.uvE σ t e c_W C_W C_U ε n η a) (Ioo u v) volume := by
  unfold uvE
  exact (integrableOn_const (by simp)).add
    ((integrable_finsetSum _ fun b _ => qT_integrableOn L σ ht η b u v).const_mul _)

lemma uvE_integral (ht : 0 < t) (huv : u ≤ v) (hc : 0 < c_W) (hC : 0 ≤ C_W) (e : ℝ) (n : ℕ) (η : Torus3D L → Bool)
    (a : Rh.Aux) : ∫ E in Ioo u v, Rh.uvE σ t e c_W C_W C_U ε n η a E ≤
      (v - u) * (Fintype.card (Torus3D L) * (2 * ε * cQ σ e c_W C_W C_U ^ n)) +
        18 * (1 + (C_W + 2) * (C_W + 1)) / c_W * (Real.pi * (Rh.mask n η a).card) := by
  have h0 : IntegrableOn (fun _ : ℝ => (Fintype.card (Torus3D L) : ℝ) * (2 * ε * cQ σ e c_W C_W C_U ^ n)) (Ioo u v) volume :=
    integrableOn_const (by simp)
  have h1 : IntegrableOn (fun E => ∑ b ∈ Rh.mask n η a, qT L σ t η b E) (Ioo u v) volume :=
    integrable_finsetSum _ fun b _ => qT_integrableOn L σ ht η b u v
  unfold uvE
  rw [integral_add h0 (h1.const_mul _), setIntegral_const, integral_const_mul,
    integral_finsetSum _ fun b _ => qT_integrableOn L σ ht η b u v]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [smul_eq_mul]
    congr 1
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  · refine (Finset.sum_le_sum fun b _ => qT_setIntegral_le L σ ht η b huv).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Per-sample weak bound.** `B` bounds `ψ`; the last term carries the small factor `t`. -/
theorem sample_weak (hB : Rh.Bounds C_W) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c_W)
    (hC : 0 ≤ C_W) (hCU : 0 ≤ C_U) (huv : u < v) {e : ℝ} (he : ∀ E ∈ Ioo u v, |E| ≤ e) {n l T N : ℕ} (hn : 1 ≤ n)
    (hN : 1 ≤ N) (hE : Rh.Endpoint σ t u v c_W C_U) (hCe : Rh.Certified u v n) (hF : Rh.Frozen u v l T)
    {K : ℝ} (hK : 0 ≤ K) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ioo u v)
    {B : ℝ} (hBψ : ∀ E, ‖ψ E‖ ≤ B) (η : Torus3D L → Bool) (a : Rh.Aux) {π : Torus3D L → Torus3D L}
    (hπ : Function.Injective π) :
    ∑ x, ‖∫ E, ψ E * Rh.wdiff σ t η a π E x‖ ≤
      B * ((v - u) * (Fintype.card (Torus3D L) * (2 * ε * cQ σ e c_W C_W C_U ^ n)) +
          18 * (1 + (C_W + 2) * (C_W + 1)) / c_W * (Real.pi * (Rh.mask n η a).card) +
        ((C_W + 2) * ε⁻¹) ^ 2 * (1 / l * (Fintype.card (Torus3D L) * Real.pi)) +
        (2 * ((C_W + 2) * (C_W + 1) * ε⁻¹) + ((C_W + 2) * ε⁻¹) ^ 2 * (2 * C_W)) *
          (Real.pi * (Rh.mask l η a).card + Fintype.card (Torus3D L) * (K * (T * (2 * ((v - u) / N)))) +
            ∑ i, lvl L σ t u v K η i)) +
      Fintype.card (Torus3D L) * (t * (C_W + 1) *
        ∑ k ∈ Finset.range (N + 1), cTest fun E => ψ E * (mesh u ((v - u) / N) k E : ℂ)) := by
  set Δ := (v - u) / N with hΔd
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hΔ : 0 < Δ := div_pos (sub_pos.mpr huv) hN0
  have hNΔ : u + N * Δ = v := by rw [hΔd]; field_simp; ring
  choose S hS1 hS2 using fun i => hF.cells η a i
  set H := torusHam3DOf L σ η
  have hH : H.IsHermitian := torusHam_herm L σ η
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBψ 0)
  let W : ℕ → Torus3D L → ℝ → ℂ := fun k x E => dres H (dV t ε (Rh.rf l η a (u + k * Δ))) E x (π x) -
    dres H (fun _ => Complex.I * (t : ℂ)) E x (π x)
  have hWc : ∀ k x, Continuous (W k x) := fun k x =>
    (dres_continuous hH (fun i => by
      rw [dV_im]; have := mul_nonneg ht.le (hB.rf_im l η a (u + k * Δ) i); have := mul_pos hε ht; linarith) _ _).sub
    (dres_continuous hH (fun _ => by simpa using ht) _ _)
  let β : Torus3D L → ℕ → ℂ := fun x k => Rh.labE l η a π x (u + k * Δ)
  let g : Torus3D L → ℝ → ℂ := fun x E => Rh.wdiff σ t η a π E x -
    ∑ k ∈ Finset.range (N + 1), β x k * ((mesh u Δ k E : ℂ) * W k x E)
  let er : ℝ → ℝ := Rh.errE σ t e c_W C_W C_U ε Δ n l η a S π
  have hmc : ∀ k, Continuous fun E => (mesh u Δ k E : ℂ) := fun k =>
    Complex.continuous_ofReal.comp (mesh_contDiff u Δ k).continuous
  have hgm : ∀ x, Measurable (g x) := fun x => (wdiff_measurable hB ht η a π x).sub
    (continuous_finsetSum _ fun k _ => continuous_const.mul ((hmc k).mul (hWc k x))).measurable
  -- the error at almost every energy
  have hae : ∀ᵐ E ∂(volume.restrict (Ioo u v)), ∑ x, ‖g x E‖ ≤ er E := by
    filter_upwards [hE η a, hCe η a, hF.close η a, ae_restrict_mem measurableSet_Ioo] with E h1 h2 h3 h4
    exact wdiff_sum_le hB ht ht1 hε hε1 hc hC hCU (he E h4) hΔ h4.1.le (by rw [hNΔ]; exact h4.2.le) hn h1 h2 h3 hS2 hπ
  -- integrability of the error
  set M := Rh.mask l η a
  have bq := fun i j => badq_integrableOn (u := u) (v := v) (σ := σ) ht η i M S Δ j
  have hq := fun i => qT_integrableOn L σ ht η i u v
  have her2 : IntegrableOn (fun E => ∑ x, (badI M S Δ x E + badI M S Δ (π x) E) *
      (qT L σ t η x E + qT L σ t η (π x) E)) (Ioo u v) volume :=
    integrable_finsetSum _ fun x _ => (((bq x x).add (bq (π x) x)).add ((bq x (π x)).add (bq (π x) (π x)))).congr
      (ae_of_all _ fun E => by simp only [Pi.add_apply]; ring)
  have her3 : IntegrableOn (fun E => ∑ i, (1 / l + 2 * C_W * badI M S Δ i E) * qT L σ t η i E) (Ioo u v) volume :=
    integrable_finsetSum _ fun i _ => (((hq i).const_mul (1 / l)).add ((bq i i).const_mul (2 * C_W))).congr
      (ae_of_all _ fun E => by simp only [Pi.add_apply]; ring)
  have her : IntegrableOn er (Ioo u v) volume :=
    ((uvE_integrableOn ht e n η a).add (her2.const_mul _)).add (her3.const_mul _)
  -- integral of the error
  set Wb := Real.pi * (M.card : ℝ) + Fintype.card (Torus3D L) * (K * (T * (2 * Δ))) + ∑ i, lvl L σ t u v K η i
  have sb := fun {f g : Torus3D L → Torus3D L} (hf : Function.Injective f) (hg : Function.Injective g) =>
    sum_badq_le (σ := σ) (S := S) ht huv.le η M hK hS1 hΔ.le hf hg
  have hid : Function.Injective (id : Torus3D L → Torus3D L) := Function.injective_id
  have hi2 : ∫ E in Ioo u v, ∑ x, (badI M S Δ x E + badI M S Δ (π x) E) * (qT L σ t η x E + qT L σ t η (π x) E) ≤
      4 * Wb := by
    rw [integral_finsetSum _ fun x _ => (((bq x x).add (bq (π x) x)).add ((bq x (π x)).add (bq (π x) (π x)))).congr
      (ae_of_all _ fun E => by simp only [Pi.add_apply]; ring)]
    have e1 : ∀ x, ∫ E in Ioo u v, (badI M S Δ x E + badI M S Δ (π x) E) * (qT L σ t η x E + qT L σ t η (π x) E) =
        ((∫ E in Ioo u v, badI M S Δ x E * qT L σ t η x E) + ∫ E in Ioo u v, badI M S Δ x E * qT L σ t η (π x) E) +
        ((∫ E in Ioo u v, badI M S Δ (π x) E * qT L σ t η x E) +
          ∫ E in Ioo u v, badI M S Δ (π x) E * qT L σ t η (π x) E) := fun x => by
      rw [← add_assoc, ← integral_add4 (bq x x) (bq (π x) x) (bq x (π x)) (bq (π x) (π x))]
      exact integral_congr_ae (ae_of_all _ fun E => by dsimp only; ring)
    simp_rw [e1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := sb hid hid; have := sb hid hπ; have := sb hπ hid; have := sb hπ hπ
    simp only [id] at *
    linarith
  have hi3 : ∫ E in Ioo u v, ∑ i, (1 / l + 2 * C_W * badI M S Δ i E) * qT L σ t η i E ≤
      1 / l * (Fintype.card (Torus3D L) * Real.pi) + 2 * C_W * Wb := by
    rw [integral_finsetSum _ fun i _ => (((hq i).const_mul (1 / l)).add ((bq i i).const_mul (2 * C_W))).congr
      (ae_of_all _ fun E => by simp only [Pi.add_apply]; ring)]
    have e1 : ∀ i, ∫ E in Ioo u v, (1 / l + 2 * C_W * badI M S Δ i E) * qT L σ t η i E =
        1 / l * (∫ E in Ioo u v, qT L σ t η i E) + 2 * C_W * ∫ E in Ioo u v, badI M S Δ i E * qT L σ t η i E :=
      fun i => by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hq i).const_mul _) ((bq i i).const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun E => by dsimp only; ring)
    simp_rw [e1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left (sb hid hid) (mul_nonneg zero_le_two hC))
    refine (Finset.sum_le_sum fun i _ => qT_setIntegral_le L σ ht η i huv.le).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hera : ∫ E in Ioo u v, er E ≤ (v - u) * (Fintype.card (Torus3D L) * (2 * ε * cQ σ e c_W C_W C_U ^ n)) +
      18 * (1 + (C_W + 2) * (C_W + 1)) / c_W * (Real.pi * (Rh.mask n η a).card) +
      ((C_W + 2) * ε⁻¹) ^ 2 * (1 / l * (Fintype.card (Torus3D L) * Real.pi)) +
      (2 * ((C_W + 2) * (C_W + 1) * ε⁻¹) + ((C_W + 2) * ε⁻¹) ^ 2 * (2 * C_W)) * Wb := by
    have e1 : ∫ E in Ioo u v, er E = (∫ E in Ioo u v, Rh.uvE σ t e c_W C_W C_U ε n η a E) +
        (C_W + 2) * (C_W + 1) * ε⁻¹ / 2 * (∫ E in Ioo u v, ∑ x, (badI M S Δ x E + badI M S Δ (π x) E) *
          (qT L σ t η x E + qT L σ t η (π x) E)) +
        ((C_W + 2) * ε⁻¹) ^ 2 * ∫ E in Ioo u v, ∑ i, (1 / l + 2 * C_W * badI M S Δ i E) * qT L σ t η i E := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_add3 (uvE_integrableOn ht e n η a) (her2.const_mul _) (her3.const_mul _)
    rw [e1]
    have h1 := uvE_integral (Rh := Rh) (σ := σ) (C_U := C_U) (ε := ε) ht huv.le hc hC e n η a
    have h2 := mul_le_mul_of_nonneg_left hi2 (show 0 ≤ (C_W + 2) * (C_W + 1) * ε⁻¹ / 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hi3 (sq_nonneg ((C_W + 2) * ε⁻¹))
    linarith
  -- one site
  have hψ0 : ∀ E, E ∉ Ioo u v → ψ E = 0 := fun E h => image_eq_zero_of_notMem_tsupport fun h2 => h (hψs h2)
  have hgi : ∀ x, IntegrableOn (fun E => ‖ψ E * g x E‖) (Ioo u v) volume := fun x => by
    refine Integrable.mono' (her.const_mul B) (hψ.continuous.measurable.mul (hgm x)).norm.aestronglyMeasurable ?_
    filter_upwards [hae] with E h
    rw [norm_norm, norm_mul]
    exact mul_le_mul (hBψ E) ((Finset.single_le_sum (f := fun x => ‖g x E‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ x)).trans h) (norm_nonneg _) hB0
  have hgI : ∀ x, Integrable (fun E => ψ E * g x E) volume := fun x => by
    rw [← integrableOn_iff_integrable_of_support_subset (s := Ioo u v) fun E h => by
      by_contra h2; exact h (by dsimp only; rw [hψ0 E h2, zero_mul])]
    exact (integrable_norm_iff (hψ.continuous.measurable.mul (hgm x)).aestronglyMeasurable).mp (hgi x)
  let χ : ℕ → ℝ → ℂ := fun k E => ψ E * (mesh u Δ k E : ℂ)
  have hχ : ∀ k, ContDiff ℝ ∞ (χ k) := fun k => hψ.mul (Complex.ofRealCLM.contDiff.comp (mesh_contDiff u Δ k))
  have hχc : ∀ k, HasCompactSupport (χ k) := fun k => hψc.mul_right
  have hχI : ∀ k x, Integrable (fun E => χ k E * W k x E) volume := fun k x =>
    ((hχ k).continuous.mul (hWc k x)).integrable_of_hasCompactSupport (hχc k).mul_right
  have hone : ∀ x, ‖∫ E, ψ E * Rh.wdiff σ t η a π E x‖ ≤ (∫ E in Ioo u v, ‖ψ E * g x E‖) +
      t * (C_W + 1) * ∑ k ∈ Finset.range (N + 1), cTest (χ k) := fun x => by
    have e1 : ∀ E, ψ E * Rh.wdiff σ t η a π E x =
        ψ E * g x E + ∑ k ∈ Finset.range (N + 1), β x k * (χ k E * W k x E) := fun E => by
      simp only [g, χ]
      rw [mul_sub, Finset.mul_sum, sub_add_eq_add_sub, eq_sub_iff_add_eq]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e1]
    rw [integral_add (hgI x) (integrable_finsetSum _ fun k _ => (hχI k x).const_mul _),
      integral_finsetSum _ fun k _ => (hχI k x).const_mul _]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun E h => by rw [hψ0 E h, zero_mul, norm_zero]).symm
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [integral_const_mul, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (labE_norm _ _ _ _ _ _)).trans ?_
      refine (smooth_test hH (d₁ := dV t ε (Rh.rf l η a (u + k * Δ))) (d₂ := fun _ => Complex.I * (t : ℂ))
        (δ := t * (C_W + 1)) (fun i => ?_) (fun _ => by simpa using ht) (fun i => ?_) (hχ k) (hχc k) x (π x)).trans
        (le_of_eq (mul_comm _ _))
      · rw [dV_im]; have := mul_nonneg ht.le (hB.rf_im l η a (u + k * Δ) i); have := mul_pos hε ht; linarith
      · have e2 : dV t ε (Rh.rf l η a (u + k * Δ)) i - Complex.I * (t : ℂ) =
            (t : ℂ) * (Rh.rf l η a (u + k * Δ) i - Complex.I * ((1 - ε : ℝ) : ℂ)) := by
          unfold dV; push_cast; ring
        rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hB.rf_norm l η a _ i) ?_)) ht.le
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
  refine (Finset.sum_le_sum fun x _ => hone x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  rw [← integral_finsetSum _ fun x _ => hgi x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hera hB0)
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ fun x _ => hgi x) (her.const_mul B) ?_
  filter_upwards [hae] with E h
  calc ∑ x, ‖ψ E * g x E‖ = ‖ψ E‖ * ∑ x, ‖g x E‖ := by rw [Finset.mul_sum]; simp only [norm_mul]
    _ ≤ B * er E := mul_le_mul (hBψ E) h (Finset.sum_nonneg fun _ _ => norm_nonneg _) hB0

/-- **Per-sample uniform integrability** of the difference. -/
theorem sample_ui (hB : Rh.Bounds C_W) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c_W)
    (hC : 0 ≤ C_W) (hCU : 0 ≤ C_U) (huv : u < v) {e : ℝ} (he : ∀ E ∈ Ioo u v, |E| ≤ e) {n : ℕ} (hn : 1 ≤ n)
    (hE : Rh.Endpoint σ t u v c_W C_U) (hCe : Rh.Certified u v n) {K : ℝ} (η : Torus3D L → Bool) (a : Rh.Aux)
    {π : Torus3D L → Torus3D L} (hπ : Function.Injective π) :
    ∑ x, (∫ E in Ioo u v, if 2 * ((C_W + 2) * (C_W + 1) * ε⁻¹) * K < ‖Rh.wdiff σ t η a π E x‖ then
        ‖Rh.wdiff σ t η a π E x‖ else 0) ≤
      2 * ((v - u) * (Fintype.card (Torus3D L) * (2 * ε * cQ σ e c_W C_W C_U ^ n)) +
          18 * (1 + (C_W + 2) * (C_W + 1)) / c_W * (Real.pi * (Rh.mask n η a).card)) +
        4 * ((C_W + 2) * (C_W + 1) * ε⁻¹) * ∑ i, lvl L σ t u v K η i := by
  set H := torusHam3DOf L σ η
  have hH : H.IsHermitian := torusHam_herm L σ η
  set c := (C_W + 2) * (C_W + 1) * ε⁻¹ with hcd
  have hc0 : 0 < c := by positivity
  let lv : Torus3D L → ℝ → ℝ := fun i E => if K < qT L σ t η i E then qT L σ t η i E else 0
  have hlv0 : ∀ i E, 0 ≤ lv i E := fun i E => by
    simp only [lv]; split_ifs
    · exact qT_nonneg L σ ht η i E
    · exact le_rfl
  let G : ℝ → ℝ := fun E => 2 * Rh.uvE σ t e c_W C_W C_U ε n η a E + ∑ x, 2 * c * (lv x E + lv (π x) E)
  have hGi : IntegrableOn G (Ioo u v) volume := ((uvE_integrableOn ht e n η a).const_mul 2).add
    (integrable_finsetSum _ fun x _ => ((lvl_integrableOn ht η x).add (lvl_integrableOn ht η (π x))).const_mul _)
  let F : Torus3D L → ℝ → ℝ := fun x E => if 2 * c * K < ‖Rh.wdiff σ t η a π E x‖ then ‖Rh.wdiff σ t η a π E x‖ else 0
  have hF0 : ∀ x E, 0 ≤ F x E := fun x E => by
    simp only [F]; split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hFm : ∀ x, Measurable (F x) := fun x => by
    have h := (wdiff_measurable (σ := σ) hB ht η a π x).norm
    exact Measurable.ite (measurableSet_lt measurable_const h) h measurable_const
  have hae : ∀ᵐ E ∂(volume.restrict (Ioo u v)), ∑ x, F x E ≤ G E := by
    filter_upwards [hE η a, hCe η a, ae_restrict_mem measurableSet_Ioo] with E h1 h2 h4
    have huvb := uv_le (σ := σ) (ε := ε) hB ht ht1 hε hε1 hc hC hCU (he E h4) hn h1 h2 hπ
    let X : Torus3D L → ℝ := fun x => if x ∈ Rh.A η a E ∧ π x ∈ Rh.A η a E then ‖(Rh.endOp σ t η a E)⁻¹ x (π x) -
      dres H (dV t ε (Rh.r η a E)) E x (π x)‖ else 0
    have hX0 : ∀ x, 0 ≤ X x := fun x => by
      simp only [X]; split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have hx : ∀ x, F x E ≤ 2 * X x + 2 * c * (lv x E + lv (π x) E) := fun x => by
      have q1 := qT_nonneg L σ ht η x E
      have q2 := qT_nonneg L σ ht η (π x) E
      have hD : ‖Rh.wdiff σ t η a π E x‖ ≤ X x + c * ((qT L σ t η x E + qT L σ t η (π x) E) / 2) := by
        have h := V_sub_R hH E ht hε hε1 hC (hB.r_norm η a E) (hB.r_im η a E) x (π x)
        rw [qR_eq_qT, qR_eq_qT] at h
        unfold wdiff
        simp only [X]
        split_ifs
        · rw [← dres_R_eq]
          have h5 := norm_add_le ((Rh.endOp σ t η a E)⁻¹ x (π x) - dres H (dV t ε (Rh.r η a E)) E x (π x))
            (dres H (dV t ε (Rh.r η a E)) E x (π x) - dres H (fun _ => Complex.I * (t : ℂ)) E x (π x))
          rw [sub_add_sub_cancel] at h5
          exact h5.trans (add_le_add le_rfl h)
        · rw [norm_zero, zero_add]; positivity
      have l1 := hlv0 x E
      have l2 := hlv0 (π x) E
      simp only [F]
      split_ifs with hlt
      · by_cases hcase : c * ((qT L σ t η x E + qT L σ t η (π x) E) / 2) ≤ X x
        · have : 0 ≤ 2 * c * (lv x E + lv (π x) E) := by positivity
          linarith
        · -- the resolvent part dominates
          have h6 : 2 * c * K < 2 * (c * ((qT L σ t η x E + qT L σ t η (π x) E) / 2)) := by linarith
          have h7 : K < (qT L σ t η x E + qT L σ t η (π x) E) / 2 := by
            have : 2 * c * K < 2 * c * ((qT L σ t η x E + qT L σ t η (π x) E) / 2) := by linarith
            exact lt_of_mul_lt_mul_left this (by positivity)
          have h8 : (qT L σ t η x E + qT L σ t η (π x) E) / 2 ≤ lv x E + lv (π x) E := by
            rcases le_total (qT L σ t η x E) (qT L σ t η (π x) E) with h | h
            · have : lv (π x) E = qT L σ t η (π x) E := ite_eq_left (by linarith)
              linarith
            · have : lv x E = qT L σ t η x E := ite_eq_left (by linarith)
              linarith
          have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * c by positivity)
          have := hX0 x
          linarith
      · have := hX0 x
        have : 0 ≤ 2 * c * (lv x E + lv (π x) E) := by positivity
        linarith
    refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left huvb zero_le_two) le_rfl
  have hFi : ∀ x, IntegrableOn (F x) (Ioo u v) volume := fun x => by
    refine Integrable.mono' hGi (hFm x).aestronglyMeasurable ?_
    filter_upwards [hae] with E h
    rw [Real.norm_of_nonneg (hF0 x E)]
    exact (Finset.single_le_sum (f := fun x => F x E) (fun x _ => hF0 x E) (Finset.mem_univ x)).trans h
  change ∑ x, ∫ E in Ioo u v, F x E ≤ _
  rw [← integral_finsetSum _ fun x _ => hFi x]
  refine (integral_mono_ae (integrable_finsetSum _ fun x _ => hFi x) hGi hae).trans ?_
  have hl := fun i => lvl_integrableOn (u := u) (v := v) (K := K) (σ := σ) ht η i
  have hl2 : ∀ x, IntegrableOn (fun E => 2 * c * (lv x E + lv (π x) E)) (Ioo u v) volume := fun x =>
    ((hl x).add (hl (π x))).const_mul _
  have e0 : ∫ E in Ioo u v, G E = (∫ E in Ioo u v, 2 * Rh.uvE σ t e c_W C_W C_U ε n η a E) +
      ∫ E in Ioo u v, ∑ x, 2 * c * (lv x E + lv (π x) E) :=
    integral_add ((uvE_integrableOn ht e n η a).const_mul 2) (integrable_finsetSum _ fun x _ => hl2 x)
  rw [e0, integral_const_mul, integral_finsetSum _ fun x _ => hl2 x]
  refine add_le_add (mul_le_mul_of_nonneg_left (uvE_integral ht huv.le hc hC e n η a) zero_le_two) (le_of_eq ?_)
  have e1 : ∀ x, ∫ E in Ioo u v, 2 * c * (lv x E + lv (π x) E) =
      2 * c * (lvl L σ t u v K η x + lvl L σ t u v K η (π x)) := fun x => by
    rw [integral_const_mul]; congr 1; exact integral_add (hl x) (hl (π x))
  simp_rw [e1]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    (Finite.injective_iff_bijective.mp hπ).sum_comp fun y => lvl L σ t u v K η y]
  ring

end Horizon

end

end Anderson3D.Dens
