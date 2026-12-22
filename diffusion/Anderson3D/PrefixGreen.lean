import Anderson3D.FreeGreen3D
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The massless Green function of `ℤ³` as a limit of torus Green functions

* `latGreen x = (2π)⁻³ ∫_{(0,2π)³} cos (k·x) / (6 - 2 ∑ cos k_j) dk`, the Green function of `ℤ³`
  (`latGreen_equation`: `6 G(x) - ∑ G(x + e) = δ_{x,0}`).
* `torusGreen_eq`: on the torus of side `L`, with the mass `1 / (4 L³)`, the Green function is exactly
  `4 + riem L x`; the zero mode gives the constant `4`.
* `riem_tendsto`: `riem L x → latGreen x` as `L → ∞`.  The sum over the other modes is the integral of a
  step function, which is dominated by an integrable function.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixGreen

open MeasureTheory Filter Topology Set
open Anderson3D.FreeStart
open scoped BigOperators Real

noncomputable section

/-- Cube of momenta. -/
def box : Set (Fin 3 → ℝ) := univ.pi fun _ => Ioo 0 (2 * π)

/-- Symbol `6 - 2 ∑ cos k_j` of the Laplacian. -/
def sym (k : Fin 3 → ℝ) : ℝ := ∑ j, (2 - 2 * Real.cos (k j))

/-- `k · x`. -/
def phase (k : Fin 3 → ℝ) (x : Site3D) : ℝ := ∑ j, k j * (x j : ℝ)

/-- **Massless Green function of `ℤ³`.** -/
def latGreen (x : Site3D) : ℝ := ((2 * π) ^ 3)⁻¹ * ∫ k in box, Real.cos (phase k x) / sym k

/-- Mass of the torus Green function. -/
def mu (L : ℕ) : ℝ := 1 / (4 * (L : ℝ) ^ 3)

lemma sym_eq (k : Fin 3 → ℝ) : sym k = 6 + disp3D k := by
  simp only [sym, disp3D, Fin.sum_univ_three]; ring

lemma sym_nonneg (k : Fin 3 → ℝ) : 0 ≤ sym k :=
  Finset.sum_nonneg fun j _ => by linarith [Real.cos_le_one (k j)]

lemma measurableSet_box : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma continuous_sym : Continuous sym := by unfold sym; fun_prop
lemma continuous_phase (x : Site3D) : Continuous fun k => phase k x := by unfold phase; fun_prop

/-! ## The dominating function -/

/-- Distance to `0` and `2π`. -/
def dd (t : ℝ) : ℝ := min t (2 * π - t)

lemma dd_sq_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * π) : dd t ^ 2 ≤ π ^ 2 / 4 * (2 - 2 * Real.cos t) := by
  have hpi := Real.pi_pos
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ π → s ^ 2 ≤ π ^ 2 / 4 * (2 - 2 * Real.cos s) := fun s hs hs1 => by
    have h := Real.cos_le_one_sub_mul_cos_sq (x := s) (by rw [abs_of_nonneg hs]; exact hs1)
    have h2 : π ^ 2 / 4 * (2 - 2 * (1 - 2 / π ^ 2 * s ^ 2)) = s ^ 2 := by field_simp; ring
    calc s ^ 2 = π ^ 2 / 4 * (2 - 2 * (1 - 2 / π ^ 2 * s ^ 2)) := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rcases le_total t π with h | h
  · rw [dd, min_eq_left (by linarith)]; exact key t h0 h
  · rw [dd, min_eq_right (by linarith)]
    have h3 := key (2 * π - t) (by linarith) (by linarith)
    rwa [Real.cos_two_pi_sub] at h3

lemma dd_sq_le_sym {k : Fin 3 → ℝ} (h0 : ∀ j, 0 ≤ k j) (h1 : ∀ j, k j ≤ 2 * π) (j : Fin 3) :
    dd (k j) ^ 2 ≤ π ^ 2 / 4 * sym k :=
  (dd_sq_le (h0 j) (h1 j)).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => 2 - 2 * Real.cos (k j))
      (fun i _ => by linarith [Real.cos_le_one (k i)]) (Finset.mem_univ j)) (by positivity))

/-- One-dimensional dominating function. -/
def g1 (t : ℝ) : ℝ := t ^ (-(2 / 3) : ℝ) + (2 * π - t) ^ (-(2 / 3) : ℝ)

lemma g1_ge {t c : ℝ} (ht : t ∈ Ioo 0 (2 * π)) (hc : dd t ^ 2 ≤ c) : c ^ (-(1 / 3) : ℝ) ≤ g1 t := by
  have h1 : 0 < t := ht.1
  have h2 : 0 < 2 * π - t := by linarith [ht.2]
  have hd : 0 < dd t := lt_min h1 h2
  have h3 : dd t ^ (-(2 / 3) : ℝ) ≤ g1 t := by
    unfold g1 dd
    rcases min_choice t (2 * π - t) with h | h <;> rw [h]
    · linarith [Real.rpow_nonneg h2.le (-(2 / 3) : ℝ)]
    · linarith [Real.rpow_nonneg h1.le (-(2 / 3) : ℝ)]
  refine le_trans ?_ h3
  have h4 : dd t ^ (-(2 / 3) : ℝ) = (dd t ^ 2) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
  rw [h4]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hc (by norm_num)

/-- Dominating function. -/
def dom (k : Fin 3 → ℝ) : ℝ := π ^ 2 * ∏ j, g1 (k j)

lemma inv_le_dom {k : Fin 3 → ℝ} (hk : k ∈ box) {s : ℝ} (hs : 0 < s)
    (h : ∀ j, dd (k j) ^ 2 ≤ π ^ 2 * s) : s⁻¹ ≤ dom k := by
  have hp : 0 < π ^ 2 * s := by positivity
  have h1 : (π ^ 2 * s)⁻¹ ≤ ∏ j, g1 (k j) := by
    calc (π ^ 2 * s)⁻¹ = ∏ _j : Fin 3, (π ^ 2 * s) ^ (-(1 / 3) : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          generalize π ^ 2 * s = c at hp
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_neg_one]
          norm_num
      _ ≤ _ := Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg hp.le _)
          fun j _ => g1_ge (hk j (mem_univ j)) (h j)
  calc s⁻¹ = π ^ 2 * (π ^ 2 * s)⁻¹ := by field_simp
    _ ≤ dom k := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma integrableOn_g1 : IntegrableOn g1 (Ioo 0 (2 * π)) := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(2 / 3) : ℝ)) volume 0 (2 * π) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun t : ℝ => (2 * π - t) ^ (-(2 / 3) : ℝ)) volume 0 (2 * π) := by
    have h := h1.comp_sub_left (2 * π)
    simpa using h.symm
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpi).1 (h1.add h2))

lemma integrableOn_dom : IntegrableOn dom box := by
  unfold IntegrableOn box
  rw [volume_pi, Measure.restrict_pi_pi]
  exact (Integrable.fintype_prod (f := fun _ : Fin 3 => g1) fun _ => integrableOn_g1).const_mul _

/-! ## Step functions -/

/-- Number of the cell. -/
def cellNo (L : ℕ) (t : ℝ) : ℕ := ⌊t * L / (2 * π)⌋₊

/-- Left end of the cell. -/
def ang (L : ℕ) (t : ℝ) : ℝ := 2 * π * (cellNo L t : ℝ) / L

lemma cellNo_lt {L : ℕ} (hL : 0 < L) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 2 * π) : cellNo L t < L := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hpi := Real.pi_pos
  unfold cellNo
  rw [Nat.floor_lt (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith

lemma ang_le {L : ℕ} (hL : 0 < L) {t : ℝ} (h0 : 0 ≤ t) : ang L t ≤ t := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hpi := Real.pi_pos
  have h := Nat.floor_le (a := t * L / (2 * π)) (by positivity)
  rw [le_div_iff₀ (by positivity)] at h
  unfold ang cellNo
  rw [div_le_iff₀ hL']; linarith

lemma lt_ang_add {L : ℕ} (hL : 0 < L) (t : ℝ) : t < ang L t + 2 * π / L := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hpi := Real.pi_pos
  have h := Nat.lt_floor_add_one (t * L / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at h
  unfold ang cellNo
  rw [← add_div, lt_div_iff₀ hL']; linarith

lemma ang_nonneg (L : ℕ) (t : ℝ) : 0 ≤ ang L t := by unfold ang; positivity

lemma ang_add_le {L : ℕ} (hL : 0 < L) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 2 * π) :
    ang L t + 2 * π / L ≤ 2 * π := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hpi := Real.pi_pos
  have h : ((cellNo L t : ℝ) + 1) ≤ L := by exact_mod_cast cellNo_lt hL h0 h1
  unfold ang
  rw [← add_div, div_le_iff₀ hL']; nlinarith

lemma step_le_dd {L : ℕ} (hL : 0 < L) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 2 * π) (hn : cellNo L t ≠ 0) :
    2 * π / L ≤ dd (ang L t) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hpi := Real.pi_pos
  refine le_min ?_ (by linarith [ang_add_le hL h0 h1])
  have h : (1 : ℝ) ≤ cellNo L t := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  unfold ang
  exact div_le_div_of_nonneg_right (by nlinarith) hL'.le

lemma dd_le_step {L : ℕ} (hL : 0 < L) {t : ℝ} (h0 : 0 ≤ t) : dd t ≤ dd (ang L t) + 2 * π / L := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hpi := Real.pi_pos
  have h1 := lt_ang_add hL t
  have h2 := ang_le hL h0
  have h3 : 0 < 2 * π / L := by positivity
  unfold dd
  rcases min_choice (ang L t) (2 * π - ang L t) with h | h <;> rw [h]
  · exact (min_le_left _ _).trans h1.le
  · exact (min_le_right _ _).trans (by linarith)

open Classical in
/-- Step function whose integral is the sum over the modes `k ≠ 0`. -/
def stepF (L : ℕ) (x : Site3D) (k : Fin 3 → ℝ) : ℝ :=
  if ∀ j, cellNo L (k j) = 0 then 0
  else Real.cos (phase (fun j => ang L (k j)) x) / (sym (fun j => ang L (k j)) + mu L)

lemma mu_nonneg (L : ℕ) : 0 ≤ mu L := by unfold mu; positivity

lemma norm_stepF_le {L : ℕ} (hL : 0 < L) (x : Site3D) {k : Fin 3 → ℝ} (hk : k ∈ box) :
    ‖stepF L x k‖ ≤ dom k := by
  have hk' : ∀ j, k j ∈ Ioo 0 (2 * π) := fun j => hk j (mem_univ j)
  have hpi := Real.pi_pos
  have hdom : 0 ≤ dom k := by
    unfold dom g1
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => add_nonneg
      (Real.rpow_nonneg (hk' j).1.le _) (Real.rpow_nonneg (by linarith [(hk' j).2]) _))
  unfold stepF
  split_ifs with h
  · simpa using hdom
  · push Not at h
    obtain ⟨i, hi⟩ := h
    set S := sym (fun j => ang L (k j)) with hS
    have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
    have hstep : 0 < 2 * π / L := by positivity
    have hsym := dd_sq_le_sym (k := fun j => ang L (k j)) (fun j => ang_nonneg _ _)
      (fun j => (ang_le hL (hk' j).1.le).trans (hk' j).2.le)
    have hi' := step_le_dd hL (hk' i).1.le (hk' i).2 hi
    have hSpos : 0 < S := by
      have h1 := hsym i
      have h2 : 0 < dd (ang L (k i)) ^ 2 := by have := hstep.trans_le hi'; positivity
      have h3 : 0 < π ^ 2 / 4 * S := h2.trans_le h1
      exact pos_of_mul_pos_right h3 (by positivity)
    have hb : ∀ j, dd (k j) ^ 2 ≤ π ^ 2 * S := fun j => by
      have h1 := dd_le_step hL (hk' j).1.le
      have h0 : 0 ≤ dd (k j) := le_min (hk' j).1.le (by linarith [(hk' j).2])
      have h2 : dd (k j) ^ 2 ≤ (dd (ang L (k j)) + dd (ang L (k i))) ^ 2 :=
        pow_le_pow_left₀ h0 (by linarith) 2
      have h3 := hsym j
      have h4 := hsym i
      nlinarith [sq_nonneg (dd (ang L (k j)) - dd (ang L (k i)))]
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith [mu_nonneg L])]
    calc _ ≤ 1 / S := div_le_div₀ zero_le_one (Real.abs_cos_le_one _) hSpos (by linarith [mu_nonneg L])
      _ = S⁻¹ := one_div S
      _ ≤ dom k := inv_le_dom hk hSpos hb

lemma measurable_cellNo (L : ℕ) : Measurable (cellNo L) := by
  unfold cellNo; exact Nat.measurable_floor.comp (by fun_prop)

lemma measurable_ang (L : ℕ) : Measurable (ang L) := by
  unfold ang
  exact ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_cellNo L)).const_mul (2 * π)
    |>.div_const _

lemma measurable_stepF (L : ℕ) (x : Site3D) : Measurable (stepF L x) := by
  classical
  have h1 : Measurable fun k : Fin 3 → ℝ => fun j => ang L (k j) :=
    Measurable.of_eval fun j => (measurable_ang L).comp (measurable_pi_apply j)
  have hs : MeasurableSet {k : Fin 3 → ℝ | ∀ j, cellNo L (k j) = 0} := by
    have h2 : {k : Fin 3 → ℝ | ∀ j, cellNo L (k j) = 0} = ⋂ j, (fun k => cellNo L (k j)) ⁻¹' {0} := by
      ext k; simp
    rw [h2]
    exact MeasurableSet.iInter fun j => ((measurable_cellNo L).comp (measurable_pi_apply j))
      (measurableSet_singleton 0)
  unfold stepF
  exact Measurable.ite hs measurable_const
    ((Real.measurable_cos.comp ((continuous_phase x).measurable.comp h1)).div
      ((continuous_sym.measurable.comp h1).add_const _))

lemma ang_tendsto {t : ℝ} (h0 : 0 ≤ t) : Tendsto (fun L : ℕ => ang L t) atTop (𝓝 t) := by
  have h1 : Tendsto (fun L : ℕ => t - 2 * π / (L : ℝ)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub (tendsto_const_div_atTop_nhds_zero_nat (2 * π))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    linarith [lt_ang_add hL t]
  · filter_upwards [eventually_gt_atTop 0] with L hL using ang_le hL h0

lemma mu_tendsto : Tendsto mu atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ => 4 * (L : ℝ) ^ 3) atTop atTop :=
    ((tendsto_pow_atTop three_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  refine h.inv_tendsto_atTop.congr fun L => ?_
  simp [mu]

lemma sym_pos {k : Fin 3 → ℝ} (hk : k ∈ box) : 0 < sym k := by
  have h0 := hk 0 (mem_univ 0)
  have h1 := dd_sq_le_sym (fun j => (hk j (mem_univ j)).1.le) (fun j => (hk j (mem_univ j)).2.le) 0
  have h2 : 0 < dd (k 0) := lt_min h0.1 (by linarith [h0.2])
  have h3 : 0 < π ^ 2 / 4 * sym k := lt_of_lt_of_le (by positivity) h1
  exact pos_of_mul_pos_right h3 (by positivity)

lemma stepF_tendsto (x : Site3D) {k : Fin 3 → ℝ} (hk : k ∈ box) :
    Tendsto (fun L => stepF L x k) atTop (𝓝 (Real.cos (phase k x) / sym k)) := by
  have hk' : ∀ j, k j ∈ Ioo 0 (2 * π) := fun j => hk j (mem_univ j)
  have ha : Tendsto (fun L : ℕ => fun j => ang L (k j)) atTop (𝓝 k) :=
    tendsto_pi_nhds.2 fun j => ang_tendsto (hk' j).1.le
  have h1 : Tendsto (fun L : ℕ => Real.cos (phase (fun j => ang L (k j)) x) /
      (sym (fun j => ang L (k j)) + mu L)) atTop (𝓝 (Real.cos (phase k x) / (sym k + 0))) :=
    ((Real.continuous_cos.comp (continuous_phase x)).continuousAt.tendsto.comp ha).div
      ((continuous_sym.continuousAt.tendsto.comp ha).add mu_tendsto) (by
        rw [add_zero]; exact (sym_pos hk).ne')
  rw [add_zero] at h1
  refine h1.congr' ?_
  have h2 : ∀ᶠ L : ℕ in atTop, 0 < ang L (k 0) := (ang_tendsto (hk' 0).1.le).eventually_const_lt (hk' 0).1
  filter_upwards [h2] with L hL
  unfold stepF
  rw [ite_eq_right]
  intro h
  have : ang L (k 0) = 0 := by unfold ang; rw [h 0]; simp
  exact hL.ne' this

/-- Sum over the modes `k ≠ 0`, as an integral. -/
def riem (L : ℕ) (x : Site3D) : ℝ := ((2 * π) ^ 3)⁻¹ * ∫ k in box, stepF L x k

/-- **The sums converge to the Green function of `ℤ³`.** -/
theorem riem_tendsto (x : Site3D) : Tendsto (fun L => riem L x) atTop (𝓝 (latGreen x)) := by
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ integrableOn_dom ?_)
  · exact Eventually.of_forall fun L => (measurable_stepF L x).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with L hL
    filter_upwards [ae_restrict_mem measurableSet_box] with k hk using norm_stepF_le hL x hk
  · filter_upwards [ae_restrict_mem measurableSet_box] with k hk using stepF_tendsto x hk

lemma integrableOn_latGreen (x : Site3D) : IntegrableOn (fun k => Real.cos (phase k x) / sym k) box := by
  refine Integrable.mono' integrableOn_dom ?_ ?_
  · exact ((Real.measurable_cos.comp (continuous_phase x).measurable).div
      continuous_sym.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_box] with k hk
    exact le_of_tendsto (stepF_tendsto x hk).norm (by
      filter_upwards [eventually_gt_atTop 0] with L hL using norm_stepF_le hL x hk)

/-! ## The torus sum is the integral of the step function -/

section Torus

variable {L : ℕ} [NeZero L]

/-- Mode of the cell of `k`. -/
def stepZ (L : ℕ) (k : Fin 3 → ℝ) : Torus3D L := fun j => (cellNo L (k j) : ZMod L)

/-- Cell of a mode. -/
def cell (y : Torus3D L) : Set (Fin 3 → ℝ) :=
  univ.pi fun j => Ico (2 * π * ((y j).val : ℝ) / L) (2 * π * (((y j).val : ℝ) + 1) / L)

/-- Half-open cube. -/
def boxI : Set (Fin 3 → ℝ) := univ.pi fun _ => Ico 0 (2 * π)

lemma box_ae_eq : (box : Set (Fin 3 → ℝ)) =ᵐ[volume] boxI :=
  Measure.univ_pi_Ioo_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm

lemma mem_cell_iff (y : Torus3D L) {k : Fin 3 → ℝ} (hk : k ∈ boxI) : k ∈ cell y ↔ stepZ L k = y := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hpi := Real.pi_pos
  simp only [cell, mem_univ_pi, funext_iff, stepZ]
  refine forall_congr' fun j => ?_
  have hj := hk j (mem_univ j)
  have h1 : ((cellNo L (k j) : ZMod L) = y j) ↔ cellNo L (k j) = (y j).val := by
    constructor
    · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (cellNo_lt hL hj.1 hj.2)]
    · intro h; rw [h, ZMod.natCast_zmod_val]
  rw [h1, cellNo, Nat.floor_eq_iff (by have := hj.1; positivity), mem_Ico, div_le_iff₀ hL', lt_div_iff₀ hL',
    le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

lemma cell_subset (y : Torus3D L) : cell y ⊆ boxI := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hpi := Real.pi_pos
  intro k hk j hj
  have h := hk j hj
  refine ⟨le_trans (by positivity) h.1, h.2.trans_le ?_⟩
  have h1 : ((y j).val : ℝ) + 1 ≤ L := by exact_mod_cast ZMod.val_lt (y j)
  rw [div_le_iff₀ hL']; nlinarith

lemma volume_cell (y : Torus3D L) : (volume (cell y)).toReal = (2 * π / L) ^ 3 := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hpi := Real.pi_pos
  unfold cell
  rw [Real.volume_pi_Ico_toReal]
  · rw [show (2 * π / L) ^ 3 = ∏ _j : Fin 3, (2 * π / L) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    exact Finset.prod_congr rfl fun j _ => by ring
  · intro j
    exact div_le_div_of_nonneg_right (by nlinarith) hL'.le

/-- Average over the modes as an integral. -/
lemma sum_modes (G : Torus3D L → ℝ) :
    ((L : ℝ) ^ 3)⁻¹ * ∑ y, G y = ((2 * π) ^ 3)⁻¹ * ∫ k in box, G (stepZ L k) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hpi := Real.pi_pos
  have hbI : MeasurableSet boxI := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hc : ∀ y : Torus3D L, MeasurableSet (cell y) := fun y => MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hfin : volume boxI ≠ ⊤ := by
    unfold boxI; rw [Real.volume_pi_Ico]; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have h1 : ∫ k in box, G (stepZ L k) = ∑ y, G y * (2 * π / L) ^ 3 := by
    rw [setIntegral_congr_set box_ae_eq]
    have h2 : ∫ k in boxI, G (stepZ L k) = ∫ k in boxI, ∑ y, (cell y).indicator (fun _ => G y) k := by
      refine setIntegral_congr_fun hbI fun k hk => ?_
      rw [Finset.sum_eq_single (stepZ L k)]
      · rw [indicator_of_mem ((mem_cell_iff _ hk).2 rfl)]
      · intro y _ hy
        exact indicator_of_notMem (fun h => hy ((mem_cell_iff _ hk).1 h).symm) _
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h2, integral_finsetSum]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [setIntegral_indicator (hc y), inter_eq_right.2 (cell_subset y), setIntegral_const, Measure.real,
        volume_cell, smul_eq_mul, mul_comm]
    · intro y _
      exact (integrableOn_const hfin).indicator (hc y)
  rw [h1, ← Finset.sum_mul]
  field_simp

lemma torusAngle_stepZ {k : Fin 3 → ℝ} (hk : k ∈ box) :
    torusAngle L (stepZ L k) = fun j => ang L (k j) := by
  funext j
  have hj := hk j (mem_univ j)
  unfold torusAngle torusAngle1D stepZ ang
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (cellNo_lt (NeZero.pos L) hj.1.le hj.2)]

lemma stepZ_eq_zero_iff {k : Fin 3 → ℝ} (hk : k ∈ box) :
    stepZ L k = 0 ↔ ∀ j, cellNo L (k j) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  have hj := hk j (mem_univ j)
  have hlt := cellNo_lt (NeZero.pos L) hj.1.le hj.2
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    simpa [stepZ, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using h1
  · intro h; simp [stepZ, h]

/-- Reduction of a site of `ℤ³` modulo `L`. -/
def red (L : ℕ) (x : Site3D) : Torus3D L := fun j => (x j : ZMod L)

lemma exp_int_congr {m n : ℤ} (h : (m : ZMod L) = (n : ZMod L)) :
    Complex.exp (Complex.I * ((2 * π * (m : ℝ) / (L : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * π * (n : ℝ) / (L : ℝ) : ℝ) : ℂ)) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - n) L).mp (by push_cast; exact sub_eq_zero.mpr h)
  have hm : (m : ℂ) = (n : ℂ) + (L : ℂ) * (q : ℂ) := by
    exact_mod_cast (show m = n + (L : ℤ) * q by linarith)
  have harg : Complex.I * ((2 * π * (m : ℝ) / (L : ℝ) : ℝ) : ℂ) =
      Complex.I * ((2 * π * (n : ℝ) / (L : ℝ) : ℝ) : ℂ) + (q : ℂ) * (2 * π * Complex.I) := by
    push_cast; rw [hm]; field_simp
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma torusChar_red (k : Torus3D L) (x : Site3D) :
    torusChar L k (red L x) = Complex.exp (Complex.I * ((phase (torusAngle L k) x : ℝ) : ℂ)) := by
  unfold torusChar phase
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold zmodChar
  have h := exp_int_congr (L := L) (m := (((k j).val * (red L x j).val : ℕ) : ℤ))
    (n := ((k j).val : ℤ) * x j) (by simp [red])
  have h2 : (torusAngle L k j * (x j : ℝ) : ℝ) = 2 * π * (((k j).val : ℤ) * x j : ℤ) / (L : ℝ) := by
    unfold torusAngle torusAngle1D; push_cast; ring
  rw [h2, ← h]
  push_cast; rfl

lemma torusDisp_neg' (k : Torus3D L) : torusDisp L (-k) = torusDisp L k := by
  have h1 : ∀ a : ZMod L, Real.cos (torusAngle1D L (-a)) = Real.cos (torusAngle1D L a) := fun a => by
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    unfold torusAngle1D
    rw [ZMod.neg_val]
    split_ifs with h
    · subst h; simp
    · rw [Nat.cast_sub (ZMod.val_lt a).le,
        show 2 * π * ((L : ℝ) - (a.val : ℝ)) / L = 2 * π - 2 * π * (a.val : ℝ) / L by field_simp,
        Real.cos_two_pi_sub]
  unfold torusDisp disp3D torusAngle
  simp only [Pi.neg_apply, h1]

/-- **The torus Green function with mass `1/(4L³)`**: the zero mode gives exactly `4`. -/
theorem torusGreen_eq (x : Site3D) :
    torusFreeGreen3D L (-((6 + mu L : ℝ) : ℂ)) (red L x) = ((4 + riem L x : ℝ) : ℂ) := by
  classical
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  set G : Torus3D L → ℝ := fun k => Real.cos (phase (torusAngle L k) x) / (sym (torusAngle L k) + mu L) with hG
  have hres : ∀ k : Torus3D L, torusRes L (-((6 + mu L : ℝ) : ℂ)) k =
      (((sym (torusAngle L k) + mu L)⁻¹ : ℝ) : ℂ) := fun k => by
    unfold torusRes torusDisp; rw [sym_eq]; push_cast; congr 1; ring
  have hres_neg : ∀ k : Torus3D L, torusRes L (-((6 + mu L : ℝ) : ℂ)) (-k) =
      torusRes L (-((6 + mu L : ℝ) : ℂ)) k := fun k => by unfold torusRes; rw [torusDisp_neg']
  -- symmetrization
  have h1 : ∑ k : Torus3D L, torusChar L k (red L x) * torusRes L (-((6 + mu L : ℝ) : ℂ)) k =
      ((∑ k, G k : ℝ) : ℂ) := by
    have h2 : ∑ k : Torus3D L, torusChar L k (red L x) * torusRes L (-((6 + mu L : ℝ) : ℂ)) k =
        ∑ k : Torus3D L, star (torusChar L k (red L x)) * torusRes L (-((6 + mu L : ℝ) : ℂ)) k := by
      rw [← Equiv.sum_comp (Equiv.neg (Torus3D L))]
      exact Finset.sum_congr rfl fun k _ => by rw [Equiv.neg_apply, torusChar_neg_left, hres_neg]
    have h3 : ∑ k : Torus3D L, star (torusChar L k (red L x)) * torusRes L (-((6 + mu L : ℝ) : ℂ)) k +
        ∑ k : Torus3D L, torusChar L k (red L x) * torusRes L (-((6 + mu L : ℝ) : ℂ)) k =
        2 * ((∑ k, G k : ℝ) : ℂ) := by
      rw [← Finset.sum_add_distrib, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_mul, hres, torusChar_red, hG]
      have h4 : star (Complex.exp (Complex.I * ((phase (torusAngle L k) x : ℝ) : ℂ))) +
          Complex.exp (Complex.I * ((phase (torusAngle L k) x : ℝ) : ℂ)) =
          2 * ((Real.cos (phase (torusAngle L k) x) : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          Complex.ofReal_cos, Complex.cos]
        rw [neg_mul, mul_comm Complex.I, neg_mul]; ring
      rw [h4]; push_cast; ring
    rw [← h2, ← two_mul] at h3
    exact mul_left_cancel₀ two_ne_zero h3
  -- the zero mode
  have h0 : G 0 = 4 * (L : ℝ) ^ 3 := by
    have h : torusAngle L 0 = fun _ => 0 := by funext j; simp [torusAngle, torusAngle1D]
    rw [hG]; dsimp only; rw [h]
    simp [phase, sym, mu]
  have h6 : ((L : ℝ) ^ 3)⁻¹ * ∑ k, G k = 4 + riem L x := by
    have h7 : ∑ k, G k = G 0 + ∑ k, if k = 0 then 0 else G k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Torus3D L)),
        ← Finset.add_sum_erase _ (fun k => if k = 0 then 0 else G k) (Finset.mem_univ (0 : Torus3D L))]
      rw [ite_eq_left rfl, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
    rw [h7, mul_add, h0, sum_modes]
    congr 1
    · field_simp
    · unfold riem
      congr 1
      refine setIntegral_congr_fun measurableSet_box fun k hk => ?_
      unfold stepF
      by_cases h : stepZ L k = 0
      · rw [ite_eq_left h, ite_eq_left ((stepZ_eq_zero_iff hk).1 h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ((stepZ_eq_zero_iff hk).2 h')), hG]
        dsimp only
        rw [torusAngle_stepZ hk]
  unfold torusFreeGreen3D torusAvg
  rw [h1, ← h6]; push_cast; rfl

/-- The massive Laplacian is invertible. -/
lemma mu_ne (k : Torus3D L) : (torusDisp L k : ℂ) - -((6 + mu L : ℝ) : ℂ) ≠ 0 := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h1 : 0 < mu L := by unfold mu; positivity
  have h2 := sym_nonneg (torusAngle L k)
  rw [sym_eq] at h2
  have h3 : (torusDisp L k : ℂ) - -((6 + mu L : ℝ) : ℂ) = ((6 + disp3D (torusAngle L k) + mu L : ℝ) : ℂ) := by
    unfold torusDisp; push_cast; ring
  rw [h3]; exact Complex.ofReal_ne_zero.2 (by linarith)

end Torus

/-- **`latGreen` is the Green function of `ℤ³`**: `(6 - ∑ shifts) G = δ_0`. -/
theorem latGreen_equation (x : Site3D) :
    6 * latGreen x - ∑ s : Fin 6, latGreen (x + unitStep3D s) = if x = 0 then 1 else 0 := by
  classical
  have h1 : ∀ᶠ L : ℕ in atTop, (6 + mu L) * (4 + riem L x) - ∑ s : Fin 6, (4 + riem L (x + unitStep3D s)) =
      if x = 0 then 1 else 0 := by
    have hbig : ∀ᶠ L : ℕ in atTop, ∀ j, (x j).natAbs < L :=
      eventually_all.2 fun j => eventually_gt_atTop _
    filter_upwards [eventually_gt_atTop 0, hbig] with L hL hx
    have : NeZero L := ⟨hL.ne'⟩
    have h := congrFun (congrFun (torusFreeGreenMat_mul_left L (z := -((6 + mu L : ℝ) : ℂ)) mu_ne) (red L x)) 0
    rw [Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.mul_apply] at h
    have h2 : ∑ y : Torus3D L, torusAdj3D L (red L x) y * torusFreeGreenMat L (-((6 + mu L : ℝ) : ℂ)) y 0 =
        ((∑ s : Fin 6, (4 + riem L (x + unitStep3D s)) : ℝ) : ℂ) := by
      unfold torusAdj3D
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single (red L x + torusStep3D L s)]
      · rw [ite_eq_left rfl, one_mul, ← torusGreen_eq]
        unfold torusFreeGreenMat
        rw [sub_zero]; congr 1; funext j; simp [red, torusStep3D]
      · intro y _ hy; rw [ite_eq_right hy, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h3 : (1 : Matrix (Torus3D L) (Torus3D L) ℂ) (red L x) 0 = if x = 0 then 1 else 0 := by
      rw [Matrix.one_apply]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · funext j
        have h4 := congrFun h j
        have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x j) L).1 h4
        exact Int.eq_zero_of_abs_lt_dvd h5 (by have := hx j; rw [Int.abs_eq_natAbs]; exact_mod_cast this)
      · subst h; funext j; simp [red]
    rw [h2, h3, show torusFreeGreenMat L (-((6 + mu L : ℝ) : ℂ)) (red L x) 0 =
      ((4 + riem L x : ℝ) : ℂ) by rw [← torusGreen_eq]; unfold torusFreeGreenMat; rw [sub_zero]] at h
    rw [smul_eq_mul] at h
    have h6 : (((6 + mu L) * (4 + riem L x) - ∑ s : Fin 6, (4 + riem L (x + unitStep3D s)) : ℝ) : ℂ) =
        ((if x = 0 then 1 else 0 : ℝ) : ℂ) := by
      rw [show ((if x = 0 then 1 else 0 : ℝ) : ℂ) = if x = 0 then 1 else 0 by split_ifs <;> simp, ← h]
      push_cast; ring
    exact Complex.ofReal_injective h6
  have h2 : Tendsto (fun L : ℕ => (6 + mu L) * (4 + riem L x) - ∑ s : Fin 6, (4 + riem L (x + unitStep3D s)))
      atTop (𝓝 ((6 + 0) * (4 + latGreen x) - ∑ s : Fin 6, (4 + latGreen (x + unitStep3D s)))) :=
    ((mu_tendsto.const_add 6).mul ((riem_tendsto x).const_add 4)).sub
      (tendsto_finsetSum _ fun s _ => (riem_tendsto _).const_add 4)
  have h3 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm))
  rw [← h3, Finset.sum_add_distrib]
  simp; ring

end

end Anderson3D.PrefixGreen
