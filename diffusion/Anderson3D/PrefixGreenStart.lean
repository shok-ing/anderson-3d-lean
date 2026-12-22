import Anderson3D.Stage0Discharge
import Batteries.Tactic.OpenPrivate

/-!
# The stored start value converges as the torus grows

`stage0R0` is the fixed point of the start equation on the torus of side `L`.

* `startLim δ t E`: the fixed point of the start equation on `ℤ³` in the same rectangle; it exists and is
  unique for `0 < t ≤ stage0TimeThresh δ`, `|E| ≤ 6 - 2 δ` (`startLim_spec`, `startLim_unique`).
* `start_dist_le`: distance at equal parameters at most `48 π / (L (t m)²)`, `m = stage0mR δ`.
* `start_tendsto`: along `L → ∞`, `t → t₀ > 0`, `E → E₀` with `t⁻²⁰ ≤ L`, the fixed points converge to
  `startLim δ t₀ E₀`.
* `r0_tendsto`: the same for the field `r0` of `mkStage0StartData`.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixGreen

open Filter Topology Set
open Anderson3D.FreeStart Anderson3D.Stage0Discharge

open private stage0_lip_terms_le stage0_startMapL_contractive stage0R0 stage0R0_spec
  horizon_L_ge_t0_neg20 stage0_r_A_kappa_bounds stage0TimeThresh_bounds from Anderson3D.Stage0Discharge

noncomputable section

/-- Existence and uniqueness of the start value on `ℤ³`. -/
theorem start_inf_exists_unique {δ t E : ℝ} (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ)
    (hE : |E| ≤ 6 - 2 * δ) :
    ∃! r : ℂ, r ∈ startRect stage0MR (stage0mR δ) ∧ startMapInf 1 E 0 0 t r = r := by
  obtain ⟨n, hn⟩ := exists_nat_ge (t ^ (-20 : ℝ))
  have hb := stage0TimeThresh_bounds ht
  have hm0 := stage0mR_pos hδ
  have hm1 := stage0mR_le_one δ
  have hlip := stage0_lip_terms_le (L := n + 1) hδ ht0 ht (hn.trans (by push_cast; linarith))
  refine startSelfConsistent_infVol_exists_unique (C₀ := 10) (δ := δ) (M_R := stage0MR)
    (m_R := stage0mR δ) (by norm_num) freeStart_bessel1D_zero_decay hδ
    (by unfold stage0MR; norm_num) hm0 ?_ (by unfold stage0MR; linarith) (Or.inr rfl) ht0 hE ?_ ?_ ?_ ?_
  · have h1 : stage0mR δ ≤ (patchR1 δ) ^ 2 / (8 * Real.pi ^ 3) := min_le_left _ _
    have h2 : 2 * ((patchR1 δ) ^ 2 / (8 * Real.pi ^ 3)) = (patchR1 δ) ^ 2 / (4 * Real.pi ^ 3) := by ring
    linarith
  · simp only [abs_zero, zero_add]
    have := (le_div_iff₀ (by unfold stage0MR; norm_num : (0 : ℝ) < 2 * stage0MR)).mp hb.2.1; linarith
  · have := (le_div_iff₀ (by unfold stage0MR; norm_num : (0 : ℝ) < 2 * stage0MR)).mp hb.2.2.1
    linarith [patchR_pos hδ]
  · simp only [sub_self, abs_zero, mul_zero, zero_mul, zero_add]
    have h4 : 4 * t * stage0MR ^ 2 ≤ stage0mR δ / 8004 := by
      have := (le_div_iff₀ (by unfold stage0MR; positivity : (0 : ℝ) < 32016 * stage0MR ^ 2)).mp hb.2.2.2.2.2.1
      linarith
    refine le_min ?_ (by linarith); norm_num; linarith
  · simp only [sub_self, abs_zero, mul_zero, zero_add]
    have h1 : 6 * (10 : ℝ) ^ 3 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) * t =
      2 * (3000 * (t * stage0mR δ) ^ (-(1 / 2 : ℝ)) * t) := by ring
    rw [h1]; linarith [hlip.1, hlip.2.2]

open Classical in
/-- **Start value on `ℤ³`.** -/
def startLim (δ t E : ℝ) : ℂ :=
  if h : ∃ r : ℂ, r ∈ startRect stage0MR (stage0mR δ) ∧ startMapInf 1 E 0 0 t r = r then h.choose else 0

theorem startLim_spec {δ t E : ℝ} (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ)
    (hE : |E| ≤ 6 - 2 * δ) :
    startLim δ t E ∈ startRect stage0MR (stage0mR δ) ∧ startMapInf 1 E 0 0 t (startLim δ t E) = startLim δ t E := by
  have h := (start_inf_exists_unique hδ ht0 ht hE).exists
  unfold startLim
  rw [dite_eq_left h]
  exact h.choose_spec

theorem startLim_unique {δ t E : ℝ} (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ)
    (hE : |E| ≤ 6 - 2 * δ) {r : ℂ} (hr : r ∈ startRect stage0MR (stage0mR δ))
    (hfix : startMapInf 1 E 0 0 t r = r) : r = startLim δ t E :=
  (start_inf_exists_unique hδ ht0 ht hE).unique ⟨hr, hfix⟩ (startLim_spec hδ ht0 ht hE)

/-- A fixed point on the torus is as close to any `ρ` as `ρ` is to being fixed. -/
lemma dist_le_defect {δ t E : ℝ} {L : ℕ} [NeZero L] (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ)
    (hL : t ^ (-20 : ℝ) ≤ (L : ℝ)) {r ρ : ℂ} (hr : r ∈ startRect stage0MR (stage0mR δ))
    (hfix : startMapL L 1 E 0 0 t r = r) (hρ : ρ ∈ startRect stage0MR (stage0mR δ)) :
    ‖r - ρ‖ ≤ 2 * ‖startMapL L 1 E 0 0 t ρ - ρ‖ := by
  have h1 := stage0_startMapL_contractive (E := E) hδ ht0 ht hL r hr ρ hρ
  rw [hfix] at h1
  have h2 : r - ρ = (r - startMapL L 1 E 0 0 t ρ) + (startMapL L 1 E 0 0 t ρ - ρ) := by ring
  have h3 := norm_add_le (r - startMapL L 1 E 0 0 t ρ) (startMapL L 1 E 0 0 t ρ - ρ)
  rw [← h2] at h3
  linarith

/-- **Rate at equal parameters.** -/
theorem start_dist_le {δ t E : ℝ} {L : ℕ} [NeZero L] (hδ : 0 < δ) (ht0 : 0 < t) (ht : t ≤ stage0TimeThresh δ)
    (hL : t ^ (-20 : ℝ) ≤ (L : ℝ)) (hE : |E| ≤ 6 - 2 * δ) {r : ℂ} (hr : r ∈ startRect stage0MR (stage0mR δ))
    (hfix : startMapL L 1 E 0 0 t r = r) :
    ‖r - startLim δ t E‖ ≤ 48 * Real.pi / ((L : ℝ) * (t * stage0mR δ) ^ 2) := by
  have h := startLim_spec hδ ht0 ht hE
  refine startSelfConsistent_torus_close_infVol (stage0mR_pos hδ) L ht0 hr h.1 hfix h.2 ?_
    (stage0_startMapL_contractive hδ ht0 ht hL)
  have h1 : startA 1 0 0 t (startLim δ t E) =
      AndersonTools.Replay.A_coupled 0 t (startLim δ t E) := by
    unfold startA AndersonTools.Replay.A_coupled; push_cast; ring
  have h2 : ‖AndersonTools.Replay.A_coupled 0 t (startLim δ t E)‖ ≤ 1001 / 1000 :=
    (stage0_r_A_kappa_bounds hδ ht0 ht h.1).2.1.2.2.1
  rw [h1]
  exact h2.trans (by norm_num)

variable {X : Type*} {l : Filter X} {L : X → ℕ} [∀ x, NeZero (L x)]

/-- The mean Green function of the torus converges to that of `ℤ³`, jointly with the spectral parameter. -/
theorem torusMeanR_tendsto (hL : Tendsto L l atTop) {z : X → ℂ} {z₀ : ℂ} (hz : Tendsto z l (𝓝 z₀))
    (hz₀ : 0 < z₀.im) : Tendsto (fun x => torusMeanR (L x) (z x)) l (𝓝 (freeGreenZero z₀)) := by
  have him : Tendsto (fun x => (z x).im) l (𝓝 z₀.im) := (Complex.continuous_im.tendsto _).comp hz
  have hpos : ∀ᶠ x in l, 0 < (z x).im := him.eventually_const_lt hz₀
  have h1 : Tendsto (fun x => freeGreenZero (z x)) l (𝓝 (freeGreenZero z₀)) := by
    have hc := freeGreenZero_continuousOn freeStart_bessel1D_zero_decay
    have hn : {z : ℂ | 0 ≤ z.im} ∈ 𝓝 z₀ :=
      mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀)
        fun w (hw : 0 < w.im) => hw.le
    exact (hc.continuousAt hn).tendsto.comp hz
  have h2 : Tendsto (fun x => 12 * Real.pi / ((L x : ℝ) * (z x).im ^ 2)) l (𝓝 0) :=
    Tendsto.const_div_atTop (Tendsto.atTop_mul_pos (pow_pos hz₀ 2)
      (tendsto_natCast_atTop_atTop.comp hL) (him.pow 2)) _
  have h3 : Tendsto (fun x => torusMeanR (L x) (z x) - freeGreenZero (z x)) l (𝓝 0) :=
    squeeze_zero_norm' (hpos.mono fun x hx => torusMeanR_sub_freeGreenZero_le (L x) hx) h2
  simpa using h3.add h1

/-- **The start values on the tori converge to the start value on `ℤ³`.** -/
theorem start_tendsto {δ t₀ E₀ : ℝ} (hδ : 0 < δ) (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ stage0TimeThresh δ)
    (hE₀ : |E₀| ≤ 6 - 2 * δ) (hL : Tendsto L l atTop) {t E : X → ℝ} (ht : Tendsto t l (𝓝 t₀))
    (hE : Tendsto E l (𝓝 E₀)) (ht' : ∀ᶠ x in l, t x ≤ stage0TimeThresh δ)
    (hLt : ∀ᶠ x in l, (t x) ^ (-20 : ℝ) ≤ (L x : ℝ)) {r : X → ℂ}
    (hr : ∀ᶠ x in l, r x ∈ startRect stage0MR (stage0mR δ) ∧ startMapL (L x) 1 (E x) 0 0 (t x) (r x) = r x) :
    Tendsto r l (𝓝 (startLim δ t₀ E₀)) := by
  obtain ⟨hρ, hρf⟩ := startLim_spec hδ ht₀ ht₀' hE₀
  set ρ := startLim δ t₀ E₀
  have htC : Tendsto (fun x => (t x : ℂ)) l (𝓝 (t₀ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp ht
  have hEC : Tendsto (fun x => ((E x - 0 : ℝ) : ℂ)) l (𝓝 ((E₀ - 0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hE.sub_const 0)
  have hz : Tendsto (fun x => startZ (E x) 0 (t x) ρ) l (𝓝 (startZ E₀ 0 t₀ ρ)) := hEC.add (htC.mul_const ρ)
  have hA : Tendsto (fun x => startA 1 0 0 (t x) ρ) l (𝓝 (startA 1 0 0 t₀ ρ)) :=
    ((tendsto_const_nhds.sub (htC.mul_const (ρ ^ 2))).const_mul _).const_add 1
  have him : 0 < (startZ E₀ 0 t₀ ρ).im := by
    have h1 : (startZ E₀ 0 t₀ ρ).im = t₀ * ρ.im := by simp [startZ]
    rw [h1]; exact mul_pos ht₀ ((stage0mR_pos hδ).trans_le hρ.2.1)
  have h1 : Tendsto (fun x => startMapL (L x) 1 (E x) 0 0 (t x) ρ - ρ) l (𝓝 0) := by
    have h2 := (hA.mul (torusMeanR_tendsto hL hz him)).sub_const ρ
    have h3 : startA 1 0 0 t₀ ρ * freeGreenZero (startZ E₀ 0 t₀ ρ) - ρ = 0 := sub_eq_zero.2 hρf
    rw [h3] at h2
    exact h2
  have h4 : Tendsto (fun x => r x - ρ) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => 2 * ‖startMapL (L x) 1 (E x) 0 0 (t x) ρ - ρ‖) ?_
      (by simpa using h1.norm.const_mul 2)
    filter_upwards [hr, ht', hLt, ht.eventually_const_lt ht₀] with x h5 h6 h7 h8
    exact dist_le_defect hδ h8 h6 h7 h5.1 h5.2 hρ
  simpa using h4.add_const ρ

/-- **The field `r0` of the start data converges** along horizons with a fixed energy window; the energy may
move with the horizon. -/
theorem r0_tendsto {u v t₀ E₀ : ℝ} (hu : -6 < u) (hv : v < 6) (hE₀ : E₀ ∈ Ioo u v) (ht₀ : 0 < t₀)
    (ht₀' : t₀ ≤ stage0TimeThresh (bandDelta u v)) {P : X → StageState.ScaleParams}
    {H : ∀ x, StageState.HorizonConfig (P x)}
    (hPu : ∀ x, (P x).u = u) (hPv : ∀ x, (P x).v = v) (hL : Tendsto (fun x => (H x).L) l atTop)
    (ht : Tendsto (fun x => (H x).clock 0) l (𝓝 t₀)) {E : X → ℝ} (hE : Tendsto E l (𝓝 E₀))
    {S : ∀ x, StageState.Stage0StartData (P x) (H x)}
    (hS : ∀ x, ∃ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
      S x = mkStage0StartData (P x) (H x) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) :
    Tendsto (fun x => (S x).r0 (E x)) l (𝓝 (startLim (bandDelta u v) t₀ E₀)) := by
  have hδ : 0 < bandDelta u v := bandDelta_pos hu hv
  have hδ' : ∀ x, bandDelta (P x).u (P x).v = bandDelta u v := fun x => by rw [hPu, hPv]
  refine start_tendsto (L := fun x => (H x).L) (t := fun x => (H x).clock 0) (E := E) hδ ht₀ ht₀'
    (abs_le_six_sub_two_bandDelta hE₀) hL ht hE
    (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => horizon_L_ge_t0_neg20 (H x)) ?_
  · obtain ⟨h0, -⟩ := hS x
    rw [← hδ' x]; exact h0
  · filter_upwards [hE (isOpen_Ioo.mem_nhds hE₀)] with x hx
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h⟩ := hS x
    have hE' : E x ∈ Ioo (P x).u (P x).v := by rw [hPu, hPv]; exact hx
    have h12 := stage0R0_spec (P x) (H x) h0 hE'
    rw [hδ' x] at h12
    have h13 : (S x).r0 (E x) = stage0R0 (P x) (H x) h0 (E x) := by rw [h]; rfl
    rw [h13]
    exact h12

end

end Anderson3D.PrefixGreen
