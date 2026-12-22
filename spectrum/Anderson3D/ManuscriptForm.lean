import Anderson3D.OperatorSpectral

/-!
# The main theorem in the form of the spectral paper

`TargetConcl a b` is the conclusion of `anderson3d_pure_AC_target` for the band `[a, b]`.
`manuscript_form` derives the statement of the spectral paper (Theorem 1.1) from it: the interval `I` is
chosen before `σ₀` and `σ`, its closure lies in `(-6, 6)` (`band_iff`), and almost surely `I ⊆ spec H`, no null
subset of `I` has mass, and every open subinterval of `I` has mass.

The file uses the operator and its spectral measures only, not the multiscale construction.

The measure `spectralMeasure σ ω x` belongs to the operator `ham3D σ ω`, by proved identities of
`OperatorSpectral.lean`:
* `integral_spectralMeasure_complex`: `∫ g dμ = ⟪e_x, g(H) e_x⟫` for every continuous `g`;
* `im_resolvent3D_eq_poisson_integral`: `Im ⟪e_x, (H - z)⁻¹ e_x⟫` is the Poisson integral of `μ`;
* `ham3D_sub_smul_mul_resolvent3D`, `resolvent3D_mul_ham3D_sub_smul`: `resolvent3D σ ω z` is the
  two-sided inverse of `H - z`.
-/

namespace Anderson3D.ManuscriptForm

open MeasureTheory Set Filter Topology
open Anderson3D Anderson3D.Operator

noncomputable section

/-- Conclusion of the target theorem for the band `[a, b]`. -/
def TargetConcl (a b : ℝ) : Prop :=
  ∃ σ₀ : ℝ, 0 < σ₀ ∧
    ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
        ∀ᵐ ω ∂bernoulliMeasure3D,
          (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
          (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
            ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d))

/-- A null set inside a set without singular part has no mass. -/
theorem null_of_singularPart {μ : Measure ℝ} [IsFiniteMeasure μ] {I N : Set ℝ}
    (h : μ.singularPart volume I = 0) (hN : N ⊆ I) (h0 : volume N = 0) : μ N = 0 := by
  rw [← Measure.singularPart_add_rnDeriv μ volume, Measure.add_apply, measure_mono_null hN h, zero_add]
  exact withDensity_absolutelyContinuous _ _ h0

/-- Mass in every open subinterval puts the interval into the spectrum. -/
theorem mem_spectrum_of_mass {σ : ℝ} {ω : Config3D} {E u v : ℝ} (hE : E ∈ Ioo u v)
    (h : ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ x : Site3D, 0 < spectralMeasure σ ω x (Ioo c d)) :
    E ∈ spectrum ℝ (ham3D σ ω) := by
  by_contra hn
  have hc : IsClosed (spectrum ℝ (ham3D σ ω)) := spectrum.isClosed _
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hc.isOpen_compl) E hn
  have hr2 : 0 < min r (min (E - u) (v - E)) :=
    lt_min hr (lt_min (by linarith [hE.1]) (by linarith [hE.2]))
  set r' := min r (min (E - u) (v - E))
  have e1 : r' ≤ E - u := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : r' ≤ v - E := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x, hx⟩ := h (E - r') (E + r') (by linarith) (by linarith) (by linarith)
  let f : ℝ → ℝ := fun t => max 0 (r' - |t - E|)
  have hf : Continuous f := by fun_prop
  have h1 : ∫ t, f t ∂(spectralMeasure σ ω x) = 0 := by
    rw [integral_spectralMeasure_real σ ω x hf, ← spectralState_zero σ ω x]
    unfold spectralState
    rw [cfc_congr (f := f) (g := fun _ => 0) fun t ht => ?_]
    have h2 : t ∉ Metric.ball E r := fun h => hb h ht
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at h2
    exact max_eq_left (by linarith [min_le_left r (min (E - u) (v - E))])
  have hi : Integrable f (spectralMeasure σ ω x) := by
    refine Integrable.of_bound hf.aestronglyMeasurable r' (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le hr2.le (by linarith [abs_nonneg (t - E)])
  have h3 := (integral_eq_zero_iff_of_nonneg (fun t => le_max_left _ _) hi).1 h1
  have h4 : spectralMeasure σ ω x (Ioo (E - r') (E + r')) = 0 := by
    refine measure_mono_null (fun t ht => ?_) (ae_iff.1 h3)
    have h5 : |t - E| < r' := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change ¬ max 0 (r' - |t - E|) = 0
    rw [max_eq_right (by linarith)]; linarith
  exact hx.ne' h4

/-- `-6 < u`, `u < a`, `b < v`, `v < 6` is the condition `[a, b] ⊂ I ⊂ closure I ⊂ (-6, 6)`. -/
theorem band_iff {a b u v : ℝ} (hab : a ≤ b) (huv : u < v) :
    (-6 < u ∧ u < a ∧ b < v ∧ v < 6) ↔ Icc a b ⊆ Ioo u v ∧ closure (Ioo u v) ⊆ Ioo (-6) 6 := by
  rw [closure_Ioo huv.ne]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun t ht => ⟨h2.trans_le ht.1, ht.2.trans_lt h3⟩,
      fun t ht => ⟨h1.trans_le ht.1, ht.2.trans_lt h4⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h2 (left_mem_Icc.2 huv.le)).1, (h1 (left_mem_Icc.2 hab)).1, (h1 (right_mem_Icc.2 hab)).2,
      (h2 (right_mem_Icc.2 huv.le)).2⟩

/-- **The main theorem in the order of the spectral paper.** For every compact `[a, b] ⊂ (-6, 6)` there
are a deterministic open interval `I = (u, v)` with `[a, b] ⊂ I ⊂ closure I ⊂ (-6, 6)` and `σ₀ > 0`
such that for each fixed `0 < σ < σ₀`, almost surely: `I` lies in the spectrum of `H`; no Lebesgue null
subset of `I` has mass for the spectral measure of any site; every nonempty open subinterval of `I`
has mass. -/
theorem manuscript_form (h : ∀ a b : ℝ, -6 < a → a ≤ b → b < 6 → TargetConcl a b) (a b : ℝ)
    (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∀ᵐ ω ∂bernoulliMeasure3D,
          Ioo u v ⊆ spectrum ℝ (ham3D σ ω) ∧
          (∀ x : Site3D, ∀ N ⊆ Ioo u v, volume N = 0 → spectralMeasure σ ω x N = 0) ∧
          (∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ x : Site3D, 0 < spectralMeasure σ ω x (Ioo c d)) := by
  obtain ⟨σ₀, h0, H⟩ := h ((a - 6) / 2) ((b + 6) / 2) (by linarith) (by linarith) (by linarith)
  refine ⟨(a - 6) / 2, (b + 6) / 2, by linarith, by linarith, by linarith, by linarith, σ₀, h0,
    fun σ h1 h2 => ?_⟩
  obtain ⟨u, v, -, k2, k3, -, k5⟩ := H σ h1 h2
  filter_upwards [k5] with ω hω
  have hp : ∀ c d : ℝ, (a - 6) / 2 ≤ c → c < d → d ≤ (b + 6) / 2 →
      ∃ x : Site3D, 0 < spectralMeasure σ ω x (Ioo c d) :=
    fun c d g1 g2 g3 => hω.2 c d (k2.le.trans g1) g2 (g3.trans k3.le)
  exact ⟨fun E hE => mem_spectrum_of_mass hE hp, fun x N hN h0 => null_of_singularPart (hω.1 x)
    (hN.trans (Ioo_subset_Ioo k2.le k3.le)) h0, hp⟩

end

end Anderson3D.ManuscriptForm
