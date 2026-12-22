import Anderson3D.DiffuThm
import Anderson3D.DiffuPacket
import Anderson3D.BdryRunSeq
import Anderson3D.VarStepSweep
import Anderson3D.AugSweepRun
import Anderson3D.BdryEnvLaw
import Anderson3D.DiffuPrefixRun

/-!
# Diffusion at fixed small disorder: the statement, and its derivation from the limit law

* `DiffusionTheorem` : **the final statement**;
* `diffusion_of_runs` : it follows from good runs on a window around each compact interval;
* `runs_of_lawInput` : the limit law `LawInput` gives these runs; `diffusion_of_lawInput`, `diffusion_of_lawAvoid`.
-/

namespace DiffuSketch

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.VectorSpectral Anderson3D.Diffu Anderson3D.Stage0Discharge
open AndersonTools
open scoped ENNReal NNReal Matrix

noncomputable section

/-! ## 1. The final theorem -/

/-- Heat kernel of `∂ₜ = D Δ` on `ℝ³` at time one. -/
def heat (D : ℝ) (y : R3) : ℝ := (4 * Real.pi * D) ^ (-(3 / 2) : ℝ) * Real.exp (-(∑ i, y i ^ 2) / (4 * D))

/-- Every packet with energies in `(u, v)` spreads on the scale `√T` as the mixture of heat kernels `heat (D E)` over its
own spectral measure, in probability with respect to the signs. -/
def DiffusesOn (σ u v : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ ψ : Config3D → Hilb3D, AEStronglyMeasurable ψ bernoulliMeasure3D →
    (∀ᵐ ω ∂bernoulliMeasure3D, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) →
    ∀ Φ : R3 → ℝ, Continuous Φ → (∃ B, ∀ y, |Φ y| ≤ B) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | ε ≤ |(∑' x : Site3D, ‖evol σ ω T (ψ ω) x‖ ^ 2 * Φ (spos T x)) -
        ∫ E, (∫ y : R3, Φ y * heat (D E) y) ∂(vectorMeasure σ ω (ψ ω))|}) atTop (𝓝 0)

/-- **The final theorem.** For every compact `[a, b] ⊂ (-6, 6)` and every small fixed disorder there is a deterministic
measurable positive diffusion constant on a larger open window. -/
def DiffusionTheorem : Prop :=
  ∀ a b : ℝ, -6 < a → a ≤ b → b < 6 → ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ D : ℝ → ℝ, Measurable D ∧ (∀ E, 0 < D E) ∧ DiffusesOn σ u v D

/-! ## 2. From good runs to the final theorem -/

lemma heat_eq {D : ℝ} (hD : 0 < D) (y : R3) :
    heat D y = ∏ i, gaussianPDFReal 0 (2 * D).toNNReal (y i) := by
  have h2 : ((2 * D).toNNReal : ℝ) = 2 * D := Real.coe_toNNReal _ (by positivity)
  have h4 : (0 : ℝ) < 4 * Real.pi * D := by positivity
  simp only [gaussianPDFReal, h2, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.card_univ, Fintype.card_fin, heat]
  congr 1
  · rw [show 2 * Real.pi * (2 * D) = 4 * Real.pi * D by ring, Real.sqrt_eq_rpow, ← Real.rpow_neg h4.le,
      ← Real.rpow_natCast, ← Real.rpow_mul h4.le]
    norm_num
  · congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    ring_nf

/-- The Gaussian law of variance `2 D` in each coordinate has the density `heat D`. -/
lemma gauss_heat {D : ℝ} (hD : 0 < D) (Φ : R3 → ℝ) :
    ∫ y, Φ y ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 (2 * D).toNNReal) = ∫ y : R3, Φ y * heat D y := by
  have h0 : (2 * D).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have h1 : (Measure.pi fun _ : Fin 3 => gaussianReal 0 (2 * D).toNNReal) =
      volume.withDensity fun y : R3 => ENNReal.ofReal (heat D y) := by
    refine (Measure.pi_eq fun s hs => ?_)
    have hi : ∀ i : Fin 3, Integrable (gaussianPDFReal 0 (2 * D).toNNReal) (volume.restrict (s i)) := fun i =>
      (integrable_gaussianPDFReal _ _).restrict
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
    simp only [heat_eq hD]
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (Eventually.of_forall fun y => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
      integral_fintype_prod_eq_prod (fun _ : Fin 3 => gaussianPDFReal 0 (2 * D).toNNReal),
      ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gaussianReal_of_var_ne_zero _ h0, withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hi i)
      (Eventually.of_forall fun y => gaussianPDFReal_nonneg _ _ _)]
    rfl
  have hm : Measurable fun y : R3 => heat D y := by unfold heat; fun_prop
  rw [h1, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have : 0 ≤ heat D y := by unfold heat; positivity
  simp only [ENNReal.toReal_ofReal this, smul_eq_mul]
  ring

/-- **Good runs on a window around each compact interval**, for every small disorder. -/
def GoodRuns : Prop :=
  ∀ a b : ℝ, -6 < a → a ≤ b → b < 6 → ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∃ R : RunData σ u v, R.Good

/-- **From good runs to the final theorem.** `hR` is what the construction has to deliver; the rest is `Diffu.diffusion_of_good`. -/
theorem diffusion_of_runs (hR : GoodRuns) : DiffusionTheorem := by
  intro a b ha hab hb
  obtain ⟨u, v, h1, h2, h3, h4, σ₀, h5, h⟩ := hR a b ha hab hb
  obtain ⟨σ₁, g1, g⟩ := Anderson3D.Diffu.diffusion_of_good h1 (h2.le.trans (hab.trans h3.le)) h4
  refine ⟨u, v, h1, h2, h3, h4, min σ₀ σ₁, lt_min h5 g1, fun σ k1 k2 => ?_⟩
  obtain ⟨d, d1, d2, -, d3⟩ := g σ k1 (k2.trans_le (min_le_right _ _)) (h σ k1 (k2.trans_le (min_le_left _ _)))
  refine ⟨d, d2, d1, fun ψ hψ hr Φ hΦ hB ε hε => ?_⟩
  refine (d3 ψ hψ hr Φ hΦ hB ε hε).congr fun T => congrArg _ (Set.ext fun ω => ?_)
  have key : limInt σ d ω (ψ ω) Φ = ∫ E, (∫ y : R3, Φ y * heat (d E) y) ∂(vectorMeasure σ ω (ψ ω)) := by
    rw [limInt_eq (fun E => (d1 E).le) ω (ψ ω) hΦ]
    exact integral_congr_ae (Eventually.of_forall fun E => gauss_heat (d1 E) Φ)
  change (ε ≤ |posInt σ ω (ψ ω) T Φ - limInt σ d ω (ψ ω) Φ|) ↔ _
  rw [key]; rfl

end

end DiffuSketch

namespace DiffuSketch

open scoped BigOperators ENNReal Matrix
open Set Filter Topology MeasureTheory ProbabilityTheory
open Anderson3D Anderson3D.StageState Anderson3D.VarStep Anderson3D.AugSweep Anderson3D.Operator Anderson3D.BdryRun
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.Dens.OmitTail Anderson3D.FullAssemblyRepaired3
open Anderson3D.Bdry Anderson3D.Diffu
open AndersonTools

noncomputable section

/-! ## 3. The limit law -/

/-- **The limit law.** There is a meagre set `Z` of limit steps, which may depend on the disorder, and
for every other limit step a factor `kf`, a countable set `M` of steps and a first stage `J`, all given before the sequence. Then along every sequence of
horizons with these data, and from every stage `j₀ ≥ J` on, the environments are asymptotically local at almost every energy. The environments are those of
`DiffuPrefixRun`, with any bounds `bd` of the rows of the Green matrix. -/
def LawInput : Prop :=
  ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ∃ τ : ℕ → ℕ → ℝ, (∀ D N, 0 < τ D N) ∧
    ∀ {D N : ℕ} {β σ t₁ : ℝ}, t₁ ≤ τ D N → β < 1 → 0 < σ →
    ∃ Z : Set ℝ, IsMeagre Z ∧ ∀ qs, 3 / 4 < qs → qs < β → qs ∉ Z → ∃ (kf : Factor) (M : Set ℝ), M.Countable ∧ ∃ J : ℕ,
        ∀ (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) (j₀ : ℕ), J ≤ j₀ → (∀ n, j₀ ≤ (S.z n).H.m) →
          ∀ bd, RowBound S j₀ bd → ∀ K : Coup S, ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))),
            PrefixTree.EnvRun atTop K.P (side S) fun n ω x => (envY S j₀ bd K).X n ω E x

/-- The limit law in the form in which it is proved (`lawAvoid`): outside a meagre set `Z` and a further countable set `Ec` of limit steps, and for
every factor in `(15/16, 1)` outside a countable set `T`, which may depend on the disorder and the limit step. -/
def LawAvoid : Prop :=
  ∀ {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ∃ τ : ℕ → ℕ → ℝ, (∀ D N, 0 < τ D N) ∧
    ∀ {D N : ℕ} {β σ t₁ : ℝ}, t₁ ≤ τ D N → β < 1 → 0 < σ →
    ∃ Z : Set ℝ, IsMeagre Z ∧ ∃ Ec : Set ℝ, Ec.Countable ∧ ∀ qs, 3 / 4 < qs → qs < β → qs ∉ Z → qs ∉ Ec →
      ∃ T : Set ℝ, T.Countable ∧ ∀ kf : Factor, kf.val ∈ Ioo (15 / 16 : ℝ) 1 → kf.val ∉ T →
        ∃ M : Set ℝ, M.Countable ∧ ∃ J : ℕ,
        ∀ (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) (j₀ : ℕ), J ≤ j₀ → (∀ n, j₀ ≤ (S.z n).H.m) →
          ∀ bd, RowBound S j₀ bd → ∀ K : Coup S, ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))),
            PrefixTree.EnvRun atTop K.P (side S) fun n ω x => (envY S j₀ bd K).X n ω E x

/-- The exceptions are allowed: a countable set of limit steps is meagre, and a countable set of factors does not fill the interval. -/
theorem lawInput_of_avoid (h : LawAvoid) : LawInput := by
  intro a b ha hab hb
  obtain ⟨τ, hτ, h⟩ := h ha hab hb
  refine ⟨τ, hτ, fun {D N β σ t₁} ht hβ hσ => ?_⟩
  obtain ⟨Z, hZ, Ec, hE, H⟩ := h ht hβ hσ
  refine ⟨Z ∪ Ec, hZ.union (isMeagre_countable hE), fun qs h1 h2 h3 => ?_⟩
  obtain ⟨T, hT, HT⟩ := H qs h1 h2 (fun h => h3 (Or.inl h)) fun h => h3 (Or.inr h)
  obtain ⟨x, hx, hxT⟩ : ∃ x ∈ Ioo (15 / 16 : ℝ) 1, x ∉ T := by
    exact ((dense_of_mem_residual (isMeagre_countable hT)).inter_open_nonempty _ isOpen_Ioo
      (nonempty_Ioo.2 (by norm_num : (15 / 16 : ℝ) < 1))).imp fun x h => ⟨h.1, h.2⟩
  exact ⟨⟨x, hx.1.le, hx.2.le⟩, HT ⟨x, hx.1.le, hx.2.le⟩ hx hxT⟩

/-! ## 4. From the limit law to good runs -/

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}

/-- **A good run**, from one sequence of horizons with common constants. -/
theorem good_of_seq (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M) (hβ : β < 1)
    (h2 : ∀ (k : ℕ) (sh : Fin k → Diffu.Shape), ∃ C : ℝ, ∀ n, SweepAt (S.extra n).viol sh C)
    {J : ℕ} (hL : ∀ n₀ j₀, J ≤ j₀ → (∀ n, j₀ ≤ ((shift S n₀).z n).H.m) → ∀ bd, RowBound (shift S n₀) j₀ bd → ∀ K : Coup (shift S n₀),
      ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))),
        PrefixTree.EnvRun atTop K.P (side (shift S n₀)) fun n ω x => (envY (shift S n₀) j₀ bd K).X n ω E x) :
    ∃ R : RunData σ (bandU a b) (bandV a b), R.Good := by
  obtain ⟨A, h1⟩ := seq_stepErrs S
  have hσ := sig_pos S
  have hβ0 := beta_pos S
  obtain ⟨A', hA', hA2, h1'⟩ : ∃ A' : ℝ, 1 ≤ A' ∧ (S.z 0).P.C_r ^ 2 ≤ A' ∧ ∀ n, StepErrs (S.extra n).viol A' :=
    ⟨max A ((S.z 0).P.C_r ^ 2), (h1 0).one.trans (le_max_left _ _), le_max_right _ _, fun n => (h1 n).mono (le_max_left _ _)⟩
  obtain ⟨J₁, g1⟩ := S.exists_late hσ hβ (inv_pos.2 (zero_lt_one.trans_le hA'))
  obtain ⟨J₂, g2⟩ := eSeq_small hA' hβ0 hβ
  obtain ⟨J₃, δ, -, g3⟩ := exists_prefix S hβ
  set j₀ := max (max J₁ J) (max J₂ J₃) with hj₀
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (S.m_lim.eventually_ge_atTop j₀)
  have hj : ∀ n, j₀ ≤ ((shift S n₀).z n).H.m := fun n => hn₀ _ (Nat.le_add_left _ _)
  have i1 : J₁ ≤ j₀ := (le_max_left _ _).trans (le_max_left _ _)
  have i4 : J ≤ j₀ := (le_max_right _ _).trans (le_max_left _ _)
  have i2 : J₂ ≤ j₀ := (le_max_left _ _).trans (le_max_right _ _)
  have i3 : J₃ ≤ j₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K⟩ := exists_coup (shift S n₀)
  obtain ⟨⟨bd, hbd⟩, g4⟩ := g3 n₀ j₀ i3 hj
  obtain ⟨hX, hpre⟩ := g4 bd hbd K
  obtain ⟨law, hδ⟩ := hpre (hL n₀ j₀ i4 hj bd hbd K)
  have hl : ∀ n j, j₀ ≤ j → Late ((shift S n₀).z n) j := fun n j h => (g1 _ j (i1.trans h)).1
  have hs : ∀ n j, j₀ ≤ j → ((shift S n₀).z n).H.clock j ≤ A'⁻¹ := fun n j h => (g1 _ j (i1.trans h)).2
  exact ⟨theRun (shift S n₀) j₀ K (envY (shift S n₀) j₀ bd K) law, run_basic hβ hj hX,
    loC (shift S n₀), hiC (shift S n₀), σ ^ 2, eSeq A' β j₀, _, seqTail N, loC_pos _, by positivity,
    eSeq_nonneg hA' hβ0 hβ j₀, g2 j₀ i2, eSeq_summable hA' hβ0 hβ j₀,
    run_records hβ hj hl hs (fun n => h1' _) hA2, run_energy hβ hj hl hs fun n => h1' _,
    run_rows hβ hj hl hA' fun k sh => let ⟨C, hC⟩ := h2 k sh; ⟨C, fun n => hC _⟩, hδ, run_endpoint hj⟩

end Run

/-- **Good runs from the limit law.** The threshold of the first clock is chosen after `D` and `N`. -/
theorem runs_of_lawInput (hL : LawInput) : GoodRuns := by
  intro a b ha hab hb
  have huv := bandUV_spec ha hab hb
  obtain ⟨D, N, α, β, h1, h2, -, h4, Z, hZ, H⟩ := exists_horSeq_sweep (fun _ V h h' => sweepEstimate_run V h h') one_pos
  obtain ⟨τ, hτ, hL⟩ := hL ha hab hb
  obtain ⟨σ₁, hσ₁, H'⟩ := H (τ D N) (hτ D N)
  refine ⟨bandU a b, bandV a b, huv.1, huv.2.1, huv.2.2.1, huv.2.2.2.1, σ₁, hσ₁, fun σ s1 s2 => ?_⟩
  obtain ⟨Z', hZ', HL⟩ := hL (β := β) (σ := σ) (le_refl (τ D N)) h4 s1
  obtain ⟨qs, q1, q2⟩ : ∃ qs ∈ Ioo α β, qs ∉ Z ∪ Z' := by
    have hd : Dense (Z ∪ Z')ᶜ := dense_of_mem_residual (hZ.union hZ')
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 h1)
    exact ⟨x, hx, hx'⟩
  obtain ⟨kf, M, hM, J, HM⟩ := HL qs (h2.trans q1.1) q1.2 fun h => q2 (Or.inr h)
  obtain ⟨S, hsw⟩ := H' σ s1 s2 qs q1 (fun h => q2 (Or.inl h)) kf M hM
  exact good_of_seq S h4 hsw fun n₀ j₀ hJ hj bd hbd K => HM (shift S n₀) j₀ hJ hj bd hbd K

/-- **The final theorem from the limit law.** -/
theorem diffusion_of_lawInput (hL : LawInput) : DiffusionTheorem := diffusion_of_runs (runs_of_lawInput hL)

/-- The final theorem from the limit law in the form with exceptions. -/
theorem diffusion_of_lawAvoid (hL : LawAvoid) : DiffusionTheorem :=
  diffusion_of_lawInput (lawInput_of_avoid hL)

end

end DiffuSketch
