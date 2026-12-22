import Anderson3D.BdryRunData
import Anderson3D.BdryEnvLaw
import Anderson3D.DiffuEnv
import Anderson3D.DiffuPrefixW
import Anderson3D.DiffuPrefixTail

/-!
# `Prefix` for the run along a sequence of horizons

* `envY` : the environments of the run (exact marks of all stages from `j₀` on, at all displacements).
* `runS_sgn`, `envY_meas` : joint measurability in the sample and the energy.
* `env_range` : on good energies the marks are in range.
* `envRun_of_fin`, `envY_run` : for the limit law only functions of finitely many coordinates have to be compared with local fields.
* `RowBound`, `exists_rowBound`, `RowBound.inRange` : the radii of the coordinates of `g`; with them no mark is cut.
* `exists_prefix` : all fields of `RunData.Prefix`, if the environments satisfy `EnvRun` at almost every energy. The first stage
  and the bounds `δ` serve all shifted sequences.
-/

namespace Anderson3D.BdryRun

open scoped BigOperators ENNReal Matrix
open Set Filter Topology MeasureTheory ProbabilityTheory
open Anderson3D Anderson3D.StageState Anderson3D.TraceBridge Anderson3D.VarStep Anderson3D.AugSweep Anderson3D.Operator
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.Dens.OmitTail Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Sched Anderson3D.GapC Anderson3D.GapCGlue Anderson3D.GapA.Exec Anderson3D.Buf0 Anderson3D.Bdry Anderson3D.Diffu
open Anderson3D.PrefixTree Anderson3D.DiffuEx
open AndersonTools

noncomputable section

section PrefixRun

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}
variable (S : HorSeq (fullExtra ha hab hb) D N β qs σ t₁ kf M)

/-- The sign of the stored report is constant near every good energy, hence measurable. -/
lemma runS_sgn (n : ℕ) (ω : (S.z n).Om) (j : ℕ) (x : Torus3D (S.z n).H.L) :
    Measurable ((goodE S n).indicator fun E => recV (runS S n ω j E) x) := by
  have hreg := (runOf ((S.extra n).viol.rows (S.z n)) ((S.R n).dag (S.z n)) ω (min j (S.z n).H.m) (min_le_right _ _)).buf.1.2
  have hin := fun E (hE : E ∈ goodE S n) => excE_cuts (S.extra n).viol (S.z n) (dag0 S n) ((S.R n).dag (S.z n))
    (by exact_mod_cast hE.2) ω (min j (S.z n).H.m) (min_le_right _ _)
  have hop : IsOpen (goodE S n) := isOpen_Ioo.sdiff (excS S n).finite_toSet.isClosed
  have hc : ContinuousOn (fun E => ((recV (runS S n ω j E) x : ℝ) : ℂ)) (goodE S n) := fun E hE => by
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := ((recV (runS S n ω j E) x : ℝ) : ℂ))).congr ?_
    filter_upwards [hop.mem_nhds hE, eventually_sameCell (by exact_mod_cast hin E hE)] with e h1 h2
    have h3 := hreg.a_const E hE.1 e h1.1 h2 x
    unfold recV
    have h4 := hreg.kind_const E hE.1 e h1.1 h2 x
    exact congrArg₂ (fun (k : SiteKind) (r : ℝ) => ((Anderson3D.signVal (decide (k ≠ .auxiliary ∧ 0 < r)) : ℝ) : ℂ)) h4 h3
  have h1 := Complex.measurable_re.comp (measurable_indicator_of_cont (goodE_meas S n) hc)
  have h2 : ((goodE S n).indicator fun E => recV (runS S n ω j E) x) =
      Complex.re ∘ (goodE S n).indicator fun E => ((recV (runS S n ω j E) x : ℝ) : ℂ) := by
    funext E
    by_cases hE : E ∈ goodE S n <;> simp [hE]
  rw [h2]; exact h1

variable (j₀ : ℕ) (K : Coup S)

/-- Records of the stages from `j₀` on. -/
def envR (n : ℕ) (z : K.Ω × ℝ) (s : ℕ) : StageRec (side S n) := recOn (runS S n (K.π n z.1) (j₀ + s)) (goodE S n) z.2

/-- Exact fields of the stages from `j₀` on. -/
def envW (n : ℕ) (z : K.Ω × ℝ) (s : ℕ) (x : Torus3D (side S n)) : ℂ :=
  (goodE S n).indicator (fun E => recW (runS S n (K.π n z.1) (j₀ + s) E) x) z.2

/-- Signs of the stored reports of the stages from `j₀` on. -/
def envV (n : ℕ) (z : K.Ω × ℝ) (s : ℕ) (x : Torus3D (side S n)) : ℝ :=
  (goodE S n).indicator (fun E => recV (runS S n (K.π n z.1) (j₀ + s) E) x) z.2

/-- Constant of the ranges of the marks. -/
def envC : ℝ := max (S.z 0).P.C_A (S.z 0).P.C_r

/-- **The environments of the run.** -/
def envY (bd : ℕ → Site3D → ℝ) (K : Coup S) : EnvD K.Ω (side S) where
  Env := EnvSp (envC S) bd
  X n ω E := EnvSp.envOf (envC S) bd (envR S j₀ K n (ω, E)) (envW S j₀ K n (ω, E)) (envV S j₀ K n (ω, E))
  mD := EnvSp.mD
  mA := EnvSp.mA
  md := EnvSp.md
  mg := EnvSp.mg
  mW := EnvSp.mW
  mV := EnvSp.mV

/-- The environment is jointly measurable in the sample and the energy. -/
theorem envY_meas (bd : ℕ → Site3D → ℝ) (n : ℕ) (x : Torus3D (side S n)) :
    Measurable fun z : K.Ω × ℝ => (envY S j₀ bd K).X n z.1 z.2 x := by
  refine EnvSp.measurable_envOf (r := envR S j₀ K n) (W := envW S j₀ K n) (V := envV S j₀ K n) (fun s x => ?_) (fun s x => ?_)
    (fun s x => ?_) (fun s x y => ?_) (fun s x => ?_) (fun s x => ?_) x
  · exact K.meas_prod n (α := Prop) (g := fun w E => x ∈ (recOn (runS S n w (j₀ + s)) (goodE S n) E).D)
      (fun w => measurableSet_setOfPred.1 ((runS_exact S n w _).recMeas.D x)) (MeasurableSet.of_discrete (s := {p : Prop | p}))
  · exact K.meas_prod n (g := fun w E => (recOn (runS S n w (j₀ + s)) (goodE S n) E).a x) fun w => (runS_exact S n w _).recMeas.a x
  · exact K.meas_prod n (g := fun w E => (recOn (runS S n w (j₀ + s)) (goodE S n) E).d x) fun w => (runS_exact S n w _).recMeas.d x
  · exact K.meas_prod n (g := fun w E => (recOn (runS S n w (j₀ + s)) (goodE S n) E).g x y) fun w => (runS_exact S n w _).recMeas.g x y
  · exact K.meas_prod n (g := fun w E => (goodE S n).indicator (fun E => recW (runS S n w (j₀ + s) E) x) E)
      fun w => (runS_exact S n w _).r x
  · exact K.meas_prod n (g := fun w E => (goodE S n).indicator (fun E => recV (runS S n w (j₀ + s) E) x) E)
      fun w => runS_sgn S n w _ x

/-- **Ranges**: on good energies the marks of a legal state are in range. -/
lemma env_range {n s : ℕ} (hs : j₀ + s ≤ (S.z n).H.m) {z : K.Ω × ℝ} (hz : z.2 ∈ goodE S n) {bd : Site3D → ℝ}
    (hg : ∀ (x : Torus3D (side S n)) (w : Site3D), Canon (side S n) w →
      ‖(recOf (runS S n (K.π n z.1) (j₀ + s) z.2)).g x (x + projTorus (side S n) w)‖ ^ 2 ≤ bd w) :
    EnvSp.InRange (envC S) bd (envR S j₀ K n z s) (envW S j₀ K n z s) (envV S j₀ K n z s) := by
  obtain ⟨-, hl⟩ := runS_legal S hs (K.π n z.1) hz
  have e1 : envR S j₀ K n z s = recOf (runS S n (K.π n z.1) (j₀ + s) z.2) := recOn_of_mem hz
  have e2 : envW S j₀ K n z s = recW (runS S n (K.π n z.1) (j₀ + s) z.2) := funext fun x => indicator_of_mem hz _
  have e3 : envV S j₀ K n z s = recV (runS S n (K.π n z.1) (j₀ + s) z.2) := funext fun x => indicator_of_mem hz _
  rw [e1, e2, e3]
  have c1 : (S.z n).P.C_A ≤ envC S := le_max_left _ _
  have c2 : (S.z n).P.C_r ≤ envC S := le_max_right _ _
  have c0 : 0 ≤ envC S := ((S.z 0).P.hcr_pos.trans_le (S.z 0).P.hcr_le).le.trans (le_max_right _ _)
  generalize runS S n (K.π n z.1) (j₀ + s) z.2 = Q at hl hg ⊢
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, hg⟩
  · change |if x ∈ Q.activeSet then ‖Q.siteA x‖ else 0| ≤ _
    split_ifs with hx
    · rw [abs_of_nonneg (norm_nonneg _)]; exact (hl.A_bounds x hx).2.1.trans c1
    · rwa [abs_zero]
  · rw [← recW_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    unfold recW
    split_ifs with hx
    · exact (hl.r_bounds x hx).2.2.trans c2
    · rwa [norm_zero]
  · unfold recV Anderson3D.signVal
    split_ifs <;> simp
  · unfold recW
    split_ifs with hx
    · exact (hl.r_bounds x hx).2.2.trans c2
    · rwa [norm_zero]

variable {j₀ K}

/-- **Finitely many coordinates suffice**: if every continuous function of finitely many coordinates of the environment is a
limit in mean of local fields, the environments satisfy `EnvRun`. -/
theorem envRun_of_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ → ℕ}
    [∀ n, NeZero (L n)] {C : ℝ} {bd : ℕ → Site3D → ℝ} {X : ∀ n, Ω → Torus3D (L n) → EnvSp C bd}
    (hm : ∀ n x, Measurable fun ω => X n ω x) (heq : ∀ n ω x (w : Site3D), X n ω (x + projTorus (L n) w) = w +ᵥ X n ω x)
    (h : ∀ (G : C(EnvSp C bd, ℝ)) (I : Finset (Site3D × ℕ × MarkIx)), ∀ ε > 0,
      ∃ (f : ∀ n, Ω → Torus3D (L n) → ℝ) (M c : ℝ), LocalField atTop P L f M c ∧
        ∀ᶠ n in atTop, ∫ ω, avg (L n) (fun x => |G (EnvSp.keep I (X n ω x)) - f n ω x|) ∂P ≤ ε) :
    EnvRun atTop P L X := by
  refine ⟨hm, heq, fun G ε hε => ?_⟩
  obtain ⟨I, hI⟩ := EnvSp.exists_fin_dep G (half_pos hε)
  obtain ⟨f, M, c, hf, hlim⟩ := h G I (ε / 2) (half_pos hε)
  refine ⟨f, M, c, hf, ?_⟩
  filter_upwards [hlim] with n hn
  obtain ⟨B, hB⟩ := exists_abs_le G
  have hG : Measurable G := G.continuous.measurable
  have hint : ∀ g : Ω → Torus3D (L n) → EnvSp C bd, (∀ x, Measurable fun ω => g ω x) →
      Integrable (fun ω => avg (L n) fun x => |G (g ω x) - f n ω x|) P := fun g hg => by
    refine Integrable.const_mul (integrable_finsetSum _ fun x _ => ?_) _
    refine Integrable.of_bound (measurable_norm.comp ((hG.comp (hg x)).sub (hf.meas n x))).aestronglyMeasurable (B + M)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hB _) (hf.bdd n ω x))
  have h1 := hint (X n) (hm n)
  have h2 := hint (fun ω x => EnvSp.keep I (X n ω x)) fun x => (EnvSp.continuous_keep I).measurable.comp (hm n x)
  have h3 : ∀ ω, avg (L n) (fun x => |G (X n ω x) - f n ω x|) ≤
      ε / 2 + avg (L n) fun x => |G (EnvSp.keep I (X n ω x)) - f n ω x| := fun ω => by
    have hL : (0 : ℝ) < (L n : ℝ) ^ 3 := by
      have : (0 : ℝ) < L n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
      positivity
    have hc : ((Finset.univ : Finset (Torus3D (L n))).card : ℝ) = (L n : ℝ) ^ 3 := by
      rw [Finset.card_univ, card_torus3D]; push_cast; rfl
    have h4 : ∑ x : Torus3D (L n), |G (X n ω x) - f n ω x| ≤
        (L n : ℝ) ^ 3 * (ε / 2) + ∑ x, |G (EnvSp.keep I (X n ω x)) - f n ω x| := by
      rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => (abs_sub_le _ _ _).trans (add_le_add (hI _) le_rfl)
    unfold avg
    refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hL.le)).trans_eq ?_
    rw [mul_add, inv_mul_cancel_left₀ hL.ne']
  refine (integral_mono h1 ((integrable_const (ε / 2)).add h2) h3).trans ?_
  rw [integral_add' (integrable_const _) h2, integral_const, probReal_univ, one_smul]
  linarith

lemma meas_slice {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {f : A → ℝ → B}
    (h : Measurable fun z : A × ℝ => f z.1 z.2) (E : ℝ) : Measurable fun ω => f ω E := h.comp measurable_prodMk_right

/-- The environments at one energy are measurable in the sample. -/
lemma envY_meas_one (bd : ℕ → Site3D → ℝ) (E : ℝ) (n : ℕ) (x : Torus3D (side S n)) :
    Measurable fun ω => (envY S j₀ bd K).X n ω E x :=
  meas_slice (f := fun ω E => (envY S j₀ bd K).X n ω E x) (envY_meas S j₀ K bd n x) E

/-- `EnvRun` for the environments of the run at one energy, from functions of finitely many coordinates. -/
theorem envY_run {bd : ℕ → Site3D → ℝ} {E : ℝ}
    (h : ∀ (G : C(EnvSp (envC S) bd, ℝ)) (I : Finset (Site3D × ℕ × MarkIx)), ∀ ε > 0,
      ∃ (f : ∀ n, K.Ω → Torus3D (side S n) → ℝ) (M c : ℝ), LocalField atTop K.P (side S) f M c ∧
        ∀ᶠ n in atTop, ∫ ω, avg (side S n) (fun x => |G (EnvSp.keep I ((envY S j₀ bd K).X n ω E x)) - f n ω x|) ∂K.P ≤ ε) :
    EnvRun atTop K.P (side S) fun n ω x => (envY S j₀ bd K).X n ω E x :=
  envRun_of_fin (X := fun n ω x => (envY S j₀ bd K).X n ω E x) (envY_meas_one S bd E)
    (fun _ _ x w => EnvSp.envOf_add _ _ _ x w) h

/-- The bounds of `exists_WV_run` as a property of the sequence. -/
def WVBound (J : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ s, J ≤ s → ∀ n, s ≤ (S.z n).H.m → ∀ ω : (S.z n).Om,
    ¬ (S.R n).disc (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut (S.z n) ω → ∀ E ∈ goodE S n,
      avg (side S n) (fun x => if x ∈ (recOf (runS S n ω s E)).D ∧ x ∉ (recOf (runS S n ω (S.z n).H.m E)).D then 1 else 0) ≤ δ s ∧
      avg (side S n) (fun x => ‖recW (runS S n ω (S.z n).H.m E) x - recW (runS S n ω s E) x‖) ≤ δ s ∧
      avg (side S n) (fun x => |Anderson3D.signVal (fullOmegaTrueSign ω x) - recV (runS S n ω s E) x|) ≤ δ s

lemma exists_WVBound (hβ : β < 1) : ∃ J δ, (∀ s, 0 ≤ δ s) ∧ Tendsto δ atTop (𝓝 0) ∧ WVBound S J δ := by
  obtain ⟨J, δ, h0, h1, h⟩ := exists_WV_run S hβ (sig_pos S)
  refine ⟨J, δ, h0, h1, fun s hJ n hs ω hω E hE => ?_⟩
  obtain ⟨f1, g1⟩ := runS_finSt S hs ω
  obtain ⟨f2, g2⟩ := runS_finSt S le_rfl ω
  have h3 := h s hJ n hs ω E (g2 E hE).1 (g2 E hE).2 (pending_of_good S n ω hω (g2 E hE).1 (g2 E hE).2)
  rwa [f1 E, f2 E] at h3

/-- **`bd` bounds the rows of `g`** at the stages from `j₀` on, for almost all horizons, on good energies. -/
structure RowBound (j₀ : ℕ) (bd : ℕ → Site3D → ℝ) : Prop where
  nonneg : ∀ s w, 0 ≤ bd s w
  summable : ∀ s, Summable fun w => (1 + siteNorm w ^ 2) * bd s w
  row : ∀ s, ∀ᶠ n in atTop, j₀ + s ≤ (S.z n).H.m ∧ ∀ (ω : (S.z n).Om), ∀ E ∈ goodE S n, ∀ (x : Torus3D (side S n)) (w : Site3D),
    Canon (side S n) w → ‖(recOf (runS S n ω (j₀ + s) E)).g x (x + projTorus (side S n) w)‖ ^ 2 ≤ bd s w

variable {S} in
/-- **All marks of a fixed stage are in range**, for almost all horizons, all samples and all good energies. -/
lemma RowBound.inRange {bd : ℕ → Site3D → ℝ} (h : RowBound S j₀ bd) (K : Coup S) (s : ℕ) : ∀ᶠ n in atTop, ∀ z : K.Ω × ℝ,
    z.2 ∈ goodE S n → EnvSp.InRange (envC S) (bd s) (envR S j₀ K n z s) (envW S j₀ K n z s) (envV S j₀ K n z s) := by
  filter_upwards [h.row s] with n hn z hz
  exact env_range S j₀ K hn.1 hz fun x w hw => hn.2 (K.π n z.1) z.2 hz x w hw

lemma exists_rowBound (hβ : β < 1) (j₀ : ℕ) : ∃ bd, RowBound S j₀ bd := by
  choose bd h0 h1 h2 using exists_tail_run S hβ (sig_pos S)
  refine ⟨fun s => bd (j₀ + s), fun s => h0 _, fun s => h1 _, fun s => ?_⟩
  filter_upwards [S.m_lim.eventually_ge_atTop (j₀ + s), h2 (j₀ + s)] with n h3 h4
  refine ⟨h3, fun ω E hE x w hw => ?_⟩
  obtain ⟨f1, g1⟩ := runS_finSt S h3 ω
  have h5 := h4 h3 ω E (g1 _ hE).1 (g1 _ hE).2 x w hw
  rwa [f1] at h5

/-- **`Prefix` for the run**, for one sequence with given bounds. -/
theorem prefix_of_bound (hβ : β < 1) {J : ℕ} {δ : ℕ → ℝ} (hδ0 : ∀ s, 0 ≤ δ s) (hδ : Tendsto δ atTop (𝓝 0)) (hWV : WVBound S J δ)
    {j₀ : ℕ} (hJ : J ≤ j₀) (hj : ∀ n, j₀ ≤ (S.z n).H.m) {bd : ℕ → Site3D → ℝ} (hbd : RowBound S j₀ bd) (K : Coup S)
    (hrun : ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))),
      EnvRun atTop K.P (side S) fun n ω x => (envY S j₀ bd K).X n ω E x) :
    ∃ law : Kernel ℝ (envY S j₀ bd K).Env, (theRun S j₀ K (envY S j₀ bd K) law).Prefix
      fun s => δ (j₀ + s) * (bandV a b - bandU a b) := by
  have hσ : 0 < σ := sig_pos S
  have huv : bandU a b < bandV a b := (S.z 0).P.huv
  have hX := envY_meas S j₀ K bd
  have hLlim : Tendsto (side S) atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun n => ?_) S.side_big)
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ ((S.z n).H.clock_pos _).le ((S.z n).H.clock_le_one _))
  obtain ⟨law, hmk, herg, hconv⟩ := exists_kernel hX hLlim huv hrun
  refine ⟨law, ?_⟩
  have hB : (theRun S j₀ K (envY S j₀ bd K) law).Basic := run_basic hβ hj hX
  have hmean : ∀ {n s} {f : K.Ω → ℝ → ℝ}, (∀ z ∈ (theRun S j₀ K (envY S j₀ bd K) law).S n, f z.1 z.2 ≤ δ (j₀ + s)) →
      (theRun S j₀ K (envY S j₀ bd K) law).MeanLe n f (δ (j₀ + s) * (bandV a b - bandU a b)) := fun {n s f} h => by
    have h1 := meanLe_of_le hB n (hδ0 (j₀ + s)) h
    rwa [show (theRun S j₀ K (envY S j₀ bd K) law).ℓ = bandV a b - bandU a b from max_eq_left (sub_pos.2 huv).le] at h1
  have hm : ∀ s, ∀ᶠ n in atTop, j₀ + s ≤ (S.z n).H.m := fun s => S.m_lim.eventually_ge_atTop _
  have hmarks := hbd.inRange K
  have hdat : ∀ s, ∀ᶠ n in atTop, ∀ z ∈ (theRun S j₀ K (envY S j₀ bd K) law).S n, _ := fun s =>
    (hm s).mono fun n h1 (z : K.Ω × ℝ) (hz : z.1 ∉ K.bad n ∧ z.2 ∈ goodE S n) =>
      hWV (j₀ + s) (by omega) n h1 (K.π n z.1) hz.1 z.2 hz.2
  have hfin : ∀ n (z : K.Ω × ℝ), z.2 ∈ goodE S n → (theRun S j₀ K (envY S j₀ bd K) law).fin n z.1 z.2 =
      recOf (runS S n (K.π n z.1) (S.z n).H.m z.2) := fun n z hz => by
    change recOn (runS S n (K.π n z.1) (j₀ + ((S.z n).H.m - j₀))) (goodE S n) z.2 = _
    rw [Nat.add_sub_cancel' (hj n)]; exact recOn_of_mem hz
  exact
    { ergodic := fun E _ => herg E
      markov := hmk
      equivar := fun n ω E x w => EnvSp.envOf_add _ _ _ x w
      conv := fun G => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv G) (fun _ => bot_le)
        fun n => lintegral_mono' Measure.restrict_le_self le_rfl
      marks := fun s => by
        filter_upwards [hmarks s] with n h z hz x
        obtain ⟨h1, h2, h3, -, -, h4⟩ := (h z hz.2).marks (b := bd) x
        exact ⟨h1, h2, h3, h4⟩
      tail := fun s => ⟨bd s, hbd.summable s, fun w y =>
        EnvSp.norm_mg_sq_le (C := envC S) (b := bd) (hbd.nonneg s w) y⟩
      cover := fun s => by
        obtain ⟨r, hr⟩ := exists_cover_run S hβ hσ (j₀ + s)
        refine ⟨r, ?_⟩
        filter_upwards [hr, hm s] with n h1 h2 z hz x
        obtain ⟨f1, g1⟩ := runS_finSt S h2 (K.π n z.1)
        have h3 := h1 h2 (K.π n z.1) z.2 (g1 _ hz.2).1 (g1 _ hz.2).2 x
        rw [f1] at h3
        rw [run_st hz]; exact h3
      δ_lim := by
        have h := (hδ.comp (tendsto_add_atTop_nat j₀)).mul_const (bandV a b - bandU a b)
        rw [zero_mul] at h
        exact h.congr fun s => by rw [Function.comp_apply, Nat.add_comm]
      removal := fun s => by
        filter_upwards [hdat s] with n h
        refine hmean fun z hz => ?_
        rw [hfin n z hz.2, run_st hz]
        exact (h z hz).1
      W_approx := fun s => by
        filter_upwards [hdat s, hmarks s] with n h h'
        refine hmean fun z hz => ?_
        refine le_trans (le_of_eq ?_) (h z hz).2.1
        refine congrArg _ (funext fun x => ?_)
        obtain ⟨-, -, -, -, h5, -⟩ := (h' z hz.2).marks (b := bd) x
        have e1 : envW S j₀ K n z s x = recW (runS S n (K.π n z.1) (j₀ + s) z.2) x := indicator_of_mem hz.2 _
        have e2 : runW S n (K.π n z.1) z.2 x = recW (runS S n (K.π n z.1) (S.z n).H.m z.2) x := indicator_of_mem hz.2 _
        rw [← e1, ← e2, ← h5]; rfl
      V_approx := fun s => by
        filter_upwards [hdat s, hmarks s] with n h h'
        refine hmean fun z hz => ?_
        refine le_trans (le_of_eq ?_) (h z hz).2.2
        refine congrArg _ (funext fun x => ?_)
        obtain ⟨-, -, -, h5, -, -⟩ := (h' z hz.2).marks (b := bd) x
        have e1 : envV S j₀ K n z s x = recV (runS S n (K.π n z.1) (j₀ + s) z.2) x := indicator_of_mem hz.2 _
        rw [← e1, ← h5]; rfl }

/-- **`Prefix` for the run, from the limit law**, for all shifted sequences with one first stage `J` and one `δ`.  The radii
`bd` may be any bounds of the rows of `g` (`RowBound`; they exist by `exists_rowBound`), so that all marks are in range. -/
theorem exists_prefix (hβ : β < 1) : ∃ (J : ℕ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧ ∀ n₀ j₀, J ≤ j₀ →
    (∀ n, j₀ ≤ ((shift S n₀).z n).H.m) → (∃ bd, RowBound (shift S n₀) j₀ bd) ∧
      ∀ bd, RowBound (shift S n₀) j₀ bd → ∀ K : Coup (shift S n₀),
      (∀ n x, Measurable fun z : K.Ω × ℝ => (envY (shift S n₀) j₀ bd K).X n z.1 z.2 x) ∧
      ((∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))),
          EnvRun atTop K.P (side (shift S n₀)) fun n ω x => (envY (shift S n₀) j₀ bd K).X n ω E x) →
        ∃ law : Kernel ℝ (envY (shift S n₀) j₀ bd K).Env,
          (theRun (shift S n₀) j₀ K (envY (shift S n₀) j₀ bd K) law).Prefix fun s => δ (j₀ + s)) := by
  obtain ⟨J, δ, h0, h1, h2⟩ := exists_WVBound S hβ
  refine ⟨J, fun s => δ s * (bandV a b - bandU a b), by simpa using h1.mul_const (bandV a b - bandU a b),
    fun n₀ j₀ hJ hj => ⟨exists_rowBound _ hβ j₀, fun bd hbd K => ⟨envY_meas _ _ _ _, fun h => ?_⟩⟩⟩
  have h3 : WVBound (shift S n₀) J δ := fun s hs n => h2 s hs (n + n₀)
  exact prefix_of_bound (shift S n₀) hβ h0 h1 h3 hJ hj hbd K h

end PrefixRun

end

end Anderson3D.BdryRun
