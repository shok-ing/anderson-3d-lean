import Anderson3D.DiffuIface

/-!
# The space of environments and its marks

An environment assigns to every displacement `u ∈ ℤ³`, every stage `s` and every kind of mark a complex number in a closed ball
whose radius depends on the stage and the kind. The kinds are: the mask, `|A|`, `d = Im r`, the exact field `r`, the sign of the
stored report, and for every `w ∈ ℤ³` the entry `g(0, w)`, with radius `√(b s w)`.

* `EnvSp C b` : the space; compact, Hausdorff, second countable, Borel, with the continuous action `(w +ᵥ y) u = y (u + w)`.
* `EnvSp.mD`, `mA`, `md`, `mW`, `mV`, `mg` : the marks, continuous on the whole space; `norm_mg_sq_le` : the bound of `g` holds at
  every point of the space.
* `envOf` : the environment of a record seen from a site; `envOf_add` : covariance; `measurable_envOf`; the values of the marks are
  the values of the record wherever these are in range.
* `exists_fin_dep` : a continuous function is uniformly close to a function of finitely many coordinates.
-/

namespace Anderson3D.Diffu

open Set Filter Topology MeasureTheory Metric
open Anderson3D Anderson3D.Operator
open scoped Uniformity

noncomputable section

/-- Kinds of marks: five numbers at the site, and the row of `g`. -/
abbrev MarkIx := Fin 5 ⊕ Site3D

/-- Radius of a mark. -/
def markRad (C : ℝ) (b : ℕ → Site3D → ℝ) (s : ℕ) : MarkIx → ℝ
  | .inl _ => max 1 C
  | .inr w => √(b s w)

lemma markRad_nonneg (C : ℝ) (b : ℕ → Site3D → ℝ) (s : ℕ) (i : MarkIx) : 0 ≤ markRad C b s i := by
  cases i with
  | inl _ => exact zero_le_one.trans (le_max_left _ _)
  | inr w => exact Real.sqrt_nonneg _

/-- **The space of environments.** -/
def EnvSp (C : ℝ) (b : ℕ → Site3D → ℝ) : Type :=
  ∀ q : Site3D × ℕ × MarkIx, closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)

namespace EnvSp

variable {C : ℝ} {b : ℕ → Site3D → ℝ}

instance : TopologicalSpace (EnvSp C b) :=
  inferInstanceAs (TopologicalSpace (∀ q : Site3D × ℕ × MarkIx, closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)))
instance : T2Space (EnvSp C b) :=
  inferInstanceAs (T2Space (∀ q : Site3D × ℕ × MarkIx, closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)))
instance : CompactSpace (EnvSp C b) := by
  have : ∀ q : Site3D × ℕ × MarkIx, CompactSpace (closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)) := fun q =>
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact inferInstanceAs (CompactSpace (∀ q : Site3D × ℕ × MarkIx, closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)))
instance : SecondCountableTopology (EnvSp C b) :=
  inferInstanceAs (SecondCountableTopology (∀ q : Site3D × ℕ × MarkIx, closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)))
instance : MeasurableSpace (EnvSp C b) :=
  inferInstanceAs (MeasurableSpace (∀ q : Site3D × ℕ × MarkIx, closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)))
instance : BorelSpace (EnvSp C b) :=
  inferInstanceAs (BorelSpace (∀ q : Site3D × ℕ × MarkIx, closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)))

/-- Translations of the origin. -/
instance : AddAction Site3D (EnvSp C b) where
  vadd w y := fun q => y (q.1 + w, q.2)
  zero_vadd y := by
    funext q
    change y (q.1 + 0, q.2) = y q
    rw [add_zero]
  add_vadd v w y := by
    funext q
    change y (q.1 + (v + w), q.2) = y (q.1 + v + w, q.2)
    rw [add_assoc]

lemma vadd_apply (w : Site3D) (y : EnvSp C b) (q : Site3D × ℕ × MarkIx) : (w +ᵥ y) q = y (q.1 + w, q.2) := rfl

lemma continuous_coord (q : Site3D × ℕ × MarkIx) : Continuous fun y : EnvSp C b => (y q : ℂ) :=
  continuous_subtype_val.comp (continuous_apply (A := fun q : Site3D × ℕ × MarkIx => closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)) q)

instance : ContinuousConstVAdd Site3D (EnvSp C b) where
  continuous_const_vadd w := continuous_pi fun q =>
    continuous_apply (A := fun q : Site3D × ℕ × MarkIx => closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)) (q.1 + w, q.2)

/-! ## Marks -/

/-- A coordinate at the origin. -/
def co (s : ℕ) (i : MarkIx) : C(EnvSp C b, ℂ) := ⟨fun y => (y (0, s, i) : ℂ), continuous_coord _⟩

lemma norm_co_le (s : ℕ) (i : MarkIx) (y : EnvSp C b) : ‖co s i y‖ ≤ markRad C b s i := by
  have h := (y (0, s, i)).2
  rwa [mem_closedBall, dist_zero_right] at h

/-- Real part of a coordinate at the origin. -/
def coR (s : ℕ) (i : Fin 5) : C(EnvSp C b, ℝ) := ⟨fun y => (co s (.inl i) y).re, Complex.continuous_re.comp (co s _).continuous⟩

/-- Mask. -/
def mD (s : ℕ) : C(EnvSp C b, ℝ) := coR s 0
/-- Modulus of `A`. -/
def mA (s : ℕ) : C(EnvSp C b, ℝ) := coR s 1
/-- Damping. -/
def md (s : ℕ) : C(EnvSp C b, ℝ) := coR s 2
/-- Sign of the stored report. -/
def mV (s : ℕ) : C(EnvSp C b, ℝ) := coR s 3
/-- Exact field. -/
def mW (s : ℕ) : C(EnvSp C b, ℂ) := co s (.inl 4)
/-- Row of the Green matrix. -/
def mg (s : ℕ) (w : Site3D) : C(EnvSp C b, ℂ) := co s (.inr w)

/-- **The bound of the row holds at every point of the space.** -/
theorem norm_mg_sq_le {s : ℕ} {w : Site3D} (h : 0 ≤ b s w) (y : EnvSp C b) : ‖mg s w y‖ ^ 2 ≤ b s w :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_co_le s (.inr w) y) 2).trans_eq (Real.sq_sqrt h)

/-! ## The environment of a record -/

/-- A number, put to zero if it is out of range. -/
def cut {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : closedBall (0 : ℂ) r :=
  ⟨if ‖z‖ ≤ r then z else 0, by
    rw [mem_closedBall, dist_zero_right]
    split_ifs with h
    · exact h
    · rwa [norm_zero]⟩

lemma cut_of {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (h : ‖z‖ ≤ r) : (cut hr z : ℂ) = z := ite_eq_left h

lemma measurable_cut {r : ℝ} (hr : 0 ≤ r) : Measurable (cut hr) :=
  (Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const).subtype_mk

section Rec

variable {L : ℕ}

/-- The marks of one stage at the site `x`: `W` is the exact field, `V` the sign of the report. -/
def raw (r : StageRec L) (W : Torus3D L → ℂ) (V : Torus3D L → ℝ) (x : Torus3D L) : MarkIx → ℂ
  | .inl i => ![(if x ∈ r.D then 1 else 0), (r.a x : ℂ), (r.d x : ℂ), (V x : ℂ), W x] i
  | .inr w => if Canon L w then r.g x (x + projTorus L w) else 0

/-- **The environment of the records of all stages, seen from `x`.** -/
def envOf (C : ℝ) (b : ℕ → Site3D → ℝ) (r : ℕ → StageRec L) (W : ℕ → Torus3D L → ℂ) (V : ℕ → Torus3D L → ℝ) (x : Torus3D L) :
    EnvSp C b := fun q => cut (markRad_nonneg C b q.2.1 q.2.2) (raw (r q.2.1) (W q.2.1) (V q.2.1) (x + projTorus L q.1) q.2.2)

variable (r : ℕ → StageRec L) (W : ℕ → Torus3D L → ℂ) (V : ℕ → Torus3D L → ℝ)

/-- **Covariance.** -/
theorem envOf_add (x : Torus3D L) (w : Site3D) : envOf C b r W V (x + projTorus L w) = w +ᵥ envOf C b r W V x := by
  funext q
  rw [vadd_apply]
  change cut _ (raw _ _ _ (x + projTorus L w + projTorus L q.1) q.2.2) = cut _ (raw _ _ _ (x + projTorus L (q.1 + w)) q.2.2)
  have h : projTorus L (q.1 + w) = projTorus L w + projTorus L q.1 := by
    funext i; simp only [projTorus, Pi.add_apply, Int.cast_add]; ring
  rw [h, add_assoc]

/-- The value of a coordinate at the origin, if it is in range. -/
lemma co_envOf {s : ℕ} {i : MarkIx} {x : Torus3D L} (h : ‖raw (r s) (W s) (V s) x i‖ ≤ markRad C b s i) :
    co s i (envOf C b r W V x) = raw (r s) (W s) (V s) x i := by
  have h0 : x + projTorus L 0 = x := by
    funext i; simp only [projTorus, Pi.add_apply, Pi.zero_apply, Int.cast_zero, add_zero]
  change (cut (markRad_nonneg C b s i) (raw (r s) (W s) (V s) (x + projTorus L 0) i) : ℂ) = _
  rw [h0]; exact cut_of _ h

variable {r W V}

/-- Ranges of the marks of one stage. -/
structure InRange (C : ℝ) (b : Site3D → ℝ) (r : StageRec L) (W : Torus3D L → ℂ) (V : Torus3D L → ℝ) : Prop where
  a : ∀ x, |r.a x| ≤ C
  d : ∀ x, |r.d x| ≤ C
  V : ∀ x, |V x| ≤ 1
  W : ∀ x, ‖W x‖ ≤ C
  g : ∀ x w, Canon L w → ‖r.g x (x + projTorus L w)‖ ^ 2 ≤ b w

lemma InRange.raw_le {s : ℕ} (h : InRange C (b s) (r s) (W s) (V s)) (x : Torus3D L) (i : MarkIx) :
    ‖raw (r s) (W s) (V s) x i‖ ≤ markRad C b s i := by
  have h1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have h2 : C ≤ max 1 C := le_max_right _ _
  rcases i with i | w
  · change ‖(![(if x ∈ (r s).D then (1 : ℂ) else 0), ((r s).a x : ℂ), ((r s).d x : ℂ), (V s x : ℂ), W s x] : Fin 5 → ℂ) i‖ ≤ max 1 C
    fin_cases i
    · change ‖(if x ∈ (r s).D then (1 : ℂ) else 0)‖ ≤ _
      split_ifs
      · rwa [norm_one]
      · rw [norm_zero]; linarith
    · change ‖((r s).a x : ℂ)‖ ≤ _
      rw [Complex.norm_real]; exact (h.a x).trans h2
    · change ‖((r s).d x : ℂ)‖ ≤ _
      rw [Complex.norm_real]; exact (h.d x).trans h2
    · change ‖(V s x : ℂ)‖ ≤ _
      rw [Complex.norm_real]; exact (h.V x).trans h1
    · exact (h.W x).trans h2
  · change ‖if Canon L w then (r s).g x (x + projTorus L w) else 0‖ ≤ √(b s w)
    split_ifs with hw
    · exact Real.le_sqrt_of_sq_le (h.g x w hw)
    · rw [norm_zero]; exact Real.sqrt_nonneg _

/-- **The marks of an environment of a run are the data of the run.** -/
theorem InRange.marks {s : ℕ} (h : InRange C (b s) (r s) (W s) (V s)) (x : Torus3D L) :
    mD s (envOf C b r W V x) = (if x ∈ (r s).D then 1 else 0) ∧ mA s (envOf C b r W V x) = (r s).a x ∧
      md s (envOf C b r W V x) = (r s).d x ∧ mV s (envOf C b r W V x) = V s x ∧ mW s (envOf C b r W V x) = W s x ∧
      ∀ w, mg s w (envOf C b r W V x) = if Canon L w then (r s).g x (x + projTorus L w) else 0 := by
  have hc := fun i => co_envOf (C := C) (b := b) r W V (h.raw_le x i)
  have hre := fun i : Fin 5 => congrArg Complex.re (hc (.inl i))
  refine ⟨(hre 0).trans ?_, (hre 1).trans (Complex.ofReal_re _), (hre 2).trans (Complex.ofReal_re _),
    (hre 3).trans (Complex.ofReal_re _), hc (.inl 4), fun w => hc (.inr w)⟩
  change (if x ∈ (r s).D then (1 : ℂ) else 0).re = _
  split_ifs <;> simp

/-- **Measurability**: the environment is measurable if the records are. -/
theorem measurable_envOf {Z : Type*} [MeasurableSpace Z] {r : Z → ℕ → StageRec L} {W : Z → ℕ → Torus3D L → ℂ}
    {V : Z → ℕ → Torus3D L → ℝ} (hD : ∀ s x, MeasurableSet {z | x ∈ (r z s).D}) (ha : ∀ s x, Measurable fun z => (r z s).a x)
    (hd : ∀ s x, Measurable fun z => (r z s).d x) (hg : ∀ s x y, Measurable fun z => (r z s).g x y)
    (hW : ∀ s x, Measurable fun z => W z s x) (hV : ∀ s x, Measurable fun z => V z s x) (x : Torus3D L) :
    Measurable fun z => envOf C b (r z) (W z) (V z) x := by
  refine measurable_pi_iff.2 fun q => (measurable_cut _).comp ?_
  obtain ⟨u, s, i⟩ := q
  change Measurable fun z => raw (r z s) (W z s) (V z s) (x + projTorus L u) i
  generalize x + projTorus L u = y
  rcases i with i | w
  · fin_cases i
    · exact Measurable.ite (hD s y) measurable_const measurable_const
    · exact Complex.measurable_ofReal.comp (ha s y)
    · exact Complex.measurable_ofReal.comp (hd s y)
    · exact Complex.measurable_ofReal.comp (hV s y)
    · exact hW s y
  · change Measurable fun z => if Canon L w then (r z s).g y (y + projTorus L w) else 0
    split_ifs
    · exact hg s _ _
    · exact measurable_const

end Rec

/-! ## Functions of finitely many coordinates -/

open Classical in
/-- An environment with all coordinates outside `I` put to zero. -/
def keep (I : Finset (Site3D × ℕ × MarkIx)) (y : EnvSp C b) : EnvSp C b := fun q =>
  if q ∈ I then y q else ⟨0, by rw [mem_closedBall, dist_self]; exact markRad_nonneg _ _ _ _⟩

lemma keep_of {I : Finset (Site3D × ℕ × MarkIx)} {q : Site3D × ℕ × MarkIx} (hq : q ∈ I) (y : EnvSp C b) :
    keep I y q = y q := ite_eq_left hq

lemma keep_congr {I : Finset (Site3D × ℕ × MarkIx)} {y y' : EnvSp C b} (h : ∀ q ∈ I, y q = y' q) : keep I y = keep I y' := by
  funext q
  unfold keep
  split_ifs with hq
  · exact h q hq
  · rfl

lemma continuous_keep (I : Finset (Site3D × ℕ × MarkIx)) : Continuous (keep I : EnvSp C b → EnvSp C b) :=
  continuous_pi fun q => by
    unfold keep
    by_cases hq : q ∈ I
    · simp only [hq, ↓reduceIte]
      exact continuous_apply (A := fun q : Site3D × ℕ × MarkIx => closedBall (0 : ℂ) (markRad C b q.2.1 q.2.2)) q
    · simp only [hq, ↓reduceIte]
      exact continuous_const

/-- **A continuous function is uniformly close to one of finitely many coordinates.** -/
theorem exists_fin_dep (G : C(EnvSp C b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Finset (Site3D × ℕ × MarkIx), ∀ y, |G y - G (keep I y)| ≤ ε := by
  classical
  by_contra hcon
  push Not at hcon
  choose y hy using hcon
  -- a limit point of the counterexamples along the finite sets
  let U : Ultrafilter (Finset (Site3D × ℕ × MarkIx)) := Ultrafilter.of atTop
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_univ (X := EnvSp C b)).ultrafilter_le_nhds (U.map y) (by simp)
  have hUy : Tendsto y U (𝓝 y₀) := hy₀
  have h1 : Tendsto (fun I => keep I (y I)) U (𝓝 y₀) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    have h2 : Tendsto (fun I => y I q) U (𝓝 (y₀ q)) := (tendsto_pi_nhds.1 hUy) q
    refine h2.congr' ?_
    filter_upwards [Ultrafilter.of_le atTop (eventually_ge_atTop {q})] with I hI
    exact (keep_of (hI (Finset.mem_singleton_self q)) _).symm
  have h3 : Tendsto (fun I => |G (y I) - G (keep I (y I))|) U (𝓝 |G y₀ - G y₀|) :=
    (((G.continuous.tendsto y₀).comp hUy).sub ((G.continuous.tendsto y₀).comp h1)).abs
  rw [sub_self, abs_zero] at h3
  obtain ⟨I, hI⟩ := (h3.eventually_lt_const hε).exists
  exact absurd (hy I) (not_lt.2 hI.le)

end EnvSp

end

end Anderson3D.Diffu
