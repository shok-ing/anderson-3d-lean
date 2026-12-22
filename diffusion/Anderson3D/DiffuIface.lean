import Anderson3D.DiffuDefs

/-!
# Diffusion, analytic part: what is needed from the construction

`RunData σ u v` lists the objects: a sequence of runs `n = 0, 1, 2, …` on tori of side `L n`, on one probability
space. Run `n` has stages `0, …, M n`, clocks `t n j`, active data `st n j ω E` at each stage and a final diagonal
damping `W n ω E`. The run may use any steps. Stage `0` is a fixed late stage of the construction.
`RunData.Good` lists the properties. No property mentions time evolution, a diffusion constant, a homogenized matrix
or the limit of any response function. See Definition 4.1 of the diffusion paper.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory
open Anderson3D Anderson3D.Operator Anderson3D.TraceBridge
open AndersonTools
open scoped Matrix BigOperators

noncomputable section

/-- Invariant and ergodic law for an action of `ℤ³`. -/
structure ErgodicLaw {X : Type*} [MeasurableSpace X] [VAdd Site3D X] (μ : Measure X) : Prop where
  prob : IsProbabilityMeasure μ
  inv : ∀ u : Site3D, MeasurePreserving (fun x : X => u +ᵥ x) μ μ
  triv : ∀ s : Set X, MeasurableSet s → (∀ u : Site3D, (fun x : X => u +ᵥ x) ⁻¹' s = s) → μ s = 0 ∨ μ sᶜ = 0

/-- The objects of a family of runs. -/
structure RunData (σ u v : ℝ) where
  /-- sample space (true signs and all auxiliary seeds of all runs) -/
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  L : ℕ → ℕ
  [hL : ∀ n, NeZero (L n)]
  /-- true signs on the torus of run `n` -/
  sgn : ∀ n, Ω → Torus3D (L n) → Bool
  /-- number of the last stage -/
  M : ℕ → ℕ
  /-- clocks -/
  t : ℕ → ℕ → ℝ
  /-- limits of the clocks of the first stages -/
  τ : ℕ → ℝ
  st : ∀ n, ℕ → Ω → ℝ → StageRec (L n)
  /-- final diagonal damping, in units of the final clock -/
  W : ∀ n, Ω → ℝ → Torus3D (L n) → ℂ
  /-- retained pairs (sample, energy) -/
  S : ℕ → Set (Ω × ℝ)
  /-- discarded samples -/
  Bad : ℕ → Set Ω
  /-- sites whose directed paths of length `r` may miss the final active set; no energy here -/
  U : ∀ n, ℕ → Ω → Finset (Torus3D (L n))
  /-- space of environments (all marks of all fixed stages at all displacements) -/
  Env : Type
  [tE : TopologicalSpace Env]
  [cE : CompactSpace Env]
  [t2E : T2Space Env]
  [scE : SecondCountableTopology Env]
  [mE : MeasurableSpace Env]
  [bE : BorelSpace Env]
  [aE : AddAction Site3D Env]
  [cvE : ContinuousConstVAdd Site3D Env]
  /-- environment of run `n` seen from a site -/
  X : ∀ n, Ω → ℝ → Torus3D (L n) → Env
  /-- limit law of the environment at each energy -/
  law : Kernel ℝ Env
  /-- marks of stage `s`: mask, `a`, `d`, and `g(0, ·)` -/
  mD : ℕ → C(Env, ℝ)
  mA : ℕ → C(Env, ℝ)
  md : ℕ → C(Env, ℝ)
  mg : ℕ → Site3D → C(Env, ℂ)
  /-- prefix approximations of the final damping and of the true signs -/
  mW : ℕ → C(Env, ℂ)
  mV : ℕ → C(Env, ℝ)

attribute [instance] RunData.mΩ RunData.hL RunData.tE RunData.cE RunData.t2E RunData.scE RunData.mE RunData.bE
  RunData.aE RunData.cvE

namespace RunData

variable {σ u v : ℝ} (R : RunData σ u v)

/-- Sample and energy measure. -/
def Q : Measure (R.Ω × ℝ) := R.P.prod (volume.restrict (Ioo u v))

/-- Final clock. -/
def T (n : ℕ) : ℝ := R.t n (R.M n)

/-- Step ratio `t_{j+1} / t_j`. -/
def q (n j : ℕ) : ℝ := R.t n (j + 1) / R.t n j

/-- Final record. -/
def fin (n : ℕ) (ω : R.Ω) (E : ℝ) : StageRec (R.L n) := R.st n (R.M n) ω E

/-- `∫_{S n} f ≤ c` in the form used below: some integrable majorant has integral at most `c`. -/
def MeanLe (n : ℕ) (f : R.Ω → ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ F : R.Ω × ℝ → ℝ, Measurable F ∧ (∀ z, 0 ≤ F z) ∧ (∀ z ∈ R.S n, f z.1 z.2 ≤ F z) ∧
    ∫⁻ z, ENNReal.ofReal (F z) ∂R.Q ≤ ENNReal.ofReal c

/-- The seminorm of a random kernel is at most `c` in first mean on retained pairs. -/
def SemiMean (n : ℕ) {α β : Type} [Fintype α] [Fintype β] (N : R.Ω → ℝ → Matrix α β ℂ) (c : ℝ) : Prop :=
  ∃ F : R.Ω × ℝ → ℝ, Measurable F ∧ (∀ z, 0 ≤ F z) ∧ (∀ z ∈ R.S n, SemiLe (R.L n) (N z.1 z.2) (F z)) ∧
    ∫⁻ z, ENNReal.ofReal (F z) ∂R.Q ≤ ENNReal.ofReal c

/-- **Basic properties**: probability space, signs, clocks, measurability, discarded set. -/
structure Basic (R : RunData σ u v) : Prop where
  prob : IsProbabilityMeasure R.P
  sgn_meas : ∀ n, Measurable (R.sgn n)
  sgn_law : ∀ n, R.P.map (R.sgn n) = torusBernoulliMeasure (R.L n)
  t_pos : ∀ n j, 0 < R.t n j
  q_bounds : ∃ q₀ w₀ : ℝ, 0 < q₀ ∧ 0 < w₀ ∧ ∀ n j, 3 / 4 ≤ R.q n j ∧ R.q n j ≤ 1 - w₀
  t_lim : ∀ j, Tendsto (fun n => R.t n j) atTop (𝓝 (R.τ j))
  τ_pos : ∀ j, 0 < R.τ j
  M_lim : Tendsto R.M atTop atTop
  T_lim : Tendsto R.T atTop (𝓝 0)
  L_big : Tendsto (fun n => (R.L n : ℝ) * R.T n ^ 4) atTop atTop
  /-- the final clocks reach every small damping up to a factor tending to one -/
  reach : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ n, |R.T n / s - 1| ≤ ε
  S_meas : ∀ n, MeasurableSet (R.S n)
  Bad_meas : ∀ n, MeasurableSet (R.Bad n)
  Bad_lim : Tendsto (fun n => R.P (R.Bad n)) atTop (𝓝 0)
  S_lim : Tendsto (fun n => R.Q ({z | z.1 ∉ R.Bad n} \ R.S n) / ENNReal.ofReal (R.T n)) atTop (𝓝 0)
  D_meas : ∀ n j x, MeasurableSet {z : R.Ω × ℝ | x ∈ (R.st n j z.1 z.2).D}
  a_meas : ∀ n j x, Measurable fun z : R.Ω × ℝ => (R.st n j z.1 z.2).a x
  d_meas : ∀ n j x, Measurable fun z : R.Ω × ℝ => (R.st n j z.1 z.2).d x
  g_meas : ∀ n j x y, Measurable fun z : R.Ω × ℝ => (R.st n j z.1 z.2).g x y
  W_meas : ∀ n x, Measurable fun z : R.Ω × ℝ => R.W n z.1 z.2 x
  X_meas : ∀ n x, Measurable fun z : R.Ω × ℝ => R.X n z.1 z.2 x
  U_meas : ∀ n r x, MeasurableSet {ω | x ∈ R.U n r ω}

/-- **Records at the stage boundaries**, for retained pairs. `e j` is the relative error of stage `j`. -/
structure Records (R : RunData σ u v) (c C : ℝ) (e : ℕ → ℝ) : Prop where
  supp : ∀ n j, j ≤ R.M n → ∀ z ∈ R.S n, ∀ x, x ∉ (R.st n j z.1 z.2).D →
    (R.st n j z.1 z.2).a x = 0 ∧ (R.st n j z.1 z.2).d x = 0 ∧
      ∀ y, (R.st n j z.1 z.2).g x y = 0 ∧ (R.st n j z.1 z.2).g y x = 0
  bounds : ∀ n j, j ≤ R.M n → ∀ z ∈ R.S n, ∀ x ∈ (R.st n j z.1 z.2).D,
    c ≤ (R.st n j z.1 z.2).a x ∧ (R.st n j z.1 z.2).a x ≤ C ∧
      c ≤ (R.st n j z.1 z.2).d x ∧ (R.st n j z.1 z.2).d x ≤ C
  anti : ∀ n j, j < R.M n → ∀ z ∈ R.S n, (R.st n (j + 1) z.1 z.2).D ⊆ (R.st n j z.1 z.2).D
  dense : ∀ n, ∀ z ∈ R.S n, c * (R.L n : ℝ) ^ 3 ≤ ((R.fin n z.1 z.2).D.card : ℝ)
  symm : ∀ n j, j ≤ R.M n → ∀ z ∈ R.S n, (R.st n j z.1 z.2).gᵀ = (R.st n j z.1 z.2).g
  /-- Ward identity `Im g = t g d g*` -/
  ward : ∀ n j, j ≤ R.M n → ∀ z ∈ R.S n, Traces.matIm (R.st n j z.1 z.2).g =
    (R.t n j : ℂ) • ((R.st n j z.1 z.2).g * Matrix.diagonal (fun x => ((R.st n j z.1 z.2).d x : ℂ)) *
      (R.st n j z.1 z.2).gᴴ)
  /-- reset: `d Im g_xx = p² (1 + O(e))` -/
  reset : ∀ n j, j ≤ R.M n → ∀ z ∈ R.S n, ∀ x,
    |(R.st n j z.1 z.2).d x * ((R.st n j z.1 z.2).g x x).im - (R.st n j z.1 z.2).p x ^ 2| ≤
      e j * (R.st n j z.1 z.2).p x ^ 2
  /-- the coordinate `p` of a survivor changes by `O(e)` in one stage -/
  p_step : ∀ n j, j < R.M n → ∀ z ∈ R.S n, ∀ x ∈ (R.st n (j + 1) z.1 z.2).D,
    |(R.st n (j + 1) z.1 z.2).p x - (R.st n j z.1 z.2).p x| ≤ e j * (R.st n j z.1 z.2).p x
  /-- smallness of the kernel of squares without conjugation -/
  K_small : ∀ n j, j ≤ R.M n → ∀ z ∈ R.S n, Traces.OpNormLe ((R.st n j z.1 z.2).K (R.t n j)) (e j)

/-- **Energy comparison bounds**, 09/03 (13) and (14), for retained pairs. -/
structure Energy (R : RunData σ u v) (c C θ : ℝ) (e : ℕ → ℝ) : Prop where
  broad : ∀ n j, j ≤ R.M n → ∀ z ∈ R.S n, ∀ f, (R.st n j z.1 z.2).Neutral f →
    c * (Traces.vecNormSq f + θ * R.t n j * TrialUpdates.torusInvLap (R.L n) f) ≤
        (R.st n j z.1 z.2).inv (R.t n j) f ∧
      (R.st n j z.1 z.2).inv (R.t n j) f ≤
        C * (Traces.vecNormSq f + θ * R.t n j * TrialUpdates.torusInvLap (R.L n) f)
  affine : ∀ n j, j < R.M n → ∀ z ∈ R.S n, ∀ f, (R.st n (j + 1) z.1 z.2).Neutral f →
    let Y := R.q n j * (R.st n j z.1 z.2).inv (R.t n j) f +
      (1 - R.q n j) * ∑ x, ‖f x‖ ^ 2 / (R.st n j z.1 z.2).p x ^ 2
    (1 - e j) * Y ≤ (R.st n (j + 1) z.1 z.2).inv (R.t n (j + 1)) f ∧
      (R.st n (j + 1) z.1 z.2).inv (R.t n (j + 1)) f ≤ (1 + e j) * Y

/-- **One-stage recursions of the measurement kernels**, 01 (2) and (5), in first mean. The constant may depend on
the finite list of shapes. -/
structure Rows (R : RunData σ u v) (e : ℕ → ℝ) : Prop where
  main : ∀ (k : ℕ) (sh : Fin k → Shape), ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, j < R.M n →
    let T := fun (ω : R.Ω) (E : ℝ) => sweepT (R.q n j) ((R.st n j ω E).F (R.t n j))
    let B := fun (i : ℕ) (ω : R.Ω) (E : ℝ) => (R.st n i ω E).B sh (R.t n i)
    let N1 := fun ω E => (R.st n (j + 1) ω E).F (R.t n (j + 1)) - T ω E * (R.st n j ω E).F (R.t n j)
    let N2 := fun ω E => B (j + 1) ω E - T ω E * B j ω E
    let N3 := fun ω E => (R.st n (j + 1) ω E).C sh (R.t n (j + 1)) -
      (R.q n j • (R.st n j ω E).C sh (R.t n j) + (1 - R.q n j) • ((B j ω E)ᵀ * T ω E * B j ω E))
    R.SemiMean n (fun ω E => toC (N1 ω E)) (C * e j) ∧ R.SemiMean n (fun ω E => toC (N1 ω E)ᵀ) (C * e j) ∧
    R.SemiMean n (fun ω E => toC (N2 ω E)) (C * e j) ∧ R.SemiMean n (fun ω E => toC (N2 ω E)ᵀ) (C * e j) ∧
    R.SemiMean n (fun ω E => toC (N3 ω E)) (C * e j)
  square : ∀ (k : ℕ) (sh : Fin k → Shape), (∀ i, (sh i).2 = false) → ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, j < R.M n →
    ∃ V : R.Ω → ℝ → Torus3D (R.L n) → ℂ, (∀ ω E x, ‖V ω E x‖ ≤ 1) ∧
    let w : ℂ := ((1 - R.q n j : ℝ) : ℂ)
    let T := fun (ω : R.Ω) (E : ℝ) =>
      ((R.q n j : ℝ) : ℂ) • (1 - w • ((R.st n j ω E).K (R.t n j) * Matrix.diagonal (V ω E)))⁻¹
    let B := fun (i : ℕ) (ω : R.Ω) (E : ℝ) => (R.st n i ω E).B' sh (R.t n i)
    let N2 := fun ω E => B (j + 1) ω E - T ω E * B j ω E
    let N3 := fun ω E => (R.st n (j + 1) ω E).C' sh (R.t n (j + 1)) -
      (((R.q n j : ℝ) : ℂ) • (R.st n j ω E).C' sh (R.t n j) +
        w • ((B j ω E)ᵀ * Matrix.diagonal (V ω E) * T ω E * B j ω E))
    R.SemiMean n N2 (C * e j) ∧ R.SemiMean n (fun ω E => (N2 ω E)ᵀ) (C * e j) ∧ R.SemiMean n N3 (C * e j)

/-- **Limit law of the first stages.** -/
structure Prefix (R : RunData σ u v) (δ : ℕ → ℝ) : Prop where
  ergodic : ∀ E ∈ Ioo u v, ErgodicLaw (R.law E)
  markov : IsMarkovKernel R.law
  equivar : ∀ n ω E x (w : Site3D), R.X n ω E (x + projTorus (R.L n) w) = w +ᵥ R.X n ω E x
  /-- empirical laws over the torus converge in mean -/
  conv : ∀ G : C(R.Env, ℝ), Tendsto (fun n => ∫⁻ z in R.S n,
    ENNReal.ofReal |avg (R.L n) (fun x => G (R.X n z.1 z.2 x)) - ∫ y, G y ∂(R.law z.2)| ∂R.Q) atTop (𝓝 0)
  /-- the marks are the data of the fixed stage `s` -/
  marks : ∀ s, ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x,
    R.mD s (R.X n z.1 z.2 x) = (if x ∈ (R.st n s z.1 z.2).D then 1 else 0) ∧
    R.mA s (R.X n z.1 z.2 x) = (R.st n s z.1 z.2).a x ∧
    R.md s (R.X n z.1 z.2 x) = (R.st n s z.1 z.2).d x ∧
    ∀ w, R.mg s w (R.X n z.1 z.2 x) =
      if Canon (R.L n) w then (R.st n s z.1 z.2).g x (x + projTorus (R.L n) w) else 0
  /-- decay of the Green matrix at a fixed stage, with a bound depending on the stage -/
  tail : ∀ s, ∃ b : Site3D → ℝ, (Summable fun w => (1 + siteNorm w ^ 2) * b w) ∧ ∀ w y, ‖R.mg s w y‖ ^ 2 ≤ b w
  /-- covering radius at a fixed stage -/
  cover : ∀ s, ∃ r : ℕ, ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ x, ∃ w : Site3D, siteNorm w ≤ r ∧
    x + projTorus (R.L n) w ∈ (R.st n s z.1 z.2).D
  δ_lim : Tendsto δ atTop (𝓝 0)
  /-- few sites are removed after stage `s` -/
  removal : ∀ s, ∀ᶠ n in atTop, R.MeanLe n (fun ω E =>
    avg (R.L n) (fun x => if x ∈ (R.st n s ω E).D ∧ x ∉ (R.fin n ω E).D then 1 else 0)) (δ s)
  /-- the final damping and the true signs are close to functions of the first stages -/
  W_approx : ∀ s, ∀ᶠ n in atTop, R.MeanLe n (fun ω E =>
    avg (R.L n) (fun x => ‖R.W n ω E x - R.mW s (R.X n ω E x)‖)) (δ s)
  V_approx : ∀ s, ∀ᶠ n in atTop, R.MeanLe n (fun ω E =>
    avg (R.L n) (fun x => |signVal (R.sgn n ω x) - R.mV s (R.X n ω E x)|)) (δ s)

/-- **Endpoint**: the final active matrix is the compressed inverse of the true operator with damping `T W` on the
final active set, and directed paths hit that set. -/
structure Endpoint (R : RunData σ u v) (C : ℝ) (pr : ℕ → ℝ) : Prop where
  W_supp : ∀ n, ∀ z ∈ R.S n, ∀ x, x ∉ (R.fin n z.1 z.2).D → R.W n z.1 z.2 x = 0
  W_im : ∀ n, ∀ z ∈ R.S n, ∀ x, (R.W n z.1 z.2 x).im = (R.fin n z.1 z.2).d x
  W_le : ∀ n, ∀ z ∈ R.S n, ∀ x, ‖R.W n z.1 z.2 x‖ ≤ C
  inverse : ∀ n, ∀ z ∈ R.S n, ∃ G : Matrix (Torus3D (R.L n)) (Torus3D (R.L n)) ℂ,
    (torusHam3DOf (R.L n) σ (R.sgn n z.1) - Matrix.diagonal (fun x => (z.2 : ℂ) + R.T n * R.W n z.1 z.2 x)) * G = 1 ∧
    ∀ x y, (R.fin n z.1 z.2).g x y =
      if x ∈ (R.fin n z.1 z.2).D ∧ y ∈ (R.fin n z.1 z.2).D then G x y else 0
  paths : ∀ n r, ∀ z ∈ R.S n, ∀ x, x ∉ R.U n r z.1 → x ∈ torusGoodSet (R.L n) (R.fin n z.1 z.2).D r
  U_small : ∀ r, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal ((R.U n r ω).card / (R.L n : ℝ) ^ 3) ∂R.P ≤ ENNReal.ofReal (pr r)
  pr_lim : Tendsto pr atTop (𝓝 0)

/-- All properties together. The constants do not depend on the run. -/
structure Good (R : RunData σ u v) : Prop where
  basic : R.Basic
  exists_consts : ∃ (c C θ : ℝ) (e δ pr : ℕ → ℝ), 0 < c ∧ 0 < θ ∧ (∀ j, 0 ≤ e j) ∧ (∀ j, e j ≤ 1 / 4) ∧ Summable e ∧
    R.Records c C e ∧ R.Energy c C θ e ∧ R.Rows e ∧ R.Prefix δ ∧ R.Endpoint C pr

end RunData

end

end Anderson3D.Diffu
