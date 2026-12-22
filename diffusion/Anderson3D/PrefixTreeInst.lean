import Anderson3D.PrefixTreeAnalysis
import Anderson3D.PrefixTreeLaw
import Anderson3D.TileTrialSetup
import Anderson3D.HeatProcessExec
import Anderson3D.GapLocBox

/-!
# The abstract rules applied to functions of the run

* clocks and report sizes: `tendsto_lambdaSq`, `tendsto_clockM`, `tendsto_reportMag`;
* flips: `flipProb_nonneg`, `flipProb_le`, `continuousAt_flipProb`, `run_flips_eventually`;
* `continuousAt_cSqrt` on the right half plane;
* `tame_rieszInvSqrt`: inverse roots of Gram matrices, whatever eigenbasis is used;
* `chart_box_isUnit`: the limit of the box operators is invertible at every real energy;
* `tame_heatUpdatedG`, `continuous_heatTargetMag`: one reply of the heat step;
* `tame_rowScore`: the scores of the heat step.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open Filter Topology Set Matrix MeasureTheory
open scoped ComplexOrder
open AndersonTools ResetGeom

variable {X : Type*} {l : Filter X} {C : Set ℝ}

/-! ## Clocks -/

section Clock

variable {q : X → ℝ} {m : X → ℕ} {q₀ : ℝ}

theorem tendsto_lambdaSq (σ : ℝ) (hh : Tendsto (fun x => q x ^ m x) l (𝓝 0)) :
    Tendsto (fun x => Replay.lambdaSq σ (q x) (m x)) l (𝓝 (σ ^ 2)) := by
  unfold Replay.lambdaSq
  have h1 : Tendsto (fun x => σ ^ 2 / (1 - q x ^ m x)) l (𝓝 (σ ^ 2 / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hh) (by norm_num)
  simpa using h1

theorem tendsto_clockM (σ : ℝ) (hq : Tendsto q l (𝓝 q₀)) (hh : Tendsto (fun x => q x ^ m x) l (𝓝 0))
    (j : ℕ) : Tendsto (fun x => Replay.clockM σ (q x) (m x) j) l (𝓝 (σ ^ 2 * q₀ ^ j)) :=
  (tendsto_lambdaSq σ hh).mul (hq.pow j)

theorem tendsto_reportMag (σ : ℝ) (hq : Tendsto q l (𝓝 q₀)) (hh : Tendsto (fun x => q x ^ m x) l (𝓝 0))
    (n : ℕ) : Tendsto (fun x => Replay.reportMag σ (q x) (m x) n) l (𝓝 (√(σ ^ 2 * (1 - q₀ ^ n)))) :=
  ((tendsto_lambdaSq σ hh).mul (tendsto_const_nhds.sub (hq.pow n))).sqrt

end Clock

/-! ## Flips -/

private lemma flip_ratio {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    0 ≤ (1 - q ^ n) / (1 - q ^ (n + 1)) ∧ (1 - q ^ n) / (1 - q ^ (n + 1)) ≤ 1 ∧
      1 - (1 - q ^ n) / (1 - q ^ (n + 1)) ≤ q ^ n := by
  have hn : q ^ n ≤ 1 := pow_le_one₀ h0 h1.le
  have hn0 : 0 ≤ q ^ n := pow_nonneg h0 n
  have hs : q ^ (n + 1) ≤ q := by
    rw [pow_succ]; exact mul_le_of_le_one_left h0 hn
  have hd : 0 < 1 - q ^ (n + 1) := by linarith
  have he : q ^ (n + 1) = q ^ n * q := pow_succ q n
  refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by nlinarith), ?_⟩
  rw [one_sub_div hd.ne', div_le_iff₀ hd]
  nlinarith [mul_nonneg hn0 h0, mul_nonneg hn0 (sub_nonneg.2 hn), mul_nonneg (mul_nonneg hn0 h0) (sub_nonneg.2 hn)]

theorem flipProb_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) : 0 ≤ Replay.flipProb q n := by
  unfold Replay.flipProb
  have := Real.sqrt_le_one.2 (flip_ratio h0 h1 n).2.1
  linarith

/-- The flips of late times are summable, uniformly for steps below a number smaller than `1`. -/
theorem flipProb_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) : Replay.flipProb q n ≤ q ^ n / 2 := by
  obtain ⟨a, b, c⟩ := flip_ratio h0 h1 n
  unfold Replay.flipProb
  have h2 := Real.sq_sqrt a
  have h3 := Real.sqrt_nonneg ((1 - q ^ n) / (1 - q ^ (n + 1)))
  have h4 := Real.sqrt_le_one.2 b
  nlinarith

theorem continuousAt_flipProb {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    ContinuousAt (fun q => Replay.flipProb q n) q := by
  unfold Replay.flipProb
  have hd : 1 - q ^ (n + 1) ≠ 0 := by
    have : q ^ (n + 1) < 1 := pow_lt_one₀ h0 h1 (Nat.succ_ne_zero n)
    linarith
  have hr : ContinuousAt (fun q : ℝ => (1 - q ^ n) / (1 - q ^ (n + 1))) q :=
    ((continuous_const.sub (continuous_pow n)).continuousAt).div
      ((continuous_const.sub (continuous_pow (n + 1))).continuousAt) hd
  exact (continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp hr)).div_const 2

/-- **All flips in a finite window are eventually those of the limit.**  The horizon `m x` tends to infinity,
the step `q x` to `q₀ < 1`; flip `n` at `v` occurs in the run `x` if `n < m x` and `U (v, n) < p_n(q x)`. -/
theorem run_flips_eventually {W Ω : Type*} [Finite W] [MeasurableSpace Ω] {μ : Measure Ω}
    {U : W × ℕ → Ω → ℝ} (hU : ∀ i c, μ {ω | U i ω < c} ≤ ENNReal.ofReal c)
    (hU0 : ∀ i c, μ {ω | U i ω = c} = 0) (hUn : ∀ i ω, 0 ≤ U i ω) {q : X → ℝ} {m : X → ℕ} {q₀ : ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (h0 : 0 ≤ q₀) (h1 : q₀ < 1) (hq : Tendsto q l (𝓝 q₀)) (hm : Tendsto m l atTop) :
    ∀ᵐ ω ∂μ, {i | U i ω < Replay.flipProb q₀ i.2}.Finite ∧
      ∀ᶠ x in l, ∀ i, (i.2 < m x ∧ U i ω < Replay.flipProb (q x) i.2 ↔ U i ω < Replay.flipProb q₀ i.2) := by
  classical
  obtain ⟨r, hr0, hr1⟩ := exists_between h1
  have hr : 0 ≤ r := h0.trans hr0.le
  set p : X → W × ℕ → ℝ := fun x i => if i.2 < m x then Replay.flipProb (q x) i.2 else 0
  have hp : ∀ i : W × ℕ, Tendsto (fun x => p x i) l (𝓝 (Replay.flipProb q₀ i.2)) := fun i => by
    refine ((continuousAt_flipProb h0 h1 i.2).tendsto.comp hq).congr' ?_
    filter_upwards [hm.eventually_gt_atTop i.2] with x hx
    exact (ite_eq_left hx).symm
  have hpow : ∀ (s : ℝ) (n : ℕ), 0 ≤ s → s ≤ r → s ^ n / 2 ≤ r ^ n := fun s n hs hsr => by
    have h2 := pow_le_pow_left₀ hs hsr n
    have h3 := pow_nonneg hs n
    linarith
  have hsum : Summable fun i : W × ℕ => r ^ i.2 := by
    have : Fintype W := Fintype.ofFinite W
    refine (summable_prod_of_nonneg fun i => pow_nonneg hr _).2
      ⟨fun _ => summable_geometric_of_lt_one hr hr1, Summable.of_finite⟩
  have hpb : ∀ᶠ x in l, ∀ i, p x i ≤ r ^ i.2 := by
    filter_upwards [hq.eventually_lt_const hr0] with x hx i
    by_cases hi : i.2 < m x
    · change (if i.2 < m x then _ else _) ≤ _
      rw [ite_eq_left hi]
      exact (flipProb_le (hq0 x) (hx.trans hr1) _).trans (hpow _ _ (hq0 x) hx.le)
    · change (if i.2 < m x then _ else _) ≤ _
      rw [ite_eq_right hi]; exact pow_nonneg hr _
  filter_upwards [flips_eventually hU hU0 hp (fun i => pow_nonneg hr _) hsum hpb
    fun i => (flipProb_le h0 h1 _).trans (hpow _ _ h0 hr0.le)] with ω hω
  refine ⟨hω.1, hω.2.mono fun x hx i => ?_⟩
  rw [← hx i]
  by_cases hi : i.2 < m x
  · simp [p, hi]
  · simp [p, hi, hUn i ω]

/-! ## Square roots -/

/-- The gauge root is continuous where the gauge has positive real part, hence never meets the branch cut. -/
theorem continuousAt_cSqrt {z : ℂ} (hz : 0 < z.re) : ContinuousAt OrdinaryTile.cSqrt z := by
  unfold OrdinaryTile.cSqrt
  exact Complex.continuous_exp.continuousAt.comp
    (continuousAt_const.mul (continuousAt_clog (Or.inl hz)))

section Rules

variable {l : ℝ → Filter X}

/-- **Inverse roots of Gram matrices** are tame if the matrices are and stay away from singular ones.  The
definition uses an eigenbasis chosen by Mathlib; the result does not depend on it. -/
theorem tame_rieszInvSqrt [∀ κ, NeBot (l κ)] {D : ℕ} {M : ℝ → X → Matrix (Fin D) (Fin D) ℂ}
    (hP : ∀ κ x, (M κ x).PosDef) (hM : TameOn l C M)
    (hK : ∀ κ ∈ C, ∃ K : ℝ, ∀ᶠ x in l κ, ∀ i j, ‖(M κ x)⁻¹ i j‖ ≤ K) :
    TameOn l C fun κ x => OrdinaryTile.rieszInvSqrt (M κ x) (hP κ x) := by
  have h1 : TameOn l C fun κ x => (M κ x)⁻¹ := hM.matrix_inv fun κ hκ => by
    obtain ⟨K, hK⟩ := hK κ hκ
    exact ⟨K, hK.mono fun x hx => ⟨(Matrix.isUnit_iff_isUnit_det _).1 (hP κ x).isUnit, hx⟩⟩
  refine TameOn.root h1 fun κ _ => Eventually.of_forall fun x => ?_
  set S := OrdinaryTile.rieszInvSqrt (M κ x) (hP κ x)
  set T := OrdinaryTile.rieszSqrt (M κ x) (hP κ x)
  have hSH : Sᴴ = S := OrdinaryTile.rieszInvSqrt_isHermitian _ _
  have hST : S * T = 1 := OrdinaryTile.rieszInvSqrt_mul_rieszSqrt _ _
  have hTS : T * S = 1 := OrdinaryTile.rieszSqrt_mul_rieszInvSqrt _ _
  have hSMS : S * M κ x * S = 1 := OrdinaryTile.rieszInvSqrt_mul_M_mul_rieszInvSqrt _ _
  constructor
  · unfold S OrdinaryTile.rieszInvSqrt
    rw [Unitary.conjStarAlgAut_apply]
    have hd : (Matrix.diagonal fun i =>
        (((√((hP κ x).isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.2 fun i => by
        exact_mod_cast inv_nonneg.2 (Real.sqrt_nonneg _)
    exact hd.mul_mul_conjTranspose_same _
  · -- `M = T T`, so `M⁻¹ = S S`
    have h2 : M κ x * (S * S) = 1 := by
      calc M κ x * (S * S) = (T * S) * M κ x * (S * S) := by rw [hTS, one_mul]
        _ = T * (S * M κ x * S) * S := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSMS, Matrix.mul_one, hTS]
    exact (Matrix.inv_eq_right_inv h2).symm

/-! ## The box operator -/

/-- **The limit of the box operators is invertible at every real energy.**  `y₀` is the limit of the diagonals.
Its hypotheses are closed conditions, so they pass to the limit; the box, the terminal set and the metric
condition are those of one run near the limit, where they are already constant.  `e` is a chart of the box.
This is the hypothesis `hU` of `stableOn_osc`. -/
theorem chart_box_isUnit {L : ℕ} [NeZero L] (Q T : Finset (Torus3D L)) (y₀ : Torus3D L → ℂ) {b : ℝ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L)
    (hno_cut : ∀ x ∈ Q, x ∈ T → ∀ w : Torus3D L, torusAdj L x w → w ∈ Q)
    (hreal : ∀ x ∈ Q, x ∈ T → (y₀ x).im = 0) (hdamp : ∀ x ∈ Q, x ∉ T → (y₀ x).im < 0)
    (hmetric : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L T x z)
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ {x // x ∈ Q}) (E : ℝ) :
    IsUnit (((cutSchrodingerMat L Q y₀ 0).submatrix e e) - (E : ℂ) • 1).det := by
  have h1 : ((cutSchrodingerMat L Q y₀ 0).submatrix e e) - (E : ℂ) • 1 =
      (cutSchrodingerMat L Q y₀ E).submatrix e e := by
    rw [GapLoc.cutMat_shift Q y₀ E]
    ext i j
    simp [Matrix.one_apply]
  rw [h1, Matrix.det_submatrix_equiv_self]
  exact cut_hamiltonian_invertible_real_energy Q T y₀ E hL hno_cut hreal hdamp
    fun x z => by linarith [hmetric x z]

/-! ## The heat step -/

theorem continuous_heatTargetMag : Continuous fun p : ℝ × ℝ => HeatDynamics.heatTargetMag p.1 p.2 := by
  unfold HeatDynamics.heatTargetMag
  exact ((continuous_fst.pow 2).sub continuous_snd).sqrt

/-- One reply: the updated inverse is tame if the divisor does not vanish in the limit. -/
theorem tame_heatUpdatedG {n : Type*} [Fintype n] [DecidableEq n] {G : ℝ → X → Matrix n n ℂ} {ξ : ℝ → X → ℂ}
    (hG : TameOn l C G) (hξ : TameOn l C ξ) (x₀ : n)
    (hne : ∀ κ ∈ C, ∀ g z, Tendsto (G κ) (l κ) (𝓝 g) → Tendsto (ξ κ) (l κ) (𝓝 z) → 1 + z * g x₀ x₀ ≠ 0) :
    TameOn l C fun κ x => HeatDynamics.heatUpdatedG (G κ x) x₀ (ξ κ x) := by
  refine (hG.prodMk hξ).map (g := fun p => HeatDynamics.heatUpdatedG p.1 x₀ p.2) fun κ hκ y hy => ?_
  have h1 := hne κ hκ y.1 y.2 ((continuous_fst.tendsto y).comp hy) ((continuous_snd.tendsto y).comp hy)
  have he : ∀ i j, ContinuousAt (fun p : Matrix n n ℂ × ℂ => p.1 i j) y := fun i j =>
    (continuous_fst.matrix_elem i j).continuousAt
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  change ContinuousAt (fun p : Matrix n n ℂ × ℂ =>
    p.1 i j - (p.2 / (1 + p.2 * p.1 x₀ x₀)) * (p.1 i x₀ * p.1 x₀ j)) y
  exact (he i j).sub ((continuousAt_snd.div (continuousAt_const.add (continuousAt_snd.mul (he x₀ x₀))) h1).mul
    ((he i x₀).mul (he x₀ j)))

/-- **Scores.**  The score is `Re (X M⁻¹ Xᴴ)_{ii}` with `M = Xᴴ X + β + α Pᴴ P`; it is tame where `M` stays
invertible, which holds for `α > 0` and injective `P`, also at `β = 0`. -/
theorem tame_rowScore [∀ κ, NeBot (l κ)] {Ω R B : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B] {Z : ℝ → X → Matrix R B ℂ} {P : ℝ → X → Matrix Ω B ℂ} {β α : ℝ → X → ℝ}
    (hpd : ∀ κ x, (HeatScores.regMat (Z κ x) (P κ x) (β κ x) (α κ x)).PosDef)
    (hβ0 : ∀ κ x, 0 ≤ β κ x) (hα0 : ∀ κ x, 0 ≤ α κ x)
    (hZ : TameOn l C Z) (hP : TameOn l C P) (hβ : TameOn l C β) (hα : TameOn l C α)
    (hK : ∀ κ ∈ C, ∃ K : ℝ, ∀ᶠ x in l κ, ∀ i j,
      ‖(HeatScores.regMat (Z κ x) (P κ x) (β κ x) (α κ x))⁻¹ i j‖ ≤ K) (i : R) :
    TameOn l C fun κ x => HeatScores.rowScore (Z κ x) (P κ x) (β κ x) (α κ x) (hpd κ x) i := by
  have h1 : TameOn l C fun κ x => HeatScores.regMat (Z κ x) (P κ x) (β κ x) (α κ x) := by
    refine ((hZ.prodMk hP).prodMk (hβ.prodMk hα)).map_continuous
      (g := fun p => HeatScores.regMat p.1.1 p.1.2 p.2.1 p.2.2) ?_
    unfold HeatScores.regMat
    have hZ' : Continuous fun p : (Matrix R B ℂ × Matrix Ω B ℂ) × (ℝ × ℝ) => p.1.1 :=
      continuous_fst.comp continuous_fst
    have hP' : Continuous fun p : (Matrix R B ℂ × Matrix Ω B ℂ) × (ℝ × ℝ) => p.1.2 :=
      continuous_snd.comp continuous_fst
    have hb : Continuous fun p : (Matrix R B ℂ × Matrix Ω B ℂ) × (ℝ × ℝ) => ((p.2.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)
    have ha : Continuous fun p : (Matrix R B ℂ × Matrix Ω B ℂ) × (ℝ × ℝ) => ((p.2.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)
    exact ((hZ'.matrix_conjTranspose.matrix_mul hZ').add (hb.smul continuous_const)).add
      (ha.smul (hP'.matrix_conjTranspose.matrix_mul hP'))
  have h2 := h1.matrix_inv fun κ hκ => by
    obtain ⟨K, hK⟩ := hK κ hκ
    exact ⟨K, hK.mono fun x hx => ⟨(Matrix.isUnit_iff_isUnit_det _).1 (hpd κ x).isUnit, hx⟩⟩
  refine ((hZ.prodMk h2).map_continuous (g := fun p : Matrix R B ℂ × Matrix B B ℂ =>
    ((p.1 * p.2 * p.1ᴴ) i i).re) ?_).congr fun κ _ => Eventually.of_forall fun x => ?_
  · exact Complex.continuous_re.comp (Continuous.matrix_elem
      ((continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_conjTranspose) i i)
  · exact (HeatExec.rowScore_eq_inv_diag_re _ _ (hβ0 κ x) (hα0 κ x) (hpd κ x) i).symm

end Rules

end Anderson3D.PrefixTree
