import Anderson3D.TraceOrliczBridge

/-!
# Site densities: the interface between the finished run and the analytic half

`RunSeq σ u v` lists what the analytic half of the argument uses: a sequence of tori with
clocks `t m → 0`, one finite space of seeds with a law that does not depend on the signs, the endpoint state
for all energies, masks for all path lengths, and frozen records. It speaks about signs, seeds, sets and
dampings only. No statement about densities, about the weak identification or about limits of resolvents is
among its fields. The instance for the finished run is in `DensInst`.

All statements in the energy hold almost everywhere in `(u, v)`.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator
open AndersonTools

noncomputable section

/-- Resolvent of `H` at the real energy `E` with the diagonal damping `d`. -/
def dres {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (d : ι → ℂ) (E : ℝ) : Matrix ι ι ℂ :=
  (H - (E : ℂ) • 1 - Matrix.diagonal d)⁻¹

/-- `q_i(E) = Im R_ii(E + i t)` for the true torus resolvent. -/
def qT (L : ℕ) [NeZero L] (σ t : ℝ) (η : Torus3D L → Bool) (i : Torus3D L) (E : ℝ) : ℝ :=
  (torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) i i).im

/-- Expectation over the fair signs of one torus. -/
def signE (L : ℕ) [NeZero L] (f : (Torus3D L → Bool) → ℝ) : ℝ :=
  ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η * f η

/-- Data of one horizon on the torus of side `L`. -/
structure Horizon (L : ℕ) where
  /-- Seeds and their law, which does not depend on the signs. -/
  Aux : Type
  fin : Fintype Aux
  w : Aux → ℝ
  /-- Final active set, and final damping divided by the final clock. -/
  A : (Torus3D L → Bool) → Aux → ℝ → Finset (Torus3D L)
  r : (Torus3D L → Bool) → Aux → ℝ → Torus3D L → ℂ
  /-- Masks for the path length `n`; `V` reads the seeds only. No energy occurs. -/
  V : ℕ → Aux → Finset (Torus3D L)
  Y : ℕ → (Torus3D L → Bool) → Aux → Finset (Torus3D L)
  /-- Frozen active set and damping of index `l`. -/
  Af : ℕ → (Torus3D L → Bool) → Aux → ℝ → Finset (Torus3D L)
  rf : ℕ → (Torus3D L → Bool) → Aux → ℝ → Torus3D L → ℂ

attribute [instance] Horizon.fin

namespace Horizon

variable {L : ℕ} [NeZero L] (R : Horizon L)

/-- Expectation over signs and seeds. -/
def ex (f : (Torus3D L → Bool) → R.Aux → ℝ) : ℝ := signE L fun η => ∑ a, R.w a * f η a

/-- The damped operator at the endpoint. -/
def endOp (σ t : ℝ) (η : Torus3D L → Bool) (a : R.Aux) (E : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal fun i => (t : ℂ) * R.r η a E i

/-- Bounds and measurability which hold for each sample and each energy. -/
structure Bounds (C_W : ℝ) : Prop where
  w_nn : ∀ a, 0 ≤ R.w a
  w_sum : ∑ a, R.w a = 1
  r_off : ∀ η a E i, i ∉ R.A η a E → R.r η a E i = 0
  r_norm : ∀ η a E i, ‖R.r η a E i‖ ≤ C_W
  r_im : ∀ η a E i, 0 ≤ (R.r η a E i).im
  r_meas : ∀ η a i, Measurable fun E => R.r η a E i
  A_meas : ∀ η a i, MeasurableSet {E | i ∈ R.A η a E}
  rf_off : ∀ l η a E i, i ∉ R.Af l η a E → R.rf l η a E i = 0
  rf_norm : ∀ l η a E i, ‖R.rf l η a E i‖ ≤ C_W
  rf_im : ∀ l η a E i, 0 ≤ (R.rf l η a E i).im

/-- **Endpoint.** Positive damping on the active set and, unless the active set is empty (discarded sample),
a two-sided inverse with bounded imaginary parts at the active sites. -/
def Endpoint (σ t u v c_W C_U : ℝ) : Prop :=
  ∀ η a, ∀ᵐ E ∂(volume.restrict (Ioo u v)), (∀ i ∈ R.A η a E, c_W ≤ (R.r η a E i).im) ∧
    ((R.A η a E).Nonempty → ∃ U : Matrix (Torus3D L) (Torus3D L) ℂ,
      R.endOp σ t η a E * U = 1 ∧ U * R.endOp σ t η a E = 1 ∧ ∀ i ∈ R.A η a E, (U i i).im ≤ C_U)

/-- **Certificates** of length `n`: the sites without certificate lie in the masks, at almost every energy. -/
def Certified (u v : ℝ) (n : ℕ) : Prop :=
  ∀ η a, ∀ᵐ E ∂(volume.restrict (Ioo u v)), (torusGoodSet L (R.A η a E) n)ᶜ ⊆ R.V n a ∪ R.Y n η a

/-- **Freezing** of index `l`: off the masks of `l`, label and damping are the frozen ones up to `1/l`, and the
frozen record of one site is constant on the cells of at most `T` cuts. -/
structure Frozen (u v : ℝ) (l T : ℕ) : Prop where
  close : ∀ η a, ∀ᵐ E ∂(volume.restrict (Ioo u v)), ∀ i ∉ R.V l a ∪ R.Y l η a,
    (i ∈ R.A η a E ↔ i ∈ R.Af l η a E) ∧ ‖R.r η a E i - R.rf l η a E i‖ ≤ 1 / l
  cells : ∀ η a i, ∃ S : Finset ℝ, S.card ≤ T ∧ ∀ E₁ E₂, Replay.sameCell S E₁ E₂ →
    (i ∈ R.Af l η a E₁ ↔ i ∈ R.Af l η a E₂) ∧ R.rf l η a E₁ i = R.rf l η a E₂ i

end Horizon

/-- **Interface.** A sequence of horizons with constants uniform in the horizon. -/
structure RunSeq (σ u v : ℝ) where
  L : ℕ → ℕ
  nz : ∀ m, NeZero (L m)
  t : ℕ → ℝ
  run : ∀ m, Horizon (L m)
  c_W : ℝ
  C_W : ℝ
  C_U : ℝ
  C_V : ℝ
  C_Y : ℝ
  c_Y : ℝ
  ζ : ℝ
  θ : ℝ
  T : ℕ → ℕ
  c_W_pos : 0 < c_W
  C_W_nn : 0 ≤ C_W
  C_U_nn : 0 ≤ C_U
  C_V_nn : 0 ≤ C_V
  C_Y_nn : 0 ≤ C_Y
  c_Y_pos : 0 < c_Y
  ζ_pos : 0 < ζ
  θ_pos : 0 < θ
  L_ge : ∀ m, 8 ≤ L m
  t_pos : ∀ m, 0 < t m
  t_le : ∀ m, t m ≤ 1
  t_zero : Tendsto t atTop (𝓝 0)
  cut_error : Tendsto (fun m => (t m)⁻¹ ^ 2 * Real.exp (-(1 / 192 : ℝ) * t m * (L m : ℝ))) atTop (𝓝 0)
  bounds : ∀ m, (run m).Bounds C_W
  endpoint : ∀ᶠ m in atTop, (run m).Endpoint σ (t m) u v c_W C_U
  certified : ∀ n : ℕ, 1 ≤ n → ∀ᶠ m in atTop, (run m).Certified u v n
  margV : ∀ m (n : ℕ), 1 ≤ n → ∀ i,
    ∑ a, (run m).w a * (if i ∈ (run m).V n a then (1 : ℝ) else 0) ≤ C_V / n
  probY : ∀ n : ℕ, 1 ≤ n → ∀ᶠ m in atTop, ∀ i,
    (run m).ex (fun η a => if i ∈ (run m).Y n η a then (1 : ℝ) else 0) ≤
      C_Y * (Real.exp (-c_Y * (n : ℝ) ^ ζ) + t m ^ θ)
  frozen : ∀ l : ℕ, 1 ≤ l → ∀ᶠ m in atTop, (run m).Frozen u v l (T l)
  /-- Uniform integrability of `Im R_ii` over signs and energies. -/
  unif_int : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ᶠ m in atTop, ∀ i : Torus3D (L m),
    signE (L m) (fun η => ∫ E in Ioo u v, if K < qT (L m) σ (t m) η i E then qT (L m) σ (t m) η i E else 0) ≤ δ

attribute [instance] RunSeq.nz

end

end Anderson3D.Dens
