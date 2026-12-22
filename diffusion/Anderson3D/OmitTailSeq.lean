import Anderson3D.OmitTail
import Anderson3D.VarStepHorizon

/-!
# The energy-free cover along a sequence of horizons with varying steps

`OmitTail.lean` gives the cover for a `RunSeq`, which has one step `q`. The diffusion run uses a `VarStep.HorSeq`: horizons
`n` with steps `q_n → q*`, all with the same `σ`, the same depth and constants bounded by the same `N`
(`VarStepHorizon.lean`). Here:

* `seqHz S n`: horizon `n` as data of the density interface (`Rows.hz`, `DensHorizon.lean`), with the cutoffs of its own
  family. The frozen index is irrelevant here and is set to `id`.
* `seqCover S n r η x`: the masks `V r ∪ Y r` of horizon `n` when `1 ≤ r` and `4 r + 4 < L_n`, everything otherwise.
  It is a function of the signs and the seeds only.
* `seqCover_paths`: for every `n, r, η, x`, at almost every energy of the band of horizon `n`, a site outside the cover
  starts no directed path of length `r` that misses the final active set.
* `seqCover_density`: for every `r`, from some `n` on, the expected density of the cover is at most `seqTail N r`, with
  `seqTail N r = N / r + N (exp (-r^(1/N) / N) + 1 / r)` for `r ≥ 1`. One function of `r` for the whole sequence.
* `seqTail_lim`: `seqTail N r → 0`.

The constants come from `HorSeq.mask` (`MaskBounds` with constants `N, N, 1/N, 1/N, 1/N` for every horizon).
-/

namespace Anderson3D.Dens.OmitTail

open scoped BigOperators
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.TraceBridge Anderson3D.Stage0Discharge Anderson3D.VarStep
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {X : Extra ha hab hb} {D N : ℕ}
  {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}

/-- Horizon `n` of the sequence as data of the density interface. -/
abbrev seqHz (S : HorSeq X D N β qs σ t₁ kf M) (n : ℕ) : Horizon (S.z n).H.L :=
  (S.R n).hz (S.R n).fam.c_ord_cut (S.R n).fam.c_clr_cut id (S.z n)

open Classical in
/-- **The cover** of horizon `n` for the path length `r`. -/
def seqCover (S : HorSeq X D N β qs σ t₁ kf M) (n r : ℕ) (η : Torus3D (S.z n).H.L → Bool) (x : (seqHz S n).Aux) :
    Finset (Torus3D (S.z n).H.L) :=
  if 1 ≤ r ∧ 4 * r + 4 < (S.z n).H.L then (seqHz S n).V r x ∪ (seqHz S n).Y r η x else Finset.univ

/-- The tail, one function of `r` for the whole sequence. -/
def seqTail (N r : ℕ) : ℝ :=
  if r = 0 then 1 else (N : ℝ) / r + N * (Real.exp (-(N : ℝ)⁻¹ * (r : ℝ) ^ (N : ℝ)⁻¹) + 1 / r)

variable (S : HorSeq X D N β qs σ t₁ kf M)

/-- **Covering** along the sequence. -/
theorem seqCover_paths (n r : ℕ) (η : Torus3D (S.z n).H.L → Bool) (x : (seqHz S n).Aux) :
    ∀ᵐ E ∂(volume.restrict (Ioo (S.z n).P.u (S.z n).P.v)),
      (torusGoodSet (S.z n).H.L ((seqHz S n).A η x E) r)ᶜ ⊆ seqCover S n r η x := by
  unfold seqCover
  split_ifs with h
  · exact Rows.hz_certified (S.prec n) (S.mask n) h.1 h.2 η x
  · exact Filter.Eventually.of_forall fun _ => Finset.subset_univ _

lemma seqHz_bounds (n : ℕ) :
    (seqHz S n).Bounds (max (2 * (S.z n).P.C_r) (2 / (S.z n).P.c_κ)) :=
  Rows.hz_bounds (le_max_left _ _) (le_max_right _ _)

include S in
lemma N_pos : (0 : ℝ) < N := by
  have h1 := (S.z 0).H.clock_pos 0
  have h2 := S.clock_le_inv 0
  by_contra h
  have h0 : (N : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg N)
  rw [h0, inv_zero] at h2
  linarith

/-- **Density of the cover** along the sequence. -/
theorem seqCover_density (r : ℕ) :
    ∀ᶠ n in atTop, (seqHz S n).ex (fun η x => ((seqCover S n r η x).card : ℝ) / ((S.z n).H.L : ℝ) ^ 3) ≤
      seqTail N r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine Filter.Eventually.of_forall fun n => ?_
    simp only [seqTail, ↓reduceIte]
    exact ex_card_le_one (seqHz S n) (seqHz_bounds S n) _
  have hr1 : 1 ≤ r := hr
  have hr' : r ≠ 0 := Nat.pos_iff_ne_zero.mp hr
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hN := N_pos S
  let T : ℕ → ℝ := fun n => (S.z n).H.clock (S.z n).H.m
  have hT : ∀ n, 0 < T n := fun n => (S.z n).H.clock_pos _
  have hT1 : ∀ n, T n ≤ 1 := fun n => (S.z n).H.clock_le_one _
  -- the clock term
  have hθ : ∀ᶠ n in atTop, T n ^ (N : ℝ)⁻¹ ≤ 1 / (r : ℝ) := by
    have h0 : Tendsto (fun n => T n ^ (N : ℝ)⁻¹) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (N : ℝ)⁻¹ (Or.inr (inv_nonneg.mpr hN.le))).tendsto.comp S.T_lim
      simpa [Function.comp_def, Real.zero_rpow (inv_pos.mpr hN).ne'] using this
    exact (h0.eventually (gt_mem_nhds (one_div_pos.mpr hr0))).mono fun _ h => h.le
  -- the side
  have hL : ∀ᶠ n in atTop, 4 * r + 4 < (S.z n).H.L := by
    have h1 : ∀ᶠ n in atTop, (4 * (r : ℝ) + 5) * T n ≤ 1 := by
      have h2 : Tendsto (fun n => (4 * (r : ℝ) + 5) * T n) atTop (𝓝 0) := by
        simpa using S.T_lim.const_mul (4 * (r : ℝ) + 5)
      exact h2.eventually_le_const one_pos
    filter_upwards [h1] with n hn
    have h3 : T n ^ (-20 : ℝ) ≤ ((S.z n).H.L : ℝ) := (S.z n).H.hL_ge_tm20
    have h4 : T n ^ (-1 : ℝ) ≤ T n ^ (-20 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (hT n) (hT1 n) (by norm_num)
    have h5 : 4 * (r : ℝ) + 5 ≤ T n ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ (hT n)]; exact hn
    have h6 : ((4 * r + 4 : ℕ) : ℝ) < ((S.z n).H.L : ℝ) := by push_cast; linarith
    exact_mod_cast h6
  -- the logarithmic clock
  have hz : ∀ᶠ n in atTop, (r : ℝ) ≤ (S.z n).H.zClock (S.z n).H.m := by
    have hlog := log_tendsto hT S.T_lim
    exact hlog.eventually_ge_atTop (r : ℝ)
  filter_upwards [hθ, hL, hz] with n hθn hLn hzn
  have hcov : (fun η x => ((seqCover S n r η x).card : ℝ) / ((S.z n).H.L : ℝ) ^ 3) =
      fun η x => (((seqHz S n).V r x ∪ (seqHz S n).Y r η x).card : ℝ) / ((S.z n).H.L : ℝ) ^ 3 := by
    funext η x
    unfold seqCover
    simp only [hr1, hLn, and_self, ↓reduceIte]
  rw [hcov]
  simp only [seqTail, hr', ↓reduceIte]
  have hM := S.mask n
  refine (ex_card_union_le (seqHz S n) (seqHz_bounds S n) r (fun i => hM.margV r hr1 i)
    (fun i => hM.probY r hr1 hzn i)).trans ?_
  gcongr

include S in
/-- **The tail tends to `0`.** -/
theorem seqTail_lim : Tendsto (seqTail N) atTop (𝓝 0) := by
  have hN := N_pos S
  have hNi : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN
  have h1 : Tendsto (fun r : ℕ => (1 : ℝ) / r) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun r : ℕ => Real.exp (-(N : ℝ)⁻¹ * (r : ℝ) ^ (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun r : ℕ => (r : ℝ) ^ (N : ℝ)⁻¹) atTop atTop :=
      (tendsto_rpow_atTop hNi).comp tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun r : ℕ => -(N : ℝ)⁻¹ * (r : ℝ) ^ (N : ℝ)⁻¹) atTop atBot := by
      have := hpow.const_mul_atTop hNi
      exact (tendsto_neg_atTop_atBot.comp this).congr fun r => by simp only [Function.comp_apply, neg_mul]
    exact Real.tendsto_exp_atBot.comp hneg
  have hV : Tendsto (fun r : ℕ => (N : ℝ) / (r : ℝ)) atTop (𝓝 0) := by
    have h3 := h1.const_mul (N : ℝ)
    rw [mul_zero] at h3
    exact h3.congr fun r => mul_one_div _ _
  have hsum : Tendsto (fun r : ℕ => (N : ℝ) / r + N * (Real.exp (-(N : ℝ)⁻¹ * (r : ℝ) ^ (N : ℝ)⁻¹) + 1 / r))
      atTop (𝓝 0) := by
    simpa using hV.add ((h2.add h1).const_mul (N : ℝ))
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with r hr
  simp only [seqTail, hr, ↓reduceIte]

end

end Anderson3D.Dens.OmitTail
