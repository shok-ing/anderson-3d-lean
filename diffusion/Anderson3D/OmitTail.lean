import Anderson3D.DensInst

/-!
# Sites whose directed paths may miss the final active set: an energy-free cover with density tending to zero

This is the input `Endpoint.paths` / `Endpoint.U_small` / `Endpoint.pr_lim` of `DiffuIface.lean`, stated for the
horizons of the density interface `RunSeq` (`DensIface.lean`), whose instance for the finished run is
`Dens.exists_runSeq` (`DensInst.lean`).

* `cover F m r η a`: the masks `V r a ∪ Y r η a` of the path length `r` when horizon `m` is certified for `r`, and the
  whole torus otherwise. It is a function of the signs and the seeds; no energy occurs.
* `cover_paths`: for every horizon, path length, signs and seeds, at almost every energy of `(u, v)`, a site outside
  the cover is the start of no directed path of length `r` that misses the final active set.
* `cover_density`: for every `r`, from some horizon on, the expected density of the cover is at most `tailP F r`.
* `tailP_lim`: `tailP F r → 0`. The bound is `C_V / r + C_Y (exp (-c_Y r^ζ) + 1 / r)`, with the constants of `RunSeq`,
  which do not depend on the horizon, the volume or the energy.
* `exists_omitTail`: the three together for the finished run, on every compact part of the band and for small `σ`.

The proof uses only the fields `certified`, `margV`, `probY`, `t_zero`, `bounds` of `RunSeq`. The work is in the
instance: `MaskBounds.bad` (`DensMaster.lean`, from `Dens.bad_sub_mask` in `DensMasks.lean`) for the covering and
`maskV_marginal_aux`, `MaskBounds.probY` for the bounds.
-/

namespace Anderson3D.Dens.OmitTail

open scoped BigOperators
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.TraceBridge Anderson3D.Stage0Discharge
open AndersonTools

noncomputable section

variable {σ u v : ℝ} (F : RunSeq σ u v)

open Classical in
/-- **The cover** of horizon `m` for the path length `r`: the two masks when the horizon is certified for `r`,
everything otherwise. -/
def cover (m r : ℕ) (η : Torus3D (F.L m) → Bool) (a : (F.run m).Aux) : Finset (Torus3D (F.L m)) :=
  if 1 ≤ r ∧ (F.run m).Certified u v r then (F.run m).V r a ∪ (F.run m).Y r η a else Finset.univ

/-- The bound on the expected density of the cover. -/
def tailP (r : ℕ) : ℝ :=
  if r = 0 then 1 else F.C_V / r + F.C_Y * (Real.exp (-F.c_Y * (r : ℝ) ^ F.ζ) + 1 / r)

/-! ## 1. Covering -/

/-- **Covering**: off the cover every directed path of length `r` hits the final active set, at almost every energy. -/
theorem cover_paths (m r : ℕ) (η : Torus3D (F.L m) → Bool) (a : (F.run m).Aux) :
    ∀ᵐ E ∂(volume.restrict (Ioo u v)), (torusGoodSet (F.L m) ((F.run m).A η a E) r)ᶜ ⊆ cover F m r η a := by
  unfold cover
  split_ifs with h
  · exact h.2 η a
  · exact Filter.Eventually.of_forall fun _ => Finset.subset_univ _

/-- From some horizon on, the cover is the union of the masks. -/
lemma cover_eventually {r : ℕ} (hr : 1 ≤ r) :
    ∀ᶠ m in atTop, ∀ η a, cover F m r η a = (F.run m).V r a ∪ (F.run m).Y r η a := by
  filter_upwards [F.certified r hr] with m hm η a
  unfold cover
  simp only [hr, hm, and_self, ↓reduceIte]

/-! ## 2. The expectation -/

section Ex

variable {L : ℕ} [NeZero L] (R : Horizon L) {C_W : ℝ} (hB : R.Bounds C_W)

include hB in
lemma ex_mono {f g : (Torus3D L → Bool) → R.Aux → ℝ} (h : ∀ η a, f η a ≤ g η a) : R.ex f ≤ R.ex g := by
  unfold Horizon.ex signE
  refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left ?_ ((torusProductSpace L).prob_nonneg η)
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h η a) (hB.w_nn a)

lemma ex_add (f g : (Torus3D L → Bool) → R.Aux → ℝ) :
    R.ex (fun η a => f η a + g η a) = R.ex f + R.ex g := by
  simp only [Horizon.ex, signE, mul_add, Finset.sum_add_distrib]

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → (Torus3D L → Bool) → R.Aux → ℝ) :
    R.ex (fun η a => ∑ i ∈ s, f i η a) = ∑ i ∈ s, R.ex (f i) := by
  simp only [Horizon.ex, signE, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_comm]

lemma ex_mul_const (f : (Torus3D L → Bool) → R.Aux → ℝ) (c : ℝ) :
    R.ex (fun η a => f η a * c) = R.ex f * c := by
  simp only [Horizon.ex, signE, Finset.sum_mul, mul_assoc]

include hB in
lemma ex_const (c : ℝ) : R.ex (fun _ _ => c) = c := by
  have h : ∑ a, R.w a * c = c := by rw [← Finset.sum_mul, hB.w_sum, one_mul]
  simp only [Horizon.ex, signE, h]
  rw [← Finset.sum_mul, (torusProductSpace L).sum_prob_eq_one, one_mul]

/-- Expectation of `V`, as a function of the signs: the marginal of the seeds. -/
lemma ex_V (n : ℕ) (i : Torus3D L) (c : ℝ)
    (h : ∑ a, R.w a * (if i ∈ R.V n a then (1 : ℝ) else 0) ≤ c) :
    R.ex (fun _ a => if i ∈ R.V n a then (1 : ℝ) else 0) ≤ c := by
  unfold Horizon.ex signE
  calc ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η * ∑ a, R.w a * (if i ∈ R.V n a then (1 : ℝ) else 0)
      ≤ ∑ η : Torus3D L → Bool, (torusProductSpace L).prob η * c :=
        Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left h ((torusProductSpace L).prob_nonneg η)
    _ = c := by rw [← Finset.sum_mul, (torusProductSpace L).sum_prob_eq_one, one_mul]

include hB in
/-- **Density of the union of the masks**: at most the sum of the two site bounds. -/
lemma ex_card_union_le (n : ℕ) {cV cY : ℝ}
    (hV : ∀ i, ∑ a, R.w a * (if i ∈ R.V n a then (1 : ℝ) else 0) ≤ cV)
    (hY : ∀ i, R.ex (fun η a => if i ∈ R.Y n η a then (1 : ℝ) else 0) ≤ cY) :
    R.ex (fun η a => ((R.V n a ∪ R.Y n η a).card : ℝ) / (L : ℝ) ^ 3) ≤ cV + cY := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  have hcard : ∀ η a, ((R.V n a ∪ R.Y n η a).card : ℝ) ≤
      ∑ i : Torus3D L, ((if i ∈ R.V n a then (1 : ℝ) else 0) + (if i ∈ R.Y n η a then (1 : ℝ) else 0)) := by
    intro η a
    calc ((R.V n a ∪ R.Y n η a).card : ℝ) ≤ ((R.V n a).card : ℝ) + ((R.Y n η a).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc R.ex (fun η a => ((R.V n a ∪ R.Y n η a).card : ℝ) / (L : ℝ) ^ 3)
      ≤ R.ex (fun η a => (∑ i : Torus3D L, ((if i ∈ R.V n a then (1 : ℝ) else 0) +
          (if i ∈ R.Y n η a then (1 : ℝ) else 0))) * ((L : ℝ) ^ 3)⁻¹) :=
        ex_mono R hB fun η a => by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hcard η a) (inv_nonneg.mpr hL.le)
    _ = (∑ i : Torus3D L, (R.ex (fun _ a => if i ∈ R.V n a then (1 : ℝ) else 0) +
          R.ex (fun η a => if i ∈ R.Y n η a then (1 : ℝ) else 0))) * ((L : ℝ) ^ 3)⁻¹ := by
        rw [ex_mul_const R, ex_sum R]
        congr 1
        exact Finset.sum_congr rfl fun i _ => ex_add R _ _
    _ ≤ (∑ _i : Torus3D L, (cV + cY)) * ((L : ℝ) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => add_le_add (ex_V R n i cV (hV i)) (hY i))
          (inv_nonneg.mpr hL.le)
    _ = cV + cY := by
        rw [Finset.sum_const, Finset.card_univ, card_torus3D, nsmul_eq_mul, Nat.cast_pow, mul_comm, ← mul_assoc,
          inv_mul_cancel₀ hL.ne', one_mul]

include hB in
/-- The density of any cover is at most `1`. -/
lemma ex_card_le_one (U : (Torus3D L → Bool) → R.Aux → Finset (Torus3D L)) :
    R.ex (fun η a => ((U η a).card : ℝ) / (L : ℝ) ^ 3) ≤ 1 := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  calc R.ex (fun η a => ((U η a).card : ℝ) / (L : ℝ) ^ 3) ≤ R.ex (fun _ _ => (1 : ℝ)) :=
        ex_mono R hB fun η a => by
          rw [div_le_one hL]
          have h := Finset.card_le_univ (U η a)
          rw [card_torus3D] at h
          exact_mod_cast h
    _ = 1 := ex_const R hB 1

end Ex

/-! ## 3. The bound and its limit -/

/-- **Density of the cover**: for every `r`, from some horizon on, at most `tailP F r`. -/
theorem cover_density (r : ℕ) :
    ∀ᶠ m in atTop, (F.run m).ex (fun η a => ((cover F m r η a).card : ℝ) / (F.L m : ℝ) ^ 3) ≤ tailP F r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine Filter.Eventually.of_forall fun m => ?_
    simp only [tailP, ↓reduceIte]
    exact ex_card_le_one (F.run m) (F.bounds m) _
  have hr1 : 1 ≤ r := hr
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  -- the clock term is eventually below `1 / r`
  have htθ : ∀ᶠ m in atTop, F.t m ^ F.θ ≤ 1 / (r : ℝ) := by
    have h0 : Tendsto (fun m => F.t m ^ F.θ) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 F.θ (Or.inr F.θ_pos.le)).tendsto.comp F.t_zero
      simpa [Function.comp_def, Real.zero_rpow F.θ_pos.ne'] using this
    exact (h0.eventually (gt_mem_nhds (one_div_pos.mpr hr0))).mono fun _ h => h.le
  filter_upwards [cover_eventually F hr1, F.probY r hr1, htθ] with m hU hY ht
  have hcov : (fun η a => ((cover F m r η a).card : ℝ) / (F.L m : ℝ) ^ 3) =
      fun η a => (((F.run m).V r a ∪ (F.run m).Y r η a).card : ℝ) / (F.L m : ℝ) ^ 3 := by
    funext η a; rw [hU η a]
  have hr' : r ≠ 0 := Nat.pos_iff_ne_zero.mp hr
  rw [hcov]
  simp only [tailP, hr', ↓reduceIte]
  refine (ex_card_union_le (F.run m) (F.bounds m) r (fun i => F.margV m r hr1 i) hY).trans ?_
  have hCY := F.C_Y_nn
  gcongr

/-- **The bound tends to `0`.** -/
theorem tailP_lim : Tendsto (tailP F) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (1 : ℝ) / r) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun r : ℕ => Real.exp (-F.c_Y * (r : ℝ) ^ F.ζ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun r : ℕ => (r : ℝ) ^ F.ζ) atTop atTop :=
      (tendsto_rpow_atTop F.ζ_pos).comp tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun r : ℕ => -F.c_Y * (r : ℝ) ^ F.ζ) atTop atBot := by
      have := hpow.const_mul_atTop F.c_Y_pos
      exact (tendsto_neg_atTop_atBot.comp this).congr fun r => by simp only [Function.comp_apply, neg_mul]
    exact Real.tendsto_exp_atBot.comp hneg
  have hV : Tendsto (fun r : ℕ => F.C_V / (r : ℝ)) atTop (𝓝 0) := by
    have h3 := h1.const_mul F.C_V
    rw [mul_zero] at h3
    exact h3.congr fun r => mul_one_div _ _
  have hsum : Tendsto (fun r : ℕ => F.C_V / r + F.C_Y * (Real.exp (-F.c_Y * (r : ℝ) ^ F.ζ) + 1 / r))
      atTop (𝓝 0) := by
    simpa using hV.add ((h2.add h1).const_mul F.C_Y)
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with r hr
  simp only [tailP, hr, ↓reduceIte]

/-! ## 4. The finished run -/

/-- **The finished run**: on every compact part of the band and for small `σ`, there are horizons with an energy-free
cover of the sites whose directed paths of length `r` may miss the final active set, with expected density at most
`p r` from some horizon on, and `p r → 0`. -/
theorem exists_omitTail {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∃ F : RunSeq σ (bandU a b) (bandV a b),
      ∃ (U : ∀ m, ℕ → (Torus3D (F.L m) → Bool) → (F.run m).Aux → Finset (Torus3D (F.L m))) (p : ℕ → ℝ),
        (∀ m r η x, ∀ᵐ E ∂(volume.restrict (Ioo (bandU a b) (bandV a b))),
          (torusGoodSet (F.L m) ((F.run m).A η x E) r)ᶜ ⊆ U m r η x) ∧
        (∀ r, ∀ᶠ m in atTop, (F.run m).ex (fun η a => ((U m r η a).card : ℝ) / (F.L m : ℝ) ^ 3) ≤ p r) ∧
        Tendsto p atTop (𝓝 0) := by
  obtain ⟨σ₀, h0, h⟩ := exists_runSeq ha hab hb
  refine ⟨σ₀, h0, fun σ h1 h2 => ?_⟩
  obtain ⟨F⟩ := h σ h1 h2
  exact ⟨F, cover F, tailP F, cover_paths F, cover_density F, tailP_lim F⟩

end

end Anderson3D.Dens.OmitTail
