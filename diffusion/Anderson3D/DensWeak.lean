import Anderson3D.DensSample

/-!
# Site densities: the weak identification (W) and the uniform integrability (UI)

For a run `F : RunSeq σ u v` let `D_x(E) = 1[x, π x ∈ A(E)] (U - R)_{x, π x}(E)` (`Horizon.wdiff`), `π` an injective
map of the torus, for instance a displacement. `Horizon.av` averages over the site `x`, the signs and the seeds.

* `weak_identification` : `av |∫ ψ D_x dE| → 0` for each smooth `ψ` with compact support in `(u, v)`.
* `weak_unif_int` : `av ∫_(u,v) |D_x| 1{|D_x| > M} dE` is small for large `M`, for all late horizons.

Both are uniform in `π`. They hold along the horizons of the run `F` itself.
-/

namespace Anderson3D.Dens

open scoped BigOperators Matrix ContDiff
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator
open AndersonTools

noncomputable section

section SignE

variable {L : ℕ} [NeZero L]

lemma signE_mono {f g : (Torus3D L → Bool) → ℝ} (h : ∀ η, f η ≤ g η) : signE L f ≤ signE L g :=
  Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (h η) ((torusProductSpace L).prob_nonneg η)

lemma signE_add (f g : (Torus3D L → Bool) → ℝ) : signE L (fun η => f η + g η) = signE L f + signE L g := by
  unfold signE; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

lemma signE_mul (c : ℝ) (f : (Torus3D L → Bool) → ℝ) : signE L (fun η => c * f η) = c * signE L f := by
  unfold signE; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma signE_const (c : ℝ) : signE L (fun _ => c) = c := by
  unfold signE; rw [← Finset.sum_mul, (torusProductSpace L).sum_prob_eq_one, one_mul]

end SignE

namespace Horizon

variable {L : ℕ} [NeZero L] {Rh : Horizon L} {C_W : ℝ}

section Ex

lemma ex_mono (hB : Rh.Bounds C_W) {f g : (Torus3D L → Bool) → Rh.Aux → ℝ} (h : ∀ η a, f η a ≤ g η a) :
    Rh.ex f ≤ Rh.ex g :=
  signE_mono fun η => Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h η a) (hB.w_nn a)

lemma ex_add (f g : (Torus3D L → Bool) → Rh.Aux → ℝ) : Rh.ex (fun η a => f η a + g η a) = Rh.ex f + Rh.ex g := by
  unfold ex; rw [← signE_add]; congr 1; funext η
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

lemma ex_mul (c : ℝ) (f : (Torus3D L → Bool) → Rh.Aux → ℝ) : Rh.ex (fun η a => c * f η a) = c * Rh.ex f := by
  unfold ex; rw [← signE_mul]; congr 1; funext η
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma ex_sign (hB : Rh.Bounds C_W) (f : (Torus3D L → Bool) → ℝ) : Rh.ex (fun η _ => f η) = signE L f := by
  unfold ex; congr 1; funext η; rw [← Finset.sum_mul, hB.w_sum, one_mul]

lemma ex_const (hB : Rh.Bounds C_W) (c : ℝ) : Rh.ex (fun _ _ => c) = c := by
  rw [ex_sign hB fun _ => c, signE_const]

lemma ex_sum {α : Type*} (s : Finset α) (f : α → (Torus3D L → Bool) → Rh.Aux → ℝ) :
    Rh.ex (fun η a => ∑ i ∈ s, f i η a) = ∑ i ∈ s, Rh.ex (f i) := by
  unfold ex signE
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _

lemma ex_affine (hB : Rh.Bounds C_W) (c₀ c₁ c₂ c₃ : ℝ) (X Y Z : (Torus3D L → Bool) → Rh.Aux → ℝ) :
    Rh.ex (fun η a => c₀ + (c₁ * X η a + (c₂ * Y η a + c₃ * Z η a))) =
      c₀ + (c₁ * Rh.ex X + (c₂ * Rh.ex Y + c₃ * Rh.ex Z)) := by
  rw [ex_add, ex_add, ex_add, ex_const hB, ex_mul, ex_mul, ex_mul]

end Ex

/-- Average over the site, the signs and the seeds. -/
def av (Rh : Horizon L) (f : Torus3D L → (Torus3D L → Bool) → Rh.Aux → ℝ) : ℝ :=
  (Fintype.card (Torus3D L) : ℝ)⁻¹ * ∑ x, Rh.ex (f x)

lemma card_pos' (L : ℕ) [NeZero L] : (0 : ℝ) < Fintype.card (Torus3D L) := by exact_mod_cast Fintype.card_pos

/-- An average is bounded by a bound of the sum over the sites, per sample. -/
lemma av_le {f : Torus3D L → (Torus3D L → Bool) → Rh.Aux → ℝ} {b : ℝ}
    (h : Rh.ex (fun η a => ∑ x, f x η a) ≤ Fintype.card (Torus3D L) * b) : Rh.av f ≤ b := by
  unfold av
  rw [ex_sum] at h
  rw [inv_mul_le_iff₀ (card_pos' L)]; exact h

/-- Mean size of a mask. -/
lemma ex_mask_le (hB : Rh.Bounds C_W) {n : ℕ} {p₁ p₂ : ℝ}
    (hV : ∀ i, ∑ a, Rh.w a * (if i ∈ Rh.V n a then (1 : ℝ) else 0) ≤ p₁)
    (hY : ∀ i, Rh.ex (fun η a => if i ∈ Rh.Y n η a then (1 : ℝ) else 0) ≤ p₂) :
    Rh.ex (fun η a => ((Rh.mask n η a).card : ℝ)) ≤ Fintype.card (Torus3D L) * (p₁ + p₂) := by
  have h1 : ∀ η a, ((Rh.mask n η a).card : ℝ) ≤
      ∑ i, ((if i ∈ Rh.V n a then (1 : ℝ) else 0) + if i ∈ Rh.Y n η a then (1 : ℝ) else 0) := fun η a => by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold mask
    exact_mod_cast Finset.card_union_le _ _
  refine (ex_mono hB h1).trans ?_
  rw [ex_sum]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  rw [ex_add]
  refine add_le_add ?_ (hY i)
  unfold ex
  refine (signE_mono fun η => hV i).trans (le_of_eq (signE_const _))

end Horizon

lemma lvl_anti {L : ℕ} [NeZero L] {σ t u v K K' : ℝ} (ht : 0 < t) (h : K ≤ K') (η : Torus3D L → Bool) (i : Torus3D L) :
    lvl L σ t u v K' η i ≤ lvl L σ t u v K η i := by
  refine setIntegral_mono (lvl_integrableOn ht η i) (lvl_integrableOn ht η i) fun E => ?_
  have := qT_nonneg L σ ht η i E
  dsimp only
  split_ifs
  · exact le_rfl
  · linarith
  · exact this
  · exact le_rfl

section Small

variable {α : Type*} {l : Filter α} {f : α → ℝ}

lemma small_of_tendsto (h : Tendsto f l (𝓝 0)) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ x in l, c * f x ≤ δ := by
  have h1 := h.const_mul c
  rw [mul_zero] at h1
  exact h1.eventually_le_const hδ

lemma one_div_small (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, c * (1 / (n : ℝ)) ≤ δ :=
  small_of_tendsto tendsto_one_div_atTop_nhds_zero_nat c hδ

end Small

/-- Arithmetic of the averaged bound. -/
lemma affine_le {P A C₁ C₂ C₃ X Y Z p p' r z d δ : ℝ} (hP : 0 ≤ P) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (hX : X ≤ P * (p + r)) (hY : Y ≤ P * (p' + r)) (hZ : Z ≤ P * z) (e1 : C₁ * p ≤ d) (e2 : C₂ * p' ≤ d)
    (e3 : (C₁ + C₂) * r ≤ d) (e4 : C₃ * z ≤ d) (hA : A + 4 * d ≤ δ) :
    P * A + (C₁ * X + (C₂ * Y + C₃ * Z)) ≤ P * δ := by
  have g1 := mul_le_mul_of_nonneg_left hX h1
  have g2 := mul_le_mul_of_nonneg_left hY h2
  have g3 := mul_le_mul_of_nonneg_left hZ h3
  have g : A + (C₁ * p + C₂ * p' + (C₁ + C₂) * r + C₃ * z) ≤ δ := by linarith
  have g4 := mul_le_mul_of_nonneg_left g hP
  linarith

lemma mul_div_small {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) : c * (d / (c + 1)) ≤ d := by
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

namespace RunSeq

variable {σ u v : ℝ} (F : RunSeq σ u v)

/-- Mask probability without the part that vanishes with the clock. -/
def p0 (n : ℕ) : ℝ := F.C_V / n + F.C_Y * Real.exp (-F.c_Y * (n : ℝ) ^ F.ζ)

lemma p0_tendsto : Tendsto F.p0 atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => F.C_V / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun n : ℕ => F.c_Y * (n : ℝ) ^ F.ζ) atTop atTop :=
    ((tendsto_rpow_atTop F.ζ_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop F.c_Y_pos
  have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul F.C_Y
  have h4 := h1.add h3
  rw [mul_zero, add_zero] at h4
  exact h4.congr fun n => by simp only [p0, Function.comp_def, neg_mul]

lemma mask_mean {n : ℕ} (hn : 1 ≤ n) : ∀ᶠ m in atTop, (F.run m).ex (fun η a => (((F.run m).mask n η a).card : ℝ)) ≤
    Fintype.card (Torus3D (F.L m)) * (F.p0 n + F.C_Y * F.t m ^ F.θ) := by
  filter_upwards [F.probY n hn] with m hm
  refine (Horizon.ex_mask_le (F.bounds m) (F.margV m n hn) hm).trans (le_of_eq ?_)
  unfold p0; ring

lemma lvl_mean {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m in atTop, ∀ i,
    signE (F.L m) (fun η => lvl (F.L m) σ (F.t m) u v K η i) ≤ δ := by
  obtain ⟨K, hK⟩ := F.unif_int δ hδ
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  filter_upwards [hK] with m hm i
  exact (signE_mono fun η => lvl_anti (F.t_pos m) (le_max_left _ _) η i).trans (hm i)

lemma tpow_tendsto : Tendsto (fun m => F.t m ^ F.θ) atTop (𝓝 0) := by
  have h := F.t_zero.rpow_const (p := F.θ) (Or.inr F.θ_pos.le)
  rwa [Real.zero_rpow F.θ_pos.ne'] at h

/-- The sizes `n`, `ε` that make the loss between `U` and `V` small. -/
lemma exists_uv_params (huv : u < v) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) : ∃ (n : ℕ) (ε : ℝ), 1 ≤ n ∧ 0 < ε ∧ ε ≤ 1 ∧
    B * ((v - u) * (2 * ε * cQ σ (max |u| |v|) F.c_W F.C_W F.C_U ^ n)) ≤ δ ∧
    B * (18 * (1 + (F.C_W + 2) * (F.C_W + 1)) / F.c_W * Real.pi) * F.p0 n ≤ δ := by
  obtain ⟨n, hn1, hn2⟩ := ((small_of_tendsto F.p0_tendsto
    (B * (18 * (1 + (F.C_W + 2) * (F.C_W + 1)) / F.c_W * Real.pi)) hδ).and (eventually_ge_atTop 1)).exists
  set Q := cQ σ (max |u| |v|) F.c_W F.C_W F.C_U ^ n
  have hQ : 0 ≤ Q := pow_nonneg (cQ_nonneg F.c_W_pos F.C_U_nn) n
  have huv' : 0 ≤ v - u := by linarith
  set s := B * ((v - u) * (2 * Q))
  have hs : 0 ≤ s := by positivity
  refine ⟨n, min 1 (δ / (s + 1)), hn2, by positivity, min_le_left _ _, ?_, hn1⟩
  have h1 : min 1 (δ / (s + 1)) ≤ δ / (s + 1) := min_le_right _ _
  calc B * ((v - u) * (2 * min 1 (δ / (s + 1)) * Q)) = s * min 1 (δ / (s + 1)) := by simp only [s]; ring
    _ ≤ s * (δ / (s + 1)) := mul_le_mul_of_nonneg_left h1 hs
    _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

lemma abs_le_max {E : ℝ} (h : E ∈ Ioo u v) : |E| ≤ max |u| |v| := abs_le_max_abs_abs h.1.le h.2.le

/-- **(W): the weak identification** of the endpoint inverse with the true resolvent, on pairs of active sites,
for each injective map `π` of the torus, uniformly in `π`. -/
theorem weak_identification (huv : u < v) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo u v) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ π : Torus3D (F.L m) → Torus3D (F.L m), Function.Injective π →
      (F.run m).av (fun x η a => ‖∫ E, ψ E * (F.run m).wdiff σ (F.t m) η a π E x‖) ≤ δ := by
  obtain ⟨B, hBψ⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBψ 0)
  have h8 : 0 < δ / 8 := by positivity
  have hC := F.C_W_nn
  have hc := F.c_W_pos
  obtain ⟨n, ε, hn, hε, hε1, a1, a2⟩ := F.exists_uv_params huv hB0 h8
  set c2 := 18 * (1 + (F.C_W + 2) * (F.C_W + 1)) / F.c_W
  set c3 := ((F.C_W + 2) * ε⁻¹) ^ 2
  set c4 := 2 * ((F.C_W + 2) * (F.C_W + 1) * ε⁻¹) + c3 * (2 * F.C_W)
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := sq_nonneg _
  have hc4 : 0 ≤ c4 := by positivity
  obtain ⟨l, b1, b2, hl⟩ := ((one_div_small (B * (c3 * Real.pi)) h8).and
    ((small_of_tendsto F.p0_tendsto (B * (c4 * Real.pi)) h8).and (eventually_ge_atTop 1))).exists
  obtain ⟨K, hK, hKm⟩ := F.lvl_mean (δ := δ / 8 / (B * c4 + 1)) (by positivity)
  obtain ⟨N, d1, hN⟩ := ((one_div_small (B * (c4 * (K * (F.T l * (2 * (v - u)))))) h8).and
    (eventually_ge_atTop 1)).exists
  set cs := (F.C_W + 1) * ∑ k ∈ Finset.range (N + 1), cTest fun E => ψ E * (mesh u ((v - u) / N) k E : ℂ)
  have e1 := small_of_tendsto F.tpow_tendsto (B * (c2 * Real.pi + c4 * Real.pi) * F.C_Y) h8
  have e2 := small_of_tendsto F.t_zero cs h8
  filter_upwards [e1, e2, hKm, F.endpoint, F.certified n hn, F.frozen l hl, F.mask_mean hn, F.mask_mean hl] with
    m e1 e2 hKm g1 g2 g3 hMn hMl π hπ
  have hb := F.bounds m
  set P : ℝ := (Fintype.card (Torus3D (F.L m)) : ℝ)
  have hP : 0 ≤ P := Nat.cast_nonneg _
  refine Horizon.av_le ?_
  have hlv : (F.run m).ex (fun η _ => ∑ i, lvl (F.L m) σ (F.t m) u v K η i) ≤ P * (δ / 8 / (B * c4 + 1)) := by
    rw [Horizon.ex_sum Finset.univ fun i η _ => lvl (F.L m) σ (F.t m) u v K η i]
    refine (Finset.sum_le_sum fun i _ => (Horizon.ex_sign hb _).trans_le (hKm i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (Horizon.ex_mono hb (g := fun η a => P * (B * ((v - u) * (2 * ε * cQ σ (max |u| |v|) F.c_W F.C_W F.C_U ^ n)) +
      B * (c3 * Real.pi) * (1 / (l : ℝ)) + B * (c4 * (K * (F.T l * (2 * (v - u))))) * (1 / (N : ℝ)) + cs * F.t m) +
      (B * (c2 * Real.pi) * (((F.run m).mask n η a).card : ℝ) + (B * (c4 * Real.pi) * (((F.run m).mask l η a).card : ℝ) +
        B * c4 * ∑ i, lvl (F.L m) σ (F.t m) u v K η i))) fun η a =>
      (Horizon.sample_weak hb (F.t_pos m) (F.t_le m) hε hε1 hc hC F.C_U_nn huv
        (e := max |u| |v|) (fun E hE => abs_le_max hE) hn hN g1 g2 g3 hK hψ hψc hψs hBψ η a hπ).trans
        (le_of_eq ?_)).trans ?_
  · simp only [cs]; ring
  · rw [Horizon.ex_affine hb]
    refine affine_le (d := δ / 8) hP (by positivity) (by positivity) (by positivity) hMn hMl hlv a2 b2 ?_
      (mul_div_small (by positivity) h8.le) (by linarith)
    refine le_trans (le_of_eq ?_) e1; ring

/-- **(UI): uniform integrability** of the difference on pairs of active sites, uniformly in `π`. -/
theorem weak_unif_int (huv : u < v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ᶠ m in atTop, ∀ π : Torus3D (F.L m) → Torus3D (F.L m), Function.Injective π →
      (F.run m).av (fun x η a => ∫ E in Ioo u v, if M < ‖(F.run m).wdiff σ (F.t m) η a π E x‖ then
        ‖(F.run m).wdiff σ (F.t m) η a π E x‖ else 0) ≤ δ := by
  have h8 : 0 < δ / 8 := by positivity
  have hC := F.C_W_nn
  have hc := F.c_W_pos
  obtain ⟨n, ε, hn, hε, hε1, a1, a2⟩ := F.exists_uv_params huv zero_le_two h8
  set c2 := 18 * (1 + (F.C_W + 2) * (F.C_W + 1)) / F.c_W
  set c := (F.C_W + 2) * (F.C_W + 1) * ε⁻¹
  have hc2 : 0 ≤ c2 := by positivity
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨K, hK, hKm⟩ := F.lvl_mean (δ := δ / 8 / (4 * c + 1)) (by positivity)
  refine ⟨2 * c * K, ?_⟩
  have e1 := small_of_tendsto F.tpow_tendsto (2 * (c2 * Real.pi) * F.C_Y) h8
  filter_upwards [e1, hKm, F.endpoint, F.certified n hn, F.mask_mean hn] with m e1 hKm g1 g2 hMn π hπ
  have hb := F.bounds m
  set P : ℝ := (Fintype.card (Torus3D (F.L m)) : ℝ)
  have hP : 0 ≤ P := Nat.cast_nonneg _
  refine Horizon.av_le ?_
  have hlv : (F.run m).ex (fun η _ => ∑ i, lvl (F.L m) σ (F.t m) u v K η i) ≤ P * (δ / 8 / (4 * c + 1)) := by
    rw [Horizon.ex_sum Finset.univ fun i η _ => lvl (F.L m) σ (F.t m) u v K η i]
    refine (Finset.sum_le_sum fun i _ => (Horizon.ex_sign hb _).trans_le (hKm i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (Horizon.ex_mono hb (g := fun η a => P * (2 * ((v - u) * (2 * ε * cQ σ (max |u| |v|) F.c_W F.C_W F.C_U ^ n))) +
      (2 * (c2 * Real.pi) * (((F.run m).mask n η a).card : ℝ) + (0 * (((F.run m).mask n η a).card : ℝ) +
        4 * c * ∑ i, lvl (F.L m) σ (F.t m) u v K η i))) fun η a =>
      (Horizon.sample_ui hb (F.t_pos m) (F.t_le m) hε hε1 hc hC F.C_U_nn huv
        (e := max |u| |v|) (fun E hE => abs_le_max hE) hn g1 g2 η a hπ).trans (le_of_eq ?_)).trans ?_
  · ring
  · rw [Horizon.ex_affine hb]
    refine affine_le (d := δ / 8) hP (by positivity) le_rfl (by positivity) hMn hMn hlv a2 ?_ ?_
      (mul_div_small (by positivity) h8.le) (by linarith)
    · rw [zero_mul]; exact h8.le
    · refine le_trans (le_of_eq ?_) e1; ring

end RunSeq

end

end Anderson3D.Dens
