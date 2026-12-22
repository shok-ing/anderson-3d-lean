import Anderson3D.VarStepPrec

/-!
# The exact records of a state are uniform limits of local functions of its stored records

The marks of the assembly are the exact records of a stage; the steps of the limit law are about stored values. Here the exact
records are approximated by the reset map on balls of a fixed radius `R`, applied a fixed number `M` of times to the stored values.

* `iterate_close` : on a clock interval `[τ, 2τ]`, one step error and one number of steps for any final precision.
* `box_entry_close` : entry of a box inverse against the entry of the lattice inverse, for two fields; all energies.
* `locR`, `locG` : the local field and the local entries, written with `storedReset`, `l1B` and `boxRes`.
* **`exists_loc`** : `R` and `M` depend on the precision, on `τ` and on the constants of the band only; not on the torus, the
  state, the sample or the energy. The values on the way stay near the exact field.

The proof is that of `VarStep.storedReset_precision_ge`, with the energy of the state itself, so that no cuts occur.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.DiffuEx

open scoped BigOperators Matrix Topology
open Set Filter
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.SweepReset Anderson3D.GapAReset2 Anderson3D.ResetGeom.ResetParams Anderson3D.GapLoc
open AndersonTools

noncomputable section

/-! ## 1. The iteration with a free step error -/

/-- Values inside one block of an approximate half-step iteration; `GapLoc.block_step` gives the end value. -/
theorem block_mid {C C_Q ε b₀ r_max : ℝ} {m : ℕ} (hC1 : 1 ≤ C) (hCQ : 0 ≤ C_Q) (hε : 0 ≤ ε)
    (hb₀ : 0 ≤ b₀) (hmεb : (m : ℝ) * ε ≤ b₀) (hrb : 4 * C * b₀ ≤ r_max)
    (hmb : (m : ℝ) * b₀ * (32 * C ^ 3 * (C_Q + 1)) ≤ 1 / 2)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Φ Φhat : (Ω → ℂ) → (Ω → ℂ)) (r_star : Ω → ℂ)
    (Lm : Matrix Ω Ω ℂ) (hLj : ∀ j ≤ m, ∀ v : Ω → ℂ, ‖(Lm ^ j) *ᵥ v‖ ≤ C * ‖v‖)
    (htaylor : ∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φ (r_star + e) - r_star - Lm *ᵥ e‖ ≤ C_Q * ‖e‖ ^ 2)
    (happrox : ∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φhat (r_star + e) - Φ (r_star + e)‖ ≤ ε)
    (x : Ω → ℂ) (hx : ‖x - r_star‖ ≤ b₀) {k : ℕ} (hk : k ≤ m) :
    ‖(Φhat^[k]) x - r_star‖ ≤ 4 * C * b₀ := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hC0 : 0 < C := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = b₀ + m * ε := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hX2 : X ≤ 2 * b₀ := by rw [hX]; linarith
  have hball : 2 * C * X ≤ 4 * C * b₀ := by
    calc 2 * C * X ≤ 2 * C * (2 * b₀) := mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = 4 * C * b₀ := by ring
  have hmQ : (m : ℝ) * b₀ * (32 * C ^ 3 * C_Q) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hmb
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hslack : C * (m : ℝ) * C_Q * (2 * C * X) ^ 2 ≤ C * X := by
    have h1 : C * (m : ℝ) * C_Q * (2 * C * X) ^ 2 = (4 * C ^ 3 * C_Q * m * X) * X := by ring
    have h2 : 4 * C ^ 3 * C_Q * m * X ≤ 4 * C ^ 3 * C_Q * m * (2 * b₀) :=
      mul_le_mul_of_nonneg_left hX2 (by positivity)
    have h3 : 4 * C ^ 3 * C_Q * m * X ≤ C := by linarith
    rw [h1]; exact mul_le_mul_of_nonneg_right h3 hX0
  rw [hX] at hball hslack
  -- the first part of the block bound does not use the smallness of the last power
  have hLm : ∀ v : Ω → ℂ, ‖(Lm ^ m) *ᵥ v‖ ≤ C * ‖v‖ := hLj m le_rfl
  have key := (stored_reset_single_block_bound Φ Φhat r_star Lm m (C_L := C) (θ_m := C)
    (C_Q := C_Q) (ε_loc := ε) (r_max := r_max) (b := b₀) hC1 hCQ hε hLj hLm htaylor happrox
    (hball.trans hrb) hslack x hx).1 k hk
  have hit : ∀ k : ℕ, (Nat.rec x (fun _ prev => Φhat prev) k : Ω → ℂ) = (Φhat^[k]) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  simp only [hit] at key
  exact key.trans hball

/-- **Iteration to any precision.** On a clock interval `[τ, 2τ]` one step error `δ` and one number `M` of steps
suffice for the final error `ε`; all values on the way stay within `η` of the root. -/
theorem iterate_close (C_L C_Q C₁ r_max η : ℝ) (hCQ : 0 ≤ C_Q) (hC₁ : 0 < C₁) (hr : 0 < r_max) (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ τ : ℝ, 0 < τ → 2 * τ ≤ t₀ → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ t : ℝ, τ ≤ t → t ≤ 2 * τ →
      ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Φ Φhat : (Ω → ℂ) → (Ω → ℂ)) (r_star : Ω → ℂ)
        (Lm : Matrix Ω Ω ℂ),
        (∀ j ≤ ⌈C₁ * Real.log (2 / τ)⌉₊, ∀ v : Ω → ℂ, ‖(Lm ^ j) *ᵥ v‖ ≤ C_L * ‖v‖) →
        (∀ v : Ω → ℂ, ‖(Lm ^ ⌈C₁ * Real.log (2 / τ)⌉₊) *ᵥ v‖ ≤ t ^ 1 * ‖v‖) →
        (∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φ (r_star + e) - r_star - Lm *ᵥ e‖ ≤ C_Q * ‖e‖ ^ 2) →
        (∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φhat (r_star + e) - Φ (r_star + e)‖ ≤ δ) →
        ∀ r_init : Ω → ℂ, ‖r_init - r_star‖ ≤ t ^ (5000 : ℕ) →
          (∀ k ≤ M, ‖(Φhat^[k]) r_init - r_star‖ ≤ η) ∧ ‖(Φhat^[M]) r_init - r_star‖ ≤ ε := by
  have hC1 : 1 ≤ max C_L 1 := le_max_right _ _
  have hCL : C_L ≤ max C_L 1 := le_max_left _ _
  generalize max C_L 1 = C at hC1 hCL
  have hC0 : 0 < C := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * C ^ 3 * (C_Q + 1) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨min (1 / 4) (min (1 / ((8 * C₁ + 4) * K)) (min r_max η / (16 * C))), by positivity, min_le_left _ _, ?_⟩
  intro τ hτ hττ ε hε
  simp only [le_min_iff] at hττ
  obtain ⟨hτ4, hτK, hτr⟩ := hττ
  rw [le_div_iff₀ (by positivity)] at hτK hτr
  have hlog0 : 0 < Real.log (2 / τ) := Real.log_pos (by rw [lt_div_iff₀ hτ]; linarith)
  have hlog1 : Real.log (2 / τ) ≤ 2 / τ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈C₁ * Real.log (2 / τ)⌉₊ := ⟨_, rfl⟩
  rw [← hm]
  have hmpos : 0 < m := by rw [hm]; exact Nat.ceil_pos.2 (by positivity)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmle : (m : ℝ) * τ ≤ 2 * C₁ + τ := by
    have h1 : (m : ℝ) ≤ C₁ * (2 / τ) + 1 := by
      rw [hm]
      exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [mul_le_mul_of_nonneg_left hlog1 hC₁.le])
    calc (m : ℝ) * τ ≤ (C₁ * (2 / τ) + 1) * τ := mul_le_mul_of_nonneg_right h1 hτ.le
      _ = 2 * C₁ + τ := by field_simp
  obtain ⟨b₀, hb⟩ : ∃ b₀, b₀ = 4 * τ ^ 2 := ⟨_, rfl⟩
  have hb0 : 0 < b₀ := by rw [hb]; positivity
  have hb1 : b₀ ≤ 1 := by rw [hb]; nlinarith
  have hbτ : b₀ ≤ 4 * τ := by rw [hb]; nlinarith
  have hrη : 4 * C * b₀ ≤ min r_max η := by
    calc 4 * C * b₀ ≤ 4 * C * (4 * τ) := mul_le_mul_of_nonneg_left hbτ (by positivity)
      _ ≤ 2 * τ * (16 * C) := by nlinarith [mul_pos hC0 hτ]
      _ ≤ _ := hτr
  have hmb : (m : ℝ) * b₀ * K ≤ 1 / 2 := by
    have h1 : (m : ℝ) * b₀ ≤ (8 * C₁ + 4) * τ := by
      calc (m : ℝ) * b₀ = (m * τ) * (4 * τ) := by rw [hb]; ring
        _ ≤ (2 * C₁ + τ) * (4 * τ) := mul_le_mul_of_nonneg_right hmle (by positivity)
        _ ≤ _ := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hK0.le
    linarith
  obtain ⟨F, hF⟩ : ∃ F, F = C * (m : ℝ) * (8 * C_Q * C ^ 2 * m + 1) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = min b₀ ε := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact lt_min hb0 hε
  have hqb : q ≤ b₀ := by rw [hq]; exact min_le_left _ _
  have hqε : q ≤ ε := by rw [hq]; exact min_le_right _ _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = q / (4 * (F + m + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδe : (F + m + 1) * δ = q / 4 := by rw [hδ]; field_simp
  have hmδ : (m : ℝ) * δ ≤ q / 4 := by
    rw [← hδe]; exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  have hFδ : F * δ ≤ q / 4 := by
    rw [← hδe]; exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  have hmδ1 : (m : ℝ) * δ ≤ 1 := by linarith
  have hE : C * (m : ℝ) * (8 * C_Q * C ^ 2 * (m * δ) ^ 2 + δ) ≤ q / 4 := by
    refine le_trans ?_ hFδ
    have h1 : ((m : ℝ) * δ) ^ 2 ≤ m * δ := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) hmδ1
    calc C * (m : ℝ) * (8 * C_Q * C ^ 2 * (m * δ) ^ 2 + δ)
        ≤ C * (m : ℝ) * (8 * C_Q * C ^ 2 * (m * δ) + δ) := by gcongr
      _ = F * δ := by rw [hF]; ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < q / 2 :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  refine ⟨δ, hδ0, k * m, ?_⟩
  intro t htl htu Ω _ _ Φ Φhat r_star Lm hLj hLm htaylor happrox r_init hinit
  have ht : 0 < t := hτ.trans_le htl
  have hθ : t ^ 1 ≤ 1 / 4 := by rw [pow_one]; exact htu.trans hτ4
  have hinit' : ‖r_init - r_star‖ ≤ b₀ := by
    refine hinit.trans ?_
    calc t ^ (5000 : ℕ) ≤ t ^ 2 := pow_le_pow_of_le_one ht.le (by linarith) (by norm_num)
      _ ≤ (2 * τ) ^ 2 := pow_le_pow_left₀ ht.le htu 2
      _ = b₀ := by rw [hb]; ring
  have hLj' : ∀ j ≤ m, ∀ v : Ω → ℂ, ‖(Lm ^ j) *ᵥ v‖ ≤ C * ‖v‖ := fun j hj v =>
    (hLj j hj v).trans (mul_le_mul_of_nonneg_right hCL (norm_nonneg _))
  rw [hK] at hmb
  have hmδb : (m : ℝ) * δ ≤ b₀ := by linarith
  have hrm : 4 * C * b₀ ≤ r_max := hrη.trans (min_le_left _ _)
  have hbl : ∀ j : ℕ, ‖(Φhat^[j * m]) r_init - r_star‖ ≤ (1 / 2) ^ j * b₀ + q / 2 ∧
      ‖(Φhat^[j * m]) r_init - r_star‖ ≤ b₀ := by
    intro j
    induction j with
    | zero => simpa using ⟨hinit'.trans (by linarith), hinit'⟩
    | succ j ih =>
      have h1 := block_step hC1 hCQ hδ0.le hθ hb0.le hmδb hrm hmb Φ Φhat r_star Lm hLj' hLm htaylor happrox _ ih.2
      rw [← Function.iterate_add_apply, show m + j * m = (j + 1) * m by ring] at h1
      constructor
      · rw [pow_succ]; linarith [ih.1]
      · linarith [ih.2]
  constructor
  · intro i _
    have h1 := block_mid hC1 hCQ hδ0.le hb0.le hmδb hrm hmb Φ Φhat r_star Lm hLj' htaylor happrox _ (hbl (i / m)).2
      (Nat.mod_lt i hmpos).le
    rw [← Function.iterate_add_apply, show i % m + i / m * m = i by
      rw [mul_comm]; exact Nat.mod_add_div i m] at h1
    exact h1.trans (hrη.trans (min_le_right _ _))
  · have h1 := (hbl k).1
    have h2 : (1 / 2 : ℝ) ^ k * b₀ ≤ q / 2 := (mul_le_of_le_one_right (by positivity) hb1).trans hk.le
    linarith

/-! ## 2. Error of a box -/

lemma cutErr_small {g ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₁ ρ₀ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, ε ≤ ε₁ → ∀ ρ : ℝ, ρ₀ ≤ ρ → cutErr g ν ε ρ ≤ δ := by
  have hZ := Zsum_pos (show 0 < ν / 4 by linarith)
  obtain ⟨K, hK⟩ : ∃ K, K = g ^ 2 * Zsum (ν / 4) + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨δ / (2 * K), 2 / ν * (24 * K / δ), by positivity, fun ε hε ρ hρ => ?_⟩
  have h1 : 24 * K / δ ≤ ν / 2 * ρ := by
    calc 24 * K / δ = ν / 2 * (2 / ν * (24 * K / δ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hρ (by positivity)
  have h2 : 12 * Real.exp (-(ν / 2 * ρ)) ≤ δ / (2 * K) := by
    rw [Real.exp_neg]
    have h3 : 24 * K / δ ≤ Real.exp (ν / 2 * ρ) := h1.trans (by linarith [Real.add_one_le_exp (ν / 2 * ρ)])
    calc 12 * (Real.exp (ν / 2 * ρ))⁻¹ ≤ 12 * (24 * K / δ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h3) (by norm_num)
      _ = δ / (2 * K) := by field_simp; norm_num
  unfold cutErr
  calc g ^ 2 * (ε + 12 * Real.exp (-(ν / 2 * ρ))) * Zsum (ν / 4)
      ≤ g ^ 2 * (δ / (2 * K) + δ / (2 * K)) * Zsum (ν / 4) := by gcongr
    _ = (g ^ 2 * Zsum (ν / 4)) * (δ / K) := by field_simp; ring
    _ ≤ K * (δ / K) := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (by positivity)
    _ = δ := by field_simp

variable {L : ℕ} [NeZero L]

lemma withR_self (S : GlobalStageState L) : withR S (fun i => (S.site i).rExact) = S := rfl

/-- **Box inverse at the field `r` against the lattice inverse at the field `r'`**, same energy, no cuts. -/
theorem box_entry_close {S : GlobalStageState L} {b c ν ε₁ ρ : ℝ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hb : 0 ≤ b) (hc : 0 < c)
    (hc12 : c ≤ 12) (hν : 0 < ν) (hν1 : ν ≤ 1) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1) (hε : 0 ≤ ε₁)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L S.terminalSet x z)
    (B : Finset (Torus3D L)) (r r' : Torus3D L → ℂ) (hr : ∀ i ∈ S.activeSet, c ≤ S.t * (r i).im)
    (hr' : ∀ i ∈ S.activeSet, c ≤ S.t * (r' i).im) (ht : 0 ≤ S.t)
    (hd : ∀ i ∈ S.activeSet, S.t * ‖r i - r' i‖ ≤ ε₁)
    (hρ : 2 * b + 1 < ρ) {x l : Torus3D L} (hx : x ∈ S.activeSet) (hl : l ∈ S.activeSet)
    (hB : ∀ v, dR x v < ρ → v ∈ B) :
    ‖boxRes B S.t (withR S r) (fun _ => 1) x l - (withR S r').fullRes x l‖ ≤
      cutErr (6 / c) ν ε₁ (ρ - (2 * b + 2)) := by
  have hL3 : 3 ≤ L := by omega
  have hdA : ∀ (q : Torus3D L → ℂ) (i), i ∈ S.activeSet →
      (withR S q).physDiag i = ((S.site i).a : ℂ) - (S.t : ℂ) * q i := fun q i hi =>
    physDiag_active (st := withR S q) hi
  have hdT : ∀ (q : Torus3D L → ℂ) (i), i ∉ S.activeSet → (withR S q).physDiag i = ((S.site i).a : ℂ) :=
    fun q i hi => physDiag_terminal (st := withR S q) hi
  obtain ⟨hMG, -, hdecG⟩ := stage_decay (withR S r') hL hc hc12 hν.le hνc hνb
    (fun i hi => hr' i hi) subset_rfl hmet
  rw [fullOp_eq_latOp hL3] at hMG
  have hcmp := box_compare S B (withR S r').physDiag (withR S r).physDiag S.E hL hb hc hc12 hν hν1 hνc
    hνb hε hMG hdecG hmet (fun i _ hi => by rw [hdT r i hi]; exact Complex.ofReal_im _)
    (fun i _ hi => by rw [hdA r i hi]; simpa using hr i hi)
    (fun i _ hi => by rw [hdT r i hi, hdT r' i hi])
    (fun i _ hi => by
      rw [hdA r i hi, hdA r' i hi, show ((S.site i).a : ℂ) - (S.t : ℂ) * r' i - (((S.site i).a : ℂ) - (S.t : ℂ) * r i) =
          (S.t : ℂ) * (r i - r' i) by ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
      exact hd i hi) hx hρ hB hl
  rw [boxRes_withR hL3]
  refine hcmp.trans (mul_le_of_le_one_right (cutErr_nonneg hν hε) (Real.exp_le_one_iff.2 ?_))
  have := mul_nonneg (show 0 ≤ ν / 4 by linarith) (dR_nonneg x l)
  linarith

/-! ## 3. The local fields -/

/-- Local field: `M` box half-steps on balls of radius `R`, from the stored values. -/
def locR (S : GlobalStageState L) (R M : ℕ) : Torus3D L → ℂ := storedReset (fun x => l1B x R) M S

/-- Local entry: the box inverse on the ball of radius `R` at the row site, at the local field. -/
def locG (S : GlobalStageState L) (R M : ℕ) (x y : Torus3D L) : ℂ :=
  boxRes (l1B x R) S.t (withR S (locR S R M)) (fun _ => 1) x y

/-- What is used of a state after a reset. -/
structure LocHyp (S : GlobalStageState L) (c_r A_min M_G M_A M_a M_r ρ C_met : ℝ) : Prop where
  three : 3 ≤ L
  t_pos : 0 < S.t
  ell : ∀ i ∈ S.activeSet, 0 < (S.site i).ℓ
  term : IsUnit (termBlockReal S).det
  coords : ResetCoords S c_r A_min M_G M_A M_a M_r ρ
  met : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - C_met * S.t ^ (-(103 / 100 : ℝ)) ≤
    collapsedDist L S.terminalSet x z
  root : ∀ i ∈ S.activeSet, S.siteU i = 0
  stored : ∀ i ∈ S.activeSet, ‖(S.site i).rStored - (S.site i).rExact‖ ≤ S.t ^ (5000 : ℕ)

/-- The iterate of the box half-step, read on the active sites. -/
lemma iterate_ext (B : Torus3D L → Finset (Torus3D L)) (S : GlobalStageState L) (k : ℕ) {y : Torus3D L}
    (hy : y ∈ S.activeSet) : storedReset B k S y =
      ((fun (w : {i // i ∈ S.activeSet} → ℂ) (i : {i // i ∈ S.activeSet}) =>
        resetBoxMap B S (extR S w fun i => (S.site i).rStored) i.1)^[k] fun i => (S.site i.1).rStored) ⟨y, hy⟩ := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Torus3D L → ℂ, r₀ = fun i => (S.site i).rStored := ⟨_, rfl⟩
  have hstep : ∀ w : {i // i ∈ S.activeSet} → ℂ,
      extR S (fun i => resetBoxMap B S (extR S w r₀) i.1) r₀ = resetBoxMap B S (extR S w r₀) := fun w => by
    funext x
    by_cases hx : x ∈ S.activeSet
    · exact dite_eq_left hx
    · have e : ∀ w', extR S w' r₀ x = r₀ x := fun w' => dite_eq_right hx
      rw [resetBoxMap_terminal _ _ _ hx, e, e]
  have h0 : extR S (fun i => r₀ i.1) r₀ = r₀ := by
    funext x
    by_cases hx : x ∈ S.activeSet
    · exact dite_eq_left hx
    · exact dite_eq_right hx
  have key : ∀ k : ℕ, extR S ((fun (w : {i // i ∈ S.activeSet} → ℂ) (i : {i // i ∈ S.activeSet}) =>
      resetBoxMap B S (extR S w r₀) i.1)^[k] fun i => r₀ i.1) r₀ = (resetBoxMap B S)^[k] r₀ := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  have h2 : (fun i : {i // i ∈ S.activeSet} => (S.site i.1).rStored) = fun i => r₀ i.1 := by rw [hr₀]
  unfold storedReset
  rw [h2, ← hr₀]
  have h1 := congrFun (key k) y
  rw [← h1]
  exact dite_eq_left hy

/-- **The exact records are uniform limits of local functions of the stored state.**  For a clock in `[τ, 2τ]` the
radius `R` and the depth `M` depend on `ε`, `τ` and the constants only, not on the torus or on the state.  The state
is taken at its own energy; no energy is excluded. -/
theorem exists_loc (c_r A_min M_G M_A M_a M_r ρ C_met η : ℝ) (hcr : 0 < c_r) (hAmin : 0 < A_min)
    (hMG : 0 ≤ M_G) (hMA : 0 ≤ M_A) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hCmet : 0 ≤ C_met) (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 5 ∧ ∀ τ : ℝ, 0 < τ → 2 * τ ≤ t₀ → ∀ ε : ℝ, 0 < ε →
      ∃ R₀ M : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ (L : ℕ) [NeZero L] (S : GlobalStageState L),
        LocHyp S c_r A_min M_G M_A M_a M_r ρ C_met → τ ≤ S.t → S.t ≤ 2 * τ →
        4 * (Nat.ceil (2 * (C_met * τ ^ (-(103 / 100 : ℝ)))) + 2) + 2 < L →
        (∀ k ≤ M, ∀ y ∈ S.activeSet, ‖locR S R k y - (S.site y).rExact‖ ≤ η) ∧
        (∀ y ∈ S.activeSet, ‖locR S R M y - (S.site y).rExact‖ ≤ ε) ∧
        ∀ x ∈ S.activeSet, ∀ y ∈ S.activeSet, ‖locG S R M x y - S.fullRes x y‖ ≤ ε := by
  classical
  obtain ⟨C_L, C₁, t₁', hCL, hC₁, ht₁', ht₁1', H1'⟩ :=
    reset_power_bounds c_r A_min M_G M_A M_r ρ C_met hcr hAmin hMA hMr hρ0 hρ1 2
  obtain ⟨t₁, h₁⟩ : ∃ t₁, t₁ = min t₁' (1 / (C_L + 1)) := ⟨_, rfl⟩
  have ht₁ : 0 < t₁ := by rw [h₁]; positivity
  have hRF := rowC_nonneg (M_G := M_G) hcr hAmin hMA hMr
  obtain ⟨t₂, ht₂, ht₂4, H2⟩ := iterate_close C_L
    (quadPhi 1 c_r A_min M_G M_A M_a M_r (rowC c_r A_min M_G M_A M_r)) C₁ (c_r / 2) (min η (c_r / 2))
    (quadPhi_nonneg zero_le_one hcr hAmin hMG hMA hMa hMr hRF) hC₁ (by positivity) (by positivity)
  obtain ⟨M_1, hM1⟩ : ∃ M_1, M_1 = 1 + 2 * M_a * (M_r + c_r / 2) + (M_r + c_r / 2) ^ 2 + M_A := ⟨_, rfl⟩
  have hM10 : 0 ≤ M_1 := by rw [hM1]; positivity
  obtain ⟨t₃, ht₃, ht₃5, H3⟩ := reset_err c_r C_met M_1 hcr hCmet
  refine ⟨min t₁ (min t₂ t₃), by positivity, (min_le_right _ _).trans ((min_le_right _ _).trans ht₃5), ?_⟩
  intro τ hτ hττ ε hε
  simp only [le_min_iff] at hττ
  obtain ⟨hτ1, hτ2, hτ3⟩ := hττ
  obtain ⟨b, hb⟩ : ∃ b, b = C_met * τ ^ (-(103 / 100 : ℝ)) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  obtain ⟨g1, g2, g3, -, -⟩ := H3 τ hτ (by linarith) b hb
  have hτ5 : τ ≤ 1 := by linarith
  have hc : 0 < τ * (c_r / 2) := by positivity
  have hν : 0 < τ ^ 2 := by positivity
  have hν1 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ5
  -- the choice of the errors
  obtain ⟨ε₁, ρ₁, hε₁, P1⟩ := cutErr_small (g := 6 / (τ * (c_r / 2))) hν hε
  obtain ⟨δ, hδ, M, HM⟩ := H2 τ hτ hτ2 (min ε ε₁) (by positivity)
  obtain ⟨ε₂, ρ₂, hε₂, P2⟩ := cutErr_small (g := 6 / (τ * (c_r / 2))) (δ := δ / (M_1 ^ 2 + 1)) hν (by positivity)
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (max (max ρ₁ ρ₂) 0 + 2 * b + 2)
  refine ⟨R₀, M, fun R hR L _ S h htl htu hL => ?_⟩
  rw [← hb] at hL
  have ht := h.t_pos
  have ht1 : S.t ≤ 1 := by linarith
  have hco := h.coords
  have hRr : max (max ρ₁ ρ₂) 0 + 2 * b + 2 ≤ (R : ℝ) := hR₀.trans (by exact_mod_cast hR)
  have hR1 : ρ₁ ≤ (R : ℝ) + 1 - (2 * b + 2) := by linarith [le_max_left ρ₁ ρ₂, le_max_left (max ρ₁ ρ₂) 0]
  have hR2 : ρ₂ ≤ (R : ℝ) + 1 - (2 * b + 2) := by linarith [le_max_right ρ₁ ρ₂, le_max_left (max ρ₁ ρ₂) 0]
  have hR3 : 2 * b + 1 < (R : ℝ) + 1 := by linarith [le_max_right (max ρ₁ ρ₂) 0]
  have hball : ∀ x v : Torus3D L, dR x v < (R : ℝ) + 1 → v ∈ l1B x R := fun x v hv => by
    rw [mem_l1B]; unfold dR at hv; exact Nat.lt_succ_iff.1 (by exact_mod_cast hv)
  have hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L S.terminalSet x z := fun x z => by
    refine le_trans ?_ (h.met x z)
    have h1 : S.t ^ (-(103 / 100 : ℝ)) ≤ τ ^ (-(103 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hτ htl (by norm_num)
    rw [hb]; linarith [mul_le_mul_of_nonneg_left h1 hCmet]
  have himc : ∀ {z : ℂ} {i : Torus3D L}, i ∈ S.activeSet → ‖z - (S.site i).rExact‖ ≤ c_r / 2 →
      c_r / 2 ≤ z.im := fun {z i} hi h' => by
    have h1 := (Complex.abs_im_le_norm _).trans h'
    rw [Complex.sub_im, abs_le] at h1
    linarith [hco.hr_im i hi]
  have htim : ∀ {z : ℂ}, c_r / 2 ≤ z.im → τ * (c_r / 2) ≤ S.t * z.im := fun hz =>
    mul_le_mul htl hz (by positivity) ht.le
  -- one step
  have hstep : ∀ x (hx : x ∈ S.activeSet) (w : {i // i ∈ S.activeSet} → ℂ),
      (∀ i, ‖w i - (S.site i.1).rExact‖ ≤ c_r / 2) →
      ‖resetBoxMap (fun x => l1B x R) S (extR S w fun i => (S.site i).rStored) x -
        (stageResetParams S ht h.ell h.term).halfStepPhi w ⟨x, hx⟩‖ ≤ δ := fun x hx w hw => by
    have hext : ∀ i (hi : i ∈ S.activeSet), extR S w (fun i => (S.site i).rStored) i = w ⟨i, hi⟩ :=
      fun i hi => dite_eq_left hi
    have hwim : ∀ i, c_r / 2 ≤ (w i).im := fun i => himc i.2 (hw i)
    have hrr : ∀ i ∈ S.activeSet, τ * (c_r / 2) ≤ S.t * (extR S w (fun i => (S.site i).rStored) i).im := fun i hi => by
      rw [hext i hi]; exact htim (hwim ⟨i, hi⟩)
    have hdiag := box_entry_close hL hb0 hc g1 hν hν1 g2 g3 le_rfl hmet (l1B x R) _ _ hrr hrr ht.le
      (fun i _ => by rw [sub_self, norm_zero, mul_zero]) hR3 hx hx (hball x)
    have h2 := box_step_close h.three ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ ht h.ell h.term hM10
      (fun x => l1B x R) _ hx w (fun i => lt_of_lt_of_le (by positivity) (hwim i)) (by
        have hwW : ‖w ⟨x, hx⟩‖ ≤ M_r + c_r / 2 := by
          have h1 := norm_add_le (S.site x).rExact (w ⟨x, hx⟩ - (S.site x).rExact)
          rw [add_sub_cancel] at h1
          exact h1.trans (add_le_add (hco.hr_hi x hx) (hw ⟨x, hx⟩))
        refine (A_coupled_le ht.le ht1 (hco.ha_hi x hx) hwW).trans ?_
        rw [hM1]; linarith) (by
        intro hk
        have h1 := hco.hA_hi x hx
        unfold GlobalStageState.siteA at h1
        rw [ite_eq_right hk, Complex.norm_real] at h1
        refine ((le_abs_self _).trans h1).trans ?_
        rw [hM1]
        have : 0 ≤ 1 + 2 * M_a * (M_r + c_r / 2) + (M_r + c_r / 2) ^ 2 := by positivity
        linarith) hdiag
    refine h2.trans ?_
    calc M_1 ^ 2 * cutErr (6 / (τ * (c_r / 2))) (τ ^ 2) 0 ((R : ℝ) + 1 - (2 * b + 2))
        ≤ M_1 ^ 2 * (δ / (M_1 ^ 2 + 1)) := mul_le_mul_of_nonneg_left (P2 0 hε₂.le _ hR2) (sq_nonneg _)
      _ ≤ (M_1 ^ 2 + 1) * (δ / (M_1 ^ 2 + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ := by field_simp
  -- the exact map at the root
  obtain ⟨hp1, hp2⟩ := VarStep.pow_bounds_ge (m' := ⌈C₁ * Real.log (2 / τ)⌉₊)
    (H1' L h.three S ht h.ell h.term M_a (htu.trans (hτ1.trans (h₁.trans_le (min_le_left _ _)))) hco h.met (by
      have h0 : (fun i : {x // x ∈ S.activeSet} => S.siteU i.1) = 0 := funext fun i => h.root i.1 i.2
      rw [h0, norm_zero, zero_mul]; exact zero_le_one)) hCL ht.le ht1 (by
      have h2 : S.t ≤ 1 / (C_L + 1) := htu.trans (hτ1.trans (h₁.trans_le (min_le_right _ _)))
      rw [le_div_iff₀ (by linarith)] at h2
      nlinarith) (Nat.ceil_pos.2 (mul_pos hC₁ (Real.log_pos (by rw [lt_div_iff₀ ht]; linarith))))
      (Nat.ceil_mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_two hτ htl)) hC₁.le))
  have hbr := stage_schur_bridge h.three S ht h.ell h.term (fun i hi => lt_of_lt_of_le hcr (hco.hr_im i hi))
  dsimp only at hbr
  have hah : ∀ i, |(stageResetParams S ht h.ell h.term).a i| ≤ M_a := fun i => hco.ha_hi i.1 i.2
  have hPt : (stageResetParams S ht h.ell h.term).t = S.t := rfl
  generalize stageResetParams S ht h.ell h.term = P at hstep hp1 hp2 hbr hah hPt
  obtain ⟨r, hr⟩ : ∃ r : {i // i ∈ S.activeSet} → ℂ, r = fun i => (S.site i.1).rExact := ⟨_, rfl⟩
  rw [← hr] at hbr hp1 hp2
  obtain ⟨-, -, bG, bA, bU, -, -, -, -⟩ := hbr
  have hU0 : P.siteU r = 0 := funext fun i => by rw [← bU i, h.root i.1 i.2]; rfl
  have hrim : ∀ i, c_r ≤ (r i).im := fun i => by rw [hr]; exact hco.hr_im i.1 i.2
  have hrn : ∀ i, ‖r i‖ ≤ M_r := fun i => by rw [hr]; exact hco.hr_hi i.1 i.2
  have hAlo : ∀ i, A_min ≤ ‖P.siteA r i‖ := fun i => by rw [← bA i]; exact hco.hA_lo i.1 i.2
  have hAhi : ∀ i, ‖P.siteA r i‖ ≤ M_A := fun i => by rw [← bA i]; exact hco.hA_hi i.1 i.2
  have hGd : ∀ i, ‖P.matG r i i‖ ≤ M_G := fun i => by rw [← bG i i]; exact hco.hGdiag i.1 i.2
  have hrow := matF_row_le P r hcr hAmin hMG hMA hMr hrim hAlo hAhi hGd hrn
    (by rw [hU0, norm_zero]; norm_num) (by rw [hPt]; exact ht1)
  obtain ⟨hmid, hend⟩ := HM S.t htl htu P.halfStepPhi
    (fun w i => resetBoxMap (fun x => l1B x R) S (extR S w fun i => (S.site i).rStored) i.1) r (halfStepL P r) hp1 hp2
    (fun e hen => (halfStepPhi_quad_at_root P r hcr hAmin hMG hMA hMa hMr hRF hrim hAlo hAhi hGd hah hrn
      hrow hU0 e hen).trans (mul_le_mul_of_nonneg_right
        (quadPhi_mono (by rw [hPt]; exact ht.le) (by rw [hPt]; exact ht1) hcr hAmin hMG hMA hMa hMr hRF)
        (sq_nonneg _)))
    (fun e hen => (pi_norm_le_iff_of_nonneg hδ.le).2 fun i => by
      rw [Pi.sub_apply]
      exact hstep i.1 i.2 (r + e) fun j => by
        have h4 : (r + e) j - (S.site j.1).rExact = e j := by rw [Pi.add_apply, hr]; ring
        rw [h4]; exact (norm_le_pi_norm e j).trans hen)
    (fun i => (S.site i.1).rStored) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Pi.sub_apply, hr]; exact h.stored i.1 i.2)
  have hmid' : ∀ k ≤ M, ∀ y ∈ S.activeSet, ‖locR S R k y - (S.site y).rExact‖ ≤ min η (c_r / 2) := fun k hk y hy => by
    have h1 := (norm_le_pi_norm _ (⟨y, hy⟩ : {i // i ∈ S.activeSet})).trans (hmid k hk)
    rw [Pi.sub_apply, hr] at h1
    unfold locR
    rw [iterate_ext _ S k hy]; exact h1
  have hend' : ∀ y ∈ S.activeSet, ‖locR S R M y - (S.site y).rExact‖ ≤ min ε ε₁ := fun y hy => by
    have h1 := (norm_le_pi_norm _ (⟨y, hy⟩ : {i // i ∈ S.activeSet})).trans hend
    rw [Pi.sub_apply, hr] at h1
    unfold locR
    rw [iterate_ext _ S M hy]; exact h1
  refine ⟨fun k hk y hy => (hmid' k hk y hy).trans (min_le_left _ _),
    fun y hy => (hend' y hy).trans (min_le_left _ _), fun x hx y hy => ?_⟩
  have h1 := box_entry_close hL hb0 hc g1 hν hν1 g2 g3 hε₁.le hmet (l1B x R) (locR S R M)
    (fun i => (S.site i).rExact)
    (fun i hi => htim (himc hi ((hmid' M le_rfl i hi).trans (min_le_right _ _))))
    (fun i hi => htim (by linarith [hco.hr_im i hi])) ht.le
    (fun i hi => (mul_le_of_le_one_left (norm_nonneg _) ht1).trans ((hend' i hi).trans (min_le_right _ _)))
    hR3 hx hy (hball x)
  rw [withR_self] at h1
  exact h1.trans (P1 ε₁ le_rfl _ hR1)

end

end Anderson3D.DiffuEx
