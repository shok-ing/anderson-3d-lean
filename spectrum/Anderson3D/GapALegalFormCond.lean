import Anderson3D.GapALegalFormSweep

/-!
# Part A, O2: record bounds that need the cap of the earlier kernels

The far bound of a deletion record uses the inverse of the deletion pivot, so at step `k` it needs the
shifted cap of the kernels before `k`.  `CondRecords` states the record bounds under that condition;
`ball_of_cond` proves the cap at every step by induction and `prefix_of_cond` removes the condition.
-/

namespace Anderson3D.GapALegalForm

open AndersonTools

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

namespace PhaseSeq

variable (Q : PhaseSeq Ω)

/-- Record bounds at every prefix of every tile, given the shifted cap `ρ₁` at the earlier steps of
the same tile. -/
structure CondRecords (ρ₁ : ℝ) (N : ℕ) (bd : ℕ → ℕ) (Qa : ℕ → Finset Ω) (ε_J : ℝ)
    (F : ℕ → Ω → Ω → ℝ) (δ : ℝ) : Prop where
  bd_zero : bd 0 = 0
  bd_mono : Monotone bd
  bd_last : bd N = Q.n
  far : FarSum N F δ
  split : ∀ a < N, ∀ j ≤ bd (a + 1) - bd a, (∀ m < j, Ball (Q.K (bd a + m)) ρ₁) →
    ∃ Jl Jf : Matrix Ω Ω ℂ, Q.errFrom (bd a) j = Jl + Jf ∧
      SuppOn (Qa a) Jl ∧ Traces.OpNormLe Jl ε_J ∧ ∀ p q, ‖Jf p q‖ ≤ F a p q

variable {Q} {N : ℕ} {bd : ℕ → ℕ} {Qa : ℕ → Finset Ω} {ε_J ρ₁ : ℝ} {F : ℕ → Ω → Ω → ℝ} {δ : ℝ}

lemma CondRecords.trunc (h : Q.CondRecords ρ₁ N bd Qa ε_J F δ) (hε : 0 ≤ ε_J)
    {m : ℕ} (hm : m ≤ Q.n) (hb : ∀ k < m, Ball (Q.K k) ρ₁) :
    (Q.trunc m).TileRecords N (fun a => min (bd a) m) Qa ε_J F δ where
  bd_zero := by simp [h.bd_zero]
  bd_mono := fun a b hab => min_le_min_right m (h.bd_mono hab)
  bd_last := by change min (bd N) m = m; rw [h.bd_last]; exact min_eq_right hm
  far := h.far
  split := fun a ha => by
    simp only [trunc_errFrom]
    by_cases hc : bd a ≤ m
    · obtain ⟨Jl, Jf, h1, h2⟩ := h.split a ha (min (bd (a + 1)) m - min (bd a) m) (by
        have := h.bd_mono (Nat.le_succ a); have := Nat.succ_eq_add_one a; omega)
        (fun l hl => hb _ (by omega))
      refine ⟨Jl, Jf, ?_, h2⟩
      rw [← h1]; congr 1; exact min_eq_left hc
    · refine ⟨0, 0, ?_, fun i j hij => absurd rfl hij, ?_, ?_⟩
      · have : min (bd (a + 1)) m - min (bd a) m = 0 := by omega
        rw [this]; simp [errFrom]
      · exact ⟨hε, fun v => by
          rw [Matrix.zero_mulVec, Traces.vecNorm_zero]; exact mul_nonneg hε (Traces.vecNorm_nonneg v)⟩
      · exact fun p q => by rw [Matrix.zero_apply, norm_zero]; exact h.far.F_nn a p q

/-- **The shifted cap at every step.** -/
theorem ball_of_cond (hL : Q.Laws) {ρ δD Bc : ℝ} {M_ov : ℕ} (hρ : 1 / 2 < ρ) (hB : Ball (Q.K 0) ρ)
    (hsupp : ∀ k ≤ Q.n, SuppOn (Q.S k) (Q.K k)) (hrec : Q.CondRecords ρ₁ N bd Qa ε_J F δ)
    (hε : 0 ≤ ε_J) (hδD : 0 ≤ δD) (hBc : 0 ≤ Bc)
    (hD : ∀ k ≤ Q.n, ∀ i, ‖Q.cumFrom 0 k i - 1‖ ≤ δD)
    (hc : ∀ b j, b + j ≤ Q.n → ∀ i, ‖Q.cumFrom b j i‖ ≤ Bc)
    (hov : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hρ₁ : ρ + δD * (2 + δD) * (2 * ρ + 1) / 2 +
      Bc ^ 2 * (M_ov * ε_J + δ) / 2 ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∀ k ≤ Q.n, Ball (Q.K k) ρ₁ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hb : ∀ j < k, Ball (Q.K j) ρ₁ := fun j hj => ih j hj (hj.le.trans hk)
    have hLt : (Q.trunc k).Laws :=
      { start := hL.start
        anti := fun j hj => hL.anti j (lt_of_lt_of_le hj hk)
        c_ne := fun j hj => hL.c_ne j (lt_of_lt_of_le hj hk)
        c_off := fun j hj => hL.c_off j (lt_of_lt_of_le hj hk)
        c_del := fun j hj => hL.c_del j (lt_of_lt_of_le hj hk) }
    have hS : SchurRel (Q.S k) ((Q.trunc k).tot k) (Q.K k) :=
      (Q.trunc k).schurRel_prefix hLt (fun j hj => pivot_isUnit hρ₁1 (hb j hj) _) k le_rfl
    have hE : Traces.OpNormLe ((Q.trunc k).errFrom 0 k)
        (Bc ^ 2 * (M_ov * ε_J + δ)) :=
      (Q.trunc k).errFrom_norm_le (hrec.trunc hε hk hb) hε hBc
        (fun b hb i => by
          rw [trunc_cumFrom]; exact hc b (k - b) (by have : b ≤ k := hb; omega) i) hov
    have hB1 : Ball ((Q.trunc k).tot k) ρ₁ := by
      have h1 : Ball (Matrix.diagonal (Q.cumFrom 0 k) * Q.K 0 * Matrix.diagonal (Q.cumFrom 0 k))
          (ρ + δD * (2 + δD) * (2 * ρ + 1) / 2) := ball_congr_diag hδD hB (hD k hk)
      have h2 := Traces.opNormLe_add h1 (Traces.opNormLe_smul ((1 : ℂ) / 2) hE)
      have e : ((1 : ℂ) / 2) • (1 + (Q.trunc k).tot k) =
          ((1 : ℂ) / 2) • (1 + Matrix.diagonal (Q.cumFrom 0 k) * Q.K 0 * Matrix.diagonal (Q.cumFrom 0 k)) +
            ((1 : ℂ) / 2) • (Q.trunc k).errFrom 0 k := by
        rw [← smul_add, add_assoc]; unfold tot; rw [trunc_cumFrom]; rfl
      unfold Ball; rw [e]
      refine Traces.opNormLe_mono h2 (le_trans (le_of_eq ?_) hρ₁)
      norm_num; ring
    have hρ₁h : 1 / 2 ≤ ρ₁ := by
      have h1 : 0 ≤ δD * (2 + δD) * (2 * ρ + 1) / 2 := by positivity
      have h2 := hE.1
      linarith
    exact hS.ball hρ₁h hρ₁1.le hB1 (hsupp k hk)

/-- The conditional record bounds hold unconditionally. -/
theorem prefix_of_cond (hrec : Q.CondRecords ρ₁ N bd Qa ε_J F δ)
    (hb : ∀ k ≤ Q.n, Ball (Q.K k) ρ₁) : Q.PrefixRecords N bd Qa ε_J F δ :=
  ⟨hrec.bd_zero, hrec.bd_mono, hrec.bd_last, hrec.far, fun a ha j hj =>
    hrec.split a ha j hj fun m hm => hb _ (by
      have h1 := hrec.bd_mono (show a + 1 ≤ N from ha)
      rw [hrec.bd_last] at h1; omega)⟩

end PhaseSeq

end

end Anderson3D.GapALegalForm
