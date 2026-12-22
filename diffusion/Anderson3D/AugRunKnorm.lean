import Anderson3D.AugRunMeas
import Anderson3D.GapAJoinForms

/-!
# The norm of the kernel of squares through one sweep

The finished proof bounds `‖(1 + K) / 2‖` by a fixed number. Here the norm of `K` itself is followed.

* `SchurRel.norm_le`: elimination does not increase the norm of a kernel of norm at most `1`, up to a small error.
* `sweep_kernel_norm`: `K_out = q T (1 - w T)⁻¹ + E` with the fixed cap of `T` gives
  `‖K_out‖ ≤ θ ‖K_in‖ + error`, with `θ = q / (1 - w ρ) < 1`.
* `sweep_norm_of_mass`: the same for the state at the end of a real sweep.
* `activeK_norm_le_one`: at an exactly reset state `‖K‖ ≤ 1`, by Schur's test with the weights `p`.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

section Abstract

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

lemma mask_of_supp {S : Finset Ω} {N : Matrix Ω Ω ℂ} (hN : SuppOn S N) (v : Ω → ℂ) : mask S (N *ᵥ v) = N *ᵥ v := by
  funext i
  unfold mask
  split_ifs with h
  · rfl
  · exact (hN.mulVec_off v h).symm

/-- **Elimination and the norm.** For `r ≤ 1` one can take `δ = 0`. -/
theorem SchurRel.norm_le {S : Finset Ω} {R N : Matrix Ω Ω ℂ} {ρ r δ : ℝ} (hρ1 : ρ < 1) (hB : Ball R ρ)
    (hR : Traces.OpNormLe R r) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hr : r ≤ 1 + δ) (h : SchurRel S R N) (hN : SuppOn S N) :
    Traces.OpNormLe N (r + 2 * δ * (1 - ρ)⁻¹ ^ 2) := by
  have hr0 := hR.1
  have hc : 0 ≤ 2 * δ * (1 - ρ)⁻¹ ^ 2 := by positivity
  refine (Traces.opNormLe_iff_sq _ (by linarith)).2 fun x => ?_
  set w := mask S x with hw
  have hw0 : ∀ i ∉ S, w i = 0 := fun i hi => by simp [hw, mask, hi]
  have hxw : N *ᵥ x = N *ᵥ w := hN.mulVec_congr fun i hi => by simp [hw, mask, hi]
  obtain ⟨u, hu1, hu2, hu3⟩ := h w hw0
  have e1 := (Traces.opNormLe_iff_sq _ hr0).1 hR u
  rw [vecNormSq_mask_add S (R *ᵥ u), vecNormSq_mask_add S u] at e1
  have e2 : mask S (R *ᵥ u) = N *ᵥ w := by
    rw [← mask_of_supp hN w]
    funext i; by_cases hi : i ∈ S
    · simp only [mask, hi, ↓reduceIte]; exact hu2 i hi
    · simp [mask, hi]
  have e3 : mask Sᶜ (R *ᵥ u) = mask Sᶜ u := by
    funext i; by_cases hi : i ∈ S
    · simp [mask, hi]
    · simp only [mask, Finset.mem_compl, hi, not_false_eq_true, ↓reduceIte]; exact hu3 i hi
  have e4 : mask S u = w := by
    funext i; by_cases hi : i ∈ S
    · simp only [mask, hi, ↓reduceIte]; exact hu1 i hi
    · rw [hw0 i hi]; simp [mask, hi]
  rw [e2, e3, e4] at e1
  have e5 := ext_norm_le hρ1 hB hu1 hu3
  have e6 : Traces.vecNormSq (mask Sᶜ u) ≤ (1 - ρ)⁻¹ ^ 2 * Traces.vecNormSq w := by
    rw [← Traces.vecNorm_sq, ← Traces.vecNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (Traces.vecNorm_nonneg _) ((vecNorm_mask_le _ _).trans e5) 2
  have e7 : Traces.vecNormSq w ≤ Traces.vecNormSq x := by
    rw [← Traces.vecNorm_sq, ← Traces.vecNorm_sq]
    exact pow_le_pow_left₀ (Traces.vecNorm_nonneg _) (vecNorm_mask_le _ _) 2
  rw [hxw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e7 (sq_nonneg _))
  have hB0 : 0 ≤ (1 - ρ)⁻¹ ^ 2 := sq_nonneg _
  set B := (1 - ρ)⁻¹ ^ 2
  have hwn := Traces.vecNormSq_nonneg w
  have hcn := Traces.vecNormSq_nonneg (mask Sᶜ u)
  rcases le_total r 1 with h1 | h1
  · have h2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 h1
    have h3 : r ^ 2 ≤ (r + 2 * δ * B) ^ 2 := pow_le_pow_left₀ hr0 (by linarith) 2
    have h4 := mul_le_mul_of_nonneg_right h3 hwn
    nlinarith
  · have h2 : 0 ≤ r ^ 2 - 1 := by nlinarith
    have h3 : r ^ 2 - 1 ≤ 3 * δ := by nlinarith
    have h4 : (r ^ 2 - 1) * Traces.vecNormSq (mask Sᶜ u) ≤ 3 * δ * (B * Traces.vecNormSq w) :=
      mul_le_mul h3 e6 hcn (by positivity)
    have h5 : r ^ 2 + 3 * δ * B ≤ (r + 2 * δ * B) ^ 2 := by
      have h6 : 0 ≤ δ * B := mul_nonneg hδ hB0
      nlinarith [mul_le_mul_of_nonneg_right h1 h6]
    have h7 := mul_le_mul_of_nonneg_right h5 hwn
    nlinarith

lemma opNormLe_congr_diag {R : Matrix Ω Ω ℂ} {D : Ω → ℂ} {r b : ℝ} (hb : 0 ≤ b) (hR : Traces.OpNormLe R r)
    (hD : ∀ i, ‖D i‖ ≤ b) : Traces.OpNormLe (Matrix.diagonal D * R * Matrix.diagonal D) (b ^ 2 * r) :=
  Traces.opNormLe_mono (SweepCommit.pullback_diag_congr_opNorm _ _ R hb hb hD hD hR) (le_of_eq (by ring))

end Abstract

/-- The factor of one sweep. -/
def sweepTheta (w ρ : ℝ) : ℝ := (1 - w) / (1 - w * ρ)

lemma sweepTheta_pos {w ρ : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hρ1 : ρ < 1) : 0 < sweepTheta w ρ := by
  unfold sweepTheta; exact div_pos (by linarith) (by nlinarith)

lemma sweepTheta_lt {w ρ : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hρ1 : ρ < 1) : sweepTheta w ρ < 1 := by
  unfold sweepTheta; rw [div_lt_one (by nlinarith)]; nlinarith

section Mobius

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- **The norm of the kernel after a sweep.** The inputs are those of `sweep_mobius_decomposition`, the norm `r ≤ 1` of
the entering kernel and the bound `1 + κ` of the moduli of the conversion factors. -/
theorem sweep_kernel_norm {φ : B → X} (hφ : Function.Injective φ) {w q ρ δD ε_J Bc r κ : ℝ}
    (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hwq : w + q = 1) (Q : PhaseSeq (X ⊕ X)) (hL : Q.Laws)
    {K_in : Matrix X X ℂ} (hsym : K_inᵀ = K_in) (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1) (hB : Ball K_in ρ)
    (hr : Traces.OpNormLe K_in r) (hr1 : r ≤ 1)
    (h0 : Q.K 0 = Replay.dupMat w q K_in) (hSn : Q.S Q.n = resImg φ)
    (hKn : SuppOn (resImg φ) (Q.K Q.n))
    (hpiv : ∀ k < Q.n, IsUnit (1 - pivotBlock (Q.S k \ Q.S (k + 1)) (Q.K k)).det)
    (hports : ∀ i, Q.cumFrom 0 Q.n (.inl i) = Q.cumFrom 0 Q.n (.inr i)) (hδD : 0 ≤ δD)
    (hD : ∀ i, ‖Q.cumFrom 0 Q.n (.inr i) - 1‖ ≤ δD) (hκ : 0 ≤ κ) (hκ1 : 3 * κ ≤ 1)
    (hDn : ∀ i, ‖Q.cumFrom 0 Q.n (.inr i)‖ ≤ 1 + κ)
    {N : ℕ} {bd : ℕ → ℕ} {Qa : ℕ → Finset (X ⊕ X)} {F : ℕ → (X ⊕ X) → (X ⊕ X) → ℝ} {δ : ℝ} {M_ov : ℕ}
    (hrec : Q.TileRecords N bd Qa ε_J F δ) (hεJ : 0 ≤ ε_J) (hBc : 0 ≤ Bc)
    (hc : ∀ k ≤ Q.n, ∀ i, ‖Q.cumFrom k (Q.n - k) i‖ ≤ Bc)
    (hov : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hsmall : δD * (2 + δD) * (2 * ρ + 1) / 2 + Bc ^ 2 * (M_ov * ε_J + δ) / 2 ≤ (1 - ρ) / 2) :
    Traces.OpNormLe ((Q.K Q.n).submatrix (fun b => Sum.inr (φ b)) (fun b => Sum.inr (φ b)))
      (sweepTheta w ρ * r + 4 * (1 - ρ)⁻¹ ^ 2 * (30 * κ + Bc ^ 2 * (M_ov * ε_J + δ))) := by
  have hq : 0 ≤ q := by linarith
  set D : X → ℂ := fun i => Q.cumFrom 0 Q.n (.inr i) with hDdef
  set ρ' := ρ + δD * (2 + δD) * (2 * ρ + 1) / 2 with hρ'
  set ρ₁ := (1 + ρ) / 2 with hρ₁d
  set ε := Bc ^ 2 * (M_ov * ε_J + δ) with hε
  have hErr : Traces.OpNormLe (Q.errFrom 0 Q.n) ε := Q.errFrom_norm_le hrec hεJ hBc hc hov
  have hε0 := hErr.1
  have hρρ' : ρ ≤ ρ' := by
    rw [hρ']
    have : 0 ≤ δD * (2 + δD) * (2 * ρ + 1) / 2 := by positivity
    linarith
  have hρ'₁ : ρ' ≤ ρ₁ := by rw [hρ', hρ₁d]; linarith
  have hρ₁1 : ρ₁ < 1 := by rw [hρ₁d]; linarith
  have hρ'1 : ρ' < 1 := by linarith
  set R : Matrix X X ℂ := Matrix.diagonal D * K_in * Matrix.diagonal D with hR
  have hBR : Ball R ρ₁ := Traces.opNormLe_mono (ball_congr_diag hδD hB hD) hρ'₁
  have hRsym : Rᵀ = R := by
    rw [hR, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hsym, mul_assoc]
  have htot : Q.tot Q.n = Replay.dupMat w q R + Q.errFrom 0 Q.n := by
    have hdiag : Matrix.diagonal (Q.cumFrom 0 Q.n) =
        Matrix.fromBlocks (Matrix.diagonal D) 0 0 (Matrix.diagonal D) := by
      rw [Matrix.fromBlocks_diagonal]; congr 1; funext p
      rcases p with i | i
      · exact hports i
      · rfl
    unfold PhaseSeq.tot
    rw [h0, hdiag, Replay.dupMat_congr_diag]
  have hBdup : Ball (Replay.dupMat w q R) ρ' :=
    dupMat_shifted_cap hw.le hq hwq (by linarith) R (ball_congr_diag hδD hB hD)
  have hdupsym : (Replay.dupMat w q R)ᵀ = Replay.dupMat w q R := by
    unfold Replay.dupMat
    rw [Matrix.fromBlocks_transpose]; simp only [Matrix.transpose_smul, hRsym]
  have hBtot : Ball (Q.tot Q.n) ρ₁ := by
    have e : ((1 : ℂ) / 2) • (1 + Q.tot Q.n) =
        ((1 : ℂ) / 2) • (1 + Replay.dupMat w q R) + ((1 : ℂ) / 2) • Q.errFrom 0 Q.n := by
      rw [htot, ← smul_add, add_assoc]
    unfold Ball; rw [e]
    refine Traces.opNormLe_mono (Traces.opNormLe_add hBdup (Traces.opNormLe_smul ((1 : ℂ) / 2) hErr)) ?_
    norm_num; rw [hρ', hρ₁d]; linarith
  have hBdup₁ : Ball (Replay.dupMat w q R) ρ₁ := Traces.opNormLe_mono hBdup hρ'₁
  obtain ⟨T, hTs, hTrel⟩ := exists_schurRel hρ₁1 hBR (siteImg φ)
  have hBT : Ball T ρ₁ := hTrel.ball (by linarith) hρ₁1.le hBR hTs
  -- the norm of `T`
  have hRr : Traces.OpNormLe R (r + 3 * κ) := by
    refine Traces.opNormLe_mono (opNormLe_congr_diag (by linarith : (0 : ℝ) ≤ 1 + κ) hr hDn) ?_
    have := hr.1
    have h1 : (2 + κ) * κ ≤ 3 * κ := mul_le_mul_of_nonneg_right (by linarith) hκ
    nlinarith [mul_le_mul_of_nonneg_left hr1 (by positivity : (0 : ℝ) ≤ (2 + κ) * κ)]
  have hTn := hTrel.norm_le hρ₁1 hBR hRr (by positivity : 0 ≤ 3 * κ) hκ1 (by linarith) hTs
  set T' := T.submatrix φ φ with hT'
  have hTn' : Traces.OpNormLe T' (r + 3 * κ + 2 * (3 * κ) * (1 - ρ₁)⁻¹ ^ 2) := opNormLe_submatrix hφ hTn
  have hBT' : Ball T' ρ₁ := by
    have h := opNormLe_submatrix hφ hBT
    unfold Ball
    convert h using 1
    ext i j
    simp only [hT', Matrix.smul_apply, Matrix.add_apply, Matrix.submatrix_apply, Matrix.one_apply,
      hφ.eq_iff]
  obtain ⟨P₀, hP₀, hP₀n, -⟩ := full_sweep_shifted_mobius_contraction T' 0 hw hw2 hwq
    (by linarith) hρ₁1 hBT' (ε := 0)
    ⟨le_rfl, fun v => by rw [Matrix.zero_mulVec, zero_mul]; exact le_of_eq Traces.vecNorm_zero⟩
  have hN₀ := mobius_schurRel hφ hw.le hq hwq hTrel hP₀
  have hfin := Q.schurRel_prefix hL hpiv Q.n le_rfl
  rw [hSn] at hfin
  have hlip := schur_lipschitz hρ₁1 hBdup₁ hBtot hdupsym
    (by rw [htot, add_sub_cancel_left]; exact hErr) hN₀ hfin (liftRes_supp _ _) hKn
  have hsplit : (Q.K Q.n).submatrix (fun b => Sum.inr (φ b)) (fun b => Sum.inr (φ b)) =
      (q : ℂ) • T' * P₀ + (Q.K Q.n - liftRes φ ((q : ℂ) • T' * P₀)).submatrix (fun b => Sum.inr (φ b))
        (fun b => Sum.inr (φ b)) := by
    ext b b'
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, liftRes_apply hφ]
    ring
  rw [hsplit]
  have hq1 : Traces.OpNormLe ((q : ℂ) • T') (q * (r + 3 * κ + 2 * (3 * κ) * (1 - ρ₁)⁻¹ ^ 2)) := by
    have h := Traces.opNormLe_smul (q : ℂ) hTn'
    rwa [Complex.norm_real, Real.norm_of_nonneg hq] at h
  refine Traces.opNormLe_mono (Traces.opNormLe_add (Traces.opNormLe_mul hq1 hP₀n)
    (opNormLe_submatrix (Sum.inr_injective.comp hφ) hlip)) ?_
  -- numbers
  have hden : 0 < 1 - w * ρ := by nlinarith
  have e1 : 1 + w - 2 * w * ρ₁ = 1 - w * ρ := by rw [hρ₁d]; ring
  have e2 : (1 - ρ₁)⁻¹ ^ 2 = 4 * (1 - ρ)⁻¹ ^ 2 := by
    rw [hρ₁d]; have : (1 : ℝ) - ρ ≠ 0 := by linarith
    have h2 : (1 : ℝ) - (1 + ρ) / 2 = (1 - ρ) / 2 := by ring
    rw [h2, inv_div, div_pow, inv_pow]; ring
  have e3 : q = 1 - w := by linarith
  have hθ : q * (1 - w * ρ)⁻¹ = sweepTheta w ρ := by unfold sweepTheta; rw [e3, div_eq_mul_inv]
  have hθ1 := (sweepTheta_lt hw hw2 hρ1).le
  have hθ0 := (sweepTheta_pos hw hw2 hρ1).le
  rw [e1, e2]
  have hG1 : 1 ≤ (1 - ρ)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ (by linarith)).2 (by linarith))
  set G := (1 - ρ)⁻¹ ^ 2
  have e4 : q * (r + 3 * κ + 2 * (3 * κ) * (4 * G)) * (1 - w * ρ)⁻¹ =
      sweepTheta w ρ * r + sweepTheta w ρ * (3 * κ + 24 * κ * G) := by rw [← hθ]; ring
  rw [e4]
  have hκG : κ ≤ κ * G := le_mul_of_one_le_right hκ hG1
  have e5 : sweepTheta w ρ * (3 * κ + 24 * κ * G) ≤ 1 * (3 * κ + 24 * κ * G) :=
    mul_le_mul_of_nonneg_right hθ1 (by positivity)
  nlinarith

end Mobius

/-! ## The real sweep -/

section Run

variable {L : ℕ} [NeZero L] {A₀ : Finset (Torus3D L)} {n : ℕ} {Ms : ℕ → MassState L} {w q η εw κ : ℝ}

/-- At a conversion the modulus of the normalization grows at most by the factor `1 + κ`, and the weight `p` decreases
at most by this factor. -/
def StepNorm (κ : ℝ) (M M' : MassState L) (i : Torus3D L) : Prop :=
  i ∈ M'.act → (M.site i).kind = .coupled → (M'.site i).kind ≠ .coupled →
    ‖M'.A i / M.A i‖ ≤ 1 + κ ∧ massP M i ≤ (1 + κ) * massP M' i

/-- `StepNorm` along a sequence of steps. -/
def ConvNorm (n : ℕ) (M : ℕ → MassState L) (κ : ℝ) : Prop := ∀ k < n, ∀ i, StepNorm κ (M k) (M (k + 1)) i

/-- The weights `p` decrease at most by the factor `1 + κ` along the sequence. The other direction is
`StepPath.p_ratio`. -/
theorem ConvNorm.p_le (hP : StepPath A₀ n Ms η εw) (hN : ConvNorm n Ms κ) (hκ : 0 ≤ κ) {i : Torus3D L} :
    ∀ k ≤ n, i ∈ (Ms k).act → (((Ms k).site i).kind = .coupled → massP (Ms k) i = massP (Ms 0) i) ∧
      massP (Ms 0) i ≤ (1 + κ) * massP (Ms k) i := by
  intro k
  induction k with
  | zero =>
    intro _ hi
    exact ⟨fun _ => rfl, le_mul_of_one_le_left (hP.A_p 0 (Nat.zero_le _) i hi).2 (by linarith)⟩
  | succ k ih =>
    intro hk hi
    have hs := hP.site k hk i
    have hi' := hs.act hi
    obtain ⟨h1, h2⟩ := ih (by omega) hi'
    cases hs with
    | idle hc hm => rw [massP_congr (hP.t_eq k hk) hc hm, hc.1]; exact ⟨h1, h2⟩
    | gone h' => exact absurd h' (MassState.mem_act.1 hi)
    | slot hk' hm hA hp => rw [hp, hk']; exact ⟨h1, h2⟩
    | conv hc hk' hm hA hη hp0 hp =>
      have hne : ((Ms (k + 1)).site i).kind ≠ .coupled := by rw [hk']; exact fun h => by cases h
      refine ⟨fun h => absurd h hne, ?_⟩
      rw [← h1 hc]
      exact (hN k hk i hi hc hne).2

/-- The products of the conversion factors have modulus at most `1 + κ`. -/
lemma cum_norm_le (hP : StepPath A₀ n Ms η εw) (hN : ConvNorm n Ms κ) (hκ : 0 ≤ κ)
    (b : ℕ) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : ∀ j, b + j ≤ n →
      ‖(portPhase A₀ w q n Ms).cumFrom b j p‖ ≤ 1 + κ ∧
        ((portPhase A₀ w q n Ms).cumFrom b j p ≠ 1 → ((Ms (b + j)).site (portSiteOf p)).kind ≠ .coupled) := by
  have hC := hP.convData
  have hA : ∀ k ≤ n, ∀ i ∈ (Ms k).act, (Ms k).A i ≠ 0 := fun k hk i hi => (hP.A_p k hk i hi).1
  intro j
  induction j with
  | zero => intro _; simp [PhaseSeq.cumFrom, hκ]
  | succ j ih =>
    intro hj
    have hk : b + j < n := by omega
    obtain ⟨h1, h2⟩ := ih hk.le
    have e : (portPhase A₀ w q n Ms).cumFrom b (j + 1) p =
        portC A₀ (Ms (b + j)) (Ms (b + j + 1)) p * (portPhase A₀ w q n Ms).cumFrom b j p := rfl
    have hcase : portC A₀ (Ms (b + j)) (Ms (b + j + 1)) p = 1 ∨
        (((Ms (b + j)).site (portSiteOf p)).kind = .coupled ∧
          ((Ms (b + j + 1)).site (portSiteOf p)).kind ≠ .coupled ∧
            ‖portC A₀ (Ms (b + j)) (Ms (b + j + 1)) p‖ ≤ 1 + κ) := by
      unfold portC
      split_ifs with hc
      · have hbit : (Sum.inl ⟨portSiteOf p, hP.act_sub _ hk.le hc.2.1⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈
            portAlive A₀ (Ms (b + j + 1)) := by
          have h7 := mem_portAlive (A₀ := A₀) (M := Ms (b + j))
            (p := Sum.inl ⟨portSiteOf p, hP.act_sub _ hk.le hc.2.1⟩) |>.2 ⟨hc.2.1, hc.2.2⟩
          exact (Finset.ext_iff.1 hc.1 _).2 h7
        rcases hC.factor (b + j) hk hc.1 _ hc.2.1 hc.2.2 with h3 | h3
        · left; rw [h3, div_self (hA _ hk.le _ hc.2.1)]
        · right; exact ⟨h3.1, h3.2.1, (hN (b + j) hk _ (mem_portAlive.1 hbit).1 h3.1 h3.2.1).1⟩
      · left; rfl
    rw [e, ← add_assoc]
    rcases hcase with h3 | ⟨h3, h4, h5⟩
    · rw [h3, one_mul]
      exact ⟨h1, fun h => hC.stays (b + j) hk _ (h2 h)⟩
    · have h6 : (portPhase A₀ w q n Ms).cumFrom b j p = 1 := by
        by_contra hne; exact h2 hne h3
      rw [h6, mul_one]; exact ⟨h5, fun _ => h4⟩

/-- **The norm of the kernel at the end of a real sweep.** `x` bounds the records of the tiles. -/
theorem sweep_norm_of_mass {P : ScaleParams} {st_in st_sw : GlobalStageState L} (hw2 : P.w ≤ 1 / 2)
    (h : SweepEnds P st_in st_sw n Ms) (hP : StepPath st_in.activeSet n Ms η εw) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hN : ConvNorm n Ms κ) (hκ : 0 ≤ κ) (hκ1 : 3 * κ ≤ 1)
    {ρ ε_J r x : ℝ} (hsym : st_in.activeKᵀ = st_in.activeK) (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1)
    (hB : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_in.activeK)) ρ)
    (hr : Traces.OpNormLe st_in.activeK r) (hr1 : r ≤ 1) {N M_ov : ℕ} {bd : ℕ → ℕ}
    {Qa : ℕ → Finset ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet})}
    {F : ℕ → ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) →
      ({i // i ∈ st_in.activeSet} ⊕ {i // i ∈ st_in.activeSet}) → ℝ} {δ : ℝ}
    (hrec : (portPhase st_in.activeSet P.w P.q n Ms).PrefixRecords N bd Qa ε_J F δ) (hεJ : 0 ≤ ε_J)
    (hov : ∀ p, ((Finset.range N).filter fun a => p ∈ Qa a).card ≤ M_ov)
    (hsmall : η * (2 + η) * (2 * ρ + 1) + 2 * ((1 + η) ^ 2 * (M_ov * ε_J + δ)) / (1 - ρ) ^ 2 ≤ capGain P.w ρ)
    (hx : M_ov * ε_J + δ ≤ x) :
    Traces.OpNormLe st_sw.activeK (sweepTheta P.w ρ * r + 4 * (1 - ρ)⁻¹ ^ 2 * (30 * κ + 4 * x)) := by
  set Q := portPhase st_in.activeSet P.w P.q n Ms with hQ
  have hw := P.hw_pos
  have hq := P.hq0
  have hA : ∀ k ≤ n, ∀ i ∈ (Ms k).act, (Ms k).A i ≠ 0 := fun k hk i hi => (hP.A_p k hk i hi).1
  have hC := hP.convData
  have hm0 : ∀ i ∈ st_in.activeSet, (Ms 0).mass i = 1 := fun i hi => (h.path.start i hi).2
  have hL : Q.Laws := portPhase_laws P.w P.q h.path hA
  have h0 : Q.K 0 = Replay.dupMat P.w P.q st_in.activeK := portK_entry hw.le hq.le h.entry hm0 h.t_in
  let φ : {i // i ∈ st_sw.activeSet} → {i // i ∈ st_in.activeSet} := fun b => ⟨b.1, h.sub b.2⟩
  have hφ : Function.Injective φ := fun a b hab =>
    Subtype.ext (congrArg (fun x : {i // i ∈ st_in.activeSet} => x.1) hab)
  have hSn : Q.S Q.n = resImg φ := by
    ext p
    refine (portAlive_exit h.exit h.sub h.mass_out p).trans ?_
    unfold resImg
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
  have hcum : ∀ b j, b + j ≤ Q.n → ∀ p, ‖Q.cumFrom b j p - 1‖ ≤ η := fun b j hj p =>
    (cum_close hC hη hA b p j hj).1
  have hcumB : ∀ b j, b + j ≤ Q.n → ∀ p, ‖Q.cumFrom b j p‖ ≤ 1 + η := fun b j hj p => by
    have h1 := norm_add_le (Q.cumFrom b j p - 1) 1
    rw [sub_add_cancel, norm_one] at h1; linarith [hcum b j hj p]
  have hBdup : Ball (Q.K 0) ρ := by
    rw [h0]; exact dupMat_shifted_cap hw.le hq.le P.hwq hρ.le _ hB
  have hx0 : 0 ≤ M_ov * ε_J + δ := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hεJ) hrec.far.nn
  have hsm : η * (2 + η) * (2 * ρ + 1) / 2 + (1 + η) ^ 2 * (M_ov * ε_J + δ) / 2 ≤ (1 - ρ) / 2 := by
    set ε := (1 + η) ^ 2 * (M_ov * ε_J + δ) with hε
    have hε0 : 0 ≤ ε := mul_nonneg (sq_nonneg _) hx0
    have hle := capGain_le (ρ := ρ) hw hw2 hρ1
    have h2 : 2 * ε ≤ 2 * ε / (1 - ρ) ^ 2 := by
      rw [le_div_iff₀ (by have : 0 < 1 - ρ := by linarith
                          positivity)]
      have : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have : 0 ≤ η * (2 + η) * (2 * ρ + 1) := by positivity
    linarith
  have hpiv : ∀ k < Q.n, IsUnit (1 - pivotBlock (Q.S k \ Q.S (k + 1)) (Q.K k)).det := by
    refine PhaseSeq.pivots_of_prefix (ρ₁ := (1 + ρ) / 2) hL hρ hBdup
      (fun k _ => portK_supp P.w P.q) hrec hεJ hη (by linarith : (0 : ℝ) ≤ 1 + η)
      (fun k hk p => hcum 0 k (by rw [zero_add]; exact hk) p) hcumB hov ?_ (by linarith)
    linarith
  have hmain := sweep_kernel_norm hφ hw hw2 P.hwq Q hL hsym hρ hρ1 hB hr hr1 h0 hSn
    (hSn ▸ portK_supp P.w P.q) hpiv (fun i => cum_ports 0 Q.n i) hη
    (fun i => hcum 0 Q.n (by rw [zero_add]) _) hκ hκ1
    (fun i => (cum_norm_le hP hN hκ 0 _ Q.n (le_of_eq (zero_add _))).1) hrec.full hεJ
    (by linarith : (0 : ℝ) ≤ 1 + η) (fun k hk p => hcumB k (Q.n - k) (by omega) p) hov hsm
  have hfin : (Q.K Q.n).submatrix (fun b => Sum.inr (φ b)) (fun b => Sum.inr (φ b)) = st_sw.activeK := by
    ext i j; exact portK_exit hq.le h.exit h.sub h.mass_out h.t_sw i j
  rw [hfin] at hmain
  refine Traces.opNormLe_mono hmain (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (by positivity)))
  have h3 : (1 + η) ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hη1) 2).trans (by norm_num)
  exact mul_le_mul h3 hx hx0 (by norm_num)

/-- **Schur's test with a weight**, for a symmetric kernel. -/
lemma opNormLe_of_weight {S : Type*} [Fintype S] (K : Matrix S S ℂ) (p : S → ℝ) (hp : ∀ i, 0 < p i) {c : ℝ} (hc : 0 ≤ c)
    (hsym : ∀ i j, ‖K i j‖ = ‖K j i‖) (hrow : ∀ i, ∑ j, ‖K i j‖ * p j ≤ c * p i) : Traces.OpNormLe K c := by
  rw [Traces.opNormLe_iff_sq _ hc]
  intro v
  unfold Traces.vecNormSq
  have h1 : ∀ i, ‖(K *ᵥ v) i‖ ^ 2 ≤ c * p i * ∑ j, ‖K i j‖ * (‖v j‖ ^ 2 / p j) := fun i => by
    have e1 : ‖(K *ᵥ v) i‖ ≤ ∑ j, ‖K i j‖ * ‖v j‖ := by
      simp only [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
    have e2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun j => ‖K i j‖ * ‖v j‖)
      (f := fun j => ‖K i j‖ * p j) (g := fun j => ‖K i j‖ * (‖v j‖ ^ 2 / p j))
      (fun j _ => mul_nonneg (norm_nonneg _) (hp j).le)
      (fun j _ => mul_nonneg (norm_nonneg _) (div_nonneg (sq_nonneg _) (hp j).le))
      (fun j _ => le_of_eq (by have := (hp j).ne'; field_simp))
    refine (pow_le_pow_left₀ (norm_nonneg _) e1 2).trans (e2.trans ?_)
    exact mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (div_nonneg (sq_nonneg _) (hp j).le))
  calc ∑ i, ‖(K *ᵥ v) i‖ ^ 2 ≤ ∑ i, ∑ j, c * p i * (‖K i j‖ * (‖v j‖ ^ 2 / p j)) :=
        Finset.sum_le_sum fun i _ => (h1 i).trans (le_of_eq (Finset.mul_sum _ _ _))
    _ = ∑ j, c * (‖v j‖ ^ 2 / p j) * ∑ i, ‖K j i‖ * p i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
    _ ≤ ∑ j, c * (‖v j‖ ^ 2 / p j) * (c * p j) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hrow j) (mul_nonneg hc (div_nonneg (sq_nonneg _) (hp j).le))
    _ = c ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by have := (hp j).ne'; field_simp

/-- **At an exactly reset state the kernel has norm at most `1`.** -/
theorem activeK_norm_le_one (hL : 3 ≤ L) (st : GlobalStageState L) (hinv : st.fullRes * st.fullOp = 1)
    (ht : 0 ≤ st.t) (hA : ∀ i ∈ st.activeSet, st.siteA i ≠ 0) (hreset : ∀ i ∈ st.activeSet, st.siteU i = 0)
    (hp : ∀ i ∈ st.activeSet, 0 < st.siteP i) : Traces.OpNormLe st.activeK 1 := by
  have hU : IsUnit st.fullOp.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one_right _ hinv)
  refine opNormLe_of_weight st.activeK (fun i => st.siteP i.1) (fun i => hp i.1 i.2) zero_le_one
    (fun i j => GapAJoin.activeF_symm hL st hinv i j) fun i => ?_
  have h1 := portMass_eq_sq hL st hU ht hA hreset i
  have h2 := hp i.1 i.2
  rw [one_mul]
  refine le_of_eq (mul_left_cancel₀ h2.ne' ?_)
  change st.siteP i.1 * ∑ j, st.activeF i j * st.siteP j.1 = _
  rw [h1]; ring

end Run

end

end Anderson3D.GapALegalForm
