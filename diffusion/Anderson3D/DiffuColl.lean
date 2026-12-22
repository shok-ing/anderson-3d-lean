import Anderson3D.DiffuLocKer
import Anderson3D.DiffuHom

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: collapse of the measurement kernel onto one mode

`Loc.eta`: the squared lengths `η` of the measurement rows in the imaginary part of the final Green matrix are local.
`collapse`: the final measurement kernel applied to `ψ b`, with local `b`, is `ψ η ⟨η b⟩ / (μ + k·A k)` up to an error
that vanishes in first mean.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open scoped BigOperators ComplexConjugate Matrix ENNReal

noncomputable section

section

variable {L : ℕ} [NeZero L] {k : ℕ}

lemma nrm_slice (f : Torus3D L × Fin k → ℂ) (m : Fin k) : nrm L (fun i => f (i, m)) ≤ nrm L f := by
  rw [nrm, nrm]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun m => ‖f (i, m)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ m)

lemma nrm_phase {ψ : Torus3D L → ℂ} (hψ : ∀ x, ‖ψ x‖ = 1) (f : Torus3D L × Fin k → ℂ) : nrm L (fun l => ψ l.1 * f l) = nrm L f := by
  rw [nrm, nrm]; congr 2
  exact Finset.sum_congr rfl fun l _ => by rw [norm_mul, hψ, one_mul]

/-- The algebra of the collapse for one sample. -/
theorem coll_det {Cm : Matrix (Torus3D L × Fin k) (Torus3D L × Fin k) ℂ} {Bs : Matrix (Torus3D L) (Torus3D L × Fin k) ℂ} {F : Matrix (Torus3D L) (Torus3D L) ℂ}
    {p β ψ : Torus3D L → ℂ} {f η : Torus3D L × Fin k → ℂ} {K B Kη : ℝ} (a ν S : ℂ) (hBs : OpB L Bsᵀ K) (hF : OpB L F 2) (hψ : ∀ x, ‖ψ x‖ = 1)
    (hη : nrm L η ≤ Kη) (hν : ‖ν - S‖ ≤ B * nrm L (Bsᵀ *ᵥ p - η)) (hB : 0 ≤ B) :
    nrm L (fun l => (Cm *ᵥ f) l - a * S * (ψ l.1 * η l)) ≤
      nrm L (Cm *ᵥ f - Bsᵀ *ᵥ (F *ᵥ (Bs *ᵥ f))) + K * (2 * nrm L (Bs *ᵥ f - fun x => ψ x * β x)) +
        K * nrm L (F *ᵥ (fun x => ψ x * β x) - fun x => a * ν * (ψ x * p x)) +
        ‖a * ν‖ * nrm L (Bsᵀ *ᵥ (fun x => ψ x * p x) - fun l => ψ l.1 * (Bsᵀ *ᵥ p) l) +
        (‖a * ν‖ + ‖a‖ * B * Kη) * nrm L (Bsᵀ *ᵥ p - η) := by
  have e : (fun l => (Cm *ᵥ f) l - a * S * (ψ l.1 * η l)) = (((((Cm *ᵥ f - Bsᵀ *ᵥ (F *ᵥ (Bs *ᵥ f))) + Bsᵀ *ᵥ (F *ᵥ (Bs *ᵥ f - fun x => ψ x * β x))) +
      Bsᵀ *ᵥ (F *ᵥ (fun x => ψ x * β x) - fun x => a * ν * (ψ x * p x))) + (a * ν) • (Bsᵀ *ᵥ (fun x => ψ x * p x) - fun l => ψ l.1 * (Bsᵀ *ᵥ p) l)) +
      (a * ν) • fun l => ψ l.1 * (Bsᵀ *ᵥ p - η) l) + (a * (ν - S)) • fun l => ψ l.1 * η l := by
    have e1 : (fun x => a * ν * (ψ x * p x)) = (a * ν) • fun x => ψ x * p x := rfl
    rw [e1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul]
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  have b1 := (hBs.2 (F *ᵥ (Bs *ᵥ f - fun x => ψ x * β x))).trans (mul_le_mul_of_nonneg_left (hF.2 _) hBs.1)
  have b2 := hBs.2 (F *ᵥ (fun x => ψ x * β x) - fun x => a * ν * (ψ x * p x))
  have b3 : nrm L ((a * (ν - S)) • fun l => ψ l.1 * η l) ≤ ‖a‖ * B * Kη * nrm L (Bsᵀ *ᵥ p - η) := by
    rw [nrm_smul, nrm_phase hψ, norm_mul]
    calc _ ≤ ‖a‖ * (B * nrm L (Bsᵀ *ᵥ p - η)) * Kη := mul_le_mul (mul_le_mul_of_nonneg_left hν (norm_nonneg _)) hη (nrm_nonneg _)
          (mul_nonneg (norm_nonneg _) (mul_nonneg hB (nrm_nonneg _)))
      _ = _ := by ring
  refine (nrm_add _ _).trans ((add_le_add ((nrm_add _ _).trans (add_le_add ((nrm_add _ _).trans (add_le_add ((nrm_add _ _).trans (add_le_add ((nrm_add _ _).trans
    (add_le_add le_rfl b1)) b2)) (nrm_smul _ _).le)) (nrm_smul _ _).le)) b3).trans ?_)
  rw [nrm_phase hψ]
  exact le_of_eq (by ring)

end

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ} {k : ℕ} (sh : Fin k → Shape)

/-- Weight of the row of shape `m`: its squared length in the imaginary part of the final Green matrix (`eta_eq`). -/
def eta (R : RunData σ u v) (sh : Fin k → Shape) (m : Fin k) (n : ℕ) (ω : R.Ω) (E : ℝ) (i : Torus3D (R.L n)) : ℂ :=
  ((toC ((R.fin n ω E).B sh (R.T n)))ᵀ *ᵥ fun x => ((R.fin n ω E).p x : ℂ)) (i, m)

/-- `∑ₓ B_s(x, (i, m)) p(x)` with the final `p`. -/
def etaS (R : RunData σ u v) (sh : Fin k → Shape) (s : ℕ) (m : Fin k) (n : ℕ) (ω : R.Ω) (E : ℝ) (i : Torus3D (R.L n)) : ℂ :=
  ((toC ((R.st n s ω E).B sh (R.t n s)))ᵀ *ᵥ fun x => ((R.fin n ω E).p x : ℂ)) (i, m)

lemma etaS_loc (h : R.Ctx c C θ e δ) (s : ℕ) (m : Fin k) : R.Loc (R.etaS sh s m) := (locKer_Bt sh h s m).app h.pr h.bs (Loc.p h)

lemma eta_le (h : R.Ctx c C θ e δ) (m : Fin k) {n : ℕ} {z : R.Ω × ℝ} (hz : z ∈ R.S n) (i : Torus3D (R.L n)) : ‖R.eta sh m n z.1 z.2 i‖ ≤ KK c C k * (C / c) :=
  ((h.krec hz).supB sh).2.apply (div_pos h.C0 h.c0).le (fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h.pf hz x).1]; exact (h.pf hz x).2) (i, m)

/-- Error of the freezing. -/
def fz (R : RunData σ u v) (e : ℕ → ℝ) (ε : ℕ → ℕ → R.Ω × ℝ → ℝ) (s n : ℕ) (ω : R.Ω) (E : ℝ) : ℝ := (R.T n / R.t n s + e (R.M n)) + R.ce ε s n ω E

lemma fz_van (h : R.Ctx c C θ e δ) {C₀ : ℝ} (h0 : 0 ≤ C₀) {ε : ℕ → ℕ → R.Ω × ℝ → ℝ} (hε : ∀ n, R.Maj e C₀ (ε n)) : R.Van (R.fz e ε) :=
  (Van.of_det h.bs (a := fun s n => R.T n / R.t n s + e (R.M n)) fun s => by simpa using (ratio_lim h.bs s).add (eM_lim h)).add (ce_van h h0 hε)

lemma KC_nn (h : R.Ctx c C θ e δ) : 0 ≤ KC c C k (Ych e) := by
  have := h.c0; have := h.C0
  have : 0 ≤ KK c C k := by unfold KK G2; positivity
  unfold KC; positivity

/-- All chain estimates of a run, with one error. -/
theorem exists_fz (h : R.Ctx c C θ e δ) (hr : R.Rows e) : ∃ ε : ℕ → ℕ → R.Ω × ℝ → ℝ, R.Van (R.fz e ε) ∧ ∀ n, ∀ z ∈ R.S n, ∀ s, s ≤ R.M n → 0 ≤ R.fz e ε s n z.1 z.2 ∧
    SemiLe (R.L n) (toC ((R.fin n z.1 z.2).C sh (R.T n)) - (toC ((R.st n s z.1 z.2).B sh (R.t n s)))ᵀ * (toC ((R.fin n z.1 z.2).F (R.T n)) * toC ((R.st n s z.1 z.2).B sh (R.t n s))))
      (8 * (1 + k) * KC c C k (Ych e) * R.fz e ε s n z.1 z.2) ∧
    nrm (R.L n) ((toC ((R.st n s z.1 z.2).B sh (R.t n s)))ᵀ *ᵥ (fun x => ((R.fin n z.1 z.2).p x : ℂ)) - fun l => R.eta sh l.2 n z.1 z.2 l.1) ≤ KC c C k (Ych e) * R.fz e ε s n z.1 z.2 := by
  obtain ⟨C₀, h0, hε⟩ := exists_chain h hr sh
  choose ε h1 h2 using hε
  refine ⟨ε, fz_van h h0 h1, fun n z hz s hs => ?_⟩
  have hK := KC_nn (k := k) h
  have hch := h2 n z hz s hs
  have a1 : 0 ≤ R.ce ε s n z.1 z.2 := Finset.sum_nonneg fun j _ => (h1 n j).2.1 z
  have a2 : 0 ≤ R.T n / R.t n s := div_nonneg (h.bs.t_pos n _).le (h.bs.t_pos n _).le
  have a3 := h.e0 (R.M n)
  have a4 : 0 ≤ R.fz e ε s n z.1 z.2 := by unfold fz; positivity
  refine ⟨a4, semiLe_iff.2 ⟨by positivity, fun f hf => ?_⟩, ?_⟩
  · have := hch.C_frozen hf
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    change R.T n / R.t n s + R.ce ε s n z.1 z.2 ≤ _
    unfold fz; linarith
  · have := hch.eta_frozen
    rw [← nrm_neg, neg_sub]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hK)
    change e (R.M n) + R.ce ε s n z.1 z.2 ≤ _
    unfold fz; linarith

/-- **The weights are local.** -/
theorem Loc.eta (h : R.Ctx c C θ e δ) (hr : R.Rows e) (m : Fin k) : R.Loc (R.eta sh m) := by
  obtain ⟨ε, h1, h2⟩ := exists_fz sh h hr
  have hK : 0 ≤ KK c C k * (C / c) := by have := h.c0; have := h.C0; unfold KK G2; positivity
  refine Loc.of_van hK (Eventually.of_forall fun n z hz i => eta_le sh h m hz i) (Eventually.of_forall fun s => etaS_loc sh h s m) ?_
  refine (h1.smul (KC_nn (k := k) h)).mono (Eventually.of_forall fun s => ?_)
  filter_upwards [h.bs.M_lim.eventually_ge_atTop s] with n hs z hz
  refine le_trans ?_ (h2 n z hz s hs).2.2
  rw [← nrm_neg]
  refine le_trans (le_of_eq ?_) (nrm_slice _ m)
  congr 1; funext i
  simp only [Pi.neg_apply, Pi.sub_apply, etaS, neg_sub]

/-- Mass and homogenized matrix of a run, with their defining property. -/
structure Hom (R : RunData σ u v) (c C θ : ℝ) (μ : ℝ → ℝ) (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  μ_meas : Measurable μ
  A_meas : ∀ i j, Measurable fun E => A E i j
  A_symm : ∀ E i j, A E i j = A E j i
  μ_mem : ∀ E, m0 c C ≤ μ E ∧ μ E ≤ max (m0 c C) ((C / c) ^ 2)
  A_nn : ∀ E k, 0 ≤ qf (A E) k ∧ c * θ * qf (A E) k ≤ ∑ j, k j ^ 2
  A_pos : ∀ᵐ E ∂(volume.restrict (Ioo u v)), ∀ k : Fin 3 → ℝ, ∑ j, k j ^ 2 ≤ 8 * θ * C * qf (A E) k
  mass : R.Neg0 fun n ω E => |R.Mn n ω E - μ E|
  resp : ∀ (k : Fin 3 → ℝ) (ψ : ∀ n, Torus3D (R.L n) → ℂ) (ep : ℕ → Site3D → ℂ), R.PhaseT k ψ ep →
    ∀ β : ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ, R.Loc β → R.Neg0 fun n ω E => nrm (R.L n) fun x =>
      rapp ((R.fin n ω E).F (R.T n)) (fun y => ψ n y * β n ω E y) x -
        (((μ E + qf (A E) k)⁻¹ : ℝ) * cavg (R.L n) fun y => ((R.fin n ω E).p y : ℂ) * β n ω E y) * (ψ n x * (R.fin n ω E).p x)

theorem exists_hom (h : R.Ctx c C θ e δ) : ∃ μ A, R.Hom c C θ μ A := by
  obtain ⟨μ, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ := homogenization h
  exact ⟨μ, A, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Amplitude of the response at rescaled frequency `q`. -/
def amp (μ : ℝ → ℝ) (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) (E : ℝ) : ℝ := (μ E + qf (A E) q)⁻¹

lemma amp_mem (h : R.Ctx c C θ e δ) {μ : ℝ → ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (H : R.Hom c C θ μ A) (q : Fin 3 → ℝ) (E : ℝ) :
    0 < amp μ A q E ∧ amp μ A q E ≤ (m0 c C)⁻¹ := by
  have h1 : m0 c C ≤ μ E + qf (A E) q := by linarith [(H.μ_mem E).1, (H.A_nn E q).1]
  exact ⟨inv_pos.2 (h.m0_pos.trans_le h1), inv_anti₀ h.m0_pos h1⟩

lemma Neg0.of_unif (hB : R.Basic) {f : ℕ → R.Ω → ℝ → ℝ} (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ R.S n, f n z.1 z.2 ≤ ε) : R.Neg0 f := fun ε hε => by
  have hℓ := R.ℓ_nonneg
  filter_upwards [h (ε / (R.ℓ + 1)) (by positivity)] with n hn
  refine (MeanLe.const hB n (show 0 ≤ ε / (R.ℓ + 1) by positivity)).mono hn ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

variable {q : Fin 3 → ℝ} {ψ : ∀ n, Torus3D (R.L n) → ℂ} {ep : ℕ → Site3D → ℂ}

/-- The frozen kernel commutes with the plane wave. -/
lemma phase_B (h : R.Ctx c C θ e δ) (hψ : R.PhaseT q ψ ep) (s : ℕ) {b : Fin k → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ m x, ‖b m n z.1 z.2 x‖ ≤ B) :
    R.Neg0 fun n ω E => nrm (R.L n) (toC ((R.st n s ω E).B sh (R.t n s)) *ᵥ (fun l => ψ n l.1 * b l.2 n ω E l.1) -
      fun x => ψ n x * ∑ m, ∑ i, R.Bk sh s m n ω E x i * b m n ω E i) := by
  refine Neg0.of_unif h.bs fun η hη => ?_
  have h3 : ∀ᶠ n in atTop, ∀ m, ∀ z ∈ R.S n, ∀ x, ∑ y, ‖R.Bk sh s m n z.1 z.2 x y‖ * ‖ψ n y - ψ n x‖ ≤ η / ((k + 1) * (B + 1)) :=
    eventually_all.2 fun m => (locKer_B sh h s m).phase h.bs hψ (by positivity)
  filter_upwards [h3, hB] with n h3 hB z hz
  refine nrm_torus_le hη.le fun x => ?_
  have e1 : (toC ((R.st n s z.1 z.2).B sh (R.t n s)) *ᵥ (fun l => ψ n l.1 * b l.2 n z.1 z.2 l.1) - fun x => ψ n x * ∑ m, ∑ i, R.Bk sh s m n z.1 z.2 x i * b m n z.1 z.2 i) x =
      ∑ m, ∑ i, R.Bk sh s m n z.1 z.2 x i * (ψ n i - ψ n x) * b m n z.1 z.2 i := by
    rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
    dsimp only
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change R.Bk sh s m n z.1 z.2 x i * _ - _ = _
    ring
  rw [e1]
  have h4 : ∀ m, ‖∑ i, R.Bk sh s m n z.1 z.2 x i * (ψ n i - ψ n x) * b m n z.1 z.2 i‖ ≤ η / ((k + 1) * (B + 1)) * B := fun m => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (h3 m z hz x) hB0)))
    rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hB z hz m i) (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => h4 m).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hη.le hk, mul_nonneg hη.le hB0, mul_nonneg (mul_nonneg hη.le hk) hB0]

/-- The transposed frozen kernel commutes with the plane wave. -/
lemma phase_Bt (h : R.Ctx c C θ e δ) (hψ : R.PhaseT q ψ ep) (s : ℕ) :
    R.Neg0 fun n ω E => nrm (R.L n) ((toC ((R.st n s ω E).B sh (R.t n s)))ᵀ *ᵥ (fun x => ψ n x * ((R.fin n ω E).p x : ℂ)) -
      fun l => ψ n l.1 * ((toC ((R.st n s ω E).B sh (R.t n s)))ᵀ *ᵥ fun x => ((R.fin n ω E).p x : ℂ)) l) := by
  have hP : 0 ≤ C / c := (div_pos h.C0 h.c0).le
  have hp : ∀ {n : ℕ} {z : R.Ω × ℝ}, z ∈ R.S n → ∀ x, ‖((R.fin n z.1 z.2).p x : ℂ)‖ ≤ C / c := fun hz x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h.pf hz x).1]; exact (h.pf hz x).2
  refine Neg0.of_unif h.bs fun η hη => ?_
  have h3 : ∀ᶠ n in atTop, ∀ m, ∀ z ∈ R.S n, ∀ x, ∑ y, ‖R.Bt sh s m n z.1 z.2 x y‖ * ‖ψ n y - ψ n x‖ ≤ η / ((k + 1) * (C / c + 1)) :=
    eventually_all.2 fun m => (locKer_Bt sh h s m).phase h.bs hψ (by positivity)
  filter_upwards [h3] with n h3 z hz
  have h5 : ∀ l : Torus3D (R.L n) × Fin k, ‖((toC ((R.st n s z.1 z.2).B sh (R.t n s)))ᵀ *ᵥ (fun x => ψ n x * ((R.fin n z.1 z.2).p x : ℂ)) -
      fun l => ψ n l.1 * ((toC ((R.st n s z.1 z.2).B sh (R.t n s)))ᵀ *ᵥ fun x => ((R.fin n z.1 z.2).p x : ℂ)) l) l‖ ≤ η / ((k + 1) * (C / c + 1)) * (C / c) := fun l => by
    have e1 : ((toC ((R.st n s z.1 z.2).B sh (R.t n s)))ᵀ *ᵥ (fun x => ψ n x * ((R.fin n z.1 z.2).p x : ℂ)) -
        fun l => ψ n l.1 * ((toC ((R.st n s z.1 z.2).B sh (R.t n s)))ᵀ *ᵥ fun x => ((R.fin n z.1 z.2).p x : ℂ)) l) l =
        ∑ x, R.Bt sh s l.2 n z.1 z.2 l.1 x * (ψ n x - ψ n l.1) * ((R.fin n z.1 z.2).p x : ℂ) := by
      rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      change R.Bt sh s l.2 n z.1 z.2 l.1 x * _ - _ * (R.Bt sh s l.2 n z.1 z.2 l.1 x * _) = _
      ring
    rw [e1]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (h3 l.2 z hz l.1) hP)))
    rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hp hz i) (by positivity)
  refine (nrm_label_le (by positivity) h5).trans ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hη.le hk, mul_nonneg hη.le hP, mul_nonneg (mul_nonneg hη.le hk) hP]

lemma slice_eta (s : ℕ) (m : Fin k) (n : ℕ) (z : R.Ω × ℝ) : nrm (R.L n) (fun i => R.etaS sh s m n z.1 z.2 i - R.eta sh m n z.1 z.2 i) ≤
    nrm (R.L n) ((toC ((R.st n s z.1 z.2).B sh (R.t n s)))ᵀ *ᵥ (fun x => ((R.fin n z.1 z.2).p x : ℂ)) - fun l => R.eta sh l.2 n z.1 z.2 l.1) := by
  refine le_trans (le_of_eq ?_) (nrm_slice _ m)
  congr 1

/-- `∑_m ⟨η_m b_m⟩`. -/
def Sb (R : RunData σ u v) (sh : Fin k → Shape) (b : Fin k → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ) (n : ℕ) (ω : R.Ω) (E : ℝ) : ℂ :=
  ∑ m, cavg (R.L n) fun i => R.eta sh m n ω E i * b m n ω E i

set_option maxHeartbeats 1000000 in
/-- **Collapse of the measurement kernel.** -/
theorem collapse (h : R.Ctx c C θ e δ) (hr : R.Rows e) {μ : ℝ → ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (H : R.Hom c C θ μ A) (hψ : R.PhaseT q ψ ep)
    {b : Fin k → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ} (hb : ∀ m, R.Loc (b m)) :
    R.Neg0 fun n ω E => nrm (R.L n) fun l : Torus3D (R.L n) × Fin k =>
      (toC ((R.fin n ω E).C sh (R.T n)) *ᵥ fun l' => ψ n l'.1 * b l'.2 n ω E l'.1) l -
        (amp μ A q E : ℂ) * R.Sb sh b n ω E * (ψ n l.1 * R.eta sh l.2 n ω E l.1) := by
  obtain ⟨ε, h1, h2⟩ := exists_fz sh h hr
  have hP : 0 ≤ C / c := (div_pos h.C0 h.c0).le
  have hKC := KC_nn (k := k) h
  have hKK : 0 ≤ KK c C k := by have := h.c0; have := h.C0; unfold KK G2; positivity
  have hm := h.m0_pos
  have hb' := hb
  choose Bb hBb0 hBb _ using hb'
  set B : ℝ := ∑ m, Bb m with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ => hBb0 m
  have hB : ∀ᶠ n in atTop, ∀ z ∈ R.S n, ∀ m x, ‖b m n z.1 z.2 x‖ ≤ B := by
    filter_upwards [eventually_all.2 hBb] with n hn z hz m x
    exact (hn m z hz x).trans (Finset.single_le_sum (fun m _ => hBb0 m) (Finset.mem_univ m))
  -- the profile after one application of the frozen kernel
  set β : ℕ → ∀ n, R.Ω → ℝ → Torus3D (R.L n) → ℂ := fun s n ω E x => ∑ m, ∑ i, R.Bk sh s m n ω E x i * b m n ω E i with hβ
  have hβL : ∀ s, R.Loc (β s) := fun s => Loc.sum h.bs Finset.univ fun m _ => (locKer_B sh h s m).app h.pr h.bs (hb m)
  set ν : ℕ → ∀ n, R.Ω → ℝ → ℂ := fun s n ω E => cavg (R.L n) fun y => ((R.fin n ω E).p y : ℂ) * β s n ω E y with hν
  have hp : ∀ {n : ℕ} {z : R.Ω × ℝ}, z ∈ R.S n → ∀ x, ‖((R.fin n z.1 z.2).p x : ℂ)‖ ≤ C / c := fun hz x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h.pf hz x).1]; exact (h.pf hz x).2
  have E2 := fun s => phase_B sh h hψ s hB0 hB
  have E4 := fun s => phase_Bt sh h hψ s
  have E3 := fun s => H.resp q ψ ep hψ (β s) (hβL s)
  -- constants
  set Kν : ℝ := (m0 c C)⁻¹ * (C / c * (k * (KK c C k * B))) with hKν
  have hKν0 : 0 ≤ Kν := by positivity
  set Kη : ℝ := (1 + k) * (KK c C k * (C / c)) with hKη
  have hKη0 : 0 ≤ Kη := by positivity
  set K6 : ℝ := Kν + (m0 c C)⁻¹ * (k * B) * Kη with hK6
  have hK60 : 0 ≤ K6 := by positivity
  have V := (((((h1.smul (show 0 ≤ 8 * (1 + k) * KC c C k (Ych e) * B by positivity)).add ((Van.of_neg0 E2).smul (show 0 ≤ KK c C k * 2 by positivity))).add
    ((Van.of_neg0 E3).smul hKK)).add ((Van.of_neg0 E4).smul hKν0)).add (h1.smul (show 0 ≤ K6 * KC c C k (Ych e) by positivity)))
  refine V.neg0 (Eventually.of_forall fun s => ?_)
  filter_upwards [h.bs.M_lim.eventually_ge_atTop s, hB] with n hs hB z hz
  obtain ⟨f0, f1, f2⟩ := h2 n z hz s hs
  have hk0 := h.krecs hs hz
  have hF2 : OpB (R.L n) (toC ((R.fin n z.1 z.2).F (R.T n))) 2 := (h.krec hz).opF.mono (by have := h.e4 (R.M n); linarith)
  have hη : nrm (R.L n) (fun l : Torus3D (R.L n) × Fin k => R.eta sh l.2 n z.1 z.2 l.1) ≤ Kη := nrm_label_le (by positivity) fun l => eta_le sh h l.2 hz l.1
  have hSb : ν s n z.1 z.2 = ∑ m, cavg (R.L n) fun i => R.etaS sh s m n z.1 z.2 i * b m n z.1 z.2 i := by
    rw [hν]; dsimp only
    simp only [cavg]
    rw [← Finset.mul_sum]; congr 1
    simp only [hβ, etaS, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    change _ * (R.Bk sh s m n z.1 z.2 x i * _) = R.Bk sh s m n z.1 z.2 x i * _ * _
    ring
  have hd := nrm_nonneg (L := R.L n) ((toC ((R.st n s z.1 z.2).B sh (R.t n s)))ᵀ *ᵥ (fun x => ((R.fin n z.1 z.2).p x : ℂ)) - fun l => R.eta sh l.2 n z.1 z.2 l.1)
  have hνS : ‖ν s n z.1 z.2 - R.Sb sh b n z.1 z.2‖ ≤ k * B *
      nrm (R.L n) ((toC ((R.st n s z.1 z.2).B sh (R.t n s)))ᵀ *ᵥ (fun x => ((R.fin n z.1 z.2).p x : ℂ)) - fun l => R.eta sh l.2 n z.1 z.2 l.1) := by
    rw [hSb, Sb, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B * _) fun m _ => ?_).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])))
    rw [← cavg_sub]
    have e1 : (fun i => R.etaS sh s m n z.1 z.2 i * b m n z.1 z.2 i - R.eta sh m n z.1 z.2 i * b m n z.1 z.2 i) =
        fun i => b m n z.1 z.2 i * (R.etaS sh s m n z.1 z.2 i - R.eta sh m n z.1 z.2 i) := by funext i; ring
    rw [e1]
    refine (norm_cavg_le_nrm hB0 fun i => hB z hz m i).trans ?_
    exact mul_le_mul_of_nonneg_left (slice_eta sh s m n z) hB0
  obtain ⟨a0, a1⟩ := amp_mem h H q z.2
  have ha : ‖(amp μ A q z.2 : ℂ)‖ ≤ (m0 c C)⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg a0.le]; exact a1
  have hβb : ∀ x, ‖β s n z.1 z.2 x‖ ≤ k * (KK c C k * B) := fun x => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => KK c C k * B) fun m _ => ?_).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (B_sup sh h hs m hz x).1 hB0)))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB z hz m i) (norm_nonneg _)
  have hνb : ‖ν s n z.1 z.2‖ ≤ C / c * (k * (KK c C k * B)) :=
    (norm_cavg_le_nrm hP (hp hz)).trans (mul_le_mul_of_nonneg_left (nrm_torus_le (by positivity) hβb) hP)
  have haν : ‖(amp μ A q z.2 : ℂ) * ν s n z.1 z.2‖ ≤ Kν := by
    rw [norm_mul]; exact mul_le_mul ha hνb (norm_nonneg _) (by positivity)
  have key := coll_det (Cm := toC ((R.fin n z.1 z.2).C sh (R.T n))) (Bs := toC ((R.st n s z.1 z.2).B sh (R.t n s))) (F := toC ((R.fin n z.1 z.2).F (R.T n)))
    (p := fun x => ((R.fin n z.1 z.2).p x : ℂ)) (β := β s n z.1 z.2) (ψ := ψ n) (f := fun l => ψ n l.1 * b l.2 n z.1 z.2 l.1) (η := fun l => R.eta sh l.2 n z.1 z.2 l.1)
    (B := k * B) (amp μ A q z.2 : ℂ) (ν s n z.1 z.2) (R.Sb sh b n z.1 z.2) (hk0.opBs sh).2 hF2 (hψ.norm_one n) hη hνS (by positivity)
  refine key.trans (add_le_add (add_le_add (add_le_add (add_le_add ?_ (le_of_eq ?_)) (le_of_eq rfl)) (mul_le_mul_of_nonneg_right haν (nrm_nonneg _))) ?_)
  · have := f1.apply hB0 (f := fun l => ψ n l.1 * b l.2 n z.1 z.2 l.1) fun l => by rw [norm_mul, hψ.norm_one, one_mul]; exact hB z hz _ _
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
    refine this.trans (le_of_eq ?_)
    generalize R.fz e ε s n z.1 z.2 = fzz
    generalize KC c C k (Ych e) = kcc
    ring
  · ring
  · refine (mul_le_mul ?_ f2 hd hK60).trans (le_of_eq (mul_assoc _ _ _).symm)
    exact add_le_add haν (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (show 0 ≤ (k : ℝ) * B by positivity)) hKη0)

end RunData

end

end Anderson3D.Diffu
