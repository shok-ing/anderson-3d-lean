import Anderson3D.MsdKern

/-!
# The second-order term of one slot

Moment proof, steps 8 and 9. `J = A + Rr` is the jump at the pivot `x` with outcome `u`; `A` is the main
linear term with coefficient `c`, zero on lost indices; `Rr` is bounded by finitely many pieces. `Z` is the middle factor;
it may depend on `x` and `u`. **`second_order`** bounds the mean over the outcomes of the sum over the pivots and the cuts
of `f J Z J g`. The main pair `A, A` gains the multiplier bound `β` through a signed sum, every other pair gains the second
moment of a small coefficient. No average with a sign of the coefficients is used.
-/

namespace Anderson3D.Msd

open Finset Anderson3D.AugSweep
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {h : Matrix V V ℂ} {a R W O : ℝ}

/-- The main linear term, zero on the lost indices. -/
def mainA (h : Matrix V V ℂ) (c : ℂ) (Lo : Finset V) (x : V) : Matrix V V ℝ := fun i l =>
  if i ∈ Lo ∨ l ∈ Lo then 0 else -2 * (c * (h i x * h l x * star (h i l))).re

/-- The absolute value of the main linear term, without its coefficient. -/
def absA (h : Matrix V V ℂ) (x : V) : Matrix V V ℝ := fun i l => ‖h i x‖ * ‖h l x‖ * ‖h i l‖

lemma absA_piece (hK : Ker h a R W O) : Piece h (absA h) (Equiv.refl V) (Equiv.refl V) (Equiv.refl V) (Equiv.refl V) :=
  piece_lin hK (Equiv.refl V) (Equiv.refl V)

lemma mainA_abs (c : ℂ) (Lo : Finset V) (x i l : V) : |mainA h c Lo x i l| ≤ 2 * ‖c‖ * absA h x i l := by
  unfold mainA absA
  split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_mul]
    have h1 := Complex.abs_re_le_norm (c * (h i x * h l x * star (h i l)))
    rw [norm_mul, norm_mul, norm_mul, norm_star] at h1
    calc _ ≤ |(-2 : ℝ)| * (‖c‖ * (‖h i x‖ * ‖h l x‖ * ‖h i l‖)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by norm_num; ring

lemma mainA_symm (hK : Ker h a R W O) (c : ℂ) (Lo : Finset V) (x i l : V) :
    mainA h c Lo x i l = mainA h c Lo x l i := by
  unfold mainA
  simp only [or_comm, hK.symm i l, mul_comm (h i x)]

lemma abs_of_eq_symm (hK : Ker h a R W O) (c : ℂ) (Lo : Finset V) (x i l : V) : |mainA h c Lo x i l| = |mainA h c Lo x l i| := by
  rw [mainA_symm hK]

/-- The signed bound of the main term on one side. -/
lemma mainA_signed {β b : ℝ} (hK : Ker h a R W O) (hβ : ∀ x, OpNormLe (fun l i => h x l * h l i) β) {f : V → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ b) (x : V) (c : ℂ) (Lo : Finset V) :
    ∑ l, (∑ i, f i * mainA h c Lo x i l) ^ 2 ≤ 4 * ‖c‖ ^ 2 * (β ^ 2 * (b ^ 2 * R)) := by
  refine le_trans (sum_le_sum fun l _ => ?_)
    (signed_sq hK hβ (f := fun i => if i ∈ Lo then 0 else f i) (b := b) (fun i => ?_) x c)
  · by_cases hl : l ∈ Lo
    · have : ∑ i, f i * mainA h c Lo x i l = 0 := sum_eq_zero fun i _ => by
        unfold mainA; rw [ite_eq_left (Or.inr hl), mul_zero]
      rw [this, zero_pow two_ne_zero]; exact sq_nonneg _
    · refine le_of_eq ?_
      congr 1
      refine sum_congr rfl fun i _ => ?_
      unfold mainA
      by_cases hi : i ∈ Lo <;> simp [hi, hl]
  · split_ifs
    · rw [abs_zero]; exact (hf0 i).trans (hf i)
    · rw [abs_of_nonneg (hf0 i)]; exact hf i

/-- A pair of pieces. -/
lemma pair_le {B B' : V → Matrix V V ℝ} {σ₁ σ₂ τ₃ τ₄ : V ≃ V} (hB : PieceL h B σ₁ σ₂)
    (hB' : PieceL h B' τ₃ τ₄) {Z : Matrix V V ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hr : ∀ i, ∑ j, |Z i j| ≤ κ)
    (hc : ∀ j, ∑ i, |Z i j| ≤ κ) {f g : V → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (x : V) :
    ∑ l, ∑ k, (∑ i, f i * B x i l) * |Z l k| * (∑ m, g m * B' x m k) ≤
      κ * ((img f (twoM h) (σ₁ x) * img g (twoM h) (τ₃ x) + img f (twoM h) (σ₂ x) * img g (twoM h) (τ₄ x)) / 2) := by
  set F1 := img f (twoM h) (σ₁ x) with hF1
  set F2 := img f (twoM h) (σ₂ x) with hF2
  set G1 := img g (twoM h) (τ₃ x) with hG1
  set G2 := img g (twoM h) (τ₄ x) with hG2
  have p1 : 0 ≤ F1 := img_nn hf (fun _ _ => twoM_nn _ _) _
  have p2 : 0 ≤ F2 := img_nn hf (fun _ _ => twoM_nn _ _) _
  have p3 : 0 ≤ G1 := img_nn hg (fun _ _ => twoM_nn _ _) _
  have p4 : 0 ≤ G2 := img_nn hg (fun _ _ => twoM_nn _ _) _
  have h1 := schur (Z := fun i j => |Z i j|) hκ (fun i => by simpa only [abs_abs] using hr i)
    (fun j => by simpa only [abs_abs] using hc j) (Real.sqrt_nonneg (F1 * F2)) (Real.sqrt_nonneg (G1 * G2))
    ((hB.left x f hf).trans_eq (Real.sq_sqrt (mul_nonneg p1 p2)).symm)
    ((hB'.left x g hg).trans_eq (Real.sq_sqrt (mul_nonneg p3 p4)).symm)
  refine ((le_abs_self _).trans h1).trans (mul_le_mul_of_nonneg_left ?_ hκ)
  rw [← Real.sqrt_mul (mul_nonneg p1 p2), Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (F1 * G1 - F2 * G2)]

section Mean

variable {E U 𝒜 : Type*} [Fintype E] [Fintype U] [Fintype 𝒜]
variable {ρ : V → V → ℝ} {D C κ K₁ : ℝ} {Q : CutSys V E} {Λ : Matrix V V ℝ}

/-- The left end of a cut. -/
abbrev endL (Q : CutSys V E) (Λ : Matrix V V ℝ) (e : E) : V → ℝ := img (Q.φ e) Λ
/-- The right end of a cut. -/
abbrev endR (Q : CutSys V E) (Λ : Matrix V V ℝ) (e : E) : V → ℝ := img (Q.ψ e) Λ

/-- The mean of a pair of pieces. -/
lemma mean_pair (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hΛ : ∀ i j, 0 ≤ Λ i j) (hK1 : Cls ρ D K₁ (Λ * twoM h))
    {X : Finset V} {wt : U → ℝ} (hwt : ∀ u, 0 ≤ wt u) {B B' : V → Matrix V V ℝ} {σ₁ σ₂ τ₃ τ₄ : V ≃ V}
    (hB : PieceL h B σ₁ σ₂) (hB' : PieceL h B' τ₃ τ₄) (h13 : ∀ x, ρ (σ₁ x) (τ₃ x) ≤ C)
    (h24 : ∀ x, ρ (σ₂ x) (τ₄ x) ≤ C) {Z : V → U → Matrix V V ℝ} (hκ : 0 ≤ κ) (hr : ∀ x u i, ∑ j, |Z x u i j| ≤ κ)
    (hc : ∀ x u j, ∑ i, |Z x u i j| ≤ κ) {γ γ' : V → U → ℝ} (hγ : ∀ x u, 0 ≤ γ x u) (hγ' : ∀ x u, 0 ≤ γ' x u)
    {g g' : ℝ} (hg0 : 0 ≤ g) (hg0' : 0 ≤ g') (hg : ∀ x ∈ X, ∑ u, wt u * γ x u ^ 2 ≤ g ^ 2)
    (hg' : ∀ x ∈ X, ∑ u, wt u * γ' x u ^ 2 ≤ g' ^ 2) :
    ∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * (γ x u * γ' x u * ∑ l, ∑ k, (∑ i, endL Q Λ e i * B x i l) * |Z x u l k| *
      (∑ m, endR Q Λ e m * B' x m k)) ≤ κ * (g * g') * (3 * C ^ 4 * (K₁ * K₁ * D)) := by
  have hL : ∀ e i, 0 ≤ endL Q Λ e i := fun e => img_nn (hQ.φ0 e) hΛ
  have hR : ∀ e i, 0 ≤ endR Q Λ e i := fun e => img_nn (hQ.ψ0 e) hΛ
  set F : E → V → ℝ := fun e => img (Q.φ e) (Λ * twoM h) with hF
  set G : E → V → ℝ := fun e => img (Q.ψ e) (Λ * twoM h) with hG
  have hF0 : ∀ e i, 0 ≤ F e i := fun e => img_nn (hQ.φ0 e) hK1.nn
  have hG0 : ∀ e i, 0 ≤ G e i := fun e => img_nn (hQ.ψ0 e) hK1.nn
  set T : V → ℝ := fun x => ∑ e, Q.w e * ((F e (σ₁ x) * G e (τ₃ x) + F e (σ₂ x) * G e (τ₄ x)) / 2) with hT
  have hT0 : ∀ x, 0 ≤ T x := fun x => sum_nonneg fun e _ => mul_nonneg (hQ.w0 e)
    (div_nonneg (add_nonneg (mul_nonneg (hF0 _ _) (hG0 _ _)) (mul_nonneg (hF0 _ _) (hG0 _ _))) zero_le_two)
  have h1 : ∀ x u, ∑ e, Q.w e * (γ x u * γ' x u * ∑ l, ∑ k, (∑ i, endL Q Λ e i * B x i l) * |Z x u l k| *
      (∑ m, endR Q Λ e m * B' x m k)) ≤ γ x u * γ' x u * (κ * T x) := fun x u => by
    simp only [hT]
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun e _ => ?_
    have h2 := pair_le hB hB' hκ (hr x u) (hc x u) (hL e) (hR e) x
    rw [endL, endR, img_mul, img_mul] at h2
    calc _ ≤ Q.w e * (γ x u * γ' x u * (κ * ((F e (σ₁ x) * G e (τ₃ x) + F e (σ₂ x) * G e (τ₄ x)) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (mul_nonneg (hγ x u) (hγ' x u))) (hQ.w0 e)
      _ = _ := by ring
  have h2 : ∀ x ∈ X, ∑ u, wt u * (γ x u * γ' x u) ≤ g * g' := fun x hx => by
    have := sum_mul_le_of_sq univ (fun u => Real.sqrt (wt u) * γ x u) (fun u => Real.sqrt (wt u) * γ' x u) hg0 hg0'
      (le_trans (le_of_eq (sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (hwt u)])) (hg x hx))
      (le_trans (le_of_eq (sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (hwt u)])) (hg' x hx))
    refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) this
    calc _ = (Real.sqrt (wt u) * Real.sqrt (wt u)) * (γ x u * γ' x u) := by rw [Real.mul_self_sqrt (hwt u)]
      _ = _ := by ring
  have h3 : ∑ x, T x ≤ 3 * C ^ 4 * (K₁ * K₁ * D) := by
    have a1 := hQ.two_sided hw hK1 hK1 σ₁ τ₃ h13
    have a2 := hQ.two_sided hw hK1 hK1 σ₂ τ₄ h24
    calc _ = (∑ x, ∑ e, Q.w e * (F e (σ₁ x) * G e (τ₃ x)) + ∑ x, ∑ e, Q.w e * (F e (σ₂ x) * G e (τ₄ x))) / 2 := by
          rw [← sum_add_distrib, sum_div]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_add_distrib, sum_div]
          exact sum_congr rfl fun e _ => by ring
      _ ≤ _ := by linarith
  calc _ ≤ ∑ x ∈ X, ∑ u, wt u * (γ x u * γ' x u * (κ * T x)) := sum_le_sum fun x _ => sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (h1 x u) (hwt u)
    _ = ∑ x ∈ X, (∑ u, wt u * (γ x u * γ' x u)) * (κ * T x) := sum_congr rfl fun x _ => by
        rw [sum_mul]; exact sum_congr rfl fun u _ => by ring
    _ ≤ ∑ x ∈ X, g * g' * (κ * T x) := sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (h2 x hx) (mul_nonneg hκ (hT0 x))
    _ ≤ ∑ x, g * g' * (κ * T x) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        mul_nonneg (mul_nonneg hg0 hg0') (mul_nonneg hκ (hT0 x))
    _ = κ * (g * g') * ∑ x, T x := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The mean of the main pair, with the signed sum on the side chosen by the cut. -/
lemma mean_main {β : ℝ} (hβ00 : 0 ≤ β) (hK : Ker h a R W O) (hβ : ∀ x, OpNormLe (fun l i => h x l * h l i) β) (hQ : Q.Ok ρ C)
    (hw : WOk ρ D C) {K₀ : ℝ} (hΛ : Cls ρ D K₀ Λ) (hK1 : Cls ρ D K₁ (Λ * twoM h)) {X : Finset V} {wt : U → ℝ}
    (hwt : ∀ u, 0 ≤ wt u) {Z : V → U → Matrix V V ℝ} (hκ : 0 ≤ κ) (hr : ∀ x u i, ∑ j, |Z x u i j| ≤ κ)
    (hc : ∀ x u j, ∑ i, |Z x u i j| ≤ κ) (c : V → U → ℂ) (Lo : V → U → Finset V) {g : ℝ}
    (hg : ∀ x ∈ X, ∑ u, wt u * (2 * ‖c x u‖) ^ 2 ≤ g ^ 2) :
    ∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * |∑ l, ∑ k, (∑ i, endL Q Λ e i * mainA h (c x u) (Lo x u) x i l) * Z x u l k *
      (∑ m, mainA h (c x u) (Lo x u) x k m * endR Q Λ e m)| ≤
      κ * g ^ 2 * (β * (C * K₀) * Real.sqrt R) * (2 * C * (K₁ * D)) := by
  have hL : ∀ e i, 0 ≤ endL Q Λ e i := fun e => img_nn (hQ.φ0 e) hΛ.nn
  have hR : ∀ e i, 0 ≤ endR Q Λ e i := fun e => img_nn (hQ.ψ0 e) hΛ.nn
  have hLb : ∀ e i, endL Q Λ e i ≤ C * K₀ := fun e => img_le (hQ.φC e) hw.C0 hΛ
  have hRb : ∀ e i, endR Q Λ e i ≤ C * K₀ := fun e => img_le (hQ.ψC e) hw.C0 hΛ
  have hCK : 0 ≤ C * K₀ := mul_nonneg hw.C0 hΛ.K0
  set F : E → V → ℝ := fun e => img (Q.φ e) (Λ * twoM h) with hF
  set G : E → V → ℝ := fun e => img (Q.ψ e) (Λ * twoM h) with hG
  have hF0 : ∀ e i, 0 ≤ F e i := fun e => img_nn (hQ.φ0 e) hK1.nn
  have hG0 : ∀ e i, 0 ≤ G e i := fun e => img_nn (hQ.ψ0 e) hK1.nn
  set T : V → ℝ := fun x => ∑ e, (if x ∈ Q.S e then 0 else Q.w e * F e x) +
    ∑ e, (if x ∈ Q.S e then Q.w e * G e x else 0) with hT
  have hT0 : ∀ x, 0 ≤ T x := fun x => add_nonneg
    (sum_nonneg fun e _ => by split_ifs; exacts [le_rfl, mul_nonneg (hQ.w0 e) (hF0 _ _)])
    (sum_nonneg fun e _ => by split_ifs; exacts [mul_nonneg (hQ.w0 e) (hG0 _ _), le_rfl])
  set bb := β * (C * K₀) * Real.sqrt R with hbb
  -- the absolute bound of one side
  have habs : ∀ (x : V) (z : ℂ) (S : Finset V) (f : V → ℝ), (∀ i, 0 ≤ f i) →
      ∑ l, (∑ i, f i * mainA h z S x i l) ^ 2 ≤ (2 * ‖z‖ * img f (twoM h) x) ^ 2 := fun x z S f hf => by
    calc _ ≤ ∑ l, (2 * ‖z‖) ^ 2 * (∑ i, f i * absA h x i l) ^ 2 := sum_le_sum fun l _ => by
          rw [← mul_pow, ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) 2
          rw [mul_sum]
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hf i)]
          exact (mul_le_mul_of_nonneg_left (mainA_abs z S x i l) (hf i)).trans_eq (by ring)
      _ ≤ (2 * ‖z‖) ^ 2 * (img f (twoM h) x * img f (twoM h) x) := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ((absA_piece hK).left x f hf) (sq_nonneg _)
      _ = _ := by ring
  have hsg : ∀ (x : V) (z : ℂ) (S : Finset V) (f : V → ℝ), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ C * K₀) →
      ∑ l, (∑ i, f i * mainA h z S x i l) ^ 2 ≤ (2 * ‖z‖ * bb) ^ 2 := fun x z S f hf hfb => by
    refine (mainA_signed hK hβ hf hfb x z S).trans_eq ?_
    rw [hbb]
    calc _ = 4 * ‖z‖ ^ 2 * (β ^ 2 * ((C * K₀) ^ 2 * Real.sqrt R ^ 2)) := by rw [Real.sq_sqrt hK.R0]
      _ = _ := by ring
  have hflip : ∀ (x : V) (z : ℂ) (S : Finset V) (f : V → ℝ) k,
      ∑ m, mainA h z S x k m * f m = ∑ m, f m * mainA h z S x m k := fun x z S f k =>
    sum_congr rfl fun m _ => by rw [mainA_symm hK]; ring
  have h1 : ∀ x u, ∑ e, Q.w e * |∑ l, ∑ k, (∑ i, endL Q Λ e i * mainA h (c x u) (Lo x u) x i l) * Z x u l k *
      (∑ m, mainA h (c x u) (Lo x u) x k m * endR Q Λ e m)| ≤ (2 * ‖c x u‖) ^ 2 * (κ * bb * T x) := fun x u => by
    have hbb0 : 0 ≤ bb := mul_nonneg (mul_nonneg hβ00 hCK) (Real.sqrt_nonneg _)
    simp only [hT]
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun e _ => ?_
    simp_rw [hflip]
    have eF : img (endL Q Λ e) (twoM h) x = F e x := by rw [endL, img_mul]
    have eG : img (endR Q Λ e) (twoM h) x = G e x := by rw [endR, img_mul]
    by_cases hx : x ∈ Q.S e
    · have h3 := schur hκ (hr x u) (hc x u) (by positivity) (by rw [eG]; have := hG0 e x; positivity)
        (hsg x (c x u) (Lo x u) _ (hL e) (hLb e)) (habs x (c x u) (Lo x u) _ (hR e))
      rw [eG] at h3
      simp only [hx, ite_true, zero_add]
      calc _ ≤ Q.w e * (κ * (2 * ‖c x u‖ * bb * (2 * ‖c x u‖ * G e x))) := mul_le_mul_of_nonneg_left h3 (hQ.w0 e)
        _ = _ := by ring
    · have h3 := schur hκ (hr x u) (hc x u) (by rw [eF]; have := hF0 e x; positivity) (by positivity)
        (habs x (c x u) (Lo x u) _ (hL e)) (hsg x (c x u) (Lo x u) _ (hR e) (hRb e))
      rw [eF] at h3
      simp only [hx, ite_false, add_zero]
      calc _ ≤ Q.w e * (κ * (2 * ‖c x u‖ * F e x * (2 * ‖c x u‖ * bb))) := mul_le_mul_of_nonneg_left h3 (hQ.w0 e)
        _ = _ := by ring
  have h3 : ∑ x, T x ≤ 2 * C * (K₁ * D) := by
    simp only [hT]
    rw [sum_add_distrib]
    have a1 := hQ.one_sided_left hw hK1
    have a2 := hQ.one_sided_right hw hK1
    linarith
  have hbb0 : 0 ≤ bb := mul_nonneg (mul_nonneg hβ00 hCK) (Real.sqrt_nonneg _)
  calc _ ≤ ∑ x ∈ X, ∑ u, wt u * ((2 * ‖c x u‖) ^ 2 * (κ * bb * T x)) := sum_le_sum fun x _ => sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (h1 x u) (hwt u)
    _ = ∑ x ∈ X, (∑ u, wt u * (2 * ‖c x u‖) ^ 2) * (κ * bb * T x) := sum_congr rfl fun x _ => by
        rw [sum_mul]; exact sum_congr rfl fun u _ => by ring
    _ ≤ ∑ x ∈ X, g ^ 2 * (κ * bb * T x) := sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (hg x hx) (mul_nonneg (mul_nonneg hκ hbb0) (hT0 x))
    _ ≤ ∑ x, g ^ 2 * (κ * bb * T x) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hκ hbb0) (hT0 x))
    _ = κ * g ^ 2 * bb * ∑ x, T x := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

omit [Fintype E] [DecidableEq V] [Fintype U] in
lemma expand {I I' : Type*} [Fintype I] [Fintype I'] (a₁ : I → ℝ) (r₁ : I → V → ℝ) (a₂ : I' → ℝ) (r₂ : I' → V → ℝ)
    (Y : V → V → ℝ) : ∑ l, ∑ k, (∑ α, a₁ α * r₁ α l) * Y l k * (∑ α', a₂ α' * r₂ α' k) =
      ∑ α, ∑ α', a₁ α * a₂ α' * ∑ l, ∑ k, r₁ α l * Y l k * r₂ α' k := by
  have e1 : ∀ l k, (∑ α, a₁ α * r₁ α l) * Y l k * (∑ α', a₂ α' * r₂ α' k) =
      ∑ α, ∑ α', a₁ α * a₂ α' * (r₁ α l * Y l k * r₂ α' k) := fun l k => by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun α _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun α' _ => by ring
  simp_rw [e1, mul_sum]
  calc _ = ∑ l, ∑ α, ∑ k, ∑ α', a₁ α * a₂ α' * (r₁ α l * Y l k * r₂ α' k) := sum_congr rfl fun l _ => sum_comm
    _ = ∑ α, ∑ l, ∑ k, ∑ α', a₁ α * a₂ α' * (r₁ α l * Y l k * r₂ α' k) := sum_comm
    _ = ∑ α, ∑ l, ∑ α', ∑ k, a₁ α * a₂ α' * (r₁ α l * Y l k * r₂ α' k) :=
        sum_congr rfl fun α _ => sum_congr rfl fun l _ => sum_comm
    _ = _ := sum_congr rfl fun α _ => sum_comm

/-- The mean of a pair of finite sums of pieces. -/
lemma mean_group (hQ : Q.Ok ρ C) (hw : WOk ρ D C) (hΛ : ∀ i j, 0 ≤ Λ i j) (hK1 : Cls ρ D K₁ (Λ * twoM h))
    {X : Finset V} {wt : U → ℝ} (hwt : ∀ u, 0 ≤ wt u) {I I' : Type*} [Fintype I] [Fintype I']
    {B : I → V → Matrix V V ℝ} {B' : I' → V → Matrix V V ℝ} {sh : I → Fin 2 → V ≃ V} {sh' : I' → Fin 2 → V ≃ V}
    (hB : ∀ α, PieceL h (B α) (sh α 0) (sh α 1)) (hB' : ∀ α, PieceL h (B' α) (sh' α 0) (sh' α 1))
    (hs : ∀ α α' i j x, ρ (sh α i x) (sh' α' j x) ≤ C) {Z : V → U → Matrix V V ℝ} (hκ : 0 ≤ κ)
    (hr : ∀ x u i, ∑ j, |Z x u i j| ≤ κ) (hc : ∀ x u j, ∑ i, |Z x u i j| ≤ κ) {γ : I → V → U → ℝ} {γ' : I' → V → U → ℝ}
    (hγ : ∀ α x u, 0 ≤ γ α x u) (hγ' : ∀ α x u, 0 ≤ γ' α x u) {g : I → ℝ} {g' : I' → ℝ} (hg0 : ∀ α, 0 ≤ g α)
    (hg0' : ∀ α, 0 ≤ g' α) (hg : ∀ α, ∀ x ∈ X, ∑ u, wt u * γ α x u ^ 2 ≤ g α ^ 2)
    (hg' : ∀ α, ∀ x ∈ X, ∑ u, wt u * γ' α x u ^ 2 ≤ g' α ^ 2) :
    ∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * ∑ l, ∑ k, (∑ α, γ α x u * ∑ i, endL Q Λ e i * B α x i l) * |Z x u l k| *
      (∑ α, γ' α x u * ∑ m, endR Q Λ e m * B' α x m k) ≤
      κ * ((∑ α, g α) * ∑ α, g' α) * (3 * C ^ 4 * (K₁ * K₁ * D)) := by
  have e1 : ∀ x u, wt u * ∑ e, Q.w e * ∑ l, ∑ k, (∑ α, γ α x u * ∑ i, endL Q Λ e i * B α x i l) * |Z x u l k| *
      (∑ α, γ' α x u * ∑ m, endR Q Λ e m * B' α x m k) =
      ∑ α, ∑ α', wt u * ∑ e, Q.w e * (γ α x u * γ' α' x u * ∑ l, ∑ k, (∑ i, endL Q Λ e i * B α x i l) * |Z x u l k| *
        (∑ m, endR Q Λ e m * B' α' x m k)) := fun x u => by
    simp_rw [fun e => expand (fun α => γ α x u) (fun α l => ∑ i, endL Q Λ e i * B α x i l) (fun α => γ' α x u)
      (fun α k => ∑ m, endR Q Λ e m * B' α x m k) (fun l k => |Z x u l k|)]
    simp_rw [← mul_sum (s := (univ : Finset I')), ← mul_sum (s := (univ : Finset I))]
    congr 1
    simp_rw [mul_sum (s := (univ : Finset I)), mul_sum (s := (univ : Finset I'))]
    rw [sum_comm]
    exact sum_congr rfl fun α _ => sum_comm
  simp_rw [e1]
  calc _ = ∑ α, ∑ α', ∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * (γ α x u * γ' α' x u * ∑ l, ∑ k,
        (∑ i, endL Q Λ e i * B α x i l) * |Z x u l k| * (∑ m, endR Q Λ e m * B' α' x m k)) := by
        simp_rw [sum_comm (s := (univ : Finset U)) (t := (univ : Finset I)),
          sum_comm (s := (univ : Finset U)) (t := (univ : Finset I'))]
        rw [sum_comm]
        exact sum_congr rfl fun α _ => sum_comm
    _ ≤ ∑ α, ∑ α', κ * (g α * g' α') * (3 * C ^ 4 * (K₁ * K₁ * D)) := sum_le_sum fun α _ => sum_le_sum fun α' _ =>
        mean_pair hQ hw hΛ hK1 hwt (hB α) (hB' α') (hs α α' 0 0) (hs α α' 1 1) hκ hr hc (hγ α) (hγ' α') (hg0 α) (hg0' α')
          (hg α) (hg' α')
    _ = _ := by
        rw [sum_mul_sum]
        simp only [mul_sum, sum_mul]

/-- **The second-order term of one slot.** `sh α` are the two site maps of the piece `α` at its outer index. -/
theorem second_order {β : ℝ} (hβ00 : 0 ≤ β) (hK : Ker h a R W O) (hβ : ∀ x, OpNormLe (fun l i => h x l * h l i) β)
    (hQ : Q.Ok ρ C) (hw : WOk ρ D C) {K₀ : ℝ} (hΛ : Cls ρ D K₀ Λ) (hK1 : Cls ρ D K₁ (Λ * twoM h)) {X : Finset V}
    {wt : U → ℝ} (hwt : ∀ u, 0 ≤ wt u) {Z : V → U → Matrix V V ℝ} (hκ : 0 ≤ κ) (hr : ∀ x u i, ∑ j, |Z x u i j| ≤ κ)
    (hc : ∀ x u j, ∑ i, |Z x u i j| ≤ κ) (c : V → U → ℂ) (Lo : V → U → Finset V) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ x ∈ X, ∑ u, wt u * (2 * ‖c x u‖) ^ 2 ≤ g ^ 2) {J : V → U → Matrix V V ℝ} {B : 𝒜 → V → Matrix V V ℝ}
    {sh : 𝒜 → Fin 2 → V ≃ V} (hB : ∀ α, PieceL h (B α) (sh α 0) (sh α 1)) (hJs : ∀ x ∈ X, ∀ u i l, J x u i l = J x u l i)
    (hs1 : ∀ α i x, ρ (sh α i x) x ≤ C) (hs2 : ∀ α α' i j x, ρ (sh α i x) (sh α' j x) ≤ C)
    {γ : 𝒜 → V → U → ℝ} (hγ : ∀ α x u, 0 ≤ γ α x u) {gs : 𝒜 → ℝ} (hgs0 : ∀ α, 0 ≤ gs α)
    (hgs : ∀ α, ∀ x ∈ X, ∑ u, wt u * γ α x u ^ 2 ≤ gs α ^ 2)
    (hJ : ∀ x ∈ X, ∀ u i l, |J x u i l - mainA h (c x u) (Lo x u) x i l| ≤ ∑ α, γ α x u * B α x i l) :
    ∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * |∑ l, ∑ k, (∑ i, endL Q Λ e i * J x u i l) * Z x u l k *
      (∑ m, J x u k m * endR Q Λ e m)| ≤
      κ * g ^ 2 * (β * (C * K₀) * Real.sqrt R) * (2 * C * (K₁ * D)) +
        κ * (2 * g * ∑ α, gs α + (∑ α, gs α) ^ 2) * (3 * C ^ 4 * (K₁ * K₁ * D)) := by
  have hL : ∀ e i, 0 ≤ endL Q Λ e i := fun e => img_nn (hQ.φ0 e) hΛ.nn
  have hR : ∀ e i, 0 ≤ endR Q Λ e i := fun e => img_nn (hQ.ψ0 e) hΛ.nn
  -- the four absolute ends
  set PA : V → U → E → V → ℝ := fun x u e l => ∑ _α : Unit, 2 * ‖c x u‖ * ∑ i, endL Q Λ e i * absA h x i l with hPA
  set PR : V → U → E → V → ℝ := fun x u e l => ∑ α, γ α x u * ∑ i, endL Q Λ e i * B α x i l with hPR
  set QA : V → U → E → V → ℝ := fun x u e k => ∑ _α : Unit, 2 * ‖c x u‖ * ∑ m, endR Q Λ e m * absA h x m k with hQA
  set QR : V → U → E → V → ℝ := fun x u e k => ∑ α, γ α x u * ∑ m, endR Q Λ e m * B α x m k with hQR
  set M0 : V → U → E → ℝ := fun x u e =>
    |∑ l, ∑ k, (∑ i, endL Q Λ e i * mainA h (c x u) (Lo x u) x i l) * Z x u l k *
        (∑ m, mainA h (c x u) (Lo x u) x k m * endR Q Λ e m)| with hM0
  have key : ∀ x ∈ X, ∀ u e, |∑ l, ∑ k, (∑ i, endL Q Λ e i * J x u i l) * Z x u l k *
      (∑ m, J x u k m * endR Q Λ e m)| ≤ M0 x u e + (∑ l, ∑ k, PA x u e l * |Z x u l k| * QR x u e k +
        ∑ l, ∑ k, PR x u e l * |Z x u l k| * QA x u e k + ∑ l, ∑ k, PR x u e l * |Z x u l k| * QR x u e k) := by
    intro x hx u e
    set A := mainA h (c x u) (Lo x u) x with hA
    set p : V → ℝ := fun l => ∑ i, endL Q Λ e i * A i l with hp
    set p' : V → ℝ := fun l => ∑ i, endL Q Λ e i * (J x u i l - A i l) with hp'
    set q : V → ℝ := fun k => ∑ m, A k m * endR Q Λ e m with hq
    set q' : V → ℝ := fun k => ∑ m, (J x u k m - A k m) * endR Q Λ e m with hq'
    have e1 : ∀ l, ∑ i, endL Q Λ e i * J x u i l = p l + p' l := fun l => by
      simp only [hp, hp']; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    have e2 : ∀ k, ∑ m, J x u k m * endR Q Λ e m = q k + q' k := fun k => by
      simp only [hq, hq']; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    have b1 : ∀ l, |p l| ≤ PA x u e l := fun l => by
      simp only [hPA, univ_unique, sum_singleton]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hL e i)]
      exact (mul_le_mul_of_nonneg_left (mainA_abs _ _ x i l) (hL e i)).trans_eq (by ring)
    have b2 : ∀ k, |q k| ≤ QA x u e k := fun k => by
      simp only [hQA, univ_unique, sum_singleton]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hR e i)]
      exact (mul_le_mul_of_nonneg_right ((abs_of_eq_symm hK _ _ x k i).le.trans (mainA_abs _ _ x i k)) (hR e i)).trans_eq (by ring)
    have b3 : ∀ l, |p' l| ≤ PR x u e l := fun l => by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i, endL Q Λ e i * ∑ α, γ α x u * B α x i l := sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (hL e i)]; exact mul_le_mul_of_nonneg_left (hJ x hx u i l) (hL e i)
        _ = _ := by
            simp only [hPR, mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun α _ => sum_congr rfl fun i _ => by ring
    have b4 : ∀ k, |q' k| ≤ QR x u e k := fun k => by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i, (∑ α, γ α x u * B α x i k) * endR Q Λ e i := sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (hR e i), hA, hJs x hx u k i, mainA_symm hK _ _ x k i]
            exact mul_le_mul_of_nonneg_right (hJ x hx u i k) (hR e i)
        _ = _ := by
            simp only [hQR, mul_sum, sum_mul]; rw [sum_comm]
            exact sum_congr rfl fun α _ => sum_congr rfl fun i _ => by ring
    have s2 : ∀ (P₁ P₂ r₁ r₂ : V → ℝ), (∀ l, |r₁ l| ≤ P₁ l) → (∀ l, |r₂ l| ≤ P₂ l) →
        |∑ l, ∑ k, r₁ l * Z x u l k * r₂ k| ≤ ∑ l, ∑ k, P₁ l * |Z x u l k| * P₂ k := fun P₁ P₂ r₁ r₂ h1 h2 => by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun k _ => ?_))
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (h1 l) (abs_nonneg _)) (h2 k) (abs_nonneg _)
        (mul_nonneg ((abs_nonneg _).trans (h1 l)) (abs_nonneg _))
    have s1 : ∑ l, ∑ k, (∑ i, endL Q Λ e i * J x u i l) * Z x u l k * (∑ m, J x u k m * endR Q Λ e m) =
        ∑ l, ∑ k, p l * Z x u l k * q k + (∑ l, ∑ k, p l * Z x u l k * q' k + ∑ l, ∑ k, p' l * Z x u l k * q k +
          ∑ l, ∑ k, p' l * Z x u l k * q' k) := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [e1, e2]; ring
    rw [s1]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (s2 _ _ _ _ b1 b4) (s2 _ _ _ _ b3 b2))) (s2 _ _ _ _ b3 b4))))
  have g1 := mean_main hβ00 hK hβ hQ hw hΛ hK1 hwt hκ hr hc c Lo hg
  have hu : ∀ (α : Unit) (x : V) (u : U), 0 ≤ 2 * ‖c x u‖ := fun _ x u => by positivity
  have g2 := mean_group (I := Unit) (I' := 𝒜) (B := fun _ => absA h) (B' := B) (sh := fun _ _ => Equiv.refl V) (sh' := sh)
    hQ hw hΛ.nn hK1 hwt (fun _ => (absA_piece hK).toL) hB (fun _ α' _ j x => by rw [hw.symm]; exact hs1 α' j x) hκ hr hc
    (γ := fun _ x u => 2 * ‖c x u‖) (γ' := γ) hu hγ (g := fun _ => g) (g' := gs) (fun _ => hg0) hgs0 (fun _ => hg) hgs
  have g3 := mean_group (I := 𝒜) (I' := Unit) (B := B) (B' := fun _ => absA h) (sh := sh) (sh' := fun _ _ => Equiv.refl V)
    hQ hw hΛ.nn hK1 hwt hB (fun _ => (absA_piece hK).toL) (fun α _ i _ x => hs1 α i x) hκ hr hc
    (γ := γ) (γ' := fun _ x u => 2 * ‖c x u‖) hγ hu (g := gs) (g' := fun _ => g) hgs0 (fun _ => hg0) hgs (fun _ => hg)
  have g4 := mean_group (B := B) (B' := B) (sh := sh) (sh' := sh) hQ hw hΛ.nn hK1 hwt hB hB hs2 hκ hr hc hγ hγ hgs0 hgs0
    hgs hgs
  have g5 : ∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * |∑ l, ∑ k, (∑ i, endL Q Λ e i * J x u i l) * Z x u l k *
      (∑ m, J x u k m * endR Q Λ e m)| ≤
      ∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * M0 x u e +
      (∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * ∑ l, ∑ k, PA x u e l * |Z x u l k| * QR x u e k +
        ∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * ∑ l, ∑ k, PR x u e l * |Z x u l k| * QA x u e k +
        ∑ x ∈ X, ∑ u, wt u * ∑ e, Q.w e * ∑ l, ∑ k, PR x u e l * |Z x u l k| * QR x u e k) := by
    simp only [← sum_add_distrib, ← mul_add]
    exact sum_le_sum fun x hx => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left ((key x hx u e).trans_eq (by simp only [← sum_add_distrib])) (hQ.w0 e)) (hwt u)
  refine g5.trans ((add_le_add g1 (add_le_add (add_le_add g2 g3) g4)).trans_eq ?_)
  simp only [univ_unique, sum_singleton]
  ring

end Mean

end

end Anderson3D.Msd
