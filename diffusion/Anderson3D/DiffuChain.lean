import Anderson3D.DiffuStep

set_option linter.unusedSectionVars false

/-!
# Diffusion, analytic part: the measurement kernels of a late stage in terms of a fixed stage

`C_frozen`: `C_m f ≈ B_sᵀ F_m B_s f`; `eta_frozen`: `B_mᵀ p_m ≈ B_sᵀ p_m`; `sq_small`: the kernel `C'_m` of squares without
conjugation is small. The errors are the sums of the one-stage errors and the ratio of the clocks.
-/

namespace Anderson3D.Diffu

open Set Filter Topology Anderson3D Anderson3D.Operator AndersonTools
open scoped BigOperators Matrix

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Scalar recursion. -/
lemma rec_bound {s j : ℕ} {x ε : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hx : ∀ i, 0 ≤ x i) (hε : ∀ i, 0 ≤ ε i) (P : ℕ → ℝ → Prop)
    (h0 : P s 0) (hm : ∀ i a b, P i a → a ≤ b → P i b) (hs : ∀ i, s ≤ i → i < j → ∀ a, 0 ≤ a → P i a → P (i + 1) ((1 + x i) * a + K * ε i))
    (hsj : s ≤ j) : P j (Real.exp (∑ i ∈ Finset.Ico s j, x i) * (K * ∑ i ∈ Finset.Ico s j, ε i)) := by
  have key : ∀ i, s ≤ i → i ≤ j → P i (Real.exp (∑ l ∈ Finset.Ico s i, x l) * (K * ∑ l ∈ Finset.Ico s i, ε l)) := by
    intro i hsi
    induction i, hsi using Nat.le_induction with
    | base => intro _; simpa using h0
    | succ i hsi ih =>
      intro hi
      have hS : 0 ≤ ∑ l ∈ Finset.Ico s i, ε l := Finset.sum_nonneg fun l _ => hε l
      have hX : 0 ≤ ∑ l ∈ Finset.Ico s i, x l := Finset.sum_nonneg fun l _ => hx l
      refine hm _ _ _ (hs i hsi (by omega) _ (by positivity) (ih (by omega))) ?_
      rw [Finset.sum_Ico_succ_top hsi, Finset.sum_Ico_succ_top hsi, Real.exp_add]
      set X := Real.exp (∑ l ∈ Finset.Ico s i, x l)
      have h1 : 1 + x i ≤ Real.exp (x i) := by linarith [Real.add_one_le_exp (x i)]
      have h2 : 1 ≤ Real.exp (x i) := Real.one_le_exp (hx i)
      have h3 : 1 ≤ X := Real.one_le_exp hX
      have h4 : 1 ≤ X * Real.exp (x i) := one_le_mul_of_one_le_of_one_le h3 h2
      have h5 : (1 + x i) * (X * (K * ∑ l ∈ Finset.Ico s i, ε l)) ≤ Real.exp (x i) * (X * (K * ∑ l ∈ Finset.Ico s i, ε l)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h6 : K * ε i ≤ X * Real.exp (x i) * (K * ε i) := le_mul_of_one_le_left (mul_nonneg hK (hε i)) h4
      linarith
  exact key j hsj le_rfl

lemma nrm_label_le {k : ℕ} {f : Torus3D L × Fin k → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, ‖f x‖ ≤ B) : nrm L f ≤ (1 + k) * B := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [nrm]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  rw [inv_mul_le_iff₀ hN]
  refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by simp [Torus3D, ZMod.card]
  rw [this, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hN.le
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

lemma chain_alg {α S K D X k : ℝ} (hα : 0 ≤ α) (hS : 0 ≤ S) (hK : 0 ≤ K) (hD : 0 ≤ D) (hX : 1 ≤ X) (hk : 0 ≤ k) :
    α * ((1 + k) * K) + K * (α * K + α * (2 * K) + X * ((1 + K) * (1 + K) * S)) + α * (K * (2 * K)) + (1 + K) ^ 3 * (1 + D) ^ 2 * X * S ≤
      8 * (1 + k) * ((1 + K) ^ 3 * (1 + D) ^ 2 * X) * (α + S) := by
  set Z := (1 + K) ^ 3 * (1 + D) ^ 2 * X with hZ
  have h0 : (1 + K) ^ 3 * X ≤ Z := by
    have : (1 : ℝ) ≤ (1 + D) ^ 2 := one_le_pow₀ (by linarith)
    calc _ = (1 + K) ^ 3 * 1 * X := by ring
      _ ≤ _ := by rw [hZ]; gcongr
  have h1 : (1 + K) ^ 3 ≤ Z := (le_mul_of_one_le_right (by positivity) hX).trans h0
  have h2 : K * (X * ((1 + K) * (1 + K) * S)) ≤ Z * S := by
    calc _ = K * (1 + K) ^ 2 * X * S := by ring
      _ ≤ (1 + K) * (1 + K) ^ 2 * X * S := by gcongr; linarith
      _ = (1 + K) ^ 3 * X * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h0 hS
  have hZ0 : 0 ≤ Z := by positivity
  have h3 : K ≤ Z := le_trans (by nlinarith [mul_nonneg hK hK, mul_nonneg hK (mul_nonneg hK hK)]) h1
  have h4 : K * K ≤ Z := le_trans (by nlinarith [mul_nonneg hK hK, mul_nonneg hK (mul_nonneg hK hK)]) h1
  have h5 : α * ((1 + k) * K) ≤ α * ((1 + k) * Z) := by gcongr
  have h6 : α * (K * K) ≤ α * Z := by gcongr
  have h7 : 0 ≤ k * (α * Z) := by positivity
  have h8 : 0 ≤ k * (S * Z) := by positivity
  have h9 : 0 ≤ S * Z := by positivity
  have h10 : 0 ≤ α * Z := by positivity
  linarith

lemma chain_alg2 {S K D X e : ℝ} (hS : 0 ≤ S) (he : 0 ≤ e) (hK : 0 ≤ K) (hD : 0 ≤ D) (hX : 1 ≤ X) :
    X * ((1 + K) * (1 + K) * D * S) + K * (e * D) ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * X * (e + S) := by
  have h1 : X * ((1 + K) * (1 + K) * D * S) ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * X * S := by
    calc _ = (1 + K) ^ 2 * D * X * S := by ring
      _ ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * X * S := by
        gcongr
        · linarith
        · norm_num
        · nlinarith
  have h2 : K * (e * D) ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * X * e := by
    calc _ = K * D * 1 * e := by ring
      _ ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * X * e := by
        gcongr
        · nlinarith [mul_nonneg hK hK, mul_nonneg hK (mul_nonneg hK hK)]
        · nlinarith
  linarith

lemma sq_alg0 {k K X : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K) (hX : 1 ≤ X) : (1 + k) * K ≤ 8 * (1 + k) * (X * (1 + K) ^ 2) := by
  have h1 : K ≤ X * (1 + K) ^ 2 := by
    calc K ≤ 1 * (1 + K) ^ 2 := by nlinarith
      _ ≤ _ := by gcongr
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + k by linarith)
  have : 0 ≤ (1 + k) * (X * (1 + K) ^ 2) := by positivity
  linarith

lemma sq_alg1 {k K D X : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K) (hD : 0 ≤ D) (hX : 1 ≤ X) :
    8 * (1 + k) * (X * (1 + K) ^ 2) ≤ 8 * (1 + k) * ((1 + K) ^ 3 * (1 + D) ^ 2 * X) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc X * (1 + K) ^ 2 = (1 + K) ^ 2 * 1 * X := by ring
    _ ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * X := by
      gcongr
      · linarith
      · norm_num
      · exact one_le_pow₀ (by linarith)

lemma sq_alg {q α S ε k K X x x' b : ℝ} (hq : 3 / 4 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hS : 0 ≤ S) (hε : 0 ≤ ε) (hk : 0 ≤ k)
    (hK : 0 ≤ K) (hX : 1 ≤ X) (h1 : x' ≤ q * x + (1 - q) * (K * (2 * b)) + ε) (h2 : x ≤ 8 * (1 + k) * (X * (1 + K) ^ 2) * (√α + S))
    (h3 : b ≤ X * (K * α + S)) : x' ≤ 8 * (1 + k) * (X * (1 + K) ^ 2) * (√q * √α + (S + ε)) := by
  set A := 8 * (1 + k) * (X * (1 + K) ^ 2) with hA
  have hw : 0 ≤ 1 - q := by linarith
  have hZ : 1 ≤ X * (1 + K) ^ 2 := one_le_mul_of_one_le_of_one_le hX (one_le_pow₀ (by linarith))
  have hA8 : 8 * (X * (1 + K) ^ 2) ≤ A := by
    rw [hA]; have : 0 ≤ k * (X * (1 + K) ^ 2) := by positivity
    linarith
  have hr0 := Real.sqrt_nonneg α
  have hr : α ≤ √α := by
    have h4 : √α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1
    nlinarith [Real.mul_self_sqrt hα]
  have hq0 : 0 ≤ q := by linarith
  have hs1 : √q ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq1
  have hsq := Real.mul_self_sqrt hq0
  have hs0 := Real.sqrt_nonneg q
  -- gain
  have hg : (1 - q) / 4 ≤ √q - q := by nlinarith
  have h5 : K * (2 * b) ≤ A / 4 * (√α + S) := by
    have h6 : K * (2 * b) ≤ 2 * (X * (K * K * α + K * S)) := by
      have := mul_le_mul_of_nonneg_left h3 hK; linarith
    have h7 : K * K * α + K * S ≤ (1 + K) ^ 2 * (√α + S) := by
      have a1 : K * K * α ≤ (1 + K) ^ 2 * √α := mul_le_mul (by nlinarith) hr hα (by positivity)
      have a2 : K * S ≤ (1 + K) ^ 2 * S := mul_le_mul_of_nonneg_right (by nlinarith) hS
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ X by linarith)
    have h9 := mul_le_mul_of_nonneg_right hA8 (show 0 ≤ √α + S by positivity)
    linarith
  have hA1 : 1 ≤ A := by linarith
  have a1 := mul_le_mul_of_nonneg_left h2 hq0
  have a2 := mul_le_mul_of_nonneg_left h5 hw
  have a3 : (1 - q) / 4 * (A * √α) ≤ (√q - q) * (A * √α) := mul_le_mul_of_nonneg_right hg (by positivity)
  have a4 : 0 ≤ (1 - q) * (A * S) := by positivity
  have a5 : 1 * ε ≤ A * ε := mul_le_mul_of_nonneg_right hA1 hε
  linarith

/-- A chain of stages. -/
structure Chain (rs : ℕ → StageRec L) (t : ℕ → ℝ) (c C : ℝ) (e ε : ℕ → ℝ) {k : ℕ} (sh : Fin k → Shape) (s m : ℕ) (Y : ℝ) : Prop where
  le : s ≤ m
  tpos : ∀ j, 0 < t j
  tdec : ∀ j, t (j + 1) ≤ t j
  step : ∀ j, s ≤ j → j < m → StepH (rs j) (rs (j + 1)) (t j) (t (j + 1)) c C (e j) (e (j + 1)) (t (j + 1) / t j) (ε j) sh
  recs : KRec (rs s) (t s) c C (e s)
  recm : KRec (rs m) (t m) c C (e m)
  enn : ∀ j, 0 ≤ e j
  εnn : ∀ j, 0 ≤ ε j
  e14 : ∀ j, e j ≤ 1 / 4
  Yb : 4 * ∑ i ∈ Finset.Ico s (m + 1), e i ≤ Y

/-- Constant of the chain. -/
def KC (c C : ℝ) (k : ℕ) (Y : ℝ) : ℝ := (1 + KK c C k) ^ 3 * (1 + C / c) ^ 2 * Real.exp Y

namespace Chain

variable {rs : ℕ → StageRec L} {t : ℕ → ℝ} {c C : ℝ} {e ε : ℕ → ℝ} {k : ℕ} {sh : Fin k → Shape} {s m : ℕ} {Y : ℝ}
  (h : Chain rs t c C e ε sh s m Y)
include h

lemma tanti {i j : ℕ} (hij : i ≤ j) : t j ≤ t i := antitone_nat_of_succ_le h.tdec hij

lemma al {j : ℕ} (hj : s ≤ j) : 0 ≤ t j / t s ∧ t j / t s ≤ 1 :=
  ⟨div_nonneg (h.tpos j).le (h.tpos s).le, (div_le_one (h.tpos s)).2 (h.tanti hj)⟩

lemma al_succ (j : ℕ) : t (j + 1) / t s = t (j + 1) / t j * (t j / t s) := by
  have := h.tpos j; have := h.tpos s; field_simp

lemma sum_nn (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (a b : ℕ) : 0 ≤ ∑ i ∈ Finset.Ico a b, f i := Finset.sum_nonneg fun i _ => hf i

lemma sum_e1 : ∑ i ∈ Finset.Ico s m, e (i + 1) ≤ ∑ i ∈ Finset.Ico s (m + 1), e i := by
  rw [Finset.sum_Ico_add' e s m 1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun i _ _ => h.enn i

lemma sum_e0 : ∑ i ∈ Finset.Ico s m, e i ≤ ∑ i ∈ Finset.Ico s (m + 1), e i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega)) fun i _ _ => h.enn i

lemma DB_self : DB (rs s) (t s) (t s / t s) sh ((rs s).B sh (t s)) = 0 := by
  rw [DB, div_self (h.tpos s).ne']; simp

/-- `B_m ≈ (α + (1-α) F_m) B_s`. -/
lemma DB_m : SemiLe L (toC (DB (rs m) (t m) (t m / t s) sh ((rs s).B sh (t s))))
    (Real.exp Y * ((1 + KK c C k) * (1 + KK c C k) * ∑ i ∈ Finset.Ico s m, ε i)) := by
  have hK := h.recs.KK_nonneg k
  have h1 := rec_bound (s := s) (j := m) (x := fun i => e (i + 1)) (ε := ε) (K := (1 + KK c C k) * (1 + KK c C k)) (by positivity)
    (fun i => h.enn _) h.εnn (P := fun j a => SemiLe L (toC (DB (rs j) (t j) (t j / t s) sh ((rs s).B sh (t s)))) a)
    (by rw [h.DB_self]; simpa [toC] using (SemiLe.zero (L := L) (α := Torus3D L) (β := Torus3D L × Fin k))) (fun _ _ _ a b => a.mono b)
    (fun j hj hjm a _ hD => by
      have := (h.step j hj hjm).DB_step (h.al hj).1 (h.al hj).2 (h.recs.supB sh).1 hD
      rwa [← h.al_succ] at this) h.le
  refine h1.mono (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (mul_nonneg (by positivity) (h.sum_nn ε h.εnn _ _)))
  have := h.sum_e1; have := h.Yb; have := h.sum_nn e h.enn s (m + 1)
  linarith

/-- The transpose, on inputs below `p_m`, at every stage. -/
lemma DBt_j {j : ℕ} (hsj : s ≤ j) (hjm : j ≤ m) : WLe (rs j) (toC (DB (rs j) (t j) (t j / t s) sh ((rs s).B sh (t s))))
    (Real.exp Y * ((1 + KK c C k) * (1 + KK c C k) * (C / c) * ∑ i ∈ Finset.Ico s j, ε i)) := by
  have hK := h.recs.KK_nonneg k
  have hc := h.recs.fin.c0
  have hC := h.recs.fin.C0
  have h1 := rec_bound (s := s) (j := j) (x := fun i => 2 * e (i + 1) + e i) (ε := ε) (K := (1 + KK c C k) * (1 + KK c C k) * (C / c)) (by positivity)
    (fun i => by have := h.enn i; have := h.enn (i + 1); positivity) h.εnn
    (P := fun j a => WLe (rs j) (toC (DB (rs j) (t j) (t j / t s) sh ((rs s).B sh (t s)))) a)
    (by rw [h.DB_self]; exact ⟨le_rfl, fun f _ => by
          have : (toC (0 : Matrix (Torus3D L) (Torus3D L × Fin k) ℝ))ᵀ *ᵥ f = 0 := by
            ext m; simp [toC, Matrix.mulVec, dotProduct]
          rw [this, nrm_zero]⟩) (fun _ _ _ a b => ⟨a.1.trans b, fun f hf => (a.2 f hf).trans b⟩)
    (fun i hi him a ha hD => by
      have := (h.step i hi (by omega)).DBt_step (h.al hi).1 (h.al hi).2 (h.recs.opBs sh).2 hD
      rw [← h.al_succ] at this
      have e0 := h.enn i
      have e1 := h.enn (i + 1)
      have h4 : (1 + e (i + 1)) * (1 + e i) * a ≤ (1 + (2 * e (i + 1) + e i)) * a :=
        mul_le_mul_of_nonneg_right (by nlinarith [h.e14 i]) ha
      have h5 : (1 + e (i + 1)) * (1 + e i) * a + (1 + KK c C k) * (1 + KK c C k) * ε i * (C / c) ≤
          (1 + (2 * e (i + 1) + e i)) * a + (1 + KK c C k) * (1 + KK c C k) * (C / c) * ε i := by linarith
      exact ⟨this.1.trans h5, fun f hf => (this.2 f hf).trans h5⟩) hsj
  have h2 : Real.exp (∑ i ∈ Finset.Ico s j, (2 * e (i + 1) + e i)) ≤ Real.exp Y := by
    refine Real.exp_le_exp.2 ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hjm) fun i _ _ => ?_).trans ?_)
    · have := h.enn i; have := h.enn (i + 1); positivity
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have := h.sum_e1; have := h.sum_e0; have := h.Yb; have := h.sum_nn e h.enn s (m + 1)
      linarith
  have h3 : 0 ≤ (1 + KK c C k) * (1 + KK c C k) * (C / c) * ∑ i ∈ Finset.Ico s j, ε i := mul_nonneg (by positivity) (h.sum_nn ε h.εnn _ _)
  exact ⟨mul_nonneg (Real.exp_pos _).le h3, fun f hf => (h1.2 f hf).trans (mul_le_mul_of_nonneg_right h2 h3)⟩

/-- `C_m ≈ α C_s + (1-α) B_sᵀ B_m`. -/
lemma DC_m : SemiLe L (toC (DC (rs m) (t m) (t m / t s) sh ((rs s).B sh (t s)) ((rs s).C sh (t s))))
    ((1 + KK c C k) ^ 3 * (1 + C / c) ^ 2 * Real.exp Y * ∑ i ∈ Finset.Ico s m, ε i) := by
  have hK := h.recs.KK_nonneg k
  have hc := h.recs.fin.c0
  have hC := h.recs.fin.C0
  have hCc : 0 ≤ C / c := by positivity
  have hY : 1 ≤ Real.exp Y := Real.one_le_exp (by have := h.Yb; have := h.sum_nn e h.enn s (m + 1); linarith)
  have key : ∀ j, s ≤ j → j ≤ m → SemiLe L (toC (DC (rs j) (t j) (t j / t s) sh ((rs s).B sh (t s)) ((rs s).C sh (t s))))
      ((1 + KK c C k) ^ 3 * (1 + C / c) ^ 2 * Real.exp Y * ∑ i ∈ Finset.Ico s j, ε i) := by
    intro j hsj
    induction j, hsj using Nat.le_induction with
    | base =>
      intro _
      have : DC (rs s) (t s) (t s / t s) sh ((rs s).B sh (t s)) ((rs s).C sh (t s)) = 0 := by
        rw [DC, div_self (h.tpos s).ne']; simp
      rw [this]
      simpa [toC] using (SemiLe.zero (L := L) (α := Torus3D L × Fin k) (β := Torus3D L × Fin k))
    | succ j hsj ih =>
      intro hj
      have hS : 0 ≤ ∑ i ∈ Finset.Ico s j, ε i := h.sum_nn ε h.εnn _ _
      have hst := h.step j hsj (by omega)
      have h1 := hst.DC_step (h.al hsj).1 (h.al hsj).2 (h.recs.opBs sh).2 (h.DBt_j hsj (by omega)) (ih (by omega))
      rw [← h.al_succ] at h1
      refine h1.mono ?_
      rw [Finset.sum_Ico_succ_top hsj]
      set S := ∑ i ∈ Finset.Ico s j, ε i
      set q := t (j + 1) / t j
      have hq1 := hst.w0
      have hε := h.εnn j
      generalize KK c C k = K at hK ⊢
      generalize C / c = D at hCc ⊢
      generalize Real.exp Y = X at hY ⊢
      have a1 : K * D * (X * ((1 + K) * (1 + K) * D * S)) ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * X * S := by
        have b1 : K * D * ((1 + K) * (1 + K) * D) ≤ (1 + K) ^ 3 * (1 + D) ^ 2 := by
          calc _ = K * (1 + K) ^ 2 * D ^ 2 := by ring
            _ ≤ (1 + K) * (1 + K) ^ 2 * (1 + D) ^ 2 := by gcongr <;> linarith
            _ = _ := by ring
        calc _ = K * D * ((1 + K) * (1 + K) * D) * (X * S) := by ring
          _ ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * (X * S) := mul_le_mul_of_nonneg_right b1 (by positivity)
          _ = _ := by ring
      have a2 : 1 + K + K * (1 + K) ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * X := by
        calc 1 + K + K * (1 + K) = (1 + K) ^ 2 * 1 * 1 := by ring
          _ ≤ (1 + K) ^ 3 * (1 + D) ^ 2 * X := by
            gcongr
            · linarith
            · norm_num
            · exact one_le_pow₀ (by linarith)
      have a3 := mul_le_mul_of_nonneg_left a1 hq1
      have a4 := mul_le_mul_of_nonneg_right a2 hε
      linarith
  exact key m h.le le_rfl

/-- **The lower block** of the last stage. -/
theorem C_frozen {f : Torus3D L × Fin k → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    nrm L (toC ((rs m).C sh (t m)) *ᵥ f - (toC ((rs s).B sh (t s)))ᵀ *ᵥ (toC ((rs m).F (t m)) *ᵥ (toC ((rs s).B sh (t s)) *ᵥ f))) ≤
      8 * (1 + k) * KC c C k Y * (t m / t s + ∑ i ∈ Finset.Ico s m, ε i) := by
  have hK := h.recs.KK_nonneg k
  have hc := h.recs.fin.c0
  have hC := h.recs.fin.C0
  have hCc : 0 ≤ C / c := by positivity
  have hY : 1 ≤ Real.exp Y := Real.one_le_exp (by have := h.Yb; have := h.sum_nn e h.enn s (m + 1); linarith)
  have hS := h.sum_nn ε h.εnn s m
  obtain ⟨hα0, hα1⟩ := h.al h.le
  have h1 := (semiLe_iff.1 h.DC_m).2 f hf
  have h2 := (semiLe_iff.1 h.DB_m).2 f hf
  set S := ∑ i ∈ Finset.Ico s m, ε i
  set α := t m / t s
  set Bs := toC ((rs s).B sh (t s)) with hBs
  set Cs := toC ((rs s).C sh (t s))
  set Fm := toC ((rs m).F (t m))
  set Bm := toC ((rs m).B sh (t m))
  set K := KK c C k
  set d1 := toC (DB (rs m) (t m) α sh ((rs s).B sh (t s))) *ᵥ f with hd1
  set d2 := toC (DC (rs m) (t m) α sh ((rs s).B sh (t s)) ((rs s).C sh (t s))) *ᵥ f with hd2
  set y := Bs *ᵥ f with hy
  have hyb : nrm L y ≤ K := nrm_torus_le hK fun x => by simpa using (h.recs.supB sh).1.apply zero_le_one hf x
  have hFm : ∀ z, nrm L (Fm *ᵥ z) ≤ 2 * nrm L z := fun z => (h.recm.opF.2 z).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.recm.fin.e1]) (nrm_nonneg _))
  have hBt : ∀ z, nrm L (Bsᵀ *ᵥ z) ≤ K * nrm L z := (h.recs.opBs sh).2.2
  have e1 : Bm *ᵥ f = (α : ℂ) • y + ((1 - α : ℝ) : ℂ) • (Fm *ᵥ y) + d1 := by
    rw [hd1, DB, toC_sub, toC_mul, toC_add, toC_smul, toC_smul, toC_one, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_sub_cancel]
  have e2 : toC ((rs m).C sh (t m)) *ᵥ f = (α : ℂ) • (Cs *ᵥ f) + ((1 - α : ℝ) : ℂ) • (Bsᵀ *ᵥ (Bm *ᵥ f)) + d2 := by
    rw [hd2, DC, toC_sub, toC_add, toC_smul, toC_smul, toC_mul, toC_transpose, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, add_sub_cancel]
  have e3 : toC ((rs m).C sh (t m)) *ᵥ f - Bsᵀ *ᵥ (Fm *ᵥ y) = (α : ℂ) • (Cs *ᵥ f) + ((1 - α : ℝ) : ℂ) • (Bsᵀ *ᵥ ((α : ℂ) • y - (α : ℂ) • (Fm *ᵥ y) + d1)) -
      (α : ℂ) • (Bsᵀ *ᵥ (Fm *ᵥ y)) + d2 := by
    rw [e2, e1]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
    push_cast
    module
  have hCs : nrm L (Cs *ᵥ f) ≤ (1 + k) * K := nrm_label_le hK fun x => by simpa using (h.recs.supC sh).1.apply zero_le_one hf x
  have hFy : nrm L (Fm *ᵥ y) ≤ 2 * K := (hFm y).trans (by linarith)
  have hE1 : nrm L d1 ≤ Real.exp Y * ((1 + K) * (1 + K) * S) := h2
  have hE2 : nrm L d2 ≤ (1 + K) ^ 3 * (1 + C / c) ^ 2 * Real.exp Y * S := h1
  have b1 : nrm L ((α : ℂ) • y - (α : ℂ) • (Fm *ᵥ y) + d1) ≤ α * K + α * (2 * K) + Real.exp Y * ((1 + K) * (1 + K) * S) := by
    refine (nrm_add _ _).trans (add_le_add ((nrm_sub _ _).trans (add_le_add ?_ ?_)) hE1)
    · rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg hα0]; exact mul_le_mul_of_nonneg_left hyb hα0
    · rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg hα0]; exact mul_le_mul_of_nonneg_left hFy hα0
  have b2 : nrm L (((1 - α : ℝ) : ℂ) • (Bsᵀ *ᵥ ((α : ℂ) • y - (α : ℂ) • (Fm *ᵥ y) + d1))) ≤
      K * (α * K + α * (2 * K) + Real.exp Y * ((1 + K) * (1 + K) * S)) := by
    rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine (mul_le_of_le_one_left (nrm_nonneg _) (by linarith)).trans ((hBt _).trans (mul_le_mul_of_nonneg_left b1 hK))
  have b3 : nrm L ((α : ℂ) • (Bsᵀ *ᵥ (Fm *ᵥ y))) ≤ α * (K * (2 * K)) := by
    rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg hα0]
    exact mul_le_mul_of_nonneg_left ((hBt _).trans (mul_le_mul_of_nonneg_left hFy hK)) hα0
  have b4 : nrm L ((α : ℂ) • (Cs *ᵥ f)) ≤ α * ((1 + k) * K) := by
    rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg hα0]; exact mul_le_mul_of_nonneg_left hCs hα0
  rw [e3]
  refine ((nrm_add _ _).trans (add_le_add ((nrm_sub _ _).trans (add_le_add ((nrm_add _ _).trans (add_le_add b4 b2)) b3)) hE2)).trans ?_
  rw [KC]
  exact chain_alg hα0 hS hK hCc hY (Nat.cast_nonneg k)

/-- **The weights** of the last stage. -/
theorem eta_frozen : nrm L ((toC ((rs m).B sh (t m)))ᵀ *ᵥ (fun x => ((rs m).p x : ℂ)) - (toC ((rs s).B sh (t s)))ᵀ *ᵥ (fun x => ((rs m).p x : ℂ))) ≤
    KC c C k Y * (e m + ∑ i ∈ Finset.Ico s m, ε i) := by
  have hK := h.recs.KK_nonneg k
  have hc := h.recs.fin.c0
  have hC := h.recs.fin.C0
  have hCc : 0 ≤ C / c := by positivity
  have hY : 1 ≤ Real.exp Y := Real.one_le_exp (by have := h.Yb; have := h.sum_nn e h.enn s (m + 1); linarith)
  have hS := h.sum_nn ε h.εnn s m
  obtain ⟨hα0, hα1⟩ := h.al h.le
  set p : Torus3D L → ℂ := fun x => ((rs m).p x : ℂ) with hp
  have hpn : ∀ x, ‖p x‖ = (rs m).p x := fun x => by rw [hp, Complex.norm_real, Real.norm_of_nonneg (h.recm.fin.p_nonneg x)]
  have h1 := (h.DBt_j h.le le_rfl).2 p fun x => (hpn x).le
  set S := ∑ i ∈ Finset.Ico s m, ε i
  set α := t m / t s
  have h2 : nrm L (toC ((rs m).F (t m)) *ᵥ p - p) ≤ e m * (C / c) := by
    refine nrm_torus_le (mul_nonneg (h.enn m) hCc) fun x => ?_
    have h3 : (toC ((rs m).F (t m)) *ᵥ p - p) x = ((∑ y, (rs m).F (t m) x y * (rs m).p y - (rs m).p x : ℝ) : ℂ) := by
      change (∑ y, ((rs m).F (t m) x y : ℂ) * ((rs m).p y : ℂ)) - ((rs m).p x : ℂ) = _
      push_cast; rfl
    rw [h3, Complex.norm_real, Real.norm_eq_abs]
    refine (h.recm.F_p x).trans (mul_le_mul_of_nonneg_left ?_ (h.enn m))
    by_cases hx : x ∈ (rs m).D
    · exact (h.recm.fin.p_bounds hx).2
    · rw [h.recm.fin.p_zero hx]; exact hCc
  have e1 : (toC ((rs m).B sh (t m)))ᵀ *ᵥ p - (toC ((rs s).B sh (t s)))ᵀ *ᵥ p =
      (toC (DB (rs m) (t m) α sh ((rs s).B sh (t s))))ᵀ *ᵥ p + ((1 - α : ℝ) : ℂ) • ((toC ((rs s).B sh (t s)))ᵀ *ᵥ (toC ((rs m).F (t m)) *ᵥ p - p)) := by
    rw [DB, toC_sub, toC_mul, toC_add, toC_smul, toC_smul, toC_one, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, ← toC_transpose ((rs m).F (t m)), h.recm.F_symm, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
    push_cast
    module
  rw [e1]
  have h3 : nrm L (((1 - α : ℝ) : ℂ) • ((toC ((rs s).B sh (t s)))ᵀ *ᵥ (toC ((rs m).F (t m)) *ᵥ p - p))) ≤ KK c C k * (e m * (C / c)) := by
    rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (nrm_nonneg _) (by linarith)).trans (((h.recs.opBs sh).2.2 _).trans (mul_le_mul_of_nonneg_left h2 hK))
  refine ((nrm_add _ _).trans (add_le_add h1 h3)).trans ?_
  rw [KC]
  exact chain_alg2 hS (h.enn m) hK hCc hY

end Chain

/-! ### The kernels without conjugation -/

/-- One stage for the squares. -/
structure SqStep (r r' : StageRec L) (t t' q ε : ℝ) {k : ℕ} (sh : Fin k → Shape) (V : Torus3D L → ℂ) : Prop where
  V1 : ∀ x, ‖V x‖ ≤ 1
  n2 : SemiLe L (r'.B' sh t' - (((q : ℝ) : ℂ) • (1 - ((1 - q : ℝ) : ℂ) • (r.K t * Matrix.diagonal V))⁻¹) * r.B' sh t) ε
  n3 : SemiLe L (r'.C' sh t' - (((q : ℝ) : ℂ) • r.C' sh t + ((1 - q : ℝ) : ℂ) • ((r.B' sh t)ᵀ * Matrix.diagonal V *
    (((q : ℝ) : ℂ) • (1 - ((1 - q : ℝ) : ℂ) • (r.K t * Matrix.diagonal V))⁻¹) * r.B' sh t))) ε

lemma SqStep.bounds {r r' : StageRec L} {t t' q ε c C e : ℝ} {k : ℕ} {sh : Fin k → Shape} {V : Torus3D L → ℂ} (h : SqStep r r' t t' q ε sh V)
    (hr : KRec r t c C e) (he : e ≤ 1 / 4) (hq : 3 / 4 ≤ q) (hq1 : q ≤ 1) (hK : Traces.OpNormLe (r.K t) e)
    {f : Torus3D L × Fin k → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    nrm L (r'.B' sh t' *ᵥ f) ≤ q * (1 + 2 * e) * nrm L (r.B' sh t *ᵥ f) + ε ∧
      nrm L (r'.C' sh t' *ᵥ f) ≤ q * nrm L (r.C' sh t *ᵥ f) + (1 - q) * (KK c C k * (2 * nrm L (r.B' sh t *ᵥ f))) + ε := by
  have he0 := hr.fin.e0
  have hw : 0 ≤ 1 - q := by linarith
  have hKK := hr.KK_nonneg k
  have hdiag : ∀ g : Torus3D L → ℂ, nrm L (Matrix.diagonal V *ᵥ g) ≤ nrm L g := fun g => nrm_mono fun x => by
    rw [Matrix.mulVec_diagonal, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h.V1 x)
  have hKo : ∀ g, nrm L (r.K t *ᵥ g) ≤ e * nrm L g := fun g => by
    have h1 := hK.2 g
    have h2 : ∀ g : Torus3D L → ℂ, Traces.vecNorm g = √(∑ i, ‖g i‖ ^ 2) := fun g => rfl
    rw [h2, h2] at h1
    rw [nrm, nrm, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (((L : ℝ) ^ 3)⁻¹))
    linarith
  have hA : OpB L (((1 - q : ℝ) : ℂ) • (r.K t * Matrix.diagonal V)) ((1 - q) * e) := by
    refine ⟨mul_nonneg hw he0, fun g => ?_⟩
    rw [Matrix.smul_mulVec, nrm_smul, Complex.norm_real, Real.norm_of_nonneg hw, mul_assoc, ← Matrix.mulVec_mulVec]
    exact mul_le_mul_of_nonneg_left ((hKo _).trans (mul_le_mul_of_nonneg_left (hdiag g) he0)) hw
  have hwe : (1 - q) * e ≤ 1 / 16 := by nlinarith
  have hinv := (inv_of_small hA (by linarith)).2
  set T := ((q : ℝ) : ℂ) • (1 - ((1 - q : ℝ) : ℂ) • (r.K t * Matrix.diagonal V))⁻¹ with hT
  have hi : (1 - (1 - q) * e)⁻¹ ≤ 1 + 2 * e := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have : (1 - q) * e ≤ e := mul_le_of_le_one_left he0 (by linarith)
    nlinarith
  have hTo : ∀ g, nrm L (T *ᵥ g) ≤ q * (1 + 2 * e) * nrm L g := fun g => by
    rw [hT, Matrix.smul_mulVec, nrm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hinv.2 g).trans (mul_le_mul_of_nonneg_right hi (nrm_nonneg _))) (by linarith)
  have hb := nrm_nonneg (L := L) (r.B' sh t *ᵥ f)
  constructor
  · have e1 : r'.B' sh t' *ᵥ f = T *ᵥ (r.B' sh t *ᵥ f) + (r'.B' sh t' - T * r.B' sh t) *ᵥ f := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, add_sub_cancel]
    rw [e1]
    exact (nrm_add _ _).trans (add_le_add (hTo _) ((semiLe_iff.1 h.n2).2 f hf))
  · have e1 : r'.C' sh t' *ᵥ f = ((q : ℝ) : ℂ) • (r.C' sh t *ᵥ f) + ((1 - q : ℝ) : ℂ) • ((r.B' sh t)ᵀ *ᵥ (Matrix.diagonal V *ᵥ (T *ᵥ (r.B' sh t *ᵥ f)))) +
        (r'.C' sh t' - (((q : ℝ) : ℂ) • r.C' sh t + ((1 - q : ℝ) : ℂ) • ((r.B' sh t)ᵀ * Matrix.diagonal V * T * r.B' sh t))) *ᵥ f := by
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec _ (r.C' sh t), Matrix.smul_mulVec _ (_ * _), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, add_sub_cancel]
    rw [e1]
    refine (nrm_add _ _).trans (add_le_add ((nrm_add _ _).trans (add_le_add ?_ ?_)) ((semiLe_iff.1 h.n3).2 f hf))
    · rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg hw]
      refine mul_le_mul_of_nonneg_left (((hr.opB' sh).2.2 _).trans (mul_le_mul_of_nonneg_left ((hdiag _).trans ((hTo _).trans ?_)) hKK)) hw
      exact mul_le_mul_of_nonneg_right (by nlinarith) hb

namespace Chain

variable {rs : ℕ → StageRec L} {t : ℕ → ℝ} {c C : ℝ} {e ε : ℕ → ℝ} {k : ℕ} {sh : Fin k → Shape} {s m : ℕ} {Y : ℝ}
  (h : Chain rs t c C e ε sh s m Y)
include h

/-- **The kernels without conjugation are small.** -/
theorem sq_small {V : ℕ → Torus3D L → ℂ} (hV : ∀ j, s ≤ j → j < m → SqStep (rs j) (rs (j + 1)) (t j) (t (j + 1)) (t (j + 1) / t j) (ε j) sh (V j))
    (hK : ∀ j, s ≤ j → j < m → Traces.OpNormLe ((rs j).K (t j)) (e j)) {f : Torus3D L × Fin k → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    nrm L ((rs m).C' sh (t m) *ᵥ f) ≤ 8 * (1 + k) * KC c C k Y * (√(t m / t s) + ∑ i ∈ Finset.Ico s m, ε i) := by
  have hKK := h.recs.KK_nonneg k
  have hc := h.recs.fin.c0
  have hC := h.recs.fin.C0
  have hCc : 0 ≤ C / c := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set K := KK c C k with hKd
  set X := Real.exp Y with hX
  -- the block `B'`
  have hB : ∀ j, s ≤ j → j ≤ m → nrm L ((rs j).B' sh (t j) *ᵥ f) ≤
      Real.exp (∑ i ∈ Finset.Ico s j, 2 * e i) * (K * (t j / t s) + ∑ i ∈ Finset.Ico s j, ε i) := by
    intro j hsj
    induction j, hsj using Nat.le_induction with
    | base =>
      intro _
      rw [div_self (h.tpos s).ne']
      simpa using nrm_torus_le (L := L) hKK fun x => by simpa using (h.recs.supB' sh).1.apply zero_le_one hf x
    | succ j hsj ih =>
      intro hj
      have hst := h.step j hsj (by omega)
      have h1 := ((hV j hsj (by omega)).bounds hst.k0 (h.e14 j) hst.q34 hst.q1 (hK j hsj (by omega)) hf).1
      have h2 := ih (by omega)
      rw [h.al_succ, Finset.sum_Ico_succ_top hsj, Finset.sum_Ico_succ_top hsj, Real.exp_add]
      set P := Real.exp (∑ i ∈ Finset.Ico s j, 2 * e i)
      have hP : 1 ≤ P := Real.one_le_exp (Finset.sum_nonneg fun i _ => by have := h.enn i; positivity)
      have hS : 0 ≤ ∑ i ∈ Finset.Ico s j, ε i := h.sum_nn ε h.εnn _ _
      have hq := hst.q34
      have hq1 := hst.q1
      have he := h.enn j
      have hx : 1 + 2 * e j ≤ Real.exp (2 * e j) := by linarith [Real.add_one_le_exp (2 * e j)]
      have hx1 : 1 ≤ Real.exp (2 * e j) := Real.one_le_exp (by positivity)
      have hα := (h.al hsj).1
      have hε := h.εnn j
      have hn := nrm_nonneg (L := L) ((rs j).B' sh (t j) *ᵥ f)
      refine h1.trans ?_
      calc _ ≤ t (j + 1) / t j * Real.exp (2 * e j) * (P * (K * (t j / t s) + ∑ i ∈ Finset.Ico s j, ε i)) + ε j := by gcongr
        _ = P * Real.exp (2 * e j) * (K * (t (j + 1) / t j * (t j / t s)) + t (j + 1) / t j * ∑ i ∈ Finset.Ico s j, ε i) + 1 * ε j := by ring
        _ ≤ P * Real.exp (2 * e j) * (K * (t (j + 1) / t j * (t j / t s)) + 1 * ∑ i ∈ Finset.Ico s j, ε i) + P * Real.exp (2 * e j) * ε j := by
          gcongr
          exact one_le_mul_of_one_le_of_one_le hP hx1
        _ = _ := by ring
  have hB' : ∀ j, s ≤ j → j ≤ m → nrm L ((rs j).B' sh (t j) *ᵥ f) ≤ X * (K * (t j / t s) + ∑ i ∈ Finset.Ico s j, ε i) := fun j h1 h2 => by
    refine (hB j h1 h2).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (add_nonneg (mul_nonneg hKK (h.al h1).1) (h.sum_nn ε h.εnn _ _)))
    rw [← Finset.mul_sum]
    have h3 : ∑ i ∈ Finset.Ico s j, e i ≤ ∑ i ∈ Finset.Ico s (m + 1), e i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega)) fun i _ _ => h.enn i
    have := h.Yb; have := h.sum_nn e h.enn s (m + 1)
    linarith
  have hX1 : 1 ≤ X := Real.one_le_exp (by have := h.Yb; have := h.sum_nn e h.enn s (m + 1); linarith)
  -- the block `C'`
  set A := 8 * (1 + k) * (X * (1 + K) ^ 2) with hA
  have hAC : ∀ j, s ≤ j → j ≤ m → nrm L ((rs j).C' sh (t j) *ᵥ f) ≤ A * (√(t j / t s) + ∑ i ∈ Finset.Ico s j, ε i) := by
    intro j hsj
    induction j, hsj using Nat.le_induction with
    | base =>
      intro _
      rw [div_self (h.tpos s).ne', Real.sqrt_one, Finset.Ico_self, Finset.sum_empty, add_zero, mul_one]
      refine (nrm_label_le (L := L) hKK fun x => by simpa using (h.recs.supC' sh).1.apply zero_le_one hf x).trans ?_
      rw [hA]; exact sq_alg0 hk hKK hX1
    | succ j hsj ih =>
      intro hj
      have hst := h.step j hsj (by omega)
      have h1 := ((hV j hsj (by omega)).bounds hst.k0 (h.e14 j) hst.q34 hst.q1 (hK j hsj (by omega)) hf).2
      have h2 := ih (by omega)
      have h3 := hB' j hsj (by omega)
      rw [h.al_succ, Finset.sum_Ico_succ_top hsj, Real.sqrt_mul (by linarith [hst.q34])]
      exact sq_alg hst.q34 hst.q1 (h.al hsj).1 (h.al hsj).2 (h.sum_nn ε h.εnn _ _) (h.εnn j) hk hKK hX1 h1 h2 h3
  refine (hAC m h.le le_rfl).trans ?_
  have hS := h.sum_nn ε h.εnn s m
  have : A ≤ 8 * (1 + k) * KC c C k Y := by
    rw [hA, KC, ← hKd, ← hX]; exact sq_alg1 hk hKK hCc hX1
  exact mul_le_mul_of_nonneg_right this (by positivity)

end Chain

end

end Anderson3D.Diffu
