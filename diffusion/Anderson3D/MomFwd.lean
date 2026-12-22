import Anderson3D.MomThmADef
import Anderson3D.MomWeight
import Anderson3D.MsdLocStage

/-!
# The Green kernel of the chain at one stage boundary, in the form of Proposition 5

Moment proof, step 17, for the kernel `kerSt` and the weight `rhoT` of `GroupStep`.

* `Coup st`: every active site is coupled.
* `ker_row`: rows of `kerSt`; `ker_con`: `kerSt` with the weight `(1 - α) |A|²` is a contraction.
* `mass_series`: the partial sums without weight are at most a constant times the volume.
* **`fwd_le`**: `R ^ p fwdSt ≤ K ^ p (R ^ p N + p ^ p Rn ^ p N + p ^ p (m + 1) ^ (p + 1) α⁻¹ R ^ p momSt)`, with `Rn² α t_0 t = 2`. `K` depends on the
  constants of the band only.
-/

namespace Anderson3D.MomRun

open scoped BigOperators Matrix
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools
open Anderson3D.Multiscale
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens

noncomputable section

/-! ## One legal state -/

section State

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}

lemma ker_nn (ht : 0 ≤ st.t) (i l : Torus3D H.L) : 0 ≤ kerSt st i l := by
  unfold kerSt; split_ifs <;> positivity

lemma ker_off_left {i : Torus3D H.L} (hi : i ∉ st.activeSet) (l) : kerSt st i l = 0 := by
  unfold kerSt; exact ite_eq_right fun h => hi h.1

lemma ker_off_right {l : Torus3D H.L} (hl : l ∉ st.activeSet) (i) : kerSt st i l = 0 := by
  unfold kerSt; exact ite_eq_right fun h => hl h.2

/-- The kernel with the moduli at both ends is `fullF`. -/
lemma conj_ker : (conjK (fun x => ‖st.siteA x‖) (kerSt st)).submatrix (↑) (↑) = fullF st := by
  ext x y
  change ‖st.siteA x.1‖ * kerSt st x.1 y.1 * ‖st.siteA y.1‖ = _
  unfold kerSt fullF
  rw [ite_eq_left ⟨x.2, y.2⟩]; ring

/-- Lower bound of `siteP`. -/
def plo (P : ScaleParams) : ℝ := P.c_r / P.C_A
/-- Upper bound of `siteP`. -/
def phi (P : ScaleParams) : ℝ := P.C_r / P.c_A

lemma CA_pos (P : ScaleParams) : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
lemma plo_pos (P : ScaleParams) : 0 < plo P := div_pos P.hcr_pos (CA_pos P)

lemma site_plo (hleg : LegalStageBoundary P H η st) {i} (hi : i ∈ st.activeSet) : plo P ≤ st.siteP i := by
  have hp := _root_.Anderson3D.OrdinaryTile.GapAPre.entryPorts (three_le_L H) hleg
  exact abs_le_of_sq_le_sq' (hp.p_lo i hi) (hp.p_pos i hi).le |>.2

lemma site_phi (hleg : LegalStageBoundary P H η st) {i} (hi : i ∈ st.activeSet) : st.siteP i ≤ phi P :=
  (_root_.Anderson3D.OrdinaryTile.GapAPre.entryPorts (three_le_L H) hleg).p_hi i hi

/-- **Rows of the kernel.** -/
lemma ker_row (hleg : LegalStageBoundary P H η st) (hc : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled)
    (hε : P.C_r ^ 2 * st.t ≤ 1) (i : Torus3D H.L) : ∑ l, kerSt st i l ≤ 2 * phi P / (P.c_A ^ 2 * plo P) := by
  have hA := P.hcA_pos
  have hp0 := plo_pos P
  have hphi : 0 < phi P := hp0.trans_le (by
    unfold plo phi
    exact div_le_div₀ (P.hcr_pos.le.trans P.hcr_le) P.hcr_le hA P.hcA_le)
  by_cases hi : i ∈ st.activeSet
  · rw [sum_sub (A := st.activeSet) fun l hl => ker_off_right hl i]
    have h1 := fullF_row hleg hc ⟨i, hi⟩
    have h2 : ∀ l : {x // x ∈ st.activeSet}, P.c_A ^ 2 * plo P * kerSt st i l ≤ fullF st ⟨i, hi⟩ l * st.siteP l.1 := fun l => by
      have g1 := (hleg.A_bounds i hi).1
      have g2 := (hleg.A_bounds l.1 l.2).1
      have g3 := site_plo hleg l.2
      have e : fullF st ⟨i, hi⟩ l * st.siteP l.1 = ‖st.siteA i‖ * ‖st.siteA l.1‖ * st.siteP l.1 * kerSt st i l := by
        unfold fullF kerSt; rw [ite_eq_left ⟨hi, l.2⟩]; ring
      rw [e, sq]
      refine mul_le_mul_of_nonneg_right ?_ (ker_nn (legal_t hleg).le _ _)
      gcongr
    have h3 : P.c_A ^ 2 * plo P * ∑ l : {x // x ∈ st.activeSet}, kerSt st i l ≤ 2 * phi P := by
      rw [mul_sum]
      refine (sum_le_sum fun l _ => h2 l).trans (h1.trans ?_)
      have g4 := site_phi hleg hi
      have g5 : 0 ≤ st.siteP i := hp0.le.trans (site_plo hleg hi)
      nlinarith
    rw [le_div_iff₀ (by positivity)]; linarith
  · rw [sum_eq_zero fun l _ => ker_off_left hi l]; positivity

/-- The vector of the contraction. -/
def vSt (st : GlobalStageState H.L) (x : Torus3D H.L) : ℝ := if x ∈ st.activeSet then st.siteP x / ‖st.siteA x‖ else 1

/-- **The contraction at a boundary.** -/
lemma ker_con (hleg : LegalStageBoundary P H η st) (hc : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 2 * (P.C_r ^ 2 * st.t) ≤ α) :
    Con (kerSt st * Matrix.diagonal fun x => (1 - α) * ‖st.siteA x‖ ^ 2) (vSt st) (α / 2) := by
  have ht := (legal_t hleg).le
  have hA : ∀ x ∈ st.activeSet, 0 < ‖st.siteA x‖ := fun x hx => P.hcA_pos.trans_le (hleg.A_bounds x hx).1
  have hp : ∀ x ∈ st.activeSet, 0 < st.siteP x := fun x hx => (plo_pos P).trans_le (site_plo hleg hx)
  refine ⟨fun i j => ?_, fun i => ?_, by linarith, fun i => ?_⟩
  · rw [Matrix.mul_diagonal]
    exact mul_nonneg (ker_nn ht i j) (mul_nonneg (by linarith) (sq_nonneg _))
  · unfold vSt; split_ifs with h
    · exact div_pos (hp i h) (hA i h)
    · exact one_pos
  · simp only [Matrix.mul_diagonal]
    by_cases hi : i ∈ st.activeSet
    · rw [sum_sub (A := st.activeSet) fun l hl => by rw [ker_off_right hl i]; ring]
      have h1 := fullF_row hleg hc ⟨i, hi⟩
      have hAi := hA i hi
      have e : ∑ l : {x // x ∈ st.activeSet}, kerSt st i l * ((1 - α) * ‖st.siteA l.1‖ ^ 2) * vSt st l =
          (1 - α) / ‖st.siteA i‖ * ∑ l, fullF st ⟨i, hi⟩ l * st.siteP l.1 := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        unfold vSt fullF kerSt
        rw [ite_eq_left ⟨hi, l.2⟩, ite_eq_left l.2]
        have := (hA l.1 l.2).ne'
        have := hAi.ne'
        field_simp
      rw [e]
      have h2 : 0 ≤ (1 - α) / ‖st.siteA i‖ := div_nonneg (by linarith) hAi.le
      refine (mul_le_mul_of_nonneg_left h1 h2).trans ?_
      have e2 : vSt st i = st.siteP i / ‖st.siteA i‖ := by unfold vSt; exact ite_eq_left hi
      have e3 : (1 - α) / ‖st.siteA i‖ * ((1 + P.C_r ^ 2 * st.t) * st.siteP i) =
          ((1 - α) * (1 + P.C_r ^ 2 * st.t)) * (st.siteP i / ‖st.siteA i‖) := by ring
      rw [e2, e3]
      refine mul_le_mul_of_nonneg_right ?_ (div_pos (hp i hi) hAi).le
      have h5 : 0 ≤ P.C_r ^ 2 * st.t := mul_nonneg (sq_nonneg _) ht
      nlinarith
    · have h0 : ∑ j, kerSt st i j * ((1 - α) * ‖st.siteA j‖ ^ 2) * vSt st j = 0 :=
        sum_eq_zero fun l _ => by rw [ker_off_left hi l]; ring
      rw [h0]
      unfold vSt; rw [ite_eq_right hi]; linarith

/-- Powers of a kernel with bounded rows against a vector. -/
lemma pow_row {V : Type*} [Fintype V] [DecidableEq V] {F : Matrix V V ℝ} {p : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ i j, 0 ≤ F i j)
    (h : ∀ i, ∑ j, F i j * p j ≤ c * p i) (k : ℕ) (i : V) : ∑ j, (F ^ k) i j * p j ≤ c ^ k * p i := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    have e : ∑ j, (F ^ (k + 1)) i j * p j = ∑ l, F i l * ∑ j, (F ^ k) l j * p j := by
      simp_rw [pow_succ', Matrix.mul_apply, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e]
    calc _ ≤ ∑ l, F i l * (c ^ k * p l) := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ih l) (hF i l)
      _ = c ^ k * ∑ l, F i l * p l := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ c ^ k * (c * p i) := mul_le_mul_of_nonneg_left (h i) (pow_nonneg hc k)
      _ = _ := by ring

lemma pow_nn' {V : Type*} [Fintype V] [DecidableEq V] {F : Matrix V V ℝ} (hF : ∀ i j, 0 ≤ F i j) (k : ℕ) (i j : V) :
    0 ≤ (F ^ k) i j := Msd.pow_nn hF k i j

/-- **The partial sums without weight.** -/
lemma mass_series (hleg : LegalStageBoundary P H η st) (hc : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 2 * (P.C_r ^ 2 * st.t) ≤ α) (N : ℕ) :
    α * ∑ k ∈ range N, (1 - α) ^ k * ∑ x : {x // x ∈ st.activeSet}, ∑ y, (fullF st ^ (k + 1)) x y ≤
      4 * (phi P / plo P) * (H.L : ℝ) ^ 3 := by
  have ht := (legal_t hleg).le
  set ε := P.C_r ^ 2 * st.t with hεd
  have hε0 : 0 ≤ ε := mul_nonneg (sq_nonneg _) ht
  have hp0 := plo_pos P
  have hcard : (Fintype.card {x // x ∈ st.activeSet} : ℝ) ≤ (H.L : ℝ) ^ 3 := by
    rw [Fintype.card_coe]
    have h1 := card_le_univ st.activeSet
    rw [TraceBridge.card_torus3D] at h1
    exact_mod_cast h1
  have hphi0 : 0 < phi P := hp0.trans_le (by
    unfold plo phi
    exact div_le_div₀ (P.hcr_pos.le.trans P.hcr_le) P.hcr_le P.hcA_pos P.hcA_le)
  have h1 : ∀ k, ∑ x : {x // x ∈ st.activeSet}, ∑ y, (fullF st ^ (k + 1)) x y ≤ (1 + ε) ^ (k + 1) * (phi P / plo P * (H.L : ℝ) ^ 3) := fun k => by
    have h2 : ∀ x : {x // x ∈ st.activeSet}, ∑ y, (fullF st ^ (k + 1)) x y ≤ (1 + ε) ^ (k + 1) * (phi P / plo P) := fun x => by
      have h3 := pow_row (by linarith) (fullF_nn ht) (fullF_row hleg hc) (k + 1) x
      have h4 : plo P * ∑ y, (fullF st ^ (k + 1)) x y ≤ (1 + ε) ^ (k + 1) * phi P := by
        rw [mul_sum]
        refine (sum_le_sum fun y _ => ?_).trans (h3.trans (mul_le_mul_of_nonneg_left (site_phi hleg x.2) (by positivity)))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (site_plo hleg y.2) (pow_nn' (fullF_nn ht) _ _ _)
      rw [← mul_div_assoc, le_div_iff₀ hp0]; linarith
    refine (sum_le_sum fun x _ => h2 x).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    have h5 : 0 ≤ (1 + ε) ^ (k + 1) * (phi P / plo P) := by positivity
    calc _ ≤ (H.L : ℝ) ^ 3 * ((1 + ε) ^ (k + 1) * (phi P / plo P)) := mul_le_mul_of_nonneg_right hcard h5
      _ = _ := by ring
  set W := phi P / plo P * (H.L : ℝ) ^ 3 with hW
  have hW0 : 0 ≤ W := by positivity
  have h6 : ∀ k, (1 - α) ^ k * ∑ x : {x // x ∈ st.activeSet}, ∑ y, (fullF st ^ (k + 1)) x y ≤ (1 - α / 2) ^ k * (2 * W) := fun k => by
    refine (mul_le_mul_of_nonneg_left (h1 k) (pow_nonneg (by linarith) k)).trans ?_
    have e : (1 - α) ^ k * ((1 + ε) ^ (k + 1) * W) = ((1 - α) * (1 + ε)) ^ k * ((1 + ε) * W) := by rw [pow_succ, mul_pow]; ring
    rw [e]
    refine mul_le_mul (pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith) k)
      (mul_le_mul_of_nonneg_right (by linarith) hW0) (by positivity) (pow_nonneg (by linarith) k)
  have h7 : α * ∑ k ∈ range N, (1 - α / 2) ^ k ≤ 2 := by
    have h8 := geom_sum_mul_neg (1 - α / 2) N
    rw [sub_sub_cancel] at h8
    have h9 : 0 ≤ (1 - α / 2) ^ N := pow_nonneg (by linarith) N
    linarith
  calc _ ≤ α * ∑ k ∈ range N, (1 - α / 2) ^ k * (2 * W) := mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => h6 k) hα0.le
    _ = α * (∑ k ∈ range N, (1 - α / 2) ^ k) * (2 * W) := by rw [← sum_mul]; ring
    _ ≤ 2 * (2 * W) := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = _ := by rw [hW]; ring

/-- The distance part of the moment. -/
lemma dist_mom (ht : 0 ≤ st.t) {Rw : ℝ} (hRw : 0 < Rw) (p : ℕ) :
    ∑ i, ∑ l, dT H.L i l ^ p * kerSt st i l ≤ Rw ^ p * momSt st Rw p := by
  unfold momSt
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  unfold rhoT rhoW
  have h0 := ker_nn (st := st) ht i l
  have e : Rw ^ p * ((1 + (dT H.L i l / Rw) ^ p) * kerSt st i l) = Rw ^ p * kerSt st i l + dT H.L i l ^ p * kerSt st i l := by
    rw [div_pow]; field_simp
  rw [e]
  have := mul_nonneg (pow_pos hRw p).le h0
  linarith

/-- With `B` the active set the kernel is its own restriction. -/
lemma pot_off {b : Torus3D H.L → ℝ} (h : IsUnit (1 - kerSt st * Matrix.diagonal b)) {i j : Torus3D H.L}
    (hij : ¬(i ∈ st.activeSet ∧ j ∈ st.activeSet)) : pot (kerSt st) b i j = 0 := by
  have e : boxK st.activeSet (kerSt st) = kerSt st := by
    ext x y
    unfold boxK
    split_ifs with h
    · rfl
    · unfold kerSt; rw [ite_eq_right h]
  have h1 := pot_box_off (B := st.activeSet) (M := kerSt st) (b := b) (by rw [e]; exact h) hij
  rwa [e] at h1

/-- **From a bound of the weighted partial sums to `fwdSt`.** -/
lemma fwd_of_series (hleg : LegalStageBoundary P H η st) (hc : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled) {α Rw X : ℝ}
    (hRw : 0 < Rw) (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 2 * (P.C_r ^ 2 * st.t) ≤ α) (p : ℕ)
    (hX : ∀ N : ℕ, α * ∑ k ∈ range N, (1 - α) ^ k * ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet},
      rhoT H.L Rw p x y * (fullF st ^ (k + 1)) x y ≤ X) : fwdSt st α Rw p ≤ (P.c_A ^ 2)⁻¹ * X := by
  have ht := (legal_t hleg).le
  have hcon := ker_con hleg hc hα0 hα1 hε
  have hA := P.hcA_pos
  have hCA := CA_pos P
  have hρ : ∀ i l, 0 ≤ rhoT H.L Rw p i l := fun i l => by
    unfold rhoT rhoW; have := dT_met.nn i l; positivity
  have hp0 := plo_pos P
  have h1 := pot_le_of_series (a := fun x => ‖st.siteA x‖) (g := rhoT H.L Rw p) (lo := min 1 (plo P / P.C_A)) (up := max 1 (phi P / P.c_A))
    hcon (by linarith) (lt_min one_pos (by positivity)) (fun x => by
      unfold vSt; split_ifs with h
      · exact (min_le_right _ _).trans (div_le_div₀ (hp0.le.trans (site_plo hleg h)) (site_plo hleg h)
          (hA.trans_le (hleg.A_bounds x h).1) (hleg.A_bounds x h).2.1)
      · exact min_le_left _ _) (fun x => by
      unfold vSt; split_ifs with h
      · exact (div_le_div₀ ((hp0.le.trans (site_plo hleg h)).trans (site_phi hleg h)) (site_phi hleg h) hA
          (hleg.A_bounds x h).1).trans (le_max_right _ _)
      · exact le_max_left _ _) (ker_nn ht) (X := X) (fun N => by
      refine le_trans (le_of_eq ?_) (hX N)
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [sum_sub_pow (A := st.activeSet) (fun x hx y => by unfold conjK; rw [ker_off_left hx]; ring)
        (fun y hy x => by unfold conjK; rw [ker_off_right hy]; ring), conj_ker])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (inv_pos.2 (pow_pos hA 2)).le)
  unfold fwdSt
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hα0.le
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  by_cases hil : i ∈ st.activeSet ∧ l ∈ st.activeSet
  · have h2 := hcon.pot_nn (ker_nn ht) i l
    have h3 : P.c_A ^ 2 ≤ ‖st.siteA i‖ * ‖st.siteA l‖ := by
      rw [sq]; exact mul_le_mul (hleg.A_bounds i hil.1).1 (hleg.A_bounds l hil.2).1 hA.le (norm_nonneg _)
    set q := pot (kerSt st) (fun x => (1 - α) * ‖st.siteA x‖ ^ 2) i l
    have e : (P.c_A ^ 2)⁻¹ * (rhoT H.L Rw p i l * (‖st.siteA i‖ * q * ‖st.siteA l‖)) =
        ((‖st.siteA i‖ * ‖st.siteA l‖) / P.c_A ^ 2) * (rhoT H.L Rw p i l * q) := by ring
    rw [e]
    exact le_mul_of_one_le_left (mul_nonneg (hρ i l) h2) ((one_le_div (pow_pos hA 2)).2 h3)
  · rw [pot_off hcon.unit hil]; simp

end State

/-! ## The run -/

/-- The weight constant of the exponential in `run_chain_full`. -/
def kap (P : ScaleParams) : ℝ := (4 * (KJ P + 1))⁻¹

lemma KJ_nn (P : ScaleParams) : 0 ≤ KJ P := by
  have e1 := P.hcbroad_pos
  have e2 := P.hcbroad_pos.trans_le P.hcbroad_le
  unfold KJ; positivity

lemma kap_spec (P : ScaleParams) : 0 < kap P ∧ kap P ≤ 1 ∧ kap P * KJ P ≤ 1 / 4 := by
  have h := KJ_nn P
  have h1 : 0 < 4 * (KJ P + 1) := by linarith
  refine ⟨inv_pos.2 h1, inv_le_one_of_one_le₀ (by linarith), ?_⟩
  unfold kap
  rw [inv_mul_eq_div, div_le_iff₀ h1]; linarith

/-- First fixed factor of `Kf`. -/
def Kf₁ (P : ScaleParams) : ℝ := (P.c_A ^ 2)⁻¹ * (4 * (phi P / plo P))
/-- Second fixed factor of `Kf`. -/
def Kf₂ (P : ScaleParams) : ℝ := (P.c_A ^ 2)⁻¹ * ((plo P ^ 2)⁻¹ * (192 * (phi P ^ 2 * (1 + P.C_A ^ 2))))
/-- The constant of `fwd_le`. -/
def Kf (P : ScaleParams) : ℝ := (1 + Kf₁ P + Kf₂ P) * (72 / kap P)

/-- The constant depends on the band only. -/
lemma Kf_ref {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} (z z' : Hz k) : Kf z.P = Kf z'.P := rfl

lemma phi_pos (P : ScaleParams) : 0 < phi P := (plo_pos P).trans_le (by
  unfold plo phi
  exact div_le_div₀ (P.hcr_pos.le.trans P.hcr_le) P.hcr_le P.hcA_pos P.hcA_le)

lemma Kf₁_nn (P : ScaleParams) : 0 ≤ Kf₁ P := by
  have := plo_pos P; have := phi_pos P; have := P.hcA_pos; unfold Kf₁; positivity
lemma Kf₂_nn (P : ScaleParams) : 0 ≤ Kf₂ P := by
  have := plo_pos P; have := phi_pos P; have := P.hcA_pos; unfold Kf₂; positivity
lemma Kf_ge (P : ScaleParams) : 1 ≤ 72 / kap P := by
  obtain ⟨h0, h1, -⟩ := kap_spec P
  rw [le_div_iff₀ h0]; linarith
lemma Kf_one (P : ScaleParams) : 1 ≤ Kf P := by
  have := Kf₁_nn P; have := Kf₂_nn P
  exact one_le_mul_of_one_le_of_one_le (by linarith) (Kf_ge P)

lemma const_pow {c c' x : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x) (hc' : 1 + c ≤ c') {p : ℕ} (hp : 1 ≤ p) : c * x ^ p ≤ (c' * x) ^ p := by
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : c' ^ 1 ≤ c' ^ p := pow_le_pow_right₀ (by linarith) hp
  rw [_root_.pow_one] at h1; linarith

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

lemma sum_lin {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] (F : A → B → ℝ) (f : ι → A → B → ℝ) (a b c : ℝ) :
    ∑ x, ∑ y, (F x y + a * (b * (c * ∑ i, f i x y))) = ∑ x, ∑ y, F x y + a * (b * (c * ∑ i, ∑ x, ∑ y, f i x y)) := by
  have e : ∑ i, ∑ x, ∑ y, f i x y = ∑ x, ∑ y, ∑ i, f i x y := by
    rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
  rw [e]
  simp_rw [sum_add_distrib, ← mul_sum]

set_option maxHeartbeats 1600000 in
/-- **The chain bound at a boundary of the run**, for the observables of `GroupStep`. -/
theorem fwd_le (R : Rows k) (z : Hz k) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) (ht : z.H.clock n ≤ 1 / 1000) {E : ℝ}
    (hE : E ∈ Set.Ioo z.P.u z.P.v) (hc : E ∉ ((runR R z ω n hn).cuts : Set ℝ))
    (hcoup : ∀ i ∈ ((runR R z ω n hn).state E).activeSet, (((runR R z ω n hn).state E).site i).kind = .coupled)
    {α Rn Rw : ℝ} (hα0 : 0 < α) (hα : α ≤ 1) (hαt : 2 * (z.P.C_r ^ 2 * z.H.clock n) ≤ α)
    (hR : 0 < Rn) (hRb : α / 2 * Rn ^ 2 * (z.H.clock 0 * z.H.clock n) = 1) (hRL : Rn ≤ z.H.L) {m : ℕ} (hm : (z.H.L : ℝ) ≤ 2 ^ m * Rn)
    (hRw : 0 < Rw) {p : ℕ} (hp : 1 ≤ p) :
    let st := (runR R z ω n hn).state E
    Rw ^ p * fwdSt st α Rw p ≤ Kf z.P ^ p * (Rw ^ p * (z.H.L : ℝ) ^ 3 + (p : ℝ) ^ p * Rn ^ p * (z.H.L : ℝ) ^ 3 +
      (p : ℝ) ^ p * ((m : ℝ) + 1) ^ (p + 1) * α⁻¹ * (Rw ^ p * momSt st Rw p)) := by
  intro st
  have hb0 := ((runR R z ω n hn).buf.1.1 E hE hc).1.buf
  have hleg := hb0.legal
  have hst : st.t = z.H.clock n := by
    change ((runR R z ω n hn).state E).t = _
    rw [hleg.t_eq, hb0.stage_eq]
  have ht0 := (legal_t hleg).le
  obtain ⟨hκ0, hκ1, hκJ⟩ := kap_spec z.P
  have hplo := plo_pos z.P
  have hphi := phi_pos z.P
  have hcA := z.P.hcA_pos
  have hCA := CA_pos z.P
  have hN0 : (0 : ℝ) ≤ (z.H.L : ℝ) ^ 3 := by positivity
  have hcard : (Fintype.card {x // x ∈ st.activeSet} : ℝ) ≤ (z.H.L : ℝ) ^ 3 := by
    rw [Fintype.card_coe]
    have h1 := card_le_univ st.activeSet
    rw [TraceBridge.card_torus3D] at h1
    exact_mod_cast h1
  set Mo := Rw ^ p * momSt st Rw p with hMo
  have hdm := dist_mom (st := st) ht0 hRw p
  have hdm0 : 0 ≤ ∑ i, ∑ l, dT z.H.L i l ^ p * kerSt st i l :=
    sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (pow_nonneg (dT_met.nn i l) p) (ker_nn ht0 i l)
  have hMo0 : 0 ≤ Mo := hdm0.trans hdm
  -- the chain bound for the six functions
  set Y : ℝ := 6 * (2 ^ p * (p : ℝ) ^ p * (4 / kap z.P) ^ p * (16 / 3 * Rn ^ p * (phi z.P ^ 2 * (z.H.L : ℝ) ^ 3) +
        ((m : ℝ) + 1) ^ (p + 1) * (10 / 3 * α⁻¹ * (phi z.P ^ 2 * z.P.C_A ^ 2 * Mo)))) with hY
  have hchain : ∀ (i : Fin 3 × Bool) (N : ℕ), α * ∑ j ∈ range N, (1 - α) ^ j * ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet},
        st.siteP x.1 * (fullF st ^ (j + 1)) x y * st.siteP y.1 * |cfn i y.1 - cfn i x.1| ^ p ≤ Y := by
    intro i N
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h := run_chain_full (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω n hn ht hE hc
      hcoup hα0 hα hαt hR hRb hRL (cfn_nn i) (cfn_stp i) (fun x y => (cfn_le i x y).trans hm) hκ0 hκ1 hκJ q N
    refine h.trans ?_
    rw [hY]
    have e1 : ∑ x : {x // x ∈ st.activeSet}, st.siteP x.1 ^ 2 ≤ phi z.P ^ 2 * (z.H.L : ℝ) ^ 3 := by
      refine (sum_le_sum fun x _ => pow_le_pow_left₀ (hplo.le.trans (site_plo hleg x.2)) (site_phi hleg x.2) 2).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hcard (sq_nonneg _)
    have e2 : ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet},
        st.siteP x.1 * fullF st x y * st.siteP y.1 * |cfn i y.1 - cfn i x.1| ^ (q + 1) ≤ phi z.P ^ 2 * z.P.C_A ^ 2 * Mo := by
      have e3 : ∀ x y : {x // x ∈ st.activeSet}, st.siteP x.1 * fullF st x y * st.siteP y.1 * |cfn i y.1 - cfn i x.1| ^ (q + 1) ≤
          phi z.P ^ 2 * z.P.C_A ^ 2 * (dT z.H.L x y ^ (q + 1) * kerSt st x y) := fun x y => by
        have g1 := site_phi hleg x.2
        have g2 := site_phi hleg y.2
        have g3 := (hleg.A_bounds x.1 x.2).2.1
        have g4 := (hleg.A_bounds y.1 y.2).2.1
        have g5 := hplo.le.trans (site_plo hleg x.2)
        have g6 := hplo.le.trans (site_plo hleg y.2)
        have g7 := ker_nn ht0 x.1 y.1
        have e4 : st.siteP x.1 * fullF st x y * st.siteP y.1 * |cfn i y.1 - cfn i x.1| ^ (q + 1) =
            (st.siteP x.1 * st.siteP y.1) * (‖st.siteA x.1‖ * ‖st.siteA y.1‖) * (|cfn i y.1 - cfn i x.1| ^ (q + 1) * kerSt st x y) := by
          unfold fullF kerSt; rw [ite_eq_left ⟨x.2, y.2⟩]; ring
        rw [e4, sq, sq]
        have g8 := pow_le_pow_left₀ (abs_nonneg _) (cfn_dist i x.1 y.1) (q + 1)
        gcongr
      refine (sum_le_sum fun x _ => sum_le_sum fun y _ => e3 x y).trans ?_
      simp_rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hdm) (by positivity)
      rw [sum_sub (A := st.activeSet) fun x hx => sum_eq_zero fun y _ => by rw [ker_off_left hx, mul_zero]]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_sub (A := st.activeSet) fun y hy => by rw [ker_off_right hy, mul_zero]]
    have e5 : ((q + 1).factorial : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ (q + 1) := by exact_mod_cast Nat.factorial_le_pow (q + 1)
    have e6 : (2 : ℝ) ^ q ≤ 2 ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ q)
    have e7 : 0 < 4 / kap z.P := by positivity
    have e8 : 0 ≤ ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet},
        st.siteP x.1 * fullF st x y * st.siteP y.1 * |cfn i y.1 - cfn i x.1| ^ (q + 1) :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (mul_nonneg (hplo.le.trans (site_plo hleg x.2))
        (fullF_nn ht0 x y)) (hplo.le.trans (site_plo hleg y.2))) (by positivity)
    have e9 : 0 ≤ ∑ x : {x // x ∈ st.activeSet}, st.siteP x.1 ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have e10 : 0 < α⁻¹ := inv_pos.2 hα0
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul e6 e5 (by positivity) (by positivity)) (by positivity)
    · exact add_le_add (mul_le_mul_of_nonneg_left e1 (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) (by positivity))
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  -- the weighted partial sums
  have hser : ∀ N : ℕ, α * ∑ j ∈ range N, (1 - α) ^ j * ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet},
      rhoT z.H.L Rw p x y * (fullF st ^ (j + 1)) x y ≤
        4 * (phi z.P / plo z.P) * (z.H.L : ℝ) ^ 3 + (Rw ^ p)⁻¹ * (9 ^ p * ((plo z.P ^ 2)⁻¹ * (6 * Y))) := by
    intro N
    have hw : ∀ (j : ℕ) (x y : {x // x ∈ st.activeSet}), rhoT z.H.L Rw p x y * (fullF st ^ (j + 1)) x y ≤
        (fullF st ^ (j + 1)) x y + (Rw ^ p)⁻¹ * (9 ^ p * ((plo z.P ^ 2)⁻¹ * ∑ i : Fin 3 × Bool,
          st.siteP x.1 * (fullF st ^ (j + 1)) x y * st.siteP y.1 * |cfn i y.1 - cfn i x.1| ^ p)) := fun j x y => by
      have g0 := pow_nn' (fullF_nn ht0) (j + 1) x y
      set G := (fullF st ^ (j + 1)) x y
      have g1 : 1 ≤ (plo z.P ^ 2)⁻¹ * (st.siteP x.1 * st.siteP y.1) := by
        rw [inv_mul_eq_div, one_le_div (by positivity), sq]
        exact mul_le_mul (site_plo hleg x.2) (site_plo hleg y.2) hplo.le (hplo.le.trans (site_plo hleg x.2))
      have g2 := dT_pow_le x.1 y.1 p
      have g3 : 0 ≤ ∑ i : Fin 3 × Bool, |cfn i y.1 - cfn i x.1| ^ p := sum_nonneg fun _ _ => by positivity
      have e : ∑ i : Fin 3 × Bool, st.siteP x.1 * G * st.siteP y.1 * |cfn i y.1 - cfn i x.1| ^ p =
          st.siteP x.1 * st.siteP y.1 * G * ∑ i : Fin 3 × Bool, |cfn i y.1 - cfn i x.1| ^ p := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [e]
      unfold rhoT rhoW
      rw [div_pow, add_mul, one_mul]
      refine add_le_add le_rfl ?_
      calc _ = (Rw ^ p)⁻¹ * (dT z.H.L x.1 y.1 ^ p * G) := by rw [div_eq_inv_mul]; ring
        _ ≤ (Rw ^ p)⁻¹ * (9 ^ p * (∑ i : Fin 3 × Bool, |cfn i y.1 - cfn i x.1| ^ p) * G) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g2 g0) (by positivity)
        _ ≤ (Rw ^ p)⁻¹ * ((9 ^ p * (∑ i : Fin 3 × Bool, |cfn i y.1 - cfn i x.1| ^ p) * G) * ((plo z.P ^ 2)⁻¹ * (st.siteP x.1 * st.siteP y.1))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) g1) (by positivity)
        _ = _ := by ring
    have hs : ∀ j, ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet}, rhoT z.H.L Rw p x y * (fullF st ^ (j + 1)) x y ≤
        (∑ x : {x // x ∈ st.activeSet}, ∑ y, (fullF st ^ (j + 1)) x y) + (Rw ^ p)⁻¹ * (9 ^ p * ((plo z.P ^ 2)⁻¹ * ∑ i : Fin 3 × Bool,
          ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet},
            st.siteP x.1 * (fullF st ^ (j + 1)) x y * st.siteP y.1 * |cfn i y.1 - cfn i x.1| ^ p)) := fun j => by
      exact (sum_le_sum fun x _ => sum_le_sum fun y _ => hw j x y).trans (le_of_eq (sum_lin _ _ _ _ _))
    calc _ ≤ α * ∑ j ∈ range N, (1 - α) ^ j * _ := mul_le_mul_of_nonneg_left
          (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hs j) (pow_nonneg (by linarith) j)) hα0.le
      _ = α * ∑ j ∈ range N, (1 - α) ^ j * (∑ x : {x // x ∈ st.activeSet}, ∑ y, (fullF st ^ (j + 1)) x y) +
          (Rw ^ p)⁻¹ * (9 ^ p * ((plo z.P ^ 2)⁻¹ * ∑ i : Fin 3 × Bool, α * ∑ j ∈ range N, (1 - α) ^ j *
            ∑ x : {x // x ∈ st.activeSet}, ∑ y : {x // x ∈ st.activeSet},
            st.siteP x.1 * (fullF st ^ (j + 1)) x y * st.siteP y.1 * |cfn i y.1 - cfn i x.1| ^ p)) := by
        simp_rw [mul_add, sum_add_distrib]
        rw [mul_add]
        congr 1
        rw [← mul_sum (univ : Finset (Fin 3 × Bool)), sum_comm (s := (univ : Finset (Fin 3 × Bool)))]
        simp_rw [← mul_sum (univ : Finset (Fin 3 × Bool)), mul_sum (range N)]
        exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
        refine add_le_add (mass_series hleg hcoup hα0 hα (by rw [hst]; exact hαt) N) ?_
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) (by positivity)
        refine (sum_le_sum fun i _ => hchain i N).trans (le_of_eq ?_)
        simp
  have hfin := fwd_of_series hleg hcoup hRw hα0 hα (by rw [hst]; exact hαt) p hser
  have hRp : 0 < Rw ^ p := pow_pos hRw p
  refine (mul_le_mul_of_nonneg_left hfin hRp.le).trans ?_
  -- constants
  have hk1 := Kf₁_nn z.P
  have hk2 := Kf₂_nn z.P
  have hx := Kf_ge z.P
  have c1 : Kf₁ z.P ≤ Kf z.P ^ p := by
    have := const_pow (c := Kf₁ z.P) (c' := 1 + Kf₁ z.P + Kf₂ z.P) hk1 hx (by linarith) hp
    refine le_trans (le_mul_of_one_le_right hk1 (one_le_pow₀ hx)) this
  have c2 : Kf₂ z.P * (72 / kap z.P) ^ p ≤ Kf z.P ^ p :=
    const_pow (c := Kf₂ z.P) (c' := 1 + Kf₁ z.P + Kf₂ z.P) hk2 hx (by linarith) hp
  have hα' : 0 < α⁻¹ := inv_pos.2 hα0
  set U := (p : ℝ) ^ p * Rn ^ p * (z.H.L : ℝ) ^ 3 with hU
  set W := (p : ℝ) ^ p * ((m : ℝ) + 1) ^ (p + 1) * α⁻¹ * Mo with hW
  have hU0 : 0 ≤ U := by positivity
  have hW0 : 0 ≤ W := by positivity
  have e1 : Rw ^ p * ((z.P.c_A ^ 2)⁻¹ * (4 * (phi z.P / plo z.P) * (z.H.L : ℝ) ^ 3 + (Rw ^ p)⁻¹ * (9 ^ p * ((plo z.P ^ 2)⁻¹ * (6 * Y))))) =
      Kf₁ z.P * (Rw ^ p * (z.H.L : ℝ) ^ 3) + (z.P.c_A ^ 2)⁻¹ * (9 ^ p * ((plo z.P ^ 2)⁻¹ * (6 * Y))) := by
    unfold Kf₁; field_simp
  have e2 : (z.P.c_A ^ 2)⁻¹ * (9 ^ p * ((plo z.P ^ 2)⁻¹ * (6 * Y))) ≤ Kf₂ z.P * (72 / kap z.P) ^ p * (U + W) := by
    have e3 : (72 / kap z.P) ^ p = 9 ^ p * (2 ^ p * (4 / kap z.P) ^ p) := by rw [← mul_pow, ← mul_pow]; congr 1; ring
    have e4 : Y = 2 ^ p * (4 / kap z.P) ^ p * (phi z.P ^ 2 * (32 * U + 20 * z.P.C_A ^ 2 * W)) := by rw [hY, hU, hW]; ring
    have e5 : (z.P.c_A ^ 2)⁻¹ * (9 ^ p * ((plo z.P ^ 2)⁻¹ * (6 * Y))) = (z.P.c_A ^ 2)⁻¹ * (plo z.P ^ 2)⁻¹ * (9 ^ p * (2 ^ p * (4 / kap z.P) ^ p)) *
        phi z.P ^ 2 * (192 * U + 120 * z.P.C_A ^ 2 * W) := by rw [e4]; ring
    have e6 : Kf₂ z.P * (72 / kap z.P) ^ p * (U + W) = (z.P.c_A ^ 2)⁻¹ * (plo z.P ^ 2)⁻¹ * (9 ^ p * (2 ^ p * (4 / kap z.P) ^ p)) *
        phi z.P ^ 2 * (192 * (1 + z.P.C_A ^ 2) * (U + W)) := by rw [e3]; unfold Kf₂; ring
    rw [e5, e6]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have g1 : 0 ≤ z.P.C_A ^ 2 * U := by positivity
    have g2 : 0 ≤ z.P.C_A ^ 2 * W := by positivity
    linarith
  rw [e1]
  have e7 := mul_le_mul_of_nonneg_right c1 (mul_nonneg hRp.le hN0)
  have e8 := mul_le_mul_of_nonneg_right c2 (add_nonneg hU0 hW0)
  rw [mul_add, mul_add]
  rw [mul_add] at e8
  linarith

end

end Anderson3D.MomRun
