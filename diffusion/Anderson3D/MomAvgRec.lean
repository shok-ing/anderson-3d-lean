import Anderson3D.MomAvgComp
import Anderson3D.MsdMask
import Anderson3D.AugSweepBad

/-!
# Step 27: rows of the resolvent through the recursion along the first coordinate

* `ham_edge`, `ham_row`, `ham_symm`: the Hamiltonian of the torus.
* `rec_col`: one step of the recursion.
* `local_rec`: a site whose component has radius `< Y` is a combination of sites outside the mask, with total weight `K ^ (Y + 2)`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open Anderson3D.TraceBridge
open scoped BigOperators ComplexOrder

open private torus_nn_resolvent_col_eq torusHam3D_transpose from Anderson3D.TraceOrliczBridge

noncomputable section

variable {L : ℕ} [NeZero L] {σ : ℝ}

lemma ham_symm (η : Torus3D L → Bool) : (torusHam3DOf L σ η)ᵀ = torusHam3DOf L σ η := by
  rw [torusHam3DOf_eq_torusHam3D]; exact torusHam3D_transpose L σ _

lemma ham_herm (η : Torus3D L → Bool) : (torusHam3DOf L σ η).IsHermitian := by
  rw [torusHam3DOf_eq_torusHam3D]; exact Operator.torusHam3D_isHermitian _ _ _

lemma ham_off (η : Torus3D L → Bool) {a b : Torus3D L} (h : a ≠ b) : torusHam3DOf L σ η a b = -Operator.torusAdj3D L a b := by
  simp [torusHam3DOf, torusPot3DOf, h]

lemma ham_edge (η : Torus3D L → Bool) (a b : Torus3D L) (h : a ≠ b) (h0 : torusHam3DOf L σ η a b ≠ 0) :
    (torusGeo L).d a b ≤ 1 := by
  rw [ham_off η h, neg_ne_zero, Operator.torusAdj3D] at h0
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hb : b = a - Operator.torusStep L k := by by_contra hne; exact hk (ite_eq_right hne)
  have h1 : ∀ i, ResetGeom.zmodDist (a i) (b i) ≤ (unitStep3D k i).natAbs := fun i => by
    have e : b i = a i + ((-(unitStep3D k i) : ℤ) : ZMod L) := by
      rw [hb]; simp only [Operator.torusStep, Pi.sub_apply]; push_cast; exact sub_eq_add_neg _ _
    rw [e]
    refine (AugSweep.zmodDist_cast_le _ _).trans (le_of_eq (Int.natAbs_neg _))
  change ∑ i, ResetGeom.zmodDist (a i) (b i) ≤ 1
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  fin_cases k <;> decide

lemma ham_row (η : Torus3D L → Bool) (a : Torus3D L) :
    ∑ b, (if b ≠ a then ‖torusHam3DOf L σ η b a‖ else 0) ≤ 6 := by
  have hs : ∀ b, torusHam3DOf L σ η b a = torusHam3DOf L σ η a b := fun b => congrFun (congrFun (ham_symm η) a) b
  have h1 : ∀ b, (if b ≠ a then ‖torusHam3DOf L σ η b a‖ else 0) ≤ ∑ k : Fin 6, if b = a - Operator.torusStep L k then (1 : ℝ) else 0 := by
    intro b
    split_ifs with h
    · rw [hs, ham_off η h.symm, norm_neg, Operator.torusAdj3D]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      split_ifs <;> simp
    · exact sum_nonneg fun k _ => by split_ifs <;> norm_num
  refine (sum_le_sum fun b _ => h1 b).trans (le_of_eq ?_)
  rw [sum_comm]; simp

/-! ### The recursion -/

/-- Lag of a step in the first coordinate. -/
def lag (k : Fin 6) : ℕ := if k = 1 then 2 else 1

lemma step_lag (i : Torus3D L) (k : Fin 6) : (i + torusDirectedStep L k) 0 = i 0 + ((lag k : ℕ) : ZMod L) := by
  fin_cases k <;> simp [torusDirectedStep, lag]

lemma step_dist (i : Torus3D L) (k : Fin 6) : (torusGeo L).d i (i + torusDirectedStep L k) ≤ 2 := by
  set v : Fin 6 → Fin 3 → ℤ := ![![1, 0, 0], ![2, 0, 0], ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1]] with hv
  have e : ∀ j, torusDirectedStep L k j = ((v k j : ℤ) : ZMod L) := fun j => by
    fin_cases k <;> fin_cases j <;> simp [torusDirectedStep, hv]
  have h1 : ∀ j, ResetGeom.zmodDist (i j) ((i + torusDirectedStep L k) j) ≤ (v k j).natAbs := fun j => by
    rw [Pi.add_apply, e j]; exact AugSweep.zmodDist_cast_le _ _
  change ∑ j, ResetGeom.zmodDist (i j) ((i + torusDirectedStep L k) j) ≤ 2
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [hv]; fin_cases k <;> decide

lemma rec_col (η : Torus3D L → Bool) (E t : ℝ) {R : Matrix (Torus3D L) (Torus3D L) ℂ}
    (hR : (torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • 1) * R = 1) :
    ∃ δ : Torus3D L → ℂ, (∀ j, ‖δ j‖ ≤ |σ| + |E| + |t|) ∧ ∀ i x, i + torusDirectedStep L 0 ≠ x →
      R i x = δ (i + torusDirectedStep L 0) * R (i + torusDirectedStep L 0) x -
        (R (i + torusDirectedStep L 1) x + R (i + torusDirectedStep L 2) x + R (i + torusDirectedStep L 3) x +
          R (i + torusDirectedStep L 4) x + R (i + torusDirectedStep L 5) x) := by
  have h1 : (Operator.torusHam3D L σ (extendTorus L η) - (E : ℂ) • 1 - Matrix.diagonal fun _ => Complex.I * (t : ℂ)) * R = 1 := by
    have e : (Matrix.diagonal fun _ => Complex.I * (t : ℂ) : Matrix (Torus3D L) (Torus3D L) ℂ) = (Complex.I * (t : ℂ)) • 1 := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]; congr 1; funext i; simp
    rw [e, sub_sub, ← add_smul, ← torusHam3DOf_eq_torusHam3D]; exact hR
  refine ⟨fun j => ((σ * Anderson3D.signVal (extendTorus L η (Operator.torusRep L j)) - E : ℝ) : ℂ) - Complex.I * t, fun j => ?_,
    fun i x hx => ?_⟩
  · refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp))
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add_left (le_of_eq ?_) _)
    rw [abs_mul]; unfold Anderson3D.signVal; split_ifs <;> simp
  · have h2 := torus_nn_resolvent_col_eq L σ (extendTorus L η) E (fun _ => Complex.I * (t : ℂ)) R h1 x i
    dsimp only at h2
    rw [ite_eq_right hx, sub_zero] at h2
    exact h2

/-- **Coefficients of the recursion inside one component.** -/
theorem rec_coeff {T : Torus3D L → Prop} {x₀ : Torus3D L} {Y : ℕ} (hY : compRad (torusGeo L) T x₀ < Y) (hL : 2 * (Y + 2) ≤ L)
    {R : Matrix (Torus3D L) (Torus3D L) ℂ} {δ : Torus3D L → ℂ} {K₀ : ℝ} (hδ : ∀ j, ‖δ j‖ ≤ K₀)
    (hrec : ∀ i x, i + torusDirectedStep L 0 ≠ x →
      R i x = δ (i + torusDirectedStep L 0) * R (i + torusDirectedStep L 0) x -
        (R (i + torusDirectedStep L 1) x + R (i + torusDirectedStep L 2) x + R (i + torusDirectedStep L 3) x +
          R (i + torusDirectedStep L 4) x + R (i + torusDirectedStep L 5) x)) :
    ∀ n a u, a + n = Y + 2 → u 0 = x₀ 0 + ((a : ℕ) : ZMod L) → (torusGeo L).d x₀ u ≤ 2 * a →
      (u ∈ comp (torusGeo L) T x₀ ∨ ¬ T u) →
      ∃ g : Torus3D L → ℂ, (∀ b, g b ≠ 0 → ¬ T b ∧ (torusGeo L).d x₀ b ≤ 2 * (Y + 2)) ∧ ∑ b, ‖g b‖ ≤ (K₀ + 5) ^ n ∧
        ∀ l, 2 * (Y + 2) < (torusGeo L).d x₀ l → R u l = ∑ b, g b * R b l := by
  have hK : 0 ≤ K₀ := (norm_nonneg _).trans (hδ x₀)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a u han hu hd hcase
    by_cases hT : T u
    · have hc : u ∈ comp (torusGeo L) T x₀ := hcase.resolve_right (not_not.2 hT)
      have h1 := (comp_dist hc).trans_lt hY
      have h2 : a ≤ (torusGeo L).d x₀ u := by
        have h3 : ResetGeom.zmodDist (x₀ 0) (u 0) = a := by
          rw [hu]; exact ResetGeom.zmodDist_add_natCast (x₀ 0) (by omega)
        rw [← h3]
        exact single_le_sum (f := fun i => ResetGeom.zmodDist (x₀ i) (u i)) (fun _ _ => Nat.zero_le _) (mem_univ 0)
      have hlag : ∀ k, 1 ≤ lag k ∧ lag k ≤ 2 := fun k => by unfold lag; split_ifs <;> omega
      have hch : ∀ k : Fin 6, ∃ g : Torus3D L → ℂ, (∀ b, g b ≠ 0 → ¬ T b ∧ (torusGeo L).d x₀ b ≤ 2 * (Y + 2)) ∧
          ∑ b, ‖g b‖ ≤ (K₀ + 5) ^ (n - 1) ∧
          ∀ l, 2 * (Y + 2) < (torusGeo L).d x₀ l → R (u + torusDirectedStep L k) l = ∑ b, g b * R b l := fun k => by
        have h4 := hlag k
        have h5 := step_dist u k
        have h6 := (torusGeo L).tri x₀ u (u + torusDirectedStep L k)
        obtain ⟨g, g1, g2, g3⟩ := ih (n - lag k) (by omega) (a + lag k) (u + torusDirectedStep L k) (by omega)
          (by rw [step_lag, hu]; push_cast; ring) (by omega)
          (by
            by_cases h7 : T (u + torusDirectedStep L k)
            · exact Or.inl (comp_step hc h7 (by omega))
            · exact Or.inr h7)
        exact ⟨g, g1, g2.trans (pow_le_pow_right₀ (by linarith) (by omega)), g3⟩
      choose g g1 g2 g3 using hch
      refine ⟨fun b => δ (u + torusDirectedStep L 0) * g 0 b - (g 1 b + g 2 b + g 3 b + g 4 b + g 5 b), fun b hb => ?_, ?_, fun l hl => ?_⟩
      · by_contra hcon
        have h8 : ∀ k, g k b = 0 := fun k => not_not.1 fun h => hcon (g1 k b h)
        exact hb (by simp [h8])
      · have h9 : ∀ b, ‖δ (u + torusDirectedStep L 0) * g 0 b - (g 1 b + g 2 b + g 3 b + g 4 b + g 5 b)‖ ≤
            K₀ * ‖g 0 b‖ + (‖g 1 b‖ + ‖g 2 b‖ + ‖g 3 b‖ + ‖g 4 b‖ + ‖g 5 b‖) := fun b => by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hδ _) (norm_nonneg _)
          · refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
            exact norm_add_le _ _
        refine (sum_le_sum fun b _ => h9 b).trans ?_
        simp only [sum_add_distrib, ← mul_sum]
        have e : (K₀ + 5) ^ n = (K₀ + 5) ^ (n - 1) * (K₀ + 5) := by rw [← pow_succ]; congr 1; omega
        rw [e]
        linarith [g2 1, g2 2, g2 3, g2 4, g2 5, mul_le_mul_of_nonneg_left (g2 0) hK]
      · have h10 : u + torusDirectedStep L 0 ≠ l := fun e => by
          have h5 := step_dist u 0
          have h6 := (torusGeo L).tri x₀ u (u + torusDirectedStep L 0)
          rw [e] at h6 h5; omega
        rw [hrec u l h10, g3 0 l hl, g3 1 l hl, g3 2 l hl, g3 3 l hl, g3 4 l hl, g3 5 l hl]
        simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_sum, mul_assoc]
    · refine ⟨fun b => if b = u then 1 else 0, fun b hb => ?_, ?_, fun l _ => by simp⟩
      · have e : b = u := by by_contra h; exact hb (ite_eq_right h)
        rw [e]; exact ⟨hT, by omega⟩
      · have : ∀ b, ‖(if b = u then (1 : ℂ) else 0)‖ = if b = u then 1 else 0 := fun b => by split_ifs <;> simp
        simp only [this, sum_ite_eq', mem_univ, ↓reduceIte]
        exact one_le_pow₀ (by linarith)

open Classical in
/-- Sites with a component of radius `< Y`. -/
def fineS (T : Torus3D L → Prop) (Y : ℕ) : Finset (Torus3D L) := univ.filter fun x => compRad (torusGeo L) T x < Y

/-- **Sites with small components**, at the cost of an exponential of the radius. -/
theorem local_rec (T : Torus3D L → Prop) {Y : ℕ} (hL : 2 * (Y + 2) ≤ L) (η : Torus3D L → Bool) (E t : ℝ)
    {R : Matrix (Torus3D L) (Torus3D L) ℂ} (hR : (torusHam3DOf L σ η - ((E : ℂ) + Complex.I * t) • 1) * R = 1)
    {K : ℝ} (hK : |σ| + |E| + |t| + 5 ≤ K) :
    ∃ A, Local R (offM T) (torusGeo L).d A (fineS T Y) ((2 * (2 * (Y + 2) : ℕ) + 1) ^ 3 * K ^ (Y + 2)) (2 * (Y + 2)) := by
  obtain ⟨δ, hδ, hrec⟩ := rec_col η E t hR
  have hK1 : 1 ≤ K := by linarith [abs_nonneg σ, abs_nonneg E, abs_nonneg t]
  have h : ∀ x : Torus3D L, ∃ g : Torus3D L → ℂ, (∀ b, g b ≠ 0 → ¬ T b ∧ (torusGeo L).d x b ≤ 2 * (Y + 2)) ∧
      ∑ b, ‖g b‖ ≤ K ^ (Y + 2) ∧ (compRad (torusGeo L) T x < Y → ∀ l, 2 * (Y + 2) < (torusGeo L).d x l → R x l = ∑ b, g b * R b l) := by
    intro x
    by_cases hx : compRad (torusGeo L) T x < Y
    · obtain ⟨g, g1, g2, g3⟩ := rec_coeff hx hL hδ hrec (Y + 2) 0 x (by omega) (by simp) (by rw [(torusGeo L).self])
        (by by_cases hT : T x; exacts [Or.inl (comp_self hT), Or.inr hT])
      exact ⟨g, g1, g2.trans (pow_le_pow_left₀ (by positivity) hK _), fun _ => g3⟩
    · exact ⟨0, fun b hb => absurd rfl hb, by simp only [Pi.zero_apply, norm_zero, sum_const_zero]; positivity, fun h => absurd h hx⟩
  choose A a1 a2 a3 using h
  have hp : (0 : ℝ) < K ^ (Y + 2) := by positivity
  have hent : ∀ x b, ‖A x b‖ ≤ K ^ (Y + 2) := fun x b =>
    (single_le_sum (f := fun b => ‖A x b‖) (fun b _ => norm_nonneg _) (mem_univ b)).trans (a2 x)
  refine ⟨A, fun x b h => ⟨mem_offM.2 (a1 x b h).1, (a1 x b h).2⟩, fun x hx l hl => a3 x (mem_filter.1 hx).2 l hl, fun x => ?_, fun b => ?_⟩
  · refine (a2 x).trans (le_mul_of_one_le_left hp.le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (2 * (Y + 2))])))
  · have e : ∑ x, ‖A x b‖ = ∑ x ∈ univ.filter (fun x => (torusGeo L).d b x ≤ 2 * (Y + 2)), ‖A x b‖ := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rfl
      · exact not_not.1 fun h3 => h (by rw [(torusGeo L).symm]; exact (a1 x b (norm_ne_zero_iff.1 h3)).2)
    rw [e]
    refine (sum_le_sum fun x _ => hent x b).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    exact_mod_cast (torusGeo L).ball b (2 * (Y + 2))

end

end Anderson3D.Msd
