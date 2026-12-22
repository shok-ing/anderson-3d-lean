import Anderson3D.BdryPoly
import Anderson3D.BdryCompact
import Anderson3D.DensSample

/-!
# One sample: a Green entry is a function with few cells plus weakly small terms

One horizon, one sample of signs and seeds, two sites `x, y` off the masks of the path length `n`, with all sites near
them off the masks of the freezing index `l`. By `path_two` with the frozen labels,
`f - R_xy = Σ_{w, w'} b_{w w'} (U - R)_{x+w, y+w'}` over pairs of active sites, where `f` is the same expansion with the
entries of the endpoint inverse `U`, and the `b_{w w'}` are piecewise polynomials with few cells.

* `uE` : entry of the endpoint inverse with both ends active.
* **`sample_split`** : `f` is bounded, has the cell approximation up to the last stage of the horizon, and the identity holds.
  All constants depend on `σ`, `n`, the number `T` of frozen cells and the constants of the run only.
-/

namespace Anderson3D.Bdry

open scoped BigOperators Matrix
open Set MeasureTheory Filter Topology
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator Anderson3D.Dens
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Entry of the endpoint inverse with the stored damping, zero unless both ends are active. -/
def uE (Rh : Horizon L) (σ t : ℝ) (η : Torus3D L → Bool) (a : Rh.Aux) (E : ℝ) (p q : Torus3D L) : ℂ :=
  if p ∈ Rh.A η a E ∧ q ∈ Rh.A η a E then (Rh.endOp σ t η a E)⁻¹ p q else 0

lemma res_mul (σ : ℝ) (η : Torus3D L → Bool) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    (torusHam3DOf L σ η - zt t E • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) * torusRes3DOf L σ η (zt t E) = 1 := by
  have h := (R_inv (torusHam_herm L σ η) E ht).1
  rw [dres_R_eq] at h
  have e : torusHam3DOf L σ η - zt t E • (1 : Matrix (Torus3D L) (Torus3D L) ℂ) =
      torusHam3DOf L σ η - (E : ℂ) • 1 - Matrix.diagonal fun _ => Complex.I * (t : ℂ) := by
    unfold zt
    rw [sub_sub, add_smul, Matrix.smul_one_eq_diagonal (Complex.I * (t : ℂ))]
  rw [e]; exact h

lemma res_symm (σ : ℝ) (η : Torus3D L → Bool) (z : ℂ) : (torusRes3DOf L σ η z)ᵀ = torusRes3DOf L σ η z := by
  unfold torusRes3DOf
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, torusHam_symm, Matrix.transpose_smul, Matrix.transpose_one]

lemma so2_congr {A A' : Finset (Torus3D L)} {d : Torus3D L → ℂ} {k : ℕ} {x y : Torus3D L}
    (hx : ∀ w ∈ reach L k, (x + w ∈ A ↔ x + w ∈ A')) (hy : ∀ w ∈ reach L k, (y + w ∈ A ↔ y + w ∈ A')) :
    so2 A d k x y = so2 A' d k x y := by
  unfold so2
  rw [so_congr y k x hx]
  refine congrArg (· + _) (Finset.sum_congr rfl fun w _ => ?_)
  rw [co_congr (x + w) k x hx, so_congr (x + w) k y hy]

/-- Sum over pairs of near sites. -/
lemma sum_pair_le {k : ℕ} {f : Torus3D L → Torus3D L → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w ∈ reach L k, ∀ w' ∈ reach L k, ‖f w w'‖ ≤ c) :
    ‖∑ w ∈ reach L k, ∑ w' ∈ reach L k, f w w'‖ ≤ 7 ^ k * (7 ^ k * c) := by
  have hcard : ((reach L k).card : ℝ) ≤ 7 ^ k := by exact_mod_cast card_reach_le (L := L) k
  have h1 : ∀ w ∈ reach L k, ‖∑ w' ∈ reach L k, f w w'‖ ≤ 7 ^ k * c := fun w hw => by
    refine (norm_sum_le_of_le _ (h w hw)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hc
  refine (norm_sum_le_of_le _ h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem sample_split (σ : ℝ) (n T : ℕ) {u v e B C K ρ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (he : ∀ E ∈ Ioo u v, |E| ≤ e) (huv : u < v) :
    ∃ (N : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ (L : ℕ) [NeZero L] (Rh : Horizon L) (C_W t : ℝ) (l j₀ st : ℕ), Rh.Bounds C_W →
      0 < t → t ≤ 1 → Rh.Certified u v n → Rh.Frozen u v l T → ∀ (η : Torus3D L → Bool) (a : Rh.Aux) (x y : Torus3D L),
      (∀ p q, ∀ᵐ E ∂(volume.restrict (Ioo u v)), ‖uE Rh σ t η a E p q‖ ≤ B) →
      (∀ p q, p ∉ Rh.mask l η a → q ∉ Rh.mask l η a → ∀ j, j₀ ≤ j → j < st → ∃ (S : Finset ℝ) (g : ℝ → ℂ),
        (S.card : ℝ) ≤ Real.exp (K * (1 + (j : ℝ)) ^ 3) ∧ (∀ E E', SameCell S E E' → g E = g E') ∧
        ∀ᵐ E ∂(volume.restrict (Ioo u v)), ‖uE Rh σ t η a E p q - g E‖ ≤ C * ρ ^ j) →
      x ∉ Rh.mask n η a → y ∉ Rh.mask n η a → (∀ w ∈ reach L n, x + w ∉ Rh.mask l η a) →
      (∀ w ∈ reach L n, y + w ∉ Rh.mask l η a) →
      ∃ (f : ℝ → ℂ) (S : Finset ℝ) (b : Torus3D L → Torus3D L → ℝ → ℂ), BddOn f u v M ∧
        CellUpTo f u v K (-Real.log ρ) M N j₀ st ∧ S.card ≤ 2 * 7 ^ n * T ∧ (∀ w w', CellPoly S N M (b w w')) ∧
        ∀ᵐ E ∂(volume.restrict (Ioo u v)), f E - torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) x y =
          ∑ w ∈ reach L n, ∑ w' ∈ reach L n,
            b w w' E * Rh.wdiff σ t η a (fun i => i + (y + w' - (x + w))) E (x + w) := by
  classical
  obtain ⟨N, K₂, hK₂, hpoly⟩ := two_poly σ n (B + C) (by positivity)
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he ((u + v) / 2) ⟨by linarith, by linarith⟩)
  set Q : ℝ := polyB N K₂ e with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; unfold polyB; positivity
  set M : ℝ := 2 * 7 ^ n * T + 7 ^ n * 7 ^ n + 7 ^ n * (7 ^ n * (Q * C)) + (7 ^ n * (7 ^ n * (Q * B)) + Q) + K₂ with hM
  have q1 : 0 ≤ 2 * 7 ^ n * (T : ℝ) := by positivity
  have q2 : 0 ≤ (7 : ℝ) ^ n * 7 ^ n := by positivity
  have q3 : 0 ≤ (7 : ℝ) ^ n * (7 ^ n * (Q * C)) := by positivity
  have q4 : 0 ≤ (7 : ℝ) ^ n * (7 ^ n * (Q * B)) := by positivity
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  refine ⟨N, M, hM0, fun L _ Rh C_W t l j₀ st hBd ht ht1 hCe hFr η a x y hU hstep hxn hyn hxl hyl => ?_⟩
  -- the frozen labels
  set Af := Rh.Af l η a with hAf
  choose Sc hSc1 hSc2 using hFr.cells η a
  set S : Finset ℝ := (reach L n).biUnion (fun w => Sc (x + w)) ∪ (reach L n).biUnion (fun w => Sc (y + w)) with hS
  have hcardN : (reach L n).card ≤ 7 ^ n := card_reach_le (L := L) n
  have hScard : S.card ≤ 2 * 7 ^ n * T := by
    have h1 : ∀ z, ((reach L n).biUnion (fun w => Sc (z + w))).card ≤ 7 ^ n * T := fun z =>
      (Finset.card_biUnion_le_card_mul _ _ T fun w _ => hSc1 _).trans (Nat.mul_le_mul_right T hcardN)
    refine (Finset.card_union_le _ _).trans ((add_le_add (h1 x) (h1 y)).trans (le_of_eq ?_))
    ring
  have hlx : LabCell S Af n x := fun w hw E E' hE => (hSc2 (x + w) E E' fun p hp =>
    hE p (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨w, hw, hp⟩))).1
  have hly : LabCell S Af n y := fun w hw E E' hE => (hSc2 (y + w) E E' fun p hp =>
    hE p (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hw, hp⟩))).1
  obtain ⟨p1, p2⟩ := hpoly L η t S Af x y ht.le ht1 hlx hly
  set d : ℝ → Torus3D L → ℂ := fun E => dg σ η (zt t E) with hd
  set b : Torus3D L → Torus3D L → ℝ → ℂ := fun w w' E =>
    co (Af E) (d E) n x (x + w) * co (Af E) (d E) n y (y + w') with hb
  set f : ℝ → ℂ := fun E => (∑ w ∈ reach L n, ∑ w' ∈ reach L n, b w w' E * uE Rh σ t η a E (x + w) (y + w')) +
    so2 (Af E) (d E) n x y with hf
  have hso : CellPoly S N K₂ fun E => so2 (Af E) (d E) n x y := by
    have h := p2 S (fun _ _ _ => 0) (Finset.Subset.refl S) (fun _ _ _ _ _ _ _ => rfl)
      (fun _ _ _ => by rw [norm_zero]; positivity)
    simpa using h
  have hbQ : ∀ w w', ∀ E ∈ Ioo u v, ‖b w w' E‖ ≤ Q := fun w w' E hE => (p1 w w').bdd (he E hE)
  have hid : ∀ᵐ E ∂(volume.restrict (Ioo u v)), f E - torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) x y =
      ∑ w ∈ reach L n, ∑ w' ∈ reach L n,
        b w w' E * Rh.wdiff σ t η a (fun i => i + (y + w' - (x + w))) E (x + w) := by
    filter_upwards [hCe η a, hFr.close η a] with E h1 h2
    have gx : x ∈ torusGoodSet L (Rh.A η a E) n := by
      by_contra h; exact hxn (h1 (Finset.mem_compl.2 h))
    have gy : y ∈ torusGoodSet L (Rh.A η a E) n := by
      by_contra h; exact hyn (h1 (Finset.mem_compl.2 h))
    have cx : ∀ w ∈ reach L n, (x + w ∈ Rh.A η a E ↔ x + w ∈ Af E) := fun w hw => (h2 _ (hxl w hw)).1
    have cy : ∀ w ∈ reach L n, (y + w ∈ Rh.A η a E ↔ y + w ∈ Af E) := fun w hw => (h2 _ (hyl w hw)).1
    have h3 := path_two σ η (res_mul σ η ht E) (res_symm σ η _) gx gy
    rw [so2_congr cx cy] at h3
    change f E - torusRes3DOf L σ η (zt t E) x y = _
    rw [h3, hf]
    dsimp only
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [co_congr (x + w) n x cx, co_congr (y + w') n y cy, ← mul_sub]
    refine congrArg (b w w' E * ·) ?_
    have e1 : x + w + (y + w' - (x + w)) = y + w' := add_sub_cancel _ _
    unfold uE Horizon.wdiff
    simp only [e1]
    split_ifs
    · rfl
    · exact sub_zero _
  have hUall : ∀ᵐ E ∂(volume.restrict (Ioo u v)), ∀ p q, ‖uE Rh σ t η a E p q‖ ≤ B :=
    ae_all_iff.2 fun p => ae_all_iff.2 fun q => hU p q
  refine ⟨f, S, b, ⟨?_, ?_⟩, ?_, hScard, fun w w' => (p1 w w').mono (Finset.Subset.refl S) le_rfl
    (by rw [hM]; linarith), hid⟩
  · -- measurability
    have hRc : AEStronglyMeasurable (fun E : ℝ => torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) x y)
        (volume.restrict (Ioo u v)) := by
      have h : Continuous fun E : ℝ => dres (torusHam3DOf L σ η) (fun _ => Complex.I * (t : ℂ)) E x y :=
        dres_continuous (torusHam_herm L σ η) (fun _ => by simpa using ht) _ _
      simp only [dres_R_eq] at h
      exact h.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun E : ℝ => torusRes3DOf L σ η ((E : ℂ) + Complex.I * (t : ℂ)) x y +
        ∑ w ∈ reach L n, ∑ w' ∈ reach L n, b w w' E * Rh.wdiff σ t η a (fun i => i + (y + w' - (x + w))) E (x + w))
        (volume.restrict (Ioo u v)) := by
      refine hRc.add (Finset.aestronglyMeasurable_fun_sum _ fun w _ => Finset.aestronglyMeasurable_fun_sum _ fun w' _ => ?_)
      exact ((p1 w w').aesm (by linarith) huv.le).mul (Horizon.wdiff_measurable hBd ht η a _ _).aestronglyMeasurable
    refine h2.congr (hid.mono fun E hE => ?_)
    dsimp only
    rw [← hE]; ring
  · -- bound
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hUall, ae_restrict_mem measurableSet_Ioo] with E h1 hE
    refine (norm_add_le _ _).trans ((add_le_add (sum_pair_le (c := Q * B) (by positivity) fun w _ w' _ => ?_)
      (hso.bdd (he E hE))).trans ?_)
    · rw [norm_mul]; exact mul_le_mul (hbQ w w' E hE) (h1 _ _) (norm_nonneg _) hQ0
    · rw [hM]; linarith
  · -- approximation
    intro j hj hjs
    have hex : ∀ w w', ∃ (S' : Finset ℝ) (g : ℝ → ℂ), w ∈ reach L n → w' ∈ reach L n →
        (S'.card : ℝ) ≤ Real.exp (K * (1 + (j : ℝ)) ^ 3) ∧ (∀ E E', SameCell S' E E' → g E = g E') ∧
        ∀ᵐ E ∂(volume.restrict (Ioo u v)), ‖uE Rh σ t η a E (x + w) (y + w') - g E‖ ≤ C * ρ ^ j := fun w w' => by
      by_cases hw : w ∈ reach L n
      · by_cases hw' : w' ∈ reach L n
        · obtain ⟨S', g, h⟩ := hstep _ _ (hxl w hw) (hyl w' hw') j hj hjs
          exact ⟨S', g, fun _ _ => h⟩
        · exact ⟨∅, 0, fun _ h => absurd h hw'⟩
      · exact ⟨∅, 0, fun h => absurd h hw⟩
    choose S' g hg using hex
    set G : Torus3D L → Torus3D L → ℝ → ℂ := fun w w' E => if ‖g w w' E‖ ≤ B + C then g w w' E else 0 with hG
    set S₂ : Finset ℝ := S ∪ (reach L n).biUnion fun w => (reach L n).biUnion fun w' => S' w w' with hS₂
    have hexp : 1 ≤ Real.exp (K * (1 + (j : ℝ)) ^ 3) := Real.one_le_exp (by positivity)
    have hGc : ∀ w ∈ reach L n, ∀ w' ∈ reach L n, ∀ E E', SameCell S₂ E E' → G w w' E = G w w' E' :=
      fun w hw w' hw' E E' hE => by
        have h1 := (hg w w' hw hw').2.1 E E' (hE.mono fun p hp => Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_biUnion.2 ⟨w', hw', hp⟩⟩))
        simp only [hG, h1]
    have hGB : ∀ w w' E, ‖G w w' E‖ ≤ B + C := fun w w' E => by
      simp only [hG]; split_ifs with h
      · exact h
      · rw [norm_zero]; positivity
    refine ⟨S₂, _, ?_, (p2 S₂ G Finset.subset_union_left hGc hGB).mono (Finset.Subset.refl _) le_rfl
      (by rw [hM]; linarith), ?_⟩
    · have hcard : ((reach L n).card : ℝ) ≤ 7 ^ n := by exact_mod_cast hcardN
      have h1 : ∀ w ∈ reach L n, ((((reach L n).biUnion fun w' => S' w w').card : ℕ) : ℝ) ≤
          7 ^ n * Real.exp (K * (1 + (j : ℝ)) ^ 3) := fun w hw => by
        have h2 : (((reach L n).biUnion fun w' => S' w w').card : ℝ) ≤ ∑ w' ∈ reach L n, ((S' w w').card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        refine h2.trans ((Finset.sum_le_sum fun w' hw' => (hg w w' hw hw').1).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      have h3 : (((reach L n).biUnion fun w => (reach L n).biUnion fun w' => S' w w').card : ℝ) ≤
          7 ^ n * (7 ^ n * Real.exp (K * (1 + (j : ℝ)) ^ 3)) := by
        have h2 : (((reach L n).biUnion fun w => (reach L n).biUnion fun w' => S' w w').card : ℝ) ≤
            ∑ w ∈ reach L n, (((reach L n).biUnion fun w' => S' w w').card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        refine h2.trans ((Finset.sum_le_sum h1).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      have h4 : (S₂.card : ℝ) ≤ S.card + (((reach L n).biUnion fun w => (reach L n).biUnion fun w' => S' w w').card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have h5 : (S.card : ℝ) ≤ 2 * 7 ^ n * T := by exact_mod_cast hScard
      have h6 : 2 * 7 ^ n * (T : ℝ) ≤ 2 * 7 ^ n * T * Real.exp (K * (1 + (j : ℝ)) ^ 3) := le_mul_of_one_le_right q1 hexp
      have h7 : (2 * 7 ^ n * (T : ℝ) + 7 ^ n * 7 ^ n) * Real.exp (K * (1 + (j : ℝ)) ^ 3) ≤
          M * Real.exp (K * (1 + (j : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (Real.exp_pos _).le
      linarith
    · have hall : ∀ᵐ E ∂(volume.restrict (Ioo u v)), ∀ w w', w ∈ reach L n → w' ∈ reach L n →
          ‖uE Rh σ t η a E (x + w) (y + w') - g w w' E‖ ≤ C * ρ ^ j :=
        ae_all_iff.2 fun w => ae_all_iff.2 fun w' => by
          by_cases hw : w ∈ reach L n
          · by_cases hw' : w' ∈ reach L n
            · exact (hg w w' hw hw').2.2.mono fun E h _ _ => h
            · exact ae_of_all _ fun E _ h => absurd h hw'
          · exact ae_of_all _ fun E h => absurd h hw
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hUall, hall, ae_restrict_mem measurableSet_Ioo] with E h1 h2 hE
      have hρj : ρ ^ j ≤ 1 := pow_le_one₀ hρ.le hρ1.le
      have hρj0 : 0 < ρ ^ j := pow_pos hρ j
      have hexpj : Real.exp (-(-Real.log ρ * j)) = ρ ^ j := by
        rw [neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ]
      rw [hexpj, hf]
      dsimp only
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      refine (sum_pair_le (c := Q * (C * ρ ^ j)) (by positivity) fun w hw w' hw' => ?_).trans ?_
      · have h3 := h2 w w' hw hw'
        have h4 : ‖g w w' E‖ ≤ B + C := by
          have h5 : C * ρ ^ j ≤ C := mul_le_of_le_one_right hC hρj
          have h6 := norm_sub_norm_le (g w w' E) (uE Rh σ t η a E (x + w) (y + w'))
          rw [norm_sub_rev] at h6
          linarith [h1 (x + w) (y + w')]
        have h5 : G w w' E = g w w' E := by simp only [hG]; exact ite_eq_left h4
        rw [h5]
        change ‖b w w' E * _ - b w w' E * _‖ ≤ _
        rw [← mul_sub, norm_mul]
        exact mul_le_mul (hbQ w w' E hE) h3 (norm_nonneg _) hQ0
      · have h6 : 7 ^ n * (7 ^ n * (Q * (C * ρ ^ j))) = 7 ^ n * (7 ^ n * (Q * C)) * ρ ^ j := by ring
        rw [h6]
        exact mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hρj0.le

end

end Anderson3D.Bdry
