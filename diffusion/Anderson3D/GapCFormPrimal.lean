import Anderson3D.GapCFormDual
import Anderson3D.GapCFormEdge

/-!
# Part C: the primal comparison for all groups at once

`primal_abs` proves the four bounds that `StageTrans.commit_simultaneous_real_form_comparison_A`
takes as `hprimal_hyp`, from rows, masses per cube, the number of deletions per cube, and decay.
The energy is the split energy `∑_S |f - v|² + b⁻¹ ‖∇v‖²`; deleted sites get the value of `v`.
-/

namespace Anderson3D.GapCForm

open Anderson3D Anderson3D.SweepCommit Anderson3D.StageTrans
open AndersonTools TrialUpdates

noncomputable section

variable {L : ℕ} [NeZero L]

/-- `Q` has `ℓ¹` diameter at most `18 R`. -/
def SmallDiam (R : ℕ) (Q : Finset (Torus3D L)) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ResetGeom.torusL1Dist L x y ≤ 18 * R

/-- The torus image of the inner cube. -/
def cubeImg (L : ℕ) [NeZero L] (R : ℕ) (x₀ : Torus3D L) : Finset (Torus3D L) :=
  Finset.univ.filter fun x => ∃ u ∈ innerCube R, embedCube6 L R x₀ u = x

lemma embed_mem_cubeImg {R : ℕ} (x₀ : Torus3D L) {u : Cube3D (6 * R)} (hu : u ∈ innerCube R) :
    embedCube6 L R x₀ u ∈ cubeImg L R x₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, rfl⟩

lemma cubeImg_small (R : ℕ) (x₀ : Torus3D L) : SmallDiam R (cubeImg L R x₀) := by
  intro x hx y hy
  obtain ⟨u, -, rfl⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨u', -, rfl⟩ := (Finset.mem_filter.mp hy).2
  have hd : ∀ d : Fin 3, ResetGeom.zmodDist (embedCube6 L R x₀ u d) (embedCube6 L R x₀ u' d) ≤ 6 * R := by
    intro d
    have h1 : ∀ a b : ℕ, b ≤ a → a < 6 * R →
        ((x₀ d + (a : ZMod L)) - (x₀ d + (b : ZMod L))).val ≤ 6 * R := fun a b hab ha => by
      rw [show (x₀ d + (a : ZMod L)) - (x₀ d + (b : ZMod L)) = ((a - b : ℕ) : ZMod L) by
        rw [Nat.cast_sub hab]; ring, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    rcases le_total (u' d).val (u d).val with h | h
    · exact (min_le_left _ _).trans (h1 _ _ h (u d).isLt)
    · exact (min_le_right _ _).trans (h1 _ _ h (u' d).isLt)
  unfold ResetGeom.torusL1Dist
  rw [Fin.sum_univ_three]
  have := hd 0; have := hd 1; have := hd 2; omega

lemma sum_inner_eq {R : ℕ} (hL : 6 * R < L) (x₀ : Torus3D L) (F : Torus3D L → ℝ) :
    ∑ u ∈ innerCube R, F (embedCube6 L R x₀ u) = ∑ x ∈ cubeImg L R x₀, F x := by
  rw [← Finset.sum_image (s := innerCube R) (g := embedCube6 L R x₀) (f := F)
    fun a _ b _ h => embedCube6_injective hL x₀ h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp [cubeImg]

lemma sum_sub_le {A : Finset (Torus3D L)} (F : Torus3D L → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∑ i : {x // x ∈ A}, F i.1 ≤ ∑ x, F x := by
  rw [Finset.sum_coe_sort A F]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hF _

/-- Relative error of the surviving edges. -/
def eps3 (M₃ N₃ K₃ c b : ℝ) (R : ℕ) : ℝ := 3 * M₃ + 3 / 2 * b * edgeC M₃ N₃ K₃ c R

/-- Relative error of the edges at deleted sites. -/
def eps4 (M_α M₀ n K₀ c b : ℝ) (R : ℕ) : ℝ := 3 * M_α + 3 / 2 * b * edgeC M₀ (2 * n * M₀) K₀ c R

/-- Hypotheses on the edge weights: `w₀` before the commit on `A`, `w₃` the change on `S`. -/
structure EdgeData (A S : Finset (Torus3D L)) (w₀ w₃ : Torus3D L → Torus3D L → ℝ) (R : ℕ)
    (M₀ M_α n K₀ M₃ N₃ K₃ c : ℝ) : Prop where
  w0_nn : ∀ x y, 0 ≤ w₀ x y
  w3_nn : ∀ x y, 0 ≤ w₃ x y
  w0_sym : ∀ x y, w₀ x y = w₀ y x
  w3_sym : ∀ x y, w₃ x y = w₃ y x
  row3 : ∀ x ∈ S, ∑ y ∈ S, w₃ x y ≤ M₃
  cube3 : ∀ Q, SmallDiam R Q → ∑ x ∈ S ∩ Q, ∑ y ∈ S ∩ Q, w₃ x y ≤ N₃
  far3 : ∀ x ∈ S, ∀ y ∈ S, R < ResetGeom.torusL1Dist L x y →
    w₃ x y ≤ K₃ * Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ)))
  row0 : ∀ x ∈ A, ∑ y ∈ A, w₀ x y ≤ M₀
  del0 : ∀ x ∈ S, ∑ y ∈ A \ S, w₀ x y ≤ M_α
  count : ∀ Q, SmallDiam R Q → (((A \ S) ∩ Q).card : ℝ) ≤ n
  far0 : ∀ x ∈ A, ∀ y ∈ A, R < ResetGeom.torusL1Dist L x y →
    w₀ x y ≤ K₀ * Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ)))

section Bounds

variable {A S : Finset (Torus3D L)} {w₀ w₃ : Torus3D L → Torus3D L → ℝ} {R : ℕ}
  {M₀ M_α n K₀ M₃ N₃ K₃ c : ℝ}

/-- First primal comparison for all groups. -/
theorem EdgeData.surv_le (D : EdgeData A S w₀ w₃ R M₀ M_α n K₀ M₃ N₃ K₃ c) (hR : 1 ≤ R)
    (hL : 6 * R < L) (hM₃ : 0 ≤ M₃) (hN₃ : 0 ≤ N₃) (hK₃ : 0 ≤ K₃) (hc : 0 < c) {b : ℝ} (hb : 0 < b)
    (α v : Torus3D L → ℂ) :
    (1 / 2) * ∑ x ∈ S, ∑ y ∈ S, w₃ x y * ‖(α x + v x) - (α y + v y)‖ ^ 2 ≤
      eps3 M₃ N₃ K₃ c b R * ((∑ x, ‖α x‖ ^ 2) + b⁻¹ * torusGradNormSq L v) := by
  let m : Torus3D L → Torus3D L → ℝ := fun x y => if x ∈ S ∧ y ∈ S then w₃ x y else 0
  have hrow : ∀ x (Q : Finset (Torus3D L)), ∑ y ∈ Q, m x y =
      if x ∈ S then ∑ y ∈ S ∩ Q, w₃ x y else 0 := fun x Q => by
    by_cases hx : x ∈ S
    · simp only [m, hx, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    · simp [m, hx]
  have hrowu : ∀ x, ∑ y, m x y ≤ M₃ := fun x => by
    rw [hrow]; split_ifs with hx
    · rw [Finset.inter_univ]; exact D.row3 x hx
    · exact hM₃
  have h := form_le hR hL m (fun x y => by simp only [m]; split_ifs; exacts [D.w3_nn x y, le_rfl])
    (fun x y => by
      simp only [m]; split_ifs with h h' h'
      exacts [D.w3_sym x y, (h' h.symm).elim, (h h'.symm).elim, rfl]) hM₃ hN₃ hK₃ hc hM₃ hb hrowu
    (fun x₀ => by
      rw [sum_inner_eq hL x₀ fun x => ∑ u' ∈ innerCube R, m x (embedCube6 L R x₀ u')]
      simp_rw [fun x => sum_inner_eq hL x₀ (m x), hrow]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
      exact D.cube3 _ (cubeImg_small R x₀))
    (fun x y hxy => by
      simp only [m]; split_ifs with h
      · exact D.far3 x h.1 y h.2 hxy
      · positivity) α v (fun x _ => hrowu x)
  refine le_trans (le_of_eq ?_) h
  congr 1
  have h1 : ∀ x, ∑ y, m x y * ‖(α x + v x) - (α y + v y)‖ ^ 2 =
      if x ∈ S then ∑ y ∈ S, w₃ x y * ‖(α x + v x) - (α y + v y)‖ ^ 2 else 0 := fun x => by
    by_cases hx : x ∈ S
    · simp [m, hx, ite_mul]
    · simp [m, hx]
  simp_rw [h1]; simp

/-- Second primal comparison for all groups. -/
theorem EdgeData.inc_le (D : EdgeData A S w₀ w₃ R M₀ M_α n K₀ M₃ N₃ K₃ c) (hSA : S ⊆ A) (hR : 1 ≤ R)
    (hL : 6 * R < L) (hM₀ : 0 ≤ M₀) (hMα : 0 ≤ M_α) (hn : 0 ≤ n) (hK₀ : 0 ≤ K₀) (hc : 0 < c) {b : ℝ}
    (hb : 0 < b) (α v : Torus3D L → ℂ) (hα : ∀ x ∉ S, α x = 0) :
    (1 / 2) * ∑ x, ∑ y, (if (x ∈ A ∧ y ∈ A) ∧ ¬(x ∈ S ∧ y ∈ S) then w₀ x y else 0) *
        ‖(α x + v x) - (α y + v y)‖ ^ 2 ≤
      eps4 M_α M₀ n K₀ c b R * ((∑ x, ‖α x‖ ^ 2) + b⁻¹ * torusGradNormSq L v) := by
  let m : Torus3D L → Torus3D L → ℝ := fun x y =>
    if (x ∈ A ∧ y ∈ A) ∧ ¬(x ∈ S ∧ y ∈ S) then w₀ x y else 0
  have hm0 : ∀ x y, 0 ≤ m x y := fun x y => by
    simp only [m]; split_ifs; exacts [D.w0_nn x y, le_rfl]
  have hmsym : ∀ x y, m x y = m y x := fun x y => by
    simp only [m]; split_ifs with h h' h'
    exacts [D.w0_sym x y, (h' (by tauto)).elim, (h (by tauto)).elim, rfl]
  have hrowu : ∀ x, ∑ y, m x y ≤ M₀ := fun x => by
    by_cases hx : x ∈ A
    · refine le_trans ?_ (D.row0 x hx)
      rw [← Finset.sum_subset (Finset.subset_univ A) fun y _ hy => by simp [m, hy]]
      exact Finset.sum_le_sum fun y _ => by
        simp only [m]; split_ifs; exacts [le_rfl, D.w0_nn x y]
    · simpa [m, hx] using hM₀
  -- an edge of `m` has an endpoint in `A \ S`
  have hmle : ∀ x y, m x y ≤ (if x ∈ A \ S then m x y else 0) + (if y ∈ A \ S then m y x else 0) :=
    fun x y => by
      by_cases h : (x ∈ A ∧ y ∈ A) ∧ ¬(x ∈ S ∧ y ∈ S)
      · by_cases hxS : x ∈ S
        · have hyS : y ∉ S := fun hy => h.2 ⟨hxS, hy⟩
          have : y ∈ A \ S := Finset.mem_sdiff.mpr ⟨h.1.2, hyS⟩
          rw [ite_eq_left this, hmsym y x]
          have : 0 ≤ if x ∈ A \ S then m x y else 0 := by split_ifs; exacts [hm0 x y, le_rfl]
          linarith
        · have : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨h.1.1, hxS⟩
          rw [ite_eq_left this]
          have : 0 ≤ if y ∈ A \ S then m y x else 0 := by split_ifs; exacts [hm0 y x, le_rfl]
          linarith
      · have h0 : m x y = 0 := by simp only [m, h, ↓reduceIte]
        rw [h0]
        exact add_nonneg (by split_ifs <;> simp) (by split_ifs; exacts [hm0 y x, le_rfl])
  have hcube : ∀ Q, SmallDiam R Q → ∑ x ∈ Q, ∑ y ∈ Q, m x y ≤ 2 * n * M₀ := fun Q hQ => by
    have h1 : ∑ x ∈ Q, ∑ y ∈ Q, (if x ∈ A \ S then m x y else 0) ≤ n * M₀ := by
      have h2 : ∀ x ∈ Q, ∑ y ∈ Q, (if x ∈ A \ S then m x y else 0) ≤ if x ∈ A \ S then M₀ else 0 :=
        fun x _ => by
          split_ifs
          · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q)
              fun y _ _ => hm0 x y).trans (hrowu x)
          · simp
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
        Finset.inter_comm]
      exact mul_le_mul_of_nonneg_right (D.count Q hQ) hM₀
    calc ∑ x ∈ Q, ∑ y ∈ Q, m x y ≤ ∑ x ∈ Q, ∑ y ∈ Q, (if x ∈ A \ S then m x y else 0) +
          ∑ x ∈ Q, ∑ y ∈ Q, (if y ∈ A \ S then m y x else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun y _ => hmle x y
      _ ≤ n * M₀ + n * M₀ := add_le_add h1 (by rw [Finset.sum_comm]; exact h1)
      _ = _ := by ring
  exact form_le hR hL m hm0 hmsym hM₀ (by positivity) hK₀ hc hMα hb hrowu
    (fun x₀ => by
      rw [sum_inner_eq hL x₀ fun x => ∑ u' ∈ innerCube R, m x (embedCube6 L R x₀ u')]
      simp_rw [fun x => sum_inner_eq hL x₀ (m x)]
      exact hcube _ (cubeImg_small R x₀))
    (fun x y hxy => by
      simp only [m]; split_ifs with h
      · exact D.far0 x h.1.1 y h.1.2 hxy
      · positivity) α v
    (fun x hx => by
      have hxS : x ∈ S := by by_contra h; exact hx (hα x h)
      refine le_trans (le_of_eq ?_) (D.del0 x hxS)
      rw [← Finset.sum_subset (Finset.subset_univ (A \ S)) fun y _ hy => ?_]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have := Finset.mem_sdiff.mp hy
        simp [m, hSA hxS, this.1, this.2]
      · simp only [m]
        refine ite_eq_right fun h => hy (Finset.mem_sdiff.mpr ⟨h.1.2, fun hyS => h.2 ⟨hxS, hyS⟩⟩))

end Bounds

/-- **The four primal bounds**, for every `f`. -/
theorem primal_abs {A S : Finset (Torus3D L)} (hSA : S ⊆ A) (hS : S.Nonempty)
    {w₀ w₃ : Torus3D L → Torus3D L → ℝ} {R : ℕ} {M₀ M_α n K₀ M₃ N₃ K₃ c b cb Cb : ℝ}
    (D : EdgeData A S w₀ w₃ R M₀ M_α n K₀ M₃ N₃ K₃ c) (hR : 1 ≤ R) (hL : 6 * R < L)
    (hM₀ : 0 ≤ M₀) (hMα : 0 ≤ M_α) (hn : 0 ≤ n) (hK₀ : 0 ≤ K₀) (hM₃ : 0 ≤ M₃) (hN₃ : 0 ≤ N₃)
    (hK₃ : 0 ≤ K₃) (hc : 0 < c) (hb : 0 < b) (hcb : 0 < cb) (hCb : 0 < Cb)
    (hbroad : ∀ z : {i // i ∈ A} → ℂ, ∑ i, z i = 0 →
      cb * (Traces.vecNormSq z + b * torusInvLap L fun x => if hx : x ∈ A then z ⟨x, hx⟩ else 0) ≤
        dualForm (dirichletFormC fun i j : {i // i ∈ A} => w₀ i.1 j.1) z ∧
      dualForm (dirichletFormC fun i j : {i // i ∈ A} => w₀ i.1 j.1) z ≤
      Cb * (Traces.vecNormSq z + b * torusInvLap L fun x => if hx : x ∈ A then z ⟨x, hx⟩ else 0))
    (hbdd : ∀ z : {i // i ∈ A} → ℂ, ∑ i, z i = 0 →
      BddAbove (GapALegalForm.dualSet (dirichletFormC fun i j : {i // i ∈ A} => w₀ i.1 j.1) z))
    (f : {i // i ∈ A} → ℂ) :
    ∃ (delMean : {x // x ∈ A} → ℂ) (E_b : ℝ), 0 ≤ E_b ∧
      survFormC (Finset.univ.filter fun i : {x // x ∈ A} => i.1 ∈ S) (fun i j => w₃ i.1 j.1) f ≤
        eps3 M₃ N₃ K₃ c b R * E_b ∧
      incidentFormC (Finset.univ.filter fun i : {x // x ∈ A} => i.1 ∈ S) (fun i j => w₀ i.1 j.1)
        (gridCubeMeanExtension (Finset.univ.filter fun i : {x // x ∈ A} => i.1 ∈ S) delMean f) ≤
        eps4 M_α M₀ n K₀ c b R * E_b ∧
      traceFormC (Finset.univ.filter fun i : {x // x ∈ A} => i.1 ∈ S) (fun i j => w₀ i.1 j.1) f ≤
        cb⁻¹ * E_b ∧
      E_b ≤ Cb * traceFormC (Finset.univ.filter fun i : {x // x ∈ A} => i.1 ∈ S)
        (fun i j => w₀ i.1 j.1) f := by
  set Rs : Finset {x // x ∈ A} := Finset.univ.filter fun i => i.1 ∈ S with hRs
  set w : {x // x ∈ A} → {x // x ∈ A} → ℝ := fun i j => w₀ i.1 j.1 with hw
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => D.w0_nn _ _
  have hmem : ∀ i : {x // x ∈ A}, i ∈ Rs ↔ i.1 ∈ S := fun i => by simp [Rs]
  -- the trace as a form on functions on `S`
  let ext : ({i // i ∈ S} → ℂ) → {x // x ∈ A} → ℂ := fun g i => if hi : i.1 ∈ S then g ⟨i.1, hi⟩ else 0
  let DS : ({i // i ∈ S} → ℂ) → ℝ := fun g => traceFormC Rs w (ext g)
  have htr_congr : ∀ g h : {x // x ∈ A} → ℂ, (∀ i ∈ Rs, g i = h i) →
      traceFormC Rs w g = traceFormC Rs w h := fun g h hgh => by
    unfold traceFormC; congr 1; ext y
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, fun i hi => (hk i hi).trans (hgh i hi), rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, fun i hi => (hk i hi).trans (hgh i hi).symm, rfl⟩
  -- sums over `S` and over `A`
  have hsumS : ∀ {β : Type} [AddCommMonoid β] (F : Torus3D L → β), (∀ x ∉ S, F x = 0) →
      ∑ i : {x // x ∈ A}, F i.1 = ∑ i : {x // x ∈ S}, F i.1 := fun F hF => by
    rw [Finset.sum_coe_sort A F, Finset.sum_coe_sort S F]
    exact (Finset.sum_subset hSA fun x _ hx => hF x hx).symm
  let zt : ({i // i ∈ S} → ℂ) → Torus3D L → ℂ := fun z x => if hx : x ∈ S then z ⟨x, hx⟩ else 0
  have hext : ∀ z (i : {x // x ∈ A}), ext z i = zt z i.1 := fun _ _ => rfl
  have hztS : ∀ z (i : {x // x ∈ S}), zt z i.1 = z i := fun z i => by simp [zt, i.2]
  have hzt0 : ∀ z, ∀ x ∉ S, zt z x = 0 := fun z x hx => by simp [zt, hx]
  have hneut : ∀ z : {i // i ∈ S} → ℂ, ∑ i, z i = 0 → ∑ i, ext z i = 0 := fun z hz => by
    simp only [hext]; rw [hsumS (zt z) (hzt0 z)]; simp only [hztS]; exact hz
  have hpad : ∀ z, zeroPad Rs (ext z) = ext z := fun z => funext fun i => by
    unfold zeroPad; by_cases hi : i.1 ∈ S <;> simp [hmem, hi, ext]
  have hinner : ∀ (z : {i // i ∈ S} → ℂ) (g : {x // x ∈ A} → ℂ),
      Traces.cInner (ext z) g = Traces.cInner z fun i => g ⟨i.1, hSA i.2⟩ := fun z g => by
    unfold Traces.cInner
    let F : Torus3D L → ℂ := fun x => if hx : x ∈ A then star (zt z x) * g ⟨x, hx⟩ else 0
    have h1 := hsumS F fun x hx => by simp [F, hzt0 z x hx]
    have h2 : ∀ i : {x // x ∈ A}, F i.1 = star (ext z i) * g i := fun i => by simp [F, i.2, hext]
    have h3 : ∀ i : {x // x ∈ S}, F i.1 = star (z i) * g ⟨i.1, hSA i.2⟩ := fun i => by
      simp [F, hSA i.2, hztS]
    simpa only [h2, h3] using h1
  have hset : ∀ z, GapALegalForm.dualSet DS z = GapALegalForm.dualSet (traceFormC Rs w) (ext z) := by
    intro z; ext y; constructor
    · rintro ⟨g, rfl⟩
      refine ⟨ext g, ?_⟩
      rw [hinner]; congr 3
      unfold Traces.cInner
      exact Finset.sum_congr rfl fun i _ => by
        change _ = star (z i) * ext g ⟨i.1, hSA i.2⟩
        rw [hext, hztS]
    · rintro ⟨g, rfl⟩
      refine ⟨fun i => g ⟨i.1, hSA i.2⟩, ?_⟩
      rw [hinner]; congr 1
      exact htr_congr _ _ fun i hi => by simp [ext, (hmem i).mp hi]
  have hdual : ∀ z : {i // i ∈ S} → ℂ, ∑ i, z i = 0 → dualForm DS z = dualForm (dirichletFormC w) (ext z) :=
    fun z hz => by
      have h1 := dualForm_traceFormC_eq_zeroPad Rs hw0 (ext z)
        (by rw [hpad]; exact hbdd _ (hneut z hz))
      rw [hpad] at h1; rw [← h1]
      exact congrArg sSup (hset z)
  have hbddS : ∀ z : {i // i ∈ S} → ℂ, ∑ i, z i = 0 → BddAbove (GapALegalForm.dualSet DS z) :=
    fun z hz => by
      rw [hset]
      obtain ⟨M, hM⟩ := hbdd _ (hneut z hz)
      refine ⟨M, ?_⟩
      rintro _ ⟨g, rfl⟩
      have hle : 2 * (Traces.cInner (ext z) g).re - M ≤ traceFormC Rs w g := by
        refine le_csInf ⟨_, g, fun _ _ => rfl, rfl⟩ ?_
        rintro _ ⟨k, hk, rfl⟩
        have h1 : Traces.cInner (ext z) k = Traces.cInner (ext z) g := by
          rw [hinner, hinner]; congr 1
          exact funext fun i => hk _ ((hmem _).mpr i.2)
        have h2 := hM ⟨k, rfl⟩
        rw [h1] at h2; linarith
      linarith
  have hupS : ∀ z : {i // i ∈ S} → ℂ, ∑ i, z i = 0 → dualForm DS z ≤
      Cb * (Traces.vecNormSq z + b * torusInvLap L fun x => if hx : x ∈ S then z ⟨x, hx⟩ else 0) :=
    fun z hz => by
      rw [hdual z hz]
      refine ((hbroad _ (hneut z hz)).2).trans (le_of_eq ?_)
      have h1 : Traces.vecNormSq (ext z) = Traces.vecNormSq z := by
        unfold Traces.vecNormSq
        have := hsumS (fun x => ‖zt z x‖ ^ 2) fun x hx => by simp [hzt0 z x hx]
        simpa only [hext, hztS] using this
      have h2 : (fun x => if hx : x ∈ A then ext z ⟨x, hx⟩ else 0) = zt z := funext fun x => by
        by_cases hx : x ∈ A
        · simp [hx, hext]
        · simp [hx, hzt0 z x fun h => hx (hSA h)]
      rw [h1, h2]
  let fS : {i // i ∈ S} → ℂ := fun i => f ⟨i.1, hSA i.2⟩
  obtain ⟨v, hv⟩ := GapALegalForm.exists_split_le hS hb hCb DS
    (fun a g => by
      have h1 : ext ((a : ℂ) • g) = (a : ℂ) • ext g := funext fun i => by
        simp only [ext, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
      simp only [DS]; rw [h1, traceFormC_smul_real Rs hw0]) hbddS hupS fS
  have hDS : DS fS = traceFormC Rs w f :=
    htr_congr _ _ fun i hi => by simp [ext, fS, (hmem i).mp hi]
  rw [hDS] at hv
  -- the port part on the torus
  let α : Torus3D L → ℂ := fun x => if hx : x ∈ S then f ⟨x, hSA hx⟩ - v x else 0
  have hα0 : ∀ x ∉ S, α x = 0 := fun x hx => by simp [α, hx]
  have hαsum : ∑ x, ‖α x‖ ^ 2 = ∑ i : {i // i ∈ S}, ‖fS i - v i.1‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hα0 x hx],
      ← Finset.sum_coe_sort S fun x => ‖α x‖ ^ 2]
    exact Finset.sum_congr rfl fun i _ => by simp [α, i.2, fS]
  rw [← hαsum] at hv
  set E_b : ℝ := (∑ x, ‖α x‖ ^ 2) + b⁻¹ * torusGradNormSq L v with hE
  have hEb : 0 ≤ E_b := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (inv_pos.mpr hb).le (gradNormSq_nonneg v))
  let g : {x // x ∈ A} → ℂ := gridCubeMeanExtension Rs (fun i => v i.1) f
  have hg : ∀ i, g i = α i.1 + v i.1 := fun i => by
    simp only [g, gridCubeMeanExtension, hmem]
    by_cases hi : i.1 ∈ S
    · simp [α, hi]
    · simp [α, hi]
  have hgf : ∀ i ∈ Rs, g i = f i := fun i hi => by simp [g, gridCubeMeanExtension, hi]
  refine ⟨fun i => v i.1, E_b, hEb, ?_, ?_, ?_, hv⟩
  · refine le_trans (le_of_eq ?_) (D.surv_le hR hL hM₃ hN₃ hK₃ hc hb α v)
    rw [← survFormC_congr_on_R Rs _ hgf]
    unfold survFormC; congr 1
    have h1 : ∀ F : Torus3D L → ℝ, ∑ i ∈ Rs, F i.1 = ∑ x ∈ S, F x := fun F => by
      rw [hRs, Finset.sum_filter, Finset.sum_coe_sort A fun x => if x ∈ S then F x else 0,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSA]
    simp_rw [hg]
    rw [h1 fun x => ∑ j ∈ Rs, w₃ x j.1 * ‖α x + v x - (α j.1 + v j.1)‖ ^ 2]
    exact Finset.sum_congr rfl fun x _ => h1 fun y => w₃ x y * ‖α x + v x - (α y + v y)‖ ^ 2
  · refine le_trans ?_ (D.inc_le hSA hR hL hM₀ hMα hn hK₀ hc hb α v hα0)
    change incidentFormC Rs w g ≤ _
    unfold incidentFormC
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let F : Torus3D L → Torus3D L → ℝ := fun x y =>
      (if (x ∈ A ∧ y ∈ A) ∧ ¬(x ∈ S ∧ y ∈ S) then w₀ x y else 0) * ‖(α x + v x) - (α y + v y)‖ ^ 2
    have hF : ∀ x y, 0 ≤ F x y := fun x y => mul_nonneg
      (by split_ifs; exacts [D.w0_nn x y, le_rfl]) (sq_nonneg _)
    have h1 : ∀ i j : {x // x ∈ A}, (if i ∈ Rs ∧ j ∈ Rs then 0 else w i j * ‖g i - g j‖ ^ 2) =
        F i.1 j.1 := fun i j => by
      simp only [hmem, F, hg, i.2, j.2, true_and, w]
      by_cases h : i.1 ∈ S ∧ j.1 ∈ S <;> simp [h]
    simp_rw [h1]
    exact (Finset.sum_le_sum fun i _ => sum_sub_le (F i.1) (hF i.1)).trans
      (sum_sub_le (fun x => ∑ y, F x y) fun x => Finset.sum_nonneg fun y _ => hF x y)
  · refine (traceFormC_le_of_extension Rs hw0 f g hgf).trans ?_
    refine (dirichlet_le_split hb hcb w hw0 (fun i j => D.w0_sym _ _)
      (fun z hz => (hbroad z hz).1) g v).trans (le_of_eq ?_)
    congr 2
    have h1 : ∀ i : {x // x ∈ A}, ‖g i - v i.1‖ ^ 2 = ‖α i.1‖ ^ 2 := fun i => by
      rw [hg]; congr 2; ring
    simp_rw [h1]
    rw [Finset.sum_coe_sort A fun x => ‖α x‖ ^ 2]
    exact Finset.sum_subset (Finset.subset_univ A) fun x _ hx => by
      simp [hα0 x fun h => hx (hSA h)]

end

end Anderson3D.GapCForm
