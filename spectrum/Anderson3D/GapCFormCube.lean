import Anderson3D.GapALegalFormEnergy
import Anderson3D.StageTransition

/-!
# Part C: short edges, with no volume factor and no tiling

`short_edges_le`: a symmetric weight `m ≥ 0` of range `≤ R`, with row sums `≤ M` and mass `≤ N` in
every cube of side `6 R`, satisfies `∑ m_{xy} |v_x - v_y|² ≤ C M^{1/3} N^{2/3} ‖∇v‖²`.

No tiling of the torus is used. Here the local estimate `StageTrans.cube_weighted_sobolev_eq3`
 is averaged over ALL translates of the cube: a pair at distance `≤ R` lies
in at least `(2R)³` translates of the inner cube, and a lattice edge in at most `(6R)³` cubes.
-/

namespace Anderson3D.GapCForm

open Anderson3D Anderson3D.SweepCommit Anderson3D.StageTrans
open AndersonTools TrialUpdates

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Inner cube `[R, 5R)³` of the cube of side `6R`. -/
def innerCube (R : ℕ) : Finset (Cube3D (6 * R)) :=
  Finset.univ.filter fun u => ∀ d : Fin 3, R ≤ (u d).val ∧ (u d).val < 5 * R

/-- Core `[2R, 4R)³`. -/
def coreCube (R : ℕ) : Finset (Cube3D (6 * R)) :=
  Finset.univ.filter fun u => ∀ d : Fin 3, 2 * R ≤ (u d).val ∧ (u d).val < 4 * R

lemma coreCube_card (R : ℕ) : (coreCube R).card = (2 * R) ^ 3 := by
  have h : coreCube R = Fintype.piFinset fun _ : Fin 3 =>
      (Finset.univ : Finset (Fin (6 * R))).filter fun a => 2 * R ≤ a.val ∧ a.val < 4 * R := by
    ext u; simp [coreCube, Fintype.mem_piFinset]
  have h1 : ((Finset.univ : Finset (Fin (6 * R))).filter fun a => 2 * R ≤ a.val ∧ a.val < 4 * R).card =
      2 * R := by
    have h2 : (((Finset.univ : Finset (Fin (6 * R))).filter
        fun a => 2 * R ≤ a.val ∧ a.val < 4 * R).map Fin.valEmbedding) = Finset.Ico (2 * R) (4 * R) := by
      ext n
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hn => ⟨⟨n, by omega⟩, hn, rfl⟩⟩
    rw [← Finset.card_map Fin.valEmbedding, h2, Nat.card_Ico]; omega
  rw [h, Fintype.card_piFinset]; simp [h1]

lemma sum_translate (F : Torus3D L → ℝ) (c : Torus3D L) : ∑ x, F (x + c) = ∑ x, F x :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl

/-- Every lattice edge lies in at most `(6R)³` translates of the cube. -/
lemma sum_cubeGradSq_le {R : ℕ} (hR : 1 ≤ R) (v : Torus3D L → ℂ) :
    ∑ x₀ : Torus3D L, cubeGradSq (fun u : Cube3D (6 * R) => v (embedCube6 L R x₀ u)) ≤
      (6 * R : ℝ) ^ 3 * torusGradNormSq L v := by
  let off : Cube3D (6 * R) → Torus3D L := fun u d => ((u d).val : ZMod L)
  let G : Fin 3 → ℝ := fun d => ∑ x : Torus3D L, ‖v (x + torusBasis L d) - v x‖ ^ 2
  have hG0 : ∀ d, 0 ≤ G d := fun d => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGsum : torusGradNormSq L v = G 0 + G 1 + G 2 := by
    unfold torusGradNormSq; rw [Finset.sum_comm, Fin.sum_univ_three]
  have hone : ∀ (d : Fin 3) (u u' : Cube3D (6 * R)), off u' = off u + torusBasis L d →
      ∑ x₀ : Torus3D L, ‖v (embedCube6 L R x₀ u') - v (embedCube6 L R x₀ u)‖ ^ 2 = G d := by
    intro d u u' h
    have h1 : ∀ x₀ w, embedCube6 L R x₀ w = x₀ + off w := fun _ _ => rfl
    simp only [h1, h, ← add_assoc]
    exact sum_translate (fun x => ‖v (x + torusBasis L d) - v x‖ ^ 2) (off u)
  have hR6 : ((6 * R - 1 : ℕ) : ℝ) ≤ 6 * R := by
    have h1 : ((6 * R - 1 : ℕ) : ℝ) ≤ ((6 * R : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    push_cast at h1; exact h1
  have hcast : ((6 * R : ℕ) : ℝ) = 6 * R := by push_cast; ring
  have hterm : ∀ (d : Fin 3) (mk : Fin (6 * R) → Fin (6 * R) → Fin (6 * R) → Cube3D (6 * R)),
      (∀ y₁ y₂ (i : Fin (6 * R - 1)), off (mk ⟨i.1 + 1, by omega⟩ y₁ y₂) =
        off (mk ⟨i.1, by omega⟩ y₁ y₂) + torusBasis L d) →
      ∑ x₀ : Torus3D L, ∑ y₁ : Fin (6 * R), ∑ y₂ : Fin (6 * R),
        grad1D (fun t => v (embedCube6 L R x₀ (mk t y₁ y₂))) ≤ (6 * R : ℝ) ^ 3 * G d := by
    intro d mk hmk
    unfold grad1D
    rw [Finset.sum_comm]
    have h1 : ∀ y₁ : Fin (6 * R), ∑ x₀ : Torus3D L, ∑ y₂ : Fin (6 * R), ∑ i : Fin (6 * R - 1),
        ‖v (embedCube6 L R x₀ (mk ⟨i.1 + 1, by omega⟩ y₁ y₂)) -
          v (embedCube6 L R x₀ (mk ⟨i.1, by omega⟩ y₁ y₂))‖ ^ 2 =
        (6 * R : ℝ) * (((6 * R - 1 : ℕ) : ℝ) * G d) := fun y₁ => by
      rw [Finset.sum_comm]
      have h2 : ∀ y₂ : Fin (6 * R), ∑ x₀ : Torus3D L, ∑ i : Fin (6 * R - 1),
          ‖v (embedCube6 L R x₀ (mk ⟨i.1 + 1, by omega⟩ y₁ y₂)) -
            v (embedCube6 L R x₀ (mk ⟨i.1, by omega⟩ y₁ y₂))‖ ^ 2 =
          ((6 * R - 1 : ℕ) : ℝ) * G d := fun y₂ => by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => hone d _ _ (hmk y₁ y₂ i)]
        simp
      rw [Finset.sum_congr rfl fun y₂ _ => h2 y₂]; simp
    rw [Finset.sum_congr rfl fun y₁ _ => h1 y₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hcast]
    have h3 := mul_le_mul_of_nonneg_right hR6 (hG0 d)
    have h4 : 0 ≤ (6 * R : ℝ) * (6 * R) := by positivity
    have := mul_le_mul_of_nonneg_left h3 h4
    calc _ = (6 * R : ℝ) * (6 * R) * (((6 * R - 1 : ℕ) : ℝ) * G d) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  unfold cubeGradSq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hGsum, mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine hterm 0 (fun t y₁ y₂ => ![t, y₁, y₂]) fun y₁ y₂ i => ?_
    funext j; fin_cases j <;> simp [off, torusBasis]
  · refine hterm 1 (fun t y₁ y₂ => ![y₁, t, y₂]) fun y₁ y₂ i => ?_
    funext j; fin_cases j <;> simp [off, torusBasis]
  · refine hterm 2 (fun t y₁ y₂ => ![y₁, y₂, t]) fun y₁ y₂ i => ?_
    funext j; fin_cases j <;> simp [off, torusBasis]

/-- A point at distance `≤ R` of a core point of the cube is in the inner cube. -/
lemma exists_inner {R : ℕ} (x₀ : Torus3D L) {u : Cube3D (6 * R)} (hu : u ∈ coreCube R)
    {y : Torus3D L} (hy : ResetGeom.torusL1Dist L (embedCube6 L R x₀ u) y ≤ R) :
    ∃ u' ∈ innerCube R, embedCube6 L R x₀ u' = y := by
  have hu' := (Finset.mem_filter.mp hu).2
  have hd : ∀ d : Fin 3, ∃ n : ℕ, R ≤ n ∧ n < 5 * R ∧ x₀ d + (n : ZMod L) = y d := by
    intro d
    have h1 : ResetGeom.zmodDist (x₀ d + ((u d).val : ZMod L)) (y d) ≤ R :=
      le_trans (Finset.single_le_sum (f := fun i => ResetGeom.zmodDist (embedCube6 L R x₀ u i) (y i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)) hy
    have h2 := hu' d
    unfold ResetGeom.zmodDist at h1
    rcases le_total (x₀ d + ((u d).val : ZMod L) - y d).val (y d - (x₀ d + ((u d).val : ZMod L))).val
      with h | h
    · rw [min_eq_left h] at h1
      refine ⟨(u d).val - (x₀ d + ((u d).val : ZMod L) - y d).val, by omega, by omega, ?_⟩
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; ring
    · rw [min_eq_right h] at h1
      refine ⟨(u d).val + (y d - (x₀ d + ((u d).val : ZMod L))).val, by omega, by omega, ?_⟩
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
  choose n h1 h2 h3 using hd
  refine ⟨fun d => ⟨n d, by have := h2 d; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d => ⟨h1 d, h2 d⟩⟩, ?_⟩
  funext d; exact h3 d

/-- Every pair at distance `≤ R` lies in at least `(2R)³` translates of the inner cube. -/
lemma sum_pairs_le {R : ℕ} (hL : 6 * R < L) (F : Torus3D L → Torus3D L → ℝ) (hF : ∀ x y, 0 ≤ F x y)
    (hr : ∀ x y, F x y ≠ 0 → ResetGeom.torusL1Dist L x y ≤ R) :
    ((2 * R) ^ 3 : ℝ) * ∑ x, ∑ y, F x y ≤
      ∑ x₀ : Torus3D L, ∑ u ∈ innerCube R, ∑ u' ∈ innerCube R,
        F (embedCube6 L R x₀ u) (embedCube6 L R x₀ u') := by
  have hsub : coreCube R ⊆ innerCube R := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d => by
      have := (Finset.mem_filter.mp hu).2 d; omega⟩
  have hinner : ∀ (x₀ : Torus3D L), ∀ u ∈ coreCube R,
      ∑ y, F (embedCube6 L R x₀ u) y ≤
        ∑ u' ∈ innerCube R, F (embedCube6 L R x₀ u) (embedCube6 L R x₀ u') := fun x₀ u hu => by
    rw [← Finset.sum_image (s := innerCube R) (g := embedCube6 L R x₀)
      (f := fun y => F (embedCube6 L R x₀ u) y) fun a _ b _ h => embedCube6_injective hL x₀ h]
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).ge
    by_contra hne
    obtain ⟨u', hu', h⟩ := exists_inner x₀ hu (hr _ _ hne)
    exact hy (Finset.mem_image.mpr ⟨u', hu', h⟩)
  calc ((2 * R) ^ 3 : ℝ) * ∑ x, ∑ y, F x y
      = ∑ u ∈ coreCube R, ∑ x₀ : Torus3D L, ∑ y, F (embedCube6 L R x₀ u) y := by
        have h1 : ∀ u : Cube3D (6 * R), ∑ x₀ : Torus3D L, ∑ y, F (embedCube6 L R x₀ u) y =
            ∑ x, ∑ y, F x y := fun u =>
          sum_translate (fun x => ∑ y, F x y) (fun d => ((u d).val : ZMod L))
        rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, coreCube_card, nsmul_eq_mul]
        push_cast; ring
    _ = ∑ x₀ : Torus3D L, ∑ u ∈ coreCube R, ∑ y, F (embedCube6 L R x₀ u) y := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun x₀ _ =>
        (Finset.sum_le_sum fun u hu => hinner x₀ u hu).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => Finset.sum_nonneg fun _ _ => hF _ _)

/-- **Short edges** (lattice part), volume-free. -/
theorem short_edges_le {R : ℕ} (hR : 1 ≤ R) (hL : 6 * R < L) (m : Torus3D L → Torus3D L → ℝ)
    (hm : ∀ x y, 0 ≤ m x y) (hsym : ∀ x y, m x y = m y x)
    (hr : ∀ x y, m x y ≠ 0 → ResetGeom.torusL1Dist L x y ≤ R) {M N : ℝ} (hM0 : 0 ≤ M) (hN0 : 0 ≤ N)
    (hM : ∀ x, ∑ y, m x y ≤ M)
    (hN : ∀ x₀ : Torus3D L, ∑ u ∈ innerCube R, ∑ u' ∈ innerCube R,
      m (embedCube6 L R x₀ u) (embedCube6 L R x₀ u') ≤ N) (v : Torus3D L → ℂ) :
    ∑ x, ∑ y, m x y * ‖v x - v y‖ ^ 2 ≤
      2808000 * (M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) * torusGradNormSq L v := by
  have hne : (innerCube R).Nonempty :=
    ⟨fun _ => ⟨R, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨le_rfl, by simp; omega⟩⟩⟩
  set K : ℝ := M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hM0 _) (Real.rpow_nonneg hN0 _)
  have hloc : ∀ x₀ : Torus3D L, ∑ u ∈ innerCube R, ∑ u' ∈ innerCube R,
      m (embedCube6 L R x₀ u) (embedCube6 L R x₀ u') *
        ‖v (embedCube6 L R x₀ u) - v (embedCube6 L R x₀ u')‖ ^ 2 ≤
      104000 * K * cubeGradSq (fun u : Cube3D (6 * R) => v (embedCube6 L R x₀ u)) := fun x₀ => by
    let e := embedCube6 L R x₀
    let μ : Cube3D (6 * R) → ℝ := fun u => ∑ u' ∈ innerCube R, m (e u) (e u')
    let vQ : ℂ := ((((innerCube R).card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ u ∈ innerCube R, v (e u)
    have hμM : ∀ u ∈ innerCube R, μ u ≤ M := fun u _ => by
      refine le_trans ?_ (hM (e u))
      simp only [μ]
      rw [← Finset.sum_image (s := innerCube R) (g := e) (f := fun y => m (e u) y)
        fun a _ b _ h => embedCube6_injective hL x₀ h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hm _ _
    have h3 := cube_weighted_sobolev_eq3 hR hL x₀ v (innerCube R) hne
      (fun u hu => (Finset.mem_filter.mp hu).2) μ hM0 hN0
      (fun u _ => Finset.sum_nonneg fun _ _ => hm _ _) hμM (hN x₀)
    change ∑ u ∈ innerCube R, μ u * ‖v (e u) - vQ‖ ^ 2 ≤ _ at h3
    have hsq : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * ‖a - vQ‖ ^ 2 + 2 * ‖b - vQ‖ ^ 2 := fun a b => by
      have h1 : ‖a - b‖ ≤ ‖a - vQ‖ + ‖b - vQ‖ := by
        rw [norm_sub_rev b vQ]; exact norm_sub_le_norm_sub_add_norm_sub a vQ b
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖a - vQ‖ - ‖b - vQ‖)]
    have h4 : ∑ u ∈ innerCube R, ∑ u' ∈ innerCube R, m (e u) (e u') * ‖v (e u) - v (e u')‖ ^ 2 ≤
        4 * ∑ u ∈ innerCube R, μ u * ‖v (e u) - vQ‖ ^ 2 := by
      have h5 : ∑ u ∈ innerCube R, ∑ u' ∈ innerCube R, m (e u) (e u') * ‖v (e u') - vQ‖ ^ 2 =
          ∑ u ∈ innerCube R, μ u * ‖v (e u) - vQ‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [μ]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun u' _ => by rw [hsym]
      have h6 : ∑ u ∈ innerCube R, ∑ u' ∈ innerCube R, m (e u) (e u') * ‖v (e u) - vQ‖ ^ 2 =
          ∑ u ∈ innerCube R, μ u * ‖v (e u) - vQ‖ ^ 2 :=
        Finset.sum_congr rfl fun u _ => by simp only [μ]; rw [Finset.sum_mul]
      calc _ ≤ ∑ u ∈ innerCube R, ∑ u' ∈ innerCube R, (2 * (m (e u) (e u') * ‖v (e u) - vQ‖ ^ 2) +
            2 * (m (e u) (e u') * ‖v (e u') - vQ‖ ^ 2)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ => by
            have := mul_le_mul_of_nonneg_left (hsq (v (e u)) (v (e u'))) (hm (e u) (e u')); linarith
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [h5, h6]; ring
    refine h4.trans ?_
    calc _ ≤ 4 * (26000 * M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) *
          cubeGradSq (fun u : Cube3D (6 * R) => v (embedCube6 L R x₀ u))) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = _ := by rw [hK]; ring
  have hpairs := sum_pairs_le hL (fun x y => m x y * ‖v x - v y‖ ^ 2)
    (fun x y => mul_nonneg (hm x y) (sq_nonneg _)) fun x y h => hr x y (left_ne_zero_of_mul h)
  have hsum := Finset.sum_le_sum fun x₀ (_ : x₀ ∈ (Finset.univ : Finset (Torus3D L))) => hloc x₀
  rw [← Finset.mul_sum] at hsum
  have hgrad := mul_le_mul_of_nonneg_left (sum_cubeGradSq_le (L := L) hR v)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 104000) hK0)
  have hall := hpairs.trans (hsum.trans hgrad)
  have hRp : (0 : ℝ) < ((2 * R) ^ 3 : ℝ) := by
    have : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    positivity
  refine le_of_mul_le_mul_left (hall.trans (le_of_eq ?_)) hRp
  ring

end

end Anderson3D.GapCForm
