import Anderson3D.GapALRec
import Anderson3D.GapALegalFormDual
import Anderson3D.GapCFormPrimal

/-!
# Join, form records 1: the cutoff from the torus gradient to the doubled cube

The stored form record of a tile is tested in the energy norm with the gradient on the whole torus.
The sum over the tiles needs the gradient on a neighbourhood of the tile only. A lattice function `v`
is replaced by a function that equals `v` minus a constant on the inner cube and vanishes outside
the cube of side `6R`; its gradient on the torus is at most `650` times the gradient of `v` there.
The constant does not matter for a form that kills constants.
-/

open private tentCutoffFn tentCutoffFn_emb tent_cutoff_grad_le tent1D_eq_one from
  Anderson3D.StageTransition

namespace Anderson3D.GapAJoin

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.GapALegalForm Anderson3D.StageTrans
open Anderson3D.SweepCommit AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Torus image of the cube of side `6R` with corner `x₀`. -/
def outerImg (L : ℕ) [NeZero L] (R : ℕ) (x₀ : Torus3D L) : Finset (Torus3D L) :=
  Finset.univ.image (embedCube6 L R x₀)

/-- Gradient of `v` on the edges that start in `S`. -/
def gradOn (S : Finset (Torus3D L)) (v : Torus3D L → ℂ) : ℝ :=
  ∑ x ∈ S, ∑ d : Fin 3, ‖v (x + TrialUpdates.torusBasis L d) - v x‖ ^ 2

omit [NeZero L] in
lemma gradOn_nonneg (S : Finset (Torus3D L)) (v : Torus3D L → ℂ) : 0 ≤ gradOn S v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private def tripleEquiv (n : ℕ) : Cube3D n ≃ Fin n × Fin n × Fin n where
  toFun u := (u 0, u 1, u 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv u := by funext d; fin_cases d <;> rfl
  right_inv p := rfl

private lemma sum_cube (n : ℕ) (F : Cube3D n → ℝ) :
    ∑ u, F u = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F ![a, b, c] := by
  rw [Fintype.sum_equiv (tripleEquiv n) F (fun p => F ![p.1, p.2.1, p.2.2])
    fun u => congrArg F ((tripleEquiv n).left_inv u).symm]
  simp only [Fintype.sum_prod_type]

private lemma sum_pred_le {n : ℕ} (F : Fin n → ℝ) (hF : ∀ i, 0 ≤ F i) :
    ∑ i : Fin (n - 1), F ⟨i.1, by omega⟩ ≤ ∑ i, F i := by
  have hinj : Function.Injective fun i : Fin (n - 1) => (⟨i.1, by omega⟩ : Fin n) := fun a b h =>
    Fin.ext (Fin.mk.inj_iff.1 h)
  calc _ = ∑ i ∈ Finset.univ.map ⟨_, hinj⟩, F i := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hF i

/-- The gradient inside the cube is at most the gradient on its torus image. -/
theorem cubeGradSq_le_gradOn {R : ℕ} (hL : 6 * R < L) (x₀ : Torus3D L) (v : Torus3D L → ℂ) :
    cubeGradSq (fun u : Cube3D (6 * R) => v (embedCube6 L R x₀ u)) ≤ gradOn (outerImg L R x₀) v := by
  set G : Fin 3 → Cube3D (6 * R) → ℝ := fun d u =>
    ‖v (embedCube6 L R x₀ u + TrialUpdates.torusBasis L d) - v (embedCube6 L R x₀ u)‖ ^ 2 with hG
  have hG0 : ∀ d u, 0 ≤ G d u := fun d u => sq_nonneg _
  have hR : gradOn (outerImg L R x₀) v = ∑ u, G 0 u + ∑ u, G 1 u + ∑ u, G 2 u := by
    unfold gradOn outerImg
    rw [Finset.sum_image fun a _ b _ h => embedCube6_injective hL x₀ h]
    simp only [Fin.sum_univ_three, Finset.sum_add_distrib, hG]
  rw [hR]
  unfold cubeGradSq grad1D
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [sum_cube]
    calc _ = ∑ y₁ : Fin (6 * R), ∑ y₂ : Fin (6 * R), ∑ i : Fin (6 * R - 1), G 0 ![⟨i.1, by omega⟩, y₁, y₂] := by
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ =>
            Finset.sum_congr rfl fun i _ => ?_
          have h : embedCube6 L R x₀ ![⟨i.1 + 1, by omega⟩, y₁, y₂] =
              embedCube6 L R x₀ ![⟨i.1, by omega⟩, y₁, y₂] + TrialUpdates.torusBasis L 0 := by
            funext j; fin_cases j <;> simp [embedCube6, TrialUpdates.torusBasis, add_assoc]
          exact congrArg (fun z => ‖v z - v (embedCube6 L R x₀ ![⟨i.1, by omega⟩, y₁, y₂])‖ ^ 2) h
      _ ≤ ∑ y₁ : Fin (6 * R), ∑ y₂ : Fin (6 * R), ∑ a : Fin (6 * R), G 0 ![a, y₁, y₂] :=
          Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ =>
            sum_pred_le (fun a => G 0 ![a, y₁, y₂]) fun a => hG0 _ _
      _ = _ := by
          rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
            (s' := fun _ => Finset.univ) (by simp)]
          rw [Finset.sum_congr rfl fun y₂ _ => Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · rw [sum_cube]
    calc _ = ∑ y₀ : Fin (6 * R), ∑ y₂ : Fin (6 * R), ∑ i : Fin (6 * R - 1), G 1 ![y₀, ⟨i.1, by omega⟩, y₂] := by
          refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y₂ _ =>
            Finset.sum_congr rfl fun i _ => ?_
          have h : embedCube6 L R x₀ ![y₀, ⟨i.1 + 1, by omega⟩, y₂] =
              embedCube6 L R x₀ ![y₀, ⟨i.1, by omega⟩, y₂] + TrialUpdates.torusBasis L 1 := by
            funext j; fin_cases j <;> simp [embedCube6, TrialUpdates.torusBasis, add_assoc]
          exact congrArg (fun z => ‖v z - v (embedCube6 L R x₀ ![y₀, ⟨i.1, by omega⟩, y₂])‖ ^ 2) h
      _ ≤ ∑ y₀ : Fin (6 * R), ∑ y₂ : Fin (6 * R), ∑ a : Fin (6 * R), G 1 ![y₀, a, y₂] :=
          Finset.sum_le_sum fun y₀ _ => Finset.sum_le_sum fun y₂ _ =>
            sum_pred_le (fun a => G 1 ![y₀, a, y₂]) fun a => hG0 _ _
      _ = _ := Finset.sum_congr rfl fun y₀ _ => Finset.sum_comm
  · rw [sum_cube]
    calc _ = ∑ y₀ : Fin (6 * R), ∑ y₁ : Fin (6 * R), ∑ i : Fin (6 * R - 1), G 2 ![y₀, y₁, ⟨i.1, by omega⟩] := by
          refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y₁ _ =>
            Finset.sum_congr rfl fun i _ => ?_
          have h : embedCube6 L R x₀ ![y₀, y₁, ⟨i.1 + 1, by omega⟩] =
              embedCube6 L R x₀ ![y₀, y₁, ⟨i.1, by omega⟩] + TrialUpdates.torusBasis L 2 := by
            funext j; fin_cases j <;> simp [embedCube6, TrialUpdates.torusBasis, add_assoc]
          exact congrArg (fun z => ‖v z - v (embedCube6 L R x₀ ![y₀, y₁, ⟨i.1, by omega⟩])‖ ^ 2) h
      _ ≤ _ := Finset.sum_le_sum fun y₀ _ => Finset.sum_le_sum fun y₁ _ =>
            sum_pred_le (fun a => G 2 ![y₀, y₁, a]) fun a => hG0 _ _

/-- **Cutoff on the doubled cube.** -/
theorem exists_cutoff {R : ℕ} (hR : 1 ≤ R) (hL : 6 * R < L) (x₀ : Torus3D L) (v : Torus3D L → ℂ) :
    ∃ (k : ℂ) (v' : Torus3D L → ℂ), (∀ x ∈ GapCForm.cubeImg L R x₀, v' x = v x - k) ∧
      TrialUpdates.torusGradNormSq L v' ≤ 650 * gradOn (outerImg L R x₀) v := by
  refine ⟨cubeMean fun u : Cube3D (6 * R) => v (embedCube6 L R x₀ u),
    tentCutoffFn x₀ fun u : Cube3D (6 * R) => v (embedCube6 L R x₀ u), fun x hx => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (Finset.mem_filter.1 hx).2
    have h := (Finset.mem_filter.1 hu).2
    rw [tentCutoffFn_emb hL]
    have h1 : tent3D R u = 1 := by
      unfold tent3D
      rw [tent1D_eq_one hR (h 0).1 (h 0).2, tent1D_eq_one hR (h 1).1 (h 1).2,
        tent1D_eq_one hR (h 2).1 (h 2).2]; norm_num
    rw [h1, Complex.ofReal_one, one_mul]
  · exact (tent_cutoff_grad_le hR hL x₀ _).trans
      (mul_le_mul_of_nonneg_left (cubeGradSq_le_gradOn hL x₀ v) (by norm_num))

/-- **Local form bound.** A form that kills constants and is small in the energy norm with the torus
gradient is small in the energy norm with the gradient on the doubled cube. -/
theorem local_of_torus {D : ℕ} (site : Fin D → Torus3D L) {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    {R : ℕ} (hR : 1 ≤ R) (hL : 6 * R < L) (x₀ : Torus3D L)
    (hin : ∀ a, site a ∈ GapCForm.cubeImg L R x₀) (Λ : (Fin D → ℂ) → ℝ)
    (hconst : ∀ (f : Fin D → ℂ) (c : ℂ), Λ (fun p => f p - c) = Λ f)
    (hrec : ∀ (f : Fin D → ℂ) (v : Torus3D L → ℂ), |Λ f| ≤ δ * GapAL.splitEnergy site b f v)
    (f : Fin D → ℂ) (v : Torus3D L → ℂ) :
    |Λ f| ≤ 650 * δ * ((∑ a, ‖f a - v (site a)‖ ^ 2) + b⁻¹ * gradOn (outerImg L R x₀) v) := by
  obtain ⟨k, v', h1, h2⟩ := exists_cutoff hR hL x₀ v
  have h := hrec (fun p => f p - k) v'
  rw [hconst] at h
  refine h.trans ?_
  unfold GapAL.splitEnergy Traces.vecNormSq
  have h3 : ∀ a, f a - k - v' (site a) = f a - v (site a) := fun a => by rw [h1 _ (hin a)]; ring
  simp only [h3]
  have h4 : 0 ≤ ∑ a, ‖f a - v (site a)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hb.le)
  calc _ ≤ δ * (650 * ((∑ a, ‖f a - v (site a)‖ ^ 2) + b⁻¹ * gradOn (outerImg L R x₀) v)) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ
    _ = _ := by ring

end

end Anderson3D.GapAJoin
