import Anderson3D.GapCGroups

/-!
# Part C: the family numerics from per-class geometric bounds

Reduces `RetainedFamilyNumerics` to per-class statements:

* (class sums) "In each class the sizes grow along a geometric progression, so the sum of earlier
  additive costs at size `M` is at most `C M`": `∑_{j : Mo j ≤ X} Mo j ≤ C_o X` (ordinary stages
  `1..m`) and `∑_{j : Mc j ≤ X} Mc j ≤ C_c X` (clearing stages `1..J_clear`);
* (separation) `12 (C_o + C_c) M ≤ D` for every family, with `1 ≤ C_o + C_c`;
* (slopes) `∑ 6M/D ≤ 1/2` over all families;
* (caps) retained families satisfy `8 (C_o + C_c) M ≤ n`.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Ordinary stages `1..m`. -/
def ordStages (H : HorizonConfig P) : Finset ℕ := Finset.Icc 1 H.m

/-- Clearing stages `1..J_clear`. -/
def clrStages (H : HorizonConfig P) : Finset ℕ := Finset.Icc 1 H.J_clear

lemma sum_retained_le (k₁ k₂ : ℕ) (g : Bool × ℕ → ℝ) (hgo : ∀ j ∈ ordStages H, 0 ≤ g (false, j))
    (hgc : ∀ j ∈ clrStages H, 0 ≤ g (true, j))
    (p : Bool × ℕ → Prop) [DecidablePred p] :
    ∑ f ∈ (retainedFamilyIndex H k₁ k₂).filter p, g f ≤
      ∑ j ∈ (ordStages H).filter (fun j => p (false, j)), g (false, j) +
      ∑ j ∈ (clrStages H).filter (fun j => p (true, j)), g (true, j) := by
  classical
  set Go := ((ordStages H).filter (fun j => p (false, j))).image (fun j => (false, j))
  set Gc := ((clrStages H).filter (fun j => p (true, j))).image (fun j => (true, j))
  have hsub : (retainedFamilyIndex H k₁ k₂).filter p ⊆ Go ∪ Gc := by
    intro f hf
    obtain ⟨hfF, hpf⟩ := Finset.mem_filter.mp hf
    unfold retainedFamilyIndex at hfF
    rcases Finset.mem_union.mp hfF with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hpf⟩, rfl⟩)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hpf⟩, rfl⟩)
  have hdisj : Disjoint Go Gc := by
    rw [Finset.disjoint_left]
    intro f hfo hfc
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hfo
    obtain ⟨_, _, he⟩ := Finset.mem_image.mp hfc
    simp at he
  calc ∑ f ∈ (retainedFamilyIndex H k₁ k₂).filter p, g f ≤ ∑ f ∈ Go ∪ Gc, g f :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f hf _ => by
          rcases Finset.mem_union.mp hf with h | h
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
            exact hgo j (Finset.mem_filter.mp hj).1
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
            exact hgc j (Finset.mem_filter.mp hj).1)
    _ = ∑ f ∈ Go, g f + ∑ f ∈ Gc, g f := Finset.sum_union hdisj
    _ = _ := by
        rw [Finset.sum_image (fun a _ b _ h => by simpa using h),
          Finset.sum_image (fun a _ b _ h => by simpa using h)]

/-- **Per-class numerics ⇒ `RetainedFamilyNumerics`.** -/
theorem retainedFamilyNumerics_of_classes {Mo Mc : ℕ → ℕ} {Do Dc : ℕ → ℝ}
    {c_ord_cut c_clr_cut C_o C_c : ℝ} (hC1 : 1 ≤ C_o + C_c)
    (hAo : ∀ X : ℕ, ∑ j ∈ (ordStages H).filter (fun j => Mo j ≤ X), (Mo j : ℝ) ≤ C_o * X)
    (hAc : ∀ X : ℕ, ∑ j ∈ (clrStages H).filter (fun j => Mc j ≤ X), (Mc j : ℝ) ≤ C_c * X)
    (hDo : ∀ j ∈ ordStages H, 0 < Do j) (hDc : ∀ j ∈ clrStages H, 0 < Dc j)
    (hBo : ∀ j ∈ ordStages H, 12 * (C_o + C_c) * (Mo j : ℝ) ≤ Do j)
    (hBc : ∀ j ∈ clrStages H, 12 * (C_o + C_c) * (Mc j : ℝ) ≤ Dc j)
    (hslope : ∑ j ∈ ordStages H, 6 * (Mo j : ℝ) / Do j +
      ∑ j ∈ clrStages H, 6 * (Mc j : ℝ) / Dc j ≤ 1 / 2)
    (hcap : ∀ (n k₁ k₂ : ℕ), 1 ≤ n →
      (∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
      (∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
      (∀ j ∈ ordStages H, j < k₁ → 8 * (C_o + C_c) * (Mo j : ℝ) ≤ n) ∧
      (∀ j ∈ clrStages H, j < k₂ → 8 * (C_o + C_c) * (Mc j : ℝ) ≤ n)) :
    RetainedFamilyNumerics P H Mo Mc Do Dc c_ord_cut c_clr_cut := by
  classical
  intro n k₁ k₂ hn hk₁ hk₂ F
  -- membership facts
  have hmemF : ∀ f ∈ F, (f.1 = false ∧ f.2 ∈ ordStages H ∧ f.2 < k₁) ∨
      (f.1 = true ∧ f.2 ∈ clrStages H ∧ f.2 < k₂) := by
    intro f hf
    unfold F retainedFamilyIndex at hf
    rcases Finset.mem_union.mp hf with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hj0, h1, h2⟩ := Finset.mem_filter.mp hj
      exact Or.inl ⟨rfl, Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_range.mp hj0⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hj0, h1, h2⟩ := Finset.mem_filter.mp hj
      exact Or.inr ⟨rfl, Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_range.mp hj0⟩
  have hD : ∀ f ∈ F, 0 < famD Do Dc f := by
    intro f hf
    rcases hmemF f hf with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · simp only [famD, h1, Bool.false_eq_true, ↓reduceIte]; exact hDo _ h2
    · simp only [famD, h1, ↓reduceIte]; exact hDc _ h2
  have hB : ∀ f ∈ F, 12 * (C_o + C_c) * (famM Mo Mc f : ℝ) ≤ famD Do Dc f := by
    intro f hf
    rcases hmemF f hf with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · simp only [famD, famM, h1, Bool.false_eq_true, ↓reduceIte]; exact hBo _ h2
    · simp only [famD, famM, h1, ↓reduceIte]; exact hBc _ h2
  -- class sums below a threshold
  have hclass : ∀ X : ℕ, ∑ f ∈ F.filter (fun f => famM Mo Mc f ≤ X), (famM Mo Mc f : ℝ) ≤
      (C_o + C_c) * X := by
    intro X
    have h := sum_retained_le (H := H) k₁ k₂ (fun f => (famM Mo Mc f : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) (fun f => famM Mo Mc f ≤ X)
    simp only [famM, Bool.false_eq_true, ↓reduceIte] at h
    have h' := add_le_add (hAo X) (hAc X)
    calc _ ≤ _ := h
      _ ≤ C_o * X + C_c * X := h'
      _ = (C_o + C_c) * X := by ring
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · -- hb
    intro f hf
    have hsub : (F.erase f).filter (fun f' => famM Mo Mc f' ≤ famM Mo Mc f) ⊆
        F.filter (fun f' => famM Mo Mc f' ≤ famM Mo Mc f) :=
      Finset.filter_subset_filter _ (Finset.erase_subset f F)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun f' _ _ => (by positivity : (0 : ℝ) ≤ 2 * (famM Mo Mc f' : ℝ)))
    simp only [← Finset.mul_sum] at h1
    rw [← Finset.mul_sum]
    have h2 := hclass (famM Mo Mc f)
    have h3 := hB f hf
    have hM0 : (0 : ℝ) ≤ famM Mo Mc f := Nat.cast_nonneg _
    set S1 := ∑ i ∈ (F.erase f).filter (fun f' => famM Mo Mc f' ≤ famM Mo Mc f), (famM Mo Mc i : ℝ)
    set S2 := ∑ i ∈ F.filter (fun f' => famM Mo Mc f' ≤ famM Mo Mc f), (famM Mo Mc i : ℝ)
    set K := (C_o + C_c) * (famM Mo Mc f : ℝ)
    have h3' : 12 * K ≤ famD Do Dc f := by rw [show 12 * K = 12 * (C_o + C_c) * (famM Mo Mc f : ℝ) by ring]; exact h3
    linarith
  · -- hM
    intro f hf
    have h3 := hB f hf
    have hDf := hD f hf
    have hM0 : (0 : ℝ) ≤ famM Mo Mc f := Nat.cast_nonneg _
    have : 12 * (famM Mo Mc f : ℝ) ≤ 12 * (C_o + C_c) * (famM Mo Mc f : ℝ) := by nlinarith
    linarith
  · -- hslope
    have h := sum_retained_le (H := H) k₁ k₂ (fun f => 6 * (famM Mo Mc f : ℝ) / famD Do Dc f)
      (fun j hj => by
        simp only [famM, famD, Bool.false_eq_true, ↓reduceIte]
        exact div_nonneg (by positivity) (hDo j hj).le)
      (fun j hj => by
        simp only [famM, famD, ↓reduceIte]
        exact div_nonneg (by positivity) (hDc j hj).le)
      (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    simp only [famM, famD, Bool.false_eq_true, ↓reduceIte] at h
    exact h.trans hslope
  · -- hdef
    obtain ⟨hcapo, hcapc⟩ := hcap n k₁ k₂ hn hk₁ hk₂
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · rw [hFe, Finset.sum_empty]; positivity
    · obtain ⟨f₀, hf₀, hX⟩ := Finset.exists_mem_eq_sup F hFne (famM Mo Mc)
      have hle : ∀ f ∈ F, famM Mo Mc f ≤ famM Mo Mc f₀ := fun f hf => hX ▸ Finset.le_sup hf
      have hfilt : F.filter (fun f => famM Mo Mc f ≤ famM Mo Mc f₀) = F :=
        Finset.filter_true_of_mem hle
      have h2 := hclass (famM Mo Mc f₀)
      rw [hfilt] at h2
      have hcap0 : 8 * (C_o + C_c) * (famM Mo Mc f₀ : ℝ) ≤ n := by
        rcases hmemF f₀ hf₀ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have := hcapo _ h2 h3
          simp only [famM, h1, Bool.false_eq_true, ↓reduceIte]; exact this
        · have := hcapc _ h2 h3
          simp only [famM, h1, ↓reduceIte]; exact this
      rw [← Finset.mul_sum]
      linarith

end

end Anderson3D.GapC
