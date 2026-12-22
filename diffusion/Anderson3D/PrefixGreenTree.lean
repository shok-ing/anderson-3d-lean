import Anderson3D.PrefixGreenGram
import Anderson3D.PrefixTree

/-!
# Rule for `PrefixTree`: the tested norm of the second Laplacian record

`tameOn_testNorm`, `tameOn_recLN`: if the raw Laplacian record is tame (in a fixed chart of the ports), so is
the norm which the clause `lapN` tests, although it is computed with the Laplacian of the whole torus.
The limits are `limNorm p b₀ R₀`, with the Green function of `ℤ³`.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixGreen

open Filter Topology Set Matrix
open Anderson3D.FreeStart Anderson3D.GapAL Anderson3D.OrdinaryTile Anderson3D.StageState
open scoped Matrix.Norms.L2Operator

noncomputable section

section Conv

variable {X : Type*} {l : ℝ → Filter X} {D : ℕ} {L : X → ℕ} [∀ x, NeZero (L x)] {p : Fin D → Site3D}
  {π : ∀ x, Fin D → Torus3D (L x)} {b : X → ℝ} {b₀ : ℝ}

/-- **Rule for `PrefixTree`**: if the raw record is tame, so is the tested norm. -/
theorem tameOn_testNorm {C : Set ℝ} (hne : ∀ κ ∈ C, NeBot (l κ)) (hL : ∀ κ ∈ C, Tendsto L (l κ) atTop)
    (hb : ∀ x, 0 < b x) (hbt : ∀ κ ∈ C, Tendsto b (l κ) (𝓝 b₀))
    (hπ : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ a a', π x a - π x a' = red (L x) (p a - p a'))
    {R : ℝ → X → Matrix (Fin D) (Fin D) ℂ} (hR : PrefixTree.TameOn l C R)
    (hN : ∀ κ ∈ C, ∀ᶠ x in l κ, (R κ x)ᴴ = R κ x ∧ R κ x *ᵥ (fun _ => 1) = 0) :
    PrefixTree.TameOn l C fun κ x => ‖invT (π x) (hb x) * R κ x * invT (π x) (hb x)‖ := by
  obtain ⟨B, Y, hB, hY, h⟩ := hR
  refine ⟨B, limNorm p b₀ '' Y, hB, hY.image _, fun κ hκ hn => ?_⟩
  obtain ⟨R₀, hR₀, ht⟩ := h κ hκ hn
  have := hne κ hκ
  have hb₀ : 0 ≤ b₀ := ge_of_tendsto (hbt κ hκ) (Eventually.of_forall fun x => (hb x).le)
  have h1 : R₀ᴴ = R₀ := tendsto_nhds_unique_of_eventuallyEq
    (((Continuous.matrix_conjTranspose continuous_id).tendsto R₀).comp ht) ht ((hN κ hκ).mono fun x h => h.1)
  have h2 : R₀ *ᵥ (fun _ => 1) = 0 := tendsto_nhds_unique_of_eventuallyEq
    (((Continuous.matrix_mulVec continuous_id continuous_const).tendsto R₀).comp ht)
    (tendsto_const_nhds (x := (0 : Fin D → ℂ))) ((hN κ hκ).mono fun x h => h.2)
  exact ⟨_, mem_image_of_mem _ hR₀, testNorm_tendsto (hL κ hκ) hb (hbt κ hκ) hb₀ (hπ κ hκ) ht h1 h2⟩

end Conv

section Tile

variable {X : Type*} {l : ℝ → Filter X} {D : ℕ} {P : X → ScaleParams} {H : ∀ x, HorizonConfig (P x)}
  {s j : X → ℕ} {T : ∀ x, TileConfig (P x) (H x) (s x) (j x)} {e : ∀ x, Fin D ≃ PortIdx (T x)}
  {p : Fin D → Site3D} {b₀ : ℝ}

/-- **Rule for the run**: the horizon, the tile and its state depend on `x`, the state also on `κ`.  If the
raw record is tame in a fixed chart, so is the quantity tested in the clause `lapN`. -/
theorem tameOn_recLN {C : Set ℝ} (hne : ∀ κ ∈ C, NeBot (l κ))
    (hL : ∀ κ ∈ C, Tendsto (fun x => (H x).L) (l κ) atTop)
    (hb : ∀ κ ∈ C, Tendsto (fun x => (H x).clock 0 * (T x).t) (l κ) (𝓝 b₀))
    (hπ : ∀ κ ∈ C, ∀ᶠ x in l κ, ∀ a a', portSite (T x) (e x a) - portSite (T x) (e x a') = red (H x).L (p a - p a'))
    {st : ℝ → ∀ x, TileExecState (P x) (H x) (T x)}
    (hR : PrefixTree.TameOn l C fun κ x => (rawL (T x) (st κ x)).submatrix (e x) (e x))
    (hN : ∀ κ ∈ C, ∀ᶠ x in l κ, RawLap (T x) (st κ x)) :
    PrefixTree.TameOn l C fun κ x => ‖recLN (T x) (st κ x)‖ := by
  refine (tameOn_testNorm (π := fun x => portSite (T x) ∘ e x) (p := p) hne hL (fun x => tb_pos (T x)) hb hπ hR
    fun κ hκ => (hN κ hκ).mono fun x hx => ⟨?_, ?_⟩).congr
      fun κ _ => Eventually.of_forall fun x => (norm_recLN_reindex (T x) (st κ x) (e x)).symm
  · rw [Matrix.conjTranspose_submatrix, hx.1]
  · funext a
    have h := congrFun hx.2 (e x a)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_one, Pi.zero_apply] at h ⊢
    rw [← h]
    exact Equiv.sum_comp (e x) fun c => rawL (T x) (st κ x) (e x a) c

end Tile

end

end Anderson3D.PrefixGreen
