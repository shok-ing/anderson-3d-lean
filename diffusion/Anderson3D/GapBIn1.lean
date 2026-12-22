import Anderson3D.GapB3

/-!
# Part B inputs, section 1: locality of the pending component and of the clearing cut box

* `pendComp_inter`: the `R`-component of `x₀` in `S` equals its component in `S ∩ W`, as soon as the
  latter has no `S`-neighbour outside `W`.
* `clearingCutBox_inter`: the clearing cut box for the terminal set `T` equals the one for `T ∩ W`
  when it is contained in `W`.
* `pendComp_dist_le`: a component of cardinality `n` lies within `n R` of any of its points.
-/

namespace Anderson3D.GapBIn

open scoped BigOperators
open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.ResetGeom

variable {L : ℕ} [NeZero L]

lemma pendConn_mono {S S' : Finset (Torus3D L)} (h : S ⊆ S') {R : ℕ} {x y : Torus3D L}
    (hc : pendConn S R x y) : pendConn S' R x y := by
  induction hc with
  | refl => exact pendConn_refl S' R x
  | tail _ he ih => exact ih.tail ⟨h he.1, h he.2.1, he.2.2⟩

open Classical in
/-- **Locality of the pending component.** -/
theorem pendComp_inter {S W : Finset (Torus3D L)} {R : ℕ} {x₀ : Torus3D L} (hx : x₀ ∈ S ∩ W)
    (hW : ∀ z ∈ pendComp (S ∩ W) R x₀, ∀ w ∈ S, torusL1Dist L z w ≤ R → w ∈ W) :
    pendComp (S ∩ W) R x₀ = pendComp S R x₀ := by
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).1,
      pendConn_mono Finset.inter_subset_left h2⟩
  · intro z hz
    have hc : pendConn S R x₀ z := (Finset.mem_filter.mp hz).2
    clear hz
    induction hc with
    | refl => exact mem_pendComp_self hx
    | @tail b c _ he ih =>
      have hb := Finset.mem_filter.mp ih
      have hc : c ∈ S ∩ W := Finset.mem_inter.mpr ⟨he.2.1, hW b ih c he.2.1 he.2.2⟩
      exact Finset.mem_filter.mpr ⟨hc, hb.2.tail ⟨hb.1, hc, he.2.2⟩⟩

lemma pendComp_mem_components {S : Finset (Torus3D L)} {R : ℕ} {x₀ : Torus3D L} (hx : x₀ ∈ S) :
    pendComp S R x₀ ∈ pendComponents S R := Finset.mem_image_of_mem _ hx

lemma pendComp_dist_le {S : Finset (Torus3D L)} {R : ℕ} {x₀ z : Torus3D L} (hx : x₀ ∈ S)
    (hz : z ∈ pendComp S R x₀) : torusL1Dist L x₀ z + R ≤ (pendComp S R x₀).card * R := by
  have h := pendComp_diam_le (pendComp_mem_components hx) x₀ (mem_pendComp_self hx) z hz
  have hpos : 1 ≤ (pendComp S R x₀).card := Finset.card_pos.mpr ⟨z, hz⟩
  calc torusL1Dist L x₀ z + R ≤ ((pendComp S R x₀).card - 1) * R + R := by omega
    _ = (pendComp S R x₀).card * R := by
      obtain ⟨n, hn⟩ : ∃ n, (pendComp S R x₀).card = n + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
      rw [hn, Nat.add_sub_cancel]; ring

omit [NeZero L] in
lemma collapsedLenNat_inter {T W : Finset (Torus3D L)} :
    ∀ p : List (Torus3D L), (∀ v ∈ p, v ∈ W) → collapsedLenNat (T ∩ W) p = collapsedLenNat T p
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, h => by
    have hx : x ∈ W := h x List.mem_cons_self
    have hy : y ∈ W := h y (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := collapsedLenNat_inter (T := T) (y :: rest) fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp only [collapsedLenNat, Finset.mem_inter, hx, hy, and_true, ih]

/-- Every vertex of a path of zero collapsed length has zero collapsed distance to its end. -/
lemma zero_of_mem_zero_path {T : Finset (Torus3D L)} :
    ∀ {p : List (Torus3D L)} {x y : Torus3D L}, IsTorusPathBetween L x y p →
      collapsedLenNat T p = 0 → ∀ v ∈ p, collapsedDist L T v y = 0
  | [], _, _, h, _, _, _ => False.elim h.1
  | [a], x, y, h, _, v, hv => by
    have hy : a = y := Option.some.inj h.2.2
    have hv' : v = a := by simpa using hv
    subst hv'; subst hy; exact collapsedDist_self L T v
  | a :: b :: rest, x, y, h, h0, v, hv => by
    have htail : IsTorusPathBetween L b y (b :: rest) :=
      ⟨h.1.2, rfl, by simpa [List.getLast?_cons_cons] using h.2.2⟩
    have h0' : collapsedLenNat T (b :: rest) = 0 := by
      simp only [collapsedLenNat] at h0 ⊢; omega
    rcases List.mem_cons.mp hv with hva | hv'
    · have hle := collapsedDistNat_le_of_path T (x := v) (y := y) (p := a :: b :: rest)
        ⟨h.1, by rw [hva]; rfl, h.2.2⟩
      rw [h0] at hle
      simp [collapsedDist, Nat.le_zero.mp hle]
    · exact zero_of_mem_zero_path htail h0' v hv'

/-- **Locality of the clearing cut box.** -/
theorem clearingCutBox_inter (hL : 3 ≤ L) {T B W : Finset (Torus3D L)} {R : ℕ}
    (hW : clearingCutBox L T B R ⊆ W) :
    clearingCutBox L (T ∩ W) B R = clearingCutBox L T B R := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨y, hy, h0⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, le_antisymm ?_ (collapsedDist_nonneg L T x y)⟩
    exact h0 ▸ collapsedDist_mono_subset hL Finset.inter_subset_left x y
  · intro x hx
    obtain ⟨y, hy, h0⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨p, hp, hlen⟩ := exists_path_eq_collapsedDistNat hL T x y
    have h0n : collapsedLenNat T p = 0 := by
      rw [hlen]; unfold collapsedDist at h0; exact_mod_cast h0
    have hpW : ∀ v ∈ p, v ∈ W := fun v hv =>
      hW (Finset.mem_filter.mpr ⟨Finset.mem_univ v, y, hy, zero_of_mem_zero_path hp h0n v hv⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, ?_⟩
    have hle := collapsedDistNat_le_of_path (T ∩ W) hp
    rw [collapsedLenNat_inter p hpW, h0n] at hle
    simp [collapsedDist, Nat.le_zero.mp hle]

end Anderson3D.GapBIn
