import Anderson3D.VarStepClock
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# One bound for the constants on a large set of steps

For every step the finished proof gives its own constants. Baire's theorem gives a single bound that
works for a set of steps which is non-meagre in every part of an interval, so dense there.

* `exists_fat`: if every point of an interval has some `N : ℕ` with `P q N`, then one `N` works on a
  set that is non-meagre in every open part of a smaller interval.
* `Fat.refine`: the same for a second countable choice inside such a set.
* `Fat.diff_countable`, `Fat.exists_near`: countable sets may be removed; the set is dense.
-/

namespace Anderson3D.VarStep

open Set Filter Topology

/-- `Q` is non-meagre in every nonempty open part of `I`. -/
def Fat (Q I : Set ℝ) : Prop := ∀ U : Set ℝ, IsOpen U → U.Nonempty → U ⊆ I → ¬ IsMeagre (Q ∩ U)

lemma Fat.mono_left {Q Q' I : Set ℝ} (h : Fat Q I) (hQ : Q ⊆ Q') : Fat Q' I :=
  fun U h1 h2 h3 hm => h U h1 h2 h3 (hm.mono (inter_subset_inter_left _ hQ))

lemma Fat.mono_right {Q I I' : Set ℝ} (h : Fat Q I) (hI : I' ⊆ I) : Fat Q I' :=
  fun U h1 h2 h3 => h U h1 h2 (h3.trans hI)

/-- An interval is non-meagre in each of its open parts. -/
lemma fat_self (I : Set ℝ) : Fat I I := fun U h1 h2 h3 hm => by
  rw [inter_eq_self_of_subset_right h3] at hm
  exact not_isMeagre_of_isOpen h1 h2 hm

lemma Fat.diff_meagre {Q I M : Set ℝ} (h : Fat Q I) (hM : IsMeagre M) : Fat (Q \ M) I := by
  intro U h1 h2 h3 hm
  refine h U h1 h2 h3 ((hm.union hM).mono fun x hx => ?_)
  by_cases hxM : x ∈ M
  · exact Or.inr hxM
  · exact Or.inl ⟨⟨hx.1, hxM⟩, hx.2⟩

lemma isMeagre_countable {M : Set ℝ} (hM : M.Countable) : IsMeagre M := by
  have : M = ⋃ x ∈ M, {x} := by simp
  rw [this]
  refine isMeagre_biUnion hM fun x _ => ?_
  exact IsNowhereDense.isMeagre (by
    rw [IsNowhereDense, closure_singleton, interior_singleton])

lemma Fat.diff_countable {Q I M : Set ℝ} (h : Fat Q I) (hM : M.Countable) : Fat (Q \ M) I :=
  h.diff_meagre (isMeagre_countable hM)

/-- **Refinement**: a countable cover of `Q` has a member which is non-meagre in every open part of a
smaller open interval. -/
theorem Fat.refine {ι : Type*} [Countable ι] {Q I : Set ℝ} (h : Fat Q I) (hI : IsOpen I) (hne : I.Nonempty)
    {A : ι → Set ℝ} (hA : Q ⊆ ⋃ i, A i) :
    ∃ i, ∃ a b : ℝ, a < b ∧ Icc a b ⊆ I ∧ Fat (Q ∩ A i) (Ioo a b) := by
  by_contra hc
  push Not at hc
  -- every member is meagre in some part of every open part of `I`; so the bad open sets are dense
  have key : ∀ i, IsMeagre (Q ∩ A i ∩ I) := by
    intro i
    let 𝒰 : Set (Set ℝ) := {U | IsOpen U ∧ U ⊆ I ∧ IsMeagre (Q ∩ A i ∩ U)}
    obtain ⟨T, hTc, hT𝒰, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable 𝒰 fun U hU => hU.1
    set W := ⋃₀ 𝒰 with hW
    have hWo : IsOpen W := isOpen_sUnion fun U hU => hU.1
    have h1 : IsMeagre (Q ∩ A i ∩ W) := by
      rw [← hTU, sUnion_eq_biUnion, inter_iUnion₂]
      exact isMeagre_biUnion hTc fun U hU => (hT𝒰 hU).2.2
    have h2 : I ⊆ closure W := by
      intro x hx
      rw [mem_closure_iff]
      intro O hO hxO
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter hI) x ⟨hxO, hx⟩
      have hsub : Icc (x - ε / 2) (x + ε / 2) ⊆ O ∩ I := fun y hy => hb (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
      have h3 := hc i (x - ε / 2) (x + ε / 2) (by linarith) (hsub.trans inter_subset_right)
      unfold Fat at h3
      push Not at h3
      obtain ⟨U, k1, ⟨y, hy⟩, k3, k4⟩ := h3
      have k5 : U ⊆ O ∩ I := (k3.trans Ioo_subset_Icc_self).trans hsub
      exact ⟨y, (k5 hy).1, U, ⟨k1, k5.trans inter_subset_right, k4⟩, hy⟩
    have h3 : IsNowhereDense (closure W \ W) := by
      have hcl : IsClosed (closure W \ W) := isClosed_closure.sdiff hWo
      rw [IsNowhereDense, hcl.closure_eq, interior_eq_empty_iff_dense_compl, dense_iff_inter_open]
      intro O hO ⟨y, hy⟩
      by_cases hyW : y ∈ closure W
      · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hyW O hO hy
        exact ⟨z, hz1, fun hz => hz.2 hz2⟩
      · exact ⟨y, hy, fun hz => hyW hz.1⟩
    refine (h1.union h3.isMeagre).mono fun x hx => ?_
    by_cases hxW : x ∈ W
    · exact Or.inl ⟨hx.1, hxW⟩
    · exact Or.inr ⟨h2 hx.2, hxW⟩
  refine h I hI hne le_rfl ((isMeagre_iUnion key).mono fun x hx => ?_)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hA hx.1)
  exact mem_iUnion.2 ⟨i, ⟨hx.1, hi⟩, hx.2⟩

/-- **One bound on a large set.** -/
theorem exists_fat {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) {P : ℝ → ℕ → Prop}
    (hP : ∀ q ∈ I, ∃ N, P q N) :
    ∃ N : ℕ, ∃ a b : ℝ, a < b ∧ Icc a b ⊆ I ∧ Fat {q | q ∈ I ∧ P q N} (Ioo a b) := by
  obtain ⟨N, a, b, h1, h2, h3⟩ := (fat_self I).refine hI hne (A := fun N => {q | P q N})
    fun q hq => mem_iUnion.2 (hP q hq)
  exact ⟨N, a, b, h1, h2, h3⟩

/-- The set is dense in the interval, also after a countable set is removed. -/
theorem Fat.exists_near {Q I : Set ℝ} (h : Fat Q I) (hI : IsOpen I) {x ε : ℝ} (hx : x ∈ I) (hε : 0 < ε)
    {M : Set ℝ} (hM : M.Countable) : ∃ q ∈ Q, q ∈ I ∧ q ∉ M ∧ |q - x| < ε := by
  by_contra hc
  push Not at hc
  refine h.diff_countable hM (I ∩ Metric.ball x ε) (hI.inter Metric.isOpen_ball)
    ⟨x, hx, Metric.mem_ball_self hε⟩ inter_subset_left ?_
  convert IsMeagre.empty
  rw [eq_empty_iff_forall_notMem]
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  rw [Metric.mem_ball, Real.dist_eq] at h4
  exact absurd h4 (not_lt.2 (hc q h1 h3 h2))

end Anderson3D.VarStep
