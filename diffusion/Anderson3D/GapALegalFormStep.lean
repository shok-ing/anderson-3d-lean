import Anderson3D.GapALegalFormMid

/-!
# Part A, O1/O2: the sweep one step at a time

`SiteStep η ε M M' i` lists what one step of the algorithm can do at a site: nothing, install it,
process its slot (the mass leaves `1`, the comparison weight `p_i` is kept exactly), or convert it
(the normalization changes by a factor within `η` of `1`, the weight by at most `1 + ε` in `p⁻²`).
`StepPath`: a sequence of such steps from a state in which every site of `A₀` has mass one.

It gives the hypotheses of `hB_pre_of_sweep`, `hX_rel_of_mass` and `p_ratio_of_path`:
`MassPath`, `ConvData`, `WeightPath … 1 ε`, the nonvanishing of `A_i` and the sign of `p_i`.
`glueSeq`: concatenation of the sequences of the tiles.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

variable {L : ℕ} [NeZero L]

/-- One step of the algorithm at the site `i`. -/
inductive SiteStep (η ε : ℝ) (M M' : MassState L) (i : Torus3D L) : Prop
  | idle (hc : MassState.CoreEq (M'.site i) (M.site i)) (hm : M'.mass i = M.mass i)
  | gone (h : (M'.site i).kind = .terminal)
  | slot (hk : (M'.site i).kind = (M.site i).kind) (hm : M'.mass i ≠ 1) (hA : M'.A i ≠ 0)
      (hp : massP M' i = massP M i)
  | conv (hc : (M.site i).kind = .coupled) (hk : (M'.site i).kind = .auxiliary)
      (hm : M'.mass i = M.mass i) (hA : M'.A i ≠ 0) (hη : ‖M'.A i / M.A i - 1‖ ≤ η)
      (hp0 : 0 ≤ massP M i → 0 ≤ massP M' i)
      (hp : (massP M i)⁻¹ ^ 2 ≤ (1 + ε) * (massP M' i)⁻¹ ^ 2)

/-- A sequence of steps from a state in which every site of `A₀` survives with mass one. -/
structure StepPath (A₀ : Finset (Torus3D L)) (n : ℕ) (M : ℕ → MassState L) (η ε : ℝ) : Prop where
  act₀ : (M 0).act = A₀
  mass₀ : ∀ i ∈ A₀, (M 0).mass i = 1
  A₀_ne : ∀ i ∈ A₀, (M 0).A i ≠ 0
  p₀_nn : ∀ i ∈ A₀, 0 ≤ massP (M 0) i
  t_eq : ∀ k < n, (M (k + 1)).t = (M k).t
  site : ∀ k < n, ∀ i, SiteStep η ε (M k) (M (k + 1)) i

variable {A₀ : Finset (Torus3D L)} {n : ℕ} {M : ℕ → MassState L} {η ε : ℝ}

lemma SiteStep.act {M M' : MassState L} {i : Torus3D L} (h : SiteStep η ε M M' i) (hi : i ∈ M'.act) :
    i ∈ M.act := by
  cases h with
  | idle hc hm => exact (MassState.act_iff_of_core hc).1 hi
  | gone h => exact absurd h (MassState.mem_act.1 hi)
  | slot hk hm hA hp => rw [MassState.mem_act] at hi ⊢; rwa [← hk]
  | conv hc hk hm hA hη hp0 hp => rw [MassState.mem_act, hc]; exact fun h => by cases h

lemma massP_congr {M M' : MassState L} (ht : M'.t = M.t) {i : Torus3D L}
    (hc : MassState.CoreEq (M'.site i) (M.site i)) (hm : M'.mass i = M.mass i) :
    massP M' i = massP M i := by
  unfold massP; rw [MassState.A_congr ht hc hm, hc.2.2.2]

namespace StepPath

variable (h : StepPath A₀ n M η ε)
include h

lemma act_sub (k : ℕ) (hk : k ≤ n) : (M k).act ⊆ A₀ := by
  induction k with
  | zero => exact h.act₀.le
  | succ k ih => exact fun i hi => ih (by omega) ((h.site k hk i).act hi)

/-- The normalization of a survivor never vanishes and its weight is never negative. -/
lemma A_p (k : ℕ) (hk : k ≤ n) : ∀ i ∈ (M k).act, (M k).A i ≠ 0 ∧ 0 ≤ massP (M k) i := by
  induction k with
  | zero => intro i hi; rw [h.act₀] at hi; exact ⟨h.A₀_ne i hi, h.p₀_nn i hi⟩
  | succ k ih =>
    intro i hi
    have hs := h.site k hk i
    obtain ⟨h1, h2⟩ := ih (by omega) i (hs.act hi)
    cases hs with
    | idle hc hm =>
      rw [MassState.A_congr (h.t_eq k hk) hc hm, massP_congr (h.t_eq k hk) hc hm]; exact ⟨h1, h2⟩
    | gone h' => exact absurd h' (MassState.mem_act.1 hi)
    | slot hk' hm hA hp => exact ⟨hA, hp ▸ h2⟩
    | conv hc hk' hm hA hη hp0 hp => exact ⟨hA, hp0 h2⟩

lemma t_all (k : ℕ) (hk : k ≤ n) : (M k).t = (M 0).t := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h.t_eq k hk).trans (ih (by omega))

theorem massPath : MassPath A₀ n M where
  start := fun i hi => ⟨h.act₀ ▸ hi, h.mass₀ i hi⟩
  act_anti := fun k hk i hi => (h.site k hk i).act hi
  mass_anti := fun k hk i hi hm' => by
    cases h.site k hk i with
    | idle hc hm => rw [← hm]; exact hm'
    | gone h' => exact absurd h' (MassState.mem_act.1 hi)
    | slot hk' hm hA hp => exact absurd hm' hm
    | conv hc hk' hm hA hη hp0 hp => rw [← hm]; exact hm'

theorem convData : ConvData A₀ n M η where
  factor := fun k hk hal i hi hm1 => by
    have hiA := h.act_sub k hk.le hi
    have hbit : (Sum.inl ⟨i, hiA⟩ : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ∈ portAlive A₀ (M (k + 1)) := by
      rw [hal]; exact mem_portAlive.2 ⟨hi, hm1⟩
    obtain ⟨hi', hm'⟩ := mem_portAlive.1 hbit
    cases h.site k hk i with
    | idle hc hm => exact Or.inl (MassState.A_congr (h.t_eq k hk) hc hm)
    | gone h' => exact absurd h' (MassState.mem_act.1 hi')
    | slot hk' hm hA hp => exact absurd hm' hm
    | conv hc hk' hm hA hη hp0 hp =>
      exact Or.inr ⟨hc, by rw [hk']; exact (fun h => by cases h), hη⟩
  stays := fun k hk i hi => by
    cases h.site k hk i with
    | idle hc hm => rwa [hc.1]
    | gone h' => rw [h']; exact fun h => by cases h
    | slot hk' hm hA hp => rwa [hk']
    | conv hc hk' hm hA hη hp0 hp => exact absurd hc hi

/-- A site is converted at most once, so its weight changes in at most one step. -/
theorem weightPath (hε : 0 ≤ ε) : WeightPath n M 1 ε where
  step := fun k hk i hi => by
    have key : ∀ x : ℝ, x ^ 2 ≤ (1 + ε) * x ^ 2 := fun x => by nlinarith [sq_nonneg x]
    cases h.site k hk i with
    | idle hc hm => rw [massP_congr (h.t_eq k hk) hc hm]; exact key _
    | gone h' => exact absurd h' (MassState.mem_act.1 hi)
    | slot hk' hm hA hp => rw [hp]; exact key _
    | conv hc hk' hm hA hη hp0 hp => exact hp
  count := fun i hi => by
    have hact : ∀ j, ∀ k, k + j = n → i ∈ (M k).act := by
      intro j
      induction j with
      | zero => intro k hk; rw [add_zero] at hk; rw [hk]; exact hi
      | succ j ih => intro k hk; exact (h.site k (by omega) i).act (ih (k + 1) (by omega))
    have hch : ∀ k < n, massP (M (k + 1)) i ≠ massP (M k) i →
        ((M k).site i).kind = .coupled ∧ ((M (k + 1)).site i).kind ≠ .coupled := by
      intro k hk hne
      cases h.site k hk i with
      | idle hc hm => exact absurd (massP_congr (h.t_eq k hk) hc hm) hne
      | gone h' => exact absurd h' (MassState.mem_act.1 (hact (n - (k + 1)) (k + 1) (by omega)))
      | slot hk' hm hA hp => exact absurd hp hne
      | conv hc hk' hm hA hη hp0 hp => exact ⟨hc, by rw [hk']; exact fun h => by cases h⟩
    have hst : ∀ a b, a ≤ b → b ≤ n → ((M a).site i).kind ≠ .coupled →
        ((M b).site i).kind ≠ .coupled := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact fun _ h => h
      | succ b _ ih => intro hb ha; exact h.convData.stays b hb i (ih (by omega) ha)
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    rw [Finset.mem_range] at ha1 hb1
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd (hch b hb1 hb2).1 (hst (a + 1) b hab hb1.le (hch a ha1 ha2).2)
    · exact hab
    · exact absurd (hch a ha1 ha2).1 (hst (b + 1) a hab ha1.le (hch b hb1 hb2).2)

/-- `hp_out_rel` along the path. -/
theorem p_ratio (hε : 0 ≤ ε) {i : Torus3D L} (hi : i ∈ (M n).act) :
    (massP (M 0) i)⁻¹ ^ 2 ≤ (1 + ε) * (massP (M n) i)⁻¹ ^ 2 := by
  have := p_ratio_of_path hε (h.weightPath hε) h.massPath.act_anti hi
  rwa [pow_one] at this

end StepPath

/-! ### Concatenation -/

section Glue

variable {X : Type*} (ℓ : ℕ → ℕ) (Y : ℕ → ℕ → X)

/-- Start of block `j`. -/
def glueBd (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, ℓ i

/-- Position (block, offset) of step `k`. -/
def gluePos : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => if (gluePos k).2 + 1 < ℓ (gluePos k).1 then ((gluePos k).1, (gluePos k).2 + 1)
      else ((gluePos k).1 + 1, 0)

/-- Concatenated sequence. -/
def glueSeq (k : ℕ) : X := Y (gluePos ℓ k).1 (gluePos ℓ k).2

lemma glueBd_succ (j : ℕ) : glueBd ℓ (j + 1) = glueBd ℓ j + ℓ j := Finset.sum_range_succ _ _

lemma glueBd_mono : Monotone (glueBd ℓ) :=
  monotone_nat_of_le_succ fun j => by rw [glueBd_succ]; omega

variable {ℓ Y}

lemma gluePos_eq (hℓ : ∀ j, 0 < ℓ j) (j : ℕ) : ∀ m < ℓ j, gluePos ℓ (glueBd ℓ j + m) = (j, m) := by
  induction j with
  | zero =>
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← add_assoc, gluePos, ih (by omega)]
      exact ite_eq_left hm
  | succ j ihj =>
    intro m
    induction m with
    | zero =>
      intro _
      have h1 := hℓ j
      have h2 : glueBd ℓ (j + 1) + 0 = glueBd ℓ j + (ℓ j - 1) + 1 := by rw [glueBd_succ]; omega
      rw [h2, gluePos, ihj (ℓ j - 1) (by omega)]
      exact ite_eq_right (by dsimp only; omega)
    | succ m ih =>
      intro hm
      rw [← add_assoc, gluePos, ih (by omega)]
      exact ite_eq_left hm

/-- Inside block `j`, both ends included. -/
lemma glueSeq_eq (hℓ : ∀ j, 0 < ℓ j) (hg : ∀ j, Y j (ℓ j) = Y (j + 1) 0) (j m : ℕ) (hm : m ≤ ℓ j) :
    glueSeq ℓ Y (glueBd ℓ j + m) = Y j m := by
  rcases hm.lt_or_eq with h | h
  · unfold glueSeq; rw [gluePos_eq hℓ j m h]
  · rw [h, ← glueBd_succ, hg]
    have := gluePos_eq hℓ (j + 1) 0 (hℓ _)
    rw [add_zero] at this
    unfold glueSeq; rw [this]

/-- Every step of the concatenation is a step of a block. -/
lemma glue_step (hℓ : ∀ j, 0 < ℓ j) (hg : ∀ j, Y j (ℓ j) = Y (j + 1) 0) {N : ℕ} {R : X → X → Prop}
    (hR : ∀ j < N, ∀ m < ℓ j, R (Y j m) (Y j (m + 1))) (k : ℕ) (hk : k < glueBd ℓ N) :
    R (glueSeq ℓ Y k) (glueSeq ℓ Y (k + 1)) := by
  induction N with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ N ih =>
    by_cases h : k < glueBd ℓ N
    · exact ih (fun j hj => hR j (by omega)) h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [glueBd_succ] at hk
      have hm : m < ℓ N := by omega
      rw [glueSeq_eq hℓ hg N m hm.le, add_assoc, glueSeq_eq hℓ hg N (m + 1) hm]
      exact hR N (by omega) m hm

end Glue

end

end Anderson3D.GapALegalForm
