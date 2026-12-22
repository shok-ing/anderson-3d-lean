import Anderson3D.MomAvgEnds
import Anderson3D.MsdPerc

/-!
# Components of a mask: clusters, sizes, and rows of the resolvent outside the mask

* `conn_iff`, `comp_eq`: components are the classes of an equivalence relation on the mask.
* `clus_comp`: the clusters needed by `block_avg`, with `P` the complement of the mask and sizes `cSize`.
* `cSize_pow_sum`: the moments of `cSize` from those of the components.
* `local_comm`: the rows of the resolvent through a commutator with the neighbourhood of a component. The cost is a power of the
  radius times the largest entry.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset Matrix AndersonTools.Traces
open scoped BigOperators ComplexOrder

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S] (G : Geo S) (T : S → Prop)

/-- One step inside the mask. -/
def stepR (a b : S) : Prop := T a ∧ T b ∧ G.d a b ≤ 4

variable {G T}

lemma conn_iff {x y : S} : Conn (G := G) T x y ↔ T x ∧ Relation.ReflTransGen (stepR G T) x y := by
  constructor
  · rintro ⟨n, γ, h0, hn, hT, hs⟩
    refine ⟨h0 ▸ hT 0 (Nat.zero_le _), ?_⟩
    have h : ∀ k ≤ n, Relation.ReflTransGen (stepR G T) x (γ k) := fun k => by
      induction k with
      | zero => intro _; rw [h0]
      | succ k ih => exact fun hk => (ih (by omega)).tail ⟨hT k (by omega), hT _ hk, hs k (by omega)⟩
    exact hn ▸ h n le_rfl
  · rintro ⟨hx, h⟩
    induction h with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun _ _ => hx, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, γ, h0, hn, hT, hs⟩ := ih
      refine ⟨n + 1, fun k => if k ≤ n then γ k else c, by simp [h0], by simp, fun k _ => ?_, fun k hk => ?_⟩
      · by_cases h : k ≤ n
        · simp only [h, ↓reduceIte]; exact hT k h
        · simp only [h, ↓reduceIte]; exact hbc.2.1
      · by_cases h : k + 1 ≤ n
        · simp only [h, show k ≤ n by omega, ↓reduceIte]; exact hs k (by omega)
        · have e : k = n := by omega
          subst e
          simp only [le_refl, h, ↓reduceIte, hn]; exact hbc.2.2

lemma mem_comp {x y : S} : y ∈ comp G T x ↔ Conn (G := G) T x y := by simp [comp]

lemma comp_self {x : S} (hx : T x) : x ∈ comp G T x := mem_comp.2 (conn_iff.2 ⟨hx, .refl⟩)

lemma comp_mask {x y : S} (h : y ∈ comp G T x) : T y := by
  obtain ⟨n, γ, _, hn, hT, _⟩ := mem_comp.1 h
  exact hn ▸ hT n le_rfl

lemma comp_step {x y z : S} (h : y ∈ comp G T x) (hz : T z) (hd : G.d y z ≤ 4) : z ∈ comp G T x := by
  have h1 := conn_iff.1 (mem_comp.1 h)
  exact mem_comp.2 (conn_iff.2 ⟨h1.1, h1.2.tail ⟨comp_mask h, hz, hd⟩⟩)

lemma comp_eq {x y : S} (h : y ∈ comp G T x) : comp G T y = comp G T x := by
  have h1 := conn_iff.1 (mem_comp.1 h)
  have : Std.Symm (stepR G T) := ⟨fun a b h => ⟨h.2.1, h.1, by rw [G.symm]; exact h.2.2⟩⟩
  have h2 : Relation.ReflTransGen (stepR G T) y x := symm_of (Relation.ReflTransGen (stepR G T)) h1.2
  ext z
  rw [mem_comp, mem_comp, conn_iff, conn_iff]
  exact ⟨fun h3 => ⟨h1.1, h1.2.trans h3.2⟩, fun h3 => ⟨comp_mask h, h2.trans h3.2⟩⟩

lemma comp_dist {x y : S} (h : y ∈ comp G T x) : G.d x y ≤ compRad G T x := le_sup (f := fun y => G.d x y) h

/-! ### Clusters -/

variable (G T)

open Classical in
/-- The clusters, indexed by sets. -/
def clC (κ : Finset S) : Finset S := if κ ∈ univ.image (comp G T) then κ else ∅

/-- Neighbourhood. -/
def clN (r : ℕ) (κ : Finset S) : Finset S := univ.filter fun y => ∃ a ∈ clC G T κ, G.d a y ≤ r

open Classical in
/-- The complement of the mask. -/
def offM : Finset S := univ.filter fun x => ¬ T x

/-- Size function. -/
def cSize (i : S) : ℝ := 1 + 125 * ∑ κ, if i ∈ clN G T 2 κ then ((clC G T κ).card : ℝ) else 0

variable {G T}

lemma mem_clC {κ : Finset S} {a : S} (h : a ∈ clC G T κ) : a ∈ comp G T a ∧ κ = comp G T a ∧ clC G T κ = κ := by
  unfold clC at h ⊢
  split_ifs at h ⊢ with h1
  · obtain ⟨x, _, rfl⟩ := mem_image.1 h1
    exact ⟨comp_self (comp_mask h), (comp_eq h).symm, rfl⟩
  · simp at h

lemma mem_clN {r : ℕ} {κ : Finset S} {y : S} : y ∈ clN G T r κ ↔ ∃ a ∈ clC G T κ, G.d a y ≤ r := by simp [clN]

lemma mem_offM {x : S} : x ∈ offM T ↔ ¬ T x := by simp [offM]

lemma clC_near {κ : Finset S} {a y : S} (ha : a ∈ clC G T κ) (hy : T y) (h : G.d a y ≤ 4) : y ∈ clC G T κ := by
  obtain ⟨h1, h2, h3⟩ := mem_clC ha
  rw [h3, h2]; exact comp_step h1 hy h

lemma clN_unique {κ κ' : Finset S} {i : S} (h : i ∈ clN G T 2 κ) (h' : i ∈ clN G T 2 κ') : κ = κ' := by
  obtain ⟨a, ha, h1⟩ := mem_clN.1 h
  obtain ⟨b, hb, h2⟩ := mem_clN.1 h'
  have h3 := G.tri a i b
  rw [G.symm i b] at h3
  have h4 := (mem_clC (clC_near ha (comp_mask (mem_clC hb).1) (by omega : G.d a b ≤ 4))).2.1
  rw [h4]; exact (mem_clC hb).2.1.symm

lemma clN_card (κ : Finset S) : ((clN G T 2 κ).card : ℝ) ≤ 125 * ((clC G T κ).card : ℝ) := by
  have h : clN G T 2 κ ⊆ (clC G T κ).biUnion fun a => univ.filter fun y => G.d a y ≤ 2 := fun y hy => by
    obtain ⟨a, ha, h1⟩ := mem_clN.1 hy
    exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨mem_univ _, h1⟩⟩
  have h2 := (card_le_card h).trans (card_biUnion_le_card_mul _ _ 125 fun a _ => G.ball a 2)
  rw [mul_comm]; exact_mod_cast h2

lemma cSize_eq {κ : Finset S} {i : S} (h : i ∈ clN G T 2 κ) : cSize G T i = 1 + 125 * ((clC G T κ).card : ℝ) := by
  unfold cSize
  rw [sum_eq_single κ]
  · rw [ite_eq_left h]
  · intro κ' _ hne
    exact ite_eq_right fun h' => hne (clN_unique h' h)
  · exact fun h' => absurd (mem_univ _) h'

lemma cSize_one (i : S) : 1 ≤ cSize G T i := by
  unfold cSize
  have : 0 ≤ ∑ κ, if i ∈ clN G T 2 κ then ((clC G T κ).card : ℝ) else 0 := sum_nonneg fun κ _ => by split_ifs <;> positivity
  linarith

/-- The size is `1` or comes from a component at distance at most `2`. -/
lemma cSize_cases (i : S) : cSize G T i = 1 ∨ ∃ a, G.d i a ≤ 2 ∧ 1 ≤ (comp G T a).card ∧ cSize G T i = 1 + 125 * ((comp G T a).card : ℝ) := by
  by_cases h : ∃ κ, i ∈ clN G T 2 κ
  · obtain ⟨κ, hκ⟩ := h
    obtain ⟨a, ha, h1⟩ := mem_clN.1 hκ
    obtain ⟨h2, h3, h4⟩ := mem_clC ha
    exact Or.inr ⟨a, by rw [G.symm]; exact h1, card_pos.2 ⟨a, h2⟩, by rw [cSize_eq hκ, h4, ← h3]⟩
  · push Not at h
    left; unfold cSize
    rw [sum_eq_zero fun κ _ => ite_eq_right (h κ)]; ring

lemma cSize_le {K : ℝ} (hK : 1 ≤ K) (h : ∀ a, ((comp G T a).card : ℝ) ≤ K) (i : S) : cSize G T i ≤ 126 * K := by
  rcases cSize_cases (G := G) (T := T) i with e | ⟨a, _, _, e⟩
  · rw [e]; linarith
  · rw [e]; linarith [h a]

lemma cSize_pow_sum (q : ℕ) : ∑ i, cSize G T i ^ q ≤ 126 ^ q * (Fintype.card S + 125 * ∑ a, ((comp G T a).card : ℝ) ^ q) := by
  have h : ∀ i, cSize G T i ^ q ≤ 126 ^ q * (1 + ∑ a, if G.d a i ≤ 2 then ((comp G T a).card : ℝ) ^ q else 0) := fun i => by
    have h0 : ∀ a, 0 ≤ if G.d a i ≤ 2 then ((comp G T a).card : ℝ) ^ q else 0 := fun a => by split_ifs <;> positivity
    rcases cSize_cases (G := G) (T := T) i with e | ⟨a, h1, h2, e⟩
    · rw [e, one_pow]
      refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ?_
      linarith [sum_nonneg fun a (_ : a ∈ univ) => h0 a]
    · have h3 : (1 : ℝ) ≤ (comp G T a).card := by exact_mod_cast h2
      have h4 : cSize G T i ^ q ≤ 126 ^ q * ((comp G T a).card : ℝ) ^ q := by
        rw [← mul_pow, e]
        exact pow_le_pow_left₀ (by positivity) (by linarith) q
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h5 := single_le_sum (fun a _ => h0 a) (mem_univ a)
      rw [ite_eq_left (by rw [G.symm]; exact h1)] at h5
      linarith
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add (by simp) ?_) (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast G.ball a 2

variable {H : Matrix S S ℂ} {h₀ : ℝ}

/-- **The clusters of the mask.** -/
theorem clus_comp (hedge : ∀ a b, a ≠ b → H a b ≠ 0 → G.d a b ≤ 1) (hrow : ∀ a, ∑ b, (if b ≠ a then ‖H b a‖ else 0) ≤ h₀) :
    Clus H (offM T) (cSize G T) h₀ (clC G T) (clN G T 1) (clN G T 2) where
  disj := fun κ κ' hne => disjoint_left.2 fun _ h h' => hne (clN_unique h h')
  cov := fun i hi => by
    have hT : T i := not_not.1 fun h => hi (mem_offM.2 h)
    refine ⟨comp G T i, ?_⟩
    rw [clC, ite_eq_left (mem_image.2 ⟨i, mem_univ _, rfl⟩)]
    exact comp_self hT
  sub1 := fun κ a ha => mem_clN.2 ⟨a, ha, by rw [G.self]; omega⟩
  sub2 := fun κ a ha => by
    obtain ⟨b, hb, h⟩ := mem_clN.1 ha
    exact mem_clN.2 ⟨b, hb, by omega⟩
  out := fun κ i hi hn => mem_offM.2 fun hT => by
    obtain ⟨a, ha, h⟩ := mem_clN.1 hi
    exact hn (clC_near ha hT (by omega))
  edge := fun κ a b ha hb hab => by
    have hne : a ≠ b := fun e => hb (e ▸ ha)
    have hd := hedge a b hne hab
    obtain ⟨c, hc, h⟩ := mem_clN.1 ha
    have h3 := G.tri c a b
    refine ⟨mem_offM.2 fun hT => hb (mem_clN.2 ⟨a, clC_near hc hT (by omega), hd⟩), mem_offM.2 fun hT => hb (mem_clN.2
      ⟨b, clC_near hc hT (by omega), by rw [G.self]; omega⟩), mem_clN.2 ⟨c, hc, by omega⟩⟩
  one_le := cSize_one
  const := fun κ i hi j hj => by rw [cSize_eq hi, cSize_eq hj]
  card := fun κ i hi => by rw [cSize_eq hi]; linarith [clN_card (G := G) (T := T) κ]
  row := hrow

/-! ### Rows of the resolvent through a commutator -/

open Classical in
/-- Indicator of the neighbourhood of the component of `x`. -/
def thN (G : Geo S) (T : S → Prop) (x y : S) : ℂ := if ∃ a ∈ comp G T x, G.d a y ≤ 1 then 1 else 0

open Classical in
/-- Coefficients. -/
def commA (G : Geo S) (T : S → Prop) (H R : Matrix S S ℂ) : Matrix S S ℂ := fun x b =>
  if T x then ∑ a, R x a * (H a b * (thN G T x b - thN G T x a)) else if x = b then 1 else 0

lemma commA_supp (hedge : ∀ a b, a ≠ b → H a b ≠ 0 → G.d a b ≤ 1) {R : Matrix S S ℂ} {r : ℕ} (hr : ∀ x, compRad G T x < r)
    {x b : S} (h : commA G T H R x b ≠ 0) : b ∈ offM T ∧ G.d x b ≤ r + 1 := by
  unfold commA at h
  by_cases hx : T x
  · rw [ite_eq_left hx] at h
    obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 : H a b ≠ 0 := fun e => ha (by rw [e]; ring)
    have h2 : thN G T x b ≠ thN G T x a := fun e => ha (by rw [e]; ring)
    have hne : a ≠ b := fun e => h2 (by rw [e])
    have hd := hedge a b hne h1
    have key : ∃ c ∈ comp G T x, G.d c b ≤ 2 ∧ (T b → False) := by
      unfold thN at h2
      by_cases hb : ∃ c ∈ comp G T x, G.d c b ≤ 1
      · obtain ⟨c, hc, h3⟩ := hb
        refine ⟨c, hc, by omega, fun hT => h2 ?_⟩
        rw [ite_eq_left ⟨c, hc, h3⟩, ite_eq_left ⟨b, comp_step hc hT (by omega), by rw [G.symm]; exact hd⟩]
      · by_cases hac : ∃ c ∈ comp G T x, G.d c a ≤ 1
        · obtain ⟨c, hc, h3⟩ := hac
          have h4 := G.tri c a b
          exact ⟨c, hc, by omega, fun hT => hb ⟨b, comp_step hc hT (by omega), by rw [G.self]; omega⟩⟩
        · exact absurd (by rw [ite_eq_right hb, ite_eq_right hac]) h2
    obtain ⟨c, hc, h3, h4⟩ := key
    have h5 := (comp_dist hc).trans_lt (hr x)
    have h6 := G.tri x c b
    exact ⟨mem_offM.2 h4, by omega⟩
  · rw [ite_eq_right hx] at h
    have e : x = b := by by_contra hne; exact h (ite_eq_right hne)
    subst e
    exact ⟨mem_offM.2 hx, by rw [G.self]; omega⟩

/-- **All rows, at the cost of a power of the radius and the size of the entries.** -/
theorem local_comm (hedge : ∀ a b, a ≠ b → H a b ≠ 0 → G.d a b ≤ 1) (hrow : ∀ a, ∑ b, (if b ≠ a then ‖H b a‖ else 0) ≤ h₀)
    {R : Matrix S S ℂ} {z : ℂ} (h1 : (H - z • 1) * R = 1) (h2 : R * (H - z • 1) = 1) {ρ : ℝ} (hρ : ∀ x a, ‖R x a‖ ≤ ρ) {r : ℕ}
    (hr : ∀ x, compRad G T x < r) :
    Local R (offM T) G.d (commA G T H R) univ ((2 * (r + 1 : ℕ) + 1) ^ 3 * (1 + ρ * h₀)) (r + 1) := by
  have hent : ∀ x b, ‖commA G T H R x b‖ ≤ 1 + ρ * h₀ := fun x b => by
    have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ x b)
    have hh0 : 0 ≤ h₀ := (sum_nonneg fun b _ => by split_ifs <;> positivity).trans (hrow x)
    unfold commA
    by_cases hx : T x
    · rw [ite_eq_left hx]
      have h3 : ∀ a, ‖R x a * (H a b * (thN G T x b - thN G T x a))‖ ≤ ρ * (if a ≠ b then ‖H a b‖ else 0) := fun a => by
        by_cases hab : a = b
        · subst hab; simp
        · rw [ite_eq_left hab, norm_mul, norm_mul]
          have h4 : ‖thN G T x b - thN G T x a‖ ≤ 1 := by unfold thN; split_ifs <;> simp
          exact mul_le_mul (hρ x a) (mul_le_of_le_one_right (norm_nonneg _) h4) (by positivity) hρ0
      refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => h3 a).trans ?_)
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (hrow b) hρ0]
    · rw [ite_eq_right hx]
      have : 0 ≤ ρ * h₀ := by positivity
      split_ifs <;> simp <;> linarith
  have hball : ∀ (g : S → ℝ) (x : S), (∀ b, 0 ≤ g b) → (∀ b, g b ≤ 1 + ρ * h₀) → (∀ b, g b ≠ 0 → G.d x b ≤ r + 1) →
      ∑ b, g b ≤ (2 * (r + 1 : ℕ) + 1) ^ 3 * (1 + ρ * h₀) := fun g x g0 g1 g2 => by
    have e : ∑ b, g b = ∑ b ∈ univ.filter (fun b => G.d x b ≤ r + 1), g b := by
      rw [sum_filter]
      refine sum_congr rfl fun b _ => ?_
      split_ifs with h
      · rfl
      · exact not_not.1 fun h3 => h (g2 b h3)
    rw [e]
    refine (sum_le_sum fun b _ => g1 b).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ((g0 x).trans (g1 x))
    exact_mod_cast G.ball x (r + 1)
  refine ⟨fun x b h => commA_supp hedge hr h, fun x _ l hl => ?_, fun x => ?_, fun b => ?_⟩
  · unfold commA
    by_cases hx : T x
    · simp only [hx, ↓reduceIte]
      set Θ : Matrix S S ℂ := diagonal (thN G T x) with hΘ
      have e1 : Θ * R = R * ((H * Θ - Θ * H) * R) + R * Θ := by
        have e2 : H * Θ - Θ * H = (H - z • 1) * Θ - Θ * (H - z • 1) := by
          rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
        rw [e2, sub_mul, mul_sub, mul_assoc Θ, h1, mul_one, ← mul_assoc R, ← mul_assoc R, h2, one_mul]; abel
      have e3 := congrFun (congrFun e1 x) l
      have t1 : thN G T x x = 1 := ite_eq_left ⟨x, comp_self hx, by rw [G.self]; omega⟩
      have t2 : thN G T x l = 0 := ite_eq_right fun ⟨a, ha, h4⟩ => by
        have h5 := (comp_dist ha).trans_lt (hr x)
        have h6 := G.tri x a l
        omega
      rw [Matrix.add_apply, hΘ, Matrix.diagonal_mul, Matrix.mul_diagonal, t1, t2, one_mul, mul_zero, add_zero, Matrix.mul_apply] at e3
      rw [e3]
      have e4 : ∀ a b, (H * diagonal (thN G T x) - diagonal (thN G T x) * H) a b = H a b * (thN G T x b - thN G T x a) := fun a b => by
        rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
      simp only [Matrix.mul_apply (N := R), e4, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
    · simp [hx]
  · exact hball _ x (fun b => norm_nonneg _) (hent x) fun b h => (commA_supp hedge hr (norm_ne_zero_iff.1 h)).2
  · exact hball _ b (fun x => norm_nonneg _) (fun x => hent x b) fun x h => by
      rw [G.symm]; exact (commA_supp hedge hr (norm_ne_zero_iff.1 h)).2

end

end Anderson3D.Msd
