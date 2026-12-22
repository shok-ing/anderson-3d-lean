import Anderson3D.GapLocTile
import Anderson3D.GapASchedGrid

/-!
# Translations of the torus: distances, sets, inverses, cascades

A translation `x ↦ x + d` of the torus preserves everything from which the trial of a tile is computed.
This file has the parts without a tile.

* `linf_shift`, `l1_shift`, `adj_shift`, `weight_shift`: distances and the adjacency matrix.
* `collapsed_shift`: the collapsed distance, for translated sets of terminal sites.
* `Sh d S S'`: `S'` is the translate of `S`; rules for the set operations.
* `inv_shift`: inverse of a block, for translated index sets.
* `woodbury_shift`: the Woodbury update.
* `Casc`, `cascade_shift`: the search of late reversals.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {L : ℕ} [NeZero L]

/-! ## Distances -/

lemma zmod_shift (a b c : ZMod L) : ResetGeom.zmodDist (a + c) (b + c) = ResetGeom.zmodDist a b := by
  unfold ResetGeom.zmodDist
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

lemma linf_shift (d x y : Torus3D L) :
    ResetGeom.torusLinfDist L (x + d) (y + d) = ResetGeom.torusLinfDist L x y := by
  unfold ResetGeom.torusLinfDist
  simp only [Pi.add_apply, zmod_shift]

lemma l1_shift (d x y : Torus3D L) : ResetGeom.torusL1Dist L (x + d) (y + d) = ResetGeom.torusL1Dist L x y := by
  unfold ResetGeom.torusL1Dist
  simp only [Pi.add_apply, zmod_shift]

lemma torusAdj_shift (d x y : Torus3D L) : ResetGeom.torusAdj L (x + d) (y + d) ↔ ResetGeom.torusAdj L x y := by
  unfold ResetGeom.torusAdj; rw [l1_shift]

lemma adj_shift (d x y : Torus3D L) : Operator.torusAdj3D L (x + d) (y + d) = Operator.torusAdj3D L x y := by
  unfold Operator.torusAdj3D
  refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  rw [add_sub_right_comm]; exact add_left_inj d

lemma weight_shift (d x y : Torus3D L) :
    torusSpatialWeight L (x + d) (y + d) = torusSpatialWeight L x y := by
  unfold torusSpatialWeight TrialConc.spatialWeight; dsimp only; rw [linf_shift]

/-! ## Translated sets -/

/-- `S'` is the translate of `S` by `d`. -/
def Sh (d : Torus3D L) (S S' : Finset (Torus3D L)) : Prop := ∀ x, x + d ∈ S' ↔ x ∈ S

variable {d : Torus3D L} {S S' R R' : Finset (Torus3D L)}

lemma exists_shift (d x : Torus3D L) : ∃ y, x = y + d := ⟨x - d, (sub_add_cancel x d).symm⟩

lemma Sh.eq_map (h : Sh d S S') : S' = S.map (addRightEmbedding d) := by
  ext x
  obtain ⟨y, rfl⟩ := exists_shift d x
  rw [h y, Finset.mem_map]
  exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ => add_right_cancel (show z + d = y + d from hzy) ▸ hz⟩

lemma Sh.card (h : Sh d S S') : S'.card = S.card := by rw [h.eq_map, Finset.card_map]

lemma sh_map (d : Torus3D L) (S : Finset (Torus3D L)) : Sh d S (S.map (addRightEmbedding d)) := fun x => by
  rw [Finset.mem_map]
  exact ⟨fun ⟨z, hz, hzy⟩ => add_right_cancel (show z + d = x + d from hzy) ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩

lemma Sh.union (h : Sh d S S') (g : Sh d R R') : Sh d (S ∪ R) (S' ∪ R') := fun x => by
  rw [Finset.mem_union, Finset.mem_union, h x, g x]

lemma Sh.inter (h : Sh d S S') (g : Sh d R R') : Sh d (S ∩ R) (S' ∩ R') := fun x => by
  rw [Finset.mem_inter, Finset.mem_inter, h x, g x]

lemma Sh.sdiff (h : Sh d S S') (g : Sh d R R') : Sh d (S \ R) (S' \ R') := fun x => by
  rw [Finset.mem_sdiff, Finset.mem_sdiff, h x, g x]

lemma sh_single (d x : Torus3D L) : Sh d {x} {x + d} := fun y => by
  rw [Finset.mem_singleton, Finset.mem_singleton, add_left_inj]

lemma Sh.insert (h : Sh d S S') (x : Torus3D L) : Sh d (insert x S) (insert (x + d) S') := fun y => by
  rw [Finset.mem_insert, Finset.mem_insert, add_left_inj, h y]

lemma Sh.filter (h : Sh d S S') {p p' : Torus3D L → Prop} [DecidablePred p] [DecidablePred p']
    (hp : ∀ x, p' (x + d) ↔ p x) : Sh d (S.filter p) (S'.filter p') := fun x => by
  rw [Finset.mem_filter, Finset.mem_filter, h x, hp x]

lemma sh_univ (d : Torus3D L) : Sh d Finset.univ Finset.univ := fun x => by simp

lemma sh_empty (d : Torus3D L) : Sh d ∅ ∅ := fun x => by simp

lemma Sh.eq_empty_iff (h : Sh d S S') : S' = ∅ ↔ S = ∅ := by
  rw [← Finset.card_eq_zero, h.card, Finset.card_eq_zero]

lemma Sh.exists_iff (h : Sh d S S') {p p' : Torus3D L → Prop} (hp : ∀ x, p' (x + d) ↔ p x) :
    (∃ x ∈ S', p' x) ↔ ∃ x ∈ S, p x := by
  constructor
  · rintro ⟨x, hx, hpx⟩
    obtain ⟨y, rfl⟩ := exists_shift d x
    exact ⟨y, (h y).1 hx, (hp y).1 hpx⟩
  · rintro ⟨x, hx, hpx⟩; exact ⟨x + d, (h x).2 hx, (hp x).2 hpx⟩

lemma Sh.forall_iff (h : Sh d S S') {p p' : Torus3D L → Prop} (hp : ∀ x, p' (x + d) ↔ p x) :
    (∀ x ∈ S', p' x) ↔ ∀ x ∈ S, p x := by
  constructor
  · intro H x hx; exact (hp x).1 (H _ ((h x).2 hx))
  · intro H x hx
    obtain ⟨y, rfl⟩ := exists_shift d x
    exact (hp y).2 (H y ((h y).1 hx))

lemma sum_shift {E : Type*} [AddCommMonoid E] (d : Torus3D L) (f : Torus3D L → E) :
    ∑ x, f (x + d) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight d) f

/-- The bijection of two translated sets. -/
def Sh.equiv (h : Sh d S S') : {x // x ∈ S} ≃ {x // x ∈ S'} :=
  (Equiv.addRight d).subtypeEquiv fun x => (h x).symm

lemma Sh.equiv_val (h : Sh d S S') (x : {x // x ∈ S}) : (h.equiv x).1 = x.1 + d := rfl

/-- Inverse of a block for translated index sets. -/
lemma inv_shift (h : Sh d S S') {A : Matrix {x // x ∈ S} {x // x ∈ S} ℂ} {A' : Matrix {x // x ∈ S'} {x // x ∈ S'} ℂ}
    (hA : ∀ x y, A' (h.equiv x) (h.equiv y) = A x y) (x y : {x // x ∈ S}) :
    A'⁻¹ (h.equiv x) (h.equiv y) = A⁻¹ x y := by
  have h1 : A'.submatrix h.equiv h.equiv = A := by ext x y; exact hA x y
  rw [← h1, Matrix.inv_submatrix_equiv]; rfl

/-! ## The collapsed distance -/

lemma isPath_shift (d : Torus3D L) : ∀ p : List (Torus3D L),
    ResetGeom.IsTorusPath L (p.map (· + d)) ↔ ResetGeom.IsTorusPath L p
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: r => by
    change ResetGeom.torusAdj L (a + d) (b + d) ∧ ResetGeom.IsTorusPath L ((b :: r).map (· + d)) ↔
      ResetGeom.torusAdj L a b ∧ ResetGeom.IsTorusPath L (b :: r)
    rw [torusAdj_shift, isPath_shift d (b :: r)]

lemma isPathBetween_shift (d x y : Torus3D L) (p : List (Torus3D L)) :
    ResetGeom.IsTorusPathBetween L (x + d) (y + d) (p.map (· + d)) ↔ ResetGeom.IsTorusPathBetween L x y p := by
  unfold ResetGeom.IsTorusPathBetween
  have hinj : Function.Injective (· + d : Torus3D L → Torus3D L) := add_left_injective d
  have h1 : ∀ (o : Option (Torus3D L)) (z : Torus3D L), o.map (· + d) = some (z + d) ↔ o = some z := fun o z => by
    rw [show some (z + d) = (some z).map (· + d) from rfl]
    exact (Option.map_injective hinj).eq_iff
  rw [isPath_shift, List.head?_map, List.getLast?_map, h1, h1]

lemma collapsedLen_shift (h : Sh d S S') : ∀ p : List (Torus3D L),
    ResetGeom.collapsedLenNat S' (p.map (· + d)) = ResetGeom.collapsedLenNat S p
  | [] => rfl
  | [_] => rfl
  | a :: b :: r => by
    change (if a + d ∈ S' ∨ b + d ∈ S' then 0 else 1) + ResetGeom.collapsedLenNat S' ((b :: r).map (· + d)) =
      (if a ∈ S ∨ b ∈ S then 0 else 1) + ResetGeom.collapsedLenNat S (b :: r)
    rw [collapsedLen_shift h (b :: r)]
    congr 1
    exact if_congr (or_congr (h a) (h b)) rfl rfl

lemma collapsed_shift (h : Sh d S S') (x y : Torus3D L) :
    ResetGeom.collapsedDist L S' (x + d) (y + d) = ResetGeom.collapsedDist L S x y := by
  classical
  have key : ∀ n, (∃ p, ResetGeom.IsTorusPathBetween L (x + d) (y + d) p ∧ ResetGeom.collapsedLenNat S' p = n) ↔
      ∃ p, ResetGeom.IsTorusPathBetween L x y p ∧ ResetGeom.collapsedLenNat S p = n := fun n => by
    constructor
    · rintro ⟨p, h1, h2⟩
      have h3 : (p.map (· - d)).map (· + d) = p := by
        rw [List.map_map]; conv_rhs => rw [← List.map_id p]
        exact List.map_congr_left fun a _ => sub_add_cancel a d
      refine ⟨p.map (· - d), ?_, ?_⟩
      · rw [← isPathBetween_shift d, h3]; exact h1
      · rw [← collapsedLen_shift h, h3]; exact h2
    · rintro ⟨p, h1, h2⟩
      exact ⟨p.map (· + d), (isPathBetween_shift d x y p).2 h1, (collapsedLen_shift h p).trans h2⟩
  have key' : (fun n => ∃ p, ResetGeom.IsTorusPathBetween L (x + d) (y + d) p ∧
      ResetGeom.collapsedLenNat S' p = n) = fun n => ∃ p, ResetGeom.IsTorusPathBetween L x y p ∧
      ResetGeom.collapsedLenNat S p = n := funext fun n => propext (key n)
  unfold ResetGeom.collapsedDist ResetGeom.collapsedDistNat
  congr 1
  by_cases hex : ∃ n, ∃ p, ResetGeom.IsTorusPathBetween L x y p ∧ ResetGeom.collapsedLenNat S p = n
  · have hex' : ∃ n, ∃ p, ResetGeom.IsTorusPathBetween L (x + d) (y + d) p ∧ ResetGeom.collapsedLenNat S' p = n := by
      obtain ⟨n, hn⟩ := hex; exact ⟨n, (key n).2 hn⟩
    rw [dite_eq_left hex, dite_eq_left hex']
    exact le_antisymm (Nat.find_min' _ ((key _).2 (Nat.find_spec hex)))
      (Nat.find_min' _ ((key _).1 (Nat.find_spec hex')))
  · have hex' : ¬ ∃ n, ∃ p, ResetGeom.IsTorusPathBetween L (x + d) (y + d) p ∧ ResetGeom.collapsedLenNat S' p = n :=
      fun ⟨n, hn⟩ => hex ⟨n, (key n).1 hn⟩
    rw [dite_eq_right hex, dite_eq_right hex']

/-! ## The Woodbury update -/

/-- `f'` is the translate of `f`. -/
def ShF {E : Type*} (d : Torus3D L) (f f' : Torus3D L → E) : Prop := ∀ x, f' (x + d) = f x

/-- `G'` is the translate of `G`. -/
def ShM {E : Type*} (d : Torus3D L) (G G' : Torus3D L → Torus3D L → E) : Prop :=
  ∀ x y, G' (x + d) (y + d) = G x y

lemma woodbury_shift {G G' : Matrix (Torus3D L) (Torus3D L) ℂ} (hG : ShM d G G') (hS : Sh d S S')
    {f f' : Torus3D L → ℂ} (hf : ShF d f f') : ShM d (woodburyUpdateRes G S f) (woodburyUpdateRes G' S' f') := by
  intro x y
  unfold woodburyUpdateRes
  rw [hG x y]
  congr 1
  let D : Matrix {z // z ∈ S} {z // z ∈ S} ℂ := Matrix.diagonal fun a => f a.1
  let D' : Matrix {z // z ∈ S'} {z // z ∈ S'} ℂ := Matrix.diagonal fun a => f' a.1
  let g : Matrix {z // z ∈ S} {z // z ∈ S} ℂ := fun a b => G a.1 b.1
  let g' : Matrix {z // z ∈ S'} {z // z ∈ S'} ℂ := fun a b => G' a.1 b.1
  have h1 : D'.submatrix hS.equiv hS.equiv = D := by
    ext a b
    simp only [D, D', Matrix.submatrix_apply, Matrix.diagonal_apply, hS.equiv.injective.eq_iff]
    rw [hS.equiv_val, hf]
  have h2 : g'.submatrix hS.equiv hS.equiv = g := by ext a b; exact hG a.1 b.1
  have h3 : (D' * (1 + g' * D')⁻¹).submatrix hS.equiv hS.equiv = D * (1 + g * D)⁻¹ := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ hS.equiv, h1, ← Matrix.inv_submatrix_equiv, Matrix.submatrix_add,
      Pi.add_apply, Pi.add_apply, ← Matrix.submatrix_mul_equiv _ _ _ hS.equiv, h1, h2, Matrix.submatrix_one_equiv]
  rw [← Equiv.sum_comp hS.equiv]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp hS.equiv]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h4 := congrFun (congrFun h3 a) b
  rw [Matrix.submatrix_apply] at h4
  change G' (x + d) (a.1 + d) * (D' * (1 + g' * D')⁻¹) (hS.equiv a) (hS.equiv b) * G' (b.1 + d) (y + d) = _
  rw [h4, hG, hG]

/-! ## The search of late reversals -/

/-- Translated states of the search. -/
structure Casc (d : Torus3D L) (c c' : CascadeState L) : Prop where
  marked : Sh d c.marked c'.marked
  frontier : Sh d c.frontier c'.frontier
  queried : Sh d c.queried c'.queried
  aborted : c'.aborted = c.aborted

lemma wave_shift {el el' : Finset (Torus3D L)} {σ σ' η η' : Torus3D L → Bool} (B R : ℕ) (he : Sh d el el')
    (hσ : ShF d σ σ') (hη : ∀ x ∈ el, η' (x + d) = η x) {c c' : CascadeState L} (h : Casc d c c') :
    Casc d (bfsCascadeWave B R el σ η c) (bfsCascadeWave B R el' σ' η' c') := by
  unfold bfsCascadeWave
  dsimp only
  have hQ : Sh d (el.filter fun z => z ∉ c.queried ∧ ∃ u ∈ c.frontier, ResetGeom.torusLinfDist L u z ≤ R)
      (el'.filter fun z => z ∉ c'.queried ∧ ∃ u ∈ c'.frontier, ResetGeom.torusLinfDist L u z ≤ R) :=
    he.filter fun x => and_congr (not_congr (h.queried x))
      (h.frontier.exists_iff fun u => by rw [linf_shift])
  set Q := el.filter fun z => z ∉ c.queried ∧ ∃ u ∈ c.frontier, ResetGeom.torusLinfDist L u z ≤ R with hQd
  set Q' := el'.filter fun z => z ∉ c'.queried ∧ ∃ u ∈ c'.frontier, ResetGeom.torusLinfDist L u z ≤ R
  have hM : Sh d (Q.filter fun z => η z ≠ σ z) (Q'.filter fun z => η' z ≠ σ' z) := fun x => by
    rw [Finset.mem_filter (s := Q), Finset.mem_filter (s := Q'), hQ x]
    refine and_congr_right fun hx => ?_
    rw [hσ x, hη x (Finset.mem_filter.1 hx).1]
  have hU := h.marked.union hM
  by_cases h1 : c.aborted = true ∨ c.frontier = ∅
  · have h1' : c'.aborted = true ∨ c'.frontier = ∅ := by rw [h.aborted, h.frontier.eq_empty_iff]; exact h1
    rw [ite_eq_left h1, ite_eq_left h1']; exact h
  · have h1' : ¬ (c'.aborted = true ∨ c'.frontier = ∅) := by rw [h.aborted, h.frontier.eq_empty_iff]; exact h1
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : B < (c.marked ∪ Q.filter fun z => η z ≠ σ z).card
    · have h2' := h2; rw [← hU.card] at h2'
      rw [ite_eq_left h2, ite_eq_left h2']
      exact ⟨hU, sh_empty d, h.queried.union hQ, rfl⟩
    · have h2' := h2; rw [← hU.card] at h2'
      rw [ite_eq_right h2, ite_eq_right h2']
      exact ⟨hU, hM, h.queried.union hQ, rfl⟩

theorem cascade_shift {el el' : Finset (Torus3D L)} {σ σ' η η' : Torus3D L → Bool} (B R : ℕ) (he : Sh d el el')
    (hσ : ShF d σ σ') (hη : ∀ x ∈ el, η' (x + d) = η x) (x : Torus3D L) :
    Casc d (bfsCascade B R el σ η x) (bfsCascade B R el' σ' η' (x + d)) := by
  have key : ∀ n : ℕ, Casc d
      (Nat.rec { marked := {x}, frontier := {x}, queried := {x}, aborted := false }
        (fun _ prev => bfsCascadeWave B R el σ η prev) n)
      (Nat.rec { marked := {x + d}, frontier := {x + d}, queried := {x + d}, aborted := false }
        (fun _ prev => bfsCascadeWave B R el' σ' η' prev) n) := fun n => by
    induction n with
    | zero => exact ⟨sh_single d x, sh_single d x, sh_single d x, rfl⟩
    | succ n ih => exact wave_shift B R he hσ hη ih
  exact key (B + 1)

end

end Anderson3D.PrefixRule
