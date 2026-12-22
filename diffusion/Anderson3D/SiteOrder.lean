import Anderson3D.StageTransition

/-!
# One order of sites

`siteOrder Q` lists a finite set of sites of the torus by the displacement from its anchor, in lexicographic
order.  It is a function of the set.
-/

namespace Anderson3D.SiteOrd

open Anderson3D

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Displacement from `a`, as a triple of integers with the lexicographic order. -/
def key (a x : Torus3D L) : ℤ ×ₗ (ℤ ×ₗ ℤ) :=
  toLex (Operator.torusRep L (x - a) 0, toLex (Operator.torusRep L (x - a) 1, Operator.torusRep L (x - a) 2))

lemma key_injective (a : Torus3D L) : Function.Injective (key a) := fun x y h => by
  have h1 := congrArg ofLex h
  simp only [key, ofLex_toLex, Prod.mk.injEq] at h1
  have h2 := congrArg ofLex h1.2
  simp only [ofLex_toLex, Prod.mk.injEq] at h2
  have h3 : Operator.torusRep L (x - a) = Operator.torusRep L (y - a) := by
    funext i; fin_cases i
    · exact h1.1
    · exact h2.1
    · exact h2.2
  exact sub_left_injective (Operator.torusRep_injective L h3)

/-- List sorted by the values of `f`. -/
def sortBy {α κ : Type*} [LinearOrder κ] (f : α → κ) (l : List α) : List α :=
  l.mergeSort fun x y => decide (f x ≤ f y)

lemma sortBy_perm {α κ : Type*} [LinearOrder κ] (f : α → κ) (l : List α) : (sortBy f l).Perm l :=
  List.mergeSort_perm _ _

lemma sortBy_pairwise {α κ : Type*} [LinearOrder κ] (f : α → κ) (l : List α) :
    (sortBy f l).Pairwise fun x y => f x ≤ f y := by
  have h := List.pairwise_mergeSort (le := fun x y => decide (f x ≤ f y))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) l
  exact h.imp fun h => by simpa using h

/-- The sorted list does not depend on the order of the input. -/
theorem sortBy_congr {α κ : Type*} [LinearOrder κ] {f : α → κ} (hf : Function.Injective f) {l l' : List α}
    (h : l.Perm l') : sortBy f l = sortBy f l' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => hf (le_antisymm h1 h2)) (sortBy_pairwise f l)
    (sortBy_pairwise f l') (((sortBy_perm f l).trans h).trans (sortBy_perm f l').symm)

/-- **The order.** -/
def siteOrder (Q : Finset (Torus3D L)) : List (Torus3D L) := sortBy (key (StageTrans.unwrappedAnchor Q)) Q.toList

lemma siteOrder_perm (Q : Finset (Torus3D L)) : (siteOrder Q).Perm Q.toList := sortBy_perm _ _

lemma mem_siteOrder {Q : Finset (Torus3D L)} {x : Torus3D L} : x ∈ siteOrder Q ↔ x ∈ Q := by
  rw [(siteOrder_perm Q).mem_iff, Finset.mem_toList]

lemma siteOrder_nodup (Q : Finset (Torus3D L)) : (siteOrder Q).Nodup :=
  (siteOrder_perm Q).nodup_iff.2 Q.nodup_toList

lemma length_siteOrder (Q : Finset (Torus3D L)) : (siteOrder Q).length = Q.card := by
  rw [(siteOrder_perm Q).length_eq, Finset.length_toList]

lemma siteOrder_toFinset (Q : Finset (Torus3D L)) : (siteOrder Q).toFinset = Q := by
  ext x; rw [List.mem_toFinset, mem_siteOrder]

/-- First site of a nonempty set. -/
def firstSite (Q : Finset (Torus3D L)) : Torus3D L := (siteOrder Q).headD 0

lemma firstSite_mem {Q : Finset (Torus3D L)} (h : Q.Nonempty) : firstSite Q ∈ Q := by
  rw [← mem_siteOrder]
  have h1 : siteOrder Q ≠ [] := fun h2 => by
    have h3 := length_siteOrder Q
    rw [h2, List.length_nil] at h3
    exact absurd h3.symm (Finset.card_pos.2 h).ne'
  unfold firstSite
  obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil h1
  rw [hl]; exact List.mem_cons_self

/-- Numbering of the sites of `Q`. -/
def ordFin (Q : Finset (Torus3D L)) : {x // x ∈ Q} ≃ Fin Q.card :=
  open Classical in
  (((finCongr (length_siteOrder Q).symm).trans ((siteOrder_nodup Q).getEquiv _)).trans
    (Equiv.subtypeEquivRight fun _ => mem_siteOrder)).symm

end

end Anderson3D.SiteOrd
