import Anderson3D.GapALegalFormEnergy

/-!
# Part A, O1: the trace of the global form and the trace of the form on the box

A deletion step removes the ports `V`, all of them in the box `Q`.  The local record of the tile uses
the trace of the form restricted to the ports of `Q`, the global record the trace of the whole form.
`trace_local_global`: the two differ by the surviving edges with an end outside `Q` and by an error
which only contains the weights between `V` and the complement of `Q`.
-/

namespace Anderson3D.GapALegalForm

open AndersonTools

noncomputable section

section Clip

/-- Projection of a real number to `[c - ρ, c + ρ]`. -/
def clipR (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) : ℝ :=
  (Set.projIcc (c - ρ) (c + ρ) (by linarith) x : ℝ)

lemma clipR_lip (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : ℝ) : |clipR c hρ x - clipR c hρ y| ≤ |x - y| :=
  Set.abs_projIcc_sub_projIcc _

lemma clipR_near (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) : |clipR c hρ x - c| ≤ ρ := by
  have h := (Set.projIcc (c - ρ) (c + ρ) (by linarith) x).2
  rw [abs_le]; unfold clipR
  constructor <;> linarith [h.1, h.2]

lemma clipR_id (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℝ} (h : |x - c| ≤ ρ) : clipR c hρ x = x := by
  rw [abs_le] at h
  unfold clipR
  rw [Set.projIcc_of_mem _ (show x ∈ Set.Icc (c - ρ) (c + ρ) from ⟨by linarith [h.1], by linarith [h.2]⟩)]

/-- Projection of a complex number to the square of half side `ρ` around `c`. -/
def clipC (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) : ℂ := ⟨clipR c.re hρ z.re, clipR c.im hρ z.im⟩

lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma clipC_lip (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : ℂ) :
    ‖clipC c hρ x - clipC c hρ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [norm_sq_re_im, norm_sq_re_im]
  exact add_le_add (sq_le_sq.2 (clipR_lip c.re hρ x.re y.re)) (sq_le_sq.2 (clipR_lip c.im hρ x.im y.im))

lemma clipC_near (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℂ) : ‖clipC c hρ x - c‖ ^ 2 ≤ 2 * ρ ^ 2 := by
  rw [norm_sq_re_im]
  have h1 := sq_le_sq.2 ((clipR_near c.re hρ x.re).trans (le_abs_self ρ))
  have h2 := sq_le_sq.2 ((clipR_near c.im hρ x.im).trans (le_abs_self ρ))
  change (clipR c.re hρ x.re - c.re) ^ 2 + (clipR c.im hρ x.im - c.im) ^ 2 ≤ _
  linarith

lemma clipC_id (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℂ} (h : ‖x - c‖ ≤ ρ) : clipC c hρ x = x := by
  have h1 : |x.re - c.re| ≤ ρ := (Complex.abs_re_le_norm (x - c)).trans h
  have h2 : |x.im - c.im| ≤ ρ := (Complex.abs_im_le_norm (x - c)).trans h
  exact Complex.ext (clipR_id c.re hρ h1) (clipR_id c.im hρ h2)

end Clip

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Dirichlet form with weights `w`. -/
def dirE (w : Ω → Ω → ℝ) (f : Ω → ℂ) : ℝ := (1 / 2 : ℝ) * ∑ p, ∑ p', w p p' * ‖f p - f p'‖ ^ 2

/-- Edges inside the box. -/
def locW (Q : Finset Ω) (w : Ω → Ω → ℝ) (p p' : Ω) : ℝ := if p ∈ Q ∧ p' ∈ Q then w p p' else 0

/-- Edges with an end outside the box and no deleted end. -/
def farW (Q V : Finset Ω) (w : Ω → Ω → ℝ) (p p' : Ω) : ℝ :=
  if (p ∈ Q ∧ p' ∈ Q) ∨ p ∈ V ∨ p' ∈ V then 0 else w p p'

/-- Error of the comparison: edges between deleted ports and ports outside the box. -/
def crossE (Q V : Finset Ω) (w : Ω → Ω → ℝ) (S' : Finset Ω) (f : Ω → ℂ) (c : ℂ) : ℝ :=
  ∑ p ∈ V, ∑ p' ∈ Qᶜ, w p p' * (4 * ∑ u ∈ Q ∩ S', ‖f u - c‖ ^ 2 + 2 * ‖f p' - c‖ ^ 2)

omit [DecidableEq Ω] in
lemma dirE_nonneg {w : Ω → Ω → ℝ} (hw : ∀ p p', 0 ≤ w p p') (f : Ω → ℂ) : 0 ≤ dirE w f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun p' _ =>
    mul_nonneg (hw p p') (sq_nonneg _))

/-- **Global trace and local trace of one deletion step.** `T` is the trace at `f` of the form on the
box: a lower bound of the box form over all extensions (`hlow`) which is attained (`hup`).  Then the
trace of the whole form is `T` plus the surviving far edges, up to the edges between the deleted ports
and the complement of the box. -/
theorem trace_local_global {w : Ω → Ω → ℝ} (hw : ∀ p p', 0 ≤ w p p') (hsym : ∀ p p', w p' p = w p p')
    {S' Q V : Finset Ω} (hVQ : V ⊆ Q) (hVS : Disjoint V S')
    (hsupp : ∀ p p', w p p' ≠ 0 → (p ∈ S' ∨ p ∈ V) ∧ (p' ∈ S' ∨ p' ∈ V)) (f : Ω → ℂ) {T : ℝ}
    (hlow : ∀ g : Ω → ℂ, (∀ i ∈ S', g i = f i) → T ≤ dirE (locW Q w) g)
    (hup : ∃ g : Ω → ℂ, (∀ i ∈ S', g i = f i) ∧ dirE (locW Q w) g ≤ T) (c : ℂ) :
    T + dirE (farW Q V w) f ≤ trForm S' (dirE w) f ∧
      trForm S' (dirE w) f ≤ T + dirE (farW Q V w) f + crossE Q V w S' f c := by
  have hTr := traceRel_trForm S' (D := dirE w) (fun g => dirE_nonneg hw g)
  constructor
  · refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨g, hg, hg'⟩ := hTr.2 f η hη
    refine le_trans ?_ hg'
    have h1 : dirE (locW Q w) g + dirE (farW Q V w) f ≤ dirE w g := by
      unfold dirE
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p' _ => ?_
      unfold locW farW
      by_cases hQ : p ∈ Q ∧ p' ∈ Q
      · rw [ite_eq_left hQ, ite_eq_left (Or.inl hQ), zero_mul, add_zero]
      · rw [ite_eq_right hQ, zero_mul, zero_add]
        split_ifs with hc
        · rw [zero_mul]; exact mul_nonneg (hw p p') (sq_nonneg _)
        · by_cases h0 : w p p' = 0
          · rw [h0, zero_mul, zero_mul]
          · obtain ⟨k1, k2⟩ := hsupp p p' h0
            rw [not_or, not_or] at hc
            rw [hg p (k1.resolve_right hc.2.1), hg p' (k2.resolve_right hc.2.2)]
    linarith [hlow g hg]
  · obtain ⟨g, hg, hgT⟩ := hup
    set ρ : ℝ := Real.sqrt (∑ u ∈ Q ∩ S', ‖f u - c‖ ^ 2) with hρdef
    have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ2 : ρ ^ 2 = ∑ u ∈ Q ∩ S', ‖f u - c‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hin : ∀ u ∈ Q ∩ S', ‖f u - c‖ ≤ ρ := fun u hu =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun u => ‖f u - c‖ ^ 2)
        (fun _ _ => sq_nonneg _) hu)
    let g' : Ω → ℂ := fun p => if p ∈ V then clipC c hρ (g p) else f p
    have hgS : ∀ i ∈ S', g' i = f i := fun i hi =>
      ite_eq_right fun hc => Finset.disjoint_left.1 hVS hc hi
    have hgQ : ∀ p, p ∈ Q → (p ∈ S' ∨ p ∈ V) → g' p = clipC c hρ (g p) := fun p hp h => by
      by_cases hV : p ∈ V
      · exact ite_eq_left hV
      · have hS := h.resolve_right hV
        rw [hgS p hS, hg p hS, clipC_id c hρ (hin p (Finset.mem_inter.2 ⟨hp, hS⟩))]
    refine (hTr.1 f g' hgS).trans ?_
    let X : Ω → Ω → ℝ := fun p p' => if p ∈ V ∧ p' ∉ Q then
      w p p' * (4 * ∑ u ∈ Q ∩ S', ‖f u - c‖ ^ 2 + 2 * ‖f p' - c‖ ^ 2) else 0
    have hX : ∑ p, ∑ p', X p p' = crossE Q V w S' f c := by
      unfold crossE
      rw [← Finset.sum_subset (Finset.subset_univ V) fun p _ hp => Finset.sum_eq_zero fun p' _ =>
        ite_eq_right fun h => hp h.1]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_subset (Finset.subset_univ Qᶜ) fun p' _ hp' =>
        ite_eq_right fun h => hp' (Finset.mem_compl.2 h.2)]
      exact Finset.sum_congr rfl fun p' hp' => ite_eq_left ⟨hp, Finset.mem_compl.1 hp'⟩
    have hcr : ∀ p p', p ∈ V → p' ∉ Q → w p p' * ‖g' p - g' p'‖ ^ 2 ≤ X p p' := fun p p' hp hp' => by
      have hp'V : p' ∉ V := fun h => hp' (hVQ h)
      have e1 : g' p = clipC c hρ (g p) := ite_eq_left hp
      have e2 : g' p' = f p' := ite_eq_right hp'V
      change _ ≤ if p ∈ V ∧ p' ∉ Q then _ else _
      rw [ite_eq_left ⟨hp, hp'⟩, e1, e2]
      refine mul_le_mul_of_nonneg_left ?_ (hw p p')
      have h1 := clipC_near c hρ (g p)
      rw [hρ2] at h1
      have h2 : ‖clipC c hρ (g p) - f p'‖ ≤ ‖clipC c hρ (g p) - c‖ + ‖f p' - c‖ := by
        have := norm_sub_le (clipC c hρ (g p) - c) (f p' - c); rwa [sub_sub_sub_cancel_right] at this
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖clipC c hρ (g p) - c‖ - ‖f p' - c‖)]
    have hXnn : ∀ p p', 0 ≤ X p p' := fun p p' => by
      change 0 ≤ if p ∈ V ∧ p' ∉ Q then _ else _
      split_ifs
      · exact mul_nonneg (hw p p') (by positivity)
      · exact le_rfl
    have hpt : ∀ p p', w p p' * ‖g' p - g' p'‖ ^ 2 ≤ locW Q w p p' * ‖g p - g p'‖ ^ 2 +
        farW Q V w p p' * ‖f p - f p'‖ ^ 2 + X p p' + X p' p := fun p p' => by
      have x1 := hXnn p p'
      have x2 := hXnn p' p
      by_cases h0 : w p p' = 0
      · have e1 : locW Q w p p' = 0 := by unfold locW; rw [h0, ite_self]
        have e2 : farW Q V w p p' = 0 := by unfold farW; rw [h0, ite_self]
        rw [h0, e1, e2]; linarith
      obtain ⟨k1, k2⟩ := hsupp p p' h0
      unfold locW farW
      by_cases hQ : p ∈ Q ∧ p' ∈ Q
      · rw [ite_eq_left hQ, ite_eq_left (Or.inl hQ), hgQ p hQ.1 k1, hgQ p' hQ.2 k2]
        have := mul_le_mul_of_nonneg_left (clipC_lip c hρ (g p) (g p')) (hw p p')
        linarith
      · rw [ite_eq_right hQ]
        by_cases hV : p ∈ V
        · have hp' : p' ∉ Q := fun h => hQ ⟨hVQ hV, h⟩
          rw [ite_eq_left (Or.inr (Or.inl hV))]
          linarith [hcr p p' hV hp']
        · by_cases hV' : p' ∈ V
          · have hp : p ∉ Q := fun h => hQ ⟨h, hVQ hV'⟩
            rw [ite_eq_left (Or.inr (Or.inr hV'))]
            have h1 := hcr p' p hV' hp
            rw [hsym p p', norm_sub_rev] at h1
            linarith
          · rw [ite_eq_right (by rintro (h | h | h); exacts [hQ h, hV h, hV' h]),
              hgS p (k1.resolve_right hV), hgS p' (k2.resolve_right hV')]
            linarith
    have hsum : dirE w g' ≤ dirE (locW Q w) g + dirE (farW Q V w) f + ∑ p, ∑ p', X p p' := by
      have h1 : ∑ p, ∑ p', w p p' * ‖g' p - g' p'‖ ^ 2 ≤ ∑ p, ∑ p', (locW Q w p p' * ‖g p - g p'‖ ^ 2 +
          farW Q V w p p' * ‖f p - f p'‖ ^ 2 + X p p' + X p' p) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => hpt p p'
      simp only [Finset.sum_add_distrib] at h1
      rw [Finset.sum_comm (f := fun p p' => X p' p)] at h1
      unfold dirE; linarith
    rw [hX] at hsum
    linarith

end

end Anderson3D.GapALegalForm
