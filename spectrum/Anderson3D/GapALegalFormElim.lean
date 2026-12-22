import Anderson3D.GapALegalFormFib
import Anderson3D.GapAPreForm

/-!
# Part A, O1: the trace on the box from the tile Schur complement

* `elimAt_of_det`: if the eliminated block is invertible, the reduced weights `redW` give the minimum
  over the eliminated ports, attained at the harmonic extension.
* `box_trace_low`, `box_trace_up`: the value `dirE (pullW l γ (redW V W)) f` is the trace of the pulled
  back form, i.e. the two hypotheses of `trace_local_global`.
-/

namespace Anderson3D.GapALegalForm

open AndersonTools Anderson3D.OrdinaryTile
open scoped Matrix

noncomputable section

section Lap

variable {ι : Type*} [Fintype ι]

/-- Graph Laplacian applied to a function. -/
def lapW (W : ι → ι → ℝ) (g : ι → ℂ) (a : ι) : ℂ := ∑ b, (W a b : ℂ) * (g a - g b)

lemma dirE_lapW {W : ι → ι → ℝ} (hW : ∀ a b, W b a = W a b) (g : ι → ℂ) :
    dirE W g = (∑ a, star (g a) * lapW W g a).re := by
  have h1 : ∀ a b, W a b * ‖g a - g b‖ ^ 2 =
      (star (g a) * ((W a b : ℂ) * (g a - g b))).re + (star (g b) * ((W a b : ℂ) * (g b - g a))).re := by
    intro a b
    rw [norm_sq_re_im]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : ∑ a, ∑ b, (star (g b) * ((W a b : ℂ) * (g b - g a))).re =
      ∑ a, ∑ b, (star (g a) * ((W a b : ℂ) * (g a - g b))).re := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hW]
  unfold dirE lapW
  simp only [h1, Finset.sum_add_distrib]
  rw [h2, Complex.re_sum]
  have h3 : ∀ a, (star (g a) * ∑ b, (W a b : ℂ) * (g a - g b)).re =
      ∑ b, (star (g a) * ((W a b : ℂ) * (g a - g b))).re := fun a => by
    rw [Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_congr rfl fun a _ => h3 a]; ring

variable [DecidableEq ι]

lemma lapW_gl (W : ι → ι → ℝ) (g : ι → ℂ) (a : ι) :
    ∑ b, (TrialUpdates.graphLaplacian W a b : ℂ) * g b = lapW W g a := by
  have h0 := TrialUpdates.graphLaplacian_row_sum_zero W a
  have h1 : ∑ b, (TrialUpdates.graphLaplacian W a b : ℂ) * g b =
      ∑ b, (TrialUpdates.graphLaplacian W a b : ℂ) * (g b - g a) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, h0]; simp
  rw [h1]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · subst h; simp
  · unfold TrialUpdates.graphLaplacian
    rw [ite_eq_right h]; push_cast; ring

/-- Sum over `V` and over its complement. -/
lemma sum_split (V : Finset ι) (F : ι → ℂ) :
    ∑ b, F b = ∑ v : {v // v ∈ V}, F v.1 + ∑ b, if b ∉ V then F b else 0 := by
  rw [Finset.sum_coe_sort V F, ← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V)]
  congr 1
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

end Lap

section Elim

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Finset ι} {W : ι → ι → ℝ}

/-- Eliminated block. -/
abbrev elimB (V : Finset ι) (W : ι → ι → ℝ) : Matrix {v // v ∈ V} {v // v ∈ V} ℝ :=
  Matrix.of fun (u v : {v // v ∈ V}) => TrialUpdates.graphLaplacian W u.1 v.1

lemma redW_rec (a b : ι) :
    redW V W a b = -GapAPre.recW2 (fun a => a ∉ V) V W (fun _ _ => 0) a b := by
  unfold redW GapAPre.recW2 tileSchur
  split_ifs <;> ring

lemma redW_symm (hW : ∀ a b, W b a = W a b) (a b : ι) : redW V W b a = redW V W a b := by
  rw [redW_rec, redW_rec, GapAPre.recW2_symm hW (fun _ _ => rfl) (fun _ h => h)
    (fun _ b _ => (em (b ∈ V)).symm)]

lemma redW_zero {a : ι} (hW : ∀ a b, W b a = W a b) (h : ∀ b, W a b = 0) :
    (∀ b, redW V W a b = 0) ∧ ∀ b, redW V W b a = 0 := by
  have h1 : ∀ b, redW V W a b = 0 := fun b => by
    unfold redW tileSchur; simp [h]
  exact ⟨h1, fun b => by rw [redW_symm hW]; exact h1 b⟩

/-- Schur part applied to a function given on the survivors. -/
lemma schur_apply (x : ι → ℂ) (a : ι) :
    ∑ b, (if b ∉ V then (tileSchur V W a b : ℂ) * x b else 0) =
      ∑ u : {v // v ∈ V}, (W a u.1 : ℂ) * ∑ v : {v // v ∈ V}, (((elimB V W)⁻¹ u v : ℝ) : ℂ) *
        ∑ b, if b ∉ V then (W v.1 b : ℂ) * x b else 0 := by
  have h1 : ∀ b, (if b ∉ V then (tileSchur V W a b : ℂ) * x b else 0) =
      ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, (W a u.1 : ℂ) * ((((elimB V W)⁻¹ u v : ℝ) : ℂ) *
        if b ∉ V then (W v.1 b : ℂ) * x b else 0) := fun b => by
    by_cases hb : b ∈ V
    · simp [hb]
    · simp only [hb, not_false_eq_true, ↓reduceIte]
      unfold tileSchur
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- The block applied to the constant function. -/
lemma elim_one (hdet : IsUnit (elimB V W).det) (u : {v // v ∈ V}) :
    ∑ v : {v // v ∈ V}, (((elimB V W)⁻¹ u v : ℝ) : ℂ) * ∑ b, (if b ∉ V then (W v.1 b : ℂ) * 1 else 0) = 1 := by
  have h1 : elimB V W *ᵥ (fun _ => 1) = fun v => ∑ b, if b ∉ V then W v.1 b else 0 := by
    funext v
    have h2 := TrialUpdates.graphLaplacian_row_sum_zero W v.1
    have h3 : ∑ b, TrialUpdates.graphLaplacian W v.1 b =
        ∑ w : {w // w ∈ V}, TrialUpdates.graphLaplacian W v.1 w.1 +
          ∑ b, if b ∉ V then TrialUpdates.graphLaplacian W v.1 b else 0 := by
      rw [Finset.sum_coe_sort V (TrialUpdates.graphLaplacian W v.1), ← Finset.sum_filter,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V)]
      congr 1
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    have h4 : ∑ b, (if b ∉ V then TrialUpdates.graphLaplacian W v.1 b else 0) =
        -∑ b, if b ∉ V then W v.1 b else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ V
      · simp [hb]
      · have hne : v.1 ≠ b := fun h => hb (h ▸ v.2)
        simp only [hb, not_false_eq_true, ↓reduceIte, TrialUpdates.graphLaplacian, hne]
    change ∑ w : {w // w ∈ V}, TrialUpdates.graphLaplacian W v.1 w.1 * 1 = _
    simp only [mul_one]
    linarith
  have h2 : (elimB V W)⁻¹ *ᵥ (fun v => ∑ b, if b ∉ V then W v.1 b else 0) = fun _ => 1 := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have h3 := congrFun h2 u
  change ∑ v, (elimB V W)⁻¹ u v * _ = 1 at h3
  have h4 : ∀ v : {v // v ∈ V}, ∑ b, (if b ∉ V then (W v.1 b : ℂ) * 1 else 0) =
      ((∑ b, (if b ∉ V then W v.1 b else 0) : ℝ) : ℂ) := fun v => by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ => by rw [h4 v, ← Complex.ofReal_mul], ← Complex.ofReal_sum, h3,
    Complex.ofReal_one]

lemma schur_one (hdet : IsUnit (elimB V W).det) (a : ι) :
    ∑ b, (if b ∉ V then (tileSchur V W a b : ℂ) * 1 else 0) = ∑ u : {v // v ∈ V}, (W a u.1 : ℂ) :=
  (schur_apply (V := V) (W := W) (fun _ => 1) a).trans
    (Finset.sum_congr rfl fun u _ => by rw [elim_one hdet u, mul_one])

/-- **Elimination of an invertible block.** -/
theorem elimAt_of_det (hW : ∀ a b, W b a = W a b) (hnn : ∀ a b, 0 ≤ W a b)
    (hdet : IsUnit (elimB V W).det) : ElimAt V W := by
  have hrow : ∀ a ∉ V, ∑ b, redW V W a b = ∑ b, W a b := fun a ha => by
    have h1 := schur_one hdet a
    have h2 : ((∑ b, redW V W a b : ℝ) : ℂ) = ((∑ b, W a b : ℝ) : ℂ) := by
      push_cast
      rw [sum_split V fun b => (W a b : ℂ), ← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold redW
      by_cases hb : b ∈ V
      · simp [hb]
      · simp only [ha, hb, not_false_eq_true, and_self, ↓reduceIte]; push_cast; ring
    exact_mod_cast h2
  refine ⟨fun g => ?_, fun g => ?_, redW_symm hW, hrow⟩
  · have h1 := GapAPre.gForm_step (S := fun a => a ∉ V) (V := V) (w0 := W) (w1 := fun _ _ => 0) hW hnn
      (fun _ h => h) (fun _ b _ => (em (b ∈ V)).symm) (fun _ _ h => absurd rfl h) g
    have h2 : GapAPre.gForm (GapAPre.recW2 (fun a => a ∉ V) V W fun _ _ => 0) g = -dirE (redW V W) g := by
      unfold GapAPre.gForm dirE
      simp only [redW_rec, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
    rw [h2, GapAPre.gForm_zero] at h1
    have h3 : GapAPre.gForm W g = dirE W g := rfl
    linarith
  · let B : {v // v ∈ V} → ℂ := fun v => ∑ b, if b ∉ V then (W v.1 b : ℂ) * g b else 0
    let y : {v // v ∈ V} → ℂ := fun u => ∑ v, (((elimB V W)⁻¹ u v : ℝ) : ℂ) * B v
    let g' : ι → ℂ := fun a => if h : a ∈ V then y ⟨a, h⟩ else g a
    have hV : ∀ u : {v // v ∈ V}, g' u.1 = y u := fun u => dite_eq_left u.2
    have hS : ∀ a ∉ V, g' a = g a := fun a ha => dite_eq_right ha
    refine ⟨g', hS, le_of_eq ?_⟩
    -- harmonic on `V`
    have hDy : ∀ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, ((elimB V W u v : ℝ) : ℂ) * y v = B u := fun u => by
      have h1 : ∀ w, ∑ v, ((elimB V W u v : ℝ) : ℂ) * (((elimB V W)⁻¹ v w : ℝ) : ℂ) =
          if u = w then 1 else 0 := fun w => by
        have h2 := congrFun (congrFun (Matrix.mul_nonsing_inv _ hdet) u) w
        rw [Matrix.mul_apply, Matrix.one_apply] at h2
        have h3 := congrArg (fun r : ℝ => (r : ℂ)) h2
        push_cast at h3
        rw [h3]; split_ifs <;> simp
      simp only [y, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, h1]
      simp
    have hharm : ∀ a ∈ V, lapW W g' a = 0 := fun a ha => by
      rw [← lapW_gl, sum_split V]
      have h1 : ∑ v : {v // v ∈ V}, (TrialUpdates.graphLaplacian W a v.1 : ℂ) * g' v.1 = B ⟨a, ha⟩ := by
        rw [← hDy ⟨a, ha⟩]
        exact Finset.sum_congr rfl fun v _ => by rw [hV]; rfl
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b ∈ V
      · simp [hb]
      · have hne : a ≠ b := fun h => hb (h ▸ ha)
        simp only [hb, not_false_eq_true, ↓reduceIte, TrialUpdates.graphLaplacian, hne, hS b hb]
        push_cast; ring
    have hout : ∀ a ∉ V, lapW W g' a = lapW (redW V W) g a := fun a ha => by
      have h1 := schur_one hdet a
      have h2 := schur_apply (V := V) (W := W) g a
      unfold lapW
      rw [sum_split V, hS a ha]
      have h3 : ∑ v : {v // v ∈ V}, (W a v.1 : ℂ) * (g a - g' v.1) =
          (∑ v : {v // v ∈ V}, (W a v.1 : ℂ)) * g a - ∑ v : {v // v ∈ V}, (W a v.1 : ℂ) * y v := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by rw [hV]; ring
      rw [h3, ← h1, show ∑ v : {v // v ∈ V}, (W a v.1 : ℂ) * y v = _ from h2.symm, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold redW
      by_cases hb : b ∈ V
      · simp [hb]
      · simp only [ha, hb, not_false_eq_true, and_self, ↓reduceIte, hS b hb]; push_cast; ring
    rw [dirE_lapW hW, dirE_lapW (redW_symm hW)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ V
    · rw [hharm a ha, mul_zero]
      have : lapW (redW V W) g a = 0 := Finset.sum_eq_zero fun b _ => by
        unfold redW; simp [ha]
      rw [this, mul_zero]
    · rw [hout a ha, hS a ha]

end Elim

section Box

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω'] {l : Ω → Ω'} {γ : Ω → ℝ}
  {W : Ω' → Ω' → ℝ} {V : Finset Ω'}

omit [DecidableEq Ω'] in
lemma dirE_congr {w : Ω' → Ω' → ℝ} {f g : Ω' → ℂ}
    (h : ∀ a b, w a b ≠ 0 → f a = g a ∧ f b = g b) : dirE w f = dirE w g := by
  unfold dirE
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h0 : w a b = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [(h a b h0).1, (h a b h0).2]

lemma fibOK_red (hW : ∀ a b, W b a = W a b) (h : FibOK l γ W) : FibOK l γ (redW V W) := fun a =>
  (h a).imp id fun h => redW_zero hW h.1

/-- **Lower bound**: every extension has at least the energy of the reduced form. -/
theorem box_trace_low (hW : ∀ a b, W b a = W a b) (hnn : ∀ a b, 0 ≤ W a b) (hγ : ∀ p, 0 ≤ γ p)
    (hF : FibOK l γ W) (hE : ElimAt V W) {S' : Set Ω}
    (hS : ∀ p, γ p ≠ 0 → p ∈ S' ∨ l p ∈ V ∨ ∀ b, W (l p) b = 0) {f g : Ω → ℂ}
    (hg : ∀ p ∈ S', g p = f p) : dirE (pullW l γ (redW V W)) f ≤ dirE (pullW l γ W) g := by
  have key : ∀ p p', pullW l γ (redW V W) p p' ≠ 0 → p ∈ S' := fun p p' h => by
    unfold pullW at h
    have h1 : γ p ≠ 0 := fun h0 => h (by rw [h0]; ring)
    have h2 : redW V W (l p) (l p') ≠ 0 := fun h0 => h (by rw [h0]; ring)
    rcases hS p h1 with h3 | h3 | h3
    · exact h3
    · exact absurd (by unfold redW; simp [h3]) h2
    · exact absurd ((redW_zero hW h3).1 _) h2
  have hsym : ∀ p p', pullW l γ (redW V W) p' p = pullW l γ (redW V W) p p' := fun p p' => by
    unfold pullW; rw [redW_symm hW]; ring
  have h1 : dirE (pullW l γ (redW V W)) f = dirE (pullW l γ (redW V W)) g :=
    dirE_congr fun p p' h => ⟨(hg p (key p p' h)).symm, (hg p' (key p' p (by rwa [hsym]))).symm⟩
  rw [h1, fib_dirE (redW_symm hW) (fibOK_red hW hF), fib_dirE hW hF]
  refine add_le_add (hE.1 _) (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left ?_ (fibVar_nonneg hγ g a))
  by_cases ha : a ∈ V
  · rw [Finset.sum_eq_zero fun b _ => by unfold redW; simp [ha]]
    exact Finset.sum_nonneg fun b _ => hnn a b
  · exact (hE.2.2.2 a ha).le

/-- **The bound is attained.** -/
theorem box_trace_up (hW : ∀ a b, W b a = W a b) (hF : FibOK l γ W) (hE : ElimAt V W) {S' : Set Ω}
    (hS' : ∀ p ∈ S', γ p = 0 ∨ l p ∉ V) (f : Ω → ℂ) :
    ∃ g : Ω → ℂ, (∀ p ∈ S', g p = f p) ∧ dirE (pullW l γ W) g ≤ dirE (pullW l γ (redW V W)) f := by
  classical
  obtain ⟨h, h1, h2⟩ := hE.2.1 (fibAvg l γ f)
  let g : Ω → ℂ := fun p => if γ p ≠ 0 ∧ l p ∈ V then h (l p) else f p
  have hgV : ∀ p, l p ∈ V → (γ p : ℂ) * g p = (γ p : ℂ) * h (l p) := fun p hp => by
    by_cases h0 : γ p = 0
    · rw [h0]; simp
    · rw [show g p = h (l p) from ite_eq_left ⟨h0, hp⟩]
  have hgS : ∀ p, l p ∉ V → g p = f p := fun p hp => ite_eq_right fun h => hp h.2
  have havg : ∀ a ∉ V, fibAvg l γ g a = fibAvg l γ f a := fun a ha =>
    Finset.sum_congr rfl fun p _ => by
      split_ifs with hp
      · rw [hgS p (hp ▸ ha)]
      · rfl
  have havgV : ∀ a ∈ V, fibSum l γ a = 1 → fibAvg l γ g a = h a := fun a ha hs => by
    have h3 : fibAvg l γ g a = ((fibSum l γ a : ℝ) : ℂ) * h a := by
      unfold fibAvg fibSum
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rw [hgV p (hp ▸ ha), hp]
      · simp
    rw [h3, hs]; simp
  refine ⟨g, fun p hp => ite_eq_right fun h => ?_, ?_⟩
  · rcases hS' p hp with h3 | h3
    · exact h.1 h3
    · exact h3 h.2
  rw [fib_dirE hW hF, fib_dirE (redW_symm hW) (fibOK_red hW hF)]
  refine add_le_add ?_ (Finset.sum_le_sum fun a _ => ?_)
  · refine le_trans (le_of_eq (dirE_congr fun a b hab => ?_)) h2
    have h3 : ∀ a, (∃ b, W a b ≠ 0) → fibAvg l γ g a = h a := fun a ⟨b, hb⟩ => by
      by_cases ha : a ∈ V
      · exact havgV a ha ((hF a).resolve_right fun h => hb (h.1 b))
      · rw [havg a ha, h1 a ha]
    exact ⟨h3 a ⟨b, hab⟩, h3 b ⟨a, by rwa [hW]⟩⟩
  · by_cases ha : a ∈ V
    · rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun b => redW V W a b)
        fun b _ => by unfold redW; simp [ha], mul_zero]
      rcases hF a with hs | hs
      · have h3 : fibVar l γ g a = 0 := Finset.sum_eq_zero fun p _ => by
          split_ifs with hp
          · by_cases h0 : γ p = 0
            · rw [h0, zero_mul]
            · rw [havgV a ha hs, show g p = h (l p) from ite_eq_left ⟨h0, hp ▸ ha⟩, hp]; simp
          · rfl
        rw [h3, zero_mul]
      · rw [Finset.sum_eq_zero fun b _ => hs.1 b, mul_zero]
    · have h3 : fibVar l γ g a = fibVar l γ f a := by
        unfold fibVar
        rw [havg a ha]
        exact Finset.sum_congr rfl fun p _ => by
          split_ifs with hp
          · rw [hgS p (hp ▸ ha)]
          · rfl
      rw [h3, hE.2.2.2 a ha]

end Box

end

end Anderson3D.GapALegalForm
