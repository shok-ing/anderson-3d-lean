import Anderson3D.GapCMetric
import Anderson3D.GapCRowNear
import Anderson3D.GapLocIface
import Anderson3D.GreedyCuts

/-!
# Box inverse against lattice inverse, and the variation of the box inverse in the energy

* `trim_no_cut`, `mem_trimBox_of_margin`, `trim_boundary_far`: geometry of the trimmed box.
* `box_compare`: entries of a row of the inverse on the trimmed box against the inverse on the lattice,
  with exponential decay in the column.
* `row_sq_le_of_decay`: the resulting row bound in `ℓ²`, without a volume factor.
* `boxCuts`, `box_energy_var`: on a cell of the level cuts of the box inverse with one active vector,
  the box inverse with any other active vector in a ball varies little.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-! ## 1. The trimmed box -/

lemma trimBox_sub (B : Finset (Torus3D L)) (st : GlobalStageState L) : trimBox B st ⊆ B := by
  classical
  exact Finset.filter_subset _ _

lemma mem_trimBox {B : Finset (Torus3D L)} {st : GlobalStageState L} {i : Torus3D L} :
    i ∈ trimBox B st ↔ i ∈ B ∧ ∀ w, collapsedDist L (st.terminalSet ∩ B) i w = 0 →
      ∀ v, torusL1Dist L w v ≤ 1 → v ∈ B := by
  classical
  exact Finset.mem_filter

/-- Every cut edge of the trimmed box joins two active sites. -/
lemma trim_no_cut (hL : 3 ≤ L) (B : Finset (Torus3D L)) (st : GlobalStageState L) {x w : Torus3D L}
    (hx : x ∈ trimBox B st) (hw : w ∉ trimBox B st) (h : torusAdj L x w) :
    x ∈ st.activeSet ∧ w ∈ st.activeSet := by
  obtain ⟨hxB, hx2⟩ := mem_trimBox.mp hx
  have hwB : w ∈ B := hx2 x (collapsedDist_self L _ x) w (le_of_eq h)
  have key : ¬ (x ∈ st.terminalSet ∩ B ∨ w ∈ st.terminalSet ∩ B) := by
    intro ht
    have h0 := collapsedDist_eq_zero_of_adj_terminal (st.terminalSet ∩ B) h ht
    refine hw (mem_trimBox.mpr ⟨hwB, fun u hu v hv => hx2 u ?_ v hv⟩)
    exact le_antisymm ((collapsedDist_triangle hL _ x w u).trans (by rw [h0, hu, add_zero]))
      (collapsedDist_nonneg L _ x u)
  have hact : ∀ z ∈ B, z ∉ st.terminalSet ∩ B → z ∈ st.activeSet := fun z hz h' => by
    rw [st.terminalSet_eq_compl_activeSet] at h'
    by_contra hn
    exact h' (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hn, hz⟩)
  exact ⟨hact x hxB fun h' => key (Or.inl h'), hact w hwB fun h' => key (Or.inr h')⟩

section Metric

variable {st : GlobalStageState L} {B : Finset (Torus3D L)} {b : ℝ}

lemma class_near (hL : 3 ≤ L)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    {i w v : Torus3D L} (h : collapsedDist L (st.terminalSet ∩ B) i w = 0) (hv : torusL1Dist L w v ≤ 1) :
    dR i v ≤ 2 * b + 1 := by
  have h1 := (hmet i w).trans (GapC.collapsedDist_antitone hL (Finset.inter_subset_left (s₂ := B)) i w)
  rw [h] at h1
  have h2 := dR_triangle i w v
  have h3 : dR w v ≤ 1 := by unfold dR; exact_mod_cast hv
  have h4 : dR i w = (torusL1Dist L i w : ℝ) := rfl
  linarith

/-- Sites with some margin lie in the trimmed box. -/
lemma mem_trimBox_of_margin (hL : 3 ≤ L)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    (hb : 0 ≤ b) {i : Torus3D L} (hi : ∀ v, dR i v ≤ 2 * b + 1 → v ∈ B) : i ∈ trimBox B st := by
  refine mem_trimBox.mpr ⟨hi i ?_, fun w hw v hv => hi v (class_near hL hmet hw hv)⟩
  unfold dR; rw [torusL1Dist_self, Nat.cast_zero]; linarith

/-- The boundary of the trimmed box is far from sites with a large margin. -/
lemma trim_boundary_far (hL : 3 ≤ L)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    (hb : 0 ≤ b) {i : Torus3D L} {ρ : ℝ} (hi : ∀ v, dR i v < ρ → v ∈ B) {x w : Torus3D L}
    (hw : w ∉ trimBox B st) (h : torusAdj L x w) :
    ρ - (2 * b + 2) ≤ dR i x ∧ ρ - (2 * b + 2) ≤ dR i w := by
  have h1 : ρ - (2 * b + 1) ≤ dR i w := by
    by_contra hlt
    refine hw (mem_trimBox_of_margin hL hmet hb fun v hv => hi v ?_)
    have := dR_triangle i w v
    linarith [not_le.mp hlt]
  have h2 := dR_triangle i x w
  rw [dR_adj h] at h2
  constructor <;> linarith

end Metric

/-! ## 2. Comparison of a row -/

/-- **Row of the box inverse against the lattice inverse.**  `d` is the diagonal on the lattice, `y` the
one on the box; they agree at terminal sites of the box and differ by at most `ε` at active ones. -/
theorem box_compare (st : GlobalStageState L) (B : Finset (Torus3D L)) (d y : Torus3D L → ℂ) (E : ℝ)
    {G : Matrix (Torus3D L) (Torus3D L) ℂ} {b c ν ε ρ : ℝ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hb : 0 ≤ b) (hc : 0 < c) (hc12 : c ≤ 12)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1) (hε : 0 ≤ ε)
    (hMG : latOp d E * G = 1)
    (hdec : ∀ i ∈ st.activeSet, ∀ j ∈ st.activeSet, ‖G i j‖ ≤ 6 / c * Real.exp (-(ν * dR i j)))
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    (hreal : ∀ x ∈ trimBox B st, x ∉ st.activeSet → (y x).im = 0)
    (hdamp : ∀ x ∈ trimBox B st, x ∈ st.activeSet → c ≤ -(y x).im)
    (hterm : ∀ x ∈ trimBox B st, x ∉ st.activeSet → d x = y x)
    (hprec : ∀ x ∈ trimBox B st, x ∈ st.activeSet → ‖d x - y x‖ ≤ ε)
    {i : Torus3D L} (hiA : i ∈ st.activeSet) (hρ : 2 * b + 1 < ρ) (hi : ∀ v, dR i v < ρ → v ∈ B)
    {l : Torus3D L} (hl : l ∈ st.activeSet) :
    ‖cutExt (trimBox B st) y E i l - G i l‖ ≤
      cutErr (6 / c) ν ε (ρ - (2 * b + 2)) * Real.exp (-(ν / 4 * dR i l)) := by
  classical
  have hL3 : 3 ≤ L := by omega
  set Q := trimBox B st with hQ
  have hTA : ∀ x, x ∈ st.terminalSet ↔ x ∉ st.activeSet := fun x => by
    rw [st.terminalSet_eq_compl_activeSet, Finset.mem_compl]
  have hiQ : i ∈ Q := mem_trimBox_of_margin hL3 hmet hb fun v hv => hi v (by linarith)
  obtain ⟨hU, hdecB⟩ := box_decay Q st.terminalSet y E hL hc hc12 hν.le hνc hνb
    (fun x hx hxT w hadj => by
      by_contra hw; exact (hTA x).1 hxT (trim_no_cut hL3 B st hx hw hadj).1)
    (fun x hx hxT => hreal x hx ((hTA x).1 hxT))
    (fun x hx hxT => hdamp x hx (by by_contra h; exact hxT ((hTA x).2 h))) hmet
  have hRM := Matrix.nonsing_inv_mul _ hU
  have key := row_compare hL3 (dh := y) hMG Q st.activeSet (cutExt Q y E i)
    (i := i) (g := 6 / c) (R := ρ - (2 * b + 2)) (by positivity) hν hν1 hε ?_ hiQ hterm hprec
    (fun k hk j hj hadj => by
      obtain ⟨a, b'⟩ := trim_no_cut hL3 B st hk hj hadj
      obtain ⟨r1, r2⟩ := trim_boundary_far hL3 hmet hb hi hj hadj
      exact ⟨a, b', r1, r2⟩) ?_ hdec hl
  · have h1 : (if l ∈ Q then cutExt Q y E i l else 0) = cutExt Q y E i l := by
      by_cases hlQ : l ∈ Q
      · simp only [hlQ, ↓reduceIte]
      · simp [cutExt, hlQ]
    rwa [h1] at key
  · intro j hj
    have h1 := congrFun (congrFun hRM ⟨i, hiQ⟩) ⟨j, hj⟩
    rw [Matrix.mul_apply] at h1
    have h2 : ∑ k, cutExt Q y E i k * latOp y E k j = ∑ k ∈ Q, cutExt Q y E i k * latOp y E k j :=
      (Finset.sum_subset (Finset.subset_univ Q) fun k _ hk => by simp [cutExt, hk]).symm
    rw [h2, ← Finset.sum_coe_sort Q]
    have h3 : ∀ k : {x // x ∈ Q}, cutExt Q y E i k.1 * latOp y E k.1 j =
        (cutSchrodingerMat L Q y E)⁻¹ ⟨i, hiQ⟩ k * cutSchrodingerMat L Q y E k ⟨j, hj⟩ :=
      fun k => by
        have h4 : (k = ⟨j, hj⟩) ↔ k.1 = j := by rw [Subtype.ext_iff]
        simp only [cutExt, hiQ, k.2, and_self, ↓reduceDIte, latOp, cutSchrodingerMat, h4]
    rw [Finset.sum_congr rfl fun k _ => h3 k, h1, Matrix.one_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have : i ≠ j := fun h => hij h.symm
      simp [hij, this]
  · intro k hk
    by_cases hkQ : k ∈ Q
    · simp only [cutExt, hiQ, hkQ, and_self, ↓reduceDIte]
      exact hdecB ⟨i, hiQ⟩ ⟨k, hkQ⟩ (fun h => (hTA i).1 h hiA) (fun h => (hTA k).1 h hk)
    · simp only [cutExt, hkQ, and_false, ↓reduceDIte, norm_zero]; positivity

/-- Decay of the box inverse extended by zero. -/
theorem box_ext_decay (st : GlobalStageState L) (B : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ)
    {b c ν : ℝ} (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hc : 0 < c) (hc12 : c ≤ 12)
    (hν : 0 ≤ ν) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    (hreal : ∀ x ∈ trimBox B st, x ∉ st.activeSet → (y x).im = 0)
    (hdamp : ∀ x ∈ trimBox B st, x ∈ st.activeSet → c ≤ -(y x).im) :
    IsUnit (cutSchrodingerMat L (trimBox B st) y E).det ∧
    ∀ i ∈ st.activeSet, ∀ j ∈ st.activeSet,
      ‖cutExt (trimBox B st) y E i j‖ ≤ 6 / c * Real.exp (-(ν * dR i j)) := by
  have hL3 : 3 ≤ L := by omega
  have hTA : ∀ x, x ∈ st.terminalSet ↔ x ∉ st.activeSet := fun x => by
    rw [st.terminalSet_eq_compl_activeSet, Finset.mem_compl]
  obtain ⟨hU, hdecB⟩ := box_decay (trimBox B st) st.terminalSet y E hL hc hc12 hν hνc hνb
    (fun x hx hxT w hadj => by
      by_contra hw; exact (hTA x).1 hxT (trim_no_cut hL3 B st hx hw hadj).1)
    (fun x hx hxT => hreal x hx ((hTA x).1 hxT))
    (fun x hx hxT => hdamp x hx (by by_contra h; exact hxT ((hTA x).2 h))) hmet
  refine ⟨hU, fun i hi j hj => ?_⟩
  unfold cutExt
  split_ifs with h
  · exact hdecB ⟨i, h.1⟩ ⟨j, h.2⟩ (fun h => (hTA i).1 h hi) (fun h => (hTA j).1 h hj)
  · rw [norm_zero]; positivity

/-- `ℓ²` size of a decaying row; there is no volume factor. -/
theorem row_sq_le_of_decay (S : Finset (Torus3D L)) (x : Torus3D L → ℂ) (i : Torus3D L) {C ν : ℝ}
    (hν : 0 < ν) (h : ∀ l ∈ S, ‖x l‖ ≤ C * Real.exp (-(ν * dR i l))) :
    ∑ l ∈ S, ‖x l‖ ^ 2 ≤ C ^ 2 * Zsum (2 * ν) := by
  calc ∑ l ∈ S, ‖x l‖ ^ 2 ≤ ∑ l ∈ S, C ^ 2 * Real.exp (-(2 * ν * dR i l)) :=
        Finset.sum_le_sum fun l hl => by
          refine (pow_le_pow_left₀ (norm_nonneg _) (h l hl) 2).trans (le_of_eq ?_)
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    _ = C ^ 2 * expSum (2 * ν) S i := by unfold expSum; rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (expSum_le_Zsum (by linarith) S i) (by positivity)

/-! ## 3. Variation in the energy -/

lemma cutMat_shift (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) :
    cutSchrodingerMat L Q y E = cutSchrodingerMat L Q y 0 - (E : ℂ) • 1 := by
  ext i j
  simp only [cutSchrodingerMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · simp only [h, ↓reduceIte, Complex.ofReal_zero]; ring
  · simp only [h, ↓reduceIte]; ring

lemma cutMat_add (Q : Finset (Torus3D L)) (y y' : Torus3D L → ℂ) (E : ℝ) :
    cutSchrodingerMat L Q y E = cutSchrodingerMat L Q y' E +
      Matrix.diagonal (fun i : {x // x ∈ Q} => y i.1 - y' i.1) := by
  ext i j
  simp only [cutSchrodingerMat, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]; ring

/-- Level cuts of the active block of the inverse on `Q`. -/
def boxCuts (kf : Factor) (Q A : Finset (Torus3D L)) (y : Torus3D L → ℂ) (K : ℕ) (δ : ℝ) : Finset ℝ :=
  GreedyCuts.matCuts (cutSchrodingerMat L Q y 0) (Finset.univ.filter fun i : {x // x ∈ Q} => i.1 ∈ A) kf K δ

omit [NeZero L] in
lemma card_filter_sub (Q A : Finset (Torus3D L)) :
    (Finset.univ.filter fun i : {x // x ∈ Q} => i.1 ∈ A).card ≤ Q.card :=
  (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_coe Q))

/-- Two energies off the cuts in one half-open cell: no cut lies between them. -/
lemma Icc_off {C : Finset ℝ} {E e : ℝ} (h : Replay.sameCell C E e) (hE : E ∉ C) (he : e ∉ C) :
    ∀ p ∈ Set.Icc (min E e) (max E e), p ∉ C := by
  intro p hp hpC
  have h1 := h p hpC
  have hpE : p ≠ E := fun h' => hE (h' ▸ hpC)
  have hpe : p ≠ e := fun h' => he (h' ▸ hpC)
  rcases le_total E e with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hp
    exact absurd (h1.mpr (lt_of_le_of_ne hp.2 hpe)) (not_lt.mpr hp.1)
  · rw [min_eq_right hle, max_eq_left hle] at hp
    exact absurd (h1.mp (lt_of_le_of_ne hp.2 hpE)) (not_lt.mpr hp.1)

/-- **Variation in the energy.**  `y₀` is the diagonal for which the cuts were made; `y` differs from it
only at active sites, by at most `v`.  `g` bounds the active entries of all inverses. -/
theorem box_energy_var {kf : Factor} (Q A : Finset (Torus3D L)) (y₀ y : Torus3D L → ℂ) {K : ℕ} {δ g v : ℝ}
    (hδ : 0 < δ) (hg : 0 ≤ g) (hv : 0 ≤ v) (hgK : g ≤ (K : ℝ) * δ)
    (hU₀ : ∀ E : ℝ, IsUnit (cutSchrodingerMat L Q y₀ E).det)
    (hU : ∀ E : ℝ, IsUnit (cutSchrodingerMat L Q y E).det)
    (hb₀ : ∀ E, ∀ i ∈ A, ∀ j ∈ A, ‖cutExt Q y₀ E i j‖ ≤ g)
    (hb : ∀ E, ∀ i ∈ A, ∀ j ∈ A, ‖cutExt Q y E i j‖ ≤ g)
    (hy : ∀ i ∈ Q, i ∉ A → y i = y₀ i) (hyv : ∀ i ∈ Q, i ∈ A → ‖y i - y₀ i‖ ≤ v)
    {E e : ℝ} (hs : Replay.sameCell (boxCuts kf Q A y₀ K δ) E e) (hE : E ∉ boxCuts kf Q A y₀ K δ)
    (he : e ∉ boxCuts kf Q A y₀ K δ) {i j : Torus3D L} (hi : i ∈ A) (hj : j ∈ A) :
    ‖cutExt Q y E i j - cutExt Q y e i j‖ ≤
      ((1 + g * v) * Q.card) ^ 2 * (Real.sqrt 2 * Q.card * δ) := by
  classical
  have hrhs : 0 ≤ ((1 + g * v) * Q.card) ^ 2 * (Real.sqrt 2 * Q.card * δ) := by positivity
  by_cases hQ : i ∈ Q ∧ j ∈ Q
  swap
  · unfold cutExt; rw [dite_eq_right hQ, dite_eq_right hQ, sub_zero, norm_zero]; exact hrhs
  set S := Finset.univ.filter fun i : {x // x ∈ Q} => i.1 ∈ A with hS
  have hmS : ∀ k : {x // x ∈ Q}, k ∈ S ↔ k.1 ∈ A := fun k => by simp [hS]
  have hext : ∀ (y' : Torus3D L → ℂ) (E' : ℝ) (k l : {x // x ∈ Q}),
      cutExt Q y' E' k.1 l.1 = (cutSchrodingerMat L Q y' E')⁻¹ k l := fun y' E' k l => by
    unfold cutExt; rw [dite_eq_left ⟨k.2, l.2⟩]
  have hne : Fintype.card {x // x ∈ Q} ≠ 0 := haveI : Nonempty {x // x ∈ Q} := ⟨⟨i, hQ.1⟩⟩; Fintype.card_ne_zero
  have hosc := GreedyCuts.matCuts_osc (cutSchrodingerMat L Q y₀ 0) S kf K hne (a := min E e)
    (b := max E e) hδ min_le_max (fun p => by rw [← cutMat_shift]; exact hU₀ p)
    (fun p k hk l hl => by
      rw [← cutMat_shift, ← hext]
      exact (hb₀ p k.1 ((hmS k).mp hk) l.1 ((hmS l).mp hl)).trans hgK)
    (Icc_off hs hE he) E ⟨min_le_left _ _, le_max_left _ _⟩ e ⟨min_le_right _ _, le_max_right _ _⟩
  rw [← cutMat_shift, ← cutMat_shift] at hosc
  set G0E := (cutSchrodingerMat L Q y₀ E)⁻¹ with hG0E
  set G0e := (cutSchrodingerMat L Q y₀ e)⁻¹ with hG0e
  set GE := (cutSchrodingerMat L Q y E)⁻¹ with hGE
  set Ge := (cutSchrodingerMat L Q y e)⁻¹ with hGe
  have hosc' : ∀ k ∈ S, ∀ l ∈ S, ‖(G0E - G0e) k l‖ ≤ Real.sqrt 2 * Q.card * δ := fun k hk l hl => by
    have h1 := hosc k hk l hl
    have h2 : (1 : ℝ) ≤ Q.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, hQ.1⟩
    have h3 : ‖(G0E - G0e) k l‖ ≤ Real.sqrt 2 * δ := by
      refine Complex.norm_le_sqrt_two_mul_max _ |>.trans ?_
      rw [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
      exact mul_le_mul_of_nonneg_left (max_le h1.1 h1.2) (Real.sqrt_nonneg _)
    calc _ ≤ Real.sqrt 2 * δ := h3
      _ = Real.sqrt 2 * 1 * δ := by ring
      _ ≤ _ := by gcongr
  set V : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ := Matrix.diagonal fun i => y i.1 - y₀ i.1 with hV
  have hAE : GE * (cutSchrodingerMat L Q y₀ E + V) = 1 := by
    rw [hV, ← cutMat_add]; exact Matrix.nonsing_inv_mul _ (hU E)
  have hAe : (cutSchrodingerMat L Q y₀ e + V) * Ge = 1 := by
    rw [hV, ← cutMat_add]; exact Matrix.mul_nonsing_inv _ (hU e)
  have h0E : cutSchrodingerMat L Q y₀ E * G0E = 1 := Matrix.mul_nonsing_inv _ (hU₀ E)
  have h0e : G0e * cutSchrodingerMat L Q y₀ e = 1 := Matrix.nonsing_inv_mul _ (hU₀ e)
  have e1 : (1 - GE * V) * G0E = GE := by
    have h1 : 1 - GE * V = GE * cutSchrodingerMat L Q y₀ E := by
      rw [← hAE, Matrix.mul_add]; abel
    rw [h1, Matrix.mul_assoc, h0E, Matrix.mul_one]
  have e2 : G0e * (1 - V * Ge) = Ge := by
    have h1 : 1 - V * Ge = cutSchrodingerMat L Q y₀ e * Ge := by
      rw [← hAe, Matrix.add_mul]; abel
    rw [h1, ← Matrix.mul_assoc, h0e, Matrix.one_mul]
  have hid : GE - Ge = (1 - GE * V) * (G0E - G0e) * (1 - V * Ge) := by
    rw [Matrix.mul_sub (1 - GE * V), e1, Matrix.sub_mul GE, Matrix.mul_assoc (1 - GE * V) G0e, e2]
    have h1 : GE * (1 - V * Ge) = GE - GE * V * Ge := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    have h2 : (1 - GE * V) * Ge = Ge - GE * V * Ge := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [h1, h2]; abel
  set i' : {x // x ∈ Q} := ⟨i, hQ.1⟩
  set j' : {x // x ∈ Q} := ⟨j, hQ.2⟩
  have hVz : ∀ k ∉ S, y k.1 - y₀ k.1 = 0 := fun k hk => by
    rw [hy k.1 k.2 fun h => hk ((hmS k).mpr h), sub_self]
  have hone : ∀ k l : {x // x ∈ Q}, ‖(1 : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) k l‖ ≤ 1 := fun k l => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hP : ∀ k, (k ∉ S → (1 - GE * V) i' k = 0) ∧ (k ∈ S → ‖(1 - GE * V) i' k‖ ≤ 1 + g * v) := fun k => by
    rw [Matrix.sub_apply, hV, Matrix.mul_diagonal]
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have hne : i' ≠ k := fun h => hk (h ▸ (hmS i').mpr hi)
      rw [hVz k hk, mul_zero, Matrix.one_apply_ne hne, sub_zero]
    · refine (norm_sub_le _ _).trans (add_le_add (hone _ _) ?_)
      rw [norm_mul]
      exact mul_le_mul (by rw [hGE, ← hext]; exact hb E i hi k.1 ((hmS k).mp hk))
        (hyv k.1 k.2 ((hmS k).mp hk)) (norm_nonneg _) hg
  have hR : ∀ k, (k ∉ S → (1 - V * Ge) k j' = 0) ∧ (k ∈ S → ‖(1 - V * Ge) k j'‖ ≤ 1 + g * v) := fun k => by
    rw [Matrix.sub_apply, hV, Matrix.diagonal_mul]
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have hne : k ≠ j' := fun h => hk (h ▸ (hmS j').mpr hj)
      rw [hVz k hk, zero_mul, Matrix.one_apply_ne hne, sub_zero]
    · refine (norm_sub_le _ _).trans (add_le_add (hone _ _) ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul (by rw [hGe, ← hext]; exact hb e k.1 ((hmS k).mp hk) j hj)
        (hyv k.1 k.2 ((hmS k).mp hk)) (norm_nonneg _) hg
  have hcard : (Fintype.card {x // x ∈ Q} : ℝ) = Q.card := by rw [Fintype.card_coe]
  rw [show cutExt Q y E i j = GE i' j' from hext y E i' j',
    show cutExt Q y e i j = Ge i' j' from hext y e i' j', ← Matrix.sub_apply, hid, Matrix.mul_apply]
  have hgv : 0 ≤ 1 + g * v := by positivity
  have hterm : ∀ l, ‖((1 - GE * V) * (G0E - G0e)) i' l * (1 - V * Ge) l j'‖ ≤
      ((1 + g * v) * Q.card * (Real.sqrt 2 * Q.card * δ)) * (1 + g * v) := fun l => by
    by_cases hl : l ∈ S
    · rw [norm_mul]
      refine mul_le_mul ?_ ((hR l).2 hl) (norm_nonneg _) (by positivity)
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ k ∈ (Finset.univ : Finset {x // x ∈ Q}), ‖(1 - GE * V) i' k * (G0E - G0e) k l‖ ≤
          (1 + g * v) * (Real.sqrt 2 * Q.card * δ) := fun k _ => by
        by_cases hk : k ∈ S
        · rw [norm_mul]
          exact mul_le_mul ((hP k).2 hk) (hosc' k hk l hl) (norm_nonneg _) hgv
        · rw [(hP k).1 hk, zero_mul, norm_zero]; positivity
      refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, Finset.card_univ, hcard]; ring
    · rw [(hR l).1 hl, mul_zero, norm_zero]; positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => hterm l).trans (le_of_eq ?_))
  rw [nsmul_eq_mul, Finset.card_univ, hcard]; ring

end

end Anderson3D.GapLoc
